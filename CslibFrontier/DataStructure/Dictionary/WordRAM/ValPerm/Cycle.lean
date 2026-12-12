/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.OpenPath

/-!
# Pass 2 of Two-Pass Value Permutation: Cycle Resolution and Top-Level Framed Triple

Certifies `ValPerm.cyclePhaseProg`, the second loop of `twoPassValPermProg`, and assembles the
full framed correctness-and-cost triple `twoPassValPermProg_framedTriple` by composing the initial
`done`-bitmap clear (`fillConstProg`), Pass 1 (`ValPerm.openPhase_spec`), and Pass 2.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg_framedTriple`: framed triple with
  cost `a.doneWords + 5 * a.len * (cR + cW) + 44 * a.len`, frame `a.doneReg ∪ sR`, and exact
  `TwoPassValPermPre` witness for `twoPassValPermProg`.

## Implementation notes

* **Potential function:** `cycleRank st t = 2 * (a.len - st.k) + #undone - [st.mode = 1] ≤ 3 * len`.
  Entering a cycle from `mode = 0` drops the rank by `1` (turning on the `-1` indicator);
  stepping along a cycle marks `pending` done (`#undone` drops by `1`); closing a cycle marks
  `pending` done, increments `k` (dropping `2 * (a.len - st.k)` by `2`), and resets `mode := 0`
  (net drop `2`).
* **Buffered rotation:** Because Pass 1 leaves only disjoint directed cycles undone, each cycle is
  rotated in place by buffering `oV k` in `st.saved` before overwriting `nV pending`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open ValPerm

section CycleInternals

private structure CycleInv (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : CycleState) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  inv : Inv t
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t
  mode_le : st.mode ≤ 1
  k_le : st.k ≤ a.len
  sinks_done : ∀ i : Fin a.len, nF i = none → readPacked a.doneBase 1 w t.mem i.val = 1
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀
  oV_undone : ∀ i : Fin a.len, (st.mode = 1 → i.val ≠ st.pending) →
    readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀
  lt_k_done : ∀ i : Fin a.len, i.val < st.k → readPacked a.doneBase 1 w t.mem i.val = 1
  mode0 : st.mode = 0 → ∀ i j : Fin a.len, nF i = some j →
    (readPacked a.doneBase 1 w t.mem i.val = 1 ↔ readPacked a.doneBase 1 w t.mem j.val = 1)
  mode1 : st.mode = 1 → st.k < a.len ∧ ∃ startFin pendingFin curFin : Fin a.len,
    startFin.val = st.start ∧ startFin.val = st.k ∧ pendingFin.val = st.pending ∧
    curFin.val = st.cur ∧ readPacked a.doneBase 1 w t.mem pendingFin.val = 0 ∧
    nF pendingFin = some curFin ∧ st.saved = oV pendingFin s₀ ∧
    (startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1) ∧
    (∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))

private def cycleRank (a : ValPermArrays) (w : ℕ) (st : CycleState) (t : Memory.State) : ℕ :=
  2 * (a.len - st.k) + (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)) -
    (if st.mode = 1 then 1 else 0)

private def cycleWriteProg {Env : Type} (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (a : ValPermArrays) (env : Env) (pending saved : ℕ) : Memory.Prog Unit := do
  wN ((env, pending), saved)
  writePackedGenProg ((((a.doneBase, 0), (1, a.w)), pending), 1)

private structure CycleWriteSafe {Env : Type}
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (a : ValPermArrays) (env : Env) (pending saved : ℕ) (t : Memory.State) : Prop where
  write_safe : wS w ((env, pending), saved) t
  done_le_frontier :
    a.doneBase + packedWords a.len 1 w ≤
      ((Memory.spec 0).clientState t (wN ((env, pending), saved))).frontier
  next_le_frontier :
    a.nextBase + packedWords a.len a.ptrBits w ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState t (wN ((env, pending), saved)))
        (writePackedGenProg ((((a.doneBase, 0), (1, a.w)), pending), 1))).frontier

private structure CycleWritePost (w : ℕ) (a : ValPermArrays)
    (s₀ t t' : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (pending cur : Fin a.len) : Prop where
  fr : t'.frontier = s₀.frontier
  wf : Memory.WellFormed w t'
  inv : Inv t'
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t'
  done_eq : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
    if i = pending then 1 else readPacked a.doneBase 1 w t.mem i.val
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀
  oV_undone : ∀ i : Fin a.len, i ≠ cur →
    readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀

private def CycleStepPost {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop) (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w cR cW : ℕ) (a : ValPermArrays) (env : Env)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ t : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : CycleState) : Prop :=
  CycleStepSafe rS wS rO wN w ((a, env), st) t ∧
  (Memory.spec w).ValidHistory t
    ((Memory.spec w).clientHistory t (cycleStepProg rO wN ((a, env), st))) ∧
  memoryCost (cycleStepProg rO wN ((a, env), st)) t ≤ 8 + cR + cW ∧
  Memory.Modifies (a.doneReg ∪ sR) t
    ((Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))) ∧
  CycleInv w a nF pF s₀ sR Inv oV nV
    ((Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st)))
    ((Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))) ∧
  cycleRank a w ((Memory.spec 0).clientResult t (cycleStepProg rO wN ((a, env), st)))
      ((Memory.spec 0).clientState t (cycleStepProg rO wN ((a, env), st))) <
    cycleRank a w st t

section CycleStepLemmas

variable {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
  {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
  {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
  {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
  {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}

private theorem cycle_write_done_post {t t₂ t₃ : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀)
    (pending cur : Fin a.len) (hnc : nF pending = some cur) (saved : ℕ)
    (hsaved : saved = oV pending s₀)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hoV : ∀ i : Fin a.len, i ≠ pending →
      readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hdone₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val)
    (hnVp : nV pending t₂ = saved) (hnVo : ∀ j ≠ pending, nV j t₂ = nV j t)
    (hoVo : ∀ j, nF pending ≠ some j → oV j t₂ = oV j t)
    (ht₃ : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem pending.val 1, t₂.frontier⟩)
    (hoV_pres : ∀ i, oV i t₃ = oV i t₂) (hnV_pres : ∀ i, nV i t₃ = nV i t₂) :
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = pending then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀) ∧
    (∀ i : Fin a.len, i ≠ cur →
      readPacked a.doneBase 1 w t₃.mem i.val = 0 → oV i t₃ = oV i s₀) := by
  obtain ⟨hdone₃, hnV₃⟩ :=
    done_write_post ha.w_pos hnV hdone₂ pending (hnVp.trans hsaved) hnVo ht₃ hnV_pres
  refine ⟨hdone₃, hnV₃, fun i hic hi => ?_⟩
  rw [hoV_pres i]
  rw [hdone₃ i] at hi
  have hne : i ≠ pending := fun h => by simp [h] at hi
  simp only [hne, ↓reduceIte] at hi
  rw [hoVo i (fun h => hic (Option.some.inj (hnc.symm.trans h)).symm), hoV i hne hi]

private theorem cycle_write_step {t : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t) (hinv : Inv t)
    (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (pending cur : Fin a.len)
    (hoV : ∀ i : Fin a.len, i ≠ pending →
      readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hnc : nF pending = some cur) (saved : ℕ) (hsaved : saved = oV pending s₀) :
    CycleWriteSafe wS wN w a env pending.val saved t ∧
    Memory.FramedTriple w t (cycleWriteProg wN a env pending.val saved) (cW + 4) (a.doneReg ∪ sR)
      fun _ t' => CycleWritePost w a s₀ t t' sR Inv oV nV pending cur := by
  -- Execute `wN` on `pending` and `markDone_spec` to obtain `t₃`
  have ha_t := ha.of_modifies hs.disj_arr ht_fr hmod
  obtain ⟨hwS, hw_spec⟩ := hs.write_spec t pending saved hinv hwt (hsaved ▸ horig pending)
  obtain ⟨r₂, t₂, _, ht₂, hw_eq, hmod₂, ⟨ht₂fr, hwt₂⟩, hinv₂, hnVp, hnVo, hoVo⟩ :=
    Memory.FramedTriple.exists_eq hw_spec
  have ht₂_fr₀ : t₂.frontier = s₀.frontier := ht₂fr.trans ht_fr
  obtain ⟨t₃, hmd⟩ := markDone_spec ha hs ht_fr hmod hmod₂ ht₂fr hwt₂ hinv₂ pending
  obtain ⟨hdone₃, hnV₃, hoV₃⟩ := cycle_write_done_post ha pending cur hnc saved hsaved hnV hoV
    hmd.done_pres_t₂ hnVp hnVo hoVo hmd.state_eq hmd.oV_eq hmd.nV_eq
  -- Discharge `CycleWriteSafe` and chain the framed triples
  refine ⟨⟨hwS, ht₂ ▸ ht₂fr ▸ ha.doneWords_eq ▸ ha_t.doneBase_add_le, ?_⟩, ?_⟩
  · rw [ht₂, ha.w_eq, hmd.clientState_eq, hmd.frontier_eq, ht₂fr]
    exact ha_t.nextBase_add_le
  have hw_eq' : Memory.FramedTriple w t (wN ((env, pending.val), saved)) cW (a.doneReg ∪ sR)
      fun r t' => r = () ∧ t' = t₂ :=
    (hw_eq.frame_mono Set.subset_union_right).mono le_rfl fun _ _ h => ⟨rfl, h.2⟩
  have hwd_ft := hmd.writeDone_ft.frame_mono (S' := a.doneReg ∪ sR) Set.subset_union_left
  unfold cycleWriteProg
  rw [ha.w_eq]
  framed_walk
  exact ⟨hmd.frontier_eq.trans ht₂_fr₀, hmd.wf, hmd.inv, hmd.mod, hdone₃, hnV₃, hoV₃⟩

private theorem cycle_rank_pos {mem : ℕ → ℕ} {st : CycleState}
    (p : Fin a.len) (hp0 : readPacked a.doneBase 1 w mem p.val = 0) :
    1 ≤ 2 * (a.len - st.k) + ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
  have hterm : 1 ≤ ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hp0]
    omega
  omega

private theorem cycleStep_finish {t : Memory.State} {st : CycleState}
    (hsafe : CycleStepSafe rS wS rO wN w ((a, env), st) t)
    (hft : Memory.FramedTriple w t (cycleStepProg rO wN ((a, env), st)) (8 + cR + cW)
      (a.doneReg ∪ sR) fun st' t' => CycleInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        cycleRank a w st' t' < cycleRank a w st t) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have ⟨hv_h, hc_le, hm_h, hp_h⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hsafe, hv_h, hc_le, hm_h, hp_h⟩

private theorem cycleStep_mode0_enter_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k = 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  -- Because all sinks are done after Pass 1, an undone slot `k` has a successor `curFin`
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hd_t := framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
    (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  let kFin : Fin a.len := ⟨st.k, hguard⟩
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t kFin hI.inv hI.wf
  have hn_t := framedTriple_readPacked0 (base := a.nextBase) (k := a.ptrBits) ha.w_pos hguard
    ha_t.nextBase_add_le
  obtain ⟨curFin, hnc⟩ : ∃ curFin, nF kFin = some curFin := by
    cases h : nF kFin with
    | none => exact absurd (hI.sinks_done kFin h) (by simp [kFin, hdk])
    | some c => exact ⟨c, rfl⟩
  have hnx_val : readPacked a.nextBase a.ptrBits w t.mem st.k = curFin.val + 1 := by
    simpa [hnc] using ha_t.next_enc kFin
  obtain ⟨_, t₁r, _, ht₁r, _, _, _, ht₁r_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, fun _ => hguard, fun _ => ha.doneWords_eq ▸ ha_t.doneBase_add_le,
    fun _ _ => hrS, fun _ _ => ht₁r ▸ ht₁r_eq ▸ ha_t.nextBase_add_le,
    fun h => absurd hm0 h, fun h _ => absurd hm0 h, fun h _ => absurd hm0 h,
    fun h _ => absurd hm0 h, fun h _ => absurd hm0 h, fun h _ => absurd hm0 h,
    fun h _ => absurd hm0 h, fun h _ => absurd hm0 h⟩ ?_
  -- Step through `cycleStepProg` in mode 0: buffer `oV k` and transition to mode 1
  have hr_ft := hr_spec
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  have hnx_ne : curFin.val + 1 ≠ 0 := Nat.succ_ne_zero _
  framed_walk [hdk, hnx_val, hnx_ne, Nat.add_sub_cancel]
  refine ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, le_rfl, hguard.le, hI.sinks_done, hI.nV_done,
    fun i _ => hI.oV_undone i (fun hm1 => absurd hm0 (by omega)), hI.lt_k_done,
    fun h => by simp at h,
    fun _ => ⟨hguard, kFin, kFin, curFin, rfl, rfl, rfl, rfl, hdk, hnc,
      hI.oV_undone kFin (fun hm1 => absurd hm0 (by omega)) hdk,
      fun h => absurd rfl h,
      fun i j hij => ⟨fun hi => Or.inr ((hI.mode0 hm0 i j hij).mp hi),
        fun hj => Or.inr ((hI.mode0 hm0 i j hij).mpr hj)⟩⟩⟩, ?_⟩
  dsimp only [cycleRank]
  simp only [hm0, zero_ne_one, ↓reduceIte, Nat.sub_zero]
  exact Nat.sub_lt (by omega) Nat.one_pos

private theorem cycleStep_mode0_skip_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k ≠ 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hd_t := framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
    (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  have hdk1 : readPacked a.doneBase 1 w t.mem st.k = 1 := by
    have hlt := readPacked_lt a.doneBase 1 w t.mem st.k
    omega
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, fun _ => hguard, fun _ => ha.doneWords_eq ▸ ha_t.doneBase_add_le,
    fun _ h => absurd h hdk, fun _ h => absurd h hdk,
    fun h => absurd hm0 h, fun h _ => absurd hm0 h, fun h _ => absurd hm0 h,
    fun h _ => absurd hm0 h, fun h _ => absurd hm0 h, fun h _ => absurd hm0 h,
    fun h _ => absurd hm0 h, fun h _ => absurd hm0 h⟩ ?_
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  refine (hd_t.call (c₂ := 0) (Set.empty_subset _) fun dk td ⟨hdk', htd⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [htd, hdk', ite_eq_right hdk]
  refine .pure ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, hguard,
    hI.sinks_done, hI.nV_done, fun i _ hi0 => hI.oV_undone i (fun _ => by omega) hi0,
    fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hI.lt_k_done i hlt
      · rw [heq]
        exact hdk1,
    fun _ => hI.mode0 hm0, fun h => by simp at h⟩, ?_⟩
  dsimp only [cycleRank]
  simp only [hm0, zero_ne_one, ↓reduceIte]
  omega

private theorem cycleStep_mode0_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st :=
  if hdk : readPacked a.doneBase 1 w t.mem st.k = 0 then
    cycleStep_mode0_enter_spec ha hs st t hI hguard hm0 hdk
  else
    cycleStep_mode0_skip_spec ha hs st t hI hguard hm0 hdk

private theorem cycle_done_arc_step {t t₃ : Memory.State}
    (hg : ValPermGraph a.len nF pF) {startFin pendingFin curFin : Fin a.len}
    (hnc : nF pendingFin = some curFin)
    (hsp : startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1)
    (hcl : ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))
    (hdone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = pendingFin then 1 else readPacked a.doneBase 1 w t.mem i.val) :
    readPacked a.doneBase 1 w t₃.mem startFin.val = 1 ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 →
      readPacked a.doneBase 1 w t₃.mem i.val = 1) ∧
    ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t₃.mem i.val = 1 →
        j = curFin ∨ readPacked a.doneBase 1 w t₃.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t₃.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t₃.mem i.val = 1) := by
  refine ⟨by rw [hdone startFin]; by_cases h : startFin = pendingFin <;> simp [h, hsp],
    fun i hi => by
      rw [hdone i]
      by_cases hip : i = pendingFin <;> simp [hip, hi],
    fun i j hij => ?_⟩
  rw [hdone i, hdone j]
  constructor
  · intro hi
    by_cases hip : i = pendingFin
    · subst hip
      rw [hnc] at hij
      cases hij
      exact Or.inl rfl
    · simp only [hip, ↓reduceIte] at hi
      rcases (hcl i j hij).1 hi with rfl | hj1
      · simp
      · right
        by_cases hjp : j = pendingFin <;> simp [hjp, hj1]
  · intro hj
    by_cases hjp : j = pendingFin
    · rw [hjp]
      by_cases hsp_eq : startFin = pendingFin
      · exact Or.inl hsp_eq.symm
      · obtain ⟨_, p, hnp, hp1⟩ := hsp hsp_eq
        have hij' : nF i = some pendingFin := hjp ▸ hij
        rw [hg.next_inj hij' hnp]
        right
        by_cases hip : p = pendingFin <;> simp [hip, hp1]
    · simp only [hjp, ↓reduceIte] at hj
      rcases (hcl i j hij).2 hj with rfl | hi1
      · exact Or.inl rfl
      · right
        by_cases hip : i = pendingFin <;> simp [hip, hi1]

private theorem cycleStep_mode1_close_inv {t t₃ : Memory.State}
    (hg : ValPermGraph a.len nF pF)
    (st : CycleState) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm1 : st.mode = 1)
    {startFin pendingFin curFin : Fin a.len} (hstk_eq : startFin.val = st.k)
    (hpend0 : readPacked a.doneBase 1 w t.mem pendingFin.val = 0)
    (hnc : nF pendingFin = some curFin) (hcs : curFin = startFin)
    (hsp : startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1)
    (hcl : ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))
    (hpost : CycleWritePost w a s₀ t t₃ sR Inv oV nV pendingFin curFin) :
    CycleInv w a nF pF s₀ sR Inv oV nV ⟨0, st.k + 1, 0, 0, 0, 0⟩ t₃ ∧
    cycleRank a w ⟨0, st.k + 1, 0, 0, 0, 0⟩ t₃ < cycleRank a w st t := by
  have hsum_drop := undone_sum_drop_step pendingFin hpend0 hpost.done_eq
  have hpos := cycle_rank_pos (st := st) pendingFin hpend0
  obtain ⟨hstart_done, hdone_mono, harc⟩ := cycle_done_arc_step hg hnc hsp hcl hpost.done_eq
  refine ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod, Nat.zero_le 1, hguard,
    fun i hi => hdone_mono i (hI.sinks_done i hi), hpost.nV_done,
    fun i _ hi0 => hpost.oV_undone i (fun h => by simp [h, hcs, hstart_done] at hi0) hi0,
    fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hdone_mono i (hI.lt_k_done i hlt)
      · exact (Fin.ext (heq.trans hstk_eq.symm) : i = startFin) ▸ hstart_done,
    fun _ i j hij => ⟨fun hi => ((harc i j hij).1 hi).elim (fun h => h ▸ hcs ▸ hstart_done) id,
      fun hj => ((harc i j hij).2 hj).elim (fun h => by
        rw [hg.next_inj hij (h ▸ hcs ▸ hnc), hpost.done_eq pendingFin, ite_eq_left rfl]) id⟩,
    fun h => by simp at h⟩, ?_⟩
  dsimp only [cycleRank]
  simp only [hm1, zero_ne_one, ↓reduceIte]
  omega

private theorem cycleStep_mode1_close_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) (hcs_val : st.cur = st.start) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  obtain ⟨_, startFin, pendingFin, curFin, hst_eq, hstk_eq, hpe_eq, hcu_eq, hpend0, hnc, hsaved,
    hsp, hcl⟩ := hI.mode1 hm1
  have hcs : curFin = startFin := Fin.ext (hcu_eq.trans (hcs_val.trans hst_eq.symm))
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  obtain ⟨hws, hwrite_ft⟩ := cycle_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    (pending := pendingFin) (cur := curFin)
    (fun i hne => hI.oV_undone i (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hne))
    hnc st.saved hsaved
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, fun h => absurd h hm0, fun h => absurd h hm0,
    fun h _ => absurd h hm0, fun h _ => absurd h hm0, fun _ => hpe_eq ▸ pendingFin.isLt,
    fun _ _ => hpe_eq ▸ hws.write_safe, fun _ _ => hpe_eq ▸ hws.done_le_frontier,
    fun _ h => absurd hcs_val h, fun _ h => absurd hcs_val h,
    fun _ h => absurd hcs_val h, fun _ h => absurd hcs_val h,
    fun _ h => absurd hcs_val h⟩ ?_
  -- Write the final buffered value of the cycle and return to scan mode at `k + 1`
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, ite_eq_right hm0, ite_eq_left hcs_val, ← hpe_eq, ha.w_eq]
  unfold cycleWriteProg at hwrite_ft
  rw [ha.w_eq] at hwrite_ft
  rw [← bind_assoc]
  refine (hwrite_ft.call (c₂ := 0) subset_rfl fun _ t₃ hpost _ => ?_).mono
    (c' := 8 + cR + cW) (by omega) fun _ _ h => h
  exact .pure (cycleStep_mode1_close_inv hg st hI hguard hm1 hstk_eq hpend0 hnc
    hcs hsp hcl hpost)

private theorem cycleStep_mode1_step_inv {t t' : Memory.State}
    (hg : ValPermGraph a.len nF pF)
    (st : CycleState) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm1 : st.mode = 1)
    {startFin pendingFin curFin nxtFin : Fin a.len}
    (hst_eq : startFin.val = st.start) (hstk_eq : startFin.val = st.k)
    (hpend0 : readPacked a.doneBase 1 w t.mem pendingFin.val = 0)
    (hcur0 : readPacked a.doneBase 1 w t.mem curFin.val = 0)
    (hnc : nF pendingFin = some curFin) (hnn : nF curFin = some nxtFin)
    (hcur_ne_pend : curFin ≠ pendingFin) (hcur_oV : oV curFin t = oV curFin s₀)
    (hsp : startFin ≠ pendingFin → readPacked a.doneBase 1 w t.mem startFin.val = 1 ∧
      ∃ p : Fin a.len, nF p = some pendingFin ∧ readPacked a.doneBase 1 w t.mem p.val = 1)
    (hcl : ∀ i j : Fin a.len, nF i = some j →
      (readPacked a.doneBase 1 w t.mem i.val = 1 →
        j = pendingFin ∨ readPacked a.doneBase 1 w t.mem j.val = 1) ∧
      (readPacked a.doneBase 1 w t.mem j.val = 1 →
        j = startFin ∨ readPacked a.doneBase 1 w t.mem i.val = 1))
    (hpost : CycleWritePost w a s₀ t t' sR Inv oV nV pendingFin curFin) :
    CycleInv w a nF pF s₀ sR Inv oV nV ⟨1, st.k, st.start, curFin.val, nxtFin.val, oV curFin t⟩
      t' ∧
    cycleRank a w ⟨1, st.k, st.start, curFin.val, nxtFin.val, oV curFin t⟩ t' <
      cycleRank a w st t := by
  have hsum_drop := undone_sum_drop_step pendingFin hpend0 hpost.done_eq
  have hpos := cycle_rank_pos (st := st) curFin hcur0
  obtain ⟨hstart_done', hdone_mono, harc⟩ := cycle_done_arc_step hg hnc hsp hcl hpost.done_eq
  refine ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod, le_rfl, hguard.le,
    fun i hi => hdone_mono i (hI.sinks_done i hi), hpost.nV_done,
    fun i hne hi0 => hpost.oV_undone i (fun h => (hne rfl) (by simp [h])) hi0,
    fun i hi => hdone_mono i (hI.lt_k_done i hi), fun h => by simp at h,
    fun _ => ⟨hguard, startFin, curFin, nxtFin, hst_eq, hstk_eq, rfl,
      by simp, by simp [hpost.done_eq curFin, hcur_ne_pend, hcur0], hnn, hcur_oV,
      fun _ => ⟨hstart_done', pendingFin, hnc, by simp [hpost.done_eq pendingFin]⟩, harc⟩⟩, ?_⟩
  dsimp only [cycleRank]
  simp only [hm1, ↓reduceIte]
  omega

private theorem cycleStep_mode1_step_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) (hcs_val : st.cur ≠ st.start) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  -- Extract active cycle nodes and establish that `curFin` is undone and distinct from `pendingFin`
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  obtain ⟨_, startFin, pendingFin, curFin, hst_eq, hstk_eq, hpe_eq, hcu_eq, hpend0, hnc, hsaved,
    hsp, hcl⟩ := hI.mode1 hm1
  have hcs : curFin ≠ startFin := fun h => hcs_val (hcu_eq ▸ hst_eq ▸ congrArg Fin.val h)
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hcur0 : readPacked a.doneBase 1 w t.mem curFin.val = 0 := by
    by_contra hne
    have hlt := readPacked_lt a.doneBase 1 w t.mem curFin.val
    rcases (hcl pendingFin curFin hnc).2 (by omega) with heq | hp1 <;> [exact hcs heq; omega]
  have hcur_ne_pend : curFin ≠ pendingFin := fun hcp => by
    obtain ⟨_, p, hnp, hp1⟩ := hsp (fun h => hcs (hcp ▸ h.symm))
    have hp_eq := hg.next_inj hnc (hcp ▸ hnp)
    subst hp_eq
    omega
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t curFin hI.inv hI.wf
  obtain ⟨r₁, t₁, hr₁, ht₁, hr_eq, _, hr_val, ht₁_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  have ht₁' : (Memory.spec 0).clientState t (rO (env, curFin.val)) = t := ht₁.trans ht₁_eq
  subst t₁
  have hcur_oV : oV curFin t = oV curFin s₀ :=
    hI.oV_undone curFin (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hcur_ne_pend) hcur0
  obtain ⟨hws, hwrite_ft⟩ := cycle_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod hI.nV_done
    (pending := pendingFin) (cur := curFin)
    (fun i hne => hI.oV_undone i (fun _ => hpe_eq ▸ Fin.val_ne_of_ne hne))
    hnc st.saved hsaved
  obtain ⟨nxtFin, hnn⟩ : ∃ nxtFin, nF curFin = some nxtFin := by
    cases h : nF curFin with
    | none => exact absurd (hI.sinks_done curFin h) (by omega)
    | some c => exact ⟨c, rfl⟩
  refine cycleStep_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, fun h => absurd h hm0, fun h => absurd h hm0,
    fun h _ => absurd h hm0, fun h _ => absurd h hm0, fun _ => hpe_eq ▸ pendingFin.isLt,
    fun _ h => absurd h hcs_val, fun _ h => absurd h hcs_val,
    fun _ _ => hcu_eq ▸ curFin.isLt, fun _ _ => hcu_eq ▸ hrS,
    fun _ _ => by
      rw [← hcu_eq, ← hpe_eq, ht₁']
      exact hws.write_safe,
    fun _ _ => by
      rw [← hcu_eq, ← hpe_eq, ht₁']
      exact hws.done_le_frontier,
    fun _ _ => by
      rw [← hcu_eq, ← hpe_eq, ht₁']
      exact hws.next_le_frontier⟩ ?_
  -- Read `curFin`, write `pendingFin`, mark `done`, and read `next[curFin]`
  unfold cycleStepProg
  dsimp only
  rw [pure_bind, ite_eq_right hm0, ite_eq_right hcs_val, ← hcu_eq, ← hpe_eq, ha.w_eq]
  refine (Memory.FramedTriple.call_eq hr_spec (Set.empty_subset _) (c₂ := cW + 6) ?_).mono
    (by omega) fun _ _ h => h
  unfold cycleWriteProg at hwrite_ft
  rw [ha.w_eq] at hwrite_ft
  rw [← bind_assoc]
  refine hwrite_ft.call (c₂ := 2) subset_rfl fun _ t' hpost _ => ?_
  have ha_t' := ha.of_modifies hs.disj_arr hpost.fr hpost.mod
  have hr_nx := framedTriple_readPacked0 ha.w_pos curFin.isLt ha_t'.nextBase_add_le
  have hnx_cur : readPacked a.nextBase a.ptrBits w t'.mem curFin.val = nxtFin.val + 1 := by
    simpa [hnn] using ha_t'.next_enc curFin
  have hnx_ne : nxtFin.val + 1 ≠ 0 := Nat.succ_ne_zero _
  framed_walk [hnx_cur, hnx_ne, Nat.add_sub_cancel]
  exact cycleStep_mode1_step_inv hg st hI hguard hm1 hst_eq hstk_eq
    hpend0 hcur0 hnc hnn hcur_ne_pend hcur_oV hsp hcl hpost

private theorem cycleStep_mode1_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st :=
  if hcs_val : st.cur = st.start then
    cycleStep_mode1_close_spec ha hg horig hs st t hI hguard hm0 hcs_val
  else
    cycleStep_mode1_step_spec ha hg horig hs st t hI hguard hm0 hcs_val

private theorem cycleStep_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : CycleState) (t : Memory.State) (hI : CycleInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) :
    CycleStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st :=
  if hm0 : st.mode = 0 then
    cycleStep_mode0_spec ha hs st t hI hguard hm0
  else
    cycleStep_mode1_spec ha hg horig hs st t hI hguard hm0

private theorem twoPass_cycPhase_spec {s₂ : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hopen : OpenPhasePost w a nF s₀ s₂ sR Inv oV nV) :
    whileSafe (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
      (CycleStepSafe rS wS rO wN) w (a, env) (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂ ∧
    Memory.FramedTriple w s₂ (cyclePhaseProg rO wN (a, env)) ((8 + cR + cW) * (3 * a.len))
      (a.doneReg ∪ sR) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧ Inv t ∧
        ∀ i, nV i t = oV i s₀ := by
  -- Initialize `CycleInv` from Pass 1's `OpenPhasePost` and bound initial rank
  have hcyc_inv0 : CycleInv w a nF pF s₀ sR Inv oV nV ⟨0, 0, 0, 0, 0, 0⟩ s₂ :=
    ⟨hopen.fr, hopen.wf, hopen.inv, hopen.mod, Nat.zero_le 1, Nat.zero_le _,
      hopen.sinks_done, hopen.nV_done, fun i _ hi0 => hopen.oV_undone i hi0,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ => hopen.edge_done_iff,
      fun h => by simp at h⟩
  have hcyc_rank0 : cycleRank a w ⟨0, 0, 0, 0, 0, 0⟩ s₂ ≤ 3 * a.len := by
    have hsum : ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w s₂.mem i.val) ≤ a.len :=
      (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans (by simp)
    dsimp only [cycleRank]
    omega
  -- Apply the potential-bounded loop specification to `cyclePhaseProg`
  obtain ⟨hsafe_cyc, hv_cyc, hstop_cyc, hI_cyc, hmod_cyc, hcost_cyc⟩ :=
    boundedWhile_potential_spec (fun d st => st.k < d.1.len)
      (cycleStepProg rO wN) (CycleStepSafe rS wS rO wN) w (a, env) (8 + cR + cW)
      (CycleInv w a nF pF s₀ sR Inv oV nV) (cycleRank a w) (fun _ _ => 0) (a.doneReg ∪ sR)
      (fun st t _ hr0 => by
        dsimp only [cycleRank] at hr0
        have h_ite : (if st.mode = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        by_contra hlt
        dsimp only at hlt
        omega)
      (fun st t hI hguard => by
        obtain ⟨hs', hv', hc', hm', hI', hdrop⟩ := cycleStep_spec ha hg horig hs st t hI hguard
        exact ⟨hs', hv', by omega, hm', hI', hdrop⟩)
      (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂ hcyc_inv0 hcyc_rank0
  dsimp only [cyclePhaseProg]
  set p_cyc := boundedWhile (fun d st => st.k < d.1.len) (cycleStepProg rO wN)
    (a, env) (3 * a.len) ⟨0, 0, 0, 0, 0, 0⟩
  have hk_cyc : ((Memory.spec 0).clientResult s₂ p_cyc).k = a.len := by
    dsimp only at hstop_cyc
    have hk_le := hI_cyc.k_le
    omega
  refine ⟨hsafe_cyc, framedTriple_iff_realization.mpr ⟨hv_cyc, ?_, hmod_cyc,
    ⟨hI_cyc.fr, hI_cyc.wf⟩, hI_cyc.inv,
    fun i => hI_cyc.nV_done i (hI_cyc.lt_k_done i (by
      rw [hk_cyc]
      exact i.isLt))⟩⟩
  calc memoryCost p_cyc s₂
      ≤ (8 + cR + cW) * cycleRank a w ⟨0, 0, 0, 0, 0, 0⟩ s₂ := by
        simpa only [Nat.add_zero, Nat.zero_add] using hcost_cyc
    _ ≤ (8 + cR + cW) * (3 * a.len) := Nat.mul_le_mul_left _ hcyc_rank0

end CycleStepLemmas

end CycleInternals

/-- Framed correctness-and-cost triple for `twoPassValPermProg` and precondition witness. -/
theorem twoPassValPermProg_framedTriple {w cR cW : ℕ} {s₀ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)}
    (hwf : Memory.WellFormed w s₀) (ha : ValPermArraysValid w a nF pF s₀)
    (hg : ValPermGraph a.len nF pF) {env : Env} {sR : Set ℕ} {Inv : Memory.State → Prop}
    {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (hinv : Inv s₀) (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW) :
    TwoPassValPermPre rO wN rS wS w (a, env) s₀ ∧
    Memory.FramedTriple w s₀ (twoPassValPermProg rO wN (a, env))
      (a.doneWords + 5 * a.len * (cR + cW) + 44 * a.len) (a.doneReg ∪ sR) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧ Inv t ∧
        ∀ i, nV i t = oV i s₀ := by
  -- Phase 0: zero-fill the `done` bitmap
  have hfill := fillConstProg_spec hwf (Nat.two_pow_pos w) (by fits [ha.doneBase_add_le])
    ha.doneBase_add_le
  obtain ⟨r₁, s₁, hr₁, hs₁, hfill_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ :=
    Memory.FramedTriple.exists_eq hfill
  -- Phase 1 & Phase 2: compose open-path resolution and cycle resolution
  obtain ⟨hsafe_open, hft_open, hopen_post⟩ :=
    openPhase_spec ha hg hinv horig hs hfr₁ hwf₁ hmod₁ hzero₁
  obtain ⟨hsafe_cyc, hft_cyc⟩ := twoPass_cycPhase_spec ha hg horig hs hopen_post
  refine ⟨⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha.doneBase_add_le,
    hs₁ ▸ hsafe_open, hs₁ ▸ hsafe_cyc⟩, ?_⟩
  rw [twoPassValPermProg_eq]
  have hfill_ft : Memory.FramedTriple w s₀ (fillConstProg a.doneBase 0 a.doneWords)
      a.doneWords (a.doneReg ∪ sR) fun r t => r = () ∧ t = s₁ :=
    hfill_eq.weaken (fun x hx => Or.inl (by simpa [ValPermArrays.doneReg] using hx))
      fun _ t ⟨_, ht⟩ _ => ⟨rfl, ht⟩
  have hcost_le : a.doneWords + ((10 + cR + cW) * (2 * a.len) + (8 + cR + cW) * (3 * a.len)) ≤
      a.doneWords + 5 * a.len * (cR + cW) + 44 * a.len := by nlinarith
  refine Memory.FramedTriple.mono (c := a.doneWords +
      ((10 + cR + cW) * (2 * a.len) + (8 + cR + cW) * (3 * a.len))) ?_ hcost_le fun _ _ => id
  obtain ⟨_, _, _, _, hcyc_eq, _, hcyc_post⟩ := Memory.FramedTriple.exists_eq hft_cyc
  have hft_open' := hft_open.mono le_rfl fun r t h => h
  framed_walk [hs₁]
  exact hcyc_post

end Cslib.DataStructure.Dictionary.WordRAM

end
