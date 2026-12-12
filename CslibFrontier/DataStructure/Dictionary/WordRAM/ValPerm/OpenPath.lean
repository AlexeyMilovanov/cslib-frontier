/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Pass 1 of Two-Pass Value Permutation: Open-Path Resolution

Certifies `ValPerm.openPhaseProg`, the first loop of `twoPassValPermProg`. Starting from a cleared
`done` bitmap, Pass 1 scans slots `k = 0, …, len - 1` for undone sinks (`next[k] = none`),
relocates each sink's value, and walks backward along `prev` pointers until reaching the head of
each open path.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.OpenPhasePost`: `Prop`-valued post-state
  structure established when Pass 1 finishes (all sinks are marked done and `done` is invariant
  along every `next` edge, leaving only disjoint cycles undone).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.openPhase_spec`: loop safety, framed cost bound
  `(10 + cR + cW) * (2 * a.len)`, and `OpenPhasePost` for `ValPerm.openPhaseProg`.

## Implementation notes

* **Potential function:** `openRank st t = (a.len - st.k) + ∑ i, (1 - done[i]) ≤ 2 * a.len`.
  Every scan skip increments `st.k` by `1`, and every sink/backward-walk step marks an undone slot
  `done[u] := 1` (dropping the undone sum by `1` while not decreasing `st.k`).
* **Decoupling from Pass 2:** `OpenPhasePost` captures the exact interface between Pass 1 and
  Pass 2 without mentioning `CycleState` or `CycleInv`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ValPerm

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Post-state invariants established upon completion of Pass 1 (`openPhaseProg`). -/
structure OpenPhasePost (w : ℕ) (a : ValPermArrays)
    (nF : Fin a.len → Option (Fin a.len)) (s₀ s₂ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ) : Prop where
  /-- Frontier is unchanged from `s₀`. -/
  fr : s₂.frontier = s₀.frontier
  /-- Post-state is well-formed at word width `w`. -/
  wf : Memory.WellFormed w s₂
  /-- Caller slot invariant holds at `s₂`. -/
  inv : Inv s₂
  /-- Memory modifications stay inside `a.doneReg ∪ sR`. -/
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ s₂
  /-- Every sink (`nF i = none`) has been resolved and marked done. -/
  sinks_done : ∀ i : Fin a.len, nF i = none → readPacked a.doneBase 1 w s₂.mem i.val = 1
  /-- Every done slot holds its original value in `nV`. -/
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w s₂.mem i.val = 1 → nV i s₂ = oV i s₀
  /-- Every undone slot still holds its original value in `oV`. -/
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w s₂.mem i.val = 0 → oV i s₂ = oV i s₀
  /-- `done` is constant along every edge `nF i = some j`, leaving only disjoint cycles undone. -/
  edge_done_iff : ∀ i j : Fin a.len, nF i = some j →
    (readPacked a.doneBase 1 w s₂.mem i.val = 1 ↔ readPacked a.doneBase 1 w s₂.mem j.val = 1)

section OpenPathInternals

private structure OpenInv (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : OpenPathState) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  inv : Inv t
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t
  mode_le : st.mode ≤ 1
  k_le : st.k ≤ a.len
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀
  fwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1
  bwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t.mem j.val = 1 →
    readPacked a.doneBase 1 w t.mem i.val = 1 ∨ (st.mode = 1 ∧ i.val = st.cur)
  sinks : ∀ i : Fin a.len, nF i = none → i.val < st.k →
    readPacked a.doneBase 1 w t.mem i.val = 1
  mode1 : st.mode = 1 → st.k < a.len ∧ ∃ curFin : Fin a.len, curFin.val = st.cur ∧
    readPacked a.doneBase 1 w t.mem curFin.val = 0 ∧
    (∃ succ : Fin a.len, nF curFin = some succ ∧ readPacked a.doneBase 1 w t.mem succ.val = 1) ∧
    ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → readPacked a.doneBase 1 w t.mem i.val = 1

private def openRank (a : ValPermArrays) (w : ℕ) (st : OpenPathState) (t : Memory.State) : ℕ :=
  (a.len - st.k) + ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w t.mem i.val)

private def openPathNextState (st : OpenPathState) (pv : ℕ) : OpenPathState :=
  if pv = 0 then ⟨0, st.k + 1, 0⟩ else ⟨1, st.k, pv - 1⟩

private def openPathSlotProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (a : ValPermArrays) (env : Env) (idx : ℕ) :
    Memory.Prog ℕ := do
  let v ← rO (env, idx)
  wN ((env, idx), v)
  writePackedGenProg ((((a.doneBase, 0), (1, a.w)), idx), 1)
  readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), idx)

private structure OpenPathWritePost (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ t t' : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (u : Fin a.len) (pv : ℕ) : Prop where
  fr : t'.frontier = s₀.frontier
  wf : Memory.WellFormed w t'
  inv : Inv t'
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t'
  pv_eq : pv = (pF u).elim 0 (·.val + 1)
  done_eq : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val =
    if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val
  nV_done : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 1 → nV i t' = oV i s₀
  oV_undone : ∀ i : Fin a.len, readPacked a.doneBase 1 w t'.mem i.val = 0 → oV i t' = oV i s₀
  fwd : ∀ i j : Fin a.len, nF i = some j →
    readPacked a.doneBase 1 w t'.mem i.val = 1 → readPacked a.doneBase 1 w t'.mem j.val = 1

private def OpenPathStepPost {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop) (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w cR cW : ℕ) (a : ValPermArrays) (env : Env)
    (nF pF : Fin a.len → Option (Fin a.len)) (s₀ t : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ)
    (st : OpenPathState) : Prop :=
  OpenPathStepSafe rS wS rO wN w ((a, env), st) t ∧
  (Memory.spec w).ValidHistory t
    ((Memory.spec w).clientHistory t (openPathStepProg rO wN ((a, env), st))) ∧
  memoryCost (openPathStepProg rO wN ((a, env), st)) t ≤ 10 + cR + cW ∧
  Memory.Modifies (a.doneReg ∪ sR) t
    ((Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))) ∧
  OpenInv w a nF pF s₀ sR Inv oV nV
    ((Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st)))
    ((Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))) ∧
  openRank a w ((Memory.spec 0).clientResult t (openPathStepProg rO wN ((a, env), st)))
      ((Memory.spec 0).clientState t (openPathStepProg rO wN ((a, env), st))) <
    openRank a w st t

section StepLemmas

variable {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
  {nF pF : Fin a.len → Option (Fin a.len)} {s₀ : Memory.State} {sR : Set ℕ}
  {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
  {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
  {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}

private theorem openPath_write_done_post {t t₂ t₃ : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀)
    (u : Fin a.len) (hvo : oV u t = oV u s₀)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hoV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hfwd : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hdone₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val)
    (hnVu : nV u t₂ = oV u t) (hnVo : ∀ j ≠ u, nV j t₂ = nV j t)
    (hoVo : ∀ j, nF u ≠ some j → oV j t₂ = oV j t)
    (ht₃ : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem u.val 1, t₂.frontier⟩)
    (hoV_pres : ∀ i, oV i t₃ = oV i t₂) (hnV_pres : ∀ i, nV i t₃ = nV i t₂) :
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 0 → oV i t₃ = oV i s₀) ∧
    (∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t₃.mem i.val = 1 → readPacked a.doneBase 1 w t₃.mem j.val = 1) := by
  obtain ⟨hdone₃, hnV₃⟩ :=
    done_write_post ha.w_pos hnV hdone₂ u (hnVu.trans hvo) hnVo ht₃ hnV_pres
  refine ⟨hdone₃, hnV₃, fun i hi => ?_, fun i j hij hi => ?_⟩
  · -- Undone slots cannot be `u` or `nF u` (since `nF u`, if any, is already done)
    rw [hoV_pres i]
    rw [hdone₃ i] at hi
    have hne : i ≠ u := fun h => by simp [h] at hi
    simp only [hne, ↓reduceIte] at hi
    have hnf_ne : nF u ≠ some i := fun h => absurd (hsucc i h) (by omega)
    rw [hoVo i hnf_ne, hoV i hi]
  · -- Forward closure of `done` is preserved because `nF u` is already done
    rw [hdone₃ i] at hi
    rw [hdone₃ j]
    by_cases heqi : i = u
    · rw [heqi] at hij
      have hj := hsucc j hij
      by_cases heqj : j = u <;> simp [heqj, hj]
    · simp only [heqi, ↓reduceIte] at hi
      have hj := hfwd i j hij hi
      by_cases heqj : j = u <;> simp [heqj, hj]

private theorem openPath_write_step {t : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t) (hinv : Inv t)
    (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hoV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 0 → oV i t = oV i s₀)
    (hfwd : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem j.val = 1)
    (u : Fin a.len) (hu0 : readPacked a.doneBase 1 w t.mem u.val = 0)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1) :
    OpenPathSlotSafe rS wS rO wN w a env u.val t ∧
    Memory.FramedTriple w t (openPathSlotProg rO wN a env u.val) (cR + cW + 6) (a.doneReg ∪ sR)
      fun pv t' => OpenPathWritePost w a nF pF s₀ t t' sR Inv oV nV u pv := by
  -- Extract valid array bounds at `t` and instantiate the read/write/mark-done specs
  have ha_t := ha.of_modifies hs.disj_arr ht_fr hmod
  obtain ⟨hrS, hr_spec⟩ := hs.read_spec t u hinv hwt
  obtain ⟨r₁, t₁, hr₁, ht₁, _, _, hr_val, ht₁_eq⟩ := Memory.FramedTriple.exists_eq hr_spec
  have ht₁' : (Memory.spec 0).clientState t (rO (env, u.val)) = t := ht₁.trans ht₁_eq
  subst t₁
  have hvo : oV u t = oV u s₀ := hoV u hu0
  obtain ⟨hwS, hw_spec⟩ := hs.write_spec t u (oV u t) hinv hwt (hvo ▸ horig u)
  obtain ⟨r₂, t₂, _, ht₂, hw_eq, hmod₂, ⟨ht₂fr, hwt₂⟩, hinv₂, hnVu, hnVo, hoVo⟩ :=
    Memory.FramedTriple.exists_eq hw_spec
  have ht₂_fr₀ : t₂.frontier = s₀.frontier := ht₂fr.trans ht_fr
  obtain ⟨t₃, hmd⟩ := markDone_spec ha hs ht_fr hmod hmod₂ ht₂fr hwt₂ hinv₂ u
  have hrp_spec := (framedTriple_readPacked0 (base := a.prevBase) (k := a.ptrBits)
    (s := t₃) (N := a.len) (idx := u.val) ha.w_pos u.isLt
    (hmd.frontier_eq ▸ ht₂fr ▸ ha_t.prevBase_add_le))
  have ha_t₃ := ha.of_modifies hs.disj_arr (hmd.frontier_eq.trans ht₂_fr₀) hmd.mod
  obtain ⟨hdone₃, hnV₃, hoV₃, hfwd₃⟩ := openPath_write_done_post ha u hvo hnV hoV hfwd hsucc
    hmd.done_pres_t₂ hnVu hnVo hoVo hmd.state_eq hmd.oV_eq hmd.nV_eq
  -- Discharge `OpenPathSlotSafe`, then chain the four framed triples
  refine ⟨⟨hrS, ?_, ?_, ?_⟩, ?_⟩
  · rw [ht₁', hr₁, hr_val]
    exact hwS
  · rw [ht₁', hr₁, hr_val, ht₂, ht₂fr]
    exact ha.doneWords_eq ▸ ha_t.doneBase_add_le
  · rw [ht₁', hr₁, hr_val, ht₂, ht₂fr]
    exact ha_t.prevBase_add_le
  have hr_ft := hr_spec
  have hw_eq' : Memory.FramedTriple w t (wN ((env, u.val), oV u t)) cW (a.doneReg ∪ sR)
      fun r t' => r = () ∧ t' = t₂ :=
    (hw_eq.frame_mono Set.subset_union_right).mono le_rfl fun _ _ h => ⟨rfl, h.2⟩
  have hwd_ft := hmd.writeDone_ft.frame_mono (S' := a.doneReg ∪ sR) Set.subset_union_left
  unfold openPathSlotProg
  rw [ha.w_eq]
  framed_walk
  exact ⟨hmd.frontier_eq.trans ht₂_fr₀, hmd.wf, hmd.inv, hmd.mod,
    ha_t₃.prev_enc u, hdone₃, hnV₃, hoV₃, hfwd₃⟩

private theorem openPath_advance_openInv {t t₃ : Memory.State}
    (hg : ValPermGraph a.len nF pF)
    (st : OpenPathState) (hguard : st.k < a.len) (u : Fin a.len)
    (hu0 : readPacked a.doneBase 1 w t.mem u.val = 0)
    (hsucc : ∀ j, nF u = some j → readPacked a.doneBase 1 w t.mem j.val = 1)
    (hbwd_u : ∀ i j : Fin a.len, nF i = some j →
      readPacked a.doneBase 1 w t.mem j.val = 1 →
      readPacked a.doneBase 1 w t.mem i.val = 1 ∨ i = u)
    (hfwd_t : ∀ i : Fin a.len, nF i = some u →
      readPacked a.doneBase 1 w t.mem i.val = 1 → readPacked a.doneBase 1 w t.mem u.val = 1)
    (hsinks_u : ∀ i : Fin a.len, nF i = none → i.val ≤ st.k → i ≠ u →
      readPacked a.doneBase 1 w t.mem i.val = 1)
    {pv : ℕ} (hpost : OpenPathWritePost w a nF pF s₀ t t₃ sR Inv oV nV u pv) :
    OpenInv w a nF pF s₀ sR Inv oV nV (openPathNextState st pv) t₃ ∧
    openRank a w (openPathNextState st pv) t₃ < openRank a w st t := by
  have hsum_drop := undone_sum_drop_step u hu0 hpost.done_eq
  have hsinks_le : ∀ i : Fin a.len, nF i = none → i.val ≤ st.k →
      readPacked a.doneBase 1 w t₃.mem i.val = 1 := fun i hi hle => by
    rw [hpost.done_eq i]
    by_cases hiu : i = u
    · simp [hiu]
    · simp only [hiu, ↓reduceIte]
      exact hsinks_u i hi hle hiu
  have hbwd_ne : ∀ i j : Fin a.len, j ≠ u → nF i = some j →
      readPacked a.doneBase 1 w t₃.mem j.val = 1 →
      readPacked a.doneBase 1 w t₃.mem i.val = 1 := fun i j hju hij hj => by
    simp only [hpost.done_eq j, hju, ↓reduceIte] at hj
    rw [hpost.done_eq i]
    rcases hbwd_u i j hij hj with hi1 | rfl
    · by_cases hiu : i = u <;> simp [hiu, hi1]
    · simp
  cases hp_eq : pF u with
  | none =>
    have hpv_zero : pv = 0 := by simpa [hp_eq] using hpost.pv_eq
    have hnext : openPathNextState st pv = ⟨0, st.k + 1, 0⟩ := by
      simp [openPathNextState, hpv_zero]
    rw [hnext]
    refine ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod, Nat.zero_le 1, hguard, hpost.nV_done,
      hpost.oV_undone, hpost.fwd, fun i j hij hj => ?_,
      fun i hi hlt => hsinks_le i hi (Nat.lt_succ_iff.mp hlt), fun h => by simp at h⟩, by
      dsimp only [openRank]
      omega⟩
    by_cases hju : j = u
    · cases hp_eq ▸ (hg.next_iff_prev i u).mp (hju ▸ hij)
    · exact Or.inl (hbwd_ne i j hju hij hj)
  | some prevFin =>
    have hpv_val : pv = prevFin.val + 1 := by simpa [hp_eq] using hpost.pv_eq
    have hnext : openPathNextState st pv = ⟨1, st.k, prevFin.val⟩ := by
      simp [openPathNextState, hpv_val]
    rw [hnext]
    have hn_prev : nF prevFin = some u := (hg.next_iff_prev prevFin u).mpr hp_eq
    have hprev_ne : prevFin ≠ u := fun h => absurd (hsucc u (h ▸ hn_prev)) (by omega)
    have hprev0 : readPacked a.doneBase 1 w t.mem prevFin.val = 0 := by
      have hlt := readPacked_lt a.doneBase 1 w t.mem prevFin.val
      by_contra hne
      have hu1 := hfwd_t prevFin hn_prev (by omega)
      omega
    refine ⟨⟨hpost.fr, hpost.wf, hpost.inv, hpost.mod, le_rfl, hguard.le, hpost.nV_done,
      hpost.oV_undone, hpost.fwd, fun i j hij hj => ?_,
      fun i hi hlt => hsinks_le i hi (Nat.le_of_lt hlt),
      fun _ => ⟨hguard, prevFin, rfl, by simp [hpost.done_eq prevFin, hprev_ne, hprev0],
        ⟨u, hn_prev, by simp [hpost.done_eq u]⟩, hsinks_le⟩⟩, by
      dsimp only [openRank]
      omega⟩
    by_cases hju : j = u
    · right
      exact ⟨rfl, congrArg Fin.val (hg.next_inj (hju ▸ hij) hn_prev)⟩
    · exact Or.inl (hbwd_ne i j hju hij hj)

private theorem openPath_finish {t : Memory.State} {st : OpenPathState}
    (hsafe : OpenPathStepSafe rS wS rO wN w ((a, env), st) t)
    (hft : Memory.FramedTriple w t (openPathStepProg rO wN ((a, env), st)) (10 + cR + cW)
      (a.doneReg ∪ sR) fun st' t' => OpenInv w a nF pF s₀ sR Inv oV nV st' t' ∧
        openRank a w st' t' < openRank a w st t) :
    OpenPathStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have ⟨hv_h, hc_le, hm_h, hp_h⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hsafe, hv_h, hc_le, hm_h, hp_h⟩

private theorem openPathSlotProg_bind {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (a : ValPermArrays) (env : Env) (idx : ℕ)
    (k : ℕ → Memory.Prog OpenPathState) :
    (do
      let v ← rO (env, idx)
      wN ((env, idx), v)
      writePackedGenProg ((((a.doneBase, 0), (1, a.w)), idx), 1)
      let pv ← readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), idx)
      k pv) = (openPathSlotProg rO wN a env idx >>= k) := by
  unfold openPathSlotProg
  simp only [bind_assoc]

private theorem openPath_mode0_sink_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hdk : readPacked a.doneBase 1 w t.mem st.k = 0)
    (hnk : readPacked a.nextBase a.ptrBits w t.mem st.k = 0) :
    OpenPathStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  -- Establish sink status (`nF kFin = none`) and build the slot relocation step
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  let kFin : Fin a.len := ⟨st.k, hguard⟩
  have hnk_none : nF kFin = none := by
    have hke : readPacked a.nextBase a.ptrBits w t.mem st.k = (nF kFin).elim 0 (·.val + 1) :=
      ha_t.next_enc kFin
    rw [hnk] at hke
    cases h : nF kFin with
    | none => rfl
    | some j => simp [h] at hke
  obtain ⟨hslot_safe, hslot_ft⟩ := openPath_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod
    hI.nV_done hI.oV_undone hI.fwd kFin hdk (fun j hj => by cases hnk_none ▸ hj)
  have hd_t := framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
    (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  have hn_t := framedTriple_readPacked0 (base := a.nextBase) (k := a.ptrBits) ha.w_pos hguard
    ha_t.nextBase_add_le
  refine openPath_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, ha.doneWords_eq ▸ ha_t.doneBase_add_le, fun _ => hguard,
    fun _ _ => ha_t.nextBase_add_le, fun _ _ _ => hslot_safe,
    fun h => absurd hm0 h, fun h => absurd hm0 h⟩ ?_
  -- Step through `openPathStepProg` in mode 0 on an undone sink
  obtain ⟨r₃, t₃, _, _, hslot_eq, _, hpost⟩ := Memory.FramedTriple.exists_eq hslot_ft
  dsimp only [kFin] at hslot_eq
  have hres := openPath_advance_openInv hg st hguard kFin hdk
    (fun j hj => by cases hnk_none ▸ hj)
    (fun i j hij hj => by
      rcases hI.bwd i j hij hj with hi1 | ⟨hm1, _⟩
      · exact Or.inl hi1
      · omega)
    (fun i hij hi => hI.fwd i kFin hij hi)
    (fun i hi hle hne => hI.sinks i hi (Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)))
    hpost
  unfold openPathStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, openPathSlotProg_bind, ha.w_eq]
  framed_walk [hdk, hnk]
  · simpa [openPathNextState, *] using hres
  · simpa [openPathNextState, *] using hres

private theorem openPath_mode0_skip_spec
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode = 0)
    (hskip : readPacked a.doneBase 1 w t.mem st.k ≠ 0 ∨
      readPacked a.nextBase a.ptrBits w t.mem st.k ≠ 0) :
    OpenPathStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hd_t := framedTriple_readPacked0 (base := a.doneBase) (k := 1) ha.w_pos hguard
    (ha.doneWords_eq ▸ ha_t.doneBase_add_le)
  have hn_t := framedTriple_readPacked0 (base := a.nextBase) (k := a.ptrBits) ha.w_pos hguard
    ha_t.nextBase_add_le
  refine openPath_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, ha.doneWords_eq ▸ ha_t.doneBase_add_le, fun _ => hguard,
    fun _ _ => ha_t.nextBase_add_le,
    fun _ hdk hnk => absurd hnk (hskip.resolve_left (not_not.mpr hdk)),
    fun h => absurd hm0 h, fun h => absurd hm0 h⟩ ?_
  -- Step through `openPathStepProg`: skip `st.k` because it is either done or non-sink
  have hinv_skip : OpenInv w a nF pF s₀ sR Inv oV nV ⟨0, st.k + 1, 0⟩ t ∧
      openRank a w ⟨0, st.k + 1, 0⟩ t < openRank a w st t := by
    refine ⟨⟨hI.fr, hI.wf, hI.inv, hI.mod, Nat.zero_le 1, hguard,
      hI.nV_done, hI.oV_undone, hI.fwd,
      fun i j hij hj => Or.inl ((hI.bwd i j hij hj).resolve_right (by simp [hm0])),
      fun i hi hlt => ?_, fun h => by simp at h⟩, by
        dsimp only [openRank]
        omega⟩
    by_cases hik : i.val = st.k
    · rcases hskip with hdk | hnk
      · have hlt := readPacked_lt a.doneBase 1 w t.mem st.k
        rw [← hik] at hdk hlt
        omega
      · exfalso
        have hne_enc := ha_t.next_enc i
        rw [hi, hik] at hne_enc
        exact hnk hne_enc
    · exact hI.sinks i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hik)
  unfold openPathStepProg
  dsimp only
  rw [pure_bind, hm0, ite_eq_left rfl, ha.w_eq]
  by_cases hdk : readPacked a.doneBase 1 w t.mem st.k = 0
  · have hnk := hskip.resolve_left (not_not.mpr hdk)
    framed_walk [hdk, hnk]
    exact hinv_skip
  · framed_walk [hdk]
    exact hinv_skip

private theorem openPath_mode1_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) (hm0 : st.mode ≠ 0) :
    OpenPathStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  -- Extract the active mode-1 backward-walk slot `curFin` and its already-done successor
  have ha_t := ha.of_modifies hs.disj_arr hI.fr hI.mod
  have hm1 : st.mode = 1 := Nat.le_antisymm hI.mode_le (Nat.pos_of_ne_zero hm0)
  obtain ⟨_, curFin, hcur_eq, hcur0, ⟨succ, hsucc_nF, hsucc_done⟩, hsinks_le⟩ := hI.mode1 hm1
  obtain ⟨hslot_safe, hslot_ft⟩ := openPath_write_step ha horig hs hI.fr hI.wf hI.inv hI.mod
    hI.nV_done hI.oV_undone hI.fwd curFin hcur0
    (fun j hj => Option.some.inj (hsucc_nF.symm.trans hj) ▸ hsucc_done)
  refine openPath_finish ⟨ha.w_eq, ha.w_pos, ha.ptrBits_le, ha.fits_len, ha_t.doneBase_add_le,
    ha.fits_len.of_le hguard, ha.doneWords_eq ▸ ha_t.doneBase_add_le,
    fun h => absurd h hm0, fun h => absurd h hm0, fun h => absurd h hm0,
    fun _ => hcur_eq ▸ curFin.isLt, fun _ => hcur_eq ▸ hslot_safe⟩ ?_
  -- Relocate `curFin`, mark it done, and either step to `pF curFin` or finish the chain
  unfold openPathStepProg
  dsimp only
  rw [pure_bind, ite_eq_right hm0, ← hcur_eq, openPathSlotProg_bind]
  refine (hslot_ft.call (c₂ := 0) subset_rfl fun r₃ t₃ hpost _ => ?_).mono
    (c' := 10 + cR + cW) (by omega) fun _ _ h => h
  have hres := openPath_advance_openInv hg st hguard curFin hcur0
    (fun j hj => Option.some.inj (hsucc_nF.symm.trans hj) ▸ hsucc_done)
    (fun i j hij hj => by
      rcases hI.bwd i j hij hj with hi1 | ⟨_, hic⟩
      · exact Or.inl hi1
      · exact Or.inr (Fin.ext (hic.trans hcur_eq.symm)))
    (fun i hij hi => hI.fwd i curFin hij hi)
    (fun i hi hle _ => hsinks_le i hi hle)
    hpost
  split_ifs with hr3
  · exact Memory.FramedTriple.pure (by simpa [openPathNextState, hr3] using hres)
  · exact Memory.FramedTriple.pure (by simpa [openPathNextState, hr3] using hres)

private theorem openPathStep_spec
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (horig : ∀ i, VOk (oV i s₀)) (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (st : OpenPathState) (t : Memory.State) (hI : OpenInv w a nF pF s₀ sR Inv oV nV st t)
    (hguard : st.k < a.len) :
    OpenPathStepPost rO wN rS wS w cR cW a env nF pF s₀ t sR Inv oV nV st := by
  by_cases hm0 : st.mode = 0
  · by_cases hdk : readPacked a.doneBase 1 w t.mem st.k = 0
    · by_cases hnk : readPacked a.nextBase a.ptrBits w t.mem st.k = 0
      · exact openPath_mode0_sink_spec ha hg horig hs st t hI hguard hm0 hdk hnk
      · exact openPath_mode0_skip_spec ha hs st t hI hguard hm0 (Or.inr hnk)
    · exact openPath_mode0_skip_spec ha hs st t hI hguard hm0 (Or.inl hdk)
  · exact openPath_mode1_spec ha hg horig hs st t hI hguard hm0

end StepLemmas

end OpenPathInternals

/-- Pass 1 correctness, safety, and cost specification starting after `done` is zeroed. -/
theorem openPhase_spec {w cR cW : ℕ} {s₀ s₁ : Memory.State}
    {Env : Type} {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)} {env : Env} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hg : ValPermGraph a.len nF pF)
    (hinv : Inv s₀) (horig : ∀ i, VOk (oV i s₀))
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : Memory.Modifies (Set.Ico a.doneBase (a.doneBase + a.doneWords)) s₀ s₁)
    (hzero₁ : ∀ k < a.doneWords, s₁.mem (a.doneBase + k) = 0) :
    whileSafe (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
      (OpenPathStepSafe rS wS rO wN) w (a, env) (2 * a.len) ⟨0, 0, 0⟩ s₁ ∧
    Memory.FramedTriple w s₁ (openPhaseProg rO wN (a, env)) ((10 + cR + cW) * (2 * a.len))
      (a.doneReg ∪ sR)
      (fun r t => r = (Memory.spec 0).clientResult s₁ (openPhaseProg rO wN (a, env)) ∧
        t = (Memory.spec 0).clientState s₁ (openPhaseProg rO wN (a, env))) ∧
    OpenPhasePost w a nF s₀ ((Memory.spec 0).clientState s₁ (openPhaseProg rO wN (a, env))) sR Inv
      oV nV := by
  -- Establish the initial Pass 1 invariant after zeroing `done`
  have hdone_zero : ∀ i : Fin a.len, readPacked a.doneBase 1 w s₁.mem i.val = 0 := fun i =>
    readPacked_eq_zero_of_zero_range ha.w_pos i.isLt fun x hx1 hx2 => by
      have hx_eq : a.doneBase + (x - a.doneBase) = x := Nat.add_sub_cancel' hx1
      rw [ha.doneWords_eq] at hzero₁
      exact hx_eq ▸ hzero₁ (x - a.doneBase) (by omega)
  obtain ⟨hinv₁, hoV₁, _⟩ := hs.done_pres s₀ s₁ hinv hwf₁ hfr₁
    (by simpa [ValPermArrays.doneReg] using hmod₁)
  have hopen_inv0 : OpenInv w a nF pF s₀ sR Inv oV nV ⟨0, 0, 0⟩ s₁ :=
    ⟨hfr₁, hwf₁, hinv₁,
      hmod₁.mono (fun x hx => Or.inl (by simpa [ValPermArrays.doneReg] using hx)),
      Nat.zero_le 1, Nat.zero_le _, (fun i hi => absurd hi (by simp [hdone_zero i])),
      fun i _ => hoV₁ i, (fun i _ _ hi => absurd hi (by simp [hdone_zero i])),
      (fun _ j _ hj => absurd hj (by simp [hdone_zero j])),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => by simp at h⟩
  have hopen_rank0 : openRank a w ⟨0, 0, 0⟩ s₁ ≤ 2 * a.len := by
    have hsum : ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w s₁.mem i.val) = a.len := by
      simp [hdone_zero]
    dsimp only [openRank]
    omega
  -- Apply the potential-bounded loop specification to `openPhaseProg`
  obtain ⟨hsafe_open, hv_open, hstop_open, hI_open, hmod_open, hcost_open⟩ :=
    boundedWhile_potential_spec (fun d st => st.k < d.1.len)
      (openPathStepProg rO wN) (OpenPathStepSafe rS wS rO wN) w (a, env) (10 + cR + cW)
      (OpenInv w a nF pF s₀ sR Inv oV nV) (openRank a w) (fun _ _ => 0) (a.doneReg ∪ sR)
      (fun st t _ hr0 => by
        dsimp only [openRank] at hr0
        by_contra hlt
        have hlt_k : st.k < a.len := hlt
        omega)
      (fun st t hI hguard => by
        obtain ⟨hs', hv', hc', hm', hI', hdrop⟩ := openPathStep_spec ha hg horig hs st t hI hguard
        exact ⟨hs', hv', by omega, hm', hI', hdrop⟩)
      (2 * a.len) ⟨0, 0, 0⟩ s₁ hopen_inv0 hopen_rank0
  -- Conclude loop termination at `k = a.len`, `mode = 0`, yielding `OpenPhasePost`
  dsimp only [openPhaseProg]
  set p_open := boundedWhile (fun d st => st.k < d.1.len) (openPathStepProg rO wN)
    (a, env) (2 * a.len) ⟨0, 0, 0⟩
  set st₂ := (Memory.spec 0).clientResult s₁ p_open
  have hk_open : st₂.k = a.len := by
    dsimp only at hstop_open
    have hk_le := hI_open.k_le
    omega
  have hm_open : st₂.mode = 0 := by
    by_contra hm
    have hm1 : st₂.mode = 1 := Nat.le_antisymm hI_open.mode_le (Nat.pos_of_ne_zero hm)
    have hk_lt := (hI_open.mode1 hm1).1
    omega
  refine ⟨hsafe_open, framedTriple_iff_realization.mpr ⟨hv_open, ?_, hmod_open, rfl, rfl⟩,
    ⟨hI_open.fr, hI_open.wf, hI_open.inv, hI_open.mod,
      fun i hi => hI_open.sinks i hi (by
        rw [hk_open]
        exact i.isLt),
      hI_open.nV_done, hI_open.oV_undone,
      fun i j hij => ⟨fun hi => hI_open.fwd i j hij hi, fun hj => by
        rcases hI_open.bwd i j hij hj with hi1 | ⟨hm1, _⟩ <;> [exact hi1; omega]⟩⟩⟩
  calc memoryCost p_open s₁
      ≤ (10 + cR + cW) * openRank a w ⟨0, 0, 0⟩ s₁ := by
        simpa only [Nat.add_zero, Nat.zero_add] using hcost_open
    _ ≤ (10 + cR + cW) * (2 * a.len) := Nat.mul_le_mul_left _ hopen_rank0

end Cslib.DataStructure.Dictionary.WordRAM.ValPerm

end
