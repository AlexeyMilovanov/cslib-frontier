/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.ParamsInit
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.HashFamily.WordRAM.MaskedLimbInsert
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Runtime-Parameterized `ReducedKWise` Hashing on the Address-Space Word RAM

Completes the parameter-free (`¬ReadsWidth`) Word-RAM / address-space Word RAM compilation of the
two-stage universe-reduced $k$-wise independent polynomial hash family of
[BenderFarachColtonKuszmaulKuszmaul2024] (`Cslib.Probability.reducedPolyHash`):
* `evalHashGenProg`: runtime polynomial evaluation and `b'`-bit output extraction in `Memory.Prog`
  certified via `by realize` (`RealizesBounded .exact`), using `O(k)` deterministic operations and
  the 162-word scratch slice `[scratchBase, scratchBase + 162)` rather than 240 static registers;
* `resampleHashCode`: port-parametric parameter-free `AddressSpace.Code σ .exact r` subroutine
  resampling a uniform seed `ReducedPolySeed w₀ b b' k` (`CodeExecDist`).

Re-exports `RuntimeReducedKWise.ParamsInit` (`HashParams`, `mkHashParams`, `initTableGenProg`) and
`RuntimeReducedKWise.Horner`.

## Main definitions

* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.evalHashGenProg`, `evalMemBound`,
  `EvalHashGenPre`: runtime `k`-wise polynomial hash evaluator in `Memory.Prog`.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.resampleHashCode`: parameter-free
  `AddressSpace.Code σ .exact r` subroutine resampling a uniform `ReducedPolySeed w₀ b b' k` onto
  any writable port `t`.

## Main results

* `evalHashGenProg_spec`, `realizesBounded_evalHashGen`: exact agreement with
  `Cslib.Probability.reducedPolyHash`, `O(k)` memory cost,
    and `RealizesBounded .exact` certificate.
* `not_readsWidth_resampleHashCode`, `resampleHashCode_codeExecDist`: width-independence and
  `CodeExecDist` uniform seed-sampling specification on the address-space Word RAM.

## References

* [BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.HashFamily.WordRAM Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.Probability
open scoped ENNReal

local notation "rStep" => reducedTrinomialStep
local notation "rChunk" w₀:arg b:arg b':arg => reducedChunkBits (reducedTrinomialStep w₀ b b')
local notation "rHalf" w₀:arg b:arg b':arg => reducedHalfLimbs (reducedTrinomialStep w₀ b b')
local notation "rLimbs" w₀:arg b:arg b':arg => reducedLimbCount (reducedTrinomialStep w₀ b b')
local notation "rPack" w:arg w₀:arg b:arg b':arg =>
  reducedPackShift (reducedTrinomialStep w₀ b b') w

/-! ## Section 1: Output limb packing and full `evalHashGenProg` -/

private def packOutStepGenProg :
    (HashParams × ℕ) × (ℕ × ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ × ℕ)
  | ((hp, scratchBase), (m, out, remB, sh)) => do
    let limb ← Memory.read (scratchBase + m)
    let c ← pure (hpC hp)
    let maskC ← pure (hpMaskC hp)
    let out' ← MaskedLimbInsert.insertMaskedLimbProg ⟨c, maskC, remB, sh, out, limb⟩
    let m' ← pure (m + 1)
    if remB < c then
      let sh' ← pure (sh + remB)
      let zeroV ← pure 0
      pure (m', out', zeroV, sh')
    else
      let remB' ← pure (remB - c)
      let sh' ← pure (sh + c)
      pure (m', out', remB', sh')

private def PackOutStepPre (w : ℕ) :
    (HashParams × ℕ) × (ℕ × ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((hp, scratchBase), (m, out, remB, sh)), s => ∃ w₀ b b' k,
    b' ≤ w ∧ 2 * rChunk w₀ b b' < w ∧ hp = mkHashParams w w₀ b b' k ∧
    scratchBase + scratchWords ≤ s.frontier ∧
    m < rLimbs w₀ b b' ∧ out < 2 ^ w ∧ remB ≤ b' ∧ sh + remB = b'

private theorem realizesBounded_packOutStepGen :
    RealizesBounded .exact packOutStepGenProg
      (WordEncoding.encode (α := (HashParams × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ)) PackOutStepPre (fun _ _ => 0) := by
  unfold packOutStepGenProg
  realize [MaskedLimbInsert.realizesBounded_insertMaskedLimb]
  all_goals
    rcases d with ⟨⟨hp, scratchBase⟩, ⟨m, out, remB, sh⟩⟩
    obtain ⟨w₀, b, b', k, hb'_le, hc_lt, rfl, hfr_s, hm_lt, hout_lt, hrem_le, hsum⟩ := h
    dsimp only [hpC_mk, hpMaskC_mk, accWords, prodWords, scratchWords] at *
    have hL_le : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    first
    | exact ⟨rfl, by
        dsimp only
        omega, fun hpos => by
        dsimp only at hpos ⊢
        omega⟩
    | fits [hmem.frontier_fits]
    | omega

private theorem packOutLoop_spec {w w₀ b b' k scratchBase evalVal : ℕ} {s₀ : Memory.State}
    (hb'_le : b' ≤ w) (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (heval_lt : evalVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b'))
    (hacc₀ : ∀ m < rLimbs w₀ b b',
      s₀.mem (scratchBase + m) = getLimb (rChunk w₀ b b') evalVal m) :
    let hp := mkHashParams w w₀ b b' k
    iterationSafe packOutStepGenProg PackOutStepPre w (hp, scratchBase) (rLimbs w₀ b b')
      (0, 0, b', 0) s₀ ∧
      Memory.FramedTriple w s₀
        (iterate packOutStepGenProg (hp, scratchBase) (rLimbs w₀ b b') (0, 0, b', 0))
        (rLimbs w₀ b b') ∅
        fun r s' => s' = s₀ ∧ r.2.1 = evalVal &&& (2 ^ b' - 1) := by
  intro hp
  have hL_le : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
  have hc_pos : 0 < rChunk w₀ b b' := reducedChunkBits_pos _
  dsimp only [accWords, prodWords, scratchWords] at *
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate
    (body := packOutStepGenProg) (safe := PackOutStepPre)
    (d := (hp, scratchBase)) (n := rLimbs w₀ b b') (a₀ := (0, 0, b', 0))
    (c := 1) (S := ∅)
    (Q := fun r s' => s' = s₀ ∧ r.2.1 = evalVal &&& (2 ^ b' - 1))
    (fun m st s => s = s₀ ∧
      st = (m, packLimbs (rChunk w₀ b b') m (getLimb (rChunk w₀ b b') evalVal) &&& (2 ^ b' - 1),
        b' - m * rChunk w₀ b b', min b' (m * rChunk w₀ b b')))
    ⟨rfl, by simp only [packLimbs, Nat.zero_and, Nat.zero_mul, Nat.sub_zero,
      Nat.min_eq_right (Nat.zero_le b')]⟩
    (fun m hm st s ⟨hs_eq, hst⟩ _ => by
      subst s; subst st
      have hout_lt :
          (packLimbs (rChunk w₀ b b') m (getLimb (rChunk w₀ b b') evalVal) &&& (2 ^ b' - 1)) <
            2 ^ w :=
        (Nat.and_two_pow_sub_one_lt _ b').trans_le (Nat.pow_le_pow_right two_pos hb'_le)
      refine ⟨⟨w₀, b, b', k, hb'_le, hc_lt, rfl, hfr_s, hm, hout_lt, Nat.sub_le _ _, by omega⟩, ?_⟩
      let d_in : MaskedLimbInsert.MaskedLimbInput :=
        ⟨rChunk w₀ b b', 2 ^ rChunk w₀ b b' - 1, b' - m * rChunk w₀ b b',
          min b' (m * rChunk w₀ b b'),
          packLimbs (rChunk w₀ b b') m (getLimb (rChunk w₀ b b') evalVal) &&& (2 ^ b' - 1),
          s₀.mem (scratchBase + m)⟩
      have hft_ins := Memory.FramedTriple.of_readOnly
        (MaskedLimbInsert.validHistory_insertMaskedLimbProg w d_in s₀)
        (MaskedLimbInsert.clientState_insertMaskedLimbProg d_in s₀)
        (MaskedLimbInsert.clientResult_insertMaskedLimbProg d_in s₀)
        (MaskedLimbInsert.memoryCost_insertMaskedLimbProg d_in s₀).le
      have hins : MaskedLimbInsert.insertMaskedLimb d_in.limbBits d_in.limbMask d_in.remBits
          d_in.shift d_in.acc d_in.limb =
          packLimbs (rChunk w₀ b b') (m + 1) (getLimb (rChunk w₀ b b') evalVal) &&&
            (2 ^ b' - 1) := by
        dsimp only [d_in]
        rw [hacc₀ m hm]
        exact MaskedLimbInsert.insertMaskedLimb_packLimbs_and_mask fun _ =>
          Nat.min_eq_right (by omega)
      unfold packOutStepGenProg
      dsimp only [hp, hpC_mk, hpMaskC_mk]
      simp only [pure_bind]
      framed_triple
      all_goals
        refine ⟨rfl, ?_⟩
        rw [Nat.succ_mul]
        generalize m * reducedChunkBits (rStep w₀ b b') = mc at *
        simp only [Prod.mk.injEq]
        exact ⟨trivial, hins, by omega, by omega⟩)
    fun st s' ⟨hs', hst'⟩ _ => ⟨hs', by
      rw [hst', packLimbs_getLimb (reducedChunkBits_pos _) (rLimbs w₀ b b') heval_lt]⟩
  exact ⟨hsafe, hft.mono (by omega) fun _ _ => id⟩

/-- Complete runtime polynomial hash evaluation `Memory.Prog`. -/
def evalHashGenProg : HashParams × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (hp, hashBase, scratchBase, uVal) => do
    let rVal ← reduceKeyGenProg (hp, hashBase, uVal)
    let _ ← iterate zeroWordsStepProg scratchBase (2 * hpL0 hp) 0
    let _ ← iterate hornerStepGenProg (hp, hashBase, scratchBase, rVal) (hpK hp) 0
    let (_, out, _, _) ← iterate packOutStepGenProg (hp, scratchBase) (2 * hpL0 hp)
      (0, 0, hpB' hp, 0)
    pure out

/-- Parameter-independent `O(k)` upper bound on `memoryCost (evalHashGenProg d) s`. -/
@[expose, wram_arith] def evalMemBound (k : ℕ) : ℕ := 15014 * k + 109

/-- Entry precondition for `evalHashGenProg`. -/
def EvalHashGenPre (w : ℕ) : HashParams × ℕ × ℕ × ℕ → Memory.State → Prop
  | (hp, hashBase, scratchBase, uVal), s =>
    ∃ U w₀ b b' k, ∃ θ : ReducedPolySeed w₀ b b' k, ∃ u : Fin U,
      0 < w₀ ∧ w₀ ≤ w ∧ U ≤ 2 ^ w₀ ∧ b' ≤ w ∧ 0 < k ∧
      2 * rChunk w₀ b b' < w ∧ hp = mkHashParams w w₀ b b' k ∧ uVal = u.val ∧
      hashBase + ReducedKWise.space w w₀ b b' k ≤ s.frontier ∧
      Fits w (hashBase + ReducedKWise.space w w₀ b b' k) ∧
      scratchBase + scratchWords ≤ s.frontier ∧ Fits w (scratchBase + scratchWords) ∧
      (hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
        scratchBase + scratchWords ≤ hashBase) ∧
      ReducedKWise.Rep hashBase w w₀ b b' k θ s.mem

private theorem evalHashGenProg_aux {w U w₀ b b' k hashBase scratchBase : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {u : Fin U} {s₀ : Memory.State}
    (hw₀_pos : 0 < w₀) (hw₀ : w₀ ≤ w) (hU : U ≤ 2 ^ w₀) (hb' : b' ≤ w) (hk_pos : 0 < k)
    (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfit_h : Fits w (hashBase + ReducedKWise.space w w₀ b b' k))
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hfit_s : Fits w (scratchBase + scratchWords))
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (hrep : ReducedKWise.Rep hashBase w w₀ b b' k θ s₀.mem) :
    let hp := mkHashParams w w₀ b b' k
    let r := multiplyShiftReduced U w₀ (3 * b) θ.top u
    let prog := evalHashGenProg (hp, hashBase, scratchBase, u.val)
    let s₁ := (Memory.spec 0).clientState s₀ (iterate zeroWordsStepProg scratchBase
      (rLimbs w₀ b b') 0)
    let s₂ := (Memory.spec 0).clientState s₁
      (iterate hornerStepGenProg (hp, hashBase, scratchBase, r.val) k 0)
    EvalHashGenPre w (hp, hashBase, scratchBase, u.val) s₀ ∧
    ReduceKeyGenPre w (hp, hashBase, u.val) s₀ ∧
    iterationSafe zeroWordsStepProg ZeroWordsStepPre w scratchBase (rLimbs w₀ b b') 0 s₀ ∧
    iterationSafe hornerStepGenProg HornerStepPre w (hp, hashBase, scratchBase, r.val) k 0 s₁ ∧
    iterationSafe packOutStepGenProg PackOutStepPre w (hp, scratchBase) (rLimbs w₀ b b')
      (0, 0, b', 0) s₂ ∧
    Memory.FramedTriple w s₀ prog (evalMemBound k)
      (Set.Ico scratchBase (scratchBase + scratchWords))
      fun out s' => s'.frontier = s₀.frontier ∧
        out = (reducedPolyHash U w₀ b b' k θ u).val := by
  have hscrW : scratchWords = 162 := rfl
  intro hp r prog s₁ s₂
  have hL_le : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
  have hu_lt_w0 : u.val < 2 ^ w₀ := lt_of_lt_of_le u.isLt hU
  have hα_eq : s₀.mem hashBase = θ.top.val := hrep.2.1
  have hhb_lt : hashBase < s₀.frontier :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _))
      hfr_h
  have hr_eq : (Memory.spec 0).clientResult s₀ (reduceKeyGenProg (hp, hashBase, u.val)) =
      r.val := by
    change oddMulModWord w₀ (s₀.mem hashBase) u.val >>> (w₀ - min w₀ (3 * b)) = r.val
    rw [hα_eq, show w₀ - min w₀ (3 * b) = w₀ - 3 * b by omega]
    exact oddMulModWord_shiftRight_eq_multiplyShiftReduced hw₀_pos θ.top u
  have hft_rk := Memory.FramedTriple.of_readOnly (w := w) (s := s₀) (c := 1)
    (p := reduceKeyGenProg (hp, hashBase, u.val)) ⟨hhb_lt, trivial⟩ rfl hr_eq le_rfl
  obtain ⟨hsafe_z, hv_z, hcost_z, hfr_z, hz_mem, hout_z⟩ :=
    zeroWordsLoop_spec (w := w) (baseAddr := scratchBase) (n := rLimbs w₀ b b') (s₀ := s₀)
      (by omega)
  have hft_z := (Memory.FramedTriple.of_realization
    (S := Set.Ico scratchBase (scratchBase + rLimbs w₀ b b')) hv_z hfr_z fun a ha =>
    by_contra fun h => ha (hout_z a (by simp only [Set.mem_Ico] at h; omega))).mono
    hcost_z fun _ _ => id
  have htab₁ : ReducedKWise.TableRep hashBase w w₀ b b' k s₁.mem :=
    tableRep_congr hrep.1 fun a h1 h2 => (hout_z a (by omega)).symm
  have hseed₁ : ReducedKWise.SeedRep hashBase w₀ b b' k θ s₁.mem :=
    seedRep_congr (w := w) hrep.2 fun a h1 h2 => (hout_z a (by omega)).symm
  obtain ⟨hsafe_h, hv_h, hcost_h, hfr_h2, hacc_h, hout_h⟩ :=
    hornerLoop_spec (r := r) hw₀ hc_lt (hfr_z.symm ▸ hfr_h) (hfr_z.symm ▸ hfr_s)
      hdisj htab₁ hseed₁ hz_mem
  have hft_h := (Memory.FramedTriple.of_realization
    (S := Set.Ico scratchBase (scratchBase + scratchWords)) hv_h hfr_h2 fun a ha =>
    by_contra fun h => ha (hout_h a (by simp only [Set.mem_Ico] at h; omega))).mono
    (hcost_h.trans (Nat.mul_le_mul_right k (show _ ≤ 15014 by nlinarith))) fun _ _ => id
  let evalVal := (trinomialPolyEval (rStep w₀ b b') k (2 ^ min w₀ (3 * b)) θ.bot r).val
  have heval_lt : evalVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b') := by
    rw [reducedLimbCount_mul_chunkBits]
    exact (trinomialPolyEval (rStep w₀ b b') k (2 ^ min w₀ (3 * b)) θ.bot r).isLt
  obtain ⟨hsafe_p, hft_p₀⟩ :=
    packOutLoop_spec (w₀ := w₀) (b := b) (k := k) hb' hc_lt
      (by rw [hfr_h2, hfr_z]; exact hfr_s) heval_lt hacc_h
  obtain ⟨res_p, _, _, _, hft_p, _, ht_p, hres_p⟩ := hft_p₀.exists_eq
  refine ⟨⟨U, w₀, b, b', k, θ, u, hw₀_pos, hw₀, hU, hb', hk_pos, hc_lt, rfl, rfl,
      hfr_h, hfit_h, hfr_s, hfit_s, hdisj, hrep⟩,
    ⟨w₀, b, b', k, hw₀_pos, hw₀, hc_lt, rfl, hhb_lt, hα_eq ▸ θ.top.isLt, hu_lt_w0⟩,
    hsafe_z, hsafe_h, hsafe_p, ?_⟩
  change Memory.FramedTriple w s₀
    (reduceKeyGenProg (hp, hashBase, u.val) >>= fun rVal =>
      iterate zeroWordsStepProg scratchBase (rLimbs w₀ b b') 0 >>= fun _ =>
        iterate hornerStepGenProg (hp, hashBase, scratchBase, rVal) k 0 >>= fun _ =>
          iterate packOutStepGenProg (hp, scratchBase) (rLimbs w₀ b b') (0, 0, b', 0) >>=
            fun (_, out, _, _) => pure out) (15014 * k + 109) _ _
  framed_triple
  refine ⟨by rw [ht_p, hfr_h2, hfr_z], ?_⟩
  rw [hres_p]
  exact (val_trinomialPolyHash (rStep w₀ b b') k (2 ^ min w₀ (3 * b)) b' θ.bot r).symm

/-- **Full specification of `evalHashGenProg`**. -/
theorem evalHashGenProg_spec {w U w₀ b b' k hashBase scratchBase : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {u : Fin U} {s₀ : Memory.State}
    (hw₀_pos : 0 < w₀) (hw₀ : w₀ ≤ w) (hU : U ≤ 2 ^ w₀) (hb' : b' ≤ w) (hk_pos : 0 < k)
    (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfit_h : Fits w (hashBase + ReducedKWise.space w w₀ b b' k))
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hfit_s : Fits w (scratchBase + scratchWords))
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (hrep : ReducedKWise.Rep hashBase w w₀ b b' k θ s₀.mem) :
    let hp := mkHashParams w w₀ b b' k
    let prog := evalHashGenProg (hp, hashBase, scratchBase, u.val)
    let s' := (Memory.spec 0).clientState s₀ prog
    EvalHashGenPre w (hp, hashBase, scratchBase, u.val) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ evalMemBound k ∧
    (Memory.spec 0).clientResult s₀ prog = (reducedPolyHash U w₀ b b' k θ u).val ∧
    s'.frontier = s₀.frontier ∧
    (∀ a, (a < scratchBase ∨ scratchBase + scratchWords ≤ a) → s'.mem a = s₀.mem a) := by
  obtain ⟨hpre, _, _, _, _, hft⟩ :=
    evalHashGenProg_aux hw₀_pos hw₀ hU hb' hk_pos hc_lt hfr_h hfit_h hfr_s hfit_s hdisj hrep
  obtain ⟨hv, hcost, hfr', hmod, hres⟩ := hft.realization_of_frontier_eq
  exact ⟨hpre, hv, hcost, hres, hfr',
    fun a ha => by_contra fun hne => by have := hmod a hne; simp only [Set.mem_Ico] at this; omega⟩

/-- **Parameter-free `RealizesBounded .exact` certificate for `evalHashGenProg`** (
  `¬ReadsWidth`). -/
theorem realizesBounded_evalHashGen :
    RealizesBounded .exact evalHashGenProg
      (WordEncoding.encode (α := HashParams × ℕ × ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      EvalHashGenPre (fun _ _ => 0) := by
  realize [realizesBounded_reduceKeyGen, realizesBounded_zeroWordsStep,
    realizesBounded_hornerStepGen, realizesBounded_packOutStepGen]
  all_goals (
    rcases d with ⟨hp, hashBase, scratchBase, uVal⟩
    obtain ⟨U, w₀, b, b', k, θ, u, hw₀_pos, hw₀, hU, hb', hk_pos, hc_lt, rfl, rfl,
      hfr_h, hfit_h, hfr_s, hfit_s, hdisj, hrep⟩ := h
    dsimp only [hpL0_mk, hpK_mk, hpB'_mk, accWords, prodWords, scratchWords] at *
    have hL_le : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    have h2L0 : 2 * rHalf w₀ b b' = rLimbs w₀ b b' := rfl
    obtain ⟨_, hrk_pre, hsafe_z, hsafe_h, hsafe_p, _⟩ :=
      evalHashGenProg_aux (u := u) hw₀_pos hw₀ hU hb' hk_pos hc_lt hfr_h hfit_h hfr_s hfit_s
        hdisj hrep
    have hr_eq : (Memory.spec 0).clientResult s
        (reduceKeyGenProg (mkHashParams w w₀ b b' k, hashBase, u.val)) =
        (multiplyShiftReduced U w₀ (3 * b) θ.top u).val := by
      change oddMulModWord w₀ (s.mem hashBase) u.val >>> (w₀ - min w₀ (3 * b)) = _
      rw [hrep.2.1, show w₀ - min w₀ (3 * b) = w₀ - 3 * b by omega]
      exact oddMulModWord_shiftRight_eq_multiplyShiftReduced hw₀_pos θ.top u)
  all_goals try exact hrk_pre
  all_goals try fits
  all_goals first
    | (rw [h2L0]; exact iterationSafe_imp hsafe_z (fun _ => rfl) (fun _ _ hs => hs))
    | (rw [hr_eq]; exact iterationSafe_imp hsafe_h (fun _ => rfl) (fun _ _ hs => hs))
    | (rw [hr_eq, h2L0]; exact iterationSafe_imp hsafe_p (fun _ => rfl) (fun _ _ hs => hs))

/-! ## Section 4: Parameter-free seed resampling (`resampleHashCode`) on `AddressSpace.Code` -/

section Resample

attribute [local simp] AddressSpace.Data.set_regs AddressSpace.Data.set_addressSpaces

variable {ι : Type*} {σ : AddressSpaceSig ι} {r : ℕ}

private def randFillBody (t : ι) (hw : (σ t).canWrite = true)
    (rPtr rMask rOne rVal : Fin r) : AddressSpace.Code σ .exact r :=
  .seq (.rand rVal rMask)
    (.seq (.op (.store t hw rPtr rVal)) (.op (.exactBin .add rPtr rPtr rOne)))

private def randFillLoop (t : ι) (hw : (σ t).canWrite = true)
    (rPtr rEnd rMask rOne rVal : Fin r) : AddressSpace.Code σ .exact r :=
  .loop (.lt rPtr rEnd) (randFillBody t hw rPtr rMask rOne rVal)

private noncomputable def randFillPMF [DecidableEq ι] (t : ι) (rPtr rVal : Fin r)
    (bits arrBase : ℕ) : ℕ → AddressSpace.Data ι r → PMF (AddressSpace.Data ι r)
  | 0, x => PMF.pure x
  | len + 1, x =>
    (ProbComp.unifFin (2 ^ bits - 1)).eval.bind fun k =>
      randFillPMF t rPtr rVal bits (arrBase + 1) len
        (((x.set rVal k.val).write t arrBase k.val).set rPtr (arrBase + 1))

private theorem mem_support_randFillPMF [DecidableEq ι] {t : ι} {bits arrBase len : ℕ}
    {rPtr rVal : Fin r} {x y : AddressSpace.Data ι r}
    (hy : y ∈ (randFillPMF t rPtr rVal bits arrBase len x).support) :
    (∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier) ∧
    (∀ i, (y.addressSpaces i).width = (x.addressSpaces i).width) ∧
    (∀ i, i ≠ t → y.addressSpaces i = x.addressSpaces i) ∧
    (∀ i < len, (y.addressSpaces t).mem (arrBase + i) < 2 ^ bits) ∧
    (∀ a, (a < arrBase ∨ arrBase + len ≤ a) →
      (y.addressSpaces t).mem a = (x.addressSpaces t).mem a) ∧
    (∀ j, j ≠ rPtr → j ≠ rVal → y.regs j = x.regs j) := by
  induction len generalizing arrBase x with
  | zero =>
    dsimp only [randFillPMF] at hy
    supp_cases hy
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ hi => by omega,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ len ih =>
    dsimp only [randFillPMF] at hy
    obtain ⟨k, _, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨hfr, hwd, hne_t, hlt, hframe, hregs⟩ := ih hy'
    refine ⟨fun i => (hfr i).trans (by simp), fun i => (hwd i).trans (by simp),
      fun i hi => (hne_t i hi).trans (AddressSpace.Data.write_addressSpaces_ne _ hi ..),
      fun i hi => ?_, fun a ha => ?_, fun j hj1 hj2 => ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi0
      · rw [Nat.add_zero, hframe arrBase (Or.inl (by omega))]
        simp only [AddressSpace.Data.set_addressSpaces, AddressSpace.Data.write_mem_self,
          Function.update_self]
        exact k.isLt.trans_le (Nat.sub_add_cancel Nat.one_le_two_pow).le
      · simpa only [show arrBase + 1 + (i - 1) = arrBase + i by omega] using hlt (i - 1) (by omega)
    · rw [hframe a (by omega)]
      simp [show a ≠ arrBase by omega]
    · rw [hregs j hj1 hj2]
      update_simp [AddressSpace.Data.set_regs, AddressSpace.Data.write_regs]

private theorem map_extractSlice_randFillPMF [DecidableEq ι] (t : ι) (rPtr rVal : Fin r)
    (bits arrBase len : ℕ) (x : AddressSpace.Data ι r) :
    (randFillPMF t rPtr rVal bits arrBase len x).map
        (fun y => Tabulation.extractSlice arrBase bits len (y.addressSpaces t).mem) =
      PMF.uniformOfFintype (Fin len → Fin (2 ^ bits)) := by
  induction len generalizing arrBase x with
  | zero =>
    ext f
    simp [randFillPMF, PMF.uniformOfFintype_apply,
      Subsingleton.elim f (Tabulation.extractSlice arrBase bits 0 (x.addressSpaces t).mem)]
  | succ len ih =>
    let e := finCongr (Nat.sub_add_cancel (Nat.one_le_two_pow (n := bits)))
    dsimp only [randFillPMF]
    rw [ProbComp.eval_unifFin, PMF.map_bind, ← PMF.pi_uniformOfFintype, PMF.pi_fin_succ,
      PMF.pi_uniformOfFintype, ← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
    congr 1 with k : 1
    dsimp only [Function.comp_apply]
    rw [← ih (arrBase + 1) (((x.set rVal k.val).write t arrBase k.val).set rPtr (arrBase + 1)),
      PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    obtain ⟨_, _, _, _, hframe, _⟩ := mem_support_randFillPMF hy
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Tabulation.extractSlice, e, hframe arrBase (Or.inl (by omega))]
    · simp only [Function.comp_apply, Tabulation.extractSlice, Fin.cons_succ, Fin.val_succ,
        show arrBase + 1 + i.val = arrBase + (i.val + 1) by omega]

private theorem dist_of_eq_peak [DecidableEq ι] {w n : ℕ} {c : AddressSpace.Code σ .exact r}
    {x y : AddressSpace.Data ι r} {peakBound : ι → ℕ}
    (hL : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (h : CodeExecPeak w c x
      (fun z pk => z = y ∧ ∀ i, pk i = (x.addressSpaces i).frontier) n) :
    CodeExecDist w c x peakBound n (PMF.pure y) :=
  .of_codeExecPeak (h.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun i => (hp i).le.trans (hL i)⟩) le_rfl)

private theorem randFillLoop_codeExecDist [DecidableEq ι] {w bits arrBase : ℕ}
    {t : ι} {hw : (σ t).canWrite = true} {peakBound : ι → ℕ} (len : ℕ)
    {rPtr rEnd rMask rOne rVal : Fin r} {x : AddressSpace.Data ι r}
    (hd : [rPtr, rEnd, rMask, rOne, rVal].Nodup)
    (hwidth : w ≤ (x.addressSpaces t).width)
    (hL : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hfr : arrBase + len ≤ (x.addressSpaces t).frontier)
    (hfit_end : Fits w (arrBase + len)) (hfit_mask : Fits w (2 ^ bits - 1))
    (hptr : x.regs rPtr = arrBase) (hend : x.regs rEnd = arrBase + len)
    (hmask : x.regs rMask = 2 ^ bits - 1) (hone : x.regs rOne = 1) :
    CodeExecDist w (randFillLoop t hw rPtr rEnd rMask rOne rVal) x peakBound
      (5 * len + 2 : ℕ) (randFillPMF t rPtr rVal bits arrBase len x) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hd
  obtain ⟨⟨hne_pe, hne_pm, hne_po, hne_pv⟩, ⟨_, _, hne_ev⟩, ⟨_, hne_mv⟩, hne_ov, _⟩ := hd
  induction len generalizing arrBase x with
  | zero =>
    exact CodeExecDist.loop_exit hL (by simp [Cond.Holds, hptr, hend])
  | succ len ih =>
    have hc : (Cond.lt rPtr rEnd).Holds ⟨x.regs, fun _ => 0⟩ := by simp [Cond.Holds, hptr, hend]
    have hrand : CodeExecDist (σ := σ) (B := .exact) w (.rand rVal rMask) x peakBound 1
        ((ProbComp.unifFin (2 ^ bits - 1)).eval.map fun k => x.set rVal k.val) := by
      have h := CodeExecDist.rand (σ := σ) (B := .exact) (dst := rVal) hL (hmask ▸ hfit_mask)
      rwa [hmask] at h
    have hbody : CodeExecDist w (randFillBody t hw rPtr rMask rOne rVal) x peakBound 3
        ((ProbComp.unifFin (2 ^ bits - 1)).eval.map fun k =>
          ((x.set rVal k.val).write t arrBase k.val).set rPtr (arrBase + 1)) := by
      refine (hrand.seq_const
        (μ₂ := fun y => PMF.pure ((y.write t arrBase (y.regs rVal)).set rPtr (arrBase + 1)))
        (T₂ := fun _ => (2 : ℕ)) (B₂ := (2 : ℕ)) (fun y hy => ?_)
        (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
      · supp_cases hy with ⟨k, rfl⟩
        have hkfit : Fits (x.addressSpaces t).width k.val :=
          (hfit_mask.of_le (Nat.le_of_lt_succ k.isLt)).mono hwidth
        refine (CodeExecDist.seq_pure
          (dist_of_eq_peak (w := w) (x := x.set rVal k.val) hL
            (CodeExecPeak.store (ht := hw) (a := rPtr) (s := rVal)
              (by simpa [hne_pv, hptr] using (by omega : arrBase < _))
              (by simpa using hkfit)))
          (dist_of_eq_peak (w := w) (fun i => by simpa using hL i) (CodeExecPeak.exactBin
            (x := (x.set rVal k.val).write t ((x.set rVal k.val).regs rPtr)
              ((x.set rVal k.val).regs rVal)) (f := .add) (d := rPtr) (i := rPtr) (j := rOne)
            (v := arrBase + 1)
            (by simp [BinOp.evalExact, hne_pv, hne_ov, hptr, hone]) (by fits)))).congr_dist ?_
            (by norm_num)
        simp [hne_pv, hptr]
      · rw [PMF.bind_map]
        simp only [PMF.map, Function.comp_def, AddressSpace.Data.set_regs, Function.update_self]
    refine (CodeExecDist.loop_iter hc hbody
        (μ₂ := randFillPMF t rPtr rVal bits (arrBase + 1) len)
        (T₂ := fun _ => (5 * len + 2 : ℕ)) fun y hy => ?_).congr_dist ?_ ?_
    · supp_cases hy with ⟨k, rfl⟩
      exact ih (by simpa using hwidth) (fun i => by simpa using hL i)
        (by simpa using (by omega : arrBase + 1 + len ≤ _))
        (by rwa [show arrBase + 1 + len = arrBase + (len + 1) by omega])
        (by simp)
        (by simp [hne_pe.symm, hne_ev, hend, ← Nat.add_assoc, Nat.add_right_comm arrBase 1 len])
        (by simp [hne_pm.symm, hne_mv, hmask])
        (by simp [hne_po.symm, hne_ov, hone])
    · rw [PMF.bind_map]
      rfl
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      norm_cast
      omega

/-- Port-parametric parameter-free `AddressSpace.Code σ .exact r` subroutine resampling a uniform
`ReducedPolySeed w₀ b b' k` in place on writable address space `t`. -/
def resampleHashCode {ι : Type*} {σ : AddressSpaceSig ι} {r : ℕ}
    (t : ι) (hw : (σ t).canWrite = true)
    (rBase rMaskM rBotWords rMaskC rPtr rEnd rMask rOne rVal : Fin r) :
    AddressSpace.Code σ .exact r :=
  .seq (.op (.copy rPtr rBase)) <| .seq (.op (.const rOne 1)) <|
  .seq (.op (.exactBin .add rEnd rBase rOne)) <| .seq (.op (.copy rMask rMaskM)) <|
  .seq (randFillLoop t hw rPtr rEnd rMask rOne rVal) <| .seq (.op (.copy rPtr rEnd)) <|
  .seq (.op (.exactBin .add rEnd rEnd rBotWords)) <| .seq (.op (.copy rMask rMaskC)) <|
  randFillLoop t hw rPtr rEnd rMask rOne rVal

theorem not_readsWidth_resampleHashCode (t : ι) (hw : (σ t).canWrite = true)
    (rBase rMaskM rBotWords rMaskC rPtr rEnd rMask rOne rVal : Fin r) :
    ¬(resampleHashCode t hw rBase rMaskM rBotWords rMaskC rPtr rEnd rMask rOne
        rVal).ReadsWidth := by
  simp [resampleHashCode, randFillLoop, randFillBody, AddressSpace.Op.ReadsWidth,
    AddressSpace.Op.exactBin]

private theorem resampleHash_support_and_map [DecidableEq ι]
    {w₀ b b' k hashBase : ℕ} {t : ι} {rPtr rEnd rMask rOne rVal : Fin r}
    (x : AddressSpace.Data ι r) :
    let x1 := (((x.set rPtr hashBase).set rOne 1).set rEnd (hashBase + 1)).set rMask
      (2 ^ (w₀ - 1) - 1)
    let μ1 := randFillPMF t rPtr rVal (w₀ - 1) hashBase 1 x1
    let x2 (y1 : AddressSpace.Data ι r) :=
      ((y1.set rPtr (hashBase + 1)).set rEnd (hashBase + 1 + k * rLimbs w₀ b b')).set rMask
        (2 ^ rChunk w₀ b b' - 1)
    let μ2 (y1 : AddressSpace.Data ι r) :=
      randFillPMF t rPtr rVal (rChunk w₀ b b') (hashBase + 1) (k * rLimbs w₀ b b') (x2 y1)
    (μ1.bind μ2).map
        (fun y => ReducedKWise.extractSeed hashBase w₀ b b' k (y.addressSpaces t).mem) =
      PMF.uniformOfFintype (ReducedPolySeed w₀ b b' k) ∧
    ∀ y ∈ (μ1.bind μ2).support,
      (∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier) ∧
      (∀ i, (y.addressSpaces i).width = (x.addressSpaces i).width) ∧
      (∀ i, i ≠ t → y.addressSpaces i = x.addressSpaces i) ∧
      ReducedKWise.SeedRep hashBase w₀ b b' k
        (ReducedKWise.extractSeed hashBase w₀ b b' k (y.addressSpaces t).mem)
        (y.addressSpaces t).mem ∧
      (∀ a, (a < hashBase ∨ hashBase + ReducedKWise.seedWords w₀ b b' k ≤ a) →
        (y.addressSpaces t).mem a = (x.addressSpaces t).mem a) ∧
      (∀ j, j ∉ [rPtr, rEnd, rMask, rOne, rVal] → y.regs j = x.regs j) := by
  intro x1 μ1 x2 μ2
  have hsw : ReducedKWise.seedWords w₀ b b' k = 1 + k * rLimbs w₀ b b' := rfl
  refine ⟨ReducedKWise.map_extractSeed_bind hashBase w₀ b b' k μ1 μ2
      (fun y => (y.addressSpaces t).mem) (fun y => (y.addressSpaces t).mem)
      (map_extractSlice_randFillPMF t rPtr rVal (w₀ - 1) hashBase 1 x1)
      (fun y1 _ => map_extractSlice_randFillPMF t rPtr rVal (rChunk w₀ b b') (hashBase + 1)
        (k * rLimbs w₀ b b') (x2 y1))
      (fun y1 _ y2 hy2 =>
        (mem_support_randFillPMF hy2).2.2.2.2.1 hashBase (Or.inl (by omega))),
    fun y hy => ?_⟩
  obtain ⟨y1, hy1, hy2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  obtain ⟨hfr1, hwd1, hne1, hlt1, hframe1, hreg1⟩ := mem_support_randFillPMF hy1
  obtain ⟨hfr2, hwd2, hne2, hlt2, hframe2, hreg2⟩ := mem_support_randFillPMF hy2
  refine ⟨fun i => (hfr2 i).trans (hfr1 i), fun i => (hwd2 i).trans (hwd1 i),
    fun i hi => (hne2 i hi).trans (hne1 i hi),
    ReducedKWise.seedRep_extractSeed ?_ hlt2,
    fun a ha => (hframe2 a (by omega)).trans (hframe1 a (by omega)), fun j hj => ?_⟩
  · rw [hframe2 hashBase (Or.inl (by omega))]
    simpa [x2] using hlt1 0 Nat.one_pos
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨hjp, hje, hjm, hjo, hjv⟩ := hj
    rw [hreg2 j hjp hjv,
      show (x2 y1).regs j = y1.regs j by update_simp [x2, AddressSpace.Data.set_regs],
      hreg1 j hjp hjv]
    update_simp [x1, AddressSpace.Data.set_regs]

/-- **Compositional `CodeExecDist` specification of `resampleHashCode`** on writable port `t`. -/
theorem resampleHashCode_codeExecDist [DecidableEq ι] {w w₀ b b' k hashBase : ℕ}
    {t : ι} {hw : (σ t).canWrite = true} {peakBound : ι → ℕ}
    {rBase rMaskM rBotWords rMaskC rPtr rEnd rMask rOne rVal : Fin r}
    {x : AddressSpace.Data ι r}
    (hd : [rBase, rMaskM, rBotWords, rMaskC, rPtr, rEnd, rMask, rOne, rVal].Nodup)
    (hw₀ : w₀ ≤ w) (hc_lt : 2 * rChunk w₀ b b' < w)
    (hwidth : w ≤ (x.addressSpaces t).width)
    (hL : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hfr : hashBase + ReducedKWise.seedWords w₀ b b' k ≤ (x.addressSpaces t).frontier)
    (hfit : Fits w (hashBase + ReducedKWise.seedWords w₀ b b' k))
    (hbase : x.regs rBase = hashBase)
    (hmaskM : x.regs rMaskM = 2 ^ (w₀ - 1) - 1)
    (hbot : x.regs rBotWords = k * rLimbs w₀ b b')
    (hmaskC : x.regs rMaskC = 2 ^ rChunk w₀ b b' - 1) :
    ∃ μ : PMF (AddressSpace.Data ι r),
      CodeExecDist w (resampleHashCode t hw rBase rMaskM rBotWords rMaskC rPtr rEnd rMask rOne rVal)
        x peakBound (5 * ReducedKWise.seedWords w₀ b b' k + 11 : ℕ) μ ∧
      μ.map (fun y => ReducedKWise.extractSeed hashBase w₀ b b' k (y.addressSpaces t).mem) =
        PMF.uniformOfFintype (ReducedPolySeed w₀ b b' k) ∧
      ∀ y ∈ μ.support,
        (∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier) ∧
        (∀ i, (y.addressSpaces i).width = (x.addressSpaces i).width) ∧
        (∀ i, i ≠ t → y.addressSpaces i = x.addressSpaces i) ∧
        ReducedKWise.SeedRep hashBase w₀ b b' k
          (ReducedKWise.extractSeed hashBase w₀ b b' k (y.addressSpaces t).mem)
          (y.addressSpaces t).mem ∧
        (∀ a, (a < hashBase ∨ hashBase + ReducedKWise.seedWords w₀ b b' k ≤ a) →
          (y.addressSpaces t).mem a = (x.addressSpaces t).mem a) ∧
        (∀ j, j ∉ [rPtr, rEnd, rMask, rOne, rVal] → y.regs j = x.regs j) := by
  have hsw : ReducedKWise.seedWords w₀ b b' k = 1 + k * rLimbs w₀ b b' := rfl
  have hd5 : [rPtr, rEnd, rMask, rOne, rVal].Nodup := hd.of_cons.of_cons.of_cons.of_cons
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hd
  obtain ⟨⟨_, _, _, hbp, _, _, hbo, _⟩, ⟨_, _, hmp, hme, _, hmo, _⟩,
    ⟨_, hwp, hwe, hwm, hwo, hwv⟩, ⟨hcp, hce, hcm, hco, hcv⟩,
    ⟨hpe, hpm, hpo, _⟩, ⟨hem, heo, hev⟩, ⟨hko, _⟩, hov, _⟩ := hd
  let x1 := (((x.set rPtr hashBase).set rOne 1).set rEnd (hashBase + 1)).set rMask
    (2 ^ (w₀ - 1) - 1)
  let μ1 := randFillPMF t rPtr rVal (w₀ - 1) hashBase 1 x1
  let L' := k * rLimbs w₀ b b'
  let x2 (y1 : AddressSpace.Data ι r) :=
    ((y1.set rPtr (hashBase + 1)).set rEnd (hashBase + 1 + L')).set rMask (2 ^ rChunk w₀ b b' - 1)
  let μ2 (y1 : AddressSpace.Data ι r) :=
    randFillPMF t rPtr rVal (rChunk w₀ b b') (hashBase + 1) L' (x2 y1)
  refine ⟨μ1.bind μ2, (?_ : CodeExecDist w _ x peakBound
      (((1 : ℕ) : ℝ≥0∞) + ((1 : ℕ) + ((1 : ℕ) + ((1 : ℕ) + ((5 * 1 + 2 : ℕ) +
        ((1 : ℕ) + ((1 : ℕ) + ((1 : ℕ) + (5 * L' + 2 : ℕ)))))))))
      (μ1.bind μ2)).mono (by
        norm_cast
        omega),
    resampleHash_support_and_map x⟩
  refine .seq_pure (dist_of_eq_peak hL CodeExecPeak.copy) ?_
  refine .seq_pure (dist_of_eq_peak hL (CodeExecPeak.const (x := _) (by fits))) ?_
  refine .seq_pure (y := ((x.set rPtr (x.regs rBase)).set rOne 1).set rEnd (hashBase + 1))
    (dist_of_eq_peak hL (CodeExecPeak.exactBin (x := (x.set rPtr (x.regs rBase)).set rOne 1)
      (v := hashBase + 1) (by simp [BinOp.evalExact, hbo, hbp, hbase]) (by fits))) ?_
  refine .seq_pure (dist_of_eq_peak hL (CodeExecPeak.copy (x := _))) ?_
  rw [show (((x.set rPtr (x.regs rBase)).set rOne 1).set rEnd (hashBase + 1)).set rMask
      ((((x.set rPtr (x.regs rBase)).set rOne 1).set rEnd (hashBase + 1)).regs rMaskM) = x1 by
    simp [x1, hbase, hme, hmo, hmp, hmaskM]]
  refine (randFillLoop_codeExecDist 1 (x := x1) hd5 hwidth hL (le_trans (by omega) hfr)
      (by fits) (by clear * - hw₀; fits) (by simp [x1, hpm, hpe, hpo]) (by simp [x1, hem])
      (by simp [x1]) (by simp [x1, hko.symm, heo.symm])).seq_const
    (fun y1 hy1 => ?_) (fun _ _ => le_rfl)
  obtain ⟨hfr1, hwd1, _, _, _, hreg1⟩ := mem_support_randFillPMF hy1
  have hL1 : ∀ i, (y1.addressSpaces i).frontier ≤ peakBound i := fun i => (hfr1 i).le.trans (hL i)
  have hy1_end : y1.regs rEnd = hashBase + 1 :=
    (hreg1 rEnd hpe.symm hev).trans (by simp [x1, hem])
  refine .seq_pure (dist_of_eq_peak hL1 CodeExecPeak.copy) ?_
  refine .seq_pure (y := (y1.set rPtr (y1.regs rEnd)).set rEnd (hashBase + 1 + L'))
    (dist_of_eq_peak hL1 (CodeExecPeak.exactBin (x := y1.set rPtr (y1.regs rEnd))
      (v := hashBase + 1 + L')
      (by simp [BinOp.evalExact, hpe.symm, hwp, hy1_end, hreg1 rBotWords hwp hwv, x1, hwm,
        hwe, hwo, hbot, L']) (by fits))) ?_
  refine .seq_pure (dist_of_eq_peak hL1 (CodeExecPeak.copy (x := _))) ?_
  rw [show ((y1.set rPtr (y1.regs rEnd)).set rEnd (hashBase + 1 + L')).set rMask
      (((y1.set rPtr (y1.regs rEnd)).set rEnd (hashBase + 1 + L')).regs rMaskC) = x2 y1 by
    simp [x2, hy1_end, hce, hcp, hreg1 rMaskC hcp hcv, x1, hcm, hco, hmaskC]]
  exact randFillLoop_codeExecDist L' (x := x2 y1) hd5 (hwidth.trans_eq (hwd1 t).symm) hL1
    (le_trans (by omega) (hfr.trans_eq (hfr1 t).symm))
    (by fits) (by clear * - hc_lt; fits) (by simp [x2, hpm, hpe]) (by simp [x2, hem])
    (by simp [x2]) (by simp [x2, hko.symm, heo.symm, hpo.symm, hreg1 rOne hpo.symm hov, x1])

end Resample

end Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
