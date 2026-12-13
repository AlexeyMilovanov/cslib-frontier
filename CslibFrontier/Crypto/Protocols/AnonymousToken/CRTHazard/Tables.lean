/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import Mathlib.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeftKernel
import CslibFrontier.Tactic.UniformRelabel

/-!
# CRT garbled mask tables, uniform parity rejection, and single-guess `H5` distinguisher

This module supplies the uniform parity-rejection lemmas and the FAEST-style CRT garbled mask table
abstraction together with the `kGates`-query `H5` prefix distinguisher `crtPrefixTest` used by
`CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard`.

## Main definitions

* `H5Query`, `H5Query.equivProd`, `H5Spec`: random-oracle query record and oracle specification for
  `H5`.
* `CRTMaskTable`, `honestCRTMaskTable`, `candidateLabel`, `CRTMaskTable.reconstruct`,
  `runOnHonestCRTTable`: CRT garbled mask table model, candidate Free-XOR label reconstruction, and
  honest-table execution.
* `crtPrefixEval`, `crtPrefixTest`: deterministic evaluation and `kGates`-query `H5` parity test.

## Main results

* `parityCheck_map_uniformOfFintype`, `multiMask_parityCheck_map_uniformOfFintype`,
  `parityCheck_uniform_zero_prob`, `multiMask_parityCheck_uniform_zero_prob`: exact uniform
  false-positive rates `(|K|⁻¹) ^ r` and `(2 : ℝ≥0∞)⁻¹ ^ (nMask * r)` via surjective parity checks.
* `honestCRTMaskTable_reconstruct_true`, `candidateLabel_ne_of_ne`: exact reconstruction and
  candidate-label separation identities.
* `crtPrefixTest_isQueryBounded`, `crtPrefixTest_honest_true`,
  `crtPrefixTest_uniform_shift_prob`, `crtPrefixTest_wrong_guess_prob`: `kGates`-query soundness and
  completeness of `crtPrefixTest`.

## Implementation notes

* Uniform parity rejection (`UniformParity`) decomposes
  `(Fin m → K) ≃ ker H.mulVecLin × (Fin r → K)` via a choice section of a surjective
  parity-check matrix `H`.
* Single-guess soundness (`crtPrefixTest_wrong_guess_prob`) isolates the `kGates` candidate-query
  image of `gateQueryEmbedding`, splits `H5` into independent draws outside and on that image,
  and pushes the inner draws through `crtPrefixTest_uniform_shift_prob`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`), Spending
  (`#spending`), and Proof status (`#proof-status`).
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], §§3.1–3.3 (pp. 13–18),
  §6 (pp. 35–43, Figs. 6.1–6.3), and §10.10 (pp. 115–121) for CRT VOLE masks and Free-XOR label
  derivation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.CRTHazard

open Probability
open Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv
  uniformOfFintype_prod_map_snd)
open scoped Matrix ENNReal

/-! ### Uniform parity rejection over surjective parity-check matrices -/

section UniformParity

variable {K : Type*} [Field K] {m r : ℕ} [Fintype K]

/-- Decomposition `(Fin m → K) ≃ ker H.mulVecLin × (Fin r → K)` from surjectivity of `H`. -/
private noncomputable def kernelSliceEquiv {H : Matrix (Fin r) (Fin m) K}
    (hsurj : Function.Surjective H.mulVecLin) :
    (Fin m → K) ≃ (LinearMap.ker H.mulVecLin) × (Fin r → K) :=
  let sec : (Fin r → K) → (Fin m → K) := fun z => Classical.choose (hsurj z)
  have hsec : ∀ z, H *ᵥ (sec z) = z := fun z => Classical.choose_spec (hsurj z)
  { toFun := fun y =>
      (⟨y - sec (H *ᵥ y), by
        change H.mulVecLin (y - sec (H *ᵥ y)) = 0
        rw [map_sub]
        change H *ᵥ y - H *ᵥ sec (H *ᵥ y) = 0
        rw [hsec, sub_self]⟩, H *ᵥ y)
    invFun := fun p => p.1.val + sec p.2
    left_inv := fun y => sub_add_cancel _ _
    right_inv := fun p => by
      have hp : H *ᵥ (p.1.val + sec p.2) = p.2 := by
        change H.mulVecLin (p.1.val + sec p.2) = p.2
        rw [map_add, (LinearMap.mem_ker.mp p.1.property), zero_add]
        exact hsec p.2
      apply Prod.ext
      · apply Subtype.ext
        change (p.1.val + sec p.2) - sec (H *ᵥ (p.1.val + sec p.2)) = p.1.val
        rw [hp, add_sub_cancel_right]
      · exact hp }

/-- Pushing a uniform input vector through a surjective matrix gives the uniform output law. -/
theorem parityCheck_map_uniformOfFintype {H : Matrix (Fin r) (Fin m) K}
    (hsurj : Function.Surjective H.mulVecLin) :
    (uniformOfFintype (Fin m → K)).map H.mulVec = uniformOfFintype (Fin r → K) := by
  classical
  have : Fintype ↥H.mulVecLin.ker := Fintype.ofFinite _
  let e := kernelSliceEquiv hsurj
  have hcomp : H.mulVec = Prod.snd ∘ e := rfl
  rw [hcomp, ← _root_.PMF.map_comp, uniformOfFintype_map_equiv e]
  exact uniformOfFintype_prod_map_snd

/-- Pushing `nMask` i.i.d. uniform vectors through a surjective matrix gives `nMask` i.i.d.
uniform syndromes. -/
theorem multiMask_parityCheck_map_uniformOfFintype {nMask : ℕ}
    {H : Matrix (Fin r) (Fin m) K} (hsurj : Function.Surjective H.mulVecLin) :
    (uniformOfFintype (Fin nMask → Fin m → K)).map (fun y mask => H *ᵥ y mask) =
      uniformOfFintype (Fin nMask → Fin r → K) := by
  classical
  have : Fintype ↥H.mulVecLin.ker := Fintype.ofFinite _
  let e := kernelSliceEquiv hsurj
  let ePi : (Fin nMask → Fin m → K) ≃
      (Fin nMask → LinearMap.ker H.mulVecLin) × (Fin nMask → Fin r → K) :=
    { toFun := fun y => (fun mask => (e (y mask)).1, fun mask => (e (y mask)).2)
      invFun := fun p mask => e.symm (p.1 mask, p.2 mask)
      left_inv := fun y => funext fun mask => e.left_inv (y mask)
      right_inv := fun p => Prod.ext
        (funext fun mask => congrArg Prod.fst (e.right_inv (p.1 mask, p.2 mask)))
        (funext fun mask => congrArg Prod.snd (e.right_inv (p.1 mask, p.2 mask))) }
  have hcomp : (fun (y : Fin nMask → Fin m → K) mask => H *ᵥ y mask) = Prod.snd ∘ ePi := rfl
  rw [hcomp, ← _root_.PMF.map_comp, uniformOfFintype_map_equiv ePi]
  exact uniformOfFintype_prod_map_snd

variable [DecidableEq K]

/-- A uniform vector passes `r` independent parity checks with probability `(|K|⁻¹) ^ r`. -/
theorem parityCheck_uniform_zero_prob {H : Matrix (Fin r) (Fin m) K}
    (hsurj : Function.Surjective H.mulVecLin) :
    ((uniformOfFintype (Fin m → K)).map (fun y => decide (H *ᵥ y = 0))) true =
      ((Fintype.card K : ℝ≥0∞)⁻¹) ^ r := by
  change ((uniformOfFintype (Fin m → K)).map
    ((fun z : Fin r → K => decide (z = 0)) ∘ H.mulVec)) true = _
  rw [← _root_.PMF.map_comp, parityCheck_map_uniformOfFintype hsurj, _root_.PMF.map_apply,
    tsum_eq_single (0 : Fin r → K) (fun z hz => by simp [hz])]
  simp [uniformOfFintype_apply, ENNReal.inv_pow]

/-- Across `nMask` i.i.d. uniform vectors over `ZMod 2`, all `nMask * r` parity checks pass
simultaneously with probability `2⁻¹ ^ (nMask * r)`. -/
theorem multiMask_parityCheck_uniform_zero_prob {nMask : ℕ}
    {H : Matrix (Fin r) (Fin m) (ZMod 2)} (hsurj : Function.Surjective H.mulVecLin) :
    ((uniformOfFintype (Fin nMask → Fin m → ZMod 2)).map
        (fun y => decide (∀ mask, H *ᵥ y mask = 0))) true =
      (2 : ℝ≥0∞)⁻¹ ^ (nMask * r) := by
  have hmap : (fun y : Fin nMask → Fin m → ZMod 2 => decide (∀ mask, H *ᵥ y mask = 0)) =
      (fun z : Fin nMask → Fin r → ZMod 2 => decide (z = 0)) ∘ (fun y mask => H *ᵥ y mask) := by
    funext y
    simp [funext_iff]
  rw [hmap, ← _root_.PMF.map_comp, multiMask_parityCheck_map_uniformOfFintype hsurj,
    _root_.PMF.map_apply, tsum_eq_single 0 (fun z hz => by simp [hz])]
  simp [uniformOfFintype_apply, ZMod.card, ENNReal.inv_pow, ← pow_mul, mul_comm]

end UniformParity

/-! ### CRT garbled mask tables and query-bounded `H5` distinguishers -/

section CRTTables

/-- Query record for the `H5` random oracle `(iv, gate, label) ↦ maskBits`. -/
structure H5Query (IV : Type) (nMult lam : ℕ) where
  /-- Per-proof initialization vector `iv`. -/
  iv : IV
  /-- CRT multiplication gate index `e`. -/
  gate : Fin nMult
  /-- Candidate Free-XOR wire label `L`. -/
  label : Fin lam → ZMod 2
  deriving DecidableEq

/-- Equivalence between `H5Query` and its flat tuple, for `Fintype` enumeration. -/
def H5Query.equivProd (IV : Type) (nMult lam : ℕ) :
    H5Query IV nMult lam ≃ IV × Fin nMult × (Fin lam → ZMod 2) where
  toFun q := (q.iv, q.gate, q.label)
  invFun | (iv, gate, label) => ⟨iv, gate, label⟩
  left_inv _ := rfl
  right_inv | (_, _, _) => rfl

instance (IV : Type) [Fintype IV] (nMult lam : ℕ) : Fintype (H5Query IV nMult lam) :=
  Fintype.ofEquiv _ (H5Query.equivProd IV nMult lam).symm

/-- Oracle specification for `H5`. -/
abbrev H5Spec (IV : Type) (nMult lam nMask : ℕ) :
    OracleSpec (H5Query IV nMult lam) :=
  fun _ => Fin nMask → ZMod 2

/-- A CRT garbled mask table generated under witness prefix `wPrefix`. -/
structure CRTMaskTable (IV : Type) (nMult lam nMask : ℕ) where
  /-- Per-proof initialization vector `iv`. -/
  iv : IV
  /-- Verifier-reconstructed active Free-XOR label `L'_e` for each gate `e`. -/
  activeLabel : Fin nMult → (Fin lam → ZMod 2)
  /-- Prefix correction string `d[0..lam) = w[0..lam) ⊕ u[0..lam)`. -/
  dPrefix : Fin lam → ZMod 2
  /-- Encrypted CRT multiplication-mask rows `cmult[m, e]`. -/
  cmult : Fin nMask → Fin nMult → ZMod 2

/-- Construct an honest CRT mask table from zero-labels `L0`, offset `uPrefix`, witness prefix
`wPrefix`, active gate bits `active`, CRT gate matrix `F`, mask inputs `maskInput`, and `H5`. -/
@[expose] def honestCRTMaskTable {IV : Type} {nMult lam nMask : ℕ}
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix wPrefix : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2))
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
    CRTMaskTable IV nMult lam nMask where
  iv := iv
  activeLabel := fun e => if active e then L0 e + uPrefix else L0 e
  dPrefix := wPrefix + uPrefix
  cmult := fun mask e =>
    h5 ⟨iv, e, L0 e⟩ mask + h5 ⟨iv, e, L0 e + uPrefix⟩ mask + (F *ᵥ maskInput mask) e

/-- Candidate complementary Free-XOR label derived from `tbl` and prefix guess `wStar`. -/
@[expose] def candidateLabel {IV : Type} {nMult lam nMask : ℕ}
    (tbl : CRTMaskTable IV nMult lam nMask) (wStar : Fin lam → ZMod 2)
    (e : Fin nMult) : Fin lam → ZMod 2 :=
  tbl.activeLabel e + tbl.dPrefix + wStar

/-- Every vector over `ZMod 2` is its own additive inverse. -/
theorem zmod2_vec_add_self {lam : ℕ} (x : Fin lam → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

variable {IV : Type} {nMult lam nMask kGates rSub : ℕ}

/-- Reconstruct gate `(mask, e)`'s CRT mask bit from `tbl`, `h5`, and prefix guess `wStar`. -/
@[expose] def CRTMaskTable.reconstruct (tbl : CRTMaskTable IV nMult lam nMask)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (wStar : Fin lam → ZMod 2) (mask : Fin nMask) (e : Fin nMult) : ZMod 2 :=
  tbl.cmult mask e + h5 ⟨tbl.iv, e, tbl.activeLabel e⟩ mask +
    h5 ⟨tbl.iv, e, candidateLabel tbl wStar e⟩ mask

/-- Run an `H5`-querying distinguisher `A` on an honest CRT mask table and its active-label `H5`
hashes under oracle function `h5`. -/
@[expose] noncomputable def runOnHonestCRTTable
    (sub : Fin kGates ↪ Fin nMult) (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix wPrefix : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2))
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (A : CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
      ProbOracleComp (H5Spec IV nMult lam nMask) Bool) : Game :=
  let tbl := honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5
  ProbComp.eval
    ((A tbl fun i => h5 ⟨iv, sub i, tbl.activeLabel (sub i)⟩).run fun q => pure (h5 q))

/-- For `wStar = wPrefix`, the candidate label equals the complementary label of
`honestCRTMaskTable`, so active and candidate `H5` values recover `F *ᵥ maskInput mask`
exactly. -/
theorem honestCRTMaskTable_reconstruct_true
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix wPrefix : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2))
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) (mask : Fin nMask) (e : Fin nMult) :
    (honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5).reconstruct
        h5 wPrefix mask e =
      (F *ᵥ maskInput mask) e := by
  set tbl := honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5
  dsimp only [CRTMaskTable.reconstruct]
  have hcand : candidateLabel tbl wPrefix e = tbl.activeLabel e + uPrefix := by
    simp only [candidateLabel, tbl, honestCRTMaskTable]
    rw [add_comm wPrefix uPrefix, ← add_assoc, add_assoc _ wPrefix, zmod2_vec_add_self, add_zero]
  have hpair : h5 ⟨tbl.iv, e, tbl.activeLabel e⟩ mask +
      h5 ⟨tbl.iv, e, tbl.activeLabel e + uPrefix⟩ mask =
      h5 ⟨iv, e, L0 e⟩ mask + h5 ⟨iv, e, L0 e + uPrefix⟩ mask := by
    dsimp only [tbl, honestCRTMaskTable]
    cases active e
    · simp
    · simp only [↓reduceIte, add_assoc, zmod2_vec_add_self, add_zero]
      exact add_comm _ _
  rw [hcand, add_assoc _ (h5 _ _) (h5 _ _), hpair]
  dsimp only [tbl, honestCRTMaskTable]
  rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- Whenever a guess `wStar ≠ wPrefix` and `wPrefix + uPrefix + wStar ≠ 0`, its candidate label
differs from both `L0 e` and `L0 e + uPrefix` at every gate `e`. -/
theorem candidateLabel_ne_of_ne
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix wPrefix wStar : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2))
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2)
    (hne : wStar ≠ wPrefix)
    (hnonzero : wPrefix + uPrefix + wStar ≠ 0)
    (e : Fin nMult) :
    candidateLabel (honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5) wStar e ≠
        L0 e ∧
      candidateLabel (honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5) wStar e ≠
        L0 e + uPrefix := by
  let tbl := honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5
  have hact_diff : candidateLabel tbl wStar e ≠ tbl.activeLabel e := fun heq => by
    rw [candidateLabel, add_assoc] at heq
    exact hnonzero (add_left_cancel (heq.trans (add_zero _).symm))
  have hother : candidateLabel tbl wStar e ≠ tbl.activeLabel e + uPrefix := fun heq => by
    dsimp only [candidateLabel, tbl, honestCRTMaskTable] at heq
    rw [add_assoc, add_right_comm wPrefix uPrefix wStar] at heq
    have hdiff : wPrefix + wStar = 0 :=
      add_right_cancel ((add_left_cancel heq).trans (zero_add uPrefix).symm)
    exact hne (funext fun i => (CharTwo.add_eq_zero.mp (congrFun hdiff i)).symm)
  dsimp only [tbl, honestCRTMaskTable] at hact_diff hother
  cases hact : active e <;>
    simp only [hact, Bool.false_eq_true, ↓reduceIte, add_assoc, zmod2_vec_add_self,
      add_zero] at hact_diff hother
  exacts [⟨hact_diff, hother⟩, ⟨hother, hact_diff⟩]

/-- Deterministic parity evaluation of a candidate prefix `wStar` against `kGates` subcircuit gates
given an `H5` oracle function. -/
def crtPrefixEval
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) (wStar : Fin lam → ZMod 2) : Bool :=
  let cand : Fin nMask → Fin kGates → ZMod 2 := fun mask i =>
    tbl.cmult mask (sub i) + hActive i mask +
      h5 ⟨tbl.iv, sub i, candidateLabel tbl wStar (sub i)⟩ mask
  decide (∀ mask, Hsub *ᵥ cand mask = 0)

/-- Auxiliary recursion querying `H5` on the first `m` selected gates. -/
private def queryH5Prefix (nMask : ℕ)
    (q : Fin kGates → H5Query IV nMult lam) :
    (m : ℕ) → m ≤ kGates →
      ProbOracleComp (H5Spec IV nMult lam nMask) (Fin m → Fin nMask → ZMod 2)
  | 0, _ => pure Fin.elim0
  | m + 1, hm => do
      let prev ← queryH5Prefix nMask q m (Nat.le_of_succ_le hm)
      let cur ← ProbOracleComp.query (q ⟨m, hm⟩)
      return Fin.snoc prev cur

private theorem queryH5Prefix_isQueryBounded (nMask : ℕ)
    (q : Fin kGates → H5Query IV nMult lam) :
    ∀ (m : ℕ) (hm : m ≤ kGates), (queryH5Prefix nMask q m hm).IsQueryBounded m
  | 0, _ => by simpa [queryH5Prefix] using OracleComp.IsCostBounded.pure Fin.elim0 0
  | m + 1, hm => by
      dsimp only [queryH5Prefix]
      exact (queryH5Prefix_isQueryBounded nMask q m (Nat.le_of_succ_le hm)).bind fun prev =>
        (ProbOracleComp.IsQueryBounded.query (spec := H5Spec IV nMult lam nMask)
          (q ⟨m, hm⟩)).bind fun cur =>
          OracleComp.IsCostBounded.pure (Fin.snoc (α := fun _ => Fin nMask → ZMod 2) prev cur) 0

private theorem queryH5Prefix_run
    (q : Fin kGates → H5Query IV nMult lam) (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
    ∀ (m : ℕ) (hm : m ≤ kGates),
      (queryH5Prefix nMask q m hm).run (fun x => pure (h5 x)) =
        pure fun i : Fin m => h5 (q ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
  | 0, _ => by
      simp only [queryH5Prefix, ProbOracleComp.run_pure]
      exact congrArg pure (funext fun i => i.elim0)
  | m + 1, hm => by
      simp only [queryH5Prefix, ProbOracleComp.run_bind,
        queryH5Prefix_run q h5 m (Nat.le_of_succ_le hm),
        ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
      refine congrArg pure (funext fun i => ?_)
      cases i using Fin.lastCases <;> simp

/-- The `kGates`-query `H5` prefix distinguisher: queries `H5` on each gate `sub i` with
candidate label `candidateLabel tbl wStar (sub i)` and checks all `nMask * rSub` parities. -/
def crtPrefixTest
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (wStar : Fin lam → ZMod 2) : ProbOracleComp (H5Spec IV nMult lam nMask) Bool := do
  let hStars ← queryH5Prefix nMask (fun i => ⟨tbl.iv, sub i, candidateLabel tbl wStar (sub i)⟩)
    kGates le_rfl
  let cand : Fin nMask → Fin kGates → ZMod 2 := fun mask i =>
    tbl.cmult mask (sub i) + hActive i mask + hStars i mask
  return decide (∀ mask, Hsub *ᵥ cand mask = 0)

/-- `crtPrefixTest` makes at most `kGates` queries to `H5`. -/
theorem crtPrefixTest_isQueryBounded
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (wStar : Fin lam → ZMod 2) :
    (crtPrefixTest sub Hsub tbl hActive wStar).IsQueryBounded kGates := by
  dsimp only [crtPrefixTest]
  exact (queryH5Prefix_isQueryBounded nMask _ kGates le_rfl).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Deterministic execution of `crtPrefixTest` against `h5` computes `crtPrefixEval`. -/
theorem crtPrefixTest_run
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) (wStar : Fin lam → ZMod 2) :
    (crtPrefixTest sub Hsub tbl hActive wStar).run (fun q => pure (h5 q)) =
      pure (crtPrefixEval sub Hsub tbl hActive h5 wStar) := by
  simp only [crtPrefixTest, crtPrefixEval, ProbOracleComp.run_bind, queryH5Prefix_run,
    ProbOracleComp.run_pure, pure_bind]

/-- Completeness: on the true witness prefix `wPrefix`, `crtPrefixTest` accepts with probability
`1` under any `H5` function provided `Hsub` annihilates `F.submatrix sub id`. -/
theorem crtPrefixTest_honest_true
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix wPrefix : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin lam → ZMod 2))
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
    runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
        (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wPrefix) =
      PMF.pure true := by
  dsimp only [runOnHonestCRTTable]
  rw [crtPrefixTest_run, ProbComp.eval_pure]
  congr 1
  simp only [crtPrefixEval, decide_eq_true_eq]
  intro mask
  let tbl := honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput h5
  have hvec : (fun i : Fin kGates => tbl.cmult mask (sub i) +
      h5 ⟨iv, sub i, tbl.activeLabel (sub i)⟩ mask +
      h5 ⟨tbl.iv, sub i, candidateLabel tbl wPrefix (sub i)⟩ mask) =
      F.submatrix sub id *ᵥ maskInput mask := by
    funext i
    simpa [tbl, CRTMaskTable.reconstruct, honestCRTMaskTable, Matrix.submatrix_apply,
      Matrix.mulVec, dotProduct] using honestCRTMaskTable_reconstruct_true iv L0 uPrefix wPrefix
        active F maskInput h5 mask (sub i)
  exact hvec ▸ Matrix.parityCheck_mulVec_of_eq_zero hHF (maskInput mask)

/-- Helper factoring `Fin kGates ↪ H5Query IV nMult lam` for distinct `sub` gates. -/
private def gateQueryEmbedding
    (iv : IV) (sub : Fin kGates ↪ Fin nMult) (cand : Fin nMult → Fin lam → ZMod 2) :
    Fin kGates ↪ H5Query IV nMult lam where
  toFun i := ⟨iv, sub i, cand (sub i)⟩
  inj' _ _ hij := sub.injective (congrArg H5Query.gate hij)

/-- Any function `f` differing pointwise from `candFun` avoids the `gateQueryEmbedding` image. -/
private theorem not_mem_gateQueryEmbedding_image [DecidableEq IV]
    (iv : IV) (sub : Fin kGates ↪ Fin nMult) (candFun f : Fin nMult → Fin lam → ZMod 2)
    (hf : ∀ e, candFun e ≠ f e) (e : Fin nMult) :
    (⟨iv, e, f e⟩ : H5Query IV nMult lam) ∉
      Finset.univ.image (gateQueryEmbedding iv sub candFun) := by
  intro hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  exact hf (sub i) ((congrArg H5Query.label hi).trans (congrArg f (congrArg H5Query.gate hi).symm))

/-- Bijection between `Fin kGates` and the finite image of `gateQueryEmbedding`. -/
private noncomputable def gateQueryEmbeddingEquiv [DecidableEq IV]
    (iv : IV) (sub : Fin kGates ↪ Fin nMult) (candFun : Fin nMult → Fin lam → ZMod 2) :
    Fin kGates ≃ Finset.univ.image (gateQueryEmbedding iv sub candFun) :=
  Equiv.ofBijective
    (fun i => ⟨gateQueryEmbedding iv sub candFun i,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe,
        Finset.card_image_of_injective _ (gateQueryEmbedding iv sub candFun).injective,
        Finset.card_univ]
      exact ⟨fun _ _ h => (gateQueryEmbedding iv sub candFun).injective (congrArg Subtype.val h),
        rfl⟩)

/-- Shared parity-check acceptance bound: whenever a uniform sample `x : α` induces uniformly
distributed evaluation vectors `extract x` shifted by a fixed `base`, `crtPrefixTest` accepts with
probability `2⁻¹ ^ (nMask * rSub)`. -/
theorem crtPrefixTest_uniform_shift_prob {α : Type} [Fintype α] [Nonempty α]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (tblOf : α → CRTMaskTable IV nMult lam nMask)
    (hActiveOf : α → Fin kGates → Fin nMask → ZMod 2)
    (h5Of : α → H5Query IV nMult lam → Fin nMask → ZMod 2)
    (wStar : Fin lam → ZMod 2)
    (extract : α → Fin nMask → Fin kGates → ZMod 2)
    (hextract : (uniformOfFintype α).map extract =
      uniformOfFintype (Fin nMask → Fin kGates → ZMod 2))
    (base : Fin nMask → Fin kGates → ZMod 2)
    (hcol : ∀ x mask i,
      (tblOf x).cmult mask (sub i) + hActiveOf x i mask +
        h5Of x ⟨(tblOf x).iv, sub i, candidateLabel (tblOf x) wStar (sub i)⟩ mask =
        extract x mask i + base mask i) :
    ((uniformOfFintype α).bind fun x =>
      ProbComp.eval ((crtPrefixTest sub Hsub (tblOf x) (hActiveOf x) wStar).run
        (fun q => pure (h5Of x q)))) true =
      (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
  have hrun : ∀ x,
      ProbComp.eval ((crtPrefixTest sub Hsub (tblOf x) (hActiveOf x) wStar).run
        (fun q => pure (h5Of x q))) =
        PMF.pure (decide (∀ mask, Hsub *ᵥ (fun i => extract x mask i + base mask i) = 0)) := by
    intro x
    rw [crtPrefixTest_run, ProbComp.eval_pure]
    simp only [crtPrefixEval, hcol x]
  simp_rw [hrun]
  change ((uniformOfFintype α).map
    ((fun y => decide (∀ mask, Hsub *ᵥ (fun i => y mask i + base mask i) = 0)) ∘
      extract)) true = _
  rw [← _root_.PMF.map_comp, hextract]
  have hshift :
      ((uniformOfFintype (Fin nMask → Fin kGates → ZMod 2)).map
        fun y => decide (∀ mask, Hsub *ᵥ (fun i => y mask i + base mask i) = 0)) =
      (uniformOfFintype (Fin nMask → Fin kGates → ZMod 2)).map
        fun y => decide (∀ mask, Hsub *ᵥ y mask = 0) := by
    relabel_uniform (Equiv.addRight base)
  rw [hshift, multiMask_parityCheck_uniform_zero_prob hsurj]

private def gateQueryRowEquiv
    (nMask : ℕ) {I : Type*} (eIdx : Fin kGates ≃ I) :
    (I → Fin nMask → ZMod 2) ≃ (Fin nMask → Fin kGates → ZMod 2) :=
  { toFun := fun hIn mask i => hIn (eIdx i) mask
    invFun := fun y q mask => y mask (eIdx.symm q)
    left_inv := fun hIn => funext fun q => by simp
    right_inv := fun y => funext fun mask => funext fun i => by simp }

/-- Soundness against wrong guesses: in the uniform `H5` random-oracle model, conditioned on fixed
non-queried entries (outside the candidate labels), a wrong guess `wStar ≠ wPrefix` with
`dPrefix + wStar ≠ 0` passes all `nMask * rSub` parity checks with probability
`2⁻¹ ^ (nMask * rSub)`. -/
theorem crtPrefixTest_wrong_guess_prob [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix wPrefix wStar : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2))
    (hne : wStar ≠ wPrefix)
    (hnonzero : wPrefix + uPrefix + wStar ≠ 0) :
    ((uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
      runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
        (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)) true =
      (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
  let candFun : Fin nMult → Fin lam → ZMod 2 := fun e =>
    (if active e then L0 e + uPrefix else L0 e) + (wPrefix + uPrefix) + wStar
  let emb := gateQueryEmbedding iv sub candFun
  set I : Finset (H5Query IV nMult lam) := Finset.univ.image emb
  let eSplit := Equiv.piEquivPiSubtypeProd (fun q => q ∈ I)
    (fun _ : H5Query IV nMult lam => Fin nMask → ZMod 2)
  let unsplit := eSplit.symm
  let eIdx := gateQueryEmbeddingEquiv iv sub candFun
  let eIn := gateQueryRowEquiv nMask eIdx
  let test : (H5Query IV nMult lam → Fin nMask → ZMod 2) → PMF Bool := fun h5 =>
    runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
      (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)
  have hcand_ne (e : Fin nMult) := candidateLabel_ne_of_ne iv L0 uPrefix wPrefix wStar active F
    maskInput (fun _ _ => 0) hne hnonzero e
  have hnot₀ (e : Fin nMult) : (⟨iv, e, L0 e⟩ : H5Query IV nMult lam) ∉ I :=
    not_mem_gateQueryEmbedding_image iv sub candFun L0 (fun e => (hcand_ne e).1) e
  have hnot₁ (e : Fin nMult) : (⟨iv, e, L0 e + uPrefix⟩ : H5Query IV nMult lam) ∉ I :=
    not_mem_gateQueryEmbedding_image iv sub candFun (fun e => L0 e + uPrefix)
      (fun e => (hcand_ne e).2) e
  have hnotAct (e : Fin nMult) :
      (⟨iv, e, if active e then L0 e + uPrefix else L0 e⟩ : H5Query IV nMult lam) ∉ I := by
    cases active e <;> simp [hnot₀, hnot₁]
  have hbindSplit :
      (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind test =
        (uniformOfFintype (∀ q : {q // q ∉ I}, Fin nMask → ZMod 2)).bind fun hOut =>
          (uniformOfFintype (∀ q : I, Fin nMask → ZMod 2)).bind fun hIn =>
            test (unsplit (hIn, hOut)) := by
    relabel_uniform ((Equiv.prodComm _ _).trans eSplit.symm)
  change ((uniformOfFintype _).bind test) true = _
  rw [hbindSplit, PMF.bind_apply]
  have hconst (hOut : ∀ q : {q // q ∉ I}, Fin nMask → ZMod 2) :
      ((uniformOfFintype (∀ q : I, Fin nMask → ZMod 2)).bind fun hIn =>
        test (unsplit (hIn, hOut))) true = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
    let base : Fin nMask → Fin kGates → ZMod 2 := fun mask i =>
      hOut ⟨⟨iv, sub i, L0 (sub i)⟩, hnot₀ _⟩ mask +
      hOut ⟨⟨iv, sub i, L0 (sub i) + uPrefix⟩, hnot₁ _⟩ mask +
      (F *ᵥ maskInput mask) (sub i) +
      hOut ⟨⟨iv, sub i, if active (sub i) then L0 (sub i) + uPrefix else L0 (sub i)⟩,
        hnotAct _⟩ mask
    refine crtPrefixTest_uniform_shift_prob sub Hsub hsurj
      (fun hIn =>
        honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput (unsplit (hIn, hOut)))
      (fun hIn i => unsplit (hIn, hOut)
        ⟨iv, sub i, if active (sub i) then L0 (sub i) + uPrefix else L0 (sub i)⟩)
      (fun hIn => unsplit (hIn, hOut)) wStar (fun hIn mask i => hIn (eIdx i) mask)
      (uniformOfFintype_map_equiv eIn) base fun hIn mask i => ?_
    have hsubMem : emb i ∈ I := Finset.mem_image_of_mem emb (Finset.mem_univ i)
    change unsplit (hIn, hOut) ⟨iv, sub i, L0 (sub i)⟩ mask +
        unsplit (hIn, hOut) ⟨iv, sub i, L0 (sub i) + uPrefix⟩ mask +
        (F *ᵥ maskInput mask) (sub i) +
        unsplit (hIn, hOut)
          ⟨iv, sub i, if active (sub i) then L0 (sub i) + uPrefix else L0 (sub i)⟩ mask +
        unsplit (hIn, hOut) (emb i) mask = hIn (eIdx i) mask + base mask i
    rw [add_comm (hIn (eIdx i) mask) (base mask i)]
    simp [unsplit, eSplit, eIdx, gateQueryEmbeddingEquiv, emb, base, hnot₀, hnot₁, hnotAct, hsubMem]
  simp_rw [hconst]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end CRTTables

end Cslib.Crypto.AnonymousToken.CRTHazard
