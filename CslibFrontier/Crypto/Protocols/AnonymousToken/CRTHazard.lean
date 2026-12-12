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
import CslibFrontier.Tactic.ENNRealToReal

/-!
# FAEST v3 CRT witness-reuse hazard and witness-order repair for VOLE-ACT

This module formalizes the linear-algebraic parity leakage arising when FAEST-style CRT VOLE masks
reuse the first `lam` bits of a prover's witness as Free-XOR garbled-circuit label offsets,
together with the Issue-to-Spend and Spend-prefix unlinkability breaks under draft witness
ordering and the witness-order repair that places fresh uniform opening randomness first.

In `[VOLEACT2026]` (Protocol Specification / Initial Issuance and Spending), the Issuance witness
is listed as `(nf, r)` and the Spend witness as `(t, r, x, s, nf', t', r')`, without mandating
witness byte offsets or addressing CRT mask reuse (`[VOLEACT2026]` `#proof-status` leaves the
unlinkability proof open). When FAEST-style CRT VOLE masks (`[BaumEtAl2026FAEST]`, §§3.1–3.3 pp.
13–18, §6 pp. 35–43 / Figs. 6.1–6.3, and §10.10 Games `G6`–`G11` pp. 115–121 as background) reuse
the first `lam` witness bits as Free-XOR garbled-circuit label offsets, an `H5`-style garbling mask
check compressing `nMult` gate tables across `nMask` masks introduces an
`F : Matrix (Fin nMult) (Fin lam) (ZMod 2)` linear map. Whenever `F.rank < nMult` (in particular
whenever `lam < nMult`), `Fᵀ` has a nontrivial kernel of dimension at least `nMult - lam`, exposing
linear parity equations satisfied identically by any valid witness prefix and rejecting independent
random guesses with probability `(2 : ℝ≥0∞)⁻¹ ^ (nMask * r)` across `r` independent parity checks
(for example, `nMult = 312`, `lam = 128`, `nMask = 12`, `r = 14`, `kGates = 27` in illustrative CRT
parameters; FAEST-128s uses `nmult = 312` and `nmask = dzk + 3`).

This formalization, its matrix bounds, random-oracle `H5` distinguishers, query bounds,
unlinkability games, and witness-order repair statements are original to this library as finite,
query-bounded steps (`#7068`); asymptotic PPT certificates and concrete circuit lookup tables
are outside this module's scope. Empty/zero-width parameterizations (`nMask = 0`, `rSub = 0`, or
`nMult ≤ lam`) are admitted and degenerate to trivial `0 ≤ advantage` or `0 ≤ leftKernelDim`
bounds.

## Main definitions

* `CRTMaskTable`, `honestCRTMaskTable`, `candidateLabel`, `CRTMaskTable.reconstruct`,
  `runOnHonestCRTTable`: CRT garbled mask table model, active/complementary Free-XOR label
  reconstruction from prefix guess `wStar`, and honest-table oracle execution.
* `crtPrefixEval`, `crtPrefixTest`: deterministic evaluation and `kGates`-query `H5` parity test.
* `crtIssueSpendGame`, `crtIssueSpendAdversary`: Issue-to-Spend unlinkability break when `nf`
  occupies the CRT prefix.
* `crtSpendPrefixTest`, `packBalancePrefix`, `balancePrefixGuesses`,
  `crtSpendBalancePrefixGame`: Spend-time brute-force distinguisher over trailing randomness
  when public balance `t` enters the CRT prefix.
* `rFirstCRTMaskView`, `rFirstDecoupledView`, `witnessKnowingRealGame`,
  `witnessKnowingSimGame`: witness-order repair placing fresh uniform opening `r` in the first
  `lam` prefix bits and the witness-knowing real/simulated distinguisher games.

## Main results

* `parityCheck_map_uniformOfFintype`, `parityCheck_uniform_zero_prob`,
  `multiMask_parityCheck_uniform_zero_prob`: exact uniform false-positive rates `(|K|⁻¹) ^ r` and
  `(2 : ℝ≥0∞)⁻¹ ^ (nMask * r)` (relying on generic `[Field K]` left-kernel results from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.LeftKernel`).
* `crtPrefixTest_isQueryBounded`, `crtPrefixTest_honest_true`, `crtPrefixTest_wrong_guess_prob`:
  `kGates`-query soundness and completeness of the `H5` prefix distinguisher.
* `crtIssueSpendAdversary_isQueryBounded`, `crtIssueSpendAdversary_advantage_ge`: Issue-to-Spend
  unlinkability break when `nf` sits in the CRT prefix (accounting for the `d₀ = nf₁` collision).
* `crtSpendPrefixTest_isQueryBounded`, `crtSpendPrefixTest_correct`,
  `crtSpendPrefixTest_wrong_t_le`, `crtSpendBalancePrefix_advantage_ge`: Spend-time `(t, r_lo)`
  brute-force distinguishing bound.
* `rFirstCRTMaskView_eq_decoupled`, `rFirstCRTMaskView_eq`, `rFirst_breaks_witnessKnowingZK`:
  placing uniform `r` first makes the `H5`-unqueried CRT view equal `rFirstDecoupledView`
  and independent of semantic metadata (`Game.advantage = 0`), while a witness-knowing
  distinguisher given `r` still distinguishes real tables from uniform ones.

## Implementation notes

* Uniform parity rejection (`UniformParity`) decomposes
  `(Fin m → K) ≃ ker H.mulVecLin × (Fin r → K)` via a choice section of a surjective
  parity-check matrix `H`.
* Honest-table oracle experiments factor through `runOnHonestCRTTable` so completeness,
  single-guess soundness, and exhaustive Spend-prefix bounds share one interface.
* Single-guess soundness (`crtPrefixTest_wrong_guess_prob`) and witness-knowing separation
  (`rFirst_breaks_witnessKnowingZK`) both reduce to `crtPrefixTest_uniform_shift_prob`, which
  pushes a uniform shifted parity-check evaluation through
  `multiMask_parityCheck_uniform_zero_prob`.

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
open Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_bind_equiv
  uniformOfFintype_map_equiv uniformOfFintype_pi_map_comp_embedding uniformOfFintype_prod_map_snd)
open scoped Matrix ENNReal NNReal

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
private theorem crtPrefixTest_uniform_shift_prob {α : Type} [Fintype α] [Nonempty α]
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

private def gateQueryRowEquiv [DecidableEq IV]
    (nMask : ℕ) {iv : IV} {sub : Fin kGates ↪ Fin nMult} {candFun : Fin nMult → Fin lam → ZMod 2}
    (eIdx : Fin kGates ≃ Finset.univ.image (gateQueryEmbedding iv sub candFun)) :
    (∀ _ : Finset.univ.image (gateQueryEmbedding iv sub candFun), Fin nMask → ZMod 2) ≃
      (Fin nMask → Fin kGates → ZMod 2) :=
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
  classical
  let candFun : Fin nMult → Fin lam → ZMod 2 := fun e =>
    (if active e then L0 e + uPrefix else L0 e) + (wPrefix + uPrefix) + wStar
  let emb := gateQueryEmbedding iv sub candFun
  set I : Finset (H5Query IV nMult lam) := Finset.univ.image emb
  let eSplit := Equiv.piEquivPiSubtypeProd (fun q => q ∈ I)
    (fun _ : H5Query IV nMult lam => Fin nMask → ZMod 2)
  let unsplit := eSplit.symm
  let eIdx := gateQueryEmbeddingEquiv iv sub candFun
  let eIn := gateQueryRowEquiv nMask eIdx
  let test : (H5Query IV nMult lam → Fin nMask → ZMod 2) → Game := fun h5 =>
    runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
      (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)
  -- Phase 1: non-candidate queries (`L0 e`, `L0 e + uPrefix`, active labels) lie outside `I`.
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
  -- Phase 2: split `H5` into independent draws outside `I` and on `I`, then apply shift soundness.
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
      (fun hIn => honestCRTMaskTable iv L0 uPrefix wPrefix active F maskInput (unsplit (hIn, hOut)))
      (fun hIn i => unsplit (hIn, hOut)
        ⟨iv, sub i, if active (sub i) then L0 (sub i) + uPrefix else L0 (sub i)⟩)
      (fun hIn => unsplit (hIn, hOut)) wStar (fun hIn mask i => hIn (eIdx i) mask)
      (uniformOfFintype_map_equiv eIn) base fun hIn mask i => ?_
    have hsubMem : emb i ∈ I := Finset.mem_image_of_mem emb (Finset.mem_univ i)
    change unsplit (hIn, hOut) ⟨iv, sub i, L0 (sub i)⟩ mask +
        unsplit (hIn, hOut) ⟨iv, sub i, L0 (sub i) + uPrefix⟩ mask + (F *ᵥ maskInput mask) (sub i) +
        unsplit (hIn, hOut) ⟨iv, sub i, if active (sub i) then L0 (sub i) + uPrefix else L0 (sub i)⟩
          mask + unsplit (hIn, hOut) (emb i) mask = hIn (eIdx i) mask + base mask i
    rw [add_comm (hIn (eIdx i) mask) (base mask i)]
    simp [unsplit, eSplit, eIdx, gateQueryEmbeddingEquiv, emb, base, hnot₀, hnot₁, hnotAct, hsubMem]
  simp_rw [hconst]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Single-guess false-accept bound in the random `uPrefix` and `H5` model: for any `wStar ≠
wPrefix`, conditioning away the `2⁻¹ ^ lam` collision `wPrefix + uPrefix = wStar` bounds the
`crtPrefixTest` acceptance probability by `2⁻¹ ^ (nMask * rSub) + 2⁻¹ ^ lam`. -/
private theorem crtPrefixTest_wrong_guess_le [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (wPrefix wStar : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2)) (hne : wStar ≠ wPrefix) :
    ((uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
      (uniformOfFintype (Fin lam → ZMod 2)).bind fun uPrefix =>
        runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
          (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)) true ≤
      (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ lam := by
  rw [PMF.bind_comm, PMF.bind_apply]
  let badU : Fin lam → ZMod 2 := wPrefix + wStar
  calc (∑' uPrefix : Fin lam → ZMod 2,
        (uniformOfFintype (Fin lam → ZMod 2)) uPrefix *
        ((uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
          runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
            (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)) true)
      ≤ ∑' uPrefix : Fin lam → ZMod 2,
          (uniformOfFintype (Fin lam → ZMod 2)) uPrefix *
            ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + if uPrefix = badU then 1 else 0) := by
        refine tsum_le_tsum fun uPrefix => mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hu : uPrefix = badU
        · simp only [hu, ↓reduceIte]
          exact le_add_of_le_right (PMF.coe_le_one _ _)
        · have hnz : wPrefix + uPrefix + wStar ≠ 0 := fun h0 => hu (funext fun i =>
            CharTwo.add_eq_zero.mp (by
              simpa [badU, ← add_assoc, add_comm (uPrefix i) (wPrefix i)] using congrFun h0 i))
          simp [crtPrefixTest_wrong_guess_prob sub Hsub hsurj iv L0 uPrefix wPrefix wStar
            active F maskInput hne hnz, hu]
    _ = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (uniformOfFintype (Fin lam → ZMod 2)) badU := by
        simp_rw [mul_add, mul_ite, mul_one, mul_zero]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq, add_comm]
    _ = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ lam := by
        simp [uniformOfFintype_apply, ZMod.card, ENNReal.inv_pow]

end CRTTables

/-! ### Issue-to-Spend & Spend-prefix unlinkability breaks, and `r`-first repair -/

section UnlinkabilityBreaks

variable {IV Meta : Type} {nMult lam wBal wRand nMask kGates rSub : ℕ}

/-- The Issue-to-Spend prefix-leakage experiment when `nf` sits in the first `lam` bits of the
issuance witness: two distinct nullifiers `nf₀ ≠ nf₁` are issued using random `u₀, u₁` and `H5`;
then `nf_b` (`nf₀` when `b = false`, `nf₁` when `b = true`) is revealed to the adversary together
with both issuance CRT tables and verifier active-label hashes. -/
noncomputable def crtIssueSpendGame [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (iv₀ iv₁ : IV)
    (L0₀ L0₁ : Fin nMult → (Fin lam → ZMod 2))
    (active₀ active₁ : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput₀ maskInput₁ : Fin nMask → (Fin lam → ZMod 2))
    (nf₀ nf₁ : Fin lam → ZMod 2)
    (A : CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
      CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
      (Fin lam → ZMod 2) → ProbOracleComp (H5Spec IV nMult lam nMask) Bool)
    (b : Bool) : Game :=
  (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
    (uniformOfFintype (Fin lam → ZMod 2)).bind fun u₀ =>
      (uniformOfFintype (Fin lam → ZMod 2)).bind fun u₁ =>
        let tbl₀ := honestCRTMaskTable iv₀ L0₀ u₀ nf₀ active₀ F maskInput₀ h5
        let tbl₁ := honestCRTMaskTable iv₁ L0₁ u₁ nf₁ active₁ F maskInput₁ h5
        ProbComp.eval
          ((A tbl₀ (fun i => h5 ⟨iv₀, sub i, tbl₀.activeLabel (sub i)⟩)
              tbl₁ (fun i => h5 ⟨iv₁, sub i, tbl₁.activeLabel (sub i)⟩)
              (if b then nf₁ else nf₀)).run fun q => pure (h5 q))

/-- The `kGates`-query Issue-to-Spend distinguisher testing the revealed spend nullifier `nf`
against client `0`'s issuance CRT table `tbl₀`. -/
def crtIssueSpendAdversary
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2)) :
    CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
    CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
    (Fin lam → ZMod 2) → ProbOracleComp (H5Spec IV nMult lam nMask) Bool :=
  fun tbl₀ hAct₀ _ _ nf => crtPrefixTest sub Hsub tbl₀ hAct₀ nf

/-- `crtIssueSpendAdversary` makes at most `kGates` queries to `H5`. -/
theorem crtIssueSpendAdversary_isQueryBounded
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl₀ : CRTMaskTable IV nMult lam nMask) (hAct₀ : Fin kGates → Fin nMask → ZMod 2)
    (tbl₁ : CRTMaskTable IV nMult lam nMask) (hAct₁ : Fin kGates → Fin nMask → ZMod 2)
    (nf : Fin lam → ZMod 2) :
    (crtIssueSpendAdversary sub Hsub tbl₀ hAct₀ tbl₁ hAct₁ nf).IsQueryBounded kGates :=
  crtPrefixTest_isQueryBounded sub Hsub tbl₀ hAct₀ nf

/-- Issue-to-Spend CRT prefix break: whenever `nf₀ ≠ nf₁` and `Hsub * (F.submatrix sub id) = 0`
with surjective `Hsub.mulVecLin`, `crtIssueSpendAdversary` accepts `b = false` with probability `1`
and accepts `b = true` with probability at most `(2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ lam`, achieving
two-world advantage at least `1 - ((2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ lam)`. -/
theorem crtIssueSpendAdversary_advantage_ge [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv₀ iv₁ : IV) (L0₀ L0₁ : Fin nMult → (Fin lam → ZMod 2))
    (active₀ active₁ : Fin nMult → Bool)
    (maskInput₀ maskInput₁ : Fin nMask → (Fin lam → ZMod 2))
    {nf₀ nf₁ : Fin lam → ZMod 2} (hne : nf₁ ≠ nf₀) :
    1 - ((2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ lam) ≤
      (Game.advantage
        (crtIssueSpendGame sub iv₀ iv₁ L0₀ L0₁ active₀ active₁ F maskInput₀ maskInput₁
          nf₀ nf₁ (crtIssueSpendAdversary sub Hsub) false)
        (crtIssueSpendGame sub iv₀ iv₁ L0₀ L0₁ active₀ active₁ F maskInput₀ maskInput₁
          nf₀ nf₁ (crtIssueSpendAdversary sub Hsub) true) : ℝ) := by
  let g := crtIssueSpendGame sub iv₀ iv₁ L0₀ L0₁ active₀ active₁ F maskInput₀ maskInput₁
    nf₀ nf₁ (crtIssueSpendAdversary sub Hsub)
  have hfalse_succ : Game.succProbability (g false) = 1 := by
    have hstep (h5 u₀) :=
      crtPrefixTest_honest_true sub Hsub F hHF iv₀ L0₀ u₀ nf₀ active₀ maskInput₀ h5
    dsimp only [runOnHonestCRTTable] at hstep
    simp [g, crtIssueSpendGame, crtIssueSpendAdversary, hstep, PMF.bind_const, Game.succProbability]
  have htrue_le : (g true true) ≤ (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ lam := by
    simp only [g, crtIssueSpendGame, crtIssueSpendAdversary, ↓reduceIte, PMF.bind_const]
    exact crtPrefixTest_wrong_guess_le sub Hsub hsurj iv₀ L0₀ nf₀ nf₁ active₀ F maskInput₀ hne
  have htrue_succR : (Game.succProbability (g true) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ lam := by
    rw [Game.coe_succProbability]
    ennreal_to_real using htrue_le
  rw [Game.coe_advantage, hfalse_succ, NNReal.coe_one]
  exact le_trans (by linarith) (le_abs_self _)

/-- Pack a `wBal`-bit balance prefix `tBits` and a `wRand`-bit randomness slice `rBits` into
`(wBal + wRand)` CRT witness prefix bits. -/
def packBalancePrefix
    (tBits : Fin wBal → ZMod 2) (rBits : Fin wRand → ZMod 2) :
    Fin (wBal + wRand) → ZMod 2 :=
  Fin.append tBits rBits

/-- Left-injectivity of `packBalancePrefix`: equal encodings imply `t₀ = t₁`. -/
theorem packBalancePrefix_inj_left
    {t₀ t₁ : Fin wBal → ZMod 2} {r₀ r₁ : Fin wRand → ZMod 2}
    (h : packBalancePrefix t₀ r₀ = packBalancePrefix t₁ r₁) : t₀ = t₁ := by
  funext i
  simpa [packBalancePrefix, Fin.append_left] using congrFun h (Fin.castAdd wRand i)

/-- Exhaustive Spend-prefix parity test across a list of `lam`-bit prefix guesses `guesses`. -/
def crtSpendPrefixTest
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2) :
    List (Fin lam → ZMod 2) → ProbOracleComp (H5Spec IV nMult lam nMask) Bool
  | [] => pure false
  | w :: ws => do
      let hit ← crtPrefixTest sub Hsub tbl hActive w
      if hit then pure true else crtSpendPrefixTest sub Hsub tbl hActive ws

/-- `crtSpendPrefixTest` issues at most `guesses.length * kGates` `H5` queries. -/
theorem crtSpendPrefixTest_isQueryBounded
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (guesses : List (Fin lam → ZMod 2)) :
    (crtSpendPrefixTest sub Hsub tbl hActive guesses).IsQueryBounded
      (guesses.length * kGates) := by
  induction guesses with
  | nil => simpa [crtSpendPrefixTest] using OracleComp.IsCostBounded.pure false 0
  | cons w ws ih =>
      simp only [crtSpendPrefixTest, List.length_cons, Nat.succ_mul]
      have h1 := crtPrefixTest_isQueryBounded sub Hsub tbl hActive w
      refine (h1.bind fun hit => ?_).mono (Nat.le_of_eq (Nat.add_comm _ _))
      cases hit
      · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
      · exact (OracleComp.IsCostBounded.pure true 0).mono (Nat.zero_le _)

/-- Deterministic execution of `crtSpendPrefixTest` returns `guesses.any (crtPrefixEval ...)`. -/
theorem crtSpendPrefixTest_run
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) (guesses : List (Fin lam → ZMod 2)) :
    (crtSpendPrefixTest sub Hsub tbl hActive guesses).run (fun q => pure (h5 q)) =
      pure (guesses.any fun w => crtPrefixEval sub Hsub tbl hActive h5 w) := by
  induction guesses with
  | nil => simp [crtSpendPrefixTest]
  | cons w ws ih =>
      simp only [crtSpendPrefixTest, ProbOracleComp.run_bind, crtPrefixTest_run, pure_bind,
        List.any_cons]
      cases crtPrefixEval sub Hsub tbl hActive h5 w <;> simp [ih, ProbOracleComp.run_pure]

/-- Enumerate all `2 ^ wRand` guesses `packBalancePrefix tStar r` in deterministic order. -/
noncomputable def balancePrefixGuesses (wBal wRand : ℕ) (tStar : Fin wBal → ZMod 2) :
    List (Fin (wBal + wRand) → ZMod 2) :=
  (List.finRange (2 ^ wRand)).map fun idx =>
    packBalancePrefix tStar
      ((Fintype.equivFin (Fin wRand → ZMod 2)).symm
        (Fin.cast (by simp [ZMod.card]) idx))

/-- `balancePrefixGuesses wBal wRand tStar` has length `2 ^ wRand`. -/
@[simp] theorem length_balancePrefixGuesses (wBal wRand : ℕ) (tStar : Fin wBal → ZMod 2) :
    (balancePrefixGuesses wBal wRand tStar).length = 2 ^ wRand := by
  simp [balancePrefixGuesses]

/-- Every `packBalancePrefix tStar r` is listed in `balancePrefixGuesses wBal wRand tStar`. -/
theorem mem_balancePrefixGuesses (tStar : Fin wBal → ZMod 2)
    (r : Fin wRand → ZMod 2) :
    packBalancePrefix tStar r ∈ balancePrefixGuesses wBal wRand tStar := by
  simp only [balancePrefixGuesses, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fin.cast (by simp [ZMod.card]) (Fintype.equivFin (Fin wRand → ZMod 2) r), by simp⟩

/-- Candidates in `balancePrefixGuesses wBal wRand tStar` are disjoint from
`packBalancePrefix tReal rReal` whenever `tStar ≠ tReal`. -/
theorem mem_balancePrefixGuesses_ne {tStar tReal : Fin wBal → ZMod 2}
    (hne : tStar ≠ tReal) (rReal : Fin wRand → ZMod 2) :
    ∀ w ∈ balancePrefixGuesses wBal wRand tStar, w ≠ packBalancePrefix tReal rReal := by
  intro w hw heq
  simp only [balancePrefixGuesses, List.mem_map, List.mem_finRange, true_and] at hw
  obtain ⟨idx, rfl⟩ := hw
  exact hne (packBalancePrefix_inj_left heq)

/-- When `tStar = tReal`, `crtSpendPrefixTest` over `balancePrefixGuesses` succeeds with probability
`1` in at most `2 ^ wRand * kGates` queries. -/
theorem crtSpendPrefixTest_correct
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (uPrefix : Fin (wBal + wRand) → ZMod 2) (tReal : Fin wBal → ZMod 2)
    (rReal : Fin wRand → ZMod 2) (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    (h5 : H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2) :
    runOnHonestCRTTable sub iv L0 uPrefix (packBalancePrefix tReal rReal) active F maskInput h5
        (fun tbl hActive => crtSpendPrefixTest sub Hsub tbl hActive
          (balancePrefixGuesses wBal wRand tReal)) =
      PMF.pure true := by
  dsimp only [runOnHonestCRTTable]
  rw [crtSpendPrefixTest_run, ProbComp.eval_pure]
  congr 1
  rw [List.any_eq_true]
  refine ⟨packBalancePrefix tReal rReal, mem_balancePrefixGuesses tReal rReal, ?_⟩
  have h1 := crtPrefixTest_honest_true sub Hsub F hHF iv L0 uPrefix (packBalancePrefix tReal rReal)
    active maskInput h5
  dsimp only [runOnHonestCRTTable] at h1
  rw [crtPrefixTest_run, ProbComp.eval_pure] at h1
  simpa using congrArg (· true) h1

/-- When `tReal` differs from every balance candidate in `guesses`, a `crtSpendPrefixTest` scan
false-accepts with probability at most
`guesses.length * ((2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ (wBal + wRand))` in the random `uPrefix` +
`H5` model. -/
theorem crtSpendPrefixTest_wrong_t_le [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (tReal : Fin wBal → ZMod 2) (rReal : Fin wRand → ZMod 2)
    (active : Fin nMult → Bool) (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    (guesses : List (Fin (wBal + wRand) → ZMod 2))
    (hguesses : ∀ w ∈ guesses, w ≠ packBalancePrefix tReal rReal) :
    ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
      (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
        runOnHonestCRTTable sub iv L0 uPrefix (packBalancePrefix tReal rReal) active F maskInput h5
          (fun tbl hActive => crtSpendPrefixTest sub Hsub tbl hActive guesses)) true ≤
      (guesses.length : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) := by
  let wPrefix := packBalancePrefix tReal rReal
  induction guesses with
  | nil =>
      simp [runOnHonestCRTTable, crtSpendPrefixTest, ProbOracleComp.run_pure, ProbComp.eval_pure]
  | cons w ws ih =>
      -- Union-bound head guess `w` and tail `ws` inside the `(h5, uPrefix)` draws.
      have hterm_le :
          ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
            (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
              runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
                (fun tbl hAct => crtSpendPrefixTest sub Hsub tbl hAct (w :: ws))) true ≤
          ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
            (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
              runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
                (fun tbl hAct => crtPrefixTest sub Hsub tbl hAct w)) true +
          ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
            (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
              runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
                (fun tbl hAct => crtSpendPrefixTest sub Hsub tbl hAct ws)) true := by
        simp only [PMF.bind_apply]
        rw [← tsum_add]
        refine tsum_le_tsum fun h5 => ?_
        rw [← mul_add, ← tsum_add]
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun u => ?_) zero_le
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        simp only [runOnHonestCRTTable, crtSpendPrefixTest_run, crtPrefixTest_run,
          ProbComp.eval_pure, List.any_cons, PMF.pure_apply]
        cases crtPrefixEval sub Hsub _ _ h5 w <;> cases List.any ws _ <;> simp
      calc _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) +
              (ws.length : ℝ≥0∞) *
                ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) :=
            hterm_le.trans (add_le_add
              (crtPrefixTest_wrong_guess_le sub Hsub hsurj iv L0 wPrefix w active F maskInput
                (hguesses w List.mem_cons_self))
              (ih fun u hu => hguesses u (List.mem_cons_of_mem w hu)))
        _ = ((w :: ws).length : ℝ≥0∞) *
              ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) := by
            simp [List.length_cons, Nat.cast_add, add_mul, one_mul, add_comm]

/-- Spend-balance CRT prefix experiment: two distinct candidate balances `t₀ ≠ t₁` pack into the
leading `wBal` bits of `(t_b, r)` (`wBal + wRand` prefix bits), and the distinguisher receives the
resulting Spend CRT table and tests `t₀` by enumerating all `2 ^ wRand` trailing randomness
slices. -/
noncomputable def crtSpendBalancePrefixGame [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (active : Fin nMult → Bool) (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    (t₀ t₁ : Fin wBal → ZMod 2) (rReal : Fin wRand → ZMod 2) (b : Bool) : Game :=
  (uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
    (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun u =>
      runOnHonestCRTTable sub iv L0 u (packBalancePrefix (if b then t₁ else t₀) rReal) active F
        maskInput h5 (fun tbl hAct => crtSpendPrefixTest sub Hsub tbl hAct
          (balancePrefixGuesses wBal wRand t₀))

/-- When `t₀ ≠ t₁`, testing `balancePrefixGuesses wBal wRand t₀` (`2 ^ wRand * kGates` `H5`
queries) accepts `b = false` with probability `1` and false-accepts `b = true` with probability at
most `2 ^ wRand * ((2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ (wBal + wRand))`. -/
theorem crtSpendBalancePrefix_advantage_ge [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    {t₀ t₁ : Fin wBal → ZMod 2} (hne : t₀ ≠ t₁) (rReal : Fin wRand → ZMod 2) :
    1 - (2 : ℝ) ^ wRand * ((2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ (wBal + wRand)) ≤
      (Game.advantage
        (crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal false)
        (crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal true) : ℝ) := by
  let g := crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal
  have hfalse_succ : Game.succProbability (g false) = 1 := by
    have h1 (h5 u) :=
      crtSpendPrefixTest_correct sub Hsub F hHF iv L0 u t₀ rReal active maskInput h5
    simp [g, crtSpendBalancePrefixGame, h1, PMF.bind_const, Game.succProbability]
  have htrue_le : (g true true) ≤
      ((2 ^ wRand : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) := by
    simpa only [g, crtSpendBalancePrefixGame, ↓reduceIte, length_balancePrefixGuesses] using
      crtSpendPrefixTest_wrong_t_le sub Hsub hsurj iv L0 t₁ rReal active F maskInput
        (balancePrefixGuesses wBal wRand t₀) (mem_balancePrefixGuesses_ne hne rReal)
  have htrue_succR : (Game.succProbability (g true) : ℝ) ≤
      (2 : ℝ) ^ wRand * ((2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ (wBal + wRand)) := by
    rw [Game.coe_succProbability]
    ennreal_to_real at htrue_le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using htrue_le
  rw [Game.coe_advantage, hfalse_succ, NNReal.coe_one]
  exact le_trans (by linarith) (le_abs_self _)

/-- Witness-order repair view (in the witness-reuse CRT mode that reuses the witness prefix as the
CRT mask offset, placing fresh uniform opening `r` at
bytes `0..lam` and `H5` unqueried on complementary labels): given public `L0` and `active`, the
uniform opening `r`, uniform VOLE secret `u`, and uniform `H5` mask padding `hXor` produce
`dPrefix := r + u` and `cmult` shifted by `F *ᵥ maskInput metaData`. -/
noncomputable def rFirstCRTMaskView
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (metaData : Meta) : PMF (CRTMaskTable IV nMult lam nMask) := do
  let r ← uniformOfFintype (Fin lam → ZMod 2)
  let u ← uniformOfFintype (Fin lam → ZMod 2)
  let hXor ← uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)
  return {
    iv := iv
    activeLabel := fun e => if active e then L0 e + u else L0 e
    dPrefix := r + u
    cmult := fun mask e => hXor mask e + (F *ᵥ maskInput metaData mask) e }

/-- Idealized decoupled CRT table distribution (`G8.5`, this library's intermediate hop between
FAEST v3.0 Theorem 10.42's `G8` and `G9` in [BaumEtAl2026FAEST]) with uniform `dPrefix` and
`cmult`, independent of the witness opening `r`. -/
noncomputable def rFirstDecoupledView
    (iv : IV) (activeLabel : Fin nMult → (Fin lam → ZMod 2)) :
    PMF (CRTMaskTable IV nMult lam nMask) := do
  let d ← uniformOfFintype (Fin lam → ZMod 2)
  let c ← uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)
  return ⟨iv, activeLabel, d, c⟩

/-- When `H5` answers on active and complementary labels are uniform and fresh uniform opening
`r` is placed first, both `r ↦ r + u` and `hXor ↦ hXor + F *ᵥ maskInput metaData` are uniform
bijections, so `rFirstCRTMaskView` equals `(uniformOfFintype _).bind (fun u => rFirstDecoupledView
...)`, completely decoupling `(dPrefix, cmult)` from `u` and `metaData`. -/
theorem rFirstCRTMaskView_eq_decoupled
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (metaData : Meta) :
    rFirstCRTMaskView iv L0 active F maskInput metaData =
      (uniformOfFintype (Fin lam → ZMod 2)).bind fun u =>
        rFirstDecoupledView iv (fun e => if active e then L0 e + u else L0 e) := by
  dsimp only [rFirstCRTMaskView, rFirstDecoupledView, bind, pure]
  relabel_uniform (fun p => (p.2, p.1 + p.2)) with p
  relabel_uniform (fun f => f + fun mask e => (F *ᵥ maskInput metaData mask) e)

/-- Corollary: `rFirstCRTMaskView` is identically distributed across arbitrary semantic metadata
`meta₀` and `meta₁` once `r` is placed first and `H5` answers are unqueried. -/
theorem rFirstCRTMaskView_eq
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (meta₀ meta₁ : Meta) :
    rFirstCRTMaskView iv L0 active F maskInput meta₀ =
      rFirstCRTMaskView iv L0 active F maskInput meta₁ := by
  rw [rFirstCRTMaskView_eq_decoupled, rFirstCRTMaskView_eq_decoupled]

/-- Real CRT experiment for a witness-knowing distinguisher supplied with `r`: runs
`crtPrefixTest` on `w* = r` against an honest CRT mask table under uniform `H5`. -/
@[expose] noncomputable def witnessKnowingRealGame [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix r : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2)) : Game :=
  (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
    runOnHonestCRTTable sub iv L0 uPrefix r active F maskInput h5
      (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive r)

/-- Simulated CRT experiment for a witness-knowing distinguisher supplied with `r`: draws uniform
`(cmultSim, dSim)` independently of `H5` and runs `crtPrefixTest` on `w* = r`. -/
@[expose] noncomputable def witnessKnowingSimGame [Fintype IV] [DecidableEq IV]
    (nMask : ℕ) (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix r : Fin lam → ZMod 2) (active : Fin nMult → Bool) : Game :=
  (uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).bind fun cmultSim =>
    (uniformOfFintype (Fin lam → ZMod 2)).bind fun dSim =>
      (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
        let actL : Fin nMult → Fin lam → ZMod 2 :=
          fun e => if active e then L0 e + uPrefix else L0 e
        let tbl : CRTMaskTable IV nMult lam nMask := ⟨iv, actL, dSim, cmultSim⟩
        ProbComp.eval ((crtPrefixTest sub Hsub tbl
          (fun i => h5 ⟨iv, sub i, actL (sub i)⟩) r).run fun q => pure (h5 q))

/-- Even when `r` is placed first, a **witness-knowing** ZK distinguisher (supplied with `r`) runs
`crtPrefixTest` on `w* = r` and distinguishes real `honestCRTMaskTable` tables from uniform
`cmult` simulations with probability `1` vs `2⁻¹ ^ (nMask * rSub)` (`advantage = 1 - ...`). -/
theorem rFirst_breaks_witnessKnowingZK [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix r : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin lam → ZMod 2)) :
    1 - (2 : ℝ)⁻¹ ^ (nMask * rSub) ≤
      (Game.advantage
        (witnessKnowingRealGame sub Hsub iv L0 uPrefix r active F maskInput)
        (witnessKnowingSimGame nMask sub Hsub iv L0 uPrefix r active) : ℝ) := by
  have hreal_succ :
      Game.succProbability (witnessKnowingRealGame sub Hsub iv L0 uPrefix r active F maskInput) =
        1 := by
    have h1 (h5) := crtPrefixTest_honest_true sub Hsub F hHF iv L0 uPrefix r active maskInput h5
    simp [witnessKnowingRealGame, h1, PMF.bind_const, Game.succProbability]
  -- Under `witnessKnowingSimGame`, `cmultSim` is uniform and independent of `(hAct, h5 at L*)`.
  have hsim_val :
      witnessKnowingSimGame nMask sub Hsub iv L0 uPrefix r active true =
        (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
    let actL : Fin nMult → Fin lam → ZMod 2 := fun e => if active e then L0 e + uPrefix else L0 e
    have hinner (dSim : Fin lam → ZMod 2)
        (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
        ((uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).bind fun cmultSim =>
          ProbComp.eval ((crtPrefixTest sub Hsub ⟨iv, actL, dSim, cmultSim⟩
            (fun i => h5 ⟨iv, sub i, actL (sub i)⟩) r).run fun q => pure (h5 q)))
            true = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
      let hAct : Fin kGates → Fin nMask → ZMod 2 := fun i => h5 ⟨iv, sub i, actL (sub i)⟩
      let base : Fin nMask → Fin kGates → ZMod 2 := fun mask i =>
        hAct i mask + h5 ⟨iv, sub i, actL (sub i) + dSim + r⟩ mask
      have hperm :
          ((uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).map
            fun cmultSim mask i => cmultSim mask (sub i)) =
          uniformOfFintype (Fin nMask → Fin kGates → ZMod 2) := by
        change ((uniformOfFintype _).map
          (Equiv.piComm _ ∘ (fun f i => f (sub i)) ∘ Equiv.piComm _)) = _
        rw [← _root_.PMF.map_comp, ← _root_.PMF.map_comp,
          uniformOfFintype_map_equiv (Equiv.piComm _),
          uniformOfFintype_pi_map_comp_embedding (α := Fin nMask → ZMod 2) sub,
          uniformOfFintype_map_equiv (Equiv.piComm _)]
      exact crtPrefixTest_uniform_shift_prob sub Hsub hsurj
        (fun cmultSim => ⟨iv, actL, dSim, cmultSim⟩) (fun _ => hAct) (fun _ => h5) r
        (fun cmultSim mask i => cmultSim mask (sub i)) hperm base fun cmultSim mask i => by
          simp only [candidateLabel, actL, base, add_assoc]
    dsimp only [witnessKnowingSimGame]
    dsimp only [actL] at hinner
    rw [PMF.bind_comm]
    simp only [PMF.bind_comm (uniformOfFintype (Fin nMask → Fin nMult → ZMod 2))]
    rw [PMF.bind_apply]
    simp_rw [PMF.bind_apply (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)),
      hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsim_succR :
      (Game.succProbability (witnessKnowingSimGame nMask sub Hsub iv L0 uPrefix r active) : ℝ) ≤
        (2 : ℝ)⁻¹ ^ (nMask * rSub) := by
    rw [Game.coe_succProbability]
    ennreal_to_real using hsim_val.le
  rw [Game.coe_advantage, hreal_succ, NNReal.coe_one]
  exact le_trans (by linarith) (le_abs_self _)

end UnlinkabilityBreaks

end Cslib.Crypto.AnonymousToken.CRTHazard
