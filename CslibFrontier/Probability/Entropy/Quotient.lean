/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Code.Duality
import CslibFrontier.Probability.Entropy.LinearMap
import CslibFrontier.Probability.Entropy.Submodularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quotient and `𝔽₂` Subspace Entropy Submodularity

Submodularity and antitonicity of discrete Shannon entropy on the `AddSubgroup` quotient lattice
of any finite additive commutative group, together with `dualProj` / `boolDualProj` subspace-lattice
submodularity, `Module.finrank` caps on `ι → ZMod 2` and `ι → Bool`, and `Matrix` row-space rank
caps.

## Main definitions

* `Cslib.Probability.PMF.dualProj`: evaluation of `ι → ZMod 2` on linear functionals in a subspace
  `V : Submodule (ZMod 2) (ι → ZMod 2)`.
* `Cslib.Probability.PMF.boolDualProj`: `Bool`-bilinear evaluation of `ι → Bool` on a submodule
  `V : Submodule Bool (ι → Bool)`.

## Main results

* `Cslib.Probability.PMF.entropy_quotient_union_add_inter_eq`,
  `Cslib.Probability.PMF.entropy_quotient_submodular`,
  `Cslib.Probability.PMF.entropy_quotient_antitone`,
  `Cslib.Probability.PMF.conditionalEntropy_quotient_submodular`: quotient-lattice submodularity
  and antitonicity.
* `Cslib.Probability.PMF.entropy_map_dualProj_le_finrank`,
  `Cslib.Probability.PMF.entropy_map_dualProj_uniform`,
  `Cslib.Probability.PMF.entropy_map_dualProj_mono`,
  `Cslib.Probability.PMF.entropy_map_dualProj_submodular`,
  `Cslib.Probability.PMF.entropy_map_boolDualProj_le_finrank`,
  `Cslib.Probability.PMF.entropy_map_boolDualProj_submodular`,
  `Cslib.Probability.PMF.entropy_map_mulVecLin_le_rank`: `𝔽₂` subspace entropy submodularity and
  rank bounds.
-/

public section

open _root_.Finset Cslib Cslib.BitString
open scoped BigOperators ENNReal

namespace Cslib.Probability.PMF

variable {Ω γ : Type*}

private lemma entropy_quotient_pair_eq {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) {A B : AddSubgroup G} (hAB : A ≤ B) :
    entropy (P.map fun x => (QuotientAddGroup.mk' B x, QuotientAddGroup.mk' A x)) =
      entropy (P.map (QuotientAddGroup.mk' A)) := by
  refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
  simp only [Prod.mk.injEq, and_iff_right_iff_imp]
  intro hxy
  rw [QuotientAddGroup.mk'_eq_mk'] at hxy ⊢
  rcases hxy with ⟨z, hz, rfl⟩
  exact ⟨z, hAB hz, rfl⟩

/-- Exact subgroup-quotient submodularity gap for any finite additive commutative group `G` and
subgroups `U, W : AddSubgroup G`:
`H(X mod U) + H(X mod W) - H(X mod (U ⊓ W)) - H(X mod (U ⊔ W)) =`
`I(X mod U; X mod W | X mod (U ⊔ W))`. -/
theorem entropy_quotient_union_add_inter_eq {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) (U W : AddSubgroup G) :
    entropy (P.map (QuotientAddGroup.mk' U)) + entropy (P.map (QuotientAddGroup.mk' W)) -
        entropy (P.map (QuotientAddGroup.mk' (U ⊓ W))) -
        entropy (P.map (QuotientAddGroup.mk' (U ⊔ W))) =
      condMutualInfo (P.map fun x =>
        (QuotientAddGroup.mk' (U ⊔ W) x, QuotientAddGroup.mk' U x, QuotientAddGroup.mk' W x)) := by
  have hU := entropy_quotient_pair_eq P (le_sup_left : U ≤ U ⊔ W)
  have hW := entropy_quotient_pair_eq P (le_sup_right : W ≤ U ⊔ W)
  have hUW : entropy (P.map fun x =>
      (QuotientAddGroup.mk' (U ⊔ W) x, QuotientAddGroup.mk' U x, QuotientAddGroup.mk' W x)) =
      entropy (P.map (QuotientAddGroup.mk' (U ⊓ W))) := by
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    simp only [Prod.mk.injEq, QuotientAddGroup.mk'_eq_mk']
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, w, hw, h⟩
      refine ⟨u, AddSubgroup.mem_inf.mpr ⟨hu, ?_⟩, rfl⟩
      rw [← add_left_cancel h]
      exact hw
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzU, hzW⟩ := AddSubgroup.mem_inf.mp hz
      exact ⟨⟨z, AddSubgroup.mem_sup_left hzU, rfl⟩, ⟨z, hzU, rfl⟩, ⟨z, hzW, rfl⟩⟩
  rw [condMutualInfo_map, hU, hW, hUW]

/-- **Quotient-projection submodularity** over any finite additive commutative group:
`H(X mod (U ⊓ W)) + H(X mod (U ⊔ W)) ≤ H(X mod U) + H(X mod W)`. -/
theorem entropy_quotient_submodular {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) (U W : AddSubgroup G) :
    entropy (P.map (QuotientAddGroup.mk' (U ⊓ W))) +
        entropy (P.map (QuotientAddGroup.mk' (U ⊔ W))) ≤
      entropy (P.map (QuotientAddGroup.mk' U)) + entropy (P.map (QuotientAddGroup.mk' W)) := by
  have heq := entropy_quotient_union_add_inter_eq P U W
  have hnn := condMutualInfo_nonneg (P.map fun x =>
    (QuotientAddGroup.mk' (U ⊔ W) x, QuotientAddGroup.mk' U x, QuotientAddGroup.mk' W x))
  linarith

/-- Quotient-projection entropy is antitone in the subgroup:
`U ≤ W → H(X mod W) ≤ H(X mod U)`. -/
theorem entropy_quotient_antitone {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) {U W : AddSubgroup G} (hUW : U ≤ W) :
    entropy (P.map (QuotientAddGroup.mk' W)) ≤ entropy (P.map (QuotientAddGroup.mk' U)) := by
  let q : G ⧸ U →+ G ⧸ W := QuotientAddGroup.map U W (AddMonoidHom.id G) hUW
  have hcomp : P.map (QuotientAddGroup.mk' W) = (P.map (QuotientAddGroup.mk' U)).map q := by
    rw [PMF.map_comp]
    exact congrArg P.map
      (funext fun x => (QuotientAddGroup.map_mk' U W (AddMonoidHom.id G) hUW x).symm)
  rw [hcomp]
  exact entropy_map_le _ _

private lemma entropy_cond_quotient_pair_eq {G : Type*} [AddCommGroup G] [Finite G] [Finite γ]
    (ν : PMF Ω) (X : Ω → G) (Z : Ω → γ) {A B : AddSubgroup G} (hAB : A ≤ B) :
    entropy (ν.map fun ω => (Z ω, (QuotientAddGroup.mk' B (X ω), QuotientAddGroup.mk' A (X ω)))) =
      entropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' A (X ω))) := by
  refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
  simp only [Prod.mk.injEq, QuotientAddGroup.mk'_eq_mk']
  exact ⟨fun ⟨hz, _, hA⟩ => ⟨hz, hA⟩,
    fun ⟨hz, z, hzA, h⟩ => ⟨hz, ⟨z, hAB hzA, h⟩, ⟨z, hzA, h⟩⟩⟩

/-- Conditional quotient-projection submodularity given side information `Z`:
`H(X mod (U ⊓ W) | Z) + H(X mod (U ⊔ W) | Z) ≤ H(X mod U | Z) + H(X mod W | Z)`. -/
theorem conditionalEntropy_quotient_submodular {G : Type*} [AddCommGroup G] [Finite G] [Finite γ]
    (ν : PMF Ω) (X : Ω → G) (Z : Ω → γ) (U W : AddSubgroup G) :
    conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' (U ⊓ W) (X ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' (U ⊔ W) (X ω))) ≤
      conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' U (X ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' W (X ω))) := by
  have hU := entropy_cond_quotient_pair_eq ν X Z (le_sup_left : U ≤ U ⊔ W)
  have hW := entropy_cond_quotient_pair_eq ν X Z (le_sup_right : W ≤ U ⊔ W)
  have hUW : entropy (ν.map fun ω =>
      (Z ω, (QuotientAddGroup.mk' (U ⊔ W) (X ω),
        QuotientAddGroup.mk' U (X ω), QuotientAddGroup.mk' W (X ω)))) =
      entropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' (U ⊓ W) (X ω))) := by
    refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, QuotientAddGroup.mk'_eq_mk']
    constructor
    · rintro ⟨hz, _, ⟨u, hu, h1⟩, ⟨w, hw, h2⟩⟩
      have huw : u = w := add_left_cancel (h1.trans h2.symm)
      exact ⟨hz, u, AddSubgroup.mem_inf.mpr ⟨hu, huw ▸ hw⟩, h1⟩
    · rintro ⟨hz, z, hzI, h⟩
      obtain ⟨hzU, hzW⟩ := AddSubgroup.mem_inf.mp hzI
      exact ⟨hz, ⟨z, AddSubgroup.mem_sup_left hzU, h⟩, ⟨z, hzU, h⟩, ⟨z, hzW, h⟩⟩
  have htriple := conditionalEntropy_triple_add_le ν Z
    (fun ω => QuotientAddGroup.mk' (U ⊔ W) (X ω))
    (fun ω => QuotientAddGroup.mk' U (X ω))
    (fun ω => QuotientAddGroup.mk' W (X ω))
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at htriple ⊢
  rw [hU, hW, hUW] at htriple
  exact htriple

/-- Evaluation of a vector `x : ι → ZMod 2` on linear functionals in a subspace
`V : Submodule (ZMod 2) (ι → ZMod 2)`. -/
@[expose] def dualProj {ι : Type*} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
    (x : ι → ZMod 2) : V → ZMod 2 :=
  fun v => v.val ⬝ᵥ x

/-- `Bool`-bilinear evaluation of `x : ι → Bool` on linear functionals in a `Bool`-submodule
`V : Submodule Bool (ι → Bool)`. -/
@[expose] def boolDualProj {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool))
    (x : ι → Bool) : V → Bool :=
  fun v => v.val ⬝ᵥ x

private theorem entropy_dualProj_eq_quotient {ι : Type*} [Fintype ι]
    (P : PMF (ι → ZMod 2)) (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy (P.map (dualProj V)) =
      entropy (P.map (QuotientAddGroup.mk' (orthogonal V).toAddSubgroup)) := by
  refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
  rw [QuotientAddGroup.mk'_eq_mk', funext_iff]
  simp only [dualProj, Subtype.forall]
  change (∀ a ∈ V, a ⬝ᵥ x = a ⬝ᵥ y) ↔ ∃ z ∈ orthogonal V, x + z = y
  simp only [mem_orthogonal]
  constructor
  · intro h
    refine ⟨y - x, fun v hv => ?_, add_sub_cancel x y⟩
    rw [dotProduct_sub, h v hv, sub_self]
  · rintro ⟨z, hz, rfl⟩ v hv
    rw [dotProduct_add, hz v hv, add_zero]

private lemma natCard_quotient_orthogonal {ι : Type*} [Fintype ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card ((ι → ZMod 2) ⧸ (orthogonal V).toAddSubgroup) =
      2 ^ Module.finrank (ZMod 2) V := by
  have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (orthogonal V).toAddSubgroup
  have hO : Nat.card ↥(orthogonal V).toAddSubgroup =
      2 ^ Module.finrank (ZMod 2) (orthogonal V) := by
    change Nat.card ↥(orthogonal V) = 2 ^ Module.finrank (ZMod 2) (orthogonal V)
    simpa only [Nat.card_zmod] using
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := orthogonal V)
  have hG : Nat.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ι → ZMod 2)
    rwa [Nat.card_zmod, Module.finrank_fintype_fun_eq_card] at hpow
  have hpow : (2 : ℕ) ^ Fintype.card ι =
      2 ^ Module.finrank (ZMod 2) (orthogonal V) * 2 ^ Module.finrank (ZMod 2) V := by
    rw [← pow_add, finrank_orthogonal_add_finrank V]
  rw [hG, hO, hpow] at hmul
  rw [mul_comm] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul.symm

/-- **Subspace rank cap on `𝔽₂^ι`:** `H(dualProj V X) ≤ dim V`. -/
theorem entropy_map_dualProj_le_finrank {ι : Type*} [Fintype ι]
    (P : PMF (ι → ZMod 2)) (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy (P.map (dualProj V)) ≤ (Module.finrank (ZMod 2) V : ℝ) := by
  rw [entropy_dualProj_eq_quotient]
  let Q := (ι → ZMod 2) ⧸ (orthogonal V).toAddSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  have hle := @entropy_le_log_card Q _ (P.map (QuotientAddGroup.mk' (orthogonal V).toAddSubgroup))
  rw [Fintype.card_eq_nat_card, natCard_quotient_orthogonal V] at hle
  push_cast at hle
  rwa [Real.logb_two_pow] at hle

/-- **Uniform distribution achieves exact subspace dimension on `𝔽₂^ι`:**
`H(dualProj V U_{𝔽₂^ι}) = dim V`. -/
theorem entropy_map_dualProj_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy ((PMF.uniformOfFintype (ι → ZMod 2)).map (dualProj V)) =
      (Module.finrank (ZMod 2) V : ℝ) := by
  let L : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := dualProj V
      map_add' := fun x y => funext fun v => dotProduct_add v.val x y
      map_smul' := fun c x => funext fun v => dotProduct_smul c v.val x }
  have hker : LinearMap.ker L = orthogonal V := by
    ext x
    simp [L, dualProj, funext_iff, mem_orthogonal]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have horth := finrank_orthogonal_add_finrank V
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrk
  have hrange : Module.finrank (ZMod 2) (LinearMap.range L) = Module.finrank (ZMod 2) V := by
    omega
  change entropy ((PMF.uniformOfFintype (ι → ZMod 2)).map L) = _
  rw [entropy_map_linearMap_uniform L, hrange, ZMod.card, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- Monotonicity of subspace dual-projection entropy on `𝔽₂^ι`:
`V ≤ W → H(dualProj V X) ≤ H(dualProj W X)`. -/
theorem entropy_map_dualProj_mono {ι : Type*} [Fintype ι] (P : PMF (ι → ZMod 2))
    {V W : Submodule (ZMod 2) (ι → ZMod 2)} (hVW : V ≤ W) :
    entropy (P.map (dualProj V)) ≤ entropy (P.map (dualProj W)) := by
  rw [entropy_dualProj_eq_quotient, entropy_dualProj_eq_quotient]
  exact entropy_quotient_antitone P
    (show (orthogonal W).toAddSubgroup ≤ (orthogonal V).toAddSubgroup from
      orthogonal_antitone hVW)

/-- **Subspace-lattice submodularity on `𝔽₂^ι`:**
`H(dualProj (V ⊔ W) X) + H(dualProj (V ⊓ W) X) ≤ H(dualProj V X) + H(dualProj W X)`. -/
theorem entropy_map_dualProj_submodular {ι : Type*} [Fintype ι] (P : PMF (ι → ZMod 2))
    (V W : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy (P.map (dualProj (V ⊔ W))) + entropy (P.map (dualProj (V ⊓ W))) ≤
      entropy (P.map (dualProj V)) + entropy (P.map (dualProj W)) := by
  rw [entropy_dualProj_eq_quotient P (V ⊔ W), entropy_dualProj_eq_quotient P (V ⊓ W),
    entropy_dualProj_eq_quotient P V, entropy_dualProj_eq_quotient P W]
  have hsup : (orthogonal (V ⊔ W)).toAddSubgroup =
      (orthogonal V).toAddSubgroup ⊓ (orthogonal W).toAddSubgroup :=
    congrArg Submodule.toAddSubgroup (orthogonal_sup_eq V W)
  have hinf : (orthogonal (V ⊓ W)).toAddSubgroup =
      (orthogonal V).toAddSubgroup ⊔ (orthogonal W).toAddSubgroup := by
    ext y
    change y ∈ orthogonal (V ⊓ W) ↔
      y ∈ (orthogonal V).toAddSubgroup ⊔ (orthogonal W).toAddSubgroup
    rw [orthogonal_inf_eq, Submodule.mem_sup, AddSubgroup.mem_sup]
    rfl
  rw [hsup, hinf]
  exact entropy_quotient_submodular P (orthogonal V).toAddSubgroup (orthogonal W).toAddSubgroup

private theorem entropy_boolDualProj_eq_dualProj {ι : Type*} [Fintype ι]
    (P : PMF (ι → Bool)) (V : Submodule Bool (ι → Bool)) :
    entropy (P.map (boolDualProj V)) =
      entropy ((P.map (toZModSpace ι)).map (dualProj (submoduleZModIso ι V))) := by
  rw [PMF.map_comp]
  refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
  simp only [funext_iff, boolDualProj, dualProj, Function.comp_apply, Subtype.forall,
    mem_submoduleZModIso]
  constructor
  · intro h z hz
    have h' := h _ hz
    have hv := toZModSpace_dotProduct ((toZModSpace ι).symm z) x
    have hw := toZModSpace_dotProduct ((toZModSpace ι).symm z) y
    rw [(toZModSpace ι).apply_symm_apply] at hv hw
    rw [hv, hw, h']
  · intro h v hv
    have hmem : toZModSpace ι v ∈ submoduleZModIso ι V :=
      toZModSpace_mem_submoduleZModIso.mpr hv
    have h' := h (toZModSpace ι v) (mem_submoduleZModIso.mp hmem)
    rw [toZModSpace_dotProduct, toZModSpace_dotProduct] at h'
    exact bitEquiv.symm.injective h'

/-- **`ι → Bool` (`𝔽₂^ι`) subspace rank cap:** `H(boolDualProj V X) ≤ dim Bool V`. -/
theorem entropy_map_boolDualProj_le_finrank {ι : Type*} [Fintype ι]
    (P : PMF (ι → Bool)) (V : Submodule Bool (ι → Bool)) :
    entropy (P.map (boolDualProj V)) ≤ (Module.finrank Bool V : ℝ) := by
  rw [entropy_boolDualProj_eq_dualProj, ← finrank_submoduleZModIso V]
  exact entropy_map_dualProj_le_finrank _ _

/-- **`ι → Bool` (`𝔽₂^ι`) subspace-lattice submodularity:**
`H(boolDualProj (V ⊔ W) X) + H(boolDualProj (V ⊓ W) X) ≤`
`H(boolDualProj V X) + H(boolDualProj W X)`. -/
theorem entropy_map_boolDualProj_submodular {ι : Type*} [Fintype ι]
    (P : PMF (ι → Bool)) (V W : Submodule Bool (ι → Bool)) :
    entropy (P.map (boolDualProj (V ⊔ W))) + entropy (P.map (boolDualProj (V ⊓ W))) ≤
      entropy (P.map (boolDualProj V)) + entropy (P.map (boolDualProj W)) := by
  rw [entropy_boolDualProj_eq_dualProj P (V ⊔ W), entropy_boolDualProj_eq_dualProj P (V ⊓ W),
    entropy_boolDualProj_eq_dualProj P V, entropy_boolDualProj_eq_dualProj P W,
    OrderIso.map_sup, OrderIso.map_inf]
  exact entropy_map_dualProj_submodular _ _ _

/-- **Matrix-rank entropy bound over `𝔽₂`:** for any `A : Matrix κ ι (ZMod 2)`,
`H(A *ᵥ X) ≤ A.rank`. -/
theorem entropy_map_mulVecLin_le_rank {κ ι : Type*} [Finite κ] [Fintype ι]
    (P : PMF (ι → ZMod 2)) (A : Matrix κ ι (ZMod 2)) :
    entropy (P.map A.mulVecLin) ≤ (A.rank : ℝ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let V := LinearMap.range A.transpose.mulVecLin
  have heq : entropy (P.map A.mulVecLin) = entropy (P.map (dualProj V)) := by
    rw [entropy_dualProj_eq_quotient]
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    rw [QuotientAddGroup.mk'_eq_mk']
    change A.mulVecLin x = A.mulVecLin y ↔ ∃ z ∈ orthogonal V, x + z = y
    rw [orthogonal_range_transpose_mulVecLin]
    constructor
    · intro hxy
      exact ⟨y - x, by simp [LinearMap.mem_ker, map_sub, hxy], add_sub_cancel x y⟩
    · rintro ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker] at hz
      simp [map_add, hz]
  have hrank : Module.finrank (ZMod 2) V = A.rank := by
    dsimp only [V]
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  rw [heq, ← hrank]
  exact entropy_map_dualProj_le_finrank P V

end Cslib.Probability.PMF
