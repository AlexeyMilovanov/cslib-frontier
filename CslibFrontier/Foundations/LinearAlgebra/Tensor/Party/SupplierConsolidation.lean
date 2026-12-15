/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierOrder
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierMergePrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierZero

/-!
# Consolidating exterior suppliers by label

Provide an initially zero subspace for each label and absorb the original suppliers into
these subspaces one at a time. Two families with the same sum at each label have the same
exterior value, with the rate, spectral point and biases induced from those labels.

## Main results

* `finiteSupplierExteriorValue_merge_at` combines two suppliers at the same label.
* `finiteSupplierExteriorValue_consolidate` gathers each label into a single supplier.
* `finiteSupplierExteriorValue_congr_labels` compares families with equal label sums.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module

namespace Cslib.PartyTensor
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
private theorem finite_nonspan {J : Type} [Fintype J] [DecidableEq J] (B : J → Submodule K E)
    (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) (hB : ⨆ j, B j ≠ ⊤) :
    finiteSupplierExteriorValue B F r θ = 0 := by
  let e := (Fintype.equivFin J).symm
  exact supplierExteriorValue_of_not_spanning (B ∘ e)
    (fun h => hB ((e.surjective.iSup_comp B).symm.trans h)) _ r _

omit [FiniteDimensional K E] in
private theorem iSup_update_sup {J : Type} [DecidableEq J] (j : J) (A : Submodule K E)
    (B : J → Submodule K E) : ⨆ i, Function.update B j (A ⊔ B j) i = A ⊔ ⨆ i, B i := by
  refine eq_of_forall_ge_iff fun U => ?_
  simp only [iSup_le_iff, sup_le_iff]
  constructor
  · intro h
    have hj := h j
    rw [Function.update_self, sup_le_iff] at hj
    refine ⟨hj.1, fun i => ?_⟩
    by_cases hi : i = j
    · exact hi.symm ▸ hj.2
    · simpa [hi] using h i
  · rintro ⟨ha, hb⟩ i
    by_cases hi : i = j <;> simp [hi, ha, hb]

/-- Absorb an additional supplier at a specified party with the same bias. -/
theorem finiteSupplierExteriorValue_merge_at {J : Type} [Fintype J] [DecidableEq J]
    (j : J) (A : Submodule K E) (B : J → Submodule K E) (F : SpectralPoint K J) {r : ℝ}
    (hr : 0 ≤ r) (θ : J → ℝ) :
    finiteSupplierExteriorValue (fun o : Option J => o.elim A B)
        (F.pull (fun o : Option J => o.getD j)) r (fun o : Option J => θ (o.getD j)) =
      finiteSupplierExteriorValue (Function.update B j (A ⊔ B j)) F r θ := by
  by_cases hs : ⨆ i, Function.update B j (A ⊔ B j) i = ⊤
  case neg =>
    have hn : ⨆ o : Option J, o.elim A B ≠ ⊤ := by
      rwa [iSup_option_elim, ← iSup_update_sup j A B]
    rw [finite_nonspan _ _ _ _ hn, finite_nonspan _ _ _ _ hs]
  let q := (Fintype.equivFin {i : J // i ≠ j}).symm
  let e := ((finSuccEquiv _).trans q.optionCongr).trans (Equiv.optionSubtypeNe j)
  let g := (finSuccEquiv _).trans e.optionCongr
  let s := Fintype.card {i : J // i ≠ j}
  let C (i : Fin s) := B (q i).val
  let updateB := Function.update B j (A ⊔ B j)
  let old (o : Option J) := o.elim A B
  let site (o : Option J) := o.getD j
  let π : Fin (s + 2) → Fin (s + 1) := Fin.cases 0 id
  have he0 : e 0 = j := rfl
  have hes (i : Fin s) : e i.succ = (q i).val :=
    (congrArg (fun o => Equiv.optionSubtypeNe j (q.optionCongr o)) (finSuccEquiv_succ i)).trans rfl
  have hg0 : g 0 = none := rfl
  have hgs (i : Fin (s + 1)) : g i.succ = some (e i) :=
    (congrArg e.optionCongr (finSuccEquiv_succ i)).trans rfl
  have hsite : site ∘ g = e ∘ π := by
    funext i
    cases i using Fin.cases <;> simp only [Function.comp_apply, hg0, hgs, π, Fin.cases_zero,
      Fin.cases_succ, he0, site, Option.getD_none, Option.getD_some, id_eq]
  have hsplit : old ∘ g = Fin.cases (motive := fun _ => Submodule K E) A (Fin.cases (B j) C) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Function.comp_apply, hgs, old, Option.elim_some, Fin.cases_succ]
      cases i using Fin.cases with
      | zero => exact congrArg B he0
      | succ i => exact congrArg B (hes i)
  have hmerged : updateB ∘ e = Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B j) C := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, he0, updateB, Function.update_self, Fin.cases_zero]
    | succ i => simp only [Function.comp_apply, hes, updateB, Function.update_of_ne (q i).property,
        Fin.cases_succ, C]
  have hspan : ⨆ i, Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B j) C i = ⊤ := by
    rw [← hmerged]
    exact (e.surjective.iSup_comp updateB).trans hs
  change finiteSupplierExteriorValue old (F.pull site) r (θ ∘ site) =
    finiteSupplierExteriorValue updateB F r θ
  rw [finiteSupplierExteriorValue_eq_enumeration g old _ r,
    finiteSupplierExteriorValue_eq_enumeration e updateB _ r, hsplit, hmerged,
    supplierExteriorValue_merge A (B j) C (F.pull e) _ hr hspan]
  simp only [SpectralPoint.pull_comp, Function.comp_assoc, hsite, π]

private noncomputable def placedValue {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (A : I → Submodule K E) (site : I → J) (F : SpectralPoint K J)
    (r : ℝ) (θ : J → ℝ) : ℝ := finiteSupplierExteriorValue A (F.pull site) r (θ ∘ site)

private theorem placed_reindex {I I' J : Type} [Fintype I] [DecidableEq I] [Fintype I']
    [DecidableEq I'] [Fintype J] [DecidableEq J] (e : I ≃ I') (A : I' → Submodule K E)
    (g : I' → J) (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) :
    placedValue (A ∘ e) (g ∘ e) F r θ = placedValue A g F r θ := by
  unfold placedValue
  rw [← SpectralPoint.pull_comp]
  exact finiteSupplierExteriorValue_reindex e A (F.pull g) r (θ ∘ g)

private theorem placed_merge_at {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (j : I) (A : Submodule K E) (B : I → Submodule K E)
    (site : I → J) (F : SpectralPoint K J) {r : ℝ} (hr : 0 ≤ r) (θ : J → ℝ) :
    placedValue (fun o : Option I => o.elim A B) (fun o => site (o.getD j)) F r θ =
      placedValue (Function.update B j (A ⊔ B j)) site F r θ := by
  simpa only [placedValue, SpectralPoint.pull_comp, Function.comp_def] using
    finiteSupplierExteriorValue_merge_at j A B (F.pull site) hr (θ ∘ site)

private def unconsLeft (n : ℕ) (J : Type) : Option (Fin n ⊕ J) ≃ Fin (n + 1) ⊕ J where
  toFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr j) => .inr j
  invFun
    | .inl i => Fin.cases none (fun j => some (.inl j)) i
    | .inr j => some (.inr j)
  left_inv
    | none => rfl
    | some (.inl _) => rfl
    | some (.inr _) => rfl
  right_inv
    | .inl i => by cases i using Fin.cases <;> rfl
    | .inr _ => rfl

omit [FiniteDimensional K E] in
private theorem labSum_cons {n : ℕ} {J : Type} [DecidableEq J] (A : Fin (n + 1) → Submodule K E)
    (g : Fin (n + 1) → J) (j : J) :
    SubspaceExpr.labSum A g j = (if g 0 = j then A 0 else ⊥) ⊔
      SubspaceExpr.labSum (A ∘ Fin.succ) (g ∘ Fin.succ) j := by
  unfold SubspaceExpr.labSum
  rw [← (finSuccEquiv n).symm.surjective.iSup_comp (fun i => ⨆ (_ : g i = j), A i), iSup_option]
  by_cases he : g 0 = j <;> simp [he]

private theorem gather {J : Type} [Fintype J] [DecidableEq J] (F : SpectralPoint K J) {r : ℝ}
    (hr : 0 ≤ r) (θ : J → ℝ) (n : ℕ) (A : Fin n → Submodule K E) (g : Fin n → J)
    (B : J → Submodule K E) :
    placedValue (Sum.elim A B) (Sum.elim g id) F r θ =
      placedValue (fun j => SubspaceExpr.labSum A g j ⊔ B j) id F r θ := by
  induction n generalizing B with
  | zero =>
    let e := Equiv.emptySum (Fin 0) J
    have hA : Sum.elim A B = B ∘ e := funext <| Sum.rec (fun i => i.elim0) (fun _ => rfl)
    have hg : Sum.elim g id = id ∘ e := funext <| Sum.rec (fun i => i.elim0) (fun _ => rfl)
    rw [hA, hg, placed_reindex e B id F r θ]
    simp [SubspaceExpr.labSum]
  | succ n ih =>
    let C := A ∘ Fin.succ
    let f := g ∘ Fin.succ
    let E₀ := Sum.elim C B
    let s₀ := Sum.elim f id
    let j₀ : Fin n ⊕ J := Sum.inr (g 0)
    let B' := Function.update B (g 0) (A 0 ⊔ B (g 0))
    let e := unconsLeft n J
    have ha : Sum.elim A B ∘ e = fun o => o.elim (A 0) E₀ := by
      funext o
      rcases o with _ | (i | j) <;> rfl
    have hg : Sum.elim g id ∘ e = fun o => s₀ (o.getD j₀) := by
      funext o
      rcases o with _ | (i | j) <;> rfl
    have hu : Function.update E₀ j₀ (A 0 ⊔ E₀ j₀) = Sum.elim C B' := by
      funext i
      rcases i with i | j
      · simp [j₀, E₀]
      · by_cases he : j = g 0 <;> simp [j₀, E₀, B', he]
    rw [← placed_reindex e (Sum.elim A B) (Sum.elim g id) F r θ, ha, hg,
      placed_merge_at j₀ (A 0) E₀ s₀ F hr θ, hu, ih C f B']
    apply congrArg (fun D => placedValue D id F r θ)
    funext j
    rw [labSum_cons]
    by_cases he : g 0 = j
    · subst j
      simp [B', C, f, sup_left_comm, sup_assoc]
    · simp [B', C, f, he, Ne.symm he]

private theorem placed_add_zero {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → Submodule K E) (f : I → J) (F : SpectralPoint K J) {r : ℝ} (hr : 0 ≤ r)
    (θ : J → ℝ) (hA : ⨆ i, A i = ⊤) :
    placedValue (Sum.elim A (fun _ : J => ⊥)) (Sum.elim f id) F r θ = placedValue A f F r θ := by
  let s := Sum.elim f (id : J → J)
  simpa only [placedValue, SpectralPoint.pull_comp, Function.comp_def, s, Sum.elim_inl] using
    finiteSupplierExteriorValue_add_zero A (F.pull s) hr (θ ∘ s) hA

/-- Gathering all suppliers at each label preserves the exterior value, including when some
labels have no suppliers or the original family fails to span. -/
theorem finiteSupplierExteriorValue_consolidate {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : I → Submodule K E) (f : I → J) (F : SpectralPoint K J)
    {r : ℝ} (hr : 0 ≤ r) (θ : J → ℝ) :
    finiteSupplierExteriorValue A (F.pull f) r (θ ∘ f) =
      finiteSupplierExteriorValue (SubspaceExpr.labSum A f) F r θ := by
  by_cases hA : ⨆ i, A i = ⊤
  case neg =>
    have hh : ⨆ j, SubspaceExpr.labSum A f j ≠ ⊤ := by rwa [SubspaceExpr.iSup_labSum]
    rw [finite_nonspan A _ _ _ hA, finite_nonspan _ _ _ _ hh]
  let e := (Fintype.equivFin I).symm
  have hs : ⨆ i, (A ∘ e) i = ⊤ := (e.surjective.iSup_comp A).trans hA
  have hf : SubspaceExpr.labSum (A ∘ e) (f ∘ e) = SubspaceExpr.labSum A f := by
    funext j
    exact e.surjective.iSup_comp (fun i => ⨆ (_ : f i = j), A i)
  change placedValue A f F r θ = _
  rw [← placed_reindex e A f F r θ, ← placed_add_zero (A ∘ e) (f ∘ e) F hr θ hs,
    gather F hr θ _ (A ∘ e) (f ∘ e) (fun _ => ⊥), hf]
  simp [placedValue]

/-- Two finite supplier families with equal supplied subspaces at every label have the
same exterior value when their spectral points and biases are pulled back from those labels. -/
theorem finiteSupplierExteriorValue_congr_labels {I I' J : Type} [Fintype I] [DecidableEq I]
    [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J]
    (A : I → Submodule K E) (B : I' → Submodule K E) (f : I → J) (g : I' → J)
    (F : SpectralPoint K J) {r : ℝ} (hr : 0 ≤ r) (θ : J → ℝ)
    (h : ∀ j, SubspaceExpr.labSum A f j = SubspaceExpr.labSum B g j) :
    finiteSupplierExteriorValue A (F.pull f) r (θ ∘ f) =
      finiteSupplierExteriorValue B (F.pull g) r (θ ∘ g) := by
  rw [finiteSupplierExteriorValue_consolidate A f F hr θ,
    finiteSupplierExteriorValue_consolidate B g F hr θ, funext h]

end Cslib.PartyTensor
