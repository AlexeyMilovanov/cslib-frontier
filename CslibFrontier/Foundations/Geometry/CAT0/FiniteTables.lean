/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.TableSubclass

/-!
# Detecting membership in a Hadamard class by finite tables

The class in [OpenAI2026HamiltonianPermanent, Theorem 6.1] is invariant under isometry and
closed under pointed ultralimits over arbitrary small index sets.
A nonempty complete CAT(0) space whose
finite configurations occur in the class embeds as a closed convex subset of such an ultralimit.

`mem_iff_finite_tables` gives the membership criterion. `isClosed_allowed` gives
closedness of the allowed tables on a countable set of labels.
-/

public section

open Filter Topology Set

namespace Cslib.CAT0.HadamardClass

/-- Membership is invariant under isometric equivalence. -/
@[expose] def IsometryInvariant (M : HadamardClass) : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y], (X ≃ᵢ Y) → M.Mem X → M.Mem Y

/-- Closure under pointed ultralimits over arbitrary small index types, as in Theorem 6.1. -/
@[expose] def ClosedUnderUltralimits (M : HadamardClass) : Prop :=
  ∀ {I : Type} (ω : Ultrafilter I) (X : I → Type) [∀ k, MetricSpace (X k)] (o : ∀ k, X k),
    (∀ k, M.Mem (X k)) → M.Mem (Ultralimit ω o)

variable {M : HadamardClass}

/-- A complete CAT(0) space is a member if its entire distance table is allowed. -/
theorem IsometryInvariant.mem_of_allowed (hi : M.IsometryInvariant) {X : Type}
    [MetricSpace X] [CompleteCAT0Space X] (h : M.Allowed (fun x y : X => dist x y)) : M.Mem X := by
  obtain ⟨Y, _, f, hY, hf⟩ := h
  let := M.cat0 Y hY
  have hiso : Isometry f := Isometry.of_dist_eq hf
  apply hi hiso.isometryEquivOnRange.symm
  apply M.convex Y (range f) hY hiso.isClosedEmbedding.isClosed_range
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine ⟨mid (f x) (f y), ⟨mid x y, eq_mid_of_dist ?_ ?_⟩, isPointAt_mid _ _⟩
  · simpa only [hf] using dist_mid_left x y
  · simpa only [hf] using dist_mid_right x y

/-- A metric space whose finite subspaces have allowed distance tables embeds isometrically
in a member. The ultrafilter on finite subsets contains every tail under inclusion. -/
theorem allowed_of_finite_subsets (hc : M.ClosedUnderUltralimits) {X : Type} [MetricSpace X]
    (h : ∀ s : Finset X, M.Allowed (fun x y : s => dist x.val y.val)) :
    M.Allowed (fun x y : X => dist x y) := by
  classical
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨o⟩⟩
  · let z (x : X) : (∅ : Finset X) := isEmptyElim x
    convert (h ∅).comp z using 1
  let T (s : Finset X) := insert o s
  choose Y met f hY hf using fun s => h (T s)
  let base (s : Finset X) := f s ⟨o, Finset.mem_insert_self _ _⟩
  let ω := Ultrafilter.of (atTop : Filter (Finset X))
  let point (x : X) (s : Finset X) : Y s :=
    if hx : x ∈ T s then f s ⟨x, hx⟩ else base s
  have bounded (x : X) (s : Finset X) : dist (base s) (point x s) ≤ dist o x := by
    by_cases hx : x ∈ T s
    · simp only [point, dite_eq_left hx, base, hf, le_refl]
    · simp only [point, dite_eq_right hx, dist_self, dist_nonneg]
  let seq (x : X) : Ultralimit.Seq ω base := ⟨point x, dist o x, bounded x⟩
  refine ⟨Ultralimit ω base, _, fun x => Ultralimit.mk (seq x), hc ω Y base hY, fun x y => ?_⟩
  apply tendsto_nhds_unique (Ultralimit.tendsto_dist_mk (seq x) (seq y))
  apply tendsto_const_nhds.congr'
  filter_upwards [(Ultrafilter.of_le (atTop : Filter (Finset X))) (eventually_ge_atTop {x, y})]
    with s hs
  have hx : x ∈ T s := Finset.mem_insert_of_mem (hs (by simp))
  have hy : y ∈ T s := Finset.mem_insert_of_mem (hs (by simp))
  simp only [seq, point, dite_eq_left hx, dite_eq_left hy, hf]

/-- Membership in an isometry-invariant class closed under all pointed ultralimits is
determined by its finite distance tables. -/
theorem mem_iff_finite_tables (hi : M.IsometryInvariant) (hc : M.ClosedUnderUltralimits)
    (X : Type) [MetricSpace X] [CompleteCAT0Space X] :
    M.Mem X ↔ ∀ n (f : Fin n → X), M.Allowed (fun i j => dist (f i) (f j)) := by
  classical
  refine ⟨fun hX n f => allowed_dist hX f, fun h => ?_⟩
  apply hi.mem_of_allowed (allowed_of_finite_subsets hc ?_)
  intro s
  let e := Fintype.equivFin s
  simpa [e.symm_apply_apply] using (h _ fun i => (e.symm i).val).comp e

/-- Allowed tables on countably many labels are closed under coordinatewise convergence. -/
theorem isClosed_allowed (M : HadamardClass) {A : Type*} [Countable A] :
    IsClosed {d : A → A → ℝ | M.Allowed d} := by
  apply IsSeqClosed.isClosed
  intro ds d hs ht
  exact allowed_of_tendsto hs fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j

/-- Restricting finite tables preserves invariance under isometry. -/
theorem IsometryInvariant.restrictTables (hi : M.IsometryInvariant) {P hc hs} :
    (M.restrictTables P hc hs).IsometryInvariant := by
  intro X Y _ _ e hX
  refine ⟨hi e hX.1, fun n f => ?_⟩
  simpa only [e.symm.dist_eq] using hX.2 n (fun i => e.symm (f i))

/-- Restricting by closed finite-table conditions preserves closure under arbitrary
pointed ultralimits. -/
theorem ClosedUnderUltralimits.restrictTables (hu : M.ClosedUnderUltralimits) {P hc hs} :
    (M.restrictTables P hc hs).ClosedUnderUltralimits := by
  intro I ω X _ o hX
  exact ⟨hu ω X o (fun k => (hX k).1), fun n =>
    table_mem_of_ultralimit ω o (hc n) (Eventually.of_forall fun k => (hX k).2 n)⟩

end Cslib.CAT0.HadamardClass
