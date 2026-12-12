/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Row and column domains for additive Reed–Solomon recursion

Split the evaluation space into the span of a family `b` and a disjoint subspace `V`.
Use the subspace polynomial of `b` for the vertical coordinate. Every row contains a
common subspace `W` extending the span of `b`, with one extra direction chosen from
the row label or a fixed fallback. This is a parameterized domain step of
[BenSassonSudan2008], §6.2, equation (6.3) and Proposition 6.6. The basis-split
instantiation below uses the prefix, suffix and fallback of equation (6.2). The
recursive verifier is tracked in #10719.
-/

public section

namespace Cslib.PCP

open Module Polynomial

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- Enlarge the common row subspace by one direction, using a fixed direction when the label
is already in the common subspace. -/
@[expose] noncomputable def reedSolomonRowSpace (W : Submodule (ZMod 2) F) (fallback label : F) :
    Submodule (ZMod 2) F :=
  open Classical in W ⊔ Submodule.span (ZMod 2) {if label ∈ W then fallback else label}

/-- The enlarged row gains one dimension whenever the fallback lies outside the common
row subspace. -/
theorem finrank_reedSolomonRowSpace [FiniteDimensional (ZMod 2) F]
    (W : Submodule (ZMod 2) F) (fallback label : F) (hfallback : fallback ∉ W) :
    finrank (ZMod 2) (reedSolomonRowSpace W fallback label) = finrank (ZMod 2) W + 1 := by
  classical
  unfold reedSolomonRowSpace
  apply Submodule.finrank_sup_span_singleton
  split_ifs with hm
  · exact hfallback
  · exact hm

/-- The evaluation domains and vertical coordinate for one additive Reed–Solomon split. -/
structure ReedSolomonSplit (F : Type*) [Field F] [Algebra (ZMod 2) F] where
  /-- The subspace indexing rows. -/
  rowLabels : Submodule (ZMod 2) F
  /-- The common subspace indexing columns. -/
  columnLabels : Submodule (ZMod 2) F
  /-- The subspace polynomial that maps a row label to its vertical coordinate. -/
  vertical : F[X]
  /-- The evaluation subspace of each row. -/
  rowSpace : F → Submodule (ZMod 2) F
  /-- The common evaluation subspace of the columns. -/
  columnSpace : Submodule (ZMod 2) F

/-- Addresses of the combined table, the union of the enlarged rows. -/
@[expose] def ReedSolomonSplit.tableAddresses (split : ReedSolomonSplit F) : Set (F × F) :=
  {a | ∃ label ∈ split.rowLabels, a.1 ∈ split.rowSpace label ∧ a.2 = split.vertical.eval label}

/-- The row and column split of [BenSassonSudan2008], §6.2, equations (6.2)–(6.3). -/
@[expose] noncomputable def reedSolomonSplitOfBasis {k : ℕ} (v : Fin k → F) (hk : 5 ≤ k) :
    ReedSolomonSplit F :=
  let cut : Fin k := ⟨k / 2, by omega⟩
  let extra : Fin k := ⟨k / 2 + 2, by omega⟩
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  let V := Submodule.span (ZMod 2) (v '' (Finset.Ici cut : Set (Fin k)))
  let W := Submodule.span (ZMod 2) (v '' (Finset.Iio extra : Set (Fin k)))
  ⟨V, W, subspacePoly b, reedSolomonRowSpace W (v extra),
    V.map (isLinearized_subspacePoly b).toLinearMap⟩

/-- The enlarged rows contain the graph of the subspace polynomial on the original evaluation
space. The images of distinct labels in `V` are distinct row addresses. Each such row is its
enlarged subspace, and each column at a point of `W` contains exactly the image subspace
of `V`. -/
theorem reedSolomon_row_column_domains {m : ℕ}
    (b : Fin m → F) (V W : Submodule (ZMod 2) F) (fallback : F)
    (hW : Submodule.span (ZMod 2) (Set.range b) ≤ W)
    (hdisjoint : Disjoint (Submodule.span (ZMod 2) (Set.range b)) V) :
    let U := Submodule.span (ZMod 2) (Set.range b)
    let q := subspacePoly b
    let domain : Set (F × F) :=
      {p | ∃ label ∈ V, p.1 ∈ reedSolomonRowSpace W fallback label ∧ p.2 = q.eval label}
    Set.InjOn q.eval V ∧
      (∀ z ∈ U ⊔ V, (z, q.eval z) ∈ domain) ∧
      (∀ label ∈ V, {x | (x, q.eval label) ∈ domain} =
        (reedSolomonRowSpace W fallback label : Set F)) ∧
      (∀ x ∈ W, {y | (x, y) ∈ domain} =
        (V.map (isLinearized_subspacePoly b).toLinearMap : Set F)) := by
  classical
  dsimp only
  let φ := (isLinearized_subspacePoly b).toLinearMap
  have hker : LinearMap.ker φ = Submodule.span (ZMod 2) (Set.range b) :=
    ker_toLinearMap_subspacePoly b
  have hinj : Set.InjOn φ V :=
    LinearMap.disjoint_ker_iff_injOn.mp (hker ▸ hdisjoint.symm)
  have hkeep (label : F) : W ≤ reedSolomonRowSpace W fallback label := le_sup_left
  have hlabel (label : F) : label ∈ reedSolomonRowSpace W fallback label := by
    by_cases hm : label ∈ W
    · exact hkeep _ hm
    · unfold reedSolomonRowSpace
      rw [ite_eq_right hm]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  refine ⟨hinj, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, label, hlabelV, rfl⟩ := Submodule.mem_sup.mp hz
    have hu0 : φ u = 0 := LinearMap.mem_ker.mp (hker ▸ hu)
    refine ⟨label, hlabelV, add_mem (hkeep _ (hW hu)) (hlabel _), ?_⟩
    change φ (u + label) = φ label
    rw [map_add, hu0, zero_add]
  · intro label hl
    ext x
    constructor
    · rintro ⟨other, ho, hx, he⟩
      have heq : label = other := hinj hl ho he
      subst other
      exact hx
    · intro hx
      exact ⟨label, hl, hx, rfl⟩
  · intro x hx
    ext y
    constructor
    · rintro ⟨label, hl, -, rfl⟩
      exact ⟨label, hl, rfl⟩
    · rintro ⟨label, hl, rfl⟩
      exact ⟨label, hl, hkeep _ hx, rfl⟩

private theorem finrank_span_basis_indices {k : ℕ} {v : Fin k → F}
    (hv : LinearIndependent (ZMod 2) v) (s : Finset (Fin k)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (s : Set (Fin k)))) = s.card := by
  rw [Set.image_eq_range]
  change finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range (v ∘ (Subtype.val : s → Fin k)))) = _
  rw [finrank_span_eq_card (hv.comp _ Subtype.val_injective), Fintype.card_coe]

/-- The row and column label spaces give the sizes of the two uniform draws. -/
theorem finrank_reedSolomonSplitOfBasis_labels {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis v hk
    finrank (ZMod 2) split.rowLabels = k - k / 2 ∧
      finrank (ZMod 2) split.columnLabels = k / 2 + 2 := by
  constructor
  · change finrank (ZMod 2) (Submodule.span (ZMod 2)
      (v '' (Finset.Ici (⟨k / 2, by omega⟩ : Fin k) : Set (Fin k)))) = _
    rw [finrank_span_basis_indices hv, Fin.card_Ici]
  · change finrank (ZMod 2) (Submodule.span (ZMod 2)
      (v '' (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k) : Set (Fin k)))) = _
    rw [finrank_span_basis_indices hv, Fin.card_Iio]

/-- The common column set contains four times as many points as the lower basis span. -/
theorem card_toFinset_reedSolomonSplitOfBasis_columnLabels [Finite F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    (Set.toFinite ((reedSolomonSplitOfBasis v hk).columnLabels : Set F)).toFinset.card =
      4 * 2 ^ (k / 2) := by
  rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  change Nat.card (reedSolomonSplitOfBasis v hk).columnLabels = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    (finrank_reedSolomonSplitOfBasis_labels v hv hk).2, pow_add, Nat.mul_comm]
  rfl

private theorem disjoint_reedSolomonSplitOfBasis_rowLabels {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    Disjoint (Submodule.span (ZMod 2) (Set.range (v ∘ Fin.castLE (Nat.div_le_self k 2))))
      (reedSolomonSplitOfBasis v hk).rowLabels := by
  let cut : Fin k := ⟨k / 2, by omega⟩
  change Disjoint _ (Submodule.span (ZMod 2) (v '' (Finset.Ici cut : Set (Fin k))))
  rw [Set.range_comp, Fin.range_castLE, Finset.coe_Ici]
  exact hv.disjoint_span_image (Set.Iio_disjoint_Ici (a := cut) le_rfl)

/-- The prefix of length `k / 2 + 2` spans the common column labels. -/
theorem span_reedSolomonSplitOfBasis_columnLabels {k : ℕ}
    (v : Fin k → F) (hk : 5 ≤ k) :
    Submodule.span (ZMod 2) (Set.range (v ∘ Fin.castLE (by omega : k / 2 + 2 ≤ k))) =
      (reedSolomonSplitOfBasis v hk).columnLabels := by
  change _ = Submodule.span (ZMod 2)
    (v '' (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k) : Set (Fin k)))
  rw [Set.range_comp, Fin.range_castLE, Finset.coe_Iio]
  rfl

private theorem reedSolomonSplitOfBasis_fallback_not_mem {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    v ⟨k / 2 + 2, by omega⟩ ∉ (reedSolomonSplitOfBasis v hk).columnLabels := by
  let extra : Fin k := ⟨k / 2 + 2, by omega⟩
  change v extra ∉ Submodule.span (ZMod 2) (v '' (Finset.Iio extra : Set (Fin k)))
  rw [Finset.coe_Iio]
  exact hv.notMem_span_image Set.self_notMem_Iio

/-- Instantiate the additive Reed–Solomon domains from an ordered basis of the input
evaluation space. Each row has dimension `k / 2 + 3` and the common columns have dimension
`k - k / 2`. This is the basis-split step of [BenSassonSudan2008], §6.2, equations
(6.2)–(6.3) and Proposition 6.6. -/
theorem reedSolomon_row_column_domains_of_basis [FiniteDimensional (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis v hk
    let V := split.rowLabels
    let W := split.columnLabels
    let q := split.vertical
    let rows := split.rowSpace
    let columns := split.columnSpace
    let domain := split.tableAddresses
    Set.InjOn q.eval V ∧
      (∀ z ∈ Submodule.span (ZMod 2) (Set.range v), (z, q.eval z) ∈ domain) ∧
      (∀ label ∈ V, {x | (x, q.eval label) ∈ domain} = (rows label : Set F)) ∧
      (∀ x ∈ W, {y | (x, y) ∈ domain} = (columns : Set F)) ∧
      (∀ label, finrank (ZMod 2) (rows label) = k / 2 + 3) ∧
      finrank (ZMod 2) columns = k - k / 2 := by
  intro split V W q rows columns domain
  let cut : Fin k := ⟨k / 2, by omega⟩
  let extra : Fin k := ⟨k / 2 + 2, by omega⟩
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  have hb : Set.range b = v '' (Finset.Iio cut : Set (Fin k)) := by
    ext x
    exact ⟨fun ⟨j, hj⟩ => ⟨_, Finset.mem_Iio.mpr j.isLt, hj⟩,
      fun ⟨j, hj, hx⟩ => ⟨⟨j.val, (Finset.mem_Iio.mp hj : j < cut)⟩, hx⟩⟩
  have hW : Submodule.span (ZMod 2) (Set.range b) ≤ W := by
    dsimp only [W, split, reedSolomonSplitOfBasis]
    rw [hb, Finset.coe_Iio, Finset.coe_Iio]
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by
      change k / 2 ≤ k / 2 + 2
      omega)))
  have hdisjoint : Disjoint (Submodule.span (ZMod 2) (Set.range b)) V :=
    disjoint_reedSolomonSplitOfBasis_rowLabels v hv hk
  have hfallback : v extra ∉ W := reedSolomonSplitOfBasis_fallback_not_mem v hv hk
  have hspan : Submodule.span (ZMod 2) (Set.range b) ⊔ V =
      Submodule.span (ZMod 2) (Set.range v) := by
    dsimp only [V, split, reedSolomonSplitOfBasis]
    rw [hb, Finset.coe_Iio, Finset.coe_Ici, ← Submodule.span_union, ← Set.image_union,
      Set.Iio_union_Ici, Set.image_univ]
  obtain ⟨hinj, hgraph, hrows, hcols⟩ :=
    reedSolomon_row_column_domains b V W (v extra) hW hdisjoint
  refine ⟨hinj, hspan ▸ hgraph, hrows, hcols, fun label => ?_, ?_⟩
  · change finrank (ZMod 2) (reedSolomonRowSpace W (v extra) label) = _
    rw [finrank_reedSolomonRowSpace W (v extra) label hfallback]
    rw [(finrank_reedSolomonSplitOfBasis_labels v hv hk).2]
  · let φ := (isLinearized_subspacePoly b).toLinearMap
    have hrestr : Function.Injective (φ.domRestrict V) := fun x y h =>
      Subtype.ext (hinj x.property y.property h)
    calc
      finrank (ZMod 2) columns = finrank (ZMod 2) (φ.domRestrict V).range :=
        congrArg (fun S : Submodule (ZMod 2) F => finrank (ZMod 2) S)
          (LinearMap.range_domRestrict V φ).symm
      _ = finrank (ZMod 2) V := LinearMap.finrank_range_of_inj hrestr
      _ = k - k / 2 := (finrank_reedSolomonSplitOfBasis_labels v hv hk).1

private theorem reedSolomonColumnBasis_spec {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis v hk
    let suffix := v ∘ Fin.natAddCastLEEmb (Nat.sub_le k (k / 2))
    let family := split.vertical.eval ∘ suffix
    LinearIndependent (ZMod 2) family ∧
      Submodule.span (ZMod 2) (Set.range family) = split.columnSpace := by
  intro split suffix family
  let index := Fin.natAddCastLEEmb (Nat.sub_le k (k / 2))
  let cut : Fin k := ⟨k / 2, by omega⟩
  have hindex : Set.range index = (Finset.Ici cut : Set (Fin k)) := by
    rw [Fin.range_natAddCastLEEmb, Finset.coe_Ici]
    ext i
    change k - (k - k / 2) ≤ i.val ↔ k / 2 ≤ i.val
    omega
  have hspan : Submodule.span (ZMod 2) (Set.range suffix) = split.rowLabels := by
    change Submodule.span (ZMod 2) (Set.range (v ∘ index)) = _
    rw [Set.range_comp, hindex]
    rfl
  let lower : Fin (k / 2) → F := fun i => v (Fin.castLE (Nat.div_le_self k 2) i)
  let vertical := (isLinearized_subspacePoly lower).toLinearMap
  have hinj : Set.InjOn vertical (Submodule.span (ZMod 2) (Set.range suffix)) := by
    rw [hspan, ← LinearMap.disjoint_ker_iff_injOn, show LinearMap.ker vertical = _
      from ker_toLinearMap_subspacePoly lower]
    exact (disjoint_reedSolomonSplitOfBasis_rowLabels v hv hk).symm
  refine ⟨(hv.comp index index.injective).map_injOn vertical hinj, ?_⟩
  change Submodule.span (ZMod 2) (Set.range (vertical ∘ suffix)) = _
  rw [Set.range_comp, ← Submodule.map_span, hspan]
  rfl

/-- The ordered column-child basis is the image of the parent suffix under the
split's vertical map. -/
noncomputable def reedSolomonColumnBasis {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    Basis (Fin (k - k / 2)) (ZMod 2) (reedSolomonSplitOfBasis v hk).columnSpace :=
  let h := reedSolomonColumnBasis_spec v hv hk
  (Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)

/-- Each column basis vector is the vertical image of the corresponding suffix vector. -/
theorem coe_reedSolomonColumnBasis {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k)
    (i : Fin (k - k / 2)) :
    (reedSolomonColumnBasis v hv hk i).val =
      (reedSolomonSplitOfBasis v hk).vertical.eval (v ⟨k / 2 + i, by omega⟩) := by
  have hindex : Fin.natAddCastLEEmb (Nat.sub_le k (k / 2)) i = ⟨k / 2 + i, by omega⟩ := by
    apply Fin.ext
    change i.val + (k - (k - k / 2)) = k / 2 + i.val
    omega
  simp only [reedSolomonColumnBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.coe_span_apply, Function.comp_apply, hindex]

open Classical in
private theorem reedSolomonRowBasis_spec {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) (label : F) :
    let split := reedSolomonSplitOfBasis v hk
    let common := v ∘ Fin.castLE (by omega : k / 2 + 2 ≤ k)
    let direction := if label ∈ split.columnLabels then v ⟨k / 2 + 2, by omega⟩ else label
    let family := Fin.snoc common direction
    LinearIndependent (ZMod 2) family ∧
      Submodule.span (ZMod 2) (Set.range family) = split.rowSpace label := by
  intro split common direction family
  have hspan : Submodule.span (ZMod 2) (Set.range common) = split.columnLabels :=
    span_reedSolomonSplitOfBasis_columnLabels v hk
  have hprefix : LinearIndependent (ZMod 2) common :=
    hv.comp _ (Fin.castLE_injective _)
  have hdirection : direction ∉ Submodule.span (ZMod 2) (Set.range common) := by
    rw [hspan]
    unfold direction
    split_ifs with h
    · exact reedSolomonSplitOfBasis_fallback_not_mem v hv hk
    · exact h
  refine ⟨hprefix.finSnoc hdirection, ?_⟩
  change Submodule.span (ZMod 2) (Set.range family) =
    split.columnLabels ⊔ Submodule.span (ZMod 2) {direction}
  simp only [family, Fin.range_snoc, Submodule.span_insert, hspan, sup_comm]

/-- The ordered row-child basis extends the common prefix by the row label, or by
the next parent vector if the label is already in the common span. -/
noncomputable def reedSolomonRowBasis {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) (label : F) :
    Basis (Fin (k / 2 + 3)) (ZMod 2) ((reedSolomonSplitOfBasis v hk).rowSpace label) :=
  let h := reedSolomonRowBasis_spec v hv hk label
  (Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)

open Classical in
/-- The row basis retains the parent prefix and puts the extra direction last. -/
theorem coe_reedSolomonRowBasis {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) (label : F)
    (i : Fin (k / 2 + 3)) :
    let split := reedSolomonSplitOfBasis v hk
    (reedSolomonRowBasis v hv hk label i).val =
      Fin.snoc (α := fun _ => F) (v ∘ Fin.castLE (by omega : k / 2 + 2 ≤ k))
        (if label ∈ split.columnLabels then v ⟨k / 2 + 2, by omega⟩ else label) i := by
  intro split
  simp only [reedSolomonRowBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.coe_span_apply]
  rfl

/-- A table coordinate consists of a row label and a point in that row when distinct
labels have distinct vertical coordinates. -/
@[expose] noncomputable def ReedSolomonSplit.sigmaRowsEquivTableAddresses
    (split : ReedSolomonSplit F) (hinj : Set.InjOn split.vertical.eval split.rowLabels) :
    (Σ label : split.rowLabels, split.rowSpace label) ≃ split.tableAddresses :=
  let address (p : Σ label : split.rowLabels, split.rowSpace label) : split.tableAddresses :=
    ⟨(p.2, split.vertical.eval p.1), p.1, p.1.property, p.2.property, rfl⟩
  Equiv.ofBijective address
    ⟨fun ⟨a, x⟩ ⟨b, y⟩ h => by
      have hab : a = b := Subtype.ext (hinj a.property b.property (congrArg (·.val.2) h))
      subst b
      have hxy : x = y := Subtype.ext (congrArg (·.val.1) h)
      subst y
      rfl,
     fun ⟨⟨x, y⟩, label, hlabel, hx, heq⟩ =>
      ⟨⟨⟨label, hlabel⟩, ⟨x, hx⟩⟩, Subtype.ext (Prod.ext rfl heq.symm)⟩⟩

/-- The full table has eight times as many coordinates as the input graph, as each
row has eight times the size of the lower basis span. -/
theorem natCard_reedSolomonSplitOfBasis_tableAddresses [FiniteDimensional (ZMod 2) F]
    {k : ℕ} (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    Nat.card (reedSolomonSplitOfBasis v hk).tableAddresses = 8 * 2 ^ k := by
  let split := reedSolomonSplitOfBasis v hk
  obtain ⟨hinj, _, _, _, hrows, _⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  change Nat.card split.tableAddresses = _
  rw [← Nat.card_congr (split.sigmaRowsEquivTableAddresses hinj), Nat.card_sigma]
  have hrowCard (label : split.rowLabels) : Nat.card (split.rowSpace label) = 2 ^ (k / 2 + 3) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact congrArg (2 ^ ·) (hrows label)
  simp only [hrowCard, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    show finrank (ZMod 2) split.rowLabels = k - k / 2 from
      (finrank_reedSolomonSplitOfBasis_labels v hv hk).1,
    ← pow_add, show k - k / 2 + (k / 2 + 3) = k + 3 by omega,
    pow_add, show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_comm]

end Cslib.PCP
