/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.RationalHPolytope

/-!
# Products of bounded rational H-polytopes

The Cartesian product `left.product right` of two `Cslib.Polyhedra.RationalHPolytope`s is again a
bounded rational H-polytope whose affine dimension is the sum of the factor dimensions. When both
factors have regular presentations, the product presentation is regular, its facet count is the sum
of those of the factors, and projecting a face-graph walk onto the first factor never increases
vertex distances at any move level `≥ 1`.

## Main definitions

* `Cslib.Polyhedra.RationalHPolytope.product`: Cartesian product of two rational H-polytopes.
* `Cslib.Polyhedra.RationalHPolytope.pair`, `Cslib.Polyhedra.RationalHPolytope.project`: pairing
  vertices of the factors and projecting a product vertex onto the first factor.
* `Cslib.Polyhedra.RationalHPolytope.productObjective`: lifting an objective from the first factor
  to the product.

## Main results

* `Cslib.Polyhedra.RationalHPolytope.product_isRegular`: regularity is preserved by products.
* `Cslib.Polyhedra.RationalHPolytope.product_dimension`: dimension adds under products.
* `Cslib.Polyhedra.RationalHPolytope.product_facetCount`: facet count adds under products of
  regular presentations.
* `Cslib.Polyhedra.RationalHPolytope.product_dist`: face-graph distance in the product is at least
  the distance of the projected vertices in the first factor.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Product` of [OpenAI2026Hirsch] (source revision `3344da5`).
The definitions `product`, `pair`, `project`, and `productObjective` are kept opaque outside this
module, with `project_pair` and `productObjective_gap` providing their external specifications;
internal product-system helpers are `private`.

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra

private theorem dist_projection {α β : Type} {outer : SimpleGraph α} {inner : SimpleGraph β}
    (proj : α → β) (hp : ∀ {u v}, outer.Adj u v → proj u = proj v ∨ inner.Adj (proj u) (proj v))
    {first last : α} (hr : outer.Reachable first last) :
    inner.dist (proj first) (proj last) ≤ outer.dist first last := by
  obtain ⟨walk, he⟩ := hr.exists_walk_length_eq_dist
  rw [← he]
  clear he hr
  induction walk with
  | nil => simp
  | @cons first next last hadj walk ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases hp hadj with he | he
    · rw [he]
      omega
    · have hh := he.reachable.dist_triangle_left (proj last)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at hh
      omega

namespace RationalHPolytope

variable (left right : RationalHPolytope)

private def productSystem :
    InequalitySystem (left.Space × right.Space) (left.Row ⊕ right.Row) where
  normal := Sum.elim (fun row => (left.sys.normal row).comp (LinearMap.fst ℝ _ _))
    (fun row => (right.sys.normal row).comp (LinearMap.snd ℝ _ _))
  rhs := Sum.elim left.sys.rhs right.sys.rhs

private theorem productBody : (left.productSystem right).body = left.body ×ˢ right.body := by
  ext point
  constructor
  · exact fun hh => ⟨fun row => hh (.inl row), fun row => hh (.inr row)⟩
  · rintro ⟨hl, hr⟩ (row | row)
    · exact hl row
    · exact hr row

/-- The Cartesian product of two bounded rational H-polytopes. -/
def product : RationalHPolytope where
  Space := left.Space × right.Space
  Coord := left.Coord ⊕ right.Coord
  basis := left.basis.prod right.basis
  Row := left.Row ⊕ right.Row
  sys := left.productSystem right
  rationalNormal := by
    rintro (row | row) (coord | coord)
    · simpa [productSystem] using left.rationalNormal row coord
    · exact ⟨0, by simp [productSystem]⟩
    · exact ⟨0, by simp [productSystem]⟩
    · simpa [productSystem] using right.rationalNormal row coord
  rationalRhs := by
    rintro (row | row)
    · exact left.rationalRhs row
    · exact right.rationalRhs row
  compact := by
    rw [productBody]
    exact left.compact.prod right.compact
  nonempty := by
    rw [productBody]
    exact left.nonempty.prod right.nonempty

/-- The product of two regular presentations is regular. -/
theorem product_isRegular (hl : left.sys.IsRegular) (hr : right.sys.IsRegular) :
    (left.product right).sys.IsRegular := by
  change (left.productSystem right).IsRegular
  intro point hp values
  rw [productBody] at hp
  obtain ⟨dl, hdl⟩ := hl _ hp.1 (values ∘ Sum.inl)
  obtain ⟨dr, hdr⟩ := hr _ hp.2 (values ∘ Sum.inr)
  refine ⟨(dl, dr), ?_⟩
  rintro (row | row) hh
  · exact hdl row hh
  · exact hdr row hh

/-- The dimension of a product of rational H-polytopes is the sum of their dimensions. -/
theorem product_dimension :
    (left.product right).dimension = left.dimension + right.dimension := by
  change finrank ℝ (vectorSpan ℝ (left.productSystem right).body) =
    finrank ℝ (vectorSpan ℝ left.body) + finrank ℝ (vectorSpan ℝ right.body)
  rw [productBody, vectorSpan_prod_eq left.nonempty right.nonempty,
    (Submodule.prodEquiv (p := vectorSpan ℝ left.body) (q := vectorSpan ℝ right.body)).finrank_eq,
    finrank_prod]

private theorem sum_count {α β : Type} [Finite α] [Finite β] (rows : Set (α ⊕ β)) :
    rows.ncard = (Sum.inl ⁻¹' rows).ncard + (Sum.inr ⁻¹' rows).ncard := by
  have he : rows = Sum.inl '' (Sum.inl ⁻¹' rows) ∪ Sum.inr '' (Sum.inr ⁻¹' rows) := by
    ext (row | row) <;> simp
  nth_rw 1 [he]
  rw [ncard_union_eq disjoint_image_inl_image_inr, ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

/-- The facet count of a product of regular rational H-polytopes is the sum of their facet
counts. -/
theorem product_facetCount (hl : left.sys.IsRegular) (hr : right.sys.IsRegular) :
    (left.product right).facetCount = left.facetCount + right.facetCount := by
  unfold facetCount
  rw [(left.product_isRegular right hl hr).ncard_facets, hl.ncard_facets, hr.ncard_facets]
  change (left.productSystem right).used.ncard = _
  rw [sum_count]
  congr 2
  · ext row
    constructor
    · rintro ⟨point, hp, hh⟩
      exact ⟨point.1, (left.productBody right ▸ hp).1, hh⟩
    · rintro ⟨point, hp, hh⟩
      obtain ⟨other, ho⟩ := right.nonempty
      exact ⟨(point, other), (left.productBody right).symm ▸ ⟨hp, ho⟩, hh⟩
  · ext row
    constructor
    · rintro ⟨point, hp, hh⟩
      exact ⟨point.2, (left.productBody right ▸ hp).2, hh⟩
    · rintro ⟨point, hp, hh⟩
      obtain ⟨other, ho⟩ := left.nonempty
      exact ⟨(other, point), (left.productBody right).symm ▸ ⟨ho, hp⟩, hh⟩

private theorem product_vertices : (left.productSystem right).body.extremePoints ℝ =
    left.body.extremePoints ℝ ×ˢ right.body.extremePoints ℝ := by
  rw [productBody, extremePoints_prod]

/-- Pair a vertex of `left` with a vertex of `right` to form a vertex of `left.product right`. -/
def pair (first : left.V) (second : right.V) : (left.product right).V :=
  ⟨(first.val, second.val), (left.product_vertices right).symm ▸ ⟨first.property, second.property⟩⟩

/-- Project a vertex of `left.product right` onto its `left` coordinate. -/
def project (point : (left.product right).V) : left.V :=
  ⟨point.val.1, ((left.product_vertices right).subset point.property).1⟩

/-- Projecting a paired vertex recovers the first factor's vertex. -/
@[simp] theorem project_pair (first : left.V) (second : right.V) :
    left.project right (left.pair right first second) = first := by
  unfold project pair
  rfl

/-- Face-graph distance in `left.product right` is at least the distance of the projected vertices
in `left`. -/
theorem product_dist (hl : left.sys.IsRegular) (hr : right.sys.IsRegular)
    {moves : ℕ} (hm : 1 ≤ moves) (first last : (left.product right).V) :
    left.dist moves (left.project right first) (left.project right last) ≤
      (left.product right).dist moves first last := by
  have reg := left.product_isRegular right hl hr
  apply dist_projection (left.project right) _ ((left.product right).connected reg hm first last)
  intro src dst hadj
  by_cases he : left.project right src = left.project right dst
  · exact Or.inl he
  right
  refine (left.adj_iff hl).mpr ⟨he, ?_⟩
  have hh := (((left.product right).adj_iff reg).mp hadj).2
  change finrank ℝ (left.Space × right.Space) ≤
    ((left.productSystem right).active src.val ∩ (left.productSystem right).active dst.val).ncard +
      moves at hh
  rw [finrank_prod, sum_count] at hh
  change _ ≤ (left.sys.active src.val.1 ∩ left.sys.active dst.val.1).ncard +
    (right.sys.active src.val.2 ∩ right.sys.active dst.val.2).ncard + moves at hh
  have hv := ((left.product_vertices right).subset src.property).2
  have hd := (hr.vertex_card hv.1).mp hv
  have hc := ncard_le_ncard (inter_subset_left (s := right.sys.active src.val.2)
    (t := right.sys.active dst.val.2))
  change _ ≤ (left.sys.active src.val.1 ∩ left.sys.active dst.val.1).ncard + moves
  omega

/-- Lift a linear objective on `left` to `left.product right` via the first projection. -/
def productObjective (obj : left.Objective) : (left.product right).Objective where
  lin := obj.lin.comp (LinearMap.fst ℝ _ _)
  low := left.pair right obj.low (Classical.arbitrary _)
  high := left.pair right obj.high (Classical.arbitrary _)
  bounds point hp := obj.bounds point.1 ((left.productBody right).subset hp).1
  positive := obj.positive

/-- The normalized objective gap in `left.productObjective right obj` depends only on the first
projection. -/
@[simp] theorem productObjective_gap (obj : left.Objective)
    (first last : (left.product right).V) :
    (left.productObjective right obj).gap first last =
      obj.gap (left.project right first) (left.project right last) := by
  unfold productObjective project pair Objective.gap
  rfl

end RationalHPolytope

end Cslib.Polyhedra
