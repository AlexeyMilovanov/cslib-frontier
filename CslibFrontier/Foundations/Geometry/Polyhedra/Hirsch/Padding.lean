/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.RationalHPolytope
import CslibFrontier.Tactic.LinarithCast

/-!
# Padding polytopes: regular rational polygons and simplices

Constructs explicit regular rational H-polytopes of prescribed low dimension and facet count, used
to adjust the dimension and facet count of a seed polytope via products:

* `Cslib.Polyhedra.Hirsch.polygon`: for every `sides ≥ 3`, a regular rational `2`-polytope with
  `sides` facets (tangent lines to a parabola capped from above).
* `Cslib.Polyhedra.Hirsch.simplex`: for every `size ≥ 1`, a regular rational `size`-polytope with
  `size + 1` facets (the standard simplex `{x ≥ 0 | ∑ xᵢ ≤ 1}`).

## Main results

* `Cslib.Polyhedra.Hirsch.polygon`: regular rational `2`-polytopes with any `sides ≥ 3` facets.
* `Cslib.Polyhedra.Hirsch.simplex`: regular rational `size`-polytopes with `size + 1` facets.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Padding` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal `Polygon.*` and `Simplex.*` construction details are kept `private`, exposing only
`polygon` and `simplex`.

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

private def polygonSlope {count : ℕ} (idx : Fin count) : ℝ := 2 * idx.val - 1

private def polygonCap (count : ℕ) : ℝ := (2 * (count : ℝ)) ^ 2 + 1

private def polygonSystem (count : ℕ) : InequalitySystem (ℝ × ℝ) (Option (Fin count)) where
  normal
    | none => -LinearMap.snd ℝ ℝ ℝ
    | some idx => LinearMap.snd ℝ ℝ ℝ - polygonSlope idx • LinearMap.fst ℝ ℝ ℝ
  rhs
    | none => -polygonCap count
    | some idx => -(polygonSlope idx) ^ 2

private theorem polygonSlope_inj {count : ℕ} :
    Function.Injective (polygonSlope (count := count)) := by
  intro first last he
  apply Fin.ext
  unfold polygonSlope at he
  exact_mod_cast (show (first.val : ℝ) = last.val by linarith)

private theorem polygonSlope_ne_zero {count : ℕ} (idx : Fin count) : polygonSlope idx ≠ 0 := by
  intro he
  unfold polygonSlope at he
  have hh : 2 * idx.val = 1 := by exact_mod_cast (sub_eq_zero.mp he)
  omega

private theorem polygonSlope_sq_lt_cap {count : ℕ} (idx : Fin count) :
    polygonSlope idx ^ 2 < polygonCap count := by
  unfold polygonSlope polygonCap
  cast_nlinarith [idx.isLt]

private theorem polygonSystem_used (count : ℕ) : (polygonSystem count).used = univ := by
  apply eq_univ_of_forall
  rintro (_ | idx)
  · refine ⟨(0, polygonCap count), ?_, rfl⟩
    rintro (_ | idx)
    · exact le_rfl
    · change -polygonSlope idx ^ 2 ≤ polygonCap count - polygonSlope idx * 0
      nlinarith [polygonSlope_sq_lt_cap idx]
  · refine ⟨(2 * polygonSlope idx, polygonSlope idx ^ 2), ?_, ?_⟩
    · rintro (_ | other)
      · exact neg_le_neg (polygonSlope_sq_lt_cap idx).le
      · change -polygonSlope other ^ 2 ≤
          polygonSlope idx ^ 2 - polygonSlope other * (2 * polygonSlope idx)
        nlinarith [sq_nonneg (polygonSlope other - polygonSlope idx)]
    · change polygonSlope idx ^ 2 - polygonSlope idx * (2 * polygonSlope idx) =
        -polygonSlope idx ^ 2
      ring

private theorem polygonSystem_compact {count : ℕ} (hc : 2 ≤ count) :
    IsCompact (polygonSystem count).body := by
  let bound := polygonCap count + 1
  apply (isCompact_Icc (a := (-bound, -bound)) (b := (bound, bound))).of_isClosed_subset
    (polygonSystem count).isClosed_body
  intro point hp
  have hl := hp (some ⟨0, by omega⟩)
  have hr := hp (some ⟨1, by omega⟩)
  have ht := hp none
  simp only [polygonSystem, polygonSlope, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.neg_apply, smul_eq_mul,
    Nat.cast_zero, Nat.cast_one] at hl hr ht
  have hn : 0 ≤ polygonCap count := by
    unfold polygonCap
    positivity
  change (-bound ≤ point.1 ∧ -bound ≤ point.2) ∧ (point.1 ≤ bound ∧ point.2 ≤ bound)
  dsimp [bound]
  constructor <;> constructor <;> linarith

private theorem polygonSystem_intersection {count : ℕ} {point : ℝ × ℝ} {first last : Fin count}
    (hne : first ≠ last) (hf : some first ∈ (polygonSystem count).active point)
    (hl : some last ∈ (polygonSystem count).active point) :
    point.1 = polygonSlope first + polygonSlope last ∧ point.2 < polygonCap count := by
  change point.2 - polygonSlope first * point.1 = -polygonSlope first ^ 2 at hf
  change point.2 - polygonSlope last * point.1 = -polygonSlope last ^ 2 at hl
  have he : (polygonSlope first - polygonSlope last) *
      (point.1 - (polygonSlope first + polygonSlope last)) = 0 := by
    linarith
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (polygonSlope_inj.ne hne)))
  rw [hx] at hf
  exact ⟨hx, by
    nlinarith [polygonSlope_sq_lt_cap first, polygonSlope_sq_lt_cap last,
      sq_nonneg (polygonSlope first - polygonSlope last)]⟩

private theorem polygonSystem_isRegular (count : ℕ) : (polygonSystem count).IsRegular := by
  intro point _ values
  by_cases hex : ∃ idx, some idx ∈ (polygonSystem count).active point
  swap
  · refine ⟨(0, -values none), ?_⟩
    rintro (_ | idx) hh
    · exact neg_neg _
    · exact (hex ⟨idx, hh⟩).elim
  obtain ⟨first, hf⟩ := hex
  by_cases htwo : ∃ last ≠ first, some last ∈ (polygonSystem count).active point
  swap
  · refine ⟨((-values none - values (some first)) / polygonSlope first, -values none), ?_⟩
    rintro (_ | idx) hh
    · exact neg_neg _
    · have he : idx = first := by
        by_contra hn
        exact htwo ⟨idx, hn, hh⟩
      subst idx
      change -values none - polygonSlope first * ((_ - _) / _) = _
      rw [mul_div_cancel₀ _ (polygonSlope_ne_zero first)]
      ring
  obtain ⟨last, hne, hl⟩ := htwo
  obtain ⟨hx, hy⟩ := polygonSystem_intersection hne hl hf
  let dx := (values (some first) - values (some last)) / (polygonSlope last - polygonSlope first)
  have hd : (polygonSlope last - polygonSlope first) * dx =
      values (some first) - values (some last) :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (polygonSlope_inj.ne hne))
  refine ⟨(dx, values (some first) + polygonSlope first * dx), ?_⟩
  rintro (_ | idx) hh
  · exact (hy.ne (neg_inj.mp hh)).elim
  change values (some first) + polygonSlope first * dx - polygonSlope idx * dx = _
  by_cases he : idx = first
  · rw [he, add_sub_cancel_right]
  have hh' := (polygonSystem_intersection he hh hf).1
  have heq : idx = last := polygonSlope_inj (by linarith)
  rw [heq]
  linarith

private def polygonPoly (count : ℕ) (hc : 2 ≤ count) : RationalHPolytope where
  Space := ℝ × ℝ
  Coord := Unit ⊕ Unit
  basis := (Basis.singleton Unit ℝ).prod (Basis.singleton Unit ℝ)
  Row := Option (Fin count)
  sys := polygonSystem count
  rationalNormal := by
    rintro (_ | idx) (coord | coord)
    · exact ⟨0, by simp [polygonSystem]⟩
    · exact ⟨-1, by simp [polygonSystem]⟩
    · exact ⟨-(2 * idx.val - 1), by simp [polygonSystem, polygonSlope]⟩
    · exact ⟨1, by simp [polygonSystem]⟩
  rationalRhs := by
    rintro (_ | idx)
    · exact ⟨-((2 * (count : ℚ)) ^ 2 + 1), by simp [polygonSystem, polygonCap]⟩
    · exact ⟨-(2 * (idx.val : ℚ) - 1) ^ 2, by simp [polygonSystem, polygonSlope]⟩
  compact := polygonSystem_compact hc
  nonempty := by
    obtain ⟨point, hp, _⟩ := (show none ∈ (polygonSystem count).used by
      rw [polygonSystem_used]
      trivial)
    exact ⟨point, hp⟩

/-- For every `sides ≥ 3`, there is a regular rational `2`-polytope with `sides` facets. -/
theorem polygon (sides : ℕ) (hs : 3 ≤ sides) :
    ∃ poly : RationalHPolytope,
      poly.sys.IsRegular ∧ poly.dimension = 2 ∧ poly.facetCount = sides := by
  let poly := polygonPoly (sides - 1) (by omega)
  have reg : poly.sys.IsRegular := polygonSystem_isRegular (sides - 1)
  refine ⟨poly, reg, ?_, ?_⟩
  · rw [RationalHPolytope.dimension, reg.dim_body poly.nonempty]
    change finrank ℝ (ℝ × ℝ) = 2
    simp
  · rw [RationalHPolytope.facetCount, reg.ncard_facets]
    change (polygonSystem (sides - 1)).used.ncard = _
    simp [polygonSystem_used, Nat.sub_add_cancel (show 1 ≤ sides by omega)]

private def simplexTotal (size : ℕ) : (Fin size → ℝ) →ₗ[ℝ] ℝ :=
  ∑ idx, LinearMap.proj idx

private theorem simplexTotal_apply {size : ℕ} (point : Fin size → ℝ) :
    simplexTotal size point = ∑ idx, point idx := by
  simp [simplexTotal, LinearMap.sum_apply]

private def simplexSystem (size : ℕ) : InequalitySystem (Fin size → ℝ) (Option (Fin size)) where
  normal
    | none => -simplexTotal size
    | some idx => LinearMap.proj idx
  rhs
    | none => -1
    | some _ => 0

private theorem simplexSystem_zero_mem (size : ℕ) : 0 ∈ (simplexSystem size).body := by
  rintro (_ | idx) <;> simp [simplexSystem, simplexTotal_apply]

private theorem simplexSystem_compact (size : ℕ) : IsCompact (simplexSystem size).body := by
  apply (isCompact_Icc (a := (0 : Fin size → ℝ)) (b := 1)).of_isClosed_subset
    (simplexSystem size).isClosed_body
  intro point hp
  have hn : ∀ idx, 0 ≤ point idx := fun idx => hp (some idx)
  have hu : ∑ idx, point idx ≤ 1 := by
    simpa [simplexSystem, simplexTotal_apply] using hp none
  exact ⟨hn, fun idx =>
    (Finset.single_le_sum (fun other _ => hn other) (Finset.mem_univ idx)).trans hu⟩

private theorem simplexSystem_used {size : ℕ} (hs : 0 < size) :
    (simplexSystem size).used = univ := by
  apply eq_univ_of_forall
  rintro (_ | idx)
  · let first : Fin size := ⟨0, hs⟩
    refine ⟨Pi.single first 1, ?_, ?_⟩
    · rintro (_ | idx)
      · simp [simplexSystem, simplexTotal_apply]
      · simp only [simplexSystem, LinearMap.proj_apply, Pi.single_apply]
        split <;> norm_num
    · simp [InequalitySystem.active, simplexSystem, simplexTotal_apply]
  · exact ⟨0, simplexSystem_zero_mem size, rfl⟩

private theorem simplexSystem_isRegular (size : ℕ) : (simplexSystem size).IsRegular := by
  intro point _ values
  let base := fun idx => values (some idx)
  by_cases ht : none ∈ (simplexSystem size).active point
  swap
  · refine ⟨base, ?_⟩
    rintro (_ | idx) hh
    · exact (ht hh).elim
    · rfl
  have hex : ∃ idx, point idx ≠ 0 := by
    by_contra! hn
    simp [InequalitySystem.active, simplexSystem, simplexTotal_apply, hn] at ht
  obtain ⟨idx, hi⟩ := hex
  refine ⟨base + Pi.single idx (-values none - simplexTotal size base), ?_⟩
  rintro (_ | other) hh
  · simp [simplexSystem, map_add, simplexTotal_apply]
  · have hn : other ≠ idx := by
      rintro rfl
      exact hi hh
    simp [simplexSystem, base, hn]

private def simplexPoly (size : ℕ) : RationalHPolytope where
  Space := Fin size → ℝ
  Coord := Fin size
  basis := Pi.basisFun ℝ _
  Row := Option (Fin size)
  sys := simplexSystem size
  rationalNormal := by
    rintro (_ | idx) coord
    · exact ⟨-1, by simp [simplexSystem, simplexTotal_apply, Pi.basisFun_apply]⟩
    · by_cases he : idx = coord
      · exact ⟨1, by simp [simplexSystem, Pi.basisFun_apply, he]⟩
      · exact ⟨0, by simp [simplexSystem, Pi.basisFun_apply, he]⟩
  rationalRhs := by
    rintro (_ | idx)
    · exact ⟨-1, by simp [simplexSystem]⟩
    · exact ⟨0, by simp [simplexSystem]⟩
  compact := simplexSystem_compact size
  nonempty := ⟨0, simplexSystem_zero_mem size⟩

/-- For every `size ≥ 1`, there is a regular rational `size`-polytope with `size + 1` facets. -/
theorem simplex (size : ℕ) (hs : 0 < size) :
    ∃ poly : RationalHPolytope,
      poly.sys.IsRegular ∧ poly.dimension = size ∧ poly.facetCount = size + 1 := by
  let poly := simplexPoly size
  have reg : poly.sys.IsRegular := simplexSystem_isRegular size
  refine ⟨poly, reg, ?_, ?_⟩
  · rw [RationalHPolytope.dimension, reg.dim_body poly.nonempty]
    change finrank ℝ (Fin size → ℝ) = _
    simp
  · rw [RationalHPolytope.facetCount, reg.ncard_facets]
    change (simplexSystem size).used.ncard = _
    simp [simplexSystem_used hs]

end Cslib.Polyhedra.Hirsch
