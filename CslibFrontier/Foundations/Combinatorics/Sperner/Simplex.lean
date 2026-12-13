/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int

/-!
# Sperner's lemma on the Kuhn-triangulated standard simplex

This file proves the classical `d`-dimensional Sperner lemma in its parity form
[Sperner1928] (§3, pp. 267–268) for the explicit finite family `allKuhnSimplices` (the Kuhn
triangulation of the `N`-subdivided standard `d`-simplex `Δ_d(N)`; the name "triangulation" is
descriptive, and no theorem here proves that `allKuhnSimplices` covers or triangulates `Δ_d(N)`,
leaving covering/triangulation properties and the remaining `#3087` objectives open). Simplices are
represented in cumulative order-simplex coordinates `0 ≤ y 0 ≤ y 1 ≤ ... ≤ y (d - 1) ≤ N`
converted to barycentric lattice coordinates `Fin (d + 1) → ℕ` summing to `N`. Whereas
[Sperner1928] treats general simplicial subdivisions of a simplex, this module specializes to
`allKuhnSimplices` and reduces the classical parity theorem to the hypergrid Sperner theorem
`Cslib.Sperner.IsHypergridSperner.odd_card_isPanchromatic` via a suffix-minimum retraction.

For the Kuhn triangulation of the hypergrid `∏ i, [0, N i]`, see
`CslibFrontier/Foundations/Combinatorics/Sperner/Kuhn.lean`. Here `Simplex.KuhnSimplex d N` is
defined as a dedicated wrapper rather than reusing `Cslib.Sperner.KuhnSimplex d` directly: it
bundles the cumulative order-simplex invariants (`mono`, `lt_N`, `tie`) and the reversed (`k.rev`)
vertex order so `cumVertex`, `cumToBary`, and `vertex` expose total `ℕ` barycentric
coordinates summing to `N` without repeating side-condition hypotheses at every call site;
`odd_card_isRainbow` identifies `allKuhnSimplices d N` bijectively with a subfamily of
`kuhnSimplices d (fun _ => N)` via `Fin.revPerm`. Note also that `IsSpernerColoring` enforces the
classical simplex boundary condition (`∑ i, v i = N → v (c v) ≠ 0`, i.e., `v i = 0` forbids colour
`i`), whereas `Cslib.Sperner.IsHypergridSperner` enforces the cube boundary condition. Since
`N = 0` admits no coloring satisfying `IsSpernerColoring d 0 c` (`IsSpernerColoring.pos`), `0 < N`
is derived automatically without an explicit hypothesis.

## Main definitions

* `Cslib.Sperner.Simplex.KuhnSimplex`: Kuhn `d`-simplices in cumulative order-simplex coordinates.
* `Cslib.Sperner.Simplex.allKuhnSimplices`: finite set of all Kuhn `d`-simplices in `Δ_d(N)`.
* `Cslib.Sperner.Simplex.cumToBary`, `Cslib.Sperner.Simplex.KuhnSimplex.vertex`: barycentric
  lattice coordinates summing to `N`.
* `Cslib.Sperner.Simplex.IsSpernerColoring`: classical simplex Sperner boundary condition.
* `Cslib.Sperner.Simplex.KuhnSimplex.IsRainbow`: panchromaticity (`Function.Bijective` coloring
  on the `d + 1` vertices).

## Main results

* `Cslib.Sperner.Simplex.odd_card_isRainbow`: **Sperner's lemma**, parity form (`Odd` count of
  rainbow simplices for every `d, N : ℕ`).
* `Cslib.Sperner.Simplex.exists_isRainbow`: **Sperner's lemma**, existence of a rainbow simplex.

## References

* [E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes*,
  Abh. Math. Semin. Univ. Hambg. 6 (1928)][Sperner1928]
-/

public section

namespace Cslib.Sperner.Simplex

open Finset

open scoped BigOperators

/-! ### Kuhn simplices in cumulative and barycentric coordinates -/

section Simplices

/-- A `d`-simplex in the Kuhn / Freudenthal triangulation of the `N`-subdivided
standard `d`-simplex `Δ_d(N)`, represented in cumulative order-simplex coordinates
`0 ≤ y 0 ≤ y 1 ≤ ... ≤ y (d - 1) ≤ N`:
- `base : Fin d → ℕ` is monotone with `∀ j, base j < N`;
- `perm : Equiv.Perm (Fin d)` records the coordinate-increment order, with tie-breaking
  `base j = base (j + 1) → perm.symm (j + 1) < perm.symm j` so that every intermediate
  vertex stays monotone. -/
structure KuhnSimplex (d N : ℕ) where
  /-- Cumulative lower-corner coordinates `0 ≤ base 0 ≤ ... ≤ base (d - 1) < N`. -/
  base : Fin d → ℕ
  /-- Coordinate-increment order permutation. -/
  perm : Equiv.Perm (Fin d)
  /-- Monotonicity of cumulative base coordinates. -/
  mono : Monotone base
  /-- Strict upper bound on cumulative base coordinates. -/
  lt_N : ∀ j : Fin d, base j < N
  /-- Tie-breaking rule ensuring all simplex vertices remain monotone. -/
  tie : ∀ (j : ℕ) (hj : j + 1 < d),
    base ⟨j, Nat.lt_of_succ_lt hj⟩ = base ⟨j + 1, hj⟩ →
    perm.symm ⟨j + 1, hj⟩ < perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩

instance {d N : ℕ} : DecidableEq (KuhnSimplex d N) := fun s t =>
  if h : s.base = t.base ∧ s.perm = t.perm then
    isTrue (by cases s; cases t; simp only at h; rcases h with ⟨rfl, rfl⟩; rfl)
  else
    isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

/-- Extensionality for `KuhnSimplex`: equality of `base` and `perm`. -/
@[ext]
theorem KuhnSimplex.ext {d N : ℕ} {s t : KuhnSimplex d N}
    (hb : s.base = t.base) (hp : s.perm = t.perm) : s = t := by
  cases s; cases t; cases hb; cases hp; rfl

/-- The `Finset` of all Kuhn `d`-simplices in `Δ_d(N)`. -/
def allKuhnSimplices (d N : ℕ) : Finset (KuhnSimplex d N) :=
  let valid := (Finset.univ : Finset ((Fin d → Fin N) × Equiv.Perm (Fin d))).filter fun p =>
    (∀ a b : Fin d, a ≤ b → (p.1 a).val ≤ (p.1 b).val) ∧
    ∀ (j : Fin d) (hj : j.val + 1 < d),
      (p.1 j).val = (p.1 ⟨j.val + 1, hj⟩).val →
      p.2.symm ⟨j.val + 1, hj⟩ < p.2.symm j
  valid.attach.image fun ⟨p, hp⟩ =>
    let h := (Finset.mem_filter.mp hp).2
    ⟨fun j => (p.1 j).val, p.2, fun _ _ hab => h.1 _ _ hab, fun j => (p.1 j).isLt,
      fun j hj => h.2 ⟨j, Nat.lt_of_succ_lt hj⟩ hj⟩

/-- Every `σ : KuhnSimplex d N` belongs to `allKuhnSimplices d N`. -/
@[simp]
theorem mem_allKuhnSimplices {d N : ℕ} (σ : KuhnSimplex d N) :
    σ ∈ allKuhnSimplices d N := by
  refine Finset.mem_image.mpr ⟨⟨(fun j => ⟨σ.base j, σ.lt_N j⟩, σ.perm), ?_⟩,
    Finset.mem_attach _ _, KuhnSimplex.ext rfl rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hab => σ.mono hab,
    fun j hj => σ.tie j.val hj⟩

/-- The `k`-th vertex (`k : Fin (d + 1)`) of `σ : KuhnSimplex d N` in cumulative order-simplex
coordinates `Fin d → ℕ`: `y j = base j + 1` if `perm.symm j < k`, else `base j`. -/
def KuhnSimplex.cumVertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (j : Fin d) : ℕ :=
  σ.base j + if (σ.perm.symm j).val < k.val then 1 else 0

/-- Characterizing equation for `KuhnSimplex.cumVertex`. -/
theorem KuhnSimplex.cumVertex_apply {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (j : Fin d) :
    σ.cumVertex k j = σ.base j + if (σ.perm.symm j).val < k.val then 1 else 0 := by
  simp [KuhnSimplex.cumVertex]

private lemma monotone_of_le_succ {d : ℕ} {f : Fin d → ℕ}
    (hstep : ∀ (m : ℕ) (hm : m + 1 < d),
      f ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ f ⟨m + 1, hm⟩) :
    Monotone f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a ≤ b at hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (Nat.lt_of_succ_lt hb)).trans (hstep m hb)

/-- Cumulative coordinates of any vertex of `σ` are monotone. -/
theorem KuhnSimplex.cumVertex_mono {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    Monotone (σ.cumVertex k) := by
  refine monotone_of_le_succ fun m hm => ?_
  have hble : σ.base ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ σ.base ⟨m + 1, hm⟩ :=
    σ.mono (Fin.mk_le_mk.mpr (Nat.le_succ m))
  rcases eq_or_lt_of_le hble with hEq | hlt
  · have htie := σ.tie m hm hEq
    simp only [cumVertex_apply, hEq]
    split_ifs <;> omega
  · simp only [cumVertex_apply]
    split_ifs <;> omega

/-- Every cumulative coordinate of any vertex of `σ` is bounded above by `N`. -/
theorem KuhnSimplex.cumVertex_le_N {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (j : Fin d) : σ.cumVertex k j ≤ N := by
  have := σ.lt_N j
  rw [cumVertex_apply]
  split_ifs <;> omega

/-- Convert cumulative coordinates `y : Fin d → ℕ` (`0 ≤ y 0 ≤ ... ≤ y (d - 1) ≤ N`) to
barycentric lattice coordinates `v : Fin (d + 1) → ℕ` summing to `N`:
`v 0 = y 0`, `v (j + 1) = y (j + 1) - y j`, `v d = N - y (d - 1)` (and `v 0 = N` when `d = 0`). -/
def cumToBary {d : ℕ} (N : ℕ) (y : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  if h0 : i.val = 0 then
    if hd : 0 < d then y ⟨0, hd⟩ else N
  else if hlt : i.val < d then
    y ⟨i.val, hlt⟩ - y ⟨i.val - 1, by omega⟩
  else
    N - y ⟨d - 1, by omega⟩

/-- In dimension `0`, `cumToBary` returns `N`. -/
theorem cumToBary_zero_of_zero {N : ℕ} (y : Fin 0 → ℕ) : cumToBary N y 0 = N := by
  simp [cumToBary]

/-- In positive dimension, the `0`-th barycentric coordinate is `y 0`. -/
theorem cumToBary_zero {d N : ℕ} (y : Fin (d + 1) → ℕ) : cumToBary N y 0 = y 0 := by
  simp [cumToBary]

/-- Interior barycentric coordinates equal consecutive cumulative differences. -/
theorem cumToBary_succ_castSucc {d N : ℕ} (y : Fin (d + 1) → ℕ) (j : Fin d) :
    cumToBary N y j.succ.castSucc = y j.succ - y j.castSucc := by
  unfold cumToBary
  rw [dite_eq_right (show j.succ.castSucc.val ≠ 0 by simp),
    dite_eq_left (show j.succ.castSucc.val < d + 1 by simp [j.isLt])]
  rfl

/-- The last barycentric coordinate equals `N - y (Fin.last d)`. -/
theorem cumToBary_last {d N : ℕ} (y : Fin (d + 1) → ℕ) :
    cumToBary N y (Fin.last (d + 1)) = N - y (Fin.last d) := by
  unfold cumToBary
  rw [dite_eq_right (show (Fin.last (d + 1)).val ≠ 0 by simp),
    dite_eq_right (show ¬ (Fin.last (d + 1)).val < d + 1 by simp)]
  rfl

/-- Barycentric coordinates produced by `cumToBary` sum to `N` when `y` is monotone and
bounded above by `N`. -/
theorem sum_cumToBary {d N : ℕ} {y : Fin d → ℕ}
    (hmono : Monotone y) (hle : ∀ j, y j ≤ N) :
    ∑ i : Fin (d + 1), cumToBary N y i = N := by
  cases d with
  | zero => simp [cumToBary_zero_of_zero]
  | succ m =>
    have hprefix : ∀ (r : ℕ) (hr : r < m + 1),
        ∑ i : Fin (r + 1), cumToBary N y ⟨i.val, by omega⟩ = y ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro hr; simp [cumToBary]
      | succ k ih =>
        intro hk
        have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih hk']
        have hval : cumToBary N y ⟨k + 1, by omega⟩ = y ⟨k + 1, hk⟩ - y ⟨k, hk'⟩ := by
          simp [cumToBary, show k + 1 < m + 1 from hk]
        have hle_k : y ⟨k, hk'⟩ ≤ y ⟨k + 1, hk⟩ :=
          hmono (Fin.mk_le_mk.mpr (Nat.le_succ k))
        rw [hval]
        omega
    rw [Fin.sum_univ_castSucc, cumToBary_last,
      show (∑ i : Fin (m + 1), cumToBary N y i.castSucc) =
        ∑ i : Fin (m + 1), cumToBary N y ⟨i.val, by omega⟩ from rfl,
      hprefix m (Nat.lt_succ_self m)]
    have hle_m := hle (Fin.last m)
    change y (Fin.last m) + (N - y (Fin.last m)) = N
    omega

/-- The `k`-th vertex of `σ : KuhnSimplex d N` in barycentric lattice coordinates
`Fin (d + 1) → ℕ` summing to `N`. -/
def KuhnSimplex.vertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) : Fin (d + 1) → ℕ :=
  cumToBary N (σ.cumVertex k)

/-- Characterizing equation for `KuhnSimplex.vertex`. -/
theorem KuhnSimplex.vertex_eq {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    σ.vertex k = cumToBary N (σ.cumVertex k) := by
  simp [KuhnSimplex.vertex]

/-- The barycentric coordinates of any vertex of `σ` sum to `N`. -/
theorem KuhnSimplex.vertex_sum {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    ∑ i : Fin (d + 1), σ.vertex k i = N :=
  sum_cumToBary (σ.cumVertex_mono k) (σ.cumVertex_le_N k)

private lemma vertex_le_vertex_add_one {d N : ℕ} (σ : KuhnSimplex d N)
    (k₁ k₂ : Fin (d + 1)) (i : Fin (d + 1)) :
    σ.vertex k₁ i ≤ σ.vertex k₂ i + 1 := by
  simp only [KuhnSimplex.vertex_eq, cumToBary, KuhnSimplex.cumVertex_apply]
  split_ifs <;> omega

/-- Any two vertices of the same Kuhn simplex differ by at most `1` in every barycentric
coordinate. -/
theorem KuhnSimplex.vertex_diff_le_one {d N : ℕ} (σ : KuhnSimplex d N)
    (k₁ k₂ : Fin (d + 1)) (i : Fin (d + 1)) :
    |((σ.vertex k₁ i : ℤ) - (σ.vertex k₂ i : ℤ))| ≤ 1 := by
  have h1 := vertex_le_vertex_add_one σ k₁ k₂ i
  have h2 := vertex_le_vertex_add_one σ k₂ k₁ i
  rw [abs_le]
  omega

/-- A coloring `c : (Fin (d + 1) → ℕ) → Fin (d + 1)` satisfies the **classical Sperner
boundary condition** on `Δ_d(N)` if every vertex `v` with `∑ i, v i = N` receives a colour `c v`
whose barycentric coordinate `v (c v)` is nonzero (equivalently, `v i = 0 → c v ≠ i`). -/
@[expose] def IsSpernerColoring (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) : Prop :=
  ∀ v : Fin (d + 1) → ℕ, (∑ i, v i = N) → v (c v) ≠ 0

/-- A simplex carrying a proper Sperner coloring has positive subdivision `N`. -/
theorem IsSpernerColoring.pos {d N : ℕ} {c : (Fin (d + 1) → ℕ) → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) : 0 < N :=
  Nat.pos_of_ne_zero fun h => hc (fun _ => 0) (by simp [h]) rfl

/-- A Kuhn simplex `σ` is **rainbow** (panchromatic) under `c` if its `d + 1` vertices
receive all `d + 1` distinct colours `Fin (d + 1)`. -/
@[expose] def KuhnSimplex.IsRainbow {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) : Prop :=
  Function.Bijective (fun k : Fin (d + 1) => c (σ.vertex k))

instance {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) (σ : KuhnSimplex d N) :
    Decidable (σ.IsRainbow c) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Simplices

/-! ### Reduction to hypergrid Sperner's lemma via suffix-minimum retraction -/

section HypergridReduction

/-- Monotone retraction onto the order simplex `0 ≤ y 0 ≤ ... ≤ y (d - 1)`: the suffix minimum
`sufMin y i = min_{j ≥ i} y j`. -/
private def sufMin {d : ℕ} (y : Fin d → ℕ) (i : Fin d) : ℕ :=
  (univ.filter (i ≤ ·)).inf' ⟨i, mem_filter.mpr ⟨mem_univ i, le_rfl⟩⟩ y

private lemma sufMin_le {d : ℕ} (y : Fin d → ℕ) (i : Fin d) : sufMin y i ≤ y i :=
  inf'_le y (mem_filter.mpr ⟨mem_univ i, le_rfl⟩)

private lemma sufMin_mono {d : ℕ} (y : Fin d → ℕ) : Monotone (sufMin y) := by
  intro a b hab
  refine le_inf' _ _ fun k hk => inf'_le y ?_
  exact mem_filter.mpr ⟨mem_univ k, hab.trans (mem_filter.mp hk).2⟩

private lemma sufMin_le_N {d N : ℕ} {y : Fin d → ℕ} (hy : ∀ i, y i ≤ N) (i : Fin d) :
    sufMin y i ≤ N :=
  (sufMin_le y i).trans (hy i)

private lemma sufMin_eq_self {d : ℕ} {y : Fin d → ℕ} (hmono : Monotone y) :
    sufMin y = y := by
  ext i
  exact le_antisymm (sufMin_le y i) (le_inf' _ _ fun _ hj => hmono (mem_filter.mp hj).2)

private def retractedColoring {d : ℕ} (N : ℕ)
    (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) (y : Fin d → ℕ) : Fin (d + 1) :=
  c (cumToBary N (sufMin y))

private lemma cumToBary_eq_zero_of_eq_zero {d N : ℕ} {z : Fin d → ℕ} {k : Fin d}
    (hk : z k = 0) : cumToBary N z k.castSucc = 0 := by
  rcases Nat.eq_zero_or_pos k.val with hkz | hkpos
  · have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hzero : (⟨0, hd⟩ : Fin d) = k := Fin.ext hkz.symm
    unfold cumToBary
    rw [dite_eq_left (show k.castSucc.val = 0 from hkz), dite_eq_left hd, hzero, hk]
  · unfold cumToBary
    rw [dite_eq_right (show k.castSucc.val ≠ 0 from Nat.ne_of_gt hkpos),
      dite_eq_left (show k.castSucc.val < d from k.isLt)]
    have hsub : (⟨k.castSucc.val, k.isLt⟩ : Fin d) = k := rfl
    rw [hsub, hk]
    exact Nat.zero_sub _

private lemma cumToBary_eq_zero_of_le {d N : ℕ} {z : Fin d → ℕ} {j : ℕ} (hj : j + 1 < d)
    (hle : z ⟨j + 1, hj⟩ ≤ z ⟨j, Nat.lt_of_succ_lt hj⟩) :
    cumToBary N z ⟨j + 1, by omega⟩ = 0 := by
  unfold cumToBary
  rw [dite_eq_right (Nat.succ_ne_zero j), dite_eq_left hj]
  exact Nat.sub_eq_zero_of_le hle

private lemma cumToBary_sufMin_succ_eq_zero {d N : ℕ} {y : Fin d → ℕ}
    (hy : ∀ j, y j ≤ N) {i : Fin d} (hi : y i = N) :
    cumToBary N (sufMin y) i.succ = 0 := by
  by_cases hlt : i.val + 1 < d
  · refine cumToBary_eq_zero_of_le hlt (le_inf' _ _ fun k hk => ?_)
    have hik : i.val ≤ k.val := (mem_filter.mp hk).2
    rcases eq_or_lt_of_le hik with heq | hlt_k
    · rw [Fin.ext heq.symm, hi]
      exact sufMin_le_N hy _
    · exact inf'_le y (mem_filter.mpr ⟨mem_univ k, Fin.mk_le_mk.mpr hlt_k⟩)
  · unfold cumToBary
    rw [dite_eq_right (show i.succ.val ≠ 0 from Nat.succ_ne_zero i.val),
      dite_eq_right (show ¬ i.succ.val < d from hlt)]
    refine Nat.sub_eq_zero_of_le (le_inf' _ _ fun k hk => ?_)
    have hk_le : d - 1 ≤ k.val := (mem_filter.mp hk).2
    have hki : k = i := Fin.ext (by
      have hk_lt := k.isLt; have hi_lt := i.isLt
      change ¬ i.val + 1 < d at hlt; omega)
    rw [hki, hi]

private lemma isHypergridSperner_retractedColoring {d N : ℕ}
    {c : (Fin (d + 1) → ℕ) → Fin (d + 1)} (hc : IsSpernerColoring d N c) :
    Cslib.Sperner.IsHypergridSperner (fun _ : Fin d => N) (retractedColoring N c) := by
  intro y hy i
  have hsum : ∑ j : Fin (d + 1), cumToBary N (sufMin y) j = N :=
    sum_cumToBary (sufMin_mono y) (sufMin_le_N hy)
  have hnz := hc (cumToBary N (sufMin y)) hsum
  refine ⟨fun hi0 => ?_, fun hiN heq => ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    have hval : (retractedColoring N c y).val ≤ i.val := Fin.le_def.mp hle
    let k : Fin d := ⟨(retractedColoring N c y).val, lt_of_le_of_lt hval i.isLt⟩
    have hsk : sufMin y k = 0 :=
      Nat.eq_zero_of_le_zero ((sufMin_mono y (Fin.mk_le_mk.mpr hval)).trans
        (hi0 ▸ sufMin_le y i))
    have hcz : cumToBary N (sufMin y) k.castSucc = 0 := cumToBary_eq_zero_of_eq_zero hsk
    have hk_eq : k.castSucc = retractedColoring N c y := Fin.ext rfl
    rw [hk_eq] at hcz
    exact hnz hcz
  · have hzero := cumToBary_sufMin_succ_eq_zero hy hiN
    change c (cumToBary N (sufMin y)) = i.succ at heq
    rw [← heq] at hzero
    exact hnz hzero

private lemma not_isPanchromatic_of_vertex_le {d N : ℕ}
    {c : (Fin (d + 1) → ℕ) → Fin (d + 1)} (hc : IsSpernerColoring d N c)
    {s : Cslib.Sperner.KuhnSimplex d}
    (hs : s ∈ Cslib.Sperner.kuhnSimplices d (fun _ => N))
    (j : ℕ) (hj : j + 1 < d)
    (hle : ∀ k : Fin (d + 1),
      s.vertex k ⟨j + 1, hj⟩ ≤ s.vertex k ⟨j, Nat.lt_of_succ_lt hj⟩) :
    ¬ Cslib.Sperner.IsPanchromatic (retractedColoring N c) s := by
  intro hpan
  let j₀ : Fin d := ⟨j, Nat.lt_of_succ_lt hj⟩
  let j₁ : Fin d := ⟨j + 1, hj⟩
  obtain ⟨k, hk⟩ := hpan j₁.castSucc
  have hsum : ∑ i : Fin (d + 1), cumToBary N (sufMin (s.vertex k)) i = N :=
    sum_cumToBary (sufMin_mono (s.vertex k))
      (sufMin_le_N (Cslib.Sperner.KuhnSimplex.vertex_le hs k))
  have hnz : cumToBary N (sufMin (s.vertex k)) j₁.castSucc ≠ 0 := by
    have h0 := hc (cumToBary N (sufMin (s.vertex k))) hsum
    change c (cumToBary N (sufMin (s.vertex k))) = j₁.castSucc at hk
    rw [hk] at h0
    exact h0
  have hsuf : sufMin (s.vertex k) j₁ ≤ sufMin (s.vertex k) j₀ := by
    refine le_inf' _ _ fun m hm => ?_
    have hjm : j ≤ m.val := (mem_filter.mp hm).2
    rcases eq_or_lt_of_le hjm with heq | hlt
    · rw [show m = j₀ from Fin.ext heq.symm]
      exact (sufMin_le (s.vertex k) j₁).trans (hle k)
    · exact inf'_le (s.vertex k) (mem_filter.mpr ⟨mem_univ m, Fin.mk_le_mk.mpr hlt⟩)
  exact absurd (cumToBary_eq_zero_of_le hj hsuf) hnz

private lemma mono_of_isPanchromatic {d N : ℕ}
    {c : (Fin (d + 1) → ℕ) → Fin (d + 1)} (hc : IsSpernerColoring d N c)
    {s : Cslib.Sperner.KuhnSimplex d}
    (hs : s ∈ Cslib.Sperner.kuhnSimplices d (fun _ => N))
    (hpan : Cslib.Sperner.IsPanchromatic (retractedColoring N c) s) :
    Monotone s.base := by
  refine monotone_of_le_succ fun j hj => ?_
  by_contra hlt
  rw [not_le] at hlt
  refine not_isPanchromatic_of_vertex_le hc hs j hj (fun k => ?_) hpan
  exact (Cslib.Sperner.KuhnSimplex.vertex_le_base_add_one s k _).trans
    ((Nat.succ_le_of_lt hlt).trans (Cslib.Sperner.KuhnSimplex.base_le_vertex s k _))

private lemma tie_of_isPanchromatic {d N : ℕ}
    {c : (Fin (d + 1) → ℕ) → Fin (d + 1)} (hc : IsSpernerColoring d N c)
    {s : Cslib.Sperner.KuhnSimplex d}
    (hs : s ∈ Cslib.Sperner.kuhnSimplices d (fun _ => N))
    (hpan : Cslib.Sperner.IsPanchromatic (retractedColoring N c) s)
    (j : ℕ) (hj : j + 1 < d)
    (heq : s.base ⟨j, Nat.lt_of_succ_lt hj⟩ = s.base ⟨j + 1, hj⟩) :
    s.rank ⟨j, Nat.lt_of_succ_lt hj⟩ < s.rank ⟨j + 1, hj⟩ := by
  by_contra hle
  rw [not_lt] at hle
  refine not_isPanchromatic_of_vertex_le hc hs j hj (fun k => ?_) hpan
  simp only [Cslib.Sperner.KuhnSimplex.vertex]
  rw [← heq]
  refine Nat.add_le_add_left ?_ _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans (Fin.castSucc_le_castSucc_iff.mpr hle)) h2
  · exact Nat.zero_le 1
  · exact le_rfl

private lemma toKuhn_vertex_eq {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    (⟨σ.base, σ.perm.symm.trans Fin.revPerm⟩ : Cslib.Sperner.KuhnSimplex d).vertex k =
      σ.cumVertex k.rev := by
  ext j
  have hiff : k ≤ (Fin.revPerm (σ.perm.symm j)).castSucc ↔
      (σ.perm.symm j).val < k.rev.val := by
    have hi := (σ.perm.symm j).isLt
    have hk := k.isLt
    simp only [Fin.le_def, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [Cslib.Sperner.KuhnSimplex.vertex, KuhnSimplex.cumVertex_apply,
    Equiv.trans_apply, hiff]

private lemma isPanchromatic_toKuhn_iff {d N : ℕ}
    {c : (Fin (d + 1) → ℕ) → Fin (d + 1)} (σ : KuhnSimplex d N) :
    Cslib.Sperner.IsPanchromatic (retractedColoring N c)
      ⟨σ.base, σ.perm.symm.trans Fin.revPerm⟩ ↔ σ.IsRainbow c := by
  have hcol : ∀ k : Fin (d + 1),
      retractedColoring N c
        ((⟨σ.base, σ.perm.symm.trans Fin.revPerm⟩ : Cslib.Sperner.KuhnSimplex d).vertex k) =
      c (σ.vertex k.rev) := fun k => by
    rw [toKuhn_vertex_eq, retractedColoring, sufMin_eq_self (σ.cumVertex_mono k.rev),
      KuhnSimplex.vertex_eq]
  rw [Cslib.Sperner.IsPanchromatic, KuhnSimplex.IsRainbow,
    Fintype.bijective_iff_surjective_and_card, and_iff_left rfl]
  simp only [Function.comp_def, hcol]
  refine ⟨fun h b => ?_, fun h b => ?_⟩
  · obtain ⟨k, hk⟩ := h b
    exact ⟨k.rev, hk⟩
  · obtain ⟨k, hk⟩ := h b
    exact ⟨k.rev, by dsimp only; rw [Fin.rev_rev]; exact hk⟩

/-- **Sperner's Lemma (Freudenthal / Kuhn Triangulation):**
For any dimension `d : ℕ`, subdivision `N : ℕ`, and proper Sperner coloring
`c : (Fin (d + 1) → ℕ) → Fin (d + 1)` on `Δ_d(N)`, the number of rainbow Kuhn `d`-simplices
in `Δ_d(N)` is **odd**. (When `N = 0`, `hc` is vacuously unsatisfiable by
`IsSpernerColoring.pos`.) -/
theorem odd_card_isRainbow (d : ℕ) {N : ℕ}
    (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) (hc : IsSpernerColoring d N c) :
    Odd ((allKuhnSimplices d N).filter (KuhnSimplex.IsRainbow c)).card := by
  have hcard : ((allKuhnSimplices d N).filter (KuhnSimplex.IsRainbow c)).card =
      #{s ∈ Cslib.Sperner.kuhnSimplices d (fun _ => N) |
        Cslib.Sperner.IsPanchromatic (retractedColoring N c) s} := by
    refine Finset.card_bij
      (fun σ _ => (⟨σ.base, σ.perm.symm.trans Fin.revPerm⟩ : Cslib.Sperner.KuhnSimplex d))
      (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ heq => ?_) (fun s hs => ?_)
    · rw [mem_filter] at hσ
      rw [mem_filter, Cslib.Sperner.mem_kuhnSimplices, isPanchromatic_toKuhn_iff]
      exact ⟨σ.lt_N, hσ.2⟩
    · simp only [Cslib.Sperner.KuhnSimplex.mk.injEq] at heq
      refine KuhnSimplex.ext heq.1 ?_
      have hsymm : σ₁.perm.symm = σ₂.perm.symm := Equiv.ext fun i => by
        have hi := congrArg (fun e : Equiv.Perm (Fin d) => e i) heq.2
        simp only [Equiv.trans_apply, Fin.revPerm_apply] at hi
        exact Fin.rev_injective hi
      simpa only [Equiv.symm_symm] using congrArg Equiv.symm hsymm
    · rw [mem_filter, Cslib.Sperner.mem_kuhnSimplices] at hs
      let σ : KuhnSimplex d N :=
        { base := s.base
          perm := (s.rank.trans Fin.revPerm).symm
          mono := mono_of_isPanchromatic hc (Cslib.Sperner.mem_kuhnSimplices.mpr hs.1) hs.2
          lt_N := hs.1
          tie := fun j hj hEq => by
            rw [Equiv.symm_symm, Equiv.trans_apply, Equiv.trans_apply, Fin.revPerm_apply,
              Fin.revPerm_apply, Fin.rev_lt_rev]
            exact tie_of_isPanchromatic hc (Cslib.Sperner.mem_kuhnSimplices.mpr hs.1)
              hs.2 j hj hEq }
      have hback : (⟨σ.base, σ.perm.symm.trans Fin.revPerm⟩ :
          Cslib.Sperner.KuhnSimplex d) = s :=
        Cslib.Sperner.KuhnSimplex.ext rfl (Equiv.ext fun i => by
          simp only [σ, Equiv.symm_symm, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev])
      exact ⟨σ, mem_filter.mpr ⟨mem_allKuhnSimplices σ,
        (isPanchromatic_toKuhn_iff σ).mp (hback ▸ hs.2)⟩, hback⟩
  rw [hcard]
  exact (isHypergridSperner_retractedColoring hc).odd_card_isPanchromatic

/-- **Existence form of Sperner's Lemma:** every proper Sperner coloring of `Δ_d(N)` has at least
one rainbow Kuhn simplex. (When `N = 0`, `hc` is vacuously unsatisfiable by
`IsSpernerColoring.pos`.) -/
theorem exists_isRainbow (d : ℕ) {N : ℕ}
    (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) (hc : IsSpernerColoring d N c) :
    ∃ σ : KuhnSimplex d N, σ.IsRainbow c := by
  have hpos : 0 < ((allKuhnSimplices d N).filter (KuhnSimplex.IsRainbow c)).card := by
    obtain ⟨k, hk⟩ := odd_card_isRainbow d c hc
    omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (mem_filter.mp hσ).2⟩

end HypergridReduction

end Cslib.Sperner.Simplex
