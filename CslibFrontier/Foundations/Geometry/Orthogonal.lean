/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Defs
import Aesop
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Ring

/-!
# Finite orthogonal polygonal routes

The data are lists of integer points. Their geometric interpretation uses Mathlib's closed real
segments, including every real point between consecutive listed points, rather than only lattice
points. A singleton route has singleton support; an empty route has empty support.

Reversing a route preserves its full real support, proper orthogonality, continuous simplicity,
Manhattan wire length, and segment count. This normalizes supplied incidence routes without
changing their drawing.

## Main definitions

* `Cslib.Orthogonal.Point`, `Cslib.Orthogonal.Route`: finite integer-coordinate data.
* `Cslib.Orthogonal.support`: the continuous support of a polygonal route.
* `Cslib.Orthogonal.IsOrthogonal`: every consecutive segment is axis aligned and nondegenerate.
* `Cslib.Orthogonal.wireLength`: total Manhattan length.
* `Cslib.Orthogonal.EndpointContacts`: every continuous segment intersection is a common endpoint.
* `Cslib.Orthogonal.IsSimple`: no repeated listed points, and distinct consecutive segments have
  only common endpoint contacts. In conjunction with proper segments, this excludes retracing,
  self-crossings, and contacts between nonadjacent segments.
* `mirrorPoint`, `mirrorReal`, `mirrorRoute`: reflection in the vertical axis.

## Main results

* `Cslib.Orthogonal.mem_horizontal`, `Cslib.Orthogonal.mem_vertical`: real segment membership
  characterized by coordinate intervals.
* `Cslib.Orthogonal.mem_support_pair`, `Cslib.Orthogonal.support_bounds_of_points`: continuous
  support of a single segment and coordinate bounding-box preservation.
* `support_reverse`, `isOrthogonal_reverse_iff`, `isSimple_reverse_iff`.
* `wireLength_reverse`, `consecutivePairs_length_reverse`.
* `support_mirrorRoute`, `isOrthogonal_mirrorRoute_iff`, `isSimple_mirrorRoute_iff`.
* `wireLength_mirrorRoute`: reflection preserves Manhattan wire length.

## References

The finite-route definitions and proofs are original.
The finite-route simplicity certificate and elementary proofs are original.
These finite-route reversal lemmas and proofs are original.
These elementary affine-coordinate lemmas and proofs are original.
-/

@[expose] public section

namespace Cslib.Orthogonal

/-- An integer grid point. -/
abbrev Point := ℤ × ℤ

/-- Explicit finite polygonal route data. -/
abbrev Route := List Point

/-- Inclusion of the integer grid into the real plane. -/
def realPoint (p : Point) : ℝ × ℝ := (p.1, p.2)

/-- The geometric inclusion does not identify distinct grid points. -/
theorem realPoint_injective : Function.Injective realPoint :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa [realPoint] using h

/-- A closed real segment between two integer grid points. -/
def segment (a b : Point) : Set (ℝ × ℝ) := _root_.segment ℝ (realPoint a) (realPoint b)

/-- All real points on a finite polygonal route, including isolated listed points. -/
def support (r : Route) : Set (ℝ × ℝ) :=
  {p | (∃ a ∈ r, p = realPoint a) ∨ ∃ e ∈ r.consecutivePairs, p ∈ segment e.1 e.2}

/-- Splitting off the first segment agrees with the continuous polygonal support. -/
theorem support_cons_cons (a b : Point) (r : Route) :
    support (a :: b :: r) = segment a b ∪ support (b :: r) := by
  ext p
  simp only [support, Set.mem_ofPred_eq, List.mem_cons, List.consecutivePairs, List.tail_cons,
    List.zip_cons_cons, exists_eq_or_imp, Set.mem_union]
  have ha : realPoint a ∈ segment a b := left_mem_segment ℝ _ _
  aesop

/-- Every supported point of a route with at least two listed points belongs to one of its
consecutive segments. In this case separate degenerate pieces for listed points are redundant. -/
theorem mem_support_segment {r : Route} (hlen : 2 ≤ r.length) {p : ℝ × ℝ}
    (hp : p ∈ support r) : ∃ e ∈ r.consecutivePairs, p ∈ segment e.1 e.2 := by
  induction r with
  | nil => simp at hlen
  | cons a r ih =>
    rcases r with _ | ⟨b, _ | ⟨c, r⟩⟩
    · simp at hlen
    · rw [support_cons_cons] at hp
      refine ⟨(a, b), by simp [List.consecutivePairs], hp.elim id fun h => ?_⟩
      have hp' : p = realPoint b := by simpa [support, List.consecutivePairs] using h
      exact hp' ▸ right_mem_segment ℝ _ _
    · rw [support_cons_cons] at hp
      rcases hp with hp | hp
      · exact ⟨(a, b), by simp [List.consecutivePairs], hp⟩
      · obtain ⟨e, he, hp⟩ := ih (by simp) hp
        exact ⟨e, List.mem_cons_of_mem (a, b) he, hp⟩

/-- The continuous support of a two-point route `[a, b]` is the segment `segment a b`. -/
theorem mem_support_pair {a b : Point} {p : ℝ × ℝ} :
    p ∈ support [a, b] ↔ p ∈ segment a b := by
  rw [support_cons_cons]
  have hs : p ∈ support [b] ↔ p = realPoint b := by simp [support, List.consecutivePairs]
  exact (Set.mem_union _ _ _).trans ((or_congr_right hs).trans
    ⟨fun h => h.elim id (· ▸ _root_.right_mem_segment ℝ _ _), Or.inl⟩)

/-- The continuous support of a two-point route `[a, b]` equals `segment a b`. -/
theorem support_pair (a b : Point) : support [a, b] = segment a b :=
  Set.ext fun _ => mem_support_pair

/-- A proper axis-aligned segment; zero-length segments are excluded. -/
def AxisAligned (a b : Point) : Prop :=
  (a.1 = b.1 ∨ a.2 = b.2) ∧ a ≠ b

instance (a b : Point) : Decidable (AxisAligned a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Every consecutive segment is proper and axis aligned. -/
def IsOrthogonal (r : Route) : Prop := ∀ e ∈ r.consecutivePairs, AxisAligned e.1 e.2

/-- Orthogonality is decidable by checking the finitely many consecutive segments. -/
instance : DecidablePred IsOrthogonal :=
  fun r => inferInstanceAs (Decidable (∀ e ∈ r.consecutivePairs, AxisAligned e.1 e.2))

/-- Removing the initial listed point preserves proper orthogonality. -/
theorem IsOrthogonal.of_cons {a : Point} {r : Route} (h : IsOrthogonal (a :: r)) :
    IsOrthogonal r := by
  cases r with
  | nil => simp [IsOrthogonal, List.consecutivePairs]
  | cons b r =>
    intro e he
    exact h e (List.mem_cons_of_mem (a, b) he)

/-- Manhattan length of one segment. -/
def length (a b : Point) : ℕ := (b.1 - a.1).natAbs + (b.2 - a.2).natAbs

/-- A pair of lattice points one Manhattan unit apart forms a proper axis-aligned segment. -/
theorem axisAligned_of_length_eq_one {a b : Point} (h : length a b = 1) : AxisAligned a b := by
  rcases a, b with ⟨⟨ax, ay⟩, ⟨bx, by'⟩⟩
  simp only [length, AxisAligned, ne_eq, Prod.mk.injEq] at h ⊢
  omega

/-- Total Manhattan length of the consecutive segments. -/
def wireLength (r : Route) : ℕ := (r.consecutivePairs.map fun e => length e.1 e.2).sum

/-- A bounding rectangle controls the length of any one segment. -/
theorem length_le_box {a b : Point} {w h : ℕ}
    (ha : 0 ≤ a.1 ∧ a.1 ≤ w ∧ 0 ≤ a.2 ∧ a.2 ≤ h)
    (hb : 0 ≤ b.1 ∧ b.1 ≤ w ∧ 0 ≤ b.2 ∧ b.2 ≤ h) : length a b ≤ w + h := by
  unfold length
  omega

/-- Bounding all listed points bounds the total wire length by the number of segments times
the sum of the rectangle sides. -/
theorem wireLength_le_box {r : Route} {w h : ℕ}
    (hr : ∀ p ∈ r, 0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) :
    wireLength r ≤ r.consecutivePairs.length * (w + h) := by
  calc wireLength r ≤ (r.consecutivePairs.map fun _ => w + h).sum :=
      List.sum_le_sum fun e he => length_le_box (hr e.1 (List.of_mem_zip he).1)
        (hr e.2 (List.mem_of_mem_tail (List.of_mem_zip he).2))
    _ = _ := by simp

/-- A strict transverse horizontal/vertical crossing at a real point. The strict inequalities
exclude endpoints and bends. -/
def Transverse (a b c d : Point) (p : ℝ × ℝ) : Prop :=
  (a.2 = b.2 ∧ c.1 = d.1 ∧ p = ((c.1 : ℝ), (a.2 : ℝ)) ∧
    min a.1 b.1 < c.1 ∧ c.1 < max a.1 b.1 ∧ min c.2 d.2 < a.2 ∧ a.2 < max c.2 d.2) ∨
  (a.1 = b.1 ∧ c.2 = d.2 ∧ p = ((a.1 : ℝ), (c.2 : ℝ)) ∧
    min c.1 d.1 < a.1 ∧ a.1 < max c.1 d.1 ∧ min a.2 b.2 < c.2 ∧ c.2 < max a.2 b.2)

/-- Every real segment lies in its coordinate bounding rectangle. -/
theorem mem_segment_bounds {a b : Point} {p : ℝ × ℝ} (hp : p ∈ segment a b) :
    p.1 ∈ Set.uIcc (a.1 : ℝ) (b.1 : ℝ) ∧
    p.2 ∈ Set.uIcc (a.2 : ℝ) (b.2 : ℝ) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  constructor <;> rw [← segment_eq_uIcc] <;> exact ⟨s, t, hs, ht, hst, rfl⟩

/-- If every listed point of a route lies in `[x₀, x₁] × [y₀, y₁]`, then every point of its
continuous support lies in `[x₀, x₁] × [y₀, y₁]`. -/
theorem support_bounds_of_points {r : Route} {x₀ x₁ y₀ y₁ : ℤ}
    (h : ∀ q ∈ r, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ y₀ ≤ q.2 ∧ q.2 ≤ y₁)
    {p : ℝ × ℝ} (hp : p ∈ support r) :
    (x₀ : ℝ) ≤ p.1 ∧ p.1 ≤ x₁ ∧ (y₀ : ℝ) ≤ p.2 ∧ p.2 ≤ y₁ := by
  have cb (q : Point) (hq : q ∈ r) :
      (x₀ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ x₁ ∧ (y₀ : ℝ) ≤ q.2 ∧ (q.2 : ℝ) ≤ y₁ := by
    exact_mod_cast h q hq
  rcases hp with ⟨q, hq, rfl⟩ | ⟨e, he, hp⟩
  · exact cb q hq
  · have ha := cb e.1 (List.of_mem_zip he).1
    have hb := cb e.2 (List.mem_of_mem_tail (List.of_mem_zip he).2)
    obtain ⟨hx, hy⟩ := mem_segment_bounds hp
    rw [Set.mem_uIcc] at hx hy
    exact ⟨hx.elim (ha.1.trans ·.1) (hb.1.trans ·.1),
      hx.elim (·.2.trans hb.2.1) (·.2.trans ha.2.1),
      hy.elim (ha.2.2.1.trans ·.1) (hb.2.2.1.trans ·.1),
      hy.elim (·.2.trans hb.2.2.2) (·.2.trans ha.2.2.2)⟩

/-- Horizontal real segment membership is a one-dimensional interval test. -/
theorem mem_horizontal {a b y : ℝ} {p : ℝ × ℝ} :
    p ∈ _root_.segment ℝ (a, y) (b, y) ↔ p.2 = y ∧ p.1 ∈ Set.uIcc a b := by
  rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨hy, hx⟩
    exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩

/-- Vertical real segment membership is a one-dimensional interval test. -/
theorem mem_vertical {x a b : ℝ} {p : ℝ × ℝ} :
    p ∈ _root_.segment ℝ (x, a) (x, b) ↔ p.1 = x ∧ p.2 ∈ Set.uIcc a b := by
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.2, hy, Prod.ext hx.symm rfl⟩

/-- Integer points on an axis-aligned segment can be checked using integer inequalities. -/
theorem realPoint_mem_segment_iff {a b p : Point} (h : a.1 = b.1 ∨ a.2 = b.2) :
    realPoint p ∈ segment a b ↔
      min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
      min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  rcases a, b, p with ⟨⟨ax, ay⟩, ⟨bx, by'⟩, ⟨px, py⟩⟩
  dsimp only at h
  rcases h with rfl | rfl <;>
    simp only [segment, realPoint, mem_vertical, mem_horizontal, Set.mem_uIcc] <;>
    norm_cast <;> omega

/-- Integer-point membership in an orthogonal route is an entirely integer-arithmetic test,
while its meaning remains membership in the continuous real support. -/
theorem realPoint_mem_support_iff {r : Route} (hr : IsOrthogonal r) (p : Point) :
    realPoint p ∈ support r ↔ p ∈ r ∨ ∃ e ∈ r.consecutivePairs,
      let (a, b) := e
      min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
      min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  simp only [support, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a, ha, heq⟩ | ⟨e, he, hp⟩)
    · exact Or.inl (realPoint_injective heq ▸ ha)
    · exact Or.inr ⟨e, he, (realPoint_mem_segment_iff (hr e he).1).1 hp⟩
  · rintro (hp | ⟨e, he, hp⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨e, he, (realPoint_mem_segment_iff (hr e he).1).2 hp⟩

end Cslib.Orthogonal

/-! ### Continuous simplicity certificates for finite polygonal routes -/

namespace Cslib.Orthogonal

/-- Two continuous closed segments contact only at common endpoints. -/
def EndpointContacts (a b c d : Point) : Prop :=
  ∀ p ∈ segment a b, p ∈ segment c d →
    (p = realPoint a ∨ p = realPoint b) ∧ (p = realPoint c ∨ p = realPoint d)

/-- Interchanging the two segments preserves the contact certificate. -/
theorem EndpointContacts.symm {a b c d : Point} (h : EndpointContacts a b c d) :
    EndpointContacts c d a b := fun p hp hq => (h p hq hp).symm

/-- Reversing one segment preserves the contact certificate. -/
theorem EndpointContacts.reverse_left {a b c d : Point} (h : EndpointContacts a b c d) :
    EndpointContacts b a c d := by
  intro p hp hq
  rw [segment, segment_symm] at hp
  exact ⟨(h p hp hq).1.symm, (h p hp hq).2⟩

/-- Reversing one segment preserves the contact certificate. -/
theorem EndpointContacts.reverse_right {a b c d : Point} (h : EndpointContacts a b c d) :
    EndpointContacts a b d c := h.symm.reverse_left.symm

/-- Disjoint segments have no non-endpoint contacts. -/
theorem endpointContacts_of_disjoint {a b c d : Point}
    (h : Disjoint (segment a b) (segment c d)) : EndpointContacts a b c d :=
  fun _ hp hq => False.elim (Set.disjoint_left.1 h hp hq)

/-- A finite polygonal route with no repeated listed points and only common-endpoint contacts
between distinct segments. All contacts are tested in the real plane. -/
def IsSimple (r : Route) : Prop :=
  r.Nodup ∧ ∀ e ∈ r.consecutivePairs, ∀ f ∈ r.consecutivePairs,
    e ≠ f → EndpointContacts e.1 e.2 f.1 f.2

/-- Removing the initial listed point preserves continuous simplicity. -/
theorem IsSimple.of_cons {a : Point} {r : Route} (h : IsSimple (a :: r)) : IsSimple r := by
  cases r with
  | nil => simp [IsSimple, List.consecutivePairs]
  | cons b r =>
    refine ⟨h.1.tail, ?_⟩
    intro e he f hf hne
    exact h.2 e (List.mem_cons_of_mem (a, b) he) f (List.mem_cons_of_mem (a, b) hf) hne

end Cslib.Orthogonal

/-! ### Orientation independence of orthogonal incidence routes -/

namespace Cslib.Orthogonal


/-- Reversal reverses segment order and swaps each segment's endpoints. -/
theorem consecutivePairs_reverse (r : Route) :
    r.reverse.consecutivePairs = r.consecutivePairs.reverse.map Prod.swap := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      have hlast : (b :: r).reverse.getLast? = some b := by simp [List.getLast?_reverse]
      rw [List.reverse_cons, List.consecutivePairs_append_singleton (by simp) hlast, ih]
      simp

/-- Reversal preserves the number of listed segments. -/
theorem consecutivePairs_length_reverse (r : Route) :
    r.reverse.consecutivePairs.length = r.consecutivePairs.length := by
  rw [consecutivePairs_reverse, List.length_map, List.length_reverse]

/-- Reversal preserves the entire continuous support. -/
theorem support_reverse (r : Route) : support r.reverse = support r := by
  ext p
  simp only [support, Set.mem_ofPred_eq, consecutivePairs_reverse, List.mem_reverse,
    List.mem_map, exists_exists_and_eq_and, Prod.swap]
  exact or_congr_right (exists_congr fun e => and_congr_right fun _ => by
    change p ∈ _root_.segment ℝ _ _ ↔ p ∈ _root_.segment ℝ _ _
    rw [_root_.segment_symm])

private theorem axisAligned_swap_iff (a b : Point) : AxisAligned b a ↔ AxisAligned a b := by
  simp [AxisAligned, eq_comm]

/-- Reversal preserves proper orthogonality. -/
theorem isOrthogonal_reverse_iff (r : Route) : IsOrthogonal r.reverse ↔ IsOrthogonal r := by
  simp only [IsOrthogonal, consecutivePairs_reverse, List.mem_map, List.mem_reverse,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Prod.swap, axisAligned_swap_iff]

private theorem isSimple_reverse {r : Route} (h : IsSimple r) : IsSimple r.reverse := by
  refine ⟨by simpa only [List.nodup_reverse] using h.1, fun e he f hf hne => ?_⟩
  simp only [consecutivePairs_reverse, List.mem_map, List.mem_reverse] at he hf
  obtain ⟨e, he, rfl⟩ := he
  obtain ⟨f, hf, rfl⟩ := hf
  exact (h.2 e he f hf fun heq => hne (congrArg Prod.swap heq)).reverse_left.reverse_right

/-- Reversal preserves continuous simplicity. -/
theorem isSimple_reverse_iff (r : Route) : IsSimple r.reverse ↔ IsSimple r :=
  ⟨fun h => by simpa only [List.reverse_reverse] using isSimple_reverse h, isSimple_reverse⟩

private theorem length_swap (a b : Point) : length b a = length a b := by
  unfold length
  rw [← Int.natAbs_neg (a.1 - b.1), ← Int.natAbs_neg (a.2 - b.2), neg_sub, neg_sub]

/-- Reversal preserves total Manhattan wire length. -/
theorem wireLength_reverse (r : Route) : wireLength r.reverse = wireLength r := by
  simp only [wireLength, consecutivePairs_reverse, List.map_map, Function.comp_def,
    Prod.swap, length_swap, List.map_reverse, List.sum_reverse]

end Cslib.Orthogonal

/-! ### Horizontal reflection of orthogonal routes -/

namespace Cslib.Orthogonal


/-- Horizontal reflection of integer points. -/
def mirrorPoint (p : Point) : Point := (-p.1, p.2)

/-- The corresponding horizontal reflection in the real plane. -/
def mirrorReal (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

/-- Reflect every listed point. -/
def mirrorRoute (r : Route) : Route := r.map mirrorPoint

private def mirrorLinear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := mirrorReal
  map_add' p q := by ext <;> simp [mirrorReal, add_comm]
  map_smul' s p := by ext <;> simp [mirrorReal]

/-- Integer and real reflections commute with inclusion of the lattice. -/
theorem realPoint_mirrorPoint (p : Point) :
    realPoint (mirrorPoint p) = mirrorReal (realPoint p) := by
  ext <;> simp [mirrorPoint, mirrorReal, realPoint]

private theorem mirrorPoint_involutive : Function.Involutive mirrorPoint := fun _ => by
  ext <;> simp [mirrorPoint]

private theorem mirrorReal_involutive : Function.Involutive mirrorReal := fun _ => by
  ext <;> simp [mirrorReal]

/-- Reflection maps complete real segments. -/
theorem segment_mirrorPoint (a b : Point) :
    segment (mirrorPoint a) (mirrorPoint b) = mirrorReal '' segment a b := by
  simpa only [Orthogonal.segment, mirrorLinear, LinearMap.coe_toAffineMap, LinearMap.coe_mk,
    AddHom.coe_mk, realPoint_mirrorPoint] using
    (image_segment ℝ mirrorLinear.toAffineMap (realPoint a) (realPoint b)).symm

/-- Reflected segment membership is reflected membership. -/
theorem mem_segment_mirrorPoint_iff (a b : Point) (p : ℝ × ℝ) :
    mirrorReal p ∈ segment (mirrorPoint a) (mirrorPoint b) ↔ p ∈ segment a b := by
  rw [segment_mirrorPoint]
  exact mirrorReal_involutive.injective.mem_set_image

/-- Reflection maps every listed segment without changing its index. -/
theorem consecutivePairs_mirrorRoute (r : Route) :
    (mirrorRoute r).consecutivePairs =
      r.consecutivePairs.map (fun e => (mirrorPoint e.1, mirrorPoint e.2)) :=
  List.consecutivePairs_map mirrorPoint r

/-- Reflection maps the entire continuous route support. -/
theorem support_mirrorRoute (r : Route) : support (mirrorRoute r) = mirrorReal '' support r := by
  ext p
  simp only [support, Set.mem_ofPred_eq, consecutivePairs_mirrorRoute]
  simp only [mirrorRoute, List.mem_map, Set.mem_image]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, hp⟩)
    · exact ⟨realPoint a, Or.inl ⟨a, ha, rfl⟩, (realPoint_mirrorPoint a).symm⟩
    · obtain ⟨q, hq, rfl⟩ := (segment_mirrorPoint e.1 e.2) ▸ hp
      exact ⟨q, Or.inr ⟨e, he, hq⟩, rfl⟩
  · rintro ⟨q, ⟨a, ha, rfl⟩ | ⟨e, he, hq⟩, rfl⟩
    · exact Or.inl ⟨mirrorPoint a, ⟨a, ha, rfl⟩, (realPoint_mirrorPoint a).symm⟩
    · exact Or.inr ⟨(mirrorPoint e.1, mirrorPoint e.2), ⟨e, he, rfl⟩,
        (segment_mirrorPoint e.1 e.2) ▸ Set.mem_image_of_mem _ hq⟩

private theorem axisAligned_mirrorPoint_iff (a b : Point) :
    AxisAligned (mirrorPoint a) (mirrorPoint b) ↔ AxisAligned a b := by
  simp [AxisAligned, mirrorPoint, Prod.ext_iff]

/-- Reflection preserves proper orthogonality. -/
theorem isOrthogonal_mirrorRoute_iff (r : Route) :
    IsOrthogonal (mirrorRoute r) ↔ IsOrthogonal r := by
  simp only [IsOrthogonal, consecutivePairs_mirrorRoute, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, axisAligned_mirrorPoint_iff]

private theorem endpointContacts_mirrorPoint_iff (a b c d : Point) :
    EndpointContacts (mirrorPoint a) (mirrorPoint b) (mirrorPoint c) (mirrorPoint d) ↔
      EndpointContacts a b c d := by
  have aux {a b c d : Point} (h : EndpointContacts a b c d) :
      EndpointContacts (mirrorPoint a) (mirrorPoint b) (mirrorPoint c) (mirrorPoint d) := by
    intro p hp hq
    obtain ⟨q, hqa, rfl⟩ := segment_mirrorPoint a b ▸ hp
    have hh := h q hqa ((mem_segment_mirrorPoint_iff c d q).1 hq)
    simp only [realPoint_mirrorPoint]
    exact ⟨hh.1.imp (congrArg _) (congrArg _), hh.2.imp (congrArg _) (congrArg _)⟩
  refine ⟨fun h => ?_, aux⟩
  simpa only [mirrorPoint_involutive _] using aux h

/-- Reflection preserves continuous simplicity. -/
theorem isSimple_mirrorRoute_iff (r : Route) : IsSimple (mirrorRoute r) ↔ IsSimple r := by
  simp only [IsSimple, consecutivePairs_mirrorRoute]
  simp only [mirrorRoute, List.nodup_map_iff mirrorPoint_involutive.injective, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, endpointContacts_mirrorPoint_iff]
  simp only [ne_eq, Prod.mk.injEq, mirrorPoint_involutive.injective.eq_iff, ← Prod.ext_iff]

private theorem length_mirrorPoint (a b : Point) :
    length (mirrorPoint a) (mirrorPoint b) = length a b := by
  have hx : -b.1 - -a.1 = -(b.1 - a.1) := by ring
  simp only [length, mirrorPoint, hx, Int.natAbs_neg]

/-- Reflection preserves total Manhattan wire length. -/
theorem wireLength_mirrorRoute (r : Route) : wireLength (mirrorRoute r) = wireLength r := by
  simp only [wireLength, consecutivePairs_mirrorRoute, List.map_map, Function.comp_def,
    length_mirrorPoint]

end Cslib.Orthogonal
