/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.PlanarGenusBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma

/-!
# Combinatorial Crossing-Paths Obstruction for Planar Rotation Systems

Proves the pure rotation-system crossing obstruction underlying Heawood's Planar Five-Color
Theorem: around a degree-`5` vertex `v` in a planar (`eulerGenus = 0`) rotation system `R`,
two vertex-disjoint simple paths connecting opposite pairs `(d0, d2)` and `(d1, d3)` in the
cyclic rotation order at `v` cannot simultaneously exist (`crossing_kempe_false`).

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.crossing_kempe_false`: contradiction from two
  crossing vertex-disjoint simple paths around a degree-`5` vertex in a planar rotation system.

## Implementation notes

The proof extracts the spanning subgraph `crossingSubgraph` via `exists_rot_of_le`, restricts it
to the closed vertex set `{v} ∪ ps ∪ qs` via `restrictClosedRot`, and shows that the induced
rotation system has `eulerGenus = 1` (a single face around the four alternating spokes),
contradicting genus monotonicity from `eulerGenus R = 0`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators

universe u

section HeawoodCrossing

variable {W : Type u}

private abbrev pathAdj (xs : List W) (x y : W) : Prop :=
  ∃ i : Fin (xs.length - 1),
    (x = xs[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ∧
      y = xs[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) ∨
    (x = xs[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
      y = xs[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))

private abbrev spokeAdj (v a0 a1 a2 a3 x y : W) : Prop :=
  (x = v ∧ (y = a0 ∨ y = a1 ∨ y = a2 ∨ y = a3)) ∨
  (y = v ∧ (x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3))

/-- Spanning subgraph formed by four spokes from `v` to `a0, a1, a2, a3` together with the edges
of two simple paths `ps` and `qs`. -/
private def crossingSubgraph (v a0 a1 a2 a3 : W) (ps qs : List W)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] ≠ ps[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < qs.length), qs[j] ≠ qs[j + 1])
    (ha0 : a0 ≠ v) (ha1 : a1 ≠ v) (ha2 : a2 ≠ v) (ha3 : a3 ≠ v) : SimpleGraph W where
  Adj x y := spokeAdj v a0 a1 a2 a3 x y ∨ pathAdj ps x y ∨ pathAdj qs x y
  symm := ⟨fun _ _ h => h.elim
    (fun hs => Or.inl (hs.elim Or.inr Or.inl))
    (fun hpq => Or.inr (hpq.elim
      (fun ⟨i, hi⟩ => Or.inl ⟨i, hi.elim (fun p => Or.inr ⟨p.right, p.left⟩)
        (fun p => Or.inl ⟨p.right, p.left⟩)⟩)
      (fun ⟨i, hi⟩ => Or.inr ⟨i, hi.elim (fun p => Or.inr ⟨p.right, p.left⟩)
        (fun p => Or.inl ⟨p.right, p.left⟩)⟩)))⟩
  loopless := ⟨fun x h => by
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
    · rcases h with h | h | h | h
      · exact ha0 h.symm
      · exact ha1 h.symm
      · exact ha2 h.symm
      · exact ha3 h.symm
    · rcases h with h | h | h | h
      · exact ha0 h.symm
      · exact ha1 h.symm
      · exact ha2 h.symm
      · exact ha3 h.symm
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h1.symm.trans h2)
      · exact hp_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h2.symm.trans h1)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hq_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h1.symm.trans h2)
      · exact hq_ne i.val (Nat.add_lt_of_lt_sub i.isLt) (h2.symm.trans h1)⟩

private instance instDecidableRelCrossingSubgraph [DecidableEq W]
    (v a0 a1 a2 a3 : W) (ps qs : List W)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] ≠ ps[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < qs.length), qs[j] ≠ qs[j + 1])
    (ha0 : a0 ≠ v) (ha1 : a1 ≠ v) (ha2 : a2 ≠ v) (ha3 : a3 ≠ v) :
    DecidableRel (crossingSubgraph v a0 a1 a2 a3 ps qs hp_ne hq_ne ha0 ha1 ha2 ha3).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private lemma crossing_deg_path_helper
    (v a0 a1 a2 a3 : W) (xs ys : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup)
    (hvnx : v ∉ xs) (hdxy : ∀ x ∈ xs, x ∉ ys)
    (hdisj_end : ∀ (i : ℕ) (hi : i < xs.length),
      (xs[i] = a0 ∨ xs[i] = a1 ∨ xs[i] = a2 ∨ xs[i] = a3) → i = 0 ∨ i = xs.length - 1)
    (i : ℕ) (hi : i < xs.length) (w : W)
    (h : spokeAdj v a0 a1 a2 a3 xs[i] w ∨ pathAdj xs xs[i] w ∨ pathAdj ys xs[i] w) :
    (w = if i = 0 then v else xs[i - 1]) ∨
    (w = if hl : i + 1 < xs.length then xs[i + 1] else v) := by
  rcases h with (⟨hxv, -⟩ | ⟨hwv, hmem4⟩) | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact absurd (hxv ▸ List.getElem_mem hi) hvnx
  · rcases hdisj_end i hi hmem4 with rfl | hlast
    · left
      rw [hwv]
      simp
    · right
      have hnl : ¬ i + 1 < xs.length := by omega
      rw [hwv]
      simp [hnl]
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hki : k.val = i := (List.Nodup.getElem_inj_iff hx_nd).mp h1.symm
      right
      have hl : i + 1 < xs.length := by omega
      simp only [dite_eq_left hl]
      exact h2.trans (getElem_congr_idx (w := (by omega)) (by omega))
    · have hki : k.val + 1 = i := (List.Nodup.getElem_inj_iff hx_nd).mp h1.symm
      left
      have hn0 : i ≠ 0 := by omega
      simp only [ite_eq_right hn0]
      exact h2.trans (getElem_congr_idx (w := (by omega)) (by omega))
  · rcases hk with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      exact absurd (List.getElem_mem _) (hdxy _ (h1 ▸ List.getElem_mem hi))

section FiniteCrossing

variable [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

private lemma vertDeg_eq_two_of_path
    (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hv_not : v ∉ xs)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v))
    {x : W} (hx : x ∈ xs) : H.degree x = 2 := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [degree_eq_card_filter_adj]
  let a : W := if i = 0 then v else xs[i - 1]
  let b : W := if hl : i + 1 < xs.length then xs[i + 1] else v
  have ha_adj : H.Adj xs[i] a := by
    by_cases h0 : i = 0
    · subst h0
      simp only [a, ↓reduceIte]
      exact hvx0.symm
    · simp only [a, ite_eq_right h0]
      have hm : i - 1 + 1 < xs.length := by omega
      have h1 := (hch (i - 1) hm).symm
      rwa [getElem_congr_idx (c := xs) (by omega : i - 1 + 1 = i)] at h1
  have hb_adj : H.Adj xs[i] b := by
    by_cases hl : i + 1 < xs.length
    · simp only [b, dite_eq_left hl]
      exact hch i hl
    · simp only [b, dite_eq_right hl]
      have h1 := hvxl.symm
      rwa [getElem_congr_idx (c := xs) (by omega : xs.length - 1 = i)] at h1
  have hab : a ≠ b := by
    by_cases h0 : i = 0
    · have hl : i + 1 < xs.length := by omega
      simp only [a, b, ite_eq_left h0, dite_eq_left hl]
      exact fun h => hv_not (h ▸ List.getElem_mem hl)
    · by_cases hl : i + 1 < xs.length
      · simp only [a, b, ite_eq_right h0, dite_eq_left hl]
        intro h
        have := (List.Nodup.getElem_inj_iff hx_nd).mp h
        omega
      · simp only [a, b, ite_eq_right h0, dite_eq_right hl]
        exact fun h => hv_not (h ▸ List.getElem_mem (by omega))
  have hset : (Finset.univ.filter fun w : W => H.Adj xs[i] w) = {a, b} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨hdeg_x i hi w, fun h => h.elim (fun he => he ▸ ha_adj) (fun he => he ▸ hb_adj)⟩
  rw [hset, Finset.card_pair hab]

variable [DecidableEq W]

private lemma rot_eq_other_of_deg_two (R : GraphRotationSystem H)
    {x a b : W} (ha : H.Adj x a) (hb : H.Adj x b) (hab : a ≠ b)
    (honly : ∀ w : W, H.Adj x w → w = a ∨ w = b) :
    R.rot ⟨(x, a), ha⟩ = ⟨(x, b), hb⟩ := by
  let da : H.Dart := ⟨(x, a), ha⟩
  let db : H.Dart := ⟨(x, b), hb⟩
  have hfst : (R.rot da).fst = x := R.rot_fst da
  have hadj : H.Adj x (R.rot da).snd := hfst ▸ (R.rot da).adj
  rcases honly (R.rot da).snd hadj with h_eq_a | h_eq_b
  · exfalso
    have hfix : R.rot da = da := SimpleGraph.Dart.ext _ _ (Prod.ext hfst h_eq_a)
    have horb := R.rot_single_orbit da db rfl
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot da db).mp horb
    rw [Function.iterate_fixed hfix k] at hk
    exact hab (congrArg (fun d : H.Dart => d.snd) hk)
  · exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst h_eq_b)

private lemma faceNext_leg_mem_orbit (R : GraphRotationSystem H)
    (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hv_not : v ∉ xs)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v)) :
    (⟨(xs[xs.length - 1], v), hvxl.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) ⟨(v, xs[0]), hvx0⟩ ∧
    ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i], xs[i + 1]), hch i hi⟩ : H.Dart) ∈
        permOrbitFinset (faceNext R) ⟨(v, xs[0]), hvx0⟩ := by
  let dstart : H.Dart := ⟨(v, xs[0]), hvx0⟩
  have hstep_idx : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i], xs[i + 1]), hch i hi⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) dstart := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hne : v ≠ xs[1] := fun h => hv_not (h ▸ List.getElem_mem hi)
      have hrot_x0 : R.rot ⟨(xs[0], v), hvx0.symm⟩ = ⟨(xs[0], xs[1]), hch 0 hi⟩ :=
        rot_eq_other_of_deg_two R hvx0.symm (hch 0 hi) hne fun w hw => by
          have hd := hdeg_x 0 (by omega) w hw
          simp only [↓reduceIte, dite_eq_left hi] at hd
          exact hd
      exact (mem_permOrbitFinset_iff (faceNext R) dstart _).mpr ⟨1, hrot_x0⟩
    | succ m ihm =>
      intro hi
      have hm1 : m + 1 < xs.length := by omega
      have hprev := ihm hm1
      have hne : xs[m] ≠ xs[m + 2] := fun h => by
        have := (List.Nodup.getElem_inj_iff hx_nd).mp h
        omega
      have hrot_xm : R.rot ⟨(xs[m + 1], xs[m]), (hch m hm1).symm⟩ =
          ⟨(xs[m + 1], xs[m + 2]), hch (m + 1) hi⟩ :=
        rot_eq_other_of_deg_two R (hch m hm1).symm (hch (m + 1) hi) hne fun w hw => by
          have hd := hdeg_x (m + 1) hm1 w hw
          simp only [ite_eq_right (Nat.succ_ne_zero m), dite_eq_left hi, Nat.add_sub_cancel] at hd
          exact hd
      exact permOrbitFinset_trans hprev ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot_xm⟩)
  have hlast_idx : xs.length - 2 + 1 < xs.length := by omega
  have hprev_last := hstep_idx (xs.length - 2) hlast_idx
  have heq_last : xs.length - 2 + 1 = xs.length - 1 := by omega
  have hne_end : xs[xs.length - 2] ≠ v := fun h => hv_not (h ▸ List.getElem_mem (by omega))
  have hadj_last : H.Adj xs[xs.length - 1] xs[xs.length - 2] := by
    have h1 := (hch (xs.length - 2) hlast_idx).symm
    rwa [getElem_congr_idx (c := xs) heq_last] at h1
  have hrot_end : R.rot ⟨(xs[xs.length - 1], xs[xs.length - 2]), hadj_last⟩ =
      ⟨(xs[xs.length - 1], v), hvxl.symm⟩ :=
    rot_eq_other_of_deg_two R hadj_last hvxl.symm hne_end fun w hw => by
      have hd := hdeg_x (xs.length - 1) (by omega) w hw
      have hn0 : xs.length - 1 ≠ 0 := by omega
      have hnl : ¬ xs.length - 1 + 1 < xs.length := by omega
      have hsub : xs.length - 1 - 1 = xs.length - 2 := by omega
      simp only [ite_eq_right hn0, dite_eq_right hnl] at hd
      rwa [getElem_congr_idx (w := (by omega)) hsub] at hd
  have hprev_cast : (⟨(xs[xs.length - 2], xs[xs.length - 1]), hadj_last.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) dstart := by
    have hdeq : (⟨(xs[xs.length - 2], xs[xs.length - 1]), hadj_last.symm⟩ : H.Dart) =
        ⟨(xs[xs.length - 2], xs[xs.length - 2 + 1]), hch (xs.length - 2) hlast_idx⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext rfl (getElem_congr_idx (w := (by omega)) heq_last.symm))
    rwa [hdeq]
  exact ⟨permOrbitFinset_trans hprev_cast ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot_end⟩),
    hstep_idx⟩

private lemma faceNext_rev_leg_mem_orbit (R : GraphRotationSystem H)
    (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hv_not : v ∉ xs)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v)) :
    (⟨(xs[0], v), hvx0.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) ⟨(v, xs[xs.length - 1]), hvxl⟩ ∧
    ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i + 1], xs[i]), (hch i hi).symm⟩ : H.Dart) ∈
        permOrbitFinset (faceNext R) ⟨(v, xs[xs.length - 1]), hvxl⟩ := by
  have hr_len : xs.reverse.length = xs.length := List.length_reverse
  have hr0 : xs.reverse[0]'(by omega) = xs[xs.length - 1] := by
    rw [List.getElem_reverse]
    exact getElem_congr_idx (w := (by omega)) (by omega)
  have hrl : xs.reverse[xs.reverse.length - 1]'(by omega) = xs[0] := by
    rw [List.getElem_reverse]
    exact getElem_congr_idx (w := (by omega)) (by omega)
  have hr_ch : ∀ (i : ℕ) (hi : i + 1 < xs.reverse.length),
      H.Adj xs.reverse[i] xs.reverse[i + 1] := by
    intro i hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : xs.length - 1 - i = (xs.length - 1 - (i + 1)) + 1 := by omega
    have hlt : xs.length - 1 - (i + 1) + 1 < xs.length := by omega
    have h1 := (hch (xs.length - 1 - (i + 1)) hlt).symm
    rwa [getElem_congr_idx (c := xs) hidx.symm] at h1
  have hr_deg : ∀ (i : ℕ) (hi : i < xs.reverse.length) (w : W), H.Adj xs.reverse[i] w →
      (w = if i = 0 then v else xs.reverse[i - 1]) ∨
      (w = if hl : i + 1 < xs.reverse.length then xs.reverse[i + 1] else v) := by
    intro i hi w hw
    rw [List.getElem_reverse] at hw
    have hd := hdeg_x (xs.length - 1 - i) (by omega) w hw
    rcases hd with h1 | h2
    · right
      by_cases hl : i + 1 < xs.reverse.length
      · have hn0 : xs.length - 1 - i ≠ 0 := by omega
        simp only [ite_eq_right hn0] at h1
        simp only [dite_eq_left hl, List.getElem_reverse]
        exact h1.trans (getElem_congr_idx (w := (by omega)) (by omega))
      · have h0 : xs.length - 1 - i = 0 := by omega
        simp only [ite_eq_left h0] at h1
        simp only [dite_eq_right hl]
        exact h1
    · left
      by_cases h0 : i = 0
      · have hnl : ¬ xs.length - 1 - i + 1 < xs.length := by omega
        simp only [dite_eq_right hnl] at h2
        simp only [ite_eq_left h0]
        exact h2
      · have hl : xs.length - 1 - i + 1 < xs.length := by omega
        simp only [dite_eq_left hl] at h2
        simp only [ite_eq_right h0, List.getElem_reverse]
        exact h2.trans (getElem_congr_idx (w := (by omega)) (by omega))
  have hv_r0 : H.Adj v (xs.reverse[0]'(by omega)) := hr0.symm ▸ hvxl
  have hv_rl : H.Adj v (xs.reverse[xs.reverse.length - 1]'(by omega)) := hrl.symm ▸ hvx0
  have ⟨hend, hforw⟩ := faceNext_leg_mem_orbit R v xs.reverse (by omega)
    (List.nodup_reverse.mpr hx_nd) (by simpa using hv_not) hr_ch hv_r0 hv_rl hr_deg
  have hd_start_eq : (⟨(v, xs.reverse[0]'(by omega)), hv_r0⟩ : H.Dart) =
      ⟨(v, xs[xs.length - 1]), hvxl⟩ := SimpleGraph.Dart.ext _ _ (Prod.ext rfl hr0)
  have hd_end_eq : (⟨(xs.reverse[xs.reverse.length - 1]'(by omega), v), hv_rl.symm⟩ : H.Dart) =
      ⟨(xs[0], v), hvx0.symm⟩ := SimpleGraph.Dart.ext _ _ (Prod.ext hrl rfl)
  rw [hd_start_eq, hd_end_eq] at hend
  simp_rw [hd_start_eq] at hforw
  refine ⟨hend, fun i hi => ?_⟩
  have hj : xs.length - 2 - i + 1 < xs.reverse.length := by omega
  have hmem := hforw (xs.length - 2 - i) hj
  have heq1 : xs.reverse[xs.length - 2 - i]'(by omega) = xs[i + 1] := by
    rw [List.getElem_reverse]
    exact getElem_congr_idx (w := (by omega)) (by omega)
  have heq2 : xs.reverse[xs.length - 2 - i + 1]'hj = xs[i] := by
    rw [List.getElem_reverse]
    exact getElem_congr_idx (w := (by omega)) (by omega)
  have hdeq : (⟨(xs.reverse[xs.length - 2 - i]'(by omega), xs.reverse[xs.length - 2 - i + 1]'hj),
      hr_ch (xs.length - 2 - i) hj⟩ : H.Dart) = ⟨(xs[i + 1], xs[i]), (hch i hi).symm⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext heq1 heq2)
  rwa [hdeq] at hmem

private lemma path_darts_mem_orbit (R : GraphRotationSystem H)
    (v : W) (d0 : H.Dart) (xs : List W) (hx2 : 2 ≤ xs.length)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hvx0 : H.Adj v xs[0]) (hvxl : H.Adj v xs[xs.length - 1])
    (hdeg_x : ∀ (i : ℕ) (hi : i < xs.length) (w : W), H.Adj xs[i] w →
      (w = if i = 0 then v else xs[i - 1]) ∨
      (w = if hl : i + 1 < xs.length then xs[i + 1] else v))
    (hx0v : (⟨(xs[0], v), hvx0.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (hxlv : (⟨(xs[xs.length - 1], v), hvxl.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (hfwd : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i], xs[i + 1]), hch i hi⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (hbwd : ∀ (i : ℕ) (hi : i + 1 < xs.length),
      (⟨(xs[i + 1], xs[i]), (hch i hi).symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0)
    (d : H.Dart) (hfx : d.fst ∈ xs) : d ∈ permOrbitFinset (faceNext R) d0 := by
  obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hfx
  have hadj : H.Adj xs[i] d.snd := hfi ▸ d.adj
  rcases hdeg_x i hi d.snd hadj with hleft | hright
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at hleft
      exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfi.symm hleft) :
        d = ⟨(xs[0], v), hvx0.symm⟩) ▸ hx0v
    · simp only [ite_eq_right hi0] at hleft
      have hm : i - 1 + 1 < xs.length := by omega
      have hdeq : d = ⟨(xs[i - 1 + 1], xs[i - 1]), (hch (i - 1) hm).symm⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext
          (hfi.symm.trans (getElem_congr_idx (c := xs) (by omega : i = i - 1 + 1))) hleft)
      exact hdeq ▸ hbwd (i - 1) hm
  · by_cases hil : i + 1 < xs.length
    · simp only [dite_eq_left hil] at hright
      exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfi.symm hright) :
        d = ⟨(xs[i], xs[i + 1]), hch i hil⟩) ▸ hfwd i hil
    · simp only [dite_eq_right hil] at hright
      have hdeq : d = ⟨(xs[xs.length - 1], v), hvxl.symm⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext
          (hfi.symm.trans (getElem_congr_idx (c := xs) (by omega : i = xs.length - 1))) hright)
      exact hdeq ▸ hxlv

/-- Pure combinatorial crossing-paths genus-`1` lemma: a hub `v` of degree `4` with cyclic rotation
`ps[0] → qs[0] → ps[p-1] → qs[q-1] → ps[0]` joined to two vertex-disjoint simple paths `ps` and
`qs` (each of length `≥ 2`, all internal/endpoint vertices of degree `2`) has a single face and
`eulerGenus R = 1`. -/
private lemma crossing_paths_eulerGenus_eq_one (R : GraphRotationSystem H)
    (v : W) (ps qs : List W)
    (hp2 : 2 ≤ ps.length) (hq2 : 2 ≤ qs.length)
    (hp_nd : ps.Nodup) (hq_nd : qs.Nodup)
    (hv_not_p : v ∉ ps) (hv_not_q : v ∉ qs)
    (hdisj : ∀ x ∈ ps, x ∉ qs)
    (hcover : ∀ w : W, w = v ∨ w ∈ ps ∨ w ∈ qs)
    (hchain_p : ∀ (i : ℕ) (hi : i + 1 < ps.length), H.Adj ps[i] ps[i + 1])
    (hchain_q : ∀ (j : ℕ) (hj : j + 1 < qs.length), H.Adj qs[j] qs[j + 1])
    (hv_p0 : H.Adj v ps[0]) (hv_plast : H.Adj v ps[ps.length - 1])
    (hv_q0 : H.Adj v qs[0]) (hv_qlast : H.Adj v qs[qs.length - 1])
    (hdeg_v : ∀ w : W, H.Adj v w →
      w = ps[0] ∨ w = ps[ps.length - 1] ∨ w = qs[0] ∨ w = qs[qs.length - 1])
    (hdeg_p : ∀ (i : ℕ) (hi : i < ps.length) (w : W), H.Adj ps[i] w →
      (w = if i = 0 then v else ps[i - 1]) ∨
      (w = if hl : i + 1 < ps.length then ps[i + 1] else v))
    (hdeg_q : ∀ (j : ℕ) (hj : j < qs.length) (w : W), H.Adj qs[j] w →
      (w = if j = 0 then v else qs[j - 1]) ∨
      (w = if hl : j + 1 < qs.length then qs[j + 1] else v))
    (hrot0 : R.rot ⟨(v, ps[0]), hv_p0⟩ = ⟨(v, qs[0]), hv_q0⟩)
    (hrot1 : R.rot ⟨(v, qs[0]), hv_q0⟩ = ⟨(v, ps[ps.length - 1]), hv_plast⟩)
    (hrot2 : R.rot ⟨(v, ps[ps.length - 1]), hv_plast⟩ = ⟨(v, qs[qs.length - 1]), hv_qlast⟩)
    (hrot3 : R.rot ⟨(v, qs[qs.length - 1]), hv_qlast⟩ = ⟨(v, ps[0]), hv_p0⟩) :
    eulerGenus R = 1 := by
  let d0 : H.Dart := ⟨(v, ps[0]), hv_p0⟩
  let d1 : H.Dart := ⟨(v, qs[0]), hv_q0⟩
  let d2 : H.Dart := ⟨(v, ps[ps.length - 1]), hv_plast⟩
  let d3 : H.Dart := ⟨(v, qs[qs.length - 1]), hv_qlast⟩
  -- Trace all four legs around the single face orbit starting at `d0`.
  have ⟨hleg1_end, hleg1_fwd⟩ :=
    faceNext_leg_mem_orbit R v ps hp2 hp_nd hv_not_p hchain_p hv_p0 hv_plast hdeg_p
  have hd3_in : d3 ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hleg1_end ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot2⟩)
  have ⟨hleg2_end, hleg2_bwd⟩ :=
    faceNext_rev_leg_mem_orbit R v qs hq2 hq_nd hv_not_q hchain_q hv_q0 hv_qlast hdeg_q
  have hq0v_in : (⟨(qs[0], v), hv_q0.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hd3_in hleg2_end
  have hd2_in : d2 ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hq0v_in ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot1⟩)
  have ⟨hleg3_end, hleg3_bwd⟩ :=
    faceNext_rev_leg_mem_orbit R v ps hp2 hp_nd hv_not_p hchain_p hv_p0 hv_plast hdeg_p
  have hp0v_in : (⟨(ps[0], v), hv_p0.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hd2_in hleg3_end
  have hd1_in : d1 ∈ permOrbitFinset (faceNext R) d0 :=
    permOrbitFinset_trans hp0v_in ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot0⟩)
  have ⟨hleg4_end, hleg4_fwd⟩ :=
    faceNext_leg_mem_orbit R v qs hq2 hq_nd hv_not_q hchain_q hv_q0 hv_qlast hdeg_q
  have hqlv_in : (⟨(qs[qs.length - 1], v), hv_qlast.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) d0 := permOrbitFinset_trans hd1_in hleg4_end
  have hall_in : ∀ d : H.Dart, d ∈ permOrbitFinset (faceNext R) d0 := by
    intro d
    rcases hcover d.fst with hfv | hfp | hfq
    · have hadj : H.Adj v d.snd := hfv ▸ d.adj
      rcases hdeg_v d.snd hadj with hs | hs | hs | hs
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d0) ▸ mem_permOrbitFinset_self _ _
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d2) ▸ hd2_in
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d1) ▸ hd1_in
      · exact (SimpleGraph.Dart.ext _ _ (Prod.ext hfv hs) : d = d3) ▸ hd3_in
    · exact path_darts_mem_orbit R v d0 ps hp2 hchain_p hv_p0 hv_plast hdeg_p hp0v_in hleg1_end
        hleg1_fwd (fun i hi => permOrbitFinset_trans hd2_in (hleg3_bwd i hi)) d hfp
    · exact path_darts_mem_orbit R v d0 qs hq2 hchain_q hv_q0 hv_qlast hdeg_q hq0v_in hqlv_in
        (fun j hj => permOrbitFinset_trans hd1_in (hleg4_fwd j hj))
        (fun j hj => permOrbitFinset_trans hd3_in (hleg2_bwd j hj)) d hfq
  have horb1 : permOrbitCount (faceNext R) = 1 := by
    unfold permOrbitCount
    have himg : (Finset.univ : Finset H.Dart).image (permOrbitFinset (faceNext R)) =
        {permOrbitFinset (faceNext R) d0} := by
      ext O
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨d, hd⟩ => hd.symm.trans (permOrbitFinset_eq_of_mem (hall_in d)),
        fun h => ⟨d0, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  -- Count vertices, edges (`E = V + 1`), and verify connectedness (`c = 1`, `F = 1`).
  have hunion : (Finset.univ : Finset W) = insert v (ps.toFinset ∪ qs.toFinset) := by
    ext w
    rw [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    exact ⟨fun _ => hcover w, fun _ => Finset.mem_univ w⟩
  have hv_not_u : v ∉ ps.toFinset ∪ qs.toFinset := by simp [hv_not_p, hv_not_q]
  have hdisj_f : Disjoint ps.toFinset qs.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  have hV_eq : Fintype.card W = 1 + ps.length + qs.length := by
    rw [← Finset.card_univ, hunion, Finset.card_insert_of_notMem hv_not_u,
      Finset.card_union_of_disjoint hdisj_f, List.toFinset_card_of_nodup hp_nd,
      List.toFinset_card_of_nodup hq_nd, Nat.add_comm _ 1, ← Nat.add_assoc]
  have hdeg_v_eq : H.degree v = 4 := by
    rw [degree_eq_card_filter_adj]
    have hset : (Finset.univ.filter fun w : W => H.Adj v w) =
        {ps[0], ps[ps.length - 1], qs[0], qs[qs.length - 1]} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hdeg_v w, fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact hv_p0
        · exact hv_plast
        · exact hv_q0
        · exact hv_qlast⟩
    have hp0_ne_pl : ps[0] ≠ ps[ps.length - 1] := fun h => by
      have := (List.Nodup.getElem_inj_iff hp_nd).mp h
      omega
    have hq0_ne_ql : qs[0] ≠ qs[qs.length - 1] := fun h => by
      have := (List.Nodup.getElem_inj_iff hq_nd).mp h
      omega
    have hp0_ne_q0 : ps[0] ≠ qs[0] := fun h =>
      hdisj ps[0] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    have hp0_ne_ql : ps[0] ≠ qs[qs.length - 1] := fun h =>
      hdisj ps[0] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    have hpl_ne_q0 : ps[ps.length - 1] ≠ qs[0] := fun h =>
      hdisj ps[ps.length - 1] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    have hpl_ne_ql : ps[ps.length - 1] ≠ qs[qs.length - 1] := fun h =>
      hdisj ps[ps.length - 1] (List.getElem_mem _) (h.symm ▸ List.getElem_mem (by omega))
    rw [hset, Finset.card_insert_of_notMem (by simp [hp0_ne_pl, hp0_ne_q0, hp0_ne_ql]),
      Finset.card_insert_of_notMem (by simp [hpl_ne_q0, hpl_ne_ql]), Finset.card_pair hq0_ne_ql]
  have hdeg_p2 : ∀ x ∈ ps, H.degree x = 2 := fun _ hx =>
    vertDeg_eq_two_of_path v ps hp2 hp_nd hv_not_p hchain_p hv_p0 hv_plast hdeg_p hx
  have hdeg_q2 : ∀ x ∈ qs, H.degree x = 2 := fun _ hx =>
    vertDeg_eq_two_of_path v qs hq2 hq_nd hv_not_q hchain_q hv_q0 hv_qlast hdeg_q hx
  have hsum_path : ∀ (xs : List W), xs.Nodup → (∀ x ∈ xs, H.degree x = 2) →
      ∑ x ∈ xs.toFinset, H.degree x = 2 * xs.length := fun xs hnd h2 => by
    calc
      ∑ x ∈ xs.toFinset, H.degree x = ∑ _x ∈ xs.toFinset, 2 :=
        Finset.sum_congr rfl fun x hx => h2 x (List.mem_toFinset.mp hx)
      _ = 2 * xs.length := by
        rw [Finset.sum_const, List.toFinset_card_of_nodup hnd, smul_eq_mul, mul_comm]
  have hsum_deg : ∑ w : W, H.degree w = 4 + 2 * ps.length + 2 * qs.length := by
    rw [hunion, Finset.sum_insert hv_not_u, Finset.sum_union hdisj_f, hdeg_v_eq,
      hsum_path ps hp_nd hdeg_p2, hsum_path qs hq_nd hdeg_q2]
    omega
  have hE_eq : H.edgeFinset.card = Fintype.card W + 1 := by
    have h2E := H.sum_degrees_eq_twice_card_edges
    omega
  have hiso0 : isoCount H = 0 := isoCount_eq_zero_of_pos_degree H fun w => by
    rcases hcover w with rfl | hwp | hwq
    · rw [hdeg_v_eq]
      omega
    · rw [hdeg_p2 w hwp]
      omega
    · rw [hdeg_q2 w hwq]
      omega
  have hconn : H.Connected := by
    have : Nonempty W := ⟨v⟩
    have hreach_path : ∀ (xs : List W) (hx2 : 2 ≤ xs.length)
        (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1]),
        H.Adj v xs[0] → ∀ w ∈ xs, H.Reachable v w := by
      intro xs hx2 hch hv0 w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      clear hw
      induction i with
      | zero => exact hv0.reachable
      | succ m ih => exact (ih (by omega)).trans (hch m hi).reachable
    have hreach_v : ∀ w : W, H.Reachable v w := fun w => by
      rcases hcover w with rfl | hwp | hwq
      · exact SimpleGraph.Reachable.refl _
      · exact hreach_path ps hp2 hchain_p hv_p0 w hwp
      · exact hreach_path qs hq2 hchain_q hv_q0 w hwq
    exact ⟨fun a b => (hreach_v a).symm.trans (hreach_v b)⟩
  have hcomp1 : graphCompCount H = 1 :=
    (rotationSystem_basic_and_bridge_laws H).right.left.mpr hconn
  have hF1 : faceCount R = 1 := by
    unfold faceCount
    omega
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  omega

/-- When an order-preserving subgraph rotation `Rc` retains the first `4` spokes of a `5`-cycle
`R.rot^[0..4] d0` at `v` and drops the `5`th spoke, `Rc.rot` cycles `0 → 1 → 2 → 3 → 0`. -/
private lemma crossingSubgraph_rot_step {Hc : SimpleGraph W} [DecidableRel Hc.Adj]
    (R : GraphRotationSystem H) (Rc : GraphRotationSystem Hc)
    (hle_c : Hc ≤ H) (v : W) (d0 : H.Dart)
    (hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v)
    (hp_per : R.rot^[5] d0 = d0)
    (hHc_a0 : Hc.Adj v (R.rot^[0] d0).snd)
    (hHc_a4 : ¬ Hc.Adj v (R.rot^[4] d0).snd)
    (hord_c : ∀ d : Hc.Dart,
      ∃ m : ℕ, 0 < m ∧
        (R.rot^[m] ⟨d.toProd, hle_c d.adj⟩).toProd = (Rc.rot d).toProd ∧
        ∀ j : ℕ, 0 < j → j < m →
          ¬ Hc.Adj (R.rot^[j] ⟨d.toProd, hle_c d.adj⟩).fst
            (R.rot^[j] ⟨d.toProd, hle_c d.adj⟩).snd)
    (k : Fin 4)
    (hvk : Hc.Adj v (R.rot^[k.val] d0).snd)
    (hvn : Hc.Adj v (R.rot^[(k.val + 1) % 4] d0).snd) :
    Rc.rot ⟨(v, (R.rot^[k.val] d0).snd), hvk⟩ =
      ⟨(v, (R.rot^[(k.val + 1) % 4] d0).snd), hvn⟩ := by
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := hord_c ⟨(v, (R.rot^[k.val] d0).snd), hvk⟩
  have hd_k : (⟨(v, (R.rot^[k.val] d0).snd), hle_c hvk⟩ : H.Dart) = R.rot^[k.val] d0 :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (hfst_i k.val).symm rfl)
  have hm_step : m = if k.val = 3 then 2 else 1 := by
    by_cases hk3 : k.val = 3
    · rw [ite_eq_left hk3]
      have hm_ne1 : m ≠ 1 := by
        intro h1
        subst h1
        have h1eq : (R.rot (R.rot^[3] d0)).toProd =
            (Rc.rot ⟨(v, (R.rot^[k.val] d0).snd), hvk⟩).toProd := by
          rw [← hm_eq, hd_k, hk3]
          rfl
        have h4adj : Hc.Adj (R.rot^[4] d0).fst (R.rot^[4] d0).snd := by
          have hstep4 : R.rot (R.rot^[3] d0) = R.rot^[4] d0 := rfl
          rw [← hstep4]
          have hfst4 : (R.rot (R.rot^[3] d0)).fst =
              (Rc.rot ⟨(v, (R.rot^[k.val] d0).snd), hvk⟩).fst := congrArg Prod.fst h1eq
          have hsnd4 : (R.rot (R.rot^[3] d0)).snd =
              (Rc.rot ⟨(v, (R.rot^[k.val] d0).snd), hvk⟩).snd := congrArg Prod.snd h1eq
          rw [hfst4, hsnd4]
          exact (Rc.rot _).adj
        rw [hfst_i 4] at h4adj
        exact hHc_a4 h4adj
      have hm_le2 : m ≤ 2 := by
        by_contra hgt
        have h2 := hm_min 2 (by decide) (by omega)
        rw [hd_k, ← Function.iterate_add_apply, hk3, hp_per] at h2
        have h0fst : d0.fst = v := hfst_i 0
        rw [h0fst] at h2
        exact h2 hHc_a0
      omega
    · rw [ite_eq_right hk3]
      by_contra hne1
      have h1 := hm_min 1 (by decide) (by omega)
      rw [hd_k, ← Function.iterate_add_apply] at h1
      have hnext_adj : Hc.Adj (R.rot^[1 + k.val] d0).fst (R.rot^[1 + k.val] d0).snd := by
        rw [hfst_i (1 + k.val)]
        have hklt : k.val < 4 := k.isLt
        have hidx : 1 + k.val = (k.val + 1) % 4 := by omega
        rw [hidx]
        exact hvn
      exact h1 hnext_adj
  apply SimpleGraph.Dart.ext
  rw [← hm_eq, hd_k, hm_step]
  rcases k with ⟨kv, hkv⟩
  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3) with rfl | rfl | rfl | rfl
  · exact Prod.ext (hfst_i 1) rfl
  · exact Prod.ext (hfst_i 2) rfl
  · exact Prod.ext (hfst_i 3) rfl
  · dsimp only
    have h5 : R.rot^[2] (R.rot^[3] d0) = d0 := by
      rw [← Function.iterate_add_apply]
      exact hp_per
    exact Prod.ext ((congrArg (fun d : H.Dart => d.fst) h5).trans (hfst_i 0))
      (congrArg (fun d : H.Dart => d.snd) h5)

/-- Standalone contradiction from two crossing vertex-disjoint simple paths joining opposite pairs
`(d0, R.rot^[2] d0)` and `(R.rot d0, R.rot^[3] d0)` around a degree-`5` vertex `d0.fst` in a planar
rotation system `R`. -/
lemma crossing_kempe_false (R : GraphRotationSystem H) (hplan : eulerGenus R = 0)
    (d0 : H.Dart) (hp_per : R.rot^[5] d0 = d0)
    (ps qs : List W) (hp_nd : ps.Nodup) (hq_nd : qs.Nodup)
    (hv_not_p : d0.fst ∉ ps) (hv_not_q : d0.fst ∉ qs) (hdisj : ∀ x ∈ ps, x ∉ qs)
    (hp_adj : ∀ (i : ℕ) (hi : i + 1 < ps.length), H.Adj ps[i] ps[i + 1])
    (hq_adj : ∀ (j : ℕ) (hj : j + 1 < qs.length), H.Adj qs[j] qs[j + 1])
    (hp0 : ps.head? = some d0.snd)
    (hpl : ps.getLast? = some (R.rot^[2] d0).snd)
    (hq0 : qs.head? = some (R.rot^[1] d0).snd)
    (hql : qs.getLast? = some (R.rot^[3] d0).snd) :
    False := by
  set v := d0.fst
  have hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v := fun k => by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', R.rot_fst, ih]
  let a (k : Fin 5) : W := (R.rot^[k.val] d0).snd
  have hva : ∀ k : Fin 5, H.Adj v (a k) := fun k => hfst_i k.val ▸ (R.rot^[k.val] d0).adj
  have ha_ne_v : ∀ k : Fin 5, a k ≠ v := fun k => (H.ne_of_adj (hva k)).symm
  -- Unpack endpoints and derive exact period `5` and length `≥ 2` for both paths.
  have hp1 : 1 ≤ ps.length := by cases ps <;> simp_all
  have hq1 : 1 ≤ qs.length := by cases qs <;> simp_all
  have hp0' : ps[0]'(by omega) = a 0 := by
    simpa [a, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < ps.length)] using hp0
  have hpl' : ps[ps.length - 1]'(by omega) = a 2 := by
    simpa [a, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : ps.length - 1 < ps.length)] using hpl
  have hq0' : qs[0]'(by omega) = a 1 := by
    simpa [a, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < qs.length)] using hq0
  have hql' : qs[qs.length - 1]'(by omega) = a 3 := by
    simpa [a, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : qs.length - 1 < qs.length)] using hql
  have hd_inj : ∀ i j : Fin 5, R.rot^[i.val] d0 = R.rot^[j.val] d0 → i = j := by
    have hrot_ne : R.rot d0 ≠ d0 := fun h => by
      have ha01 : a 0 = a 1 := (congrArg (fun d : H.Dart => d.snd) h).symm
      exact hdisj (a 0) (hp0' ▸ List.getElem_mem (by omega))
        (ha01 ▸ hq0' ▸ List.getElem_mem (by omega))
    have hper_lt : ∀ d : ℕ, 0 < d → d < 5 → R.rot^[d] d0 ≠ d0 := fun d _ _ hfix => hrot_ne (by
      have hmod := Function.IsPeriodicPt.iterate_mod_apply hfix
      rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl
      · exact hfix
      · simpa [hp_per] using hmod 5
      · have h6 : R.rot^[5 + 1] d0 = d0 := (hmod 6).symm
        rwa [Function.iterate_succ_apply', hp_per] at h6
      · simpa [hp_per] using hmod 5)
    have hsub : ∀ {m n : ℕ}, m < n → n < 5 → R.rot^[m] d0 = R.rot^[n] d0 → False :=
      fun {m n} hmn hn heq => hper_lt (n - m) (by omega) (by omega) (R.rot.injective.iterate m (by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hmn)]
        exact heq.symm))
    intro i j hij
    by_contra hne
    exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun h => hsub h j.isLt hij) (fun h => hsub h i.isLt hij.symm)
  have ha_inj : Function.Injective a := fun i j h =>
    hd_inj i j (SimpleGraph.Dart.ext _ _ (Prod.ext ((hfst_i i.val).trans (hfst_i j.val).symm) h))
  have hp2 : 2 ≤ ps.length := Nat.lt_of_le_of_ne hp1 fun h =>
    absurd (ha_inj (hp0'.symm.trans ((getElem_congr_idx (by omega)).trans hpl'))) (by decide)
  have hq2 : 2 ≤ qs.length := Nat.lt_of_le_of_ne hq1 fun h =>
    absurd (ha_inj (hq0'.symm.trans ((getElem_congr_idx (by omega)).trans hql'))) (by decide)
  -- Build the crossing spanning subgraph `Hc ≤ H` and extract an order-preserving planar `Rc`.
  let Hc := crossingSubgraph v (a 0) (a 1) (a 2) (a 3) ps qs
    (fun i hi => H.ne_of_adj (hp_adj i hi)) (fun j hj => H.ne_of_adj (hq_adj j hj))
    (ha_ne_v 0) (ha_ne_v 1) (ha_ne_v 2) (ha_ne_v 3)
  have hle_c : Hc ≤ H := fun x y h => by
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases h with rfl | rfl | rfl | rfl <;> exact hva _
    · rcases h with rfl | rfl | rfl | rfl <;> exact (hva _).symm
    · exact hp_adj i.val (Nat.add_lt_of_lt_sub i.isLt)
    · exact (hp_adj i.val (Nat.add_lt_of_lt_sub i.isLt)).symm
    · exact hq_adj i.val (Nat.add_lt_of_lt_sub i.isLt)
    · exact (hq_adj i.val (Nat.add_lt_of_lt_sub i.isLt)).symm
  obtain ⟨Rc, hgc, hord_c⟩ := exists_rot_of_le R hle_c
  -- Restrict `Rc` to the edge-closed active vertex set `VH = {v} ∪ ps ∪ qs`.
  let VH : Finset W := insert v (ps.toFinset ∪ qs.toFinset)
  have hmem_p : ∀ {x : W}, x ∈ ps → x ∈ VH := fun hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have hmem_q : ∀ {x : W}, x ∈ qs → x ∈ VH := fun hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
  have hclosed_VH : ∀ x y : W, Hc.Adj x y → (x ∈ VH ↔ y ∈ VH) := by
    have hmem_of : ∀ x y : W, Hc.Adj x y → x ∈ VH := fun x y h => by
      rcases h with (⟨rfl, -⟩ | ⟨-, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
      · exact Finset.mem_insert_self _ _
      · rcases h with rfl | rfl | rfl | rfl
        · exact hmem_p (hp0' ▸ List.getElem_mem (by omega))
        · exact hmem_q (hq0' ▸ List.getElem_mem (by omega))
        · exact hmem_p (hpl' ▸ List.getElem_mem (by omega))
        · exact hmem_q (hql' ▸ List.getElem_mem (by omega))
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hmem_p (List.getElem_mem _)
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hmem_q (List.getElem_mem _)
    exact fun x y h => ⟨fun _ => hmem_of y x h.symm, fun _ => hmem_of x y h⟩
  let Hsub := Hc.induce (VH : Set W)
  let Rsub := restrictClosedRot Rc VH hclosed_VH
  have hgsub0 : eulerGenus Rsub = 0 := by
    have h : eulerGenus Rc = eulerGenus Rsub + _ :=
      (split_closed_subset Rc VH hclosed_VH).euler_genus
    omega
  let v_s : ↥(VH : Set W) := ⟨v, Finset.mem_insert_self _ _⟩
  let ps_s : List ↥(VH : Set W) := ps.attach.map fun x => ⟨x.val, hmem_p x.property⟩
  let qs_s : List ↥(VH : Set W) := qs.attach.map fun x => ⟨x.val, hmem_q x.property⟩
  have hps_s_val : ps_s.map Subtype.val = ps := by simp [ps_s, List.map_map]
  have hqs_s_val : qs_s.map Subtype.val = qs := by simp [qs_s, List.map_map]
  have hps_s_len : ps_s.length = ps.length := by simp [ps_s]
  have hqs_s_len : qs_s.length = qs.length := by simp [qs_s]
  have hps_s_get (i : ℕ) (hi : i < ps_s.length) : (ps_s[i]).val = ps[i]'(by omega) := by simp [ps_s]
  have hqs_s_get (j : ℕ) (hj : j < qs_s.length) : (qs_s[j]).val = qs[j]'(by omega) := by simp [qs_s]
  -- Verify `Rsub.rot` cycles the four spokes at `v_s` in alternating order.
  have hHc_a4 : ¬ Hc.Adj v (a 4) := by
    rintro ((⟨-, h⟩ | ⟨h, -⟩) | ⟨i, h⟩ | ⟨i, h⟩)
    · rcases h with h | h | h | h <;> exact absurd (ha_inj h) (by decide)
    · exact ha_ne_v 4 h
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact hv_not_p (h1 ▸ List.getElem_mem _)
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact hv_not_q (h1 ▸ List.getElem_mem _)
  have hva_c : ∀ k : Fin 4, Hc.Adj v (a ⟨k.val, by omega⟩) := fun k => by
    fin_cases k <;> simp [Hc, crossingSubgraph, spokeAdj]
  have hp0_s : (ps_s[0]'(by omega)).val = a 0 := (hps_s_get 0 (by omega)).trans hp0'
  have hpl_s : (ps_s[ps_s.length - 1]'(by omega)).val = a 2 :=
    (hps_s_get _ (by omega)).trans ((getElem_congr_idx (w := (by omega)) (by omega)).trans hpl')
  have hq0_s : (qs_s[0]'(by omega)).val = a 1 := (hqs_s_get 0 (by omega)).trans hq0'
  have hql_s : (qs_s[qs_s.length - 1]'(by omega)).val = a 3 :=
    (hqs_s_get _ (by omega)).trans ((getElem_congr_idx (w := (by omega)) (by omega)).trans hql')
  have hv_end_s : ∀ {x : ↥(VH : Set W)} (k : Fin 4), x.val = a ⟨k.val, by omega⟩ →
      Hsub.Adj v_s x := fun {x} k hx => show Hc.Adj v x.val from hx.symm ▸ hva_c k
  have hrot_sub : ∀ (k : Fin 4) {u w : ↥(VH : Set W)}
      (hu : u.val = a ⟨k.val, by omega⟩) (hw : w.val = a ⟨(k.val + 1) % 4, by omega⟩),
      Rsub.rot ⟨(v_s, u), hv_end_s k hu⟩ =
        ⟨(v_s, w), hv_end_s ⟨(k.val + 1) % 4, by omega⟩ hw⟩ := fun k u w hu hw =>
    SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext (Rc.rot_fst _)) (Subtype.ext
      ((congrArg (fun d : Hc.Dart => d.snd)
        ((congrArg Rc.rot (SimpleGraph.Dart.ext (⟨(v, u.val), hv_end_s k hu⟩ : Hc.Dart)
          ⟨(v, a ⟨k.val, by omega⟩), hva_c k⟩ (Prod.ext rfl hu))).trans
          (crossingSubgraph_rot_step R Rc hle_c v d0 hfst_i hp_per (hva_c 0) hHc_a4 hord_c k
            (hva_c k) (hva_c ⟨(k.val + 1) % 4, by omega⟩)))).trans hw.symm)))
  -- Lift path-vertex degree characterizations to `Hsub` and contradict `eulerGenus Rsub = 0`.
  have hdeg_lift : ∀ {xs : List W} {xs_s : List ↥(VH : Set W)}
      (hlen : xs_s.length = xs.length)
      (hget : ∀ (i : ℕ) (hi : i < xs_s.length), (xs_s[i]).val = xs[i]'(by omega))
      (i : ℕ) (hi : i < xs_s.length) (w : ↥(VH : Set W)),
      ((w.val = if i = 0 then v else xs[i - 1]) ∨
        (w.val = if hl : i + 1 < xs.length then xs[i + 1] else v)) →
      (w = if i = 0 then v_s else xs_s[i - 1]) ∨
      (w = if hl : i + 1 < xs_s.length then xs_s[i + 1] else v_s) :=
    fun {xs xs_s} hlen hget i hi w h1 =>
      h1.imp (fun hL => Subtype.ext (hL.trans (by
        split_ifs
        · rfl
        · exact (hget (i - 1) (by omega)).symm)))
        (fun hR => Subtype.ext (hR.trans (by
          by_cases hl : i + 1 < xs_s.length
          · simp [hl, show i + 1 < xs.length by omega, hget (i + 1) hl]
          · simp [hl, show ¬ i + 1 < xs.length by omega, v_s])))
  have hdisj_end : ∀ {xs ys : List W} {b0 bl c0 cl : W}
      (hx1 : 1 ≤ xs.length) (hy1 : 1 ≤ ys.length) (hx_nd : xs.Nodup) (hxy : ∀ x ∈ xs, x ∉ ys)
      (hx0 : xs[0]'(by omega) = b0) (hxl : xs[xs.length - 1]'(by omega) = bl)
      (hy0 : ys[0]'(by omega) = c0) (hyl : ys[ys.length - 1]'(by omega) = cl)
      (i : ℕ) (hi : i < xs.length),
      (xs[i] = b0 ∨ xs[i] = c0 ∨ xs[i] = bl ∨ xs[i] = cl) → i = 0 ∨ i = xs.length - 1 :=
    fun hx1 hy1 hx_nd hxy hx0 hxl hy0 hyl i hi h => by
      rcases h with h | h | h | h
      · exact Or.inl ((List.Nodup.getElem_inj_iff hx_nd).mp (h.trans hx0.symm))
      · exact absurd (hy0 ▸ List.getElem_mem (by omega)) (hxy _ (h ▸ List.getElem_mem hi))
      · exact Or.inr ((List.Nodup.getElem_inj_iff hx_nd).mp (h.trans hxl.symm))
      · exact absurd (hyl ▸ List.getElem_mem (by omega)) (hxy _ (h ▸ List.getElem_mem hi))
  have hg1 : eulerGenus Rsub = 1 :=
    crossing_paths_eulerGenus_eq_one Rsub v_s ps_s qs_s (by omega) (by omega)
      (List.Nodup.of_map Subtype.val (hps_s_val ▸ hp_nd))
      (List.Nodup.of_map Subtype.val (hqs_s_val ▸ hq_nd))
      (fun h => hv_not_p (hps_s_val ▸ List.mem_map_of_mem h))
      (fun h => hv_not_q (hqs_s_val ▸ List.mem_map_of_mem h))
      (fun x hxp hxq => hdisj x.val (hps_s_val ▸ List.mem_map_of_mem hxp)
        (hqs_s_val ▸ List.mem_map_of_mem hxq))
      (fun w => (Finset.mem_insert.mp w.property).imp Subtype.ext fun hwu =>
        (Finset.mem_union.mp hwu).imp
          (fun h => List.mem_map.mpr ⟨⟨w.val, List.mem_toFinset.mp h⟩, List.mem_attach _ _, rfl⟩)
          (fun h => List.mem_map.mpr ⟨⟨w.val, List.mem_toFinset.mp h⟩, List.mem_attach _ _, rfl⟩))
      (fun i hi => Or.inr (Or.inl ⟨⟨i, by omega⟩, Or.inl ⟨hps_s_get i (by omega),
        hps_s_get (i + 1) hi⟩⟩))
      (fun j hj => Or.inr (Or.inr ⟨⟨j, by omega⟩, Or.inl ⟨hqs_s_get j (by omega),
        hqs_s_get (j + 1) hj⟩⟩))
      (hv_end_s 0 hp0_s) (hv_end_s 2 hpl_s) (hv_end_s 1 hq0_s) (hv_end_s 3 hql_s)
      (fun w hw => by
        rcases hw with (⟨-, h⟩ | ⟨-, h⟩) | ⟨i, h⟩ | ⟨i, h⟩
        · rcases h with h | h | h | h
          · exact Or.inl (Subtype.ext (h.trans hp0_s.symm))
          · exact Or.inr (Or.inr (Or.inl (Subtype.ext (h.trans hq0_s.symm))))
          · exact Or.inr (Or.inl (Subtype.ext (h.trans hpl_s.symm)))
          · exact Or.inr (Or.inr (Or.inr (Subtype.ext (h.trans hql_s.symm))))
        · rcases h with h | h | h | h <;> exact absurd h.symm (ha_ne_v _)
        · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
            exact absurd ((show v = _ from h1) ▸ List.getElem_mem _) hv_not_p
        · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
            exact absurd ((show v = _ from h1) ▸ List.getElem_mem _) hv_not_q)
      (fun i hi w hw => hdeg_lift hps_s_len hps_s_get i hi w
        (crossing_deg_path_helper v (a 0) (a 1) (a 2) (a 3) ps qs hp2 hp_nd hv_not_p hdisj
          (hdisj_end hp1 hq1 hp_nd hdisj hp0' hpl' hq0' hql') i (by omega) w.val
          (show Hc.Adj (ps[i]'(by omega)) w.val by simpa [hps_s_get i hi] using hw)))
      (fun j hj w hw => hdeg_lift hqs_s_len hqs_s_get j hj w
        (crossing_deg_path_helper v (a 0) (a 1) (a 2) (a 3) qs ps hq2 hq_nd hv_not_q
          (fun x hxq hxp => hdisj x hxp hxq)
          (fun j hj h => hdisj_end hq1 hp1 hq_nd (fun x hxq hxp => hdisj x hxp hxq)
            hq0' hql' hp0' hpl' j hj
            (h.elim (Or.inr ∘ Or.inl) fun h => h.elim Or.inl fun h => Or.inr (Or.inr h.symm)))
          j (by omega) w.val
          ((show Hc.Adj (qs[j]'(by omega)) w.val by simpa [hqs_s_get j hj] using hw).imp id
            Or.symm)))
      (hrot_sub 0 hp0_s hq0_s) (hrot_sub 1 hq0_s hpl_s)
      (hrot_sub 2 hpl_s hql_s) (hrot_sub 3 hql_s hp0_s)
  omega

end FiniteCrossing

end HeawoodCrossing

end Cslib.Combinatorics.PlanarAndRotationSystems
