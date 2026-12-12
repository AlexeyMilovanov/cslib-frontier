/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BergeRedei
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring.RingNF

/-!
# Landau's Score-Sequence Characterization for Finite Tournaments

Zero-`Real` formalization of Landau's (1953) complete majorization characterization of tournament
out-degree sequences, together with the computable-to-`Set.ncard` out-score bridge
`tourOutScore_eq_ncard`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore`: computable `Finset`-card out-degree
  score of a vertex in a finite directed relation.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore_eq_ncard`: equality between
  `tourOutScore T v` and `Set.ncard {w : V | T v w}`.
* `Cslib.Combinatorics.HamiltonianAndGallai.landau_score_sequence_iff`: Landau's theorem that a
  nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament iff its prefix
  sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at `k = n`.

## Implementation notes

The proof of Landau's theorem operates on Boolean-valued tournaments `Fin n → Fin n → Bool`
(`IsBoolTournament`, `boolTourOutScore`) to avoid repeated `DecidableRel` transport during arc
reversals. Sufficiency proceeds by double strong induction on `(n, s 0)`: if some proper prefix
`1 ≤ k < n` is tight, the sequence splits into two smaller Landau sequences glued with all cross
arcs oriented from `≥ k` to `< k`; otherwise all proper prefixes have positive slack, so we adjust
`(s 0, s (n - 1)) ↦ (s 0 - 1, s (n - 1) + 1)`, apply the inner induction hypothesis, and restore
scores by reversing either the single arc `v_{n-1} → v_0` or a length-2 directed path
`v_{n-1} → w → v_0` via `flipBoolArc_spec`.

## References

* H. G. Landau, *On dominance relations and the structure of animal societies: III. The condition
  for a score structure*, Bull. Math. Biophys. **15** (1953), 143–148.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Computable out-degree score and `Set.ncard` bridge -/

/-- Out-degree score of vertex `v` in a finite directed relation `T`. -/
@[expose] def tourOutScore {V : Type u} [Fintype V]
    (T : V → V → Prop) [DecidableRel T] (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => T v w).card

/-- `tourOutScore T v` equals `Set.ncard {w : V | T v w}`. -/
theorem tourOutScore_eq_ncard {V : Type u} [Fintype V]
    (T : V → V → Prop) [DecidableRel T] (v : V) :
    tourOutScore T v = Set.ncard {w : V | T v w} := by
  have hcoe : ((Finset.univ.filter fun w : V => T v w : Finset V) : Set V) = {w : V | T v w} := by
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [← hcoe, Set.ncard_coe_finset]
  rfl

/-! ### Boolean tournaments, arc flips, and Landau's theorem -/

section LandauScore

private def IsBoolTournament {n : ℕ} (T : Fin n → Fin n → Bool) : Prop :=
  (∀ v : Fin n, T v v = false) ∧ ∀ u v : Fin n, u ≠ v → T u v = !T v u

private def boolTourOutScore {n : ℕ} (T : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => T i j = true)).card

private def flipBoolArc {n : ℕ} (T : Fin n → Fin n → Bool) (a b u v : Fin n) : Bool :=
  if u = a ∧ v = b then false else if u = b ∧ v = a then true else T u v

private lemma flipBoolArc_spec {n : ℕ} (T0 : Fin n → Fin n → Bool) (hT0 : IsBoolTournament T0)
    (a b : Fin n) (hab : T0 a b = true) :
    IsBoolTournament (flipBoolArc T0 a b) ∧
      ∀ i : Fin n, boolTourOutScore (flipBoolArc T0 a b) i =
        if i = a then boolTourOutScore T0 a - 1
        else if i = b then boolTourOutScore T0 b + 1
        else boolTourOutScore T0 i := by
  have hab_ne : a ≠ b := fun h => by
    rw [h, hT0.left] at hab
    cases hab
  have hba_false : T0 b a = false := by
    rw [hT0.right b a hab_ne.symm, hab]
    rfl
  refine ⟨⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
  · unfold flipBoolArc
    split_ifs with h1 h2
    · exact False.elim (hab_ne (h1.left.symm.trans h1.right))
    · exact False.elim (hab_ne (h2.right.symm.trans h2.left))
    · exact hT0.left v
  · unfold flipBoolArc
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first
      | rfl
      | exact hT0.right u v huv
      | exact False.elim (hab_ne (by grind))
  · unfold boolTourOutScore
    by_cases hia : i = a
    · subst hia
      have hEq : (Finset.univ.filter fun j : Fin n => flipBoolArc T0 i b i j = true) =
          (Finset.univ.filter fun j : Fin n => T0 i j = true).erase b := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipBoolArc]
        by_cases hjb : j = b <;> simp [hjb, hab_ne]
      have hmem_b : b ∈ Finset.univ.filter fun j : Fin n => T0 i j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
      simp only [ite_true]
      rw [hEq, Finset.card_erase_of_mem hmem_b]
    · by_cases hib : i = b
      · subst hib
        have hEq : (Finset.univ.filter fun j : Fin n => flipBoolArc T0 a i i j = true) =
            insert a (Finset.univ.filter fun j : Fin n => T0 i j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBoolArc]
          by_cases hja : j = a <;> simp [hja, hia]
        have ha_not : a ∉ Finset.univ.filter fun j : Fin n => T0 i j = true := by
          simp [hba_false]
        simp only [hia, ite_false, ite_true]
        rw [hEq, Finset.card_insert_of_notMem ha_not]
      · simp only [hia, hib, ite_false]
        congr 1
        ext j
        simp [flipBoolArc, hia, hib]

private lemma bool_tour_subsum {n : ℕ} {T : Fin n → Fin n → Bool} (hT : IsBoolTournament T)
    (k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = k * (k - 1) / 2 := by
  let f (i j : Fin k) : ℕ := if T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true then 1 else 0
  have hcard (i : Fin k) : (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = ∑ j : Fin k, f i j := by
    rw [Finset.card_filter]
  simp_rw [hcard]
  have hpair (i j : Fin k) : f i j + f j i = if i ≠ j then 1 else 0 := by
    dsimp only [f]
    by_cases hij : i = j
    · subst hij
      simp [hT.left]
    · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ :=
        fun h => hij (Fin.ext (by simpa only [Fin.mk.injEq] using h))
      have hcomp := hT.right ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hne
      cases h : T ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ <;> simp [hij, h, hcomp]
  have h2 : 2 * ∑ i : Fin k, ∑ j : Fin k, f i j = k * (k - 1) := by
    calc
      2 * ∑ i : Fin k, ∑ j : Fin k, f i j
          = (∑ i : Fin k, ∑ j : Fin k, f i j) + ∑ i : Fin k, ∑ j : Fin k, f j i := by
            rw [two_mul, Finset.sum_comm (f := f)]
      _ = ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then 1 else 0) := by
            simp only [← Finset.sum_add_distrib, hpair]
      _ = ∑ i : Fin k, (Finset.univ.erase i : Finset (Fin k)).card := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext j
            simp [ne_comm]
      _ = k * (k - 1) := by
            simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
  omega

private lemma tri_add (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨qa, hqa⟩ := (Nat.even_mul_pred_self a).two_dvd
  obtain ⟨qb, hqb⟩ := (Nat.even_mul_pred_self b).two_dvd
  have hsum2 : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        simp only [Nat.add_succ_sub_one, Nat.add_zero]
        ring
  rw [hsum2, hqa, hqb]
  omega

/-- Glue two smaller Boolean tournaments `T1` (on `Fin k`) and `T2` (on `Fin (n - k)`) with all
cross-arcs oriented from `≥ k` to `< k`, adding `k` to every vertex's score in the upper block. -/
private lemma glue_bool_tournaments {n k : ℕ} (hk : k ≤ n)
    {T1 : Fin k → Fin k → Bool} {T2 : Fin (n - k) → Fin (n - k) → Bool}
    (hT1 : IsBoolTournament T1) (hT2 : IsBoolTournament T2) :
    ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧
      ∀ i : Fin n, boolTourOutScore T i =
        if hi : i.val < k then boolTourOutScore T1 ⟨i.val, hi⟩
        else k + boolTourOutScore T2 ⟨i.val - k, by omega⟩ := by
  let T : Fin n → Fin n → Bool := fun u v =>
    if hu : u.val < k then
      if hv : v.val < k then T1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else
      if hv : v.val < k then true else T2 ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩
  refine ⟨T, ⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
  · dsimp only [T]
    split_ifs with hv
    · exact hT1.left _
    · exact hT2.left _
  · dsimp only [T]
    split_ifs with hu hv
    · exact hT1.right _ _ fun h => huv (Fin.ext (by simpa only [Fin.mk.injEq] using h))
    · rfl
    · rfl
    · exact hT2.right _ _ fun h => huv (Fin.ext (by
        have := congrArg Fin.val h
        dsimp at this
        omega))
  · have hsplit (f : Fin n → ℕ) :
        ∑ j : Fin n, f j =
          (∑ j : Fin k, f ⟨j.val, by omega⟩) + ∑ j : Fin (n - k), f ⟨k + j.val, by omega⟩ := by
      have hkn : k + (n - k) = n := by omega
      rw [← Fintype.sum_equiv (finCongr hkn) _ _ (fun _ => rfl), Fin.sum_univ_add]
      rfl
    unfold boolTourOutScore
    simp_rw [Finset.card_filter]
    rw [hsplit]
    split_ifs with hi
    · have h1 : ∑ j : Fin k, (if T i ⟨j.val, by omega⟩ = true then 1 else 0) =
          ∑ j : Fin k, (if T1 ⟨i.val, hi⟩ j = true then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => by simp only [T, hi, j.isLt, ↓reduceDIte]
      have h2 : ∑ j : Fin (n - k), (if T i ⟨k + j.val, by omega⟩ = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          simp only [T, hi, show ¬ k + j.val < k by omega, ↓reduceDIte, Bool.false_eq_true,
            ↓reduceIte]
      rw [h1, h2, Nat.add_zero]
    · have h1 : ∑ j : Fin k, (if T i ⟨j.val, by omega⟩ = true then 1 else 0) = k := by
        have : ∀ j : Fin k, (if T i ⟨j.val, by omega⟩ = true then 1 else 0) = 1 := fun j => by
          simp only [T, hi, j.isLt, ↓reduceDIte, ↓reduceIte]
        simp [this]
      have h2 : ∑ j : Fin (n - k), (if T i ⟨k + j.val, by omega⟩ = true then 1 else 0) =
          ∑ j : Fin (n - k), (if T2 ⟨i.val - k, by omega⟩ j = true then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [T, hi, show ¬ k + j.val < k by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [h1, h2]

/-- Reverse either the direct arc `vn → v0` or a length-2 directed path `vn → w → v0` in `T'` to
transfer one unit of out-score from `vn` to `v0`, keeping all other out-scores fixed. -/
private lemma transfer_bool_score {n : ℕ} (hn2 : 2 ≤ n) {s : Fin n → ℕ}
    (hs0_pos : 1 ≤ s ⟨0, by omega⟩) (hle_s : s ⟨0, by omega⟩ ≤ s ⟨n - 1, by omega⟩)
    {T' : Fin n → Fin n → Bool} (hT' : IsBoolTournament T')
    (hsc' : ∀ i : Fin n, boolTourOutScore T' i =
      if i.val = 0 then s i - 1 else if i.val = n - 1 then s i + 1 else s i) :
    ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i := by
  let v0 : Fin n := ⟨0, by omega⟩
  let vn : Fin n := ⟨n - 1, by omega⟩
  have hv0n : v0 ≠ vn := fun h => by have := congrArg Fin.val h; dsimp [v0, vn] at this; omega
  have hsc'_vn : boolTourOutScore T' vn = s vn + 1 := by
    simpa only [vn, show n - 1 ≠ 0 by omega, ↓reduceIte] using hsc' vn
  have hsc'_v0 : boolTourOutScore T' v0 = s v0 - 1 := by
    simpa only [v0, ↓reduceIte] using hsc' v0
  have hv0_pos : 1 ≤ s v0 := hs0_pos
  have hle_v0n : s v0 ≤ s vn := hle_s
  by_cases hdir : T' vn v0 = true
  · obtain ⟨hT1, hsc1⟩ := flipBoolArc_spec T' hT' vn v0 hdir
    refine ⟨_, hT1, fun i => ?_⟩
    rw [hsc1 i]
    split_ifs with hin hi0
    · subst hin
      omega
    · subst hi0
      omega
    · have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hnel : i.val ≠ n - 1 := fun h => hin (Fin.ext h)
      simpa only [hne0, hnel, ↓reduceIte] using hsc' i
  · let W1 := Finset.univ.filter fun w : Fin n => T' vn w = true
    let W2 := Finset.univ.filter fun w : Fin n => T' v0 w = true
    have hdiff_ne : (W1 \ W2).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle := Finset.card_le_card hempty
      change boolTourOutScore T' vn ≤ boolTourOutScore T' v0 at hle
      omega
    obtain ⟨w, hw⟩ := hdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hw
    have hvnw : T' vn w = true := hw.left.right
    have hv0w_false : T' v0 w = false :=
      Bool.eq_false_iff.mpr fun h => hw.right ⟨Finset.mem_univ _, h⟩
    have hw_ne_v0 : w ≠ v0 := fun h => hdir (h ▸ hvnw)
    have hw_ne_vn : w ≠ vn := fun h => by rw [h, hT'.left] at hvnw; cases hvnw
    have hwv0 : T' w v0 = true := by rw [hT'.right w v0 hw_ne_v0, hv0w_false]; rfl
    obtain ⟨hT1, hsc1⟩ := flipBoolArc_spec T' hT' vn w hvnw
    have hT1_wv0 : flipBoolArc T' vn w w v0 = true := by
      simp only [flipBoolArc, hw_ne_vn, hv0n, false_and, and_false, ↓reduceIte, hwv0]
    obtain ⟨hT2, hsc2⟩ := flipBoolArc_spec (flipBoolArc T' vn w) hT1 w v0 hT1_wv0
    refine ⟨_, hT2, fun i => ?_⟩
    rw [hsc2 i]
    split_ifs with hiw hi0
    · subst hiw
      rw [hsc1 i]
      have hne0 : i.val ≠ 0 := fun h => hw_ne_v0 (Fin.ext h)
      have hnel : i.val ≠ n - 1 := fun h => hw_ne_vn (Fin.ext h)
      have hsci : boolTourOutScore T' i = s i := by simpa only [hne0, hnel, ↓reduceIte] using hsc' i
      simp only [hw_ne_vn, ↓reduceIte, hsci]
      omega
    · subst hi0
      rw [hsc1 v0]
      simp only [hv0n, hw_ne_v0.symm, ↓reduceIte, hsc'_v0]
      omega
    · rw [hsc1 i]
      split_ifs with hin
      · subst hin
        omega
      · have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hnel : i.val ≠ n - 1 := fun h => hin (Fin.ext h)
        simpa only [hne0, hnel, ↓reduceIte] using hsc' i

private lemma landau_score_sequence_iff_bool {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← bool_tour_subsum hT k hk]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hscore ⟨i.val, by omega⟩]
      exact Finset.card_le_card_of_injOn (fun j : Fin k => (⟨j.val, by omega⟩ : Fin n))
        (fun _ hj => by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          using hj)
        (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.mk.injEq] using h))
    · rw [← bool_tour_subsum hT n le_rfl]
      exact Finset.sum_congr rfl fun i _ => (hscore i).symm
  · suffices h : ∀ n : ℕ, ∀ s : Fin n → ℕ, Monotone s →
        (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) →
        (∑ i : Fin n, s i = n * (n - 1) / 2) →
        ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i by
      rintro ⟨hpre, htot⟩
      exact h n s hmono hpre htot
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hn0 : n = 0
      · subst hn0
        exact fun _ _ _ _ => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
          fun i => i.elim0⟩
      by_cases hn1 : n = 1
      · subst hn1
        intro s _ _ htot
        refine ⟨fun _ _ => false, ⟨fun _ => rfl, fun u v huv => (huv (Subsingleton.elim u v)).elim⟩,
          fun i => ?_⟩
        rw [Subsingleton.elim i 0, show s 0 = 0 by simpa only [Fin.sum_univ_one] using htot]
        rfl
      have hn2 : 2 ≤ n := by omega
      suffices hinner : ∀ m : ℕ, ∀ s : Fin n → ℕ, s ⟨0, by omega⟩ = m → Monotone s →
          (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) →
          (∑ i : Fin n, s i = n * (n - 1) / 2) →
          ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧
            ∀ i : Fin n, boolTourOutScore T i = s i from
        fun s hmono hpre htot => hinner (s ⟨0, by omega⟩) s rfl hmono hpre htot
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro s hs0 hmono hpre htot
        by_cases htight : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            ∃ hk : k ≤ n, ∑ i : Fin k, s ⟨i.val, by omega⟩ = k * (k - 1) / 2
        · -- Case 1: tight prefix `k` splits `s` into `s1` (size `k`) and `s2` (size `n - k`).
          obtain ⟨k, hk1, hkn, _, heq⟩ := htight
          have hsk_ge : k ≤ s ⟨k, hkn⟩ := by
            have hkp1 := hpre (k + 1) (by omega)
            rw [show ∑ i : Fin (k + 1), s ⟨i.val, by omega⟩ =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) + s ⟨k, hkn⟩ from Fin.sum_univ_castSucc _,
              heq, tri_add k 1] at hkp1
            omega
          let s1 : Fin k → ℕ := fun i => s ⟨i.val, by omega⟩
          let s2 : Fin (n - k) → ℕ := fun j => s ⟨k + j.val, by omega⟩ - k
          have hs2_ge (j : Fin (n - k)) : k ≤ s ⟨k + j.val, by omega⟩ :=
            le_trans hsk_ge (hmono (Fin.le_def.mpr (by dsimp only; omega)))
          have hsum_shift (r : ℕ) (hr : r ≤ n - k) :
              (∑ i : Fin (k + r), s ⟨i.val, by omega⟩) =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) + ∑ j : Fin r, s ⟨k + j.val, by omega⟩ :=
            Fin.sum_univ_add (fun i : Fin (k + r) => s ⟨i.val, by omega⟩)
          have hs2_sum (r : ℕ) (hr : r ≤ n - k) :
              (∑ j : Fin r, s2 ⟨j.val, by omega⟩) + r * k =
                ∑ j : Fin r, s ⟨k + j.val, by omega⟩ := by
            have h1 : ∑ j : Fin r, (s2 ⟨j.val, by omega⟩ + k) =
                ∑ j : Fin r, s ⟨k + j.val, by omega⟩ :=
              Finset.sum_congr rfl fun j _ => by
                have hge : k ≤ s ⟨k + j.val, by omega⟩ := hs2_ge ⟨j.val, by omega⟩
                dsimp only [s2]
                omega
            simpa [Finset.sum_add_distrib] using h1
          have hs2_pre (r : ℕ) (hr : r ≤ n - k) :
              r * (r - 1) / 2 ≤ ∑ j : Fin r, s2 ⟨j.val, by omega⟩ := by
            have h1 := hpre (k + r) (by omega)
            rw [hsum_shift r hr, heq, ← hs2_sum r hr, tri_add k r, Nat.mul_comm k r] at h1
            omega
          have hs2_tot : ∑ j : Fin (n - k), s2 j = (n - k) * (n - k - 1) / 2 := by
            have h1 := hsum_shift (n - k) le_rfl
            have hkn_eq : k + (n - k) = n := by omega
            have htot' : ∑ i : Fin (k + (n - k)), s ⟨i.val, by omega⟩ = n * (n - 1) / 2 :=
              (Fintype.sum_equiv (finCongr hkn_eq) _ _ fun _ => rfl).trans htot
            have htri := tri_add k (n - k)
            rw [hkn_eq] at htri
            rw [htot', heq, ← hs2_sum (n - k) le_rfl, Nat.mul_comm (n - k) k] at h1
            change _ = _ + (∑ j : Fin (n - k), s2 j + _) at h1
            omega
          obtain ⟨T1, hT1, hsc1⟩ := ihn k hkn s1 (fun _ _ hab => hmono hab)
            (fun r hr => hpre r (by omega)) heq
          obtain ⟨T2, hT2, hsc2⟩ := ihn (n - k) (by omega) s2
            (fun a b hab => by
              have := hmono (show (⟨k + a.val, by omega⟩ : Fin n) ≤ ⟨k + b.val, by omega⟩ from
                Fin.le_def.mpr (by dsimp only; omega))
              dsimp only [s2]; omega)
            hs2_pre hs2_tot
          obtain ⟨T, hT, hsc⟩ := glue_bool_tournaments (by omega : k ≤ n) hT1 hT2
          refine ⟨T, hT, fun i => ?_⟩
          rw [hsc i]
          split_ifs with hi
          · exact hsc1 ⟨i.val, hi⟩
          · rw [hsc2 ⟨i.val - k, by omega⟩]
            have hge := hs2_ge ⟨i.val - k, by omega⟩
            have heq_i : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rw [heq_i] at hge
            dsimp only [s2]
            rw [heq_i]
            omega
        · -- Case 2: every proper prefix has positive slack; adjust `(s 0, s (n - 1))` and reverse.
          push Not at htight
          have hslack (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
              k * (k - 1) / 2 + 1 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩ := by
            have := hpre k (by omega)
            have := htight k hk1 hkn (by omega)
            omega
          have hs0_pos : 1 ≤ s ⟨0, by omega⟩ := by
            have h1 := hslack 1 le_rfl (by omega)
            rw [Fin.sum_univ_one] at h1
            exact h1
          let s' : Fin n → ℕ := fun i =>
            if i.val = 0 then s i - 1 else if i.val = n - 1 then s i + 1 else s i
          have hs'_mono : Monotone s' := fun a b hab => by
            have := hmono hab
            have := a.isLt
            have := b.isLt
            dsimp only [s']
            split_ifs <;> omega
          have hs'_tot : ∑ i : Fin n, s' i = n * (n - 1) / 2 := by
            have h0_in : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
            have hlast_in : (⟨n - 1, by omega⟩ : Fin n) ∈
                (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ hlast_in,
              ← htot, ← Finset.add_sum_erase _ s h0_in, ← Finset.add_sum_erase _ s hlast_in]
            have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
                ⟨n - 1, by omega⟩, s' i =
                ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
                  ⟨n - 1, by omega⟩, s i :=
              Finset.sum_congr rfl fun i hi => by
                rw [Finset.mem_erase, Finset.mem_erase] at hi
                simp only [s', show i.val ≠ 0 from fun h => hi.2.1 (Fin.ext h),
                  show i.val ≠ n - 1 from fun h => hi.1 (Fin.ext h), ↓reduceIte]
            rw [hrest]
            simp only [s', ↓reduceIte, show n - 1 ≠ 0 by omega]
            omega
          have hs'_pre (k : ℕ) (hk : k ≤ n) :
              k * (k - 1) / 2 ≤ ∑ i : Fin k, s' ⟨i.val, by omega⟩ := by
            by_cases hk0 : k = 0
            · subst hk0; simp
            by_cases hkn : k = n
            · have heq' : ∑ i : Fin k, s' ⟨i.val, by omega⟩ = ∑ i : Fin n, s' i :=
                Fintype.sum_equiv (finCongr hkn) _ _ fun _ => rfl
              rw [heq', hs'_tot, hkn]
            · have h0_in : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
              have hsum_s' : ∑ i : Fin k, s' ⟨i.val, by omega⟩ + 1 =
                  ∑ i : Fin k, s ⟨i.val, by omega⟩ := by
                rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ h0_in]
                have hrest : ∑ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
                    s' ⟨i.val, by omega⟩ =
                    ∑ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
                      s ⟨i.val, by omega⟩ :=
                  Finset.sum_congr rfl fun i hi => by
                    have hne0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                    have hilt := i.isLt
                    simp only [s', hne0, show i.val ≠ n - 1 by omega, ↓reduceIte]
                rw [hrest]
                simp only [s', ↓reduceIte]
                omega
              have := hslack k (by omega) (by omega)
              omega
          obtain ⟨T', hT', hsc'⟩ := ihm (m - 1) (by omega) s'
            (by simp only [s', ↓reduceIte]; omega) hs'_mono hs'_pre hs'_tot
          exact transfer_bool_score hn2 hs0_pos
            (hmono (Fin.le_def.mpr (by dsimp only; omega))) hT' hsc'

/-- **Landau's score-sequence theorem** (Landau 1953; exact locators not verified offline): a
nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament (`IsTournament`)
iff its prefix sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at
`k = n`. -/
theorem landau_score_sequence_iff {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Prop, IsTournament T ∧
        ∀ i : Fin n, Set.ncard {j : Fin n | T i j} = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  classical
  rw [← landau_score_sequence_iff_bool hmono]
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun u v => decide (T u v), ⟨fun v => decide_eq_false (hT.irrefl v),
      fun u v huv => ?_⟩, fun i => ?_⟩
    · by_cases h : T u v
      · have hnv : ¬ T v u := (hT.complete u v huv).mp h
        simp only [decide_eq_true_eq.mpr h, decide_eq_false hnv, Bool.not_false]
      · have hv : T v u := (hT.complete v u huv.symm).mpr h
        simp only [decide_eq_false h, decide_eq_true_eq.mpr hv, Bool.not_true]
    · rw [← hscore i, ← tourOutScore_eq_ncard T i]
      unfold boolTourOutScore tourOutScore
      congr 1
  · rintro ⟨Tb, hTb, hscore⟩
    let T : Fin n → Fin n → Prop := fun u v => Tb u v = true
    have hT : IsTournament T := by
      refine ⟨fun v h => ?_, fun u v huv => ?_⟩
      · dsimp only [T] at h
        rw [hTb.left v] at h
        cases h
      · have hcomp := hTb.right u v huv
        dsimp only [T]
        cases hvu : Tb v u
        · simp only [hvu, Bool.not_false] at hcomp
          simp only [hcomp, Bool.false_eq_true, not_false_eq_true]
        · simp only [hvu, Bool.not_true] at hcomp
          simp only [hcomp, Bool.false_eq_true, not_true_eq_false]
    refine ⟨T, hT, fun i => ?_⟩
    rw [← tourOutScore_eq_ncard T i]
    exact hscore i

end LandauScore

end Cslib.Combinatorics.HamiltonianAndGallai
