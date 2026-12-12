/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TargetStep
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.GroupBounds

/-!
# Alternating trees cannot compute the masked target

Given an alternating prefix of `k` blocks and one depth-bounded tree per quantified word,
remove the last block and one target block by a common matrix restriction. The last
remaining universal target has more surviving inputs than a single path can read.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset HiddenValues BitString

/-- An alternating candidate with a decision tree at each leaf. -/
@[expose] def treeGame (ns : List ℕ) (ts : List Bool → DecisionTree (List Bool) Bool)
    (x : List Bool → Bool) : Prop :=
  Alternation true ns fun w => (ts w).eval x = true

/-- The tree testing for a decisive suffix has its answer inverted for universal blocks. -/
@[expose] def restore (ns : List ℕ) (ts : List Bool → DecisionTree (List Bool) Bool)
    (w : List Bool) : DecisionTree (List Bool) Bool :=
  (ts w).map fun out => out == lastGate true ns.length

theorem treeGame_iff (ns : List ℕ) (c : ℕ) (P : List Bool → Prop)
    (ts : List Bool → DecisionTree (List Bool) Bool) (x : List Bool → Bool)
    (h : ∀ i ∈ wordsOfLength ns.sum, (ts i).eval x = true ↔
      ∃ z : Rows c, P (i ++ z.val) ↔ lastGate true ns.length = true) :
    Alternation true (ns ++ [c]) P ↔ treeGame ns (restore ns ts) x := by
  rw [alternation_snoc]
  refine alternation_congr_of_length fun i hi => ?_
  have he := h i (mem_wordsOfLength.mpr hi)
  have he' : (ts i).eval x = true ↔ ∃ z : List Bool, z.length = c ∧
      (P (i ++ z) ↔ lastGate true ns.length = true) := by
    refine he.trans ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨z.val, mem_wordsOfLength.mp z.property, hz⟩
    rintro ⟨z, hz, hp⟩
    exact ⟨⟨z, mem_wordsOfLength.mpr hz⟩, hp⟩
  rw [← he', restore, DecisionTree.eval_map]
  cases (ts i).eval x <;> cases lastGate true ns.length <;> decide

private theorem base_case {l m : ℕ} (hm : m < 2 ^ l) (S : Finset (List Bool))
    (hS : Dense S 0 (2 * l) l) (t : DecisionTree (List Bool) Bool) (ht : t.depth ≤ m)
    (h : ∀ x, masked 0 (2 * l) S x ↔ t.eval x = true) : False := by
  have ha := hS [] (mem_wordsOfLength.mpr rfl)
  rw [show 2 ^ (2 * l) = 2 ^ l * 2 ^ l by rw [two_mul, pow_add]] at ha
  have hcard := hm.trans_le (le_of_mul_le_mul_left ha (by positivity))
  let z : List Bool → Bool := fun _ => false
  have hz : t.eval z = true := (h z).mp (by simp [masked, alternation_false_cons, z])
  apply hcard.not_ge
  refine le_trans (card_le_card ?_) ((t.card_queries_le_depth z).trans ht)
  intro w hw
  obtain ⟨hl, hs⟩ := mem_filter.mp hw
  by_contra hn
  let y (u : List Bool) := decide (u = w)
  have hy : t.eval y = true :=
    (t.eval_eq_of_forall_mem_queries (x := z) (y := y) fun i hi =>
      decide_eq_false (fun he : i = w => hn (he ▸ hi))).trans hz
  have hbad := (h y).mpr hy
  rw [masked, lengths_zero, alternation_false_cons] at hbad
  have hwS : w ∈ S := by simpa using hs
  simpa [hwS, y] using hbad w (mem_wordsOfLength.mp hl)

variable {l m : ℕ}

private theorem matrix_step (k : ℕ) (ns : List ℕ) (c : ℕ)
    (hm : 4 ≤ m) (hfit : 16 * (m ^ 60) ^ 1 ≤ 2 ^ l) (herr : 4 ≤ 2 ^ m)
    (hsum : (lengths (k + 1) (2 * l)).sum ≤ m) (hn : (ns ++ [c]).sum ≤ m)
    (S : Finset (List Bool)) (hS : Dense S (before (k + 1) (2 * l)) (4 ^ (k + 1) * (2 * l)) l)
    (ts : List Bool → DecisionTree (List Bool) Bool)
    (ht : ∀ i ∈ wordsOfLength (ns ++ [c]).sum, (ts i).depth ≤ m)
    (h : ∀ x, masked (k + 1) (2 * l) S x ↔ treeGame (ns ++ [c]) ts x) :
    ∃ (S' : Finset (List Bool)) (u : List Bool → DecisionTree (List Bool) Bool),
      Dense S' (before k (2 * l)) (4 ^ k*(2 * l)) l ∧
      (∀ i ∈ wordsOfLength ns.sum, (u i).depth ≤ m) ∧
      ∀ x, masked k (2 * l) S' x ↔ treeGame ns u x := by
  let a := (lengths k (2 * l)).sum
  let r := 4 ^ (k + 1) * (2 * l)
  let e := before k (2 * l)
  let s := 4 ^ k*(2 * l)
  have he : e + s = a := before_add k _
  have heg : e + l ≤ s := (Nat.add_le_add_left (by omega) _).trans (before_gap k l)
  have hgap : a + 2 * l ≤ r := before_gap (k + 1) l
  have hd : Dense S a r l := hS
  have : ∀ i : Rows a, Nonempty (Columns S r i) := hd.nonempty
  have hR : Fintype.card (Rows a) ≤ 2 ^ m := by
    rw [Fintype.card_coe, card_wordsOfLength]
    rw [lengths_succ, List.sum_append, List.sum_singleton] at hsum
    exact Nat.pow_le_pow_right (by omega) ((Nat.le_add_right _ _).trans hsum)
  have hI : #(wordsOfLength ns.sum) ≤ 2 ^ (2*m) := by
    rw [card_wordsOfLength]
    rw [List.sum_append] at hn
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hdepth (i) (hi : i ∈ wordsOfLength ns.sum) (z : Rows c) : (ts (i ++ z.val)).depth ≤ m :=
    ht _ (mem_wordsOfLength.mpr (by rw [List.length_append, mem_wordsOfLength.mp hi,
      mem_wordsOfLength.mp z.property, List.sum_append, List.sum_singleton]))
  have hmargin := group_margin (d := 0) he heg hm hfit herr
  simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at hmargin
  obtain ⟨X, U, u, hu, ht'⟩ := exists_matrix_reduction (layout S a r) Subtype.val
    (wordsOfLength ns.sum) (fun i (z : Rows c) => ts (i ++ z.val)) (lastGate true ns.length)
    true (wordsOfLength e) (fun w => group w s) hm hR hI
    (hd.reciprocal (d := 0) hgap hm hfit) hdepth (group_nonempty he) hmargin
  refine ⟨U.image Subtype.val, restore ns u, dense_image (d := 0) he hm hfit U
    (by simpa only [zero_add, pow_one] using hu), fun i hi => ?_, fun y => ?_⟩
  · simpa only [restore, DecisionTree.depth_map] using (ht' i hi).1
  refine (masked_step k _ S X U y).symm.trans ((h _).trans (treeGame_iff ns c _ u y ?_))
  intro i hi
  refine ((ht' i hi).2 y).trans (exists_congr fun z => ?_)
  exact Bool.eq_iff_iff

/-- For any depth-`m` trees under `ns.length` alternating blocks there is an assignment
on the surviving leaves on which the universally starting target disagrees. -/
theorem exists_tree_disagreement (ns : List ℕ) (hm : 4 ≤ m) (hfit : 16 * m ^ 60 ≤ 2 ^ l)
    (hsum : (lengths ns.length (2 * l)).sum ≤ m) (hn : ns.sum ≤ m)
    (S : Finset (List Bool)) (hS : Dense S (before ns.length (2 * l)) (4 ^ ns.length * (2 * l)) l)
    (ts : List Bool → DecisionTree (List Bool) Bool)
    (ht : ∀ i ∈ wordsOfLength ns.sum, (ts i).depth ≤ m) :
    ∃ x, ¬(masked ns.length (2 * l) S x ↔ treeGame ns ts x) := by
  by_contra! h
  induction ns using List.reverseRecOn generalizing S ts with
  | nil =>
    have hml : m < 2 ^ l := by
      have := Nat.le_self_pow (by decide : 60 ≠ 0) m
      omega
    refine base_case hml S ?_ (ts []) (ht [] (mem_wordsOfLength.mpr rfl)) ?_
    · simpa only [List.length_nil, pow_zero, one_mul, before] using hS
    simpa only [List.length_nil, treeGame, alternation_nil] using h
  | append_singleton ns c ih =>
    simp only [List.length_append, List.length_singleton] at hS hsum h
    obtain ⟨S', u, hs, hu, he⟩ := matrix_step ns.length ns c hm (by simpa using hfit)
      (hm.trans Nat.lt_two_pow_self.le) hsum hn S hS ts ht h
    rw [lengths_succ, List.sum_append] at hsum
    rw [List.sum_append] at hn
    exact ih ((Nat.le_add_right _ _).trans hsum) ((Nat.le_add_right _ _).trans hn) S' hs u hu he

end Cslib.Complexity.PasswordOracle
