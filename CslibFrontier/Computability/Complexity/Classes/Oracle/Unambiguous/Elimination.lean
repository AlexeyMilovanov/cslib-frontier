/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TargetStep
public import CslibFrontier.Computability.DecisionTree.Basic
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.GroupBounds
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.SimultaneousRestriction

/-!
# Alternating trees cannot compute the masked target

Given an alternating prefix of `k` blocks and one depth-bounded tree per quantified word,
remove the last block and one target block by a single-layer application of the simultaneous
restriction lemma (`d = 0`, `w = m`). The last remaining universal target has more surviving
inputs than a single path can read.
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

private abbrev matrixVal {R : Type} (W : R → Type) : R ⊕ Empty → Type
  | .inl i => W i
  | .inr p => p.elim

private noncomputable instance {R : Type} (W : R → Type) [∀ i, Fintype (W i)]
    (q : R ⊕ Empty) : Fintype (matrixVal W q) :=
  match q with
  | .inl i => inferInstanceAs (Fintype (W i))
  | .inr p => p.elim

private instance {R : Type} (W : R → Type) [∀ i, Nonempty (W i)]
    (q : R ⊕ Empty) : Nonempty (matrixVal W q) :=
  match q with
  | .inl i => inferInstanceAs (Nonempty (W i))
  | .inr p => p.elim

open Classical in
/-- A single decision tree of depth `≤ m` evaluated on `writeMatrix f (matrixBits X D)`
yields a term of width `≤ m` certifying its output. -/
private theorem exists_term_of_tree {R : Type} {W : R → Type}
    (f : (Σ i, W i) → List Bool) (hf : Function.Injective f)
    (t : DecisionTree (List Bool) Bool) (X : ∀ a : R ⊕ Empty, matrixVal W a)
    (D : Finset R) :
    ∃ τ : Term (matrixVal W), #τ.pos + #τ.neg ≤ t.depth ∧
      τ.Holds X (fun a => match a with | .inl i => decide (i ∉ D) | .inr p => p.elim) ∧
      ∀ Z D', τ.Holds Z (fun a => match a with | .inl i => decide (i ∉ D') | .inr p => p.elim) →
        t.eval (writeMatrix f (matrixBits (fun i => Z (.inl i)) D')) =
        t.eval (writeMatrix f (matrixBits (fun i => X (.inl i)) D)) := by
  induction t with
  | leaf b =>
    exact ⟨⟨∅, ∅⟩, by simp, by simp [Term.Holds], fun _ _ _ => rfl⟩
  | node w t₀ t₁ ih₀ ih₁ =>
    by_cases hrange : ∃ p : Σ i, W i, f p = w
    · obtain ⟨p, rfl⟩ := hrange
      by_cases hp : p.1 ∉ D ∧ X (.inl p.1) = p.2
      · obtain ⟨τ, hw, hh, heval⟩ := ih₁
        let q : Σ a : R ⊕ Empty, matrixVal W a := ⟨.inl p.1, p.2⟩
        refine ⟨⟨insert q τ.pos, τ.neg⟩, ?_, ?_, ?_⟩
        · have := card_insert_le q τ.pos
          simp only [DecisionTree.depth]; omega
        · exact ⟨fun r hr => by
            rcases mem_insert.mp hr with rfl | hr'
            · exact ⟨decide_eq_true hp.1, hp.2⟩
            · exact hh.1 r hr', hh.2⟩
        · intro Z D' hZ
          have hZ1 := hZ.1 q (mem_insert_self q _)
          have hZ' : τ.Holds Z (fun a => match a with
              | .inl i => decide (i ∉ D') | .inr p => p.elim) :=
            ⟨fun r hr => hZ.1 r (mem_insert_of_mem hr), hZ.2⟩
          have hbitZ : writeMatrix f (matrixBits (fun i => Z (.inl i)) D') (f p) = true := by
            rw [writeMatrix_apply hf, matrixBits, decide_eq_true_iff]
            exact ⟨of_decide_eq_true hZ1.1, hZ1.2⟩
          have hbitX : writeMatrix f (matrixBits (fun i => X (.inl i)) D) (f p) = true := by
            rw [writeMatrix_apply hf, matrixBits, decide_eq_true_iff]
            exact hp
          simp only [DecisionTree.eval, hbitZ, hbitX, Bool.cond_true]
          exact heval Z D' hZ'
      · obtain ⟨τ, hw, hh, heval⟩ := ih₀
        let q : Σ a : R ⊕ Empty, matrixVal W a := ⟨.inl p.1, p.2⟩
        refine ⟨⟨τ.pos, insert q τ.neg⟩, ?_, ?_, ?_⟩
        · have := card_insert_le q τ.neg
          simp only [DecisionTree.depth]; omega
        · exact ⟨hh.1, fun r hr => by
            rcases mem_insert.mp hr with rfl | hr'
            · rintro ⟨h1, h2⟩; exact hp ⟨of_decide_eq_true h1, h2⟩
            · exact hh.2 r hr'⟩
        · intro Z D' hZ
          have hZ2 := hZ.2 q (mem_insert_self q _)
          have hZ' : τ.Holds Z (fun a => match a with
              | .inl i => decide (i ∉ D') | .inr p => p.elim) :=
            ⟨hZ.1, fun r hr => hZ.2 r (mem_insert_of_mem hr)⟩
          have hbitZ : writeMatrix f (matrixBits (fun i => Z (.inl i)) D') (f p) = false := by
            rw [writeMatrix_apply hf, matrixBits, decide_eq_false_iff_not]
            rintro ⟨h1, h2⟩; exact hZ2 ⟨decide_eq_true h1, h2⟩
          have hbitX : writeMatrix f (matrixBits (fun i => X (.inl i)) D) (f p) = false := by
            rw [writeMatrix_apply hf, matrixBits, decide_eq_false_iff_not]
            exact hp
          simp only [DecisionTree.eval, hbitZ, hbitX, Bool.cond_false]
          exact heval Z D' hZ'
    · obtain ⟨τ, hw, hh, heval⟩ := ih₀
      have hfalse (Y : ∀ i, W i) (E : Finset R) : writeMatrix f (matrixBits Y E) w = false :=
        Function.extend_apply' _ _ _ hrange
      refine ⟨τ, hw.trans ((le_max_left _ _).trans (Nat.le_succ _)), hh, fun Z D' hZ => ?_⟩
      rw [DecisionTree.eval, DecisionTree.eval, hfalse, hfalse, Bool.cond_false, Bool.cond_false]
      exact heval Z D' hZ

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

/-- Lift depth-`m` decision trees on `Rows a` for every prefix in `wordsOfLength ns.sum`
to trees on `List Bool` with restored polarity, certifying `Alternation true (ns ++ [c])`. -/
theorem exists_lifted_trees {a c m : ℕ} (ns : List ℕ)
    (P : (List Bool → Bool) → List Bool → Prop)
    (htrees : ∀ g : ↥(wordsOfLength ns.sum), ∃ q : DecisionTree (Rows a) Bool, q.depth ≤ m ∧
      ∀ y : List Bool → Bool, q.eval (y ∘ Subtype.val) = true ↔
        ∃ z : Rows c, P y (g.val ++ z.val) ↔ lastGate true ns.length = true) :
    ∃ u : List Bool → DecisionTree (List Bool) Bool,
      (∀ i ∈ wordsOfLength ns.sum, (u i).depth ≤ m) ∧
      ∀ y : List Bool → Bool, Alternation true (ns ++ [c]) (P y) ↔ treeGame ns u y := by
  classical
  have : Nonempty (DecisionTree (Rows a) Bool) := ⟨.leaf false⟩
  choose! q hqd hqc using htrees
  let u (i : List Bool) : DecisionTree (List Bool) Bool :=
    if hi : i ∈ wordsOfLength ns.sum then (q ⟨i, hi⟩).mapQueries Subtype.val else .leaf false
  refine ⟨restore ns u, fun i hi => ?_, fun y => treeGame_iff ns c (P y) u y fun i hi => ?_⟩
  · simp only [restore, u, hi, ↓reduceDIte, DecisionTree.depth_map, DecisionTree.depth_mapQueries]
    exact hqd ⟨i, hi⟩
  · simp only [u, hi, ↓reduceDIte, DecisionTree.eval_mapQueries]
    exact hqc ⟨i, hi⟩ y

variable {l m : ℕ}

private theorem matrix_step (k : ℕ) (ns : List ℕ) (c : ℕ)
    (hm : 4 ≤ m) (hfit : 2 * m ^ 10 ≤ 2 ^ l)
    (hsum : (lengths (k + 1) (2 * l)).sum + 1 ≤ m) (hn : (ns ++ [c]).sum + 1 ≤ m)
    (S : Finset (List Bool)) (hS : Dense S (before (k + 1) (2 * l)) (4 ^ (k + 1) * (2 * l)) l)
    (ts : List Bool → DecisionTree (List Bool) Bool)
    (ht : ∀ i ∈ wordsOfLength (ns ++ [c]).sum, (ts i).depth ≤ m)
    (h : ∀ x, masked (k + 1) (2 * l) S x ↔ treeGame (ns ++ [c]) ts x) :
    ∃ (S' : Finset (List Bool)) (u : List Bool → DecisionTree (List Bool) Bool),
      Dense S' (before k (2 * l)) (4 ^ k * (2 * l)) l ∧
      (∀ i ∈ wordsOfLength ns.sum, (u i).depth ≤ m) ∧
      ∀ x, masked k (2 * l) S' x ↔ treeGame ns u x := by
  classical
  let a := (lengths k (2 * l)).sum
  let r := 4 ^ (k + 1) * (2 * l)
  let e := before k (2 * l)
  let s := 4 ^ k * (2 * l)
  have he : e + s = a := before_add k _
  have hgap : a + 2 * l ≤ r := before_gap (k + 1) l
  have hls : l ≤ s := le_trans (by omega : l ≤ 2 * l) (Nat.le_mul_of_pos_left _ (by positivity))
  have hd : Dense S a r l := hS
  let W : Rows a → Type := fun i => Columns S r i
  have : ∀ i, Nonempty (W i) := hd.nonempty
  let Top := ↥(wordsOfLength ns.sum)
  let f := layout S a r
  let b := lastGate true ns.length
  let : Fintype (Term (matrixVal W)) :=
    Fintype.ofInjective (fun t : Term (matrixVal W) => (t.pos, t.neg)) (by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simpa using h)
  let test (g : Top) (X : ∀ q, matrixVal W q) (D : Finset (Rows a)) : Bool :=
    decide (∃ z : Rows c, (ts (g.val ++ z.val)).eval
      (writeMatrix f (matrixBits (fun i => X (.inl i)) D)) = b)
  let topTerms (g : Top) : Finset (Term (matrixVal W)) :=
    univ.filter fun τ : Term (matrixVal W) => #τ.pos + #τ.neg ≤ m ∧
      ∀ X D, τ.Holds X (fun q => match q with | .inl i => decide (i ∉ D) | .inr p => p.elim) →
        test g X D = true
  let M : Model (Rows a) Empty Top (matrixVal W) 0 m :=
    { layer := Empty.elim
      terms := Sum.elim Empty.elim topTerms
      width_le := by
        rintro (p | g) τ hτ
        · exact p.elim
        · exact (mem_filter.mp hτ).2.1
      layered := fun p => p.elim }
  have hM_eval (X : ∀ q, matrixVal W q) (D : Finset (Rows a)) (g : Top) :
      M.evalTest X D (.inr g) = test g X D := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [M.evalTest_eq_true_iff]
    constructor
    · rintro ⟨τ, hτ, hh⟩
      exact (mem_filter.mp hτ).2.2 X D (hh.of_agree fun
        | .inl i, _ => by simp [M.enabled_inl]
        | .inr p, _ => p.elim)
    · intro hacc
      obtain ⟨z, hz⟩ := of_decide_eq_true hacc
      have hmem : g.val ++ z.val ∈ wordsOfLength (ns ++ [c]).sum :=
        mem_wordsOfLength.mpr (by rw [List.length_append, mem_wordsOfLength.mp g.property,
          mem_wordsOfLength.mp z.property, List.sum_append, List.sum_singleton])
      obtain ⟨τ, hτw, hτh, hτeval⟩ :=
        exists_term_of_tree f (layout_injective S a r) (ts (g.val ++ z.val)) X D
      exact ⟨τ, mem_filter.mpr ⟨mem_univ _, hτw.trans (ht _ hmem), fun Z D' hZ =>
        decide_eq_true ⟨z, (hτeval Z D' (hZ.of_agree fun
          | .inl _, _ => by simp
          | .inr p, _ => p.elim)).trans hz⟩⟩,
        hτh.of_agree fun
          | .inl i, _ => by simp [M.enabled_inl]
          | .inr p, _ => p.elim⟩
  have hsize : Fintype.card (Rows a) + Fintype.card Empty + Fintype.card Top ≤ 2 ^ m := by
    have hle : ∀ n, n + 1 ≤ m → Fintype.card ↥(wordsOfLength n) ≤ 2 ^ (m - 1) := fun n hnm => by
      rw [Fintype.card_coe, card_wordsOfLength]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have ha_le : a + 1 ≤ m := by
      rw [lengths_succ, List.sum_append, List.sum_singleton] at hsum
      omega
    have hns_le : ns.sum + 1 ≤ m := by
      rw [List.sum_append] at hn
      omega
    have h1 : Fintype.card (Rows a) ≤ 2 ^ (m - 1) := hle a ha_le
    have h2 : Fintype.card Top ≤ 2 ^ (m - 1) := hle ns.sum hns_le
    have hpow : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
      rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [Fintype.card_empty, add_zero]
    omega
  have hsmall : ∑ q : Rows a ⊕ Empty, (Fintype.card (matrixVal W q) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 6)⁻¹ := by
    rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := Empty), add_zero]
    have hr := hd.reciprocal (t := 1) hgap hm le_rfl (by simpa using hfit)
    exact hr.trans (div_le_self (by positivity) (by norm_num))
  obtain ⟨X, U, hUgroup, hUtrees⟩ :=
    M.exists_simultaneous_restriction hm (by simp [widthSum]) hsize hsmall
      (wordsOfLength e) (fun w => group w s) group_pairwiseDisjoint
  obtain ⟨u, hudepth, hueval⟩ := exists_lifted_trees (c := c) ns
    (fun y w => (ts w).eval (writeMatrix f (matrixBits (fun i => X (.inl i))
      (U.filter fun j => y j.val))) = true) fun g => by
    obtain ⟨q, hqd, hqc⟩ := hUtrees (.inr g)
    refine ⟨q, hqd, fun y => ?_⟩
    rw [hqc (y ∘ Subtype.val)]
    dsimp only
    rw [hM_eval X _ g]
    simp only [test, b, decide_eq_true_iff]
    exact exists_congr fun z => Bool.eq_iff_iff
  exact ⟨U.image Subtype.val, u,
    dense_of_div (t := 1) he hls (by omega : 1 ≤ m) (by simpa using hfit) U
      (by simpa using hUgroup), hudepth, fun y =>
    (masked_step k (2 * l) S (fun i => X (.inl i)) U y).symm.trans ((h _).trans (hueval y))⟩

/-- For any depth-`m` trees under `ns.length` alternating blocks there is an assignment
on the surviving leaves on which the universally starting target disagrees. -/
theorem exists_tree_disagreement (ns : List ℕ) (hm : 4 ≤ m) (hfit : 2 * m ^ 10 ≤ 2 ^ l)
    (hsum : (lengths ns.length (2 * l)).sum + 1 ≤ m) (hn : ns.sum + 1 ≤ m)
    (S : Finset (List Bool)) (hS : Dense S (before ns.length (2 * l)) (4 ^ ns.length * (2 * l)) l)
    (ts : List Bool → DecisionTree (List Bool) Bool)
    (ht : ∀ i ∈ wordsOfLength ns.sum, (ts i).depth ≤ m) :
    ∃ x, ¬(masked ns.length (2 * l) S x ↔ treeGame ns ts x) := by
  by_contra! h
  induction ns using List.reverseRecOn generalizing S ts with
  | nil =>
    have hml : m < 2 ^ l := by
      have := Nat.le_self_pow (by decide : 10 ≠ 0) m
      omega
    refine base_case hml S ?_ (ts []) (ht [] (mem_wordsOfLength.mpr rfl)) ?_
    · simpa only [List.length_nil, pow_zero, one_mul, before] using hS
    simpa only [List.length_nil, treeGame, alternation_nil] using h
  | append_singleton ns c ih =>
    simp only [List.length_append, List.length_singleton] at hS hsum h
    obtain ⟨S', u, hs, hu, he⟩ := matrix_step ns.length ns c hm hfit hsum hn S hS ts ht h
    rw [lengths_succ, List.sum_append] at hsum
    rw [List.sum_append] at hn
    exact ih (by omega) (by omega) S' hs u hu he

end Cslib.Complexity.PasswordOracle
