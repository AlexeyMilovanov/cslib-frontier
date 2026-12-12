/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Bands
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Elimination
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.GroupBounds

/-!
# An oracle with unambiguous NP and an infinite polynomial hierarchy

All lengths, free bits and passwords are chosen for one oracle. Each clocked candidate
with a nonempty alternating prefix fails on some input. The password construction
makes every NP verifier unambiguous for every choice of the free bits and passwords.

## Main results

* `Cslib.Complexity.PasswordOracle.exists_oracle_up_eq_np_infinite_ph` establishes the
  simultaneous equality and separation in the library's relativized classes.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset HiddenValues BitString Turing.MultiTapeTM Polynomial

private theorem finite_at_lengths (M : ClockedOracleMachine) (B : ℕ → Block)
    (ns : List ℕ) (c l n m d : ℕ) (hl : 2 ≤ l)
    (hn : (lengths (ns.length + 1) (2 * l)).sum + 1 = n) (hnm : n ≤ m)
    (hmax : m ≤ 2 ^ n) (hd : m ≤ n ^ (2 ^ d)) (hns : (ns ++ [c]).sum ≤ m)
    (hclock : M.clock (2 * (2 * l) + 1 + (ns ++ [c]).sum) ≤ m)
    (hfit : 16 * (m ^ 60) ^ (d + 1) ≤ 2 ^ l) (herr : 4 * (d + 1) ≤ 2 ^ m)
    (x : List Bool) (hx : x.length = 2 * l) :
    ∃ C : ℕ → Block, (∀ i < n, C i = B i) ∧
      ¬(x ∈ target (oracle C) (ns.length + 1) ↔
        Alternation true (ns ++ [c]) fun w => OracleComp.interpret (m := Id)
          (languageOracle (oracle C)) (M.accept (encProd encBits encBits (x, w))) = true) := by
  classical
  let k := ns.length
  let a := (lengths k (2 * l)).sum
  let r := 4 ^ (k + 1) * (2 * l)
  let e := before k (2 * l)
  let s := 4 ^ k * (2 * l)
  let S := wordsOfLength (a + r)
  let W := fun i : Rows a => Columns S r i
  let f := layout S a r
  let pol := lastGate false (k + 1)
  let O := fun (X : Choices W n m) Y => oracle (stage B f pol X Y)
  let test := fun (i : List Bool) (X : Choices W n m) (Y : Finset (Rows a)) =>
    decide (∃ z : Rows c, runBit O M (encProd encBits encBits (x, i ++ z.val)) X Y =
      lastGate true ns.length)
  have he : e + s = a := before_add k _
  have heg : e + l ≤ s := (Nat.add_le_add_left (by omega) _).trans (before_gap k l)
  have hgap : a + 2 * l ≤ r := before_gap (k + 1) l
  have ha : a + r + 1 = n := by
    rw [lengths_succ, List.sum_append, List.sum_singleton] at hn
    exact hn
  have hb : 2 * l ≤ a := (widths_sum_bounds k (2 * l)).1
  have hn4 : 4 ≤ n := by omega
  have hm := hn4.trans hnm
  have hR : Fintype.card (Rows a) ≤ 2 ^ m := by
    rw [Fintype.card_coe, card_wordsOfLength]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hns' : ns.sum ≤ m := by rw [List.sum_append] at hns; omega
  have hI : #(wordsOfLength ns.sum) ≤ 2 ^ (2 * m) := by
    rw [card_wordsOfLength]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpath (i) (hi : i ∈ wordsOfLength ns.sum) : HasPath O (test i) m := by
    intro X Y hy
    obtain ⟨z, hz⟩ := of_decide_eq_true hy
    refine ⟨M, encProd encBits encBits (x, i ++ z.val), ?_,
      fun Z D heq => decide_eq_true ⟨z, heq.trans hz⟩⟩
    rw [length_encProd, encBits_apply, encBits_apply, hx, List.length_append,
      mem_wordsOfLength.mp hi, mem_wordsOfLength.mp z.property]
    simpa only [List.sum_append, List.sum_singleton] using hclock
  have hS : Dense S a r l := dense_wordsOfLength _ _ _
  have : ∀ i, Nonempty (W i) := hS.nonempty
  obtain ⟨X, U, hu, ht⟩ := exists_stage_reduction B f pol (layout_injective _ _ _)
    (wordsOfLength ns.sum) test hpath hn4 hnm hmax hd hR hI (hS.reciprocal hgap hm hfit)
    (wordsOfLength e) (fun w => group w s) (group_nonempty he) (group_margin he heg hm hfit herr)
  have : Nonempty (DecisionTree (Rows a) Bool) := ⟨.leaf false⟩
  choose! ts ht heval using ht
  let u := fun i => (ts i).mapQueries Subtype.val
  have hdepth (i) (hi : i ∈ wordsOfLength ns.sum) : (restore ns u i).depth ≤ m := by
    simpa only [restore, u, DecisionTree.depth_map, DecisionTree.depth_mapQueries] using ht i hi
  have hfit' : 16 * m ^ 60 ≤ 2 ^ l :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero d) _)).trans hfit
  obtain ⟨y, hy⟩ := exists_tree_disagreement ns hm hfit' (by change a ≤ m; omega) hns'
    _ (dense_image he hm hfit U hu) _ hdepth
  let D := U.filter fun i => y i.val
  refine ⟨stage B f pol X D, fun i h => stage_lt _ _ _ _ _ h, fun h => hy ?_⟩
  refine (stage_target B k _ hn X U y x hx).symm.trans (h.trans (treeGame_iff ns c _ u y ?_))
  intro i hi
  rw [show (u i).eval y = test i X D by
    unfold u
    rw [DecisionTree.eval_mapQueries]
    exact heval i hi _]
  unfold test
  rw [decide_eq_true_iff]
  exact exists_congr fun z => Bool.eq_iff_iff

/-- Any clocked candidate with at least one quantifier block fails above any fixed
prefix of choices. The target starts universally and has one more block. -/
private theorem finite_extension (M : ClockedOracleMachine) (ps : List (Polynomial ℕ))
    (hp : ps ≠ []) (B : ℕ → Block) (old : ℕ) :
    ∃ (C : ℕ → Block) (x : List Bool), (∀ i ≤ old, C i = B i) ∧
      ¬(x ∈ target (oracle C) ps.length ↔ candidate (oracle C) M ps x) := by
  obtain ⟨l, m, d, hl, ho, hnm, hmax, hd, hns, hclock, hfit, herr⟩ :=
    exists_parameters M ps old
  let n := (lengths ps.length (2 * l)).sum + 1
  have hn : old < n := ho.trans_le ((widths_sum_bounds ps.length (2 * l)).1.trans
    (Nat.le_succ _))
  let x := List.replicate (2 * l) false
  have hx : x.length = 2 * l := List.length_replicate
  obtain ⟨ns, c, he⟩ : ∃ ns c, ps.map (fun p => p.eval (2 * l)) = ns ++ [c] := by
    cases ps using List.reverseRecOn with
    | nil => exact (hp rfl).elim
    | append_singleton ps p => exact ⟨_, _, by rw [List.map_append, List.map_singleton]⟩
  have hlen : ps.length = ns.length + 1 := by
    simpa only [List.length_map, List.length_append, List.length_singleton] using
      congrArg List.length he
  rw [he] at hns hclock
  have hlen' : (lengths (ns.length + 1) (2 * l)).sum + 1 = n := by rw [← hlen]
  obtain ⟨C, hC, h⟩ := finite_at_lengths M B ns c l n m d hl hlen' hnm hmax hd hns hclock
    hfit herr x hx
  refine ⟨C, x, fun i hi => hC i (hi.trans_lt hn), ?_⟩
  unfold candidate
  rw [hx, he, hlen]
  exact h

/-- There is a single oracle relative to which UP equals NP and every finite
existential level is strictly contained in the polynomial hierarchy. -/
theorem exists_oracle_up_eq_np_infinite_ph :
    ∃ A : Set (List Bool), UPWithOracle A encBits = NPWithOracle A encBits ∧
      ∀ k, SigmaPWithOracle A k encBits ⊂ PHWithOracle A encBits :=
  exists_of_finite_extensions finite_extension

end Cslib.Complexity.PasswordOracle
