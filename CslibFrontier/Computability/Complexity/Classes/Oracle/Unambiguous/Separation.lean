/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Elimination
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.GroupBounds
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.RankCounts
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.SimultaneousRestriction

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
    (ns : List ℕ) (c l n u m d : ℕ) (hl : 2 ≤ l)
    (hn : (lengths (ns.length + 1) (2 * l)).sum + 1 = n) (hnu : n ≤ u)
    (hum : u + 2 ≤ m) (hw : widthSum u d ≤ m) (hmax : m ≤ 2 ^ n)
    (hd : u < n ^ (2 ^ d)) (hns : (ns ++ [c]).sum ≤ u)
    (hclock : M.clock (2 * (2 * l) + 1 + (ns ++ [c]).sum) ≤ u)
    (hfit : 2 * m ^ (10 * (d + 1)) ≤ 2 ^ l)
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
  let Top := ↥(wordsOfLength ns.sum)
  let test (g : Top) (X : Choices W n u) (Y : Finset (Rows a)) : Bool :=
    decide (∃ z : Rows c, runBit B f pol M (encProd encBits encBits (x, g.val ++ z.val)) X Y =
      lastGate true ns.length)
  have he : e + s = a := before_add k _
  have hls : l ≤ s := by
    have : 2 * l ≤ s := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hgap : a + 2 * l ≤ r := before_gap (k + 1) l
  have ha : a + r + 1 = n := by
    rw [lengths_succ, List.sum_append, List.sum_singleton] at hn
    exact hn
  have hb : 2 * l ≤ a := (widths_sum_bounds k (2 * l)).1
  have hn4 : 4 ≤ n := by omega
  have hm4 : 4 ≤ m := by omega
  have hpath (g : Top) : HasPath B f pol (test g) := by
    intro X Y hy
    obtain ⟨z, hz⟩ := of_decide_eq_true hy
    refine ⟨M, encProd encBits encBits (x, g.val ++ z.val), ?_,
      fun Z D heq => decide_eq_true ⟨z, heq.trans hz⟩⟩
    rw [length_encProd, encBits_apply, encBits_apply, hx, List.length_append,
      mem_wordsOfLength.mp g.property, mem_wordsOfLength.mp z.property]
    simpa only [List.sum_append, List.sum_singleton] using hclock
  have hS : Dense S a r l := dense_wordsOfLength _ _ _
  have : ∀ i, Nonempty (W i) := hS.nonempty
  obtain ⟨Mod, _, hMod_eval⟩ :=
    exists_stage_model B f pol (layout_injective _ _ _) hd test hpath
  have hsize : Fintype.card (Rows a) + Fintype.card (Instance n u) + Fintype.card Top ≤ 2 ^ m := by
    have h1 : Fintype.card (Rows a) ≤ 2 ^ u := by
      rw [Fintype.card_coe, card_wordsOfLength]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : Fintype.card (Instance n u) ≤ 2 ^ (u + 1) := card_instance_le n u
    have h3 : Fintype.card Top ≤ 2 ^ u := by
      rw [Fintype.card_coe, card_wordsOfLength]
      rw [List.sum_append] at hns
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 ^ u + 2 ^ (u + 1) + 2 ^ u = 2 ^ (u + 2) := by
      rw [pow_succ, pow_succ, pow_succ]
      omega
    have h5 : 2 ^ (u + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hum
    omega
  have hrow := hS.reciprocal (t := d + 1) hgap hm4 (Nat.succ_pos d) hfit
  have hsmall := value_reciprocal_sum_le (u := u) W hn4 (by omega) hmax hrow
  obtain ⟨X, U, hUgroup, hUtrees⟩ :=
    Mod.exists_simultaneous_restriction hm4 hw hsize hsmall
      (wordsOfLength e) (fun w => group w s) group_pairwiseDisjoint
  obtain ⟨uTree, hdepth, hueval⟩ := exists_lifted_trees (c := c) ns
    (fun y w => runBit B f pol M (encProd encBits encBits (x, w)) X
      (U.filter fun i => y i.val) = true) fun g => by
    obtain ⟨q, hqd, hqc⟩ := hUtrees (.inr g)
    refine ⟨q, hqd, fun y => ?_⟩
    rw [hqc (y ∘ Subtype.val)]
    dsimp only
    rw [hMod_eval X _ g]
    simp only [test, decide_eq_true_iff]
    exact exists_congr fun z => Bool.eq_iff_iff
  have hfit' : 2 * m ^ 10 ≤ 2 ^ l := by
    have hle : m ^ 10 ≤ m ^ (10 * (d + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right 10 (Nat.succ_pos d))
    exact (Nat.mul_le_mul_left 2 hle).trans hfit
  have hns' : ns.sum + 1 ≤ m := by rw [List.sum_append] at hns; omega
  obtain ⟨y, hy⟩ := exists_tree_disagreement ns hm4 hfit' (by change a + 1 ≤ m; omega) hns'
    _ (dense_of_div he hls (by omega) hfit U hUgroup) _ hdepth
  let D := U.filter fun i => y i.val
  refine ⟨stage B f pol X D, fun i h => stage_lt _ _ _ _ _ h, fun h => hy ?_⟩
  exact (stage_target B k _ hn X U y x hx).symm.trans (h.trans (hueval y))

/-- Any clocked candidate with at least one quantifier block fails above any fixed
prefix of choices. The target starts universally and has one more block. -/
private theorem finite_extension (M : ClockedOracleMachine) (ps : List (Polynomial ℕ))
    (hp : ps ≠ []) (B : ℕ → Block) (old : ℕ) :
    ∃ (C : ℕ → Block) (x : List Bool), (∀ i ≤ old, C i = B i) ∧
      ¬(x ∈ target (oracle C) ps.length ↔ candidate (oracle C) M ps x) := by
  obtain ⟨l, u, m, d, hl, ho, hnu, hum, hw, hmax, hd, hns, hclock, hfit⟩ :=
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
  obtain ⟨C, hC, h⟩ := finite_at_lengths M B ns c l n u m d hl hlen' hnu hum hw hmax hd hns
    hclock hfit x hx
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
