/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.NatLog

/-!
# Counting De Morgan formulas by leaf size

After normalization, a formula with `L` leaves has `2 * L - 1` postfix tokens.
Each token is an AND or OR, a signed input, or padding. An operator with fewer than two
arguments on the stack pushes its unit (`true` for AND, `false` for OR), so one token also
encodes each constant. Evaluating these words covers all functions of the corresponding
leaf budget, for every budget `s ≥ 1`.

## Main results

* `Cslib.Circuits.Boolean.card_formulaSize_le`: cardinality bound `(2 * b + 3) ^ (2 * s)` on
  `b`-bit Boolean functions of formula leaf size at most `s ≥ 1`. At `s = 0` both constants
  have leaf size `0`, so the bound `1` fails.
* `Cslib.Circuits.Boolean.exists_hard_function_formulaSize_log`: some function on `b` bits
  requires at least `2 ^ b / (2 * (Nat.log 2 b + 3))` leaves for all sufficiently large `b`.

## References

* [Jukna2012, §1.4] for direct counting of De Morgan formulas by their leaves.
-/

public section

namespace Cslib.Circuits.Boolean

open Formula Filter

private abbrev FormulaToken (b : ℕ) := Option (Bool ⊕ (Fin b × Bool))

private def evalToken {b : ℕ} (x : BitString b) (stack : List Bool) :
    FormulaToken b → List Bool
  | none => stack
  | some (.inr (i, neg)) => (x i ^^ neg) :: stack
  | some (.inl op) =>
      match stack with
      | right :: left :: tail => (if op then left && right else left || right) :: tail
      | _ => op :: stack

private theorem exists_postfix {b : ℕ} {F : Formula signature b}
    (hnnf : F.IsNNF) (hfree : F.IsConstantFree) :
    ∃ word : List (FormulaToken b), word.length + 1 = 2 * F.leafSize ∧
      ∀ x stack, word.foldl (evalToken x) stack = F.eval interpretation x :: stack := by
  induction hnnf with
  | input i =>
    exact ⟨[some (.inr (i, false))], by simp, fun x stack => by simp [evalToken]⟩
  | not_input i =>
    refine ⟨[some (.inr (i, true))], by simp, fun x stack => ?_⟩
    simp [evalToken]
  | const _ => exact hfree.elim
  | and _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hl₁, he₁⟩ := ih₁ hfree.1
    obtain ⟨w₂, hl₂, he₂⟩ := ih₂ hfree.2
    refine ⟨w₁ ++ w₂ ++ [some (.inl true)], ?_, fun x stack => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, leafSize_and]
      omega
    · simp [List.foldl_append, he₁, he₂, evalToken]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hl₁, he₁⟩ := ih₁ hfree.1
    obtain ⟨w₂, hl₂, he₂⟩ := ih₂ hfree.2
    refine ⟨w₁ ++ w₂ ++ [some (.inl false)], ?_, fun x stack => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, leafSize_or]
      omega
    · simp [List.foldl_append, he₁, he₂, evalToken]

/-- A function of leaf size at most one is a constant or a signed input, so one token
encodes it. -/
private theorem exists_token_of_leafSize_le_one {b : ℕ} {F : Formula signature b}
    (hF : F.leafSize ≤ 1) :
    ∃ t : FormulaToken b, ∀ x, (evalToken x [] t).headD false = F.eval interpretation x := by
  have hconst (c : Bool) (h : ∀ x, F.eval interpretation x = c) :
      ∃ t : FormulaToken b, ∀ x, (evalToken x [] t).headD false = F.eval interpretation x :=
    ⟨some (.inl c), fun x => by simp [evalToken, h]⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF with h0 | h1
  · exact hconst _ fun x => eval_eq_of_leafSize_eq_zero h0 interpretation x fun _ => false
  obtain ⟨i, hi⟩ := exists_dependsOn_eval_of_leafSize_eq_one h1 interpretation
  have he (x : BitString b) : F.eval interpretation x = F.eval interpretation fun _ => x i :=
    hi fun j hj => (Set.mem_singleton_iff.mp hj).symm ▸ rfl
  by_cases hc : F.eval interpretation (fun _ => true) = F.eval interpretation fun _ => false
  · exact hconst (F.eval interpretation fun _ => false) fun x => by
      rw [he x]; cases x i <;> simp [hc]
  refine ⟨some (.inr (i, F.eval interpretation fun _ => false)), fun x => ?_⟩
  simp only [evalToken, List.headD_cons]
  rw [he x]
  revert hc
  cases x i <;> cases F.eval interpretation (fun _ => true) <;>
    cases F.eval interpretation (fun _ => false) <;> simp

private def evalFormulaWord {b k : ℕ} (code : Fin k → FormulaToken b) : BooleanFunction b :=
  fun x => ((List.ofFn code).foldl (evalToken x) []).headD false

/-- Count functions of leaf size at most `s` by padded postfix words for normalized formulas. -/
theorem card_formulaSize_le (b s : ℕ) (hs : 1 ≤ s) :
    (Finset.univ.filter fun f : BooleanFunction b => formulaSize f ≤ s).card ≤
      (2 * b + 3) ^ (2 * s) := by
  classical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine (Finset.card_le_univ _).trans ?_
    simp only [BooleanFunction, Fintype.card_fun, Fintype.card_bool, mul_zero, zero_add]
    exact Nat.le_self_pow (by omega) 3 |>.trans' (by decide)
  let eval := evalFormulaWord (b := b) (k := 2 * s)
  have hsub : (Finset.univ.filter fun f : BooleanFunction b => formulaSize f ≤ s) ⊆
      Finset.univ.image eval := by
    intro f hf
    obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
    have hfs : F.leafSize ≤ s := hsize.le.trans (Finset.mem_filter.mp hf).2
    obtain ⟨w, hwle, hstack⟩ : ∃ w : List (FormulaToken b), w.length ≤ 2 * s ∧
        ∀ x, (w.foldl (evalToken x) []).headD false = F.eval interpretation x := by
      by_cases h1 : F.leafSize ≤ 1
      · obtain ⟨t, ht⟩ := exists_token_of_leafSize_le_one h1
        exact ⟨[t], by simp only [List.length_singleton]; omega, fun x => by simpa using ht x⟩
      obtain ⟨G, hfree, hnnf, heval, hle⟩ := exists_constantFree_isNNF_leafSize_le hb F
      obtain ⟨w, hw, hstack⟩ := exists_postfix hnnf hfree
      have hg : G.leafSize ≤ s := hle.trans (max_le (by omega) hfs)
      exact ⟨w, by omega, fun x => by simp [hstack, heval]⟩
    let padded := w ++ List.replicate (2 * s - w.length) (none : FormulaToken b)
    have hlen : padded.length = 2 * s := by
      simp only [padded, List.length_append, List.length_replicate]
      omega
    let code : Fin (2 * s) → FormulaToken b := fun i =>
      padded[i]'(hlen.symm ▸ i.isLt)
    have hcode : List.ofFn code = padded := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i hi _
        simp [code, List.getElem_ofFn]
    refine Finset.mem_image.mpr ⟨code, Finset.mem_univ _, funext fun x => ?_⟩
    have hpad (k : ℕ) (stack : List Bool) :
        (List.replicate k (none : FormulaToken b)).foldl (evalToken x) stack = stack := by
      induction k with
      | zero => rfl
      | succ k ih => simpa only [List.replicate_succ, List.foldl_cons, evalToken] using ih
    simpa only [eval, evalFormulaWord, hcode, padded, List.foldl_append, hpad, hstack] using hF x
  calc
    _ ≤ (Finset.univ.image eval).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Fin (2 * s) → FormulaToken b) :=
      Finset.card_image_le.trans_eq Finset.card_univ
    _ = _ := by
      simp only [FormulaToken, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
        Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
      congr 1
      omega

/-- Direct formula counting gives a hard truth table of leaf size
`Ω(2^b / log b)` for every sufficiently large `b`. -/
theorem exists_hard_function_formulaSize_log :
    ∃ B : ℕ, ∀ b ≥ B, ∃ f : BooleanFunction b,
      2 ^ b ≤ 2 * (Nat.log 2 b + 3) * formulaSize f := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow 16 1 (by decide : 1 < 2))
  refine ⟨max B 1, fun b hb => ?_⟩
  have hb₁ : 1 ≤ b := (le_max_right B 1).trans hb
  have hlarge : 16 * (b + 1) ≤ 2 ^ b := by
    simpa only [pow_one] using hB b ((le_max_left B 1).trans hb)
  let d := Nat.log 2 b + 3
  let k := 2 * d
  let s := (2 ^ b - 1) / k
  have hk : 0 < k := by dsimp [k, d]; omega
  have htwo : 2 * k < 2 ^ b := by
    dsimp only [k, d]
    have hlog := Nat.log_le_self 2 b
    omega
  have hs : 2 ≤ s := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hslt : k * s < 2 ^ b := by
    dsimp only [s]
    exact (Nat.mul_div_le (2 ^ b - 1) k).trans_lt (by omega)
  have halphabet : 2 * b + 3 ≤ 2 ^ d := by dsimp only [d]; nat_log
  by_contra! h
  have hall (f : BooleanFunction b) : formulaSize f ≤ s :=
    (Nat.le_div_iff_mul_le hk).2 (by simpa only [Nat.mul_comm] using Nat.le_sub_one_of_lt (h f))
  have hcard := card_formulaSize_le b s (by omega)
  have huniv : (Finset.univ.filter fun f : BooleanFunction b => formulaSize f ≤ s) =
      Finset.univ := Finset.filter_true_of_mem fun f _ => hall f
  rw [huniv, Finset.card_univ, Fintype.card_fun] at hcard
  change Fintype.card Bool ^ Fintype.card (Fin b → Bool) ≤ _ at hcard
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  have hcount : (2 * b + 3) ^ (2 * s) ≤ 2 ^ (k * s) := by dsimp only [k]; nat_log
  exact (not_lt_of_ge hcard) (hcount.trans_lt (Nat.pow_lt_pow_right (by decide) hslt))

end Cslib.Circuits.Boolean
