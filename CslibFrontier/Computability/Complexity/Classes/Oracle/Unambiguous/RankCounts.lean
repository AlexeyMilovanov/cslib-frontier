/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Window
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.RestrictionScale
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Tactic.Positivity

/-!
# Counting verifier instances in a rank interval

Each verifier and input pair admits a binary description whose length equals its rank.
The first one bit determines the verifier tag. With the verifier fixed, the rank strictly
increases in the input length, so the input can be separated from the trailing padding.

## Main results

* `Cslib.Complexity.PasswordOracle.card_instance_le` bounds the number of instances through
  rank `m` by `2 ^ (m + 1)`.
* `Cslib.Complexity.PasswordOracle.value_reciprocal_sum_le` bounds the reciprocal alphabet
  sum for the combined rows and passwords.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset HiddenValues

variable {ι : Type} {n m : ℕ}

private noncomputable def rankWord (v : Verifier) (x : List Bool) : List Bool :=
  List.replicate (tag v) false ++ true ::
    (x ++ List.replicate (v.machine.clock (2 * x.length + 1 + v.bound.eval x.length)) false)

private theorem length_rankWord (v : Verifier) (x : List Bool) :
    (rankWord v x).length = rank v x := by
  simp only [rankWord, List.length_append, List.length_replicate, List.length_cons, rank]
  omega

private theorem idxOf_rankWord (v : Verifier) (x : List Bool) :
    (rankWord v x).idxOf true = tag v := by
  rw [rankWord, List.idxOf_append_of_notMem (by simp)]
  simp

private theorem rank_lt_of_length_lt (v : Verifier) {x y : List Bool} (h : x.length < y.length) :
    rank v x < rank v y := by
  have hh : 2 * x.length + 1 + v.bound.eval x.length + 1 ≤
      2 * y.length + 1 + v.bound.eval y.length + 1 := by
    have := v.bound.eval_mono h.le
    omega
  have := Nat.mul_le_mul_left v.machine.clockCoeff (Nat.pow_le_pow_left hh v.machine.clockDegree)
  unfold rank ClockedOracleMachine.clock
  omega

private theorem rankWord_injective :
    Function.Injective (fun z : Verifier × List Bool => rankWord z.1 z.2) := by
  rintro ⟨v, x⟩ ⟨w, y⟩ (h : rankWord v x = rankWord w y)
  have he : tag v = tag w := by rw [← idxOf_rankWord v x, h, idxOf_rankWord]
  obtain rfl := tag.injective he
  have hr : rank v x = rank v y := by rw [← length_rankWord, h, length_rankWord]
  have hl : x.length = y.length := by
    rcases lt_trichotomy x.length y.length with hlt | heq | hgt
    · exact (hr.not_lt (rank_lt_of_length_lt v hlt)).elim
    · exact heq
    · exact (hr.symm.not_lt (rank_lt_of_length_lt v hgt)).elim
  unfold rankWord at h
  exact Prod.ext rfl (List.append_inj_left (List.cons.inj (List.append_cancel_left h)).2 hl)

private noncomputable def shortEmbedding (n m : ℕ) :
    Instance n m ↪ ↥(BitString.shortWords m) where
  toFun p := ⟨rankWord p.val.1 p.val.2,
    BitString.mem_shortWords.mpr ((length_rankWord _ _).trans_le p.property.2)⟩
  inj' _ _ h := Subtype.ext (rankWord_injective (congrArg Subtype.val h))

/-- The window of verifier instances is finite by the bounded binary description. -/
@[no_expose] noncomputable instance instFintypeInstance (n m : ℕ) : Fintype (Instance n m) :=
  Fintype.ofInjective _ (shortEmbedding n m).injective

/-- All verifier instances in the rank interval fit among the words of length at most `m`. -/
theorem card_instance_le (n m : ℕ) : Fintype.card (Instance n m) ≤ 2 ^ (m + 1) := by
  refine (Fintype.card_le_of_injective _ (shortEmbedding n m).injective).trans ?_
  rw [Fintype.card_coe]
  exact (BitString.card_shortWords_lt m).le

private theorem card_rank_le (n m r : ℕ) :
    #{p : Instance n m | rank p.val.1 p.val.2 = r} ≤ 2 ^ r := by
  rw [← BitString.card_wordsOfLength r]
  refine card_le_card_of_injOn (fun p => rankWord p.val.1 p.val.2) ?_
    (rankWord_injective.comp Subtype.val_injective).injOn
  intro p hp
  exact BitString.mem_wordsOfLength.mpr ((length_rankWord _ _).trans (mem_filter.mp hp).2)

/-- A finite column set for each row gives a finite alphabet at every address. -/
noncomputable instance instFintypeValue (W : ι → Type) [∀ i, Fintype (W i)] (a : Address ι n m) :
    Fintype (Value W a) :=
  match a with
  | .inl i => inferInstanceAs (Fintype (W i))
  | .inr p => inferInstanceAs (Fintype (Fin ((size p.val.1).eval p.val.2.length) → Bool))

/-- With a column available at each row, every address admits a choice. -/
instance instNonemptyValue (W : ι → Type) [∀ i, Nonempty (W i)] (a : Address ι n m) :
    Nonempty (Value W a) :=
  match a with
  | .inl i => inferInstanceAs (Nonempty (W i))
  | .inr _ => ⟨fun _ => false⟩

/-- If the rows have reciprocal alphabet sum at most `m⁻¹⁰`, the passwords in the rank
window increase that budget by at most another `m⁻¹⁰`. -/
theorem value_reciprocal_sum_le (W : ι → Type) [Fintype ι] [∀ i, Fintype (W i)]
    (hn : 4 ≤ n) (hnm : n ≤ m) (hmax : m ≤ 2 ^ n)
    (hrow : (∑ i, (Fintype.card (W i) : ℝ)⁻¹) ≤ ((m : ℝ) ^ 10)⁻¹) :
    (∑ a : Address ι n m, (Fintype.card (Value W a) : ℝ)⁻¹) ≤ 2 * ((m : ℝ) ^ 10)⁻¹ := by
  apply reciprocal_sum_le hn hnm hmax
  rw [Fintype.sum_sum_type]
  refine add_le_add hrow ?_
  let r (p : Instance n m) := rank p.val.1 p.val.2
  have hr (p : Instance n m) (_ : p ∈ univ) : r p ∈ Icc n m := mem_Icc.mpr p.property
  rw [← sum_fiberwise_of_maps_to hr]
  refine sum_le_sum fun l _ => ?_
  calc
    _ = ∑ _p ∈ univ.filter (fun p => r p = l), ((2 : ℝ) ^ (3 * l ^ 2))⁻¹ := by
      refine sum_congr rfl fun p hp => ?_
      have he : rank p.val.1 p.val.2 = l := (mem_filter.mp hp).2
      change (Fintype.card (Fin ((size p.val.1).eval p.val.2.length) → Bool) : ℝ)⁻¹ = _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, size_eq, he,
        Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_rank_le n m l) (by positivity)

end Cslib.Complexity.PasswordOracle
