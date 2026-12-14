/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.CircuitCounting
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.InputTime
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.ResidueAdd
public import Mathlib.NumberTheory.Chebyshev
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Remainder
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# The modular-counter permutation: step circuit, remainders, and exponential lower bounds

On `2 k` bits split into a `k`-bit modulus `a` (`ModulusCounter.leftWord`) and a `k`-bit state `b`
(`ModulusCounter.rightWord`), `ModulusCounter.power T` advances `b` to `(b + T) % a` whenever
`0 < a` and `b < a`, and fixes all other states (`ModulusCounter.advance`). For `T = 1`, this
defines the permutation `counterStep k = ModulusCounter.power 1` computed by a native De Morgan
circuit of linear size at most `50 * k + 20` (`ModulusCounter.exists_linear_circuit`,
`counterStep_circuit`). Every active modulus `1 ≤ a ≤ 2 ^ k - 1` divides
`ModulusCounter.period k = lcm(1, …, 2 ^ k - 1)`, and distinct exponents below `period k` give
distinct Boolean functions (`ModulusCounter.powers_injective`, `counter_power_ne`).

Computing `ModulusCounter.power T` on `2 k` bits is equivalent up to `O(k)` gates to computing the
fixed-integer remainder `x ↦ T % x` on `k`-bit moduli (`ModulusCounter.remainder_of_power`,
`ModulusCounter.power_of_remainder`, `counter_powers_compute_remainders`), and variable-time
iteration of `counterStep k` is equivalent up to `O(k)` gates to two-input remainder
(`variable_time_counter_iff_remainder`). Hardwiring `m` numerator bits into the streaming remainder
circuit gives size `O(m * k)` for `T < 2 ^ m` (`ModulusCounter.short_power_circuit`), so hard
powers require exponents of binary length `Ω(2 ^ k / k ^ 2)`
(`ModulusCounter.hard_power_exponent_capacity`).

By Chebyshev's lower bound on `lcmUpto (2 ^ k - 1)` and the ordered-syntax circuit count from
`CircuitCounting.lean`, for every `k ≥ 64`:
* some exponent `T < ModulusCounter.period k` requires more than `lowerBudget k =
  2 ^ k / (1024 * (k + 1))` gates (`exists_hard_counter_power`, `counter_power_lower_bound`),
  matching the `2 ^ Θ(n)` fixed-power upper bound up to the constant factor in the exponent;
* at most a `2 ^ (-2 ^ (k - 1))` fraction of exponents below `ModulusCounter.period k` have
  circuits of size at most `lowerBudget k` (`almost_all_counter_powers_hard`,
  `counter_powers_average_complexity`).

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.advance`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.leftWord`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.rightWord`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.pack`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.power`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.period`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.stepValue`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.remainder`: modular-counter state, powers,
  period, single-step word transition, and fixed-integer remainder.
* `Cslib.Circuits.Boolean.Iteration.counterModulus`,
  `Cslib.Circuits.Boolean.Iteration.counterStepValue`,
  `Cslib.Circuits.Boolean.Iteration.counterStep`,
  `Cslib.Circuits.Boolean.Iteration.counterNextBits`,
  `Cslib.Circuits.Boolean.Iteration.counterInput`,
  `Cslib.Circuits.Boolean.Iteration.inputTimeRemainder`: top-level counter operations and two-input
  remainder.
* `Cslib.Circuits.Boolean.Iteration.easyCounterPowers`,
  `Cslib.Circuits.Boolean.Iteration.hardCounterPowers`: exponents below `period k` computable with
  at most `q` gates, and those requiring more than `q` gates.

## Main results

* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.power_bijective`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.powers_injective`: bijection and distinctness of
  powers below `period k`.
* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.exists_linear_circuit`,
  `Cslib.Circuits.Boolean.Iteration.counterStep_circuit`: `counterStep k` has a De Morgan circuit of
  size at most `50 * k + 20`.
* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.remainder_of_power`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.power_of_remainder`,
  `Cslib.Circuits.Boolean.Iteration.counter_powers_compute_remainders`,
  `Cslib.Circuits.Boolean.Iteration.variable_time_counter_iff_remainder`: equivalence between
  modular-counter powers and integer remainders.
* `Cslib.Circuits.Boolean.Iteration.ModulusCounter.short_remainder_circuit`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.short_power_circuit`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.hard_power_requires_long_exponent`,
  `Cslib.Circuits.Boolean.Iteration.ModulusCounter.hard_power_exponent_capacity`: short-exponent
  upper bounds and binary-length lower bounds for hard exponents.
* `Cslib.Circuits.Boolean.Iteration.description_budget_lt_period`,
  `Cslib.Circuits.Boolean.Iteration.exists_hard_counter_power`,
  `Cslib.Circuits.Boolean.Iteration.counter_power_lower_bound`,
  `Cslib.Circuits.Boolean.Iteration.almost_all_counter_powers_hard`,
  `Cslib.Circuits.Boolean.Iteration.counter_powers_average_complexity`,
  `Cslib.Circuits.Boolean.Iteration.distinct_counter_powers_up_to`,
  `Cslib.Circuits.Boolean.Iteration.exists_hard_counter_power_up_to`: worst-case and typical-power
  exponential circuit-size lower bounds.

## References

* Adapted from lean/Proofs/{ModulusCounter,CounterCircuit,CounterRemainders,ExponentLength,
  LowerBound,TypicalPowers}.lean in [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
-/

@[expose] public section

/-! ### Modular counter state, period, and linear-size step circuit -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.Circuits Cslib.Circuits.Boolean

namespace ModulusCounter

/-! ### Modular counter semantics and period -/

/-- Advance `b` by `T` modulo `a` when `0 < a` and `b < a`; inactive pairs are fixed. -/
def advance (a b T : ℕ) : ℕ := if 0 < a ∧ b < a then (b + T) % a else b

/-- Advancing by `0` steps leaves the state unchanged. -/
@[simp] theorem advance_zero (a b : ℕ) : advance a b 0 = b := by
  by_cases h : 0 < a ∧ b < a <;> simp [advance, h, Nat.mod_eq_of_lt]

/-- If both `a` and `b` are strictly below `U`, then `advance a b T` is strictly below `U`. -/
theorem advance_lt {a b U T : ℕ} (ha : a < U) (hb : b < U) : advance a b T < U := by
  unfold advance
  split_ifs with h
  · exact (Nat.mod_lt _ h.1).trans ha
  · exact hb

/-- Advancing by `S` steps and then by `T` steps is equivalent to advancing by `S + T` steps. -/
theorem advance_add (a b S T : ℕ) :
    advance a (advance a b S) T = advance a b (S + T) := by
  by_cases h : 0 < a ∧ b < a
  · simp only [advance, h, and_self, ite_true, Nat.mod_lt _ h.1]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · simp [advance, h]

variable {k : ℕ}

/-- The `k`-bit modulus word in the first `k` coordinates. -/
def leftWord (x : BitString (k + k)) : BitVec k :=
  BitString.equivBitVec fun i => x (Fin.castAdd k i)

/-- The `k`-bit counter state word in the last `k` coordinates. -/
def rightWord (x : BitString (k + k)) : BitVec k :=
  BitString.equivBitVec fun i => x (Fin.natAdd k i)

/-- Pack a `k`-bit modulus word and a `k`-bit counter state word into `BitString (k + k)`. -/
def pack (a b : BitVec k) : BitString (k + k) :=
  Fin.append (BitString.equivBitVec.symm a) (BitString.equivBitVec.symm b)

/-- Extracting the left word of `pack a b` recovers `a`. -/
@[simp] theorem leftWord_pack (a b : BitVec k) : leftWord (pack a b) = a := by
  simp only [leftWord, pack, Fin.append_left, Equiv.apply_symm_apply]

/-- Extracting the right word of `pack a b` recovers `b`. -/
@[simp] theorem rightWord_pack (a b : BitVec k) : rightWord (pack a b) = b := by
  simp only [rightWord, pack, Fin.append_right, Equiv.apply_symm_apply]

/-- Repacking the left and right words of `x` recovers `x`. -/
@[simp] theorem pack_words (x : BitString (k + k)) : pack (leftWord x) (rightWord x) = x := by
  funext bit
  induction bit using Fin.addCases with
  | left i => simp only [pack, leftWord, Fin.append_left, Equiv.symm_apply_apply]
  | right i => simp only [pack, rightWord, Fin.append_right, Equiv.symm_apply_apply]

/-- The `T`-step modular counter map on `BitString (k + k)`. -/
def power (T : ℕ) (x : BitString (k + k)) : BitString (k + k) :=
  pack (leftWord x) (BitVec.ofNat k (advance (leftWord x).toNat (rightWord x).toNat T))

/-- The `0`-step counter map is the identity. -/
@[simp] theorem power_zero (x : BitString (k + k)) : power 0 x = x := by
  simp [power]

/-- Composing `power S` with `power T` yields `power (S + T)`. -/
theorem power_add (S T : ℕ) (x : BitString (k + k)) :
    power T (power S x) = power (S + T) x := by
  simp only [power, leftWord_pack, rightWord_pack, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (advance_lt (BitVec.isLt _) (BitVec.isLt _)), advance_add]

/-- Iterating the single-step counter map `power 1` for `T` steps yields `power T`. -/
theorem iterate_power (T : ℕ) : (power (k := k) 1)^[T] = power T := by
  funext x
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, power_add]

/-- The order `lcm(1, …, 2 ^ k - 1)` common to every active `k`-bit modular counter. -/
def period (k : ℕ) : ℕ := Nat.lcmUpto (2 ^ k - 1)

private theorem modulus_dvd_period {a : ℕ} (ha : 0 < a) (haU : a < 2 ^ k) : a ∣ period k := by
  change a ∣ (Finset.Icc 1 (2 ^ k - 1)).lcm id
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ha, Nat.le_sub_one_of_lt haU⟩)

private theorem power_period (x : BitString (k + k)) : power (period k) x = x := by
  unfold power advance
  split_ifs with h
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (modulus_dvd_period h.1 (BitVec.isLt (leftWord x))),
      Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt h.2]
    simp
  · simp

/-- The single-step modular counter map `power 1` is a bijection on `BitString (k + k)`. -/
theorem power_bijective : Function.Bijective (power (k := k) 1) := by
  have hpos : 0 < period k := Nat.lcmUpto_pos _
  exact Function.bijective_iff_has_inverse.mpr ⟨power (period k - 1),
    fun x => by rw [power_add, Nat.add_comm 1, Nat.sub_add_cancel hpos, power_period],
    fun x => by rw [power_add, Nat.sub_add_cancel hpos, power_period]⟩

/-- Different residues modulo `period k` give different Boolean functions. -/
theorem powers_injective :
    Function.Injective (fun T : Fin (period k) => power (k := k) T.val) := by
  intro S T he
  have hle {a b : ℕ} (hab : a ≤ b) (hb : b < period k) (h : power (k := k) a = power b) :
      a = b := by
    have hdvd : period k ∣ b - a := Finset.lcm_dvd (s := Finset.Icc 1 (2 ^ k - 1)) fun m hm => by
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hm0 : 0 < m := hm1
      have hmU : m < 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
      refine (Nat.modEq_iff_dvd' hab).mp ?_
      change a % m = b % m
      simpa [power, advance, Nat.mod_eq_of_lt hmU, hm0,
        Nat.mod_eq_of_lt ((Nat.mod_lt a hm0).trans hmU),
        Nat.mod_eq_of_lt ((Nat.mod_lt b hm0).trans hmU)] using
        congrArg (fun f => (rightWord (f (pack (BitVec.ofNat k m) (BitVec.ofNat k 0)))).toNat) h
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  exact Fin.ext <| (le_total S.val T.val).elim (fun h => hle h T.isLt he)
    fun h => (hle h S.isLt he.symm).symm

/-! ### Linear-size step circuit -/

/-- Next counter word after one step: increment `b` modulo `a` when `b < a`. -/
def stepValue (a b : BitVec k) : BitVec k :=
  if b.ult a then if b + 1 = a then 0 else b + 1 else b

/-- `stepValue a b` encodes `advance a.toNat b.toNat 1` as a `k`-bit vector. -/
theorem stepValue_spec (a b : BitVec k) :
    stepValue a b = BitVec.ofNat k (advance a.toNat b.toNat 1) := by
  by_cases h : b.toNat < a.toNat
  · have ha : 0 < a.toNat := by omega
    have hs : b.toNat + 1 < 2 ^ k := by have := a.isLt; omega
    have hn : 1 < 2 ^ k := by have := a.isLt; omega
    have hsum : (b + 1).toNat = b.toNat + 1 := by
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hs]
    have he : b + 1 = a ↔ b.toNat + 1 = a.toNat := by
      rw [← BitVec.toNat_inj, hsum]
    simp only [stepValue, BitVec.ult, decide_eq_true_eq, h, ite_true, he, advance,
      ha, and_self]
    split_ifs with heq
    · exact BitVec.eq_of_toNat_eq (by simp [heq])
    · have hlt : b.toNat + 1 < a.toNat := by omega
      exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hs])
  · simp [stepValue, BitVec.ult, h, advance]

/-- Synthesizing `stepValue (a x) (b x)` from available words and constants costs at most
`50 * k + 18` gates. -/
theorem synthesis_stepValue {n : ℕ} (src : Set (BooleanFunction n))
    (a b : BitString n → BitVec k)
    (ha : ∀ i : Fin k, (fun x => (a x).getLsbD i.val) ∈ src)
    (hb : ∀ i : Fin k, (fun x => (b x).getLsbD i.val) ∈ src)
    (hc : ∀ v : Bool, (fun _ : BitString n => v) ∈ src) :
    Synthesis interpretation src (wordWires fun x => stepValue (a x) (b x))
      (50 * k + 18) := by
  let inc := fun x => b x + 1
  have hadd := Synthesis.word_add (s := src) b (fun _ => (1 : BitVec k)) hb (fun _ => hc _)
  let src1 := src ∪ wordWires inc
  have hi (i : Fin k) : (fun x => (inc x).getLsbD i.val) ∈ src1 := Or.inr ⟨i, rfl⟩
  let equal := fun x => decide (inc x = a x)
  let active := fun x => (b x).ult (a x)
  have hcmp := (Synthesis.word_eq (s := src1) inc a hi fun i => Or.inl (ha i)).union
    (Synthesis.word_ult (s := src1) b a (fun i => Or.inl (hb i)) fun i => Or.inl (ha i))
  let src2 := src1 ∪ ({equal} ∪ {active})
  let next := fun x => if equal x then (0 : BitVec k) else inc x
  have hm := Synthesis.word_mux (s := src2) (fun _ => (0 : BitVec k)) inc equal
    (Or.inr (Or.inl rfl)) (fun _ => Or.inl (Or.inl (hc _))) fun i => Or.inl (hi i)
  let src3 := src2 ∪ wordWires next
  have hm' := Synthesis.word_mux (s := src3) next b active (Or.inl (Or.inr (Or.inr rfl)))
    (fun i => Or.inr ⟨i, rfl⟩) fun i => Or.inl (Or.inl (Or.inl (hb i)))
  refine (hadd.trans (hcmp.trans (hm.trans hm'))).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => by simp only [stepValue, active, next, equal, inc, decide_eq_true_eq]⟩

/-- The single-step modular counter `power 1` has a De Morgan circuit of size at most
`50 * k + 20`. -/
theorem exists_linear_circuit (k : ℕ) :
    ∃ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (power (k := k) 1) ∧ c.size ≤ 50 * k + 20 := by
  let constants : Set (BooleanFunction (k + k)) := {fun _ => false, fun _ => true}
  let src := inputs (k + k) ∪ constants
  have hc (v : Bool) : (fun _ : BitString (k + k) => v) ∈ src := by
    cases v <;> simp [src, constants]
  have ha (i : Fin k) : (fun x => (leftWord x).getLsbD i.val) ∈ src := by
    simp only [leftWord, BitString.getLsbD_equivBitVec]
    exact Or.inl ⟨Fin.castAdd k i, rfl⟩
  have hb (i : Fin k) : (fun x => (rightWord x).getLsbD i.val) ∈ src := by
    simp only [rightWord, BitString.getLsbD_equivBitVec]
    exact Or.inl ⟨Fin.natAdd k i, rfl⟩
  have hout := ((Synthesis.const false).union (Synthesis.const true)).trans
    (synthesis_stepValue src leftWord rightWord ha hb hc)
  have hall := (Synthesis.of_subset (I := interpretation) (s := inputs (k + k))
    Set.Subset.rfl).union hout
  refine (hall.mono Set.Subset.rfl ?_ (by omega)).exists_circuit_outputs
  rintro _ ⟨bit, rfl⟩
  induction bit using Fin.addCases with
  | left i =>
    exact Or.inl ⟨Fin.castAdd k i, funext fun x => by
      simp only [power, pack, Fin.append_left, leftWord, Equiv.symm_apply_apply]⟩
  | right i =>
    exact Or.inr ⟨i, funext fun x => by
      simp only [power, pack, Fin.append_right, ← stepValue_spec]; rfl⟩

end ModulusCounter

/-! ### Top-level counter definitions -/

variable {k : ℕ}

/-- The modulus as a natural number. -/
def counterModulus (x : BitString (k + k)) : ℕ := (ModulusCounter.leftWord x).toNat

/-- Single-step modular counter transition on natural numbers. -/
def counterStepValue (a b : ℕ) : ℕ := ModulusCounter.advance a b 1

/-- Single-step modular counter permutation on `BitString (k + k)`. -/
def counterStep (k : ℕ) : BitString (k + k) → BitString (k + k) :=
  ModulusCounter.power (k := k) 1

/-- Coordinate bits of
`ModulusCounter.stepValue (ModulusCounter.leftWord x) (ModulusCounter.rightWord x)`. -/
def counterNextBits (x : BitString (k + k)) : BitString k :=
  fun i =>
    (ModulusCounter.stepValue (ModulusCounter.leftWord x) (ModulusCounter.rightWord x)).getLsbD
      i.val

/-- `counterModulus` depends only on the first `k` coordinates of the `2 k`-bit state. -/
theorem counterModulus_eq_of_eq {x y : BitString (k + k)}
    (h : (fun i => x (Fin.castAdd k i)) = fun i => y (Fin.castAdd k i)) :
    counterModulus x = counterModulus y :=
  congrArg (fun z => (BitString.equivBitVec z).toNat) h

/-- `counterStep k` preserves the modulus stored in the first `k` coordinates. -/
theorem counterStep_preserve_modulus (x : BitString (k + k)) :
    counterModulus (counterStep k x) = counterModulus x := by
  simp [counterModulus, counterStep, ModulusCounter.power]

/-- Iterating `counterStepValue a` for `T` steps on `b` equals `ModulusCounter.advance a b T`. -/
theorem counterStepValue_iterate (a b T : ℕ) :
    (counterStepValue a)^[T] b = ModulusCounter.advance a b T := by
  induction T generalizing b with
  | zero => simp [ModulusCounter.advance_zero]
  | succ T ih =>
    rw [Function.iterate_succ_apply, ih, counterStepValue, ModulusCounter.advance_add,
      Nat.add_comm 1 T]

/-- After `T` steps of `counterStep k`, the right word has natural value
`ModulusCounter.advance (leftWord x).toNat (rightWord x).toNat T`. -/
theorem counterStep_iterate_toNat (T : ℕ) (x : BitString (k + k)) :
    (ModulusCounter.rightWord ((counterStep k)^[T] x)).toNat =
      ModulusCounter.advance
        (ModulusCounter.leftWord x).toNat (ModulusCounter.rightWord x).toNat T := by
  rw [counterStep, ModulusCounter.iterate_power]
  simp only [ModulusCounter.power, ModulusCounter.rightWord_pack, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (ModulusCounter.advance_lt (BitVec.isLt _) (BitVec.isLt _))

/-- Distinct exponents below `ModulusCounter.period k` produce distinct counter powers. -/
theorem counter_power_ne {S T : ℕ} (hS : S < ModulusCounter.period k)
    (hT : T < ModulusCounter.period k) (hne : S ≠ T) :
    (counterStep k)^[S] ≠ (counterStep k)^[T] := by
  intro h
  rw [counterStep, ModulusCounter.iterate_power, ModulusCounter.iterate_power] at h
  exact hne (Fin.val_eq_of_eq (ModulusCounter.powers_injective
    (a₁ := ⟨S, hS⟩) (a₂ := ⟨T, hT⟩) h))

/-- There are `ModulusCounter.period k` distinct counter power functions for exponents below
`ModulusCounter.period k`. -/
theorem counter_family_card (k : ℕ) :
    (Finset.univ.image (fun T : Fin (ModulusCounter.period k) =>
      ModulusCounter.power (k := k) T.val)).card = ModulusCounter.period k := by
  rw [Finset.card_image_of_injective _ ModulusCounter.powers_injective, Finset.card_univ,
    Fintype.card_fin]

/-- The single-step modular counter `counterStep k` has a De Morgan circuit of size at most
`50 * k + 20`. -/
theorem counterStep_circuit (k : ℕ) :
    ∃ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (counterStep k) ∧ c.size ≤ 50 * k + 20 :=
  ModulusCounter.exists_linear_circuit k

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Remainders, short-exponent circuits, and variable-time equivalence -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.Circuits Cslib.Circuits.Boolean
open BitString (equivBitVec getLsbD_equivBitVec equivBitVec_getLsbD)

namespace ModulusCounter

variable {k : ℕ}

/-! ### Fixed-integer remainders and equivalence with counter powers -/

/-- Fixed-integer remainder `x ↦ T % x` on `k`-bit words, with `0` on modulus `0`. -/
def remainder (T : ℕ) (x : BitString k) : BitString k :=
  fun i =>
    (BitVec.ofNat k (if (equivBitVec x).toNat = 0 then 0 else T % (equivBitVec x).toNat)).getLsbD
      i.val

/-- Packing `remainder T x` into a `BitVec k` gives `T % (equivBitVec x).toNat` (or `0` when
`(equivBitVec x).toNat = 0`). -/
theorem remainder_word (T : ℕ) (x : BitString k) :
    equivBitVec (remainder T x) =
      BitVec.ofNat k (if (equivBitVec x).toNat = 0 then 0 else T % (equivBitVec x).toNat) :=
  equivBitVec_getLsbD _

/-- When `r` encodes `T % a.toNat` for positive `a`, `addResidue a b r` encodes
`advance a.toNat b.toNat T`. -/
theorem addResidue_spec (a b r : BitVec k) (T : ℕ)
    (hr : 0 < a.toNat → r.toNat = T % a.toNat) :
    addResidue a b r = BitVec.ofNat k (advance a.toNat b.toNat T) := by
  by_cases h : b.toNat < a.toNat
  · have ha : 0 < a.toNat := by omega
    have hrlt : r.toNat < a.toNat := by rw [hr ha]; exact Nat.mod_lt _ ha
    apply BitVec.eq_of_toNat_eq
    rw [toNat_addResidue a b r h hrlt, hr ha]
    simp only [advance, ha, h, and_self, ↓reduceIte, BitVec.toNat_ofNat, Nat.add_mod_mod,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ ha).trans a.isLt)]
  · simp [addResidue, BitVec.ult, h, advance]

/-- The counter-state bits of `power T` on modulus `x` and initial state `0` are
`remainder T x`. -/
private theorem power_pack_zero (T : ℕ) (x : BitString k) (i : Fin k) :
    power T (pack (equivBitVec x) 0) (Fin.natAdd k i) = remainder T x i := by
  dsimp only [power]
  rw [leftWord_pack, rightWord_pack]
  simp only [pack, Fin.append_right]
  by_cases hz : (equivBitVec x).toNat = 0 <;> simp [advance, remainder, hz, pos_iff_ne_zero]

/-- A circuit for `power T` yields a circuit for `remainder T` with at most one extra gate. -/
theorem remainder_of_power (T : ℕ) (c : Circuit signature (k + k) (k + k))
    (hc : c.Computes interpretation (power T)) :
    ∃ out : Circuit signature k k,
      out.Computes interpretation (remainder T) ∧ out.size ≤ c.size + 1 := by
  let s := inputs k ∪ {fun _ : BitString k => false}
  let init := fun x : BitString k => pack (equivBitVec x) (0 : BitVec k)
  have hi (i : Fin (k + k)) : (fun x => init x i) ∈ s := by
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, funext fun x => by simp [init, pack]⟩
    | right i =>
      exact Or.inr (funext fun x => by
        simp only [init, pack, Fin.append_right, BitVec.ofNat_eq_ofNat,
          BitString.equivBitVec_symm_zero, Pi.zero_apply, Bool.zero_eq_false])
  have h := (Synthesis.const (s := inputs k) false).trans
    (Synthesis.circuit (I := interpretation) (s := s) c (fun i x => init x i) hi)
  have hout : wires (remainder (k := k) T) ⊆
      wires (fun x => c.eval interpretation (init x)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd k i,
      funext fun x => (congrFun (hc (init x)) _).trans (power_pack_zero T x i)⟩
  obtain ⟨out, ho, hs⟩ := (h.mono Set.Subset.rfl hout le_rfl).exists_circuit_outputs
  exact ⟨out, ho, by nlinarith⟩

/-- The construction behind `power_of_remainder`: if `c`, read on the input bits `init x`, returns
the remainder of `time x` modulo `(a x).toNat`, then `100 * (k + 1)` further gates compute
`pack (a x) (advance (a x).toNat (b x).toNat (time x))`. -/
private theorem exists_pack_advance {n m : ℕ} (a b : BitString n → BitVec k)
    (time : BitString n → ℕ) (init : BitString n → BitString m) (c : Circuit signature m k)
    (ha : wordWires a ⊆ inputs n) (hb : wordWires b ⊆ inputs n)
    (hinit : ∀ i, (fun x => init x i) ∈ inputs n)
    (hc : ∀ x, equivBitVec (c.eval interpretation (init x)) =
      BitVec.ofNat k (if (a x).toNat = 0 then 0 else time x % (a x).toNat))
    (f : BitString n → BitString (k + k))
    (hf : ∀ x, f x = pack (a x) (BitVec.ofNat k (advance (a x).toNat (b x).toNat (time x)))) :
    ∃ out : Circuit signature n (k + k),
      out.Computes interpretation f ∧ out.size ≤ c.size + 100 * (k + 1) := by
  let r := fun x => equivBitVec (c.eval interpretation (init x))
  let s := inputs n ∪ wires (fun x => c.eval interpretation (init x))
  have ha' : wordWires a ⊆ s := ha.trans Set.subset_union_left
  have hr : wordWires r ⊆ s := by
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨i, funext fun x => by simp only [r, getLsbD_equivBitVec]⟩
  have hs := synthesis_addResidue s a b r ha' (hb.trans Set.subset_union_left) hr
  have hcirc := Synthesis.circuit (I := interpretation) (s := inputs n) c (fun i x => init x i)
    hinit
  have h : Synthesis interpretation (inputs n)
      (s ∪ wordWires (fun x => addResidue (a x) (b x) (r x))) (c.size + 100 * (k + 1)) := by
    simpa only [s, wires, Set.union_assoc, Nat.zero_add] using
      (Synthesis.of_subset (I := interpretation)
        (s := inputs n) (t := inputs n) Set.Subset.rfl).union (hcirc.comp hs)
  have hspec (x : BitString n) : addResidue (a x) (b x) (r x) =
      BitVec.ofNat k (advance (a x).toNat (b x).toNat (time x)) := by
    refine addResidue_spec _ _ _ _ fun hpos => ?_
    simp only [r, hc x, Nat.ne_of_gt hpos, ite_false, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ hpos).trans (a x).isLt)]
  have hout : wires f ⊆ s ∪ wordWires (fun x => addResidue (a x) (b x) (r x)) := by
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      exact Or.inl (by simpa only [hf, pack, Fin.append_left, BitString.equivBitVec_symm_apply,
        BitVec.getLsbD_eq_getElem, i.isLt] using ha' ⟨i, rfl⟩)
    | right i =>
      exact Or.inr ⟨i, funext fun x => by
        simp only [hspec, hf, pack, Fin.append_right, BitString.equivBitVec_symm_apply,
          BitVec.getLsbD_eq_getElem, i.isLt]⟩
  obtain ⟨out, ho, hsize⟩ := (h.mono Set.Subset.rfl hout le_rfl).exists_circuit_outputs
  exact ⟨out, ho, by simpa only [Nat.zero_add] using hsize⟩

/-- A circuit for `remainder T` yields a circuit for `power T` with at most `100 * (k + 1)` extra
gates. -/
theorem power_of_remainder (T : ℕ) (c : Circuit signature k k)
    (hc : c.Computes interpretation (remainder T)) :
    ∃ out : Circuit signature (k + k) (k + k),
      out.Computes interpretation (power T) ∧ out.size ≤ c.size + 100 * (k + 1) := by
  refine exists_pack_advance leftWord rightWord (fun _ => T) (fun x i => x (Fin.castAdd k i)) c
    ?_ ?_ (fun i => ⟨Fin.castAdd k i, rfl⟩)
    (fun x => (congrArg equivBitVec (hc _)).trans (remainder_word _ _)) _ fun _ => rfl
  · rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd k i, funext fun x => by simp only [leftWord, getLsbD_equivBitVec]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd k i, funext fun x => by simp only [rightWord, getLsbD_equivBitVec]⟩

/-! ### Short-exponent upper bounds and exponent-length lower bounds -/

/-- Hardwiring `m` numerator bits into `bounded_modulus_remainder` and masking modulus zero gives a
circuit for `remainder T` of size linear in `m * (k + 1)`. -/
theorem short_remainder_circuit (k m T : ℕ) (hT : T < 2 ^ m) :
    ∃ out : Circuit signature k k,
      out.Computes interpretation (remainder T) ∧
      out.size ≤ m * (51 * (k + 1) + 4) + 10 * (k + 1) := by
  obtain ⟨rem, hrem, hsize⟩ := bounded_modulus_remainder m k
  let constants : Set (BooleanFunction k) := {fun _ => false, fun _ => true}
  let s := inputs k ∪ constants
  have hc (b : Bool) : (fun _ : BitString k => b) ∈ s := by cases b <;> simp [s, constants]
  let bits := fun i : Fin m => (BitVec.ofNat m T).getLsbD i.val
  let init := fun x : BitString k => Fin.append bits x
  let r := fun x => equivBitVec (rem.eval interpretation (init x))
  have hi (i : Fin (m + k)) : (fun x => init x i) ∈ s := by
    induction i using Fin.addCases with
    | left i => simpa only [init, Fin.append_left] using hc (bits i)
    | right i => exact Or.inl ⟨i, funext fun x => by simp [init]⟩
  have hr := Synthesis.circuit (I := interpretation) (s := s) rem (fun i x => init x i) hi
  have hz := Synthesis.word_eq_const (s := s) (fun x : BitString k => equivBitVec x)
    (fun i => Or.inl ⟨i, funext fun _ => by simp only [getLsbD_equivBitVec]⟩) 0
  let s1 := s ∪ (wires (fun x => rem.eval interpretation (init x)) ∪
    {fun x => decide (equivBitVec x = (0 : BitVec k))})
  have hm := Synthesis.word_mux (s := s1) (fun _ => (0 : BitVec k)) r
    (fun x => decide (equivBitVec x = (0 : BitVec k))) (Or.inr (Or.inr rfl))
    (fun _ => Or.inl (hc _))
    (fun i => Or.inr (Or.inl ⟨i, funext fun _ => by simp only [r, getLsbD_equivBitVec]⟩))
  have hconst : Synthesis interpretation (inputs k) constants 2 :=
    (Synthesis.const false).union (Synthesis.const true)
  have h := hconst.trans ((hr.union hz).trans hm)
  have hval (x : BitString k) :
      (if decide (equivBitVec x = (0 : BitVec k)) then (0 : BitVec k) else r x) =
        equivBitVec (remainder T x) := by
    rw [remainder_word]
    have hzero : equivBitVec x = (0 : BitVec k) ↔ (equivBitVec x).toNat = 0 := by grind
    simp only [decide_eq_true_eq, hzero]
    split_ifs with h0
    · simp
    · have hp : 0 < (equivBitVec x).toNat := Nat.pos_of_ne_zero h0
      have hspec := hrem (init x)
      simp only [init, Fin.append_right, Fin.append_left, bits, equivBitVec_getLsbD,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT] at hspec
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans (equivBitVec x).isLt)]
      exact hspec hp
  have hout : wires (remainder (k := k) T) ⊆
      wordWires (fun x => if decide (equivBitVec x = (0 : BitVec k)) then 0 else r x) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, funext fun x => by simp only [hval, getLsbD_equivBitVec]⟩
  obtain ⟨out, ho, hs⟩ := (h.mono Set.Subset.rfl hout le_rfl).exists_circuit_outputs
  exact ⟨out, ho, by nlinarith⟩

/-- A fixed exponent `T < 2 ^ m` gives a circuit for `power T` of size at most
`110 * (m + 1) * (k + 1)`. -/
theorem short_power_circuit (k m T : ℕ) (hT : T < 2 ^ m) :
    ∃ out : Circuit signature (k + k) (k + k),
      out.Computes interpretation (power T) ∧
      out.size ≤ 110 * (m + 1) * (k + 1) := by
  obtain ⟨rem, hr, hs⟩ := short_remainder_circuit k m T hT
  obtain ⟨out, ho, hb⟩ := power_of_remainder T rem hr
  exact ⟨out, ho, by nlinarith [Nat.le_mul_of_pos_right (4 * m) (Nat.succ_pos k)]⟩

/-- Any exponent whose counter power requires more than `lowerBudget k` gates needs
`lowerBudget k < 110 * (m + 1) * (k + 1)`. -/
theorem hard_power_requires_long_exponent (k m T : ℕ) (hT : T < 2 ^ m)
    (hard : ∀ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (power T) → lowerBudget k < c.size) :
    lowerBudget k < 110 * (m + 1) * (k + 1) := by
  obtain ⟨out, ho, hs⟩ := short_power_circuit k m T hT
  exact (hard out ho).trans_le hs

/-- Explicit exponential lower bound on the binary length `m` of any hard exponent `T < 2 ^ m`. -/
theorem hard_power_exponent_capacity (k m T : ℕ) (hT : T < 2 ^ m)
    (hard : ∀ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (power T) → lowerBudget k < c.size) :
    2 ^ k < 112640 * (m + 1) * (k + 1) ^ 2 := by
  have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (hard_power_requires_long_exponent k m T hT hard)
  nlinarith

end ModulusCounter

/-! ### Remainder helpers and variable-time equivalence -/

variable {k : ℕ}

/-- Pack a `k`-bit modulus `x` with initial counter state `0`. -/
def counterInput (x : BitString k) : BitString (k + k) :=
  ModulusCounter.pack (equivBitVec x) 0

/-- The modulus word of `counterInput x` has natural value `(equivBitVec x).toNat`. -/
@[simp] theorem counterInput_modulus_toNat (x : BitString k) :
    (ModulusCounter.leftWord (counterInput x)).toNat = (equivBitVec x).toNat := by
  simp [counterInput]

/-- The initial counter state word of `counterInput x` has natural value `0`. -/
@[simp] theorem counterInput_state_toNat (x : BitString k) :
    (ModulusCounter.rightWord (counterInput x)).toNat = 0 := by
  simp [counterInput]

/-- Computing `ModulusCounter.power T` and computing `ModulusCounter.remainder T` are equivalent up
to linear additive overhead. -/
theorem counter_powers_compute_remainders (k T : ℕ) :
    (∀ c : Circuit signature (k + k) (k + k),
      c.Computes interpretation (ModulusCounter.power T) →
      ∃ out : Circuit signature k k,
        out.Computes interpretation (ModulusCounter.remainder T) ∧ out.size ≤ c.size + 1) ∧
    (∀ c : Circuit signature k k,
      c.Computes interpretation (ModulusCounter.remainder T) →
      ∃ out : Circuit signature (k + k) (k + k),
        out.Computes interpretation (ModulusCounter.power T) ∧
          out.size ≤ c.size + 100 * (k + 1)) :=
  ⟨ModulusCounter.remainder_of_power T, ModulusCounter.power_of_remainder T⟩

/-- Two-input remainder function on `m` numerator bits followed by `k` modulus bits, returning `0`
when the modulus is `0`. -/
def inputTimeRemainder (m k : ℕ) (x : BitString (m + k)) : BitString k :=
  ModulusCounter.remainder
    (equivBitVec fun j : Fin m => x (Fin.castAdd k j)).toNat
    (fun i : Fin k => x (Fin.natAdd m i))

/-- Variable-time iteration of `counterStep k` for an `m`-bit input time is equivalent up to
`O(k)` gates to computing the `m`-bit remainder `inputTimeRemainder m k`. -/
theorem variable_time_counter_iff_remainder (m k : ℕ) :
    (∀ c : Circuit signature ((k + k) + m) (k + k),
      c.Computes interpretation (inputTimeIterate (counterStep k) m) →
      ∃ out : Circuit signature (m + k) k,
        out.Computes interpretation (inputTimeRemainder m k) ∧ out.size ≤ c.size + 1) ∧
    (∀ c : Circuit signature (m + k) k,
      c.Computes interpretation (inputTimeRemainder m k) →
      ∃ out : Circuit signature ((k + k) + m) (k + k),
        out.Computes interpretation (inputTimeIterate (counterStep k) m) ∧
          out.size ≤ c.size + 100 * (k + 1)) := by
  constructor
  · intro c hc
    let s := inputs (m + k) ∪ {fun _ : BitString (m + k) => false}
    let init := fun x : BitString (m + k) =>
      Fin.append (counterInput fun i : Fin k => x (Fin.natAdd m i))
        (fun j : Fin m => x (Fin.castAdd k j))
    have hi (i : Fin ((k + k) + m)) : (fun x => init x i) ∈ s := by
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          exact Or.inl ⟨Fin.natAdd m i,
            funext fun x => by simp [init, counterInput, ModulusCounter.pack]⟩
        | right i =>
          exact Or.inr (funext fun x => by
            simp only [init, Fin.append_left, counterInput, ModulusCounter.pack, Fin.append_right,
              BitVec.ofNat_eq_ofNat, BitString.equivBitVec_symm_zero, Pi.zero_apply,
              Bool.zero_eq_false])
      | right j => exact Or.inl ⟨Fin.castAdd k j, funext fun x => by simp [init]⟩
    have h := (Synthesis.const (s := inputs (m + k)) false).trans
      (Synthesis.circuit (I := interpretation) (s := s) c (fun i x => init x i) hi)
    have hout : wires (inputTimeRemainder m k) ⊆
        wires (fun x => c.eval interpretation (init x)) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨Fin.natAdd k i, funext fun x => (congrFun (hc (init x)) _).trans ?_⟩
      simpa only [inputTimeIterate, inputTimeRemainder, init, Fin.append_right, Fin.append_left,
        counterInput, counterStep, ModulusCounter.iterate_power] using
        ModulusCounter.power_pack_zero _ _ i
    obtain ⟨out, ho, hs⟩ := (h.mono Set.Subset.rfl hout le_rfl).exists_circuit_outputs
    exact ⟨out, ho, by omega⟩
  · intro c hc
    let init := fun x : BitString ((k + k) + m) =>
      Fin.append (fun j : Fin m => x (Fin.natAdd (k + k) j))
        (fun i : Fin k => x (Fin.castAdd m (Fin.castAdd k i)))
    refine ModulusCounter.exists_pack_advance
      (fun x => ModulusCounter.leftWord fun i => x (Fin.castAdd m i))
      (fun x => ModulusCounter.rightWord fun i => x (Fin.castAdd m i))
      (fun x => (equivBitVec fun j : Fin m => x (Fin.natAdd (k + k) j)).toNat) init c ?_ ?_
      (fun i => ?_) (fun x => ?_) _ fun x => ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd m (Fin.castAdd k i), funext fun x => by
        simp only [ModulusCounter.leftWord, getLsbD_equivBitVec]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd m (Fin.natAdd k i), funext fun x => by
        simp only [ModulusCounter.rightWord, getLsbD_equivBitVec]⟩
    · induction i using Fin.addCases with
      | left j => exact ⟨Fin.natAdd (k + k) j, funext fun x => by simp [init]⟩
      | right i => exact ⟨Fin.castAdd m (Fin.castAdd k i), funext fun x => by simp [init]⟩
    · simp only [hc (init x), inputTimeRemainder, ModulusCounter.remainder_word, init,
        Fin.append_left, Fin.append_right]
      rfl
    · rw [inputTimeIterate, counterStep, ModulusCounter.iterate_power]; rfl

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Worst-case and typical-power exponential lower bounds -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.Circuits Cslib.Circuits.Boolean

variable {k : ℕ}

/-! ### Worst-case and typical-power lower bounds -/

/-- The De Morgan description budget for `lowerBudget k` gates is strictly smaller than
`ModulusCounter.period k` for `k ≥ 64`. -/
theorem description_budget_lt_period (k : ℕ) (hk : 64 ≤ k) :
    signature.orderedBudget (k + k) (k + k) (lowerBudget k) < ModulusCounter.period k := by
  let q := lowerBudget k
  let E := 3 * q + (k + 2) * (2 * q + (k + k) + 1)
  have hb := Nat.mul_le_mul_right (2 ^ k)
    (boolean_orderedBudget_le_pow (k + k) (k + k) q (k + 2) (lowerBudget_wire_bound k hk))
  have hp : 2 ^ E * 2 ^ k < 2 ^ (2 ^ k - 1) := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (lowerBudget_description_exponent k hk)
  have hl := Chebyshev.two_pow_le_mul_lcmUpto (2 ^ k - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hl
  exact Nat.lt_of_mul_lt_mul_right
    ((hb.trans_lt hp).trans_le (by simpa only [ModulusCounter.period, Nat.mul_comm] using hl))

/-- For every `k ≥ 64`, some exponent `T < ModulusCounter.period k` requires more than
`lowerBudget k` gates. -/
theorem exists_hard_counter_power (k : ℕ) (hk : 64 ≤ k) :
    ∃ T < ModulusCounter.period k,
      ∀ out : Circuit signature (k + k) (k + k),
        out.Computes interpretation (ModulusCounter.power (k := k) T) →
          lowerBudget k < out.size := by
  classical
  obtain ⟨_, ht, hh⟩ := Circuit.exists_hard_in_family (G := lowerBudget k) interpretation
    (Finset.univ.image fun T : Fin (ModulusCounter.period k) => ModulusCounter.power (k := k) T.val)
    ((counter_family_card k).symm ▸ description_budget_lt_period k hk)
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨T.val, T.isLt, fun out hcomp => not_le.mp fun hn => hh out hn hcomp⟩

/-- **Matching exponential lower bound.** For every `k ≥ 64`, there is a bijective circuit `c` on
`2 k` bits of size at most `50 * (k + 1)` with a power `c^[T]` (`T < ModulusCounter.period k`)
requiring more than `2 ^ k / (1024 * (k + 1))` gates. -/
theorem counter_power_lower_bound (k : ℕ) (hk : 64 ≤ k) :
    ∃ c : Circuit signature (k + k) (k + k),
      c.size ≤ 50 * (k + 1) ∧ Function.Bijective (c.eval interpretation) ∧
      ∃ T < ModulusCounter.period k,
        ∀ out : Circuit signature (k + k) (k + k),
          out.Computes interpretation (c.eval interpretation)^[T] →
            2 ^ k / (1024 * (k + 1)) < out.size := by
  obtain ⟨c, hc, hs⟩ := ModulusCounter.exists_linear_circuit k
  obtain ⟨T, hT, hh⟩ := exists_hard_counter_power k hk
  have he : c.eval interpretation = ModulusCounter.power (k := k) 1 := funext hc
  refine ⟨c, by omega, he ▸ ModulusCounter.power_bijective, T, hT, fun out hout => hh out ?_⟩
  rwa [he, ModulusCounter.iterate_power] at hout

/-- Exponents below `ModulusCounter.period k` whose power has a circuit of size at most `q`. -/
noncomputable def easyCounterPowers (k q : ℕ) : Finset (Fin (ModulusCounter.period k)) :=
  Finset.univ.filter fun T => ModulusCounter.power (k := k) T.val ∈
    Circuit.functionsAtMost interpretation (k + k) (k + k) q

/-- Exponents below `ModulusCounter.period k` whose power requires more than `q` gates. -/
noncomputable def hardCounterPowers (k q : ℕ) : Finset (Fin (ModulusCounter.period k)) :=
  Finset.univ \ easyCounterPowers k q

/-- An exponent `T < ModulusCounter.period k` belongs to `easyCounterPowers k q` iff
`ModulusCounter.power T.val` is computed by a circuit of size at most `q`. -/
theorem mem_easyCounterPowers (k q : ℕ) (T : Fin (ModulusCounter.period k)) :
    T ∈ easyCounterPowers k q ↔
      ∃ c : Circuit signature (k + k) (k + k),
        c.size ≤ q ∧ c.Computes interpretation (ModulusCounter.power T.val) := by
  classical
  simp only [easyCounterPowers, Finset.mem_filter, Finset.mem_univ, true_and,
    Circuit.mem_functionsAtMost_iff]

private theorem easyCounterPowers_card_le (k q : ℕ) :
    (easyCounterPowers k q).card ≤ signature.orderedBudget (k + k) (k + k) q := by
  classical
  calc
    _ = ((easyCounterPowers k q).image (fun T => ModulusCounter.power (k := k) T.val)).card :=
      (Finset.card_image_of_injective _ ModulusCounter.powers_injective).symm
    _ ≤ _ := (Finset.card_le_card fun _ ht => by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hT).2).trans (Circuit.card_functionsAtMost_le interpretation)

/-- At least `ModulusCounter.period k - signature.orderedBudget (k + k) (k + k) q` exponents below
`ModulusCounter.period k` require more than `q` gates. -/
theorem hardCounterPowers_card_ge (k q : ℕ) :
    ModulusCounter.period k - signature.orderedBudget (k + k) (k + k) q ≤
      (hardCounterPowers k q).card := by
  classical
  rw [hardCounterPowers, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  exact Nat.sub_le_sub_left (easyCounterPowers_card_le k q) _

/-- **Almost every counter power is hard.** At most a `2 ^ (-2 ^ (k - 1))` fraction of exponents
below `ModulusCounter.period k` have circuits of size at most `lowerBudget k`. -/
theorem almost_all_counter_powers_hard (k : ℕ) (hk : 64 ≤ k) :
    (easyCounterPowers k (lowerBudget k)).card * 2 ^ (2 ^ (k - 1)) ≤
      ModulusCounter.period k := by
  let E := 3 * lowerBudget k + (k + 2) * (2 * lowerBudget k + (k + k) + 1)
  have heasy : (easyCounterPowers k (lowerBudget k)).card ≤ 2 ^ E :=
    (easyCounterPowers_card_le k _).trans
      (boolean_orderedBudget_le_pow _ _ _ _ (lowerBudget_wire_bound k hk))
  have he : E + 2 ^ (k - 1) + k ≤ 2 ^ k - 1 := by
    have := lowerBudget_description_margin k hk
    dsimp [E] at this ⊢
    omega
  have hl := Chebyshev.two_pow_le_mul_lcmUpto (2 ^ k - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))] at hl
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ k) ?_ (by positivity)
  calc ((easyCounterPowers k (lowerBudget k)).card * 2 ^ (2 ^ (k - 1))) * 2 ^ k
      ≤ (2 ^ E * 2 ^ (2 ^ (k - 1))) * 2 ^ k := by gcongr
    _ ≤ 2 ^ (2 ^ k - 1) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) he
    _ ≤ ModulusCounter.period k * 2 ^ k := by
      simpa only [ModulusCounter.period, Nat.mul_comm] using hl

/-- For `k ≥ 64`, more than half of the exponents below `ModulusCounter.period k` lie in
`hardCounterPowers k (lowerBudget k)`. -/
theorem counter_powers_average_complexity (k : ℕ) (hk : 64 ≤ k) :
    ModulusCounter.period k < 2 * (hardCounterPowers k (lowerBudget k)).card := by
  classical
  have hcard :=
    Finset.card_sdiff_add_card_eq_card (s := easyCounterPowers k (lowerBudget k))
      (Finset.subset_univ _)
  rw [← hardCounterPowers, Finset.card_univ, Fintype.card_fin] at hcard
  have halmost := almost_all_counter_powers_hard k hk
  have hpow : 2 < 2 ^ (2 ^ (k - 1)) :=
    (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_lt_pow_right (by decide) (Nat.one_lt_two_pow (by omega))
  have hpos : 0 < ModulusCounter.period k := Nat.lcmUpto_pos _
  by_contra! hle
  have h1 : 0 < (easyCounterPowers k (lowerBudget k)).card := by omega
  have h2 : 2 * (easyCounterPowers k (lowerBudget k)).card <
      (easyCounterPowers k (lowerBudget k)).card * 2 ^ (2 ^ (k - 1)) := by
    calc
      2 * (easyCounterPowers k (lowerBudget k)).card =
          (easyCounterPowers k (lowerBudget k)).card * 2 := Nat.mul_comm _ _
      _ < (easyCounterPowers k (lowerBudget k)).card * 2 ^ (2 ^ (k - 1)) :=
        Nat.mul_lt_mul_of_pos_left hpow h1
  omega

/-- All powers `ModulusCounter.power T` for `T < M` with `M ≤ ModulusCounter.period k` are
pairwise distinct. -/
theorem distinct_counter_powers_up_to {M : ℕ} (hM : M ≤ ModulusCounter.period k) :
    Function.Injective (fun T : Fin M => ModulusCounter.power (k := k) T.val) :=
  fun S T h => Fin.ext <| congrArg (fun a : Fin (ModulusCounter.period k) => a.val) <|
    ModulusCounter.powers_injective (a₁ := ⟨S.val, S.isLt.trans_le hM⟩)
      (a₂ := ⟨T.val, T.isLt.trans_le hM⟩) h

/-- If `signature.orderedBudget (k + k) (k + k) q < M` and `M ≤ ModulusCounter.period k`, some
exponent `T < M` requires more than `q` gates. -/
theorem exists_hard_counter_power_up_to {M q : ℕ} (hM : M ≤ ModulusCounter.period k)
    (large : signature.orderedBudget (k + k) (k + k) q < M) :
    ∃ T < M, ∀ out : Circuit signature (k + k) (k + k),
      out.Computes interpretation (ModulusCounter.power (k := k) T) → q < out.size := by
  classical
  obtain ⟨_, ht, hh⟩ := Circuit.exists_hard_in_family (G := q) interpretation
    (Finset.univ.image fun T : Fin M => ModulusCounter.power (k := k) T.val)
    (by rwa [Finset.card_image_of_injective _ (distinct_counter_powers_up_to hM),
      Finset.card_univ, Fintype.card_fin])
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨T.val, T.isLt, fun out hcomp => not_le.mp fun hn => hh out hn hcomp⟩

end Cslib.Circuits.Boolean.Iteration

end
