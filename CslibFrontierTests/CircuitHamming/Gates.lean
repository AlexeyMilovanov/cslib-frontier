/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.Approximation.Hamming
import CslibFrontier.Computability.Circuit.Boolean.Hamming
import CslibFrontier.Computability.Circuit.Pointwise
import CslibFrontier.Foundations.BooleanAnalysis.HammingFourier
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Consolidated tests for Boolean circuit Hamming geometry, local approximation schemes,
Parseval/noise distance (`ρ = 0` separation boundary), and pointwise truth-table lifts. -/

namespace CslibFrontierTests.CircuitHamming.Gates

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-- The first input of two. -/
private abbrev y₀ : BooleanFunction 2 := fun x => x 0

/-- The second input of two. -/
private abbrev y₁ : BooleanFunction 2 := fun x => x 1

/-- Their exclusive or. -/
private abbrev yxor : BooleanFunction 2 := fun x => x 0 ^^ x 1

/-! ### Parities and projections -/

/-- The parities on `{0, 1}` and `{1, 2}` of three inputs differ on four of the eight inputs. -/
example : hammingDist (parityOn ({0, 1} : Finset (Fin 3))) (parityOn {1, 2}) = 4 := by
  have h : 2 * hammingDist (parityOn ({0, 1} : Finset (Fin 3))) (parityOn {1, 2}) =
      2 ^ Fintype.card (Fin 3) :=
    two_mul_hammingDist_parityOn (by decide)
  rw [Fintype.card_fin] at h
  omega

/-- The parity on the empty set is the constant `false`, at distance four from the parity of all
three inputs. -/
example : hammingDist (parityOn (∅ : Finset (Fin 3))) (parityOn Finset.univ) = 4 := by
  have h : 2 * hammingDist (parityOn (∅ : Finset (Fin 3))) (parityOn Finset.univ) =
      2 ^ Fintype.card (Fin 3) :=
    two_mul_hammingDist_parityOn (by decide)
  rw [Fintype.card_fin] at h
  omega

/-- Two projections on two inputs differ on two of the four inputs. -/
example : hammingDist y₀ y₁ = 2 := by
  have h : 2 * hammingDist y₀ y₁ = 2 ^ Fintype.card (Fin 2) :=
    two_mul_hammingDist_proj (by decide)
  rw [Fintype.card_fin] at h
  omega

/-- On three inputs, two projections differ on four of the eight inputs, and their relative
distance is one half. -/
example :
    hammingDist (fun x : BitString 3 => x 0) (fun x => x 2) = 4 ∧
    (hammingDist (fun x : BitString 3 => x 1) (fun x => x 2) : ℝ) / 2 ^ 3 = 1 / 2 := by
  refine ⟨?_, by
    simpa using hammingDist_proj_div (𝕜 := ℝ) (ι := Fin 3) (i := 1) (j := 2) (by decide)⟩
  have h : 2 * hammingDist (fun x : BitString 3 => x 0) (fun x => x 2) =
      2 ^ Fintype.card (Fin 3) :=
    two_mul_hammingDist_proj (by decide)
  rw [Fintype.card_fin] at h
  omega

/-! ### Conjunction and disjunction -/

/-- The sorting identity against the exclusive or (`3 + 1 = 2 + 2`), the conjunction/disjunction
geodesics between two projections, and the Lipschitz bound on disjunction. -/
example :
    hammingDist (fun x => y₀ x && y₁ x) yxor = 3 ∧
    hammingDist (fun x => y₀ x || y₁ x) yxor = 1 ∧
    hammingDist y₀ yxor = 2 ∧
    hammingDist y₁ yxor = 2 ∧
    hammingDist (fun x => y₀ x && y₁ x) yxor + hammingDist (fun x => y₀ x || y₁ x) yxor =
      hammingDist y₀ yxor + hammingDist y₁ yxor ∧
    hammingDist y₀ (fun x => y₀ x && y₁ x) = 1 ∧
    hammingDist (fun x => y₀ x && y₁ x) y₁ = 1 ∧
    hammingDist y₀ (fun x => y₀ x || y₁ x) + hammingDist (fun x => y₀ x || y₁ x) y₁ = 2 ∧
    hammingDist (fun x => y₀ x && (0 : BooleanFunction 2) x)
      (fun x => !y₀ x && (0 : BooleanFunction 2) x) = 0 ∧
    hammingDist y₀ (fun x => !y₀ x) = 4 ∧
    hammingDist (fun x => y₀ x || y₁ x) (fun x => yxor x || (0 : BooleanFunction 2) x) ≤
      hammingDist y₀ yxor + hammingDist y₁ (0 : BooleanFunction 2) :=
  ⟨by decide, by decide, by decide, by decide,
    hammingDist_and_add_hammingDist_or y₀ y₁ yxor,
    by decide, by decide,
    by rw [hammingDist_add_hammingDist_or]; decide,
    by decide, by decide,
    hammingDist_or_le y₀ yxor y₁ 0⟩

/-! ### Isometries -/

/-- Adding the exclusive or or negating both projections keeps their distance. -/
example :
    hammingDist (y₀ + yxor) (y₁ + yxor) = 2 ∧
    hammingDist (fun x => !y₀ x) (fun x => !y₁ x) = 2 :=
  ⟨by rw [hammingDist_add_right]; decide, by rw [hammingDist_not]; decide⟩

/-! ### The median -/

/-- The median of the three projections on three inputs is majority. -/
theorem median_proj : median (fun x : BitString 3 => x 0) (fun x => x 1) (fun x => x 2) =
    majority 3 := by
  funext x
  rw [median_apply_eq_majority]
  congr 1 with i
  fin_cases i <;> rfl

/-- Majority is between any two projections (`2 + 2 = 4`) and minimizes total distance to the
three projections (`6 ≤ 8`). -/
example :
    hammingDist (fun x : BitString 3 => x 0) (majority 3) = 2 ∧
    hammingDist (majority 3) (fun x : BitString 3 => x 1) = 2 ∧
    hammingDist (fun x : BitString 3 => x 0) (majority 3) +
      hammingDist (majority 3) (fun x : BitString 3 => x 1) = 4 ∧
    hammingDist (majority 3) (fun x : BitString 3 => x 0) +
      hammingDist (majority 3) (fun x : BitString 3 => x 1) +
      hammingDist (majority 3) (fun x : BitString 3 => x 2) = 6 ∧
    hammingDist (majority 3) (fun x : BitString 3 => x 0) +
      hammingDist (majority 3) (fun x : BitString 3 => x 1) +
      hammingDist (majority 3) (fun x : BitString 3 => x 2) ≤
        hammingDist (fun x : BitString 3 => x 0) (fun x : BitString 3 => x 0) +
        hammingDist (fun x : BitString 3 => x 0) (fun x : BitString 3 => x 1) +
        hammingDist (fun x : BitString 3 => x 0) (fun x : BitString 3 => x 2) :=
  ⟨by decide, by decide,
    by rw [← median_proj, hammingDist_add_hammingDist_median]; decide,
    by decide,
    by rw [← median_proj]; exact hammingDist_median_le _ _ _ _⟩

/-- The majority law, symmetry, associativity, and distributivity of `median`. -/
example :
    median y₀ y₀ y₁ = y₀ ∧
    median y₀ y₁ yxor = median yxor y₁ y₀ ∧
    median (median (fun x : BitString 3 => x 0) (majority 3) (fun x => x 1)) (majority 3)
        (fun x => x 2) =
      median (fun x => x 0) (majority 3) (median (fun x => x 1) (majority 3) (fun x => x 2)) ∧
    median (median y₀ y₁ yxor) (fun _ => true) y₀ =
      median (median y₀ (fun _ => true) y₀) (median y₁ (fun _ => true) y₀)
        (median yxor (fun _ => true) y₀) :=
  ⟨median_self_left y₀ y₁,
    by rw [median_swap_left, median_swap_right, median_swap_left],
    by decide,
    median_median_distrib _ _ _ _ _⟩

/-! ### Sharing -/

/-- Shifting majority on three inputs by each of its inputs: the shifts are pairwise half the cube
apart, cost together at most twelve gates more than majority, and lie at computational distance
between five and eight. -/
example :
    hammingDist (majority 3 + fun x => x 0) (majority 3 + fun x => x 1) = 4 ∧
    complexity interpretation (fun x o => majority 3 x + x o) ≤
      complexity interpretation (single (majority 3)) + 12 ∧
    circuitDist (majority 3 + fun x => x 0) (majority 3 + fun x => x 1) ≤ 8 ∧
    5 ≤ circuitDist (majority 3 + fun x => x 0) (majority 3 + fun x => x 1) ∧
    complexity interpretation (single (y₀ + y₁)) ≤
      complexity interpretation (single y₀) + 4 := by
  refine ⟨?_, complexity_add_projs_le (majority 3) id,
    by rw [circuitDist_add_proj]; exact circuitDist_proj_le 0 1,
    by rw [circuitDist_add_proj]; exact five_le_circuitDist_proj (by decide),
    complexity_add_proj_le y₀ 1⟩
  have h : 2 * hammingDist (majority 3 + fun x => x 0) (majority 3 + fun x => x 1) =
      2 ^ Fintype.card (Fin 3) :=
    two_mul_hammingDist_add_proj (majority 3) (by decide)
  rw [Fintype.card_fin] at h
  omega

/-! ### Boundary cases -/

/-- Boundary cases for zero shifts, self-distance of a projection, zero inputs, empty index types,
and coordinate flips. -/
example :
    complexity interpretation (fun (x : BitString 1) (o : Fin 0) =>
      (0 : BooleanFunction 1) x + x (Fin.elim0 o)) ≤
      complexity interpretation (single (0 : BooleanFunction 1)) ∧
    circuitDist (fun x : BitString 1 => x 0) (fun x => x 0) = 0 ∧
    circuitDist (fun x : BitString 1 => x 0) (fun x => x 0) ≤ 8 ∧
    hammingDist (fun _ : BitString 0 => true) (fun _ => false) = 1 ∧
    hammingDist (fun i : Empty => i.elim && i.elim) Empty.elim = 0 ∧
    median Empty.elim Empty.elim Empty.elim = Empty.elim ∧
    hammingDist (fun i : Fin 0 => (0 : Fin 0 → Bool) i && (0 : Fin 0 → Bool) i) 0 +
      hammingDist (fun i : Fin 0 => (0 : Fin 0 → Bool) i || (0 : Fin 0 → Bool) i) 0 =
      hammingDist (0 : Fin 0 → Bool) 0 + hammingDist (0 : Fin 0 → Bool) 0 ∧
    hammingDist (flipOn {0} ![true, false, false]) ![false, false, false] = 0 ∧
    hammingDist (flipOn {1} ![true, false, false]) ![false, false, false] = 2 := by
  refine ⟨complexity_add_projs_le (0 : BooleanFunction 1) Fin.elim0,
    circuitDist_self _, circuitDist_proj_le 0 0, by decide,
    hammingDist_eq_zero.2 (funext fun i => i.elim), funext fun i => i.elim,
    hammingDist_and_add_hammingDist_or 0 0 0, ?_⟩
  rw [hammingDist_flip, hammingDist_flip]
  decide

/-! ### Axioms -/

section
set_option linter.hashCommand false

/--
info: 'Cslib.BitString.median_assoc' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms median_assoc

/--
info: 'Cslib.BitString.median_median_distrib' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms median_median_distrib

end

end CslibFrontierTests.CircuitHamming.Gates

namespace CslibFrontierTests.CircuitHamming.Approximation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Approximation Finset

/-! ### Approximation by one-bit juntas -/

/-- The six functions of two bits that depend on at most one bit. -/
def junta : Fin 6 → BitString 2 → Bool :=
  ![fun _ => false, fun _ => true, fun s => s 0, fun s => s 1, fun s => !s 0, fun s => !s 1]

/-- The first junta within Hamming distance one of `g`, or the constant `false`. -/
def nearest (g : BitString 2 → Bool) : Fin 6 :=
  ((List.finRange 6).find? fun i => decide (hammingDist g (junta i) ≤ 1)).getD 0

/-- Approximate a gate by the first junta within distance one of its value on the juntas. -/
def approxJunta : Interpretation signature (Fin 6) := fun op a =>
  nearest fun s => interpretation op fun i => junta (a i) s

/-- The samples on which a gate and its junta approximation differ. -/
def juntaExceptions (op : signature.Op) (a : Fin (signature.Arity op) → Fin 6) :
    Finset (BitString 2) :=
  univ.filter fun s => interpretation op (fun i => junta (a i) s) ≠ junta (approxJunta op a) s

/-- Every gate errs on at most one of the four samples. -/
theorem card_juntaExceptions_le : ∀ op a, #(juntaExceptions op a) ≤ 1 := by
  intro op
  cases op with
  | const b => cases b <;> decide
  | not => decide
  | and => decide
  | or => decide

/-- Approximation by one-bit juntas on two inputs: every gate errs on at most one sample. -/
def juntaScheme : Scheme interpretation approxJunta junta (fun s => s) ![2, 3] where
  relation := Eq
  relation_trans := Eq.trans
  map_relation _ _ _ h := congrArg _ (funext h)
  errorCost _ := 1
  exceptions := juntaExceptions
  input_correct s i := by fin_cases i <;> rfl
  gate_correct op a s hs := by simpa [juntaExceptions] using hs
  exceptions_card_le := card_juntaExceptions_le

instance : DecidableRel juntaScheme.relation := fun u v => inferInstanceAs (Decidable (u = v))

/-- The exclusive or is at Hamming distance at least two from every one-bit junta. -/
theorem le_hammingDist_xor_junta (a : Fin 6) :
    2 ≤ hammingDist (fun s : BitString 2 => s 0 ^^ s 1) (junta a) := by
  fin_cases a <;> decide

/-- A one-gate circuit for the conjunction. -/
private def andCircuit : Circuit signature 2 1 :=
  ⟨.gate .empty ⟨.and, fun a => .input a⟩, fun _ => .gate 0⟩

/-- **The lower-bound principle in Hamming, counting, and uniform-weighted terms** for the
two-input exclusive or, together with the one-gate conjunction approximation error bound. -/
example :
    2 ≤ complexity interpretation (single fun x : BitString 2 => x 0 ^^ x 1) ∧
      2 ≤ 1 * complexity interpretation (single fun x : BitString 2 => x 0 ^^ x 1) ∧
      (1 / 2 : ℝ) ≤
        1 / 4 * complexity interpretation (single fun x : BitString 2 => x 0 ^^ x 1) ∧
      hammingDist (fun s : BitString 2 => s 0 && s 1)
        (junta (andCircuit.eval approxJunta ![2, 3] 0)) ≤ 1 := by
  refine ⟨?_,
    juntaScheme.le_mul_complexity univ _ (fun _ => le_rfl) fun a => by fin_cases a <;> decide,
    ?_,
    (juntaScheme.hammingDist_le_sum_errorCost id andCircuit fun _ => rfl).trans_eq rfl⟩
  · simpa using juntaScheme.le_mul_complexity_of_le_hammingDist id _
      (fun _ => le_rfl) le_hammingDist_xor_junta
  · refine juntaScheme.le_mul_complexity_of_le_sum_failures (μ := fun _ => 1 / 4)
      (fun _ => by norm_num) univ _ (fun op a => ?_) fun a => ?_
    · have h : ((#(juntaExceptions op a) : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast card_juntaExceptions_le op a
      change ∑ s ∈ juntaExceptions op a, (1 / 4 : ℝ) ≤ 1 / 4
      rw [sum_const, nsmul_eq_mul]
      nlinarith
    · have h : 2 ≤ #(juntaScheme.failures univ a fun s : BitString 2 => s 0 ^^ s 1) := by
        fin_cases a <;> decide
      have h' : (2 : ℝ) ≤ #(juntaScheme.failures univ a fun s : BitString 2 => s 0 ^^ s 1) := by
        exact_mod_cast h
      rw [sum_const, nsmul_eq_mul]
      linarith

/-! ### Exact evaluation on truth tables -/

/-- Exact evaluation on truth tables: the pointwise lift approximates exactly, with no
exceptions. -/
def exactScheme : Scheme interpretation (interpretation.pointwise (BitString 2))
    (fun (a : BitString 2 → Bool) s => a s) (fun s => s) (fun j x => x j) where
  relation := Eq
  relation_trans := Eq.trans
  map_relation _ _ _ h := congrArg _ (funext h)
  errorCost _ := 0
  exceptions _ _ := ∅
  input_correct _ _ := rfl
  gate_correct _ _ _ _ := rfl
  exceptions_card_le _ _ := le_rfl

/-- With no local errors, the decoded output of a circuit is the function it computes. -/
example : hammingDist (fun s : BitString 2 => s 0 && s 1)
    (andCircuit.eval (interpretation.pointwise (BitString 2)) (fun j x => x j) 0) = 0 :=
  Nat.le_zero.1 <| (exactScheme.hammingDist_le_sum_errorCost id andCircuit fun _ => rfl).trans_eq
    (by simp [exactScheme, andCircuit])

end CslibFrontierTests.CircuitHamming.Approximation

namespace CslibFrontierTests.CircuitHamming.Parseval

open Cslib Cslib.BitString Finset

/-! ### Parities -/

/-- Noise distance between distinct parities at `ρ = 1` (`1 / 2`) and `ρ = 1 / 2` (`5 / 64`), and
their relative Hamming distance read off the Fourier coefficients. -/
example :
    noiseDist 1 (parityOn ({0} : Finset (Fin 3))) (parityOn {1, 2}) = 1 / 2 ∧
      noiseDist (1 / 2) (parityOn ({0} : Finset (Fin 3))) (parityOn {1, 2}) = 5 / 64 ∧
      (hammingDist (parityOn ({0} : Finset (Fin 3))) (parityOn {1, 2}) : ℝ) / 2 ^ 3 = 1 / 2 := by
  refine ⟨by rw [noiseDist_parityOn 1 (by decide)]; norm_num,
    by rw [noiseDist_parityOn _ (by decide)]; norm_num, ?_⟩
  have h := noiseDist_one (parityOn ({0} : Finset (Fin 3))) (parityOn {1, 2})
  rw [noiseDist_parityOn 1 (by decide), Fintype.card_fin] at h
  rw [← h]
  norm_num

/-! ### The constants -/

/-- The two constants are at relative Hamming distance one, read off their Fourier
coefficients. -/
example : 1 / 4 * ∑ S : Finset (Fin 2), (fourierCoeff (fun _ => signVal false) S -
    fourierCoeff (fun _ => signVal true) S) ^ 2 = 1 := by
  rw [← hammingDist_div_eq_sum_fourierCoeff_sub_sq (fun _ : Fin 2 → Bool => false) fun _ => true]
  simp [hammingDist]
  norm_num

/-! ### Separation and the metric -/

/-- **Separation needs `ρ ≠ 0`**: at `ρ = 0` distinct parities have noise distance zero, whereas
at `ρ = 1 / 3` their noise distance is positive; `√D_1` is a metric and satisfies the triangle
inequality. -/
example (ρ : ℝ) :
    noiseDist 0 (parityOn ({0} : Finset (Fin 2))) (parityOn {1}) = 0 ∧
      parityOn ({0} : Finset (Fin 2)) ≠ parityOn {1} ∧
      0 < noiseDist (1 / 3) (parityOn ({0} : Finset (Fin 2))) (parityOn {1}) ∧
      (noiseMetricSpace (ι := Fin 2) one_ne_zero).dist (fun _ => false) (fun _ => true) = 1 ∧
      √(noiseDist ρ (parityOn ({0} : Finset (Fin 2))) (parityOn {1})) ≤
        √(noiseDist ρ (parityOn ({0} : Finset (Fin 2))) (parityOn {0, 1})) +
          √(noiseDist ρ (parityOn ({0, 1} : Finset (Fin 2))) (parityOn {1})) := by
  refine ⟨by rw [noiseDist_parityOn 0 (by decide)]; norm_num,
    fun h => absurd (congrFun h ![true, false]) (by decide),
    by rw [noiseDist_parityOn _ (by decide)]; norm_num,
    ?_,
    sqrt_noiseDist_triangle ρ _ _ _⟩
  have h : (hammingDist (fun _ : Fin 2 → Bool => false) fun _ => true : ℝ) / 2 ^ 2 = 1 := by
    simp [hammingDist]
    norm_num
  rw [noiseMetricSpace_dist, noiseDist_one, Fintype.card_fin, h, Real.sqrt_one]

end CslibFrontierTests.CircuitHamming.Parseval

namespace CslibFrontierTests.CircuitHamming.Pointwise

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Two inputs -/

/-- NAND on two inputs: a conjunction followed by a negation. -/
private def nand : Circuit signature 2 1 :=
  ⟨.gate (.gate .empty ⟨.and, fun a => .input a⟩) ⟨.not, fun _ => .gate 0⟩, fun _ => .gate 1⟩

/-- Lifted output of `nand` at projections, truth-table values, wire traces, `available`
membership, and `Computes` characterization. -/
example (b : Bool) :
    nand.eval (interpretation.pointwise (BitString 2)) (fun j x => x j) 0 =
      (fun x => !(x 0 && x 1)) ∧
    nand.eval (interpretation.pointwise (BitString 2)) (fun j x => x j) 0 ![true, true] = false ∧
    nand.eval (interpretation.pointwise (BitString 2)) (fun j x => x j) 0 ![true, false] = true ∧
    nand.program.trace (interpretation.pointwise (BitString 2)) (fun j x => x j)
      (.gate ⟨0, by decide⟩) = (fun x => x 0 && x 1) ∧
    nand.program.trace (interpretation.pointwise Bool) ![id, not] (.gate ⟨0, by decide⟩) b =
      false ∧
    (fun x : BitString 2 => x 0 && x 1) ∈ available interpretation nand.program ∧
    nand.Computes interpretation (single fun x => !(x 0 && x 1)) ∧
    ¬nand.Computes interpretation (single fun x => x 0 && x 1) := by
  refine ⟨by rw [Circuit.eval_pointwise_proj]; rfl, by decide, by decide,
    by rw [Program.trace_pointwise_proj]; rfl,
    by rw [Program.trace_pointwise_apply]; cases b <;> rfl,
    by rw [available_eq_range_trace_pointwise]; exact ⟨.gate ⟨0, by decide⟩, rfl⟩,
    by rw [Circuit.computes_iff_eval_pointwise_proj]; rfl, ?_⟩
  rw [Circuit.computes_iff_eval_pointwise_proj]
  intro h
  have := congrFun (congrFun h 0) ![true, true]
  exact absurd this (by decide)

/-! ### Three inputs and boundary cases -/

/-- A chain of two conjunctions on three inputs. -/
private def and3 : Circuit signature 3 1 :=
  ⟨.gate (.gate .empty ⟨.and, ![.input 0, .input 1]⟩) ⟨.and, ![.gate 0, .input 2]⟩,
    fun _ => .gate 1⟩

/-- The constant `true` on zero inputs. -/
private def trueConst : Circuit signature 0 1 :=
  ⟨.gate .empty ⟨.const true, Fin.elim0⟩, fun _ => .gate 0⟩

/-- Three-input conjunction chain, zero-input constant `true`, and empty-domain pointwise lift. -/
example (a : Fin 2 → Empty → Bool) :
    and3.eval (interpretation.pointwise (BitString 3)) (fun j x => x j) 0 =
      (fun x => x 0 && x 1 && x 2) ∧
    and3.Computes interpretation (single fun x => x 0 && x 1 && x 2) ∧
    trueConst.eval (interpretation.pointwise (BitString 0)) Fin.elim0 0 = (fun _ => true) ∧
    trueConst.Computes interpretation (single fun _ => true) ∧
    nand.eval (interpretation.pointwise Empty) a 0 = Empty.elim :=
  ⟨by rw [Circuit.eval_pointwise_proj]; rfl,
    by rw [Circuit.computes_iff_eval_pointwise_proj]; rfl,
    Circuit.eval_pointwise_proj trueConst interpretation 0 ▸ rfl,
    (Circuit.computes_iff_eval_pointwise_proj _ _ _).2 rfl,
    funext fun e => e.elim⟩

end CslibFrontierTests.CircuitHamming.Pointwise
