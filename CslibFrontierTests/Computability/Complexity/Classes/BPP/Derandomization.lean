/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs
import CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW
import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# BPP Derandomization, NW Designs, and Targeted HSG Witnesses

Consolidated concrete boundary witnesses for hardness tradeoffs, NW polynomial designs, and
targeted HSGs.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs

open Filter Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Necessity of `hsurj`: `∅ ∈ BPP encBool`, yet `encBool` encodes every input to length `1`, so
`hsurj` fails and `∅ ∉ InfinitelyOften encBool (P encBool)`. -/
example :
    (∅ : Set Bool) ∈ BPP encBool ∧
    ¬ (∀ᶠ N : ℕ in atTop, ∃ b : Bool, (encBool b).length = N) ∧
    (∅ : Set Bool) ∉ InfinitelyOften encBool (P encBool) := by
  have hBPP : (∅ : Set Bool) ∈ BPP encBool :=
    P_subset_BPP ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  refine ⟨hBPP, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    obtain ⟨b, hb⟩ := hN (max N 2) (le_max_left _ _)
    have hlen : (encBool b).length = 1 := rfl
    omega
  · rintro ⟨B, -, hio⟩
    obtain ⟨n, hn, ⟨b, hb⟩, -⟩ := (frequently_atTop.mp hio) 2
    have hlen : (encBool b).length = 1 := rfl
    omega

/-- A genuinely partial promise problem (`[] ∉ Q.yes ∪ Q.no`) that is in `PromiseBPP encBits` and
inhabits every slice of length `N ≥ 1`. -/
example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 4 : ℝ) * n) ≤ complexity interpretation (single (L.slice n))) :
    let Q : PromiseProblem (List Bool) :=
      { yes := {x | x ≠ [] ∧ x.headD false = true}
        no := {x | x ≠ [] ∧ x.headD false = false}
        disjoint := by
          rw [Set.disjoint_left]
          intro x ⟨_, h1⟩ ⟨_, h2⟩
          rw [h1] at h2
          exact Bool.noConfusion h2 }
    ([] ∉ Q.yes ∧ [] ∉ Q.no) ∧ Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  intro Q
  have hQ : Q ∈ PromiseBPP encBits := by
    refine ⟨0, fun p => p.1.headD false, by fun_prop, fun x => ?_⟩
    constructor
    · rintro ⟨_, hhead⟩
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, hhead, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    · rintro ⟨_, hhead⟩
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, hhead, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
  have hinh : ∀ᶠ N : ℕ in atTop,
      ∃ a : List Bool, (a ∈ Q.yes ∨ a ∈ Q.no) ∧ (encBits a).length = N := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    refine ⟨List.replicate N true, Or.inl ⟨?_, ?_⟩, by simp⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · cases N with
      | zero => omega
      | succ m => simp [List.replicate_succ]
  exact ⟨⟨by simp [Q], by simp [Q]⟩,
    PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity hL (by norm_num) hard
      encBits Q hQ hinh⟩

end CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW

open Cslib Cslib.Complexity Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM

/-! ### Concrete evaluation of `evalPolyMod`, `polyRestrict`, `polyNWGen` -/

example : evalPolyMod 0 2 5 1 = 0 := rfl

-- Over `ZMod 3`, `j = 5 = 2 + 1 * 3` represents `2 + x (mod 3)`.
example : evalPolyMod 3 1 5 0 = 2 := rfl
example : evalPolyMod 3 1 5 1 = 0 := rfl
example : evalPolyMod 3 1 5 2 = 1 := rfl

-- Seed with true bits at positions 2 and 7; block `j = 5` reads positions 2, 3, 7.
example :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    let z : List Bool := [false, false, true, false, false, false, false, true, false]
    polyRestrict 3 3 1 5 z = [true, false, true] ∧
      polyNWGen 3 3 1 4 parity z = [false, true, true, false] := ⟨rfl, rfl⟩

/-! ### Agreement between executable primitives and abstract Nisan–Wigderson definitions -/

example (z : Fin 9 → Bool) :
    List.ofFn ((polyNWDesign Nat.prime_three (le_refl 3) (by decide : 6 ≤ 3 ^ (1 + 1))).restrict
      ⟨5, by decide⟩ z) = polyRestrict 3 3 1 5 (List.ofFn z) :=
  ofFn_restrict_polyNWDesign Nat.prime_three (le_refl 3) (by decide) ⟨5, by decide⟩ z

example (z : Fin 9 → Bool) :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    List.ofFn (generator (polyNWDesign Nat.prime_three (le_refl 3) (by decide : 4 ≤ 3 ^ (1 + 1)))
      (fun u => parity (List.ofFn u)) z) =
      polyNWGen 3 3 1 4 parity (List.ofFn z) :=
  ofFn_generator_polyNWDesign Nat.prime_three (le_refl 3) (by decide) _ z

/-! ### Polynomial-time certificate instantiations -/

example :
    ComputableInPolyTime (fun z : List Bool => polyRestrict 3 3 1 5 z) encBits encBits :=
  computableInPolyTime_polyRestrict (.const 3) (.const 3) (.const 1) (.const 5) .id'

example :
    ComputableInPolyTime (fun p : ℕ => evalPolyMod p 1 5 2) encUnary encUnary :=
  computableInPolyTime_evalPolyMod .id' (.const 1) (.const 5) (.const 2)

example :
    ComputableInPolyTime (fun z : List Bool => polyNWGen 3 3 1 4 (fun _ => true) z)
      encBits encBits :=
  computableInPolyTime_polyNWGen (.const 3) (.const 3) (.const 1) (.const 4) (.const true) .id'

end CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete targeted-HSG, witness-refuter, and non-witness checks -/

/-- On a 1-random-bit predicate accepting iff the first random bit is `true` (exact `1 / 2`
acceptance density on every input), `[[true]]` is a targeted HSG (and hence frequently targeted),
while `[[false]]` is not. -/
example :
    let V : List Bool × List Bool → Bool := fun p => p.2.headD false
    IsTargetedHSG (Polynomial.C 1) V (fun _ => [[true]]) ∧
      IsFrequentlyTargetedHSG (Polynomial.C 1) V (fun _ => [[true]]) ∧
      ¬ IsTargetedHSG (Polynomial.C 1) V (fun _ => [[false]]) := by
  intro V
  have hhit : IsTargetedHSG (Polynomial.C 1) V (fun _ => [[true]]) :=
    ⟨ComputableInPolyTime.const [[true]], fun _ r hr => by simp_all,
      fun _ _ => ⟨[true], by simp, rfl⟩⟩
  refine ⟨hhit, hhit.isFrequentlyTargetedHSG, ?_⟩
  rintro ⟨_, _, h⟩
  have hacc : acceptCount V [] 1 = 1 := by decide
  obtain ⟨r, hr, hV⟩ := h [] (by simp [hacc])
  simp only [List.mem_singleton] at hr
  subst hr
  simp [V] at hV

/-- On the same 1-random-bit predicate, outputting `[true]` is a valid witness refuter, whereas
outputting `[false]` fails to refute. -/
example :
    let V : List Bool × List Bool → Bool := fun p => p.2.headD false
    IsWitnessRefuter (Polynomial.C 1) V (fun _ => [true]) ∧
      ¬ IsWitnessRefuter (Polynomial.C 1) V (fun _ => [false]) := by
  intro V
  refine ⟨⟨ComputableInPolyTime.const [true], fun _ _ => ⟨by simp, rfl⟩⟩, ?_⟩
  rintro ⟨_, href⟩
  have hacc : acceptCount V [] 1 = 1 := by decide
  obtain ⟨_, hV⟩ := href [] (by simp [hacc])
  simp [V] at hV

end CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
