/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Bounded adaptive loops of clean oracle phases

A loop of clean phases is a clean phase when one invariant bounds the encoded size of every
reachable state. Unlike closed loops, an adaptive loop with an external oracle cannot presample
its randomness: every iteration may query the shared stateful oracle, and its replies may be
arbitrarily long. The loop therefore runs the step machine itself, once per iteration, with a
unary counter stored beside the state; the counter stops the loop after exactly the requested
number of steps and the final round executes no step.

The invariant quantifies over every result possible for some stateful handler, so it holds for
every shared oracle. Storage growth is controlled by the client's size bound, not assumed.

## Main results

* `IsTidyOraclePPTOn.iterate_spec`: certify a bounded loop and its final
  supported invariant.
* `IsTidyOraclePPTOn.iterateWith_spec`: the step may capture the input.
* `ComputesTidilyInTimeOn.iterate_to_zero`: a countdown loop at an explicit clock, the counter
  in the state.

## References

Adapts Computability/Probabilistic/Adaptive.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8` to open oracles, running the probabilistic oracle
version of the tidy `iterateWhile` loop instead of presampled coins.
-/

public section

namespace Turing.MultiTapePTM.Internal.Oracle

open Cslib Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

variable {Operation α σ : Type} [DecidableEq Operation] {input : α ↪ List Bool}
  {stateEncoding : σ ↪ List Bool}

namespace IsTidyOraclePPTOn

omit [DecidableEq Operation] in
/-- Counting down a stored counter commutes the word loop with the state loop. -/
private theorem iterate_countdown {β : Type} (encode : ℕ × σ → β)
    (step : σ → FunctionOracleComp Operation σ) (wordStep : β → FunctionOracleComp Operation β)
    (hstep : ∀ c state, wordStep (encode (c + 1, state)) =
      (fun next => encode (c, next)) <$> step state) (c count : ℕ) (state : σ) :
    OracleComp.iterate count wordStep (encode (c + count, state)) =
      (fun final => encode (c, final)) <$> OracleComp.iterate count step state := by
  induction count generalizing state with
  | zero => simp
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, ← Nat.add_assoc, hstep,
      bind_map_left, map_bind]
    simp only [ih]

/-- A bounded loop of a clean step is clean when one invariant bounds every reachable state.
The invariant holds for every possible result under every stateful oracle, and it is also
established for the final state. -/
theorem iterate_spec {initial : α → σ} {count : α → ℕ}
    {step : σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsTidyOraclePPTOn stateEncoding stateEncoding step)
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ OracleComp.support (step state), invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    IsTidyOraclePPTOn input stateEncoding
        (fun a => OracleComp.iterate (count a) step (initial a)) ∧
      ∀ a, ∀ state ∈ OracleComp.support (OracleComp.iterate (count a) step (initial a)),
        invariant a (count a) state := by
  classical
  refine ⟨?_, fun a => OracleComp.iterate_invariant (invariant a) (hbase a)
    (fun i state hi hstate => hpreserve a i state hi hstate)⟩
  have hops := hstep.1
  let encode : ℕ × σ ↪ List Bool := encProd encUnary stateEncoding
  let body (pair : ℕ × σ) : FunctionOracleComp Operation (List Bool) :=
    if pair.1 = 0 then pure [] else (fun next => encode (pair.1 - 1, next)) <$> step pair.2
  have hbody : IsTidyOraclePPTOn encode encBits body := by
    apply ite (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.fst encUnary stateEncoding) (.const 0))
    · exact of_computableInPolyTime (.const [])
    · apply (hstep.preprocess (ComputableInPolyTime.snd encUnary stateEncoding)).map_with
      exact (ComputableInPolyTime.of_eq (encIn := encode) (encOut := encBits) (f := encode)
        fun _ => rfl).comp
        ((ComputableInPolyTime.unary_sub.comp
          (((ComputableInPolyTime.fst encUnary stateEncoding).comp
            (ComputableInPolyTime.fst encode stateEncoding)).prod (.const 1))).prod
          (ComputableInPolyTime.snd encode stateEncoding))
  obtain ⟨_, kB, Body, hfiniteB, machine, cB, dB, hmachine⟩ := hbody
  let wordStep : List Bool → FunctionOracleComp Operation (List Bool) :=
    Function.extend encode body (fun _ => pure [])
  have hwordStep (pair : ℕ × σ) : wordStep (encode pair) = body pair :=
    encode.injective.extend_apply _ _ pair
  have hencode (pair : ℕ × σ) :
      (encode pair).length = 2 * pair.1 + 1 + (stateEncoding pair.2).length := by
    simp only [encode, length_encProd, encUnary_apply, List.length_replicate]
  have hloop (c count : ℕ) (state : σ) :
      OracleComp.iterate count wordStep (encode (c + count, state)) =
        (fun final => encode (c, final)) <$> OracleComp.iterate count step state :=
    iterate_countdown encode step wordStep (fun c state => by
      rw [hwordStep]
      simp only [body, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]) c count state
  obtain ⟨_, kp, Prepare, hfiniteP, prepare, cp, dp, hprepare⟩ :=
    of_computableInPolyTime (Operation := Operation)
      ((ComputableInPolyTime.of_eq (encIn := encode) (encOut := encBits) (f := encode)
        fun _ => rfl).comp (hcount.prod hinitial))
  let tp (a : α) : ℕ := cp * ((input a).length + 1) ^ dp
  let bound (a : α) : ℕ := 2 * count a + 1 + size a
  let roundTime (a : α) : ℕ := cB * (bound a + 1) ^ dB
  let loopTime (a : α) : ℕ := (count a + 1) * (roundTime a + 10 * bound a + 23) + 8 * bound a + 17
  have hfinal : IsTidyOraclePPTOn input encode
      (fun a => (fun final => (0, final)) <$> OracleComp.iterate (count a) step (initial a)) := by
    refine of_polyBounded ((machine.iterateWhile true).tidyComp prepare true)
      (time := fun a => 5 * tp a + loopTime a + 9) (by growth_poly) fun a => ?_
    let start := encode (count a, initial a)
    have hrun : (machine.iterateWhile true).ComputesTidily start (loopTime a)
        (OracleComp.iterate (count a) wordStep start) := by
      refine ComputesTidily.iterateWhile true
        (fun n word => ∃ state, word = encode (count a - n, state) ∧ invariant a n state)
        ⟨initial a, by simp [start], hbase a⟩ ?_ ?_ ?_ ?_
      · rintro n hn word ⟨state, rfl, hstate⟩
        rw [hwordStep]
        have hlength := hencode (count a - n, state)
        have hsize := hbound a n state hn.le hstate
        refine ((hmachine (count a - n, state)).mono ?_).congr fun State oracle s => ?_
        · exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by dsimp only [bound]; lia) dB)
        · simp only [coe_encBits, id_map]
      · rintro n hn word ⟨state, rfl, hstate⟩ State oracle s s' next hnext
        rw [hwordStep] at hnext
        have hpositive : count a - n ≠ 0 := by lia
        simp only [body, hpositive, ↓reduceIte] at hnext
        have hnext' := ProbOracleComp.mem_support_of_mem oracle hnext
        obtain ⟨final, hfinal, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext'
        refine ⟨⟨final, by rw [Nat.sub_sub], hpreserve a n state hn hstate final hfinal⟩, ?_⟩
        simp [encode, encProd_apply, delimit]
      · rintro word ⟨state, rfl, hstate⟩
        have hlength := hencode (count a - count a, state)
        have hsize := hbound a (count a) state le_rfl hstate
        refine ((hmachine (count a - count a, state)).mono ?_).congr fun State oracle s => ?_
        · exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by dsimp only [bound]; lia) dB)
        · simp only [body, Nat.sub_self, ↓reduceIte, coe_encBits,
            id_map]
      · rintro n hn word ⟨state, rfl, hstate⟩
        rw [hencode]
        have := hbound a n state hn hstate
        dsimp only [bound]
        lia
    have hprepare' : prepare.ComputesTidily (input a) (tp a) (pure start) := by
      simpa only [coe_encBits, id_eq, map_pure, Function.comp_apply]
        using hprepare a
    have hcomp := hprepare'.comp true
      (prog₂ := fun _ => OracleComp.iterate (count a) wordStep start)
      (t₂ := loopTime a) (fun word State oracle s s' hword => by
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hword
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hword
        exact hrun)
    have hstart : start = encode (0 + count a, initial a) := by simp [start]
    rw [pure_bind, hstart, hloop] at hcomp
    simpa only [Functor.map_map] using hcomp
  simpa only [Functor.map_map, id_map'] using
    hfinal.map (ComputableInPolyTime.snd encUnary stateEncoding)

/-- The loop body may capture the original input. The joint step certificate charges for both
that input and the changing state; the client invariant describes only the changing state. -/
theorem iterateWith_spec {initial : α → σ} {count : α → ℕ}
    {step : α → σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsTidyOraclePPTOn (encProd input stateEncoding) stateEncoding
      (fun pair => step pair.1 pair.2))
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ OracleComp.support (step a state), invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    IsTidyOraclePPTOn input stateEncoding
        (fun a => OracleComp.iterate (count a) (step a) (initial a)) ∧
      ∀ a, ∀ state ∈ OracleComp.support (OracleComp.iterate (count a) (step a) (initial a)),
        invariant a (count a) state := by
  refine ⟨?_, fun a => OracleComp.iterate_invariant (invariant a) (hbase a)
    (fun i state hi hstate => hpreserve a i state hi hstate)⟩
  let packedStep (pair : α × σ) : FunctionOracleComp Operation (α × σ) :=
    (fun next => (pair.1, next)) <$> step pair.1 pair.2
  have hpacked := (iterate_spec (step := packedStep) hcount
    (ComputableInPolyTime.id'.prod hinitial)
    (hstep.pair (ComputableInPolyTime.fst input stateEncoding))
    (fun a i pair => pair.1 = a ∧ invariant a i pair.2) (fun a => ⟨rfl, hbase a⟩)
    (by
      rintro a i ⟨captured, state⟩ hi ⟨rfl, hstate⟩ next hnext
      obtain ⟨value, hvalue, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact ⟨rfl, hpreserve captured i state hi hstate value hvalue⟩)
    (size := fun a => 2 * (input a).length + size a + 1)
    ((((PolyBounded.const 2).mul .self).add hsize).add (.const 1))
    (by
      rintro a i ⟨captured, state⟩ hi ⟨rfl, hstate⟩
      simp only [length_encProd]
      have := hbound captured i state hi hstate
      lia)).1
  refine (hpacked.map (ComputableInPolyTime.snd input stateEncoding)).congr ?_
  intro a State oracle s
  rw [OracleComp.iterate_map (count a) (step a) packedStep (fun state => (a, state))
    (fun _ => rfl) (initial a)]
  simp only [Functor.map_map, id_map']

/-- Captured-input steps may grow by a polynomially bounded amount depending on that input,
for every possible next state under every stateful oracle. -/
theorem iterateWith_of_bounded_growth {initial : α → σ} {count : α → ℕ}
    {step : α → σ → FunctionOracleComp Operation σ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsTidyOraclePPTOn (encProd input stateEncoding) stateEncoding
      (fun pair => step pair.1 pair.2))
    {growth : α → ℕ} (hpoly : PolyBounded (fun a => (input a).length) growth)
    (hgrowth : ∀ a state, ∀ next ∈ OracleComp.support (step a state),
      (stateEncoding next).length ≤ (stateEncoding state).length + growth a) :
    IsTidyOraclePPTOn input stateEncoding
      (fun a => OracleComp.iterate (count a) (step a) (initial a)) := by
  refine (iterateWith_spec hcount hinitial hstep
    (fun a i state => (stateEncoding state).length ≤
      (stateEncoding (initial a)).length + i * growth a)
    (by simp) ?_ (hinitial.polyBounded_length.add
      ((Turing.MultiTapeTM.ComputableInPolyTime.polyBounded hcount).mul hpoly)) ?_).1
  · intro a i state _ hstate next hnext
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
      (hgrowth a state next hnext).trans (Nat.add_le_add_right hstate _)
  · intro a i state hi hstate
    exact hstate.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

end IsTidyOraclePPTOn

/-- **A countdown loop at an explicit clock.** If one machine tidily computes `step` within
`tStep x` steps, another tidily writes `[]` when the counter `remaining x` is `0` and `[true]`
otherwise within `tTest x` steps, each supported transition decreases a positive counter by one,
and an invariant bounds `2 * tTest x + tStep x` by `tRound a` and the encoded state by `L a` on
every reachable state, then one machine tidily performs all `remaining a` rounds within
`(remaining a + 1) * (tRound a + 10 * L a + 33) + 8 * L a + 17` steps. The test counts twice
because in the last round the tester also writes the empty word that stops the loop. The counter
is part of the state, in the client's own encoding. A state encoding is nonempty so that a blank
output can stop the machine. -/
theorem ComputesTidilyInTimeOn.iterate_to_zero {σ Operation : Type} [DecidableEq Operation]
    {enc : σ ↪ List Bool} {step : σ → FunctionOracleComp Operation σ} {remaining : σ → ℕ}
    {tTest tStep tRound L : σ → ℕ}
    (hstep : ComputesTidilyInTimeOn enc enc tStep step) (hne : ∀ a, enc a ≠ [])
    (htest : ComputesTidilyInTimeOn enc encBits tTest
      (fun x => (pure (if remaining x = 0 then [] else [true]) :
        FunctionOracleComp Operation (List Bool))))
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ OracleComp.support (step a),
      remaining b + 1 = remaining a)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 a)
    (hpreserve : ∀ a i x, i < remaining a → inv a i x →
      ∀ y ∈ OracleComp.support (step x), inv a (i + 1) y)
    (htime : ∀ a i x, i ≤ remaining a → inv a i x → 2 * tTest x + tStep x ≤ tRound a)
    (hbound : ∀ a i x, i ≤ remaining a → inv a i x → (enc x).length ≤ L a) :
    ComputesTidilyInTimeOn enc enc
      (fun a => (remaining a + 1) * (tRound a + 10 * L a + 33) + 8 * L a + 17)
      (fun a => OracleComp.iterate (remaining a) step a) := by
  classical
  obtain ⟨hops, _, _, _, M, hM⟩ := hstep
  obtain ⟨_, _, _, _, T, hT⟩ := htest
  refine ⟨hops, _, _, inferInstance, (itePTM T M T).iterateWhile true, fun a => ?_⟩
  let test (x : σ) : List Bool := if remaining x = 0 then [] else [true]
  have hT' (x : σ) : T.ComputesTidily (enc x) (tTest x) (pure (test x)) := by
    simpa only [coe_encBits, id_map] using hT x
  let program (w : List Bool) : FunctionOracleComp Operation (List Bool) :=
    Function.extend enc (fun x => enc <$> step x) (fun _ => pure []) w
  have hprog (x : σ) : program (enc x) = enc <$> step x :=
    enc.injective.extend_apply _ _ x
  let active (n : ℕ) (w : List Bool) := ∃ x, w = enc x ∧
    remaining x + n = remaining a ∧ inv a n x
  have hround (x : σ) (n : ℕ) (hn : n ≤ remaining a) (hx : inv a n x) :
      (itePTM T M T).ComputesTidily (enc x) (tRound a + 10)
        (if test x = [] then pure [] else enc <$> step x) := by
    have h := ComputesTidily.ite (hT' x) (fun _ => hM x) (fun hw => by simpa [hw] using hT' x)
    have ht := htime a n x hn hx
    refine h.mono ?_
    by_cases hz : remaining x = 0 <;> simp [test, hz] <;> omega
  have hlo := ComputesTidily.iterateWhile (tm := itePTM T M T) true (step := program) active
    (r := remaining a) (t := tRound a + 10) (L := L a) (w₀ := enc a)
    ⟨a, rfl, by omega, hbase a⟩ (by
      rintro n hn _ ⟨x, rfl, hr, hx⟩
      have hpos : remaining x ≠ 0 := by omega
      simpa only [hprog, test, hpos, ↓reduceIte, reduceCtorEq] using hround x n hn.le hx) (by
      rintro n hn _ ⟨x, rfl, hr, hx⟩ _ oracle s s' w hw
      rw [hprog] at hw
      obtain ⟨y, hy, rfl⟩ :=
        OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.mem_support_of_mem oracle hw)
      have hd := hdec x (by omega) y hy
      exact ⟨⟨y, rfl, by omega, hpreserve a n x hn hx y hy⟩, hne y⟩) (by
      rintro _ ⟨x, rfl, hr, hx⟩
      have hz : remaining x = 0 := by omega
      simpa only [test, hz, ↓reduceIte] using hround x _ le_rfl hx) (by
      rintro n hn _ ⟨x, rfl, _, hx⟩
      exact hbound a n x hn hx)
  rw [OracleComp.iterate_map (remaining a) step program enc hprog a] at hlo
  refine hlo.mono (le_of_eq ?_)
  ring

/-- If each supported transition decreases a positive counter by one, one native
word machine performs all the rounds in time linear in their number and polynomial in
the maximum active state length. The only operation required on the counter is a test for
zero. A state encoding is nonempty so that a blank output can stop the machine. -/
theorem IsTidyOraclePPTOn.exists_time_iterate_to_zero {σ Operation : Type} [DecidableEq Operation]
    {enc : σ ↪ List Bool} {step : σ → FunctionOracleComp Operation σ} {remaining size : σ → ℕ}
    (hp : IsTidyOraclePPTOn enc enc step) (hne : ∀ a, enc a ≠ [])
    (htest : ComputableInPolyTime (fun a => decide (remaining a = 0)) enc encBool)
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ OracleComp.support (step a),
      remaining b + 1 = remaining a)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 a)
    (hpreserve : ∀ a i x, i < remaining a → inv a i x →
      ∀ y ∈ OracleComp.support (step x), inv a (i + 1) y)
    (hbound : ∀ a i x, i ≤ remaining a → inv a i x → (enc x).length ≤ size a) :
    ∃ Q : ℕ → ℕ, Cslib.PolynomiallyBounded Q ∧
      ComputesTidilyInTimeOn enc enc (fun a => (remaining a + 1) * Q (size a))
        (fun a => OracleComp.iterate (remaining a) step a) ∧
      ∀ a z, z ∈ OracleComp.support (OracleComp.iterate (remaining a) step a) →
        (enc z).length ≤ size a := by
  classical
  let : Finite Operation := hp.1
  obtain ⟨c, d, hstep⟩ := hp.exists_tidy_clock
  have htest' : IsTidyOraclePPTOn enc encBits
      (fun x => (pure (if remaining x = 0 then [] else [true]) :
        FunctionOracleComp Operation (List Bool))) := by
    have h := IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Operation)
      ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
        (fun b : Bool => if b then ([] : List Bool) else [true])).comp htest)
    simpa only [Function.comp_apply, decide_eq_true_eq] using h
  obtain ⟨c', d', htest''⟩ := htest'.exists_tidy_clock
  let Q (n : ℕ) := 2 * (c' * (n + 1) ^ d') + c * (n + 1) ^ d + 18 * n + 50
  refine ⟨Q, by dsimp [Q]; fun_prop, ?_, fun a z hz => hbound a _ z le_rfl
    (OracleComp.iterate_invariant (inv a) (hbase a) (hpreserve a) z hz)⟩
  refine (ComputesTidilyInTimeOn.iterate_to_zero hstep hne htest'' hdec inv hbase hpreserve
    (tRound := fun a => 2 * (c' * (size a + 1) ^ d') + c * (size a + 1) ^ d) (L := size)
    (fun a i x hi hx => ?_) hbound).mono fun a => ?_
  · have hs := hbound a i x hi hx
    have h1 := Nat.mul_le_mul_left c' (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) d')
    have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) d)
    omega
  · dsimp only [Q]
    nlinarith [Nat.zero_le (remaining a * size a)]

end Turing.MultiTapePTM.Internal.Oracle
