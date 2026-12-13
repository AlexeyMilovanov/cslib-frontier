/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Computability.Probabilistic.Repeat
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Replacing independent samples one coordinate at a time

`sequenceHybrid` draws an initial segment from a replacement source and the remaining segment
from the original source. `spliceTest` samples the surrounding coordinates and inserts one
challenge into the resulting list. Its adjacent-game laws expose the usual hybrid proof without
tuple-index bookkeeping, and apply to arbitrary discrete sample types.

## Main definitions

* `Cslib.Crypto.sequenceHybrid`: replace an initial segment of independent samples.
* `Cslib.Crypto.spliceTest`: insert one challenge between two independently sampled segments.
* `Cslib.Crypto.sequenceTest`: select one coordinate from a padded dyadic range.

## Main results

* `Cslib.Crypto.sequenceTest_gap`: an exact signed gap with the dyadic sampling-range loss.
* `Cslib.Crypto.sequenceTest_advantage`, `Cslib.Crypto.bind_sequenceTest_advantage`: the
  corresponding exact unsigned loss, including count zero and shared-setup samplers.
* `Cslib.Crypto.isPPTOn_sequenceTest`: a uniform strict PPT certificate, including padding indices.
* `Cslib.Crypto.ComputationallyIndistinguishable.replicate_bind`,
  `Cslib.Crypto.ComputationallyIndistinguishable.bind_replicate_bind`,
  `Cslib.Crypto.ComputationallyIndistinguishable.piFin`: parallel indistinguishability for
  independent, shared-setup, and fixed-length heterogeneous `Fin m` PPT samplers.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Section 5, Games 3–5.

Adapted from Crypto/Computational/Hybrid/Sequence.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the current nonnegative game API.

-/

@[expose] public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal

variable {α : Type}

/-- Replace the initial `split` samples of an independent sequence. -/
def sequenceHybrid (replacement original : ProbComp α) (count split : ℕ) : ProbComp (List α) := do
  let front ← OracleComp.replicate split replacement
  let back ← OracleComp.replicate (count - split) original
  return front ++ back

/-- Simulate all surrounding coordinates and insert the supplied challenge between them. -/
def spliceTest (replacement original : ProbComp α) (before after : ℕ)
    (test : List α → ProbComp Bool) (challenge : α) : ProbComp Bool := do
  let front ← OracleComp.replicate before replacement
  let back ← OracleComp.replicate after original
  test (front ++ challenge :: back)

@[simp] theorem sequenceHybrid_zero (replacement original : ProbComp α) (count : ℕ) :
    sequenceHybrid replacement original count 0 = OracleComp.replicate count original := by
  simp [sequenceHybrid]

@[simp] theorem sequenceHybrid_self (replacement original : ProbComp α) (count : ℕ) :
    sequenceHybrid replacement original count count = OracleComp.replicate count replacement := by
  simp [sequenceHybrid]

/-- An original challenge supplies the first draw of the remaining original segment. -/
theorem eval_spliceTest_original (replacement original : ProbComp α) (before after : ℕ)
    (test : List α → ProbComp Bool) :
    ProbComp.eval (original >>= spliceTest replacement original before after test) =
      ProbComp.eval (do
        let front ← OracleComp.replicate before replacement
        let back ← OracleComp.replicate (after + 1) original
        test (front ++ back)) := by
  simp only [pmf_norm, spliceTest, OracleComp.replicate_succ]
  exact PMF.bind_comm _ _ _

/-- A replacement challenge supplies the last draw of the replacement segment. -/
theorem eval_spliceTest_replacement (replacement original : ProbComp α) (before after : ℕ)
    (test : List α → ProbComp Bool) :
    ProbComp.eval (replacement >>= spliceTest replacement original before after test) =
      ProbComp.eval (do
        let front ← OracleComp.replicate (before + 1) replacement
        let back ← OracleComp.replicate after original
        test (front ++ back)) := by
  simp only [pmf_norm, spliceTest, OracleComp.replicate_snoc, List.append_assoc,
    List.singleton_append]
  exact PMF.bind_comm _ _ _

/-- Inserting an original challenge gives the earlier adjacent hybrid. -/
theorem eval_spliceTest_step_original (replacement original : ProbComp α) (count split : ℕ)
    (hsplit : split < count) (test : List α → ProbComp Bool) :
    ProbComp.eval (original >>= spliceTest replacement original split (count - split - 1) test) =
      ProbComp.eval (sequenceHybrid replacement original count split >>= test) := by
  rw [eval_spliceTest_original]
  have hcount : count - split - 1 + 1 = count - split := by lia
  simp only [hcount, sequenceHybrid, bind_assoc, pure_bind]

/-- Inserting a replacement challenge gives the later adjacent hybrid. -/
theorem eval_spliceTest_step_replacement (replacement original : ProbComp α) (count split : ℕ)
    (test : List α → ProbComp Bool) :
    ProbComp.eval
        (replacement >>= spliceTest replacement original split (count - split - 1) test) =
      ProbComp.eval (sequenceHybrid replacement original count (split + 1) >>= test) := by
  rw [eval_spliceTest_replacement]
  simp only [sequenceHybrid, bind_assoc, pure_bind, Nat.sub_sub]

/-- Sample a coordinate uniformly from a dyadic range and run its adjacent-hybrid test.
Unused coordinates reject, so they contribute zero signed gap. -/
noncomputable def sequenceTest (replacement original : ProbComp α) (count : ℕ)
    (test : List α → ProbComp Bool) (challenge : α) : ProbComp Bool := do
  let split ← sampleDyadicIndex count
  if split < count then
    spliceTest replacement original split (count - split - 1) test challenge
  else pure false

/-- One uniform single-sample distinguisher captures the entire sequence gap, with the linear
dyadic-range loss. The identity also covers zero repetitions. -/
theorem sequenceTest_gap (replacement original : ProbComp α) (count : ℕ)
    (test : List α → ProbComp Bool) :
    Pr[OracleComp.replicate count original >>= test] -
        Pr[OracleComp.replicate count replacement >>= test] =
      (dyadicSize count : ℝ) *
        (Pr[original >>= sequenceTest replacement original count test] -
          Pr[replacement >>= sequenceTest replacement original count test]) := by
  unfold sequenceTest
  have horiginal := eval_bind_sampleDyadicIndex_guard original count
    (fun split => spliceTest replacement original split (count - split - 1) test) false
  have hreplacement := eval_bind_sampleDyadicIndex_guard replacement count
    (fun split => spliceTest replacement original split (count - split - 1) test) false
  simp only [eval_spliceTest_step_replacement] at hreplacement
  simp (config := { contextual := true }) only [eval_spliceTest_step_original] at horiginal
  have h := Game.succProbability_hybrid_average
    (fun i => ProbComp.eval (sequenceHybrid replacement original count i >>= test))
    count (dyadicSize count) (lt_dyadicSize count).le
  simpa only [sequenceHybrid_zero, sequenceHybrid_self, PMF.monad_bind_eq_bind,
    horiginal, hreplacement, Game.coe_succProbability] using h

/-- The exact unsigned sequence-hybrid loss, including the empty sequence. -/
theorem sequenceTest_advantage (replacement original : ProbComp α) (count : ℕ)
    (test : List α → ProbComp Bool) :
    Experiment.advantage (OracleComp.replicate count original >>= test)
        (OracleComp.replicate count replacement >>= test) =
      (dyadicSize count : ℝ≥0) *
        Experiment.advantage (original >>= sequenceTest replacement original count test)
          (replacement >>= sequenceTest replacement original count test) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_natCast, Experiment.coe_advantage, Experiment.coe_advantage,
    sequenceTest_gap, abs_mul, Nat.abs_cast]

/-- The exact unsigned sequence-hybrid loss under a shared setup `setup` whose output `ctx`
parameterizes both samplers and the test. -/
theorem bind_sequenceTest_advantage {β : Type} (setup : ProbComp β)
    (replacement original : β → ProbComp α) (count : ℕ)
    (test : β → List α → ProbComp Bool) :
    Experiment.advantage
        (setup >>= fun ctx => OracleComp.replicate count (original ctx) >>= test ctx)
        (setup >>= fun ctx => OracleComp.replicate count (replacement ctx) >>= test ctx) =
      (dyadicSize count : ℝ≥0) *
        Experiment.advantage
          (setup >>= fun ctx =>
            original ctx >>=
              sequenceTest (replacement ctx) (original ctx) count (test ctx))
          (setup >>= fun ctx =>
            replacement ctx >>=
              sequenceTest (replacement ctx) (original ctx) count (test ctx)) := by
  have havg := Game.advantage_hybrid_average
    (fun i => ProbComp.eval (setup >>= fun ctx =>
      sequenceHybrid (replacement ctx) (original ctx) count i >>= test ctx))
    count (dyadicSize count) (lt_dyadicSize count).le
  have hstep (src : β → ProbComp α) (idx : ℕ → ℕ)
      (h : ∀ ctx (i : Fin (dyadicSize count)), i.val < count →
        ProbComp.eval (src ctx >>=
          spliceTest (replacement ctx) (original ctx) i.val (count - i.val - 1) (test ctx)) =
          ProbComp.eval (sequenceHybrid (replacement ctx) (original ctx) count (idx i.val) >>=
            test ctx)) :
      (PMF.uniformOfFintype (Fin (dyadicSize count))).bind (fun i =>
        if i.val < count then ProbComp.eval (setup >>= fun ctx =>
          sequenceHybrid (replacement ctx) (original ctx) count (idx i.val) >>= test ctx)
        else PMF.pure false) =
      ProbComp.eval (setup >>= fun ctx =>
        src ctx >>= sequenceTest (replacement ctx) (original ctx) count (test ctx)) := by
    have hpull : (fun i : Fin (dyadicSize count) =>
        if i.val < count then ProbComp.eval (setup >>= fun ctx =>
          sequenceHybrid (replacement ctx) (original ctx) count (idx i.val) >>= test ctx)
        else PMF.pure false) =
        fun i => (ProbComp.eval setup).bind fun ctx =>
          if i.val < count then ProbComp.eval (sequenceHybrid (replacement ctx) (original ctx) count
            (idx i.val) >>= test ctx)
          else PMF.pure false := by
      funext i
      split_ifs <;> simp [ProbComp.eval_bind, PMF.bind_const]
    rw [hpull, PMF.bind_comm, ProbComp.eval_bind]
    refine congrArg (ProbComp.eval setup).bind (funext fun ctx => ?_)
    have hg := eval_bind_sampleDyadicIndex_guard (src ctx) count
      (fun split => spliceTest (replacement ctx) (original ctx) split (count - split - 1)
        (test ctx)) false
    rw [show ProbComp.eval (src ctx >>= sequenceTest (replacement ctx) (original ctx) count
        (test ctx)) = _ from hg]
    refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize count))).bind (funext fun i => ?_)
    split_ifs with hi
    · exact (h ctx i hi).symm
    · rfl
  have horig := hstep original (fun i => i) fun ctx i hi =>
    eval_spliceTest_step_original (replacement ctx) (original ctx) count i.val hi (test ctx)
  have hrepl := hstep replacement (· + 1) fun ctx i _ =>
    eval_spliceTest_step_replacement (replacement ctx) (original ctx) count i.val (test ctx)
  simpa only [Experiment.advantage, sequenceHybrid_zero, sequenceHybrid_self, horig, hrepl]
    using havg

/-- Efficient source programs and counts give an efficient independent hybrid sequence. -/
theorem isPPTOn_sequenceHybrid {Param : Type} {input : Param ↪ List Bool} {sample : α ↪ List Bool}
    {replacement original : Param → ProbComp α} {count split : Param → ℕ}
    (hreplacement : IsPPTOn input sample replacement)
    (horiginal : IsPPTOn input sample original)
    (hcount : ComputableInPolyTime count input encUnary)
    (hsplit : ComputableInPolyTime split input encUnary) :
    IsPPTOn input (encList sample)
      (fun a => sequenceHybrid (replacement a) (original a) (count a) (split a)) := by
  realize_ppt [sequenceHybrid]

/-- The inserted challenge and every simulated coordinate are charged by the strict PPT
certificate. The test may capture the complete original input. -/
theorem isPPTOn_spliceTest {Param : Type} {input : Param ↪ List Bool} {sample : α ↪ List Bool}
    {replacement original : Param → ProbComp α} {before after : Param → ℕ}
    {test : Param → List α → ProbComp Bool} {challenge : Param → α}
    (hreplacement : IsPPTOn input sample replacement)
    (horiginal : IsPPTOn input sample original)
    (hbefore : ComputableInPolyTime before input encUnary)
    (hafter : ComputableInPolyTime after input encUnary)
    (htest : IsPPTOn (encProd input (encList sample)) encBool
      (fun pair => test pair.1 pair.2))
    (hchallenge : ComputableInPolyTime challenge input sample) :
    IsPPTOn input encBool
      (fun a => spliceTest (replacement a) (original a) (before a) (after a)
        (test a) (challenge a)) := by
  realize_ppt [spliceTest]

attribute [program_certificate] isPPTOn_spliceTest

/-- Random-coordinate hybrid reduction is uniformly strict PPT, including zero repetitions and
all rejected padding indices. -/
theorem isPPTOn_sequenceTest {Param : Type} {input : Param ↪ List Bool} {sample : α ↪ List Bool}
    {replacement original : Param → ProbComp α} {count : Param → ℕ}
    {test : Param → List α → ProbComp Bool} {challenge : Param → α}
    (hreplacement : IsPPTOn input sample replacement)
    (horiginal : IsPPTOn input sample original)
    (hcount : ComputableInPolyTime count input encUnary)
    (htest : IsPPTOn (encProd input (encList sample)) encBool
      (fun pair => test pair.1 pair.2))
    (hchallenge : ComputableInPolyTime challenge input sample) :
    IsPPTOn input encBool
      (fun a => sequenceTest (replacement a) (original a) (count a) (test a) (challenge a)) := by
  realize_ppt [sequenceTest]

attribute [program_certificate] isPPTOn_sequenceTest

/-- Repeating two computationally indistinguishable PPT samplers a polynomially bounded number of
times and applying an efficient postprocessor preserves computational indistinguishability. -/
theorem ComputationallyIndistinguishable.replicate_bind {orig repl : ℕ → ProbComp (List Bool)}
    (horig : IsPPTOn encUnary encBits orig) (hrepl : IsPPTOn encUnary encBits repl)
    (h : ComputationallyIndistinguishable
      (fun n => ProbComp.eval (orig n)) (fun n => ProbComp.eval (repl n)))
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    {process : ℕ → List (List Bool) → ProbComp (List Bool)}
    (hprocess : IsPPTOn (encProd encUnary (encList encBits)) encBits
      (fun p => process p.1 p.2)) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (OracleComp.replicate (count n) (orig n) >>= process n))
      (fun n => ProbComp.eval (OracleComp.replicate (count n) (repl n) >>= process n)) := by
  intro adversary hadversary
  let test (n : ℕ) (xs : List (List Bool)) : ProbComp Bool := process n xs >>= adversary n
  have htest : IsPPTOn (encProd encUnary (encList encBits)) encBool
      (fun p => test p.1 p.2) := by
    have _ := hadversary.on
    realize_ppt [test]
  let red : Distinguisher := fun n challenge =>
    sequenceTest (repl n) (orig n) (count n) (test n) challenge
  have hred : IsPPT encBool red := by
    realize_ppt [red]
  have hredAdv := h red hred
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ← ProbComp.eval_bind] at hredAdv
  negligible using fun n => by
    simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ← ProbComp.eval_bind,
      bind_assoc] using (sequenceTest_advantage (repl n) (orig n) (count n) (test n)).le

/-- Repeating two PPT samplers parameterized by a shared setup `setup`, where single-sample
indistinguishability holds with the setup output revealed alongside the sample (framed via
`encProd encBits encBits`), and applying an efficient postprocessor preserves computational
indistinguishability. -/
theorem ComputationallyIndistinguishable.bind_replicate_bind
    {setup : ℕ → ProbComp (List Bool)}
    {orig repl : ℕ → List Bool → ProbComp (List Bool)}
    (horig : IsPPTOn (encProd encUnary encBits) encBits fun p => orig p.1 p.2)
    (hrepl : IsPPTOn (encProd encUnary encBits) encBits fun p => repl p.1 p.2)
    (h : ComputationallyIndistinguishable
      (fun n => ProbComp.eval do
        let ctx ← setup n
        let x ← orig n ctx
        return encProd encBits encBits (ctx, x))
      (fun n => ProbComp.eval do
        let ctx ← setup n
        let x ← repl n ctx
        return encProd encBits encBits (ctx, x)))
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    {process : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)}
    (hprocess : IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encBits
      fun p => process p.1 p.2.1 p.2.2) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval do
        let ctx ← setup n
        let xs ← OracleComp.replicate (count n) (orig n ctx)
        process n ctx xs)
      (fun n => ProbComp.eval do
        let ctx ← setup n
        let xs ← OracleComp.replicate (count n) (repl n ctx)
        process n ctx xs) := by
  intro adversary hadversary
  let test (n : ℕ) (ctx : List Bool) (xs : List (List Bool)) : ProbComp Bool :=
    process n ctx xs >>= adversary n
  have htest : IsPPTOn (encProd (encProd encUnary encBits) (encList encBits)) encBool
      fun p => test p.1.1 p.1.2 p.2 := by
    have _ := hadversary.on
    realize_ppt [test]
  let dec := Decoder.pair Decoder.bits Decoder.bits
  let red : Distinguisher := fun n w =>
    let p := dec.decode w
    sequenceTest (repl n p.1) (orig n p.1) (count n) (test n p.1) p.2
  have hred : IsPPT encBool red := by
    have _ := dec.computableInPolyTime
    realize_ppt [red]
  have hdec (n : ℕ) (src : List Bool → ProbComp (List Bool)) :
      distinguishingGame (ProbComp.eval do
          let ctx ← setup n
          let x ← src ctx
          return encProd encBits encBits (ctx, x)) (red n) =
        ProbComp.eval (setup n >>= fun ctx =>
          src ctx >>= sequenceTest (repl n ctx) (orig n ctx) (count n) (test n ctx)) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ← ProbComp.eval_bind,
      bind_assoc, pure_bind, red, dec.decode_enc]
  have hredAdv : Negligible (fun n => Experiment.advantage
      (setup n >>= fun ctx => orig n ctx >>=
        sequenceTest (repl n ctx) (orig n ctx) (count n) (test n ctx))
      (setup n >>= fun ctx => repl n ctx >>=
        sequenceTest (repl n ctx) (orig n ctx) (count n) (test n ctx))) := by
    simpa only [Experiment.advantage, ← hdec] using h red hred
  negligible using fun n => by
    simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ← ProbComp.eval_bind,
      bind_assoc, test] using
      (bind_sequenceTest_advantage (setup n) (repl n) (orig n) (count n) (test n)).le

/-- Parallel computational indistinguishability for fixed-length heterogeneous `Fin m` tuples of
independent PPT bit-string samplers, framed via `encFinFn m encBits`. -/
theorem ComputationallyIndistinguishable.piFin :
    ∀ {m : ℕ} {f₀ f₁ : Fin m → ℕ → ProbComp (List Bool)},
      (∀ j, ComputationallyIndistinguishable
        (fun n => ProbComp.eval (f₀ j n)) (fun n => ProbComp.eval (f₁ j n))) →
      (∀ j, IsPPTOn encUnary encBits (f₀ j)) →
      (∀ j, IsPPTOn encUnary encBits (f₁ j)) →
      ComputationallyIndistinguishable
        (fun n => (ProbComp.eval (OracleComp.pi fun j => f₀ j n)).map (encFinFn m encBits))
        (fun n => (ProbComp.eval (OracleComp.pi fun j => f₁ j n)).map (encFinFn m encBits))
  | 0, _, _, _, _, _ => by
    have h0 : ∀ f : Fin 0 → ℕ → ProbComp (List Bool),
        (fun n => (ProbComp.eval (OracleComp.pi fun j => f j n)).map (encFinFn 0 encBits)) =
          fun _ => PMF.pure [] := fun f =>
      funext fun n => by simp [OracleComp.pi_zero, encFinFn_apply, encList_nil]
    rw [h0, h0]
    exact ComputationallyIndistinguishable.refl _
  | m + 1, f₀, f₁, h, hp₀, hp₁ => by
    have htl₀ : IsPPTOn encUnary encBits
        (fun n => encFinFn m encBits <$> OracleComp.pi fun j : Fin m => f₀ j.succ n) :=
      isPPTOn_iff_encoded.mp (IsPPTOn.pi fun j => hp₀ j.succ)
    have hhd₁ := hp₁ 0
    have hK₁ : IsPPT encBits fun n hd => do
        let tlWord ← encFinFn m encBits <$> OracleComp.pi fun j : Fin m => f₀ j.succ n
        return delimit hd ++ tlWord := by
      realize_ppt
    have hK₂ : IsPPT encBits fun n tlWord => do
        let hd ← f₁ 0 n
        return delimit hd ++ tlWord := by
      realize_ppt
    have hhop₁ := (h 0).bind hK₁
    have hhop₂ := (ComputationallyIndistinguishable.piFin (fun j => h j.succ)
      (fun j => hp₀ j.succ) (fun j => hp₁ j.succ)).bind hK₂
    have hL : (fun n => (ProbComp.eval (OracleComp.pi fun j => f₀ j n)).map
          (encFinFn (m + 1) encBits)) =
        (fun n => (ProbComp.eval (f₀ 0 n)).bind fun hd => ProbComp.eval (do
          let tlWord ← encFinFn m encBits <$> OracleComp.pi fun j : Fin m => f₀ j.succ n
          return delimit hd ++ tlWord)) := funext fun n => by
      simp only [OracleComp.pi_succ, pmf_norm, encFinFn_apply, List.ofFn_succ, encList_cons,
        encBits_apply, Fin.cons_zero, Fin.cons_succ]
      rfl
    have hmid : (fun n => (ProbComp.eval (f₁ 0 n)).bind fun hd => ProbComp.eval (do
          let tlWord ← encFinFn m encBits <$> OracleComp.pi fun j : Fin m => f₀ j.succ n
          return delimit hd ++ tlWord)) =
        (fun n => ((ProbComp.eval (OracleComp.pi fun j : Fin m => f₀ j.succ n)).map
          (encFinFn m encBits)).bind fun tlWord => ProbComp.eval (do
            let hd ← f₁ 0 n
            return delimit hd ++ tlWord)) := funext fun n => by
      simp only [pmf_norm]
      pmf_swap
    have hR : (fun n => (ProbComp.eval (OracleComp.pi fun j => f₁ j n)).map
          (encFinFn (m + 1) encBits)) =
        (fun n => ((ProbComp.eval (OracleComp.pi fun j : Fin m => f₁ j.succ n)).map
          (encFinFn m encBits)).bind fun tlWord => ProbComp.eval (do
            let hd ← f₁ 0 n
            return delimit hd ++ tlWord)) := funext fun n => by
      simp only [OracleComp.pi_succ, pmf_norm, encFinFn_apply, List.ofFn_succ, encList_cons,
        encBits_apply, Fin.cons_zero, Fin.cons_succ]
      pmf_swap
    rw [hL, hR]
    exact hhop₁.trans (hmid ▸ hhop₂)

end Cslib.Crypto
