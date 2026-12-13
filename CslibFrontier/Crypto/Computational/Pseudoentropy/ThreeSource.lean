/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.SeedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.WordExtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Combining the three pseudoentropy extractors and deterministic seeded extraction

One collection of sampler seeds supplies the observations, hidden labels, and remaining seed
randomness. Each extractor keeps its independent public matrix seed. The security argument
replaces the remaining-seed component, then the labels (using a strict PPT test), then the
observations by uniform bits. `ThreeSource.generate` splits a single flat seed into the sampler
coins and three matrix seeds and agrees in distribution with `ThreeSource.extract`.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.ThreeSource.extract`: sample once and hash observations, labels, and
  retained sampler seeds.
* `Cslib.Crypto.Pseudoentropy.ThreeSource.seedLength`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.outputLength`: exact input and output budgets.
* `Cslib.Crypto.Pseudoentropy.ThreeSource.Efficient`: the shared uniformity contract for the
  extraction schedules.
* `Cslib.Crypto.Pseudoentropy.ThreeSource.hashSamples`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.generate`: deterministic hashing with supplied keys and
  seeded generator parsing one flat input tape.

## Main results

* `Cslib.Crypto.Pseudoentropy.ThreeSource.isPolyTime_seedLength`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.isPolyTime_outputLength`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.isPPTOn_extract`: length and strict PPT certificates.
* `Cslib.Crypto.Pseudoentropy.ThreeSource.replace_remaining`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.replace_observations`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.replace_indexed_labels_withAdvice`: hybrid reductions
  replacing each source component with uniform bits.
* `Cslib.Crypto.Pseudoentropy.SamplablePair.HasGapWithAdvice.extract_indexed_three`,
  `Cslib.Crypto.Pseudoentropy.SamplablePair.HasGapWithAdvice.extract_three`: indexed and
  single-candidate computational three-source security.
* `Cslib.Crypto.Pseudoentropy.ThreeSource.isPolyTime_hashSamples`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.isPolyTime_generate`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.generate_distribution`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.eval_generate`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.eval_generate_of_realization`,
  `Cslib.Crypto.Pseudoentropy.ThreeSource.length_generate`: deterministic generator certificates,
  exact equivalence with `extract`, and output length.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 5, Lemma 5 and the final proof of Theorem 1. [Holenstein2006].
  We use the shared Boolean-matrix family and retain each matrix seed in full so seed lengths
  cancel from the expansion budget.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.ThreeSource

open Probability BitString Turing.MultiTapeTM

/-- The observation word of a labeled seeded sample `((observation, label), seed)`. -/
abbrev sampleObservation {Obs Label Seed : Type*} (s : (Obs × Label) × Seed) : Obs := s.1.1

/-- The label of a labeled seeded sample `((observation, label), seed)`. -/
abbrev sampleLabel {Obs Label Seed : Type*} (s : (Obs × Label) × Seed) : Label := s.1.2

/-- Finish the first two components by hashing observations and retaining the label hash. -/
noncomputable def finish (bound observationBits : ℕ)
    (middle : ExtractionOutput (List (List Bool)) (List Bool) (List Bool)) :
    ProbComp (List Bool) := do
  let first ← extractWordObservations bound observationBits middle.observations
  return first ++ (middle.seed ++ middle.digest)

/-- The last observation hash composes with a certified intermediate result. -/
theorem isPPTOn_finish {α : Type} {input : α ↪ List Bool} {bound observationBits : α → ℕ}
    {middle : α → ExtractionOutput (List (List Bool)) (List Bool) (List Bool)}
    (hbound : ComputableInPolyTime bound input encUnary)
    (hobservation : ComputableInPolyTime observationBits input encUnary)
    (hmiddle : ComputableInPolyTime middle input encWordExtractionOutput) :
    IsPPTOn input encBits (fun a => finish (bound a) (observationBits a) (middle a)) := by
  realize_ppt [finish]

attribute [program_certificate] isPPTOn_finish

/-- Sample once and hash all three components, retaining every independent matrix seed. -/
noncomputable def extract (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (source : ProbComp ((List Bool × Bool) × List Bool)) : ProbComp (List Bool) := do
  let samples ← OracleComp.replicate count source
  let third ← extractWordSeeds count seedBits remainingBits samples
  let middle ← extractWordLabels count labelBits third.observations
  let front ← finish bound observationBits middle
  return front ++ (third.seed ++ third.digest)

/-- The complete three-component program is PPT from ordinary sampler and size certificates. -/
theorem isPPTOn_extract {α : Type} {input : α ↪ List Bool}
    {count seedBits bound observationBits labelBits remainingBits : α → ℕ}
    {source : α → ProbComp ((List Bool × Bool) × List Bool)}
    (hsource : IsPPTOn input
      (encProd (encProd encBits encBool) encBits) source)
    (hcount : ComputableInPolyTime count input encUnary)
    (hseed : ComputableInPolyTime seedBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hobservation : ComputableInPolyTime observationBits input encUnary)
    (hlabel : ComputableInPolyTime labelBits input encUnary)
    (hremaining : ComputableInPolyTime remainingBits input encUnary) :
    IsPPTOn input encBits (fun a => extract (count a) (seedBits a) (bound a)
      (observationBits a) (labelBits a) (remainingBits a) (source a)) := by
  realize_ppt [extract]

attribute [program_certificate] isPPTOn_extract

/-- The first hybrid replaces the remaining-seed component by independent uniform bits. -/
noncomputable def withoutSeeds
    (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (source : ProbComp (List Bool × Bool)) : ProbComp (List Bool) := do
  let samples ← OracleComp.replicate count source
  let middle ← extractWordLabels count labelBits samples
  let front ← finish bound observationBits middle
  let suffix ← BitString.sampleList (remainingBits * (count * seedBits) + remainingBits)
  return front ++ suffix

/-- The second hybrid also replaces the label component by independent uniform bits. -/
noncomputable def withoutLabels
    (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (source : ProbComp (List Bool)) : ProbComp (List Bool) := do
  let samples ← OracleComp.replicate count source
  let first ← extractWordObservations bound observationBits samples
  let middle ← BitString.sampleList (labelBits * count + labelBits)
  let third ← BitString.sampleList (remainingBits * (count * seedBits) + remainingBits)
  return (first ++ middle) ++ third

/-- The output length counts every digest and every retained matrix seed. -/
def outputLength (count seedBits bound observationBits labelBits remainingBits : ℕ) : ℕ :=
  (observationBits * (count * (2 * bound + 1)) + observationBits) +
    (labelBits * count + labelBits) + (remainingBits * (count * seedBits) + remainingBits)

/-- Every supported output has the advertised length when sampled observations fit the bound.
The statement also covers zero-sized components and malformed retained seeds. -/
theorem length_extract (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (source : ProbComp ((List Bool × Bool) × List Bool))
    (hbound : ∀ sample ∈ (ProbComp.eval source).support, (sampleObservation sample).length ≤ bound)
    {output : List Bool} (houtput : output ∈ (ProbComp.eval
      (extract count seedBits bound observationBits labelBits remainingBits source)).support) :
    output.length = outputLength count seedBits bound observationBits labelBits remainingBits := by
  revert output
  change ∀ output ∈ _, _
  simp only [extract, finish, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    Probability.PMF.forall_mem_support_bind, PMF.support_map, Set.forall_mem_image]
  intro samples hsamples third hthird middle hmiddle first hfirst
  have hsamples := (ProbComp.mem_support_replicate_iff count source samples).mp hsamples
  have hthird := extractMatrixLabels_result (count * seedBits) remainingBits List.flatten
    samples hthird
  have hmiddle := extractMatrixLabels_result count labelBits id third.observations hmiddle
  have hfirst := length_extractWordObservations bound observationBits middle.observations
    (fun obs hobs => by
      rw [hmiddle.1, hthird.1, List.map_map] at hobs
      obtain ⟨sample, hsample, rfl⟩ := List.mem_map.mp hobs
      exact hbound sample (hsamples.2 sample hsample)) hfirst
  have hcount : middle.observations.length = count := by
    rw [hmiddle.1, List.length_map, hthird.1, List.length_map, hsamples.1]
  simp only [List.length_append, hfirst, hcount, hmiddle.2.1, hmiddle.2.2,
    hthird.2.1, hthird.2.2, outputLength, Nat.add_assoc]

/-- Original sampler coins followed by the three matrix seeds in execution order. -/
def seedLength (count seedBits bound observationBits labelBits remainingBits : ℕ) : ℕ :=
  count * seedBits + (remainingBits * (count * seedBits) +
    (labelBits * count + observationBits * (count * (2 * bound + 1))))

section Lengths

variable {α : Type} {input : α ↪ List Bool}
  {count seedBits bound observationBits labelBits remainingBits : α → ℕ}
  (hcount : ComputableInPolyTime count input encUnary)
  (hseed : ComputableInPolyTime seedBits input encUnary)
  (hbound : ComputableInPolyTime bound input encUnary)
  (hobservation : ComputableInPolyTime observationBits input encUnary)
  (hlabel : ComputableInPolyTime labelBits input encUnary)
  (hremaining : ComputableInPolyTime remainingBits input encUnary)

include hcount hseed hbound hobservation hlabel hremaining

/-- The exact seed ledger can be computed in unary from efficient dimensions. -/
theorem isPolyTime_seedLength :
    ComputableInPolyTime (fun a => seedLength (count a) (seedBits a) (bound a)
      (observationBits a) (labelBits a) (remainingBits a)) input encUnary := by
  realize_ppt [seedLength]

/-- The exact output ledger can be computed in unary from efficient dimensions. -/
theorem isPolyTime_outputLength :
    ComputableInPolyTime (fun a => outputLength (count a) (seedBits a) (bound a)
      (observationBits a) (labelBits a) (remainingBits a)) input encUnary := by
  realize_ppt [outputLength]

end Lengths

attribute [program_certificate] isPolyTime_seedLength isPolyTime_outputLength

/-- Retained matrix seeds cancel in the expansion budget: only the digest bits must exceed
the original sampler coins. `ThreeSource.Seeded` realizes this exact input length. -/
theorem seedLength_lt_outputLength_iff
    (count seedBits bound observationBits labelBits remainingBits : ℕ) :
    seedLength count seedBits bound observationBits labelBits remainingBits <
        outputLength count seedBits bound observationBits labelBits remainingBits ↔
      count * seedBits < observationBits + labelBits + remainingBits := by
  unfold seedLength outputLength
  lia

/-- Moving the independent ideal seed component to the end gives the first hybrid exactly. -/
theorem eval_ideal_remaining
    (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (source : ProbComp (List Bool × Bool)) :
    ProbComp.eval (do
      let third ← extractMatrixLabelsIdeal source count (count * seedBits) remainingBits
      let middle ← extractWordLabels count labelBits third.observations
      let front ← finish bound observationBits middle
      return front ++ (third.seed ++ third.digest)) =
      ProbComp.eval (withoutSeeds count seedBits bound observationBits labelBits remainingBits
        source) := by
  simpa only [pmf_norm, withoutSeeds, PMF.map] using
    eval_extractMatrixLabelsIdeal_append source count (count * seedBits) remainingBits
      (fun samples => extractWordLabels count labelBits samples >>= finish bound observationBits)

/-- Once the label hash is ideal, its seed and digest can follow the observation extraction. -/
theorem eval_ideal_labels (count bound observationBits labelBits : ℕ)
    (source : ProbComp (List Bool)) :
    ProbComp.eval (extractWordLabelsIdeal source count labelBits >>= finish bound observationBits) =
      ProbComp.eval (do
        let samples ← OracleComp.replicate count source
        let first ← extractWordObservations bound observationBits samples
        let middle ← BitString.sampleList (labelBits * count + labelBits)
        return first ++ middle) := by
  simpa only [pmf_norm, extractWordLabelsIdeal, finish, PMF.map] using
    eval_extractMatrixLabelsIdeal_append source count count labelBits
      (extractWordObservations bound observationBits)

open Probability.PMF Filter in
/-- Statistical extraction replaces the third component while retaining the data needed by
the first two components. No efficiency assumption is needed for this postprocessing. -/
theorem replace_remaining {pair : SamplablePair} (saved : pair.SeedRealization)
    (bound inverseSlack observationBits labelBits remainingBits : ℕ → ℕ)
    (hbudget : ∀ᶠ n in atTop, remainingBits n = 0 ∨
      remainingBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n))) :
    let count := saved.sampleCount inverseSlack
    Game.Indistinguishable
      (fun (test : ℕ → List Bool → Game) n =>
        (ProbComp.eval (extract (count n) (saved.length n) (bound n)
          (observationBits n) (labelBits n) (remainingBits n) (saved.sampleWithSeed n))).bind
            (test n))
      (fun test n => (ProbComp.eval (withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (pair.sample n))).bind (test n))
      (fun _ => True) := by
  dsimp only
  intro test _
  refine (saved.extract_word_seeds inverseSlack remainingBits hbudget
    (fun n third => (ProbComp.eval (do
      let middle ← extractWordLabels (saved.sampleCount inverseSlack n) (labelBits n)
        third.observations
      let front ← finish (bound n) (observationBits n) middle
      return front ++ (third.seed ++ third.digest))).bind (test n)) trivial).congr fun n => ?_
  simp only [← PMF.bind_bind, ← ProbComp.eval_bind, eval_ideal_remaining, extract, bind_assoc]

open Probability.PMF Filter in
/-- After the other two components are uniform, observation extraction completes the
statistical comparison with a single uniform word of the advertised total length. -/
theorem replace_observations {pair : SamplablePair} (saved : pair.SeedRealization)
    (bound inverseSlack observationBits labelBits remainingBits : ℕ → ℕ)
    (hbound : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ bound n)
    (hbudget : ∀ᶠ n in atTop, observationBits n = 0 ∨
      observationBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst)) :
    let count := saved.sampleCount inverseSlack
    Game.Indistinguishable
      (fun (test : ℕ → List Bool → Game) n =>
        (ProbComp.eval (withoutLabels (count n) (saved.length n) (bound n)
          (observationBits n) (labelBits n) (remainingBits n) (Prod.fst <$> pair.sample n))).bind
            (test n))
      (fun test n => (uniformList (outputLength (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n))).bind (test n)) (fun _ => True) := by
  dsimp only
  intro test _
  let count := saved.sampleCount inverseSlack
  refine (saved.extract_word_observations bound inverseSlack observationBits hbound hbudget
    (fun n first => (ProbComp.eval (do
      let middle ← BitString.sampleList (labelBits n * count n + labelBits n)
      let third ← BitString.sampleList
        (remainingBits n * (count n * saved.length n) + remainingBits n)
      return (first ++ middle) ++ third)).bind (test n)) trivial).congr fun n => ?_
  simp only [pmf_norm, withoutLabels, outputLength, count, BitString.eval_sampleList,
    uniformList_add, PMF.map, List.append_assoc]

/-- Plain polynomial-time computation of the schedules used by three-source extraction.
This contract covers every candidate; it imposes no computability requirement on the index chosen
in the security proof. Entropy and observation-size assumptions remain separate. -/
structure Efficient (candidates bound inverseSlack densityBound : ℕ → ℕ)
    (observationBits labelBits remainingBits numerator : ℕ → ℕ → ℕ) : Prop where
  candidates_isPolyTime : ComputableInPolyTime candidates encUnary encUnary
  bound_isPolyTime : ComputableInPolyTime bound encUnary encUnary
  observation_isPolyTime : ComputableInPolyTime
    (fun input => observationBits input.1 input.2) (encProd encUnary encUnary) encUnary
  label_isPolyTime : ComputableInPolyTime
    (fun input => labelBits input.1 input.2) (encProd encUnary encUnary) encUnary
  remaining_isPolyTime : ComputableInPolyTime
    (fun input => remainingBits input.1 input.2) (encProd encUnary encUnary) encUnary
  slack_isPolyTime : ComputableInPolyTime inverseSlack encUnary encUnary
  numerator_isPolyTime : ComputableInPolyTime
    (fun input => numerator input.1 input.2) (encProd encUnary encUnary) encUnary
  density_isPolyTime : ComputableInPolyTime densityBound encUnary encUnary

open Probability.PMF Filter in
/-- Indexed label extraction relative to fixed advice remains secure when the test computes the
observation hash and supplies the independent third component. Only the proof uses the chosen
valid index. -/
theorem replace_indexed_labels_withAdvice {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates bound inverseSlack densityBound : ℕ → ℕ}
    {observationBits labelBits remainingBits numerator : ℕ → ℕ → ℕ}
    (efficient : ThreeSource.Efficient candidates bound inverseSlack densityBound
      observationBits labelBits remainingBits numerator)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        conditionalEntropy (pair.joint n) + gap n)
    (hbudget : ∀ᶠ n in atTop,
      labelBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (adversary : ℕ × List Bool → ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
      encBool (fun input => adversary input.1.1 input.1.2 input.2)) :
    let count := saved.sampleCount inverseSlack
    Negligible (fun n => Game.advantage
      (ProbComp.eval (withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n (choose n))
        (labelBits n (choose n)) (remainingBits n (choose n)) (pair.sample n) >>=
          adversary (n, advice n) (choose n)))
      (ProbComp.eval (withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n (choose n))
        (labelBits n (choose n)) (remainingBits n (choose n)) (Prod.fst <$> pair.sample n) >>=
          adversary (n, advice n) (choose n)))) := by
  let count := saved.sampleCount inverseSlack
  have hcount := saved.isPolyTime_sampleCount efficient.slack_isPolyTime
  let test (a : ℕ × List Bool) (i : ℕ)
      (middle : ExtractionOutput (List (List Bool)) (List Bool) (List Bool)) : ProbComp Bool := do
    let front ← finish (bound a.1) (observationBits a.1 i) middle
    let suffix ← BitString.sampleList
      (remainingBits a.1 i * (count a.1 * saved.length a.1) + remainingBits a.1 i)
    adversary a i (front ++ suffix)
  have htest : IsPPTOn
      (encProd (encProd (encProd encUnary encBits) encUnary) encWordExtractionOutput)
      encBool (fun ((a, i), middle) => test a i middle) := by
    have _ := efficient.bound_isPolyTime
    have _ := efficient.observation_isPolyTime
    have _ := efficient.remaining_isPolyTime
    have _ := saved.length_isPolyTime
    realize_ppt [test]
  refine (hpair.extract_indexed_word_labels saved choose efficient.candidates_isPolyTime
    efficient.label_isPolyTime efficient.slack_isPolyTime efficient.numerator_isPolyTime
    efficient.density_isPolyTime hchoose hvalid hbudget test htest).congr fun n => ?_
  have hideal :
      ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (labelBits n (choose n)) >>= test (n, advice n) (choose n)) =
      ProbComp.eval (withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (Prod.fst <$> pair.sample n) >>= adversary (n, advice n) (choose n)) := by
    simpa only [pmf_norm, test, withoutLabels] using
      congrArg (fun d : PMF (List Bool) => d.bind fun front => ProbComp.eval (do
        let suffix ← BitString.sampleList
          (remainingBits n (choose n) * (count n * saved.length n) + remainingBits n (choose n))
        adversary (n, advice n) (choose n) (front ++ suffix)))
        (eval_ideal_labels (count n) (bound n) (observationBits n (choose n))
          (labelBits n (choose n)) (Prod.fst <$> pair.sample n))
  rw [hideal]
  simp only [pmf_norm, count, test, withoutSeeds]

end Cslib.Crypto.Pseudoentropy.ThreeSource

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM

/-- A valid candidate in an efficient polynomial-size family passes the complete three-source
game argument relative to fixed advice. The candidate may vary arbitrarily with the parameter;
one efficient indexed test handles the entire family. All three entropy budgets are needed only at
the chosen candidate. -/
theorem SamplablePair.HasGapWithAdvice.extract_indexed_three {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates bound inverseSlack densityBound : ℕ → ℕ}
    {observationBits labelBits remainingBits numerator : ℕ → ℕ → ℕ}
    (efficient : ThreeSource.Efficient candidates bound inverseSlack densityBound
      observationBits labelBits remainingBits numerator)
    (hfits : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ bound n)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        conditionalEntropy (pair.joint n) + gap n)
    (hfirst : ∀ᶠ n in atTop, observationBits n (choose n) = 0 ∨
      observationBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst))
    (hmiddle : ∀ᶠ n in atTop,
      labelBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (hlast : ∀ᶠ n in atTop, remainingBits n (choose n) = 0 ∨
      remainingBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n)))
    (test : ℕ × List Bool → ℕ → List Bool → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
      encBool (fun ((a, i), word) => test a i word)) :
    let count := saved.sampleCount inverseSlack
    Negligible (fun n => Game.advantage
      (ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n (choose n))
        (labelBits n (choose n)) (remainingBits n (choose n)) (saved.sampleWithSeed n) >>=
          test (n, advice n) (choose n)))
      (ProbComp.eval (BitString.sampleList (ThreeSource.outputLength
        (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))) >>=
          test (n, advice n) (choose n)))) := by
  let continuation := fun n word => ProbComp.eval (test (n, advice n) (choose n) word)
  have third := (ThreeSource.replace_remaining saved bound inverseSlack
    (fun n => observationBits n (choose n)) (fun n => labelBits n (choose n))
    (fun n => remainingBits n (choose n)) hlast) continuation trivial
  have middle := ThreeSource.replace_indexed_labels_withAdvice hpair saved choose efficient
    hchoose hvalid hmiddle test htest
  have first := (ThreeSource.replace_observations saved bound inverseSlack
    (fun n => observationBits n (choose n)) (fun n => labelBits n (choose n))
    (fun n => remainingBits n (choose n)) hfits hfirst) continuation trivial
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, continuation] at third middle first ⊢
  exact negligible_of_le (third.add (middle.add first)) fun n =>
    (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (Game.advantage_triangle _ _ _))

/-- The three-source construction is computationally uniform relative to fixed advice under its
three entropy budgets. The schedules must be computed by uniform polynomial-time algorithms.
`ThreeSource.Seeded` implements this ensemble deterministically with an exact seed budget, and
`EntropyGrid` supplies budgets for which some candidate is valid. -/
theorem SamplablePair.HasGapWithAdvice.extract_three {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization)
    {bound inverseSlack observationBits labelBits remainingBits numerator densityBound : ℕ → ℕ}
    (efficient : ThreeSource.Efficient (fun _ => 1) bound inverseSlack densityBound
      (fun n _ => observationBits n) (fun n _ => labelBits n)
      (fun n _ => remainingBits n) (fun n _ => numerator n))
    (hfits : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ bound n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n ∧ numerator n ≤ dyadicSize (densityBound n) ∧
      (numerator n : ℝ) / dyadicSize (densityBound n) ≤
        conditionalEntropy (pair.joint n) + gap n)
    (hfirst : ∀ᶠ n in atTop, observationBits n = 0 ∨
      observationBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst))
    (hmiddle : ∀ᶠ n in atTop,
      labelBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          ((numerator n : ℝ) / dyadicSize (densityBound n)))
    (hlast : ∀ᶠ n in atTop, remainingBits n = 0 ∨
      remainingBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n))) :
    let count := saved.sampleCount inverseSlack
    IndistinguishableWithAdvice advice
      (fun n => ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (saved.sampleWithSeed n)))
      (fun n => uniformList (ThreeSource.outputLength (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n))) := by
  dsimp only
  intro adversary hadversary
  have htest : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
      encBool (fun ((a, _), word) => adversary (a, word)) := by
    realize_ppt
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList] using hpair.extract_indexed_three saved (fun _ => 0)
      (candidates := fun _ => 1) (observationBits := fun n _ => observationBits n)
      (labelBits := fun n _ => labelBits n) (remainingBits := fun n _ => remainingBits n)
      (numerator := fun n _ => numerator n) efficient hfits
      (Eventually.of_forall fun _ => by decide) hvalid hfirst hmiddle hlast
      (fun a _ word => adversary (a, word)) htest

end Cslib.Crypto.Pseudoentropy

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.ThreeSource

open Probability BitString Turing.MultiTapeTM

/-- Evaluate the three hashes using supplied matrix seeds, preserving all three seeds. -/
def hashSamples (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (samples : List ((List Bool × Bool) × List Bool))
    (firstKey middleKey lastKey : List Bool) : List Bool :=
  let observations := ((samples.map sampleObservation).map (padWord bound)).flatten
  let labels := listRow count 0 (samples.map sampleLabel)
  let seeds := listRow (count * seedBits) 0 (samples.map Prod.snd).flatten
  ((firstKey ++ LinearHash.wordHash observationBits firstKey observations) ++
    (middleKey ++ LinearHash.wordHash labelBits middleKey labels)) ++
      (lastKey ++ LinearHash.wordHash remainingBits lastKey seeds)

attribute [local fun_prop] LinearHash.computableInPolyTime_wordHash

/-- Deterministic hashing composes the same efficient word operations as the sampled program. -/
theorem isPolyTime_hashSamples {α : Type} {input : α ↪ List Bool}
    {count seedBits bound observationBits labelBits remainingBits : α → ℕ}
    {samples : α → List ((List Bool × Bool) × List Bool)}
    {firstKey middleKey lastKey : α → List Bool}
    (hcount : ComputableInPolyTime count input encUnary)
    (hseed : ComputableInPolyTime seedBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hobservation : ComputableInPolyTime observationBits input encUnary)
    (hlabel : ComputableInPolyTime labelBits input encUnary)
    (hremaining : ComputableInPolyTime remainingBits input encUnary)
    (hsamples : ComputableInPolyTime samples input
      (encList (encProd (encProd encBits encBool) encBits)))
    (hfirst : ComputableInPolyTime firstKey input encBits)
    (hmiddle : ComputableInPolyTime middleKey input encBits)
    (hlast : ComputableInPolyTime lastKey input encBits) :
    ComputableInPolyTime (fun a => hashSamples (count a) (seedBits a) (bound a)
      (observationBits a) (labelBits a) (remainingBits a) (samples a)
      (firstKey a) (middleKey a) (lastKey a)) input encBits := by
  have _ : ComputableInPolyTime
      (fun a => ((samples a).map sampleObservation).map (padWord (bound a)))
      input (encList encBits) := by
    simp only [List.map_map, Function.comp_def, sampleObservation]
    realize_ppt
  have _ : ComputableInPolyTime
      (fun a => (samples a).map sampleLabel) input encBits :=
    ComputableInPolyTime.mapToBitsWithInput hsamples (by realize_ppt [sampleLabel])
  realize_ppt [hashSamples]

attribute [program_certificate, local fun_prop] isPolyTime_hashSamples

/-- Evaluate from one seed: sampler coins, remaining-seed matrix, label matrix, observation matrix.
Parsing is total even on short input tapes; exact sampling laws use `seedLength` input bits. -/
def generate (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (evaluate : List Bool → List Bool × Bool) (tape : List Bool) : List Bool :=
  let coins := tape.take (count * seedBits)
  let tape := tape.drop (count * seedBits)
  let lastKey := tape.take (remainingBits * (count * seedBits))
  let tape := tape.drop (remainingBits * (count * seedBits))
  let middleKey := tape.take (labelBits * count)
  let firstKey := tape.drop (labelBits * count)
  let samples := (listRows count seedBits coins).map (fun seed => (evaluate seed, seed))
  hashSamples count seedBits bound observationBits labelBits remainingBits samples
    firstKey middleKey lastKey

/-- Runtime dimensions, parsing, and every evaluator call are charged through ordinary
polynomial-time combinators. The callback may capture the original input. -/
theorem isPolyTime_generate {α : Type} {input : α ↪ List Bool}
    {count seedBits bound observationBits labelBits remainingBits : α → ℕ}
    {evaluate : α → List Bool → List Bool × Bool} {tape : α → (List Bool)}
    (hcount : ComputableInPolyTime count input encUnary)
    (hseed : ComputableInPolyTime seedBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hobservation : ComputableInPolyTime observationBits input encUnary)
    (hlabel : ComputableInPolyTime labelBits input encUnary)
    (hremaining : ComputableInPolyTime remainingBits input encUnary)
    (hevaluate : ComputableInPolyTime (fun a => evaluate a.1 a.2)
      (encProd input encBits) (encProd encBits encBool))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => generate (count a) (seedBits a) (bound a)
      (observationBits a) (labelBits a) (remainingBits a) (evaluate a) (tape a)) input encBits := by
  realize_ppt [generate]

attribute [program_certificate] isPolyTime_generate

/-- Uniform input bits supply independent sampler coins and matrix seeds, with no padding
coins added by an execution clock. -/
theorem generate_distribution (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (evaluate : List Bool → List Bool × Bool) :
    (uniformList (seedLength count seedBits bound observationBits labelBits remainingBits)).map
        (generate count seedBits bound observationBits labelBits remainingBits evaluate) =
      (do
        let coins ← uniformList (count * seedBits)
        let lastKey ← uniformList (remainingBits * (count * seedBits))
        let middleKey ← uniformList (labelBits * count)
        (uniformList (observationBits * (count * (2 * bound + 1)))).map fun firstKey =>
          hashSamples count seedBits bound observationBits labelBits remainingBits
            ((listRows count seedBits coins).map (fun seed => (evaluate seed, seed)))
            firstKey middleKey lastKey) := by
  unfold seedLength generate
  dsimp only
  rw [uniformList_map_split (count * seedBits) _ fun coins rest =>
    hashSamples count seedBits bound observationBits labelBits remainingBits
      ((listRows count seedBits coins).map fun seed => (evaluate seed, seed))
      ((rest.drop (remainingBits * (count * seedBits))).drop (labelBits * count))
      ((rest.drop (remainingBits * (count * seedBits))).take (labelBits * count))
      (rest.take (remainingBits * (count * seedBits)))]
  congr 1 with coins : 1
  exact uniformList_map_split3 (remainingBits * (count * seedBits)) (labelBits * count)
    (observationBits * (count * (2 * bound + 1))) fun lastKey middleKey firstKey =>
      hashSamples count seedBits bound observationBits labelBits remainingBits
        ((listRows count seedBits coins).map fun seed => (evaluate seed, seed))
        firstKey middleKey lastKey

/-- Supplying independent uniform keys to the deterministic hash core realizes the three
probabilistic hashing calls exactly. Only the observation padding requires a size bound. -/
theorem eval_hashSamples (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (samples : List ((List Bool × Bool) × List Bool)) (hcount : samples.length = count)
    (hbound : ∀ sample ∈ samples, (sampleObservation sample).length ≤ bound) :
    ProbComp.eval (do
      let third ← extractWordSeeds count seedBits remainingBits samples
      let middle ← extractWordLabels count labelBits third.observations
      let front ← finish bound observationBits middle
      return front ++ (third.seed ++ third.digest)) =
      (do
        let lastKey ← uniformList (remainingBits * (count * seedBits))
        let middleKey ← uniformList (labelBits * count)
        (uniformList (observationBits * (count * (2 * bound + 1)))).map fun firstKey =>
          hashSamples count seedBits bound observationBits labelBits remainingBits samples
            firstKey middleKey lastKey) := by
  have hlength := length_flatten_padWord bound (samples.map fun s => s.1.1) (fun _ hobs => by
    obtain ⟨sample, hsample, rfl⟩ := List.mem_map.mp hobs
    exact hbound sample hsample)
  simp only [List.length_map, hcount, List.map_map, Function.comp_def] at hlength
  simp only [ProbComp.eval_bind, extractWordSeeds, extractWordLabels, extractMatrixLabels,
    extractLabels, finish, extractWordObservations, LinearHash.extract,
    ProbComp.eval_pure, BitString.eval_sampleList, hashSamples, List.map_map, Function.comp_def,
    hlength, PMF.pure_bind, PMF.map, PMF.bind_bind, id_eq]
  rfl

/-- A uniform seed of exactly `seedLength` bits realizes the complete sampled extractor.
The only size premise is the observation bound on correctly sized sampler seeds. -/
theorem eval_generate (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (evaluate : List Bool → List Bool × Bool)
    (hbound : ∀ seed, seed.length = seedBits → (evaluate seed).1.length ≤ bound) :
    (uniformList (seedLength count seedBits bound observationBits labelBits remainingBits)).map
        (generate count seedBits bound observationBits labelBits remainingBits evaluate) =
      ProbComp.eval (extract count seedBits bound observationBits labelBits remainingBits (do
        let seed ← BitString.sampleList seedBits
        return (evaluate seed, seed))) := by
  rw [generate_distribution, extract, ProbComp.eval_bind,
    ProbComp.eval_replicate_of_uniformList count seedBits _ (fun seed => (evaluate seed, seed))
      (by simp only [bind_pure_comp, ProbComp.eval_map, BitString.eval_sampleList])]
  simp only [PMF.bind_map, Function.comp_def]
  congr 1 with coins : 1
  refine (eval_hashSamples _ _ _ _ _ _ _ (by simp [length_listRows]) fun _ hsample => ?_).symm
  obtain ⟨seed, hseed, rfl⟩ := List.mem_map.mp hsample
  exact hbound seed (length_of_mem_listRows hseed)

/-- Every correctly sized seed produces the advertised fixed output length. -/
theorem length_generate (count seedBits bound observationBits labelBits remainingBits : ℕ)
    (evaluate : List Bool → List Bool × Bool)
    (hbound : ∀ seed, seed.length = seedBits → (evaluate seed).1.length ≤ bound)
    {tape : List Bool}
    (htape : tape.length =
      seedLength count seedBits bound observationBits labelBits remainingBits) :
    (generate count seedBits bound observationBits labelBits remainingBits evaluate tape).length =
      outputLength count seedBits bound observationBits labelBits remainingBits := by
  refine length_extract count seedBits bound observationBits labelBits remainingBits
    (do
      let seed ← BitString.sampleList seedBits
      return (evaluate seed, seed))
    ?_ ?_
  · simp only [bind_pure_comp, ProbComp.eval_map, BitString.eval_sampleList,
      PMF.support_map, Set.forall_mem_image, mem_support_uniformList_iff]
    exact hbound
  · rw [← eval_generate count seedBits bound observationBits labelBits remainingBits
      evaluate hbound]
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨tape, mem_support_uniformList_iff.mpr htape, rfl⟩

/-- The sampler's saved-seed evaluator implements the exact ensemble in the security theorem.
The observation bound only concerns outcomes in the support of the finite pair. -/
theorem eval_generate_of_realization {pair : SamplablePair} (saved : pair.SeedRealization)
    (n count bound observationBits labelBits remainingBits : ℕ)
    (hbound : ∀ observation ∈ ((pair.joint n).map Prod.fst).support,
      (pair.encode n observation).length ≤ bound) :
    (uniformList (seedLength count (saved.length n) bound
        observationBits labelBits remainingBits)).map
        (generate count (saved.length n) bound observationBits labelBits remainingBits
          (saved.evaluate n)) =
      ProbComp.eval (extract count (saved.length n) bound observationBits labelBits remainingBits
        (saved.sampleWithSeed n)) :=
  eval_generate count (saved.length n) bound observationBits labelBits remainingBits
    (saved.evaluate n) (fun _ h => saved.observation_length_le n bound hbound h)

end Cslib.Crypto.Pseudoentropy.ThreeSource

end
