/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete security and composition for interactive Sigma protocols

This module packages interactive Sigma protocol security into `Game.IndistinguishableWithin` and
`Game.SuccWithin` bounds over arbitrary concrete resource predicates `(Resource, Within)`:

* **Concrete Attack Game 20.4 SHVZK composition** (`chvzkRealGame` vs `chvzkSimGame`):
  exact additive composition under `andProof` (`indistinguishableWithin_chvzkGame_andProof`) and
  linear error scaling `K n * εP + K n * εS` under `k`-fold `parallelRepetition`
  (`indistinguishableWithin_chvzkGame_parallelRepetition`).
* **Concrete `k`-fold parallel soundness amplification**:
  `succWithin_soundGame_parallelRepetition` packages `k`-fold parallel repetition over
  `SigmaProtocol.soundGame` in the plain model to `(1 / |C n|) ^ (k n)` without requiring an
  inhabited witness type: `parallelRepetition_specialSoundness` is applied with witnesses in
  `Option W`. `succWithin_acceptanceGame` and
  `succWithin_acceptanceGame_parallelRepetition` prove the corresponding `1 / |C (idx n)|` and
  `(1 / |C (idx n)|) ^ (k (idx n))` bounds against `MaliciousProver` in `acceptanceGame` directly
  from `SpecialSoundness` and encoding injectivity, without requiring an extractor certificate or
  inhabited witness type.
* **Conditional Rule-2 PoK transfer step**:
  `succWithin_bind_acceptanceGame_of_reduction_within` transfers a `Game.SuccWithin` bound on the
  rewinding `knowledgeExtractor` (over statement distribution `μ` and separate extractor resource
  predicate `(WithinExt, mapRes)`) to a `1 / |C (idx n)| + 2 * δ n r + √(ε_ext n (mapRes n r))`
  `Game.SuccWithin` bound on `acceptanceGame` (`#4088`, `#5285`, `#5293`).
* **Non-vacuity boundary refutations**: `not_succWithin_acceptanceGame_of_card_one` (using
  `constantProver`) and `not_succWithin_acceptanceGame_parallelRepetition_zero` (using
  `zeroRepProver`) exhibit explicit provers achieving acceptance probability `1` when the challenge
  space has size `1` or the repetition count is `0`.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.constantProver`: a stateless `MaliciousProver` returning a
  fixed encoded commitment and response word.
* `Cslib.Crypto.Protocols.SigmaProtocol.zeroRepProver`: an opaque stateless `MaliciousProver`
  returning empty commitment, state, and response words (matching `enc.parallelRepetition k`
  whenever `k i = 0`).

Both provers are opaque; `constantProver_commit`, `constantProver_respond`,
`zeroRepProver_commit`, and `zeroRepProver_respond` state unconditionally what their two stages
return (`isPPT_zeroRepProver` certifies uniform strict PPT for `zeroRepProver`).

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_chvzkGame_andProof`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_chvzkGame_parallelRepetition`
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_soundGame_parallelRepetition`
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_acceptanceGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_acceptanceGame_parallelRepetition`
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_bind_acceptanceGame_of_reduction_within`
* `Cslib.Crypto.Protocols.SigmaProtocol.isPPT_zeroRepProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_acceptanceGame_of_card_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_acceptanceGame_parallelRepetition_zero`
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete Attack Game 20.4 SHVZK composition -/

section ConcreteSHVZK

/-- Concrete Attack Game 20.4 indistinguishability for `AND`-composed Sigma protocols
`P₀'.andProof P₁'` against `andSimulator sim₀ sim₁`, adding honest-transcript and simulator
realization errors across both components. -/
theorem indistinguishableWithin_chvzkGame_andProof
    {I : Type} {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : I → Type} {σ : Type} {Resource : Type*}
    {P₀ P₀' : ∀ i, SigmaProtocol (X₀ i) (Y₀ i) (T₀ i) (C i) (Z₀ i)}
    {P₁ P₁' : ∀ i, SigmaProtocol (X₁ i) (Y₁ i) (T₁ i) (C i) (Z₁ i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R₀ : ∀ i, X₀ i → Y₀ i → Prop} {R₁ : ∀ i, X₁ i → Y₁ i → Prop}
    {setup : ℕ → PMF I}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (T₀ i × Z₀ i)}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (T₁ i × Z₁ i)}
    {sim₀ : Simulator I Y₀ T₀ C Z₀} {sim₁ : Simulator I Y₁ T₁ C Z₁}
    {δ₀ δ₁ : I → ℝ≥0∞}
    {Within : ℕ → Resource →
      CHVZKAdversary I (fun i => X₀ i × X₁ i) (fun i => Y₀ i × Y₁ i)
        (fun i => T₀ i × T₁ i) C (fun i => Z₀ i × Z₁ i) σ → Prop}
    {εP₀ εP₁ εS₀ εS₁ : ℕ → Resource → ℝ≥0}
    (hS₀ : ∀ i, (P₀ i).SpecialHVZK (R₀ i) (simulate₀ i))
    (hS₁ : ∀ i, (P₁ i).SpecialHVZK (R₁ i) (simulate₁ i))
    (hreal₀ : SimulatorRealizedBy simulate₀ sim₀ δ₀)
    (hreal₁ : SimulatorRealizedBy simulate₁ sim₁ δ₁)
    (htrans₀ : ∀ n r, ∀ i ∈ (setup n).support, ∀ x₀ y₀, R₀ i x₀ y₀ → ∀ c,
      CloseTo ((P₀ i).transcript x₀ y₀ c) ((P₀' i).transcript x₀ y₀ c) (εP₀ n r))
    (htrans₁ : ∀ n r, ∀ i ∈ (setup n).support, ∀ x₁ y₁, R₁ i x₁ y₁ → ∀ c,
      CloseTo ((P₁ i).transcript x₁ y₁ c) ((P₁' i).transcript x₁ y₁ c) (εP₁ n r))
    (hδ₀ : ∀ n r, ∀ i ∈ (setup n).support, δ₀ i ≤ εS₀ n r)
    (hδ₁ : ∀ n r, ∀ i ∈ (setup n).support, δ₁ i ≤ εS₁ n r) :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (P₀' i).andProof (P₁' i))
        (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) setup)
      (chvzkSimGame (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) setup
        (andSimulator sim₀ sim₁))
      Within (fun n r => (εP₀ n r + εP₁ n r) + (εS₀ n r + εS₁ n r)) := by
  intro n r A _
  have hreal := simulatorRealizedBy_andSimulator hreal₀ hreal₁
  refine hreal.advantage_chvzkGame_le_of_closeTo_transcript
    (fun i => andProof_specialHVZK (hS₀ i) (hS₁ i)) ?_ ?_ A
  · intro i hi x y hxy c
    simpa only [ENNReal.coe_add] using
      closeTo_andProof_transcript (htrans₀ n r i hi x.1 y.1 hxy.1 c)
        (htrans₁ n r i hi x.2 y.2 hxy.2 c)
  · intro i hi
    simpa only [ENNReal.coe_add] using add_le_add (hδ₀ n r i hi) (hδ₁ n r i hi)

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold `parallelRepetition` against
`parallelSimulator sim k`, scaling per-session transcript and realization errors linearly by `K n`
whenever `k i ≤ K n` on `(setup n).support`. -/
theorem indistinguishableWithin_chvzkGame_parallelRepetition
    {I : Type} {X Y T C Z : I → Type} {σ : Type} {Resource : Type*}
    {P P' : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {setup : ℕ → PMF I}
    (k : I → ℕ) (K : ℕ → ℕ)
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z}
    {δ : I → ℝ≥0∞}
    {Within : ℕ → Resource →
      CHVZKAdversary I X Y (fun i => Fin (k i) → T i) (fun i => Fin (k i) → C i)
        (fun i => Fin (k i) → Z i) σ → Prop}
    {εP εS : ℕ → Resource → ℝ≥0}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (hk : ∀ n, ∀ i ∈ (setup n).support, k i ≤ K n)
    (htrans : ∀ n r, ∀ i ∈ (setup n).support, ∀ x y, R i x y → ∀ c,
      CloseTo ((P i).transcript x y c) ((P' i).transcript x y c) (εP n r))
    (hδ : ∀ n r, ∀ i ∈ (setup n).support, δ i ≤ εS n r) :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (P' i).parallelRepetition (k i)) R setup)
      (chvzkSimGame R setup (parallelSimulator sim k))
      Within (fun n r => (K n : ℝ≥0) * εP n r + (K n : ℝ≥0) * εS n r) := by
  intro n r A _
  have hreal' := simulatorRealizedBy_parallelSimulator k hreal
  refine hreal'.advantage_chvzkGame_le_of_closeTo_transcript
    (fun i => parallelRepetition_specialHVZK (hS i)) ?_ ?_ A
  · intro i hi x y hxy c
    refine (closeTo_parallelRepetition_transcript fun j =>
      htrans n r i hi x y hxy (c j)).mono ?_
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk n i hi)) zero_le
  · intro i hi
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
      mul_le_mul' (Nat.cast_le.mpr (hk n i hi)) (hδ n r i hi)

end ConcreteSHVZK

/-! ### Concrete soundness and PoK bounds -/

section ConcreteSoundness

/-- A special-soundness extractor, read with witnesses in `Option W`: the relation holds at
`some w` when `R w y` does. `Option W` is inhabited, so `parallelRepetition_specialSoundness`
applies to the result at every repetition count, with no hypothesis on `W`. -/
private theorem SpecialSoundness.some {X Y T C Z W : Type} {P : SigmaProtocol X Y T C Z}
    {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W} (h : P.SpecialSoundness R extract) :
    P.SpecialSoundness (fun ow y => ∃ w, ow = some w ∧ R w y)
      fun y t c z c' z' => some (extract y t c z c' z') :=
  fun y t c z c' z' hc hz hz' => ⟨_, rfl, h y t c z c' z' hc hz hz'⟩

/-- Concrete exponential `Game.SuccWithin` soundness bound `(1 / |C n|) ^ (k n)` for `k`-fold
`parallelRepetition` over `SigmaProtocol.soundGame` in the plain model on false statements
`y n ∉ Interactive.language (Function.swap (R n))`, without requiring `[Inhabited (W n)]`. -/
theorem succWithin_soundGame_parallelRepetition
    {X Y T C Z W : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    {P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n)}
    {R : ∀ n, W n → Y n → Prop}
    {extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n}
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (k : ℕ → ℕ) {y : ∀ n, Y n} (hy : ∀ n, y n ∉ Interactive.language (Function.swap (R n)))
    {Within : ℕ → Resource →
      (∀ n, ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          ((P n).parallelRepetition (k n)).interactiveSpec Unit)) → Prop} :
    Game.SuccWithin
      (fun A n => ((P n).parallelRepetition (k n)).soundGame (y n) (fun _ => A n) n)
      Within (fun n _ => (1 / (Fintype.card (C n) : ℝ≥0)) ^ (k n)) := by
  classical
  intro n _ A _
  have hpar := parallelRepetition_specialSoundness (k := k n) (hsound n).some
  refine (hpar.succWithin_soundGame (Within := fun _ (_ : Unit) _ => True)
    (fun ⟨_, w, _, hw⟩ => hy n ⟨w, hw⟩) n () (fun _ => A n) trivial).trans_eq ?_
  simp [Fintype.card_fin, one_div]

private theorem succProbability_acceptanceGame_le
    {I : Type} {X Y T C Z W : I → Type}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} {R : ∀ i, W i → Y i → Prop}
    {i : I} {extract : Y i → T i → C i → Z i → C i → Z i → W i}
    (hsound : (P i).SpecialSoundness (R i) extract)
    {y : Y i} (hy : ¬ ∃ w, R i w y) (A : MaliciousProver I) :
    Game.succProbability (acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))) ≤
      1 / (Fintype.card (C i) : ℝ≥0) := by
  classical
  have hle :
      (acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))) true ≤
        (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by
    simp only [acceptanceGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine Probability.PMF.bind_apply_le_on_support _ fun ts _ => ?_
    let E : Finset (C i) := Finset.univ.filter fun c => ∃ z, AcceptsWord P enc i y ts.1 c z
    have hcard : E.card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => by
      by_contra hne
      obtain ⟨_, t₁, z₁, ht₁, _, hacc₁⟩ := (Finset.mem_filter.mp hc₁).2
      obtain ⟨_, t₂, z₂, ht₂, _, hacc₂⟩ := (Finset.mem_filter.mp hc₂).2
      rw [(enc.commitment i).injective (ht₂.trans ht₁.symm)] at hacc₂
      exact hy (hsound.exists_witness hne hacc₁ hacc₂)
    rw [PMF.bind_apply]
    have hinner := Probability.PMF.tsum_mul_le_card_mul_add (PMF.uniformOfFintype (C i))
      (fun c => by rw [PMF.uniformOfFintype_apply]) E
      (f := fun c =>
        ((ProbComp.eval (A.respond i ts.2 (enc.challenge i c))).bind fun z =>
          PMF.pure (decide (AcceptsWord P enc i y ts.1 c z))) true)
      (B := 0) fun c => by
        rw [add_zero]
        by_cases hc : c ∈ E
        · simp only [hc, ↓reduceIte]
          exact PMF.coe_le_one _ true
        · simp only [hc, ↓reduceIte]
          refine Probability.PMF.bind_apply_le_on_support _ fun z _ => ?_
          have hno : ¬ AcceptsWord P enc i y ts.1 c z := fun hz =>
            hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨z, hz⟩⟩)
          simp [hno]
    rw [add_zero] at hinner
    exact hinner.trans (by
      simpa using mul_le_mul_left (Nat.cast_le (α := ℝ≥0∞).mpr hcard) (Fintype.card (C i) : ℝ≥0∞)⁻¹)
  ennreal_to_nnreal [Game.succProbability, one_div] using hle

/-- Concrete soundness in `Game.SuccWithin` for `acceptanceGame` against `MaliciousProver I`
over arbitrary `(Resource, Within)` on false statements `∀ n, ¬ ∃ w, R (idx n) w (y n)`, proved
directly from `SpecialSoundness` without requiring an extractor certificate or inhabited witness
type. -/
theorem succWithin_acceptanceGame
    {I : Type} {X Y T C Z W : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} {R : ∀ i, W i → Y i → Prop}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} (hy : ∀ n, ¬ ∃ w, R (idx n) w (y n))
    {Within : ℕ → Resource → MaliciousProver I → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame P enc A (idx n) (y n) (PMF.uniformOfFintype (C (idx n))))
      Within (fun n _ => 1 / (Fintype.card (C (idx n)) : ℝ≥0)) :=
  fun n _ A _ => succProbability_acceptanceGame_le (hsound (idx n)) (hy n) A

/-- Concrete soundness in `Game.SuccWithin` for `acceptanceGame` of `k`-fold `parallelRepetition`
against `MaliciousProver I` over arbitrary `(Resource, Within)` on false statements
`∀ n, ¬ ∃ w, R (idx n) w (y n)`: the acceptance probability is at most
`(1 / |C (idx n)|) ^ (k (idx n))`, with no extractor certificate or inhabited witness premise. -/
theorem succWithin_acceptanceGame_parallelRepetition
    {I : Type} {X Y T C Z W : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} {R : ∀ i, W i → Y i → Prop}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (k : I → ℕ)
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} (hy : ∀ n, ¬ ∃ w, R (idx n) w (y n))
    {Within : ℕ → Resource → MaliciousProver I → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (P i).parallelRepetition (k i))
        (enc.parallelRepetition k) A (idx n) (y n)
        (PMF.uniformOfFintype (Fin (k (idx n)) → C (idx n))))
      Within (fun n _ => (1 / (Fintype.card (C (idx n)) : ℝ≥0)) ^ (k (idx n))) := by
  classical
  intro n _ A _
  have hpar := parallelRepetition_specialSoundness (k := k (idx n)) (hsound (idx n)).some
  refine (succProbability_acceptanceGame_le (P := fun i => (P i).parallelRepetition (k i))
    (enc := enc.parallelRepetition k) (R := fun i ow y => ∃ w, ow = some w ∧ R i w y)
    (i := idx n) hpar (fun ⟨_, w, _, hw⟩ => hy n ⟨w, hw⟩) A).trans_eq ?_
  simp [Fintype.card_fin, one_div]

/-- Conditional Rule-2 PoK algebraic transfer step (not a standalone cited headline; tracked in
`#4088`, `#5285`, `#5293`; see `policy/statements.md`, "Faithful headlines"): over a statement
distribution `μ n : PMF (Y (idx n))`, if `sampleChallenge` is within statistical distance `δ n r`
of uniform, `mapRes` maps admissible provers under `WithinAcc` to `WithinExt`-admissible
`knowledgeExtractor` programs, and `extractionGame` has `Game.SuccWithin` probability at most
`ε_ext n (mapRes n r)`, then average honest-verifier acceptance is at most
`1 / |C (idx n)| + 2 * δ n r + √(ε_ext n (mapRes n r))`. Meaningful computational bounds on
`ε_ext` require `WithinExt` to charge adversary descriptions and runtime budgets rather than
transitions alone (`#5285`). -/
theorem succWithin_bind_acceptanceGame_of_reduction_within
    {I : Type} {X Y T C Z W : I → Type} {Resource ExtResource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {R : ∀ i, W i → Y i → Prop}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    {extractWord : I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool →
      List Bool}
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    (sampleChallenge : ∀ i, ProbComp (C i))
    {idx : ℕ → I} (μ : ∀ n, PMF (Y (idx n)))
    {WithinAcc : ℕ → Resource → MaliciousProver I → Prop}
    {WithinExt : ℕ → ExtResource → (I × List Bool → ProbComp (List Bool)) → Prop}
    (mapRes : ℕ → Resource → ExtResource)
    {δ : ℕ → Resource → ℝ≥0} {ε_ext : ℕ → ExtResource → ℝ≥0}
    (hclose : ∀ n r, CloseTo (PMF.uniformOfFintype (C (idx n)))
      (ProbComp.eval (sampleChallenge (idx n))) (δ n r))
    (hmap : ∀ n r A, WithinAcc n r A →
      WithinExt n (mapRes n r) (knowledgeExtractor enc sampleChallenge extractWord A))
    (hext : Game.SuccWithin
      (fun E n => (μ n).bind fun y => extractionGame enc encW R E (idx n) y)
      WithinExt ε_ext) :
    Game.SuccWithin
      (fun A n => (μ n).bind fun y =>
        acceptanceGame P enc A (idx n) y (PMF.uniformOfFintype (C (idx n))))
      WithinAcc
      (fun n r =>
        1 / (Fintype.card (C (idx n)) : ℝ≥0) + 2 * δ n r +
          ⟨√(ε_ext n (mapRes n r)), Real.sqrt_nonneg _⟩) := by
  intro n r A hw
  have hle := le_add_sqrt_bind_extractionGame hsound hreal A (idx n) (μ n) (hclose n r)
  have hsqrt :
      √(Game.succProbability ((μ n).bind fun y =>
          extractionGame enc encW R (knowledgeExtractor enc sampleChallenge extractWord A)
            (idx n) y)) ≤
        √(ε_ext n (mapRes n r)) :=
    Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hext n (mapRes n r) _ (hmap n r A hw)))
  rw [← NNReal.coe_le_coe]
  push_cast
  exact hle.trans (add_le_add le_rfl hsqrt)

end ConcreteSoundness

/-! ### Non-vacuity boundary refutations -/

section BoundaryRefutations

/-- A stateless `MaliciousProver` returning fixed encoded commitment and response words. -/
def constantProver {I : Type} {Y T C Z : I → Type}
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i) : MaliciousProver I where
  commit i _ := pure (enc.commitment i (t i), [])
  respond i _ _ := pure (enc.response i (z i))

/-- A stateless `MaliciousProver` returning empty commitment, state, and response words (which equal
the `enc.parallelRepetition k` encodings whenever `k i = 0`). -/
def zeroRepProver (I : Type) : MaliciousProver I where
  commit _ _ := pure ([], [])
  respond _ _ _ := pure []

/-- The first stage of `constantProver` returns the encoded commitment `t i` and an empty state,
whatever the statement word. -/
@[simp] theorem constantProver_commit {I : Type} {Y T C Z : I → Type}
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i) (i : I) (yWord : List Bool) :
    (constantProver enc t z).commit i yWord = pure (enc.commitment i (t i), []) := by
  rfl

/-- The second stage of `constantProver` returns the encoded response `z i`, whatever the state
and challenge words. -/
@[simp] theorem constantProver_respond {I : Type} {Y T C Z : I → Type}
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i) (i : I) (sWord cWord : List Bool) :
    (constantProver enc t z).respond i sWord cWord = pure (enc.response i (z i)) := by
  rfl

/-- The first stage of `zeroRepProver I` unconditionally returns empty commitment and state
words. -/
@[simp] theorem zeroRepProver_commit {I : Type} (i : I) (yWord : List Bool) :
    (zeroRepProver I).commit i yWord = pure ([], []) := by
  rfl

/-- The second stage of `zeroRepProver I` unconditionally returns an empty response word. -/
@[simp] theorem zeroRepProver_respond {I : Type} (i : I) (sWord cWord : List Bool) :
    (zeroRepProver I).respond i sWord cWord = pure [] := by
  rfl

/-- `zeroRepProver I` is uniform strict PPT for every index encoding `encI`. -/
theorem isPPT_zeroRepProver {I : Type} (encI : I ↪ List Bool) :
    (zeroRepProver I).IsPPT encI where
  commit := by
    change IsPPTOn (encProd encI encBits) (encProd encBits encBits) fun _ => pure ([], [])
    fun_prop
  respond := by
    change IsPPTOn (encProd encI (encProd encBits encBits)) encBits fun _ => pure []
    fun_prop

open Classical in
private theorem succProbability_acceptanceGame_of_word
    {I : Type} {X Y T C Z : I → Type}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (enc : Encoding I Y T C Z) (A : MaliciousProver I) {i : I} {y : Y i}
    {tWord zWord : List Bool}
    (hcommit : A.commit i (enc.statement i y) = pure (tWord, []))
    (hrespond : ∀ c : C i, A.respond i [] (enc.challenge i c) = pure zWord)
    (hacc : ∀ c : C i, AcceptsWord P enc i y tWord c zWord) :
    Game.succProbability (acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))) = 1 := by
  have hdec : ∀ c : C i, decide (AcceptsWord P enc i y tWord c zWord) = true :=
    fun c => decide_eq_true (hacc c)
  simp only [acceptanceGame, hcommit, hrespond, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, hdec, PMF.bind_const, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

/-- **Single-challenge `acceptanceGame` lower bound**: if `A` deterministically commits to
`tWord` with empty state and responds `zWord` on challenge `c₀`, and `(tWord, c₀, zWord)` is
accepted by `P i`, then `A` wins `acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))` with
probability at least `(Fintype.card (C i) : ℝ≥0)⁻¹`. -/
theorem inv_card_le_succProbability_acceptanceGame_of_word
    {I : Type} {X Y T C Z : I → Type}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} (A : MaliciousProver I) {i : I}
    [Fintype (C i)] [Nonempty (C i)] {y : Y i}
    {c₀ : C i} {tWord zWord : List Bool}
    (hcommit : A.commit i (enc.statement i y) = pure (tWord, []))
    (hrespond : A.respond i [] (enc.challenge i c₀) = pure zWord)
    (hacc : AcceptsWord P enc i y tWord c₀ zWord) :
    (Fintype.card (C i) : ℝ≥0)⁻¹ ≤
      Game.succProbability (acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))) := by
  classical
  have hle :
      (Fintype.card (C i) : ℝ≥0∞)⁻¹ ≤
        (acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))) true := by
    simp only [acceptanceGame, hcommit, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ c₀)
    rw [hrespond, ProbComp.eval_pure, PMF.pure_bind]
    simp [hacc, PMF.uniformOfFintype_apply]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Non-vacuity boundary refutation: if the challenge space at `(idx n₀)` has cardinality `1` and
`(t, c₀, z)` is accepting for the unique challenge `c₀`, `constantProver` convinces the verifier
with probability `1`, refuting `Game.SuccWithin` for every bound `ε n₀ r₀ < 1`. -/
theorem not_succWithin_acceptanceGame_of_card_one
    {I : Type} {X Y T C Z : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i)
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver I → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hcard : Fintype.card (C (idx n₀)) = 1) (c₀ : C (idx n₀))
    (hacc : (P (idx n₀)).Accepts (y n₀) (t (idx n₀)) c₀ (z (idx n₀)))
    (hw : Within n₀ r₀ (constantProver enc t z)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame P enc A (idx n) (y n) (PMF.uniformOfFintype (C (idx n))))
      Within ε := by
  have : Subsingleton (C (idx n₀)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  intro hsucc
  have h1 := hsucc n₀ r₀ (constantProver enc t z) hw
  have hprob : Game.succProbability
      (acceptanceGame P enc (constantProver enc t z) (idx n₀) (y n₀)
        (PMF.uniformOfFintype (C (idx n₀)))) = 1 :=
    succProbability_acceptanceGame_of_word P enc (constantProver enc t z)
      (constantProver_commit ..) (fun _ => constantProver_respond ..)
      fun c => ⟨t (idx n₀), z (idx n₀), rfl, rfl, (Subsingleton.elim c c₀) ▸ hacc⟩
  rw [hprob] at h1
  exact hlt.not_ge h1

private theorem encFinFn_eq_nil_of_zero {count : ℕ} (h0 : count = 0) {Value : Type}
    (enc : Value ↪ List Bool) (f : Fin count → Value) :
    encFinFn count enc f = [] := by
  subst h0
  rw [encFinFn_apply, List.ofFn_zero, encList_nil]

/-- Non-vacuity boundary refutation for `parallelRepetition`: when the repetition count is `0` at
`idx n₀`, the empty-tuple challenge space has size `1` and `zeroRepProver I` achieves acceptance
probability `1`, refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`. -/
theorem not_succWithin_acceptanceGame_parallelRepetition_zero
    {I : Type} {X Y T C Z : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (enc : Encoding I Y T C Z) (k : I → ℕ)
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver I → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hk0 : k (idx n₀) = 0)
    (hw : Within n₀ r₀ (zeroRepProver I)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (P i).parallelRepetition (k i))
        (enc.parallelRepetition k) A (idx n) (y n)
        (PMF.uniformOfFintype (Fin (k (idx n)) → C (idx n))))
      Within ε := by
  intro hsucc
  have h1 := hsucc n₀ r₀ (zeroRepProver I) hw
  let t₀ : Fin (k (idx n₀)) → T (idx n₀) := fun j => Fin.elim0 (hk0 ▸ j)
  let z₀ : Fin (k (idx n₀)) → Z (idx n₀) := fun j => Fin.elim0 (hk0 ▸ j)
  have ht : (enc.parallelRepetition k).commitment (idx n₀) t₀ = [] :=
    encFinFn_eq_nil_of_zero hk0 _ t₀
  have hz : (enc.parallelRepetition k).response (idx n₀) z₀ = [] :=
    encFinFn_eq_nil_of_zero hk0 _ z₀
  have hprob : Game.succProbability
      (acceptanceGame (fun i => (P i).parallelRepetition (k i))
        (enc.parallelRepetition k) (zeroRepProver I) (idx n₀) (y n₀)
        (PMF.uniformOfFintype (Fin (k (idx n₀)) → C (idx n₀)))) = 1 :=
    succProbability_acceptanceGame_of_word (fun i => (P i).parallelRepetition (k i))
      (enc.parallelRepetition k) (zeroRepProver I)
      (zeroRepProver_commit (idx n₀) _) (fun _ => zeroRepProver_respond (idx n₀) _ _)
      fun _ => ⟨t₀, z₀, ht, hz, parallelRepetition_accepts_iff.mpr fun j => Fin.elim0 (hk0 ▸ j)⟩
  rw [hprob] at h1
  exact hlt.not_ge h1

end BoundaryRefutations

end Cslib.Crypto.Protocols.SigmaProtocol
