/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Littlestone
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Randomized
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Agnostic
import Mathlib.Tactic.GCongr

/-!
# Sharp fixed-horizon agnostic online learning via Hoeffding–Hedge

`CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Agnostic` proves the fixed-horizon
oblivious Littlestone upper bound `2 √(T d log (T + 1))` using the general `[-1, 1]` Hedge bound
`expectedMistakes_hedgeLearner_le`. Applying the Hoeffding-sharpened Hedge bound
(`Experts.hedge_regret_le_hoeffding_sqrt` in `OnlineLearning.Hedge`, [Hoeffding1963]) directly to
`[0, 1]`-valued losses sharpens the constant by `2 √2` and removes the `log N ≤ T` side condition:

1. **Hoeffding–Hedge `√(T log N / 2)` bound** (`expectedMistakes_hedgeLearner_half_sqrt_le`):
   for every learning rate `η > 0`, `[0, 1]`-valued expert losses satisfy
   `log (∑ j, p t j * exp (-η ℓ t j)) ≤ -η ⟨p t, ℓ t⟩ + η ^ 2 / 8`. Tuning `η = √(8 log N / T)`
   yields expected regret at most `√(T log N / 2)` for every horizon `T` and every nonempty finite
   expert set ([BenDavidPalShalevShwartz2009, §3.1, Algorithm 2 and Theorem 11]).
2. **Finite-class and sharp Littlestone bounds** (`agnosticFinite`, `agnosticSOASharp`):
   instantiating Hoeffding–Hedge on a finite concept class `C` gives the `√(T log |C| / 2)` branch
   of [BenDavidPalShalevShwartz2009, §1.1, eq. (1) and Theorem 1]
   (`expectedMistakes_agnosticFinite_le`), and instantiating it on the SOA flip-experts gives
   `√(T d log (T + 1) / 2)` (`expectedMistakes_agnosticSOASharp_le`), matching the `√(½)` constant
   of [BenDavidPalShalevShwartz2009, §1.1, Theorem 1; §3.2, Algorithm 4] while using the
   `(T + 1) ^ d` expert bound `log_card_flipSets_le` so that the theorem holds for every `T : ℕ`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticFinite`: Hoeffding-tuned Hedge over a
  finite concept class.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticSOASharp`: Hoeffding-tuned agnostic
  SOA with the sharp `√(½)` constant.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_hedgeLearner_half_sqrt_le`:
  Hoeffding–Hedge regret `√(T log N / 2)` for `[0, 1]`-valued losses.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticFinite_le`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticSOASharp_le`: sharp
  fixed-horizon finite-class and Littlestone agnostic bounds.

## References

* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
* [Y. Freund, R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*][FreundSchapire1997]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)
open Finset
open scoped BigOperators

variable {α : Type*}

/-! ### Hoeffding-sharpened Hedge bound `√(T log N / 2)` -/

section HoeffdingHedge

/-- **Hoeffding-sharpened regret of Hedge over deterministic experts**
[BenDavidPalShalevShwartz2009, §3.1, Algorithm 2 and Theorem 11][FreundSchapire1997][Hoeffding1963]:
for any nonempty finite family of `N` experts and any horizon `T : ℕ`, Hedge with learning rate
`√(8 * log N / T)` incurs expected mistakes at most `mistakes (E i) S + √(T * log N / 2)` on every
labelled sequence `S` of length at most `T`, with no `log N ≤ T` side condition. -/
theorem expectedMistakes_hedgeLearner_half_sqrt_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → OnlineLearner α Bool) {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T) (i : ι) :
    expectedMistakes (hedgeLearner (√(8 * Real.log (Fintype.card ι) / T)) E) S ≤
      mistakes (E i) S + √((T : ℝ) * Real.log (Fintype.card ι) / 2) := by
  rw [expectedMistakes_hedgeLearner_of_le _ E S hS, mistakes_eq_sum_expertLoss_of_le E S hS i]
  exact Experts.hedge_regret_le_hoeffding_sqrt (T := T) (fun s _ j => expertLoss_mem_Icc E S s j) i

end HoeffdingHedge

/-! ### Finite-class and sharp Littlestone fixed-horizon learners -/

section FixedHorizon

/-- **Agnostic Hedge for a finite concept class** [BenDavidPalShalevShwartz2009, §1.1, eq. (1) and
Theorem 1; §3.1, Algorithm 2 and Theorem 11]: runs Hedge with Hoeffding-optimal learning rate
`√(8 * log |C| / T)` over the concepts of `C` as constant experts. -/
noncomputable def agnosticFinite (C : ConceptClass α Bool) [Fintype C] [Nonempty C]
    (T : ℕ) : RandomizedLearner α :=
  hedgeLearner (√(8 * Real.log (Fintype.card C) / T)) fun c : C => fun _ x => c.val x

/-- **Finite-class agnostic online learning bound** [BenDavidPalShalevShwartz2009, §1.1, eq. (1)
and Theorem 1; §3.1, Theorem 11]: for any nonempty finite concept class `C` and horizon `T`,
`agnosticFinite C T` incurs at most `√(T * log |C| / 2)` expected regret against every `c ∈ C` on
every labelled sequence `S` of length at most `T`. -/
theorem expectedMistakes_agnosticFinite_le {C : ConceptClass α Bool} [Fintype C] [Nonempty C]
    {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T) {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticFinite C T) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * Real.log (Fintype.card C) / 2) := by
  have h := expectedMistakes_hedgeLearner_half_sqrt_le
    (fun f : C => (fun _ x => f.val x : OnlineLearner α Bool)) S hS ⟨c, hc⟩
  simpa only [agnosticFinite, mistakes, mistakesFrom_classifier] using h

/-- **Hoeffding-sharpened agnostic SOA** [BenDavidPalShalevShwartz2009, §3.2, Algorithm 4]:
runs Hedge with learning rate `√(8 * log |flipSets T d| / T)` over the SOA flip-experts. -/
noncomputable def agnosticSOASharp (C : ConceptClass α Bool) (T d : ℕ) :
    RandomizedLearner α :=
  hedgeLearner (√(8 * Real.log (Fintype.card (flipSets T d)) / T))
    fun I : flipSets T d => flipExpert (soa C) I

/-- **Sharp Littlestone-dimension agnostic online learning bound**
[BenDavidPalShalevShwartz2009, §1.1, Theorem 1; §3.2, Algorithm 4]: if `littlestoneDim C ≤ d`,
then on every labelled sequence `S` of at most `T` rounds, `agnosticSOASharp C T d` makes at most
`√(T * d * log (T + 1) / 2)` more expected mistakes than any concept `c ∈ C`. -/
theorem expectedMistakes_agnosticSOASharp_le {C : ConceptClass α Bool} {d : ℕ}
    (hC : littlestoneDim C ≤ d) {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T)
    {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticSOASharp C T d) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * d * Real.log (T + 1) / 2) := by
  have hI := mistakeRounds_soa_mem_flipSets hC S hS hc
  have hNd := log_card_flipSets_le T d
  have h := expectedMistakes_hedgeLearner_half_sqrt_le
    (fun I : flipSets T d => flipExpert (soa C) I) S hS ⟨_, hI⟩
  rw [mistakes_flipExpert_mistakeRounds] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [mul_assoc (T : ℝ)]
  gcongr

end FixedHorizon

end Cslib.MachineLearning.OnlineLearning.MistakeBound
