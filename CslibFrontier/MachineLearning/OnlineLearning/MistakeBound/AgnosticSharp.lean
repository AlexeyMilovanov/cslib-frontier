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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Agnostic
import CslibFrontier.Probability.HoeffdingStep
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharp fixed-horizon agnostic online learning via Hoeffding–Hedge

`CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Agnostic` proves the fixed-horizon
oblivious Littlestone upper bound `2 √(T d log (T + 1))` using the general `[-1, 1]` Hedge bound
`expectedMistakes_hedgeLearner_le`. Applying Hoeffding's uncentered log-MGF lemma
(`Cslib.Probability.PMF.log_sum_mul_exp_le`, [Hoeffding1963]) directly to `[0, 1]`-valued losses
sharpens the constant by `2 √2` and removes the `log N ≤ T` side condition:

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

private theorem hedge_regret_le_hoeffding {ι : Type*} [Fintype ι] [Nonempty ι]
    {ℓ : ℕ → ι → ℝ} {T : ℕ} {η : ℝ} (hη : 0 < η)
    (hℓ : ∀ s < T, ∀ j, ℓ s j ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * (T : ℝ) / 8 + Real.log (Fintype.card ι) / η := by
  have hφ : ∀ s < T, ∀ j, 0 < Experts.hedgeFactor η (ℓ s j) := fun _ _ _ => by
    rw [Experts.hedgeFactor_apply]
    exact Real.exp_pos _
  have hmaster := Experts.sum_log_le_log_card_add hφ i
  simp only [Experts.hedgeFactor_apply, Real.log_exp] at hmaster
  have hstep : ∀ t ∈ range T,
      Real.log (∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * Real.exp (-(η * ℓ t j))) ≤
        -(η * ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j) + η ^ 2 / 8 := by
    intro t ht
    have ht' : t < T := mem_range.mp ht
    have hφt : ∀ s < t, ∀ j, 0 < Experts.hedgeFactor η (ℓ s j) := fun s hs => hφ s (by omega)
    let p : ι → ℝ := fun j => Experts.prob (Experts.hedgeFactor η) ℓ t j
    let q : PMF ι := PMF.ofFintype (fun j => ENNReal.ofReal (p j))
      (sum_ofReal_prob_hedgeFactor η ℓ t)
    have hq : ∀ j, (q j).toReal = p j := fun j => by
      simp only [q, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (Experts.prob_nonneg hφt j)
    have hhoeff := Cslib.Probability.PMF.log_sum_mul_exp_le q (ℓ t) (a := 0) (b := 1)
      (fun j _ => hℓ t ht' j) (-η)
    simp only [hq, neg_mul, sub_zero, one_pow, mul_one, neg_sq] at hhoeff
    exact hhoeff
  have hsum_step := sum_le_sum hstep
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum_step
  rw [sum_neg_distrib, ← mul_sum] at hmaster
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

private theorem sqrt_eight_div_mul_add_div {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    √(8 * L / T) * T / 8 + L / √(8 * L / T) = √(T * L / 2) := by
  have h := Real.sqrt_div_mul_add_div_sqrt_div hL (by positivity : (0 : ℝ) < T / 8)
  rw [show L / (T / 8) = 8 * L / T by ring, ← Real.sqrt_sq zero_le_two,
    ← Real.sqrt_mul (sq_nonneg 2),
    show (2 : ℝ) ^ 2 * (T / 8 * L) = T * L / 2 by ring] at h
  linarith

/-- **Hoeffding-sharpened regret of Hedge over deterministic experts**
[BenDavidPalShalevShwartz2009, §3.1, Algorithm 2 and Theorem 11][FreundSchapire1997][Hoeffding1963]:
for any nonempty finite family of `N` experts and any horizon `T : ℕ`, Hedge with learning rate
`√(8 * log N / T)` incurs expected mistakes at most `mistakes (E i) S + √(T * log N / 2)` on every
labelled sequence `S` of length at most `T`, with no `log N ≤ T` side condition. -/
theorem expectedMistakes_hedgeLearner_half_sqrt_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → OnlineLearner α Bool) {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T) (i : ι) :
    expectedMistakes (hedgeLearner (√(8 * Real.log (Fintype.card ι) / T)) E) S ≤
      mistakes (E i) S + √((T : ℝ) * Real.log (Fintype.card ι) / 2) := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · rw [expectedMistakes_hedgeLearner_of_le _ E S hS, mistakes_eq_sum_expertLoss_of_le E S hS i]
    simp
  rcases Nat.lt_or_eq_of_le (Fintype.card_pos (α := ι)) with h2 | h1
  · rw [expectedMistakes_hedgeLearner_of_le _ E S hS, mistakes_eq_sum_expertLoss_of_le E S hS i]
    have hL : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast h2)
    have hT : (0 : ℝ) < T := by exact_mod_cast hTpos
    have hη : 0 < √(8 * Real.log (Fintype.card ι) / T) := Real.sqrt_pos.mpr (by positivity)
    have hreg := hedge_regret_le_hoeffding (T := T) hη (fun s _ j => expertLoss_mem_Icc E S s j) i
    rw [add_assoc, sqrt_eight_div_mul_add_div hL hT] at hreg
    exact hreg
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hlog : Real.log (Fintype.card ι) = 0 := by rw [← h1, Nat.cast_one, Real.log_one]
    rw [expectedMistakes_hedgeLearner_subsingleton, hlog, mul_zero, zero_div, Real.sqrt_zero,
      add_zero]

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
