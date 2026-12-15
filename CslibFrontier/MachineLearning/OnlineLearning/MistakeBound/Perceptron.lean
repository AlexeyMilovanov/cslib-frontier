/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The perceptron mistake bound

The **perceptron** [Novikoff1962] [Block1962] [ShalevShwartzBenDavid2014, §21.4] is an online
learner on a real inner product space `E`. It keeps a weight vector `w`, starting at `0`, predicts
`true` on `x` iff `0 < ⟪w, x⟫`, and on a mistake on the example `(x, y)` updates
`w ← w + s(y) • x`, where `s(y) = ±1` is the signed label (`signedLabel`). The weight vector is a
function of the history (`perceptronWeight`), so the perceptron is an `OnlineLearner E Bool`.

**Novikoff's theorem.** Suppose that some `u : E` separates the sequence with margin `γ ≥ 0`, that
is, `γ ≤ s(y) ⟪u, x⟫` for every example, and that every instance has norm at most `R`. Then the
number `M` of mistakes satisfies `M γ² ≤ R² ‖u‖²` (`mistakes_perceptron_mul_sq_le`). For a unit
separator and `γ > 0`, this is `M ≤ (R / γ)²` (`mistakes_perceptron_le`), independent of the length
of the sequence and of the dimension of `E`. The proof tracks two quantities over the mistakes:
`⟪u, w⟫` grows by at least `γ` per mistake, while `‖w‖²` grows by at most `R²` because the
prediction was wrong; Cauchy–Schwarz combines them.

The hypothesis `0 ≤ γ` is needed: with `u = 0` and `γ < 0` the margin condition holds for every
sequence, while the bound `M γ² ≤ 0` fails as soon as the perceptron errs. A positive margin makes
the sequence realizable by the halfspace `x ↦ decide (0 < ⟪u, x⟫)` (`realizable_of_margin`). The
bound is stated per sequence: the margin is a property of the instances presented, not only of the
target concept.

Without separation, the alignment can fall short of the target on an update.
Summing the shortfalls and the actual update energies gives a bound for any comparator.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.signedLabel`: the `±1` encoding of labels.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.perceptronWeight`: the weight vector after a
  history.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.perceptron`: the perceptron as an online
  learner.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_perceptron_mul_le_energy_add_deficit`:
  mistake bound in terms of update energy and cumulative margin shortfall.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_perceptron_mul_sq_le`: Novikoff's
  bound `M γ² ≤ R² ‖u‖²`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_perceptron_le`: `M ≤ (R / γ)²` for
  a unit separator.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.realizable_of_margin`: a positive margin makes
  the sequence realizable by a halfspace.

## References

* [H. D. Block, *The perceptron: a model for brain functioning. I*][Block1962]
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine
  Learning*][MohriRostamizadehTalwalkar2018],
  second edition, §8.3, equation (8.24).
* [A. B. J. Novikoff, *On convergence proofs on perceptrons*][Novikoff1962]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open RealInnerProductSpace

/-- The `±1` encoding of a Boolean label: `true ↦ 1`, `false ↦ -1`. -/
def signedLabel (y : Bool) : ℝ := if y then 1 else -1

@[simp] theorem signedLabel_true : signedLabel true = 1 := by
  simp [signedLabel]

@[simp] theorem signedLabel_false : signedLabel false = -1 := by
  simp [signedLabel]

theorem signedLabel_sq (y : Bool) : signedLabel y ^ 2 = 1 := by cases y <;> norm_num

/-- One step of the perceptron on the example `p = (x, y)`: keep `w` if its prediction
`0 < ⟪w, x⟫` is correct, and otherwise add `s(y) • x`. -/
@[expose] noncomputable def perceptronStep (w : E) (p : E × Bool) : E :=
  if decide (0 < ⟪w, p.1⟫) = p.2 then w else w + signedLabel p.2 • p.1

/-- The perceptron's weight vector after the history `h`, starting from `0`. -/
@[expose] noncomputable def perceptronWeight (h : List (E × Bool)) : E := h.foldl perceptronStep 0

/-- The perceptron [Novikoff1962] [ShalevShwartzBenDavid2014, §21.4]: predict `true` on `x` iff
`0 < ⟪w, x⟫` for the current weight vector `w`. -/
@[expose] noncomputable def perceptron : OnlineLearner E Bool := fun h x =>
  decide (0 < ⟪perceptronWeight h, x⟫)

@[simp] theorem perceptronWeight_nil : perceptronWeight ([] : List (E × Bool)) = 0 := rfl

theorem perceptronWeight_append_singleton (h : List (E × Bool)) (p : E × Bool) :
    perceptronWeight (h ++ [p]) = perceptronStep (perceptronWeight h) p := by
  simp [perceptronWeight, List.foldl_append]

/-- Telescope a potential along the prefixes of a labelled stream. -/
private theorem sum_prefix_differences {α : Type*} (S : List α) (f : List α → ℝ) :
    ∑ t : Fin S.length, (f (S.take t ++ [S[t]]) - f (S.take t)) = f S - f [] := by
  have step (t : Fin S.length) : S.take t ++ [S[t]] = S.take (t.val + 1) :=
    (List.take_succ_eq_append_getElem t.isLt).symm
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (S.take (i + 1)) - f (S.take i)),
    Finset.sum_range_sub (fun i => f (S.take i))]
  simp

/-- Over exactly the mistaken rounds, the signed margins sum to the gain in alignment
and the squared input norms pay for the increase in squared weight norm. -/
private theorem perceptron_update_sums (u : E) (h S : List (E × Bool)) :
    let I := Finset.univ.filter fun t : Fin S.length =>
      perceptron (h ++ S.take t) S[t].1 ≠ S[t].2
    (∑ t ∈ I, signedLabel S[t].2 * ⟪u, S[t].1⟫) =
      ⟪u, perceptronWeight (h ++ S)⟫ - ⟪u, perceptronWeight h⟫ ∧
    ‖perceptronWeight (h ++ S)‖ ^ 2 - ‖perceptronWeight h‖ ^ 2 ≤
      ∑ t ∈ I, ‖S[t].1‖ ^ 2 := by
  let w := fun l => perceptronWeight (h ++ l)
  have telescope (f : E → ℝ) :
      ∑ t : Fin S.length, (f (w (S.take t ++ [S[t]])) - f (w (S.take t))) =
        f (perceptronWeight (h ++ S)) - f (perceptronWeight h) := by
    simpa only [w, List.append_nil] using sum_prefix_differences S (fun l => f (w l))
  have step (t : Fin S.length) :
      w (S.take t ++ [S[t]]) = perceptronStep (w (S.take t)) S[t] := by
    simp only [w, ← List.append_assoc, perceptronWeight_append_singleton]
  dsimp only
  constructor
  · rw [← telescope (fun v => ⟪u, v⟫), Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [step]
    simp only [perceptronStep, perceptron, w]
    by_cases hc : decide (0 < ⟪perceptronWeight (h ++ S.take t), S[t].1⟫) = S[t].2
    · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, sub_self]
    · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, inner_add_right,
        real_inner_smul_right, add_sub_cancel_left]
  · rw [← telescope (fun v => ‖v‖ ^ 2), Finset.sum_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [step, perceptronStep]
    change _ ≤ if decide (0 < ⟪w (S.take t), S[t].1⟫) ≠ S[t].2 then _ else _
    split
    · simp only [sub_self]
      split <;> positivity
    · rename_i hc
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, signedLabel_sq, one_mul]
      have hcross : signedLabel S[t].2 * ⟪w (S.take t), S[t].1⟫ ≤ 0 := by
        cases hy : S[t].2 <;> rw [hy] at hc <;> simp only [decide_eq_false_iff_not,
          decide_eq_true_eq, not_not, signedLabel_false, signedLabel_true] at hc ⊢ <;> linarith
      linarith

/-- A data-dependent step toward the nonseparable perceptron bound
[MohriRostamizadehTalwalkar2018, §8.3, (8.24), p. 196]. For any comparator `u` and target
margin `γ`, charge the positive margin shortfall only on mistakes. The energy term uses the
actual squared norms on those rounds, so large correctly classified examples cost nothing.
For positive `γ`, dividing the shortfalls by `γ` gives the normalized hinge losses. -/
theorem mistakes_perceptron_mul_le_energy_add_deficit (u : E) (γ : ℝ) (S : List (E × Bool)) :
    let I := Finset.univ.filter fun t : Fin S.length => perceptron (S.take t) S[t].1 ≠ S[t].2
    mistakes perceptron S * γ ≤ ‖u‖ * Real.sqrt (∑ t ∈ I, ‖S[t].1‖ ^ 2) +
      ∑ t ∈ I, max 0 (γ - signedLabel S[t].2 * ⟪u, S[t].1⟫) := by
  obtain ⟨halign, hnorm⟩ := perceptron_update_sums u [] S
  simp only [List.nil_append, perceptronWeight_nil, inner_zero_right, norm_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero] at halign hnorm
  intro I
  have hgain : ⟪u, perceptronWeight S⟫ ≤ ‖u‖ * Real.sqrt (∑ t ∈ I, ‖S[t].1‖ ^ 2) :=
    (real_inner_le_norm u _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hnorm) (norm_nonneg u))
  refine le_trans ?_ (add_le_add_left hgain _)
  rw [mistakes_eq_card, ← nsmul_eq_mul, ← Finset.sum_const, ← halign, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => sub_le_iff_le_add'.mp (le_max_right _ _)

/-- The two invariants of the perceptron after the history `h`, over the rounds `S`: each mistake
increases `⟪u, w⟫` by at least `γ` and `‖w‖²` by at most `R²`. -/
theorem perceptron_invariant (u : E) {γ R : ℝ} (h S : List (E × Bool))
    (hmargin : ∀ p ∈ S, γ ≤ signedLabel p.2 * ⟪u, p.1⟫) (hR : ∀ p ∈ S, ‖p.1‖ ≤ R) :
    ⟪u, perceptronWeight h⟫ + mistakesFrom perceptron h S * γ ≤
        ⟪u, perceptronWeight (h ++ S)⟫ ∧
      ‖perceptronWeight (h ++ S)‖ ^ 2 ≤
        ‖perceptronWeight h‖ ^ 2 + mistakesFrom perceptron h S * R ^ 2 := by
  obtain ⟨halign, hnorm⟩ := perceptron_update_sums u h S
  rw [mistakesFrom_eq_card]
  constructor
  · rw [← le_sub_iff_add_le', ← halign, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t _ => hmargin _ (List.getElem_mem t.isLt)
  · rw [← sub_le_iff_le_add', ← nsmul_eq_mul, ← Finset.sum_const]
    exact hnorm.trans (Finset.sum_le_sum fun t _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hR _ (List.getElem_mem t.isLt)) 2)

/-- **Novikoff's perceptron convergence theorem** [Novikoff1962] [Block1962]
[ShalevShwartzBenDavid2014, §21.4]: if `u` separates the sequence `S` with margin `γ ≥ 0` and all
instances have norm at most `R`, then the perceptron makes `M` mistakes on `S` with
`M γ² ≤ R² ‖u‖²`. -/
theorem mistakes_perceptron_mul_sq_le (u : E) {γ R : ℝ} (hγ : 0 ≤ γ) (S : List (E × Bool))
    (hmargin : ∀ p ∈ S, γ ≤ signedLabel p.2 * ⟪u, p.1⟫) (hR : ∀ p ∈ S, ‖p.1‖ ≤ R) :
    mistakes perceptron S * γ ^ 2 ≤ R ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := perceptron_invariant u [] S hmargin hR
  simp only [List.nil_append, perceptronWeight_nil, inner_zero_right, zero_add,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 h2
  change (mistakes perceptron S : ℝ) * γ ≤ _ at h1
  change _ ≤ (mistakes perceptron S : ℝ) * R ^ 2 at h2
  set m : ℝ := (mistakes perceptron S : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hsq : (m * γ) ^ 2 ≤ ‖u‖ ^ 2 * ‖perceptronWeight S‖ ^ 2 :=
    mul_pow ‖u‖ _ 2 ▸ pow_le_pow_left₀ (mul_nonneg hm0 hγ)
      (h1.trans (real_inner_le_norm u _)) 2
  rcases hm0.lt_or_eq with hpos | hzero
  · refine le_of_mul_le_mul_left ?_ hpos
    rw [mul_pow] at hsq
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖u‖)]
  · rw [← hzero, zero_mul]
    positivity

/-- The perceptron bound for a separator of norm at most `1` and margin `γ > 0`: at most
`(R / γ)²` mistakes [ShalevShwartzBenDavid2014, §21.4]. -/
theorem mistakes_perceptron_le (u : E) (hu : ‖u‖ ≤ 1) {γ R : ℝ} (hγ : 0 < γ)
    (S : List (E × Bool)) (hmargin : ∀ p ∈ S, γ ≤ signedLabel p.2 * ⟪u, p.1⟫)
    (hR : ∀ p ∈ S, ‖p.1‖ ≤ R) :
    (mistakes perceptron S : ℝ) ≤ (R / γ) ^ 2 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [mistakes_perceptron_mul_sq_le u hγ.le S hmargin hR,
    pow_le_pow_left₀ (norm_nonneg u) hu 2, sq_nonneg R]

/-- A sequence separated by `u` with a positive margin is realizable by the halfspace
`x ↦ decide (0 < ⟪u, x⟫)`. -/
theorem realizable_of_margin (u : E) {γ : ℝ} (hγ : 0 < γ) (S : List (E × Bool))
    (hmargin : ∀ p ∈ S, γ ≤ signedLabel p.2 * ⟪u, p.1⟫) :
    Realizable {fun x => decide (0 < ⟪u, x⟫)} S := by
  refine realizable_iff.mpr ⟨_, rfl, fun ⟨x, y⟩ hp => ?_⟩
  have h := hmargin (x, y) hp
  cases y <;> simp only [signedLabel_false, signedLabel_true, neg_one_mul, one_mul,
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at h ⊢
  · linarith
  · linarith

end Cslib.MachineLearning.OnlineLearning.MistakeBound
