/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.Data.List.UnaryCode
import CslibFrontier.Foundations.Data.BitString.List.PrefixConcat
public import CslibFrontier.Probability.MarkovChain.LampCode
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.Entropy.Pi

/-!
# The entropy of the translation of the lamps

The coding bound in the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1]. When the hash
reads only labels `L` of the reservoir cells, the translation `Z` of the lamps after `t` steps of
the lazy physical walk is determined by the schedule code
(`Cslib.Probability.MarkovChain.Lamp.schedCode`), the move counts of the cells, and the labels of
their histories. Given the counts, the label histories are independent label blocks of the
chain started from the given law. Thus `H(Z)` is at most the expected code length,
plus the expected unary length of the counts and the expected entropies of the label blocks
(`Cslib.Probability.MarkovChain.Lamp.entropy_zLaw_le`).

## Main results

* `Cslib.Probability.MarkovChain.Lamp.entropy_zLaw_le`.
* `Cslib.Probability.MarkovChain.Lamp.expect_nLamps`: the expected number of lamp additions
  in `t` steps is `t / (2r)`.

* `Cslib.Probability.MarkovChain.Lamp.entropy_zLaw_le_of_rate` applies a label rate bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset InformationTheory Cslib.BitString Cslib.Probability.PMF Cslib.Probability.Coding
open scoped BigOperators

namespace Cslib.Probability.MarkovChain.Lamp

variable {V A Lab : Type} [AddCommGroup A] {r m : ℕ}

/-- The move counts of a schedule, as elements of `Fin (t + 1)`. -/
private def counts {t : ℕ} (ω : Fin t → Option (Move r m)) : Fin r → Fin (t + 1) :=
  fun c => ⟨nMoves ω c, Nat.lt_succ_of_le (nMoves_le ω c)⟩

/-- The unary code of a tuple of counts. -/
private def countsCode {t : ℕ} (n : Fin r → Fin (t + 1)) : List Bool :=
  (List.ofFn fun c => List.unaryCode (n c).val).flatten

private theorem length_countsCode {t : ℕ} (n : Fin r → Fin (t + 1)) :
    ((countsCode n).length : ℝ) = ∑ c, ((n c : ℕ) + 1 : ℝ) := by
  simp only [countsCode, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_unaryCode, List.sum_ofFn]
  push_cast
  rfl

private theorem countsCode_injective {t : ℕ} : Function.Injective (countsCode (r := r) (t :=
    t)) := by
  intro n n' h
  have := flatten_ofFn_injective List.isPrefixFree_range_unaryCode
    (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) h
  funext c
  exact Fin.ext (List.unaryCode_injective (congrFun this c))

private theorem isPrefixFree_range_countsCode {t : ℕ} :
    IsPrefixFree (Set.range (countsCode (r := r) (t := t))) :=
  (isPrefixFree_flatten_ofFn List.isPrefixFree_range_unaryCode r).anti fun _ ⟨n, hn⟩ =>
    ⟨fun c => List.unaryCode (n c).val, fun _ => ⟨_, rfl⟩, hn.symm⟩

/-- The labels of the cell histories, given the move counts. -/
private noncomputable def labelLaw [Finite Lab] (π : PMF V) (P : V → PMF V)
    (L : V → Lab) (T : ℕ) (n : Fin r → ℕ) : PMF (Fin r → Fin (T + 1) → Lab) :=
  PMF.pi fun c => (cellLaw T π P (n c)).map fun h k => L (h k)

private theorem zOf_comp_labels (T : ℕ) (L : V → Lab) (b : (Fin r → Lab) → A) {t : ℕ}
    (ω : Fin t → Option (Move r m)) (H : Fin r → Fin (T + 1) → V) :
    zOf T (fun u => b fun c => L (u c)) ω H = zOf T b ω fun c k => L (H c k) := by
  refine sum_congr rfl fun τ _ => ?_
  cases ω τ <;> rfl

/-- **The translation of the lamps by a hash of the labels** is read from the schedule and the
label histories. -/
private theorem zLaw_lazy_pow_labels [Finite V] [Finite Lab] [NeZero r] [NeZero m] (π : PMF V)
    (P : V → PMF V) (L : V → Lab) (b : (Fin r → Lab) → A) (t : ℕ) :
    zLaw (PMF.pi fun _ : Fin r => π) ((physWalk P fun u => b fun c => L (u c)).lazy ^ t) =
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω =>
        (labelLaw π P L t (nMoves ω)).map fun G => zOf t b ω G := by
  rw [zLaw_lazy_pow t π P _ le_rfl]
  congr 1
  funext ω
  rw [labelLaw, pi_map, PMF.map_comp]
  congr 1
  funext H
  exact zOf_comp_labels t L b ω H

private theorem embedPath_injective {T n : ℕ} (hn : n ≤ T) :
    Function.Injective (embedPath (V := V) T (n := n)) := by
  intro y y' h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [embedPath, Nat.le_of_lt_succ i.isLt] using this

/-- **The labels of a cell history are a label block** of the chain started from the given law. -/
private theorem entropy_cellLaw_labels [Finite Lab] (π : PMF V) (P : V → PMF V)
    (L : V → Lab) {T n : ℕ} (hn : n ≤ T) :
    entropy ((cellLaw T π P n).map fun h k => L (h k)) = blockEntropy π P L n := by
  have hcomm : (fun h k => L (h k)) ∘ embedPath (V := V) T (n := n) =
      embedPath T ∘ fun y i => L (y i) := by
    funext y k
    simp only [Function.comp_apply, embedPath]
    split_ifs <;> rfl
  rw [cellLaw, PMF.map_comp, hcomm, ← PMF.map_comp, entropy_map_of_injective _
    (embedPath_injective hn), blockEntropy]

/-- **The entropy of the translation of the lamps**: at most the expected length of the schedule
code, plus the expected unary length of the move counts, plus the expected entropies of the label
histories. -/
theorem entropy_zLaw_le [Finite V] [Finite Lab] [Finite A] [NeZero r] [NeZero m] (π : PMF V)
    (P : V → PMF V) (L : V → Lab) (b : (Fin r → Lab) → A) (t : ℕ) :
    entropy (zLaw (PMF.pi fun _ : Fin r => π)
      ((physWalk (m := m) P fun u => b fun c => L (u c)).lazy ^ t))
      ≤ ∑ ω, ((PMF.pi fun _ : Fin t => moveLaw r m) ω).toReal *
        ((schedCode ω).length + ∑ c, ((nMoves ω c : ℝ) + 1) +
          ∑ c, blockEntropy π P L (nMoves ω c)) := by
  classical
  let := Fintype.ofFinite Lab
  set μ := PMF.pi fun _ : Fin t => moveLaw r m
  set K : (Fin r → Fin (t + 1)) → PMF (Fin r → Fin (t + 1) → Lab) :=
    fun n => labelLaw π P L t fun c => n c
  set p : PMF ((Fin t → Option (Move r m)) × (Fin r → Fin (t + 1) → Lab)) :=
    μ.bind fun ω => (K (counts ω)).map (ω, ·)
  set obs := fun x : (Fin t → Option (Move r m)) × (Fin r → Fin (t + 1) → Lab) =>
    (counts x.1, x.2)
  set Z := fun x : (Fin t → Option (Move r m)) × (Fin r → Fin (t + 1) → Lab) =>
    zOf t b x.1 x.2
  have hZ : zLaw (PMF.pi fun _ : Fin r => π) ((physWalk P fun u => b fun c => L (u c)).lazy ^ t)
      = p.map Z := by
    rw [zLaw_lazy_pow_labels, PMF.map_bind]
    congr 1
    funext ω
    rw [PMF.map_comp]
    rfl
  -- `H(Z) ≤ H(obs) + H(Z | obs)`.
  have hsplit : entropy (p.map Z) ≤ entropy (p.map obs) +
      conditionalEntropy (p.map fun x => (obs x, Z x)) := by
    have hle := entropy_map_le (p.map fun x => (obs x, Z x)) Prod.snd
    rw [PMF.map_comp] at hle
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at hle ⊢
    linarith
  -- The schedule code decodes `Z` given the observation.
  have hcode : conditionalEntropy (p.map fun x => (obs x, Z x)) ≤
      ∑ ω, (μ ω).toReal * ((schedCode ω).length : ℝ) := by
    refine (conditionalEntropy_map_le_expected_length_of_isPrefixFree p obs Z
      (fun x => schedCode x.1)
      (fun o => (isPrefixFree_schedCode (r := r) (m := m) t).anti ?_)
      ?_).trans_eq ?_
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x.1, rfl⟩
    · intro x₁ _ x₂ _ hobs hmsg
      have h2 : x₁.2 = x₂.2 := by simpa [obs] using congrArg Prod.snd hobs
      have hm : schedCode x₁.1 = schedCode x₂.1 := hmsg
      simp only [Z]
      rw [zOf_eq_of_schedCode_eq x₁.1 t b hm, h2]
    · rw [← sum_map_mul p Prod.fst (fun ω => ((schedCode ω).length : ℝ)), map_fst_bind_pair]
  -- The observation: counts, then independent label histories.
  have hobs : p.map obs = (μ.map counts).bind fun n => (K n).map (n, ·) := by
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext ω
    rw [PMF.map_comp]
    rfl
  have hcounts : entropy (μ.map counts) ≤ ∑ ω, (μ ω).toReal * ∑ c, ((nMoves ω c : ℝ) + 1) := by
    refine (entropy_le_expected_length_of_isPrefixFree (μ.map counts) countsCode
      countsCode_injective.injOn
      ((isPrefixFree_range_countsCode (r := r) (t := t)).anti ?_)).trans_eq ?_
    · exact Set.image_subset_range _ _
    · rw [sum_map_mul μ counts fun n => ((countsCode n).length : ℝ)]
      refine sum_congr rfl fun ω _ => ?_
      rw [length_countsCode]
      rfl
  have hlabels : ∑ n, ((μ.map counts) n).toReal * entropy (K n) =
      ∑ ω, (μ ω).toReal * ∑ c, blockEntropy π P L (nMoves ω c) := by
    rw [sum_map_mul μ counts fun n => entropy (K n)]
    refine sum_congr rfl fun ω _ => ?_
    simp only [K, labelLaw, entropy_pi]
    congr 1
    exact sum_congr rfl fun c _ => entropy_cellLaw_labels π P L (nMoves_le ω c)
  rw [hZ]
  refine hsplit.trans ?_
  rw [hobs, entropy_bind_pair, hlabels]
  simp only [mul_add, sum_add_distrib] at hcounts ⊢
  linarith

/-! ### Expected number of lamp additions -/

private theorem sum_isLamp_some [NeZero r] : ∑ y : Move r m,
    (if (isLamp (some y)).isSome then (1 : ℝ) else 0) = r * m := by
  have h1 : ∀ y : Move r m,
      (if (isLamp (some y)).isSome then (1 : ℝ) else 0) = if y.kind = 0 then 1 else 0 := by
    intro y
    by_cases hy : y.kind = 0
    · simp [isLamp, hy]
    · have hv : y.kind.val ≠ 0 := fun h => hy (Fin.ext (by simpa using h))
      simp [isLamp, hy, hv]
  have h2 : ∑ k : Fin r, ∑ _j : Fin m, (if k = 0 then (1 : ℝ) else 0) = m := by
    rw [sum_eq_single (0 : Fin r) (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ _) h)]
    simp
  simp only [h1]
  rw [Move.sum_eq]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **A step is a lamp addition with probability `1 / (2r)`.** -/
private theorem sum_moveLaw_isLamp [NeZero r] [NeZero m] :
    ∑ x, (moveLaw r m x).toReal * (if (isLamp x).isSome then (1 : ℝ) else 0) = 1 / (2 * r) := by
  rw [moveLaw, sum_bind_mul, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [sum_map_mul, sum_pure_toReal_mul (mem_univ _)]
  have hnone : isLamp (none : Option (Move r m)) = none := rfl
  simp only [hnone, Option.isSome_none, Bool.false_eq_true, ite_false, mul_zero, add_zero,
    PMF.uniformOfFintype_apply, Fintype.card_bool, Move.card,
    ← mul_sum, sum_isLamp_some, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  push_cast
  field_simp

/-- **The expected number of lamp additions** in `t` steps is `t / (2r)`. -/
theorem expect_nLamps [NeZero r] [NeZero m] (t : ℕ) :
    ∑ ω, ((PMF.pi fun _ : Fin t => moveLaw r m) ω).toReal * (nLamps ω : ℝ) = t / (2 * r) := by
  classical
  simp only [nLamps, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_pi_mul_sum (fun _ : Fin t => moveLaw r m)
    (fun _ x => if (isLamp x).isSome then (1 : ℝ) else 0)]
  simp only [sum_moveLaw_isLamp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The entropy of the translation of the lamps, from an entropy rate**: if label blocks of
`n` steps have entropy at most `a n + M₀`, the translation after `t` steps has entropy at most
`3t + t (⌈log₂ m⌉ + r) / (2r) + r + a t + r M₀`. -/
theorem entropy_zLaw_le_of_rate [Finite V] [Finite Lab] [Finite A] [NeZero r] [NeZero m]
    (π : PMF V) (P : V → PMF V) (L : V → Lab) (b : (Fin r → Lab) → A) {a M₀ : ℝ}
    (hrate : ∀ n, blockEntropy π P L n ≤ a * n + M₀) (t : ℕ) :
    entropy (zLaw (PMF.pi fun _ : Fin r => π)
      ((physWalk (m := m) P fun u => b fun c => L (u c)).lazy ^ t)) ≤
      3 * t + t * (Nat.clog 2 m + r) / (2 * r) + r + a * t + r * M₀ := by
  classical
  set μ := PMF.pi fun _ : Fin t => moveLaw r m
  have ha : 0 ≤ a := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (M₀ / -a)
    have h₀ : 0 ≤ blockEntropy π P L n := entropy_nonneg _
    linarith [(div_lt_iff₀ (neg_pos.mpr h)).mp hn, hrate n]
  have hμ : ∑ ω, (μ ω).toReal = 1 := sum_toReal μ
  have hpoint : ∀ ω : Fin t → Option (Move r m),
      ((schedCode ω).length : ℝ) + ∑ c, ((nMoves ω c : ℝ) + 1) +
        ∑ c, blockEntropy π P L (nMoves ω c) ≤
      (3 * t + r + a * t + r * M₀) + (Nat.clog 2 m + r) * nLamps ω := by
    intro ω
    have h1 : ((schedCode ω).length : ℝ) ≤ 2 * t + nLamps ω * (Nat.clog 2 m + r) := by
      exact_mod_cast length_schedCode_le ω
    have hsum : (∑ c, (nMoves ω c : ℝ)) ≤ t := by exact_mod_cast sum_nMoves_le ω
    have h2 : ∑ c, ((nMoves ω c : ℝ) + 1) ≤ t + r := by
      rw [sum_add_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      linarith
    have h3 : ∑ c, blockEntropy π P L (nMoves ω c) ≤
        a * t + r * M₀ := by
      calc ∑ c, blockEntropy π P L (nMoves ω c)
          ≤ ∑ c, (a * nMoves ω c + M₀) := sum_le_sum fun c _ => hrate _
        _ ≤ a * t + r * M₀ := by
            rw [sum_add_distrib, ← mul_sum]
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            nlinarith
    nlinarith
  refine (entropy_zLaw_le π P L b t).trans ?_
  calc ∑ ω, (μ ω).toReal * (((schedCode ω).length : ℝ) + ∑ c, ((nMoves ω c : ℝ) + 1) +
        ∑ c, blockEntropy π P L (nMoves ω c))
      ≤ ∑ ω, (μ ω).toReal * ((3 * t + r + a * t + r * M₀) + (Nat.clog 2 m + r) * nLamps ω) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) ENNReal.toReal_nonneg
    _ = (3 * t + r + a * t + r * M₀) + (Nat.clog 2 m + r) * (t / (2 * r)) := by
        rw [← expect_nLamps (r := r) (m := m) t]
        simp only [mul_add, sum_add_distrib, ← sum_mul, hμ, one_mul, mul_sum]
        congr 1
        exact sum_congr rfl fun ω _ => by ring
    _ = 3 * t + t * (Nat.clog 2 m + r) / (2 * r) + r + a * t + r * M₀ := by ring

end Cslib.Probability.MarkovChain.Lamp
