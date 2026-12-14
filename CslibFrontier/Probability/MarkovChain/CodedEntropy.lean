/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.PathLaw
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.SumRing

/-!
# Block entropies from a tracked description

The coding step of [OpenAI2026HamiltonianPermanent, proof of Lemma 7.2], in the form of a
general bound. Let a stationary Markov chain with kernel `K` and law `ρ` move on a finite set `V`.
A *tracker* follows the path with states in a finite set `Z`: it starts at `init (y 0)` and moves
by a deterministic update `z ↦ upd z (y k) (y (k + 1))`, and the label of each state of the path
is read off the tracker (`labZ`). Let `q` be a sub-probability kernel on `Z` that pays for every
step of the tracker: along every step of positive probability, `-log₂ q` is at most a step charge
`B u v` plus the decrease of a nonnegative potential `Φ`, which vanishes at the start. Then the
labels of the first `n + 1` states have entropy at most `log₂ |Z| + n 𝔼 B`
(`Cslib.Probability.MarkovChain.blockEntropy_le_of_tracker`).

The proof applies Gibbs' inequality to the law of the tracker sequence with weights
`|Z|⁻¹ ∏ₖ q(z_k, z_{k+1})`, whose sum is at most one. The potential telescopes along each path.
Stationarity makes the expected step charge the same at every step.

## Main results

* `Cslib.Probability.MarkovChain.blockEntropy_le_of_tracker`.
* `Cslib.Probability.PMF.conditionalEntropy_le_of_kraft` bounds the entropy of a single
  step by real-valued description lengths on its possible transitions.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
* [OpenAI2026HamiltonianPermanent], coding hypothesis of Lemma 7.3,
  `build/lamps.tex` lines 192–196. The single-step bound treats the case of a
  description of each transition given its starting state.
-/

public section

open Finset Real Cslib.Probability.PMF

namespace Cslib.Probability.PMF

/-- **Gibbs inequality with a sub-probability weighting**: if `q ≥ 0` has total at most one and is
positive on the support of `p`, then `H(p) ≤ ∑ p(a) (-log₂ q(a))`. -/
private theorem entropy_le_of_kraft {α : Type*} [Fintype α] (p : PMF α) (q : α → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a ≤ 1) (hsupp : ∀ a, p a ≠ 0 → 0 < q a) :
    entropy p ≤ ∑ a, (p a).toReal * -logb 2 (q a) := by
  rw [entropy_eq_sum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2, sum_mul]
  have hterm : ∀ a, Real.negMulLog (p a).toReal ≤
      (p a).toReal * -logb 2 (q a) * Real.log 2 + (q a - (p a).toReal) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa, hq0 a]
    have hp0 : 0 < (p a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top _ _)
    have hqa := hsupp a hpa
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqa hp0)
    rw [Real.log_div hqa.ne' hp0.ne'] at hlog
    rw [Real.negMulLog, Real.logb, div_eq_mul_inv]
    have h1 : (p a).toReal * (Real.log (q a) - Real.log (p a).toReal) ≤
        (p a).toReal * (q a / (p a).toReal - 1) := mul_le_mul_of_nonneg_left hlog hp0.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp0.ne', mul_one] at h1
    have h2 : (p a).toReal * -(Real.log (q a) * (Real.log 2)⁻¹) * Real.log 2 =
        -((p a).toReal * Real.log (q a)) := by field_simp
    rw [h2]
    linarith
  calc ∑ a, Real.negMulLog (p a).toReal
      ≤ ∑ a, ((p a).toReal * -logb 2 (q a) * Real.log 2 + (q a - (p a).toReal)) :=
        sum_le_sum fun a _ => hterm a
    _ = ∑ a, (p a).toReal * -logb 2 (q a) * Real.log 2 + (∑ a, q a - 1) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_toReal]
    _ ≤ ∑ a, (p a).toReal * -logb 2 (q a) * Real.log 2 := by linarith

open scoped Classical in
/-- A Kraft inequality for each observation bounds conditional entropy by expected length.
Only pairs in the support are charged. Real-valued lengths suffice. -/
theorem conditionalEntropy_le_of_kraft {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (len : α → β → ℝ)
    (h : ∀ x, ∑ y, (if p (x, y) = 0 then 0 else (2 : ℝ) ^ (-len x y)) ≤ 1) :
    conditionalEntropy p ≤ ∑ t, (p t).toReal * len t.1 t.2 := by
  classical
  rw [conditionalEntropy_eq_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : p.map Prod.fst x = 0
  · simp [← marginal_mul_conditionalSnd p x, hx]
  let q (y : β) := if p (x, y) = 0 then 0 else (2 : ℝ) ^ (-len x y)
  have hq (y : β) : 0 ≤ q y := by unfold q; split <;> positivity
  have hs (y) (hy : conditionalSnd p x y ≠ 0) : 0 < q y := by
    have hp : p (x, y) ≠ 0 := (marginal_mul_conditionalSnd p x y) ▸ mul_ne_zero hx hy
    simp only [q, hp, ↓reduceIte]
    positivity
  refine (mul_le_mul_of_nonneg_left (entropy_le_of_kraft _ q hq (h x) hs)
    ENNReal.toReal_nonneg).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  by_cases hy : p (x, y) = 0
  · simp [hy]
  simp [q, hy, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)]

end Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

variable {V : Type*} [Fintype V]

/-! ### Paths -/

omit [Fintype V] in
/-- The probability of a path extended by one step. -/
private theorem pathLaw_snoc (ρ : PMF V) (K : V → PMF V) (n : ℕ) (y : Fin (n + 1) → V)
    (v : V) :
    pathLaw ρ K (n + 1) (Fin.snoc y v : Fin (n + 2) → V) =
      pathLaw ρ K n y * K (y (Fin.last n)) v := by
  rw [pathLaw_succ]
  exact bind_map_apply_eq_of_unique _ rfl fun _ _ _ _ h => Fin.snoc_injective2 (α := fun _ => V) h

/-- **Step charges along a stationary path**: the mean of `∑ₖ f(y_k, y_{k+1})` over the first
`n` steps is `n` times the mean of `f` over one step. -/
private theorem sum_pathLaw_sum_step (ρ : PMF V) (K : V → PMF V) (hK : ρ.bind K = ρ) (f : V → V → ℝ)
    (n : ℕ) :
    ∑ y, (pathLaw ρ K n y).toReal * ∑ k : Fin n, f (y k.castSucc) (y k.succ) =
      n * ∑ u, (ρ u).toReal * ∑ v, (K u v).toReal * f u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, pathLaw_snoc, ENNReal.toReal_mul]
    have hsum (y : Fin (n + 1) → V) (v : V) :
        ∑ k : Fin (n + 1), f ((Fin.snoc y v : Fin (n + 2) → V) k.castSucc)
          ((Fin.snoc y v : Fin (n + 2) → V) k.succ) =
          ∑ k : Fin n, f (y k.castSucc) (y k.succ) + f (y (Fin.last n)) v := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ (i := k), Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    have hlast := sum_map_mul (pathLaw ρ K n) (fun y => y (Fin.last n))
      (fun u => ∑ v, (K u v).toReal * f u v)
    rw [pathLaw_map_last ρ K hK n] at hlast
    rw [Nat.cast_succ, add_mul, one_mul, ← ih, hlast]
    have h1 : ∑ y, (pathLaw ρ K n y).toReal * ∑ k : Fin n, f (y k.castSucc) (y k.succ) =
        ∑ y, (pathLaw ρ K n y).toReal * (∑ v, (K (y (Fin.last n)) v).toReal) *
          ∑ k : Fin n, f (y k.castSucc) (y k.succ) := by
      simp only [sum_toReal, mul_one]
    rw [h1]
    sum_ring [hsum]

omit [Fintype V] in
/-- Every step of a path of positive probability has positive probability. -/
private theorem kernel_ne_zero_of_pathLaw_ne_zero (ρ : PMF V) (K : V → PMF V) :
    ∀ (n : ℕ) (y : Fin (n + 1) → V), pathLaw ρ K n y ≠ 0 →
      ∀ k : Fin n, K (y k.castSucc) (y k.succ) ≠ 0 := by
  intro n
  induction n with
  | zero => intro y _ k; exact k.elim0
  | succ n ih =>
    intro y hy k
    obtain ⟨⟨v, y'⟩, rfl⟩ := (Fin.snocEquiv fun _ => V).surjective y
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk] at hy ⊢
    rw [pathLaw_snoc, mul_ne_zero_iff] at hy
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact ih y' hy.1 k
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hy.2

/-- **Products of a sub-probability kernel along sequences** sum to at most the number of
starting points. -/
private theorem sum_prod_kernel_le {Z : Type*} [Fintype Z] (q : Z → Z → ℝ)
    (hq0 : ∀ z z', 0 ≤ q z z') (hq1 : ∀ z, ∑ z', q z z' ≤ 1) (n : ℕ) :
    ∑ zs : Fin (n + 1) → Z, ∏ k : Fin n, q (zs k.castSucc) (zs k.succ) ≤ Fintype.card Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    have hprod (zs : Fin (n + 1) → Z) (z : Z) :
        ∏ k : Fin (n + 1), q ((Fin.snoc zs z : Fin (n + 2) → Z) k.castSucc)
          ((Fin.snoc zs z : Fin (n + 2) → Z) k.succ) =
          (∏ k : Fin n, q (zs k.castSucc) (zs k.succ)) * q (zs (Fin.last n)) z := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ (i := k), Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    simp only [hprod, ← Finset.mul_sum]
    calc ∑ zs : Fin (n + 1) → Z, (∏ k : Fin n, q (zs k.castSucc) (zs k.succ)) *
          ∑ z, q (zs (Fin.last n)) z
        ≤ ∑ zs : Fin (n + 1) → Z, (∏ k : Fin n, q (zs k.castSucc) (zs k.succ)) * 1 :=
          Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hq1 _)
            (Finset.prod_nonneg fun k _ => hq0 _ _)
      _ ≤ _ := by simpa using ih

omit [Fintype V] in
/-- **Every state of a path of positive probability has positive stationary probability.** -/
private theorem stationary_ne_zero_of_pathLaw_ne_zero (ρ : PMF V) (K : V → PMF V)
    (hK : ρ.bind K = ρ) {n : ℕ} {y : Fin (n + 1) → V} (hy : pathLaw ρ K n y ≠ 0)
    (i : Fin (n + 1)) : ρ (y i) ≠ 0 := by
  rw [← pathLaw_map_eval ρ K hK n i, PMF.map_apply]
  intro h
  apply hy
  exact (tsum_eq_zero_iff.1 h) y |>.symm ▸ (by simp)

/-! ### Trackers -/

variable {Z : Type*}

/-- **Block entropies from a tracker.** Along every step of positive probability the tracker
keeps an invariant, reads the label of the new state, and is paid for by `q` up to the step
charge `B` and the decrease of the potential `Φ ≥ 0`, which vanishes at the start. Then the
labels of the first `n + 1` states have entropy at most `log₂ |Z| + n 𝔼 B`. -/
theorem blockEntropy_le_of_tracker [Fintype Z] {Lab : Type*} [Finite Lab] (ρ : PMF V)
    (K : V → PMF V) (hK : ρ.bind K = ρ) (lab : V → Lab) (labZ : Z → Lab) (init : V → Z)
    (upd : Z → V → V → Z) (Inv : Z → V → Prop) (q : Z → Z → ℝ) (hq0 : ∀ z z', 0 ≤ q z z')
    (hq1 : ∀ z, ∑ z', q z z' ≤ 1) (B : V → V → ℝ) (Φ : Z → V → ℝ)
    (hinit : ∀ v, Inv (init v) v ∧ labZ (init v) = lab v ∧ Φ (init v) v = 0)
    (hΦ : ∀ z v, 0 ≤ Φ z v)
    (hstep : ∀ z u v, Inv z u → ρ u ≠ 0 → K u v ≠ 0 →
      Inv (upd z u v) v ∧ labZ (upd z u v) = lab v ∧ 0 < q z (upd z u v) ∧
        -logb 2 (q z (upd z u v)) ≤ B u v + Φ z u - Φ (upd z u v) v)
    (n : ℕ) :
    blockEntropy ρ K lab n ≤
      logb 2 (Fintype.card Z) + n * ∑ u, (ρ u).toReal * ∑ v, (K u v).toReal * B u v := by
  let μ := pathLaw ρ K n
  let tr (y : Fin (n + 1) → V) : Fin (n + 1) → Z :=
    Fin.induction (init (y 0)) fun k z => upd z (y k.castSucc) (y k.succ)
  let Q (zs : Fin (n + 1) → Z) : ℝ :=
    (Fintype.card Z : ℝ)⁻¹ * ∏ k : Fin n, q (zs k.castSucc) (zs k.succ)
  have hZ : (0 : ℝ) < Fintype.card Z := by
    have : Nonempty Z := ⟨init (ρ.support_nonempty.some)⟩
    exact_mod_cast Fintype.card_pos
  have hpath (y : Fin (n + 1) → V) (hy : μ y ≠ 0) :
      (∀ i, Inv (tr y i) (y i) ∧ labZ (tr y i) = lab (y i)) ∧
        ∀ k : Fin n, 0 < q (tr y k.castSucc) (tr y k.succ) ∧
          -logb 2 (q (tr y k.castSucc) (tr y k.succ)) ≤ B (y k.castSucc) (y k.succ) +
            Φ (tr y k.castSucc) (y k.castSucc) - Φ (tr y k.succ) (y k.succ) := by
    have hk := kernel_ne_zero_of_pathLaw_ne_zero ρ K n y hy
    have step (k : Fin n) (hinv : Inv (tr y k.castSucc) (y k.castSucc)) :=
      hstep _ _ _ hinv (stationary_ne_zero_of_pathLaw_ne_zero ρ K hK hy _) (hk k)
    have hinv (i : Fin (n + 1)) : Inv (tr y i) (y i) ∧ labZ (tr y i) = lab (y i) := by
      induction i using Fin.induction with
      | zero => exact ⟨(hinit _).1, (hinit _).2.1⟩
      | succ k ih => exact ⟨(step k ih.1).1, (step k ih.1).2.1⟩
    exact ⟨hinv, fun k => (step k (hinv k.castSucc).1).2.2⟩
  have hmap : blockEntropy ρ K lab n ≤ entropy (μ.map tr) := by
    change entropy (μ.map (fun y i => lab (y i))) ≤ entropy (μ.map tr)
    let decode (zs : Fin (n + 1) → Z) (i : Fin (n + 1)) := labZ (zs i)
    have h : μ.map (fun y i => lab (y i)) = (μ.map tr).map decode := by
      rw [PMF.map_comp]
      exact map_congr_on_support μ _ _ fun y hy => funext fun i => ((hpath y hy).1 i).2.symm
    exact (congrArg entropy h).le.trans (entropy_map_le _ _)
  have hQ (zs : Fin (n + 1) → Z) : 0 ≤ Q zs :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hq0 _ _)
  have hmass : ∑ zs, Q zs ≤ 1 := by
    dsimp only [Q]
    rw [← mul_sum, ← inv_mul_cancel₀ hZ.ne']
    exact mul_le_mul_of_nonneg_left (sum_prod_kernel_le q hq0 hq1 n) (by positivity)
  have hpos (zs : Fin (n + 1) → Z) (hz : (μ.map tr) zs ≠ 0) : 0 < Q zs := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact mul_pos (by positivity) (Finset.prod_pos fun k _ => ((hpath y hy).2 k).1)
  have hGibbs := entropy_le_of_kraft (μ.map tr) Q hQ hmass hpos
  rw [sum_map_mul μ tr (fun zs => -logb 2 (Q zs))] at hGibbs
  -- the description length of each path
  have hlen (y : Fin (n + 1) → V) : (μ y).toReal * -logb 2 (Q (tr y)) ≤
      (μ y).toReal * (logb 2 (Fintype.card Z) +
        ∑ k : Fin n, B (y k.castSucc) (y k.succ)) := by
    by_cases hy : μ y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hq := (hpath y hy).2
    dsimp only [Q]
    rw [Real.logb_mul (inv_ne_zero hZ.ne') (Finset.prod_ne_zero_iff.2 fun k _ => (hq k).1.ne'),
      Real.logb_inv, Real.logb_prod _ _ fun k _ => (hq k).1.ne', neg_add, neg_neg,
      ← Finset.sum_neg_distrib]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hq k).2
    let pot (i : Fin (n + 1)) := Φ (tr y i) (y i)
    have htel : ∑ k : Fin n, (pot k.castSucc - pot k.succ) = pot 0 - pot (Fin.last n) := by
      rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    dsimp only [pot] at htel
    simp only [add_sub_assoc, Finset.sum_add_distrib] at hsum
    have hΦ0 : Φ (tr y 0) (y 0) = 0 := (hinit (y 0)).2.2
    have hΦn := hΦ (tr y (Fin.last n)) (y (Fin.last n))
    rw [htel, hΦ0] at hsum
    linarith
  calc blockEntropy ρ K lab n ≤ _ := hmap
    _ ≤ _ := hGibbs
    _ ≤ ∑ y, (μ y).toReal * (logb 2 (Fintype.card Z) +
          ∑ k : Fin n, B (y k.castSucc) (y k.succ)) := Finset.sum_le_sum fun y _ => hlen y
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      rw [sum_pathLaw_sum_step ρ K hK B n]

end Cslib.Probability.MarkovChain
