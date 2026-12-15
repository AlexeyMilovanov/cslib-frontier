/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring

/-!
# Transport of the weighted price

This intermediate step for #8623 establishes the transport estimate (11.3) toward
[OpenAI2026HamiltonianPermanent, Lemma 11.1]. Let a tensor `t` with
real weights `wt` on the letters of its legs have price at most `Q` with its legs at `y`, and let
`V p` be a nonempty alphabet supporting `t` on the leg `p`. With the legs at `x`
and `r_p = d(x_p, y_p)`,
the weighted price is at most `Q + ∑_p r_p log ∑_{v ∈ V_p} e^{wt_p(v) / r_p}`, where the summand
is `max_{v ∈ V_p} wt_p(v)` if `r_p = 0` (`Cslib.PartyTensor.PricedSpace.weightedPrice_le`).

A nonzero sector of the `h`-th power is a restriction of the power, so its price
at `y` is at most `h Q`. It is equivalent to its restriction to the words of the prescribed weights
over the alphabets, and for `r_p > 0` there are at most
`e^{-w_p / r_p} (∑_{v ∈ V_p} e^{wt_p(v) / r_p})^h` such words on the leg `p`
by a finite product expansion. Transport moves the legs from `y` to `x`.

The weighted price is a supremum over powers.
The `k`-th power of a sector of the `ℓ`-th power is a restriction of a sector of the
`kℓ`-th power (`Cslib.PartyTensor.sector_pow_le`), so normalized sector values increase along
multiples (`Cslib.PartyTensor.PricedSpace.sector_value_le`). Hence an upper bound
`β + C log (ℓ + 1) / ℓ` for every power `ℓ ≥ 1` bounds the weighted price by
`β` (`Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_forall`), the form in which the additivity
and the sum rule of [OpenAI2026HamiltonianPermanent, Lemma 11.1] are proved there.

## Main definitions

* `Cslib.PartyTensor.PricedSpace.legBound`: the bound of one leg in the transport rule.

## Main results

* `Cslib.PartyTensor.PricedSpace.weightedPrice_le` bounds the weighted price after transport.
* `Cslib.PartyTensor.sector_pow_le` compares a power of a sector with the larger sector.
* `Cslib.PartyTensor.PricedSpace.sector_value_le` compares normalized prices along multiples.
* `Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_forall` removes logarithmic errors.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 11.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology

namespace Cslib.PartyTensor

variable {K : Type*} {I : Type}

/-- The restriction of each leg `p` to the letters in `S p`. -/
@[expose] def restrictIndex (t : PartyTensor K I)
    (S : ∀ p, Finset (t.Index p)) :
    PartyTensor K I where
  Index p := S p
  entry x := t.entry fun p => (x p).val

section restrict

variable [CommSemiring K] [Fintype I] [DecidableEq I] (t : PartyTensor K I)
    (S : ∀ p, Finset (t.Index p))

private theorem restrictIndex_le : t.restrictIndex S ≤ t :=
  le_of_entry_eq (fun _ a => a.val) fun _ => rfl

/-- A tensor supported on the letters `S p` is a restriction of its restriction to them. -/
private theorem le_restrictIndex
    (h : ∀ x, t.entry x ≠ 0 → ∀ p, x p ∈ S p) : t ≤ t.restrictIndex S := by
  classical
  by_cases hS : ∀ p, (S p).Nonempty
  swap
  · obtain ⟨p, hp⟩ := not_forall.mp hS
    have : Nonempty I := ⟨p⟩
    exact le_of_entry_eq_zero (fun x => by
      by_contra hx
      exact hp ⟨x p, h x hx p⟩) _
  refine le_of_map (fun p a => if a ∈ S p then 1 else 0)
    (fun p a => if ha : a ∈ S p then ⟨a, ha⟩ else ⟨(hS p).choose, (hS p).choose_spec⟩) fun x => ?_
  by_cases hx : ∀ p, x p ∈ S p
  · simp only [hx, ite_true, prod_const_one, one_mul]
    simp [restrictIndex, hx]
  · push Not at hx
    obtain ⟨p, hp⟩ := hx
    have h0 : t.entry x = 0 := by
      by_contra h0
      exact hp (h x h0 p)
    rw [h0, prod_eq_zero (mem_univ p) (by simp [hp]), zero_mul]

end restrict

open scoped Classical in
/-- The words of length `h` over the alphabet `V` with weight `a`. -/
private noncomputable def words {α : Type} (V : Finset α) (wt : α → ℝ) (h : ℕ)
    (a : ℝ) : Finset (Fin h → α) :=
  (Fintype.piFinset fun _ => V).filter fun x => ∑ e, wt (x e) = a

private theorem mem_words {α : Type} {V : Finset α} {wt : α → ℝ} {h : ℕ} {a : ℝ}
    {x : Fin h → α} : x ∈ words V wt h a ↔ (∀ e, x e ∈ V) ∧ ∑ e, wt (x e) = a := by
  classical
  simp [words, Fintype.mem_piFinset]

/-- **Counting words of a given weight:** `|W| e^{a / r} ≤ (∑_{v ∈ V} e^{wt(v) / r})^h`. -/
private theorem card_words_mul_exp_le {α : Type} (V : Finset α) (wt : α → ℝ) (h : ℕ)
    (a : ℝ) (r : ℝ) :
    (words V wt h a).card * Real.exp (a / r) ≤ (∑ v ∈ V, Real.exp (wt v / r)) ^ h := by
  classical
  calc ((words V wt h a).card : ℝ) * Real.exp (a / r)
      = ∑ x ∈ words V wt h a, ∏ e, Real.exp (wt (x e) / r) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx => ?_
        rw [← Real.exp_sum, ← (mem_words.1 hx).2]
        simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ x ∈ Fintype.piFinset fun _ : Fin h => V, ∏ e, Real.exp (wt (x e) / r) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          prod_nonneg fun _ _ => (Real.exp_pos _).le
    _ = (∑ v ∈ V, Real.exp (wt v / r)) ^ h := by
        rw [← prod_univ_sum (fun _ : Fin h => V) (fun _ v => Real.exp (wt v / r)), prod_const,
          card_univ, Fintype.card_fin]

/-- The concatenation of `k` words of length `ℓ`. -/
private def flatten {α : Type} {k ℓ : ℕ} (x : Fin k → Fin ℓ → α) : Fin (k * ℓ) → α :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

private theorem flatten_finProdFinEquiv {α : Type} {k ℓ : ℕ} (x : Fin k → Fin ℓ → α)
    (q : Fin k × Fin ℓ) : flatten x (finProdFinEquiv q) = x q.1 q.2 := by
  simp [flatten]

private theorem sum_flatten {α : Type} {k ℓ : ℕ} (f : α → ℝ) (x : Fin k → Fin ℓ → α) :
    ∑ j, f (flatten x j) = ∑ i, ∑ e, f (x i e) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [flatten]

/-- **Sectors of powers:** the `k`-th power of the sector of weight `a` of the `ℓ`-th power is a
restriction of the sector of weight `k a` of the `kℓ`-th power. -/
theorem sector_pow_le [CommSemiring K] [Fintype I] [DecidableEq I] (t : PartyTensor K I)
    (wt : ∀ p, t.Index p → ℝ)
    (ℓ k : ℕ) (a : I → ℝ) :
    t.sector wt ℓ a ^ k ≤ t.sector wt (k * ℓ) fun p => k * a p := by
  classical
  refine le_of_map (fun p x => if ∀ i, ∑ e, wt p (x i e) = a p then 1 else 0)
    (fun _ x => flatten x) fun x => ?_
  by_cases hx : ∀ p i, ∑ e, wt p (x p i e) = a p
  · rw [prod_eq_one fun p _ => ite_eq_left (hx p), one_mul]
    change ∏ i, (t.sector wt ℓ a).entry (fun p => x p i) =
      (t.sector wt (k * ℓ) fun p => k * a p).entry fun p => flatten (x p)
    simp only [sector, withEntry_entry]
    rw [ite_eq_left (fun p => (sum_flatten (wt p) (x p)).trans (by simp [hx p])),
      prod_congr rfl fun i _ =>
        ite_eq_left fun p => hx p i]
    change ∏ i, ∏ e, t.entry (fun p => x p i e) = ∏ j, t.entry fun p => flatten (x p) j
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv finProdFinEquiv _ _ fun q =>
      congrArg t.entry (funext fun p => (flatten_finProdFinEquiv (x p) q).symm)
  · push Not at hx
    obtain ⟨p, i, hpi⟩ := hx
    rw [prod_eq_zero (mem_univ p) (ite_eq_right (by push Not; exact ⟨i, hpi⟩)), zero_mul]
    change ∏ i, (t.sector wt ℓ a).entry (fun p => x p i) = 0
    refine prod_eq_zero (mem_univ i) ?_
    simp only [sector, withEntry_entry]
    rw [ite_eq_right (by push Not; exact ⟨p, hpi⟩)]

namespace PricedSpace

variable [Field K] [Fintype I] [DecidableEq I] {X : Type*} [PseudoMetricSpace X]
  (P : PricedSpace K X)

/-- The bound of one leg in the transport of the weighted price: `r log ∑_{v ∈ V} e^{wt(v) / r}`,
or `max_{v ∈ V} wt(v)` if `r = 0`. -/
@[expose] noncomputable def legBound {α : Type} (r : ℝ) (V : Finset α) (hV : V.Nonempty)
    (wt : α → ℝ) : ℝ :=
  if 0 < r then r * Real.log (∑ v ∈ V, Real.exp (wt v / r)) else V.sup' hV wt

/-- One leg: the transport cost of the words of weight `a`, plus `a`, is at most `h` times the
bound of the leg. -/
private theorem mul_log_card_words_add_le {α : Type} {r : ℝ} (hr : 0 ≤ r)
    (V : Finset α) (hV : V.Nonempty) (wt : α → ℝ) (h : ℕ) {a : ℝ}
    (hW : (words V wt h a).Nonempty) :
    r * Real.log (words V wt h a).card + a ≤ h * legBound r V hV wt := by
  rcases hr.lt_or_eq with hr | rfl
  · rw [legBound, ite_eq_left hr]
    have hcard : (0 : ℝ) < (words V wt h a).card := by exact_mod_cast hW.card_pos
    have hle := Real.log_le_log (by positivity) (card_words_mul_exp_le V wt h a r)
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hle
    have := mul_le_mul_of_nonneg_left hle hr.le
    rw [mul_add, mul_div_cancel₀ _ hr.ne'] at this
    linarith
  · rw [legBound, ite_eq_right (lt_irrefl 0), zero_mul, zero_add]
    obtain ⟨x, hx⟩ := hW
    obtain ⟨hxV, rfl⟩ := mem_words.1 hx
    calc ∑ e, wt (x e) ≤ ∑ _e : Fin h, V.sup' hV wt := sum_le_sum fun e _ => le_sup' wt (hxV e)
      _ = h * V.sup' hV wt := by simp

/-- Transport step for #8623 toward [OpenAI2026HamiltonianPermanent, Lemma 11.1,
Equation (11.3)]. If `t` has price at most `Q` with its legs at `y` and the alphabets `V p` support
it, then with the legs at `x` its weighted price is at most `Q + ∑_p legBound (d(x_p, y_p)) (V p)`.
-/
theorem weightedPrice_le (x y : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    (V : ∀ p, Finset (t.Index p)) (hV : ∀ p, (V p).Nonempty)
    (hsupp : ∀ z, t.entry z ≠ 0 → ∀ p, z p ∈ V p) {Q : ℝ} (hQ : P.price y t ≤ Q) :
    P.weightedPrice x t wt ≤
      ((Q + ∑ p, legBound (dist (x p) (y p)) (V p) (hV p) (wt p) : ℝ) : EReal) := by
  classical
  refine (P.weightedPrice_le_iff _ _ _).mpr fun h hh w hw => ?_
  refine EReal.coe_le_coe_iff.2 ?_
  set s := t.sector wt h w
  obtain ⟨z, hz⟩ := hw
  -- the support of the sector: words over the alphabets of the prescribed weights
  have hsec (z' : ∀ p, s.Index p) (hz' : s.entry z' ≠ 0) :
      ∀ p, z' p ∈ words (V p) (wt p) h (w p) := by
    have hw : ∀ p, ∑ e : Fin h, wt p (z' p e) = w p := by
      by_contra hc
      exact hz' (by simp only [s, sector, withEntry_entry, ite_eq_right hc])
    have hpow : (t ^ h).entry z' ≠ 0 := by
      intro h0
      exact hz' (by simp only [s, sector, withEntry_entry, h0, ite_self])
    have hlet (e : Fin h) : t.entry (fun p => z' p e) ≠ 0 := fun h0 => hpow (by
      change ∏ e : Fin h, t.entry (fun p => z' p e) = 0
      exact prod_eq_zero (mem_univ e) h0)
    exact fun p => mem_words.2 ⟨fun e => hsupp _ (hlet e) p, hw p⟩
  have hne (p : I) : (words (V p) (wt p) h (w p)).Nonempty := ⟨z p, hsec z hz p⟩
  set c := s.restrictIndex fun p => words (V p) (wt p) h (w p)
  have hequiv : AntisymmRel (· ≤ ·) s c :=
    ⟨le_restrictIndex s _ hsec, restrictIndex_le s _⟩
  have hc : c.entry (fun p => ⟨z p, hsec z hz p⟩) ≠ 0 := hz
  -- price at `y`
  have hsle : s ≤ t ^ h := by
    refine le_of_map (fun p a => if ∑ e : Fin h, wt p (a e) = w p then 1 else 0)
      (fun _ a => a) fun z' => ?_
    rw [Fintype.prod_boole]
    simp only [s, sector, withEntry_entry, ite_mul, one_mul, zero_mul]
    split_ifs <;> rfl
  have hy : P.price y s ≤ h * Q :=
    calc P.price y s ≤ P.price y (t ^ h) := P.price_le_of_le y hsle hz
      _ = h * P.price y t := P.price_pow y t h
      _ ≤ h * Q := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg h)
  have htr := P.transport x y c hc
  have h1 : P.price x c ≤ P.price y c +
      ∑ p, dist (x p) (y p) * Real.log (words (V p) (wt p) h (w p)).card := by
    have := (le_abs_self _).trans htr
    have hcard (p : I) : Fintype.card (c.Index p) = (words (V p) (wt p) h (w p)).card :=
      Fintype.card_coe _
    simp only [hcard] at this
    linarith
  have h2 := sum_le_sum fun p (_ : p ∈ univ) =>
    mul_log_card_words_add_le (dist_nonneg (x := x p) (y := y p)) (V p) (hV p) (wt p) h (hne p)
  rw [sum_add_distrib, ← mul_sum] at h2
  rw [P.price_congr x hequiv, div_le_iff₀ (by exact_mod_cast hh : (0 : ℝ) < h)]
  rw [P.price_congr y hequiv] at hy
  linarith

/-- **Normalized sector values increase along multiples.** The sector of weight `k a` of the
`kℓ`-th power is nonzero if the sector of weight `a` of the `ℓ`-th power is, and its normalized
value is at least as large. -/
theorem sector_value_le (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (a : I → ℝ) {x : ∀ p, (t.sector wt ℓ a).Index p}
    (hx : (t.sector wt ℓ a).entry x ≠ 0) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : k * ℓ = m) :
    (∃ x', (t.sector wt m fun p => k * a p).entry x' ≠ 0) ∧
      (P.price z (t.sector wt ℓ a) + ∑ p, a p) / ℓ ≤
        (P.price z (t.sector wt m fun p => k * a p) + ∑ p, k * a p) / m := by
  subst hm
  have hpk : (t.sector wt ℓ a ^ k).entry (fun p _ => x p) ≠ 0 := by
    change ∏ _i : Fin k, (t.sector wt ℓ a).entry (fun p => x p) ≠ 0
    rw [prod_const]
    exact pow_ne_zero _ hx
  have hle := sector_pow_le t wt ℓ k a
  obtain ⟨_, hne⟩ := (CoveredBy.single hle).exists_entry_ne_zero hpk
  refine ⟨hne, ?_⟩
  have hp : k * P.price z (t.sector wt ℓ a) ≤
      P.price z (t.sector wt (k * ℓ) fun p => k * a p) := by
    have := P.price_le_of_le z hle hpk
    rwa [P.price_pow] at this
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul, ← mul_sum, div_le_div_iff₀ hℓ' (mul_pos hk' hℓ')]
  nlinarith [mul_le_mul_of_nonneg_left hp hℓ'.le]

/-- **Removing a logarithmic error term.** If the normalized value of every nonzero sector
of the `ℓ`-th power is at most `β + C log (ℓ + 1) / ℓ` for each `ℓ ≥ 1`, the weighted price
is at most `β`. -/
theorem weightedPrice_le_of_forall (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    {β C : ℝ} (h : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ a : I → ℝ, (∃ x, (t.sector wt ℓ a).entry x ≠ 0) →
      (P.price z (t.sector wt ℓ a) + ∑ p, a p) / ℓ ≤ β + C * Real.log (ℓ + 1) / ℓ) :
    P.weightedPrice z t wt ≤ β := by
  refine (P.weightedPrice_le_iff _ _ _).mpr fun ℓ hℓ a ha => ?_
  obtain ⟨x, hx⟩ := ha
  refine EReal.coe_le_coe_iff.2 ?_
  have hmul : Tendsto (fun k : ℕ => k * ℓ) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => hk.trans (Nat.le_mul_of_pos_right k hℓ)⟩
  have hx1 : Tendsto (fun k : ℕ => ((k * ℓ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hmul)
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hx1
  have hlim : Tendsto (fun k : ℕ => β + C * Real.log (((k * ℓ : ℕ) : ℝ) + 1) / (k * ℓ : ℕ))
      atTop (𝓝 (β + C * 0)) := by
    refine tendsto_const_nhds.add ?_
    refine (hlog.const_mul C).congr fun k => ?_
    simp only [Function.comp_apply, pow_one, one_mul]
    ring
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
  obtain ⟨hne, hle⟩ := P.sector_value_le z t wt hℓ a hx hk rfl
  exact hle.trans (h _ (one_le_mul hk hℓ) _ hne)

end PricedSpace

end Cslib.PartyTensor
