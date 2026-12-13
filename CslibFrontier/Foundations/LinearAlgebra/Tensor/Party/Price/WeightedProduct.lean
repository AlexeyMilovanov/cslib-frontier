/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Weighted

/-!
# Monotonicity and additivity of the weighted price

**[OpenAI2026HamiltonianPermanent, Lemma 11.1, monotonicity].** If `s` is a restriction of
`t` by legwise maps that send each letter to a combination of letters of the same weight, each
sector of a power of `s` is a restriction of the corresponding sector of `t`
(`Cslib.PartyTensor.sector_le_sector`), so the weighted price of `s` is at most that of `t`
(`Cslib.PartyTensor.PricedSpace.weightedPrice_mono`).

**[OpenAI2026HamiltonianPermanent, Lemma 11.1, additivity].** On the product `A B` of two
tensors with letter weights, give the pair of letters `(u, v)` the weight `wt_A(u) + wt_B(v)`
(`Cslib.PartyTensor.mulWt`). The sum of the two weighted prices is a lower bound for
the product price. Conversely, any two real upper bounds on the factors give a real upper
bound on the product by addition. In particular, the product price is the sum when both
factor prices are finite.

* The product of two sectors of the `ℓ`-th powers is a restriction of the sector of the
  `ℓ`-th power of `A B` with the summed weights (`Cslib.PartyTensor.sector_mul_le`); sectors of
  different powers are first brought to a common power by
  `Cslib.PartyTensor.PricedSpace.sector_value_le`
  (`Cslib.PartyTensor.PricedSpace.add_le_weightedPrice_mul`).
* A sector of the `ℓ`-th power of `A B` is covered by the products of a sector of `A` and a
  sector of `B`, one for each weight vector of the `A`-letters
  (`Cslib.PartyTensor.sector_mul_coveredBy`). The weights of words of length `ℓ` over an alphabet
  of size `m` take at most `(ℓ + 1)^m` values (`Cslib.PartyTensor.card_image_wordWeight_le`), so
  the sum rule costs `O(log (ℓ + 1))`, which vanishes per copy
  (`Cslib.PartyTensor.PricedSpace.weightedPrice_mul_le`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 11.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor

variable {K : Type*} {I : Type}

/-- Letter weights on a product: the weights of the two letters add. -/
@[expose] def mulWt [CommSemiring K] (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) : ∀ p, (A * B).Index p → ℝ :=
  fun p (u : A.Index p × B.Index p) => wtA p u.fst + wtB p u.snd

open scoped Classical in
/-- A finite superset of word weights for words of length at most `ℓ`. -/
noncomputable def wordWeights {α : Type*} [Fintype α] (f : α → ℝ) (ℓ : ℕ) :
    Finset ℝ :=
  univ.image fun c : α → Fin (ℓ + 1) => ∑ v, ((c v : ℕ) : ℝ) * f v

theorem card_wordWeights_le {α : Type*} [Fintype α] (f : α → ℝ) (ℓ : ℕ) :
    (wordWeights f ℓ).card ≤ (ℓ + 1) ^ Fintype.card α := by
  classical
  exact card_image_le.trans (by simp)

/-- The weight of a word of length at most `ℓ` is one of the `wordWeights`. -/
theorem sum_mem_wordWeights {α : Type*} [Fintype α] (f : α → ℝ) {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ ℓ) (x : ι → α) : ∑ e, f (x e) ∈ wordWeights f ℓ := by
  classical
  simp only [wordWeights]
  refine mem_image.2 ⟨fun v => ⟨(univ.filter fun e => x e = v).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simpa using hι))⟩, mem_univ _, ?_⟩
  rw [← Finset.sum_fiberwise' univ x f]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_const, nsmul_eq_mul]

/-- **The weights of words take polynomially many values:** at most `(ℓ + 1)^m` over an alphabet
of size `m`. -/
theorem card_image_wordWeight_le {α : Type*} [Fintype α] (f : α → ℝ) (ℓ : ℕ) :
    ((univ : Finset (Fin ℓ → α)).image fun u => ∑ e, f (u e)).card ≤ (ℓ + 1) ^ Fintype.card α := by
  classical
  refine (card_le_card ?_).trans (card_wordWeights_le f ℓ)
  intro r hr
  obtain ⟨x, -, rfl⟩ := mem_image.mp hr
  exact sum_mem_wordWeights f (by simp) x

section Semiring

variable [CommSemiring K] [Fintype I] [DecidableEq I]

/-- **Products of sectors** are restrictions of the sector of the product with the summed
weights. -/
theorem sector_mul_le (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) (ℓ : ℕ) (a b : I → ℝ) :
    A.sector wtA ℓ a * B.sector wtB ℓ b ≤ (A * B).sector (mulWt A B wtA wtB) ℓ (a + b) := by
  classical
  refine le_of_map (fun p (u : (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p)) =>
      if ∑ e, wtA p (u.fst e) = a p ∧ ∑ e, wtB p (u.snd e) = b p then 1 else 0)
    (fun p (u : (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p)) =>
      (fun e => (u.fst e, u.snd e) : Fin ℓ → A.Index p × B.Index p)) fun x => ?_
  change (A.sector wtA ℓ a).entry (fun p => (x p).fst) * (B.sector wtB ℓ b).entry
    (fun p => (x p).snd) = _ * ((A * B).sector (mulWt A B wtA wtB) ℓ (a + b)).entry _
  simp only [sector, withEntry_entry]
  by_cases hx : ∀ p, ∑ e, wtA p ((x p).fst e) = a p ∧ ∑ e, wtB p ((x p).snd e) = b p
  · rw [prod_eq_one fun p _ => ite_eq_left (hx p), one_mul,
      ite_eq_left fun p => (hx p).1, ite_eq_left fun p => (hx p).2,
      ite_eq_left fun p => by simp [mulWt, sum_add_distrib, (hx p).1, (hx p).2]]
    change (∏ e, A.entry fun p => (x p).fst e) * (∏ e, B.entry fun p => (x p).snd e) =
      ∏ e, (A.entry fun p => (x p).fst e) * (B.entry fun p => (x p).snd e)
    rw [prod_mul_distrib]
  · push Not at hx
    obtain ⟨p, hp⟩ := hx
    rw [prod_eq_zero (mem_univ p) (ite_eq_right fun h => hp h.1 h.2), zero_mul]
    by_cases hA : ∑ e, wtA p ((x p).fst e) = a p
    · rw [ite_eq_right (show ¬ ∀ p, ∑ e, wtB p ((x p).snd e) = b p from fun h => hp hA (h p)),
        mul_zero]
    · rw [ite_eq_right (show ¬ ∀ p, ∑ e, wtA p ((x p).fst e) = a p from fun h => hA (h p)),
        zero_mul]

/-- **Covering a sector of the product.** A sector of the `ℓ`-th power of `A B` is covered by the
products of the sectors of weight `k` of `A` and `c - k` of `B`, over the weight vectors `k` of
the words of `A`. -/
theorem sector_mul_coveredBy (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) (ℓ : ℕ) (c : I → ℝ) :
    ((A * B).sector (mulWt A B wtA wtB) ℓ c).CoveredBy
      fun k : Fintype.piFinset (fun p => (univ : Finset (Fin ℓ → A.Index p)).image
        fun u => ∑ e, wtA p (u e)) =>
        A.sector wtA ℓ k.val * B.sector wtB ℓ (c - k.val) := by
  classical
  set R := Fintype.piFinset fun p => (univ : Finset (Fin ℓ → A.Index p)).image
    fun u => ∑ e, wtA p (u e)
  set S := (A * B).sector (mulWt A B wtA wtB) ℓ c
  -- the weight vector of the `A`-letters
  let ax : (∀ p, S.Index p) → I → ℝ := fun x p =>
    ∑ e, wtA p ((x p : Fin ℓ → A.Index p × B.Index p) e).fst
  have hax (x : ∀ p, S.Index p) : ax x ∈ R :=
    Fintype.mem_piFinset.2 fun p => mem_image.2 ⟨_, mem_univ _, rfl⟩
  refine coveredBy_iff.2 ⟨fun k x => if ax x = k.val then S.entry x else 0, fun x => ?_,
    fun k => le_of_entry_eq (fun p (x : Fin ℓ → A.Index p × B.Index p) =>
      ((fun e => (x e).fst, fun e => (x e).snd) :
        (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p))) fun x => ?_⟩
  · rw [Finset.sum_coe_sort R (fun k => if ax x = k then S.entry x else 0), sum_ite_eq,
      ite_eq_left (hax x)]
  · change (if ax x = k.val then S.entry x else 0) =
      (A.sector wtA ℓ k.val).entry (fun p e => ((x p : Fin ℓ → A.Index p × B.Index p) e).fst) *
        (B.sector wtB ℓ (c - k.val)).entry
          (fun p e => ((x p : Fin ℓ → A.Index p × B.Index p) e).snd)
    simp only [S, sector, withEntry_entry]
    by_cases hk : ax x = k.val
    · rw [ite_eq_left hk, ite_eq_left fun p => congrFun hk p]
      by_cases hc : ∀ p, ∑ e, mulWt A B wtA wtB p
          ((x p : Fin ℓ → A.Index p × B.Index p) e) = c p
      · rw [ite_eq_left hc, ite_eq_left fun p => ?_]
        · change (∏ e, (A.entry fun p => ((x p : Fin ℓ → A.Index p × B.Index p) e).fst) *
              (B.entry fun p => ((x p : Fin ℓ → A.Index p × B.Index p) e).snd)) =
            (∏ e, A.entry fun p => ((x p : Fin ℓ → A.Index p × B.Index p) e).fst) *
              ∏ e, B.entry fun p => ((x p : Fin ℓ → A.Index p × B.Index p) e).snd
          rw [prod_mul_distrib]
        · have := hc p
          simp only [mulWt, sum_add_distrib] at this
          rw [Pi.sub_apply, ← congrFun hk p, ← this]
          simp [ax]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc fun p => ?_, mul_zero]
        have := h p
        simp only [mulWt, sum_add_distrib]
        rw [this, Pi.sub_apply, ← congrFun hk p]
        simp [ax]
    · rw [ite_eq_right hk, ite_eq_right fun h => hk (funext h), zero_mul]

omit [DecidableEq I] in
/-- If a product of local maps on words is nonzero, the maps preserve the weights of the words. -/
private theorem sum_wt_eq_of_prod_ne_zero {s t : PartyTensor K I} (wtS : ∀ p, s.Index p → ℝ)
    (wtT : ∀ p, t.Index p → ℝ) (L : ∀ p, s.Index p → t.Index p → K)
    (hw : ∀ p u v, L p u v ≠ 0 → wtS p u = wtT p v) {ℓ : ℕ} (x : ∀ p, Fin ℓ → s.Index p)
    (y : ∀ p, Fin ℓ → t.Index p) (h : ∏ p, ∏ e, L p (x p e) (y p e) ≠ 0) (p : I) :
    ∑ e, wtS p (x p e) = ∑ e, wtT p (y p e) :=
  sum_congr rfl fun e _ => hw p _ _ fun hz =>
    h (prod_eq_zero (mem_univ p) (prod_eq_zero (mem_univ e) hz))

/-- **Weight-preserving restrictions of sectors.** If `s` is a restriction of `t` by local maps
sending letters of each weight to combinations of letters of the same weight, each sector of a
power of `s` is a restriction of the sector of the same weight of `t`. -/
theorem sector_le_sector {s t : PartyTensor K I} (wtS : ∀ p, s.Index p → ℝ)
    (wtT : ∀ p, t.Index p → ℝ) (L : ∀ p, s.Index p → t.Index p → K)
    (hL : ∀ x, s.entry x = localApply L t.entry x)
    (hw : ∀ p u v, L p u v ≠ 0 → wtS p u = wtT p v) (ℓ : ℕ) (a : I → ℝ) :
    s.sector wtS ℓ a ≤ t.sector wtT ℓ a := by
  classical
  refine ⟨fun p (x : Fin ℓ → s.Index p) (y : Fin ℓ → t.Index p) => ∏ e, L p (x e) (y e),
    fun x => ?_⟩
  have hpow : (s ^ ℓ).entry x =
      localApply (β := fun p => Fin ℓ → t.Index p)
        (fun p (x : Fin ℓ → s.Index p) (y : Fin ℓ → t.Index p) => ∏ e, L p (x e) (y e))
        (t ^ ℓ).entry x := by
    change ∏ e, s.entry (fun p => x p e) = _
    exact (prod_congr rfl fun e _ => hL _).trans
      (localApply_prod (α := fun _ p => s.Index p) (β := fun _ p => t.Index p) (fun _ => L)
        (fun _ => t.entry) x).symm
  simp only [sector, withEntry_entry]
  simp only [localApply] at hpow ⊢
  by_cases hx : ∀ p, ∑ e, wtS p (x p e) = a p
  · rw [ite_eq_left hx, hpow]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : ∀ p, ∑ e, wtT p (y p e) = a p
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, mul_zero]
      by_contra h0
      exact hy fun p => (sum_wt_eq_of_prod_ne_zero wtS wtT L hw x y (left_ne_zero_of_mul h0) p
        ).symm.trans (hx p)
  · rw [ite_eq_right hx]
    refine (sum_eq_zero fun y _ => ?_).symm
    by_cases hy : ∀ p, ∑ e, wtT p (y p e) = a p
    · by_contra h0
      exact hx fun p => (sum_wt_eq_of_prod_ne_zero wtS wtT L hw x y (left_ne_zero_of_mul h0) p
        ).trans (hy p)
    · rw [ite_eq_right hy, mul_zero]

end Semiring

namespace PricedSpace

variable [Field K] [Fintype I] [DecidableEq I] {X : Type*} [PseudoMetricSpace X]
  (P : PricedSpace K X)

/-- A nonzero sector bounds the price by the weighted price. -/
theorem price_sector_le (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {β : ℝ}
    (hβ : P.weightedPrice z t wt ≤ β) {ℓ : ℕ} (a : I → ℝ)
    {x : ∀ p, (t.sector wt ℓ a).Index p} (hx : (t.sector wt ℓ a).entry x ≠ 0) :
    P.price z (t.sector wt ℓ a) ≤ ℓ * β - ∑ p, a p := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have ha : ∀ p, a p = 0 := by
      by_contra h
      push Not at h
      obtain ⟨p, hp⟩ := h
      refine hx ?_
      simp only [sector, withEntry_entry]
      exact ite_eq_right fun h' => hp (by simpa using (h' p).symm)
    have hle : t.sector wt 0 a ≤ t ^ (0 : ℕ) :=
      le_of_entry_eq (fun _ y => y) (fun y => by simp [sector, ha])
    simpa [ha, P.price_pow] using P.price_le_of_le z hle hx
  · have h := EReal.coe_le_coe_iff.1 ((P.le_weightedPrice z t wt hℓ a hx).trans hβ)
    rw [div_le_iff₀ (by exact_mod_cast hℓ : (0 : ℝ) < ℓ)] at h
    linarith

/-- **Additivity of the weighted price, lower bound** [OpenAI2026HamiltonianPermanent,
Lemma 11.1]. -/
theorem add_le_weightedPrice_mul (z : I → X) (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) :
    P.weightedPrice z A wtA + P.weightedPrice z B wtB ≤
      P.weightedPrice z (A * B) (mulWt A B wtA wtB) := by
  refine EReal.add_le_of_forall_lt fun α hα β hβ => ?_
  rw [lt_iff_not_ge, P.weightedPrice_le_iff] at hα hβ
  push Not at hα hβ
  obtain ⟨ℓ₁, hℓ₁, a, ⟨x, hx⟩, hα⟩ := hα
  obtain ⟨ℓ₂, hℓ₂, b, ⟨y, hy⟩, hβ⟩ := hβ
  set ℓ := ℓ₂ * ℓ₁
  have hℓ : 1 ≤ ℓ := one_le_mul hℓ₂ hℓ₁
  set a' : I → ℝ := fun p => ℓ₂ * a p
  set b' : I → ℝ := fun p => ℓ₁ * b p
  obtain ⟨⟨x', hx'⟩, hvA⟩ := P.sector_value_le z A wtA hℓ₁ a hx hℓ₂ rfl
  obtain ⟨⟨y', hy'⟩, hvB⟩ := P.sector_value_le z B wtB hℓ₂ b hy hℓ₁ (mul_comm ℓ₁ ℓ₂)
  have hle := sector_mul_le A B wtA wtB ℓ a' b'
  have hprod : (A.sector wtA ℓ a' * B.sector wtB ℓ b').entry (fun p => (x' p, y' p)) ≠ 0 :=
    mul_ne_zero hx' hy'
  obtain ⟨_, w, hw⟩ := (CoveredBy.single hle).exists_entry_ne_zero hprod
  have hp : P.price z (A.sector wtA ℓ a') + P.price z (B.sector wtB ℓ b') ≤
      P.price z ((A * B).sector (mulWt A B wtA wtB) ℓ (a' + b')) := by
    rw [← P.price_mul z hx' hy']
    exact P.price_le_of_le z hle hprod
  refine le_trans ?_ (P.le_weightedPrice z (A * B) _ hℓ (a' + b') hw)
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsum : ((P.price z (A.sector wtA ℓ a') + ∑ p, a' p) / ℓ) +
      ((P.price z (B.sector wtB ℓ b') + ∑ p, b' p) / ℓ) ≤
      (P.price z ((A * B).sector (mulWt A B wtA wtB) ℓ (a' + b')) + ∑ p, (a' + b') p) / ℓ := by
    rw [← add_div, div_le_div_iff_of_pos_right hℓ']
    simp only [Pi.add_apply, sum_add_distrib]
    linarith
  calc α + β ≤ (((P.price z (A.sector wtA ℓ a') + ∑ p, a' p) / ℓ : ℝ) : EReal) +
        (((P.price z (B.sector wtB ℓ b') + ∑ p, b' p) / ℓ : ℝ) : EReal) := by
        refine add_le_add (hα.le.trans (EReal.coe_le_coe_iff.2 ?_))
          (hβ.le.trans (EReal.coe_le_coe_iff.2 ?_))
        · simpa [a', ℓ] using hvA
        · simpa [b', ℓ] using hvB
    _ ≤ _ := by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 hsum

/-- **Additivity of the weighted price, upper bound** [OpenAI2026HamiltonianPermanent,
Lemma 11.1]. -/
theorem weightedPrice_mul_le (z : I → X) (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) {βA βB : ℝ} (hA : P.weightedPrice z A wtA ≤ βA)
    (hB : P.weightedPrice z B wtB ≤ βB) :
    P.weightedPrice z (A * B) (mulWt A B wtA wtB) ≤ ((βA + βB : ℝ) : EReal) := by
  classical
  refine P.weightedPrice_le_of_forall z _ _ (C := P.scale z * ∑ p, Fintype.card (A.Index p))
    fun ℓ hℓ c hc => ?_
  obtain ⟨w, hw⟩ := hc
  set R := Fintype.piFinset fun p => (univ : Finset (Fin ℓ → A.Index p)).image
    fun u => ∑ e, wtA p (u e)
  have hcov := (sector_mul_coveredBy A B wtA wtB ℓ c).reindex (Fintype.equivFin R).symm
  have hb (k : Fin (Fintype.card R)) :
      (∀ x, (A.sector wtA ℓ ((Fintype.equivFin R).symm k).val *
        B.sector wtB ℓ (c - ((Fintype.equivFin R).symm k).val)).entry x = 0) ∨
      P.price z (A.sector wtA ℓ ((Fintype.equivFin R).symm k).val *
        B.sector wtB ℓ (c - ((Fintype.equivFin R).symm k).val)) ≤
        ℓ * (βA + βB) - ∑ p, c p := by
    set κ := ((Fintype.equivFin R).symm k).val
    by_cases hA0 : ∃ x, (A.sector wtA ℓ κ).entry x ≠ 0
    · by_cases hB0 : ∃ y, (B.sector wtB ℓ (c - κ)).entry y ≠ 0
      · obtain ⟨x, hx⟩ := hA0
        obtain ⟨y, hy⟩ := hB0
        right
        rw [P.price_mul z hx hy]
        have h1 := P.price_sector_le z A wtA hA κ hx
        have h2 := P.price_sector_le z B wtB hB (c - κ) hy
        simp only [Pi.sub_apply, sum_sub_distrib] at h2
        linarith
      · left
        push Not at hB0
        intro x
        change _ * _ = 0
        rw [hB0, mul_zero]
    · left
      push Not at hA0
      intro x
      change _ * _ = 0
      rw [hA0, zero_mul]
  have hprice := P.price_le_of_coveredBy z hcov hw hb
  have hR : (Fintype.card R : ℝ) ≤ ((ℓ : ℝ) + 1) ^ ∑ p, Fintype.card (A.Index p) := by
    rw [Fintype.card_coe, Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    push_cast
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
      exact_mod_cast card_image_wordWeight_le (wtA p) ℓ
  have hlog : Real.log (Fintype.card R) ≤
      (∑ p, Fintype.card (A.Index p) : ℕ) * Real.log ((ℓ : ℝ) + 1) := by
    obtain ⟨k, -, -⟩ := hcov.exists_entry_ne_zero hw
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast k.pos) hR
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hD := mul_le_mul_of_nonneg_left hlog (P.scale_nonneg z)
  rw [div_le_iff₀ hℓ', add_mul, div_mul_cancel₀ _ hℓ'.ne']
  push_cast at hD ⊢
  nlinarith

/-- **Monotonicity of the weighted price** [OpenAI2026HamiltonianPermanent, Lemma 11.1]: under
legwise maps preserving the weights of letters. -/
theorem weightedPrice_mono (z : I → X) {s t : PartyTensor K I} (wtS : ∀ p, s.Index p → ℝ)
    (wtT : ∀ p, t.Index p → ℝ) (L : ∀ p, s.Index p → t.Index p → K)
    (hL : ∀ x, s.entry x = localApply L t.entry x)
    (hw : ∀ p u v, L p u v ≠ 0 → wtS p u = wtT p v) :
    P.weightedPrice z s wtS ≤ P.weightedPrice z t wtT := by
  refine (P.weightedPrice_le_iff ..).mpr fun ℓ hℓ a ha => ?_
  obtain ⟨x, hx⟩ := ha
  have hle := sector_le_sector wtS wtT L hL hw ℓ a
  obtain ⟨_, y, hy⟩ := (CoveredBy.single hle).exists_entry_ne_zero hx
  refine le_trans ?_ (P.le_weightedPrice z t wtT hℓ a hy)
  refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith [P.price_le_of_le z hle hx]

end PricedSpace

end Cslib.PartyTensor
