/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedProduct

/-!
# The sum rule for the weighted price

**[OpenAI2026HamiltonianPermanent, Lemma 11.1, Equation (11.2)].** Let `A_1, …, A_L` be tensors
in one weighted format (the arrays `v j` on the legs of `t`, with the letter weights `wt`), each
of weighted price at most `β`. Then their sum has weighted price at most `β + r(x) log L`
(`Cslib.PartyTensor.PricedSpace.weightedPrice_sum_le`), where `r(x)` is the rate of the placement
of a price system; in a spectral space it is the diagonal rate `D_x = δ({x_1, …, x_d})` of the
sites, as in the paper.

The proof is the paper's. Expand the `ℓ`-th power of the sum into the `L^ℓ` products
`∏_e A_{J(e)}`, and refine a sector of each by prescribing the weight `C_j` of the copies `e` with
`J(e) = j`. The refined term is a restriction of the product over `j` of the sectors of weight
`C_j` of the powers `A_j^{ℓ_j}`, `ℓ_j = #{e : J(e) = j}`; its price is at most
`∑_j (ℓ_j β - ∑ C_j) = ℓ β - ∑ c`. The weights of the groups take at most `(ℓ + 1)^m` values on
each leg (`Cslib.PartyTensor.sum_mem_wordWeights`), so there are at most
`L^ℓ (ℓ + 1)^{L m}` terms, and the sum rule for prices
(`Cslib.PartyTensor.PricedSpace.price_le_of_coveredBy`) costs `r(x) (ℓ log L + O(log (ℓ + 1)))`.

## Main results

* `Cslib.PartyTensor.PricedSpace.weightedPrice_sum_le` gives the sum bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 11.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor

variable {K : Type*} {I : Type}

open scoped Classical in
/-- Candidate group weights for expanding a sector of an L-term sum. Each leg weight
comes from at most ℓ letters, and the group totals must recover the target weights. -/
private noncomputable def sumSectorWeights [Fintype I] [DecidableEq I]
    (L : ℕ) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) (ℓ : ℕ) (c : I → ℝ) :
    Finset (Fin L → I → ℝ) :=
  (Fintype.piFinset fun _ : Fin L => Fintype.piFinset fun p => wordWeights (wt p) ℓ).filter
    fun C => ∑ j, C j = c

/-- A sector of a sum is covered by products of sectors of the individual summands.
An assignment chooses a summand for every position in the power. -/
private theorem sector_sum_coveredBy [CommSemiring K] [Fintype I] [DecidableEq I]
    {L : ℕ} (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    (v : Fin L → (∀ p, t.Index p) → K) (ℓ : ℕ) (c : I → ℝ) :
    ((t.withEntry fun x => ∑ j, v j x).sector wt ℓ c).CoveredBy
      (fun k : (Fin ℓ → Fin L) × ↥(sumSectorWeights L t wt ℓ c) =>
        prod fun j => (t.withEntry (v j)).sector wt
          (Fintype.card {e // k.1 e = j}) (k.2.val j)) := by
  classical
  let R := sumSectorWeights L t wt ℓ c
  -- the weight of the group `j` of copies of a word
  let G : (Fin ℓ → Fin L) → (∀ p, Fin ℓ → t.Index p) → Fin L → I → ℝ :=
    fun J x j p => ∑ e : {e // J e = j}, wt p (x p e)
  have hGsum (J : Fin ℓ → Fin L) (x : ∀ p, Fin ℓ → t.Index p) :
      ∑ j, G J x j = fun p => ∑ e, wt p (x p e) := by
    funext p
    rw [Finset.sum_apply]
    exact Fintype.sum_fiberwise J fun e => wt p (x p e)
  have hGmem (J : Fin ℓ → Fin L) (x : ∀ p, Fin ℓ → t.Index p) :
      G J x ∈ Fintype.piFinset fun _ : Fin L => Fintype.piFinset fun p => wordWeights (wt p) ℓ :=
    Fintype.mem_piFinset.2 fun j => Fintype.mem_piFinset.2 fun p =>
      sum_mem_wordWeights (wt p) (by simpa using Fintype.card_subtype_le fun e : Fin ℓ => J e = j) _
  let n : (Fin ℓ → Fin L) → Fin L → ℕ := fun J j => Fintype.card {e // J e = j}
  let T := t.withEntry fun x => ∑ j, v j x
  let b : (Fin ℓ → Fin L) × R → PartyTensor K I := fun k =>
    prod fun j => (t.withEntry (v j)).sector wt (n k.1 j) (k.2.val j)
  change (T.sector wt ℓ c).CoveredBy b
  refine coveredBy_iff.2 ⟨fun k x => if G k.1 x = k.2.val then
    ∏ e, v (k.1 e) (fun p => x p e) else 0, fun x => ?_, fun k => ?_⟩
  · have hinner (J : Fin ℓ → Fin L) : (∑ C : R, if G J x = C.val then
        ∏ e, v (J e) (fun p => x p e) else 0) =
        if G J x ∈ R then ∏ e, v (J e) (fun p => x p e) else 0 := by
      rw [Finset.sum_coe_sort R fun C => if G J x = C then ∏ e, v (J e) (fun p => x p e) else 0,
        sum_ite_eq]
    have hR (J : Fin ℓ → Fin L) : G J x ∈ R ↔ ∀ p, ∑ e, wt p (x p e) = c p := by
      constructor
      · intro h
        have h2 := (mem_filter.1 h).2
        exact fun p => (congrFun (hGsum J x) p).symm.trans (congrFun h2 p)
      · intro h
        exact mem_filter.2 ⟨hGmem J x, (hGsum J x).trans (funext h)⟩
    simp only [Fintype.sum_prod_type, hinner]
    simp only [sector, withEntry_entry]
    by_cases hc : ∀ p, ∑ e, wt p (x p e) = c p
    · rw [ite_eq_left hc, sum_congr rfl fun J _ => ite_eq_left ((hR J).2 hc)]
      exact Fintype.prod_sum fun e j => v j (fun p => x p e)
    · rw [ite_eq_right hc, sum_congr rfl fun J _ => ite_eq_right (mt (hR J).1 hc),
        sum_const_zero]
  · refine le_of_entry_eq (fun p (x : Fin ℓ → t.Index p) j (i : Fin (n k.1 j)) =>
      x ((Fintype.equivFin {e // k.1 e = j}).symm i).val) fun x => ?_
    change (if G k.1 x = k.2.val then ∏ e, v (k.1 e) (fun p => x p e) else 0) =
      ∏ j, ((t.withEntry (v j)).sector wt (n k.1 j) (k.2.val j)).entry
        (fun p i => x p ((Fintype.equivFin {e // k.1 e = j}).symm i).val)
    simp only [sector, withEntry_entry]
    have hsumG (j : Fin L) (p : I) : ∑ i : Fin (n k.1 j),
        wt p (x p ((Fintype.equivFin {e // k.1 e = j}).symm i).val) = G k.1 x j p :=
      Fintype.sum_equiv (Fintype.equivFin {e // k.1 e = j}).symm _ _ fun _ => rfl
    simp only [hsumG]
    by_cases hk : G k.1 x = k.2.val
    · rw [ite_eq_left hk]
      rw [prod_congr rfl fun j _ => ite_eq_left fun p => congrFun (congrFun hk j) p]
      rw [← Fintype.prod_fiberwise k.1 fun e => v (k.1 e) (fun p => x p e)]
      refine prod_congr rfl fun j _ => ?_
      change ∏ e : {e // k.1 e = j}, v (k.1 e.val) (fun p => x p e.val) =
        ∏ i : Fin (n k.1 j), v j (fun p => x p ((Fintype.equivFin {e // k.1 e = j}).symm i).val)
      refine (Fintype.prod_equiv (Fintype.equivFin {e // k.1 e = j}) _ _ fun e => ?_)
      rw [Equiv.symm_apply_apply, e.property]
    · rw [ite_eq_right hk]
      have : ∃ j p, G k.1 x j p ≠ k.2.val j p := by
        by_contra h
        push Not at h
        exact hk (funext fun j => funext fun p => h j p)
      obtain ⟨j, p, hjp⟩ := this
      exact (prod_eq_zero (mem_univ j) (ite_eq_right fun h => hjp (h p))).symm

namespace PricedSpace

variable [Field K] [Fintype I] [DecidableEq I] {X : Type*} [PseudoMetricSpace X]
  (P : PricedSpace K X)

/-- **The sum rule for the weighted price** [OpenAI2026HamiltonianPermanent, Lemma 11.1,
Equation (11.2)], with the rate of the placement (the diagonal rate `D_x` in a spectral
space). -/
theorem weightedPrice_sum_le (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {L : ℕ}
    (hL : 1 ≤ L) (v : Fin L → (∀ p, t.Index p) → K) {β : ℝ}
    (hβ : ∀ j, P.weightedPrice z (t.withEntry (v j)) wt ≤ β) :
    P.weightedPrice z (t.withEntry fun x => ∑ j, v j x) wt ≤
      ((β + P.scale z * Real.log L : ℝ) : EReal) := by
  classical
  set m := ∑ p, Fintype.card (t.Index p)
  refine P.weightedPrice_le_of_forall z (t.withEntry fun x => ∑ j, v j x) wt
    (C := P.scale z * (L * m)) fun ℓ hℓ c hc => ?_
  obtain ⟨w, hw⟩ := hc
  let R := sumSectorWeights L t wt ℓ c
  let n : (Fin ℓ → Fin L) → Fin L → ℕ := fun J j => Fintype.card {e // J e = j}
  let b : (Fin ℓ → Fin L) × R → PartyTensor K I := fun k =>
    prod fun j => (t.withEntry (v j)).sector wt (n k.1 j) (k.2.val j)
  have hcov := sector_sum_coveredBy t wt v ℓ c
  have hb (k : (Fin ℓ → Fin L) × R) :
      (∀ y, (b k).entry y = 0) ∨ P.price z (b k) ≤ ℓ * β - ∑ p, c p := by
    by_cases hall : ∀ j, ∃ y, ((t.withEntry (v j)).sector wt (n k.1 j) (k.2.val j)).entry y ≠ 0
    · right
      rw [P.price_prod z _ hall]
      have hj (j : Fin L) : P.price z ((t.withEntry (v j)).sector wt (n k.1 j) (k.2.val j)) ≤
          (n k.1 j : ℝ) * β - ∑ p, k.2.val j p := by
        obtain ⟨y, hy⟩ := hall j
        exact P.price_sector_le z (t.withEntry (v j)) wt (hβ j) (k.2.val j) hy
      have hn : ∑ j, (n k.1 j : ℝ) = ℓ := by
        have := Fintype.sum_fiberwise k.1 fun _ => (1 : ℝ)
        simpa [n] using this
      have hC : ∑ j, ∑ p, k.2.val j p = ∑ p, c p := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        have := congrFun (mem_filter.1 k.2.property).2 p
        rwa [Finset.sum_apply] at this
      calc ∑ j, P.price z ((t.withEntry (v j)).sector wt (n k.1 j) (k.2.val j))
          ≤ ∑ j, ((n k.1 j : ℝ) * β - ∑ p, k.2.val j p) := sum_le_sum fun j _ => hj j
        _ = ℓ * β - ∑ p, c p := by rw [sum_sub_distrib, ← sum_mul, hn, hC]
    · left
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      intro y
      exact prod_eq_zero (mem_univ j) (hj _)
  let e := (Fintype.equivFin ((Fin ℓ → Fin L) × R)).symm
  have hprice := P.price_le_of_coveredBy z (hcov.reindex e) hw (fun i => hb (e i))
  -- counting the terms
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcardR : (R.card : ℝ) ≤ (((ℓ : ℝ) + 1) ^ m) ^ L := by
    have h1 : (sumSectorWeights L t wt ℓ c).card ≤ ((ℓ + 1) ^ m) ^ L := by
      unfold sumSectorWeights
      refine (card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      refine Nat.pow_le_pow_left ?_ L
      rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun p _ => card_wordWeights_le (wt p) ℓ
    exact_mod_cast h1
  have hlog : Real.log (Fintype.card ((Fin ℓ → Fin L) × R)) ≤
      ℓ * Real.log L + (L * m) * Real.log ((ℓ : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe]
    obtain ⟨k, -, -⟩ := hcov.exists_entry_ne_zero hw
    have h0 := Fintype.card_pos_iff.mpr (show Nonempty R from ⟨k.2⟩)
    rw [Fintype.card_coe] at h0
    push_cast
    have hpos : (0 : ℝ) < (L : ℝ) ^ ℓ * R.card := by positivity
    calc Real.log ((L : ℝ) ^ ℓ * R.card)
        ≤ Real.log ((L : ℝ) ^ ℓ * (((ℓ : ℝ) + 1) ^ m) ^ L) :=
          Real.log_le_log hpos (mul_le_mul_of_nonneg_left hcardR (by positivity))
      _ = ℓ * Real.log L + (L * m) * Real.log ((ℓ : ℝ) + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
          ring
  have hD := mul_le_mul_of_nonneg_left hlog (P.scale_nonneg z)
  rw [div_le_iff₀ hℓ', add_mul, div_mul_cancel₀ _ hℓ'.ne']
  nlinarith

end PricedSpace

end Cslib.PartyTensor
