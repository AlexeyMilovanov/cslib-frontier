/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Price sublevels are Zariski closed

**[OpenAI2026HamiltonianPermanent, Lemma 2.1, last part].** At a fixed placement and format,
every price sublevel is Zariski closed: if every polynomial in the entries that vanishes on a set
`S` of arrays, all nonzero ones of price at most `b`, also vanishes at a nonzero array `U`, then
`U` has price at most `b` (`Cslib.PartyTensor.PricedSpace.price_le_of_vanish`).

The proof is the paper's. For every `h ≥ 1`, the `h`-th power of `U` lies in the span of the
`h`-th powers of the arrays in `S`: a linear functional vanishing on that span is a polynomial in
the entries vanishing on `S`. The entries of a power are
monomials of degree `h`, so the span has dimension at most `(h + 1)^G` for `G` entries. Writing
the power as a combination of that many powers of arrays in `S`, the sum rule gives
`h · price U ≤ h b + r(z) G log (h + 1)`, and `h → ∞`. Scaling a tensor by a nonzero constant
does not change its price; here the scalars are absorbed by restrictions.

The weighted price sublevels of [OpenAI2026HamiltonianPermanent, Lemma 11.1] are Zariski closed
too (`Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_vanish`): each sector array is a polynomial
function of the array, and the supremum formula bounds each sector price.

## Main results

* `Cslib.PartyTensor.PricedSpace.price_le_of_vanish`: closedness of price sublevels.
* `Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_vanish`: closedness of weighted price
  sublevels.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemmas 2.1 and 11.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology

namespace Cslib.PartyTensor

variable {K : Type*} [Field K] {I : Type}

/-- The entries of the `h`-th power of a tensor with the array `v`. -/
private def powArr (t : PartyTensor K I) (h : ℕ) (v : (∀ p, t.Index p) → K) :
    (∀ p, Fin h → t.Index p) → K :=
  fun x => ∏ e, v fun p => x p e

private theorem pow_withEntry_entry (t : PartyTensor K I) (h : ℕ) (v : (∀ p, t.Index p) → K) :
    ((t.withEntry v) ^ h).entry = powArr t h v :=
  rfl

/-- A tensor times a constant is a restriction of the tensor. -/
private theorem withEntry_mul_le [Fintype I] [DecidableEq I] [Nonempty I]
    (s : PartyTensor K I) (c : K) (v : (∀ p, s.Index p) → K) :
    s.withEntry (fun x => c * v x) ≤ s.withEntry v := by
  obtain ⟨p₀⟩ := ‹Nonempty I›
  refine le_of_map (fun p _ => if p = p₀ then c else 1) (fun _ a => a) fun x => ?_
  rw [prod_ite_eq' univ p₀ (fun _ => c), ite_eq_left (mem_univ _)]
  rfl

/-- **Powers of a point of the Zariski closure.** If every polynomial vanishing on `S` vanishes
at `U`, the `h`-th power of `U` lies in the span of the `h`-th powers of the arrays in `S`. -/
private theorem pow_mem_span [Finite I] (t : PartyTensor K I) (h : ℕ)
    (S : Set ((∀ p, t.Index p) → K))
    {U : (∀ p, t.Index p) → K}
    (hU : ∀ F : MvPolynomial (∀ p, t.Index p) K,
      (∀ v ∈ S, MvPolynomial.eval v F = 0) → MvPolynomial.eval U F = 0) :
    powArr t h U ∈ Submodule.span K (powArr t h '' S) := by
  classical
  let := Fintype.ofFinite I
  by_contra hnot
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let F : MvPolynomial (∀ p, t.Index p) K := ∑ x : (∀ p, Fin h → t.Index p),
    MvPolynomial.C (f fun y => if x = y then 1 else 0) * ∏ e, MvPolynomial.X fun p => x p e
  have heval (v : (∀ p, t.Index p) → K) : MvPolynomial.eval v F = f (powArr t h v) := by
    rw [LinearMap.pi_apply_eq_sum_univ f]
    simp only [F, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, powArr,
      smul_eq_mul]
    exact sum_congr rfl fun x _ => mul_comm _ _
  apply hf
  rw [← heval]
  refine hU F fun v hv => ?_
  rw [heval, ← Submodule.mem_bot K, ← hmap]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, hv, rfl⟩)

variable [Fintype I] [DecidableEq I]

/-- **The powers span few dimensions:** at most `(h + 1)^G` for `G` entries, since the entries of
an `h`-th power are monomials of degree `h`. -/
private theorem finrank_span_pow_le (t : PartyTensor K I) (h : ℕ) (S : Set ((∀ p, t.Index p) → K)) :
    Module.finrank K (Submodule.span K (powArr t h '' S)) ≤
      (h + 1) ^ Fintype.card (∀ p, t.Index p) := by
  classical
  -- the number of copies of each entry
  let cnt : (∀ p, Fin h → t.Index p) → (∀ p, t.Index p) → Fin (h + 1) := fun x g =>
    ⟨(univ.filter fun e : Fin h => (fun p => x p e) = g).card,
      Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩
  let Ψ := LinearMap.funLeft K K cnt
  have hrange : Submodule.span K (powArr t h '' S) ≤ LinearMap.range Ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨v, -, rfl⟩
    refine ⟨fun κ => ∏ g, v g ^ ((κ g : Fin (h + 1)) : ℕ), ?_⟩
    funext x
    simp only [Ψ, LinearMap.funLeft_apply, powArr, cnt]
    rw [← Finset.prod_fiberwise' univ (fun e : Fin h => fun p => x p e) v]
    simp only [prod_const]
  calc Module.finrank K (Submodule.span K (powArr t h '' S))
      ≤ Module.finrank K (LinearMap.range Ψ) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank K (((∀ p, t.Index p) → Fin (h + 1)) → K) := LinearMap.finrank_range_le Ψ
    _ = (h + 1) ^ Fintype.card (∀ p, t.Index p) := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]

namespace PricedSpace

variable [Nonempty I] {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)

/-- **The price of a power along the Zariski closure:** `h · price U ≤ h b + r(z) G log (h + 1)`. -/
private theorem mul_price_le_of_vanish (z : I → X) (t : PartyTensor K I)
    (S : Set ((∀ p, t.Index p) → K)) {b : ℝ}
    (hS : ∀ v ∈ S, (∃ y, v y ≠ 0) → P.price z (t.withEntry v) ≤ b)
    {U : (∀ p, t.Index p) → K}
    (hU : ∀ F : MvPolynomial (∀ p, t.Index p) K,
      (∀ v ∈ S, MvPolynomial.eval v F = 0) → MvPolynomial.eval U F = 0)
    (hUne : ∃ y, U y ≠ 0) {h : ℕ} (hh : 1 ≤ h) :
    h * P.price z (t.withEntry U) ≤
      h * b + P.scale z * (Fintype.card (∀ p, t.Index p) * Real.log (h + 1)) := by
  classical
  obtain ⟨T, hTS, hspan, hli⟩ := exists_linearIndependent K (powArr t h '' S)
  have hTfin : T.Finite := LinearIndependent.set_finite_of_isNoetherian hli
  let _ : Fintype T := hTfin.fintype
  have hcardT : (Fintype.card T : ℝ) ≤ ((h : ℝ) + 1) ^ Fintype.card (∀ p, t.Index p) := by
    have hdim := finrank_span_pow_le t h S
    rw [← hspan, finrank_span_set_eq_card hli, Set.toFinset_card] at hdim
    exact_mod_cast hdim
  -- the power of `U` as a combination of powers of arrays in `S`
  have hmem := pow_mem_span t h S hU
  rw [← hspan, ← Subtype.range_coe (s := T)] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let e := (Fintype.equivFin T).symm
  choose v hvS hv using fun i => hTS (e i).property
  have hcov : ((t.withEntry U) ^ h).CoveredBy fun i => (t.withEntry (v i)) ^ h := by
    refine coveredBy_iff.2 ⟨fun i x => c (e i) * powArr t h (v i) x,
      fun (x : ∀ p, Fin h → t.Index p) => ?_, fun i => ?_⟩
    · change powArr t h U x = ∑ i, c (e i) * powArr t h (v i) x
      rw [← Equiv.sum_comp e] at hc
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv] using (congrFun hc x).symm
    · exact withEntry_mul_le ((t.withEntry U) ^ h) (c (e i)) (powArr t h (v i))
  obtain ⟨y, hy⟩ := hUne
  have hsy : ((t.withEntry U) ^ h).entry (fun p _ => y p) ≠ 0 := by
    simpa [pow_withEntry_entry, powArr] using pow_ne_zero h hy
  have hb (k : Fin (Fintype.card T)) :
      (∀ x, ((t.withEntry (v k)) ^ h).entry x = 0) ∨
        P.price z ((t.withEntry (v k)) ^ h) ≤ h * b := by
    by_cases hne : ∃ y, v k y ≠ 0
    · right
      rw [P.price_pow]
      exact mul_le_mul_of_nonneg_left (hS _ (hvS _) hne) (Nat.cast_nonneg _)
    · left
      push Not at hne
      intro x
      rw [pow_withEntry_entry]
      exact prod_eq_zero (mem_univ ⟨0, hh⟩) (hne _)
  have hprice := P.price_le_of_coveredBy z hcov hsy hb
  rw [P.price_pow] at hprice
  have hlogT : Real.log (Fintype.card T) ≤
      Fintype.card (∀ p, t.Index p) * Real.log ((h : ℝ) + 1) := by
    obtain ⟨k, -, -⟩ := hcov.exists_entry_ne_zero hsy
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast k.pos) hcardT
  linarith [mul_le_mul_of_nonneg_left hlogT (P.scale_nonneg z)]

/-- **Price sublevels are Zariski closed** [OpenAI2026HamiltonianPermanent, Lemma 2.1]: if every
polynomial in the entries vanishing on a set `S` of arrays, whose nonzero members have price at most
`b`, vanishes at a nonzero array `U`, then `U` has price at most `b`. -/
theorem price_le_of_vanish (z : I → X) (t : PartyTensor K I) (S : Set ((∀ p, t.Index p) → K))
    {b : ℝ} (hS : ∀ v ∈ S, (∃ y, v y ≠ 0) → P.price z (t.withEntry v) ≤ b)
    {U : (∀ p, t.Index p) → K}
    (hU : ∀ F : MvPolynomial (∀ p, t.Index p) K,
      (∀ v ∈ S, MvPolynomial.eval v F = 0) → MvPolynomial.eval U F = 0)
    (hUne : ∃ y, U y ≠ 0) :
    P.price z (t.withEntry U) ≤ b := by
  set G := Fintype.card (∀ p, t.Index p)
  have hbound (h : ℕ) (hh : 1 ≤ h) :
      P.price z (t.withEntry U) ≤ b + P.scale z * G * (Real.log ((h : ℝ) + 1) / h) := by
    have := P.mul_price_le_of_vanish z t S hS hU hUne hh
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    rw [← mul_le_mul_iff_right₀ hh']
    field_simp
    linarith
  have hx : Tendsto (fun h : ℕ => (h : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hx
  have hlim : Tendsto (fun h : ℕ => b + P.scale z * G * (Real.log ((h : ℝ) + 1) / h))
      atTop (𝓝 (b + P.scale z * G * 0)) := by
    refine tendsto_const_nhds.add ((hlog.const_mul _).congr fun h => ?_)
    simp only [Function.comp_apply, pow_one, one_mul]
    ring_nf
  simpa using ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun h hh => hbound h hh⟩)

open scoped Classical in
/-- The array of a sector of the `h`-th power, as a function of the array `v`. -/
private noncomputable def sectorArr (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) (h : ℕ)
    (a : I → ℝ) (v : (∀ p, t.Index p) → K) : (∀ p, Fin h → t.Index p) → K :=
  fun x => if ∀ p, ∑ e, wt p (x p e) = a p then powArr t h v x else 0

/-- **Weighted price sublevels are Zariski closed** [OpenAI2026HamiltonianPermanent,
Lemma 11.1]: if every polynomial in the entries vanishing on a set `S` of arrays of weighted price
at most `β` vanishes at `U`, then `U` has weighted price at most `β`. Each sector array is a
polynomial function of the array, so it lies in the Zariski closure of the sector arrays of `S`,
whose nonzero members have price at most `h β - ∑ a`. -/
theorem weightedPrice_le_of_vanish (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    (S : Set ((∀ p, t.Index p) → K)) {β : ℝ}
    (hS : ∀ v ∈ S, P.weightedPrice z (t.withEntry v) wt ≤ β) {U : (∀ p, t.Index p) → K}
    (hU : ∀ F : MvPolynomial (∀ p, t.Index p) K,
      (∀ v ∈ S, MvPolynomial.eval v F = 0) → MvPolynomial.eval U F = 0) :
    P.weightedPrice z (t.withEntry U) wt ≤ β := by
  classical
  refine (P.weightedPrice_le_iff ..).mpr fun h hh a ha => ?_
  obtain ⟨x₀, hx₀⟩ := ha
  refine EReal.coe_le_coe_iff.2 ?_
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  -- the sector of `t.withEntry v` is the power of `t` with the sector array of `v`
  have hentry (v : (∀ p, t.Index p) → K) (x : ∀ p, Fin h → t.Index p) :
      ((t.withEntry v).sector wt h a).entry x = sectorArr t wt h a v x := by
    simp only [sector, withEntry_entry, sectorArr]
    split_ifs <;> rfl
  have hsec (v : (∀ p, t.Index p) → K) :
      P.price z ((t.withEntry v).sector wt h a) =
        P.price z ((t ^ h).withEntry (sectorArr t wt h a v)) :=
    P.price_congr z ⟨le_of_entry_eq (fun _ (x : Fin h → t.Index _) => x) fun x => hentry v x,
      le_of_entry_eq (fun _ (x : Fin h → t.Index _) => x) fun x => (hentry v x).symm⟩
  -- the sector arrays as polynomials in the array
  let σpoly : (∀ p, Fin h → t.Index p) → MvPolynomial (∀ p, t.Index p) K := fun x =>
    if ∀ p, ∑ e, wt p (x p e) = a p then ∏ e, MvPolynomial.X fun p => x p e else 0
  have hσ (v : (∀ p, t.Index p) → K) (x : ∀ p, Fin h → t.Index p) :
      MvPolynomial.eval v (σpoly x) = sectorArr t wt h a v x := by
    simp only [σpoly, sectorArr, powArr]
    split_ifs <;> simp
  have hbind (F : MvPolynomial (∀ p, Fin h → t.Index p) K) (v : (∀ p, t.Index p) → K) :
      MvPolynomial.eval v (MvPolynomial.aeval σpoly F) =
        MvPolynomial.eval (sectorArr t wt h a v) F := by
    change MvPolynomial.aeval v (MvPolynomial.aeval σpoly F) =
      MvPolynomial.aeval (sectorArr t wt h a v) F
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun f => MvPolynomial.aeval f F) (funext (hσ v))
  have hle := P.price_le_of_vanish z (t ^ h) (sectorArr t wt h a '' S)
    (b := h * β - ∑ p, a p) ?_ (U := sectorArr t wt h a U) ?_ ⟨x₀, ?_⟩
  · rw [hsec, div_le_iff₀ hh']
    linarith
  · rintro _ ⟨v, hv, rfl⟩ ⟨y, hy⟩
    have hy' : ((t.withEntry v).sector wt h a).entry y ≠ 0 := fun h0 =>
      hy ((hentry v y).symm.trans h0)
    have h1 := EReal.coe_le_coe_iff.1
      ((P.le_weightedPrice z (t.withEntry v) wt hh a hy').trans (hS v hv))
    rw [div_le_iff₀ hh', hsec] at h1
    linarith
  · intro F hF
    have := hU (MvPolynomial.aeval σpoly F) fun v hv => (hbind F v).trans (hF _ ⟨v, hv, rfl⟩)
    exact (hbind F U).symm.trans this
  · exact fun h0 => hx₀ ((hentry U x₀).trans h0)

end PricedSpace

end Cslib.PartyTensor
