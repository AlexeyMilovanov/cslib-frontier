/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal support in a marginal fiber

A maximum-entropy law assigns positive mass to every point that occurs in any
competitor. A new atom of mass proportional to the mixing weight `t` gives an
entropy gain of order `-t log t`, whereas the loss on the old support is at most
linear in `t`. We choose a concrete weight that makes the gain strictly larger.

## Main results

* `Cslib.BitString.IsKLocal.support_subset` rules out new atoms for all laws
  matching the prescribed marginals.
* `MarginalHom.DecodedBy.symm_of_isKLocal` uses this containment to recover
  the reverse round trip for maps into a local law.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], Lemma `lem:max-support`
  (lines 495–510 of `main.tex` at revision `692eb639f66fabe12b3fac5b697db8b930d4a225`),
  maximal feasible support on the order-`k` marginal fiber. The source treats bits.
  The proof here extends the statement to arbitrary finite alphabets at each site.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

private theorem negMulLog_mix_ge {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * Real.negMulLog x ≤ Real.negMulLog ((1 - t) * x + t * y) := by
  have h := Real.concaveOn_negMulLog.2 (show x ∈ Set.Ici (0 : ℝ) from hx)
    (show y ∈ Set.Ici (0 : ℝ) from hy) (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  exact (le_add_of_nonneg_right (mul_nonneg ht (Real.negMulLog_nonneg hy hy'))).trans h

private theorem exists_entropy_gt_of_new_atom {α : Type*} [Finite α] {p q : PMF α} {a : α}
    (ha : a ∉ p.support) (hb : a ∈ q.support) :
    ∃ (t : ℝ) (r : PMF α),
      (∀ x, (r x).toReal = (1 - t) * (p x).toReal + t * (q x).toReal) ∧
      entropy p < entropy r := by
  classical
  let := Fintype.ofFinite α
  let T := ∑ x, Real.negMulLog (p x).toReal
  have hT : 0 ≤ T := Finset.sum_nonneg fun x _ =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_apply_le_one p x)
  have hq := ENNReal.toReal_pos hb (q.apply_ne_top a)
  let t := Real.exp (-((T + 1) / (q a).toReal))
  have ht : 0 < t := Real.exp_pos _
  have ht' : t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (by positivity) hq))
  let hw : (∀ x, 0 ≤ (1 - t) * (p x).toReal + t * (q x).toReal) ∧
      ∑ x, ((1 - t) * (p x).toReal + t * (q x).toReal) = 1 :=
    ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) ENNReal.toReal_nonneg)
       (mul_nonneg ht.le ENNReal.toReal_nonneg), by
       rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_toReal, sum_toReal,
         mul_one, mul_one, sub_add_cancel]⟩
  let r := ofRealWeights hw
  have hr (x : α) : (r x).toReal = (1 - t) * (p x).toReal + t * (q x).toReal :=
    ofRealWeights_toReal hw x
  refine ⟨t, r, hr, ?_⟩
  have gain : (q a).toReal * Real.negMulLog t = t * (T + 1) := by
    rw [Real.negMulLog, show Real.log t = -((T + 1) / (q a).toReal) from Real.log_exp _]
    rw [neg_mul_neg, mul_left_comm, mul_div_cancel₀ _ hq.ne']
  have lower (x : α) : (1 - t) * Real.negMulLog (p x).toReal +
      (if x = a then t * (T + 1) else 0) ≤ Real.negMulLog (r x).toReal := by
    rw [hr]
    by_cases he : x = a
    · subst x
      simp only [ite_true, (p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero,
        Real.negMulLog_zero, mul_zero, zero_add, Real.negMulLog_mul, gain]
      exact le_add_of_nonneg_right
        (mul_nonneg ht.le (Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_apply_le_one q a)))
    rw [ite_eq_right he, add_zero]
    exact negMulLog_mix_ge ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (toReal_apply_le_one q x) ht.le ht'.le
  rw [entropy_eq_sum, entropy_eq_sum]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun x _ => lower x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change T < (1 - t) * T + t * (T + 1)
  linarith

/-- Every law with the same prescribed marginals is supported on the entropy maximizer. -/
theorem IsKLocal.support_subset {ι : Type*} [Finite ι] {μ : ι → Type*} [∀ i, Finite (μ i)]
    {k : ℕ} {p q : PMF (∀ i, μ i)}
    (hp : IsKLocal k p) (h : SameMarginals k p q) : q.support ⊆ p.support := by
  classical
  let := Fintype.ofFinite ι
  let : ∀ i, Fintype (μ i) := fun i => Fintype.ofFinite (μ i)
  intro a ha
  by_contra hn
  obtain ⟨t, r, hr, hlt⟩ := exists_entropy_gt_of_new_atom hn ha
  refine hlt.not_ge (hp r fun s hs => ?_)
  ext u
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hm := congrArg (fun r : PMF (∀ i : s, μ i) => (r u).toReal) (h s hs)
  simp only [map_apply_toReal, ← Finset.sum_filter] at hm ⊢
  simp only [hr, Finset.sum_add_distrib, ← Finset.mul_sum, ← hm]
  ring

/-- If both maps preserve the observations and the target is local, it suffices
to check the source round trip. On the target support the backward map is
injective, and every target competitor is supported there. -/
theorem MarginalHom.DecodedBy.symm_of_isKLocal {ι κ : Type*}
    {μ : ι → Type*} {ν : κ → Type*} [Finite κ] [∀ j, Finite (ν j)]
    {k l : ℕ} {p : PMF (∀ i, μ i)} {r : PMF (∀ j, ν j)}
    {f : p ⟶ₘ[k, l] r} {g : r ⟶ₘ[l, k] p}
    (h : f.DecodedBy g.toFun) (hr : IsKLocal l r) : g.DecodedBy f.toFun := by
  classical
  have hi : Set.InjOn g.toFun r.support := by
    apply r.support.toFinite.injOn_of_encard_image_eq
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [← PMF.support_map, g.map_eq]
    simpa only [← PMF.support_map, f.map_eq] using Set.encard_image_le f.toFun p.support
  let : Nonempty (∀ j, ν j) := ⟨r.support_nonempty.some⟩
  let d := Function.invFunOn g.toFun r.support
  have cancel {s} (hs : SameMarginals l r s) : (s.map g.toFun).map d = s := by
    rw [PMF.map_comp]
    refine (map_congr_on_support s _ _root_.id ?_).trans (PMF.map_id s)
    exact fun _ hx => hi.leftInvOn_invFunOn (hr.support_subset hs hx)
  intro s hs
  have he := g.preserves hs
  exact (cancel (f.preserves he)).symm.trans
    ((congrArg (PMF.map d) (h he)).trans (cancel hs))

end Cslib.BitString
