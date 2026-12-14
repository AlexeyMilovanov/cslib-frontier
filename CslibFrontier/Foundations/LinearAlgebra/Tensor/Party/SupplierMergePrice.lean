/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCopyLimit
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierMergeSectors

/-!
# Merging suppliers in the exterior value

Merging two suppliers at the same party preserves their exterior value when they have
the same bias. A fixed merged sector is covered by one term per possible degree split.
The loss in normalized price is at most the logarithm of the number of splits times the
rate divided by the copy count. This tends to zero along the copy-count limit.

## Main result

* `supplierExteriorValue_merge` identifies the value of the joined supplier with
  that of the two separate suppliers pulled back to the same party and bias.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module
namespace Cslib.PartyTensor
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {n : ℕ}

private theorem exists_split_price {d : ℕ} (F : SpectralPoint K (Fin (n + 1)))
    (S : PartyTensor K (Fin (n + 1))) (T : Fin (d + 1) → PartyTensor K (Fin (n + 2)))
    (h : S.CoveredBy (fun j => groupFirstTwo (T j))) (hS : ∃ x, S.entry x ≠ 0) :
    ∃ j, (∃ x, (T j).entry x ≠ 0) ∧
      Real.log (F S) ≤ Real.log ((d : ℝ) + 1) + Real.log (F.pull (Fin.cases 0 id) (T j)) := by
  let G := F.pull (Fin.cases 0 id : Fin (n + 2) → Fin (n + 1))
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => G (T j)) univ_nonempty
  have hbound : F S ≤ ((d : ℝ) + 1) * G (T j) := calc
    _ ≤ ∑ i, F (groupFirstTwo (T i)) := F.le_sum _ _ h
    _ = ∑ i, G (T i) := Finset.sum_congr rfl fun i _ => (F.congr (groupFirstTwo_equiv_push _)).symm
    _ ≤ ∑ _ : Fin (d + 1), G (T j) := sum_le_sum (fun i hi => hj i hi)
    _ = _ := by simp
  have hpos := zero_lt_one.trans_le (F.one_le hS.choose_spec)
  have hd : 0 < (d : ℝ) + 1 := by positivity
  have hjpos := pos_of_mul_pos_right (hpos.trans_le hbound) hd.le
  refine ⟨j, ?_, ?_⟩
  · by_contra! hz
    exact hjpos.ne' (G.eq_zero hz)
  · simpa only [Real.log_mul hd.ne' hjpos.ne'] using Real.log_le_log hpos hbound

/-- Assigning both parts the same bias preserves their combined credit. -/
private theorem split_credit (θ : Fin (n + 1) → ℝ) (d : ℕ) (q : Fin n → ℕ) (j : Fin (d + 1)) :
    let p := Fin.cases (motive := fun _ => ℕ) (j : ℕ) (Fin.cases (d - j) q)
    let t := Fin.cases (motive := fun _ => ℕ) d q
    ∑ i, (θ ∘ Fin.cases 0 id) i * (p i : ℝ) = ∑ i, θ i * (t i : ℝ) := by
  simp only [Fin.sum_univ_succ, Function.comp_apply, Fin.cases_zero, Fin.cases_succ, id_eq]
  rw [← add_assoc, ← mul_add, ← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]

private theorem score_le_split_score (A B : Submodule K E) (C : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin (n + 1))) (θ : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (w : SupplierSectorIndex (Fin.cases (A ⊔ B) C)) :
    ∃ z : SupplierSectorIndex (Fin.cases A (Fin.cases B C)),
      w.score F r θ ≤ z.score (F.pull (Fin.cases 0 id)) r (θ ∘ Fin.cases 0 id) +
        r * Real.log ((w.degree 0 : ℝ) + 1) / w.copies := by
  let D := Fin.cases (motive := fun _ => Submodule K E) A (Fin.cases B C)
  let d := w.degree 0
  let q (i : Fin n) := w.degree i.succ
  let split (j : Fin (d + 1)) := Fin.cases (motive := fun _ => ℕ) (j : ℕ) (Fin.cases (d - j) q)
  let v := topVolume K (Fin w.copies → E)
  let T (j : Fin (d + 1)) := supplierSector D w.copies (split j) v
  have he : Fin.cases d q = w.degree := by funext i; cases i using Fin.cases <;> rfl
  have hc : w.tensor.CoveredBy (fun j => groupFirstTwo (T j)) := by
    simpa only [he] using! (supplierSector_degreeSplits A B C w.copies d q v).1
  obtain ⟨j, hj, hp⟩ := exists_split_price F w.tensor T hc w.nonzero
  let z : SupplierSectorIndex D := ⟨w.copies, w.copies_pos, split j, hj⟩
  refine ⟨z, ?_⟩
  have hcredit := split_credit θ d q j
  simp only [congrFun he] at hcredit
  change (_ + _) / (w.copies : ℝ) ≤
    (r * Real.log (F.pull (Fin.cases 0 id) (T j)) + _) / w.copies + _
  rw [hcredit, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg w.copies)
  linarith only [mul_le_mul_of_nonneg_left hp hr]

open Filter Topology in
private theorem value_le_split_value (A B : Submodule K E) (C : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin (n + 1))) (θ : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hspan : ⨆ i, Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B) C i = ⊤) :
    supplierExteriorValue (Fin.cases (A ⊔ B) C) F r θ ≤
      supplierExteriorValue (Fin.cases A (Fin.cases B C)) (F.pull (Fin.cases 0 id)) r
        (θ ∘ Fin.cases 0 id) := by
  let M := Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B) C
  let D := Fin.cases (motive := fun _ => Submodule K E) A (Fin.cases B C)
  let V := supplierExteriorValue D (F.pull (Fin.cases 0 id)) r (θ ∘ Fin.cases 0 id)
  let s : ℝ := finrank K (A ⊔ B : Submodule K E)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  let err (k : ℕ) := r * (Real.log (k + 1) + Real.log (s + 1)) / k
  have hinf : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h₁ := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hinf).const_mul r
  have h₂ := tendsto_const_div_atTop_nhds_zero_nat (r * Real.log (s + 1))
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err, Function.comp_def, mul_add, add_div, mul_div_assoc] using h₁.add h₂
  apply le_of_tendsto_of_tendsto (tendsto_supplierCopyPrice M F θ hspan hr)
    (by simpa using herr.const_add V)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  obtain ⟨w, hw, hmax⟩ := exists_score_eq_supplierCopyPrice M F r θ hspan hk
  obtain ⟨z, hz⟩ := score_le_split_score A B C F θ hr w
  have hd : (w.degree 0 : ℝ) ≤ (k : ℝ) * s := by
    rw [← hw]
    change (w.degree 0 : ℝ) ≤ (w.copies : ℝ) * (finrank K (M 0) : ℝ)
    exact_mod_cast w.degree_le 0
  have hk' : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log ((w.degree 0 : ℝ) + 1) ≤ Real.log (k + 1) + Real.log (s + 1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith only [hd, hs, hk']
  rw [← hmax]
  exact hz.trans (add_le_add (z.score_le_value D _ _) (by
    rw [hw]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hr) hk'))

private theorem split_value_le_value (A B : Submodule K E) (C : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin (n + 1))) (θ : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hspan : ⨆ i, Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B) C i = ⊤) :
    supplierExteriorValue (Fin.cases A (Fin.cases B C)) (F.pull (Fin.cases 0 id)) r
        (θ ∘ Fin.cases 0 id) ≤ supplierExteriorValue (Fin.cases (A ⊔ B) C) F r θ := by
  let M := Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B) C
  let D := Fin.cases (motive := fun _ => Submodule K E) A (Fin.cases B C)
  have hD : ⨆ i, D i = ⊤ := by
    refine top_unique (hspan.ge.trans (iSup_le fun i => ?_))
    exact Fin.cases (sup_le (le_iSup D 0) (le_iSup D 1)) (fun i => le_iSup D i.succ.succ) i
  apply (isLUB_supplierExteriorValue D _ hD _).2
  rintro _ ⟨z, rfl⟩
  let d := z.degree 0 + z.degree 1
  let j : Fin (d + 1) := ⟨z.degree 0, Nat.lt_succ_of_le (Nat.le_add_right ..)⟩
  let q (i : Fin n) := z.degree i.succ.succ
  let p := Fin.cases (motive := fun _ => ℕ) d q
  let v := topVolume K (Fin z.copies → E)
  have hdeg : Fin.cases (motive := fun _ => ℕ) (j : ℕ) (Fin.cases (d - j) q) = z.degree := by
    funext i
    refine Fin.cases rfl (fun k => Fin.cases (Nat.add_sub_cancel_left _ _) (fun _ => rfl) k) i
  have h := (supplierSector_degreeSplits A B C z.copies d q v).2 j
  change groupFirstTwo (supplierSector D z.copies
    (Fin.cases (j : ℕ) (Fin.cases (d - j) q)) v) ≤ _ at h
  rw [hdeg] at h
  let S := supplierSector M z.copies p v
  let π : Fin (n + 2) → Fin (n + 1) := Fin.cases 0 id
  have hle : push π z.tensor ≤ S := (groupFirstTwo_equiv_push z.tensor).1.trans h
  obtain ⟨x, hx⟩ := z.nonzero
  let w : SupplierSectorIndex M := ⟨z.copies, z.copies_pos, p,
    ((CoveredBy.single hle).exists_entry_ne_zero (push_entry_ne_zero π hx)).choose_spec⟩
  have hp := zero_lt_one.trans_le ((F.pull π).one_le hx)
  have hlog := Real.log_le_log hp (F.monotone hle)
  have hcredit := split_credit θ d q j
  rw [hdeg] at hcredit
  refine le_trans ?_ (w.score_le_value M F θ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg z.copies)
  exact add_le_add (mul_le_mul_of_nonneg_left hlog hr) hcredit.le

/-- Merging two suppliers with the same placement and price bias leaves the exterior value
of a spanning family unchanged [OpenAI2026HamiltonianPermanent, Section 8]. -/
theorem supplierExteriorValue_merge (A B : Submodule K E) (C : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin (n + 1))) (θ : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hspan : ⨆ i, Fin.cases (motive := fun _ => Submodule K E) (A ⊔ B) C i = ⊤) :
    supplierExteriorValue (Fin.cases (A ⊔ B) C) F r θ =
      supplierExteriorValue (Fin.cases A (Fin.cases B C)) (F.pull (Fin.cases 0 id)) r
        (θ ∘ Fin.cases 0 id) :=
  le_antisymm (value_le_split_value A B C F θ hr hspan) (split_value_le_value A B C F θ hr hspan)

end Cslib.PartyTensor
