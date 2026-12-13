/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.HomGrid
import CslibFrontier.Foundations.Geometry.CAT0.StageFamily
public import CslibFrontier.Foundations.Geometry.CAT0.Tables

/-!
# The residual table of a homogeneous grid is power-realizable

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.2, last paragraph].** Let a homogeneous grid
with squared lengths `D` and cross kernel `B` be realized in members of a class `M` in every
dimension (`Cslib.CAT0.HomGrid.RealizedIn`), and let `B` be given by increments of vectors,
`B((a, b), (c, e)) = ⟪v_b - v_a, v_e - v_c⟫`. The grid forces `‖v_b - v_a‖² ≤ D(a, b)`. The residual
table `ρ(a, b) = √(D(a, b) - ‖v_b - v_a‖²)` is power-realizable
(`Cslib.CAT0.HomGrid.RealizedIn.powerRealizable`), so `D = ρ² + ‖v_b - v_a‖²` splits the profile
into a power-realizable table and a Euclidean one.

The proof is the paper's. Fix a letter `o`. For each original coordinate `i` and letter `a`,
adjoin `K` auxiliary coordinates reading `a` or `o`, and replace each by its geodesic interval
(`Cslib.CAT0.StageFamily.holds_iter`). When the coordinate `i` reads `a`, put parameter `1/K` on
its `K` intervals for `a` and zero on the others: the auxiliary increment cancels the vector of the
original word, and the auxiliary residual is `O(1/K)`. Letting `K → ∞`, closedness of allowed
tables (`Cslib.CAT0.HadamardClass.allowed_of_tendsto`) realizes `√(∑ᵢ ρ(aᵢ, bᵢ)²)`.

## Main definitions

* `Cslib.CAT0.HomGrid.RealizedIn`.

## Main results

* `Cslib.CAT0.HomGrid.RealizedIn.powerRealizable`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology

namespace Cslib.CAT0.HomGrid

variable {A : Type*} {D : A × A → ℝ} {B : A × A → A × A → ℝ}

/-- A homogeneous grid realized in members of a class in every dimension. -/
@[expose] def RealizedIn (M : HadamardClass) (D : A × A → ℝ) (B : A × A → A × A → ℝ) : Prop :=
  ∀ s : ℕ, ∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin s → A) → Y), M.Mem Y ∧
    ∀ u w : Fin s → A, dist (x u) (x w) ^ 2 = gramSq D B fun i => (u i, w i)

theorem RealizedIn.realized {M : HadamardClass} (h : RealizedIn M D B) : Realized D B :=
  fun s => by
    obtain ⟨Y, _, x, -, hx⟩ := h s
    exact ⟨Y, _, x, hx⟩

variable [Fintype A]

/-- The residual squared length. -/
@[expose] noncomputable def resid (v : A → EuclideanSpace ℝ (A × A)) (a b : A) : ℝ :=
  D (a, b) - ‖v b - v a‖ ^ 2

theorem resid_self (h : Realized D B) (v : A → EuclideanSpace ℝ (A × A)) (a : A) :
    resid (D := D) v a a = 0 := by
  simp [resid, h.D_self a]

theorem resid_comm (h : Realized D B) (v : A → EuclideanSpace ℝ (A × A)) (a b : A) :
    resid (D := D) v a b = resid (D := D) v b a := by
  rw [resid, resid, h.D_comm a b, norm_sub_rev]

variable (hodd : ∀ s s', B (Prod.swap s) s' = -B s s')
  (hodd' : ∀ s s', B s (Prod.swap s') = -B s s')
include hodd hodd' in
/-- **The squared lengths of the grid split into residuals and the vector part.** -/
private theorem Realized.dist_sq_split (h : Realized D B) {v : A → EuclideanSpace ℝ (A × A)}
    (hv : ∀ s s', B s s' = inner ℝ (v s.2 - v s.1) (v s'.2 - v s'.1)) {ι : Type*} [Fintype ι]
    [LinearOrder ι] (u w : ι → A) :
    gramSq D B (fun i => (u i, w i)) =
      ∑ i, resid (D := D) v (u i) (w i) + ‖∑ i, (v (w i) - v (u i))‖ ^ 2 :=
  h.gramSq_vec hodd hodd' (w := fun s => v s.2 - v s.1) hv _

/-- **The residual table is power-realizable** [OpenAI2026HamiltonianPermanent, proof of
Lemma 6.2]. -/
theorem RealizedIn.powerRealizable {M : HadamardClass} (h : RealizedIn M D B)
    {v : A → EuclideanSpace ℝ (A × A)}
    (hv : ∀ s s', B s s' = inner ℝ (v s.2 - v s.1) (v s'.2 - v s'.1)) :
    M.PowerRealizable fun a b => √(resid (D := D) v a b) := by
  classical
  have hr := h.realized
  have hodd (s t) : B (Prod.swap s) t = -B s t := by
    rw [hv, hv, Prod.snd_swap, Prod.fst_swap, ← neg_sub, inner_neg_left]
  have hodd' (s t) : B s (Prod.swap t) = -B s t := by
    rw [hv, hv, Prod.snd_swap, Prod.fst_swap, ← neg_sub (v t.2) (v t.1), inner_neg_right]
  obtain ⟨w, hw, hwle⟩ := hr.exists_vectors hodd hodd'
  have hle (a b) : ‖v b - v a‖ ^ 2 ≤ D (a, b) := by
    have he := (hv (a, b) (a, b)).symm.trans (hw (a, b) (a, b))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    exact he.trans_le (hwle a b)
  refine ⟨fun _ _ => Real.sqrt_nonneg _, ?_⟩
  intro s _
  rcases isEmpty_or_nonempty A with hA | ⟨⟨o⟩⟩
  · obtain ⟨Y, _, x, hY, -⟩ := h 0
    have : IsEmpty (Fin s → A) := by
      have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
      infer_instance
    exact ⟨Y, _, fun w => isEmptyElim w, hY, fun w => isEmptyElim w⟩
  set ρ2 := resid (D := D) v
  have hρ0 : ∀ a b, 0 ≤ ρ2 a b := fun a b => by simp only [ρ2, resid]; linarith [hle a b]
  have hρself : ∀ a, ρ2 a a = 0 := resid_self hr v
  have hρcomm : ∀ a b, ρ2 a b = ρ2 b a := resid_comm hr v
  -- the approximating tables, with `K = m + 1` intervals per letter
  set c : (Fin s → A) → (Fin s → A) → ℝ := fun w w' =>
    ∑ i, ∑ a, ρ2 a o * ((if a = w i then (1 : ℝ) else 0) - if a = w' i then 1 else 0) ^ 2
  have happrox : ∀ m : ℕ, M.Allowed fun w w' : Fin s → A =>
      √(∑ i, ρ2 (w i) (w' i) + c w w' / (m + 1)) := by
    intro m
    set N := Fintype.card (Fin s × A × Fin (m + 1))
    set e : Fin N ≃ Fin s × A × Fin (m + 1) := (Fintype.equivFin _).symm
    obtain ⟨Y, _, x, hY, hx⟩ := h (s + N)
    have : CompleteCAT0Space Y := M.cat0 Y hY
    set L : Fin N → ℝ → A := fun j τ => if τ = 0 then (e j).2.1 else o
    set P0 : (Fin s → A) → (Fin N → ℝ) → Y := fun w t => x (Fin.append w fun j => L j (t j))
    set R : (Fin s → A) → (Fin s → A) → ℝ := fun w w' => ∑ i, ρ2 (w i) (w' i)
    set κ : Fin N → ℝ := fun j => ρ2 (e j).2.1 o
    set Ψ₀ : (Fin s → A) → EuclideanSpace ℝ (A × A) := fun w => ∑ i, v (w i)
    set y : Fin N → EuclideanSpace ℝ (A × A) := fun j => v o - v (e j).2.1
    -- the formula at the stage `0`
    have hL : ∀ j (τ τ' : ℝ), (τ = 0 ∨ τ = 1) → (τ' = 0 ∨ τ' = 1) →
        ρ2 (L j τ) (L j τ') = κ j * (τ - τ') ^ 2 ∧
          v (L j τ') - v (L j τ) = (τ' - τ) • y j := by
      intro j τ τ' hτ hτ'
      rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl
      · simp [L, hρself]
      · simp [L, κ, y]
      · simp [L, κ, y, hρcomm o]
      · simp [L, hρself]
    have h0 : StageFamily.Holds R κ Ψ₀ y 0 P0 := by
      intro w w' t t' ht ht'
      simp only [P0]
      rw [hx, hr.dist_sq_split hodd hodd' hv, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hbin : ∀ j, (t j = 0 ∨ t j = 1) := fun j => (ht j).2 (Nat.zero_le _)
      have hbin' : ∀ j, (t' j = 0 ∨ t' j = 1) := fun j => (ht' j).2 (Nat.zero_le _)
      unfold StageFamily.form
      have e1 : ∑ j, ρ2 (L j (t j)) (L j (t' j)) = ∑ j, κ j * (t j - t' j) ^ 2 :=
        sum_congr rfl fun j _ => (hL j _ _ (hbin j) (hbin' j)).1
      have e2 : ∑ j, (v (L j (t' j)) - v (L j (t j))) = ∑ j, (t' j - t j) • y j :=
        sum_congr rfl fun j _ => (hL j _ _ (hbin j) (hbin' j)).2
      rw [e1, e2, sum_sub_distrib]
    -- all intervals
    have hall := StageFamily.holds_iter h0 N le_rfl
    set Q : (Fin s → A) → (Fin N → ℝ) → Y := StageFamily.iter P0 N
    set q : ℝ := 1 / ((m : ℝ) + 1) with hq
    set τ : (Fin s → A) → Fin N → ℝ := fun w j =>
      if (e j).2.1 = w (e j).1 then q else 0
    have hτ : ∀ w, StageFamily.Adm N (τ w) := fun w j => by
      refine ⟨fun _ => ?_, fun hj => absurd j.isLt (by omega)⟩
      simp only [τ]
      split_ifs
      · constructor
        · positivity
        · rw [hq, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · exact ⟨le_rfl, zero_le_one⟩
    refine ⟨Y, _, fun w => Q w (τ w), hY, fun w w' => ?_⟩
    have hd := hall w w' (τ w) (τ w') (hτ w) (hτ w')
    rw [← Real.sqrt_sq dist_nonneg, hd]
    congr 1
    unfold StageFamily.form
    -- sums over the intervals
    have hvec : Ψ₀ w' - Ψ₀ w + ∑ j, (τ w' j - τ w j) • y j = 0 := by
      have e3 : ∑ j, (τ w' j - τ w j) • y j =
          ∑ i, ∑ a, ((if a = w' i then (1 : ℝ) else 0) - if a = w i then 1 else 0) •
            (v o - v a) := by
        rw [Fintype.sum_equiv e (fun j => (τ w' j - τ w j) • y j)
          (fun z => ((if z.2.1 = w' z.1 then q else 0) -
            (if z.2.1 = w z.1 then q else 0) : ℝ) • (v o - v z.2.1)) fun j => rfl]
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [show ∑ y : Fin (m + 1), ((if (i, a, y).2.1 = w' (i, a, y).1 then q else 0) -
            (if (i, a, y).2.1 = w (i, a, y).1 then q else 0) : ℝ) • (v o - v (i, a, y).2.1) =
            ∑ _y : Fin (m + 1), ((if a = w' i then q else 0) - (if a = w i then q else 0) : ℝ) •
              (v o - v a) from rfl]
        rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        congr 1
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        split_ifs <;> simp [hq] <;> field_simp
      have hin : ∀ i, ∑ a, ((if a = w' i then (1 : ℝ) else 0) - if a = w i then 1 else 0) •
          (v o - v a) = v (w i) - v (w' i) := fun i => by
        simp only [sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib, sum_ite_eq',
          mem_univ, ↓reduceIte]
        abel
      rw [e3, sum_congr rfl fun i _ => hin i]
      simp only [Ψ₀]
      rw [sum_sub_distrib]
      abel
    have hres : ∑ j, κ j * (τ w j - τ w' j) ^ 2 = c w w' / (m + 1) := by
      rw [Fintype.sum_equiv e (fun j => κ j * (τ w j - τ w' j) ^ 2)
        (fun z => ρ2 z.2.1 o * ((if z.2.1 = w z.1 then q else 0) -
          (if z.2.1 = w' z.1 then q else 0) : ℝ) ^ 2) fun j => rfl]
      simp only [c]
      rw [sum_div, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [show ∑ y : Fin (m + 1), ρ2 (i, a, y).2.1 o * ((if (i, a, y).2.1 = w (i, a, y).1 then q
            else 0) - (if (i, a, y).2.1 = w' (i, a, y).1 then q else 0) : ℝ) ^ 2 =
          ∑ _y : Fin (m + 1), ρ2 a o * ((if a = w i then q else 0) -
            (if a = w' i then q else 0) : ℝ) ^ 2 from rfl]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      split_ifs <;> simp [hq] <;> field_simp
    rw [hvec, hres, norm_zero]
    simp [R]
  -- the limit `K → ∞`
  refine HadamardClass.allowed_of_tendsto happrox fun w w' => ?_
  have hlim : Tendsto (fun m : ℕ => ∑ i, ρ2 (w i) (w' i) + c w w' / (m + 1)) atTop
      (𝓝 (∑ i, ρ2 (w i) (w' i))) := by
    have : Tendsto (fun m : ℕ => c w w' / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add this
  have hpow : powTable (fun a b => √(ρ2 a b)) s w w' = √(∑ i, ρ2 (w i) (w' i)) := by
    simp only [powTable]
    congr 1
    exact sum_congr rfl fun i _ => Real.sq_sqrt (hρ0 _ _)
  rw [hpow]
  exact hlim.sqrt

end Cslib.CAT0.HomGrid
