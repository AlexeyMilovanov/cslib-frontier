/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Ops
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Specialization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Insertion along a column curve

This polynomial-curve step toward [OpenAI2026HamiltonianPermanent, Lemma 9.4] assumes
an abstract `DimCalculus`. Constructing the calculus from suppliers remains open under #8623.

Inserting events `H_1, …, H_N` (subspace
expressions in `X`) one at a time into thresholds `D_1 ⊇ ⋯ ⊇ D_m` (with `D_0 = X`) updates
`D_j ↦ D_j + (H ∩ D_{j-1})` (`Cslib.SubspaceExpr.insertStep`, Equation (9.5)). For a polynomial
curve `v(t) = ∑_h t^h c_h` in `K^m` with retained coefficients `e_j = c_{h_j}`, each earlier
coefficient lying in the span of the earlier retained ones, there exist distinct parameters
`t_i` outside any prescribed finite set for which the images of the events along the curve have
dimension at least that of the thresholds along the retained coefficients, up to any `ε > 0`:
`dim_*(U + ∑_i v(t_i) H_i) ≥ dim_*(U + ∑_j e_j D_j) - ε`, for finitely many tests at once
(`Cslib.SubspaceExpr.DimCalculus.insertion`).

The paper allows a rational curve regular at zero and parameters in any nonempty principal open
set. Here the curve is polynomial and the parameters avoid a finite set and each other, which is
what a Vandermonde curve needs.

## Main definitions

* `Cslib.SubspaceExpr.insertStep`, `Cslib.SubspaceExpr.thresholds`.

## Main results

* `Cslib.SubspaceExpr.DimCalculus.insertion`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 9.4 and
  Lemma 9.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix

namespace Cslib.SubspaceExpr

variable {K : Type*} {J : Type*} [Field K] {m : ℕ}

/-! ### Thresholds -/

/-- The threshold below level `j`: `X` at level `0`, otherwise `D_{j-1}`. -/
@[expose] def prevThr (L : Fin m → PPExpr K J Unit) (j : Fin m) : PPExpr K J Unit :=
  if h : (j : ℕ) = 0 then PPExpr.top else L ⟨j - 1, by omega⟩

/-- **One insertion** [OpenAI2026HamiltonianPermanent, Equation (9.5)]:
`D_j ↦ D_j + (H ∩ D_{j-1})`. -/
@[expose] def insertStep (L : Fin m → PPExpr K J Unit) (H : PPExpr K J Unit) :
    Fin m → PPExpr K J Unit :=
  fun j => (L j).add (H.inf (prevThr L j))

/-- The thresholds after inserting `H_0, …, H_{N-1}` in order, starting from zero. -/
@[expose] def thresholds : ∀ {N : ℕ}, (Fin N → PPExpr K J Unit) → Fin m → PPExpr K J Unit
  | 0, _ => fun _ => PPExpr.zero Unit
  | _ + 1, H => insertStep (thresholds (Fin.init H)) (H (Fin.last _))

/-- Nested thresholds: `D_j ⊆ D_{j-1}` universally. -/
@[expose] def Nested (L : Fin m → PPExpr K J Unit) : Prop := ∀ j, (L j).Le (prevThr L j)

section Eval

variable {M : Type*} [AddCommGroup M] [Module K M]

theorem eval_prevThr_zero (L : Fin m → PPExpr K J Unit) (j : Fin m) (hj : (j : ℕ) = 0)
    (S : J → Submodule K M) : (prevThr L j).eval S = ⊤ := by
  simp only [prevThr, hj, dite_true, PPExpr.eval_top]

private theorem prevThr_succ (L : Fin m → PPExpr K J Unit) (j : Fin m) (hj : (j : ℕ) ≠ 0) :
    prevThr L j = L ⟨j - 1, by omega⟩ := by
  simp only [prevThr, hj, dite_false]

theorem eval_insertStep (L : Fin m → PPExpr K J Unit) (H : PPExpr K J Unit) (j : Fin m)
    (S : J → Submodule K M) :
    (insertStep L H j).eval S = (L j).eval S ⊔ (H.eval S ⊓ (prevThr L j).eval S) := by
  rw [insertStep, PPExpr.eval_add, PPExpr.eval_inf]

end Eval

theorem nested_insertStep {L : Fin m → PPExpr K J Unit} (hL : Nested L) (H : PPExpr K J Unit) :
    Nested (insertStep L H) := by
  intro j N _ _ S
  rw [eval_insertStep]
  by_cases hj : (j : ℕ) = 0
  · rw [eval_prevThr_zero (insertStep L H) j hj]
    exact le_top
  · rw [prevThr_succ (insertStep L H) j hj, eval_insertStep, prevThr_succ L j hj]
    have h1 := hL j N S
    rw [prevThr_succ L j hj] at h1
    exact sup_le (le_sup_of_le_left h1) (le_sup_of_le_left inf_le_right)

private theorem nested_zero : Nested (fun _ : Fin m => (PPExpr.zero Unit : PPExpr K J Unit)) := by
  intro j N _ _ S
  rw [PPExpr.eval_zero]
  exact bot_le

theorem nested_thresholds : ∀ {N : ℕ} (H : Fin N → PPExpr K J Unit),
    Nested (thresholds (m := m) H)
  | 0, _ => nested_zero
  | _ + 1, H => nested_insertStep (nested_thresholds (Fin.init H)) _

/-- After `k` insertions, the thresholds from level `k` on are zero. -/
theorem thresholds_le_zero : ∀ {k : ℕ} (H : Fin k → PPExpr K J Unit) (j : Fin m),
    k ≤ (j : ℕ) → (thresholds (m := m) H j).Le (PPExpr.zero Unit)
  | 0, _, _, _ => PPExpr.Le.refl _
  | k + 1, H, j, hj => by
    intro N _ _ S
    rw [thresholds, eval_insertStep, PPExpr.eval_zero]
    have h1 := thresholds_le_zero (Fin.init H) j (by omega) N S
    have hj0 : (j : ℕ) ≠ 0 := by omega
    rw [prevThr_succ _ j hj0]
    have h2 := thresholds_le_zero (Fin.init H) ⟨(j : ℕ) - 1, by omega⟩
      (show k ≤ (j : ℕ) - 1 by omega) N S
    rw [PPExpr.eval_zero] at h1 h2
    exact sup_le h1 (inf_le_right.trans h2)

/-- Nested thresholds decrease: `D_j ⊆ D_i` for `i ≤ j`. -/
theorem Nested.le {L : Fin m → PPExpr K J Unit} (hL : Nested L) {i j : Fin m} (hij : i ≤ j) :
    (L j).Le (L i) := by
  obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = i + k := Nat.exists_eq_add_of_le hij
  induction k generalizing j with
  | zero =>
    obtain rfl : j = i := Fin.ext (by omega)
    exact PPExpr.Le.refl _
  | succ k ih =>
    have hj0 : (j : ℕ) ≠ 0 := by omega
    have h1 := hL j
    rw [prevThr_succ _ j hj0] at h1
    refine h1.trans (ih ?_ ?_)
    · apply Fin.le_iff_val_le_val.mpr
      simp
      omega
    · simp
      omega

/-! ### The curve -/

variable (c : ℕ → Fin m → K) (d : ℕ)

/-- The polynomial curve `v(t) = ∑_{h ≤ d} t^h c_h`. -/
@[expose] def vPoly (t : K) : Fin m → K := ∑ h ∈ range (d + 1), t ^ h • c h

/-- The coefficient of a shifted polynomial tail vanishes beyond the degree cutoff. -/
private def tailCoeff (s k : ℕ) : Fin m → K := if s + k ≤ d then c (s + k) else 0

/-- The tail starting at coefficient `s`, with powers shifted down by `s`. -/
private def wPoly (s : ℕ) (t : K) : Fin m → K :=
  ∑ k ∈ range (d + 1), t ^ k • tailCoeff c d s k

variable {c d}

private theorem vPoly_eq {s : ℕ} (hs : s ≤ d) (t : K) :
    vPoly c d t = ∑ h ∈ range s, t ^ h • c h + t ^ s • wPoly c d s t := by
  rw [vPoly, show d + 1 = s + (d + 1 - s) by omega, sum_range_add, wPoly, smul_sum]
  congr 1
  rw [← sum_subset (range_mono (Nat.sub_le (d + 1) s)) (fun k _ hk => by
    rw [mem_range] at hk
    simp [tailCoeff, show ¬ s + k ≤ d by omega])]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [tailCoeff, ite_eq_left (by omega), smul_smul, pow_add]

private theorem vPoly_zero : vPoly c d (0 : K) = c 0 := by
  rw [vPoly, sum_eq_single 0 (fun h _ hh => by rw [zero_pow hh, zero_smul]) (by simp)]
  simp

private theorem wPoly_zero {s : ℕ} (hs : s ≤ d) : wPoly c d s (0 : K) = c s := by
  rw [wPoly, sum_eq_single 0 (fun h _ hh => by rw [zero_pow hh, zero_smul]) (by simp)]
  simp [tailCoeff, hs]

/-! ### One insertion -/

variable (c d) (hidx : Fin m → ℕ)

/-- The inputs of the last insertion: the event, the old thresholds, and the event within each
threshold below. -/
private def stepFam (L : Fin m → PPExpr K J Unit) (Hl : PPExpr K J Unit) :
    Unit ⊕ (Fin m ⊕ Fin m) → PPExpr K J Unit :=
  Sum.elim (fun _ => Hl) (Sum.elim L fun j => Hl.inf (prevThr L j))

/-- Their columns: the curve, the retained coefficients, and the tails `w_j(t)`. -/
private def stepCol (t : K) : Unit ⊕ (Fin m ⊕ Fin m) → Fin m → K :=
  Sum.elim (fun _ => vPoly c d t) (Sum.elim (fun j => c (hidx j)) fun j => wPoly c d (hidx j) t)

/-- The coefficient matrices of the columns as polynomials in `t`. -/
private def stepCoef (k : ℕ) : Matrix (Fin m) (Fin m ⊕ (Unit ⊕ (Fin m ⊕ Fin m))) K :=
  Matrix.fromCols (if k = 0 then 1 else 0) fun r κ =>
    Sum.elim (fun _ => c k) (Sum.elim (fun j => if k = 0 then c (hidx j) else 0)
      fun j => tailCoeff c d (hidx j) k) κ r

variable {c d hidx}

private theorem stepCoef_inl (k : ℕ) (r r' : Fin m) :
    stepCoef c d hidx k r (Sum.inl r') = if k = 0 then (if r = r' then 1 else 0) else 0 := by
  by_cases hk : k = 0 <;> simp [stepCoef, Matrix.fromCols, Matrix.one_apply, hk]

private theorem stepCoef_inr (k : ℕ) (r : Fin m) (κ : Unit ⊕ (Fin m ⊕ Fin m)) :
    stepCoef c d hidx k r (Sum.inr κ) = Sum.elim (fun _ => c k r)
      (Sum.elim (fun j => if k = 0 then c (hidx j) r else 0)
        fun j => tailCoeff c d (hidx j) k r) κ := by
  rcases κ with u | j | j
  · simp [stepCoef, Matrix.fromCols]
  · by_cases hk : k = 0 <;> simp [stepCoef, Matrix.fromCols, hk]
  · simp [stepCoef, Matrix.fromCols]

private theorem evalPoly_stepCoef (t : K) :
    DimCalculus.evalPoly (stepCoef c d hidx) d t = PPExpr.rowMat (stepCol c d hidx t) := by
  ext r κ
  simp only [DimCalculus.evalPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases κ with r' | κ
  · simp only [stepCoef_inl, PPExpr.rowMat_inl]
    rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · rw [PPExpr.rowMat_inr]
    simp only [stepCoef_inr]
    rcases κ with u | j | j
    · simp [stepCol, vPoly, Finset.sum_apply]
    · rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
      simp [stepCol]
    · simp [stepCol, wPoly, Finset.sum_apply]

private theorem stepCoef_zero : stepCoef c d hidx 0 = PPExpr.rowMat (stepCol c d hidx (0 : K)) := by
  rw [← evalPoly_stepCoef, DimCalculus.evalPoly,
    sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, zero_smul]) (by simp)]
  simp

variable {M : Type*} [AddCommGroup M] [Module K M]

private theorem memOne_iff (T : PPExpr K J Unit) (S : J → Submodule K M) (y : Unit → M) :
    y ∈ T.eval S ↔ PPExpr.MemOne T S (y ()) := by
  rw [PPExpr.MemOne]

/-- **At `t = 0` the extra inputs supply the updated thresholds.** -/
private theorem le_stepCol_zero (hle : ∀ j, hidx j ≤ d)
    (U : PPExpr K J (Fin m)) (L : Fin m → PPExpr K J Unit)
    (Hl : PPExpr K J Unit) :
    (PPExpr.addImg U (insertStep L Hl) fun j => c (hidx j)).Le
      (PPExpr.addImg U (stepFam L Hl) (stepCol c d hidx 0)) := by
  intro N _ _ S w hw
  rw [PPExpr.mem_eval_addImg] at hw ⊢
  obtain ⟨u, hu, y, hy, rfl⟩ := hw
  have hy' : ∀ j, ∃ a ∈ (L j).eval S, ∃ b ∈ Hl.eval S ⊓ (prevThr L j).eval S,
      a + b = fun _ => y j := fun j => by
    have := hy j
    rw [PPExpr.MemOne, eval_insertStep, Submodule.mem_sup] at this
    exact this
  choose a ha b hb hab using hy'
  refine ⟨u, hu, Sum.elim (fun _ => 0) (Sum.elim (fun j => a j ()) fun j => b j ()), ?_, ?_⟩
  · rintro (_ | j | j)
    · exact (Hl.eval S).zero_mem
    · rw [Sum.elim_inr, Sum.elim_inl, ← memOne_iff]
      exact ha j
    · rw [Sum.elim_inr, Sum.elim_inr, ← memOne_iff, stepFam, Sum.elim_inr, Sum.elim_inr,
        PPExpr.eval_inf]
      exact hb j
  · funext r
    have hy'' : ∀ j, y j = a j () + b j () := fun j => (congrFun (hab j) ()).symm
    have hw (j) := wPoly_zero (c := c) (hle j)
    simp only [Pi.add_apply, Finset.sum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      stepCol, vPoly_zero, hw, smul_zero, Fintype.sum_unique, zero_add, hy'', smul_add,
      sum_add_distrib]

/-- The retained coefficients: every coefficient before the `j`-th retained one is a combination of
the earlier retained ones. -/
@[expose] def Retained (c : ℕ → Fin m → K) (hidx : Fin m → ℕ) : Prop :=
  ∀ j h, h < hidx j → ∃ α : Fin m → K, (∀ i, j ≤ i → α i = 0) ∧ c h = ∑ i, α i • c (hidx i)

omit [Field K] in
private theorem smul_sum_aux {ι κ : Type} [Fintype ι] [Fintype κ] {R : Type*} [CommRing R] {N
    : Type*}
    [AddCommGroup N] [Module R N] (v : R) (s : ι → R) (β : ι → κ → R) (e : κ → R)
    (y : ι → N) :
    ∑ j, (s j * (v - ∑ i, β j i * e i)) • y j =
      v • ∑ j, s j • y j - ∑ i, e i • ∑ j, (s j * β j i) • y j := by
  simp only [mul_sub, sub_smul, sum_sub_distrib, smul_sum, smul_smul, mul_sum, sum_smul]
  rw [sum_comm (f := fun i j => (e i * (s j * β j i)) • y j)]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [mul_comm]
  · exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring_nf

/-- **Away from zero the extra inputs are redundant**: for `t ≠ 0`, the last insertion with its
extra inputs lies in `(U + v(t) H) + ∑_j e_j D_j` for the old thresholds. -/
private theorem stepCol_le (hle : ∀ j, hidx j ≤ d) (hret : Retained c hidx)
    (U : PPExpr K J (Fin m)) {L : Fin m → PPExpr K J Unit} (hL : Nested L) (Hl : PPExpr K J Unit)
    {t : K} (ht : t ≠ 0) :
    (PPExpr.addImg U (stepFam L Hl) (stepCol c d hidx t)).Le
      (PPExpr.addImg (PPExpr.addImg U (fun _ : Unit => Hl) fun _ => vPoly c d t) L
        fun j => c (hidx j)) := by
  classical
  choose α hα0 hαc using hret
  set αf : Fin m → ℕ → Fin m → K := fun j h i => if hh : h < hidx j then α j h hh i else 0
  set β : Fin m → Fin m → K := fun j i => ∑ h ∈ range (hidx j), t ^ h * αf j h i
  have hβ0 : ∀ j i, j ≤ i → β j i = 0 := fun j i hji =>
    sum_eq_zero fun h hh => by
      simp only [αf, mem_range.mp hh, dite_true, hα0 j h (mem_range.mp hh) i hji, mul_zero]
  have hβ : ∀ j, ∑ h ∈ range (hidx j), t ^ h • c h = ∑ i, β j i • c (hidx i) := fun j => by
    simp only [β, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun h hh => ?_
    rw [hαc j h (mem_range.mp hh), smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [αf, mem_range.mp hh, dite_true, smul_smul]
  set sc : Fin m → K := fun j => (t ^ hidx j)⁻¹
  have hw : ∀ j r, wPoly c d (hidx j) t r =
      sc j * (vPoly c d t r - ∑ i, β j i * c (hidx i) r) := fun j r => by
    have h := congrFun (vPoly_eq (c := c) (hle j) t) r
    rw [hβ j] at h
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    have htj : t ^ hidx j ≠ 0 := pow_ne_zero _ ht
    rw [h]
    simp only [sc]
    field_simp
    ring
  intro N _ _ S w hw'
  rw [PPExpr.mem_eval_addImg] at hw' ⊢
  obtain ⟨u, hu, x, hx, rfl⟩ := hw'
  set x0 := x (Sum.inl ())
  set l : Fin m → N := fun j => x (Sum.inr (Sum.inl j))
  set y : Fin m → N := fun j => x (Sum.inr (Sum.inr j))
  have hy (j) : (fun _ : Unit => y j) ∈ Hl.eval S ⊓ (prevThr L j).eval S := by
    simpa only [stepFam, PPExpr.MemOne, Sum.elim_inr, PPExpr.eval_inf] using
      hx (Sum.inr (Sum.inr j))
  have hsum (a : Fin m → K) : (fun _ : Unit => ∑ j, a j • y j) =
      ∑ j, a j • fun _ : Unit => y j := by
    funext u
    simp [Finset.sum_apply]
  refine ⟨u + fun r => vPoly c d t r • (x0 + ∑ j, sc j • y j), ?_,
    fun i => l i - ∑ j, (sc j * β j i) • y j, fun i => ?_, ?_⟩
  · rw [PPExpr.mem_eval_addImg]
    refine ⟨u, hu, fun _ => x0 + ∑ j, sc j • y j, fun _ => ?_, ?_⟩
    · rw [PPExpr.MemOne]
      change (fun _ => x0) + (fun _ => ∑ j, sc j • y j) ∈ Hl.eval S
      rw [hsum]
      exact add_mem (hx (Sum.inl ())) (sum_mem fun j _ => Submodule.smul_mem _ _ (hy j).1)
    · funext r
      simp
  · rw [PPExpr.MemOne]
    change (fun _ => l i) - (fun _ => ∑ j, (sc j * β j i) • y j) ∈ (L i).eval S
    rw [hsum fun j => sc j * β j i]
    refine sub_mem (hx (Sum.inr (Sum.inl i))) (sum_mem fun j _ => ?_)
    by_cases hji : j ≤ i
    · rw [hβ0 j i hji, mul_zero, zero_smul]
      exact zero_mem _
    · push Not at hji
      have hj0 : (j : ℕ) ≠ 0 := by omega
      have hmem := (hy j).2
      rw [prevThr_succ L j hj0] at hmem
      refine Submodule.smul_mem _ _ (hL.le ?_ N S hmem)
      rw [Fin.le_iff_val_le_val]
      have := Fin.lt_def.mp hji
      simp only
      omega
  · funext r
    simp only [Pi.add_apply, Finset.sum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      stepCol, Fintype.sum_unique, hw, smul_add, smul_sub]
    have key := smul_sum_aux (vPoly c d t r) sc β (fun i => c (hidx i) r) y
    rw [key]
    simp only [x0, l, y, smul_sum, sum_sub_distrib]
    abel

/-! ### Regrouping and the empty insertion -/

/-- Moving the last event into the fixed part. -/
private theorem regroup_le (U : PPExpr K J (Fin m)) {N : ℕ} (H : Fin (N + 1) → PPExpr K J Unit)
    (t' : Fin N → K) (tN : K) :
    (PPExpr.addImg (PPExpr.addImg U (fun _ : Unit => H (Fin.last N)) fun _ => vPoly c d tN)
        (Fin.init H) fun k => vPoly c d (t' k)).Le
      (PPExpr.addImg U H fun k => vPoly c d (Fin.snoc (α := fun _ => K) t' tN k)) := by
  intro N' _ _ S w hw
  rw [PPExpr.mem_eval_addImg] at hw ⊢
  obtain ⟨u', hu', x, hx, rfl⟩ := hw
  rw [PPExpr.mem_eval_addImg] at hu'
  obtain ⟨u, hu, xl, hxl, rfl⟩ := hu'
  refine ⟨u, hu, Fin.snoc x (xl ()), fun k => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last]
      exact hxl ()
    · rw [Fin.snoc_castSucc]
      exact hx k
  · funext r
    simp only [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Fintype.sum_unique]
    abel

/-- With no events the thresholds are zero. -/
private theorem thresholds_zero_le (U : PPExpr K J (Fin m)) (H : Fin 0 → PPExpr K J Unit)
    (v : Fin 0 → Fin m → K) :
    (PPExpr.addImg U (thresholds H) fun j => c (hidx j)).Le (PPExpr.addImg U H v) := by
  intro N _ _ S w hw
  rw [PPExpr.mem_eval_addImg] at hw ⊢
  obtain ⟨u, hu, y, hy, rfl⟩ := hw
  have hy0 : ∀ j, y j = 0 := fun j => by
    have := hy j
    rw [PPExpr.MemOne, thresholds, PPExpr.eval_zero, Submodule.mem_bot] at this
    exact congrFun this ()
  refine ⟨u, hu, Fin.elim0, fun k => k.elim0, ?_⟩
  funext r
  simp [hy0]

/-! ### Polynomial-curve insertion -/

/-- The polynomial-curve step toward [OpenAI2026HamiltonianPermanent, Lemma 9.4] under
#8623 assumes an abstract dimension calculus. For a polynomial
curve `v(t) = ∑_{h ≤ d} t^h c_h` with retained coefficients `e_j = c_{h_j}`, finitely many tests
`(U_i, H_i)`, `ε > 0` and a finite set `A`, some pairwise distinct parameters outside `A` satisfy
`dim_*(U_i + ∑_k v(t_k) H_{i,k}) ≥ dim_*(U_i + ∑_j e_j D_{i,j}) - ε` for every test, where `D_i`
are the thresholds of inserting `H_{i,1}, …, H_{i,N}` in order. -/
theorem DimCalculus.insertion [Infinite K] (D : DimCalculus K J)
    (hle : ∀ j, hidx j ≤ d) (hret : Retained c hidx) {ι : Type*} [Finite ι] :
    ∀ (N : ℕ) (U : ι → PPExpr K J (Fin m)) (H : ι → Fin N → PPExpr K J Unit) (ε : ℝ), 0 < ε →
      ∀ A : Finset K, ∃ t : Fin N → K, Function.Injective t ∧ (∀ k, t k ∉ A) ∧ ∀ i,
        D.dim (PPExpr.addImg (U i) (thresholds (H i)) fun j => c (hidx j)) - ε ≤
          D.dim (PPExpr.addImg (U i) (H i) fun k => vPoly c d (t k)) := by
  intro N
  induction N with
  | zero =>
    intro U H ε hε A
    refine ⟨Fin.elim0, fun a => a.elim0, fun k => k.elim0, fun i => ?_⟩
    have := D.dim_mono (thresholds_zero_le (c := c) (hidx := hidx) (U i) (H i)
      fun k => vPoly c d (Fin.elim0 k))
    linarith
  | succ N ih =>
    intro U H ε hε A
    classical
    set L : ι → Fin m → PPExpr K J Unit := fun i => thresholds (Fin.init (H i))
    set Hl : ι → PPExpr K J Unit := fun i => H i (Fin.last N)
    set B := fun i => PPExpr.base (U i) (stepFam (L i) (Hl i))
    let bad (i : ι) := {a : K | D.dim ((B i).image (DimCalculus.evalPoly (stepCoef c d hidx) d a)) <
      D.dim ((B i).image (stepCoef c d hidx 0)) - ε / 2}
    have hbad (i : ι) : (bad i).Finite :=
      D.finite_bad (stepCoef c d hidx) d (B i) (by linarith)
    have hfin := ((Set.finite_singleton (0 : K)).union A.finite_toSet).union
      (Set.finite_iUnion hbad)
    obtain ⟨tN, htN⟩ := hfin.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
      Set.mem_iUnion, bad, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at htN
    obtain ⟨⟨htN0, htNA⟩, htNgood⟩ := htN
    obtain ⟨t', ht'inj, ht'A, ht'dim⟩ := ih
      (fun i => PPExpr.addImg (U i) (fun _ : Unit => Hl i) fun _ => vPoly c d tN)
      (fun i => Fin.init (H i)) (ε / 2) (by linarith) (insert tN A)
    refine ⟨Fin.snoc (α := fun _ => K) t' tN, ?_, fun k => ?_, fun i => ?_⟩
    · apply Fin.snoc_injective_of_injective ht'inj
      rintro ⟨b, hb⟩
      exact ht'A b (hb ▸ Finset.mem_insert_self tN A)
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]
        exact htNA
      · rw [Fin.snoc_castSucc]
        exact fun h => ht'A k (Finset.mem_insert_of_mem h)
    · have h1 := D.dim_mono (le_stepCol_zero (c := c) hle (U i) (L i) (Hl i))
      have h1' : D.dim ((B i).image (stepCoef c d hidx 0)) =
          D.dim (PPExpr.addImg (U i) (stepFam (L i) (Hl i)) (stepCol c d hidx 0)) := by
        rw [stepCoef_zero]
      have h2 := htNgood i
      rw [evalPoly_stepCoef] at h2
      have h3 := D.dim_mono (stepCol_le hle hret (U i) (nested_thresholds (Fin.init (H i)))
        (Hl i) htN0)
      have h4 := ht'dim i
      have h5 := D.dim_mono (regroup_le (c := c) (d := d) (U i) (H i) t' tN)
      change D.dim (PPExpr.addImg (U i) (insertStep (L i) (Hl i)) fun j => c (hidx j)) - ε ≤ _
      have : D.dim (PPExpr.addImg (U i) (stepFam (L i) (Hl i)) (stepCol c d hidx tN)) =
          D.dim ((B i).image (PPExpr.rowMat (stepCol c d hidx tN))) := rfl
      linarith

end Cslib.SubspaceExpr
