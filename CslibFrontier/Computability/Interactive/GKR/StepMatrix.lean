/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Data.Matrix.Mul

/-!
# Transition matrices of deterministic steps and their multilinear extensions

A function `f` on a finite type has a transition matrix with entries in `{0, 1}` and one `1` in
every row. Its powers are the transition matrices of the iterates of `f`, and a fixed point is
reached at all exactly when it is reached after as many steps as the type has points.

For a step on bit strings that acts locally, the multilinear extension of the transition matrix
factors. A local rule lists finitely many views. A view fixes the bits of a set of positions, its
support, and prescribes new bits for them; every bit string matches exactly one view, and the step
rewrites the support of that view and keeps all other bits. Then the extension at `(u, v)` is a
sum over the views of a product over the positions: a literal factor in `u` and one in `v` on the
support, and the equality factor `u j * v j + (1 - u j) * (1 - v j)` elsewhere
(`LocalRule.eval_matrixExtension_stepMatrix`).

## Main definitions

* `Cslib.Interactive.GKR.stepMatrix`: the `{0, 1}` matrix of a function on a finite type.
* `Cslib.Interactive.GKR.matrixExtension`: the multilinear extension of a matrix indexed by bit
  strings, in the variables of the row followed by the variables of the column.
* `Cslib.Interactive.GKR.LocalRule`: a step on bit strings given by local views.

## Main results

* `Cslib.Interactive.GKR.stepMatrix_pow_apply`: the powers of the matrix of a function are the
  matrices of its iterates.
* `Cslib.Interactive.GKR.stepMatrix_pow_conj`: conjugating a step by an equivalence conjugates
  its transition matrix powers.
* `Cslib.Interactive.GKR.iterate_card_eq_iff_exists`: a fixed point is reached at all exactly when
  it is reached after as many steps as there are points.
* `Cslib.Interactive.GKR.eval_matrixExtension`: the extension of a matrix as a double sum of
  indicator polynomials.
* `Cslib.Interactive.GKR.eval_multilinearExtension_stepMatrix_equiv`: reindexing a bit-indexed
  transition matrix to `Fin m → Bool` matches the row-major table extension.
* `Cslib.Interactive.GKR.LocalRule.eval_matrixExtension_stepMatrix`: the factored extension of the
  transition matrix of a local rule.
-/

@[expose] public section

open MvPolynomial Cslib.BitString

namespace Cslib.Interactive.GKR

section StepMatrix

variable {α : Type*} [DecidableEq α] (R : Type*) [Semiring R]

/-- The transition matrix of a deterministic step `f`: the entry at `(a, b)` is `1` when `f a = b`
and `0` otherwise. -/
def stepMatrix (f : α → α) : Matrix α α R := Matrix.of fun a b => if f a = b then 1 else 0

variable {R}

@[simp]
theorem stepMatrix_apply (f : α → α) (a b : α) :
    stepMatrix R f a b = if f a = b then 1 else 0 := rfl

variable [Fintype α]

/-- The product of two transition matrices is the transition matrix of the composite step. -/
theorem stepMatrix_mul (f g : α → α) :
    stepMatrix R f * stepMatrix R g = stepMatrix R (g ∘ f) := by
  ext a c
  simp only [Matrix.mul_apply, stepMatrix_apply, Function.comp_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The powers of a transition matrix are the transition matrices of the iterates. -/
theorem stepMatrix_pow (f : α → α) (t : ℕ) : stepMatrix R f ^ t = stepMatrix R f^[t] := by
  induction t with
  | zero =>
    ext a b
    simp [Matrix.one_apply]
  | succ t ih => rw [pow_succ, ih, stepMatrix_mul, Function.iterate_succ']

/-- Every entry of a power of a transition matrix is `0` or `1`: it is `1` exactly at the iterate
of the step. -/
theorem stepMatrix_pow_apply (f : α → α) (t : ℕ) (a b : α) :
    (stepMatrix R f ^ t) a b = if f^[t] a = b then 1 else 0 := by
  rw [stepMatrix_pow, stepMatrix_apply]

/-- An entry of a power of a transition matrix is `1` exactly when the iterate hits the target. -/
theorem stepMatrix_pow_apply_eq_one_iff [Nontrivial R] (f : α → α) (t : ℕ) (a b : α) :
    (stepMatrix R f ^ t) a b = 1 ↔ f^[t] a = b := by
  rw [stepMatrix_pow_apply]
  split_ifs with h <;> simp [h]

/-- Conjugating a step by an equivalence conjugates the powers of its transition matrix. -/
theorem stepMatrix_pow_conj {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) (f : α → α)
    (t : ℕ) (a b : α) :
    (stepMatrix R (fun x => e (f (e.symm x))) ^ t) (e a) (e b) = (stepMatrix R f ^ t) a b := by
  rw [stepMatrix_pow_apply, stepMatrix_pow_apply]
  have hiter : ∀ n, (fun x => e (f (e.symm x)))^[n] (e a) = e (f^[n] a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Equiv.symm_apply_apply]
  simp only [hiter, e.apply_eq_iff_eq]

omit [DecidableEq α] in
/-- A fixed point `b` of `f` is reached from `a` at all exactly when it is reached after as many
steps as the type has points: a shortest path to `b` repeats no point, and `b` absorbs the
remaining steps. -/
theorem iterate_card_eq_iff_exists {f : α → α} {a b : α} (hb : f b = b) :
    f^[Fintype.card α] a = b ↔ ∃ t, f^[t] a = b := by
  classical
  refine ⟨fun h => ⟨_, h⟩, fun h => ?_⟩
  have hmin := Nat.find_spec h
  have key : ∀ i j : ℕ, i < j → j ≤ Nat.find h → f^[i] a = f^[j] a → False := by
    intro i j hij hj heq
    have hshort : f^[Nat.find h - j + i] a = b := by
      rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
      exact hmin
    exact Nat.find_min h (by omega) hshort
  have hlt : Nat.find h < Fintype.card α := by
    by_contra hge
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Nat.find h + 1) => f^[i] a) (by simpa using Nat.lt_succ_of_le (not_lt.mp hge))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact key i j hlt (Nat.lt_succ_iff.mp j.isLt) heq
    · exact key j i hlt (Nat.lt_succ_iff.mp i.isLt) heq.symm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [hd, Nat.add_comm, Function.iterate_add_apply, hmin]
  exact Function.iterate_fixed hb d

end StepMatrix

section Extension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The multilinear extension of a matrix indexed by bit strings: the extension of its table in
the variables of the row, `Sum.inl`, and of the column, `Sum.inr`. -/
noncomputable def matrixExtension (M : Matrix (ι → Bool) (ι → Bool) R) : MvPolynomial (ι ⊕ ι) R :=
  multilinearExtension fun z : ι ⊕ ι → Bool => M (z ∘ Sum.inl) (z ∘ Sum.inr)

/-- The extension of a matrix at `(u, v)` is the sum of its entries weighted by the indicator
polynomials of the row at `u` and of the column at `v`. -/
theorem eval_matrixExtension (M : Matrix (ι → Bool) (ι → Bool) R) (u v : ι → R) :
    eval (Sum.elim u v) (matrixExtension M) =
      ∑ a, ∑ b, M a b * (eval u (indicatorPoly a) * eval v (indicatorPoly b)) := by
  rw [matrixExtension, eval_multilinearExtension_eq_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι ι Bool) _ _ fun z => ?_
  simp only [eval_indicatorPoly_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
  rfl

/-- The extension of the transition matrix of `f` sums, over all points `a`, the indicator of `a`
at `u` times the indicator of `f a` at `v`. -/
theorem eval_matrixExtension_stepMatrix (f : (ι → Bool) → (ι → Bool)) (u v : ι → R) :
    eval (Sum.elim u v) (matrixExtension (stepMatrix R f)) =
      ∑ a, eval u (indicatorPoly a) * eval v (indicatorPoly (f a)) := by
  rw [eval_matrixExtension]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [stepMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Reindexing a bit-indexed transition matrix along `e : ι ≃ Fin m`: the multilinear extension
of its row-major table at `Fin.append u v` equals `matrixExtension` at `(u ∘ e, v ∘ e)`. -/
theorem eval_multilinearExtension_stepMatrix_equiv {m : ℕ} (e : ι ≃ Fin m)
    (f : (ι → Bool) → (ι → Bool)) (u v : Fin m → R) :
    eval (Fin.append u v) (multilinearExtension fun x : Fin (m + m) → Bool =>
        stepMatrix R (fun a : Fin m → Bool => f (a ∘ e) ∘ e.symm)
          (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd m)) =
      eval (Sum.elim (u ∘ e) (v ∘ e)) (matrixExtension (stepMatrix R f)) := by
  let e₂ : ι ⊕ ι ≃ Fin (m + m) := (e.sumCongr e).trans finSumFinEquiv
  let g : (ι ⊕ ι → Bool) → R := fun z => stepMatrix R f (z ∘ Sum.inl) (z ∘ Sum.inr)
  have htable : (fun x : Fin (m + m) → Bool =>
        stepMatrix R (fun a : Fin m → Bool => f (a ∘ e) ∘ e.symm)
          (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd m)) =
      fun x => g (x ∘ e₂) := by
    funext x
    have h1 : (x ∘ e₂) ∘ Sum.inl = (x ∘ Fin.castAdd m) ∘ e := funext fun j => rfl
    have h2 : (x ∘ e₂) ∘ Sum.inr = (x ∘ Fin.natAdd m) ∘ e := funext fun j => rfl
    dsimp only [g]
    rw [h1, h2, stepMatrix_apply, stepMatrix_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · funext j
      simpa using congrFun h (e j)
    · funext i
      simpa using congrFun h (e.symm i)
  have hpt : Fin.append u v ∘ e₂ = Sum.elim (u ∘ e) (v ∘ e) := by
    funext j
    cases j with
    | inl i => exact Fin.append_left u v (e i)
    | inr i => exact Fin.append_right u v (e i)
  rw [htable, ← rename_multilinearExtension e₂ g, eval_rename, hpt]
  rfl

end Extension

/-- A step on bit strings given by local views. A view `L` fixes the bits `guard L` on its
support and rewrites them to `update L`; bits outside the support are kept. -/
structure LocalRule (ι Λ : Type*) where
  /-- The positions a view reads and rewrites. -/
  support : Λ → Finset ι
  /-- The bits a view requires on its support. -/
  guard : Λ → ι → Bool
  /-- The bits a view writes on its support. -/
  update : Λ → ι → Bool

namespace LocalRule

variable {ι Λ : Type*} [DecidableEq ι] (r : LocalRule ι Λ)

/-- A bit string matches a view when it has the required bits on the support. -/
def Matches (L : Λ) (a : ι → Bool) : Prop := ∀ j ∈ r.support L, a j = r.guard L j

instance (L : Λ) (a : ι → Bool) : Decidable (r.Matches L a) :=
  inferInstanceAs (Decidable (∀ j ∈ r.support L, a j = r.guard L j))

/-- Rewrite the support of a view and keep all other bits. -/
def apply (L : Λ) (a : ι → Bool) : ι → Bool :=
  fun j => if j ∈ r.support L then r.update L j else a j

variable [Fintype ι] {R : Type*} [CommRing R]

/-- The factor of one position in the extension of a view: literal factors of the required and
of the written bit on the support, and the equality factor elsewhere. -/
def factor (L : Λ) (u v : ι → R) (j : ι) : R :=
  if j ∈ r.support L then
    (if r.guard L j then u j else 1 - u j) * (if r.update L j then v j else 1 - v j)
  else u j * v j + (1 - u j) * (1 - v j)

/-- The bit strings matching one view contribute the product of its factors. -/
theorem sum_matches_eval_indicatorPoly (L : Λ) (u v : ι → R) :
    ∑ a : ι → Bool, (if r.Matches L a then
        eval u (indicatorPoly a) * eval v (indicatorPoly (r.apply L a)) else 0) =
      ∏ j, r.factor L u v j := by
  let h (j : ι) (b : Bool) : R :=
    if j ∈ r.support L then
      (if b = r.guard L j then (if b then u j else 1 - u j) *
        (if r.update L j then v j else 1 - v j) else 0)
    else (if b then u j else 1 - u j) * (if b then v j else 1 - v j)
  have hterm (a : ι → Bool) : (if r.Matches L a then
      eval u (indicatorPoly a) * eval v (indicatorPoly (r.apply L a)) else 0) =
      ∏ j, h j (a j) := by
    split_ifs with hm
    · rw [eval_indicatorPoly_apply, eval_indicatorPoly_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ r.support L
      · simp only [h, apply, hj, ↓reduceIte, hm j hj]
      · simp only [h, apply, hj, ↓reduceIte]
    · obtain ⟨j, hj, hne⟩ : ∃ j ∈ r.support L, a j ≠ r.guard L j := by
        simpa [Matches] using hm
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [h, hj, ↓reduceIte, hne])).symm
  have hsum (j : ι) : ∑ b : Bool, h j b = r.factor L u v j := by
    by_cases hj : j ∈ r.support L
    · cases hg : r.guard L j <;> simp [h, factor, hj, hg]
    · simp [h, factor, hj]
  simp_rw [hterm, ← hsum]
  exact (Finset.prod_univ_sum (fun _ => Finset.univ) fun j b => h j b).symm ▸ by
    rw [Fintype.piFinset_univ]

/-- **The factored extension of the transition matrix of a local rule.** If every bit string
matches exactly the view `view a`, and the step rewrites the support of that view, then the
extension of the transition matrix at `(u, v)` is the sum over the views of the products of their
factors. -/
theorem eval_matrixExtension_stepMatrix [Fintype Λ]
    {step : (ι → Bool) → (ι → Bool)} {view : (ι → Bool) → Λ}
    (hview : ∀ a L, r.Matches L a ↔ view a = L) (hstep : ∀ a, step a = r.apply (view a) a)
    (u v : ι → R) :
    eval (Sum.elim u v) (matrixExtension (stepMatrix R step)) = ∑ L, ∏ j, r.factor L u v j := by
  classical
  rw [GKR.eval_matrixExtension_stepMatrix]
  simp_rw [← r.sum_matches_eval_indicatorPoly]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hview, hstep a]
  rw [Finset.sum_ite_eq]
  simp

end LocalRule

end Cslib.Interactive.GKR
