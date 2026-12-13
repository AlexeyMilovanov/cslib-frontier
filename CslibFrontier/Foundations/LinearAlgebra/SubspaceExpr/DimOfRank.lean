/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Rank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Universal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel

/-!
# The dimension of a subspace expression from a threshold rank

This step toward [OpenAI2026HamiltonianPermanent, Proposition 9.2] under #8623 assumes an
abstract `ThresholdRank K J`. Realizing its laws by supplier ranks remains a separate step
under #8623. Given this rank `r`, the dimension of an
expression `T = {P v : Q v = 0}` is `dim_* T = r(P; Q) - r(Q)`
(`Cslib.SubspaceExpr.ThresholdRank.dim`). By the quotient formula it is `|e|` minus the gain of
adjoining unrestricted columns spanning the output coordinates,
so it is nonnegative, grows with the
column spans of the inputs, and grows when constraint rows are dropped. It adds on direct sums and
satisfies the rank–nullity identity.

## Main definitions

* `Cslib.SubspaceExpr.ThresholdRank.dim`.

* `Cslib.SubspaceExpr.ThresholdRank.toDimCalculus` packages the dimension laws.

## Main results

* `dim_nonneg` and `dim_mono` give nonnegativity and monotonicity under universal inclusion.
* `dim_dsum` and `dim_kernel` give additivity and rank–nullity.
* `dim_of_isEmpty_constraints` evaluates expressions with no constraint rows.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Proposition 9.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Module

namespace Cslib.SubspaceExpr

variable {K : Type*} {J : Type*} [Field K]

namespace ThresholdRank

variable (R : ThresholdRank K J)

-- mono-type: ThresholdRank.rank takes small finite indices.
/-- The dimension of `{P v : Q v = 0}` for labeled inputs. -/
@[expose] noncomputable def dimOf {e γ σ : Type} [Fintype e] [Fintype γ] [Fintype σ]
    (lab : σ → Option J) (P : Matrix e σ K) (Q : Matrix γ σ K) : ℝ :=
  R.rank lab (Matrix.fromRows P Q) - R.rank lab Q

/-- **The dimension of an expression**: `dim_* T = r(P; Q) - r(Q)`. -/
@[expose] noncomputable def dim {e : Type} [Fintype e] (T : PPExpr K J e) : ℝ :=
  R.dimOf T.lab T.P T.Q

/-- The gain of adjoining unrestricted columns spanning the first output coordinates. -/
private noncomputable def gain {e γ σ : Type} [Fintype e] [DecidableEq e] [Fintype γ]
    [Fintype σ] (lab : σ → Option J) (B : Matrix (e ⊕ γ) σ K) : ℝ :=
  R.rank (Sum.elim lab fun _ => (none : Option J))
      (Matrix.fromCols B (Matrix.fromRows (1 : Matrix e e K) 0)) - R.rank lab B

private theorem dimOf_eq_card_sub_gain {e γ σ : Type} [Fintype e] [DecidableEq e] [Fintype γ]
    [Fintype σ] (lab : σ → Option J) (P : Matrix e σ K) (Q : Matrix γ σ K) :
    R.dimOf lab P Q = Fintype.card e - R.gain lab (Matrix.fromRows P Q) := by
  rw [dimOf, gain, R.rank_fromCols_one, show (fromRows P Q).submatrix Sum.inr id = Q from rfl]
  abel

private theorem rank_empty {e σ : Type} [Fintype e] [Fintype σ] [IsEmpty σ] (lab : σ → Option J)
    (B : Matrix e σ K) : R.rank lab B = 0 := by
  rw [R.rank_none _ _ (fun s => isEmptyElim s)]
  have h : spanOf lab B none = ⊥ :=
    eq_bot_iff.mpr ((spanOf_le_iff _ _ _ _).mpr fun s _ => isEmptyElim s)
  rw [h, finrank_bot, Nat.cast_zero]

private theorem rank_of_isEmpty_rows {e σ : Type} [Fintype e] [IsEmpty e] [Fintype σ]
    (lab : σ → Option J) (B : Matrix e σ K) : R.rank lab B = 0 := by
  rw [R.rank_eq_of_span lab B (fun x : Empty => x.elim) (0 : Matrix e Empty K) fun j => ?_]
  · exact R.rank_empty _ _
  · exact Subsingleton.elim _ _

/-- Without constraint rows the dimension is just the rank of the output matrix. -/
theorem dim_of_isEmpty_constraints {e : Type} [Fintype e] (T : PPExpr K J e) [IsEmpty T.γ] :
    R.dim T = R.rank T.lab T.P := by
  rw [dim, dimOf, R.rank_of_isEmpty_rows T.lab T.Q, sub_zero,
    show T.Q = 0 from Subsingleton.elim _ _, R.rank_fromRows_zero]

/-- The gain is at most the dimension of the adjoined span. -/
private theorem gain_le {e γ σ : Type} [Fintype e] [DecidableEq e] [Fintype γ] [Fintype σ]
    (lab : σ → Option J) (B : Matrix (e ⊕ γ) σ K) : R.gain lab B ≤ Fintype.card e := by
  have h := R.rank_submod (fun x : Empty => (none : Option J)) (0 : Matrix (e ⊕ γ) Empty K) lab B
    (fun _ => (none : Option J)) (Matrix.fromRows (1 : Matrix e e K) 0)
    (fun j => (spanOf_le_iff _ _ _ _).mpr fun s _ => s.elim)
  rw [R.rank_fromCols_one (fun _ : Empty => none) (0 : Matrix (e ⊕ γ) Empty K),
    R.rank_empty (σ := Empty), R.rank_empty (σ := Empty), add_zero, sub_zero] at h
  exact h

theorem dim_nonneg {e : Type} [Fintype e] (T : PPExpr K J e) : 0 ≤ R.dim T := by
  classical
  rw [dim, R.dimOf_eq_card_sub_gain]
  exact sub_nonneg.mpr (R.gain_le _ _)

/-- **More inputs, more dimension**: the gain decreases as the column spans grow. -/
private theorem gain_anti {e γ σ σ' : Type} [Fintype e] [DecidableEq e] [Fintype γ] [Fintype σ]
    [Fintype σ'] (lab : σ → Option J) (B : Matrix (e ⊕ γ) σ K) (lab' : σ' → Option J)
    (B' : Matrix (e ⊕ γ) σ' K) (h : ∀ j, spanOf lab B j ≤ spanOf lab' B' j) :
    R.gain lab' B' ≤ R.gain lab B :=
  R.rank_submod lab B lab' B' _ _ h

theorem dim_dsum {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → Type} [∀ i, Fintype (e i)]
    (T : ∀ i, PPExpr K J (e i)) : R.dim (PPExpr.dsum T) = ∑ i, R.dim (T i) := by
  have hP : (Matrix.fromRows (PPExpr.dsum T).P (PPExpr.dsum T).Q).submatrix
      (Equiv.sigmaSumDistrib e fun i => (T i).γ) id =
      Matrix.blockDiagonal' fun i => Matrix.fromRows (T i).P (T i).Q := by
    ext ⟨i, r⟩ ⟨i', x⟩
    rcases r with r | r <;> simp [Matrix.blockDiagonal'_apply, PPExpr.dsum]
  simp only [dim, dimOf, sum_sub_distrib]
  rw [← R.rank_reindex (Equiv.sigmaSumDistrib e fun i => (T i).γ), hP]
  rw [R.rank_blockDiagonal (fun i => (T i).lab), R.rank_blockDiagonal (fun i => (T i).lab)]

/-- Appending rows that are combinations of the existing rows does not change the rank. -/
private theorem rank_fromRows_mul_self {n m σ : Type} [Fintype n] [Fintype m] [Fintype σ]
    (lab : σ → Option J) (M : Matrix n σ K) (A : Matrix m n K) :
    R.rank lab (Matrix.fromRows M (A * M)) = R.rank lab M := by
  classical
  let G (B : Matrix m n K) : Matrix (n ⊕ m) (n ⊕ m) K := fromBlocks 1 0 B 1
  have inv : G (-A) * G A = 1 := by simp [G, fromBlocks_multiply]
  simpa [G, fromBlocks_mul_fromRows, R.rank_fromRows_zero] using
    R.rank_mul _ _ inv lab (fromRows M (0 : Matrix m σ K))

/-- Appending a linear combination of either block leaves their joint rank unchanged. -/
private theorem rank_append {e γ m σ : Type} [Fintype e] [Fintype γ] [Fintype m] [Fintype σ]
    (lab : σ → Option J) (P : Matrix e σ K) (Q : Matrix γ σ K) (A : Matrix m e K)
    (B : Matrix m γ K) :
    R.rank lab (fromRows P (fromRows Q (A * P + B * Q))) = R.rank lab (fromRows P Q) := by
  have h := R.rank_fromRows_mul_self lab (fromRows P Q) (fromCols A B)
  rw [fromCols_mul_fromRows] at h
  rw [← h, ← R.rank_reindex (Equiv.sumAssoc e γ m).symm]
  congr 1
  ext (r | r | r) s <;> rfl

theorem dim_kernel {e m : Type} [Fintype e] [Fintype m] (A : Matrix m e K) (T : PPExpr K J e) :
    R.dim T = R.dim (T.image A) + R.dim (T.kerInf A) := by
  classical
  simp only [dim, dimOf, PPExpr.image, PPExpr.kerInf]
  have happ := R.rank_append T.lab T.P T.Q A 0
  rw [Matrix.zero_mul, add_zero] at happ
  rw [happ]
  have : R.rank T.lab (Matrix.fromRows T.Q (A * T.P)) =
      R.rank T.lab (Matrix.fromRows (A * T.P) T.Q) := by
    rw [← R.rank_reindex (Equiv.sumComm T.γ m) T.lab (Matrix.fromRows (A * T.P) T.Q)]
    congr 1
    ext r s
    rcases r with r | r <;> rfl
  rw [this]
  abel

/-- Adding combinations of the constraint rows to the output rows does not change the rank. -/
private theorem rank_fromRows_add_mul {e γ σ : Type} [Fintype e] [Fintype γ] [Fintype σ]
    (lab : σ → Option J) (P : Matrix e σ K) (Q : Matrix γ σ K) (Jm : Matrix e γ K) :
    R.rank lab (Matrix.fromRows (P + Jm * Q) Q) = R.rank lab (Matrix.fromRows P Q) := by
  classical
  let G (B : Matrix e γ K) : Matrix (e ⊕ γ) (e ⊕ γ) K := fromBlocks 1 B 0 1
  have inv : G (-Jm) * G Jm = 1 := by simp [G, fromBlocks_multiply]
  simpa [G, fromBlocks_mul_fromRows] using R.rank_mul _ _ inv lab (fromRows P Q)

/-- **Dropping constraint rows can only increase dimension**
[OpenAI2026HamiltonianPermanent, proof of Proposition 9.2]. -/
private theorem dimOf_fromRows_le {e γ₁ γ₂ σ : Type}
    [Fintype e] [Fintype γ₁] [Fintype γ₂] [Fintype σ]
    (lab : σ → Option J) (P : Matrix e σ K) (Q₁ : Matrix γ₁ σ K) (Q₂ : Matrix γ₂ σ K) :
    R.dimOf lab P (Matrix.fromRows Q₁ Q₂) ≤ R.dimOf lab P Q₁ := by
  classical
  -- Unrestricted inputs on the dropped axes.
  set lab' : σ ⊕ γ₂ → Option J := Sum.elim lab fun _ => none
  set P' : Matrix e (σ ⊕ γ₂) K := Matrix.fromCols P 0
  set Q' : Matrix (γ₁ ⊕ γ₂) (σ ⊕ γ₂) K :=
    Matrix.fromRows (Matrix.fromCols Q₁ 0) (Matrix.fromCols Q₂ 1)
  have h1 : R.dimOf lab P (Matrix.fromRows Q₁ Q₂) ≤ R.dimOf lab' P' Q' := by
    rw [R.dimOf_eq_card_sub_gain, R.dimOf_eq_card_sub_gain]
    have hcols : Matrix.fromRows P' Q' = Matrix.fromCols (Matrix.fromRows P (Matrix.fromRows Q₁ Q₂))
        (Matrix.fromRows 0 (Matrix.fromRows 0 1)) := by
      ext r c
      rcases r with r | r | r <;> rcases c with c | c <;> simp [P', Q']
    have := R.gain_anti lab (Matrix.fromRows P (Matrix.fromRows Q₁ Q₂)) lab'
      (Matrix.fromRows P' Q') fun j => by
        rw [hcols, spanOf_fromCols]
        exact le_sup_left
    exact sub_le_sub_left this _
  have h2 : R.dimOf lab' P' Q' = R.dimOf lab P Q₁ := by
    set ρ : γ₂ ⊕ (e ⊕ γ₁) ≃ e ⊕ (γ₁ ⊕ γ₂) :=
      (Equiv.sumComm γ₂ (e ⊕ γ₁)).trans (Equiv.sumAssoc e γ₁ γ₂)
    have hA : (Matrix.fromRows P' Q').submatrix ρ id =
        Matrix.fromCols (Matrix.fromRows Q₂ (Matrix.fromRows P Q₁)) (Matrix.fromRows 1 0) := by
      ext r c
      rcases r with r | r | r <;> rcases c with c | c <;> simp [ρ, P', Q', Matrix.one_apply]
    have hB : Q'.submatrix (Equiv.sumComm γ₂ γ₁) id =
        Matrix.fromCols (Matrix.fromRows Q₂ Q₁) (Matrix.fromRows 1 0) := by
      ext r c
      rcases r with r | r <;> rcases c with c | c <;> simp [Q', Matrix.one_apply]
    rw [dimOf, dimOf, ← R.rank_reindex ρ, hA, R.rank_fromCols_one,
      ← R.rank_reindex (Equiv.sumComm γ₂ γ₁), hB, R.rank_fromCols_one]
    exact add_sub_add_left_eq_sub _ _ _
  exact h1.trans_eq h2

/-- **Columns in the spans of their label or of the unrestricted columns**: the gain of `B'` is at
most that of `B` when every column of `B` lies in the span of the columns of `B'` with its label
or with the unrestricted label. -/
private theorem gain_le_of_mem {e γ σ σ' : Type} [Fintype e] [DecidableEq e] [Fintype γ] [Fintype σ]
    [Fintype σ'] (lab : σ → Option J) (B : Matrix (e ⊕ γ) σ K) (lab' : σ' → Option J)
    (B' : Matrix (e ⊕ γ) σ' K)
    (h : ∀ i, (fun r => B r i) ∈ spanOf lab' B' (lab i) ⊔ spanOf lab' B' none) :
    R.gain lab' B' ≤ R.gain lab B := by
  classical
  -- Copies of the unrestricted columns of `B'`, one for each column of `B`, with its label.
  set Dc : Matrix (e ⊕ γ) (σ × {k // (lab' k).isNone}) K := fun r p => B' r p.2.val
  set labD : σ × {k // (lab' k).isNone} → Option J := fun p => lab p.1
  have hDnone : ∀ p, (fun r => Dc r p) ∈ spanOf lab' B' none := fun p => by
    have := col_mem_spanOf lab' B' p.2.val
    rwa [Option.isNone_iff_eq_none.mp p.2.property] at this
  have hW : R.gain (Sum.elim lab' labD) (Matrix.fromCols B' Dc) = R.gain lab' B' := by
    rw [gain, gain, R.rank_fromCols_of_mem_none lab' B' labD Dc hDnone]
    congr 1
    set C : Matrix (e ⊕ γ) e K := Matrix.fromRows 1 0
    have hreorder : R.rank (Sum.elim (Sum.elim lab' labD) fun _ => (none : Option J))
        (Matrix.fromCols (Matrix.fromCols B' Dc) C) =
        R.rank (Sum.elim (Sum.elim lab' fun _ => (none : Option J)) labD)
          (Matrix.fromCols (Matrix.fromCols B' C) Dc) := by
      refine R.rank_eq_of_span _ _ _ _ fun j => ?_
      simp only [spanOf_fromCols]
      rw [sup_right_comm]
    rw [hreorder, R.rank_fromCols_of_mem_none _ _ labD Dc fun p => by
      rw [spanOf_fromCols]; exact Submodule.mem_sup_left (hDnone p)]
  rw [← hW]
  refine R.gain_anti lab B (Sum.elim lab' labD) (Matrix.fromCols B' Dc) fun j => ?_
  refine (spanOf_le_iff _ _ _ _).mpr fun i hi => ?_
  subst hi
  rw [spanOf_fromCols]
  have hD : spanOf lab' B' none ≤ spanOf labD Dc (lab i) := by
    refine (spanOf_le_iff _ _ _ _).mpr fun k hk => ?_
    have : (fun r => B' r k) = fun r => Dc r (i, ⟨k, Option.isNone_iff_eq_none.mpr hk⟩) := rfl
    rw [this]
    exact col_mem_spanOf labD Dc (i, ⟨k, Option.isNone_iff_eq_none.mpr hk⟩)
  exact sup_le_sup_left hD _ (h i)

/-- An abstract threshold rank gives monotonicity under universal inclusion. -/
theorem dim_mono {e : Type} [Fintype e] {T T' : PPExpr K J e} (h : T.Le T') :
    R.dim T ≤ R.dim T' := by
  classical
  obtain ⟨A, Jm, J', hA, hP, hQ⟩ := h.exists_factor
  -- Replace `P` by `P' A` and append the redundant constraints `Q' A = J' Q`.
  have h1 : R.dim T = R.dimOf T.lab (T'.P * A) (Matrix.fromRows T.Q (T'.Q * A)) := by
    have happ := R.rank_append T.lab (T.P + Jm * T.Q) T.Q 0 J'
    rw [Matrix.zero_mul, zero_add] at happ
    rw [dim, dimOf, dimOf, hP, hQ, happ, R.rank_fromRows_mul_self, R.rank_fromRows_add_mul]
  -- Drop the old constraints.
  have h2 : R.dimOf T.lab (T'.P * A) (Matrix.fromRows T.Q (T'.Q * A)) ≤
      R.dimOf T.lab (T'.P * A) (T'.Q * A) := by
    have hre : R.dimOf T.lab (T'.P * A) (Matrix.fromRows T.Q (T'.Q * A)) =
        R.dimOf T.lab (T'.P * A) (Matrix.fromRows (T'.Q * A) T.Q) := by
      rw [dimOf, dimOf]
      congr 1
      · rw [← R.rank_reindex (Equiv.sumCongr (Equiv.refl e) (Equiv.sumComm T'.γ T.γ))]
        congr 1
        ext r s
        rcases r with r | r | r <;> rfl
      · rw [← R.rank_reindex (Equiv.sumComm T'.γ T.γ)]
        congr 1
        ext r s
        rcases r with r | r <;> rfl
    rw [hre]
    exact R.dimOf_fromRows_le _ _ _ _
  -- The inputs of `T` are combinations of inputs of `T'` with the same or no label.
  have h3 : R.dimOf T.lab (T'.P * A) (T'.Q * A) ≤ R.dim T' := by
    rw [R.dimOf_eq_card_sub_gain, dim, R.dimOf_eq_card_sub_gain]
    rw [← Matrix.fromRows_mul]
    have := R.gain_le_of_mem T.lab (Matrix.fromRows T'.P T'.Q * A) T'.lab
      (Matrix.fromRows T'.P T'.Q) fun i => by
        have hcol : (fun r => (Matrix.fromRows T'.P T'.Q * A) r i) =
            ∑ k, A k i • fun r => Matrix.fromRows T'.P T'.Q r k := by
          funext r; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
        rw [hcol]
        refine Submodule.sum_mem _ fun k _ => ?_
        by_cases hk : A k i = 0
        · rw [hk, zero_smul]
          exact zero_mem _
        · rcases hA k i hk with h0 | h0
          · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
              (h0 ▸ col_mem_spanOf T'.lab _ k))
          · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
              (h0 ▸ col_mem_spanOf T'.lab _ k))
    exact sub_le_sub_left this _
  exact h1.trans_le (h2.trans h3)

/-- Conditional step toward [OpenAI2026HamiltonianPermanent, Proposition 9.2] for #8623.
This assumes `ThresholdRank K J`. Its construction from suppliers remains separate. -/
@[expose] noncomputable def toDimCalculus : DimCalculus K J where
  dim T := R.dim T
  dim_nonneg T := R.dim_nonneg T
  dim_mono h := R.dim_mono h
  dim_dsum T := R.dim_dsum T
  dim_kernel A T := R.dim_kernel A T

end ThresholdRank

end Cslib.SubspaceExpr
