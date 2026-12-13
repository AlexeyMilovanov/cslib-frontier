/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Threshold ranks of labeled matrices

The threshold rank of [OpenAI2026HamiltonianPermanent, Section 9.1] measures how much of `K^e` a
list of labeled suppliers supplies. A scalar matrix with labeled columns uses one supplier
per label, the span of the columns with that label. A *threshold rank*
(`Cslib.SubspaceExpr.ThresholdRank`) is a real function of labeled matrices with the properties
of [OpenAI2026HamiltonianPermanent, Lemma 9.1] used in the proof of Proposition 9.2: it depends
monotonically on the column span of each label, is invariant under isomorphisms of `K^e` and
unused ambient dimensions, adds on direct sums, has diminishing increments, and gives
unrestricted columns their ordinary rank.

The *quotient formula* (`Cslib.SubspaceExpr.ThresholdRank.rank_fromCols_one`): adjoining
unrestricted columns spanning the first coordinates `K^{e₁}` of `K^{e₁ ⊕ e₂}` gives rank
`|e₁| + r(B mod K^{e₁})`, as in the proof of [OpenAI2026HamiltonianPermanent, Proposition 9.2].

The rank laws are hypotheses. The dimension of the unrestricted span alone supplies a checked
example over any field. Realizing the laws by suppliers is a separate step of #8623.

## Main definitions

* `Cslib.SubspaceExpr.spanOf`, `Cslib.SubspaceExpr.ThresholdRank`.

## Main results

* `Cslib.SubspaceExpr.ThresholdRank.rank_fromBlocks` and
  `Cslib.SubspaceExpr.ThresholdRank.rank_fromRows_zero` follow from finite additivity.
* `Cslib.SubspaceExpr.ThresholdRank.rank_fromCols_one`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 9.1 and the
  proof of Proposition 9.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Module

namespace Cslib.SubspaceExpr

variable {K J : Type*}

section Span

variable [Semiring K]

/-- The span of the columns of `B` with label `j`. -/
@[expose] def spanOf {e σ : Type*} (lab : σ → Option J) (B : Matrix e σ K) (j : Option J) :
    Submodule K (e → K) :=
  Submodule.span K {x | ∃ s, lab s = j ∧ x = fun r => B r s}

theorem col_mem_spanOf {e σ : Type*} (lab : σ → Option J) (B : Matrix e σ K) (s : σ) :
    (fun r => B r s) ∈ spanOf lab B (lab s) :=
  Submodule.subset_span ⟨s, rfl, rfl⟩

theorem spanOf_le_iff {e σ : Type*} (lab : σ → Option J) (B : Matrix e σ K) (j : Option J)
    (W : Submodule K (e → K)) :
    spanOf lab B j ≤ W ↔ ∀ s, lab s = j → (fun r => B r s) ∈ W := by
  rw [spanOf, Submodule.span_le]
  constructor
  · intro h s hs
    exact h ⟨s, hs, rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩
    exact h s hs

theorem spanOf_fromCols {e σ₁ σ₂ : Type*} (lab₁ : σ₁ → Option J) (lab₂ : σ₂ → Option J)
    (B₁ : Matrix e σ₁ K) (B₂ : Matrix e σ₂ K) (j : Option J) :
    spanOf (Sum.elim lab₁ lab₂) (Matrix.fromCols B₁ B₂) j =
      spanOf lab₁ B₁ j ⊔ spanOf lab₂ B₂ j := by
  refine le_antisymm ((spanOf_le_iff _ _ _ _).mpr ?_) (sup_le ((spanOf_le_iff _ _ _ _).mpr ?_)
    ((spanOf_le_iff _ _ _ _).mpr ?_))
  · rintro (s | s) hs
    · simp only [Sum.elim_inl] at hs
      subst hs
      exact Submodule.mem_sup_left (by simpa [Matrix.fromCols] using col_mem_spanOf lab₁ B₁ s)
    · simp only [Sum.elim_inr] at hs
      subst hs
      exact Submodule.mem_sup_right (by simpa [Matrix.fromCols] using col_mem_spanOf lab₂ B₂ s)
  · intro s hs
    subst hs
    simpa [Matrix.fromCols] using
      col_mem_spanOf (Sum.elim lab₁ lab₂) (Matrix.fromCols B₁ B₂) (Sum.inl s)
  · intro s hs
    subst hs
    simpa [Matrix.fromCols] using
      col_mem_spanOf (Sum.elim lab₁ lab₂) (Matrix.fromCols B₁ B₂) (Sum.inr s)

end Span

variable [Field K]

-- mono-type: As in DimCalculus, the rank laws quantify over small finite indices.
/-- A *threshold rank* on labeled scalar matrices: the properties of the threshold rank of
[OpenAI2026HamiltonianPermanent, Lemma 9.1] used in the proof of Proposition 9.2. `none` is the
unrestricted label. -/
structure ThresholdRank (K J : Type*) [Field K] where
  /-- The threshold rank of a labeled matrix in its output space. -/
  rank : ∀ {e σ : Type} [Fintype e] [Fintype σ], (σ → Option J) → Matrix e σ K → ℝ
  /-- Monotone in the column span of each label (merging, permutations, enlargement). -/
  rank_mono : ∀ {e σ σ' : Type} [Fintype e] [Fintype σ] [Fintype σ'] (lab : σ → Option J)
    (B : Matrix e σ K) (lab' : σ' → Option J) (B' : Matrix e σ' K),
    (∀ j, spanOf lab B j ≤ spanOf lab' B' j) → rank lab B ≤ rank lab' B'
  /-- Invariant under relabeling the coordinates of the output space. -/
  rank_reindex : ∀ {e e' σ : Type} [Fintype e] [Fintype e'] [Fintype σ] (ρ : e' ≃ e)
    (lab : σ → Option J) (B : Matrix e σ K), rank lab (B.submatrix ρ id) = rank lab B
  /-- Invariant under isomorphisms of the output space. -/
  rank_mul : ∀ {e σ : Type} [Fintype e] [DecidableEq e] [Fintype σ] (G G' : Matrix e e K),
    G' * G = 1 → ∀ (lab : σ → Option J) (B : Matrix e σ K), rank lab (G * B) = rank lab B
  /-- Adds on finite direct sums. -/
  rank_blockDiagonal : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {e σ : ι → Type}
    [∀ i, Fintype (e i)] [∀ i, Fintype (σ i)] (lab : ∀ i, σ i → Option J)
    (B : ∀ i, Matrix (e i) (σ i) K),
    rank (fun x : Σ i, σ i => lab x.1 x.2) (Matrix.blockDiagonal' B) = ∑ i, rank (lab i) (B i)
  /-- Unrestricted columns have their ordinary rank. -/
  rank_none : ∀ {e σ : Type} [Fintype e] [Fintype σ] (lab : σ → Option J) (B : Matrix e σ K),
    (∀ s, lab s = none) → rank lab B = finrank K (spanOf lab B none)
  /-- Columns within the span of the unrestricted ones add nothing. -/
  rank_le_none : ∀ {e σ : Type} [Fintype e] [Fintype σ] (lab : σ → Option J) (B : Matrix e σ K),
    (∀ s, (fun r => B r s) ∈ spanOf lab B none) → rank lab B ≤ finrank K (spanOf lab B none)
  /-- **Diminishing increments**: adjoining columns gains less to a larger list. -/
  rank_submod : ∀ {e σ σ' τ : Type} [Fintype e] [Fintype σ] [Fintype σ'] [Fintype τ]
    (lab : σ → Option J) (B : Matrix e σ K) (lab' : σ' → Option J) (B' : Matrix e σ' K)
    (labC : τ → Option J) (C : Matrix e τ K), (∀ j, spanOf lab B j ≤ spanOf lab' B' j) →
    rank (Sum.elim lab' labC) (Matrix.fromCols B' C) - rank lab' B' ≤
      rank (Sum.elim lab labC) (Matrix.fromCols B C) - rank lab B

namespace ThresholdRank

variable (R : ThresholdRank K J)

-- mono-type: ThresholdRank.rank takes small finite indices.
theorem rank_eq_of_span {e σ σ' : Type} [Fintype e] [Fintype σ] [Fintype σ'] (lab : σ → Option J)
    (B : Matrix e σ K) (lab' : σ' → Option J) (B' : Matrix e σ' K)
    (h : ∀ j, spanOf lab B j = spanOf lab' B' j) : R.rank lab B = R.rank lab' B' :=
  le_antisymm (R.rank_mono _ _ _ _ fun j => (h j).le) (R.rank_mono _ _ _ _ fun j => (h j).ge)

-- mono-type: ThresholdRank.rank takes small finite indices.
/-- Additivity on two blocks follows by indexing the finite direct sum by `Bool`. -/
theorem rank_fromBlocks {e₁ e₂ σ₁ σ₂ : Type} [Fintype e₁] [Fintype e₂] [Fintype σ₁] [Fintype σ₂]
    (lab₁ : σ₁ → Option J) (lab₂ : σ₂ → Option J) (B₁ : Matrix e₁ σ₁ K) (B₂ : Matrix e₂ σ₂ K) :
    R.rank (Sum.elim lab₁ lab₂) (Matrix.fromBlocks B₁ 0 0 B₂) =
      R.rank lab₁ B₁ + R.rank lab₂ B₂ := by
  let e (b : Bool) := bif b then e₂ else e₁
  let σ (b : Bool) := bif b then σ₂ else σ₁
  let _ : ∀ b, Fintype (e b) := Bool.rec ‹Fintype e₁› ‹Fintype e₂›
  let _ : ∀ b, Fintype (σ b) := Bool.rec ‹Fintype σ₁› ‹Fintype σ₂›
  let lab : ∀ b, σ b → Option J := Bool.rec lab₁ lab₂
  let B : ∀ b, Matrix (e b) (σ b) K := Bool.rec B₁ B₂
  have h := R.rank_blockDiagonal lab B
  rw [Fintype.sum_bool, add_comm, ← R.rank_reindex (Equiv.sumEquivSigmaBool e₁ e₂)] at h
  refine Eq.trans (R.rank_eq_of_span _ _ _ _ ?_) h
  intro j
  apply le_antisymm <;> rw [spanOf_le_iff]
  · rintro (s | s) hs
    · exact Submodule.subset_span ⟨⟨false, s⟩, hs, by ext (_ | _) <;> rfl⟩
    · exact Submodule.subset_span ⟨⟨true, s⟩, hs, by ext (_ | _) <;> rfl⟩
  · rintro ⟨_ | _, s⟩ hs
    · exact Submodule.subset_span ⟨Sum.inl s, hs, by ext (_ | _) <;> rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr s, hs, by ext (_ | _) <;> rfl⟩

-- mono-type: ThresholdRank.rank takes small finite indices.
/-- A second block with no columns contributes zero, so adding zero rows preserves rank. -/
theorem rank_fromRows_zero {e e' σ : Type} [Fintype e] [Fintype e'] [Fintype σ]
    (lab : σ → Option J) (B : Matrix e σ K) :
    R.rank lab (Matrix.fromRows B (0 : Matrix e' σ K)) = R.rank lab B := by
  let emptyLab : Empty → Option J := Empty.elim
  have hempty {n : Type} (A : Matrix n Empty K) (j : Option J) : spanOf emptyLab A j = ⊥ :=
    eq_bot_iff.mpr ((spanOf_le_iff _ _ _ _).mpr fun s => s.elim)
  have h := R.rank_fromBlocks lab emptyLab B (0 : Matrix e' Empty K)
  rw [R.rank_none emptyLab _ (fun s => s.elim), hempty, finrank_bot, Nat.cast_zero, add_zero,
    ← Matrix.fromCols_fromRows_eq_fromBlocks] at h
  refine Eq.trans (R.rank_eq_of_span _ _ _ _ ?_) h
  intro j
  rw [spanOf_fromCols, hempty, sup_bot_eq]

-- mono-type: ThresholdRank.rank takes small finite indices.
/-- **Columns in the span of the unrestricted ones add nothing**, whatever their labels. -/
theorem rank_fromCols_of_mem_none {n σ τ : Type} [Fintype n] [Fintype σ] [Fintype τ]
    (labX : σ → Option J) (X : Matrix n σ K) (labD : τ → Option J) (D : Matrix n τ K)
    (hD : ∀ u, (fun r => D r u) ∈ spanOf labX X none) :
    R.rank (Sum.elim labX labD) (Matrix.fromCols X D) = R.rank labX X := by
  classical
  set Xn : Matrix n {k // (labX k).isNone} K := X.submatrix id Subtype.val
  set labN : {k // (labX k).isNone} → Option J := fun _ => none
  have hspanN : spanOf labN Xn none = spanOf labX X none := by
    refine le_antisymm ((spanOf_le_iff _ _ _ _).mpr fun k _ => ?_)
      ((spanOf_le_iff _ _ _ _).mpr fun k hk => ?_)
    · have := col_mem_spanOf labX X k.val
      rwa [Option.isNone_iff_eq_none.mp k.property] at this
    · exact col_mem_spanOf labN Xn ⟨k, Option.isNone_iff_eq_none.mpr hk⟩
  have hle : ∀ j, spanOf labN Xn j ≤ spanOf labX X j := by
    intro j
    rcases j with _ | j
    · exact hspanN.le
    · exact (spanOf_le_iff _ _ _ _).mpr fun k hk => absurd hk (by simp [labN])
  refine le_antisymm ?_ (R.rank_mono _ _ _ _ fun j => by
    rw [spanOf_fromCols]
    exact le_sup_left)
  have h1 := R.rank_submod labN Xn labX X labD D hle
  have hall : spanOf (Sum.elim labN labD) (Matrix.fromCols Xn D) none = spanOf labN Xn none := by
    rw [spanOf_fromCols]
    refine le_antisymm (sup_le le_rfl ((spanOf_le_iff _ _ _ _).mpr fun u _ => ?_)) le_sup_left
    rw [hspanN]
    exact hD u
  have h2 : R.rank (Sum.elim labN labD) (Matrix.fromCols Xn D) ≤ R.rank labN Xn := by
    calc R.rank (Sum.elim labN labD) (Matrix.fromCols Xn D)
        ≤ finrank K (spanOf (Sum.elim labN labD) (Matrix.fromCols Xn D) none) := by
          refine R.rank_le_none _ _ fun x => ?_
          rw [hall]
          rcases x with k | u
          · simpa [Matrix.fromCols] using col_mem_spanOf labN Xn k
          · rw [hspanN]
            simpa [Matrix.fromCols] using hD u
      _ = R.rank labN Xn := by rw [hall, R.rank_none _ _ fun _ => rfl]
  linarith

private theorem finrank_spanOf_one {e : Type} [Fintype e] [DecidableEq e] :
    finrank K (spanOf (fun _ : e => (none : Option J)) (1 : Matrix e e K) none) =
      Fintype.card e := by
  have : spanOf (fun _ : e => (none : Option J)) (1 : Matrix e e K) none = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x = ∑ i, x i • fun r => (1 : Matrix e e K) r i := by
      funext r
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (col_mem_spanOf _ _ i)
  rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]

-- mono-type: ThresholdRank.rank takes small finite indices.
/-- **The quotient formula** [OpenAI2026HamiltonianPermanent, proof of Proposition 9.2]: adjoining
unrestricted columns spanning the first coordinates `K^{e₁}` gives rank `|e₁| + r(B mod K^{e₁})`. -/
theorem rank_fromCols_one {e₁ e₂ σ : Type} [Fintype e₁] [DecidableEq e₁] [Fintype e₂] [Fintype σ]
    (lab : σ → Option J) (B : Matrix (e₁ ⊕ e₂) σ K) :
    R.rank (Sum.elim lab fun _ => none)
        (Matrix.fromCols B (Matrix.fromRows (1 : Matrix e₁ e₁ K) 0)) =
      Fintype.card e₁ + R.rank lab (B.submatrix Sum.inr id) := by
  set C : Matrix (e₁ ⊕ e₂) e₁ K := Matrix.fromRows 1 0
  set B' : Matrix (e₁ ⊕ e₂) σ K := Matrix.fromRows 0 (B.submatrix Sum.inr id)
  -- Copies of `C`, one for each column of `B`, with its label.
  set Cc : Matrix (e₁ ⊕ e₂) (σ × e₁) K := fun r p => C r p.2
  set labc : σ × e₁ → Option J := fun p => lab p.1
  have hCc : ∀ u, (fun r => Cc r u) ∈ spanOf (fun _ : e₁ => (none : Option J)) C none := fun u =>
    col_mem_spanOf (fun _ : e₁ => (none : Option J)) C u.2
  have red (X : Matrix (e₁ ⊕ e₂) σ K) :=
    R.rank_fromCols_of_mem_none (Sum.elim lab fun _ => none) (Matrix.fromCols X C)
      labc Cc (fun u => by
        rw [spanOf_fromCols]
        exact Submodule.mem_sup_right (hCc u))
  -- The top part of each column of `B` lies in the span of its copies of `C`.
  have htop : ∀ s, (fun r => B r s) - (fun r => B' r s) ∈ spanOf labc Cc (lab s) := by
    intro s
    have : (fun r => B r s) - (fun r => B' r s) = ∑ i, B (Sum.inl i) s • fun r => Cc r (s, i) := by
      funext r
      rcases r with r | r
      · simp [B', Cc, C, Matrix.fromRows_apply_inl, Matrix.one_apply, Finset.sum_apply]
      · simp [B', Cc, C, Matrix.fromRows_apply_inr, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (col_mem_spanOf labc Cc (s, i))
  have hspan (j : Option J) : spanOf lab B j ⊔ spanOf labc Cc j =
      spanOf lab B' j ⊔ spanOf labc Cc j := by
    have le (X Y : Matrix (e₁ ⊕ e₂) σ K)
        (hXY : ∀ s, (fun r => X r s) - (fun r => Y r s) ∈ spanOf labc Cc (lab s)) :
        spanOf lab X j ⊔ spanOf labc Cc j ≤ spanOf lab Y j ⊔ spanOf labc Cc j := by
      refine sup_le ((spanOf_le_iff _ _ _ _).mpr fun s hs => ?_) le_sup_right
      subst hs
      simpa using Submodule.add_mem_sup (col_mem_spanOf lab Y s) (hXY s)
    exact le_antisymm (le B B' htop) (le B' B fun s => by simpa using Submodule.neg_mem _ (htop s))
  rw [← red B]
  refine Eq.trans (R.rank_eq_of_span _ _ _ _ ?_) ((red B').trans ?_)
  · intro j
    simp only [spanOf_fromCols, sup_right_comm _ (spanOf _ C _) _, hspan]
  -- `[B' | C]` is block diagonal.
  have hblock : R.rank (Sum.elim lab fun _ => none) (Matrix.fromCols B' C) =
      R.rank (Sum.elim (fun _ : e₁ => (none : Option J)) lab)
        (Matrix.fromBlocks (1 : Matrix e₁ e₁ K) 0 0 (B.submatrix Sum.inr id)) := by
    refine R.rank_eq_of_span _ _ _ _ fun j => ?_
    rw [← Matrix.fromCols_fromRows_eq_fromBlocks, spanOf_fromCols, spanOf_fromCols, sup_comm]
  rw [hblock, R.rank_fromBlocks, R.rank_none _ _ fun _ => rfl, finrank_spanOf_one]

-- A concrete model: only unrestricted columns contribute. The example works over every field
-- and with any label set, independently of the supplier construction.
private theorem finrank_column_map {e e' σ : Type} (lab : σ → Option J)
    (B : Matrix e σ K) (B' : Matrix e' σ K) (f : (e → K) →ₗ[K] (e' → K))
    (hf : Function.Injective f) (h : ∀ s, f (fun i => B i s) = fun i => B' i s) :
    finrank K (spanOf lab B' none) = finrank K (spanOf lab B none) := by
  rw [(Submodule.equivMapOfInjective f hf (spanOf lab B none)).finrank_eq]
  apply congrArg (fun W : Submodule K (e' → K) => finrank K W)
  refine le_antisymm ((spanOf_le_iff _ _ _ _).mpr fun s hs => ?_) ?_
  · exact ⟨_, Submodule.subset_span ⟨s, hs, rfl⟩, h s⟩
  · rw [Submodule.map_le_iff_le_comap, spanOf_le_iff]
    intro s hs
    rw [Submodule.mem_comap, h]
    exact Submodule.subset_span ⟨s, hs, rfl⟩

private theorem finrank_spanOf_blockDiagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    {e σ : ι → Type} [∀ i, Finite (e i)] (lab : ∀ i, σ i → Option J)
    (B : ∀ i, Matrix (e i) (σ i) K) :
    finrank K (spanOf (fun x : Σ i, σ i => lab x.1 x.2) (Matrix.blockDiagonal' B) none) =
      ∑ i, finrank K (spanOf (lab i) (B i) none) := by
  let inst (i : ι) := Fintype.ofFinite (e i)
  let S i := spanOf (lab i) (B i) none
  let E := LinearEquiv.piCurry K (fun i (_ : e i) => K)
  let A := Matrix.blockDiagonal' B
  let W := spanOf (fun x : Σ i, σ i => lab x.1 x.2) A none
  have col (i : ι) (s : σ i) : E (fun r => A r ⟨i, s⟩) =
      Pi.single i (fun r => B i r s) := by
    funext j r
    by_cases h : j = i
    · subst j
      simp [E, A, Sigma.curry]
    · simp [E, A, Sigma.curry, Pi.single_eq_of_ne h, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  have eq : W.map E.toLinearMap = Submodule.pi Set.univ S := by
    rw [← Submodule.iSup_map_single]
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rw [Submodule.map_le_iff_le_comap, spanOf_le_iff]
      rintro ⟨i, s⟩ hs
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, col]
      refine Submodule.mem_iSup_of_mem i ?_
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨s, hs, rfl⟩)
    · rw [Submodule.map_le_iff_le_comap, spanOf_le_iff]
      intro s hs
      exact ⟨_, Submodule.subset_span ⟨⟨i, s⟩, hs, rfl⟩, col i s⟩
  let F : Submodule.pi Set.univ S ≃ₗ[K] ∀ i, S i :=
    { toFun := fun x i => ⟨x.val i, x.property i trivial⟩
      invFun := fun x => ⟨fun i => x i, fun i _ => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← E.finrank_map_eq W, eq, F.finrank_eq, Module.finrank_pi_fintype]

private noncomputable example : ThresholdRank K J where
  rank lab B := finrank K (spanOf lab B none)
  rank_mono _ _ _ _ h := Nat.cast_le.mpr (Submodule.finrank_mono (h none))
  rank_reindex ρ lab B := by
    let F := (LinearEquiv.piCongrLeft K (fun _ => K) ρ).symm
    exact congrArg (Nat.cast : ℕ → ℝ) (finrank_column_map lab B _ F.toLinearMap
      F.injective (fun _ => rfl))
  rank_mul G G' h lab B := by
    have hinj : Function.LeftInverse G'.mulVecLin G.mulVecLin := by
      intro x
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, one_mulVec]
    exact congrArg (Nat.cast : ℕ → ℝ) (finrank_column_map lab B _ G.mulVecLin
      hinj.injective (fun _ => rfl))
  rank_blockDiagonal lab B := by rw [finrank_spanOf_blockDiagonal, Nat.cast_sum]
  rank_none _ _ _ := rfl
  rank_le_none _ _ _ := le_rfl
  rank_submod lab B lab' B' labC C h := by
    rw [spanOf_fromCols, spanOf_fromCols]
    set Z := spanOf labC C none
    have hle := Submodule.finrank_mono (inf_le_inf_right Z (h none))
    have hx := (spanOf lab B none).finrank_sup_add_finrank_inf_eq Z
    have hy := (spanOf lab' B' none).finrank_sup_add_finrank_inf_eq Z
    rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
    norm_cast
    omega

end ThresholdRank

end Cslib.SubspaceExpr
