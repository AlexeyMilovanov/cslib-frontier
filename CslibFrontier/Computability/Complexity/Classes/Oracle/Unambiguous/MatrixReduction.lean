/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.MatrixPaths
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.MatrixScale
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Foundations.Combinatorics.GroupSurvival
import Mathlib.Tactic.Positivity

/-!
# Removing one quantifier by restricting a matrix

An oracle word reads an encoded matrix entry or returns false outside the encoding.
Substituting these queries into a family of trees preserves its depth bound. The matrix
restriction estimate and the group survival bound give a common choice of hidden entries
and retained rows for which each existential test has a shallow decision tree.

## Main results

* `exists_matrix_reduction` removes one existential quantifier while retaining at least
  half the expected number of rows in each prescribed group.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset DecisionTree

variable {P A K α : Type*}

/-- Read an encoded matrix as a Boolean oracle, returning false outside the encoding.
For a word with multiple preimages, use one fixed preimage. -/
@[expose] noncomputable def writeMatrix (f : P → List Bool) (x : P → Bool) : List Bool → Bool :=
  Function.extend f x fun _ => false

@[simp] theorem writeMatrix_apply {f : P → List Bool} (hf : Function.Injective f)
    (x : P → Bool) (p : P) : writeMatrix f x (f p) = x p :=
  hf.extend_apply x _ p

variable [DecidableEq A] {W : A → Type*}

/-- Each oracle query is simulated by at most one query to a matrix entry. -/
private theorem exists_matrixTest_of_written_trees [Finite (Σ a, W a)]
    (f : (Σ a, W a) → List Bool) (u : α → DecisionTree (List Bool) Bool) (b pol : Bool)
    {m : ℕ} (hd : ∀ i, (u i).depth ≤ m) :
    ∃ F : Finset (Term W), (∀ t ∈ F, #t.pos + #t.neg ≤ m) ∧
      (∀ t ∈ F, Disjoint t.pos t.neg) ∧ ∀ X D,
        ((∃ i, (u i).eval (writeMatrix f (matrixBits pol X D)) = b) ↔
          matrixTest F X D = true) := by
  classical
  let read := Function.extend f (fun p => node p (leaf false) (leaf true)) (fun _ => leaf false)
  have hread (w) : (read w).depth ≤ 1 := by
    rw [show read w = _ from Function.extend_def _ _ _ _]
    split <;> simp
  have heval (x) : (fun w => (read w).eval x) = writeMatrix f x := by
    funext w
    simp only [read, writeMatrix, Function.extend_def]
    split <;> simp
  have hsub (i) : ((u i).substitute read).depth ≤ m :=
    ((u i).depth_substitute_le read).trans
      (((u i).weightedDepth_le_depth_mul hread).trans (by simpa using hd i))
  simpa only [eval_substitute, heval] using
    exists_matrixTest_of_or_trees (fun i => (u i).substitute read) b pol hsub

/-- On one common matrix restriction, every test asking whether some suffix gives
answer `b` has a tree of depth at most `m` in the surviving row bits. Each prescribed
group retains at least half the expected number of rows. The suffix type may be infinite,
and the output labels `g` may identify rows. -/
theorem exists_matrix_reduction [Fintype A] [∀ a, Fintype (W a)] [∀ a, Nonempty (W a)]
    (f : (Σ a, W a) → List Bool) (g : A → List Bool) (I : Finset (List Bool))
    (ts : List Bool → α → DecisionTree (List Bool) Bool) (b pol : Bool)
    (J : Finset K) (group : K → Finset A) {m : ℕ} (hm : 4 ≤ m)
    (hA : Fintype.card A ≤ 2 ^ m) (hI : #I ≤ 2 ^ (2 * m))
    (hsmall : ∑ a, (Fintype.card (W a) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 10)⁻¹)
    (hd : ∀ i ∈ I, ∀ z, (ts i z).depth ≤ m) (hne : ∀ j ∈ J, (group j).Nonempty)
    (hmargin : (1 / 2 : ℝ) ^ m + (∑ j ∈ J, 4 / (((m : ℝ) ^ 60)⁻¹ * #(group j))) < 1) :
    ∃ (X : ∀ a, W a) (S : Finset A) (u : List Bool → DecisionTree (List Bool) Bool),
      (∀ j ∈ J, ((m : ℝ) ^ 60)⁻¹ * #(group j) / 2 ≤ (#(S ∩ group j) : ℝ)) ∧
      ∀ i ∈ I, (u i).depth ≤ m ∧ ∀ y : List Bool → Bool,
        ((u i).eval y = true ↔ ∃ z, (ts i z).eval
          (writeMatrix f (matrixBits pol X (S.filter fun a => y (g a)))) = b) := by
  classical
  choose! tests hw hc he using fun i hi =>
    exists_matrixTest_of_written_trees f (ts i) b pol (hd i hi)
  let p := ((m : ℝ) ^ 60)⁻¹
  have hm0 : 0 < m := by omega
  have hp0 : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hm0))
  let G (j : ℕ) (X : ∀ a, W a) (S : Finset A) := j = 0 ∨
    ∀ i ∈ I, ∃ t : DecisionTree A Bool, t.depth ≤ m ∧
      t.Computes (fun x => matrixTest (tests i) X (S.filter fun a => x a))
  have hstep : ∀ j < 1, ∀ R ⊆ (univ : Finset A),
      (∑ X, bernProb R p (fun S => G j X R ∧ ¬ G (j + 1) X S)) ≤
        Fintype.card (∀ a, W a) * (1 / 2 : ℝ) ^ m := by
    intro j hj R _
    have hR := R.card_le_univ.trans hA
    have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide) _
    have h := sum_bernProb_matrixTest_no_tree_lt I tests R hm hR hI
      (fun i hi t ht => (hw i hi t ht).trans hm2) hc hsmall
    have hj0 : j = 0 := by omega
    simpa [G, hj0, p] using h.le
  obtain ⟨X, S, _, hgood, hsize⟩ := exists_good_of_group_bounds univ G 1 hp0 hp1
    (fun _ => Or.inl rfl) hstep J group (fun j hj => ⟨subset_univ _, hne j hj⟩)
    (by simpa [p] using hmargin)
  have : Nonempty (DecisionTree A Bool) := ⟨leaf false⟩
  choose! trees hdepth htree using hgood.resolve_left one_ne_zero
  refine ⟨X, S, fun i => (trees i).mapQueries g, by simpa [p] using hsize, ?_⟩
  intro i hi
  refine ⟨by simpa using hdepth i hi, fun y => ?_⟩
  rw [eval_mapQueries, htree i hi (y ∘ g)]
  exact (he i hi X _).symm

end Cslib.Complexity.HiddenValues
