/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import CslibFrontier.Init

/-!
# Sibling-clean De Morgan formulas and the truncated Subbotovskaya drop lemma

This module develops the combinatorial formula-cleaning layer for the Komargodski–Raz adaptive
shrinkage correlation bound [KomargodskiRaz2013] on negation-normal-form De Morgan formulas
(`DMFormula`):

1. **Single-variable restriction (`DMFormula.restrictSimplify`):** bottom-up substitution of one
   variable with constant propagation, eliminating every leaf labelled by the restricted variable.
2. **Computable sibling cleaning (`DMFormula.IsSiblingClean`, `DMFormula.siblingClean`):**
   bottom-up elimination of constant children and redundant sibling-literal occurrences
   (`v ∧ G(v) ↦ v ∧ G(1)` and dual `v ∨ G(v) ↦ v ∨ G(0)`), preserving evaluation while never
   increasing `leafSize` or any variable's occurrence count.
3. **Pointwise truncated Subbotovskaya drop lemma (`DMFormula.min_drop_false_add_true_ge`):**
   for every sibling-clean formula `F : DMFormula m` with `2 ≤ F.leafSize` and every variable `v`,
   `min (L - L(F ↾ v=0)) (2 * occ v F) + min (L - L(F ↾ v=1)) (2 * occ v F) ≥ 3 * occ v F`
   [Subbotovskaya1961].

## Main definitions

* `Cslib.Circuits.Formula.Hastad.DMFormula.restrictSimplify`: single-variable restriction with
  constant propagation.
* `Cslib.Circuits.Formula.Hastad.DMFormula.IsSiblingClean`: inductive cleanliness predicate on
  `DMFormula`.
* `Cslib.Circuits.Formula.Hastad.DMFormula.siblingClean`: computable sibling-variable cleaner on
  `DMFormula`.

## Main results

* `Cslib.Circuits.Formula.Hastad.DMFormula.leafSize_restrictSimplify_add_occ_le`: restricting `v`
  drops `leafSize` by at least `occ v`.
* `Cslib.Circuits.Formula.Hastad.DMFormula.min_drop_false_add_true_ge`: pointwise truncated
  Subbotovskaya drop bound on sibling-clean De Morgan formulas [Subbotovskaya1961].

## Implementation notes

* `IsSiblingClean` is defined as an inductive `Prop` predicate rather than a recursive 6-conjunct
  proposition so callers pattern-match directly on the constructors without positional projection
  chains.
* `siblingClean` is implemented through a private invariant-carrying recursion `siblingCleanAux`
  terminating lexicographically on `(F.leafSize, F.nodeSize)`, because simplifying a sibling
  literal strictly decreases `leafSize` while descending into children preserves `leafSize` and
  strictly decreases `nodeSize`.
* Internal binary-gate helpers parameterize over `isOr : Bool` (`mkGate`, `cleanMkGate`) to share
  the dual `and`/`or` proofs without duplication.

## References

* [KomargodskiRaz2013]
* [Subbotovskaya1961]
-/

public section

namespace Cslib.Circuits.Formula.Hastad.DMFormula

open Cslib.BitString Finset Function

variable {m : ℕ}

/-! ### Single-variable restriction -/

/-- Restrict a single variable `v` to `val` and propagate constants bottom-up. -/
@[expose] def restrictSimplify (F : DMFormula m) (v : Fin m) (val : Bool) : DMFormula m :=
  match F with
  | const c => const c
  | lit i neg => if i = v then const (val != neg) else lit i neg
  | and A B =>
      match A.restrictSimplify v val, B.restrictSimplify v val with
      | const false, _ => const false
      | const true, B' => B'
      | _, const false => const false
      | A', const true => A'
      | A', B' => and A' B'
  | or A B =>
      match A.restrictSimplify v val, B.restrictSimplify v val with
      | const true, _ => const true
      | const false, B' => B'
      | _, const true => const true
      | A', const false => A'
      | A', B' => or A' B'

private theorem restrictSimplify_and (A B : DMFormula m) (v : Fin m) (val : Bool) :
    (and A B).restrictSimplify v val =
      mkAndConst (A.restrictSimplify v val) (B.restrictSimplify v val) := by
  dsimp only [restrictSimplify, mkAndConst]
  cases A.restrictSimplify v val with
  | const c => cases c <;> rfl
  | lit _ _ | and _ _ | or _ _ =>
    cases B.restrictSimplify v val with
    | const d => cases d <;> rfl
    | lit _ _ | and _ _ | or _ _ => rfl

private theorem restrictSimplify_or (A B : DMFormula m) (v : Fin m) (val : Bool) :
    (or A B).restrictSimplify v val =
      mkOrConst (A.restrictSimplify v val) (B.restrictSimplify v val) := by
  dsimp only [restrictSimplify, mkOrConst]
  cases A.restrictSimplify v val with
  | const c => cases c <;> rfl
  | lit _ _ | and _ _ | or _ _ =>
    cases B.restrictSimplify v val with
    | const d => cases d <;> rfl
    | lit _ _ | and _ _ | or _ _ => rfl

/-- Evaluating `F.restrictSimplify v val` at `x` equals evaluating `F` at `update x v val`. -/
@[simp] theorem eval_restrictSimplify (F : DMFormula m) (v : Fin m) (val : Bool)
    (x : BitString m) :
    (F.restrictSimplify v val).eval x = F.eval (Function.update x v val) := by
  induction F with
  | const c => simp [restrictSimplify]
  | lit i pos =>
    simp only [restrictSimplify]
    split_ifs with h
    · subst h
      simp
    · simp [Function.update_of_ne h]
  | and A B ihA ihB =>
    simp only [restrictSimplify_and, eval_mkAndConst, eval_and, ihA, ihB]
  | or A B ihA ihB =>
    simp only [restrictSimplify_or, eval_mkOrConst, eval_or, ihA, ihB]

/-- Restricting `v` removes every leaf labelled by `v`, decreasing `leafSize` by at least
`occ v`. -/
theorem leafSize_restrictSimplify_add_occ_le (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).leafSize + F.occ v ≤ F.leafSize := by
  induction F with
  | const _ => simp [restrictSimplify]
  | lit i pos =>
    simp only [restrictSimplify, occ_lit, leafSize_lit]
    split_ifs <;> simp
  | and A B ihA ihB =>
    have hmk := leafSize_mkAndConst_le (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_and, occ_and, leafSize_and]
    omega
  | or A B ihA ihB =>
    have hmk := leafSize_mkOrConst_le (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_or, occ_or, leafSize_or]
    omega

/-- Restricting `v` never increases `leafSize`. -/
theorem leafSize_restrictSimplify_le (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).leafSize ≤ F.leafSize := by
  have := leafSize_restrictSimplify_add_occ_le F v val
  omega

/-- Restricting `v` eliminates all occurrences of `v`. -/
@[simp] theorem occ_restrictSimplify_self (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).occ v = 0 := by
  induction F with
  | const _ => rfl
  | lit i pos =>
    simp only [restrictSimplify]
    split_ifs with h
    · rfl
    · simp [occ_lit, h]
  | and A B ihA ihB =>
    have hmk := occ_mkAndConst_le v (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_and]
    omega
  | or A B ihA ihB =>
    have hmk := occ_mkOrConst_le v (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_or]
    omega

/-- Restricting `v` never increases the occurrence count of any variable `w`. -/
theorem occ_restrictSimplify_le (F : DMFormula m) (v w : Fin m) (val : Bool) :
    (F.restrictSimplify v val).occ w ≤ F.occ w := by
  induction F with
  | const _ => simp [restrictSimplify]
  | lit i pos =>
    simp only [restrictSimplify]
    split_ifs <;> simp [occ_lit]
  | and A B ihA ihB =>
    have hmk := occ_mkAndConst_le w (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_and, occ_and]
    omega
  | or A B ihA ihB =>
    have hmk := occ_mkOrConst_le w (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_or, occ_or]
    omega

/-! ### Sibling cleanliness and computable sibling cleaning -/

/-- A node-count measure used only for lexicographic termination of `siblingClean`. -/
private def nodeSize : DMFormula m → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and A B => 1 + A.nodeSize + B.nodeSize
  | or A B => 1 + A.nodeSize + B.nodeSize

/-- An NNF formula is *sibling-clean* when no internal gate has a constant child and whenever one
child of an internal gate is a literal `lit v p`, variable `v` does not occur in the sibling. -/
inductive IsSiblingClean : DMFormula m → Prop
  | const (c : Bool) : IsSiblingClean (const c)
  | lit (i : Fin m) (neg : Bool) : IsSiblingClean (lit i neg)
  | and {A B : DMFormula m}
      (left : A.IsSiblingClean) (right : B.IsSiblingClean)
      (left_ne_const : ∀ c, A ≠ const c) (right_ne_const : ∀ c, B ≠ const c)
      (right_occ_eq_zero : ∀ v p, A = lit v p → B.occ v = 0)
      (left_occ_eq_zero : ∀ v p, B = lit v p → A.occ v = 0) :
      IsSiblingClean (and A B)
  | or {A B : DMFormula m}
      (left : A.IsSiblingClean) (right : B.IsSiblingClean)
      (left_ne_const : ∀ c, A ≠ const c) (right_ne_const : ∀ c, B ≠ const c)
      (right_occ_eq_zero : ∀ v p, A = lit v p → B.occ v = 0)
      (left_occ_eq_zero : ∀ v p, B = lit v p → A.occ v = 0) :
      IsSiblingClean (or A B)

/-- Non-constant sibling-clean formulas have at least one literal leaf. -/
theorem one_le_leafSize_of_isSiblingClean {F : DMFormula m}
    (hc : F.IsSiblingClean) (hnc : ∀ c, F ≠ const c) : 1 ≤ F.leafSize := by
  cases hc with
  | const c => exact (hnc c rfl).elim
  | lit _ _ => simp
  | and hA _ hncA _ _ _ =>
    have := one_le_leafSize_of_isSiblingClean hA hncA
    simp only [leafSize_and]
    omega
  | or hA _ hncA _ _ _ =>
    have := one_le_leafSize_of_isSiblingClean hA hncA
    simp only [leafSize_or]
    omega

/-- Named cleanliness fields extracted from an internal binary gate (`and` or `or`). -/
private structure GateClean (A B : DMFormula m) : Prop where
  left : A.IsSiblingClean
  right : B.IsSiblingClean
  left_ne_const : ∀ c, A ≠ const c
  right_ne_const : ∀ c, B ≠ const c
  right_occ_eq_zero : ∀ v p, A = lit v p → B.occ v = 0
  left_occ_eq_zero : ∀ v p, B = lit v p → A.occ v = 0

private abbrev mkGate (isOr : Bool) (A B : DMFormula m) : DMFormula m :=
  if isOr then or A B else and A B

private abbrev cleanMkGate (isOr : Bool) (A B : DMFormula m) : DMFormula m :=
  if isOr then mkOrConst A B else mkAndConst A B

private theorem gateClean_of_mkGate {isOr : Bool} {A B : DMFormula m}
    (hc : (mkGate isOr A B).IsSiblingClean) : GateClean A B := by
  cases isOr
  · cases hc with
    | and hA hB hncA hncB hdA hdB => exact ⟨hA, hB, hncA, hncB, hdA, hdB⟩
  · cases hc with
    | or hA hB hncA hncB hdA hdB => exact ⟨hA, hB, hncA, hncB, hdA, hdB⟩

private theorem leafSize_mkGate (isOr : Bool) (A B : DMFormula m) :
    (mkGate isOr A B).leafSize = A.leafSize + B.leafSize := by
  cases isOr <;> simp [mkGate]

private theorem occ_mkGate (isOr : Bool) (v : Fin m) (A B : DMFormula m) :
    (mkGate isOr A B).occ v = A.occ v + B.occ v := by
  cases isOr <;> rfl

private theorem eval_mkGate_comm (isOr : Bool) (A B : DMFormula m) (x : BitString m) :
    (mkGate isOr A B).eval x = (mkGate isOr B A).eval x := by
  cases isOr
  · simp [mkGate, Bool.and_comm]
  · simp [mkGate, Bool.or_comm]

private theorem two_le_leafSize_of_gate_isSiblingClean {isOr : Bool} {A B : DMFormula m}
    (hc : (mkGate isOr A B).IsSiblingClean) : 2 ≤ (mkGate isOr A B).leafSize := by
  have hg := gateClean_of_mkGate hc
  have hA := one_le_leafSize_of_isSiblingClean hg.left hg.left_ne_const
  have hB := one_le_leafSize_of_isSiblingClean hg.right hg.right_ne_const
  rw [leafSize_mkGate]
  omega

private theorem two_le_leafSize_of_isSiblingClean {G : DMFormula m}
    (hc : G.IsSiblingClean) (hnc : ∀ c, G ≠ const c) (hnl : ∀ u p, G ≠ lit u p) :
    2 ≤ G.leafSize := by
  cases G with
  | const c => exact (hnc c rfl).elim
  | lit u p => exact (hnl u p rfl).elim
  | and C D => exact two_le_leafSize_of_gate_isSiblingClean (isOr := false) hc
  | or C D => exact two_le_leafSize_of_gate_isSiblingClean (isOr := true) hc

private theorem eval_gate_lit_restrictSimplify (isOr : Bool) (v : Fin m) (p : Bool)
    (B : DMFormula m) (x : BitString m) :
    (mkGate isOr (lit v p) (B.restrictSimplify v (p == isOr))).eval x =
      (mkGate isOr (lit v p) B).eval x := by
  by_cases h : x v = (p == isOr)
  · have hupd : Function.update x v (p == isOr) = x := by
      funext i
      by_cases hi : i = v
      · subst hi
        simp [h]
      · simp [Function.update_of_ne hi]
    cases isOr
    · simp only [mkGate, Bool.false_eq_true, ↓reduceIte, eval_and, eval_restrictSimplify, hupd]
    · simp only [mkGate, ↓reduceIte, eval_or, eval_restrictSimplify, hupd]
  · cases isOr <;> cases hx : x v <;> cases p <;> simp_all [mkGate]

private theorem occ_eq_zero_symm_lit {v u : Fin m} {p q : Bool} (h : (lit u q).occ v = 0) :
    (lit v p).occ u = 0 := by
  simp only [occ_lit] at h ⊢
  by_cases huv : v = u
  · subst huv
    simp at h
  · simp [huv]

private structure CleanRes (F : DMFormula m) where
  val : DMFormula m
  leaf_le : val.leafSize ≤ F.leafSize
  eval_eq : ∀ x, val.eval x = F.eval x
  occ_le : ∀ v, val.occ v ≤ F.occ v
  clean : val.IsSiblingClean

section CleanResConstructors

variable (isOr : Bool) {A B : DMFormula m}

private def CleanRes.of_gate_annih_left (rA : CleanRes A) (hA : rA.val = const isOr) :
    CleanRes (mkGate isOr A B) where
  val := const isOr
  leaf_le := by simp
  eval_eq x := by cases isOr <;> simp [mkGate, ← rA.eval_eq, hA]
  occ_le _ := Nat.zero_le _
  clean := .const isOr

private def CleanRes.of_gate_id_left (rA : CleanRes A) (rB : CleanRes B)
    (hA : rA.val = const (!isOr)) : CleanRes (mkGate isOr A B) where
  val := rB.val
  leaf_le := by
    have := rB.leaf_le
    rw [leafSize_mkGate]
    omega
  eval_eq x := by cases isOr <;> simp [mkGate, ← rA.eval_eq, ← rB.eval_eq, hA]
  occ_le v := by
    have := rB.occ_le v
    rw [occ_mkGate]
    omega
  clean := rB.clean

private def CleanRes.of_gate_annih_right (rB : CleanRes B) (hB : rB.val = const isOr) :
    CleanRes (mkGate isOr A B) where
  val := const isOr
  leaf_le := by simp
  eval_eq x := by cases isOr <;> simp [mkGate, ← rB.eval_eq, hB]
  occ_le _ := Nat.zero_le _
  clean := .const isOr

private def CleanRes.of_gate_id_right (rA : CleanRes A) (rB : CleanRes B)
    (hB : rB.val = const (!isOr)) : CleanRes (mkGate isOr A B) where
  val := rA.val
  leaf_le := by
    have := rA.leaf_le
    rw [leafSize_mkGate]
    omega
  eval_eq x := by cases isOr <;> simp [mkGate, ← rA.eval_eq, ← rB.eval_eq, hB]
  occ_le v := by
    have := rA.occ_le v
    rw [occ_mkGate]
    omega
  clean := rA.clean

private def CleanRes.of_gate_clean (rA : CleanRes A) (rB : CleanRes B)
    (hncA : ∀ c, rA.val ≠ const c) (hncB : ∀ c, rB.val ≠ const c)
    (hdA : ∀ v p, rA.val = lit v p → rB.val.occ v = 0)
    (hdB : ∀ v p, rB.val = lit v p → rA.val.occ v = 0) : CleanRes (mkGate isOr A B) where
  val := mkGate isOr rA.val rB.val
  leaf_le := by
    have := rA.leaf_le
    have := rB.leaf_le
    rw [leafSize_mkGate, leafSize_mkGate]
    omega
  eval_eq x := by cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq]
  occ_le v := by
    have := rA.occ_le v
    have := rB.occ_le v
    rw [occ_mkGate, occ_mkGate]
    omega
  clean := by
    cases isOr
    · exact .and rA.clean rB.clean hncA hncB hdA hdB
    · exact .or rA.clean rB.clean hncA hncB hdA hdB

private def CleanRes.lift_gate_left_lit (rA : CleanRes A) (rB : CleanRes B)
    {v : Fin m} {p : Bool} (hA : rA.val = lit v p)
    (rR : CleanRes (mkGate isOr (lit v p) (rB.val.restrictSimplify v (p == isOr)))) :
    CleanRes (mkGate isOr A B) where
  val := rR.val
  leaf_le := by
    have h1 := rR.leaf_le
    have h2 := leafSize_restrictSimplify_le rB.val v (p == isOr)
    have h3 := rA.leaf_le
    have h4 := rB.leaf_le
    rw [hA] at h3
    simp only [leafSize_mkGate] at h1 ⊢
    omega
  eval_eq x := by
    rw [rR.eval_eq x, eval_gate_lit_restrictSimplify, ← hA]
    cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq]
  occ_le w := by
    have h1 := rR.occ_le w
    have h2 := occ_restrictSimplify_le rB.val v w (p == isOr)
    have h3 := rA.occ_le w
    have h4 := rB.occ_le w
    rw [hA] at h3
    simp only [occ_mkGate] at h1 ⊢
    omega
  clean := rR.clean

private def CleanRes.lift_gate_right_lit (rA : CleanRes A) (rB : CleanRes B)
    {v : Fin m} {p : Bool} (hB : rB.val = lit v p)
    (rR : CleanRes (mkGate isOr (rA.val.restrictSimplify v (p == isOr)) (lit v p))) :
    CleanRes (mkGate isOr A B) where
  val := rR.val
  leaf_le := by
    have h1 := rR.leaf_le
    have h2 := leafSize_restrictSimplify_le rA.val v (p == isOr)
    have h3 := rA.leaf_le
    have h4 := rB.leaf_le
    rw [hB] at h4
    simp only [leafSize_mkGate] at h1 ⊢
    omega
  eval_eq x := by
    rw [rR.eval_eq x, eval_mkGate_comm, eval_gate_lit_restrictSimplify, eval_mkGate_comm, ← hB]
    cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq]
  occ_le w := by
    have h1 := rR.occ_le w
    have h2 := occ_restrictSimplify_le rA.val v w (p == isOr)
    have h3 := rA.occ_le w
    have h4 := rB.occ_le w
    rw [hB] at h4
    simp only [occ_mkGate] at h1 ⊢
    omega
  clean := rR.clean

private def CleanRes.combineNonConst (rA : CleanRes A) (rB : CleanRes B)
    (hncA : ∀ c, rA.val ≠ const c) (hncB : ∀ c, rB.val ≠ const c)
    (rec : ∀ G : DMFormula m, G.leafSize < (mkGate isOr A B).leafSize → CleanRes G) :
    CleanRes (mkGate isOr A B) :=
  match hA : rA.val with
  | const c => (hncA c hA).elim
  | lit v p =>
    -- Left child is a literal: simplify `v` out of `rB.val` if it occurs there.
    if hv : 0 < rB.val.occ v then
      have hdec : (mkGate isOr (lit v p) (rB.val.restrictSimplify v (p == isOr))).leafSize <
          (mkGate isOr A B).leafSize := by
        have := leafSize_restrictSimplify_add_occ_le rB.val v (p == isOr)
        have h1 := rA.leaf_le
        have h2 := rB.leaf_le
        rw [hA] at h1
        simp only [leafSize_mkGate, leafSize_lit] at h1 ⊢
        omega
      CleanRes.lift_gate_left_lit isOr rA rB hA (rec _ hdec)
    else
      have hB0 : rB.val.occ v = 0 := by omega
      CleanRes.of_gate_clean isOr rA rB hncA hncB
        (fun w _ h => by
          rw [hA] at h
          cases h
          exact hB0)
        (fun u q h => by
          rw [hA]
          exact occ_eq_zero_symm_lit (h ▸ hB0))
  | and _ _ | or _ _ =>
    match hB : rB.val with
    | const c => (hncB c hB).elim
    | lit v p =>
      -- Right child is a literal: simplify `v` out of `rA.val` if it occurs there.
      if hv : 0 < rA.val.occ v then
        have hdec : (mkGate isOr (rA.val.restrictSimplify v (p == isOr)) (lit v p)).leafSize <
            (mkGate isOr A B).leafSize := by
          have := leafSize_restrictSimplify_add_occ_le rA.val v (p == isOr)
          have h1 := rA.leaf_le
          have h2 := rB.leaf_le
          rw [hB] at h2
          simp only [leafSize_mkGate, leafSize_lit] at h2 ⊢
          omega
        CleanRes.lift_gate_right_lit isOr rA rB hB (rec _ hdec)
      else
        have hA0 : rA.val.occ v = 0 := by omega
        CleanRes.of_gate_clean isOr rA rB hncA hncB
          (fun _ _ h => by
            rw [hA] at h
            cases h)
          (fun w _ h => by
            rw [hB] at h
            cases h
            exact hA0)
    | and _ _ | or _ _ =>
      CleanRes.of_gate_clean isOr rA rB hncA hncB
        (fun _ _ h => by
          rw [hA] at h
          cases h)
        (fun _ _ h => by
          rw [hB] at h
          cases h)

private def CleanRes.combineGate (rA : CleanRes A) (rB : CleanRes B)
    (rec : ∀ G : DMFormula m, G.leafSize < (mkGate isOr A B).leafSize → CleanRes G) :
    CleanRes (mkGate isOr A B) :=
  match hA : rA.val with
  | const c =>
    if hc : c = isOr then CleanRes.of_gate_annih_left isOr rA (hc ▸ hA)
    else CleanRes.of_gate_id_left isOr rA rB (by cases c <;> cases isOr <;> simp_all)
  | lit _ _ | and _ _ | or _ _ =>
    have hncA : ∀ c, rA.val ≠ const c := fun _ hc => by
      rw [hA] at hc
      cases hc
    match hB : rB.val with
    | const c =>
      if hc : c = isOr then CleanRes.of_gate_annih_right isOr rB (hc ▸ hB)
      else CleanRes.of_gate_id_right isOr rA rB (by cases c <;> cases isOr <;> simp_all)
    | lit _ _ | and _ _ | or _ _ =>
      have hncB : ∀ c, rB.val ≠ const c := fun _ hc => by
        rw [hB] at hc
        cases hc
      CleanRes.combineNonConst isOr rA rB hncA hncB rec

end CleanResConstructors

private theorem lex_lt_of_le_lt {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ ≤ a₂) (h2 : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) := by
  rcases h1.lt_or_eq with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ h2

/-- Bundled computable sibling-variable cleaner carrying its invariants across recursion on
`(F.leafSize, F.nodeSize)`. -/
private def siblingCleanAux (F : DMFormula m) : CleanRes F :=
  match F with
  | const c => ⟨const c, le_rfl, fun _ => rfl, fun _ => le_rfl, .const c⟩
  | lit i pos => ⟨lit i pos, le_rfl, fun _ => rfl, fun _ => le_rfl, .lit i pos⟩
  | and A B =>
    CleanRes.combineGate false (siblingCleanAux A) (siblingCleanAux B)
      (fun G _ => siblingCleanAux G)
  | or A B =>
    CleanRes.combineGate true (siblingCleanAux A) (siblingCleanAux B)
      (fun G _ => siblingCleanAux G)
termination_by (F.leafSize, F.nodeSize)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ ‹_›
    | exact lex_lt_of_le_lt
        (by
          simp only [leafSize_and]
          omega)
        (by
          simp only [nodeSize]
          omega)
    | exact lex_lt_of_le_lt
        (by
          simp only [leafSize_or]
          omega)
        (by
          simp only [nodeSize]
          omega)

/-- Computable sibling-variable cleaner on `DMFormula m`: removes all internal constants and
simplifies sibling-literal occurrences `v ∧ G(v) ↦ v ∧ G(1)` and `v ∨ G(v) ↦ v ∨ G(0)`. -/
def siblingClean (F : DMFormula m) : DMFormula m :=
  (siblingCleanAux F).val

/-- `siblingClean` never increases leaf size. -/
theorem leafSize_siblingClean_le (F : DMFormula m) : F.siblingClean.leafSize ≤ F.leafSize :=
  (siblingCleanAux F).leaf_le

/-- `siblingClean` preserves semantic evaluation on every input. -/
@[simp] theorem eval_siblingClean (F : DMFormula m) (x : BitString m) :
    F.siblingClean.eval x = F.eval x :=
  (siblingCleanAux F).eval_eq x

/-- `siblingClean` never increases any variable's occurrence count. -/
theorem occ_siblingClean_le (F : DMFormula m) (v : Fin m) : F.siblingClean.occ v ≤ F.occ v :=
  (siblingCleanAux F).occ_le v

/-- The output of `siblingClean` is always sibling-clean. -/
theorem isSiblingClean_siblingClean (F : DMFormula m) : F.siblingClean.IsSiblingClean :=
  (siblingCleanAux F).clean

/-! ### Pointwise truncated Subbotovskaya drop lemma -/

private theorem leafSize_cleanMkAnd_comm (A B : DMFormula m) :
    (mkAndConst A B).leafSize = (mkAndConst B A).leafSize := by
  cases A with
  | const c =>
    cases c <;> cases B with
    | const d => cases d <;> rfl
    | lit _ _ | and _ _ | or _ _ => rfl
  | lit _ _ | and _ _ | or _ _ =>
    cases B with
    | const d => cases d <;> rfl
    | lit _ _ | and _ _ | or _ _ => simp [mkAndConst, Nat.add_comm]

private theorem leafSize_cleanMkOr_comm (A B : DMFormula m) :
    (mkOrConst A B).leafSize = (mkOrConst B A).leafSize := by
  cases A with
  | const c =>
    cases c <;> cases B with
    | const d => cases d <;> rfl
    | lit _ _ | and _ _ | or _ _ => rfl
  | lit _ _ | and _ _ | or _ _ =>
    cases B with
    | const d => cases d <;> rfl
    | lit _ _ | and _ _ | or _ _ => simp [mkOrConst, Nat.add_comm]

private theorem leafSize_cleanMkGate_comm (isOr : Bool) (A B : DMFormula m) :
    (cleanMkGate isOr A B).leafSize = (cleanMkGate isOr B A).leafSize := by
  cases isOr
  · exact leafSize_cleanMkAnd_comm A B
  · exact leafSize_cleanMkOr_comm A B

private theorem drop_cleanMkGate_ge (isOr : Bool) (A B : DMFormula m) (v : Fin m) (b : Bool) :
    (mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v b).leafSize ≥
      (A.leafSize - (A.restrictSimplify v b).leafSize) +
      (B.leafSize - (B.restrictSimplify v b).leafSize) := by
  have hmk : ((mkGate isOr A B).restrictSimplify v b).leafSize ≤
      (A.restrictSimplify v b).leafSize + (B.restrictSimplify v b).leafSize := by
    cases isOr
    · simpa only [mkGate, Bool.false_eq_true, ↓reduceIte, restrictSimplify_and] using
        leafSize_mkAndConst_le (A.restrictSimplify v b) (B.restrictSimplify v b)
    · simpa only [mkGate, ↓reduceIte, restrictSimplify_or] using
        leafSize_mkOrConst_le (A.restrictSimplify v b) (B.restrictSimplify v b)
  have hA := leafSize_restrictSimplify_le A v b
  have hB := leafSize_restrictSimplify_le B v b
  rw [leafSize_mkGate]
  omega

private theorem min_drop_gate_lit_left (isOr : Bool) {B : DMFormula m} {i : Fin m} {p : Bool}
    (hB1 : 1 ≤ B.leafSize) (hBo : B.occ i = 0) :
    3 * (mkGate isOr (lit i p) B).occ i ≤
      min ((mkGate isOr (lit i p) B).leafSize -
            ((mkGate isOr (lit i p) B).restrictSimplify i false).leafSize)
          (2 * (mkGate isOr (lit i p) B).occ i) +
      min ((mkGate isOr (lit i p) B).leafSize -
            ((mkGate isOr (lit i p) B).restrictSimplify i true).leafSize)
          (2 * (mkGate isOr (lit i p) B).occ i) := by
  have hocc : (mkGate isOr (lit i p) B).occ i = 1 := by
    rw [occ_mkGate]
    simp [hBo]
  have hB0 := leafSize_restrictSimplify_le B i false
  have hB1' := leafSize_restrictSimplify_le B i true
  have hl : ∀ b : Bool, ((mkGate isOr (lit i p) B).restrictSimplify i b).leafSize =
      (cleanMkGate isOr (const (b != p)) (B.restrictSimplify i b)).leafSize := by
    intro b
    cases isOr
    · simp [mkGate, cleanMkGate, restrictSimplify_and, restrictSimplify]
    · simp [mkGate, cleanMkGate, restrictSimplify_or, restrictSimplify]
  rw [hocc, hl false, hl true, leafSize_mkGate, leafSize_lit]
  cases isOr
  · cases p <;> simp [cleanMkGate, mkAndConst] <;> omega
  · cases p <;> simp [cleanMkGate, mkOrConst] <;> omega

private theorem min_drop_gate_lit_right (isOr : Bool) {A : DMFormula m} {j : Fin m} {q : Bool}
    (hA1 : 1 ≤ A.leafSize) (hAo : A.occ j = 0) :
    3 * (mkGate isOr A (lit j q)).occ j ≤
      min ((mkGate isOr A (lit j q)).leafSize -
            ((mkGate isOr A (lit j q)).restrictSimplify j false).leafSize)
          (2 * (mkGate isOr A (lit j q)).occ j) +
      min ((mkGate isOr A (lit j q)).leafSize -
            ((mkGate isOr A (lit j q)).restrictSimplify j true).leafSize)
          (2 * (mkGate isOr A (lit j q)).occ j) := by
  have hL : (mkGate isOr A (lit j q)).leafSize = (mkGate isOr (lit j q) A).leafSize := by
    simp only [leafSize_mkGate, Nat.add_comm]
  have hO : (mkGate isOr A (lit j q)).occ j = (mkGate isOr (lit j q) A).occ j := by
    simp only [occ_mkGate, Nat.add_comm]
  have hR : ∀ b : Bool, ((mkGate isOr A (lit j q)).restrictSimplify j b).leafSize =
      ((mkGate isOr (lit j q) A).restrictSimplify j b).leafSize := by
    intro b
    cases isOr
    · simp only [mkGate, Bool.false_eq_true, ↓reduceIte, restrictSimplify_and]
      exact leafSize_cleanMkGate_comm false _ _
    · simp only [mkGate, ↓reduceIte, restrictSimplify_or]
      exact leafSize_cleanMkGate_comm true _ _
  rw [hL, hO, hR false, hR true]
  exact min_drop_gate_lit_left isOr hA1 hAo

private theorem min_drop_combine {dF0 dF1 dA0 dA1 dB0 dB1 oA oB : ℕ}
    (hd0 : dA0 + dB0 ≤ dF0) (hd1 : dA1 + dB1 ≤ dF1)
    (hA : 3 * oA ≤ min dA0 (2 * oA) + min dA1 (2 * oA))
    (hB : 3 * oB ≤ min dB0 (2 * oB) + min dB1 (2 * oB)) :
    3 * (oA + oB) ≤ min dF0 (2 * (oA + oB)) + min dF1 (2 * (oA + oB)) := by
  omega

private theorem min_drop_mono {dF0 dF1 dB0 dB1 o : ℕ}
    (hd0 : dB0 ≤ dF0) (hd1 : dB1 ≤ dF1)
    (hB : 3 * o ≤ min dB0 (2 * o) + min dB1 (2 * o)) :
    3 * o ≤ min dF0 (2 * o) + min dF1 (2 * o) := by
  omega

private theorem min_drop_gate_step (isOr : Bool) {A B : DMFormula m} (v : Fin m)
    (hc : (mkGate isOr A B).IsSiblingClean)
    (ihA : A.IsSiblingClean → 2 ≤ A.leafSize → 3 * A.occ v ≤
      min (A.leafSize - (A.restrictSimplify v false).leafSize) (2 * A.occ v) +
      min (A.leafSize - (A.restrictSimplify v true).leafSize) (2 * A.occ v))
    (ihB : B.IsSiblingClean → 2 ≤ B.leafSize → 3 * B.occ v ≤
      min (B.leafSize - (B.restrictSimplify v false).leafSize) (2 * B.occ v) +
      min (B.leafSize - (B.restrictSimplify v true).leafSize) (2 * B.occ v)) :
    3 * (mkGate isOr A B).occ v ≤
      min ((mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v false).leafSize)
          (2 * (mkGate isOr A B).occ v) +
      min ((mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v true).leafSize)
          (2 * (mkGate isOr A B).occ v) := by
  have hg := gateClean_of_mkGate hc
  have hA1 := one_le_leafSize_of_isSiblingClean hg.left hg.left_ne_const
  have hB1 := one_le_leafSize_of_isSiblingClean hg.right hg.right_ne_const
  have hdF0 := drop_cleanMkGate_ge isOr A B v false
  have hdF1 := drop_cleanMkGate_ge isOr A B v true
  cases A with
  | const c => exact (hg.left_ne_const c rfl).elim
  | lit i p =>
    -- Left child is a literal: either it matches `v` (annihilation) or only `B` can contain `v`.
    by_cases hiv : i = v
    · subst hiv
      exact min_drop_gate_lit_left isOr hB1 (hg.right_occ_eq_zero i p rfl)
    · have hocc : (mkGate isOr (lit i p) B).occ v = B.occ v := by
        rw [occ_mkGate]
        simp [hiv]
      cases B with
      | const c => exact (hg.right_ne_const c rfl).elim
      | lit j q =>
        by_cases hjv : j = v
        · subst hjv
          exact min_drop_gate_lit_right isOr hA1 (hg.left_occ_eq_zero j q rfl)
        · have h0 : (mkGate isOr (lit i p) (lit j q)).occ v = 0 := by
            rw [occ_mkGate]
            simp [hiv, hjv]
          rw [h0]
          omega
      | and _ _ | or _ _ =>
        rw [hocc]
        exact min_drop_mono (Nat.le_of_add_left_le hdF0) (Nat.le_of_add_left_le hdF1)
          (ihB hg.right (two_le_leafSize_of_isSiblingClean hg.right hg.right_ne_const
            (fun _ _ h => by cases h)))
  | and _ _ | or _ _ =>
    -- Left child is a compound gate: apply `ihA` and combine with `B`.
    have hIHA := ihA hg.left (two_le_leafSize_of_isSiblingClean hg.left hg.left_ne_const
      (fun _ _ h => by cases h))
    cases B with
    | const c => exact (hg.right_ne_const c rfl).elim
    | lit j q =>
      by_cases hjv : j = v
      · subst hjv
        exact min_drop_gate_lit_right isOr hA1 (hg.left_occ_eq_zero j q rfl)
      · simp only [occ_mkGate, occ_lit, hjv, ↓reduceIte, add_zero]
        exact min_drop_mono (Nat.le_of_add_right_le hdF0) (Nat.le_of_add_right_le hdF1) hIHA
    | and _ _ | or _ _ =>
      rw [occ_mkGate]
      exact min_drop_combine hdF0 hdF1 hIHA
        (ihB hg.right (two_le_leafSize_of_isSiblingClean hg.right hg.right_ne_const
          (fun _ _ h => by cases h)))

/-- **Pointwise truncated Subbotovskaya drop lemma**: for any sibling-clean NNF formula `F` with
`2 ≤ F.leafSize` and any variable `v`, the two single-bit drops truncated at `2 * F.occ v` sum to
at least `3 * F.occ v` ([Subbotovskaya1961]). -/
theorem min_drop_false_add_true_ge {F : DMFormula m} (hc : F.IsSiblingClean)
    (hL : 2 ≤ F.leafSize) (v : Fin m) :
    3 * F.occ v ≤
      min (F.leafSize - (F.restrictSimplify v false).leafSize) (2 * F.occ v) +
      min (F.leafSize - (F.restrictSimplify v true).leafSize) (2 * F.occ v) := by
  induction F with
  | const _ => simp at hL
  | lit _ _ => simp at hL
  | and A B ihA ihB => exact min_drop_gate_step false v hc ihA ihB
  | or A B ihA ihB => exact min_drop_gate_step true v hc ihA ihB

end Cslib.Circuits.Formula.Hastad.DMFormula
