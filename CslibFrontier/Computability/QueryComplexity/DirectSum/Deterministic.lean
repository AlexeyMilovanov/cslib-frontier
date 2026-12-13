/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.CompositionLowerBound
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Prune

/-!
# Deterministic Direct Sum Theorems for Decision Trees

This file defines search-relation totalization, coordinate projections, coordinate independence,
and tensor powers of relations, and proves the exact deterministic direct sum theorems for
decision tree complexity [JainKlauckSantha2010, Section 3] (locators follow `arXiv:1004.0105v1`).

## Main definitions

* `Cslib.QueryComplexity.totalizeRel`: totalization `(∃ y', R x y') → R x y` of a partial relation.
* `Cslib.QueryComplexity.relProj`: `j`-th coordinate projection of a multi-block relation.
* `Cslib.QueryComplexity.IsCoordIndependent`: multi-block relations whose `j`-th projection depends
  only on the `j`-th input block.
* `Cslib.QueryComplexity.tensorRel`: `J`-fold tensor power `R^{⊗ J}` on `J × ι → Bool`.

## Main results

* `Cslib.QueryComplexity.sum_relComplexity_relProj_le`: additive deterministic direct sum
  `∑ j, D(R^{(j)}) ≤ D(R)` for coordinate-independent relations.
* `Cslib.QueryComplexity.relComplexity_tensorRel`: exact deterministic direct sum
  `D(R^{⊗ J}) = |J| · D(R)` for tensor powers of arbitrary relations.
* `Cslib.DecisionTree.complexity_tensor`: exact deterministic direct sum `D(f^{⊗ J}) = |J| · D(f)`
  for total functions.

## References

* [R. Jain, H. Klauck, M. Santha, *Optimal Direct Sum Results for Deterministic and Randomized
  Decision Tree Complexity*][JainKlauckSantha2010]
-/

public section

namespace Cslib.QueryComplexity

open DecisionTree

/-! ## Multi-block search relations -/

section Definitions

variable {J ι β X : Type*}

/-- Totalization of a partial relation `R`: outside the domain `{x | ∃ y, R x y}`, every output is
accepted. -/
@[expose] def totalizeRel (R : X → β → Prop) : X → β → Prop :=
  fun x y => (∃ y', R x y') → R x y

@[simp]
private theorem totalizeRel_graph (f : X → β) :
    totalizeRel (fun x y => y = f x) = fun x y => y = f x := by
  ext x y
  exact ⟨fun h => h ⟨f x, rfl⟩, fun h _ => h⟩

/-- The `j`-th output projection `R^{(j)}` of a multi-block relation `R`. -/
@[expose] def relProj (R : (J × ι → Bool) → (J → β) → Prop) (j : J) : (J × ι → Bool) → β → Prop :=
  fun x y => ∃ ys : J → β, ys j = y ∧ R x ys

/-- A multi-block relation `R` is coordinate-independent if each output projection `relProj R j`
depends only on the `j`-th input block `fun i => x (j, i)`. -/
@[expose] def IsCoordIndependent (R : (J × ι → Bool) → (J → β) → Prop) : Prop :=
  ∀ (j : J) (x x' : J × ι → Bool), (∀ i, x (j, i) = x' (j, i)) →
    ∀ y : β, relProj R j x y ↔ relProj R j x' y

/-- The `J`-fold tensor power `R^{⊗ J}` of a relation `R : (ι → Bool) → β → Prop`, indexed over
`J × ι → Bool`. -/
@[expose] def tensorRel (R : (ι → Bool) → β → Prop) (J : Type*) : (J × ι → Bool) → (J → β) → Prop :=
  fun x ys => ∀ j : J, R (fun i => x (j, i)) (ys j)

private theorem tensorRel_graph (f : (ι → Bool) → β) (J : Type*) :
    tensorRel (fun x y => y = f x) J =
      fun (x : J × ι → Bool) (ys : J → β) => ys = fun j => f fun i => x (j, i) := by
  ext
  exact funext_iff.symm

end Definitions

/-! ## Deterministic direct sum theorems -/

section Deterministic

variable {J ι β : Type*}

/-- Minimum-depth projection of a multi-block decision tree onto block `j`: queries outside block
`j` select whichever child has smaller projected depth. -/
private def projTree [DecidableEq J] : DecisionTree (J × ι) (J → β) → J → DecisionTree ι β
  | .leaf b, j => .leaf (b j)
  | .node (i, p) t₀ t₁, j =>
      if i = j then .node p (projTree t₀ j) (projTree t₁ j)
      else if (projTree t₀ j).depth ≤ (projTree t₁ j).depth then projTree t₀ j else projTree t₁ j

private theorem sum_depth_projTree_le [Fintype J] [DecidableEq J]
    (t : DecisionTree (J × ι) (J → β)) :
    ∑ j : J, (projTree t j).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [projTree]
  | node ip t₀ t₁ ih₀ ih₁ =>
    obtain ⟨i, p⟩ := ip
    have hbranch (s : DecisionTree (J × ι) (J → β))
        (hsi : (projTree (.node (i, p) t₀ t₁) i).depth ≤ (projTree s i).depth + 1)
        (hs : s.depth ≤ max t₀.depth t₁.depth)
        (hih : ∑ j : J, (projTree s j).depth ≤ s.depth)
        (hother : ∀ j, j ≠ i → (projTree (.node (i, p) t₀ t₁) j).depth ≤ (projTree s j).depth) :
        ∑ j : J, (projTree (.node (i, p) t₀ t₁) j).depth ≤
          (DecisionTree.node (i, p) t₀ t₁).depth := by
      calc ∑ j : J, (projTree (.node (i, p) t₀ t₁) j).depth
          ≤ ∑ j : J, ((projTree s j).depth + if j = i then 1 else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hji
            · exact hji ▸ hsi
            · simpa using hother j hji
        _ = (∑ j : J, (projTree s j).depth) + 1 := by simp [Finset.sum_add_distrib]
        _ ≤ max t₀.depth t₁.depth + 1 := Nat.add_le_add_right (hih.trans hs) 1
    have hother (s : DecisionTree (J × ι) (J → β))
        (hmin : ∀ j, min (projTree t₀ j).depth (projTree t₁ j).depth ≤ (projTree s j).depth)
        (j : J) (hji : j ≠ i) :
        (projTree (.node (i, p) t₀ t₁) j).depth ≤ (projTree s j).depth := by
      simp only [projTree, hji.symm, ↓reduceIte]
      split_ifs with hle <;> exact (by omega : _ ≤ min _ _).trans (hmin j)
    by_cases h : (projTree t₀ i).depth ≤ (projTree t₁ i).depth
    · exact hbranch t₁ (by simp [projTree, h]) (le_max_right _ _) ih₁
        (hother t₁ fun _ => min_le_right _ _)
    · exact hbranch t₀ (by simp [projTree, Nat.le_of_not_ge h]) (le_max_left _ _) ih₀
        (hother t₀ fun _ => min_le_left _ _)

private theorem exists_eval_projTree_eq [DecidableEq J] [DecidableEq ι]
    {A : Finset (J × ι)} {t : DecisionTree (J × ι) (J → β)}
    (ht : t.QueriesDistinctFrom A) (j : J) (xj : ι → Bool) :
    ∃ x : J × ι → Bool, (∀ q, x (j, q) = xj q) ∧ (projTree t j).eval xj = t.eval x j := by
  induction t generalizing A with
  | leaf _ => exact ⟨fun pt => xj pt.snd, fun _ => rfl, rfl⟩
  | node ip t₀ t₁ ih₀ ih₁ =>
    obtain ⟨i, p⟩ := ip
    obtain ⟨_, ht₀, ht₁⟩ := ht
    have hpick (b : Bool) (hij : i ≠ j) :
        let s := cond b t₁ t₀
        (∃ x : J × ι → Bool, (∀ q, x (j, q) = xj q) ∧ (projTree s j).eval xj = s.eval x j) →
          s.QueriesDistinctFrom (insert (i, p) A) →
          ∃ x : J × ι → Bool, (∀ q, x (j, q) = xj q) ∧
            (projTree s j).eval xj = (DecisionTree.node (i, p) t₀ t₁).eval x j := by
      intro s ⟨x, hx, hev⟩ hs
      refine ⟨Function.update x (i, p) b, fun q => ?_, ?_⟩
      · rw [Function.update_of_ne fun h => hij (congrArg Prod.fst h).symm, hx]
      · have hsame : s.eval (Function.update x (i, p) b) = s.eval x :=
          s.eval_eq_of_forall_mem_queries fun r hr => Function.update_of_ne
            (fun h => hs.notMem_queries x (by simpa [h] using hr)
              (Finset.mem_insert_self _ _)) b x
        cases b <;> simp_all [s]
    by_cases hij : i = j
    · subst hij
      cases hxp : xj p
      · obtain ⟨x, hx, hev⟩ := ih₀ ht₀
        exact ⟨x, hx, by simp [projTree, hxp, hx p, hev]⟩
      · obtain ⟨x, hx, hev⟩ := ih₁ ht₁
        exact ⟨x, hx, by simp [projTree, hxp, hx p, hev]⟩
    · simp only [projTree, hij, ↓reduceIte]
      split_ifs
      · exact hpick false hij (ih₀ ht₀) ht₀
      · exact hpick true hij (ih₁ ht₁) ht₁

/-- **Deterministic direct sum theorem for coordinate-independent relations**
[JainKlauckSantha2010, Section 3, Theorem 1 (p. 3)]: for every coordinate-independent multi-block
relation `R`, the query complexity of `R` is at least the sum of the query complexities of its
output projections. -/
theorem sum_relComplexity_relProj_le [Fintype J]
    {R : (J × ι → Bool) → (J → β) → Prop} (hR : IsCoordIndependent R) :
    ∑ j : J, DecisionTree.relComplexity (totalizeRel (relProj R j)) ≤
      DecisionTree.relComplexity (totalizeRel R) := by
  classical
  refine DecisionTree.le_relComplexity fun t ht => ?_
  let t' := t.prune BitString.PartialAssignment.empty
  have ht'_dist : t'.QueriesDistinct :=
    DecisionTree.queriesDistinctFrom_prune (fun _ h => absurd h (Finset.notMem_empty _)) t
  have hj_le (j : J) :
      DecisionTree.relComplexity (totalizeRel (relProj R j)) ≤ ((projTree t' j).depth : ℕ∞) := by
    let sj : DecisionTree (J × ι) β := (projTree t' j).mapQueries fun q => (j, q)
    have hsj : sj.Solves (totalizeRel (relProj R j)) := fun z hz => by
      obtain ⟨x, hx, hev⟩ := exists_eval_projTree_eq ht'_dist j (fun q => z (j, q))
      obtain ⟨y', hy'⟩ := hz
      obtain ⟨ys, -, h⟩ := (hR j z x (fun q => (hx q).symm) y').mp hy'
      refine (hR j x z hx _).mp ⟨t.eval x, ?_, ht x ⟨ys, h⟩⟩
      have hprune : t'.eval x = t.eval x :=
        t.eval_prune_of_agrees BitString.PartialAssignment.empty
          (BitString.PartialAssignment.agrees_empty x)
      rw [← hprune, ← hev]
      exact (DecisionTree.eval_mapQueries _ _ _).symm
    simpa [sj, DecisionTree.depth_mapQueries] using DecisionTree.relComplexity_le_of_solves hsj
  calc ∑ j : J, DecisionTree.relComplexity (totalizeRel (relProj R j))
      ≤ ∑ j : J, ((projTree t' j).depth : ℕ∞) := Finset.sum_le_sum fun j _ => hj_le j
    _ = ((∑ j : J, (projTree t' j).depth : ℕ) : ℕ∞) := (Nat.cast_sum _ _).symm
    _ ≤ (t.depth : ℕ∞) :=
        Nat.cast_le.mpr ((sum_depth_projTree_le t').trans (DecisionTree.depth_prune_le t _))

/-- Prune a multi-block tree to branches reachable from a product `∏ j, S j` of nonempty sets. -/
private noncomputable def pruneToProduct [DecidableEq J] :
    DecisionTree (J × ι) (J → β) → (J → Set (ι → Bool)) → DecisionTree (J × ι) (J → β)
  | .leaf b, _ => .leaf b
  | .node (j, p) t₀ t₁, S =>
      open Classical in
      let S₀ := Function.update S j {x ∈ S j | x p = false}
      let S₁ := Function.update S j {x ∈ S j | x p = true}
      if (S₀ j).Nonempty then
        if (S₁ j).Nonempty then .node (j, p) (pruneToProduct t₀ S₀) (pruneToProduct t₁ S₁)
        else pruneToProduct t₀ S₀
      else pruneToProduct t₁ S₁

private theorem depth_pruneToProduct_le [DecidableEq J] (t : DecisionTree (J × ι) (J → β))
    (S : J → Set (ι → Bool)) : (pruneToProduct t S).depth ≤ t.depth := by
  classical
  induction t generalizing S with
  | leaf _ => exact le_rfl
  | node jp t₀ t₁ ih₀ ih₁ =>
    obtain ⟨j, p⟩ := jp
    simp only [pruneToProduct]
    split_ifs
    · exact Nat.succ_le_succ (max_le_max (ih₀ _) (ih₁ _))
    · exact ((ih₀ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
    · exact ((ih₁ _).trans (le_max_right _ _)).trans (Nat.le_succ _)

private theorem exists_eval_pruneToProduct [DecidableEq J] (t : DecisionTree (J × ι) (J → β))
    (S : J → Set (ι → Bool)) (hS : ∀ i, (S i).Nonempty) (z : J × ι → Bool) :
    ∃ x : J → ι → Bool, (∀ i, x i ∈ S i) ∧
      (∀ i, (fun q => z (i, q)) ∈ S i → x i = fun q => z (i, q)) ∧
      (pruneToProduct t S).eval z = t.eval (Function.uncurry x) := by
  classical
  induction t generalizing S with
  | leaf _ =>
    refine ⟨fun i => if (fun q => z (i, q)) ∈ S i then fun q => z (i, q) else (hS i).choose,
      fun i => by dsimp only; split_ifs with hi <;> [exact hi; exact (hS i).choose_spec],
      fun i hi => by simp [hi], rfl⟩
  | node jp t₀ t₁ ih₀ ih₁ =>
    obtain ⟨j, p⟩ := jp
    let S_ (b : Bool) : J → Set (ι → Bool) := Function.update S j {x ∈ S j | x p = b}
    have hstep (b : Bool) (hb : (S_ b j).Nonempty)
        (ih : ∀ T, (∀ i, (T i).Nonempty) → ∃ x : J → ι → Bool, (∀ i, x i ∈ T i) ∧
          (∀ i, (fun q => z (i, q)) ∈ T i → x i = fun q => z (i, q)) ∧
          (pruneToProduct (cond b t₁ t₀) T).eval z = (cond b t₁ t₀).eval (Function.uncurry x))
        (hz : (fun q => z (j, q)) ∈ S j → z (j, p) = b) :
        ∃ x : J → ι → Bool, (∀ i, x i ∈ S i) ∧
          (∀ i, (fun q => z (i, q)) ∈ S i → x i = fun q => z (i, q)) ∧
          (pruneToProduct (cond b t₁ t₀) (S_ b)).eval z =
            (DecisionTree.node (j, p) t₀ t₁).eval (Function.uncurry x) := by
      have hne (i : J) : (S_ b i).Nonempty := by
        rcases eq_or_ne i j with rfl | hij <;> [exact hb; simpa [S_, hij] using hS i]
      obtain ⟨x, hxS, hxeq, hev⟩ := ih (S_ b) hne
      have hxj : x j ∈ S j ∧ x j p = b := by simpa [S_] using hxS j
      refine ⟨x, fun i => ?_, fun i hi => hxeq i ?_, by
        cases b <;> simpa [Function.uncurry, hxj.2] using hev⟩
      · rcases eq_or_ne i j with rfl | hij <;> [exact hxj.1; simpa [S_, hij] using hxS i]
      · rcases eq_or_ne i j with rfl | hij <;> [simp [S_, hi, hz hi]; simpa [S_, hij] using hi]
    dsimp only [pruneToProduct]
    split_ifs with h0 h1
    · cases hzp : z (j, p)
      · simpa [hzp] using hstep false h0 ih₀ fun _ => hzp
      · simpa [hzp] using hstep true h1 ih₁ fun _ => hzp
    · refine hstep false h0 ih₀ fun hz => ?_
      cases hzp : z (j, p)
      · rfl
      · exact absurd ⟨fun q => z (j, q), by simp [hz, hzp]⟩ h1
    · have h1 : (S_ true j).Nonempty := by
        obtain ⟨w, hw⟩ := hS j
        cases hwp : w p
        · exact absurd ⟨w, by simp [hw, hwp]⟩ h0
        · exact ⟨w, by simp [S_, hw, hwp]⟩
      refine hstep true h1 ih₁ fun hz => ?_
      cases hzp : z (j, p)
      · exact absurd ⟨fun q => z (j, q), by simp [hz, hzp]⟩ h0
      · rfl

private theorem relComplexity_tensorRel_le [Fintype J] [Nonempty β]
    (R : (ι → Bool) → β → Prop) :
    DecisionTree.relComplexity (totalizeRel (tensorRel R J)) ≤
      Fintype.card J * DecisionTree.relComplexity (totalizeRel R) := by
  classical
  by_cases hJ : IsEmpty J
  · have hs : (DecisionTree.leaf fun _ : J => Classical.arbitrary β).Solves
        (totalizeRel (tensorRel R J)) := fun _ _ j => (hJ.false j).elim
    exact (DecisionTree.relComplexity_le_of_solves hs).trans (by simp)
  have : Nonempty J := not_isEmpty_iff.mp hJ
  cases hd : DecisionTree.relComplexity (totalizeRel R) with
  | top =>
    rw [ENat.mul_top (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := J)))]
    exact le_top
  | coe d =>
    obtain ⟨t, ht, htd⟩ := DecisionTree.exists_solves_depth_le_of_relComplexity_le hd.le
    let e := Fintype.equivFin J
    let T := (DecisionTree.seqFin fun k : Fin (Fintype.card J) =>
        t.mapQueries fun q => (e.symm k, q)).map fun bs j => bs (e j)
    have hTs : T.Solves (totalizeRel (tensorRel R J)) := fun z ⟨ys, hys⟩ j => by
      simp only [T, DecisionTree.eval_map, DecisionTree.eval_seqFin, DecisionTree.eval_mapQueries,
        Equiv.symm_apply_apply]
      exact ht _ ⟨ys j, hys j⟩
    have hTle : T.depth ≤ Fintype.card J * d := by
      simpa [T] using DecisionTree.depth_seqFin_le _ fun k => by
        simpa [DecisionTree.depth_mapQueries] using htd
    exact (DecisionTree.relComplexity_le_of_solves hTs).trans (by exact_mod_cast hTle)

private theorem relProj_tensorRel_totalizeRel_iff [Nonempty β]
    (R : (ι → Bool) → β → Prop) (j : J) (x : J × ι → Bool) (y : β) :
    relProj (tensorRel (totalizeRel R) J) j x y ↔ totalizeRel R (fun i => x (j, i)) y := by
  classical
  have htot (w : ι → Bool) : ∃ y, totalizeRel R w y := by
    by_cases h : ∃ y, R w y
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary β, fun h' => absurd h' h⟩
  refine ⟨fun ⟨ys, hysj, hys⟩ => hysj ▸ hys j, fun hy => ?_⟩
  refine ⟨Function.update (fun r => (htot fun i => x (r, i)).choose) j y,
    Function.update_self _ _ _, fun r => ?_⟩
  rcases eq_or_ne r j with rfl | hrj
  · simpa using hy
  · simpa [hrj] using (htot fun i => x (r, i)).choose_spec

private theorem isCoordIndependent_tensorRel_totalizeRel [Nonempty β]
    (R : (ι → Bool) → β → Prop) :
    IsCoordIndependent (tensorRel (totalizeRel R) J) :=
  fun j x x' hxx' y => by
    rw [relProj_tensorRel_totalizeRel_iff, relProj_tensorRel_totalizeRel_iff,
      show (fun i => x (j, i)) = fun i => x' (j, i) from funext hxx']

private theorem relComplexity_relProj_tensorRel_totalizeRel [Nonempty β]
    (R : (ι → Bool) → β → Prop) (j : J) :
    DecisionTree.relComplexity (totalizeRel (relProj (tensorRel (totalizeRel R) J) j)) =
      DecisionTree.relComplexity (totalizeRel R) := by
  classical
  have hrel (x : J × ι → Bool) (y : β) :
      totalizeRel (relProj (tensorRel (totalizeRel R) J) j) x y ↔
        totalizeRel R (fun i => x (j, i)) y := by
    simp only [totalizeRel, relProj_tensorRel_totalizeRel_iff]
    refine ⟨fun h => h ?_, fun h _ => h⟩
    by_cases he : ∃ b, R (fun i => x (j, i)) b
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨Classical.arbitrary β, fun h' => absurd h' he⟩
  refine le_antisymm (DecisionTree.le_relComplexity fun t ht => ?_)
    (DecisionTree.le_relComplexity fun t ht => ?_)
  · simpa [DecisionTree.depth_mapQueries] using DecisionTree.relComplexity_le_of_solves
      (t := t.mapQueries fun i => (j, i)) fun x => by
        rw [hrel, DecisionTree.eval_mapQueries]
        exact ht fun i => x (j, i)
  · simpa [DecisionTree.depth_mapQueries] using DecisionTree.relComplexity_le_of_solves
      (t := t.mapQueries fun p : J × ι => p.snd) fun w => by
        have hw := (hrel (fun p => w p.snd) _).mp (ht fun p => w p.snd)
        rwa [DecisionTree.eval_mapQueries]

/-- **Exact deterministic direct sum theorem for tensor powers of relations**
[JainKlauckSantha2010, Section 3, Corollary 1 (p. 5)]: for every (possibly partial) relation `R`
and finite index type `J`, `D(R^{⊗ J}) = |J| · D(R)`. -/
theorem relComplexity_tensorRel [Fintype J] (R : (ι → Bool) → β → Prop) :
    DecisionTree.relComplexity (totalizeRel (tensorRel R J)) =
      Fintype.card J * DecisionTree.relComplexity (totalizeRel R) := by
  classical
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rcases isEmpty_or_nonempty J with hJ | hJ
    · have hs : (DecisionTree.leaf fun j : J => isEmptyElim j).Solves
          (totalizeRel (tensorRel R J)) := fun _ _ j => isEmptyElim j
      have h0 : DecisionTree.relComplexity (totalizeRel (tensorRel R J)) = 0 :=
        nonpos_iff_eq_zero.mp (DecisionTree.relComplexity_le_of_solves hs)
      simp [h0, Fintype.card_eq_zero]
    · have hL : DecisionTree.relComplexity (totalizeRel (tensorRel R J)) = ⊤ :=
        top_unique (DecisionTree.le_relComplexity fun t _ =>
          isEmptyElim (t.eval (fun _ => false) (Classical.arbitrary J)))
      have hR : DecisionTree.relComplexity (totalizeRel R) = ⊤ :=
        top_unique (DecisionTree.le_relComplexity fun t _ =>
          isEmptyElim (t.eval fun _ => false))
      rw [hL, hR, ENat.mul_top (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := J)))]
  · refine le_antisymm (relComplexity_tensorRel_le R) ?_
    by_cases hdom : ∃ x y, R x y
    · have hprune : DecisionTree.relComplexity (totalizeRel (tensorRel (totalizeRel R) J)) ≤
          DecisionTree.relComplexity (totalizeRel (tensorRel R J)) := by
        refine DecisionTree.le_relComplexity fun t ht => ?_
        let S : J → Set (ι → Bool) := fun _ => {x | ∃ y, R x y}
        have hS (i : J) : (S i).Nonempty := hdom
        have hs : (pruneToProduct t S).Solves (totalizeRel (tensorRel (totalizeRel R) J)) := by
          intro z _ j hzj
          obtain ⟨x, hxS, hxeq, hev⟩ := exists_eval_pruneToProduct t S hS z
          rw [hev, ← hxeq j hzj]
          exact ht (Function.uncurry x) ⟨fun i => (hxS i).choose, fun i => (hxS i).choose_spec⟩ j
        exact (DecisionTree.relComplexity_le_of_solves hs).trans
          (Nat.cast_le.mpr (depth_pruneToProduct_le t S))
      calc (Fintype.card J : ℕ∞) * DecisionTree.relComplexity (totalizeRel R)
          = ∑ j : J, DecisionTree.relComplexity
              (totalizeRel (relProj (tensorRel (totalizeRel R) J) j)) := by
            simp [relComplexity_relProj_tensorRel_totalizeRel]
        _ ≤ DecisionTree.relComplexity (totalizeRel (tensorRel (totalizeRel R) J)) :=
            sum_relComplexity_relProj_le (isCoordIndependent_tensorRel_totalizeRel R)
        _ ≤ DecisionTree.relComplexity (totalizeRel (tensorRel R J)) := hprune
    · have hzero : DecisionTree.relComplexity (totalizeRel R) = 0 :=
        nonpos_iff_eq_zero.mp <| DecisionTree.relComplexity_le_of_solves
          (t := .leaf (Classical.arbitrary β)) fun x ⟨y, hy⟩ => absurd ⟨x, y, hy⟩ hdom
      simp [hzero]

/-- **Exact deterministic direct sum theorem for total functions**
[JainKlauckSantha2010, Section 3, Corollary 1 (p. 5)]: evaluating `|J|` independent copies of
`f : (ι → Bool) → β` has deterministic query complexity `|J| · D(f)`. -/
theorem _root_.Cslib.DecisionTree.complexity_tensor [Fintype J] [Finite ι]
    (f : (ι → Bool) → β) :
    DecisionTree.complexity (fun (x : J × ι → Bool) (j : J) => f fun i => x (j, i)) =
      Fintype.card J * DecisionTree.complexity f := by
  have h := relComplexity_tensorRel (J := J) (fun x y => y = f x)
  rw [tensorRel_graph, totalizeRel_graph, totalizeRel_graph,
    DecisionTree.relComplexity_graph_eq_complexity,
    DecisionTree.relComplexity_graph_eq_complexity] at h
  exact_mod_cast h

end Deterministic

end Cslib.QueryComplexity
