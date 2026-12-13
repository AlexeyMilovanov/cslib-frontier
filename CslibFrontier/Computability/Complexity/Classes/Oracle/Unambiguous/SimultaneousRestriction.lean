/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.FiniteModel
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.ShortList
import CslibFrontier.Computability.DecisionTree.Restrict
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Simultaneous restriction for finite oracle models

Given a finite oracle model of `d + 1` layers and width `w` with `w + ... + w^(d+1) ≤ m`
and reciprocal alphabet sum at most `m⁻⁶`, we choose one assignment `X` with no separated
list of `m⁴` witnesses (Lemma 4.5) and thin the rows once per layer in batches of `m¹⁰`.
Each layer's tests then admit decision trees of depth at most `m` on the surviving rows,
and every prescribed group `B` retains exactly `⌊|B| / m^(10 * (d + 1))⌋` rows.

## Main results

* `Cslib.Complexity.HiddenValues.Model.exists_simultaneous_restriction`: Lemma 4.2.
-/

public section

namespace Cslib.Complexity.HiddenValues.Model

open Finset

section BatchThinning

variable {R K : Type*} [DecidableEq R]

/-- Partition a single finset `A` into `#A / q` pairwise disjoint batches of exact size `q`. -/
private noncomputable def makeBatches (A : Finset R) (q : ℕ) (i : Fin (#A / q)) : Finset R :=
  let e : Fin (#A) ≃ ↥A := (Fintype.equivFinOfCardEq (by simp)).symm
  (univ : Finset (Fin q)).image fun t =>
    (e ⟨i.val * q + t.val, by
      have hi : i.val + 1 ≤ #A / q := i.isLt
      have h1 : (i.val + 1) * q ≤ #A := (Nat.mul_le_mul_right q hi).trans (Nat.div_mul_le_self #A q)
      rw [Nat.add_mul, one_mul] at h1
      omega⟩).val

private theorem makeBatches_subset (A : Finset R) (q : ℕ) (i : Fin (#A / q)) :
    makeBatches A q i ⊆ A := by
  intro r hr
  unfold makeBatches at hr
  obtain ⟨t, _, rfl⟩ := mem_image.mp hr
  exact Subtype.property _

private theorem card_makeBatches (A : Finset R) (q : ℕ) (i : Fin (#A / q)) :
    #(makeBatches A q i) = q := by
  unfold makeBatches
  rw [card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    have he := ((Fintype.equivFinOfCardEq (by simp)).symm).injective (Subtype.ext h)
    have hval := congrArg Fin.val he
    dsimp only at hval
    exact Fin.ext (by omega)

private theorem disjoint_makeBatches (A : Finset R) (q : ℕ) {i j : Fin (#A / q)} (hij : i ≠ j) :
    Disjoint (makeBatches A q i) (makeBatches A q j) := by
  refine disjoint_left.mpr fun r hri hrj => ?_
  obtain ⟨t₁, _, rfl⟩ := mem_image.mp hri
  obtain ⟨t₂, _, h2⟩ := mem_image.mp hrj
  have he := ((Fintype.equivFinOfCardEq (by simp)).symm).injective (Subtype.ext h2.symm)
  have hval := congrArg Fin.val he
  dsimp only at hval
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) t₁.isLt
  have hij' : i.val = j.val := by
    have h1 : (i.val * q + t₁.val) / q = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt t₁.isLt, Nat.add_zero]
    have h2' : (j.val * q + t₂.val) / q = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt t₂.isLt, Nat.add_zero]
    rw [← h1, hval, h2']
  exact hij (Fin.ext hij')

omit [DecidableEq R] in
private theorem eq_of_mem_disjoint {ι : Type*} {B : ι → Finset R}
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) {i j : ι} {r : R}
    (hi : r ∈ B i) (hj : r ∈ B j) : i = j := by
  by_contra hne
  exact disjoint_left.mp (hdisj hne) hi hj

/-- Given pairwise disjoint batches `B : ι → Finset R` of size `q`, the number of independent
batch picks containing a fixed set `W` of size `m` is at most `|Pick| / q^m`. -/
private theorem card_picks_containing_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset R) (q m : ℕ) (hcard : ∀ i, #(B i) = q)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (W : Finset R) (hW : #W = m) :
    #{pick : ∀ i : ι, ↥(B i) | W ⊆ univ.image fun i => (pick i).val} * q ^ m ≤
      Fintype.card (∀ i : ι, ↥(B i)) := by
  classical
  let Good := (univ : Finset (∀ i : ι, ↥(B i))).filter fun pick =>
    W ⊆ univ.image fun i => (pick i).val
  rcases Good.eq_empty_or_nonempty with hemp | ⟨pick₀, hpick₀⟩
  · change #Good * q ^ m ≤ _
    rw [hemp, card_empty, zero_mul]
    exact Nat.zero_le _
  have hWsub := (mem_filter.mp hpick₀).2
  have hhas : ∀ r : W, ∃ i : ι, r.val ∈ B i := fun r => by
    obtain ⟨i, _, hi⟩ := mem_image.mp (hWsub r.property)
    exact ⟨i, hi ▸ (pick₀ i).property⟩
  choose batchOf hbatchOf using hhas
  have hpick_eq (pick : ∀ i : ι, ↥(B i)) (hsub : W ⊆ univ.image fun i => (pick i).val) (r : W) :
      (pick (batchOf r)).val = r.val := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (hsub r.property)
    exact (eq_of_mem_disjoint hdisj (hj ▸ (pick j).property) (hbatchOf r)) ▸ hj
  have hbatch_inj : Function.Injective batchOf := fun r₁ r₂ heq => Subtype.ext <|
    (hpick_eq pick₀ hWsub r₁).symm.trans ((congrArg (fun k => (pick₀ k).val) heq).trans
      (hpick_eq pick₀ hWsub r₂))
  let U : Finset ι := univ.image batchOf
  have hUcard : #U = m := by
    rw [card_image_of_injective _ hbatch_inj, card_univ, Fintype.card_coe, hW]
  let res : ↥Good → ∀ i : ↥(Uᶜ), ↥(B i.val) := fun p i => p.val i.val
  have hres_inj : Function.Injective res := fun p₁ p₂ heq => Subtype.ext (funext fun i => by
    by_cases hiU : i ∈ U
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hiU
      exact Subtype.ext ((hpick_eq p₁.val (mem_filter.mp p₁.property).2 r).trans
        (hpick_eq p₂.val (mem_filter.mp p₂.property).2 r).symm)
    · exact congrFun heq ⟨i, mem_compl.mpr hiU⟩)
  have hle := Fintype.card_le_of_injective res hres_inj
  rw [Fintype.card_coe, Fintype.card_pi, ← prod_subtype (Uᶜ) (fun _ => Iff.rfl)
    (fun i => Fintype.card ↥(B i))] at hle
  have hmul := Nat.mul_le_mul_right (∏ i ∈ U, Fintype.card ↥(B i)) hle
  rw [prod_compl_mul_prod, ← Fintype.card_pi] at hmul
  have hUprod : (∏ i ∈ U, Fintype.card ↥(B i)) = q ^ m := by
    rw [prod_congr rfl fun i _ => by rw [Fintype.card_coe, hcard i], prod_const, hUcard]
  rwa [hUprod] at hmul

end BatchThinning

section CanonicalTree

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Build a canonical decision tree of depth at most `k` querying unread elements of `P T ∩ S'`
in the fixed order `Fintype.equivFin R`. -/
private noncomputable def buildTree (evalBase : Finset R → Bool) (P : Finset R → Finset R)
    (S' : Finset R) : ℕ → Finset R → Finset R → DecisionTree R Bool
  | 0, T, _ => .leaf (evalBase T)
  | k + 1, T, Q =>
    let avail := P T ∩ (S' \ Q)
    if h : avail.Nonempty then
      let r := (avail.exists_min_image (Fintype.equivFin R) h).choose
      .node r
        (buildTree evalBase P S' k T (insert r Q))
        (buildTree evalBase P S' k (insert r T) (insert r Q))
    else
      .leaf (evalBase T)

private theorem depth_buildTree_le (evalBase : Finset R → Bool) (P : Finset R → Finset R)
    (S' : Finset R) : ∀ k T Q, (buildTree evalBase P S' k T Q).depth ≤ k
  | 0, _, _ => le_rfl
  | k + 1, T, Q => by
    unfold buildTree
    dsimp only
    split
    · simp only [DecisionTree.depth]
      exact Nat.succ_le_succ (max_le (depth_buildTree_le _ _ _ k _ _)
        (depth_buildTree_le _ _ _ k _ _))
    · exact Nat.zero_le _

omit [Fintype R] in
/-- Decode a fixed sequence of `k` `(index, bit)` pairs into the set of `k` queried rows,
using only `P` (independent of `S'`). -/
private noncomputable def decodeSeq (P : Finset R → Finset R) (bound : ℕ) :
    ∀ k : ℕ, (Fin k → Fin bound × Bool) → Finset R → Finset R → Option (Finset R)
  | 0, _, _, Q => some Q
  | k + 1, seq, T, Q =>
    let idx := (seq 0).1
    let b := (seq 0).2
    if h : idx.val < #(P T) then
      let r := ((P T).equivFin.symm ⟨idx.val, h⟩).val
      if r ∈ Q then none
      else decodeSeq P bound k (fun i => seq i.succ)
        (if b then insert r T else T) (insert r Q)
    else none

omit [Fintype R] in
private theorem card_decodeSeq (P : Finset R → Finset R) (bound : ℕ) :
    ∀ k seq T Q W, decodeSeq P bound k seq T Q = some W → #W = #Q + k
  | 0, _, _, Q, W, h => by
    simp only [decodeSeq, Option.some.injEq] at h
    rw [← h, Nat.add_zero]
  | k + 1, seq, T, Q, W, h => by
    unfold decodeSeq at h
    dsimp only at h
    split at h
    · split at h
      · contradiction
      · rename_i hlt hnot
        have ih := card_decodeSeq P bound k _ _ _ W h
        rw [card_insert_of_notMem hnot] at ih
        omega
    · contradiction

/-- If `buildTree` fails on some `x`, there is a sequence `seq` whose decoded set `W` of
size `k + #Q` is contained in `S'`. -/
private theorem exists_seq_of_eval_ne (evalBase : Finset R → Bool) (P : Finset R → Finset R)
    (m bound : ℕ) (S S' : Finset R) (hS'S : S' ⊆ S) (x : R → Bool)
    (hPcard : ∀ T ⊆ S, #T ≤ m → #(P T) ≤ bound)
    (hPhit : ∀ T ⊆ S, #T ≤ m → ∀ D, T ⊆ D → D ⊆ S →
      evalBase D ≠ evalBase T → ¬ Disjoint (D \ T) (P T)) :
    ∀ k T Q, T ⊆ Q → Q ⊆ S' → #T + k ≤ m →
      (∀ r ∈ Q, r ∈ T ↔ x r = true) →
      (buildTree evalBase P S' k T Q).eval x ≠ evalBase (S'.filter fun r => x r) →
      ∃ seq : Fin k → Fin bound × Bool, ∃ W : Finset R,
        decodeSeq P bound k seq T Q = some W ∧ W ⊆ S' := by
  intro k
  induction k with
  | zero =>
    intro T Q _ hQS' _ _ _
    exact ⟨Fin.elim0, Q, rfl, hQS'⟩
  | succ k ih =>
    intro T Q hTQ hQS' hbound hagree hne
    unfold buildTree at hne
    let D := S'.filter fun r => x r
    have hTD : T ⊆ D := fun r hrT =>
      mem_filter.mpr ⟨hQS' (hTQ hrT), (hagree r (hTQ hrT)).mp hrT⟩
    have hTS : T ⊆ S := hTQ.trans (hQS'.trans hS'S)
    have hDS : D ⊆ S := (filter_subset _ _).trans hS'S
    dsimp only at hne
    split at hne
    · rename_i havail
      let r := ((P T ∩ (S' \ Q)).exists_min_image (Fintype.equivFin R) havail).choose
      have hr_mem : r ∈ P T ∩ (S' \ Q) :=
        ((P T ∩ (S' \ Q)).exists_min_image (Fintype.equivFin R) havail).choose_spec.1
      have hrP : r ∈ P T := (mem_inter.mp hr_mem).1
      have hrS' : r ∈ S' := (mem_sdiff.mp (mem_inter.mp hr_mem).2).1
      have hrQ : r ∉ Q := (mem_sdiff.mp (mem_inter.mp hr_mem).2).2
      have hrT : r ∉ T := fun h => hrQ (hTQ h)
      let i0 := (P T).equivFin ⟨r, hrP⟩
      have hi0_lt : i0.val < bound := i0.isLt.trans_le (hPcard T hTS (by omega))
      let T' := if x r then insert r T else T
      let Q' := insert r Q
      have hne' : (buildTree evalBase P S' k T' Q').eval x ≠ evalBase D := by
        change (cond (x r) ((buildTree evalBase P S' k (insert r T) (insert r Q)).eval x)
          ((buildTree evalBase P S' k T (insert r Q)).eval x)) ≠ evalBase D at hne
        cases hxr : x r
        · simpa only [T', Q', hxr, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] using hne
        · simpa only [T', Q', hxr, Bool.cond_true, ↓reduceIte] using hne
      have hT'Q' : T' ⊆ Q' := by
        cases hxr : x r
        · simp only [T', Q', hxr, Bool.false_eq_true, ↓reduceIte]
          exact hTQ.trans (subset_insert r Q)
        · simp only [T', Q', hxr, ↓reduceIte]
          exact insert_subset_insert r hTQ
      have hQ'S' : Q' ⊆ S' := insert_subset hrS' hQS'
      have hT'card : #T' + k ≤ m := by
        cases hxr : x r
        · simp only [T', hxr, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [T', hxr, ↓reduceIte]; rw [card_insert_of_notMem hrT]; omega
      have hagree' : ∀ u ∈ Q', u ∈ T' ↔ x u = true := by
        intro u hu
        rcases mem_insert.mp hu with rfl | huQ
        · cases hxr : x r <;> simp [T', hxr, hrT]
        · have hur : u ≠ r := fun h => hrQ (h ▸ huQ)
          cases hxr : x r <;> simp [T', hxr, hur, hagree u huQ]
      obtain ⟨seq', W, hdec', hWS'⟩ := ih T' Q' hT'Q' hQ'S' hT'card hagree' hne'
      let seq : Fin (k + 1) → Fin bound × Bool :=
        Fin.cons (⟨i0.val, hi0_lt⟩, x r) seq'
      refine ⟨seq, W, ?_, hWS'⟩
      unfold decodeSeq
      have h0 : seq 0 = (⟨i0.val, hi0_lt⟩, x r) := rfl
      have hsucc : (fun i : Fin k => seq i.succ) = seq' := by funext i; rfl
      simp only [h0, hsucc, i0.isLt, ↓reduceDIte]
      have hsymm : ((P T).equivFin.symm ⟨i0.val, i0.isLt⟩).val = r := by
        change ((P T).equivFin.symm i0).val = r
        simp [i0]
      simp only [hsymm, hrQ, ↓reduceIte]
      exact hdec'
    · rename_i hno
      -- `avail` is empty, so `(D \ T)` is disjoint from `P T`, contradicting `hPhit`.
      simp only [DecisionTree.eval] at hne
      have hdisj : Disjoint (D \ T) (P T) := by
        refine disjoint_left.mpr fun r hrDT hrP => hno ⟨r, mem_inter.mpr ⟨hrP, ?_⟩⟩
        have hrD : r ∈ D := (mem_sdiff.mp hrDT).1
        have hrT : r ∉ T := (mem_sdiff.mp hrDT).2
        refine mem_sdiff.mpr ⟨(mem_filter.mp hrD).1, fun hrQ => hrT ?_⟩
        exact (hagree r hrQ).mpr (mem_filter.mp hrD).2
      exact (hPhit T hTS (by omega) D hTD hDS (Ne.symm hne) hdisj).elim

end CanonicalTree

/-- Restricting a depth-`m` decision tree on `S` to a subset `S' ⊆ S` preserves depth `≤ m`. -/
private theorem restrict_tree {R : Type*} {f : Finset R → Bool} {S S' : Finset R} (hS'S : S' ⊆ S)
    {m : ℕ} (q : DecisionTree R Bool) (hdepth : q.depth ≤ m)
    (hcomp : q.Computes fun x => f (S.filter fun r => x r)) :
    ∃ q' : DecisionTree R Bool, q'.depth ≤ m ∧
      q'.Computes fun x => f (S'.filter fun r => x r) := by
  classical
  let ρ : BitString.PartialAssignment R := fun r => if r ∈ S' then none else some false
  refine ⟨q.restrict ρ, (q.depth_restrict_le ρ).trans hdepth, fun x => ?_⟩
  rw [DecisionTree.eval_restrict, hcomp]
  refine congrArg f ?_
  ext r
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases hr : r ∈ S'
  · simp [BitString.PartialAssignment.fill, ρ, hr, hS'S hr]
  · simp [BitString.PartialAssignment.fill, ρ, hr]

section Lemma42

variable {R P Top K : Type*} {V : R ⊕ P → Type*} {d w : ℕ}
  [Fintype R] [DecidableEq R] [Fintype P] [Fintype Top] [∀ a, Fintype (V a)]

/-- One layer of batch thinning: given `S ⊆ R` on which all tests in layers `< ℓ` have
depth-`m` decision trees, thin each group by a factor of `m^10` so that all tests in
layer `ℓ` also get depth-`m` decision trees. -/
private theorem exists_layer_thinning (M : Model R P Top V d w) {m : ℕ} (hm : 4 ≤ m)
    (hw : widthSum w d ≤ m) (hsize : Fintype.card R + Fintype.card P + Fintype.card Top ≤ 2 ^ m)
    (X : ∀ a, V a)
    (hno : ∀ g : P ⊕ Top, ∀ T : Finset R, #T ≤ m → M.evalTest X T g = false →
      ¬ ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X g T list)
    (J : Finset K) (group : K → Finset R)
    (hgroup_disj : (J : Set K).PairwiseDisjoint group)
    (S : Finset R) (ℓ : ℕ)
    (hEarlier : ∀ p : P, (M.layer p).val < ℓ →
      ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
        q.Computes (fun x => M.enabled X (S.filter fun r => x r) (.inr p))) :
    ∃ S' ⊆ S,
      (∀ j ∈ J, #(S' ∩ group j) = #(S ∩ group j) / m ^ 10) ∧
      (∀ g : P ⊕ Top, M.testLayer g = ℓ →
        ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
          q.Computes (fun x => M.evalTest X (S'.filter fun r => x r) g)) := by
  classical
  let q := m ^ 10
  let ι := Σ j : J, Fin (#(S ∩ group j.val) / q)
  let B : ι → Finset R := fun idx => makeBatches (S ∩ group idx.1.val) q idx.2
  have hBsub (idx : ι) : B idx ⊆ S ∩ group idx.1.val := makeBatches_subset _ q idx.2
  have hBcard (idx : ι) : #(B idx) = q := card_makeBatches _ q idx.2
  have hBdisj : Pairwise fun idx₁ idx₂ : ι => Disjoint (B idx₁) (B idx₂) := by
    intro idx₁ idx₂ hne
    by_cases hj : idx₁.1 = idx₂.1
    · rcases idx₁ with ⟨j₁, i₁⟩
      rcases idx₂ with ⟨j₂, i₂⟩
      dsimp only at hj
      subst hj
      exact disjoint_makeBatches _ q fun hi => hne (congrArg (Sigma.mk j₁) hi)
    · exact Disjoint.mono ((hBsub idx₁).trans inter_subset_right)
        ((hBsub idx₂).trans inter_subset_right)
        (hgroup_disj idx₁.1.property idx₂.1.property fun h => hj (Subtype.ext h))
  let Pick := ∀ idx : ι, ↥(B idx)
  let S' (pick : Pick) : Finset R := univ.image fun idx => (pick idx).val
  have hS'sub (pick : Pick) : S' pick ⊆ S := by
    intro r hr
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hr
    exact (mem_inter.mp (hBsub idx (pick idx).property)).1
  have hS'group (pick : Pick) (j : K) (hj : j ∈ J) :
      #(S' pick ∩ group j) = #(S ∩ group j) / q := by
    let f : Fin (#(S ∩ group j) / q) → R := fun i => (pick ⟨⟨j, hj⟩, i⟩).val
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      change (pick ⟨⟨j, hj⟩, i₁⟩).val = (pick ⟨⟨j, hj⟩, i₂⟩).val at heq
      by_contra hne
      have hne' : (⟨⟨j, hj⟩, i₁⟩ : ι) ≠ ⟨⟨j, hj⟩, i₂⟩ := fun h => hne (by simpa using h)
      have hdis := hBdisj hne'
      exact disjoint_left.mp hdis (pick ⟨⟨j, hj⟩, i₁⟩).property
        (heq ▸ (pick ⟨⟨j, hj⟩, i₂⟩).property)
    have heq : S' pick ∩ group j = univ.image f := by
      ext r
      simp only [S', mem_inter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨idx, rfl⟩, hrj⟩
        have hidxj : idx.1.val = j := by
          by_contra hne
          exact disjoint_left.mp (hgroup_disj idx.1.property hj hne)
            (mem_inter.mp (hBsub idx (pick idx).property)).2 hrj
        rcases idx with ⟨⟨j', hj'⟩, i⟩
        dsimp only at hidxj
        subst hidxj
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨⟨⟨j, hj⟩, i⟩, rfl⟩,
          (mem_inter.mp (hBsub ⟨⟨j, hj⟩, i⟩ (pick ⟨⟨j, hj⟩, i⟩).property)).2⟩
    rw [heq, card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  -- For each test `g` in layer `ℓ`, fix its short lists `P g T` before sampling.
  let layerTests : Finset (P ⊕ Top) := univ.filter fun g => M.testLayer g = ℓ
  have hshort : ∀ g : layerTests, ∀ T : Finset R, ∃ PT : Finset R,
      T ⊆ S → #T ≤ m → PT ⊆ S \ T ∧ #PT ≤ 3 * m ^ 8 ∧
        ∀ D, T ⊆ D → D ⊆ S → M.evalTest X D g.val ≠ M.evalTest X T g.val →
          ¬ Disjoint (D \ T) PT := by
    intro g T
    by_cases h : T ⊆ S ∧ #T ≤ m
    · have hEg : ∀ p : P, (M.layer p).val < M.testLayer g.val →
          ∃ q' : DecisionTree R Bool, q'.depth ≤ m ∧
            q'.Computes (fun x => M.enabled X (S.filter fun r => x r) (.inr p)) := by
        rw [(mem_filter.mp g.property).2]
        exact hEarlier
      obtain ⟨PT, hsub, hcard, hhit⟩ := exists_short_list M (by omega) hw X hno S g.val hEg h.1 h.2
      exact ⟨PT, fun _ _ => ⟨hsub, hcard, hhit⟩⟩
    · exact ⟨∅, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose Plist hPlist using hshort
  -- Define bad picks: those where `buildTree` fails for some `g ∈ layerTests`.
  let bound := 3 * m ^ 8
  let badPair (g : layerTests) (seq : Fin m → Fin bound × Bool) : Finset Pick :=
    match decodeSeq (Plist g) bound m seq ∅ ∅ with
    | none => ∅
    | some W => (univ : Finset Pick).filter fun pick => W ⊆ S' pick
  let allBad : Finset Pick :=
    ((univ : Finset layerTests) ×ˢ (univ : Finset (Fin m → Fin bound × Bool))).biUnion
      fun p => badPair p.1 p.2
  -- Bound `#allBad * q^m < Fintype.card Pick * q^m`.
  have hbad_pair (g : layerTests) (seq : Fin m → Fin bound × Bool) :
      #(badPair g seq) * q ^ m ≤ Fintype.card Pick := by
    unfold badPair
    cases hdec : decodeSeq (Plist g) bound m seq ∅ ∅ with
    | none => simp
    | some W =>
      have hWcard : #W = m := by
        have := card_decodeSeq (Plist g) bound m seq ∅ ∅ W hdec
        simpa using this
      exact card_picks_containing_le B q m hBcard hBdisj W hWcard
  have hsum_bad : #allBad * q ^ m ≤
      #layerTests * (2 * bound) ^ m * Fintype.card Pick := by
    have h1 : #allBad ≤ ∑ p ∈ (univ : Finset layerTests) ×ˢ
        (univ : Finset (Fin m → Fin bound × Bool)), #(badPair p.1 p.2) := card_biUnion_le
    calc
      #allBad * q ^ m
        ≤ (∑ p ∈ (univ : Finset layerTests) ×ˢ (univ : Finset (Fin m → Fin bound × Bool)),
            #(badPair p.1 p.2)) * q ^ m := Nat.mul_le_mul_right _ h1
      _ = ∑ p ∈ (univ : Finset layerTests) ×ˢ (univ : Finset (Fin m → Fin bound × Bool)),
            #(badPair p.1 p.2) * q ^ m := sum_mul _ _ _
      _ ≤ ∑ _p ∈ (univ : Finset layerTests) ×ˢ (univ : Finset (Fin m → Fin bound × Bool)),
            Fintype.card Pick := sum_le_sum fun p _ => hbad_pair p.1 p.2
      _ = #layerTests * (2 * bound) ^ m * Fintype.card Pick := by
          rw [sum_const, card_product, card_univ, card_univ, Fintype.card_coe,
            Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_bool, mul_comm bound 2, smul_eq_mul]
  have htests_le : #layerTests ≤ 2 ^ m := by
    refine (card_le_univ layerTests).trans ?_
    rw [Fintype.card_sum]
    omega
  have hfactor_lt : #layerTests * (2 * bound) ^ m < q ^ m := by
    have hbase : 2 * (2 * bound) < q := by
      have hm2 : 16 ≤ m ^ 2 := by nlinarith
      have h1 : 12 * m ^ 8 < 16 * m ^ 8 := by
        have : 0 < m ^ 8 := by positivity
        omega
      have h2 : 16 * m ^ 8 ≤ m ^ 2 * m ^ 8 := Nat.mul_le_mul_right _ hm2
      have h3 : m ^ 2 * m ^ 8 = m ^ 10 := by rw [← pow_add]
      change 2 * (2 * (3 * m ^ 8)) < m ^ 10
      omega
    calc
      #layerTests * (2 * bound) ^ m ≤ 2 ^ m * (2 * bound) ^ m := Nat.mul_le_mul_right _ htests_le
      _ = (2 * (2 * bound)) ^ m := (Nat.mul_pow 2 (2 * bound) m).symm
      _ < q ^ m := Nat.pow_lt_pow_left hbase (by omega)
  have hPick_pos : 0 < Fintype.card Pick := by
    have hne : ∀ idx : ι, Nonempty ↥(B idx) := fun idx =>
      nonempty_coe_sort.mpr (card_pos.mp (by rw [hBcard idx]; positivity))
    exact Fintype.card_pos
  have hlt : #allBad < Fintype.card Pick := by
    have hmul_lt : #allBad * q ^ m < Fintype.card Pick * q ^ m :=
      hsum_bad.trans_lt (by
        rw [mul_comm (Fintype.card Pick) (q ^ m)]
        exact Nat.mul_lt_mul_of_pos_right hfactor_lt hPick_pos)
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hlt' : #allBad < #(univ : Finset Pick) := by simpa only [card_univ] using hlt
  obtain ⟨pick, _, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt'
  refine ⟨S' pick, hS'sub pick, hS'group pick, fun g hg => ?_⟩
  let g' : layerTests := ⟨g, mem_filter.mpr ⟨mem_univ g, hg⟩⟩
  refine ⟨buildTree (fun T => M.evalTest X T g) (Plist g') (S' pick) m ∅ ∅,
    depth_buildTree_le _ _ _ m ∅ ∅, fun x => ?_⟩
  by_contra hne
  have hPcard : ∀ T ⊆ S, #T ≤ m → #(Plist g' T) ≤ bound :=
    fun T hTS hTm => (hPlist g' T hTS hTm).2.1
  have hPhit : ∀ T ⊆ S, #T ≤ m → ∀ D, T ⊆ D → D ⊆ S →
      M.evalTest X D g ≠ M.evalTest X T g → ¬ Disjoint (D \ T) (Plist g' T) :=
    fun T hTS hTm => (hPlist g' T hTS hTm).2.2
  obtain ⟨seq, W, hdec, hWS'⟩ :=
    exists_seq_of_eval_ne (fun T => M.evalTest X T g) (Plist g') m bound S (S' pick)
      (hS'sub pick) x hPcard hPhit m ∅ ∅ (empty_subset _) (empty_subset _) (by simp)
      (by simp) hne
  apply hgood
  refine mem_biUnion.mpr ⟨(g', seq), mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
  simp only [badPair, hdec, mem_filter, mem_univ, true_and]
  exact hWS'

/-- Lemma 4.2 (Simultaneous restriction): For any finite oracle model of `d + 1` layers and
width `w` with `m ≥ 4`, `w + w^2 + ... + w^(d+1) ≤ m`, total rows and tests at most `2^m`,
and reciprocal alphabet sum at most `m⁻⁶`, and any pairwise disjoint family of row groups,
there exist an assignment `X` and surviving rows `S ⊆ R` retaining `⌊|B| / m^(10 * (d + 1))⌋`
rows from each group `B` such that every test `g` has a depth-`m` decision tree on `S`. -/
theorem exists_simultaneous_restriction [∀ a, Nonempty (V a)] (M : Model R P Top V d w)
    {m : ℕ} (hm : 4 ≤ m)
    (hw : widthSum w d ≤ m) (hsize : Fintype.card R + Fintype.card P + Fintype.card Top ≤ 2 ^ m)
    (hsmall : ∑ a : R ⊕ P, (Fintype.card (V a) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 6)⁻¹)
    (J : Finset K) (group : K → Finset R)
    (hgroup_disj : (J : Set K).PairwiseDisjoint group) :
    ∃ (X : ∀ a, V a) (S : Finset R),
      (∀ j ∈ J, #(S ∩ group j) = #(group j) / m ^ (10 * (d + 1))) ∧
      (∀ g : P ⊕ Top, ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
        q.Computes (fun x => M.evalTest X (S.filter fun r => x r) g)) := by
  classical
  obtain ⟨X, hno⟩ := exists_no_separated_witnesses M hm hsize hsmall
  -- Process layers `0, 1, ..., d` in order by induction on `k ≤ d + 1`.
  suffices hlayers : ∀ k : ℕ, ∃ S : Finset R,
      (∀ j ∈ J, #(S ∩ group j) = #(group j) / m ^ (10 * k)) ∧
      (∀ g : P ⊕ Top, M.testLayer g < k →
        ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
          q.Computes (fun x => M.evalTest X (S.filter fun r => x r) g)) by
    obtain ⟨S, hgroup, htrees⟩ := hlayers (d + 1)
    refine ⟨X, S, hgroup, fun g => htrees g ?_⟩
    cases g with
    | inl p => exact (M.layer p).isLt.trans (Nat.lt_succ_self d)
    | inr _ => exact Nat.lt_succ_self d
  intro k
  induction k with
  | zero =>
    refine ⟨univ, fun j _ => by simp, fun g hg => (Nat.not_lt_zero _ hg).elim⟩
  | succ k ih =>
    obtain ⟨S, hSgroup, hStrees⟩ := ih
    have hEarlier : ∀ p : P, (M.layer p).val < k →
        ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
          q.Computes (fun x => M.enabled X (S.filter fun r => x r) (.inr p)) := by
      intro p hp
      obtain ⟨q, hqd, hqc⟩ := hStrees (.inl p) hp
      exact ⟨q, hqd, fun x => (hqc x).trans (M.enabled_inr X _ p).symm⟩
    obtain ⟨S', hS'S, hS'group, hS'layer⟩ :=
      exists_layer_thinning M hm hw hsize X hno J group hgroup_disj S k hEarlier
    refine ⟨S', fun j hj => ?_, fun g hg => ?_⟩
    · rw [hS'group j hj, hSgroup j hj, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hlt | heq
      · obtain ⟨q, hqd, hqc⟩ := hStrees g hlt
        exact restrict_tree (f := fun D => M.evalTest X D g) hS'S q hqd hqc
      · exact hS'layer g heq

end Lemma42

end Cslib.Complexity.HiddenValues.Model
