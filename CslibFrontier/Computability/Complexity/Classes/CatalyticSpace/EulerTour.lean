/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Local catalytic functional forests and reversible Euler-tour compression

Formalizes the finite-graph Euler-tour and compress-or-compute combinatorics of
[KouckyMertzPyneSami2025] (arXiv:2504.08444v1) for a
`LocalCatForest W c` on clean states `Fin W` and `c`-bit catalytic tapes `Fin c → Bool`, where
each parent transition inspects and flips at most one catalytic cell (`catCell w`):

- **Tree disjointness and Markov counting** (`sum_treeFinset_card_le`,
  `exists_treeFinset_card_lt`): distinct roots `(none, τ)` induce pairwise disjoint in-trees
  `treeFinset τ`, so `∑ τ, |treeFinset τ| ≤ (W + 1) * 2 ^ c`, guaranteeing a small tree
  `|treeFinset τ| < K` whenever `W + 1 < K`.
- **Global reversible Euler-tour bijection** (`tourNext`, `tourPrev`, `tourPrev_tourNext`,
  `tourNext_tourPrev`): on all vertices `(Option (Fin W) × (Fin c → Bool)) × Bool` (even outside
  trees), `tourNext` and `tourPrev` are exact mutual inverses, each touching at most two catalytic
  cells via `parentWithIdx` / `firstChildFrom` / `lastChildBelow`.
- **Subtree Euler-tour bijection & discovery-rank compression** (`tourNext_tree_spec`,
  `existsUnique_tourStep_of_rank`, `tour_unwind_spec`): on any rooted tree
  `treeFinset τ` of size `N`,
  `tourNext` visits every `(v, true)` and `(v, false)` for `v ∈ treeFinset τ` exactly once in
  `2 * N` steps, giving a pre-order rank bijection `Fin N ≃ treeFinset τ` with exact round-trip
  compression (`r < K ≤ N`) and unwinding (`tourPrev` back to `((none, τ), true)`).

## Main definitions

* `Cslib.Complexity.CatalyticStep.flipBitAt`: single-bit catalytic toggle at `Option (Fin c)`.
* `Cslib.Complexity.CatalyticStep.LocalCatForest`: local catalytic functional-graph step system.
* `Cslib.Complexity.CatalyticStep.LocalCatForest.tourNext`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.tourPrev`: reversible Euler-tour step pair.
* `Cslib.Complexity.CatalyticStep.LocalCatForest.treeFinset`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.enterCount`: rooted in-tree and pre-order rank
  counter.

## Main results

* `Cslib.Complexity.CatalyticStep.LocalCatForest.tourPrev_tourNext`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.tourNext_tourPrev`: global reversibility.
* `Cslib.Complexity.CatalyticStep.LocalCatForest.sum_treeFinset_card_le`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.exists_treeFinset_card_lt`: tree disjointness
  and Markov existence of a small tree ([KouckyMertzPyneSami2025]).
* `Cslib.Complexity.CatalyticStep.LocalCatForest.tourNext_tree_spec`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.existsUnique_tourStep_of_rank`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.tour_unwind_spec`: exact tree traversal,
  discovery-rank indexing, and compress/unwind round-trip ([KouckyMertzPyneSami2025]).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

/-! ### Single-bit catalytic toggle -/

/-- Toggle bit `p` of `σ : Fin c → Bool` when `cell = some p`, leaving `σ` unchanged for `none`. -/
@[expose] def flipBitAt {c : ℕ} (σ : Fin c → Bool) : Option (Fin c) → (Fin c → Bool)
  | none => σ
  | some p => Function.update σ p (!σ p)

@[simp] theorem flipBitAt_none {c : ℕ} (σ : Fin c → Bool) : flipBitAt σ none = σ := rfl

@[simp] theorem flipBitAt_flipBitAt {c : ℕ} (σ : Fin c → Bool) (cell : Option (Fin c)) :
    flipBitAt (flipBitAt σ cell) cell = σ := by
  cases cell with
  | none => rfl
  | some p =>
    funext q
    by_cases h : q = p
    · subst h
      simp [flipBitAt]
    · simp [flipBitAt, h]

theorem flipBitAt_apply_eq {c : ℕ} (σ : Fin c → Bool) (p : Fin c) :
    flipBitAt σ (some p) p = !σ p := by
  simp [flipBitAt]

theorem flipBitAt_apply_ne {c : ℕ} (σ : Fin c → Bool) {p q : Fin c} (h : q ≠ p) :
    flipBitAt σ (some p) q = σ q := by
  simp [flipBitAt, h]

/-! ### Local catalytic functional-graph step system -/

/-- A local catalytic functional-graph step system on clean configurations `Fin W` and `c`-bit
catalytic tapes `Fin c → Bool`. Every parent step inspects at most one catalytic cell `catCell w`
and either moves to the super-root (`none`) or another clean configuration (`some w'`), optionally
flipping that same catalytic cell. -/
structure LocalCatForest (W c : ℕ) where
  /-- Catalytic cell read/flipped by clean state `w`, or `none` when on endmarkers or halted. -/
  catCell : Fin W → Option (Fin c)
  /-- Deterministic parent step from `w` given the symbol at `catCell w`: returns
  `some (nextNode, flip)` (`nextNode = none` is the super-root), or `none` when out of bounds. -/
  step : Fin W → Option Bool → Option (Option (Fin W) × Bool)
  /-- Flipping only occurs when `catCell w` lies inside `[0, c)`. -/
  flip_valid : ∀ w sym next, step w sym = some (next, true) → (catCell w).isSome

namespace LocalCatForest

variable {W c : ℕ} (F : LocalCatForest W c)

/-- Vertex of `F`: a clean node (`none` = super-root, `some w` = clean state `w`) paired with a
`c`-bit catalytic tape. -/
abbrev Vertex (W c : ℕ) : Type := Option (Fin W) × (Fin c → Bool)

/-- Clean-configuration code (`none` = super-root, `some w` = internal vertex) of a tour state. -/
@[expose] def tourCode {W c : ℕ} : Vertex W c × Bool → Option (Fin W)
  | ((v, _), _) => v

/-- Catalytic tape assignment of a tour state. -/
@[expose] def tourTape {W c : ℕ} : Vertex W c × Bool → (Fin c → Bool)
  | ((_, τ), _) => τ

@[simp] theorem tourCode_mk {W c : ℕ} (v : Vertex W c) (d : Bool) : tourCode (v, d) = v.1 := rfl

@[simp] theorem tourTape_mk {W c : ℕ} (v : Vertex W c) (d : Bool) : tourTape (v, d) = v.2 := rfl

/-- Deterministic parent of a vertex together with its canonical child index in `Fin (2 * W)`. -/
@[expose] def parentWithIdx : Vertex W c → Option (Vertex W c × Fin (2 * W))
  | (none, _) => none
  | (some w, σ) =>
    match F.step w ((F.catCell w).map σ) with
    | none => none
    | some (next, flip) =>
      some ((next, if flip then flipBitAt σ (F.catCell w) else σ),
        ⟨2 * w.val + flip.toNat,
          by cases flip <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)⟩)

/-- Deterministic parent of a vertex. -/
@[expose] def parent (u : Vertex W c) : Option (Vertex W c) :=
  (F.parentWithIdx u).map Prod.fst

/-- Candidate child vertex of `v` at index `idx : Fin (2 * W)` (`w = idx / 2`, `flip = idx % 2`). -/
@[expose] def childVertex (v : Vertex W c) (idx : Fin (2 * W)) : Vertex W c :=
  let w : Fin W := ⟨idx.val / 2, by omega⟩
  let flip : Bool := decide (idx.val % 2 = 1)
  (some w, if flip then flipBitAt v.2 (F.catCell w) else v.2)

/-- Decidable child test: does `idx : Fin (2 * W)` specify a valid child of `v`? Reads at most
one bit of `v.2` and writes nothing. -/
@[expose] def isChild (v : Vertex W c) (idx : Fin (2 * W)) : Bool :=
  let w : Fin W := ⟨idx.val / 2, by omega⟩
  let flip : Bool := decide (idx.val % 2 = 1)
  if flip && !(F.catCell w).isSome then false
  else
    let preSym := ((F.catCell w).map v.2).map (fun b => b ^^ flip)
    decide (F.step w preSym = some (v.1, flip))

private theorem map_flipBitAt_self (σ : Fin c → Bool) (cell : Option (Fin c)) (flip : Bool) :
    (cell.map (if flip then flipBitAt σ cell else σ)) =
      (cell.map σ).map (fun b => b ^^ flip) := by
  cases flip <;> cases cell with
  | none => rfl
  | some p => simp [flipBitAt_apply_eq]

/-- Exact characterization of `parentWithIdx` in terms of `isChild` and `childVertex`. -/
private theorem parentWithIdx_eq_some_iff {u v : Vertex W c} {idx : Fin (2 * W)} :
    F.parentWithIdx u = some (v, idx) ↔ F.isChild v idx = true ∧ F.childVertex v idx = u := by
  constructor
  · intro h
    rcases u with ⟨_ | w, σ⟩
    · simp [parentWithIdx] at h
    · dsimp only [parentWithIdx] at h
      cases hst : F.step w ((F.catCell w).map σ) with
      | none => simp [hst] at h
      | some p =>
        rcases p with ⟨next, flip⟩
        simp only [hst, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hw : (⟨(2 * w.val + flip.toNat) / 2, by
            cases flip <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)⟩ : Fin W) = w :=
          Fin.ext (by cases flip <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega))
        have hfl : decide ((2 * w.val + flip.toNat) % 2 = 1) = flip := by cases flip <;> simp
        have hσ : (if flip then flipBitAt (if flip then flipBitAt σ (F.catCell w) else σ)
            (F.catCell w) else (if flip then flipBitAt σ (F.catCell w) else σ)) = σ := by
          cases flip <;> simp
        have hnotbad : (flip && !(F.catCell w).isSome) = false := by
          cases flip
          · rfl
          · simp [F.flip_valid w _ next hst]
        refine ⟨?_, by simp only [childVertex, hw, hfl, hσ]⟩
        simp only [isChild, hw, hfl, hnotbad, Bool.false_eq_true, ↓reduceIte,
          ← map_flipBitAt_self, hσ, hst, decide_true]
  · rintro ⟨hch, rfl⟩
    let w : Fin W := ⟨idx.val / 2, by omega⟩
    let flip : Bool := decide (idx.val % 2 = 1)
    have hst : F.step w (((F.catCell w).map v.2).map (fun b => b ^^ flip)) = some (v.1, flip) := by
      unfold isChild at hch
      dsimp only at hch
      split_ifs at hch
      exact decide_eq_true_eq.mp hch
    have hσ : (if flip then flipBitAt (if flip then flipBitAt v.2 (F.catCell w) else v.2)
        (F.catCell w) else (if flip then flipBitAt v.2 (F.catCell w) else v.2)) = v.2 := by
      cases flip <;> simp
    have hidx : (⟨2 * w.val + flip.toNat, by
        cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩ : Fin (2 * W)) =
        idx := by
      refine Fin.ext ?_
      rcases Nat.mod_two_eq_zero_or_one idx.val with h | h <;> simp [w, flip, h] <;> omega
    dsimp only [childVertex, parentWithIdx]
    change (match F.step w
        ((F.catCell w).map (if flip then flipBitAt v.2 (F.catCell w) else v.2)) with
      | none => none
      | some (next, flip') =>
        some ((next, if flip' then flipBitAt (if flip then flipBitAt v.2 (F.catCell w) else v.2)
          (F.catCell w) else (if flip then flipBitAt v.2 (F.catCell w) else v.2)),
          ⟨2 * w.val + flip'.toNat, _⟩)) = some (v, idx)
    rw [map_flipBitAt_self, hst]
    simp [hσ, hidx]

private theorem parent_childVertex {v : Vertex W c} {idx : Fin (2 * W)}
    (h : F.isChild v idx = true) :
    F.parent (F.childVertex v idx) = some v := by
  rw [parent, (F.parentWithIdx_eq_some_iff).mpr ⟨h, rfl⟩]
  rfl

private theorem childVertex_inj_on_isChild {v : Vertex W c} {i j : Fin (2 * W)}
    (hi : F.isChild v i = true) (hj : F.isChild v j = true)
    (heq : F.childVertex v i = F.childVertex v j) : i = j := by
  have h1 := (F.parentWithIdx_eq_some_iff).mpr ⟨hi, rfl⟩
  have h2 := (F.parentWithIdx_eq_some_iff).mpr ⟨hj, heq.symm⟩
  rw [h1] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).2

/-! ### Reversible Euler tour (`tourNext` and `tourPrev`) -/

/-- Least valid child index `idx ≥ lo` of `v`. -/
def firstChildFrom (v : Vertex W c) (lo : ℕ) : Option (Fin (2 * W)) :=
  (List.finRange (2 * W)).find? fun idx => decide (lo ≤ idx.val) && F.isChild v idx

/-- Greatest valid child index `idx < hi` of `v`. -/
def lastChildBelow (v : Vertex W c) (hi : ℕ) : Option (Fin (2 * W)) :=
  (List.finRange (2 * W)).reverse.find? fun idx => decide (idx.val < hi) && F.isChild v idx

theorem firstChildFrom_eq_some_iff {v : Vertex W c} {lo : ℕ} {idx : Fin (2 * W)} :
    F.firstChildFrom v lo = some idx ↔
      lo ≤ idx.val ∧ F.isChild v idx = true ∧
        ∀ j : Fin (2 * W), lo ≤ j.val → j.val < idx.val → F.isChild v j = false := by
  unfold firstChildFrom
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpred, i, hi, hget, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    have hival : i = idx.val := by
      have := congrArg Fin.val hget
      simpa using this
    refine ⟨hpred.1, hpred.2, fun j hjlo hjlt => ?_⟩
    have hnot := hmin j.val (by omega)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
    exact hnot.resolve_left (not_not.mpr hjlo)
  · rintro ⟨hlo, hch, hmin⟩
    refine ⟨by simp [hlo, hch], idx.val, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hjlo : lo ≤ j
    · exact Or.inr (hmin ⟨j, by omega⟩ hjlo hj)
    · exact Or.inl hjlo

theorem firstChildFrom_eq_none_iff {v : Vertex W c} {lo : ℕ} :
    F.firstChildFrom v lo = none ↔
      ∀ j : Fin (2 * W), lo ≤ j.val → F.isChild v j = false := by
  simp only [firstChildFrom, List.find?_eq_none, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact ⟨fun h j hj => Bool.eq_false_iff.mpr (h j hj),
    fun h j hj hc => by rw [h j hj] at hc; exact Bool.false_ne_true hc⟩

theorem lastChildBelow_eq_some_iff {v : Vertex W c} {hi : ℕ} {idx : Fin (2 * W)} :
    F.lastChildBelow v hi = some idx ↔
      idx.val < hi ∧ F.isChild v idx = true ∧
        ∀ j : Fin (2 * W), idx.val < j.val → j.val < hi → F.isChild v j = false := by
  unfold lastChildBelow
  rw [List.find?_eq_some_iff_getElem]
  have hrev (k : ℕ) (hk : k < 2 * W) :
      ((List.finRange (2 * W)).reverse[k]'(by simp [hk])).val = 2 * W - 1 - k := by
    rw [List.getElem_reverse]
    simp
  constructor
  · rintro ⟨hpred, i, hil, hget, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    have hi_eq : idx.val = 2 * W - 1 - i := by
      have := congrArg Fin.val hget
      rw [hrev i (by simpa using hil)] at this
      exact this.symm
    refine ⟨hpred.1, hpred.2, fun j hjgt hjlt => ?_⟩
    have hnot := hmin (2 * W - 1 - j.val) (by omega)
    have heq : (List.finRange (2 * W)).reverse[2 * W - 1 - j.val]'(by simp; omega) = j := by
      refine Fin.ext ?_
      rw [hrev _ (by omega)]
      omega
    rw [heq] at hnot
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
    exact hnot.resolve_left (not_not.mpr hjlt)
  · rintro ⟨hlt, hch, hmax⟩
    refine ⟨by simp [hlt, hch], 2 * W - 1 - idx.val, by simp; omega,
      Fin.ext (by rw [hrev _ (by omega)]; omega), fun k hk => ?_⟩
    set j := (List.finRange (2 * W)).reverse[k]'(by simp; omega)
    have hjval : j.val = 2 * W - 1 - k := hrev k (by omega)
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hjlt : j.val < hi
    · exact Or.inr (hmax j (by omega) hjlt)
    · exact Or.inl hjlt

theorem lastChildBelow_eq_none_iff {v : Vertex W c} {hi : ℕ} :
    F.lastChildBelow v hi = none ↔
      ∀ j : Fin (2 * W), j.val < hi → F.isChild v j = false := by
  simp only [lastChildBelow, List.find?_eq_none, List.mem_reverse, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact ⟨fun h j hj => Bool.eq_false_iff.mpr (h j hj),
    fun h j hj hc => by rw [h j hj] at hc; exact Bool.false_ne_true hc⟩

/-- Forward Euler-tour step on `Vertex W c × Bool` (`true` = entering `v`, `false` = leaving `v`).
Always total and bijective on the entire vertex space. -/
@[expose] def tourNext : Vertex W c × Bool → Vertex W c × Bool
  | (v, true) =>
    match F.firstChildFrom v 0 with
    | some idx => (F.childVertex v idx, true)
    | none => (v, false)
  | (v, false) =>
    match F.parentWithIdx v with
    | none => (v, true)
    | some (p, idx) =>
      match F.firstChildFrom p (idx.val + 1) with
      | some idx' => (F.childVertex p idx', true)
      | none => (p, false)

/-- Backward Euler-tour step on `Vertex W c × Bool`: exact inverse of `tourNext`. -/
@[expose] def tourPrev : Vertex W c × Bool → Vertex W c × Bool
  | (v, true) =>
    match F.parentWithIdx v with
    | none => (v, false)
    | some (p, idx) =>
      match F.lastChildBelow p idx.val with
      | some idx' => (F.childVertex p idx', false)
      | none => (p, true)
  | (v, false) =>
    match F.lastChildBelow v (2 * W) with
    | some idx => (F.childVertex v idx, false)
    | none => (v, true)

/-- **`tourPrev` is a left inverse of `tourNext`** on the entire vertex space (even with cycles). -/
theorem tourPrev_tourNext (x : Vertex W c × Bool) : F.tourPrev (F.tourNext x) = x := by
  rcases x with ⟨v, _ | _⟩
  · dsimp only [tourNext]
    cases hp : F.parentWithIdx v with
    | none => simp [tourPrev, hp]
    | some pi =>
      rcases pi with ⟨p, idx⟩
      obtain ⟨hch, hcv⟩ := (F.parentWithIdx_eq_some_iff).mp hp
      cases hnext : F.firstChildFrom p (idx.val + 1) with
      | none =>
        have hno := (F.firstChildFrom_eq_none_iff).mp hnext
        have hlast : F.lastChildBelow p (2 * W) = some idx :=
          (F.lastChildBelow_eq_some_iff).mpr ⟨idx.isLt, hch, fun j hj _ => hno j (by omega)⟩
        simp [tourPrev, hnext, hlast, hcv]
      | some idx' =>
        obtain ⟨hge, hch', hmin⟩ := (F.firstChildFrom_eq_some_iff).mp hnext
        have hp' : F.parentWithIdx (F.childVertex p idx') = some (p, idx') :=
          (F.parentWithIdx_eq_some_iff).mpr ⟨hch', rfl⟩
        have hprev : F.lastChildBelow p idx'.val = some idx :=
          (F.lastChildBelow_eq_some_iff).mpr
            ⟨by omega, hch, fun j hj1 hj2 => hmin j (by omega) hj2⟩
        simp [tourPrev, hnext, hp', hprev, hcv]
  · dsimp only [tourNext]
    cases hfc : F.firstChildFrom v 0 with
    | none =>
      have hno := (F.firstChildFrom_eq_none_iff).mp hfc
      have hlc : F.lastChildBelow v (2 * W) = none :=
        (F.lastChildBelow_eq_none_iff).mpr fun j _ => hno j (Nat.zero_le _)
      simp [tourPrev, hlc]
    | some idx =>
      obtain ⟨_, hch, hmin⟩ := (F.firstChildFrom_eq_some_iff).mp hfc
      have hp : F.parentWithIdx (F.childVertex v idx) = some (v, idx) :=
        (F.parentWithIdx_eq_some_iff).mpr ⟨hch, rfl⟩
      have hprev : F.lastChildBelow v idx.val = none :=
        (F.lastChildBelow_eq_none_iff).mpr fun j hj => hmin j (Nat.zero_le _) hj
      simp [tourPrev, hp, hprev]

/-- **`tourPrev` is a right inverse of `tourNext`** on the entire vertex space. -/
theorem tourNext_tourPrev (x : Vertex W c × Bool) : F.tourNext (F.tourPrev x) = x := by
  rcases x with ⟨v, _ | _⟩
  · dsimp only [tourPrev]
    cases hlc : F.lastChildBelow v (2 * W) with
    | none =>
      have hno := (F.lastChildBelow_eq_none_iff).mp hlc
      have hfc : F.firstChildFrom v 0 = none :=
        (F.firstChildFrom_eq_none_iff).mpr fun j _ => hno j j.isLt
      simp [tourNext, hfc]
    | some idx =>
      obtain ⟨_, hch, hmax⟩ := (F.lastChildBelow_eq_some_iff).mp hlc
      have hp : F.parentWithIdx (F.childVertex v idx) = some (v, idx) :=
        (F.parentWithIdx_eq_some_iff).mpr ⟨hch, rfl⟩
      have hnext : F.firstChildFrom v (idx.val + 1) = none :=
        (F.firstChildFrom_eq_none_iff).mpr fun j hj => hmax j (by omega) j.isLt
      simp [tourNext, hp, hnext]
  · dsimp only [tourPrev]
    cases hp : F.parentWithIdx v with
    | none => simp [tourNext, hp]
    | some pi =>
      rcases pi with ⟨p, idx⟩
      obtain ⟨hch, hcv⟩ := (F.parentWithIdx_eq_some_iff).mp hp
      cases hprev : F.lastChildBelow p idx.val with
      | none =>
        have hno := (F.lastChildBelow_eq_none_iff).mp hprev
        have hfc : F.firstChildFrom p 0 = some idx :=
          (F.firstChildFrom_eq_some_iff).mpr ⟨Nat.zero_le _, hch, fun j _ hj => hno j hj⟩
        simp [tourNext, hprev, hfc, hcv]
      | some idx' =>
        obtain ⟨hlt, hch', hmax⟩ := (F.lastChildBelow_eq_some_iff).mp hprev
        have hp' : F.parentWithIdx (F.childVertex p idx') = some (p, idx') :=
          (F.parentWithIdx_eq_some_iff).mpr ⟨hch', rfl⟩
        have hnext : F.firstChildFrom p (idx'.val + 1) = some idx :=
          (F.firstChildFrom_eq_some_iff).mpr
            ⟨by omega, hch, fun j hj1 hj2 => hmax j (by omega) hj2⟩
        simp [tourNext, hprev, hp', hnext, hcv]

theorem tourPrev_iterate_tourNext (t : ℕ) (x : Vertex W c × Bool) :
    F.tourPrev^[t] (F.tourNext^[t] x) = x :=
  Function.LeftInverse.iterate F.tourPrev_tourNext t x

theorem tourNext_iterate_tourPrev (t : ℕ) (x : Vertex W c × Bool) :
    F.tourNext^[t] (F.tourPrev^[t] x) = x :=
  Function.LeftInverse.iterate F.tourNext_tourPrev t x

/-! ### In-trees, disjointness, and Markov existence of a small tree -/

/-- Iterate `F.parent` `d` times from `v`. -/
private def parentIter (F : LocalCatForest W c) : ℕ → Vertex W c → Option (Vertex W c)
  | 0, v => some v
  | d + 1, v => (parentIter F d v).bind F.parent

private theorem parentIter_add (d₁ d₂ : ℕ) (v : Vertex W c) :
    F.parentIter (d₁ + d₂) v = (F.parentIter d₁ v).bind (F.parentIter d₂) := by
  induction d₂ with
  | zero => cases F.parentIter d₁ v <;> rfl
  | succ d₂ ih =>
    rw [← Nat.add_assoc, parentIter, ih]
    cases F.parentIter d₁ v <;> rfl

private theorem parentIter_succ_left (d : ℕ) (v : Vertex W c) :
    F.parentIter (d + 1) v = (F.parent v).bind (F.parentIter d) := by
  rw [Nat.add_comm, F.parentIter_add]
  rfl

private theorem parentIter_root_eq_none (τ : Fin c → Bool) {d : ℕ} (hd : 0 < d) :
    F.parentIter d (none, τ) = none := by
  cases d with
  | zero => omega
  | succ d => rw [F.parentIter_succ_left]; rfl

/-- `v` belongs to the in-tree rooted at `(none, τ)` if iterating `parent` reaches `(none, τ)`. -/
def InTree (τ : Fin c → Bool) (v : Vertex W c) : Prop :=
  ∃ d, F.parentIter d v = some (none, τ)

theorem root_inTree (τ : Fin c → Bool) : F.InTree τ (none, τ) := ⟨0, rfl⟩

theorem inTree_of_parent {τ : Fin c → Bool} {u v : Vertex W c}
    (hp : F.parent u = some v) (hv : F.InTree τ v) : F.InTree τ u := by
  obtain ⟨d, hd⟩ := hv
  exact ⟨d + 1, by rw [F.parentIter_succ_left, hp]; exact hd⟩

/-- Structural induction on membership in the in-tree rooted at `(none, τ)`. -/
theorem InTree.induction {F : LocalCatForest W c} {τ : Fin c → Bool} {motive : Vertex W c → Prop}
    (root : motive (none, τ))
    (parent : ∀ {u v : Vertex W c}, F.parent u = some v → F.InTree τ v → motive v → motive u)
    {v : Vertex W c} (hv : F.InTree τ v) : motive v := by
  obtain ⟨d, hd⟩ := hv
  induction d generalizing v with
  | zero =>
    change some v = some (none, τ) at hd
    cases Option.some.inj hd
    exact root
  | succ d ih =>
    rw [F.parentIter_succ_left] at hd
    cases hp : F.parent v with
    | none =>
      rw [hp] at hd
      cases hd
    | some w =>
      rw [hp] at hd
      exact parent hp ⟨d, hd⟩ (ih hd)

/-- **Disjointness of rooted trees**: distinct roots `(none, τ₁)` and `(none, τ₂)`
have disjoint in-trees. -/
private theorem inTree_disjoint {τ₁ τ₂ : Fin c → Bool} {v : Vertex W c}
    (h1 : F.InTree τ₁ v) (h2 : F.InTree τ₂ v) : τ₁ = τ₂ := by
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  wlog hle : d₁ ≤ d₂ generalizing τ₁ τ₂ d₁ d₂ with H
  · exact (H d₂ hd₂ d₁ hd₁ (by omega)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [hd₁] at hd₂
    exact (Prod.mk.inj (Option.some.inj hd₂)).2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, show d₁ + k + 1 = d₁ + (k + 1) by omega, F.parentIter_add, hd₁] at hd₂
    simp [F.parentIter_root_eq_none τ₁ (Nat.succ_pos k)] at hd₂

/-- The finite set of all vertices in the in-tree rooted at `(none, τ)`. -/
noncomputable def treeFinset (τ : Fin c → Bool) : Finset (Vertex W c) :=
  open scoped Classical in Finset.univ.filter fun v => F.InTree τ v

theorem mem_treeFinset {τ : Fin c → Bool} {v : Vertex W c} :
    v ∈ F.treeFinset τ ↔ F.InTree τ v := by
  classical simp [treeFinset]

private theorem treeFinset_disjoint {τ₁ τ₂ : Fin c → Bool} (h : τ₁ ≠ τ₂) :
    Disjoint (F.treeFinset τ₁) (F.treeFinset τ₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    h (F.inTree_disjoint (F.mem_treeFinset.mp h1) (F.mem_treeFinset.mp h2))

/-- **Average tree-size bound**: summing tree sizes over all `τ : Fin c → Bool`
gives at most `(W + 1) * 2 ^ c`. -/
theorem sum_treeFinset_card_le :
    ∑ τ : Fin c → Bool, (F.treeFinset τ).card ≤ (W + 1) * 2 ^ c := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin c → Bool))) F.treeFinset :=
    fun _ _ _ _ hne => F.treeFinset_disjoint hne
  rw [← Finset.card_biUnion hdisj]
  calc (Finset.univ.biUnion F.treeFinset).card
      ≤ Fintype.card (Vertex W c) := Finset.card_le_univ _
    _ = (W + 1) * 2 ^ c := by
        simp [Vertex, Fintype.card_prod, Fintype.card_option]

/-- **Markov existence of a small tree**: whenever `W + 1 < K`, some catalyst `τ : Fin c → Bool`
has `|treeFinset τ| < K`. -/
theorem exists_treeFinset_card_lt {K : ℕ} (hK : W + 1 < K) :
    ∃ τ : Fin c → Bool, (F.treeFinset τ).card < K := by
  by_contra hall
  push Not at hall
  have hsum : K * 2 ^ c ≤ ∑ τ : Fin c → Bool, (F.treeFinset τ).card := by
    calc K * 2 ^ c = ∑ _τ : Fin c → Bool, K := by simp [mul_comm]
      _ ≤ ∑ τ : Fin c → Bool, (F.treeFinset τ).card :=
        Finset.sum_le_sum fun τ _ => hall τ
  have hle := hsum.trans F.sum_treeFinset_card_le
  have hlt : (W + 1) * 2 ^ c < K * 2 ^ c :=
    Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos c)
  omega

/-! ### Subtree Euler-tour bijection and discovery-rank compression -/

/-- Subtree of all vertices whose `parent`-chain reaches `v`. -/
private noncomputable def subtreeFinset (v : Vertex W c) : Finset (Vertex W c) :=
  open scoped Classical in Finset.univ.filter fun u => ∃ d, F.parentIter d u = some v

private theorem mem_subtreeFinset {u v : Vertex W c} :
    u ∈ F.subtreeFinset v ↔ ∃ d, F.parentIter d u = some v := by
  classical simp [subtreeFinset]

private theorem subtreeFinset_root (τ : Fin c → Bool) :
    F.subtreeFinset (none, τ) = F.treeFinset τ := by
  ext u; simp [mem_subtreeFinset, mem_treeFinset, InTree]

private theorem parentIter_ne_self_of_inTree {τ : Fin c → Bool} {v : Vertex W c}
    (hv : F.InTree τ v) {d : ℕ} (hd : 0 < d) : F.parentIter d v ≠ some v := by
  intro heq
  obtain ⟨m, hm⟩ := hv
  have hloop : ∀ r, F.parentIter (r * d) v = some v := by
    intro r
    induction r with
    | zero =>
      rw [Nat.zero_mul]
      rfl
    | succ r ih =>
      rw [Nat.succ_mul, F.parentIter_add, ih]
      exact heq
  have hbig : F.parentIter ((m + 1) * d) v = some v := hloop (m + 1)
  have hge : m < (m + 1) * d :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hge
  rw [hk, show m + k + 1 = m + (k + 1) by omega, F.parentIter_add, hm] at hbig
  simp [F.parentIter_root_eq_none τ (Nat.succ_pos k)] at hbig

private theorem subtreeFinset_child_disjoint {τ : Fin c → Bool} {v : Vertex W c}
    (hv : F.InTree τ v) {i j : Fin (2 * W)} (hi : F.isChild v i = true)
    (hj : F.isChild v j = true) (hne : i ≠ j) :
    Disjoint (F.subtreeFinset (F.childVertex v i)) (F.subtreeFinset (F.childVertex v j)) := by
  refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
  obtain ⟨d₁, hd₁⟩ := F.mem_subtreeFinset.mp hu1
  obtain ⟨d₂, hd₂⟩ := F.mem_subtreeFinset.mp hu2
  wlog hle : d₁ ≤ d₂ generalizing i j d₁ d₂
  · exact this hj hi hne.symm hu2 hu1 d₂ hd₂ d₁ hd₁ (by omega)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [hd₁] at hd₂
    exact hne (F.childVertex_inj_on_isChild hi hj (Option.some.inj hd₂))
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, show d₁ + k + 1 = d₁ + (k + 1) by omega, F.parentIter_add, hd₁, Option.bind_some,
      F.parentIter_succ_left, F.parent_childVertex hi, Option.bind_some] at hd₂
    have hcycle : F.parentIter (k + 1) v = some v := by
      rw [parentIter, hd₂]
      exact F.parent_childVertex hj
    exact F.parentIter_ne_self_of_inTree hv (Nat.succ_pos k) hcycle

private theorem self_notMem_subtreeFinset_child {τ : Fin c → Bool} {v : Vertex W c}
    (hv : F.InTree τ v) {i : Fin (2 * W)} (hi : F.isChild v i = true) :
    v ∉ F.subtreeFinset (F.childVertex v i) := by
  intro hmem
  obtain ⟨d, hd⟩ := F.mem_subtreeFinset.mp hmem
  have hcycle : F.parentIter (d + 1) v = some v := by
    rw [parentIter, hd]
    exact F.parent_childVertex hi
  exact F.parentIter_ne_self_of_inTree hv (Nat.succ_pos d) hcycle

private def childrenList (v : Vertex W c) : List (Fin (2 * W)) :=
  (List.finRange (2 * W)).filter (F.isChild v)

private theorem mem_childrenList {v : Vertex W c} {i : Fin (2 * W)} :
    i ∈ F.childrenList v ↔ F.isChild v i = true := by
  simp [childrenList]

private theorem childrenList_nodup (v : Vertex W c) : (F.childrenList v).Nodup :=
  (List.nodup_finRange _).filter _

private theorem childrenList_sorted (v : Vertex W c) :
    (F.childrenList v).Pairwise (fun a b => a.val < b.val) :=
  (List.pairwise_lt_finRange _).filter _

private theorem subtreeFinset_eq_insert_biUnion {v : Vertex W c} :
    F.subtreeFinset v =
      insert v ((F.childrenList v).toFinset.biUnion
        fun i => F.subtreeFinset (F.childVertex v i)) := by
  ext u
  simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, mem_childrenList,
    mem_subtreeFinset]
  constructor
  · rintro ⟨d, hd⟩
    cases d with
    | zero =>
      left
      exact Option.some.inj hd
    | succ d =>
      right
      rw [parentIter] at hd
      cases hpre : F.parentIter d u with
      | none => simp [hpre] at hd
      | some w =>
        simp only [hpre, Option.bind_some, parent, Option.map_eq_some_iff] at hd
        obtain ⟨⟨v', idx⟩, hpwi, rfl⟩ := hd
        obtain ⟨hch, hcv⟩ := (F.parentWithIdx_eq_some_iff).mp hpwi
        exact ⟨idx, hch, d, hcv.symm ▸ hpre⟩
  · rintro (rfl | ⟨idx, hch, d, hd⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨d + 1, by rw [parentIter, hd]; exact F.parent_childVertex hch⟩

private theorem iterate_sub_of_eq {α : Type*} {f : α → α} {x y : α} {k t : ℕ}
    (hk : f^[k] x = y) (ht : k ≤ t) : f^[t] x = f^[t - k] y := by
  conv_lhs => rw [show t = (t - k) + k by omega]
  rw [Function.iterate_add_apply, hk]

/-- Euler-tour segment property: starting at `x`, `T` steps of `tourNext` end at `y` (at step
`T - 1`), stay within `S`, visit every `(w, dir)` with `w ∈ S`, and enter before leaving. -/
private def TourSegmentProp (x : Vertex W c × Bool) (T : ℕ) (S : Finset (Vertex W c))
    (y : Vertex W c × Bool) : Prop :=
  F.tourNext^[T - 1] x = y ∧
  (∀ t < T, (F.tourNext^[t] x).1 ∈ S) ∧
  (∀ w ∈ S, ∀ dir : Bool, ∃ t < T, F.tourNext^[t] x = (w, dir)) ∧
  (∀ t < T, (F.tourNext^[t] x).2 = false →
    ∃ t' < t, F.tourNext^[t'] x = ((F.tourNext^[t] x).1, true))

/-- Concatenate two adjacent Euler-tour segments linked by `F.tourNext y₁ = x₂`. -/
private theorem tourSegment_append {x₁ y₁ x₂ y₂ : Vertex W c × Bool} {T₁ T₂ : ℕ}
    {S₁ S₂ : Finset (Vertex W c)} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hlink : F.tourNext y₁ = x₂)
    (h1 : F.TourSegmentProp x₁ T₁ S₁ y₁) (h2 : F.TourSegmentProp x₂ T₂ S₂ y₂) :
    F.TourSegmentProp x₁ (T₁ + T₂) (S₁ ∪ S₂) y₂ := by
  classical
  obtain ⟨h1_end, h1_in, h1_cov, h1_ord⟩ := h1
  obtain ⟨h2_end, h2_in, h2_cov, h2_ord⟩ := h2
  have hstart : F.tourNext^[T₁] x₁ = x₂ := by
    rw [show T₁ = (T₁ - 1) + 1 by omega, Function.iterate_succ_apply', h1_end, hlink]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show T₁ + T₂ - 1 = (T₂ - 1) + T₁ by omega, Function.iterate_add_apply, hstart, h2_end]
  · intro t ht
    by_cases hlt : t < T₁
    · exact Finset.mem_union_left _ (h1_in t hlt)
    · rw [iterate_sub_of_eq hstart (by omega)]
      exact Finset.mem_union_right _ (h2_in (t - T₁) (by omega))
  · intro w hw dir
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · obtain ⟨t, ht, hteq⟩ := h1_cov w hw1 dir
      exact ⟨t, by omega, hteq⟩
    · obtain ⟨t, ht, hteq⟩ := h2_cov w hw2 dir
      exact ⟨t + T₁, by omega, by rw [Function.iterate_add_apply, hstart, hteq]⟩
  · intro t ht hdir
    by_cases hlt : t < T₁
    · exact h1_ord t hlt hdir
    · rw [iterate_sub_of_eq hstart (by omega)] at hdir ⊢
      obtain ⟨t', ht', ht'eq⟩ := h2_ord (t - T₁) (by omega) hdir
      exact ⟨t' + T₁, by omega, by rw [Function.iterate_add_apply, hstart, ht'eq]⟩

/-- Wrap a children-chain segment `x → y` with entering `(v, true)` at step `0` and leaving
`(v, false)` at step `T + 1`. -/
private theorem tourSegment_wrap {v : Vertex W c} {x y : Vertex W c × Bool} {T : ℕ}
    {S : Finset (Vertex W c)} (hT : 0 < T) (h0 : F.tourNext (v, true) = x)
    (hend : F.tourNext y = (v, false)) (hseg : F.TourSegmentProp x T S y) :
    F.TourSegmentProp (v, true) (T + 2) (insert v S) (v, false) := by
  obtain ⟨hseg_end, hseg_in, hseg_cov, hseg_ord⟩ := hseg
  have hfin : F.tourNext^[T + 1] (v, true) = (v, false) := by
    rw [show T + 1 = 1 + (T - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
      Function.iterate_add_apply, Function.iterate_one, h0, hseg_end, hend]
  refine ⟨hfin, fun t ht => ?_, fun u hu dir => ?_, fun t ht hdir => ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact Finset.mem_insert_self _ _
    · by_cases hlt : t ≤ T
      · rw [iterate_sub_of_eq (k := 1) (by simpa using h0) (by omega)]
        exact Finset.mem_insert_of_mem (hseg_in (t - 1) (by omega))
      · rw [show t = T + 1 by omega, hfin]
        exact Finset.mem_insert_self _ _
  · rcases Finset.mem_insert.mp hu with rfl | huS
    · cases dir
      · exact ⟨T + 1, by omega, hfin⟩
      · exact ⟨0, by omega, rfl⟩
    · obtain ⟨t, ht, hteq⟩ := hseg_cov u huS dir
      exact ⟨t + 1, by omega, by rw [Function.iterate_add_apply, Function.iterate_one, h0, hteq]⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact absurd hdir.symm Bool.false_ne_true
    · by_cases hlt : t ≤ T
      · rw [iterate_sub_of_eq (k := 1) (by simpa using h0) (by omega)] at hdir ⊢
        obtain ⟨t', ht', ht'eq⟩ := hseg_ord (t - 1) (by omega) hdir
        exact ⟨t' + 1, by omega,
          by rw [Function.iterate_add_apply, Function.iterate_one, h0, ht'eq]⟩
      · exact ⟨0, by omega, by rw [show t = T + 1 by omega, hfin]; rfl⟩

/-- Euler-tour specification bundled for a single subtree rooted at `u`. -/
private abbrev SubtreeTourProp (u : Vertex W c) : Prop :=
  F.TourSegmentProp (u, true) (2 * (F.subtreeFinset u).card) (F.subtreeFinset u) (u, false)

/-- Induction on a nonempty suffix of `F.childrenList v` threading `tourNext` across consecutive
subtrees via `tourSegment_append`. -/
private theorem tourNext_children_chain {v : Vertex W c}
    (hsub : ∀ i ∈ F.childrenList v, F.SubtreeTourProp (F.childVertex v i)) :
    ∀ (a : Fin (2 * W)) (rest : List (Fin (2 * W))),
      (∀ i ∈ a :: rest, i ∈ F.childrenList v) →
      (a :: rest).Pairwise (fun x y => x.val < y.val) →
      (∀ j : Fin (2 * W), F.isChild v j = true →
        ∀ x ∈ a :: rest, x.val < j.val → j ∈ a :: rest) →
      F.TourSegmentProp (F.childVertex v a, true)
        (2 * ((a :: rest).map fun i => (F.subtreeFinset (F.childVertex v i)).card).sum)
        ((a :: rest).toFinset.biUnion fun i => F.subtreeFinset (F.childVertex v i))
        (F.childVertex v ((a :: rest).getLast (by simp)), false)
  | a, [], hmem, _, _ => by
    simpa using hsub a (hmem a (by simp))
  | a, b :: rest2, hmem, hpw, htail => by
    have ha_mem := hmem a (by simp)
    have hb_mem := hmem b (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hnext_ab : F.firstChildFrom v (a.val + 1) = some b := by
      refine (F.firstChildFrom_eq_some_iff).mpr
        ⟨by have := hpw_cons.1 b (by simp); omega, F.mem_childrenList.mp hb_mem, fun j h1 h2 => ?_⟩
      by_contra hne
      have hjmem := htail j (Bool.eq_true_of_not_eq_false hne) a (by simp) (by omega)
      rcases List.mem_cons.mp hjmem with rfl | hjr
      · omega
      · rcases List.mem_cons.mp hjr with rfl | hjr2
        · omega
        · have := (List.pairwise_cons.mp hpw_cons.2).1 j hjr2
          omega
    have hstep_ab : F.tourNext (F.childVertex v a, false) = (F.childVertex v b, true) := by
      simp [tourNext, (F.parentWithIdx_eq_some_iff).mpr ⟨F.mem_childrenList.mp ha_mem, rfl⟩,
        hnext_ab]
    have htail' : ∀ j : Fin (2 * W), F.isChild v j = true →
        ∀ x ∈ b :: rest2, x.val < j.val → j ∈ b :: rest2 := fun j hj x hx hxj =>
      (List.mem_cons.mp (htail j hj x (List.mem_cons_of_mem _ hx) hxj)).resolve_left fun hja => by
        have := hpw_cons.1 x hx
        omega
    have hrec := tourNext_children_chain hsub b rest2
      (fun i hi => hmem i (List.mem_cons_of_mem _ hi)) hpw_cons.2 htail'
    have hpos_a : 0 < 2 * (F.subtreeFinset (F.childVertex v a)).card := by
      have := Finset.card_pos.mpr ⟨F.childVertex v a, F.mem_subtreeFinset.mpr ⟨0, rfl⟩⟩
      omega
    have hpos_r : 0 < 2 * ((b :: rest2).map fun i =>
        (F.subtreeFinset (F.childVertex v i)).card).sum := by
      have := Finset.card_pos.mpr ⟨F.childVertex v b, F.mem_subtreeFinset.mpr ⟨0, rfl⟩⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    have happ := F.tourSegment_append hpos_a hpos_r hstep_ab (hsub a ha_mem) hrec
    have hset : F.subtreeFinset (F.childVertex v a) ∪
        ((b :: rest2).toFinset.biUnion fun i => F.subtreeFinset (F.childVertex v i)) =
        ((a :: b :: rest2).toFinset.biUnion fun i => F.subtreeFinset (F.childVertex v i)) := by
      simp [Finset.biUnion_insert]
    simpa [List.map_cons, List.sum_cons, Nat.mul_add, hset] using happ

private theorem subtreeFinset_card_eq {τ : Fin c → Bool} {v : Vertex W c} (hv : F.InTree τ v) :
    (F.subtreeFinset v).card =
      1 + ((F.childrenList v).map fun i => (F.subtreeFinset (F.childVertex v i)).card).sum := by
  have hdisj : Set.PairwiseDisjoint (↑(F.childrenList v).toFinset)
      (fun i => F.subtreeFinset (F.childVertex v i)) := fun i hi j hj hne =>
    F.subtreeFinset_child_disjoint hv
      (F.mem_childrenList.mp (List.mem_toFinset.mp hi))
      (F.mem_childrenList.mp (List.mem_toFinset.mp hj)) hne
  have hnotmem : v ∉ (F.childrenList v).toFinset.biUnion
      (fun i => F.subtreeFinset (F.childVertex v i)) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, mem_childrenList, not_exists, not_and]
    exact fun i hi => F.self_notMem_subtreeFinset_child hv hi
  rw [F.subtreeFinset_eq_insert_biUnion, Finset.card_insert_of_notMem hnotmem,
    Finset.card_biUnion hdisj, List.sum_toFinset _ (F.childrenList_nodup v), Nat.add_comm]

/-- **Subtree Euler-tour traversal**: starting at `(v, true)` for any `v ∈ treeFinset τ` with
subtree size `S = |subtreeFinset v|`, `tourNext` reaches `(v, false)` in `2 * S - 1` steps,
visits every `(u, dir)` with `u ∈ subtreeFinset v` during steps `0, …, 2 * S - 1`, and enters
every vertex strictly before leaving it. -/
private theorem tourNext_subtree_spec {τ : Fin c → Bool} (v : Vertex W c) (hv : F.InTree τ v) :
    F.SubtreeTourProp v := by
  induction hS : (F.subtreeFinset v).card using Nat.strong_induction_on generalizing v with
  | _ S ih =>
    have hcard_eq := F.subtreeFinset_card_eq hv
    cases hcs : F.childrenList v with
    | nil =>
      have hS1 : (F.subtreeFinset v).card = 1 := by simpa [hcs] using hcard_eq
      have hfc : F.firstChildFrom v 0 = none := (F.firstChildFrom_eq_none_iff).mpr fun j _ => by
        by_contra hne
        have hj : j ∈ F.childrenList v := F.mem_childrenList.mpr (Bool.eq_true_of_not_eq_false hne)
        simp [hcs] at hj
      have hstep : F.tourNext (v, true) = (v, false) := by simp [tourNext, hfc]
      refine ⟨by simpa [hS1] using hstep, fun t ht => ?_, fun u hu dir => ?_, fun t ht hdir => ?_⟩
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact F.mem_subtreeFinset.mpr ⟨0, rfl⟩
        · rw [Function.iterate_one, hstep]
          exact F.mem_subtreeFinset.mpr ⟨0, rfl⟩
      · rw [F.subtreeFinset_eq_insert_biUnion, hcs] at hu
        obtain rfl : u = v := by simpa using hu
        cases dir
        · exact ⟨1, by omega, by simpa using hstep⟩
        · exact ⟨0, by omega, rfl⟩
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact absurd hdir.symm Bool.false_ne_true
        · exact ⟨0, by omega, by rw [Function.iterate_one, hstep]; rfl⟩
    | cons a rest =>
      have hsub : ∀ i ∈ F.childrenList v, F.SubtreeTourProp (F.childVertex v i) := fun i hi => by
        have hle : (F.subtreeFinset (F.childVertex v i)).card ≤
            ((F.childrenList v).map fun j => (F.subtreeFinset (F.childVertex v j)).card).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
        exact ih _ (by omega) (F.childVertex v i)
          (F.inTree_of_parent (F.parent_childVertex (F.mem_childrenList.mp hi)) hv) rfl
      have hpw := hcs ▸ F.childrenList_sorted v
      have hfc : F.firstChildFrom v 0 = some a := by
        refine (F.firstChildFrom_eq_some_iff).mpr
          ⟨Nat.zero_le _, F.mem_childrenList.mp (by simp [hcs]), fun j _ hj => ?_⟩
        by_contra hne
        have hjm : j ∈ a :: rest := hcs ▸ F.mem_childrenList.mpr (Bool.eq_true_of_not_eq_false hne)
        rcases List.mem_cons.mp hjm with rfl | hjr
        · omega
        · have := (List.pairwise_cons.mp hpw).1 j hjr
          omega
      set lastC := (a :: rest).getLast (by simp)
      have hno_after : F.firstChildFrom v (lastC.val + 1) = none := by
        refine (F.firstChildFrom_eq_none_iff).mpr fun j hj => ?_
        by_contra hne
        have hjm : j ∈ a :: rest := hcs ▸ F.mem_childrenList.mpr (Bool.eq_true_of_not_eq_false hne)
        have hle : j ≤ lastC :=
          (hpw.imp fun {x y} (h : x.val < y.val) => show x ≤ y from le_of_lt h).rel_getLast hjm
        exact Nat.not_lt_of_ge hle hj
      have hstep_end : F.tourNext (F.childVertex v lastC, false) = (v, false) := by
        have hlc : F.isChild v lastC = true :=
          F.mem_childrenList.mp (by rw [hcs]; exact List.getLast_mem _)
        simp [tourNext, (F.parentWithIdx_eq_some_iff).mpr ⟨hlc, rfl⟩, hno_after]
      have hchain := F.tourNext_children_chain hsub a rest (fun i hi => by rw [hcs]; exact hi) hpw
        (fun j hj _ _ _ => hcs ▸ F.mem_childrenList.mpr hj)
      have hpos : 0 < 2 * ((a :: rest).map fun i =>
          (F.subtreeFinset (F.childVertex v i)).card).sum := by
        have := Finset.card_pos.mpr ⟨F.childVertex v a, F.mem_subtreeFinset.mpr ⟨0, rfl⟩⟩
        simp only [List.map_cons, List.sum_cons]
        omega
      have hwrap := F.tourSegment_wrap hpos (by simp [tourNext, hfc]) hstep_end hchain
      have hT : 2 * ((a :: rest).map fun i =>
          (F.subtreeFinset (F.childVertex v i)).card).sum + 2 = 2 * (F.subtreeFinset v).card := by
        rw [hcard_eq, hcs]
        omega
      have hset : insert v ((a :: rest).toFinset.biUnion fun i =>
            F.subtreeFinset (F.childVertex v i)) = F.subtreeFinset v := by
        rw [← hcs, ← F.subtreeFinset_eq_insert_biUnion]
      rwa [SubtreeTourProp, ← hT, ← hset]

/-- **Full-tree Euler-tour bijection**: starting at `x₀ = ((none, τ), true)` with
`N = |treeFinset τ|`, `tourNext` visits `(treeFinset τ) × Bool` bijectively in `2 * N` steps and
returns to `x₀` at step `2 * N`. -/
theorem tourNext_tree_spec (τ : Fin c → Bool) :
    let N := (F.treeFinset τ).card
    let x₀ : Vertex W c × Bool := ((none, τ), true)
    F.tourNext^[2 * N] x₀ = x₀ ∧
    (∀ t < 2 * N, (F.tourNext^[t] x₀).1 ∈ F.treeFinset τ) ∧
    (∀ t₁ < 2 * N, ∀ t₂ < 2 * N, F.tourNext^[t₁] x₀ = F.tourNext^[t₂] x₀ → t₁ = t₂) ∧
    (∀ u ∈ F.treeFinset τ, ∀ dir : Bool, ∃ t < 2 * N, F.tourNext^[t] x₀ = (u, dir)) := by
  intro N x₀
  have hroot : F.InTree τ (none, τ) := F.root_inTree τ
  have hsub_eq : F.subtreeFinset (none, τ) = F.treeFinset τ := F.subtreeFinset_root τ
  obtain ⟨hend, hin, hcov, _⟩ := F.tourNext_subtree_spec (none, τ) hroot
  rw [hsub_eq] at hend hin hcov
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨(none, τ), F.mem_treeFinset.mpr hroot⟩
  have hwrap : F.tourNext ((none, τ), false) = x₀ := by simp [tourNext, parentWithIdx, x₀]
  have hret : F.tourNext^[2 * N] x₀ = x₀ := by
    rw [show 2 * N = (2 * N - 1) + 1 by omega, Function.iterate_succ_apply', hend, hwrap]
  let g : Fin (2 * N) → F.treeFinset τ × Bool := fun t =>
    (⟨(F.tourNext^[t.val] x₀).1, hin t.val t.isLt⟩, (F.tourNext^[t.val] x₀).2)
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨u, hu⟩, dir⟩
    obtain ⟨t, ht, hteq⟩ := hcov u hu dir
    exact ⟨⟨t, ht⟩, by simp [g, x₀, hteq]⟩
  have hcard : Fintype.card (Fin (2 * N)) = Fintype.card (F.treeFinset τ × Bool) := by
    simp [Fintype.card_prod, N, mul_comm]
  have hinj := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard⟩).1
  refine ⟨hret, hin, fun t₁ ht₁ t₂ ht₂ heq => ?_, hcov⟩
  have hg : g ⟨t₁, ht₁⟩ = g ⟨t₂, ht₂⟩ := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact congrArg Prod.fst heq
    · dsimp only [g]
      exact congrArg Prod.snd heq
  exact congrArg Fin.val (hinj hg)

/-- For `1 ≤ t < 2 * N`, the Euler tour from `((none, τ), true)` never visits any root-entering
state `((none, _), true)`. -/
theorem tourNext_ne_root_true {τ : Fin c → Bool} {t : ℕ}
    (ht0 : 0 < t) (htN : t < 2 * (F.treeFinset τ).card) :
    ¬ (tourCode (F.tourNext^[t] ((none, τ), true)) = none ∧
      (F.tourNext^[t] ((none, τ), true)).2 = true) := by
  rintro ⟨hnone, hdir⟩
  obtain ⟨_, hin, hinj, _⟩ := F.tourNext_tree_spec τ
  have hmem : (F.tourNext^[t] ((none, τ), true)).1 ∈ F.treeFinset τ := hin t htN
  rcases h1 : (F.tourNext^[t] ((none, τ), true)).1 with ⟨o, σ⟩
  have hcode : o = none := by
    have hpair : F.tourNext^[t] ((none, τ), true) = ((o, σ), true) := Prod.ext h1 hdir
    rwa [hpair, tourCode_mk] at hnone
  simp only [h1] at hmem
  subst hcode
  have hσ : σ = τ :=
    F.inTree_disjoint (F.root_inTree σ) (F.mem_treeFinset.mp hmem)
  rw [hσ] at h1
  have heq : F.tourNext^[t] ((none, τ), true) = F.tourNext^[0] ((none, τ), true) :=
    Prod.ext h1 hdir
  have := hinj t htN 0 (by omega) heq
  omega

/-- Number of entering (`dir = true`) states encountered at steps `1, …, t` of `tourNext`
from `x`. -/
@[expose] def enterCount (F : LocalCatForest W c) (x : Vertex W c × Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => enterCount F x t + if (F.tourNext^[t + 1] x).2 then 1 else 0

theorem enterCount_mono (x : Vertex W c × Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    F.enterCount x t₁ ≤ F.enterCount x t₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [enterCount]
    exact ih.trans (Nat.le_add_right _ _)

private theorem enterCount_strictMono_of_true (x : Vertex W c × Bool) {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (ht₂ : (F.tourNext^[t₂] x).2 = true) :
    F.enterCount x t₁ < F.enterCount x t₂ := by
  have hle : t₁ ≤ t₂ - 1 := by omega
  have h1 := F.enterCount_mono x hle
  have h2 : F.enterCount x t₂ = F.enterCount x (t₂ - 1) + 1 := by
    conv_lhs => rw [show t₂ = (t₂ - 1) + 1 by omega]
    rw [enterCount, show t₂ - 1 + 1 = t₂ by omega, ht₂]
    rfl
  omega

theorem enterCount_le_step (x : Vertex W c × Bool) (t : ℕ) : F.enterCount x t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [enterCount]
    split_ifs <;> omega

private theorem enterCount_eq_filter_card (x : Vertex W c × Bool) (m : ℕ) :
    F.enterCount x m =
      ((Finset.range m).filter fun j => (F.tourNext^[j + 1] x).2 = true).card := by
  induction m with
  | zero =>
    simp only [enterCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
  | succ m ih =>
    rw [enterCount, Finset.range_add_one, Finset.filter_insert, ih]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
        not_false_eq_true]
    · rfl

/-- Total number of `(_, true)` states in steps `1, …, 2 * N - 1` equals `N - 1`. -/
theorem enterCount_full_tree (τ : Fin c → Bool) :
    F.enterCount ((none, τ), true) (2 * (F.treeFinset τ).card - 1) =
      (F.treeFinset τ).card - 1 := by
  classical
  set N := (F.treeFinset τ).card
  set x₀ : Vertex W c × Bool := ((none, τ), true)
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τ)⟩
  rw [F.enterCount_eq_filter_card]
  obtain ⟨_, hin, hinj, hcov⟩ := F.tourNext_tree_spec τ
  have hbij : ((Finset.range (2 * N - 1)).filter fun j => (F.tourNext^[j + 1] x₀).2 = true).card =
      ((F.treeFinset τ).erase (none, τ)).card := by
    refine Finset.card_bij (fun j _ => (F.tourNext^[j + 1] x₀).1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine Finset.mem_erase.mpr ⟨?_, hin (j + 1) (by omega)⟩
      intro hroot
      exact F.tourNext_ne_root_true (Nat.succ_pos j) (by omega)
        ⟨by rw [show F.tourNext^[j + 1] x₀ = ((none, τ), true) from Prod.ext hroot hj.2]; rfl, hj.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      have hfull : F.tourNext^[j₁ + 1] x₀ = F.tourNext^[j₂ + 1] x₀ :=
        Prod.ext heq (hj₁.2.trans hj₂.2.symm)
      have := hinj (j₁ + 1) (by omega) (j₂ + 1) (by omega) hfull
      omega
    · intro u hu
      obtain ⟨hne, hum⟩ := Finset.mem_erase.mp hu
      obtain ⟨t, ht, hteq⟩ := hcov u hum true
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · exact absurd (congrArg Prod.fst hteq).symm hne
        · exact hpos
      have htlt : t < 2 * N - 1 := by
        by_contra hge
        have hsub := (F.tourNext_subtree_spec (none, τ) (F.root_inTree τ)).1
        rw [F.subtreeFinset_root] at hsub
        rw [show t = 2 * N - 1 by omega, hsub] at hteq
        exact Bool.false_ne_true (congrArg Prod.snd hteq)
      exact ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [show t - 1 + 1 = t by omega, hteq]⟩, by
        rw [show t - 1 + 1 = t by omega, hteq]⟩
  rw [hbij, Finset.card_erase_of_mem (F.mem_treeFinset.mpr (F.root_inTree τ))]

/-- **Step bound by pre-order rank**: for every `t : ℕ`, any entering state at step `t` satisfies
`t ≤ 2 * enterCount ((none, τ), true) t`. In particular, reaching any rank `r < K` takes fewer
than `2 * K` Euler-tour steps even when `|treeFinset τ|` is exponentially large. -/
theorem step_le_two_mul_enterCount {τ : Fin c → Bool} {t : ℕ}
    (hdir : (F.tourNext^[t] ((none, τ), true)).2 = true) :
    t ≤ 2 * F.enterCount ((none, τ), true) t := by
  classical
  set N := (F.treeFinset τ).card
  set x₀ : Vertex W c × Bool := ((none, τ), true)
  obtain ⟨hret, _, hinj, _⟩ := F.tourNext_tree_spec τ
  suffices hbase : ∀ t < 2 * N, (F.tourNext^[t] x₀).2 = true → t ≤ 2 * F.enterCount x₀ t by
    have hNpos : 0 < N := Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τ)⟩
    have hent_period : ∀ m, F.enterCount x₀ (2 * N + m) = N + F.enterCount x₀ m := fun m => by
      induction m with
      | zero =>
        rw [show 2 * N + 0 = (2 * N - 1) + 1 by omega, enterCount, enterCount,
          show 2 * N - 1 + 1 = 2 * N by omega, hret, F.enterCount_full_tree]
        simp only [↓reduceIte]
        omega
      | succ m ih =>
        rw [← Nat.add_assoc, enterCount, enterCount, ih,
          show 2 * N + m + 1 = (m + 1) + 2 * N by omega, Function.iterate_add_apply, hret]
        exact Nat.add_assoc _ _ _
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < 2 * N
      · exact hbase t ht hdir
      · have hdir' : (F.tourNext^[t - 2 * N] x₀).2 = true := by
          rwa [show t = (t - 2 * N) + 2 * N by omega, Function.iterate_add_apply, hret] at hdir
        have := ih (t - 2 * N) (by omega) hdir'
        have := (show 2 * N + (t - 2 * N) = t by omega) ▸ hent_period (t - 2 * N)
        omega
  intro t ht hdir
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · omega
  obtain ⟨hend, _, _, hord⟩ := F.tourNext_subtree_spec (none, τ) (F.root_inTree τ)
  rw [F.subtreeFinset_root] at hend hord
  have ht_lt : t < 2 * N - 1 := by
    by_contra hge
    have hteq : t = 2 * N - 1 := by omega
    rw [hteq, hend] at hdir
    exact Bool.false_ne_true hdir
  let Tset := (Finset.range t).filter fun j => (F.tourNext^[j + 1] x₀).2 = true
  let Fset := (Finset.range t).filter fun j => (F.tourNext^[j + 1] x₀).2 = false
  have hpart : Tset.card + Fset.card = t := by
    have hFeq : Fset = (Finset.range t).filter fun j => ¬((F.tourNext^[j + 1] x₀).2 = true) := by
      ext j
      simp only [Fset, Finset.mem_filter, Bool.not_eq_true]
    rw [hFeq]
    simpa [Tset, Finset.card_range] using Finset.card_filter_add_card_filter_not
      (s := Finset.range t) (p := fun j => (F.tourNext^[j + 1] x₀).2 = true)
  have hmatch : ∀ j ∈ Fset, ∃ k ∈ Tset,
      (F.tourNext^[k + 1] x₀).1 = (F.tourNext^[j + 1] x₀).1 := by
    intro j hj
    simp only [Fset, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨t', ht'lt, ht'eq⟩ := hord (j + 1) (by omega) hj.2
    have ht'pos : 0 < t' := by
      by_contra h0
      have ht'0 : t' = 0 := by omega
      rw [ht'0, Function.iterate_zero_apply] at ht'eq
      have hsame : F.tourNext^[j + 1] x₀ = F.tourNext^[2 * N - 1] x₀ := by
        rw [hend]
        exact Prod.ext (congrArg Prod.fst ht'eq).symm hj.2
      have := hinj (j + 1) (by omega) (2 * N - 1) (by omega) hsame
      omega
    refine ⟨t' - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [show t' - 1 + 1 = t' by omega, ht'eq]
    · rw [show t' - 1 + 1 = t' by omega, ht'eq]
  choose f hfT hfeq using hmatch
  have hF_le_T : Fset.card ≤ Tset.card := by
    refine Finset.card_le_card_of_injOn (fun j => if h : j ∈ Fset then f j h else 0)
      (fun j hj => by
        have hjm : j ∈ Fset := Finset.mem_coe.mp hj
        simp only [hjm, ↓reduceDIte]
        exact Finset.mem_coe.mpr (hfT j hjm)) ?_
    intro j₁ hj₁ j₂ hj₂ hfj
    have h1m : j₁ ∈ Fset := Finset.mem_coe.mp hj₁
    have h2m : j₂ ∈ Fset := Finset.mem_coe.mp hj₂
    simp only [h1m, h2m, ↓reduceDIte] at hfj
    have hj₁' := Finset.mem_filter.mp h1m
    have hj₂' := Finset.mem_filter.mp h2m
    have hj₁_lt : j₁ < t := Finset.mem_range.mp hj₁'.1
    have hj₂_lt : j₂ < t := Finset.mem_range.mp hj₂'.1
    have hsame : F.tourNext^[j₁ + 1] x₀ = F.tourNext^[j₂ + 1] x₀ := by
      refine Prod.ext ?_ (hj₁'.2.trans hj₂'.2.symm)
      rw [← hfeq j₁ h1m, ← hfeq j₂ h2m, hfj]
    have := hinj (j₁ + 1) (by omega) (j₂ + 1) (by omega) hsame
    omega
  rw [F.enterCount_eq_filter_card]
  change t ≤ 2 * Tset.card
  omega

/-- **Pre-order discovery-rank bijection**: for every `r < |treeFinset τ|`, there is a unique
step `t < 2 * |treeFinset τ|` with `(tourNext^[t] x₀).2 = true` and `enterCount x₀ t = r`. -/
theorem existsUnique_tourStep_of_rank (τ : Fin c → Bool) {r : ℕ}
    (hr : r < (F.treeFinset τ).card) :
    ∃! t, t < 2 * (F.treeFinset τ).card ∧
      (F.tourNext^[t] ((none, τ), true)).2 = true ∧
      F.enterCount ((none, τ), true) t = r := by
  set N := (F.treeFinset τ).card
  set x₀ : Vertex W c × Bool := ((none, τ), true)
  have hex : ∃ t < 2 * N, (F.tourNext^[t] x₀).2 = true ∧ F.enterCount x₀ t = r := by
    have hreach : ∀ k ≤ 2 * N - 1, ∀ m ≤ F.enterCount x₀ k,
        ∃ t ≤ k, (F.tourNext^[t] x₀).2 = true ∧ F.enterCount x₀ t = m := by
      intro k
      induction k with
      | zero =>
        intro _ m hm
        obtain rfl : m = 0 := by simpa [enterCount] using hm
        exact ⟨0, le_rfl, rfl, rfl⟩
      | succ k ih =>
        intro hk m hm
        rw [enterCount] at hm
        by_cases hle : m ≤ F.enterCount x₀ k
        · obtain ⟨t, ht, hdir, hcnt⟩ := ih (by omega) m hle
          exact ⟨t, by omega, hdir, hcnt⟩
        · cases hdir : (F.tourNext^[k + 1] x₀).2
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte, add_zero] at hm
            omega
          · simp only [hdir, ↓reduceIte] at hm
            refine ⟨k + 1, le_rfl, hdir, ?_⟩
            rw [enterCount, hdir]
            simp only [↓reduceIte]
            omega
    obtain ⟨t, ht, hdir, hcnt⟩ :=
      hreach (2 * N - 1) le_rfl r (by rw [F.enterCount_full_tree]; omega)
    exact ⟨t, by omega, hdir, hcnt⟩
  obtain ⟨t, ht, hdir, hcnt⟩ := hex
  refine ⟨t, ⟨ht, hdir, hcnt⟩, fun t' ⟨_, hdir', hcnt'⟩ => ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · exact absurd (hcnt'.trans hcnt.symm) (ne_of_lt (F.enterCount_strictMono_of_true x₀ hlt hdir))
  · rfl
  · exact absurd (hcnt.trans hcnt'.symm) (ne_of_lt (F.enterCount_strictMono_of_true x₀ hgt hdir'))

/-- **Unwind counter**: starting from `x`, count `(_, true)` states encountered during `s` backward
`tourPrev` steps (counting `x` at step `0`, up to step `s - 1`). -/
@[expose] def unwindCount (F : LocalCatForest W c) (x : Vertex W c × Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => unwindCount F x s + if (F.tourPrev^[s] x).2 then 1 else 0

/-- **Exact compress-and-unwind round-trip**: for any `t < 2 * |treeFinset τ|`
starting at `x₀ = ((none, τ), true)`, walking backward `t` steps via `tourPrev` from
`x = tourNext^[t] x₀` returns identically to `x₀` (never hitting any root-entering state earlier)
and accumulates `unwindCount x t = enterCount x₀ t`. -/
theorem tour_unwind_spec (τ : Fin c → Bool) {t : ℕ}
    (ht : t < 2 * (F.treeFinset τ).card) :
    let x₀ : Vertex W c × Bool := ((none, τ), true)
    let x := F.tourNext^[t] x₀
    F.tourPrev^[t] x = x₀ ∧
    (∀ s < t, ¬ (tourCode (F.tourPrev^[s] x) = none ∧ (F.tourPrev^[s] x).2 = true)) ∧
    F.unwindCount x t = F.enterCount x₀ t := by
  intro x₀ x
  have hprev_eq : ∀ s ≤ t, F.tourPrev^[s] x = F.tourNext^[t - s] x₀ := by
    intro s hs
    have hsplit : t = s + (t - s) := by omega
    conv_lhs => dsimp only [x]; rw [hsplit, Function.iterate_add_apply]
    exact F.tourPrev_iterate_tourNext s _
  refine ⟨F.tourPrev_iterate_tourNext t x₀, fun s hs => ?_, ?_⟩
  · rw [hprev_eq s hs.le]
    exact F.tourNext_ne_root_true (by omega) (by omega)
  · suffices ∀ s ≤ t, F.unwindCount x s + F.enterCount x₀ (t - s) = F.enterCount x₀ t by
      simpa [enterCount] using this t le_rfl
    intro s
    induction s with
    | zero =>
      intro _
      simp [unwindCount]
    | succ s ih =>
      intro hs
      rw [unwindCount, hprev_eq s (by omega)]
      have hstep : F.enterCount x₀ (t - s) =
          F.enterCount x₀ (t - (s + 1)) + if (F.tourNext^[t - s] x₀).2 then 1 else 0 := by
        conv_lhs => rw [show t - s = (t - (s + 1)) + 1 by omega]
        rw [enterCount, show t - (s + 1) + 1 = t - s by omega]
      have hih := ih (by omega)
      omega

/-- **Pre-order vertex rank existence on `treeFinset τ`**: every `v ∈ treeFinset τ` has a
pre-order rank `r < |treeFinset τ|` realized at a tour step `t < 2 * |treeFinset τ|`. -/
theorem exists_rank_of_mem_treeFinset {τ : Fin c → Bool} {v : Vertex W c}
    (hv : v ∈ F.treeFinset τ) :
    ∃ r < (F.treeFinset τ).card, ∃ t < 2 * (F.treeFinset τ).card,
      F.tourNext^[t] ((none, τ), true) = (v, true) ∧
      F.enterCount ((none, τ), true) t = r := by
  obtain ⟨_, _, _, hcov⟩ := F.tourNext_tree_spec τ
  obtain ⟨t, ht, hteq⟩ := hcov v hv true
  have hlt : F.enterCount ((none, τ), true) t < (F.treeFinset τ).card := by
    have hNpos : 0 < (F.treeFinset τ).card :=
      Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τ)⟩
    have hle := F.enterCount_mono ((none, τ), true)
      (show t ≤ 2 * (F.treeFinset τ).card - 1 by omega)
    rw [F.enterCount_full_tree] at hle
    omega
  exact ⟨F.enterCount ((none, τ), true) t, hlt, t, ht, hteq, rfl⟩

end LocalCatForest

end Cslib.Complexity.CatalyticStep
