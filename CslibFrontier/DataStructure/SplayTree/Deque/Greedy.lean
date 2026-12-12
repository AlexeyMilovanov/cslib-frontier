/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalLift
public import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalRecords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Linear full-deque bounds for ordinary geometric Greedy BST

This module defines ordinary geometric Greedy execution on keyed physical deque updates (`KeyedOp`,
`treeHistory`, `Greedy.row`, `Greedy.past`, `Greedy.touches`, `Greedy.dequeCost`), where each
operation adds the accessed key and every surviving column spanning an empty rectangle back to a
prior surviving touch (including nonpositive initial-tree rows).

Model boundary: `exists_greedy_dequeCost_linear` proves a linear bound for the larger abstract
nonpositive-history row process (`∀ p ∈ H, p.2 ≤ 0`) in which legality (`Physical.Legal s ops`)
and survival (`Physical.Survives`) are governed by the separate live set `s`, not by `H` (for
example, with `s = {0, 1}` and `H = ∅`, both one-step extreme pops `(.popMin, 0)` and
`(.popMax, 1)` yield singleton touch sets `{0}` and `{1}`, which no single fixed initial BST on
`{0, 1}` can realize since one key must lie below the root). The literal full-`Ordered`
initial-BST geometric encoding is recovered by `treeHistory` when `SearchTree.Ordered t` and
`SearchTree.elements t = Finset.univ`, while `treeHistory` itself accepts any
`t : BinaryTree (Fin s.card)` (including every rank in `s` and filling its column from the common
floor through `-SearchTree.depth t k`, the negated zero-based search depth, for both successful
and unsuccessful searches; for `.nil`, all such depths are `0`).

Lifting the drained physical touches to a weakly visible grid on split lifetime columns avoiding
`pattern24315` yields uniform linear bounds for arbitrary nonpositive initial histories
(`exists_greedy_dequeCost_linear`) and arbitrary initial trees
(`exists_greedy_dequeCost_fromTree_linear`), allowing repeated deletion and reinsertion of the
same physical key.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66, 160–203, and 261–352, theorem `Abstract.greedy_deque_linear` at lines
454–459; generalized to arbitrary starting trees `T : BinaryTree (Fin s.card)` without `IsBST T`
or full key coverage, and arbitrary nonpositive initial histories `H`, with computable
`Greedy.row`/`past`/`touches`/`dequeCost`, and intentionally omitting `Abstract.dequeGreedyRow`'s
`RemainsPresent s ops a d i` guard on the accessed key `a` so legal pushes search empty rectangles
back to surviving columns instead of collapsing `Greedy.touches` to `{a}`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.Greedy.treeHistory`: nonpositive initial-tree point stack
  embedded onto `s : Finset (Fin n)` for any `t : BinaryTree (Fin s.card)`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.row`, `past`, `touches`, `dequeCost`: computable
  geometric Greedy deque execution and total positive-row point cost.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.Greedy.exists_greedy_dequeCost_linear`: uniform linear
  Greedy touch bound from any nonpositive initial history `H`.
* `Cslib.DataStructure.SplayTree.Deque.Greedy.exists_greedy_dequeCost_fromTree_linear`: uniform
  linear Greedy touch bound from any initial `BinaryTree (Fin s.card)` embedded via `treeHistory`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque.Greedy

open Cslib.DataStructure.SplayTree.Geometry
open Cslib.DataStructure.SplayTree.Deque.Physical

/-- Embed the nonpositive common-floor history `Geometry.initialStack t` onto the ordered key
subset `s : Finset (Fin n)` for an arbitrary `t : BinaryTree (Fin s.card)`. This matches the
literal initial-BST geometric stack when `SearchTree.Ordered t` and
`SearchTree.elements t = Finset.univ`; for non-full or non-BST `t`, `Geometry.initialStack t`
still includes every rank in `Fin s.card` and fills its column from `Geometry.commonFloor t`
through the negated zero-based search depth `-(SearchTree.depth t k : ℤ)`, including unsuccessful
searches (for `t = .nil`, every depth is `0`). -/
@[expose] noncomputable def treeHistory {n : ℕ} (s : Finset (Fin n))
    (t : BinaryTree (Fin s.card)) : History n :=
  (initialStack t).image fun p => (s.orderEmbOfFin rfl p.1, p.2)

private theorem treeHistory_nonpositive {n : ℕ} (s : Finset (Fin n)) (t : BinaryTree (Fin s.card)) :
    ∀ p ∈ treeHistory s t, p.2 ≤ 0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact ((mem_initialStack t q).mp hq).2.trans (topRow_nonpositive t q.1)

section Execution

variable {n : ℕ}

/-- Touch set added by ordinary geometric Greedy on row `i` from history `G` and request `a`. -/
@[expose] def row (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n)))
    (i : ℕ) (G : History n) (a : Fin n) : Finset (Fin n) :=
  insert a (Finset.univ.filter fun x =>
    ((columnRows G x).filter fun d =>
      Survives s ops x d i ∧ historyRectangleEmpty G (i + 1) a x d).Nonempty)

private theorem mem_row {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {i : ℕ}
    {G : History n} {a x : Fin n} :
    x ∈ row s ops i G a ↔ x = a ∨ ∃ d : ℤ,
      Survives s ops x d i ∧ historyRectangleEmpty G (i + 1) a x d := by
  rw [row, Finset.mem_insert, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_filter, columnRows,
    Finset.mem_image, Prod.exists]
  constructor
  · rintro (rfl | ⟨d, _, hx, he⟩)
    · exact .inl rfl
    · exact .inr ⟨d, hx, he⟩
  · rintro (rfl | ⟨d, hx, he⟩)
    · exact .inl rfl
    · exact .inr ⟨d, ⟨x, d, ⟨he.1, rfl⟩, rfl⟩, hx, he⟩

/-- Accumulated history through the first `i` deque updates starting from `H`. -/
@[expose] def past (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n))) :
    ℕ → History n
  | 0 => H
  | i + 1 =>
    let G := past s H ops i
    if hi : i < ops.length then addRow G (row s ops i G ops[i].key) (i + 1) else G

/-- Columns touched by geometric Greedy at operation index `i`. -/
@[expose] def touches (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n)))
    (i : Fin ops.length) : Finset (Fin n) :=
  row s ops i (past s H ops i) ops[i].key

/-- Total positive-row point count added by geometric Greedy across `ops`. -/
@[expose] def dequeCost (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n))) : ℕ :=
  ∑ i : Fin ops.length, (touches s H ops i).card

variable {s : Finset (Fin n)} {H : History n} {ops : List (KeyedOp (Fin n))}

private theorem raw_mem (i : Fin ops.length) : ops[i].key ∈ touches s H ops i :=
  mem_row.mpr (.inl rfl)

private theorem live (i : Fin ops.length) :
    touches s H ops i ⊆ ops[i].live (before s ops i) := by
  intro x hx
  rcases mem_row.mp hx with rfl | ⟨_, surv, _⟩
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (surv.2 i le_rfl surv.1)

private theorem mem_past (k : ℕ) (p : Point n) :
    p ∈ past s H ops k ↔ p ∈ H ∨ ∃ i : Fin ops.length, i.val < k ∧
      p.1 ∈ touches s H ops i ∧ p.2 = (i.val : ℤ) + 1 := by
  induction k with
  | zero => simp [past]
  | succ k ih =>
    rw [past]
    by_cases hk : k < ops.length
    · simp only [hk, ↓reduceDIte, mem_addRow, Nat.cast_add, Nat.cast_one, ih]
      constructor
      · rintro ((h | ⟨i, hi, hm, hr⟩) | ⟨hm, hr⟩)
        · exact .inl h
        · exact .inr ⟨i, by omega, hm, hr⟩
        · exact .inr ⟨⟨k, hk⟩, by simp, hm, hr⟩
      · rintro (h | ⟨i, hi, hm, hr⟩)
        · exact .inl (.inl h)
        · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | he
          · exact .inl (.inr ⟨i, hlt, hm, hr⟩)
          · have eq : i = ⟨k, hk⟩ := Fin.ext he
            subst i
            exact .inr ⟨hm, hr⟩
    · simp only [hk, ↓reduceDIte, ih]
      apply or_congr_right
      exact exists_congr fun i => and_congr_left fun _ => by have := i.isLt; omega

private theorem row_append (ys : List (KeyedOp (Fin n))) {i : ℕ} (hi : i ≤ ops.length)
    (G : History n) (a : Fin n) : row s (ops ++ ys) i G a = row s ops i G a := by
  have same (x : Fin n) (d : ℤ) :
      Survives s (ops ++ ys) x d i ↔ Survives s ops x d i := by
    unfold Survives
    apply and_congr_right
    intro _
    constructor <;> intro h k hk hr <;>
      simpa only [before, List.take_append_of_le_length (hk.trans hi)] using h k hk hr
  ext x
  simp only [mem_row, same]

private theorem past_append (ys : List (KeyedOp (Fin n))) (i : ℕ) (hi : i ≤ ops.length) :
    past s H (ops ++ ys) i = past s H ops i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hk : i < ops.length := by omega
    have hk' : i < (ops ++ ys).length := by simp; omega
    simp only [past, hk, hk', ↓reduceDIte, ih hk.le, List.getElem_append_left hk,
      row_append ys hk.le]

private theorem touches_append (ys : List (KeyedOp (Fin n))) (i : Fin ops.length) :
    touches s H (ops ++ ys) ⟨i, by simp; omega⟩ = touches s H ops i := by
  change row s (ops ++ ys) i _ (ops ++ ys)[i.val].key = row s ops i _ ops[i.val].key
  rw [past_append ys i i.isLt.le, List.getElem_append_left i.isLt, row_append ys i.isLt.le]

private theorem dequeCost_le_append (ys : List (KeyedOp (Fin n))) :
    dequeCost s H ops ≤ dequeCost s H (ops ++ ys) := by
  unfold dequeCost
  let e : Fin ops.length ↪ Fin (ops ++ ys).length :=
    ⟨fun i => ⟨i, by simp; omega⟩,
      fun _ _ h => Fin.ext (congrArg (fun j : Fin (ops ++ ys).length => j.val) h)⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, (touches s H (ops ++ ys) j).card := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => congrArg Finset.card (touches_append ys i).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Execution

/-! ### Lifted snapshot and linear bounds -/

section Snapshot

private def encIndex {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (i : Fin rs.length) :
    Fin ops.length :=
  Fin.cast L.length_eq.symm i

private def encMarks {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (i : Fin rs.length) : Finset (Fin n) :=
  touches s H ops (encIndex L i)

private theorem encLive {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (i : Fin rs.length) : encMarks L H i ⊆ L.activeKeys i :=
  live (encIndex L i)

private theorem encRaw {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (i : Fin rs.length) : (L.atOp i).key ∈ encMarks L H i :=
  raw_mem (encIndex L i)

private theorem previous_mem {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) (i : Fin rs.length) {x : Fin n} {d : ℤ}
    (hd : 0 < d) (ht : d < Lift.time i) :
    (x, d) ∈ Lift.physicalGrid (encMarks L H) ↔ (x, d) ∈ past s H ops i := by
  rw [Lift.mem_physicalGrid, mem_past]
  constructor
  · rintro ⟨j, hx, hr⟩
    refine .inr ⟨encIndex L j, ?_, hx, hr⟩
    change d = (j.val : ℤ) + 1 at hr
    change d < (i.val : ℤ) + 1 at ht
    change j.val < i.val
    omega
  · rintro (h | ⟨j, _, hx, hr⟩)
    · exact ((not_le.mpr hd) (hH (x, d) h)).elim
    · exact ⟨Fin.cast L.length_eq j, hx, hr⟩

private theorem compare_heights {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) (i : Fin rs.length) {x : Fin n} (hm : x ∈ encMarks L H i)
    (hn : x ≠ (L.atOp i).key) (z : Fin n) (hz : keyBetween (L.atOp i).key x z) (hne : z ≠ x) :
    let d := fun k => colHeightBelow (Lift.physicalGrid (encMarks L H)) k (Lift.time i)
    d z ≤ d x ∧ (0 < d x → d z < d x) := by
  let d := fun k => colHeightBelow (Lift.physicalGrid (encMarks L H)) k (Lift.time i)
  change d z ≤ d x ∧ (0 < d x → d z < d x)
  obtain ⟨b, _, hempty⟩ := (mem_row.mp hm).resolve_left hn
  by_cases hp : 0 < d z
  · obtain ⟨hzm, hzt⟩ := colHeightBelow_mem_of_pos hp
    have hb : d z < b := by
      by_contra! hb
      have hdz : d z ≤ (((encIndex L i).val + 1 : ℕ) : ℤ) := by
        unfold Lift.time at hzt
        change d z < (i.val : ℤ) + 1 at hzt
        change d z ≤ ((i.val + 1 : ℕ) : ℤ)
        omega
      have hq := hempty.2.2 (z, d z) ((previous_mem L H hH i hp hzt).mp hzm) ⟨hz, hb, hdz⟩
      exact hne (congrArg Prod.fst hq)
    have hbt : b < Lift.time i := by simpa [Lift.time, encIndex] using hempty.2.1
    have hbx : b ≤ d x := le_colHeightBelow_of_mem
      ((previous_mem L H hH i (hp.trans hb) hbt).mpr hempty.1) hbt
    exact ⟨hb.le.trans hbx, fun _ => hb.trans_le hbx⟩
  · have hz0 := le_of_not_gt hp
    exact ⟨hz0.trans (colHeightBelow_nonneg ..), fun hx => hz0.trans_lt hx⟩

private theorem grid_endpoint_eq {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    {i : Fin rs.length} {w : encMarks L H i} (hw : w.val = (L.atOp i).key) :
    L.column i ⟨w.val, encLive L H i w.property⟩ = L.labeled.accesses[i.val]'(by simp) := by
  have he : (⟨w.val, encLive L H i w.property⟩ : L.activeKeys i) =
      ⟨(L.atOp i).key, Finset.mem_insert_self ..⟩ := Subtype.ext hw
  exact (congrArg (L.column i) he).trans
    ((L.column_endpoint i).trans (L.labeled.getElem_accesses i.val (by simp)).symm)

private theorem weaklyVisible_grid {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) :
    WeaklyVisible L.labeled.accesses (L.grid (encMarks L H) (encLive L H)) := by
  intro p hp
  obtain ⟨i, w, hx, ht⟩ := L.mem_grid.mp hp
  refine ⟨i.val, by simp, by simpa [Lift.time] using ht, fun hne => ?_⟩
  let x : L.activeKeys i := ⟨w.val, encLive L H i w.property⟩
  have hne' : w.val ≠ (L.atOp i).key := fun h => hne (hx.trans (grid_endpoint_eq L H h))
  rw [L.labeled.getElem_accesses i.val (by simp), hx, ht]
  apply L.weakRecord (encLive L H) (encRaw L H) i x hne'
  intro y _ hbetween
  by_cases hy : y = w.val
  · exact hy ▸ le_rfl
  · exact (compare_heights L H hH i w.property hne' y hbetween hy).1

private theorem isStrictlyVisible_of_mem_grid {n : ℕ} {s : Finset (Fin n)}
    {ops : List (KeyedOp (Fin n))} {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs)
    (H : History n) (hH : ∀ p ∈ H, p.2 ≤ 0) {p : Point rs.length}
    (hp : p ∈ L.grid (encMarks L H) (encLive L H))
    (hraw : p ∉ initialGrid L.labeled.accesses)
    (hpos : 0 < colHeightBelow (L.grid (encMarks L H) (encLive L H)) p.1 p.2) :
    IsStrictlyVisible L.labeled.accesses (L.grid (encMarks L H) (encLive L H)) p := by
  obtain ⟨i, w, hx, ht⟩ := L.mem_grid.mp hp
  let x : L.activeKeys i := ⟨w.val, encLive L H i w.property⟩
  have hne : w.val ≠ (L.atOp i).key := fun h =>
    hraw (mem_initialGrid_iff.mpr
      ⟨i.val, by simp, Prod.ext (hx.trans (grid_endpoint_eq L H h))
        (by simpa [Lift.time] using ht)⟩)
  rw [hx, ht] at hpos
  change 0 < colHeightBelow (L.grid _ _) (L.column i x) (Lift.time i) at hpos
  rw [L.height_nonraw (encLive L H) (encRaw L H) i x hne] at hpos
  refine ⟨i.val, by simp, by simpa [Lift.time] using ht, ?_⟩
  rw [L.labeled.getElem_accesses i.val (by simp), hx, ht]
  apply L.strictRecord (encLive L H) (encRaw L H) i x hne hpos
  intro y _ hbetween hy
  exact (compare_heights L H hH i w.property hne y hbetween hy).2 hpos

private theorem card_le_profile {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n)
    (hH : ∀ p ∈ H, p.2 ≤ 0) :
    let G := L.grid (encMarks L H) (encLive L H)
    G.card ≤ 3 * (L.labeled.accesses.length + twoDirectionProfile L.labeled.accesses 1 G) := by
  let G := L.grid (encMarks L H) (encLive L H)
  have hgrid :
      G.card ≤ 2 * L.labeled.accesses.length + (strictlyVisible L.labeled.accesses G).card :=
    card_grid_le_twice_length_add_representatives
      (fun _ hp => ((weaklyVisible_grid L H hH).row_bounds hp).1)
      L.labeled.length_accesses.ge
      fun _ hp hraw hpos => isStrictlyVisible_of_mem_grid L H hH hp hraw hpos
  have hrep := card_representatives_le_length_add_twoDirectionProfile_one L.labeled.accesses G
  dsimp only [G] at hgrid hrep ⊢
  omega

private theorem card_eq_dequeCost {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))}
    {u : Finset ℤ} {rs : List LifetimeRow} (L : Lift s ops u rs) (H : History n) :
    (L.grid (encMarks L H) (encLive L H)).card = dequeCost s H ops := by
  rw [L.grid_card, dequeCost, List.sum_ofFn]
  exact Fintype.sum_equiv (Fin.castOrderIso L.length_eq.symm).toEquiv _ _ (fun _ => rfl)

end Snapshot

/-! ### Headline Greedy deque theorems -/

/-- Uniform linear touch bound for ordinary geometric Greedy under legal keyed deque updates, for
the larger abstract nonpositive-history row process (`∀ p ∈ H, p.2 ≤ 0`) in which `Physical.Legal`
and `Physical.Survives` depend on the separate live key set `s` rather than `H`. -/
theorem exists_greedy_dequeCost_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (s : Finset (Fin n)) (H : History n) (ops : List (KeyedOp (Fin n))),
      (∀ p ∈ H, p.2 ≤ 0) → Physical.Legal s ops →
      dequeCost s H ops ≤ C * (s.card + ops.length) := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq 5 3
  refine ⟨2 * C, fun {n} s H ops hH hl => ?_⟩
  obtain ⟨u, rs, hlabel, hsync⟩ := hl.exists_synchronized
  let L : Lift s (Physical.drain s ops) u rs := ⟨hlabel, hsync⟩
  have hp := hC pattern24315 rs.length L.labeled.accesses (L.grid (encMarks L H) (encLive L H))
    L.labeled.length_accesses (weaklyVisible_grid L H hH) L.labeled.avoids24315
    (card_le_profile L H hH)
  rw [card_eq_dequeCost, L.labeled.length_accesses, ← L.length_eq] at hp
  have hlen := congrArg List.length (Physical.shape_drain hl)
  simp only [List.length_map, length_drain hl.shape] at hlen
  have hi : pushCount (ops.map KeyedOp.op) ≤ ops.length := by
    simpa [pushCount] using List.countP_le_length (p := DequeOp.isPush) (l := ops.map KeyedOp.op)
  calc
    dequeCost s H ops ≤ dequeCost s H (Physical.drain s ops) := dequeCost_le_append _
    _ ≤ C * (Physical.drain s ops).length := hp
    _ ≤ C * (2 * (s.card + ops.length)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * C * (s.card + ops.length) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]

/-- Uniform linear touch bound for ordinary geometric Greedy starting from any initial tree
`t : BinaryTree (Fin s.card)` embedded onto `s : Finset (Fin n)` via `treeHistory` (capturing the
literal initial-BST model when `SearchTree.Ordered t` and `SearchTree.elements t = Finset.univ`,
and otherwise filling every rank column through its negated zero-based `SearchTree.depth`,
including unsuccessful searches; depth `0` for `.nil`), allowing arbitrary legal insertions,
deletions, and reinsertions of physical keys. -/
theorem exists_greedy_dequeCost_fromTree_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (s : Finset (Fin n)) (t : BinaryTree (Fin s.card))
      (ops : List (KeyedOp (Fin n))), Physical.Legal s ops →
      dequeCost s (treeHistory s t) ops ≤ C * (s.card + ops.length) := by
  obtain ⟨C, hC⟩ := exists_greedy_dequeCost_linear
  exact ⟨C, fun s t ops hl => hC s _ ops (treeHistory_nonpositive s t) hl⟩

end Cslib.DataStructure.SplayTree.Deque.Greedy
