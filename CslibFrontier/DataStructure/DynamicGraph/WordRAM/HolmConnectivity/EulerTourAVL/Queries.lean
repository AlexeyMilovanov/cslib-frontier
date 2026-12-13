/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Core

/-!
# Read-Only Tree Queries and Ancestor Mask Refresh

Verified `Memory.Prog` implementations and canonical `Memory.Triple` specifications for the
three non-structural AVL Euler-tour primitives: parent-pointer root lookup (`findRootP`),
bit-flag-guided descent (`findFlaggedP`), and upward aggregate-mask refresh (`updateAncestorsP`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP`: read-only parent walk returning
  the root ID of a node's AVL tree.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findFlaggedP`: read-only descent guided by
  aggregate masks to a node with a requested bit set in `ownMask`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.updateAncestorsP`: bottom-up ancestor walk
  recomputing cached `mask` values after an `ownMask` update.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP_spec`: `findRootP` returns `t.root`
  without modifying memory in at most `t.ht + 1` memory operations.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findFlaggedP_spec`: `findFlaggedP` returns a
  matching flagged node in `t.inorder` without modifying memory in at most `4 * t.ht` memory
  operations.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.updateAncestorsP_spec`: `updateAncestorsP`
  restores `t.Matches` after a single-node `ownMask` update in at most `7 * t.ht` memory
  operations, modifying only structural fields of nodes in `t.inorder`.

## Implementation notes

`findRootP_spec` and `updateAncestorsP_spec` decompose the tree around the starting node `x` using
a binary tree zipper (`exists_zipper_of_mem_inorder`), so the loop fuel bound `3 * n + 1` covers
any path of length at most `t.ht ≤ 3 * n`. `updateAncestorsP_spec` tracks the unrefreshed ancestor
spine through a `Prop`-valued frame structure `SpineFrame` parameterized by `Side`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementations -/

/-- One parent-pointer hop for `findRootP`. -/
private def findRootStepP (d : (Fin 4 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  pure (p, gp)

/-- `findRootP ![lb, nodeN, n, x]`: read-only parent walk returning the root of `x`'s tree. -/
def findRootP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let res ← boundedWhile (fun _ st => 0 < st.2) findRootStepP d (3 * d 2 + 1) (d 3, p)
  pure res.1

/-- One descent step for `findFlaggedP` (`d.1 = ![lb, nodeN, n, root, bit]`, state `(cur, active)`).
-/
private def findFlaggedStepP (d : (Fin 5 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let l ← Memory.read (env 0 + cur)
  let mL ← Memory.read (env 0 + 5 * env 1 + l)
  if 0 < (mL &&& env 4) then pure (l, 1)
  else do
    let ow ← Memory.read (env 0 + 6 * env 1 + cur)
    if 0 < (ow &&& env 4) then pure (cur, 0)
    else do
      let r ← Memory.read (env 0 + env 1 + cur)
      pure (r, 1)

/-- `findFlaggedP ![lb, nodeN, n, root, bit]`: read-only descent to a node with `bit` set in
`ownMask`. -/
def findFlaggedP (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  let res ← boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d (3 * d 2 + 1) (d 3, 1)
  pure res.1

/-- One mask-refresh step for `updateAncestorsP`. -/
private def updateAncStepP (d : (Fin 4 → ℕ) × ℕ) : Memory.Prog ℕ := do
  let l ← Memory.read (d.1 0 + d.2)
  let r ← Memory.read (d.1 0 + d.1 1 + d.2)
  let mL ← Memory.read (d.1 0 + 5 * d.1 1 + l)
  let mR ← Memory.read (d.1 0 + 5 * d.1 1 + r)
  let ow ← Memory.read (d.1 0 + 6 * d.1 1 + d.2)
  Memory.write (d.1 0 + 5 * d.1 1 + d.2) ((mL ||| mR) ||| ow)
  Memory.read (d.1 0 + 2 * d.1 1 + d.2)

/-- `updateAncestorsP ![lb, nodeN, n, id]`: walks up from `id` refreshing `mask`. -/
def updateAncestorsP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun _ cur => 0 < cur) updateAncStepP d (3 * d 2 + 1) (d 3)
  pure ()

/-! ## Verification of `findRootP` -/

section FindRoot

variable {w base n ℓ : ℕ}

/-- Zipper depth plus `1` never exceeds the height of plugging a non-empty node. -/
private theorem length_add_one_le_plug_node_ht (ctx : List ZipperFrame) (x : ℕ) (l r : NodeTree) :
    ctx.length + 1 ≤ (plug ctx (.node x l r)).ht :=
  (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) ctx.length).trans
    (length_add_ht_le_plug_ht ctx (.node x l r))

/-- Extracts subtree `Matches` at some parent from `(plug ctx t).Matches`. -/
private theorem exists_parent_matches_of_plug {M : LevelMem n} :
    ∀ (c : List ZipperFrame) (t : NodeTree) (p : ℕ),
      (plug c t).Matches n M p → ∃ p', t.Matches n M p'
  | [], _, p, ht => ⟨p, ht⟩
  | ⟨.left, x, sib⟩ :: cs, t, p, ht => by
    obtain ⟨_, hp'⟩ := exists_parent_matches_of_plug cs (.node x t sib) p ht
    exact ⟨x, hp'.left_matches⟩
  | ⟨.right, x, sib⟩ :: cs, t, p, ht => by
    obtain ⟨_, hp'⟩ := exists_parent_matches_of_plug cs (.node x sib t) p ht
    exact ⟨x, hp'.right_matches⟩

/-- Parent of `sub` inside `plug ctx sub` when `plug ctx sub` matches `M` at parent `0`. -/
private theorem zipper_parent_root {M : LevelMem n} {ctx : List ZipperFrame}
    {sub : NodeTree} (hm : (plug ctx sub).Matches n M 0) :
    match ctx with
    | [] => sub.Matches n M 0
    | f :: ctx' =>
      1 ≤ f.node ∧ f.node ≤ 3 * n ∧
      sub.Matches n M f.node ∧
      (match f.side with
       | .left => (plug ctx' (.node f.node sub f.sibling)).Matches n M 0
       | .right => (plug ctx' (.node f.node f.sibling sub)).Matches n M 0) := by
  cases ctx with
  | nil => exact hm
  | cons f ctx' =>
    cases f with
    | mk side x sib =>
      cases side with
      | left =>
        obtain ⟨_, hp'⟩ := exists_parent_matches_of_plug ctx' (.node x sub sib) 0 hm
        exact ⟨hp'.pos, hp'.le_bound, hp'.left_matches, hm⟩
      | right =>
        obtain ⟨_, hp'⟩ := exists_parent_matches_of_plug ctx' (.node x sib sub) 0 hm
        exact ⟨hp'.pos, hp'.le_bound, hp'.right_matches, hm⟩

/-- Walking up `ctx` with `findRootStepP` reaches `(plug ctx sub).root` in `≤ ctx.length` reads
without modifying memory. -/
private theorem findRootLoop_spec {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (ctx : List ZipperFrame) (fuel x0 : ℕ) (sub : NodeTree),
      ctx.length ≤ fuel → sub ≠ .nil → (plug ctx sub).Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      ProgSpec w
        (boundedWhile (fun _ st => 0 < st.2) findRootStepP
          ![levelBase base n ℓ, nodeCount n, n, x0] fuel
          (sub.root, s.mem (levelBase base n ℓ + 2 * nodeCount n + sub.root))) s
        ctx.length fun res s' => s' = s ∧ res.1 = (plug ctx sub).root := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel x0 sub _ hne hm
    cases sub with
    | nil => exact absurd rfl hne
    | node x l r =>
      have hxN : x < nodeCount n := Nat.lt_succ_of_le hm.le_bound
      have hp0 := mem_parent_of_ofMem hxN hm.parent_eq
      dsimp only [NodeTree.root]
      rw [hp0, boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
      exact ProgSpec.pure ⟨rfl, rfl⟩
  | cons f ctx' ih =>
    intro fuel x0 sub hle hne hm
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      obtain ⟨hf1, hf2, hmsub, _⟩ := zipper_parent_root hm
      cases sub with
      | nil => exact absurd rfl hne
      | node x l r =>
        -- Step one parent hop from `x` to `f.node` and invoke the inductive hypothesis.
        have hxN : x < nodeCount n := Nat.lt_succ_of_le hmsub.le_bound
        have hfN : f.node < nodeCount n := Nat.lt_succ_of_le hf2
        have hpx := mem_parent_of_ofMem hxN hmsub.parent_eq
        set nxt : NodeTree := mkPair f.side f.node (.node x l r) f.sibling
        have hnxt_ne : nxt ≠ .nil := by cases hfs : f.side <;> simp [nxt, mkPair, hfs]
        have hnxt_root : nxt.root = f.node := mkPair_root f.side f.node _ _
        have hnxt_plug : plug ctx' nxt = plug (f :: ctx') (.node x l r) :=
          (plug_cons f ctx' (.node x l r)).symm
        have hle' : ctx'.length ≤ fuel' := Nat.le_of_succ_le_succ hle
        have hih := ih fuel' x0 nxt hle' hnxt_ne (hnxt_plug.symm ▸ hm)
        let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
        dsimp only [NodeTree.root]
        rw [hpx]
        refine ProgSpec.boundedWhile_pos (by omega) ?_
        refine ProgSpec.weaken (C₁ := (1 + 0) + ctx'.length) (by simp [Nat.add_comm])
          (fun _ _ h => h) ?_
        refine ProgSpec.bind (Q := fun q s₁ =>
            q = (f.node, s.mem (levelBase base n ℓ + 2 * nodeCount n + f.node)) ∧ s₁ = s) ?_ ?_
        · dsimp only [findRootStepP, d]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ProgSpec.read_bind (field_addr_lt_frontier hfr 2 (by decide) f.node hfN)
            (ProgSpec.pure ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          rw [← hnxt_root]
          exact hih.weaken le_rfl fun _ _ ⟨hs, hr⟩ =>
            ⟨hs, hr.trans (congrArg NodeTree.root hnxt_plug)⟩

/-- Canonical `Memory.Triple` specification of `findRootP` (read-only, `cost ≤ t.ht + 1`). -/
theorem findRootP_spec {x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hx : x ∈ t.inorder) :
    Memory.Triple w s (findRootP ![levelBase base n ℓ, nodeCount n, n, x]) (t.ht + 1)
      fun res s' => s' = s ∧ res = t.root := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hxN : x < nodeCount n := Nat.lt_succ_of_le (hm.mem_bounds hx).2
  have hlen : ctx.length + 1 ≤ t.ht := hplug ▸ length_add_one_le_plug_node_ht ctx x l r
  have hloop := findRootLoop_spec (w := w) hfr ctx (3 * n + 1) x (.node x l r) (by omega)
    (by simp) (hplug ▸ hm)
  let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x]
  change ProgSpec w (findRootP d) s _ _
  dsimp only [findRootP, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (ctx.length + 0)) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (field_addr_lt_frontier hfr 2 (by decide) x hxN) ?_
  refine ProgSpec.bind hloop ?_
  rintro res _ ⟨rfl, hr⟩
  exact ProgSpec.pure ⟨rfl, hr.trans (congrArg NodeTree.root hplug)⟩

end FindRoot

/-! ## Verification of `findFlaggedP` -/

section FindFlagged

variable {w base n ℓ bit : ℕ}

/-- One step of `findFlaggedStepP` inspects the left child mask, then `ownMask[x]`, then descends
right (`memoryCost ≤ 4`). -/
private theorem findFlaggedStepP_spec {x par r0 : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hm : (NodeTree.node x l r).Matches n (LevelMem.ofMem n base ℓ s.mem) par) :
    ProgSpec w
      (findFlaggedStepP (![levelBase base n ℓ, nodeCount n, n, r0, bit], (x, 1))) s 4
      fun q s₁ =>
        s₁ = s ∧
        (if 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) then q = (l.root, 1)
         else if 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit) then q = (x, 0)
         else q = (r.root, 1)) := by
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hm.le_bound
  have hlt := field_addr_lt_frontier hfr
  dsimp only [findFlaggedStepP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + 2)) (by decide) (fun _ _ h => h) ?_
  -- Check left child's aggregate mask first.
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_
  rw [mem_left_of_ofMem hxN hm.left_eq]
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hm.left_matches.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hm.left_matches]
  by_cases hLpos : 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)
  · simp only [hLpos, ↓reduceIte]
    exact (ProgSpec.pure ⟨rfl, rfl⟩).weaken (by decide) fun _ _ h => h
  · simp only [hLpos, ↓reduceIte]
    refine ProgSpec.weaken (C₁ := 1 + 1) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind (hlt 6 (by decide) x hxN) ?_
    rw [mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN]
    by_cases hOwpos : 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit)
    · simp only [hOwpos, ↓reduceIte]
      exact (ProgSpec.pure ⟨rfl, rfl⟩).weaken (by decide) fun _ _ h => h
    · simp only [hOwpos, ↓reduceIte]
      refine ProgSpec.weaken (C₁ := 1 + 0) (by decide) (fun _ _ h => h) ?_
      refine ProgSpec.read_bind
        (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) ?_
      rw [mem_right_of_ofMem hxN hm.right_eq]
      exact ProgSpec.pure ⟨rfl, rfl⟩

/-- If a bitwise mask is positive on `.node x l r` but zero on `l` and `x`, it is positive on
`r`. -/
private theorem aggMask_right_pos_of_node {own : ℕ → ℕ} {x bit : ℕ} {l r : NodeTree}
    (hmask : 0 < ((NodeTree.node x l r).aggMask own &&& bit))
    (hL0 : ¬ 0 < (l.aggMask own &&& bit)) (hO0 : ¬ 0 < (own x &&& bit)) :
    0 < (r.aggMask own &&& bit) := by
  have hL : l.aggMask own &&& bit = 0 := by omega
  have hO : own x &&& bit = 0 := by omega
  simp only [NodeTree.aggMask] at hmask
  rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
    Nat.and_comm bit, Nat.and_comm bit, Nat.and_comm bit, hL, hO,
    Nat.zero_or, Nat.zero_or] at hmask
  exact hmask

/-- Descent loop of `findFlaggedP` finds a flagged node in `≤ 4 * t.ht` reads. -/
private theorem findFlaggedLoop_spec {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel par : ℕ), t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) →
      ∀ (r0 : ℕ),
      ProgSpec w
        (boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP
          ![levelBase base n ℓ, nodeCount n, n, r0, bit] fuel (t.root, 1)) s
        (4 * t.ht) fun res s' =>
          s' = s ∧
          res.1 ∈ t.inorder ∧
          0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res.1 &&& bit) ∧
          res.2 = 0 := by
  intro t
  induction t with
  | nil =>
    intro _ _ _ _ hmask _
    simp [NodeTree.aggMask] at hmask
  | node x l r ihl ihr =>
    intro fuel par hle hm hmask r0
    cases fuel with
    | zero => simp [NodeTree.ht] at hle
    | succ fuel' =>
      dsimp only [NodeTree.root]
      refine ProgSpec.boundedWhile_pos Nat.zero_lt_one ?_
      refine ProgSpec.bind_dep (findFlaggedStepP_spec hfr hnil hm) ?_
      rintro q s₁ ⟨hs1, hq⟩
      rw [hs1]
      -- Branch on whether the flag is found in `l`, at `x`, or in `r`.
      have hht_eq : (NodeTree.node x l r).ht = max l.ht r.ht + 1 := rfl
      by_cases hLpos : 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)
      · simp only [hLpos, ↓reduceIte] at hq
        rw [hq]
        refine ⟨4 * l.ht, by omega,
          (ihl fuel' x (by omega) hm.left_matches hLpos r0).weaken
            le_rfl fun _ _ ⟨hs2, hm', hb', hz'⟩ =>
              ⟨hs2, List.mem_append_left _ (List.mem_append_left _ hm'), hb', hz'⟩⟩
      · simp only [hLpos, ↓reduceIte] at hq
        by_cases hOwpos : 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit)
        · simp only [hOwpos, ↓reduceIte] at hq
          rw [hq, boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
          exact ⟨0, by omega,
            ProgSpec.pure ⟨rfl, by simp [NodeTree.inorder], hOwpos, rfl⟩⟩
        · simp only [hOwpos, ↓reduceIte] at hq
          rw [hq]
          refine ⟨4 * r.ht, by omega,
            (ihr fuel' x (by omega) hm.right_matches
              (aggMask_right_pos_of_node hmask hLpos hOwpos) r0).weaken
              le_rfl fun _ _ ⟨hs2, hm', hb', hz'⟩ => ⟨hs2, List.mem_append_right _ hm', hb', hz'⟩⟩

/-- Canonical `Memory.Triple` specification of `findFlaggedP` (read-only, `cost ≤ 4 * t.ht`). -/
theorem findFlaggedP_spec {par : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hmask : 0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)) :
    Memory.Triple w s (findFlaggedP ![levelBase base n ℓ, nodeCount n, n, t.root, bit])
      (4 * t.ht) fun res s' =>
        s' = s ∧
        res ∈ t.inorder ∧
        0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res &&& bit) := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm.ht_le
  dsimp only [findFlaggedP]
  simp only [Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 4 * t.ht + 0) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind (findFlaggedLoop_spec hfr hnil t (3 * n + 1) par (by omega) hm hmask t.root)
    ?_
  rintro _ _ ⟨rfl, hmem, hbit, _⟩
  exact ProgSpec.pure ⟨rfl, hmem, hbit⟩

end FindFlagged

/-! ## Verification of `updateAncestorsP` -/

section UpdateAncestors

variable {w base n ℓ : ℕ}

/-- Every spine node ID belongs to `zipperNodes ctx`. -/
private theorem mem_zipperNodes_of_mem_map_node {ctx : List ZipperFrame} {i : ℕ}
    (hi : i ∈ ctx.map (·.node)) : i ∈ zipperNodes ctx := by
  induction ctx with
  | nil => simp at hi
  | cons f cs ih =>
    simp only [List.map_cons, List.mem_cons] at hi
    rcases hi with rfl | h
    · simp [zipperNodes]
    · simp [zipperNodes, ih h]

/-- One frame of the unrefreshed-mask spine invariant for `updateAncestorsP`. -/
private structure SpineFrame (n : ℕ) (M : LevelMem n) (side : Side) (id : ℕ) (sib child : NodeTree)
    (ctx : List ZipperFrame) (rest : Prop) : Prop where
  pos : 1 ≤ id
  le_bound : id ≤ 3 * n
  child_eq : M.child side id = child.root
  sib_eq : M.child side.flip id = sib.root
  parent_eq : M.parent id = ctxParent ctx
  height_eq : M.height id = (mkPair side id child sib).ht
  sz_eq : M.sz id = (mkPair side id child sib).vertCount n
  sib_matches : sib.Matches n M id
  tail : rest

/-- Every frame on the zipper `ctx` matches `M` in `left`, `right`, `parent`, `height`, `sz`, and
sibling subtrees (leaving only `mask` along the spine unverified). -/
private def SpineMatches (n : ℕ) (M : LevelMem n) : List ZipperFrame → NodeTree → Prop
  | [], _ => True
  | ⟨side, id, sib⟩ :: ctx, child =>
    SpineFrame n M side id sib child ctx (SpineMatches n M ctx (mkPair side id child sib))

private theorem SpineMatches.congr {x : ℕ} {M₁ M₂ : LevelMem n}
    (hnode : ∀ i, M₂.left i = M₁.left i ∧ M₂.right i = M₁.right i ∧ M₂.parent i = M₁.parent i ∧
      M₂.height i = M₁.height i ∧ M₂.sz i = M₁.sz i)
    (hsib : ∀ (u : NodeTree) (p : ℕ), x ∉ u.inorder → u.Matches n M₁ p → u.Matches n M₂ p) :
    ∀ {ctx : List ZipperFrame} {child : NodeTree},
      (plug ctx child).inorder.Nodup → x ∈ child.inorder →
      SpineMatches n M₁ ctx child → SpineMatches n M₂ ctx child
  | [], _, _, _, _ => trivial
  | ⟨side, id, sib⟩ :: ctx, child, hnd, hx, hsp => by
    have hnd' : (plug ctx (mkPair side id child sib)).inorder.Nodup :=
      plug_cons ⟨side, id, sib⟩ ctx child ▸ hnd
    have hmid := nodup_of_plug hnd'
    have hnx : x ∉ sib.inorder := ((mkPair_nodup_iff side id child sib).mp hmid).2.2.2.2 x hx
    obtain ⟨d1, d2, d3, d4, d5⟩ := hnode id
    refine ⟨hsp.pos, hsp.le_bound, ?_, ?_, d3.trans hsp.parent_eq, d4.trans hsp.height_eq,
      d5.trans hsp.sz_eq, hsib sib id hnx hsp.sib_matches,
      SpineMatches.congr hnode hsib hnd'
        ((mkPair_mem_inorder_iff side id x child sib).mpr (Or.inl hx)) hsp.tail⟩
    · cases side with
      | left => exact d1.trans hsp.child_eq
      | right => exact d2.trans hsp.child_eq
    · cases side with
      | left => exact d2.trans hsp.sib_eq
      | right => exact d1.trans hsp.sib_eq

private theorem spineMatches_setF_mask {x v : ℕ} {M : LevelMem n}
    {ctx : List ZipperFrame} {child : NodeTree}
    (hnd : (plug ctx child).inorder.Nodup) (hx : x ∈ child.inorder)
    (hsp : SpineMatches n M ctx child) : SpineMatches n (M.setF 5 x v) ctx child :=
  SpineMatches.congr (fun _ => by simp [LevelMem.setF])
    (fun _ _ hnx hu => LevelMem.matches_setF_of_notMem (by decide) hnx hu) hnd hx hsp

/-- Extract `SpineMatches` from a full `NodeTree.Matches` along any zipper decomposition. -/
private theorem matches_to_spine {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Matches n M 0 →
      sub.Matches n M (ctxParent ctx) ∧ SpineMatches n M ctx sub
  | [], sub, hm => ⟨hm, trivial⟩
  | ⟨side, id, sib⟩ :: ctx, sub, hm => by
    have hm_plug : (plug ctx (mkPair side id sub sib)).Matches n M 0 :=
      plug_cons ⟨side, id, sib⟩ ctx sub ▸ hm
    obtain ⟨hm', hsp⟩ := matches_to_spine ctx (mkPair side id sub sib) hm_plug
    obtain ⟨h1, h2, hC, hS, hP, hH, hSz, _, hmSub, hmSib⟩ := mkPair_matches_iff.mp hm'
    exact ⟨hmSub, ⟨h1, h2, hC, hS, hP, hH, hSz, hmSib, hsp⟩⟩

/-- One step of `updateAncStepP` refreshes `mask` at `x` and returns its parent `par`. -/
private theorem updateAncStepP_spec {x par x0 : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * n) (hnl : x ∉ l.inorder) (hnr : x ∉ r.inorder)
    (hLx : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hRx : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent x = par)
    (hHx : (LevelMem.ofMem n base ℓ s.mem).height x = (NodeTree.node x l r).ht)
    (hSx : (LevelMem.ofMem n base ℓ s.mem).sz x = (NodeTree.node x l r).vertCount n)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    ProgSpec w (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x)) s 7 fun res s' =>
      res = par ∧
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [x] s.mem s'.mem ∧
      (∃ v, LevelMem.ofMem n base ℓ s'.mem = (LevelMem.ofMem n base ℓ s.mem).setF 5 x v) ∧
      (NodeTree.node x l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
  have hlt := field_addr_lt_frontier hfr
  set newM := (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
    r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
    (LevelMem.ofMem n base ℓ s.mem).ownMask x
  have hnewM_eq : newM = (NodeTree.node x l r).aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask := by
    simp only [newM, NodeTree.aggMask]
    rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]
  have hfitM : Fits w newM := hwords.of_le
    ((hnewM_eq ▸ NodeTree.aggMask_le_three hown (.node x l r)).trans (by omega))
  let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
  change ProgSpec w (updateAncStepP (d, x)) s 7 _
  dsimp only [updateAncStepP, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
    (fun _ _ h => h) ?_
  -- Read children, child masks, ownMask; write new mask; return parent.
  refine ProgSpec.read_children_bind hfr hxN hLx hRx ?_
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hml]
  refine ProgSpec.read_bind (hlt 5 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hmr]
  refine ProgSpec.read_bind (hlt 6 (by decide) x hxN) ?_
  rw [mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN]
  refine ProgSpec.write_bind (hlt 5 (by decide) x hxN) hfitM ?_
  refine ProgSpec.read (hlt 2 (by decide) x hxN) ?_
  have hPx' : Function.update s.mem (levelBase base n ℓ + 5 * nodeCount n + x) newM
      (levelBase base n ℓ + 2 * nodeCount n + x) = par := by
    rw [Function.update_of_ne (fun h => by
      unfold nodeCount at h
      omega)]
    exact mem_parent_of_ofMem hxN hPx
  have hof := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 5) (i := x)
    (v := newM) (mem := s.mem) (by decide) hxN
  refine ⟨hPx', rfl, OnlyModNodes.of_update (by decide) (List.mem_singleton_self x),
    ⟨newM, hof⟩, ?_⟩
  rw [hof]
  refine ⟨hx1, hx2, by simp [LevelMem.setF, hLx], by simp [LevelMem.setF, hRx],
    by simp [LevelMem.setF, hPx], by simp [LevelMem.setF, hHx],
    by simp [LevelMem.setF, hSx], ?_,
    LevelMem.matches_setF_of_notMem (by decide) hnl hml,
    LevelMem.matches_setF_of_notMem (by decide) hnr hmr⟩
  have hown_eq : ((LevelMem.ofMem n base ℓ s.mem).setF 5 x newM).ownMask =
      (LevelMem.ofMem n base ℓ s.mem).ownMask := rfl
  rw [hown_eq]
  simpa only [LevelMem.setF, and_self, ↓reduceIte] using hnewM_eq

/-- Loop specification of `updateAncestorsP`: refreshes `mask` along `x :: ctx` in
`≤ 7 * (ctx.length + 1)` memory operations. -/
private theorem updateAncestorsLoop_spec {x0 : ℕ} (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel x : ℕ) (l r : NodeTree) (s : Memory.State),
      ctx.length + 1 ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      (plug ctx (.node x l r)).inorder.Nodup →
      1 ≤ x → x ≤ 3 * n →
      (LevelMem.ofMem n base ℓ s.mem).left x = l.root →
      (LevelMem.ofMem n base ℓ s.mem).right x = r.root →
      (LevelMem.ofMem n base ℓ s.mem).parent x = ctxParent ctx →
      (LevelMem.ofMem n base ℓ s.mem).height x = (NodeTree.node x l r).ht →
      (LevelMem.ofMem n base ℓ s.mem).sz x = (NodeTree.node x l r).vertCount n →
      l.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      r.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      SpineMatches n (LevelMem.ofMem n base ℓ s.mem) ctx (.node x l r) →
      ProgSpec w (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
        ![levelBase base n ℓ, nodeCount n, n, x0] fuel x) s (7 * (ctx.length + 1)) fun _ s' =>
          s'.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (x :: ctx.map (·.node)) s.mem s'.mem ∧
          (plug ctx (.node x l r)).Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr _
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
      refine ProgSpec.boundedWhile_pos (by omega) ?_
      refine ProgSpec.weaken (C₁ := 7 + 0) (by simp) (fun _ _ h => h) ?_
      refine ProgSpec.bind (updateAncStepP_spec hfr hwords hnil hown hx1 hx2 hnl hnr
        hLx hRx hPx hHx hSx hml hmr) ?_
      rintro res s₁ ⟨hres, hfr1, hmod1, _, hm1⟩
      rw [hres, boundedWhile_of_not (fun _ cur => 0 < cur) _ _ _ _ (by decide)]
      exact ProgSpec.pure ⟨hfr1, hmod1, hm1⟩
  | cons f ctx' ih =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr hsp
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd)
      refine ProgSpec.boundedWhile_pos (by omega) ?_
      refine ProgSpec.weaken (C₁ := 7 + 7 * (ctx'.length + 1))
        (by simp [Nat.mul_add, Nat.add_comm]) (fun _ _ h => h) ?_
      -- Refresh `x`'s mask, then recurse on parent frame `f`.
      refine ProgSpec.bind (updateAncStepP_spec hfr hwords hnil hown hx1 hx2 hnl hnr
        hLx hRx hPx hHx hSx hml hmr) ?_
      rintro res s₁ ⟨hres, hfr1, hmod1, ⟨v, hM1⟩, hm1⟩
      rw [hres]
      have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
      have hS_x : ∀ i ∈ [x], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hxN
      have h0_nx : 0 ∉ ([x] : List ℕ) := fun h => Nat.ne_of_lt hx1 (List.mem_singleton.mp h)
      obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_x h0_nx hnil hown
      have hsp1 : SpineMatches n (LevelMem.ofMem n base ℓ s₁.mem) (f :: ctx') (.node x l r) :=
        hM1.symm ▸ spineMatches_setF_mask hnd (by simp [NodeTree.inorder]) hsp
      have hle' : ctx'.length + 1 ≤ fuel' := by
        rw [List.length_cons] at hle
        omega
      cases f with
      | mk side fid sib =>
        have hrec : ProgSpec w (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
            ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid) s₁ (7 * (ctx'.length + 1))
            fun _ s₂ =>
              s₂.frontier = s₁.frontier ∧
              OnlyModNodes base n ℓ (fid :: ctx'.map (·.node)) s₁.mem s₂.mem ∧
              (plug (⟨side, fid, sib⟩ :: ctx') (.node x l r)).Matches n
                (LevelMem.ofMem n base ℓ s₂.mem) 0 := by
          cases side with
          | left =>
            exact ih fuel' fid (.node x l r) sib s₁ hle' (hfr1 ▸ hfr)
              hnil1 hown1 hnd hsp1.pos hsp1.le_bound hsp1.child_eq hsp1.sib_eq hsp1.parent_eq
              hsp1.height_eq hsp1.sz_eq hm1 hsp1.sib_matches hsp1.tail
          | right =>
            exact ih fuel' fid sib (.node x l r) s₁ hle' (hfr1 ▸ hfr)
              hnil1 hown1 hnd hsp1.pos hsp1.le_bound hsp1.sib_eq hsp1.child_eq hsp1.parent_eq
              hsp1.height_eq hsp1.sz_eq hsp1.sib_matches hm1 hsp1.tail
        refine hrec.weaken le_rfl fun _ _ ⟨hfr2, hmod2, hm2⟩ =>
          ⟨hfr2.trans hfr1, (hmod1.trans hmod2).mono (by simp), hm2⟩

/-- Canonical `Memory.Triple` specification of `updateAncestorsP` after updating `ownMask[x]`:
restores `t.Matches` in `≤ 7 * t.ht` memory operations. -/
theorem updateAncestorsP_spec {x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    {M_old : LevelMem n} (hm_old : t.Matches n M_old 0)
    (hM_diff : ∀ i, (LevelMem.ofMem n base ℓ s.mem).StructEqAt M_old i)
    (hown_diff : ∀ i, i ≠ x → (LevelMem.ofMem n base ℓ s.mem).ownMask i = M_old.ownMask i) :
    Memory.Triple w s (updateAncestorsP ![levelBase base n ℓ, nodeCount n, n, x]) (7 * t.ht)
      fun _ s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        t.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm_old.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hlen : ctx.length + 1 ≤ t.ht := hplug ▸ length_add_one_le_plug_node_ht ctx x l r
  -- Transport `Matches` and `SpineMatches` from `M_old` to `s.mem` on all nodes except `x`.
  have hm_congr_no_x : ∀ (u : NodeTree) (p : ℕ), x ∉ u.inorder →
      u.Matches n M_old p → u.Matches n (LevelMem.ofMem n base ℓ s.mem) p :=
    fun u p hnx hu => NodeTree.Matches.congr
      (fun i hi => ⟨hM_diff i, hown_diff i fun h => hnx (h ▸ hi)⟩) hu
  obtain ⟨hmx_old, hsp_old⟩ := matches_to_spine ctx (.node x l r) (hplug ▸ hm_old)
  have dx := hM_diff x
  have hnd' : (plug ctx (.node x l r)).inorder.Nodup := hplug ▸ hnd
  obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd')
  have hsp_new : SpineMatches n (LevelMem.ofMem n base ℓ s.mem) ctx (.node x l r) :=
    SpineMatches.congr
      (fun i => ⟨(hM_diff i).left_eq, (hM_diff i).right_eq, (hM_diff i).parent_eq,
        (hM_diff i).height_eq, (hM_diff i).sz_eq⟩)
      hm_congr_no_x hnd' (by simp [NodeTree.inorder]) hsp_old
  have hloop := updateAncestorsLoop_spec (w := w) (x0 := x) hwords ctx (3 * n + 1) x l r s
    (by omega) hfr hnil hown hnd' hmx_old.pos hmx_old.le_bound
    (dx.left_eq.trans hmx_old.left_eq) (dx.right_eq.trans hmx_old.right_eq)
    (dx.parent_eq.trans hmx_old.parent_eq) (dx.height_eq.trans hmx_old.height_eq)
    (dx.sz_eq.trans hmx_old.sz_eq)
    (hm_congr_no_x l x hnl hmx_old.left_matches) (hm_congr_no_x r x hnr hmx_old.right_matches)
    hsp_new
  let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x]
  change ProgSpec w (updateAncestorsP d) s _ _
  dsimp only [updateAncestorsP, d]
  simp only [Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 7 * (ctx.length + 1) + 0) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind hloop ?_
  rintro _ s' ⟨hfr', hmod, hm'⟩
  refine ProgSpec.pure ⟨hfr', hmod.mono fun i hi => ?_, hplug ▸ hm'⟩
  rw [← hplug, mem_plug_inorder_iff]
  simp only [List.mem_cons] at hi
  rcases hi with rfl | hi'
  · exact Or.inl (by simp [NodeTree.inorder])
  · exact Or.inr (mem_zipperNodes_of_mem_map_node hi')

end UpdateAncestors

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
