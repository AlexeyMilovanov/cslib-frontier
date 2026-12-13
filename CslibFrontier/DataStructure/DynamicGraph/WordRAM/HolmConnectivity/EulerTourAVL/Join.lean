/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Rebalance
import CslibFrontier.Tactic.Fits

/-!
# Height-Linear AVL Tree Join (`joinP`)

Verified `Memory.Prog` implementation and canonical `Memory.Triple` specification for the
three-way AVL join `joinP`, combining two balanced AVL Euler-tour trees `tA` and `tB` around an
isolated middle node `m` in `O(1 + |h(tA) - h(tB)|)` memory operations.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.joinP`: joins balanced AVL trees `A` and `B`
  around isolated node `m`, returning the balanced root ID.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.joinP_spec`: `joinP` produces a balanced
  `NodeTree` with inorder `tA.inorder ++ [m] ++ tB.inorder` and height in
  `[max tA.ht tB.ht, max tA.ht tB.ht + 1]` in at most
  `105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))` memory operations, modifying only nodes in
  `(NodeTree.node m tA tB).inorder`.

## Implementation notes

When `|tA.ht - tB.ht| ≤ 1`, `joinP` splices `m` directly via `joinLinkBlockP`. Otherwise, the
deeper tree is descended along its inner spine (`joinDescRStepP` / `joinDescLStepP`) until a
subtree of height at most `min + 1` is reached, `m` is spliced in, and the zipper is ascended
with `joinAscStepP` calling `rebalanceP`. Both deep-tree cases are unified by parameterizing the
proof over `Side`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementation -/

/-- Right-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
private def joinDescRStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + nodeN + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Left-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
private def joinDescLStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Rebalancing ascent step for `joinP` (`d.1 = ![lb, nodeN, n]`, state `(cur, lastRoot)`). -/
private def joinAscStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let nr ← rebalanceP ![env 0, env 1, env 2, cur]
  let gp ← Memory.read (env 0 + 2 * env 1 + nr)
  pure (gp, nr)

/-- Splice helper shared by all 3 branches of `joinP`: links `m`'s children `(L, R)` and parent
`par`, updates child parent pointers, and recomputes `m`'s metadata. -/
private def joinLinkBlockP (d : Fin 7 → ℕ) : Memory.Prog Unit := do
  Memory.write (d 0 + d 4) (d 3)
  Memory.write (d 0 + d 1 + d 4) (d 5)
  Memory.write (d 0 + 2 * d 1 + d 4) (d 6)
  let _ ← (if 0 < d 3 then Memory.write (d 0 + 2 * d 1 + d 3) (d 4) else pure ())
  let _ ← (if 0 < d 5 then Memory.write (d 0 + 2 * d 1 + d 5) (d 4) else pure ())
  recomputeNodeP ![d 0, d 1, d 2, d 4]

/-- `joinP ![lb, nodeN, n, A, m, B]`: joins balanced AVL trees `A` and `B` around isolated node `m`,
returning the new balanced root in `O(1 + |h(A) - h(B)|)` memory operations. -/
def joinP (d : Fin 6 → ℕ) : Memory.Prog ℕ := do
  let hA ← Memory.read (d 0 + 3 * d 1 + d 3)
  let hB ← Memory.read (d 0 + 3 * d 1 + d 5)
  if hB + 1 < hA then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescRStepP
      (d 0, d 1, d 2, hB + 1) (3 * d 2 + 1) (d 3, 0, hA)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, c, d 4, d 5, p]
    Memory.write (d 0 + d 1 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else if hA + 1 < hB then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescLStepP
      (d 0, d 1, d 2, hA + 1) (3 * d 2 + 1) (d 5, 0, hB)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, c, p]
    Memory.write (d 0 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else do
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, d 5, 0]
    pure (d 4)

private def Side.descStepP : Side → (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | .right => joinDescRStepP
  | .left => joinDescLStepP

/-! ## Local Zipper and Memory Helpers -/

section LocalHelpers

private def ctxIsLeft : List ZipperFrame → Bool
  | [] => true
  | f :: _ => f.side == .left

private def plugOrigHt : List ZipperFrame → ℕ → ℕ
  | [], h => h
  | f :: ctx, h => plugOrigHt ctx (max h f.sibling.ht + 1)

private theorem vertCount_eq_filter_inorder (n : ℕ) (u : NodeTree) :
    u.vertCount n = (u.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).length := by
  induction u with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [NodeTree.vertCount, NodeTree.inorder, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, ihl, ihr]
    by_cases hx : 1 ≤ x ∧ x ≤ n <;> simp [hx]

private theorem NodeTree.vertCount_le_of_nodup (n : ℕ) {t : NodeTree} (hnd : t.inorder.Nodup) :
    t.vertCount n ≤ n := by
  rw [vertCount_eq_filter_inorder]
  calc (t.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).length
      = (t.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).toFinset.card :=
          (List.toFinset_card_of_nodup (hnd.filter _)).symm
    _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card fun x hx => by
          have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
          exact Finset.mem_Icc.mpr (by simpa only [decide_eq_true_eq] using hmem)
    _ = n := by simp

private theorem plug_inorder_congr (c : List ZipperFrame) {a b : NodeTree}
    (hab : a.inorder = b.inorder) : (plug c a).inorder = (plug c b).inorder := by
  induction c generalizing a b with
  | nil => exact hab
  | cons g cs ihc =>
    cases g with
    | mk gs gid gsib => cases gs <;> exact ihc (by simp [NodeTree.inorder, hab])

private theorem plugOrigHt_eq_plug_ht (ctx : List ZipperFrame) (sub : NodeTree) :
    plugOrigHt ctx sub.ht = (plug ctx sub).ht := by
  induction ctx generalizing sub with
  | nil => rfl
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      cases side <;> simp only [plugOrigHt, plug]
      · exact ih (.node id sub sib)
      · rw [Nat.max_comm]
        exact ih (.node id sib sub)

private theorem le_plugOrigHt (ctx : List ZipperFrame) (h : ℕ) : h ≤ plugOrigHt ctx h := by
  induction ctx generalizing h with
  | nil => exact le_rfl
  | cons f ctx ih => exact (by omega : h ≤ max h f.sibling.ht + 1).trans (ih _)

private theorem vertCount_le_plug (n : ℕ) (ctx : List ZipperFrame) (u : NodeTree) :
    u.vertCount n ≤ (plug ctx u).vertCount n := by
  induction ctx generalizing u with
  | nil => exact le_rfl
  | cons f ctx ih =>
    cases f with
    | mk side gid gsib =>
      cases side with
      | left =>
        have hstep : u.vertCount n ≤ (NodeTree.node gid u gsib).vertCount n :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        exact hstep.trans (ih _)
      | right =>
        have hstep : u.vertCount n ≤ (NodeTree.node gid gsib u).vertCount n :=
          Nat.le_add_left _ _
        exact hstep.trans (ih _)

private theorem plug_inorder_uniform_side (m : ℕ) (side : Side) (ctx : List ZipperFrame)
    (u v : NodeTree) (hall : ∀ f ∈ ctx, f.side = side) :
    (plug ctx (.node m u v)).inorder =
      match side with
      | .right => (plug ctx u).inorder ++ [m] ++ v.inorder
      | .left => u.inorder ++ [m] ++ (plug ctx v).inorder := by
  induction ctx generalizing u v with
  | nil => cases side <;> rfl
  | cons f cs ih =>
    cases f with
    | mk fs fid sib =>
      have hfs : fs = side := hall _ (List.mem_cons_self ..)
      subst fs
      have hcs : ∀ g ∈ cs, g.side = side := fun g hg => hall g (List.mem_cons_of_mem _ hg)
      cases side with
      | right =>
        exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
          (ih (.node fid sib u) v hcs)
      | left =>
        exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
          (ih u (.node fid v sib) hcs)

private theorem LevelMem.linkBlock_fields {n m lr rr par : ℕ} {M₀ M₃ M₄ M₅ : LevelMem n}
    (hM3 : M₃ = ((M₀.setF 0 m lr).setF 1 m rr).setF 2 m par)
    (hM4 : M₄ = if lr = 0 then M₃ else M₃.setF 2 lr m)
    (hM5 : M₅ = if rr = 0 then M₄ else M₄.setF 2 rr m)
    (hl : m ≠ lr) (hr : m ≠ rr) :
    M₅.left m = lr ∧ M₅.right m = rr ∧ M₅.parent m = par := by
  refine ⟨?_, ?_, ?_⟩
  · change M₅.child .left m = lr
    rw [hM5, apply_ite_setF (fun M => M.child .left m) (setF_child_ne_field (by decide)),
      hM4, apply_ite_setF (fun M => M.child .left m) (setF_child_ne_field (by decide)),
      hM3, setF_child_ne_field (by decide), setF_child_ne_field (by decide)]
    exact setF_child_self (dir := .left)
  · change M₅.child .right m = rr
    rw [hM5, apply_ite_setF (fun M => M.child .right m) (setF_child_ne_field (by decide)),
      hM4, apply_ite_setF (fun M => M.child .right m) (setF_child_ne_field (by decide)),
      hM3, setF_child_ne_field (by decide)]
    exact setF_child_self (dir := .right)
  · rw [hM5, apply_ite_setF (·.parent m) (setF_parent_ne_node hr),
      hM4, apply_ite_setF (·.parent m) (setF_parent_ne_node hl), hM3, setF_parent_self]

private theorem matches_setF3_of_notMem {n x v0 v1 v2 par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hx : x ∉ t.inorder) (hm : t.Matches n M par) :
    t.Matches n (((M.setF 0 x v0).setF 1 x v1).setF 2 x v2) par :=
  LevelMem.matches_setF_of_notMem (by decide) hx
    (LevelMem.matches_setF_of_notMem (by decide) hx
      (LevelMem.matches_setF_of_notMem (by decide) hx hm))

private theorem onlyModNodes_set3_ofMem {base n ℓ x v0 v1 v2 : ℕ} {m : ℕ → ℕ}
    (hxN : x < nodeCount n) :
    LevelMem.ofMem n base ℓ
      (Function.update (Function.update (Function.update m
        (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1)
        (levelBase base n ℓ + 2 * nodeCount n + x) v2) =
      (((LevelMem.ofMem n base ℓ m).setF 0 x v0).setF 1 x v1).setF 2 x v2 := by
  have h0 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 0) (i := x)
    (v := v0) (mem := m) (by decide) hxN
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  have h1 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 1) (i := x)
    (v := v1) (mem := Function.update m (levelBase base n ℓ + x) v0) (by decide) hxN
  simp only [Nat.one_mul] at h1
  rw [LevelMem.ofMem_update_field (by decide) hxN, h1, h0]

private theorem joinAscInv_to_parentLink {n fid oh : ℕ} {M : LevelMem n}
    {ctx : List ZipperFrame} {curTree : NodeTree}
    (hnd : (plug ctx curTree).inorder.Nodup)
    (hpos : ∀ i ∈ curTree.inorder, 1 ≤ i) (hrt : curTree.root = fid)
    (hinv : JoinAscInv n M ctx fid oh) :
    ParentLink n M (ctxParent ctx) curTree (ctxIsLeft ctx) := by
  cases ctx with
  | nil =>
    exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
      fun h => absurd rfl h, fun h => absurd rfl h⟩
  | cons g ctx'' =>
    have hdisj := disjoint_sub_zipperNodes hnd
    have hgn : g.node ∉ curTree.inorder := fun h => hdisj g.node h (by simp [zipperNodes])
    cases g with
    | mk gs gid gsib =>
      refine ⟨fun _ => hinv.pos, fun _ => hinv.le_bound, fun _ => hgn, fun _ => ?_,
        fun _ hf => ?_⟩
      · cases gs with
        | left =>
          have hbeq : (Side.left == Side.left) = true := by decide
          simpa only [ctxIsLeft, ctxParent, LevelMem.child, hbeq, hrt, ↓reduceIte] using
            hinv.child_eq
        | right =>
          have hbeq : (Side.right == Side.left) = false := by decide
          simpa only [ctxIsLeft, ctxParent, LevelMem.child, hbeq, Bool.false_eq_true, hrt,
            ↓reduceIte] using hinv.child_eq
      · cases gs with
        | left => simp [ctxIsLeft] at hf
        | right =>
          intro hmem
          dsimp only [ctxParent] at hmem
          have hL : M.left gid = gsib.root := hinv.sib_eq
          cases gsib with
          | nil =>
            have h1 := hpos _ hmem
            rw [hL] at h1
            simp [NodeTree.root] at h1
          | node gsid _ _ =>
            rw [hL] at hmem
            exact hdisj gsid hmem (by simp [zipperNodes, NodeTree.inorder])

end LocalHelpers

/-! ## Verification of Ascent, Descent, and Splice Phases -/

section JoinVerification

variable {w base n ℓ : ℕ}

private theorem joinAscInv_after_rebalance {fid oh' : ℕ}
    {ctx' : List ZipperFrame} {curTree t₁ : NodeTree} {m₁ m₂ : ℕ → ℕ}
    (hnd' : (plug ctx' curTree).inorder.Nodup)
    (hmod1 : OnlyModNodes base n ℓ (curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0)) m₁ m₂)
    (hS1_sub : ∀ i ∈ curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0), i < nodeCount n)
    (hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx' fid oh')
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ m₂) (ctxParent ctx') t₁ (ctxIsLeft ctx'))
    (hpres1 : ParPreserved (LevelMem.ofMem n base ℓ m₁) (LevelMem.ofMem n base ℓ m₂)
      (ctxParent ctx') (ctxIsLeft ctx')) :
    JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx' t₁.root oh' := by
  cases ctx' with
  | nil => trivial
  | cons g ctx'' =>
    have hdisj := disjoint_sub_zipperNodes hnd'
    cases g with
    | mk gs gid gsib =>
      have hgid0 : gid ≠ 0 := Nat.ne_of_gt hinv'.pos
      have hgP := hpres1.parent_eq hgid0
      have hother := hpres1.otherChild_eq hgid0
      have hnd_p : (plug ctx'' (mkPair gs gid curTree gsib)).inorder.Nodup :=
        plug_cons ⟨gs, gid, gsib⟩ ctx'' curTree ▸ hnd'
      have hnd_g : (mkPair gs gid curTree gsib).inorder.Nodup := nodup_of_plug hnd_p
      have hnsib : ∀ i ∈ gsib.inorder,
          i ∉ curTree.inorder ++ [ctxParent (⟨gs, gid, gsib⟩ :: ctx'')].filter (· ≠ 0) :=
        fun i hi hiS => by
          simp only [List.mem_append, List.mem_filter, List.mem_singleton, ctxParent] at hiS
          rcases hiS with hcur | ⟨rfl, _⟩
          · exact hdisj i hcur (by simp [zipperNodes, hi])
          · exact ((mkPair_nodup_iff gs i curTree gsib).mp hnd_g).2.1 hi
      have hnc'' : ∀ i ∈ zipperNodes ctx'',
          i ∉ curTree.inorder ++ [ctxParent (⟨gs, gid, gsib⟩ :: ctx'')].filter (· ≠ 0) :=
        fun i hi hiS => by
          simp only [List.mem_append, List.mem_filter, List.mem_singleton, ctxParent] at hiS
          rcases hiS with hcur | ⟨rfl, _⟩
          · exact hdisj i hcur (by simp [zipperNodes, hi])
          · exact disjoint_sub_zipperNodes hnd_p i
              ((mkPair_mem_inorder_iff gs i i curTree gsib).mpr (Or.inr (Or.inl rfl))) hi
      have hpe := hpl1.child_eq hgid0
      refine ⟨hinv'.pos, hinv'.le_bound, hinv'.sib_balanced, hinv'.orig_le_sib_succ,
        hinv'.sib_le_orig_succ, ?_, ?_, hgP.trans hinv'.parent_eq,
        hmod1.preserves_tree hS1_sub hnsib hinv'.sib_matches,
        joinAscInv_pres hS1_sub hmod1 hnc'' hinv'.tail⟩
      · cases gs with
        | left =>
          have hbeq : (Side.left == Side.left) = true := by decide
          simpa only [ctxIsLeft, ctxParent, LevelMem.child, hbeq, ↓reduceIte] using hpe
        | right =>
          have hbeq : (Side.right == Side.left) = false := by decide
          simpa only [ctxIsLeft, ctxParent, LevelMem.child, hbeq, Bool.false_eq_true,
            ↓reduceIte] using hpe
      · cases gs with
        | left =>
          have hbeq : (Side.left == Side.left) = true := by decide
          simp only [ctxIsLeft, ctxParent, hbeq, ↓reduceIte] at hother
          exact hother.trans hinv'.sib_eq
        | right =>
          have hbeq : (Side.right == Side.left) = false := by decide
          simp only [ctxIsLeft, ctxParent, hbeq, Bool.false_eq_true, ↓reduceIte] at hother
          exact hother.trans hinv'.sib_eq

/-- Single ascent step of `joinAscStepP` on frame `⟨side, fid, sib⟩`, calling `rebalanceP` and
reading the new root's parent (`memoryCost ≤ 97`). -/
private theorem joinAscStepP_spec {fid oh lastR : ℕ} {side : Side}
    {sib sub : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hsb : sub.Balanced) (hlo : oh ≤ sub.ht) (hhi : sub.ht ≤ oh + 1)
    (hnd : (plug (⟨side, fid, sib⟩ :: ctx') sub).inorder.Nodup)
    (hht_lim : plugOrigHt (⟨side, fid, sib⟩ :: ctx') oh ≤ 3 * n + 6)
    (hsz_lim : (plug (⟨side, fid, sib⟩ :: ctx') sub).vertCount n + 2 ≤ 4 * n + 32)
    (hm : sub.Matches n (LevelMem.ofMem n base ℓ s.mem) fid)
    (hinv : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, fid, sib⟩ :: ctx') sub.root oh) :
    ProgSpec w (joinAscStepP (![levelBase base n ℓ, nodeCount n, n], (fid, lastR))) s 97
      fun q s₁ =>
        s₁.frontier = s.frontier ∧
        OnlyModNodes base n ℓ
          ((mkPair side fid sub sib).inorder ++ [ctxParent ctx'].filter (· ≠ 0)) s.mem s₁.mem ∧
        ∃ t₁ : NodeTree,
          q = (ctxParent ctx', t₁.root) ∧ t₁.Balanced ∧
          t₁.inorder = (mkPair side fid sub sib).inorder ∧
          max oh sib.ht + 1 ≤ t₁.ht ∧ t₁.ht ≤ max oh sib.ht + 1 + 1 ∧
          t₁.Matches n (LevelMem.ofMem n base ℓ s₁.mem) (ctxParent ctx') ∧
          ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) (ctxParent ctx') t₁ (ctxIsLeft ctx') ∧
          ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s₁.mem)
            (ctxParent ctx') (ctxIsLeft ctx') := by
  set curTree := mkPair side fid sub sib
  let tl : NodeTree := side.pick sib sub
  let tr : NodeTree := side.pick sub sib
  have hcur_eq : curTree = .node fid tl tr := by cases side <;> rfl
  have hplug_eq : plug (⟨side, fid, sib⟩ :: ctx') sub = plug ctx' curTree := by cases side <;> rfl
  have hnd' : (plug ctx' curTree).inorder.Nodup := hplug_eq ▸ hnd
  have hnd_cur : (NodeTree.node fid tl tr).inorder.Nodup := hcur_eq ▸ nodup_of_plug hnd'
  have hf1 := hinv.pos
  have hf2 := hinv.le_bound
  have hsib_b := hinv.sib_balanced
  have h1 := hinv.orig_le_sib_succ
  have h2 := hinv.sib_le_orig_succ
  have ⟨hLf, hRf, hml, hmr⟩ :
      (LevelMem.ofMem n base ℓ s.mem).left fid = tl.root ∧
      (LevelMem.ofMem n base ℓ s.mem).right fid = tr.root ∧
      tl.Matches n (LevelMem.ofMem n base ℓ s.mem) fid ∧
      tr.Matches n (LevelMem.ofMem n base ℓ s.mem) fid := by
    cases side
    · exact ⟨hinv.child_eq, hinv.sib_eq, hm, hinv.sib_matches⟩
    · exact ⟨hinv.sib_eq, hinv.child_eq, hinv.sib_matches, hm⟩
  have hoh_b : max oh sib.ht + 1 ≤ 3 * n + 6 := (le_plugOrigHt ctx' _).trans hht_lim
  have hvc_cur : tl.vertCount n + tr.vertCount n + 2 ≤ 4 * n + 32 := by
    have hvc := Nat.add_le_add_right (vertCount_le_plug n ctx' curTree) 2 |>.trans
      (hplug_eq ▸ hsz_lim)
    rw [hcur_eq] at hvc
    simp only [NodeTree.vertCount] at hvc
    split_ifs at hvc <;> omega
  have hpl_cur : ParentLink n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx')
      (.node fid tl tr) (ctxIsLeft ctx') := by
    rw [← hcur_eq]
    refine joinAscInv_to_parentLink hnd' (fun i hi => ?_) (mkPair_root ..) hinv.tail
    rw [hcur_eq] at hi
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hi
    rcases hi with (ha | rfl) | hb
    · exact (hml.mem_bounds ha).1
    · exact hf1
    · exact (hmr.mem_bounds hb).1
  -- Invoke `rebalanceP_spec` at `fid`, then read the parent pointer of the rebalanced root `nr`.
  dsimp only [joinAscStepP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 96 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind (rebalanceP_spec hfr hwords hnil hown
    (by cases side <;> assumption) (by cases side <;> assumption)
    (by cases side <;> dsimp only [tl, tr, Side.pick] <;> omega)
    (by cases side <;> dsimp only [tl, tr, Side.pick] <;> omega)
    hnd_cur hpl_cur hf1 hf2 hLf hRf hinv.parent_eq hml hmr
    (by cases side <;> dsimp only [tl, Side.pick] <;> omega)
    (by cases side <;> dsimp only [tr, Side.pick] <;> omega) hvc_cur) ?_
  rintro nr s₁ hpost
  obtain ⟨t₁, hb1, hin1, hrt1, hlo1, hhi1, hm1, hpl1, hpres1⟩ := hpost.exists_tree
  have hnrN : nr < nodeCount n := hrt1 ▸ hm1.root_lt_nodeCount
  refine ProgSpec.read_bind (field_addr_lt_frontier (hpost.frontier_eq ▸ hfr) 2 (by decide) nr
    hnrN) ?_
  cases t₁ with
  | nil => simp [NodeTree.inorder] at hin1
  | node y _ _ =>
    simp only [NodeTree.root] at hrt1
    subst hrt1
    rw [mem_parent_of_ofMem hnrN hm1.parent_eq]
    have hmod1 := hpost.onlyMod
    rw [← hcur_eq] at hmod1 hin1
    refine ProgSpec.pure ⟨hpost.frontier_eq, hmod1, _, rfl, hb1, hin1, ?_,
      by cases side <;> dsimp only [tl, tr, Side.pick] at hhi1 ⊢ <;> omega, hm1, hpl1, hpres1⟩
    cases side <;> simp only [tl, tr, Side.pick] at hlo1 ⊢ <;> split_ifs at hlo1 <;> omega

/-- Rebalancing ascent loop of `joinP`: walks `ctx` upward calling `rebalanceP`, restoring a
balanced tree with height in `[plugOrigHt ctx oh, plugOrigHt ctx oh + 1]` in `≤ 97 * ctx.length`
memory operations. -/
private theorem joinAscLoop_spec (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (sub : NodeTree) (oh lastR : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      sub.Balanced → oh ≤ sub.ht → sub.ht ≤ oh + 1 →
      (plug ctx sub).inorder.Nodup →
      plugOrigHt ctx oh ≤ 3 * n + 6 →
      (plug ctx sub).vertCount n + 2 ≤ 4 * n + 32 →
      sub.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx sub.root oh →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.1) joinAscStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (ctxParent ctx, lastR)) s (97 * ctx.length)
        fun res s' =>
        res.1 = 0 ∧
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (plug ctx sub).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (plug ctx sub).inorder ∧
          (if ctx = [] then t' = sub ∧ res.2 = lastR else t'.root = res.2) ∧
          plugOrigHt ctx oh ≤ t'.ht ∧ t'.ht ≤ plugOrigHt ctx oh + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel sub oh lastR s _ _ _ _ hsb hlo hhi _ _ _ hm _
    dsimp only [ctxParent]
    rw [boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.1) _ _ _ _ (by simp)]
    exact ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.refl s.mem, sub, hsb, rfl, ⟨rfl, rfl⟩, hlo, hhi, hm⟩
  | cons f ctx' ih =>
    intro fuel sub oh lastR s hle hfr hnil hown hsb hlo hhi hnd hht_lim hsz_lim hm hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      cases f with
      | mk side fid sib =>
        set curTree := mkPair side fid sub sib
        have hplug_eq : plug (⟨side, fid, sib⟩ :: ctx') sub = plug ctx' curTree := by
          cases side <;> rfl
        have hnd' : (plug ctx' curTree).inorder.Nodup := hplug_eq ▸ hnd
        have hf1 : 1 ≤ fid := hinv.pos
        have hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' fid (max oh sib.ht + 1) :=
          hinv.tail
        dsimp only [ctxParent]
        refine ProgSpec.boundedWhile_pos (by omega) ?_
        refine ProgSpec.weaken (C₁ := 97 + 97 * ctx'.length)
          (by simp [Nat.mul_succ, Nat.add_comm]) (fun _ _ h => h) ?_
        -- Execute one rebalance step on `fid`, transport `JoinAscInv` across it, and recurse.
        refine ProgSpec.bind (joinAscStepP_spec (lastR := lastR) hfr hwords hnil hown
          hsb hlo hhi hnd hht_lim hsz_lim hm hinv) ?_
        rintro ⟨gp, nr⟩ s₁ ⟨hfr1, hmod1, t₁, heq, hb1, hin1, hlo1, hhi1, hm1, hpl1, hpres1⟩
        injection heq with hgp_e hnr_e
        subst hgp_e
        subst hnr_e
        set S₁ := curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0)
        have hS1_sub : ∀ i ∈ S₁, i < nodeCount n := fun i hi => by
          simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at hi
          rcases hi with hcur | ⟨rfl, hne⟩
          · exact Nat.lt_succ_of_le (hm1.mem_bounds (hin1.symm ▸ hcur)).2
          · cases ctx' with
            | nil => exact absurd rfl hne
            | cons g _ =>
              cases g with
              | mk gs gid _ => exact Nat.lt_succ_of_le hinv'.le_bound
        have h0_nS1 : 0 ∉ S₁ := fun h => by
          simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at h
          rcases h with hcur | ⟨_, hne⟩
          · have h1 := (hm1.mem_bounds (hin1.symm ▸ hcur)).1
            omega
          · exact hne rfl
        obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS1_sub h0_nS1 hnil hown
        have hplug_in_eq : (plug ctx' t₁).inorder = (plug ctx' curTree).inorder :=
          plug_inorder_congr ctx' hin1
        have hvc_eq : (plug ctx' t₁).vertCount n = (plug ctx' curTree).vertCount n := by
          rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, hplug_in_eq]
        have hinv1 := joinAscInv_after_rebalance hnd' hmod1 hS1_sub hinv' hpl1 hpres1
        have hle' : ctx'.length ≤ fuel' := Nat.le_of_succ_le_succ hle
        refine (ih fuel' t₁ (max oh sib.ht + 1) t₁.root s₁ hle' (hfr1 ▸ hfr)
          hnil1 hown1 hb1 hlo1 hhi1 (hplug_in_eq ▸ hnd') hht_lim (hvc_eq ▸ hplug_eq ▸ hsz_lim)
          hm1 hinv1).weaken le_rfl ?_
        rintro res s₂ ⟨hz2, hfr2, hmod2, t₂, hb2, hin2, hrt2, hlo2, hhi2, hm2⟩
        refine ⟨hz2, hfr2.trans hfr1, ?_, t₂, hb2, hin2.trans (hplug_in_eq.trans
          (congrArg NodeTree.inorder hplug_eq.symm)), ?_, hlo2, hhi2, hm2⟩
        · rw [hplug_eq]
          refine (hmod1.trans hmod2).mono fun i hi => ?_
          simp only [List.mem_append, S₁, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at hi
          rcases hi with (hcur | ⟨rfl, hne⟩) | h2
          · exact (mem_plug_inorder_iff ctx' curTree i).mpr (Or.inl hcur)
          · cases ctx' with
            | nil => exact absurd rfl hne
            | cons g _ =>
              exact (mem_plug_inorder_iff (g :: _) curTree _).mpr
                (Or.inr (by simp [zipperNodes, ctxParent]))
          · exact hplug_in_eq ▸ h2
        · simp only [List.cons_ne_nil, ↓reduceIte]
          cases ctx' with
          | nil =>
            simp only [↓reduceIte] at hrt2
            rw [hrt2.1, hrt2.2]
          | cons _ _ =>
            simp only [List.cons_ne_nil, ↓reduceIte] at hrt2
            exact hrt2

/-- Single read-only step of `joinDescRStepP` / `joinDescLStepP`. -/
private theorem joinDescStep_spec {hT x par : ℕ} (side : Side) {l r : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hxN : x < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    ProgSpec w (side.descStepP ((levelBase base n ℓ, nodeCount n, n, hT),
        (x, par, (NodeTree.node x l r).ht))) s 2
      (fun q s₁ => q = ((side.pick r l).root, x, (side.pick r l).ht) ∧ s₁ = s) := by
  cases side with
  | right =>
    dsimp only [Side.descStepP, Side.pick, joinDescRStepP]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind
      (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) x hxN) ?_
    rw [mem_right_of_ofMem hxN hR]
    refine ProgSpec.read_bind
      (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
    rw [mem_height_of_matches hnil hmr]
    exact ProgSpec.pure ⟨rfl, rfl⟩
  | left =>
    dsimp only [Side.descStepP, Side.pick, joinDescLStepP]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind
      (by simpa only [Nat.zero_mul, Nat.add_zero] using
        field_addr_lt_frontier hfr 0 (by decide) x hxN) ?_
    rw [mem_left_of_ofMem hxN hL]
    refine ProgSpec.read_bind
      (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
    rw [mem_height_of_matches hnil hml]
    exact ProgSpec.pure ⟨rfl, rfl⟩

/-- Stopping case of `joinDescLoop_spec` when `u.ht ≤ hT`. -/
private theorem joinDescLoop_stop {hT : ℕ} {s : Memory.State} (side : Side)
    {u : NodeTree} {f : ℕ} {c0 : List ZipperFrame}
    (hng : ¬ hT < u.ht) (hub : u.Balanced)
    (hum : u.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent c0))
    (huinv : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) c0 u.root u.ht)
    (huhall : ∀ g ∈ c0, g.side = side) (hulow : c0 = [] ∨ hT ≤ u.ht + 1) :
    ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
      side.descStepP (levelBase base n ℓ, nodeCount n, n, hT) f
      (u.root, ctxParent c0, u.ht)) s (2 * (u.ht - hT)) fun res s' =>
      s' = s ∧ ∃ c ctx',
        c.Balanced ∧ c.ht ≤ hT ∧ (∀ g ∈ ctx', g.side = side) ∧
        ((c0 ≠ [] ∨ hT < u.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
        res.1 = c.root ∧ res.2.1 = ctxParent ctx' ∧
        ctx'.length ≤ c0.length + (u.ht - hT) ∧
        plug ctx' c = plug c0 u ∧
        c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
        JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  rw [boundedWhile_of_not
    (fun (e : ℕ × ℕ × ℕ × ℕ) (st : ℕ × ℕ × ℕ) => e.2.2.2 < st.2.2) _ _ _ _ hng]
  exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
    (ProgSpec.pure ⟨rfl, u, c0, hub, by omega, huhall,
      fun h => by
        rcases hulow with rfl | h1
        · rcases h with hne | hlt
          · exact absurd rfl hne
          · exact absurd hlt hng
        · exact ⟨h.elim id (fun hlt => absurd hlt hng), h1⟩,
      rfl, rfl, Nat.le_add_right _ _, rfl, hum, huinv⟩)

/-- Spine descent loop of `joinP`, unified over right-spine (`side = .right`) and left-spine
(`side = .left`) traversal (`memoryCost ≤ 2 * (t.ht - hT)`). -/
private theorem joinDescLoop_spec {hT : ℕ} {s : Memory.State} (side : Side)
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel : ℕ) (ctx : List ZipperFrame),
      t.ht ≤ fuel → t.Balanced →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx t.root t.ht →
      (∀ f ∈ ctx, f.side = side) →
      (ctx = [] ∨ hT ≤ t.ht + 1) →
      ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        side.descStepP (levelBase base n ℓ, nodeCount n, n, hT) fuel
        (t.root, ctxParent ctx, t.ht)) s (2 * (t.ht - hT)) fun res s' =>
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
          ((ctx ≠ [] ∨ hT < t.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          res.1 = c.root ∧ res.2.1 = ctxParent ctx' ∧
          ctx'.length ≤ ctx.length + (t.ht - hT) ∧
          plug ctx' c = plug ctx t ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  intro t
  induction t with
  | nil =>
    intro fuel ctx _ hb hm hinv hall hlow
    exact joinDescLoop_stop side (by simp [NodeTree.ht]) hb hm hinv hall hlow
  | node x l r ihl ihr =>
    intro fuel ctx hle hb hm hinv hall hlow
    by_cases hgt : hT < (NodeTree.node x l r).ht
    · cases fuel with
      | zero => simp [NodeTree.ht] at hle
      | succ fuel' =>
        obtain ⟨hbl, hbr, hbd⟩ := hb
        have hxN : x < nodeCount n := Nat.lt_succ_of_le hm.le_bound
        let d4 : ℕ × ℕ × ℕ × ℕ := (levelBase base n ℓ, nodeCount n, n, hT)
        dsimp only [NodeTree.root]
        refine ProgSpec.boundedWhile_pos hgt ?_
        let child : NodeTree := side.pick r l
        let sib : NodeTree := side.pick l r
        have hall' : ∀ g ∈ (⟨side, x, sib⟩ :: ctx), g.side = side := fun g hg => by
          rcases List.mem_cons.mp hg with rfl | h
          · rfl
          · exact hall g h
        refine ProgSpec.weaken (C₁ := 2 + 2 * (child.ht - hT))
          (by cases side <;> simp [child, Side.pick, NodeTree.ht] at hgt ⊢ <;> omega)
          (fun _ _ h => h) ?_
        -- Descend one step along `side`, push the frame onto `ctx`, and recurse.
        refine ProgSpec.bind (joinDescStep_spec side hfr hnil hxN hm.left_eq hm.right_eq
          hm.left_matches hm.right_matches) ?_
        rintro _ s₁ ⟨rfl, hs1⟩
        rw [hs1]
        have hht_eq : (NodeTree.node x l r).ht = max l.ht r.ht + 1 := rfl
        have hih : ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
            side.descStepP d4 fuel' (child.root, x, child.ht)) s (2 * (child.ht - hT))
            fun res s' =>
            s' = s ∧ ∃ c ctx',
              c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
              ((⟨side, x, sib⟩ :: ctx ≠ [] ∨ hT < child.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
              res.1 = c.root ∧ res.2.1 = ctxParent ctx' ∧
              ctx'.length ≤ (⟨side, x, sib⟩ :: ctx).length + (child.ht - hT) ∧
              plug ctx' c = plug (⟨side, x, sib⟩ :: ctx) child ∧
              c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
              JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
          cases side with
          | right =>
            exact ihr fuel' (⟨.right, x, l⟩ :: ctx) (by omega) hbr
              hm.right_matches
              ⟨hm.pos, hm.le_bound, hbl, by omega, by omega, hm.right_eq, hm.left_eq, hm.parent_eq,
                hm.left_matches,
                by simpa only [NodeTree.root, NodeTree.ht, Nat.max_comm] using hinv⟩
              hall' (Or.inr (by omega))
          | left =>
            exact ihl fuel' (⟨.left, x, r⟩ :: ctx) (by omega) hbl
              hm.left_matches
              ⟨hm.pos, hm.le_bound, hbr, by omega, by omega, hm.left_eq, hm.right_eq, hm.parent_eq,
                hm.right_matches, by simpa only [NodeTree.root, NodeTree.ht] using hinv⟩
              hall' (Or.inr (by omega))
        refine hih.weaken le_rfl ?_
        rintro res s' ⟨rfl, c, ctx', hcb, hcle, hall'', hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
        refine ⟨rfl, c, ctx', hcb, hcle, hall'', fun _ => hgt_c (Or.inl (by simp)), hr1, hr2,
          by cases side <;>
               simp only [child, Side.pick, List.length_cons, NodeTree.ht] at hlen hgt ⊢ <;> omega,
          by cases side <;> exact hplg, hcm, hci⟩
    · exact joinDescLoop_stop side hgt hb hm hinv hall hlow

/-- Shared splice block inside `joinP`: wires `m`'s children `(tL, tR)` and parent `par`, updates
children's parent pointers, and recomputes `m`'s metadata (`memoryCost ≤ 17`). -/
private theorem joinLinkBlock_spec {m par parL parR : ℕ} {tL tR : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hnd : (NodeTree.node m tL tR).inorder.Nodup)
    (hml : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) parL)
    (hmr : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) parR)
    (hhl : tL.ht ≤ 3 * n + 8) (hhr : tR.ht ≤ 3 * n + 8)
    (hsz : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, tL.root, m, tR.root, par])
      s 17 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([m, tL.root, tR.root].filter (· ≠ 0)) s.mem s'.mem ∧
      (NodeTree.node m tL tR).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  obtain ⟨hnm_l, hnm_r, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp hnd
  have hmN : m < nodeCount n := Nat.lt_succ_of_le hm2
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt := field_addr_lt_frontier hfr
  have hfit_l : Fits w tL.root := hwords.of_le (Nat.le_trans (Nat.le_of_lt_succ hlN) (by omega))
  have hfit_r : Fits w tR.root := hwords.of_le (Nat.le_trans (Nat.le_of_lt_succ hrN) (by omega))
  have hfit_p : Fits w par := by fits
  have hfit_m : Fits w m := by fits
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d7 : Fin 7 → ℕ := ![lb, N, n, tL.root, m, tR.root, par]
  change ProgSpec w (joinLinkBlockP d7) s 17 _
  dsimp only [joinLinkBlockP, d7]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set S := [m, tL.root, tR.root].filter (· ≠ 0)
  have hmS : m ∈ S := List.mem_filter.mpr ⟨by simp, decide_eq_true (by omega)⟩
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + 12))))) (by decide) (fun _ _ h => h) ?_
  -- Step 1: write `left[m]`, `right[m]`, `parent[m]`.
  refine ProgSpec.write_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) m hmN) hfit_l ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.one_mul] using hlt 1 (by decide) m hmN) hfit_r ?_
  refine ProgSpec.write_bind (hlt 2 (by decide) m hmN) hfit_p ?_
  dsimp only
  set m3 := Function.update (Function.update (Function.update s.mem (lb + m) tL.root)
    (lb + N + m) tR.root) (lb + 2 * N + m) par
  have hM3 : LevelMem.ofMem n base ℓ m3 =
      (((LevelMem.ofMem n base ℓ s.mem).setF 0 m tL.root).setF 1 m tR.root).setF 2 m par :=
    onlyModNodes_set3_ofMem hmN
  have hmod3 : OnlyModNodes base n ℓ S s.mem m3 := onlyModNodes_write3.mono (by simp [hmS])
  have hml3 : tL.Matches n (LevelMem.ofMem n base ℓ m3) parL :=
    hM3 ▸ matches_setF3_of_notMem hnm_l hml
  have hmr3 : tR.Matches n (LevelMem.ofMem n base ℓ m3) parR :=
    hM3 ▸ matches_setF3_of_notMem hnm_r hmr
  -- Step 2: update both children's parent pointers and recompute `m`'s cached metadata.
  refine ProgSpec.bind (setRootParent_spec (s := ⟨m3, s.frontier⟩) (S := S) hfr hfit_m hnd_l hml3
    (fun h => by simp [S, h])) ?_
  rintro _ s₄ ⟨hfr4, hmodL, hM4, hml4⟩
  have hmr4 := setRootParent_preserves_disj hM4 hl_r hmr3
  refine ProgSpec.bind (setRootParent_spec (S := S) (hfr4 ▸ hfr) hfit_m hnd_r hmr4
    (fun h => by simp [S, h])) ?_
  rintro _ s₅ ⟨hfr5, hmodR, hM5, hmr5⟩
  have hmod5 : OnlyModNodes base n ℓ S s.mem s₅.mem :=
    ((hmod3.trans hmodL).trans hmodR).mono (by simp)
  have hfr5 : s₅.frontier = s.frontier := hfr5.trans hfr4
  have hS_sub : ∀ i ∈ S, i < nodeCount n := fun i hi => by
    have hi' := (List.mem_filter.mp hi).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl <;> assumption
  obtain ⟨hnil5, hown5⟩ := hmod5.preserves_nilZero_ownMask hS_sub (by simp [S]) hnil hown
  have hne_lm : tL.root ≠ m := fun h => hnm_l (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hne_rm : tR.root ≠ m := fun h => hnm_r (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hml5 := setRootParent_preserves_disj hM5 (fun i h1 h2 => hl_r i h2 h1) hml4
  obtain ⟨hL5, hR5, hP5⟩ := LevelMem.linkBlock_fields hM3 hM4 hM5 hne_lm.symm hne_rm.symm
  refine (recomputeNodeP_spec (w := w) (par := par) (hfr5 ▸ hfr) hwords hnil5 hown5 hm1 hm2
    hL5 hR5 hP5 hml5 hmr5 hnm_l hnm_r hhl hhr hsz).weaken le_rfl ?_
  rintro _ s₆ ⟨hfr6, hmod6, hm6⟩
  exact ⟨hfr6.trans hfr5,
    (hmod5.trans hmod6).mono fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact h
      · exact (List.mem_singleton.mp h) ▸ hmS,
    hm6⟩

private theorem joinAscInv_set_child {m p oldR oh : ℕ} {side : Side}
    {sib tL tR : NodeTree} {ctx' : List ZipperFrame} {m₂ m₃ : ℕ → ℕ}
    (hpN : p < nodeCount n)
    (hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup)
    (hinv2 : JoinAscInv n (LevelMem.ofMem n base ℓ m₂) (⟨side, p, sib⟩ :: ctx') oldR oh)
    (hu : LevelMem.ofMem n base ℓ m₃ = (LevelMem.ofMem n base ℓ m₂).setF side.field p m)
    (hu_mod : OnlyModNodes base n ℓ [p] m₂ m₃) :
    JoinAscInv n (LevelMem.ofMem n base ℓ m₃) (⟨side, p, sib⟩ :: ctx') m oh := by
  have hnd_p : (plug ctx' (mkPair side p (.node m tL tR) sib)).inorder.Nodup :=
    plug_cons ⟨side, p, sib⟩ ctx' (.node m tL tR) ▸ hnd_all
  have hnd_top : (mkPair side p (.node m tL tR) sib).inorder.Nodup := nodup_of_plug hnd_p
  have hp_nsib : p ∉ sib.inorder := ((mkPair_nodup_iff side p _ sib).mp hnd_top).2.1
  have hp_nc' : ∀ i ∈ zipperNodes ctx', i ∉ [p] := fun i hi hip =>
    disjoint_sub_zipperNodes hnd_p i
      ((mkPair_mem_inorder_iff side p i _ sib).mpr
        (Or.inr (Or.inl (List.mem_singleton.mp hip)))) hi
  have hSp : ∀ i ∈ [p], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hpN
  refine ⟨hinv2.pos, hinv2.le_bound, hinv2.sib_balanced, hinv2.orig_le_sib_succ,
    hinv2.sib_le_orig_succ, ?_, ?_, ?_, ?_, joinAscInv_pres hSp hu_mod hp_nc' hinv2.tail⟩
  · rw [hu]
    exact LevelMem.setF_child_self
  · rw [hu, LevelMem.setF_child_ne_field side.flip_field_ne.symm]
    exact hinv2.sib_eq
  · rw [hu, LevelMem.setF_parent_ne_field (Nat.ne_of_lt side.field_lt_two)]
    exact hinv2.parent_eq
  · rw [hu]
    exact LevelMem.matches_setF_of_notMem (by cases side <;> decide) hp_nsib hinv2.sib_matches

/-- Links `m` to `(tL, tR)` with parent `p` and attaches `p`'s `side`-child pointer to `m`,
establishing the ascent loop preconditions (`memoryCost ≤ 18`). -/
private theorem joinP_splice_link_spec {m p : ℕ} {side : Side}
    {sib c tA tB : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hhtA : tA.ht ≤ 3 * n) (hhtB : tB.ht ≤ 3 * n)
    (hnd_all : (plug (⟨side, p, sib⟩ :: ctx')
      (.node m (side.pick c tA) (side.pick tB c))).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hplg : plug (⟨side, p, sib⟩ :: ctx') c = side.pick tA tB)
    (hcm : c.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hci : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht) :
    ProgSpec w (do
        joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, (side.pick c tA).root, m,
          (side.pick tB c).root, p]
        Memory.write (side.pick (levelBase base n ℓ + nodeCount n + p) (levelBase base n ℓ + p)) m)
      s 18 fun _ s₃ =>
        s₃.frontier = s.frontier ∧
        OnlyModNodes base n ℓ
          (p :: [m, (side.pick c tA).root, (side.pick tB c).root].filter (· ≠ 0)) s.mem s₃.mem ∧
        (LevelMem.ofMem n base ℓ s₃.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₃.mem).ownMask i ≤ 3) ∧
        (NodeTree.node m (side.pick c tA) (side.pick tB c)).Matches n
          (LevelMem.ofMem n base ℓ s₃.mem) p ∧
        JoinAscInv n (LevelMem.ofMem n base ℓ s₃.mem) (⟨side, p, sib⟩ :: ctx') m c.ht := by
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let tL := side.pick c tA
  let tR := side.pick tB c
  let addr := side.pick (lb + N + p) (lb + p)
  have hnd_m : (NodeTree.node m tL tR).inorder.Nodup := nodup_of_plug hnd_all
  have hp1 := hci.pos
  have hp2 := hci.le_bound
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hp2
  have hmN : m < nodeCount n := Nat.lt_succ_of_le hm2
  have hht_c : c.ht ≤ (side.pick tA tB).ht := hplg ▸ ht_le_plug_ht (⟨side, p, sib⟩ :: ctx') c
  have hvc_m : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32 := by
    have hvc := NodeTree.vertCount_le_of_nodup n hnd_m
    simp only [NodeTree.vertCount] at hvc
    split_ifs at hvc <;> omega
  have hlink := joinLinkBlock_spec (w := w) (m := m) (par := p)
    (parL := side.pick p 0) (parR := side.pick 0 p)
    hfr hwords hnil hown hm1 hm2 hp2 hnd_m
    (by cases side <;> assumption) (by cases side <;> assumption)
    (by cases side <;> simp only [tL, Side.pick] at hht_c ⊢ <;> omega)
    (by cases side <;> simp only [tR, Side.pick] at hht_c ⊢ <;> omega) hvc_m
  refine ProgSpec.weaken (C₁ := 17 + 1) (by decide) (fun _ _ h => h) ?_
  -- Step 1: wire `m` to `(tL, tR)` with parent `p`, then point `p`'s `side`-child at `m`.
  refine ProgSpec.bind hlink ?_
  rintro _ s₂ ⟨hfr2, hmod2, hm_m2⟩
  have haddr_eq : addr = lb + side.field * N + p := by
    cases side <;> simp [addr, Side.pick, Side.field, lb, N]
  have hk_lt : side.field < 6 := by cases side <;> decide
  have hfit_m : Fits w m := by fits
  have hlt_addr : addr < s₂.frontier :=
    haddr_eq.symm ▸ field_addr_lt_frontier (hfr2 ▸ hfr) side.field (by omega) p hpN
  refine ProgSpec.write hlt_addr hfit_m ?_
  set s₃ : Memory.State := ⟨Function.update s₂.mem addr m, s₂.frontier⟩
  set S₂ := [m, tL.root, tR.root].filter (· ≠ 0)
  have hS2_sub : ∀ i ∈ S₂, i < nodeCount n := fun i hi => by
    have hi' := (List.mem_filter.mp hi).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    have hAN := hmA.root_lt_nodeCount
    have hBN := hmB.root_lt_nodeCount
    have hcN := hcm.root_lt_nodeCount
    cases side <;> simp only [tL, tR, Side.pick] at hi' <;>
      (rcases hi' with rfl | rfl | rfl <;> assumption)
  have hdisj2 := disjoint_sub_zipperNodes hnd_all
  have hS2_nz : ∀ i ∈ zipperNodes (⟨side, p, sib⟩ :: ctx'), i ∉ S₂ := fun i hi hiS => by
    simp only [S₂, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hiS
    rcases hiS.1 with rfl | rfl | rfl
    · exact hdisj2 _ (by simp [NodeTree.inorder]) hi
    · exact hdisj2 _ (by
        rw [NodeTree.inorder]
        exact List.mem_append_left _
          (List.mem_append_left _ (root_mem_inorder_of_ne_zero hiS.2))) hi
    · exact hdisj2 _ (by
        rw [NodeTree.inorder]
        exact List.mem_append_right _ (root_mem_inorder_of_ne_zero hiS.2)) hi
  have hu_mod : OnlyModNodes base n ℓ [p] s₂.mem s₃.mem := by
    dsimp only [s₃]
    rw [haddr_eq]
    exact OnlyModNodes.of_update hk_lt (List.mem_singleton.mpr rfl)
  have hmod23 : OnlyModNodes base n ℓ (p :: S₂) s.mem s₃.mem :=
    (hmod2.trans hu_mod).mono fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact List.mem_cons_of_mem _ h
      · exact (List.mem_singleton.mp h) ▸ List.mem_cons_self ..
  have hS23_sub : ∀ i ∈ p :: S₂, i < nodeCount n := fun i hi => by
    rcases List.mem_cons.mp hi with rfl | h
    · exact hpN
    · exact hS2_sub i h
  have h0_nS23 : 0 ∉ p :: S₂ := fun h => by
    rcases List.mem_cons.mp h with h0 | h0
    · omega
    · simp [S₂] at h0
  obtain ⟨hnil3, hown3⟩ := hmod23.preserves_nilZero_ownMask hS23_sub h0_nS23 hnil hown
  have hu : LevelMem.ofMem n base ℓ s₃.mem = (LevelMem.ofMem n base ℓ s₂.mem).setF side.field p m :=
    by
      dsimp only [s₃]
      rw [haddr_eq]
      exact LevelMem.ofMem_update_field (by omega) hpN
  exact ⟨hfr2, hmod23, hnil3, hown3,
    hu ▸ LevelMem.matches_setF_of_notMem hk_lt (fun h => hdisj2 p h (by simp [zipperNodes])) hm_m2,
    joinAscInv_set_child hpN hnd_all (joinAscInv_pres hS2_sub hmod2 hS2_nz hci) hu hu_mod⟩

/-- Splice-and-ascend tail of `joinP`, unified across right-spine (`side = .right`, `tA` deeper)
and left-spine (`side = .left`, `tB` deeper) branches. -/
private theorem joinP_splice_asc_spec {m p : ℕ} {side : Side}
    {sib c tA tB : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hcb : c.Balanced)
    (hcle : c.ht ≤ side.pick (tB.ht + 1) (tA.ht + 1))
    (hcge : side.pick (tB.ht + 1) (tA.ht + 1) ≤ c.ht + 1)
    (hbig : match side with | .right => tB.ht + 1 < tA.ht | .left => tA.ht + 1 < tB.ht)
    (hall : ∀ f ∈ (⟨side, p, sib⟩ :: ctx'), f.side = side)
    (hlen : (⟨side, p, sib⟩ :: ctx').length ≤
      side.pick (tA.ht - (tB.ht + 1)) (tB.ht - (tA.ht + 1)))
    (hplg : plug (⟨side, p, sib⟩ :: ctx') c = side.pick tA tB)
    (hcm : c.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hci : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht) :
    ProgSpec w (do
        joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, (side.pick c tA).root, m,
          (side.pick tB c).root, p]
        Memory.write (side.pick (levelBase base n ℓ + nodeCount n + p) (levelBase base n ℓ + p)) m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
          ![levelBase base n ℓ, nodeCount n, n] (3 * n + 1) (p, p)
        pure asc.2)
      s (17 + (1 + (97 * ((side.pick tA tB).ht - side.pick (tB.ht + 1) (tA.ht + 1)) + 0)))
      fun res s₄ =>
        s₄.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
  let tL := side.pick c tA
  let tR := side.pick tB c
  let tDeep := side.pick tA tB
  have hhtA : tA.ht ≤ 3 * n := hmA.ht_le
  have hhtB : tB.ht ≤ 3 * n := hmB.ht_le
  have hin_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder =
      (NodeTree.node m tA tB).inorder := by
    rw [plug_inorder_uniform_side m _ _ _ _ hall]
    cases side <;> simp only [tL, tR, Side.pick] at hplg ⊢ <;> rw [hplg] <;> rfl
  have hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup := hin_all ▸ hnd
  have hvc_all : (NodeTree.node m tA tB).vertCount n ≤ n := NodeTree.vertCount_le_of_nodup n hnd
  have horig : plugOrigHt (⟨side, p, sib⟩ :: ctx') c.ht = tDeep.ht := by
    rw [plugOrigHt_eq_plug_ht, hplg]
  rw [← bind_assoc]
  refine ProgSpec.weaken (C₁ := 18 + (97 * (⟨side, p, sib⟩ :: ctx').length + 0))
    (by cases side <;> simp only [Side.pick] at hlen ⊢ <;> omega) (fun _ _ h => h) ?_
  -- Step 1: link `m` at `p`, then run `joinAscLoop_spec` back up to the root.
  refine ProgSpec.bind (joinP_splice_link_spec hfr hwords hnil hown hm1 hm2 hhtA hhtB hnd_all
    hmA hmB hplg hcm hci) ?_
  rintro _ s₃ ⟨hfr3, hmod23, hnil3, hown3, hm_m3, hinv3⟩
  have hdeep_ht : plugOrigHt (⟨side, p, sib⟩ :: ctx') c.ht ≤ 3 * n + 6 := by
    rw [horig]
    cases side <;> simp only [tDeep, Side.pick] <;> omega
  have hasc := joinAscLoop_spec (w := w) hwords (⟨side, p, sib⟩ :: ctx') (3 * n + 1)
    (.node m tL tR) c.ht p s₃ (by cases side <;> simp only [Side.pick] at hlen <;> omega)
    (hfr3 ▸ hfr) hnil3 hown3
    (by cases side <;> simp only [tL, tR, Side.pick] at hcle hcge ⊢ <;>
        exact ⟨by assumption, by assumption, by omega⟩)
    (by cases side <;> simp only [tL, tR, Side.pick, NodeTree.ht] <;> omega)
    (by cases side <;> simp only [tL, tR, Side.pick, NodeTree.ht] at hcle hcge ⊢ <;> omega) hnd_all
    hdeep_ht
    (by
      rw [vertCount_eq_filter_inorder, hin_all, ← vertCount_eq_filter_inorder]
      omega)
    hm_m3 hinv3
  dsimp only [ctxParent] at hasc
  refine ProgSpec.bind hasc ?_
  rintro asc s₄ ⟨_, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
  simp only [List.cons_ne_nil, ↓reduceIte] at hrt'
  refine ProgSpec.pure ⟨hfr4.trans hfr3, ?_, t', hb', hin'.trans hin_all, hrt', ?_, ?_, hm'⟩
  · refine (hmod23.trans hmod4).mono fun i hi => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_filter, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hi
    rcases hi with (rfl | ⟨h2, hne⟩) | h4
    · exact hin_all ▸ (mem_plug_inorder_iff _ _ _).mpr (Or.inr (by simp [zipperNodes]))
    · refine hin_all ▸ (mem_plug_inorder_iff _ _ _).mpr (Or.inl ?_)
      rcases h2 with rfl | rfl | rfl
      · simp [NodeTree.inorder]
      · exact List.mem_append_left _ (List.mem_append_left _ (root_mem_inorder_of_ne_zero hne))
      · exact List.mem_append_right _ (root_mem_inorder_of_ne_zero hne)
    · exact hin_all ▸ h4
  · rw [horig] at hlo'
    cases side <;> simp only [tDeep, Side.pick] at hlo' <;> omega
  · rw [horig] at hhi'
    cases side <;> simp only [tDeep, Side.pick] at hhi' <;> omega

/-- Unified deep-side branch of `joinP`: descends `tDeep` along `side`, splices `m`, and ascends
via `joinP_splice_asc_spec`. -/
private theorem joinP_deep_branch_spec {m : ℕ} (side : Side)
    {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hbig : match side with | .right => tB.ht + 1 < tA.ht | .left => tA.ht + 1 < tB.ht) :
    ProgSpec w (do
        let desc ← boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc) side.descStepP
          (levelBase base n ℓ, nodeCount n, n, side.pick (tB.ht + 1) (tA.ht + 1)) (3 * n + 1)
          ((side.pick tA tB).root, 0, (side.pick tA tB).ht)
        joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, side.pick desc.1 tA.root, m,
          side.pick tB.root desc.1, desc.2.1]
        Memory.write
          (side.pick (levelBase base n ℓ + nodeCount n + desc.2.1) (levelBase base n ℓ + desc.2.1))
          m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
          ![levelBase base n ℓ, nodeCount n, n] (3 * n + 1) (desc.2.1, desc.2.1)
        pure asc.2)
      s (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)
      fun res s₄ =>
        s₄.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
  let hT := side.pick (tB.ht + 1) (tA.ht + 1)
  let tDeep := side.pick tA tB
  have hhtA : tA.ht ≤ 3 * n := hmA.ht_le
  have hhtB : tB.ht ≤ 3 * n := hmB.ht_le
  have hdesc := joinDescLoop_spec (w := w) (hT := hT) side hfr hnil tDeep (3 * n + 1) []
    (by cases side <;> simp only [tDeep, Side.pick] <;> omega)
    (by cases side <;> assumption) (by cases side <;> assumption)
    trivial (fun _ h => nomatch h) (Or.inl rfl)
  refine ProgSpec.weaken
    (C₁ := 2 * (tDeep.ht - hT) + (17 + (1 + (97 * (tDeep.ht - hT) + 0))))
    (by cases side <;> simp only [tDeep, hT, Side.pick] <;> omega) (fun _ _ h => h) ?_
  refine ProgSpec.bind hdesc ?_
  rintro desc s₁ ⟨rfl, c, ctx, hcb, hcle, hall, hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
  obtain ⟨hctx_ne, hcge⟩ := hgt_c (Or.inr (by cases side <;> exact hbig))
  cases ctx with
  | nil => exact absurd rfl hctx_ne
  | cons f ctx' =>
    cases f with
    | mk fs p sib =>
      have hfs : fs = side := hall _ (List.mem_cons_self ..)
      subst fs
      simp only [List.length_nil, Nat.zero_add] at hlen
      dsimp only [ctxParent] at hr2 hcm
      rw [hr1, hr2]
      have hrootL : side.pick c.root tA.root = (side.pick c tA).root := by cases side <;> rfl
      have hrootR : side.pick tB.root c.root = (side.pick tB c).root := by cases side <;> rfl
      rw [hrootL, hrootR]
      exact joinP_splice_asc_spec (w := w) (side := side) (sib := sib) (c := c) (p := p)
        hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hcb hcle hcge
        (by cases side <;> exact hbig) hall (by cases side <;> exact hlen) hplg hcm hci

/-- Canonical `Memory.Triple` specification of `joinP`: joins balanced trees `tA` and `tB` around
`m` in `≤ 105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))` memory operations. -/
theorem joinP_spec {m : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (joinP ![levelBase base n ℓ, nodeCount n, n, tA.root, m, tB.root])
      (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hlt := field_addr_lt_frontier hfr
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d6 : Fin 6 → ℕ := ![lb, N, n, tA.root, m, tB.root]
  change ProgSpec w (joinP d6) s _ _
  dsimp only [joinP, d6]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)))
    (by omega) (fun _ _ h => h) ?_
  -- Read root heights of `tA` and `tB` and dispatch to right-deep, left-deep, or balanced join.
  refine ProgSpec.read_bind (hlt 3 (by decide) tA.root hmA.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmA]
  refine ProgSpec.read_bind (hlt 3 (by decide) tB.root hmB.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmB]
  by_cases hAbig : tB.ht + 1 < tA.ht
  · simp only [hAbig, ↓reduceIte]
    exact joinP_deep_branch_spec .right hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hAbig
  · simp only [hAbig, ↓reduceIte]
    by_cases hBbig : tA.ht + 1 < tB.ht
    · simp only [hBbig, ↓reduceIte]
      exact joinP_deep_branch_spec .left hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hBbig
    · simp only [hBbig, ↓reduceIte]
      obtain ⟨_, _, hndA, hndB, _⟩ := NodeTree.nodup_node_iff.mp hnd
      have hhtA : tA.ht ≤ 3 * n := hmA.ht_le
      have hhtB : tB.ht ≤ 3 * n := hmB.ht_le
      have h1 := NodeTree.vertCount_le_of_nodup n hndA
      have h2 := NodeTree.vertCount_le_of_nodup n hndB
      have hlink := joinLinkBlock_spec (w := w) (m := m) (par := 0) (parL := 0) (parR := 0)
        hfr hwords hnil hown hm1 hm2 (Nat.zero_le _) hnd hmA hmB (by omega) (by omega) (by omega)
      refine ProgSpec.weaken (C₁ := 17 + 0) (by omega) (fun _ _ h => h) ?_
      refine ProgSpec.bind hlink ?_
      rintro _ s₁ ⟨hfr1, hmod1, hm1'⟩
      refine ProgSpec.pure ⟨hfr1, hmod1.mono fun i hi => ?_, .node m tA tB,
        ⟨hbA, hbB, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht], hm1'⟩
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hi
      rcases hi.1 with rfl | rfl | rfl
      · simp [NodeTree.inorder]
      · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hi.2]
      · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hi.2]

end JoinVerification

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
