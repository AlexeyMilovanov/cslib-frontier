/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Core

import CslibFrontier.Tactic.Fits

/-!
# Local AVL Rebalancing and Metadata Recomputation

Internal `Memory.Prog` implementations and `ProgSpec` verifications for local AVL node metadata
recomputation (`recomputeNodeP`), single left/right rotations (`rotLeftP`, `rotRightP`), and
local height-2 AVL rebalancing (`rebalanceP`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.recomputeNodeP`: recomputes cached `height`,
  `sz`, and `mask` for a single node (`memoryCost ≤ 12`).
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.rebalanceP`: performs local AVL rebalancing
  (no rotation, single rotation, or double rotation) at a node (`memoryCost ≤ 96`).
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.RebalancePost`: structured postcondition for
  `rebalanceP`, bundling framing, restored balance, inorder preservation, height bounds, `Matches`,
  `ParentLink`, and `ParPreserved`.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.recomputeNodeP_spec`: `recomputeNodeP`
  establishes `(NodeTree.node id l r).Matches` while modifying only `[id]`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.rebalanceP_spec`: `rebalanceP` restores AVL
  balance for a node with child height difference at most `2` in at most `96` memory operations.

## Implementation notes

Left and right rotations share a single pointer-rewiring helper `rotPreP` parameterized by child
field indices `(aF, bF)`. All verification theorems (`rotP_spec`, `rebalanceDouble_spec`,
`rebalanceSingle_spec`, `rebalanceHeavy_spec`) are unified across both orientations via `Side` and
`mkPair`, avoiding duplicated left/right proof branches. This module is imported privately by
`Join` and is not re-exported by the public `EulerTourAVL` facade.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementations -/

/-- `recomputeNodeP ![lb, nodeN, n, id]`: updates `height`, `sz`, and `mask` of `id`. -/
def recomputeNodeP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  let sL ← Memory.read (d 0 + 4 * d 1 + l)
  let sR ← Memory.read (d 0 + 4 * d 1 + r)
  let mL ← Memory.read (d 0 + 5 * d 1 + l)
  let mR ← Memory.read (d 0 + 5 * d 1 + r)
  let ow ← Memory.read (d 0 + 6 * d 1 + d 3)
  Memory.write (d 0 + 3 * d 1 + d 3) ((if hL < hR then hR else hL) + 1)
  Memory.write (d 0 + 4 * d 1 + d 3) (if d 2 < d 3 then sL + sR else sL + sR + 1)
  Memory.write (d 0 + 5 * d 1 + d 3) ((mL ||| mR) ||| ow)

/-- Pointer-rewiring prefix shared by `rotLeftP` (`aF = 0, bF = 1`) and `rotRightP`
(`aF = 1, bF = 0`). -/
private def rotPreP (aF bF : ℕ) (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← Memory.read (d 0 + bF * d 1 + d 3)
  let b ← Memory.read (d 0 + aF * d 1 + y)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  Memory.write (d 0 + bF * d 1 + d 3) b
  if 0 < b then Memory.write (d 0 + 2 * d 1 + b) (d 3) else pure ()
  Memory.write (d 0 + aF * d 1 + y) (d 3)
  Memory.write (d 0 + 2 * d 1 + d 3) y
  Memory.write (d 0 + 2 * d 1 + y) p
  if 0 < p then do
    let pL ← Memory.read (d 0 + p)
    if pL = d 3 then Memory.write (d 0 + p) y else Memory.write (d 0 + d 1 + p) y
  else pure ()
  pure y

/-- `rotLeftP ![lb, nodeN, n, id]`: single left rotation at `id`, returning new root `y`. -/
private def rotLeftP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 0 1 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rotRightP ![lb, nodeN, n, id]`: single right rotation at `id`, returning new root `y`. -/
private def rotRightP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 1 0 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rebalanceP ![lb, nodeN, n, id]`: local AVL rebalance at `id`, returning new subtree root. -/
def rebalanceP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  recomputeNodeP d
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  if hL + 1 < hR then do
    let rL ← Memory.read (d 0 + r)
    let rR ← Memory.read (d 0 + d 1 + r)
    let hrL ← Memory.read (d 0 + 3 * d 1 + rL)
    let hrR ← Memory.read (d 0 + 3 * d 1 + rR)
    if hrR < hrL then do
      let _ ← rotRightP ![d 0, d 1, d 2, r]
      rotLeftP d
    else rotLeftP d
  else if hR + 1 < hL then do
    let lL ← Memory.read (d 0 + l)
    let lR ← Memory.read (d 0 + d 1 + l)
    let hlL ← Memory.read (d 0 + 3 * d 1 + lL)
    let hlR ← Memory.read (d 0 + 3 * d 1 + lR)
    if hlL < hlR then do
      let _ ← rotLeftP ![d 0, d 1, d 2, l]
      rotRightP d
    else rotRightP d
  else pure (d 3)

private def Side.rotProg : Side → (Fin 4 → ℕ) → Memory.Prog ℕ
  | .left => rotLeftP
  | .right => rotRightP

private def Side.rebalanceTail (dir : Side) (lb N n id cid hcL hcR : ℕ) : Memory.Prog ℕ :=
  match dir with
  | .left =>
    if hcR < hcL then do
      let _ ← rotRightP ![lb, N, n, cid]
      rotLeftP ![lb, N, n, id]
    else rotLeftP ![lb, N, n, id]
  | .right =>
    if hcL < hcR then do
      let _ ← rotLeftP ![lb, N, n, cid]
      rotRightP ![lb, N, n, id]
    else rotRightP ![lb, N, n, id]

/-! ## Local Rotation and Parent-Link Helpers -/

section LocalHelpers

private theorem mkPair_vertCount (dir : Side) (n x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).vertCount n =
      a.vertCount n + b.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) := by
  cases dir <;> (simp only [mkPair, NodeTree.vertCount]
                 omega)

private theorem mkPair_balanced_iff (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).Balanced ↔ a.Balanced ∧ b.Balanced ∧ a.ht ≤ b.ht + 1 ∧ b.ht ≤ a.ht + 1 := by
  cases dir with
  | left => rfl
  | right =>
    simp only [mkPair, NodeTree.Balanced]
    tauto

private theorem mkPair_rot_inorder (dir : Side) (id yid : ℕ) (a b c : NodeTree) :
    (mkPair dir yid (mkPair dir id a b) c).inorder =
      (mkPair dir id a (mkPair dir yid b c)).inorder := by
  cases dir <;> simp [mkPair, NodeTree.inorder, List.append_assoc]

private theorem mkPair_rot_nodup {dir : Side} {id yid : ℕ} {a b c : NodeTree}
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup) :
    id ≠ yid ∧ id ∉ a.inorder ∧ id ∉ b.inorder ∧ id ∉ c.inorder ∧
    yid ∉ a.inorder ∧ yid ∉ b.inorder ∧ yid ∉ c.inorder ∧
    b.inorder.Nodup ∧ (∀ x ∈ a.inorder, x ∉ b.inorder) ∧ (∀ x ∈ b.inorder, x ∉ c.inorder) := by
  obtain ⟨hni_a, hni_r, _, hnd_r, ha_r⟩ := (mkPair_nodup_iff dir id a _).mp hnd
  obtain ⟨hny_b, hny_c, hnd_b, _, hb_c⟩ := (mkPair_nodup_iff dir yid b c).mp hnd_r
  refine ⟨fun h => hni_r ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inr (Or.inl h))),
    hni_a,
    fun h => hni_r ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inl h)),
    fun h => hni_r ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inr (Or.inr h))),
    fun h => ha_r yid h ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inr (Or.inl rfl))),
    hny_b, hny_c, hnd_b,
    fun x hx hb => ha_r x hx ((mkPair_mem_inorder_iff dir yid _ b c).mpr (Or.inl hb)),
    hb_c⟩

private def LevelMem.rotPreMemCore {n : ℕ} (M₀ : LevelMem n)
    (aF bF id yid bid par : ℕ) : LevelMem n :=
  let M1 := if bid = 0 then M₀.setF bF id bid else (M₀.setF bF id bid).setF 2 bid id
  ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par

private def LevelMem.rotPreMem {n : ℕ} (M₀ : LevelMem n)
    (aF bF id yid bid par : ℕ) (isLeft : Bool) : LevelMem n :=
  let M2 := M₀.rotPreMemCore aF bF id yid bid par
  if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid

private theorem LevelMem.setF_child_ne_node {n k i v j : ℕ} {dir : Side} {M : LevelMem n}
    (hj : j ≠ i) : (M.setF k i v).child dir j = M.child dir j := by
  cases dir <;> exact ite_eq_right fun h => hj h.2

private theorem LevelMem.setF_aux_of_lt_three {n k i v j : ℕ} {M : LevelMem n} (hk : k < 3) :
    (M.setF k i v).height j = M.height j ∧
    (M.setF k i v).sz j = M.sz j ∧
    (M.setF k i v).mask j = M.mask j :=
  ⟨ite_eq_right fun h => by omega, ite_eq_right fun h => by omega, ite_eq_right fun h => by omega⟩

private theorem LevelMem.apply_ite_par {n par yid : ℕ} {isLeft : Bool} {M : LevelMem n}
    (f : LevelMem n → ℕ) (h0 : f (M.setF 0 par yid) = f M) (h1 : f (M.setF 1 par yid) = f M) :
    f (if par = 0 then M else if isLeft then M.setF 0 par yid else M.setF 1 par yid) = f M := by
  split_ifs
  · rfl
  · exact h0
  · exact h1

private theorem LevelMem.rotM1_id_fields {n id yid broot par : ℕ} {dir : Side} {isLeft : Bool}
    {M₀ : LevelMem n} (hne : id ≠ yid) (hpi : par ≠ id) :
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir id =
      M₀.child dir id ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir.flip id = broot ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).parent id = yid := by
  have hd2 := Nat.ne_of_gt dir.field_lt_two
  have hdf2 := Nat.ne_of_gt dir.flip.field_lt_two
  dsimp only [LevelMem.rotPreMem, LevelMem.rotPreMemCore]
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ite_par (·.child dir id) (setF_child_ne_node hpi.symm) (setF_child_ne_node hpi.symm),
      setF_child_ne_node hne, setF_child_ne_field hd2, setF_child_ne_node hne,
      apply_ite_setF (·.child dir id) (setF_child_ne_field hd2),
      setF_child_ne_field dir.flip_field_ne]
  · rw [apply_ite_par (·.child dir.flip id) (setF_child_ne_node hpi.symm)
        (setF_child_ne_node hpi.symm), setF_child_ne_node hne, setF_child_ne_field hdf2,
      setF_child_ne_node hne, apply_ite_setF (·.child dir.flip id) (setF_child_ne_field hdf2),
      setF_child_self]
  · rw [apply_ite_par (·.parent id) (setF_parent_ne_field (by decide))
        (setF_parent_ne_field (by decide)), setF_parent_ne_node hne, setF_parent_self]

private theorem LevelMem.rotM1_yid_fields {n id yid broot par : ℕ} {dir : Side} {isLeft : Bool}
    {M₀ : LevelMem n} (hne : id ≠ yid) (hpy : par ≠ yid) :
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir yid = id ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir.flip yid =
      M₀.child dir.flip yid ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).parent yid = par := by
  have hd2 := Nat.ne_of_gt dir.field_lt_two
  have hdf2 := Nat.ne_of_gt dir.flip.field_lt_two
  dsimp only [LevelMem.rotPreMem, LevelMem.rotPreMemCore]
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ite_par (·.child dir yid) (setF_child_ne_node hpy.symm) (setF_child_ne_node hpy.symm),
      setF_child_ne_field hd2, setF_child_ne_field hd2, setF_child_self]
  · rw [apply_ite_par (·.child dir.flip yid) (setF_child_ne_node hpy.symm)
        (setF_child_ne_node hpy.symm), setF_child_ne_field hdf2, setF_child_ne_field hdf2,
      setF_child_ne_field dir.flip_field_ne.symm,
      apply_ite_setF (·.child dir.flip yid) (setF_child_ne_field hdf2),
      setF_child_ne_node hne.symm]
  · rw [apply_ite_par (·.parent yid) (setF_parent_ne_field (by decide))
        (setF_parent_ne_field (by decide)), setF_parent_self]

private theorem mem_child_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ} (dir : Side)
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).child dir i = v) :
    m (levelBase base n ℓ + dir.field * nodeCount n + i) = v := by
  cases dir with
  | left => simpa only [Side.field, Nat.zero_mul, Nat.add_zero] using mem_left_of_ofMem hi h
  | right => simpa only [Side.field, Nat.one_mul] using mem_right_of_ofMem hi h

private theorem mem_sz_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 4 * nodeCount n + t.root) = t.vertCount n := by
  have hN := hm.root_lt_nodeCount
  simpa only [LevelMem.ofMem, hN, ↓reduceIte] using hm.root_sz hnil

private theorem ParentLink.not_mem_of_pos {n par : ℕ} {M : LevelMem n} {t : NodeTree}
    {isLeft : Bool} (hpl : ParentLink n M par t isLeft) (hpos : ∀ i ∈ t.inorder, 1 ≤ i) :
    par ∉ t.inorder := by
  by_cases hp0 : par = 0
  · subst hp0
    exact fun h => Nat.not_succ_le_zero 0 (hpos 0 h)
  · exact hpl.not_mem hp0

private theorem ParentLink.le_bound_all {n par : ℕ} {M : LevelMem n} {t : NodeTree}
    {isLeft : Bool} (hpl : ParentLink n M par t isLeft) : par ≤ 3 * n := by
  by_cases hp0 : par = 0
  · omega
  · exact hpl.le_bound hp0

private theorem ParPreserved.trans_eq {n par : ℕ} {M₀ M₁ M₂ : LevelMem n} {isLeft : Bool}
    (heq : M₁.StructEqAt M₀ par) (hfin : ParPreserved M₁ M₂ par isLeft) :
    ParPreserved M₀ M₂ par isLeft where
  parent_eq hp0 := (hfin.parent_eq hp0).trans heq.parent_eq
  height_eq hp0 := (hfin.height_eq hp0).trans heq.height_eq
  sz_eq hp0 := (hfin.sz_eq hp0).trans heq.sz_eq
  mask_eq hp0 := (hfin.mask_eq hp0).trans heq.mask_eq
  otherChild_eq hp0 := by
    have h := hfin.otherChild_eq hp0
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact h.trans heq.left_eq
    · exact h.trans heq.right_eq

private theorem parentLink_of_mem_eq_inorder {n par : ℕ} {M₁ M₂ : LevelMem n}
    {t₁ t₂ : NodeTree} {isLeft : Bool}
    (hpl : ParentLink n M₁ par t₁ isLeft) (hin : t₂.inorder = t₁.inorder)
    (hrt : t₂.root = t₁.root)
    (hL : M₂.left par = M₁.left par) (hR : M₂.right par = M₁.right par) :
    ParentLink n M₂ par t₂ isLeft where
  pos := hpl.pos
  le_bound := hpl.le_bound
  not_mem hp0 := hin ▸ hpl.not_mem hp0
  child_eq hp0 := by
    have hc := hpl.child_eq hp0
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    · exact hR.trans (hc.trans hrt.symm)
    · exact hL.trans (hc.trans hrt.symm)
  left_not_mem hp0 hf := by
    rw [hL, hin]
    exact hpl.left_not_mem hp0 hf

end LocalHelpers

/-! ## Verification of `recomputeNodeP` -/

section RecomputeAndRotate

variable {w base n ℓ : ℕ}

/-- Pure `Memory.State` specification of `recomputeNodeP` (`memoryCost ≤ 12`). -/
theorem recomputeNodeP_spec {par id : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnotl : id ∉ l.inorder) (hnotr : id ∉ r.inorder)
    (hhl : l.ht ≤ 3 * n + 8) (hhr : r.ht ≤ 3 * n + 8)
    (hsz : l.vertCount n + r.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
      (NodeTree.node id l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hlt := field_addr_lt_frontier hfr
  have hHl := mem_height_of_matches hnil hml
  have hHr := mem_height_of_matches hnil hmr
  have hSl := mem_sz_of_matches hnil hml
  have hSr := mem_sz_of_matches hnil hmr
  have hMl := mem_mask_of_matches hnil hml
  have hMr := mem_mask_of_matches hnil hmr
  have hOw := mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hidN
  have hmask_eq : (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
      r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
      (LevelMem.ofMem n base ℓ s.mem).ownMask id =
      (NodeTree.node id l r).aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask := by
    simp only [NodeTree.aggMask]
    rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]
  have hmask_le : (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
      r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
      (LevelMem.ofMem n base ℓ s.mem).ownMask id ≤ 3 :=
    hmask_eq ▸ NodeTree.aggMask_le_three hown (.node id l r)
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d4 : Fin 4 → ℕ := ![lb, N, n, id]
  have hd0 : d4 0 = lb := rfl
  have hd1 : d4 1 = N := rfl
  have hd2 : d4 2 = n := rfl
  have hd3 : d4 3 = id := rfl
  change ProgSpec w (recomputeNodeP d4) s 12 _
  dsimp only [recomputeNodeP]
  rw [hd0, hd1, hd2, hd3]
  refine ProgSpec.weaken
    (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))
    (by decide) (fun _ _ h => h) ?_
  -- Step 1: read children and their cached `height`, `sz`, `mask`, plus `ownMask[id]`.
  refine ProgSpec.read_children_bind hfr hidN hL hR ?_
  refine ProgSpec.read_bind (hlt 3 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [hHl]
  refine ProgSpec.read_bind (hlt 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [hHr]
  refine ProgSpec.read_bind (hlt 4 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [hSl]
  refine ProgSpec.read_bind (hlt 4 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [hSr]
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [hMl]
  refine ProgSpec.read_bind (hlt 5 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [hMr]
  refine ProgSpec.read_bind (hlt 6 (by decide) id hidN) ?_
  rw [hOw]
  -- Step 2: write refreshed `height`, `sz`, and `mask` to slot `id`.
  have hfit_h : Fits w ((if l.ht < r.ht then r.ht else l.ht) + 1) := by split_ifs <;> fits
  have hfit_s : Fits w
      (if n < id then l.vertCount n + r.vertCount n else l.vertCount n + r.vertCount n + 1) := by
    split_ifs <;> fits
  refine ProgSpec.write_bind (hlt 3 (by decide) id hidN) hfit_h ?_
  refine ProgSpec.write_bind (hlt 4 (by decide) id hidN) hfit_s ?_
  refine ProgSpec.write (hlt 5 (by decide) id hidN) (by fits [hmask_le]) ?_
  dsimp only
  set m' := Function.update (Function.update (Function.update s.mem
    (lb + 3 * N + id) ((if l.ht < r.ht then r.ht else l.ht) + 1))
    (lb + 4 * N + id)
      (if n < id then l.vertCount n + r.vertCount n else l.vertCount n + r.vertCount n + 1))
    (lb + 5 * N + id) ((l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
      r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
      (LevelMem.ofMem n base ℓ s.mem).ownMask id)
  have hmod : OnlyModNodes base n ℓ [id] s.mem m' :=
    (((OnlyModNodes.of_update (by decide) (List.mem_singleton_self id)).trans
      (OnlyModNodes.of_update (by decide) (List.mem_singleton_self id))).trans
      (OnlyModNodes.of_update (by decide) (List.mem_singleton_self id))).mono (by simp)
  have hM' : LevelMem.ofMem n base ℓ m' =
      (((LevelMem.ofMem n base ℓ s.mem).setF 3 id ((if l.ht < r.ht then r.ht else l.ht) + 1)).setF 4
        id (if n < id then l.vertCount n + r.vertCount n else l.vertCount n + r.vertCount n + 1)
      ).setF 5 id ((l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
        r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
        (LevelMem.ofMem n base ℓ s.mem).ownMask id) := by
    rw [LevelMem.ofMem_update_field (by decide) hidN,
      LevelMem.ofMem_update_field (by decide) hidN,
      LevelMem.ofMem_update_field (by decide) hidN]
  refine ⟨rfl, hmod, hid1, hid2, ?_, ?_, ?_, ?_, ?_, ?_,
    hmod.preserves_tree_single hidN hnotl hml, hmod.preserves_tree_single hidN hnotr hmr⟩
  all_goals rw [hM']
  · simp [LevelMem.setF, hL]
  · simp [LevelMem.setF, hR]
  · simp [LevelMem.setF, hP]
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.ht]
    split_ifs <;> omega
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.vertCount]
    split_ifs <;> omega
  · simp only [LevelMem.setF, and_self, ↓reduceIte, Nat.reduceEqDiff, false_and]
    exact hmask_eq

private theorem recomputeNodeP_spec_mkPair {par id : ℕ} {dir : Side} {a b : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hA : (LevelMem.ofMem n base ℓ s.mem).child dir id = a.root)
    (hB : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = b.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnota : id ∉ a.inorder) (hnotb : id ∉ b.inorder)
    (hha : a.ht ≤ 3 * n + 8) (hhb : b.ht ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
      (mkPair dir id a b).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  cases dir with
  | left =>
    exact recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hA hB hP hma hmb hnota hnotb hha hhb
      hsz
  | right =>
    exact recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hB hA hP hmb hma hnotb hnota hhb hha
      (by omega)

/-! ## Verification of Single Rotations (`rotLeftP`, `rotRightP`) -/

/-- Parent-pointer relinking tail of `rotPreP`. -/
private theorem rotPre_linkPar_spec {id yid par : ℕ} {isLeft : Bool} {S : List ℕ}
    {m₂ : ℕ → ℕ} {fr : ℕ} {M₂ : LevelMem n}
    (hfr : levelBase base n ℓ + levelStride n ≤ fr)
    (hfit_y : Fits w yid) (hparN : par < nodeCount n)
    (hpS : 0 < par → par ∈ S)
    (hM2 : LevelMem.ofMem n base ℓ m₂ = M₂)
    (hm2_left : m₂ (levelBase base n ℓ + par) = M₂.left par)
    (hpl : par = 0 ∨ (if isLeft then M₂.left par = id else M₂.left par ≠ id)) :
    ProgSpec w (do
        if 0 < par then do
          let pL ← Memory.read (levelBase base n ℓ + par)
          if pL = id then Memory.write (levelBase base n ℓ + par) yid
          else Memory.write (levelBase base n ℓ + nodeCount n + par) yid
        else pure ()
        pure yid) ⟨m₂, fr⟩ 2 fun res s' =>
      res = yid ∧
      s'.frontier = fr ∧
      OnlyModNodes base n ℓ S m₂ s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (if par = 0 then M₂ else if isLeft then M₂.setF 0 par yid else M₂.setF 1 par yid) := by
  have hlt := field_addr_lt_frontier (s := ⟨m₂, fr⟩) hfr
  by_cases hpp : 0 < par
  · have hp0 : par ≠ 0 := by omega
    simp only [hpp, ↓reduceIte]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
    refine ProgSpec.read_bind
      (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) par hparN) ?_
    dsimp only
    rw [hm2_left]
    rcases hpl with rfl | hpl_eq
    · omega
    · have hwrite : ∀ k < 2,
          ProgSpec w (Memory.write (levelBase base n ℓ + k * nodeCount n + par) yid >>= fun _ =>
            pure yid) ⟨m₂, fr⟩ (1 + 0) fun res s' =>
            res = yid ∧ s'.frontier = fr ∧ OnlyModNodes base n ℓ S m₂ s'.mem ∧
            LevelMem.ofMem n base ℓ s'.mem = M₂.setF k par yid := fun k hk =>
        ProgSpec.write_bind (hlt k (by omega) par hparN) hfit_y
          (ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.of_update (by omega) (hpS hpp),
            (LevelMem.ofMem_update_field (by omega) hparN).trans (by rw [hM2])⟩)
      cases isLeft with
      | true =>
        simp only [↓reduceIte] at hpl_eq ⊢
        simp only [hpl_eq, hp0, ↓reduceIte]
        simpa only [Nat.zero_mul, Nat.add_zero] using hwrite 0 (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpl_eq ⊢
        simp only [hpl_eq, hp0, ↓reduceIte]
        simpa only [Nat.one_mul] using hwrite 1 (by decide)
  · have hp0 : par = 0 := by omega
    simp only [hpp, ↓reduceIte]
    exact ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.refl m₂, by simp only [hp0, ↓reduceIte, hM2]⟩)

/-- Shared write-and-relink suffix of `rotPreP` after updating `b`'s parent pointer. -/
private theorem rotPreP_writeTail_spec {aF bF id yid bid par : ℕ} {isLeft : Bool}
    {m₀ m₁ : ℕ → ℕ} {fr : ℕ}
    (hfr : levelBase base n ℓ + levelStride n ≤ fr) (hwords : Fits w (4 * n + 32))
    (haF : aF < 2) (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hpar : par ≤ 3 * n) (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid)
    (hpl : par = 0 ∨ (if isLeft then (LevelMem.ofMem n base ℓ m₀).left par = id
                      else (LevelMem.ofMem n base ℓ m₀).left par ≠ id))
    (hmod1 : OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) m₀ m₁)
    (hM1 : LevelMem.ofMem n base ℓ m₁ =
      if bid = 0 then (LevelMem.ofMem n base ℓ m₀).setF bF id bid
      else ((LevelMem.ofMem n base ℓ m₀).setF bF id bid).setF 2 bid id) :
    ProgSpec w (do
        Memory.write (levelBase base n ℓ + aF * nodeCount n + yid) id
        Memory.write (levelBase base n ℓ + 2 * nodeCount n + id) yid
        Memory.write (levelBase base n ℓ + 2 * nodeCount n + yid) par
        if 0 < par then do
          let pL ← Memory.read (levelBase base n ℓ + par)
          if pL = id then Memory.write (levelBase base n ℓ + par) yid
          else Memory.write (levelBase base n ℓ + nodeCount n + par) yid
        else pure ()
        pure yid) ⟨m₁, fr⟩ (1 + (1 + (1 + 2))) fun res s' =>
      res = yid ∧
      s'.frontier = fr ∧
      OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) m₀ s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (LevelMem.ofMem n base ℓ m₀).rotPreMem aF bF id yid bid par isLeft := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hparN : par < nodeCount n := Nat.lt_succ_of_le hpar
  have hlt := field_addr_lt_frontier (s := ⟨m₁, fr⟩) hfr
  set S := [id, yid, bid, par].filter (· ≠ 0)
  have hidS : id ∈ S := List.mem_filter.mpr ⟨by simp, decide_eq_true (by omega)⟩
  have hyS : yid ∈ S := List.mem_filter.mpr ⟨by simp, decide_eq_true (by omega)⟩
  let lb := levelBase base n ℓ
  let N := nodeCount n
  refine ProgSpec.write_bind (hlt aF (by omega) yid hyN) (by fits) ?_
  refine ProgSpec.write_bind (hlt 2 (by decide) id hidN) (by fits) ?_
  refine ProgSpec.write_bind (hlt 2 (by decide) yid hyN) (by fits) ?_
  dsimp only
  set m2 := Function.update (Function.update (Function.update m₁ (lb + aF * N + yid) id)
    (lb + 2 * N + id) yid) (lb + 2 * N + yid) par
  have hM2 : LevelMem.ofMem n base ℓ m2 =
      (LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par := by
    rw [LevelMem.ofMem_update_field (by decide) hyN,
      LevelMem.ofMem_update_field (by decide) hidN,
      LevelMem.ofMem_update_field (by omega) hyN, hM1]
    rfl
  have hmod2 : OnlyModNodes base n ℓ S m₀ m2 :=
    (((hmod1.trans (OnlyModNodes.of_update (by omega) hyS)).trans
      (OnlyModNodes.of_update (by decide) hidS)).trans
      (OnlyModNodes.of_update (by decide) hyS)).mono (by simp)
  have hM2_left : ((LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par).left par =
      (LevelMem.ofMem n base ℓ m₀).left par := by
    change ((LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par).child .left par =
      (LevelMem.ofMem n base ℓ m₀).child .left par
    dsimp only [LevelMem.rotPreMemCore]
    rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
      LevelMem.setF_child_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (fun M => M.child .left par)
        (LevelMem.setF_child_ne_field (by decide)),
      LevelMem.setF_child_ne_node hpar_ne_id]
  have hm2_left : m2 (lb + par) =
      ((LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par).left par := by
    have hpar_eq := congrFun (congrArg LevelMem.left hM2) par
    simpa only [LevelMem.ofMem, hparN, ↓reduceIte] using hpar_eq
  refine (rotPre_linkPar_spec (id := id) (yid := yid) (par := par) (S := S) hfr
    (hwords.of_le (by omega)) hparN
    (fun h => List.mem_filter.mpr ⟨by simp, decide_eq_true (by omega)⟩) hM2 hm2_left
    (hM2_left ▸ hpl)).weaken le_rfl ?_
  rintro res s₂ ⟨hres, hfr2, hmodp, hM_fin⟩
  exact ⟨hres, hfr2, (hmod2.trans hmodp).mono (by simp), hM_fin⟩

/-- Shared pointer-rewiring specification for `rotPreP aF bF` (`aF, bF < 2`),
used by `rotP_spec` for both left and right rotations. -/
private theorem rotPreP_spec {aF bF id yid bid par : ℕ} {isLeft : Bool}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (haF : aF < 2) (hbF : bF < 2)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hbid : bid ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid)
    (hy_eq : s.mem (levelBase base n ℓ + bF * nodeCount n + id) = yid)
    (hb_eq : s.mem (levelBase base n ℓ + aF * nodeCount n + yid) = bid)
    (hp_eq : s.mem (levelBase base n ℓ + 2 * nodeCount n + id) = par)
    (hpl : par = 0 ∨ (if isLeft then (LevelMem.ofMem n base ℓ s.mem).left par = id
                      else (LevelMem.ofMem n base ℓ s.mem).left par ≠ id)) :
    ProgSpec w (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun res s₁ =>
      res = yid ∧
      s₁.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) s.mem s₁.mem ∧
      LevelMem.ofMem n base ℓ s₁.mem =
        (LevelMem.ofMem n base ℓ s.mem).rotPreMem aF bF id yid bid par isLeft := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hbN : bid < nodeCount n := Nat.lt_succ_of_le hbid
  have hlt := field_addr_lt_frontier hfr
  set S := [id, yid, bid, par].filter (· ≠ 0)
  have hidS : id ∈ S := List.mem_filter.mpr ⟨by simp, decide_eq_true (by omega)⟩
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d4 : Fin 4 → ℕ := ![lb, N, n, id]
  change ProgSpec w (rotPreP aF bF d4) s 12 _
  dsimp only [rotPreP, d4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 0)))))))))
    (by decide) (fun _ _ h => h) ?_
  -- Read `y`, `b`, and `p`, then detach `y` and reattach `b` under `id`.
  refine ProgSpec.read_bind (hlt bF (by omega) id hidN) ?_
  rw [hy_eq]
  refine ProgSpec.read_bind (hlt aF (by omega) yid hyN) ?_
  rw [hb_eq]
  refine ProgSpec.read_bind (hlt 2 (by decide) id hidN) ?_
  rw [hp_eq]
  refine ProgSpec.write_bind (hlt bF (by omega) id hidN) (by fits) ?_
  set m0 := Function.update s.mem (lb + bF * N + id) bid
  have hM0 : LevelMem.ofMem n base ℓ m0 = (LevelMem.ofMem n base ℓ s.mem).setF bF id bid :=
    LevelMem.ofMem_update_field (by omega) hidN
  have hmod0 : OnlyModNodes base n ℓ S s.mem m0 := OnlyModNodes.of_update (by omega) hidS
  by_cases hbp : 0 < bid
  · have hb0 : bid ≠ 0 := by omega
    simp only [hbp, ↓reduceIte]
    refine ProgSpec.write_bind (hlt 2 (by decide) bid hbN) (hwords.of_le (by omega)) ?_
    refine rotPreP_writeTail_spec hfr hwords haF hid1 hid2 hy1 hy2 hpar hpar_ne_id hpar_ne_y hpl
      ((hmod0.trans (OnlyModNodes.of_update (S := S) (by decide) (by simp [S, hb0]))).mono
        (by simp [S])) ?_
    rw [LevelMem.ofMem_update_field (by decide) hbN, hM0]
    simp only [hb0, ↓reduceIte]
  · have hb0 : bid = 0 := by omega
    simp only [hbp, ↓reduceIte]
    refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + 2))) (by decide) (fun _ _ h => h) ?_
    exact rotPreP_writeTail_spec hfr hwords haF hid1 hid2 hy1 hy2 hpar hpar_ne_id hpar_ne_y hpl
      hmod0 (by simp only [hb0, ↓reduceIte, hM0])

/-- Matches-preservation helper after `rotPreP`, parameterized by rotation direction `dir`. -/
private theorem rotP_pre_matches {id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {a b c : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par
      (mkPair dir id a (mkPair dir yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hBx : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hAy : (LevelMem.ofMem n base ℓ s.mem).child dir yid = b.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid) :
    par ≠ id ∧ par ≠ yid ∧ par ∉ b.inorder ∧
    ProgSpec w (rotPreP dir.field dir.flip.field ![levelBase base n ℓ, nodeCount n, n, id]) s 12
      fun res s₁ =>
        res = yid ∧ s₁.frontier = s.frontier ∧
        OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s₁.mem ∧
        LevelMem.ofMem n base ℓ s₁.mem =
          (LevelMem.ofMem n base ℓ s.mem).rotPreMem dir.field dir.flip.field id yid b.root par
            isLeft ∧
        (LevelMem.ofMem n base ℓ s₁.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3) ∧
        a.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
        b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
        c.Matches n (LevelMem.ofMem n base ℓ s₁.mem) yid := by
  obtain ⟨_, hni_a, hni_b, hni_c, hny_a, hny_b, hny_c, hnd_b, ha_b, hb_c⟩ := mkPair_rot_nodup hnd
  have hb_na : b.root ∉ a.inorder := fun h =>
    ha_b _ h (root_mem_inorder_of_ne_zero (Nat.ne_of_gt (hma.mem_bounds h).1))
  have hb_nc : b.root ∉ c.inorder := fun h =>
    hb_c _ (root_mem_inorder_of_ne_zero (Nat.ne_of_gt (hmc.mem_bounds h).1)) h
  have hin_mem : ∀ x, x ∈ (mkPair dir id a (mkPair dir yid b c)).inorder ↔
      x ∈ a.inorder ∨ x = id ∨ x ∈ b.inorder ∨ x = yid ∨ x ∈ c.inorder := fun x => by
    rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hbN := hmb.root_lt_nodeCount
  have hb3 : b.root ≤ 3 * n := Nat.le_of_lt_succ hbN
  have hpar3 : par ≤ 3 * n := hpl.le_bound_all
  have hparN : par < nodeCount n := Nat.lt_succ_of_le hpar3
  have hpar_not : par ∉ (mkPair dir id a (mkPair dir yid b c)).inorder :=
    hpl.not_mem_of_pos fun x hx => by
      rcases (hin_mem x).mp hx with ha | rfl | hb | rfl | hc
      · exact (hma.mem_bounds ha).1
      · exact hid1
      · exact (hmb.mem_bounds hb).1
      · exact hy1
      · exact (hmc.mem_bounds hc).1
  have hpar_ne_id : par ≠ id := fun h => hpar_not ((hin_mem par).mpr (Or.inr (Or.inl h)))
  have hpar_ne_y : par ≠ yid := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpar_na : par ∉ a.inorder := fun h => hpar_not ((hin_mem par).mpr (Or.inl h))
  have hpar_nb : par ∉ b.inorder := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inl h))))
  have hpar_nc : par ∉ c.inorder := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hS_sub : ∀ i ∈ [id, yid, b.root, par].filter (· ≠ 0), i < nodeCount n := fun i hi => by
    have hi' := (List.mem_filter.mp hi).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> assumption
  -- Invoke `rotPreP_spec` and lift `Matches` for `a`, `b`, `c` into the post-rewire state.
  have hpre := rotPreP_spec (w := w) (aF := dir.field) (bF := dir.flip.field) (id := id)
    (yid := yid) (bid := b.root) (par := par) (isLeft := isLeft) hfr hwords
    dir.field_lt_two dir.flip.field_lt_two hid1 hid2 hy1 hy2 hb3 hpar3
    hpar_ne_id hpar_ne_y (mem_child_of_ofMem dir.flip hidN hBx) (mem_child_of_ofMem dir hyN hAy)
    (mem_parent_of_ofMem hidN hPx)
    (by
      by_cases hp0 : par = 0
      · exact Or.inl hp0
      · right
        cases isLeft with
        | true =>
          have hceq := hpl.child_eq hp0
          rw [mkPair_root] at hceq
          simpa only [↓reduceIte] using hceq
        | false =>
          have hln := hpl.left_not_mem hp0 rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact fun h => hln ((hin_mem _).mpr (Or.inr (Or.inl h))))
  refine ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hpre.weaken le_rfl ?_⟩
  rintro res s₁ ⟨hres, hfr1, hmod1, hM1_eq⟩
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_sub (by simp) hnil hown
  have hmb1 : b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id := by
    rw [hM1_eq]
    dsimp only [LevelMem.rotPreMem, LevelMem.rotPreMemCore]
    have hm1 : b.Matches n (if b.root = 0 then
        (LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id b.root
      else ((LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id b.root).setF 2 b.root id)
      id := by
      cases b with
      | nil => trivial
      | node bid bl br =>
        have hb0 : bid ≠ 0 := Nat.ne_of_gt hmb.pos
        simp only [NodeTree.root, hb0, ↓reduceIte]
        exact LevelMem.matches_setF_parent_root (by simp) hnd_b
          (LevelMem.matches_setF_of_notMem (by cases dir <;> decide) hni_b hmb)
    have hm2 := LevelMem.matches_setF_of_notMem (k := 2) (v := par) (by decide) hny_b
      (LevelMem.matches_setF_of_notMem (k := 2) (v := yid) (by decide) hni_b
        (LevelMem.matches_setF_of_notMem (k := dir.field) (v := id)
          (by cases dir <;> decide) hny_b hm1))
    by_cases hp0 : par = 0
    · simp only [hp0, ↓reduceIte]
      simpa only [hp0] using hm2
    · cases isLeft <;> simp only [hp0, Bool.false_eq_true, ↓reduceIte] <;>
        exact LevelMem.matches_setF_of_notMem (by decide) hpar_nb hm2
  have hpres_disj : ∀ {t : NodeTree} {p : ℕ}, id ∉ t.inorder → yid ∉ t.inorder →
      b.root ∉ t.inorder → par ∉ t.inorder →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) p →
      t.Matches n (LevelMem.ofMem n base ℓ s₁.mem) p :=
    fun h1 h2 h3 h4 ht => hmod1.preserves_tree hS_sub (fun i hi hmem => by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact h1 hi
      · exact h2 hi
      · exact h3 hi
      · exact h4 hi) ht
  exact ⟨hres, hfr1, hmod1, hM1_eq, hnil1, hown1,
    hpres_disj hni_a hny_a hb_na hpar_na hma, hmb1,
    hpres_disj hni_c hny_c hb_nc hpar_nc hmc⟩

/-- Parent-link and parent-preservation check after a rotation in direction `dir`. -/
private theorem rotP_post_parentLink {id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {b tOrig tNew : NodeTree} {M₀ M₁ M_fin : LevelMem n}
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid) (hpar_nb : par ∉ b.inorder)
    (hpl : ParentLink n M₀ par tOrig isLeft)
    (hin_eq : tNew.inorder = tOrig.inorder) (hrt_new : tNew.root = yid)
    (hM1_eq : M₁ = M₀.rotPreMem dir.field dir.flip.field id yid b.root par isLeft)
    (hp_eq : M_fin.StructEqAt M₁ par) :
    ParentLink n M_fin par tNew isLeft ∧ ParPreserved M₀ M_fin par isLeft := by
  set M_2 := M₀.rotPreMemCore dir.field dir.flip.field id yid b.root par
  have h2child (d : Side) : M_2.child d par = M₀.child d par := by
    dsimp only [M_2, LevelMem.rotPreMemCore]
    rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
      LevelMem.setF_child_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (fun M => M.child d par)
        (LevelMem.setF_child_ne_field (Nat.ne_of_gt d.field_lt_two)),
      LevelMem.setF_child_ne_node hpar_ne_id]
  have h2L : M_2.left par = M₀.left par := h2child .left
  have h2R : M_2.right par = M₀.right par := h2child .right
  have h2aux : ∀ f : LevelMem n → ℕ,
      (∀ (M : LevelMem n) k i v, k < 3 → f (M.setF k i v) = f M) → f M_2 = f M₀ := fun f hf => by
    dsimp only [M_2, LevelMem.rotPreMemCore]
    rw [hf _ _ _ _ (by decide), hf _ _ _ _ (by decide),
      hf _ _ _ _ (Nat.lt_succ_of_lt dir.field_lt_two),
      LevelMem.apply_ite_setF f (hf _ _ _ _ (by decide)),
      hf _ _ _ _ (Nat.lt_succ_of_lt dir.flip.field_lt_two)]
  have h2H := h2aux (·.height par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).1
  have h2S := h2aux (·.sz par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).2.1
  have h2M := h2aux (·.mask par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).2.2
  have h2P : par ≠ 0 → M_2.parent par = M₀.parent par := fun hp0 => by
    have hne_b : par ≠ b.root := fun h => hpar_nb (h ▸ root_mem_inorder_of_ne_zero (h ▸ hp0))
    dsimp only [M_2, LevelMem.rotPreMemCore]
    rw [LevelMem.setF_parent_ne_node hpar_ne_y, LevelMem.setF_parent_ne_node hpar_ne_id,
      LevelMem.setF_parent_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (·.parent par) (LevelMem.setF_parent_ne_node hne_b),
      LevelMem.setF_parent_ne_node hpar_ne_id]
  -- Assemble both `ParentLink` and `ParPreserved` for `M_fin`.
  constructor
  · refine ⟨hpl.pos, hpl.le_bound, fun hp0 => hin_eq ▸ hpl.not_mem hp0, fun hp0 => ?_,
      fun hp0 hf => ?_⟩
    · cases isLeft <;>
        simp [hrt_new, hp_eq.left_eq, hp_eq.right_eq, hM1_eq, LevelMem.rotPreMem, hp0,
          LevelMem.setF]
    · rw [hin_eq, hp_eq.left_eq, hM1_eq]
      dsimp only [LevelMem.rotPreMem]
      simp only [hp0, hf, Bool.false_eq_true, ↓reduceIte, LevelMem.setF, Nat.one_ne_zero,
        false_and]
      exact h2L.symm ▸ hpl.left_not_mem hp0 hf
  · refine ⟨fun hp0 => ?_, fun hp0 => ?_, fun hp0 => ?_, fun hp0 => ?_, fun hp0 => ?_⟩
    · rw [hp_eq.parent_eq, hM1_eq]
      cases isLeft <;> simp [LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2P hp0]
    · rw [hp_eq.height_eq, hM1_eq]
      cases isLeft <;> simp [LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2H]
    · rw [hp_eq.sz_eq, hM1_eq]
      cases isLeft <;> simp [LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2S]
    · rw [hp_eq.mask_eq, hM1_eq]
      cases isLeft <;> simp [LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2M]
    · cases isLeft
      · simp [hp_eq.left_eq, hM1_eq, LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2L]
      · simp [hp_eq.right_eq, hM1_eq, LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2R]

/-- Unified specification of `rotLeftP` (`dir = .left`) and `rotRightP` (`dir = .right`),
with `memoryCost ≤ 36`. -/
private theorem rotP_spec {id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {a b c : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par
      (mkPair dir id a (mkPair dir yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hAx : (LevelMem.ofMem n base ℓ s.mem).child dir id = a.root)
    (hBx : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hAy : (LevelMem.ofMem n base ℓ s.mem).child dir yid = b.root)
    (hBy : (LevelMem.ofMem n base ℓ s.mem).child dir.flip yid = c.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hht_a : a.ht ≤ 3 * n + 8) (hht_b : b.ht ≤ 3 * n + 8) (hht_c : c.ht ≤ 3 * n + 8)
    (hht_ab : max a.ht b.ht + 1 ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + c.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s 36 fun res s' =>
      res = yid ∧
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s'.mem ∧
      (mkPair dir yid (mkPair dir id a b) c).Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
      ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par
        (mkPair dir yid (mkPair dir id a b) c) isLeft ∧
      ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s'.mem) par isLeft := by
  obtain ⟨hid_ne_y, hni_a, hni_b, hni_c, hny_a, hny_b, hny_c, _, _, _⟩ := mkPair_rot_nodup hnd
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  obtain ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hpre⟩ :=
    rotP_pre_matches hfr hwords hnil hown hnd hpl hid1 hid2 hy1 hy2 hBx hPx hAy hma hmb hmc
  have hprog : dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id] = (do
      let y ← rotPreP dir.field dir.flip.field ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, y]
      pure y) := by
    cases dir <;> simp [Side.rotProg, Side.field, Side.flip, rotLeftP, rotRightP]
  rw [hprog]
  refine ProgSpec.weaken (C₁ := 12 + (12 + (12 + 0))) (by decide) (fun _ _ h => h) ?_
  -- Step 1: rewire pointers via `rotPreP`.
  refine ProgSpec.bind hpre ?_
  rintro yres s₁ ⟨hyres, hfr1, hmod1, hM1_eq, hnil1, hown1, hma1, hmb1, hmc1⟩
  rw [hyres]
  obtain ⟨hidA1, hidB1, hidP1⟩ :=
    LevelMem.rotM1_id_fields (broot := b.root) (dir := dir) (isLeft := isLeft)
      (M₀ := LevelMem.ofMem n base ℓ s.mem) hid_ne_y hpar_ne_id
  rw [← hM1_eq, hAx] at hidA1
  rw [← hM1_eq] at hidB1 hidP1
  -- Step 2: recompute the lowered node `id`.
  refine ProgSpec.bind (recomputeNodeP_spec_mkPair (dir := dir) (hfr1 ▸ hfr) hwords hnil1 hown1
    hid1 hid2 hidA1 hidB1 hidP1 hma1 hmb1 hni_a hni_b hht_a hht_b (by omega)) ?_
  rintro _ s₂ ⟨hfr2, hmod2, hm_id⟩
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hidN
  have h0_nid : 0 ∉ ([id] : List ℕ) := fun h => Nat.ne_of_lt hid1 (List.mem_singleton.mp h)
  obtain ⟨hnil2, hown2⟩ := hmod2.preserves_nilZero_ownMask hS_id h0_nid hnil1 hown1
  have hmc2 := hmod2.preserves_tree_single hidN hni_c hmc1
  have hy_eq2 := hmod2.ofMem_eq_of_notMem hS_id (j := yid) (by simp [hid_ne_y.symm])
  obtain ⟨hyA1, hyB1, hyP1⟩ :=
    LevelMem.rotM1_yid_fields (broot := b.root) (dir := dir) (isLeft := isLeft)
      (M₀ := LevelMem.ofMem n base ℓ s.mem) hid_ne_y hpar_ne_y
  rw [← hM1_eq] at hyA1 hyB1 hyP1
  have hyA2 : (LevelMem.ofMem n base ℓ s₂.mem).child dir yid = (mkPair dir id a b).root := by
    cases dir with
    | left => exact hy_eq2.left_eq.trans (hyA1.trans (mkPair_root ..).symm)
    | right => exact hy_eq2.right_eq.trans (hyA1.trans (mkPair_root ..).symm)
  have hyB2 : (LevelMem.ofMem n base ℓ s₂.mem).child dir.flip yid = c.root := by
    cases dir with
    | left => exact hy_eq2.right_eq.trans (hyB1.trans hBy)
    | right => exact hy_eq2.left_eq.trans (hyB1.trans hBy)
  have hyP2' : (LevelMem.ofMem n base ℓ s₂.mem).parent yid = par := hy_eq2.parent_eq.trans hyP1
  have hny_ab : yid ∉ (mkPair dir id a b).inorder := fun h => by
    rcases (mkPair_mem_inorder_iff dir id yid a b).mp h with h1 | h2 | h3
    · exact hny_a h1
    · exact hid_ne_y h2.symm
    · exact hny_b h3
  -- Step 3: recompute the promoted root `yid` and finalize framing and parent preservation.
  refine ProgSpec.bind (recomputeNodeP_spec_mkPair (dir := dir) (hfr2 ▸ hfr1 ▸ hfr) hwords
    hnil2 hown2 hy1 hy2 hyA2 hyB2 hyP2' hm_id hmc2 hny_ab hny_c
    (mkPair_ht dir id a b ▸ hht_ab) hht_c
    (by rw [mkPair_vertCount]; split_ifs <;> omega)) ?_
  rintro _ s₃ ⟨hfr3, hmod3, hm_y⟩
  have hmod_all : OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s₃.mem :=
    ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (h | rfl) | rfl
      · exact h
      · simp
        omega
      · simp
        omega
  have hp_eq := ((hmod2.trans hmod3).mono (S₂ := [id, yid]) (by simp)).ofMem_eq_of_notMem
    (fun _ hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption)
    (j := par) (by simp [hpar_ne_id, hpar_ne_y])
  obtain ⟨hpl', hpres'⟩ := rotP_post_parentLink hpar_ne_id hpar_ne_y hpar_nb hpl
    (mkPair_rot_inorder dir id yid a b c) (mkPair_root dir yid _ c) hM1_eq hp_eq.toStructEqAt
  exact ProgSpec.pure ⟨rfl, hfr3.trans (hfr2.trans hfr1), hmod_all, hm_y, hpl', hpres'⟩

end RecomputeAndRotate

/-! ## Verification of `rebalanceP` -/

/-- Postcondition shared across rebalance branches for `t` with child heights `h1, h2`. -/
structure RebalancePost (base n ℓ par : ℕ) (isLeft : Bool) (t : NodeTree)
    (h1 h2 : ℕ) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s.frontier
  /-- Only nodes of `t` and non-zero `par` are modified. -/
  onlyMod : OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s.mem s'.mem
  /-- Resulting balanced tree matching memory at `par` with restored height bounds. -/
  exists_tree : ∃ t' : NodeTree,
    t'.Balanced ∧ t'.inorder = t.inorder ∧ t'.root = res ∧
    (if h1 + 1 < h2 ∨ h2 + 1 < h1 then max h1 h2 ≤ t'.ht else t'.ht = max h1 h2 + 1) ∧
    t'.ht ≤ max h1 h2 + 1 ∧
    t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
    ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par t' isLeft ∧
    ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s'.mem) par isLeft

section RebalanceVerification

variable {w base n ℓ : ℕ}

private theorem rebalance_read_child_hts {cid C : ℕ} {l r : NodeTree}
    {s : Memory.State} {Post : ℕ → Memory.State → Prop}
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog ℕ}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) (hcN : cid < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left cid = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right cid = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hcont : ProgSpec w (k l.root r.root l.ht r.ht) s C Post) :
    ProgSpec w (do
      let cL ← Memory.read (levelBase base n ℓ + cid)
      let cR ← Memory.read (levelBase base n ℓ + nodeCount n + cid)
      let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
      let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
      k cL cR hcL hcR) s (4 + C) Post := by
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + C)))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using
      field_addr_lt_frontier hfr 0 (by decide) cid hcN) ?_
  rw [mem_left_of_ofMem hcN hL]
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) cid hcN) ?_
  rw [mem_right_of_ofMem hcN hR]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hml]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmr]
  exact hcont

private theorem rebalance_onlyMod_single {id cid par : ℕ} {t mid : NodeTree}
    {m₀ m₁ m₂ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] m₀ m₁)
    (hmod2 : OnlyModNodes base n ℓ ([id, cid, mid.root, par].filter (· ≠ 0)) m₁ m₂)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder)
    (hmid : ∀ i ∈ mid.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) m₀ m₂ :=
  (hmod1.trans hmod2).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with rfl | ⟨h1, hne⟩
    · exact Or.inl hid
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl hid
      · exact Or.inl hcid
      · exact Or.inl (hmid _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inr ⟨rfl, hne⟩

private theorem rebalance_onlyMod_double {id cid zid par : ℕ} {t m1 m2 : NodeTree}
    {s₀ s₁ s₂ s₃ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] s₀ s₁)
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m1.root, id].filter (· ≠ 0)) s₁ s₂)
    (hmod3 : OnlyModNodes base n ℓ ([id, zid, m2.root, par].filter (· ≠ 0)) s₂ s₃)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder) (hzid : zid ∈ t.inorder)
    (hm1 : ∀ i ∈ m1.inorder, i ∈ t.inorder) (hm2 : ∀ i ∈ m2.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s₀ s₃ :=
  ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with (rfl | ⟨h1, hne⟩) | ⟨h2, hne⟩
    · exact Or.inl hid
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl hcid
      · exact Or.inl hzid
      · exact Or.inl (hm1 _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inl hid
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact Or.inl hid
      · exact Or.inl hzid
      · exact Or.inl (hm2 _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inr ⟨rfl, hne⟩

private theorem parPreserved_child_outer {id : ℕ} {dir : Side} {M₁ M₂ : LevelMem n}
    (hid1 : 1 ≤ id) (hpres : ParPreserved M₁ M₂ id (dir == .right)) :
    M₂.parent id = M₁.parent id ∧ M₂.child dir id = M₁.child dir id := by
  have hne : id ≠ 0 := by omega
  refine ⟨hpres.parent_eq hne, ?_⟩
  have hOut := hpres.otherChild_eq hne
  cases dir with
  | left =>
    have hbeq : (Side.left == Side.right) = false := by decide
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hOut
    exact hOut
  | right =>
    have hbeq : (Side.right == Side.right) = true := by decide
    simp only [hbeq, ↓reduceIte] at hOut
    exact hOut

private theorem parentLink_child_inner {id : ℕ} {dir : Side} {t : NodeTree} {M : LevelMem n}
    (hid1 : 1 ≤ id) (hpl : ParentLink n M id t (dir == .right)) :
    M.child dir.flip id = t.root := by
  have hpe := hpl.child_eq (by omega)
  cases dir with
  | left =>
    have hbeq : (Side.left == Side.right) = false := by decide
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpe
    exact hpe
  | right =>
    have hbeq : (Side.right == Side.right) = true := by decide
    simp only [hbeq, ↓reduceIte] at hpe
    exact hpe

private theorem rot_double_mid_preserve {id cid zid par : ℕ} {dir : Side}
    {outer m1 m2 far : NodeTree} {m₁ m₂ : ℕ → ℕ} {isLeft : Bool}
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m2.root, id].filter (· ≠ 0)) m₁ m₂)
    (hnil1 : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown1 : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3)
    (hcidN : cid < nodeCount n) (hzidN : zid < nodeCount n) (hm2N : m2.root < nodeCount n)
    (hidN : id < nodeCount n)
    (hnd : (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder.Nodup)
    (hother : outer.Matches n (LevelMem.ofMem n base ℓ m₁) id)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ m₁) par
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)) isLeft) :
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3) ∧
    outer.Matches n (LevelMem.ofMem n base ℓ m₂) id ∧
    (LevelMem.ofMem n base ℓ m₂).StructEqAt (LevelMem.ofMem n base ℓ m₁) par := by
  obtain ⟨hni_o, _, _, _, ho_c⟩ := (mkPair_nodup_iff dir id outer _).mp hnd
  have hS_sub : ∀ i ∈ [cid, zid, m2.root, id].filter (· ≠ 0), i < nodeCount n := fun i hi => by
    have hi' := (List.mem_filter.mp hi).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> assumption
  have hmem_hv : ∀ i ∈ [cid, zid, m2.root].filter (· ≠ 0),
      i ∈ (mkPair dir cid (mkPair dir zid m1 m2) far).inorder := fun i hi => by
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hi
    rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
    rcases hi.1 with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (root_mem_inorder_of_ne_zero hi.2)))
  have hpar_nS : par ∉ [cid, zid, m2.root, id].filter (· ≠ 0) := fun hmem => by
    by_cases hp0 : par = 0
    · subst hp0
      simp at hmem
    · simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hmem
      apply hpl.not_mem hp0
      rw [mkPair_mem_inorder_iff]
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hmem.2])))
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hmem.2])))
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hmem.2])))
      · exact Or.inr (Or.inl rfl)
  have hp_eq := hmod2.ofMem_eq_of_notMem hS_sub hpar_nS
  obtain ⟨hnil2, hown2⟩ := hmod2.preserves_nilZero_ownMask hS_sub (by simp) hnil1 hown1
  refine ⟨hnil2, hown2,
    hmod2.preserves_tree hS_sub (fun i hi hmem => by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact ho_c _ hi (hmem_hv _ (by simp [hmem.2]))
      · exact ho_c _ hi (hmem_hv _ (by simp [hmem.2]))
      · exact ho_c _ hi (hmem_hv _ (by simp [hmem.2]))
      · exact hni_o hi) hother,
    hp_eq.toStructEqAt⟩

private theorem mkPair_child_parentLink {id : ℕ} {M : LevelMem n} {dir : Side}
    {outer heavy : NodeTree}
    (hnd : (mkPair dir id outer heavy).inorder.Nodup)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut : M.child dir id = outer.root) (hHv : M.child dir.flip id = heavy.root)
    (hmHv : heavy.Matches n M id) :
    ParentLink n M id heavy (dir == .right) := by
  obtain ⟨_, hni_h, _, _, ho_h⟩ := (mkPair_nodup_iff dir id outer heavy).mp hnd
  refine ⟨fun _ => hid1, fun _ => hid2, fun _ => hni_h, fun _ => ?_, fun _ hf => ?_⟩
  · cases dir with
    | left =>
      have hbeq : (Side.left == Side.right) = false := by decide
      simpa only [hbeq, Bool.false_eq_true, ↓reduceIte, LevelMem.child, Side.flip] using hHv
    | right =>
      have hbeq : (Side.right == Side.right) = true := by decide
      simpa only [hbeq, ↓reduceIte, LevelMem.child, Side.flip] using hHv
  · cases dir with
    | right => simp at hf
    | left =>
      intro hmem
      cases outer with
      | nil =>
        have h1 := (hmHv.mem_bounds hmem).1
        simp only [LevelMem.child, NodeTree.root] at hOut
        omega
      | node oid _ _ =>
        simp only [LevelMem.child, NodeTree.root] at hOut
        rw [hOut] at hmem
        exact ho_h oid (by simp [NodeTree.inorder]) hmem

/-- Common post-`recomputeNodeP` state invariants shared across the rebalance branch specs. -/
private structure RebalancePre (w base n ℓ id par : ℕ) (s s₁ : Memory.State) : Prop where
  fr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier
  fr1 : s₁.frontier = s.frontier
  words : Fits w (4 * n + 32)
  nil1 : (LevelMem.ofMem n base ℓ s₁.mem).NilZero
  own1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3
  mod1 : OnlyModNodes base n ℓ [id] s.mem s₁.mem
  par_eq : (LevelMem.ofMem n base ℓ s₁.mem).StructEqAt (LevelMem.ofMem n base ℓ s.mem) par

/-- Double-rotation case of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceDouble_spec {id par cid zid : ℕ} {dir : Side} {isLeft : Bool}
    {outer m1 m2 far : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hm1_b : m1.Balanced) (hm2_b : m2.Balanced) (hfar_b : far.Balanced)
    (hmb1 : m1.ht ≤ m2.ht + 1) (hmb2 : m2.ht ≤ m1.ht + 1)
    (hcb1 : (mkPair dir zid m1 m2).ht ≤ far.ht + 1)
    (hcb2 : far.ht ≤ (mkPair dir zid m1 m2).ht + 1)
    (hdiff : (mkPair dir cid (mkPair dir zid m1 m2) far).ht ≤ outer.ht + 2)
    (hbig : outer.ht + 1 < (mkPair dir cid (mkPair dir zid m1 m2) far).ht)
    (hmid_big : far.ht < (mkPair dir zid m1 m2).ht)
    (hnd : (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = cid)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : (mkPair dir cid (mkPair dir zid m1 m2) far).Matches n (LevelMem.ofMem n base ℓ s₁.mem)
      id)
    (hht_hv : (mkPair dir cid (mkPair dir zid m1 m2) far).ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + (mkPair dir cid (mkPair dir zid m1 m2) far).vertCount n + 2 ≤
      4 * n + 32) :
    ProgSpec w (do
        let _ ← dir.flip.rotProg ![levelBase base n ℓ, nodeCount n, n, cid]
        dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 72
      (RebalancePost base n ℓ par isLeft
        (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far))
        outer.ht (mkPair dir cid (mkPair dir zid m1 m2) far).ht s) := by
  have hflip_in : mkPair dir.flip cid far (mkPair dir.flip zid m2 m1) =
      mkPair dir cid (mkPair dir zid m1 m2) far := by cases dir <;> rfl
  have hflip_out : mkPair dir.flip zid (mkPair dir.flip cid far m2) m1 =
      mkPair dir zid m1 (mkPair dir cid m2 far) := by cases dir <;> rfl
  obtain ⟨_, _, _, hnd_c, _⟩ := (mkPair_nodup_iff dir id outer _).mp hnd
  obtain ⟨hc1, hc2, hAc, hBc, hPc, _, _, _, hmMid, hmFar⟩ := mkPair_matches_iff.mp hmHv1
  obtain ⟨hz1, hz2, hAz, hBz, _, _, _, _, hm1, hm2⟩ := mkPair_matches_iff.mp hmMid
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hcidN : cid < nodeCount n := Nat.lt_succ_of_le hc2
  have hzidN : zid < nodeCount n := Nat.lt_succ_of_le hz2
  have hpl_c := mkPair_child_parentLink hnd hid1 hid2 hOut1
    (hHv1.trans (mkPair_root dir cid _ _).symm) hmHv1
  have hht_hv' : max (max m1.ht m2.ht + 1) far.ht + 1 ≤ 3 * n + 7 :=
    mkPair_ht dir zid m1 m2 ▸ mkPair_ht dir cid (mkPair dir zid m1 m2) far ▸ hht_hv
  have hsz_c : far.vertCount n + m2.vertCount n + m1.vertCount n + 2 ≤ 4 * n + 32 := by
    rw [mkPair_vertCount, mkPair_vertCount] at hsz
    omega
  -- Step 1: inner rotation at `cid` in direction `dir.flip`.
  have hrot1 := rotP_spec (w := w) (dir := dir.flip) (a := far) (b := m2) (c := m1)
    hpre.fr_s1 hpre.words hpre.nil1 hpre.own1 (hflip_in ▸ hnd_c) (hflip_in ▸ hpl_c) hc1 hc2 hz1 hz2
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hBc)
    (by cases dir <;> simpa only [Side.flip, LevelMem.child, mkPair_root] using hAc) hPc
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hBz)
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hAz)
    hmFar hm2 hm1 (by omega) (by omega) (by omega) (by omega) hsz_c
  refine ProgSpec.weaken (C₁ := 36 + 36) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.bind hrot1 ?_
  rintro _ s₂ ⟨_, hfr2, hmod2, hm_z, hpl2, hid_pres⟩
  obtain ⟨hnil2, hown2, hmOut2, hp_eq2⟩ :=
    rot_double_mid_preserve hmod2 hpre.nil1 hpre.own1 hcidN hzidN hm2.root_lt_nodeCount hidN hnd
      hmOut1 hpl1
  have hm_z' : (mkPair dir zid m1 (mkPair dir cid m2 far)).Matches n
      (LevelMem.ofMem n base ℓ s₂.mem) id := hflip_out ▸ hm_z
  have hin_mid : (mkPair dir id outer (mkPair dir zid m1 (mkPair dir cid m2 far))).inorder =
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder := by
    cases dir <;> simp [mkPair, NodeTree.inorder, List.append_assoc]
  have hpl_mid := parentLink_of_mem_eq_inorder hpl1 hin_mid (by simp [mkPair_root])
    hp_eq2.left_eq hp_eq2.right_eq
  obtain ⟨hidP2, hidOut2⟩ := parPreserved_child_outer hid1 hid_pres
  have hHv2 : (LevelMem.ofMem n base ℓ s₂.mem).child dir.flip id = zid := by
    simpa only [mkPair_root] using parentLink_child_inner hid1 hpl2
  obtain ⟨_, _, hAz2, hBz2, _, _, _, _, hm1_2, hmc_2⟩ := mkPair_matches_iff.mp hm_z'
  have hsz_o : outer.vertCount n + m1.vertCount n + (mkPair dir cid m2 far).vertCount n + 2 ≤
      4 * n + 32 := by
    rw [mkPair_vertCount, mkPair_vertCount] at hsz
    rw [mkPair_vertCount]
    omega
  have hht_c2 : (mkPair dir cid m2 far).ht ≤ 3 * n + 8 :=
    (mkPair_ht dir cid m2 far).symm ▸ by omega
  -- Step 2: outer rotation at `id` in direction `dir`.
  refine (rotP_spec (w := w) (dir := dir) (a := outer) (b := m1) (c := mkPair dir cid m2 far)
    (hfr2 ▸ hpre.fr_s1) hpre.words hnil2 hown2 (hin_mid ▸ hnd) hpl_mid hid1 hid2 hz1 hz2
    (hidOut2.trans hOut1) hHv2 (hidP2.trans hP1) hAz2 hBz2 hmOut2 hm1_2 hmc_2
    (by omega) (by omega) hht_c2 (by omega) hsz_o).weaken le_rfl ?_
  rintro res s₃ ⟨hres, hfr3, hmod3, hm_fin, hpl_fin, hpar_fin⟩
  have hmem_m : ∀ (u : NodeTree), u ∈ [m2, m1] → ∀ i ∈ u.inorder,
      i ∈ (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder := by
    intro u hu i hi
    rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
    rcases List.mem_cons.mp hu with rfl | h1
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hi))))
    · rw [List.mem_singleton.mp h1] at hi
      exact Or.inr (Or.inr (Or.inl (Or.inl hi)))
  refine ⟨hfr3.trans (hfr2.trans hpre.fr1),
    rebalance_onlyMod_double hpre.mod1 hmod2 hmod3
      ((mkPair_mem_inorder_iff dir id id _ _).mpr (Or.inr (Or.inl rfl)))
      (by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
      (hmem_m m2 (by simp)) (hmem_m m1 (by simp)),
    mkPair dir zid (mkPair dir id outer m1) (mkPair dir cid m2 far), ?_,
    (mkPair_rot_inorder dir id zid outer m1 _).trans hin_mid,
    (mkPair_root dir zid _ _).trans hres.symm, ?_, ?_,
    hm_fin, hpl_fin,
    ParPreserved.trans_eq
      ⟨hp_eq2.left_eq.trans hpre.par_eq.left_eq, hp_eq2.right_eq.trans hpre.par_eq.right_eq,
        hp_eq2.parent_eq.trans hpre.par_eq.parent_eq, hp_eq2.height_eq.trans hpre.par_eq.height_eq,
        hp_eq2.sz_eq.trans hpre.par_eq.sz_eq, hp_eq2.mask_eq.trans hpre.par_eq.mask_eq⟩
      hpar_fin⟩
  · simp only [mkPair_balanced_iff, mkPair_ht] at hcb1 hcb2 hdiff hbig hmid_big ⊢
    exact ⟨⟨hout_b, hm1_b, by omega, by omega⟩, ⟨hm2_b, hfar_b, by omega, by omega⟩,
      by omega, by omega⟩
  · simp only [hbig, true_or, ↓reduceIte]
    simp only [mkPair_ht] at hcb1 hcb2 hdiff hbig hmid_big ⊢
    omega
  · simp only [mkPair_ht] at hcb1 hcb2 hdiff hbig hmid_big ⊢
    omega

/-- Single-rotation case of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceSingle_spec {id par cid : ℕ} {dir : Side} {isLeft : Bool}
    {outer mid far : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hmid_b : mid.Balanced) (hfar_b : far.Balanced)
    (hcb1 : mid.ht ≤ far.ht + 1) (hcb2 : far.ht ≤ mid.ht + 1)
    (hdiff : (mkPair dir cid mid far).ht ≤ outer.ht + 2)
    (hbig : outer.ht + 1 < (mkPair dir cid mid far).ht)
    (hnot_mid : ¬far.ht < mid.ht)
    (hnd : (mkPair dir id outer (mkPair dir cid mid far)).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par
      (mkPair dir id outer (mkPair dir cid mid far)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = cid)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : (mkPair dir cid mid far).Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht_hv : (mkPair dir cid mid far).ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + (mkPair dir cid mid far).vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 72
      (RebalancePost base n ℓ par isLeft
        (mkPair dir id outer (mkPair dir cid mid far))
        outer.ht (mkPair dir cid mid far).ht s) := by
  obtain ⟨hc1, hc2, hAc, hBc, _, _, _, _, hmMid, hmFar⟩ := mkPair_matches_iff.mp hmHv1
  have hht_hv' : max mid.ht far.ht + 1 ≤ 3 * n + 7 := by simpa only [mkPair_ht] using hht_hv
  have hsz_o : outer.vertCount n + mid.vertCount n + far.vertCount n + 2 ≤ 4 * n + 32 := by
    rw [mkPair_vertCount] at hsz
    omega
  refine (rotP_spec (w := w) (dir := dir) (a := outer) (b := mid) (c := far)
    hpre.fr_s1 hpre.words hpre.nil1 hpre.own1 hnd hpl1 hid1 hid2 hc1 hc2 hOut1 hHv1 hP1 hAc hBc
    hmOut1 hmMid hmFar (by omega) (by omega) (by omega) (by omega) hsz_o).weaken (by decide) ?_
  rintro res s₂ ⟨hres, hfr2, hmod2, hm_fin, hpl_fin, hpar_fin⟩
  refine ⟨hfr2.trans hpre.fr1,
    rebalance_onlyMod_single hpre.mod1 hmod2
      ((mkPair_mem_inorder_iff dir id id _ _).mpr (Or.inr (Or.inl rfl)))
      (by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (fun _ h => by
        rw [mkPair_mem_inorder_iff, mkPair_mem_inorder_iff]
        exact Or.inr (Or.inr (Or.inl h))),
    mkPair dir cid (mkPair dir id outer mid) far, ?_,
    mkPair_rot_inorder dir id cid outer mid far,
    (mkPair_root dir cid _ far).trans hres.symm, ?_, ?_,
    hm_fin, hpl_fin, ParPreserved.trans_eq hpre.par_eq hpar_fin⟩
  · simp only [mkPair_balanced_iff, mkPair_ht] at hcb1 hcb2 hdiff hbig hnot_mid ⊢
    exact ⟨⟨hout_b, hmid_b, by omega, by omega⟩, hfar_b, by omega, by omega⟩
  · simp only [hbig, true_or, ↓reduceIte]
    simp only [mkPair_ht] at hcb1 hcb2 hdiff hbig hnot_mid ⊢
    omega
  · simp only [mkPair_ht] at hcb1 hcb2 hdiff hbig hnot_mid ⊢
    omega

/-- Heavy-branch dispatcher of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceHeavy_spec {id par : ℕ} {dir : Side} {isLeft : Bool}
    {outer hv : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hhv_b : hv.Balanced)
    (hdiff : hv.ht ≤ outer.ht + 2) (hbig : outer.ht + 1 < hv.ht)
    (hnd : (mkPair dir id outer hv).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par (mkPair dir id outer hv) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = hv.root)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : hv.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht_hv : hv.ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + hv.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (do
        let cL ← Memory.read (levelBase base n ℓ + hv.root)
        let cR ← Memory.read (levelBase base n ℓ + nodeCount n + hv.root)
        let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
        let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
        dir.rebalanceTail (levelBase base n ℓ) (nodeCount n) n id hv.root hcL hcR) s₁ 76
      (RebalancePost base n ℓ par isLeft (mkPair dir id outer hv) outer.ht hv.ht s) := by
  cases hv with
  | nil => simp [NodeTree.ht] at hbig
  | node cid cA cB =>
    have hcidN : cid < nodeCount n := Nat.lt_succ_of_le hmHv1.le_bound
    refine rebalance_read_child_hts (C := 72) hpre.fr_s1 hpre.nil1 hcidN hmHv1.left_eq
      hmHv1.right_eq hmHv1.left_matches hmHv1.right_matches ?_
    let mid : NodeTree := dir.pick cB cA
    let far : NodeTree := dir.pick cA cB
    have hhv_eq : NodeTree.node cid cA cB = mkPair dir cid mid far := by cases dir <;> rfl
    have hprog : dir.rebalanceTail (levelBase base n ℓ) (nodeCount n) n id cid cA.ht cB.ht =
        (if far.ht < mid.ht then do
          let _ ← dir.flip.rotProg ![levelBase base n ℓ, nodeCount n, n, cid]
          dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]
        else dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) := by
      cases dir <;> rfl
    dsimp only [NodeTree.root]
    rw [hprog]
    rw [hhv_eq] at hhv_b hdiff hbig hnd hpl1 hmHv1 hht_hv hsz ⊢
    obtain ⟨hmid_b, hfar_b, hcb_d1, hcb_d2⟩ := (mkPair_balanced_iff dir cid mid far).mp hhv_b
    by_cases hmid_big : far.ht < mid.ht
    · simp only [hmid_big, ↓reduceIte]
      rcases hmid_def : mid with _ | ⟨zid, mA, mB⟩
      · simp [hmid_def, NodeTree.ht] at hmid_big
      · let m1 : NodeTree := dir.pick mB mA
        let m2 : NodeTree := dir.pick mA mB
        have hmid_eq : NodeTree.node zid mA mB = mkPair dir zid m1 m2 := by cases dir <;> rfl
        rw [hmid_def] at hmid_b hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1 hmHv1 hht_hv hsz
        rw [hmid_eq] at hmid_b hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1 hmHv1 hht_hv hsz ⊢
        obtain ⟨hm1_b, hm2_b, hmb_d1, hmb_d2⟩ := (mkPair_balanced_iff dir zid m1 m2).mp hmid_b
        exact rebalanceDouble_spec hpre hout_b hm1_b hm2_b hfar_b hmb_d1 hmb_d2
          hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1 hid1 hid2 hOut1 hHv1 hP1 hmOut1
          hmHv1 hht_hv hsz
    · simp only [hmid_big, ↓reduceIte]
      exact rebalanceSingle_spec hpre hout_b hmid_b hfar_b hcb_d1 hcb_d2 hdiff hbig hmid_big
        hnd hpl1 hid1 hid2 hOut1 hHv1 hP1 hmOut1 hmHv1 hht_hv hsz

/-- Pure `Memory.State` specification of `rebalanceP` (`memoryCost ≤ 96`). -/
theorem rebalanceP_spec {id par : ℕ} {isLeft : Bool} {l r : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hlb : l.Balanced) (hrb : r.Balanced)
    (hdiff_lr : l.ht ≤ r.ht + 2) (hdiff_rl : r.ht ≤ l.ht + 2)
    (hnd : (NodeTree.node id l r).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id l r) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hht_l : l.ht ≤ 3 * n + 7) (hht_r : r.ht ≤ 3 * n + 7)
    (hsz : l.vertCount n + r.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (rebalanceP ![levelBase base n ℓ, nodeCount n, n, id]) s 96
      (RebalancePost base n ℓ par isLeft (.node id l r) l.ht r.ht s) := by
  obtain ⟨hni_l, hni_r, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hpar_ne_id : par ≠ id := fun h =>
    hpl.not_mem_of_pos (fun i hi => by
      simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hi
      rcases hi with (hl | rfl) | hr
      · exact (hml.mem_bounds hl).1
      · exact hid1
      · exact (hmr.mem_bounds hr).1) (h ▸ by simp [NodeTree.inorder])
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun _ hi => (List.mem_singleton.mp hi) ▸ hidN
  let d4 : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, id]
  change ProgSpec w (rebalanceP d4) s 96 _
  dsimp only [rebalanceP, d4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 12 + (4 + 76)) (by decide) (fun _ _ h => h) ?_
  -- Step 1: recompute `id`'s metadata, then read child heights.
  refine ProgSpec.bind (recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hL hR hP hml hmr
    hni_l hni_r (by omega) (by omega) (by omega)) ?_
  rintro _ s₁ ⟨hfr1, hmod1, hm1⟩
  have hfr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier := hfr1 ▸ hfr
  have h0_nid : 0 ∉ ([id] : List ℕ) := fun h => Nat.ne_of_lt hid1 (List.mem_singleton.mp h)
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_id h0_nid hnil hown
  have hp_eq1 := hmod1.ofMem_eq_of_notMem hS_id (j := par) (by simp [hpar_ne_id])
  have hpl1 := parentLink_of_mem_eq_inorder hpl rfl rfl hp_eq1.left_eq hp_eq1.right_eq
  have hpre : RebalancePre w base n ℓ id par s s₁ :=
    ⟨hfr_s1, hfr1, hwords, hnil1, hown1, hmod1, hp_eq1.toStructEqAt⟩
  refine rebalance_read_child_hts (C := 76) hfr_s1 hnil1 hidN hm1.left_eq hm1.right_eq
    hm1.left_matches hm1.right_matches ?_
  -- Step 2: dispatch to right-heavy, left-heavy, or already-balanced branch.
  by_cases hRbig : l.ht + 1 < r.ht
  · simp only [hRbig, ↓reduceIte]
    exact rebalanceHeavy_spec (dir := .left) hpre hlb hrb hdiff_rl hRbig hnd hpl1 hid1 hid2
      hm1.left_eq hm1.right_eq hm1.parent_eq hm1.left_matches hm1.right_matches hht_r hsz
  · simp only [hRbig, ↓reduceIte]
    by_cases hLbig : r.ht + 1 < l.ht
    · simp only [hLbig, ↓reduceIte]
      refine (rebalanceHeavy_spec (dir := .right) (outer := r) (hv := l) hpre
        hrb hlb hdiff_lr hLbig hnd hpl1 hid1 hid2 hm1.right_eq hm1.left_eq hm1.parent_eq
        hm1.right_matches hm1.left_matches hht_l (by omega)).weaken le_rfl ?_
      rintro res s' hpost
      obtain ⟨t', hb', hin', hrt', hlo', hhi', hm', hpl', hpr'⟩ := hpost.exists_tree
      refine ⟨hpost.frontier_eq, hpost.onlyMod, t', hb', hin', hrt', ?_, ?_, hm', hpl', hpr'⟩
      · simp only [hLbig, or_true, true_or, ↓reduceIte] at hlo' ⊢
        omega
      · omega
    · simp only [hLbig, ↓reduceIte]
      refine ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h) (ProgSpec.pure ?_)
      refine ⟨hfr1, hmod1.mono (by simp [NodeTree.inorder]), .node id l r,
        ⟨hlb, hrb, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht],
        hm1, hpl1,
        ⟨fun _ => hp_eq1.parent_eq, fun _ => hp_eq1.height_eq, fun _ => hp_eq1.sz_eq,
          fun _ => hp_eq1.mask_eq,
          fun _ => by cases isLeft <;> simp [hp_eq1.left_eq, hp_eq1.right_eq]⟩⟩

end RebalanceVerification

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
