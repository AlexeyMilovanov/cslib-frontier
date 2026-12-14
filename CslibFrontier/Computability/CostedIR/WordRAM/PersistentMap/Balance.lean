/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
public import CslibFrontier.DataStructure.AVLTree.Side
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.Width
import Mathlib.Tactic.FinCases

/-!
# AVL rebalancing, search-path zippers, and `O(1)` Word-RAM rebalancing for `CostedIR`

Layers AVL rebalancing (`AVLTree.balance` / `AVLTree.balanceAt`), search-path zipper
reconstruction (`MapAVL.ZipperFrame`, `MapAVL.ZipperValid`, `MapAVL.rebuildBalance`), and the
certified `O(1)` Word-RAM rebalancing routine (`balanceCode`, using `Cslib.WordRAM.loadRecord` and
private `O(1)` node allocation `mkNodeCode` atop `MapAVL.Rep.allocWords_node`) onto
`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/AVL.lean` (tracked under #2205;
consumed by the follow-up persistent insertion routine `mSet`).

Structural cached-height consistency (`AVLTree.heightConsistent_balance`), balance preservation,
height bounds (`AVLTree.balanced_and_height_balance`), and side-parameterized rotation reductions
(`AVLTree.mkNodeAt`, `AVLTree.balanceAt`, `AVLTree.balanceAt_single`, `AVLTree.balanceAt_double`,
`AVLTree.balanceAt_balanced`) are reused directly from
`CslibFrontier/DataStructure/AVLTree/Basic.lean` and
`CslibFrontier/DataStructure/AVLTree/Side.lean`.

## Main definitions

- `MapAVL.ZipperFrame`, `MapAVL.rebuildBalance`, `MapAVL.ZipperValid`: search-path zipper frame
  record, upwards AVL rebalancing, and validity predicate.
- `balanceCode`: `O(1)` single/double AVL rebalancing routine on `Fin 24` (`≤ 168` instructions,
  `≤ 18` arena words).

## Main results

- `MapAVL.toList_balance`, `MapAVL.toList_balanceAt`: `AVLTree.balance` and `AVLTree.balanceAt`
  preserve the in-order entry list.
- `MapAVL.rebuildBalance_spec`: upwards zipper rebalancing preserves `MapAVL.Valid`, updates
  `numNodes` by `δ`, and refines `mSetVal` up to `MapEquiv`.
- `balanceCode_preserves`, `balanceCode_not_readsWidth`, `balanceCode_isRandFree`,
  `balanceCode_execWithin`: input-register preservation, width independence, randomness-freeness,
  and certified Word-RAM execution for `O(1)` rebalancing.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

namespace MapAVL

/-! ## 1. Pure Rotations and Rebalancing Traversal -/

section Structure

variable {α β : Type}

private theorem toList_mkNode (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.mkNode kv l r) = l.toList ++ kv :: r.toList := by
  rcases kv with ⟨k, v⟩; rfl

private theorem toList_rotateRight (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.rotateRight kv l r) = l.toList ++ kv :: r.toList := by
  cases l with
  | nil => exact toList_mkNode ..
  | node lkv _ ll lr =>
    rcases kv with ⟨k, v⟩; rcases lkv with ⟨lk, lv⟩
    simp [AVLTree.rotateRight, AVLTree.mkNode, List.append_assoc]

private theorem toList_rotateLeft (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.rotateLeft kv l r) = l.toList ++ kv :: r.toList := by
  cases r with
  | nil => exact toList_mkNode ..
  | node rkv _ rl rr =>
    rcases kv with ⟨k, v⟩; rcases rkv with ⟨rk, rv⟩
    simp [AVLTree.rotateLeft, AVLTree.mkNode, List.append_assoc]

private theorem toList_node' (kv : α × β) (h : ℕ) (l r : MapAVL α β) :
    MapAVL.toList (.node kv h l r) = l.toList ++ kv :: r.toList := by
  rcases kv with ⟨k, v⟩
  rfl

/-- `AVLTree.balance` preserves the in-order entry list. -/
theorem toList_balance (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.balance kv l r) = l.toList ++ kv :: r.toList := by
  unfold AVLTree.balance
  repeat' split
  all_goals simp [toList_rotateRight, toList_rotateLeft, toList_mkNode, toList_node',
    List.append_assoc]

/-- `AVLTree.balanceAt` preserves the in-order entry list. -/
theorem toList_balanceAt (right : Bool) (kv : α × β) (child sibling : MapAVL α β) :
    MapAVL.toList (AVLTree.balanceAt right kv child sibling) =
      if right then sibling.toList ++ kv :: child.toList
      else child.toList ++ kv :: sibling.toList := by
  cases right <;> simp [AVLTree.balanceAt, toList_balance]

end Structure

/-! ## 2. Ordering Preservation and Zipper Reconstruction -/

section Ordered

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}
  {OI : OpsInterp S O} {eqE ltE : Expr O [k, k] .bool}

private theorem ordered_balance (hord : LawfulMapOrd OI eqE ltE)
    (k₀ : k.denote S) (v₀ : v.denote S) {l r : MapAVL (k.denote S) (v.denote S)}
    (hl : Ordered OI ltE l) (hr : Ordered OI ltE r)
    (hl_k : ∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true)
    (hk_r : ∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true) :
    Ordered OI ltE (AVLTree.balance (k₀, v₀) l r) := by
  have hp := Ordered.pairwise_lt hord (t := .node (k₀, v₀) 0 l r) ⟨hl, hr, hl_k, hk_r⟩
  rw [toList_node, ← toList_balance (k₀, v₀) l r] at hp
  exact Ordered.of_pairwise_lt hp

private theorem valid_and_height_balance (hord : LawfulMapOrd OI eqE ltE)
    (k₀ : k.denote S) (v₀ : v.denote S) {l r : MapAVL (k.denote S) (v.denote S)}
    (hl : Valid OI ltE l) (hr : Valid OI ltE r)
    (hl_k : ∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true)
    (hk_r : ∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true)
    (hlr : l.cachedHeight ≤ r.cachedHeight + 2)
    (hrl : r.cachedHeight ≤ l.cachedHeight + 2) :
    Valid OI ltE (AVLTree.balance (k₀, v₀) l r) ∧
      max l.cachedHeight r.cachedHeight ≤ (AVLTree.balance (k₀, v₀) l r).cachedHeight ∧
      (AVLTree.balance (k₀, v₀) l r).cachedHeight ≤ 1 + max l.cachedHeight r.cachedHeight ∧
      (l.cachedHeight ≤ r.cachedHeight + 1 → r.cachedHeight ≤ l.cachedHeight + 1 →
        (AVLTree.balance (k₀, v₀) l r).cachedHeight = 1 + max l.cachedHeight r.cachedHeight) := by
  have hb := AVLTree.balanced_and_height_balance (k₀, v₀) hl.2.1 hr.2.1 hl.2.2 hr.2.2 hlr hrl
  exact ⟨⟨ordered_balance hord k₀ v₀ hl.1 hr.1 hl_k hk_r,
    AVLTree.heightConsistent_balance hl.2.1 hr.2.1, hb.1⟩, hb.2⟩

/-- A single parent-context frame along a search-path zipper down a `MapAVL`. -/
structure ZipperFrame (α β : Type) where
  /-- Key stored at the parent node. -/
  key : α
  /-- Value stored at the parent node. -/
  val : β
  /-- Descent side from the parent to the focused subtree (`false` = left, `true` = right). -/
  right : Bool
  /-- Sibling subtree on the opposite side of the focused subtree. -/
  sibling : MapAVL α β

/-- Rebalance upwards along a zipper stack of `ZipperFrame` steps. -/
@[expose] def rebuildBalance {α β : Type} : List (ZipperFrame α β) → MapAVL α β → MapAVL α β
  | [], t => t
  | f :: rest, t => rebuildBalance rest (AVLTree.balanceAt f.right (f.key, f.val) t f.sibling)

/-- Validity of a search-path zipper from `origRoot` down to `hole` for key `key`. -/
@[expose] def ZipperValid (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool)
    (key : k.denote S) :
    List (ZipperFrame (k.denote S) (v.denote S)) →
    MapAVL (k.denote S) (v.denote S) → MapAVL (k.denote S) (v.denote S) → Prop
  | [], hole, origRoot => hole = origRoot
  | f :: rest, hole, origRoot =>
    let p := AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling
    Valid OI ltE p ∧
    (if f.right then ltE.eval OI (.cons f.key (.cons key .nil)) = true
     else ltE.eval OI (.cons key (.cons f.key .nil)) = true) ∧
    ZipperValid OI ltE key rest p origRoot

private theorem get_eq_some_mem (OI : OpsInterp S O) (eqE ltE : Expr O [k, k] .bool)
    (x : k.denote S) {w₀ : v.denote S} :
    ∀ {t : MapAVL (k.denote S) (v.denote S)},
      t.get OI eqE ltE x = some w₀ →
      ∃ q ∈ t.toList, eqE.eval OI (.cons q.1 (.cons x .nil)) = true
  | .nil, hg => by cases hg
  | .node (k₀, v₀) _ l r, hg => by
    rw [get] at hg
    split at hg <;> rename_i heq
    · exact ⟨(k₀, v₀), by simp [toList_node], heq⟩
    · split at hg
      · obtain ⟨q, hq, he⟩ := get_eq_some_mem OI eqE ltE x hg
        exact ⟨q, by simp [toList_node, hq], he⟩
      · obtain ⟨q, hq, he⟩ := get_eq_some_mem OI eqE ltE x hg
        exact ⟨q, by simp [toList_node, hq], he⟩

private theorem keys_of_get_update (hord : LawfulMapOrd OI eqE ltE)
    {key : k.denote S} {val : v.denote S} {hole newHole : MapAVL (k.denote S) (v.denote S)}
    (hnewOrd : Ordered OI ltE newHole)
    (hget : ∀ x, newHole.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x) :
    ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true := by
  intro p hp
  have his : (newHole.get OI eqE ltE p.1).isSome := by
    rw [Ordered.get_eq_mapLookup hord p.1 hnewOrd, isSome_mapLookup]
    exact ⟨p, hp, hord.eq_refl p.1⟩
  rw [hget p.1] at his
  by_cases hpk : eqE.eval OI (.cons p.1 (.cons key .nil)) = true
  · exact Or.inl hpk
  · simp only [Bool.eq_false_iff.2 hpk, Bool.false_eq_true, ↓reduceIte] at his
    cases hg : hole.get OI eqE ltE p.1 with
    | none => simp [hg] at his
    | some w₀ =>
      obtain ⟨q, hq, heq⟩ := get_eq_some_mem OI eqE ltE p.1 hg
      exact Or.inr ⟨q, hq, (hord.eq_symm _ _).trans heq⟩

private theorem parent_height_bounds {α β : Type} (f : ZipperFrame α β)
    {hole newHole p' : MapAVL α β}
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hhs : hole.cachedHeight ≤ f.sibling.cachedHeight + 1 ∧
      f.sibling.cachedHeight ≤ hole.cachedHeight + 1)
    (hlo : max newHole.cachedHeight f.sibling.cachedHeight ≤ p'.cachedHeight)
    (hhi : p'.cachedHeight ≤ 1 + max newHole.cachedHeight f.sibling.cachedHeight)
    (heqH : newHole.cachedHeight ≤ f.sibling.cachedHeight + 1 →
      f.sibling.cachedHeight ≤ newHole.cachedHeight + 1 →
      p'.cachedHeight = 1 + max newHole.cachedHeight f.sibling.cachedHeight) :
    (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling).cachedHeight ≤ p'.cachedHeight ∧
      p'.cachedHeight ≤
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling).cachedHeight + 1 := by
  rw [AVLTree.cachedHeight_mkNodeAt]
  by_cases hbal : newHole.cachedHeight ≤ f.sibling.cachedHeight + 1 ∧
      f.sibling.cachedHeight ≤ newHole.cachedHeight + 1
  · rw [heqH hbal.1 hbal.2]; omega
  · omega

private theorem key_sep_of_equiv (P : k.denote S → Prop)
    (hcongr : ∀ a b, eqE.eval OI (.cons a (.cons b .nil)) = true → P b → P a)
    {key : k.denote S} {hole newHole : MapAVL (k.denote S) (v.denote S)} (hkey : P key)
    (hhole : ∀ q ∈ hole.toList, P q.1)
    (hkeys : ∀ p ∈ newHole.toList, eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    ∀ p ∈ newHole.toList, P p.1 := fun p hp =>
  (hkeys p hp).elim (fun h => hcongr _ _ h hkey) fun ⟨q, hq, h⟩ => hcongr _ _ h (hhole q hq)

private theorem rebuildBalance_step_valid (hord : LawfulMapOrd OI eqE ltE)
    (f : ZipperFrame (k.denote S) (v.denote S)) (key : k.denote S)
    {hole newHole : MapAVL (k.denote S) (v.denote S)}
    (hpValid : Valid OI ltE (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling))
    (hlt : if f.right then ltE.eval OI (.cons f.key (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons f.key .nil)) = true)
    (hnewV : Valid OI ltE newHole)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeys : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    let p : MapAVL (k.denote S) (v.denote S) :=
      AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling
    let p' : MapAVL (k.denote S) (v.denote S) :=
      AVLTree.balanceAt f.right (f.key, f.val) newHole f.sibling
    Valid OI ltE p' ∧ p.cachedHeight ≤ p'.cachedHeight ∧ p'.cachedHeight ≤ p.cachedHeight + 1 := by
  cases hdir : f.right
  · simp only [AVLTree.mkNodeAt, AVLTree.mkNode, hdir, Bool.false_eq_true, ↓reduceIte]
      at hpValid hlt
    obtain ⟨⟨_, hor, hl_pk, hpk_r⟩, ⟨_, _, hcr⟩, ⟨hl1, hl2, _, hbr⟩⟩ := hpValid
    obtain ⟨hv', hlo, hhi, heqH⟩ := valid_and_height_balance hord f.key f.val hnewV ⟨hor, hcr, hbr⟩
      (key_sep_of_equiv (fun a => ltE.eval OI (.cons a (.cons f.key .nil)) = true)
        (fun _ _ h hlt' => hord.lt_congr_left _ _ _ h ▸ hlt') hlt hl_pk hkeys)
      hpk_r (by omega) (by omega)
    have ⟨hpLo', hpHi'⟩ := parent_height_bounds f hhLo hhHi ⟨hl1, hl2⟩ hlo hhi heqH
    simp only [AVLTree.balanceAt, hdir, Bool.false_eq_true, ↓reduceIte] at hpLo' hpHi' ⊢
    exact ⟨hv', hpLo', hpHi'⟩
  · simp only [AVLTree.mkNodeAt, AVLTree.mkNode, hdir, ↓reduceIte] at hpValid hlt
    obtain ⟨⟨hol, _, hl_pk, hpk_r⟩, ⟨_, hcl, _⟩, ⟨hr1, hr2, hbl, _⟩⟩ := hpValid
    obtain ⟨hv', hlo, hhi, heqH⟩ := valid_and_height_balance hord f.key f.val ⟨hol, hcl, hbl⟩ hnewV
      hl_pk (key_sep_of_equiv (fun a => ltE.eval OI (.cons f.key (.cons a .nil)) = true)
        (fun _ _ h hlt' => hord.lt_congr_right _ _ _ h ▸ hlt') hlt hpk_r hkeys)
      (by omega) (by omega)
    have ⟨hpLo', hpHi'⟩ := parent_height_bounds f hhLo hhHi ⟨hr2, hr1⟩
      (p' := AVLTree.balance (f.key, f.val) f.sibling newHole)
      (by omega) (by omega) (fun h1 h2 => by rw [heqH h2 h1]; omega)
    simp only [AVLTree.balanceAt, hdir, ↓reduceIte] at hpLo' hpHi' ⊢
    exact ⟨hv', hpLo', hpHi'⟩

private theorem rebuildBalance_step_get (hord : LawfulMapOrd OI eqE ltE)
    (f : ZipperFrame (k.denote S) (v.denote S)) (key : k.denote S) (val : v.denote S)
    {hole newHole : MapAVL (k.denote S) (v.denote S)}
    (hpOrd : Ordered OI ltE (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling))
    (hlt : if f.right then ltE.eval OI (.cons f.key (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons f.key .nil)) = true)
    (hnewOrd : Ordered OI ltE newHole)
    (hp'Ord : Ordered OI ltE (AVLTree.balanceAt f.right (f.key, f.val) newHole f.sibling))
    (hget : ∀ x, newHole.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x) :
    let p : MapAVL (k.denote S) (v.denote S) :=
      AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling
    let p' : MapAVL (k.denote S) (v.denote S) :=
      AVLTree.balanceAt f.right (f.key, f.val) newHole f.sibling
    ∀ x, MapAVL.get OI eqE ltE x p' =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val
      else MapAVL.get OI eqE ltE x p := by
  intro p p' x
  cases hdir : f.right
  · simp only [AVLTree.mkNodeAt, AVLTree.balanceAt, AVLTree.mkNode, hdir, Bool.false_eq_true,
      ↓reduceIte] at hpOrd hp'Ord hlt
    obtain ⟨hol, hor, hl_pk, hpk_r⟩ := hpOrd
    dsimp only [p', p]
    rw [Ordered.get_eq_mapLookup hord x (by simpa only [AVLTree.balanceAt, hdir,
      Bool.false_eq_true, ↓reduceIte] using hp'Ord), toList_balanceAt]
    simp only [hdir, Bool.false_eq_true, ↓reduceIte, mapLookup_append, mapLookup_cons,
      ← Ordered.get_eq_mapLookup hord x hnewOrd, hget x]
    by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hltX : ltE.eval OI (.cons x (.cons f.key .nil)) = true :=
        hord.lt_congr_left x key f.key hxk ▸ hlt
      have hxpk : eqE.eval OI (.cons f.key (.cons x .nil)) = false :=
        (hord.eq_symm x f.key).symm ▸ hord.lt_not_eq hltX
      have hxr := mapLookup_eq_none_of_gt hord fun q hq => hord.lt_trans _ _ _ hltX (hpk_r q hq)
      simp [hxk, hxpk, hxr]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hpOrdF : Ordered OI ltE (AVLTree.mkNode (f.key, f.val) hole f.sibling) :=
        ⟨hol, hor, hl_pk, hpk_r⟩
      simp only [AVLTree.mkNodeAt, Bool.false_eq_true, ↓reduceIte]
      rw [Ordered.get_eq_mapLookup hord x hpOrdF]
      simp only [hxk', Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode, toList_node,
        mapLookup_append, mapLookup_cons, Ordered.get_eq_mapLookup hord x hol]
  · simp only [AVLTree.mkNodeAt, AVLTree.balanceAt, AVLTree.mkNode, hdir, ↓reduceIte]
      at hpOrd hp'Ord hlt
    obtain ⟨hol, hor, hl_pk, hpk_r⟩ := hpOrd
    dsimp only [p', p]
    rw [Ordered.get_eq_mapLookup hord x (by simpa only [AVLTree.balanceAt, hdir,
      ↓reduceIte] using hp'Ord), toList_balanceAt]
    simp only [hdir, ↓reduceIte, mapLookup_append, mapLookup_cons,
      ← Ordered.get_eq_mapLookup hord x hnewOrd, hget x]
    by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hltX : ltE.eval OI (.cons f.key (.cons x .nil)) = true :=
        hord.lt_congr_right f.key x key hxk ▸ hlt
      have hpkx : eqE.eval OI (.cons f.key (.cons x .nil)) = false := hord.lt_not_eq hltX
      have hxl := mapLookup_eq_none_of_lt hord fun q hq => hord.lt_trans _ _ _ (hl_pk q hq) hltX
      simp [hxk, hpkx, hxl]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hpOrdT : Ordered OI ltE (AVLTree.mkNode (f.key, f.val) f.sibling hole) :=
        ⟨hol, hor, hl_pk, hpk_r⟩
      simp only [AVLTree.mkNodeAt, ↓reduceIte]
      rw [Ordered.get_eq_mapLookup hord x hpOrdT]
      simp only [hxk', Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode, toList_node,
        mapLookup_append, mapLookup_cons, Ordered.get_eq_mapLookup hord x hor]

/-- Full specification of `rebuildBalance` along a valid zipper: preserves `Valid`, updates
`numNodes` by `δ`, and refines `mSetVal` up to `MapEquiv`. -/
theorem rebuildBalance_spec (hord : LawfulMapOrd OI eqE ltE) {cap δ : ℕ}
    (key : k.denote S) (val : v.denote S)
    {stack : List (ZipperFrame (k.denote S) (v.denote S))}
    {hole origRoot newHole : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot)
    (horig : Ordered OI ltE origRoot) (hcap : origRoot.numNodes ≤ cap)
    (hnewV : Valid OI ltE newHole)
    (hsz : newHole.numNodes = hole.numNodes + δ)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hget : ∀ x, newHole.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x)
    (hroom : (mapLookup OI eqE origRoot.toList key).isSome ∨ origRoot.numNodes < cap) :
    let res := rebuildBalance stack newHole
    Valid OI ltE res ∧
      res.numNodes = origRoot.numNodes + δ ∧
      MapEquiv OI eqE res.toList (mSetVal OI cap eqE origRoot.toList key val) := by
  induction stack generalizing hole newHole with
  | nil =>
    obtain rfl : hole = origRoot := hz
    refine ⟨hnewV, by rw [rebuildBalance, hsz], fun x => ?_⟩
    rw [rebuildBalance, ← Ordered.get_eq_mapLookup hord x hnewV.1, hget x,
      Ordered.get_eq_mapLookup hord x horig,
      mapLookup_mSetVal hord.toLawfulMapEq (numNodes_eq_length_toList hole ▸ hcap)]
    simp only [numNodes_eq_length_toList hole] at hroom
    simp [hroom]
  | cons f rest ih =>
    obtain ⟨hpValid, hlt, hz'⟩ := hz
    obtain ⟨hv', hpLo, hpHi⟩ := rebuildBalance_step_valid hord f key hpValid hlt hnewV hhLo hhHi
      (keys_of_get_update hord hnewV.1 hget)
    have hget' := rebuildBalance_step_get hord f key val hpValid.1 hlt hnewV.1 hv'.1 hget
    refine ih hz' hv' ?_ hpLo hpHi hget'
    rw [AVLTree.numNodes_balanceAt, AVLTree.numNodes_mkNodeAt, hsz]
    omega

end Ordered

end MapAVL

/-! ## 3. Private `O(1)` 6-Word Node Allocation (`mkNodeCode`) -/

section Balance

variable {B : Type} {S : SortInterp B} {w : ℕ}

private abbrev balHp : Fin 24 := 0
private abbrev balDst : Fin 24 := 1
private abbrev balZero : Fin 24 := 2
private abbrev balOne : Fin 24 := 3
private abbrev balK : Fin 24 := 4
private abbrev balV : Fin 24 := 5
private abbrev balL : Fin 24 := 6
private abbrev balR : Fin 24 := 7
private abbrev balCur : Fin 24 := 8
private abbrev balHL : Fin 24 := 9
private abbrev balHR : Fin 24 := 10
private abbrev balDiff : Fin 24 := 11
private abbrev balCK : Fin 24 := 12
private abbrev balCV : Fin 24 := 13
private abbrev balCL : Fin 24 := 14
private abbrev balCR : Fin 24 := 15
private abbrev balGK : Fin 24 := 16
private abbrev balGV : Fin 24 := 17
private abbrev balGL : Fin 24 := 18
private abbrev balGR : Fin 24 := 19
private abbrev balTmpL : Fin 24 := 20
private abbrev balTmpR : Fin 24 := 21
private abbrev balS1 : Fin 24 := 22
private abbrev balS2 : Fin 24 := 23

private abbrev MapRepAt (BRep : BaseRepr S w) (k v : Ty B) (hp : ℕ) (mem : ℕ → ℕ)
    (t : MapAVL (k.denote S) (v.denote S)) (ptr : ℕ) : Prop :=
  MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr

private theorem MapRepAt.frame {BRep : BaseRepr S w} {k v : Ty B} {hp hp' : ℕ}
    {mem mem' : ℕ → ℕ} {t : MapAVL (k.denote S) (v.denote S)} {ptr : ℕ}
    (hext : PrefixFrame hp hp hp' mem mem') (ht : MapRepAt BRep k v hp mem t ptr) :
    MapRepAt BRep k v hp' mem' t ptr :=
  MapAVL.Rep.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext) ht

private def mkNodeFieldsBank : Code .standard 12 :=
  let cur : Fin 12 := 2; let zero : Fin 12 := 3; let one : Fin 12 := 4
  let lR : Fin 12 := 7; let rR : Fin 12 := 8; let h1 : Fin 12 := 9
  let s1 : Fin 12 := 10; let s2 : Fin 12 := 11
  ram[ ⟪mapTreeHeight h1 lR cur zero⟫;
       ⟪mapTreeHeight s1 rR cur zero⟫;
       if h1 < s1 then [ h1 ← s1 + one ] else [ h1 ← h1 + one ];
       ⟪mapTreeSize s1 lR cur zero⟫;
       ⟪mapTreeSize s2 rR cur zero⟫;
       s1 ← s1 + one;
       s1 ← s1 + s2 ]

private def mkNodeBank : Code .standard 12 :=
  ram[ ⟪mkNodeFieldsBank⟫;
       ⟪allocWords 0 1 2 4 ![5, 6, 7, 8, 9, 10]⟫ ]

private def mkNodeCode (dst kReg vReg lReg rReg : Fin 24) : Code .standard 24 :=
  mkNodeBank.rename
    ![balHp, dst, balCur, balZero, balOne, kReg, vReg, lReg, rReg, balDiff, balS1, balS2]

private theorem mkNodeCode_preserves (dst kReg vReg lReg rReg : Fin 24)
    {j : Fin 24} (hj0 : j ≠ balHp) (hjd : j ≠ dst) (hj8 : j ≠ balCur)
    (hj11 : j ≠ balDiff) (hj22 : j ≠ balS1) (hj23 : j ≠ balS2) :
    (mkNodeCode dst kReg vReg lReg rReg).Preserves j := by
  have hb : ∀ a : Fin 12,
      !(a == 0 || a == 1 || a == 2 || a == 9 || a == 10 || a == 11) = true →
        mkNodeBank.Preserves a := Code.preserves_of_preservesAllPred (by decide)
  refine Code.preserves_rename_of_forall fun a ha => ?_
  fin_cases a <;> first
    | exact hb _ rfl | exact absurd ha hj0.symm | exact absurd ha hjd.symm
    | exact absurd ha hj8.symm | exact absurd ha hj11.symm
    | exact absurd ha hj22.symm | exact absurd ha hj23.symm

private theorem mkNodeCode_isRandFree (dst kReg vReg lReg rReg : Fin 24) :
    (mkNodeCode dst kReg vReg lReg rReg).IsRandFree :=
  Code.isRandFree_rename _ ⟨⟨readNullableField_isRandFree .., readNullableField_isRandFree ..,
    ⟨trivial, trivial⟩, readNullableField_isRandFree .., readNullableField_isRandFree ..,
    trivial, trivial⟩, allocWords_isRandFree ..⟩

private theorem mkNodeFieldsBank_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 12)
    (hzero : x.regs 3 = 0) (hone : x.regs 4 = 1) (hfit0 : Fits w (x.regs 0))
    (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hl : MapRepAt BRep k v (x.regs 0) x.mem l (x.regs 7))
    (hr : MapRepAt BRep k v (x.regs 0) x.mem rT (x.regs 8)) :
    ∃ y, ExecWithin w mkNodeFieldsBank x y 25 ∧ y.mem = x.mem ∧
      y.regs 9 = 1 + max l.cachedHeight rT.cachedHeight ∧
      y.regs 10 = l.numNodes + 1 + rT.numNodes ∧
      ∀ j : Fin 12, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → y.regs j = x.regs j := by
  have hlN := AVLTree.height_le_numNodes hl.heightConsistent
  have hrN := AVLTree.height_le_numNodes hr.heightConsistent
  have hfitH : Fits w (1 + max l.cachedHeight rT.cachedHeight) := hfitSz.of_le (by omega)
  have hfitL1 : Fits w (l.numNodes + 1) := hfitSz.of_le (by omega)
  apply WP.exists_execWithin; dsimp only [mkNodeFieldsBank]
  apply WP.seq; wram_call (MapTreeRep.height_execWithin
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    9 7 2 3 x (by decide) hzero hfit0 ⟨l, hl, rfl, rfl⟩) framed with v₁ m₁ ⟨hh₁, rfl, hfr₁⟩
  apply WP.seq; wram_call (MapTreeRep.height_execWithin
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    10 8 2 3 _ (by decide) ?_ hfit0 ⟨rT, ?_, rfl, rfl⟩)
    framed [hzero, hr, hfr₁] with v₂ m₂ ⟨hh₂, rfl, hfr₂⟩
  · have hif : WP w (Code.branch (.lt 9 10) (.op (.bin .add 9 10 4)) (.op (.bin .add 9 9 4)))
        (x.havoc (mapTreeHeight 9 7 2 3) v₁ x.mem |>.havoc (mapTreeHeight 10 8 2 3) v₂ x.mem)
        (fun x₃ t₃ => t₃ ≤ 3 ∧ x₃.mem = x.mem ∧ x₃.regs 0 = x.regs 0 ∧
          x₃.regs 3 = 0 ∧ x₃.regs 4 = 1 ∧ x₃.regs 9 = 1 + max l.cachedHeight rT.cachedHeight ∧
          ∀ j : Fin 12, j ≠ 2 → j ≠ 9 → j ≠ 10 → x₃.regs j = x.regs j) := by
      wram_exec * [hh₁, hh₂, hone, hfr₁, hfr₂] <;>
        { wram_simp * [hh₁, hh₂, hone, hfr₁, hfr₂]
          exact ⟨by omega, fun j j2 j9 j10 => by
            simpa [Data.set_regs, j9] using (hfr₂ j j10 j2).trans (hfr₁ j j9 j2)⟩ }
    refine WP.seq (WP.mono' hif fun x₃ t₃ _ ⟨ht₃, hx₃m, hx₃0, hx₃3, hx₃4, hx₃9, hx₃r⟩ => ?_)
    apply WP.seq; wram_call (MapTreeRep.size_execWithin
      (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
      10 7 2 3 x₃ (by decide) hx₃3 (hx₃0 ▸ hfit0)
      ⟨l, by simpa only [hx₃0, hx₃m, hx₃r 7 (by decide) (by decide) (by decide)] using hl, rfl,
        rfl⟩)
      framed with v₃ m₃ ⟨hs₁, rfl, hfr₃⟩
    apply WP.seq; wram_call (MapTreeRep.size_execWithin (hp := x.regs 0)
      (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
      11 8 2 3 _ (by decide) ?_ ?_ ⟨rT, ?_, rfl, rfl⟩)
      framed [hx₃3, hx₃0, hx₃m, hx₃r 8 (by decide) (by decide) (by decide), hfit0, hfr₃, hr]
      with v₄ m₄ ⟨hs₂, rfl, hfr₄⟩
    simp only [← MapAVL.numNodes_eq_length_toList] at hs₁ hs₂
    simp only [hx₃m] at hfr₃
    wram_exec * [hx₃0, hx₃m, hx₃4, hs₁, hs₂, hfr₃, hfr₄]
    wram_simp * [hx₃m, hx₃9, hs₁, hs₂, hfr₃, hfr₄]
    intro j j2 j9 j10 j11
    simpa [Data.set_regs, j10] using
      (hfr₄ j j11 j2).trans ((hfr₃ j j10 j2).trans (hx₃r j j2 j9 j10))

private theorem mkNodeBank_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 12)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 3 = 0) (hone : x.regs 4 = 1)
    (hfitHp : Fits w (x.regs 0 + 6)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 5))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 6))
    (hl : MapRepAt BRep k v (x.regs 0) x.mem l (x.regs 7))
    (hr : MapRepAt BRep k v (x.regs 0) x.mem rT (x.regs 8)) :
    ∃ y, ExecWithin w mkNodeBank x y 40 ∧ y.regs 0 = x.regs 0 + 6 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem y.mem ∧
      MapRepAt BRep k v (x.regs 0 + 6) y.mem (AVLTree.mkNode (k₀, v₀) l rT) (y.regs 1) := by
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  apply WP.exists_execWithin; dsimp only [mkNodeBank]
  apply WP.seq; wram_call (mkNodeFieldsBank_execWithin x hzero hone hfit0 hfitSz hl hr)
    with x₄ ⟨hx₄m, hx₄9, hx₄10, hx₄r⟩
  have hx₄0 : x₄.regs 0 = x.regs 0 := hx₄r 0 (by decide) (by decide) (by decide) (by decide)
  have hx₄4 : x₄.regs 4 = 1 := (hx₄r 4 (by decide) (by decide) (by decide) (by decide)).trans hone
  have hx₄5 := hx₄r 5 (by decide) (by decide) (by decide) (by decide)
  have hx₄6 := hx₄r 6 (by decide) (by decide) (by decide) (by decide)
  have hx₄7 := hx₄r 7 (by decide) (by decide) (by decide) (by decide)
  have hx₄8 := hx₄r 8 (by decide) (by decide) (by decide) (by decide)
  have halloc : ∃ y, ExecWithin w (allocWords 0 1 2 4 ![5, 6, 7, 8, 9, 10]) x₄ y 15 ∧
      y.regs 0 = x₄.regs 0 + 6 ∧
      PrefixFrame (x₄.regs 0) (x₄.regs 0) (y.regs 0) x₄.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v)
        (.node (k₀, v₀) (max l.cachedHeight rT.cachedHeight + 1) l rT) (y.regs 1) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → y.regs j = x₄.regs j := by
    obtain ⟨y, hy, r⟩ := MapAVL.Rep.allocWords_node (BRep := BRep) (l := l) (rT := rT)
      0 1 2 4 5 6 7 8 9 10 x₄ (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx₄4 (hx₄0 ▸ hfitHp) hfitSz (by rw [hx₄9, Nat.add_comm]) hx₄10
      (by simpa only [hx₄0, hx₄m, hx₄5] using hk)
      (by simpa only [hx₄0, hx₄m, hx₄6] using hv)
      (by simpa only [hx₄0, hx₄m, hx₄7] using hl)
      (by simpa only [hx₄0, hx₄m, hx₄8] using hr)
    exact ⟨y, hy.within, r⟩
  wram_call halloc with v₅ ⟨hyhp, hext, hrep, -⟩
  exact ⟨by omega, hx₄0 ▸ hyhp, hx₄0 ▸ hx₄m ▸ hyhp ▸ hext,
    by simpa only [AVLTree.mkNode, hyhp, hx₄0, Nat.add_comm 1] using hrep⟩

private theorem mkNodeCode_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {l rT : MapAVL (k.denote S) (v.denote S)}
    (dst kReg vReg lReg rReg : Fin 24) (x : Data 24)
    (hnd : (List.ofFn ![balHp, dst, balCur, balZero, balOne,
      kReg, vReg, lReg, rReg, balDiff, balS1, balS2]).Nodup)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 6)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs kReg))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs vReg))
    (hl : MapRepAt BRep k v (x.regs 0) x.mem l (x.regs lReg))
    (hr : MapRepAt BRep k v (x.regs 0) x.mem rT (x.regs rReg)) :
    ∃ y, ExecWithin w (mkNodeCode dst kReg vReg lReg rReg) x y 40 ∧
      y.regs 0 = x.regs 0 + 6 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem y.mem ∧
      MapRepAt BRep k v (x.regs 0 + 6) y.mem (AVLTree.mkNode (k₀, v₀) l rT) (y.regs dst) ∧
      ∀ j, j ≠ 0 → j ≠ dst → j ≠ balCur → j ≠ balDiff → j ≠ balS1 → j ≠ balS2 →
        y.regs j = x.regs j := by
  let f : Fin 12 → Fin 24 :=
    ![balHp, dst, balCur, balZero, balOne, kReg, vReg, lReg, rReg, balDiff, balS1, balS2]
  have hinj : Function.Injective f := List.nodup_ofFn.1 hnd
  obtain ⟨y, hy, hyhp, hext, hrep⟩ := mkNodeBank_execWithin (x.comap f) hpos hzero hone hfitHp
    hfitSz hk hv hl hr
  change y.regs 0 = x.regs 0 + 6 at hyhp
  change PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem y.mem at hext
  change MapRepAt BRep k v (x.regs 0 + 6) y.mem (AVLTree.mkNode (k₀, v₀) l rT) (y.regs 1) at hrep
  refine ⟨y.extend f x, hy.rename hinj,
    by simpa only [Data.extend_regs_of_eq hinj y x 0 balHp rfl] using hyhp,
    by simpa only [Data.extend_mem] using hext,
    by simpa only [Data.extend_regs_of_eq hinj y x 1 dst rfl, Data.extend_mem] using hrep,
    fun j jhp jdst jcur jh1 js1 js2 => (hy.rename hinj).regs_eq
      (mkNodeCode_preserves dst kReg vReg lReg rReg jhp jdst jcur jh1 js1 js2)⟩

/-! ## 4. `O(1)` AVL Single/Double Rebalancing (`balanceCode`) -/

private def balanceDoubleChildrenCode (right : Bool) : Code .standard 24 :=
  let gPtr := if right then balCL else balCR
  let k1 := if right then balK else balCK; let v1 := if right then balV else balCV
  let l1 := if right then balL else balCL; let k2 := if right then balCK else balK
  let v2 := if right then balCV else balV; let r2 := if right then balCR else balR
  ram[ ⟪loadRecord gPtr balCur balOne ![balGK, balGV, balGL, balGR]⟫;
       ⟪mkNodeCode balTmpL k1 v1 l1 balGL⟫;
       ⟪mkNodeCode balTmpR k2 v2 balGR r2⟫ ]

private def balanceDoubleCode (right : Bool) : Code .standard 24 :=
  ram[ ⟪balanceDoubleChildrenCode right⟫;
       ⟪mkNodeCode balDst balGK balGV balTmpL balTmpR⟫ ]

private def balanceSingleCode (right : Bool) : Code .standard 24 :=
  let tmp := if right then balTmpL else balTmpR
  let aL := if right then balL else balCR; let aR := if right then balCL else balR
  let rL := if right then balTmpL else balCL; let rR := if right then balCR else balTmpR
  ram[ ⟪mkNodeCode tmp balK balV aL aR⟫;
       ⟪mkNodeCode balDst balCK balCV rL rR⟫ ]

private def balanceHeavyCode (right : Bool) : Code .standard 24 :=
  let ptr := if right then balR else balL
  let cOuter := if right then balHR else balHL; let cInner := if right then balHL else balHR
  ram[ ⟪loadRecord ptr balCur balOne ![balCK, balCV, balCL, balCR]⟫;
       ⟪mapTreeHeight balHL balCL balCur balZero⟫;
       ⟪mapTreeHeight balHR balCR balCur balZero⟫;
       if cOuter < cInner then [ ⟪balanceDoubleCode right⟫ ]
       else [ ⟪balanceSingleCode right⟫ ] ]

/-- `O(1)` AVL rebalancing routine on `Fin 24` (`≤ 168` instructions, `≤ 18` arena words).
Inputs `(k, v, l, r)` in registers `4..7`, `hp` in `0`, `zero = 0` in `2`, `one = 1` in `3`;
writes the rebalanced root into `1`. -/
def balanceCode : Code .standard 24 :=
  ram[ ⟪mapTreeHeight balHL balL balCur balZero⟫;
       ⟪mapTreeHeight balHR balR balCur balZero⟫;
       balDiff ← balHR + balOne;
       if balDiff < balHL then [
         ⟪balanceHeavyCode false⟫
       ] else [
         balDiff ← balHL + balOne;
         if balDiff < balHR then [ ⟪balanceHeavyCode true⟫ ]
         else [ ⟪mkNodeCode balDst balK balV balL balR⟫ ]
       ] ]

/-- `balanceCode` preserves its zero, one, and input registers `2..7`. -/
theorem balanceCode_preserves {j : Fin 24} (hj : 2 ≤ j.val ∧ j.val ≤ 7) :
    balanceCode.Preserves j :=
  Code.preserves_of_preservesAllPred (P := fun a : Fin 24 => 2 ≤ a.val ∧ a.val ≤ 7)
    (by decide) j hj

/-- `balanceCode` never reads the physical word width `w`. -/
theorem balanceCode_not_readsWidth : ¬balanceCode.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool (by decide)

/-- `balanceCode` is deterministic (`rand`-free). -/
theorem balanceCode_isRandFree : balanceCode.IsRandFree := by
  have hHeavy (right : Bool) : (balanceHeavyCode right).IsRandFree :=
    ⟨loadRecord_isRandFree .., readNullableField_isRandFree .., readNullableField_isRandFree ..,
     ⟨⟨⟨loadRecord_isRandFree .., mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..⟩,
        mkNodeCode_isRandFree ..⟩,
      ⟨mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..⟩⟩⟩
  exact ⟨readNullableField_isRandFree .., readNullableField_isRandFree .., trivial,
    ⟨hHeavy false, trivial, ⟨hHeavy true, mkNodeCode_isRandFree ..⟩⟩⟩

private structure BalanceRootCtx (BRep : BaseRepr S w) (k v : Ty B) (x : Data 24)
    (k₀ : k.denote S) (v₀ : v.denote S) (l rT : MapAVL (k.denote S) (v.denote S)) : Prop where
  pos : 1 ≤ x.regs 0
  zero : x.regs 2 = 0
  one : x.regs 3 = 1
  fitHp : Fits w (x.regs 0 + 18)
  fitSz : Fits w (l.numNodes + 1 + rT.numNodes)
  hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4)
  hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5)
  hl : MapRepAt BRep k v (x.regs 0) x.mem l (x.regs 6)
  hr : MapRepAt BRep k v (x.regs 0) x.mem rT (x.regs 7)

private structure HeavyChildCtx (BRep : BaseRepr S w) {k v : Ty B} (right : Bool)
    (x : Data 24) (k₀ ck : k.denote S) (v₀ cv : v.denote S) (chh : ℕ)
    (l rT cl cr : MapAVL (k.denote S) (v.denote S)) : Prop where
  root : BalanceRootCtx BRep k v x k₀ v₀ l rT
  hch : (if right then rT else l) =
    AVLTree.nodeSide right (ck, cv) chh (if right then cr else cl) (if right then cl else cr)
  heavy : (if right then l else rT).cachedHeight + 1 < chh
  hck : ValRep BRep (x.regs 0) x.mem k ck (x.regs balCK)
  hcv : ValRep BRep (x.regs 0) x.mem v cv (x.regs balCV)
  hcl : MapRepAt BRep k v (x.regs 0) x.mem cl (x.regs balCL)
  hcr : MapRepAt BRep k v (x.regs 0) x.mem cr (x.regs balCR)

private theorem loadMapNode_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {nk : k.denote S} {nv : v.denote S} {nh : ℕ} {nl nr : MapAVL (k.denote S) (v.denote S)}
    (hpVal : ℕ) (addr kD vD lD rD : Fin 24) (x : Data 24)
    (hfields_cur : ∀ i, ![kD, vD, lD, rD] i ≠ balCur)
    (hfields_one : ∀ i, ![kD, vD, lD, rD] i ≠ balOne)
    (hinj : Function.Injective ![kD, vD, lD, rD]) (hone : x.regs balOne = 1)
    (hfit : Fits w (x.regs addr + 3))
    (hrep : MapRepAt BRep k v hpVal x.mem (.node (nk, nv) nh nl nr) (x.regs addr)) :
    ∃ y, ExecWithin w (loadRecord addr balCur balOne ![kD, vD, lD, rD]) x y 8 ∧
      y.mem = x.mem ∧ ValRep BRep hpVal x.mem k nk (y.regs kD) ∧
      ValRep BRep hpVal x.mem v nv (y.regs vD) ∧
      MapRepAt BRep k v hpVal x.mem nl (y.regs lD) ∧
      MapRepAt BRep k v hpVal x.mem nr (y.regs rD) ∧
      ∀ j, j ≠ balCur → j ≠ kD → j ≠ vD → j ≠ lD → j ≠ rD → y.regs j = x.regs j := by
  cases hrep with
  | node _ _ _ _ _ _ hcell hk hv hl hr =>
    obtain ⟨y, hy, hm, hf, _, hfr⟩ := loadRecord_exec addr balCur balOne ![kD, vD, lD, rD] x
      (by decide) hfields_cur hfields_one hinj hone hfit
    have h0 := hcell 0; have h1 := hcell 1; have h2 := hcell 2; have h3 := hcell 3
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero] at h0 h1 h2 h3
    refine ⟨y, hy.within, hm, hf 0 ▸ h0 ▸ hk, hf 1 ▸ h1 ▸ hv, hf 2 ▸ h2 ▸ hl, hf 3 ▸ h3 ▸ hr,
      fun j jc jk jv jl jr => hfr j ?_⟩
    rintro (rfl | ⟨i, rfl⟩)
    · exact jc rfl
    · fin_cases i <;> tauto

private theorem rep_nodeSide_of_height_pos {BRep : BaseRepr S w} {k v : Ty B}
    {hpVal ptr : ℕ} {mem : ℕ → ℕ} {t : MapAVL (k.denote S) (v.denote S)}
    (side : Bool) (htPos : 0 < t.cachedHeight)
    (hrep : MapRepAt BRep k v hpVal mem t ptr) :
    ∃ a b h outer inner, t = AVLTree.nodeSide side (a, b) h outer inner ∧
      MapRepAt BRep k v hpVal mem
        (.node (a, b) h (if side then inner else outer) (if side then outer else inner))
        ptr := by
  cases t with
  | nil => cases htPos
  | node ab h l r =>
    rcases ab with ⟨a, b⟩
    cases side
    · exact ⟨a, b, h, l, r, rfl, hrep⟩
    · exact ⟨a, b, h, r, l, rfl, hrep⟩

private theorem doubleChildren_bounds {BRep : BaseRepr S w} {k v : Ty B} {right : Bool}
    {x : Data 24} {k₀ ck gk : k.denote S} {v₀ cv gv : v.denote S} {chh gh : ℕ}
    {l rT cl cr outerG innerG : MapAVL (k.denote S) (v.denote S)}
    (hctx : HeavyChildCtx BRep right x k₀ ck v₀ cv chh l rT cl cr)
    (hgc : (if right then cl else cr) = AVLTree.nodeSide (!right) (gk, gv) gh outerG innerG) :
    let gl := if right then outerG else innerG
    let gr := if right then innerG else outerG
    let lNew := AVLTree.mkNode (if right then k₀ else ck, if right then v₀ else cv)
      (if right then l else cl) gl
    let rNew := AVLTree.mkNode (if right then ck else k₀, if right then cv else v₀)
      gr (if right then cr else rT)
    Fits w (lNew.numNodes + 1 + rNew.numNodes) ∧
      Fits w ((if right then l else cl).numNodes + 1 + gl.numNodes) ∧
      Fits w (gr.numNodes + 1 + (if right then cr else rT).numNodes) := by
  have hszEq : (AVLTree.mkNode (if right then k₀ else ck, if right then v₀ else cv)
        (if right then l else cl) (if right then outerG else innerG)).numNodes + 1 +
      (AVLTree.mkNode (if right then ck else k₀, if right then cv else v₀)
        (if right then innerG else outerG) (if right then cr else rT)).numNodes =
      l.numNodes + 1 + rT.numNodes := by
    have hch' := hctx.hch; have hgc' := hgc
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hch' hgc' ⊢ <;>
      rw [hch', hgc'] <;> simp only [AVLTree.numNodes_mkNode, AVLTree.numNodes_nodeSide] <;> omega
  have hfitNew : Fits w _ := hszEq ▸ hctx.root.fitSz
  exact ⟨hfitNew,
    hfitNew.of_le (by simp only [AVLTree.numNodes_mkNode]; omega),
    hfitNew.of_le (by simp only [AVLTree.numNodes_mkNode]; omega)⟩

private theorem doubleChildrenCore {BRep : BaseRepr S w} {k v : Ty B}
    {k₁ k₂ gk : k.denote S} {v₁ v₂ gv : v.denote S} {gh : ℕ}
    {l₁ r₂ gL gR : MapAVL (k.denote S) (v.denote S)}
    (gPtr k₁Reg v₁Reg l₁Reg k₂Reg v₂Reg r₂Reg : Fin 24) (x : Data 24)
    (hnd₁ : (List.ofFn ![balHp, balTmpL, balCur, balZero, balOne,
      k₁Reg, v₁Reg, l₁Reg, balGL, balDiff, balS1, balS2]).Nodup)
    (hnd₂ : (List.ofFn ![balHp, balTmpR, balCur, balZero, balOne,
      k₂Reg, v₂Reg, balGR, r₂Reg, balDiff, balS1, balS2]).Nodup)
    (hkeep₁ : ∀ r ∈ ([k₁Reg, v₁Reg, l₁Reg] : List (Fin 24)),
      r ≠ balCur ∧ r ≠ balGK ∧ r ≠ balGV ∧ r ≠ balGL ∧ r ≠ balGR)
    (hkeep₂ : ∀ r ∈ ([k₂Reg, v₂Reg, r₂Reg] : List (Fin 24)),
      r ≠ balHp ∧ r ≠ balTmpL ∧ r ≠ balCur ∧ r ≠ balDiff ∧ r ≠ balS1 ∧ r ≠ balS2 ∧
      r ≠ balGK ∧ r ≠ balGV ∧ r ≠ balGL ∧ r ≠ balGR)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs balZero = 0) (hone : x.regs balOne = 1)
    (hfitHp : Fits w (x.regs 0 + 18))
    (hfitL : Fits w (l₁.numNodes + 1 + gL.numNodes))
    (hfitR : Fits w (gR.numNodes + 1 + r₂.numNodes))
    (hk₁ : ValRep BRep (x.regs 0) x.mem k k₁ (x.regs k₁Reg))
    (hv₁ : ValRep BRep (x.regs 0) x.mem v v₁ (x.regs v₁Reg))
    (hl₁ : MapRepAt BRep k v (x.regs 0) x.mem l₁ (x.regs l₁Reg))
    (hk₂ : ValRep BRep (x.regs 0) x.mem k k₂ (x.regs k₂Reg))
    (hv₂ : ValRep BRep (x.regs 0) x.mem v v₂ (x.regs v₂Reg))
    (hr₂ : MapRepAt BRep k v (x.regs 0) x.mem r₂ (x.regs r₂Reg))
    (hgcRep : MapRepAt BRep k v (x.regs 0) x.mem (.node (gk, gv) gh gL gR) (x.regs gPtr)) :
    ∃ y, ExecWithin w (ram[
        ⟪loadRecord gPtr balCur balOne ![balGK, balGV, balGL, balGR]⟫;
        ⟪mkNodeCode balTmpL k₁Reg v₁Reg l₁Reg balGL⟫;
        ⟪mkNodeCode balTmpR k₂Reg v₂Reg balGR r₂Reg⟫ ]) x y 88 ∧
      y.regs 0 = x.regs 0 + 12 ∧ PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 12) x.mem y.mem ∧
      ValRep BRep (x.regs 0 + 12) y.mem k gk (y.regs balGK) ∧
      ValRep BRep (x.regs 0 + 12) y.mem v gv (y.regs balGV) ∧
      MapRepAt BRep k v (x.regs 0 + 12) y.mem (AVLTree.mkNode (k₁, v₁) l₁ gL) (y.regs balTmpL) ∧
      MapRepAt BRep k v (x.regs 0 + 12) y.mem (AVLTree.mkNode (k₂, v₂) gR r₂) (y.regs balTmpR) ∧
      y.regs balZero = 0 ∧ y.regs balOne = 1 := by
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  have hgcBound : Fits w (x.regs gPtr + 3) := match hgcRep with | .node .. => hfit0.of_le (by omega)
  apply WP.exists_execWithin
  apply WP.seq
  wram_call (loadMapNode_execWithin (BRep := BRep) (nk := gk) (nv := gv) (nh := gh)
    (nl := gL) (nr := gR) (x.regs 0) gPtr balGK balGV balGL balGR x
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide)
    hone hgcBound hgcRep) with y₁ ⟨hm₁, hgk, hgv, hgl, hgr, hfr₁⟩
  have hy₁0 : y₁.regs 0 = x.regs 0 :=
    hfr₁ 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz₁ : y₁.regs balZero = 0 :=
    (hfr₁ 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
  have ho₁ : y₁.regs balOne = 1 :=
    (hfr₁ 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
  have hk₁' := hkeep₁ k₁Reg (by simp) |> fun ⟨a, b, c, d, e⟩ =>
    hy₁0 ▸ hm₁ ▸ hfr₁ k₁Reg a b c d e ▸ hk₁
  have hv₁' := hkeep₁ v₁Reg (by simp) |> fun ⟨a, b, c, d, e⟩ =>
    hy₁0 ▸ hm₁ ▸ hfr₁ v₁Reg a b c d e ▸ hv₁
  have hl₁' := hkeep₁ l₁Reg (by simp) |> fun ⟨a, b, c, d, e⟩ =>
    hy₁0 ▸ hm₁ ▸ hfr₁ l₁Reg a b c d e ▸ hl₁
  apply WP.seq
  wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := k₁) (v₀ := v₁) (l := l₁) (rT := gL)
    balTmpL k₁Reg v₁Reg l₁Reg balGL y₁ hnd₁ (by omega) hz₁ ho₁
    (hy₁0 ▸ hfitHp.of_le (by omega)) hfitL hk₁' hv₁' hl₁' (hy₁0 ▸ hm₁ ▸ hgl))
    with y₂ ⟨hy₂, hext₂, hrep₂, hfr₂⟩
  have hy₂0 : y₂.regs 0 = x.regs 0 + 6 := by omega
  have hz₂ : y₂.regs balZero = 0 :=
    (hfr₂ 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz₁
  have ho₂ : y₂.regs balOne = 1 :=
    (hfr₂ 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ho₁
  have hext₁₂ : PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem y₂.mem :=
    hy₁0 ▸ hm₁ ▸ hy₂ ▸ hext₂
  have hk₂' := hkeep₂ k₂Reg (by simp) |> fun ⟨a, b, c, d, e, f, g, h, i, j⟩ =>
    hy₂0 ▸ (hfr₂ k₂Reg a b c d e f).trans (hfr₁ k₂Reg c g h i j) ▸ ValRep.frame hext₁₂ hk₂
  have hv₂' := hkeep₂ v₂Reg (by simp) |> fun ⟨a, b, c, d, e, f, g, h, i, j⟩ =>
    hy₂0 ▸ (hfr₂ v₂Reg a b c d e f).trans (hfr₁ v₂Reg c g h i j) ▸ ValRep.frame hext₁₂ hv₂
  have hr₂' := hkeep₂ r₂Reg (by simp) |> fun ⟨a, b, c, d, e, f, g, h, i, j⟩ =>
    hy₂0 ▸ (hfr₂ r₂Reg a b c d e f).trans (hfr₁ r₂Reg c g h i j) ▸ hr₂.frame hext₁₂
  have hpos₂ : 1 ≤ y₂.regs 0 := by omega
  have hfit₂ : Fits w (y₂.regs 0 + 6) :=
    hy₂0.symm ▸ (hfitHp.of_le (by omega) : Fits w (x.regs 0 + 6 + 6))
  have hgr₂ : MapRepAt BRep k v (y₂.regs 0) y₂.mem gR (y₂.regs balGR) := by
    wram_simp [hy₂, hfr₂]
    exact hgr.frame (hy₁0 ▸ hext₁₂)
  wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := k₂) (v₀ := v₂) (l := gR) (rT := r₂)
    balTmpR k₂Reg v₂Reg balGR r₂Reg y₂ hnd₂ hpos₂ hz₂ ho₂ hfit₂ hfitR
    hk₂' hv₂' hgr₂ hr₂') with y₃ ⟨hy₃, hext₃, hrep₃, hfr₃⟩
  have h12 : ∀ n, n + 6 + 6 = n + 12 := fun n => by omega
  have hext₁₃ : PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 12) x.mem y₃.mem :=
    hext₁₂.trans_frontier (by simpa only [hy₂0, h12] using hext₃)
  exact ⟨by omega, by omega, hext₁₃,
    by wram_simp [hfr₁, hfr₂, hfr₃]; exact ValRep.frame hext₁₃ hgk,
    by wram_simp [hfr₁, hfr₂, hfr₃]; exact ValRep.frame hext₁₃ hgv,
    by wram_simp [hfr₃]; exact (hy₁0 ▸ hrep₂).frame (by simpa only [hy₂0, h12] using hext₃),
    h12 (x.regs 0) ▸ hy₂0 ▸ hrep₃, by wram_simp [hz₂, hfr₃], by wram_simp [ho₂, hfr₃]⟩

private theorem balanceDoubleChildren_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ ck gk : k.denote S} {v₀ cv gv : v.denote S} {chh gh : ℕ}
    {l rT cl cr outerG innerG : MapAVL (k.denote S) (v.denote S)} {right : Bool}
    {x : Data 24} (hctx : HeavyChildCtx BRep right x k₀ ck v₀ cv chh l rT cl cr)
    (hgc : (if right then cl else cr) = AVLTree.nodeSide (!right) (gk, gv) gh outerG innerG)
    (hgcRep : MapRepAt BRep k v (x.regs 0) x.mem
      (.node (gk, gv) gh (if right then outerG else innerG) (if right then innerG else outerG))
      (x.regs (if right then balCL else balCR))) :
    let gl := if right then outerG else innerG
    let gr := if right then innerG else outerG
    let lNew := AVLTree.mkNode (if right then k₀ else ck, if right then v₀ else cv)
      (if right then l else cl) gl
    let rNew := AVLTree.mkNode (if right then ck else k₀, if right then cv else v₀)
      gr (if right then cr else rT)
    ∃ y, ExecWithin w (balanceDoubleChildrenCode right) x y 88 ∧ y.regs 0 = x.regs 0 + 12 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 12) x.mem y.mem ∧
      ValRep BRep (x.regs 0 + 12) y.mem k gk (y.regs balGK) ∧
      ValRep BRep (x.regs 0 + 12) y.mem v gv (y.regs balGV) ∧
      MapRepAt BRep k v (x.regs 0 + 12) y.mem lNew (y.regs balTmpL) ∧
      MapRepAt BRep k v (x.regs 0 + 12) y.mem rNew (y.regs balTmpR) ∧
      y.regs balZero = 0 ∧ y.regs balOne = 1 := by
  obtain ⟨_, hfitL, hfitR⟩ := doubleChildren_bounds hctx hgc
  cases right
  · exact doubleChildrenCore balCR balCK balCV balCL balK balV balR x
      (by decide) (by decide) (by decide) (by decide)
      hctx.root.pos hctx.root.zero hctx.root.one hctx.root.fitHp hfitL hfitR
      hctx.hck hctx.hcv hctx.hcl hctx.root.hk hctx.root.hv hctx.root.hr hgcRep
  · exact doubleChildrenCore balCL balK balV balL balCK balCV balCR x
      (by decide) (by decide) (by decide) (by decide)
      hctx.root.pos hctx.root.zero hctx.root.one hctx.root.fitHp hfitL hfitR
      hctx.root.hk hctx.root.hv hctx.root.hl hctx.hck hctx.hcv hctx.hcr hgcRep

private theorem balanceDouble_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ ck : k.denote S} {v₀ cv : v.denote S} {chh : ℕ}
    {l rT cl cr : MapAVL (k.denote S) (v.denote S)} {right : Bool} {x : Data 24}
    (hctx : HeavyChildCtx BRep right x k₀ ck v₀ cv chh l rT cl cr)
    (hlt : (if right then cr else cl).cachedHeight < (if right then cl else cr).cachedHeight) :
    ∃ y, ExecWithin w (balanceDoubleCode right) x y 132 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapRepAt BRep k v (y.regs 0) y.mem (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  obtain ⟨gk, gv, gh, outerG, innerG, hgc, hgcRep⟩ :=
    rep_nodeSide_of_height_pos (!right) (t := if right then cl else cr)
      (ptr := x.regs (if right then balCL else balCR))
      (by omega) (by cases right <;> [exact hctx.hcr; exact hctx.hcl])
  have hgcRep' : MapRepAt BRep k v (x.regs 0) x.mem
      (.node (gk, gv) gh (if right then outerG else innerG) (if right then innerG else outerG))
      (x.regs (if right then balCL else balCR)) := by
    cases right <;> exact hgcRep
  obtain ⟨hfitNew, _, _⟩ := doubleChildren_bounds hctx hgc
  apply WP.exists_execWithin
  dsimp only [balanceDoubleCode]
  apply WP.seq
  wram_call (balanceDoubleChildren_execWithin hctx hgc hgcRep')
    with y₁ ⟨hy₁0, hext₁, hgk₁, hgv₁, hl₁, hr₁, hzero₁, hone₁⟩
  wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := gk) (v₀ := gv)
    (l := AVLTree.mkNode (if right then k₀ else ck, if right then v₀ else cv)
      (if right then l else cl) (if right then outerG else innerG))
    (rT := AVLTree.mkNode (if right then ck else k₀, if right then cv else v₀)
      (if right then innerG else outerG) (if right then cr else rT))
    balDst balGK balGV balTmpL balTmpR y₁ (by decide)
    (by omega) hzero₁ hone₁ (hctx.root.fitHp.of_le (by omega)) hfitNew
    (hy₁0.symm ▸ hgk₁) (hy₁0.symm ▸ hgv₁) (hy₁0.symm ▸ hl₁) (hy₁0.symm ▸ hr₁))
    with y₂ ⟨hy₂0, hext₂, hrep₂, -⟩
  have hbal : AVLTree.balance (k₀, v₀) l rT = AVLTree.mkNode (gk, gv)
      (AVLTree.mkNode (if right then k₀ else ck, if right then v₀ else cv)
        (if right then l else cl) (if right then outerG else innerG))
      (AVLTree.mkNode (if right then ck else k₀, if right then cv else v₀)
        (if right then innerG else outerG) (if right then cr else rT)) := by
    have h1 : AVLTree.balance (k₀, v₀) l rT =
        AVLTree.balanceAt right (k₀, v₀)
          (AVLTree.nodeSide right (ck, cv) chh (if right then cr else cl)
            (AVLTree.nodeSide (!right) (gk, gv) gh outerG innerG))
          (if right then l else rT) := by
      rw [← hgc, ← hctx.hch]
      cases right <;> rfl
    have h2 : AVLTree.mkNode (gk, gv)
          (AVLTree.mkNode (if right then k₀ else ck, if right then v₀ else cv)
            (if right then l else cl) (if right then outerG else innerG))
          (AVLTree.mkNode (if right then ck else k₀, if right then cv else v₀)
            (if right then innerG else outerG) (if right then cr else rT)) =
        AVLTree.mkNodeAt right (gk, gv)
          (AVLTree.mkNodeAt (!right) (ck, cv) innerG (if right then cr else cl))
          (AVLTree.mkNodeAt right (k₀, v₀) outerG (if right then l else rT)) := by
      cases right <;> rfl
    rw [h1, h2]
    exact AVLTree.balanceAt_double right (k₀, v₀) (ck, cv) (gk, gv) chh gh
      (if right then cr else cl) innerG outerG (if right then l else rT)
      hctx.heavy (by rw [hgc, AVLTree.cachedHeight_nodeSide] at hlt; exact hlt)
  have hy₂0' : y₂.regs 0 = x.regs 0 + 12 + 6 := by omega
  exact ⟨by omega, by omega, hy₂0'.symm ▸ hext₁.trans_frontier (hy₁0 ▸ hext₂),
    hy₂0 ▸ hbal ▸ hrep₂⟩

private theorem singleRotate_bounds {BRep : BaseRepr S w} {k v : Ty B} {right : Bool}
    {x : Data 24} {k₀ ck : k.denote S} {v₀ cv : v.denote S} {chh : ℕ}
    {l rT cl cr : MapAVL (k.denote S) (v.denote S)}
    (hctx : HeavyChildCtx BRep right x k₀ ck v₀ cv chh l rT cl cr) :
    let l₁ := if right then l else cr
    let r₁ := if right then cl else rT
    let mid := AVLTree.mkNode (k₀, v₀) l₁ r₁
    Fits w ((if right then mid else cl).numNodes + 1 + (if right then cr else mid).numNodes) ∧
      Fits w (l₁.numNodes + 1 + r₁.numNodes) := by
  have hszEq : (if right then AVLTree.mkNode (k₀, v₀) (if right then l else cr)
        (if right then cl else rT) else cl).numNodes + 1 +
      (if right then cr else AVLTree.mkNode (k₀, v₀) (if right then l else cr)
        (if right then cl else rT)).numNodes =
      l.numNodes + 1 + rT.numNodes := by
    have hch' := hctx.hch
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hch' ⊢ <;>
      rw [hch'] <;> simp only [AVLTree.numNodes_mkNode, AVLTree.numNodes_nodeSide] <;> omega
  have hfitRes : Fits w _ := hszEq ▸ hctx.root.fitSz
  exact ⟨hfitRes,
    hfitRes.of_le (by cases right <;> simp only [Bool.false_eq_true, ↓reduceIte,
      AVLTree.numNodes_mkNode] <;> omega)⟩

private theorem balanceSingle_tree {α : Type} {right : Bool} (k₀ : α) {ck : α} {chh : ℕ}
    {l rT cl cr : AVLTree α}
    (hch : (if right then rT else l) = AVLTree.nodeSide right ck chh
      (if right then cr else cl) (if right then cl else cr))
    (hheavy : (if right then l else rT).cachedHeight + 1 < chh)
    (hnotlt : ¬(if right then cr else cl).cachedHeight < (if right then cl else cr).cachedHeight) :
    AVLTree.balance k₀ l rT = AVLTree.mkNode ck
      (if right then AVLTree.mkNode k₀ (if right then l else cr) (if right then cl else rT)
       else cl)
      (if right then cr else AVLTree.mkNode k₀ (if right then l else cr)
        (if right then cl else rT)) := by
  have h1 : AVLTree.balance k₀ l rT = AVLTree.balanceAt right k₀
      (AVLTree.nodeSide right ck chh (if right then cr else cl) (if right then cl else cr))
      (if right then l else rT) := by
    rw [← hch]
    cases right <;> rfl
  have h2 : AVLTree.mkNode ck (if right then AVLTree.mkNode k₀ (if right then l else cr)
        (if right then cl else rT) else cl)
      (if right then cr else AVLTree.mkNode k₀ (if right then l else cr)
        (if right then cl else rT)) =
      AVLTree.mkNodeAt right ck (if right then cr else cl)
        (AVLTree.mkNodeAt right k₀ (if right then cl else cr) (if right then l else rT)) := by
    cases right <;> rfl
  rw [h1, h2]
  exact AVLTree.balanceAt_single right k₀ ck chh (if right then cr else cl)
    (if right then cl else cr) (if right then l else rT) hheavy (Nat.le_of_not_lt hnotlt)

private theorem balanceSingle_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ ck : k.denote S} {v₀ cv : v.denote S} {chh : ℕ}
    {l rT cl cr : MapAVL (k.denote S) (v.denote S)} {right : Bool} {x : Data 24}
    (hctx : HeavyChildCtx BRep right x k₀ ck v₀ cv chh l rT cl cr)
    (hnotlt : ¬(if right then cr else cl).cachedHeight < (if right then cl else cr).cachedHeight) :
    ∃ y, ExecWithin w (balanceSingleCode right) x y 132 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapRepAt BRep k v (y.regs 0) y.mem (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  let l₁ := if right then l else cr
  let r₁ := if right then cl else rT
  let mid := AVLTree.mkNode (k₀, v₀) l₁ r₁
  obtain ⟨hfitRes, hfitMid⟩ := singleRotate_bounds hctx
  have hpos₀ := hctx.root.pos
  have hfitMid' : Fits w (x.regs 0 + 6) := hctx.root.fitHp.of_le (by omega)
  apply WP.exists_execWithin
  dsimp only [balanceSingleCode]
  apply WP.seq
  wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := k₀) (v₀ := v₀)
    (l := l₁) (rT := r₁) (if right then balTmpL else balTmpR) balK balV
    (if right then balL else balCR) (if right then balCL else balR) x
    (by cases right <;> decide) hpos₀ hctx.root.zero hctx.root.one
    hfitMid' hfitMid hctx.root.hk hctx.root.hv ?_ ?_)
    with v₄ ⟨hy₄, hext₄, hrep₄, hfr₄⟩
  · have hpos₄ : 1 ≤ v₄.regs 0 := by omega
    have hz₄ : v₄.regs balZero = 0 :=
      (hfr₄ 2 (by decide) (by cases right <;> decide) (by decide) (by decide) (by decide)
        (by decide)).trans hctx.root.zero
    have ho₄ : v₄.regs balOne = 1 :=
      (hfr₄ 3 (by decide) (by cases right <;> decide) (by decide) (by decide) (by decide)
        (by decide)).trans hctx.root.one
    have hfit₄ : Fits w (v₄.regs 0 + 6) :=
      hy₄.symm ▸ (hctx.root.fitHp.of_le (by omega) : Fits w (x.regs 0 + 6 + 6))
    have hval₄ {t : Ty B} {a : t.denote S} {r : Fin 24}
        (h : ValRep BRep (x.regs 0) x.mem t a (x.regs r)) (hr : r = balCK ∨ r = balCV) :
        ValRep BRep (v₄.regs 0) v₄.mem t a (v₄.regs r) := by
      have heq : v₄.regs r = x.regs r := by
        rcases hr with rfl | rfl <;> exact hfr₄ _ (by decide) (by cases right <;> decide)
          (by decide) (by decide) (by decide) (by decide)
      exact hy₄ ▸ heq ▸ ValRep.frame hext₄ h
    wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := ck) (v₀ := cv)
      (l := if right then mid else cl) (rT := if right then cr else mid)
      balDst balCK balCV (if right then balTmpL else balCL) (if right then balCR else balTmpR) v₄
      (by cases right <;> decide) hpos₄ hz₄ ho₄ hfit₄ hfitRes
      (hval₄ hctx.hck (.inl rfl)) (hval₄ hctx.hcv (.inr rfl)) ?_ ?_)
      with v₅ ⟨hy₅, hext₅, hrep₅, -⟩
    · have hbal := balanceSingle_tree (k₀, v₀) hctx.hch hctx.heavy hnotlt
      have hv₅0 : v₅.regs 0 = x.regs 0 + 12 := by omega
      have hext₄₅ : PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 12) x.mem v₅.mem :=
        hext₄.trans_frontier (by simpa only [hy₄, hv₅0] using hext₅)
      exact ⟨by omega, by omega, hv₅0 ▸ hext₄₅, by simpa only [hy₅, hy₄, hbal] using hrep₅⟩
    · cases right <;> [(wram_simp [hy₄, hfr₄]; exact hctx.hcl.frame hext₄);
        (wram_simp [hy₄]; exact hrep₄)]
    · cases right <;> [(wram_simp [hy₄]; exact hrep₄);
        (wram_simp [hy₄, hfr₄]; exact hctx.hcr.frame hext₄)]
  · cases right <;> [exact hctx.hcr; exact hctx.root.hl]
  · cases right <;> [exact hctx.root.hr; exact hctx.hcl]

private theorem BalanceRootCtx.of_eq {BRep : BaseRepr S w} {k v : Ty B}
    {x y : Data 24} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)}
    (hctx : BalanceRootCtx BRep k v x k₀ v₀ l rT)
    (hm : y.mem = x.mem) (hregs : ∀ j : Fin 24, j.val ≤ 7 → y.regs j = x.regs j) :
    BalanceRootCtx BRep k v y k₀ v₀ l rT :=
  ⟨(hregs 0 (by decide)).symm ▸ hctx.pos, (hregs 2 (by decide)).symm ▸ hctx.zero,
   (hregs 3 (by decide)).symm ▸ hctx.one, (hregs 0 (by decide)).symm ▸ hctx.fitHp,
   hctx.fitSz, hm ▸ hregs 0 (by decide) ▸ hregs 4 (by decide) ▸ hctx.hk,
   hm ▸ hregs 0 (by decide) ▸ hregs 5 (by decide) ▸ hctx.hv,
   hm ▸ hregs 0 (by decide) ▸ hregs 6 (by decide) ▸ hctx.hl,
   hm ▸ hregs 0 (by decide) ▸ hregs 7 (by decide) ▸ hctx.hr⟩

private theorem fin_ne_of_gt7 {a j : Fin 24} (ha : 7 < a.val) (hj : j.val ≤ 7) : j ≠ a :=
  fun h => absurd (h ▸ hj) (Nat.not_le_of_gt ha)

private theorem BalanceRootCtx.of_diff {BRep : BaseRepr S w} {k v : Ty B}
    {x x₁ x₂ x₃ : Data 24} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)}
    (hctx : BalanceRootCtx BRep k v x k₀ v₀ l rT)
    (hm₁ : x₁.mem = x.mem) (hfr₁ : ∀ j, j ≠ balHL → j ≠ balCur → x₁.regs j = x.regs j)
    (hm₂ : x₂.mem = x₁.mem) (hfr₂ : ∀ j, j ≠ balHR → j ≠ balCur → x₂.regs j = x₁.regs j)
    (hm₃ : x₃.mem = x₂.mem) (hfr₃ : ∀ j, j ≠ balDiff → x₃.regs j = x₂.regs j) :
    BalanceRootCtx BRep k v x₃ k₀ v₀ l rT :=
  hctx.of_eq (hm₃.trans (hm₂.trans hm₁)) fun j hj =>
    (hfr₃ j (fin_ne_of_gt7 (by decide) hj)).trans
      ((hfr₂ j (fin_ne_of_gt7 (by decide) hj) (fin_ne_of_gt7 (by decide) hj)).trans
        (hfr₁ j (fin_ne_of_gt7 (by decide) hj) (fin_ne_of_gt7 (by decide) hj)))

private theorem mkHeavyChildCtx {BRep : BaseRepr S w} {k v : Ty B} {right : Bool}
    {x x₁ x₂ x₃ : Data 24} {k₀ ck : k.denote S} {v₀ cv : v.denote S} {chh : ℕ}
    {l rT cl cr : MapAVL (k.denote S) (v.denote S)}
    (hroot : BalanceRootCtx BRep k v x k₀ v₀ l rT) (hm₁ : x₁.mem = x.mem)
    (hfr₁ : ∀ j, j ≠ balCur → j ≠ balCK → j ≠ balCV → j ≠ balCL → j ≠ balCR →
      x₁.regs j = x.regs j)
    (hm₂ : x₂.mem = x₁.mem) (hfr₂ : ∀ j, j ≠ balHL → j ≠ balCur → x₂.regs j = x₁.regs j)
    (hm₃ : x₃.mem = x₂.mem) (hfr₃ : ∀ j, j ≠ balHR → j ≠ balCur → x₃.regs j = x₂.regs j)
    (hch : (if right then rT else l) = AVLTree.nodeSide right (ck, cv) chh
      (if right then cr else cl) (if right then cl else cr))
    (heavy : (if right then l else rT).cachedHeight + 1 < chh)
    (hck : ValRep BRep (x.regs 0) x.mem k ck (x₁.regs balCK))
    (hcv : ValRep BRep (x.regs 0) x.mem v cv (x₁.regs balCV))
    (hcl : MapRepAt BRep k v (x.regs 0) x.mem cl (x₁.regs balCL))
    (hcr : MapRepAt BRep k v (x.regs 0) x.mem cr (x₁.regs balCR)) :
    HeavyChildCtx BRep right x₃ k₀ ck v₀ cv chh l rT cl cr := by
  have hx₃0 : x₃.regs 0 = x.regs 0 :=
    (hfr₃ 0 (by decide) (by decide)).trans
      ((hfr₂ 0 (by decide) (by decide)).trans
        (hfr₁ 0 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hm : x₃.mem = x.mem := hm₃.trans (hm₂.trans hm₁)
  refine ⟨hroot.of_eq hm fun j hj =>
      (hfr₃ j (fin_ne_of_gt7 (by decide) hj) (fin_ne_of_gt7 (by decide) hj)).trans
        ((hfr₂ j (fin_ne_of_gt7 (by decide) hj) (fin_ne_of_gt7 (by decide) hj)).trans
          (hfr₁ j (fin_ne_of_gt7 (by decide) hj) (fin_ne_of_gt7 (by decide) hj)
            (fin_ne_of_gt7 (by decide) hj) (fin_ne_of_gt7 (by decide) hj)
            (fin_ne_of_gt7 (by decide) hj))),
    hch, heavy, ?_, ?_, ?_, ?_⟩
  · wram_simp [hx₃0, hm, hfr₃, hfr₂]; exact hck
  · wram_simp [hx₃0, hm, hfr₃, hfr₂]; exact hcv
  · wram_simp [hx₃0, hm, hfr₃, hfr₂]; exact hcl
  · wram_simp [hx₃0, hm, hfr₃, hfr₂]; exact hcr

private theorem heavyChild_unpack {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {l rT : MapAVL (k.denote S) (v.denote S)}
    (right : Bool) (x : Data 24) (hctx : BalanceRootCtx BRep k v x k₀ v₀ l rT)
    (hheavy : (if right then l else rT).cachedHeight + 1 <
      (if right then rT else l).cachedHeight) :
    ∃ (ck : k.denote S) (cv : v.denote S) (chh : ℕ) (cl cr : MapAVL (k.denote S) (v.denote S)),
      (if right then rT else l) = AVLTree.nodeSide right (ck, cv) chh
        (if right then cr else cl) (if right then cl else cr) ∧
      (if right then l else rT).cachedHeight + 1 < chh ∧
      Fits w (x.regs (if right then balR else balL) + 3) ∧
      MapRepAt BRep k v (x.regs 0) x.mem (.node (ck, cv) chh cl cr)
        (x.regs (if right then balR else balL)) := by
  have hfit0 : Fits w (x.regs 0) := hctx.fitHp.of_le (by omega)
  have hchRep0 : MapRepAt BRep k v (x.regs 0) x.mem (if right then rT else l)
      (x.regs (if right then balR else balL)) := by
    cases right <;> [exact hctx.hl; exact hctx.hr]
  obtain ⟨ck, cv, chh, outer, inner, hch0, hchRep⟩ :=
    rep_nodeSide_of_height_pos right (by omega) hchRep0
  let cl := if right then inner else outer; let cr := if right then outer else inner
  have hch : (if right then rT else l) = AVLTree.nodeSide right (ck, cv) chh
      (if right then cr else cl) (if right then cl else cr) := by
    cases right <;> exact hch0
  have hheavy' : (if right then l else rT).cachedHeight + 1 < chh := by
    rw [hch, AVLTree.cachedHeight_nodeSide] at hheavy; exact hheavy
  have hchBound : Fits w (x.regs (if right then balR else balL) + 3) := by
    cases hchRep; exact hfit0.of_le (by omega)
  refine ⟨ck, cv, chh, cl, cr, hch, hheavy', hchBound, ?_⟩
  cases right <;> exact hchRep

private theorem balanceHeavy_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {l rT : MapAVL (k.denote S) (v.denote S)}
    (right : Bool) (x : Data 24) (hctx : BalanceRootCtx BRep k v x k₀ v₀ l rT)
    (hheavy : (if right then l else rT).cachedHeight + 1 <
      (if right then rT else l).cachedHeight) :
    ∃ y, ExecWithin w (balanceHeavyCode right) x y 152 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapRepAt BRep k v (y.regs 0) y.mem (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  have hfit0 : Fits w (x.regs 0) := hctx.fitHp.of_le (by omega)
  obtain ⟨ck, cv, chh, cl, cr, hch, hheavy', hchBound, hchRep⟩ :=
    heavyChild_unpack right x hctx hheavy
  apply WP.exists_execWithin
  dsimp only [balanceHeavyCode]
  apply WP.seq
  wram_call (loadMapNode_execWithin (x.regs 0) (if right then balR else balL)
    balCK balCV balCL balCR x (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide) hctx.one hchBound hchRep)
    with y₁ ⟨hm₁, hck, hcv, hcl, hcr, hfr₁⟩
  have hz₁ : y₁.regs balZero = 0 :=
    (hfr₁ 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hctx.zero
  have hy₁0 : y₁.regs 0 = x.regs 0 :=
    hfr₁ 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcl' : MapTreeRep w (x.regs 0) y₁.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (MapAVL.toList cl) cl.cachedHeight (y₁.regs balCL) :=
    ⟨cl, hm₁.symm ▸ hcl, rfl, rfl⟩
  apply WP.seq
  wram_call (MapTreeRep.height_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    balHL balCL balCur balZero y₁ (by decide) hz₁ hfit0 hcl') with y₂ ⟨hhL, hm₂, hfr₂⟩
  have hy₂0 : y₂.regs 0 = x.regs 0 := (hfr₂ 0 (by decide) (by decide)).trans hy₁0
  have hz₂ : y₂.regs balZero = 0 := (hfr₂ 2 (by decide) (by decide)).trans hz₁
  have hcr' : MapTreeRep w (x.regs 0) y₂.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (MapAVL.toList cr) cr.cachedHeight (y₂.regs balCR) :=
    ⟨cr, hm₂.symm ▸ hm₁.symm ▸ (hfr₂ balCR (by decide) (by decide)).symm ▸ hcr, rfl, rfl⟩
  apply WP.seq
  wram_call (MapTreeRep.height_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    balHR balCR balCur balZero y₂ (by decide) hz₂ hfit0 hcr') with y₃ ⟨hhR, hm₃, hfr₃⟩
  have hy₃0 : y₃.regs 0 = x.regs 0 := (hfr₃ 0 (by decide) (by decide)).trans hy₂0
  have hmem₃ : y₃.mem = x.mem := hm₃.trans (hm₂.trans hm₁)
  have hheavyCtx := mkHeavyChildCtx hctx hm₁ hfr₁ hm₂ hfr₂ hm₃ hfr₃ hch hheavy' hck hcv hcl hcr
  wram_exec * [hhL, hhR, hfr₃, hfr₂, hfr₁]
  · wram_call (balanceDouble_execWithin (right := right) hheavyCtx
      (by revert hc; cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        wram_simp [hhL, hhR, hfr₃, hfr₂] <;> exact id))
      with v₄ ⟨hsp, hext, hrep⟩
    exact ⟨by omega, hy₃0 ▸ hsp, hy₃0 ▸ hmem₃ ▸ hext, hrep⟩
  · wram_call (balanceSingle_execWithin (right := right) hheavyCtx
      (by revert hc; cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        wram_simp [hhL, hhR, hfr₃, hfr₂] <;> exact id))
      with v₄ ⟨hsp, hext, hrep⟩
    exact ⟨by omega, hy₃0 ▸ hsp, hy₃0 ▸ hmem₃ ▸ hext, hrep⟩

/-- Execute `balanceCode` within `168` instructions, allocating at most `18` arena words and
returning a `MapAVL.Rep` for `AVLTree.balance (k₀, v₀) l rT`. -/
theorem balanceCode_execWithin {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    ∃ y, ExecWithin w balanceCode x y 168 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  have hlN := AVLTree.height_le_numNodes hl.heightConsistent
  have hrN := AVLTree.height_le_numNodes hr.heightConsistent
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  have hroot : BalanceRootCtx BRep k v x k₀ v₀ l rT :=
    ⟨hpos, hzero, hone, hfitHp, hfitSz, hk, hv, hl, hr⟩
  apply WP.exists_execWithin
  dsimp only [balanceCode]
  apply WP.seq
  wram_call (MapTreeRep.height_execWithin (Rk := ValRep BRep (x.regs 0) x.mem k)
    (Rv := ValRep BRep (x.regs 0) x.mem v) balHL balL balCur balZero x (by decide) hzero hfit0
    ⟨l, hl, rfl, rfl⟩) with v₁ ⟨hhL, hm₁, hfr₁⟩
  have hv₁0 : v₁.regs 0 = x.regs 0 := hfr₁ 0 (by decide) (by decide)
  have hz₁ : v₁.regs balZero = 0 := (hfr₁ 2 (by decide) (by decide)).trans hzero
  have hr' : MapTreeRep w (x.regs 0) v₁.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT.toList rT.cachedHeight (v₁.regs balR) :=
    ⟨rT, hm₁.symm ▸ (hfr₁ balR (by decide) (by decide)).symm ▸ hr, rfl, rfl⟩
  apply WP.seq
  wram_call (MapTreeRep.height_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    balHR balR balCur balZero v₁ (by decide) hz₁ hfit0 hr') with v₂ ⟨hhR, hm₂, hfr₂⟩
  have hv₂0 : v₂.regs 0 = x.regs 0 := (hfr₂ 0 (by decide) (by decide)).trans hv₁0
  have ho₂ : v₂.regs balOne = 1 :=
    (hfr₂ 3 (by decide) (by decide)).trans ((hfr₁ 3 (by decide) (by decide)).trans hone)
  wram_exec * [hhL, hhR, ho₂, hfr₁, hfr₂]
  · wram_call (balanceHeavy_execWithin false _
      (hroot.of_diff hm₁ hfr₁ hm₂ hfr₂ rfl fun j hj => Function.update_of_ne hj _ _) hc)
      with v₃ ⟨hsp, hext, hrep⟩
    exact ⟨by omega, hv₂0 ▸ hsp, hv₂0 ▸ (hm₂.trans hm₁) ▸ hext, hrep⟩
  · wram_call (balanceHeavy_execWithin true _
      (hroot.of_diff hm₁ hfr₁ hm₂ hfr₂ rfl fun j hj =>
        (Function.update_of_ne hj _ _).trans (Function.update_of_ne hj _ _)) hc)
      with v₃ ⟨hsp, hext, hrep⟩
    exact ⟨by omega, hv₂0 ▸ hsp, hv₂0 ▸ (hm₂.trans hm₁) ▸ hext, hrep⟩
  · have hm₃ := hm₂.trans hm₁
    have hnd : (List.ofFn ![balHp, balDst, balCur, balZero, balOne, balK, balV, balL, balR,
        balDiff, balS1, balS2]).Nodup := by decide
    have hx₃ := hroot.of_diff (x₃ := (v₂.set balDiff (rT.cachedHeight + 1)).set balDiff
      (l.cachedHeight + 1)) hm₁ hfr₁ hm₂ hfr₂ rfl fun j hj =>
      (Function.update_of_ne hj _ _).trans (Function.update_of_ne hj _ _)
    have hx₃0 : (((v₂.set balDiff (rT.cachedHeight + 1)).set balDiff
        (l.cachedHeight + 1)).regs 0) = x.regs 0 := by
      simpa only [Data.set_regs, Function.update_of_ne (by decide : (0 : Fin 24) ≠ balDiff)]
        using hv₂0
    wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := k₀) (v₀ := v₀) (l := l) (rT := rT)
      balDst balK balV balL balR _ hnd hx₃.pos hx₃.zero hx₃.one (hx₃.fitHp.of_le (by omega))
      hx₃.fitSz hx₃.hk hx₃.hv hx₃.hl hx₃.hr) with v₃ ⟨hy0, hext, hrep, -⟩
    have hbal : AVLTree.balance (k₀, v₀) l rT = AVLTree.mkNode (k₀, v₀) l rT :=
      AVLTree.balanceAt_balanced false (k₀, v₀) l rT
        ‹¬rT.cachedHeight + 1 < l.cachedHeight› ‹¬l.cachedHeight + 1 < rT.cachedHeight›
    simp only [hx₃0, Data.set_mem] at hy0 hext hrep
    exact ⟨by omega, by omega, hm₃ ▸ hy0.symm ▸ hext, hy0 ▸ hbal ▸ hrep⟩

end Balance

end Cslib.Computability.CostedIR
