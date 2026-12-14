/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Widths
public import CslibFrontier.Computability.CostedIR.WordRAM.Arena
public import CslibFrontier.DataStructure.AVLTree.Basic
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Single-word arena representations and `O(1)` Word-RAM value operations for `CostedIR`

Defines the single-word heap representation `ValRep` of `CostedIR` values in an append-only
Word-RAM arena (`CslibFrontier/Computability/CostedIR/WordRAM/Arena.lean`), together with
certified `O(1)` Word-RAM constructors and destructors and the `OpsRealization` contract for
atomic operations. Persistent AVL ordering, balance, and lookup (`mGet`) are layered on top in
`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/`; follow-up path-copying `mSet`
and full `Expr`/`Comp` compilation are tracked under #2205.

## Value layout (`ValRep`)

Every value of type `t : Ty B` is represented by one `w`-bit word:
* `.base b`: delegated to a caller-supplied `BaseRepr S w` (word-sized, prefix-frame-invariant,
  and functional on words via `BaseRepr.unique`).
* `.unit`: `0`; `.bool`: `0` (`false`) or `1` (`true`); `.nat`: the natural `n` (`Fits w n`).
* `.opt t`: `0` for `none`; 1-word cell `[aW]` at `1 ≤ ptr` (`ptr + 1 ≤ hp`) for `some a`.
* `.prod t u`: 2-word cell `[aW, bW]` at `1 ≤ ptr` (`ptr + 2 ≤ hp`).
* `.sum t u`: 2-word cell `[0, aW]` (`inl a`) or `[1, bW]` (`inr b`) at `1 ≤ ptr` (`ptr + 2 ≤ hp`).
* `.list t`: `ListRep`, a null-terminated chain of 3-word cells `[head, tail, length]` (`0` for
  `nil`), making `cons`, `head`, `tail`, and `len` genuine `O(1)` Word-RAM operations.
* `.map cap k v`: an order-preserving, duplicate-key-free layout consisting of `l.length ≤ cap`,
  `l.Pairwise (fun a b => a.1 ≠ b.1)`, and a `MapTreeRep` whose exact in-order traversal is `l`,
  derived from `MapAVL.Rep` over 6-word cells `[key, val, left, right, height, size]` (`0` for
  `mEmpty`). Lifting `BaseRepr.unique` structurally across all types (`ValRep.unique`), every
  `(hp, mem, ptr)` uniquely determines its represented value (including map entries and order),
  while duplicate-key lists such as `[(7, 10), (7, 20)]` are excluded. Persistent AVL
  (`LawfulMapOrd`) ordering, balance, and compiled lookup (`mGet`) live in
  `CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/`; follow-up path-copying `mSet`
  and expression compilation up to `MapEquiv` (`Widths.lean`) remain tracked under #2205.

## Main definitions

- `BaseRepr`: word-sized, prefix-frame-invariant, word-functional representation of opaque base
  sorts `B`.
- `ListRep`: 3-word `[head, tail, length]` arena representation of finite lists.
- `MapAVL`, `MapAVL.toList`, `MapAVL.Rep`: height-cached `AVLTree (α × β)` model, in-order
  traversal, and 6-word `[key, val, left, right, height, size]` arena tree representation.
- `MapTreeRep`: in-order list projection of `MapAVL.Rep` used in `ValRep (.map cap k v)`.
- `ValRep`: single-word arena representation of typed `CostedIR` values.
- `allocSum`: `O(1)` Word-RAM constructor for sum injections (`8` instructions).
- `listLen`, `allocCons`: `O(1)` Word-RAM list length (`≤ 5` instructions) and length-cached
  cons constructor (`≤ 15` instructions).
- `mapTreeHeight`, `mapTreeSize`: `O(1)` Word-RAM cached height and size readers (`≤ 5`
  instructions each).
- `OpsRealization`, `OpsRealization.rename`: certified Word-RAM realization of an atomic
  operation signature `O : OpSig B` and its register-file embedding.

## Main results

- `ListRep.fits`, `ListRep.frame`, `ListRep.unique`, `MapAVL.Rep.fits`, `MapAVL.Rep.frame`,
  `MapAVL.Rep.unique`, `MapAVL.Rep.heightConsistent`, `MapTreeRep.fits`, `MapTreeRep.frame`,
  `MapTreeRep.unique`, `ValRep.fits`, `ValRep.frame`, `ValRep.unique`: word-fit, prefix-frame
  preservation, height consistency, and uniqueness (order-preserving functionality) of represented
  values.
- `ValRep.allocWords_some`, `ValRep.load_some`, `ValRep.allocWords_pair`, `ValRep.load_fst`,
  `readAt_offset1_exec`, `ValRep.load_snd`, `allocSum_preserves`, `allocSum_not_readsWidth`,
  `allocSum_isRandFree`, `allocSum_exec`, `ValRep.allocSum_inl`, `ValRep.allocSum_inr`,
  `ValRep.load_sum_tag`, `ValRep.load_sum_inl`, `ValRep.load_sum_inr`, `ValRep.listLen_execWithin`,
  `allocCons_preserves`, `allocCons_not_readsWidth`, `allocCons_isRandFree`,
  `ValRep.allocCons_execWithin`, `ValRep.load_head`, `ValRep.load_tail`: certified `O(1)` Word-RAM
  constructors and destructors for every algebraic and list type.
- `MapAVL.Rep.allocWords_node`, `MapTreeRep.allocWords_node`, `MapTreeRep.height_execWithin`,
  `MapTreeRep.size_execWithin`, `ValRep.mapSize_execWithin`: certified `O(1)` 6-word map-node
  allocation and cached height/size reads (`≤ 5` instructions).
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Base-Sort Representations -/

/-- Word-RAM single-word representation of opaque base sorts `B` at word width `w`. Every
represented value occupies one `w`-bit word, survives append-only prefix frames, and is uniquely
determined by its `(hp, mem, ptr)` encoding. -/
structure BaseRepr {B : Type} (S : SortInterp B) (w : ℕ) where
  /-- Representation predicate relating `x : S.den b` to word `ptr` at frontier `hp` in `mem`. -/
  Rep : (b : B) → ℕ → (ℕ → ℕ) → S.den b → ℕ → Prop
  /-- Every represented base value has a `w`-bit word encoding. -/
  fits : ∀ {b hp mem x ptr}, Rep b hp mem x ptr → Fits w ptr
  /-- Base representations survive append-only prefix frames. -/
  frame : ∀ {b hp hp' mem mem' x ptr},
    PrefixFrame hp hp hp' mem mem' → Rep b hp mem x ptr → Rep b hp' mem' x ptr
  /-- Functionality on words: each `(hp, mem, ptr)` represents at most one base value. -/
  unique : ∀ {b hp mem x₁ x₂ ptr}, Rep b hp mem x₁ ptr → Rep b hp mem x₂ ptr → x₁ = x₂

/-! ## 2. Inductive Heap Layouts (`ListRep`, `MapTreeRep`) and `ValRep` -/

/-- Representation of `xs : List α` as a null-terminated chain of 3-word arena cells
`[head, tail, length]` below frontier `hp` in `mem`. The empty list is `0`; every cons cell lies
at `1 ≤ ptr` with `ptr + 3 ≤ hp`. -/
inductive ListRep {α : Type} (w hp : ℕ) (mem : ℕ → ℕ) (R : α → ℕ → Prop) :
    List α → ℕ → Prop where
  /-- Empty list represented by the null sentinel `0`. -/
  | nil : ListRep w hp mem R [] 0
  /-- Cons cell `[hdW, tlPtr, xs.length + 1]` at `1 ≤ ptr` with `ptr + 3 ≤ hp`. -/
  | cons {x : α} {xs : List α} {ptr hdW tlPtr : ℕ}
      (hpos : 1 ≤ ptr) (hbound : ptr + 3 ≤ hp) (hfitPtr : Fits w ptr)
      (hfitLen : Fits w (xs.length + 1))
      (hcell : (Block.mk ptr 3).Realizes mem ![hdW, tlPtr, xs.length + 1])
      (hhd : R x hdW) (htl : ListRep w hp mem R xs tlPtr) :
      ListRep w hp mem R (x :: xs) ptr

/-- Every represented list pointer fits in `w` bits. -/
theorem ListRep.fits {α : Type} {w hp : ℕ} {mem : ℕ → ℕ} {R : α → ℕ → Prop}
    {xs : List α} {ptr : ℕ} (h : ListRep w hp mem R xs ptr) : Fits w ptr := by
  cases h with
  | nil => exact fits_zero w
  | cons _ _ hfit _ _ _ _ => exact hfit

/-- `ListRep` is preserved across append-only prefix frames and monotone element predicates. -/
theorem ListRep.frame {α : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ} {R R' : α → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem') (hR : ∀ x p, R x p → R' x p)
    {xs : List α} {ptr : ℕ} (h : ListRep w hp mem R xs ptr) :
    ListRep w hp' mem' R' xs ptr := by
  induction h with
  | nil => exact .nil
  | cons hpos hbound hfitPtr hfitLen hcell hhd _ ih =>
    exact .cons hpos (hbound.trans hext.le) hfitPtr hfitLen
      (hext.realizes_block hbound hcell) (hR _ _ hhd) ih

/-- If `R` is functional on words, a `ListRep` pointer in `mem` uniquely determines its list. -/
theorem ListRep.unique {α : Type} {w hp : ℕ} {mem : ℕ → ℕ} {R : α → ℕ → Prop}
    (hR : ∀ a₁ a₂ p, R a₁ p → R a₂ p → a₁ = a₂) :
    ∀ {xs₁ xs₂ : List α} {ptr : ℕ},
      ListRep w hp mem R xs₁ ptr → ListRep w hp mem R xs₂ ptr → xs₁ = xs₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .nil, .cons hpos .. => by omega
  | _, _, _, .cons hpos .., .nil => by omega
  | _, _, _, .cons (hdW := hdW₁) (tlPtr := tlP₁) _ _ _ _ hcell₁ hhd₁ htl₁,
      .cons (hdW := hdW₂) (tlPtr := tlP₂) _ _ _ _ hcell₂ hhd₂ htl₂ => by
    have hhdW : hdW₁ = hdW₂ := (hcell₁ 0).symm.trans (hcell₂ 0)
    have htlP : tlP₁ = tlP₂ := (hcell₁ 1).symm.trans (hcell₂ 1)
    subst hhdW; subst htlP
    rw [hR _ _ _ hhd₁ hhd₂, ListRep.unique hR htl₁ htl₂]

/-- Height-cached key-value binary tree matching `MapTreeRep`'s 6-word layout, reusing
`Cslib.DataStructure.AVLTree`. -/
abbrev MapAVL (α β : Type) : Type := AVLTree (α × β)

namespace MapAVL

variable {α β : Type}

/-- Exact in-order traversal of `t` matching `MapTreeRep`. -/
@[expose] def toList : MapAVL α β → List (α × β)
  | .nil => []
  | .node (k, v) _ l r => toList l ++ (k, v) :: toList r

@[simp] theorem toList_nil : toList (.nil : MapAVL α β) = [] := rfl
@[simp] theorem toList_node (k : α) (v : β) (h : ℕ) (l r : MapAVL α β) :
    toList (.node (k, v) h l r) = toList l ++ (k, v) :: toList r := rfl

/-- Node count of a `MapAVL` equals the length of its in-order entry list. -/
theorem numNodes_eq_length_toList (t : MapAVL α β) :
    t.numNodes = (toList t).length := by
  induction t with
  | nil => rfl
  | node kv _ l r ihl ihr =>
    rcases kv with ⟨k, v⟩
    simp only [AVLTree.numNodes_node, toList_node, List.length_append, List.length_cons, ihl, ihr]
    omega

/-- Representation of `t : MapAVL α β` as a height-and-size-cached binary tree of 6-word arena
cells `[keyW, valW, leftPtr, rightPtr, height, size]` below frontier `hp` in `mem`. The empty tree
is `0`; every internal node lies at `1 ≤ ptr` with `ptr + 6 ≤ hp`. -/
inductive Rep {α β : Type} (w hp : ℕ) (mem : ℕ → ℕ)
    (Rk : α → ℕ → Prop) (Rv : β → ℕ → Prop) : MapAVL α β → ℕ → Prop where
  /-- Empty tree represented by `0`. -/
  | nil : Rep w hp mem Rk Rv .nil 0
  /-- Internal 6-word cell `[keyW, valW, lPtr, rPtr, height, size]`. -/
  | node {k : α} {v : β} {h : ℕ} {l r : MapAVL α β} {ptr kW vW lPtr rPtr : ℕ}
      (hpos : 1 ≤ ptr) (hbound : ptr + 6 ≤ hp) (hfitPtr : Fits w ptr)
      (hfitH : Fits w h) (hfitSz : Fits w (l.numNodes + 1 + r.numNodes))
      (hh : h = max l.cachedHeight r.cachedHeight + 1)
      (hcell : (Block.mk ptr 6).Realizes mem
        ![kW, vW, lPtr, rPtr, h, l.numNodes + 1 + r.numNodes])
      (hk : Rk k kW) (hv : Rv v vW)
      (hl : Rep w hp mem Rk Rv l lPtr) (hr : Rep w hp mem Rk Rv r rPtr) :
      Rep w hp mem Rk Rv (.node (k, v) h l r) ptr

/-- Every represented `MapAVL` root pointer fits in `w` bits. -/
theorem Rep.fits {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {t : MapAVL α β} {ptr : ℕ}
    (hm : Rep w hp mem Rk Rv t ptr) : Fits w ptr := by
  cases hm with
  | nil => exact fits_zero w
  | node _ _ hfit _ _ _ _ _ _ _ _ => exact hfit

/-- An empty `MapAVL.Rep` is represented by pointer `0`. -/
theorem Rep.nil_ptr {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {p : ℕ}
    (h : Rep w hp mem Rk Rv .nil p) : p = 0 := by
  cases h; rfl

/-- `MapAVL.Rep` is preserved across append-only prefix frames and monotone key/value
predicates. -/
theorem Rep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ k p, Rk k p → Rk' k p) (hRv : ∀ v p, Rv v p → Rv' v p)
    {t : MapAVL α β} {ptr : ℕ} (hm : Rep w hp mem Rk Rv t ptr) :
    Rep w hp' mem' Rk' Rv' t ptr := by
  induction hm with
  | nil => exact .nil
  | node hpos hbound hfitPtr hfitH hfitSz hh hcell hk hv _ _ ihl ihr =>
    exact .node hpos (hbound.trans hext.le) hfitPtr hfitH hfitSz hh
      (hext.realizes_block hbound hcell) (hRk _ _ hk) (hRv _ _ hv) ihl ihr

/-- If `Rk` and `Rv` are functional on words, a `MapAVL.Rep` root pointer in `mem` uniquely
determines the underlying tree `t`. -/
theorem Rep.unique {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    (hRk : ∀ a₁ a₂ p, Rk a₁ p → Rk a₂ p → a₁ = a₂)
    (hRv : ∀ b₁ b₂ p, Rv b₁ p → Rv b₂ p → b₁ = b₂) :
    ∀ {t₁ t₂ : MapAVL α β} {ptr : ℕ},
      Rep w hp mem Rk Rv t₁ ptr → Rep w hp mem Rk Rv t₂ ptr → t₁ = t₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .nil, .node hpos .. => by omega
  | _, _, _, .node hpos .., .nil => by omega
  | _, _, _, .node (kW := kW₁) (vW := vW₁) (lPtr := lP₁) (rPtr := rP₁)
        _ _ _ _ _ hh₁ hcell₁ hk₁ hv₁ hl₁ hr₁,
      .node (kW := kW₂) (vW := vW₂) (lPtr := lP₂) (rPtr := rP₂)
        _ _ _ _ _ hh₂ hcell₂ hk₂ hv₂ hl₂ hr₂ => by
    have hkW : kW₁ = kW₂ := (hcell₁ 0).symm.trans (hcell₂ 0)
    have hvW : vW₁ = vW₂ := (hcell₁ 1).symm.trans (hcell₂ 1)
    have hlP : lP₁ = lP₂ := (hcell₁ 2).symm.trans (hcell₂ 2)
    have hrP : rP₁ = rP₂ := (hcell₁ 3).symm.trans (hcell₂ 3)
    subst hkW; subst hvW; subst hlP; subst hrP
    obtain rfl := hRk _ _ _ hk₁ hk₂
    obtain rfl := hRv _ _ _ hv₁ hv₂
    obtain rfl := Rep.unique hRk hRv hl₁ hl₂
    obtain rfl := Rep.unique hRk hRv hr₁ hr₂
    rw [hh₁, hh₂]

/-- Every represented `MapAVL` satisfies `AVLTree.HeightConsistent`. -/
theorem Rep.heightConsistent {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {t : MapAVL α β} {ptr : ℕ}
    (hm : Rep w hp mem Rk Rv t ptr) : t.HeightConsistent := by
  induction hm with
  | nil => trivial
  | node _ _ _ _ _ hh _ _ _ _ _ ihl ihr =>
    exact ⟨by simpa only [Nat.add_comm] using hh, ihl, ihr⟩

end MapAVL

/-- Representation of a finite map's entry list as a height-and-size-cached binary tree of 6-word
arena cells (`MapAVL.Rep`) whose in-order traversal is `l` and cached height is `h`. In `ValRep`,
a `.map` value `l` requires `l.length ≤ cap`, pairwise distinct keys
`l.Pairwise (fun a b => a.1 ≠ b.1)`, and a `MapTreeRep` with exact in-order traversal `l`, giving an
order-preserving, functional representation (`BaseRepr.unique`, `MapTreeRep.unique`,
`ValRep.unique`). -/
@[expose] def MapTreeRep {α β : Type} (w hp : ℕ) (mem : ℕ → ℕ)
    (Rk : α → ℕ → Prop) (Rv : β → ℕ → Prop) (l : List (α × β)) (h ptr : ℕ) : Prop :=
  ∃ t : MapAVL α β, MapAVL.Rep w hp mem Rk Rv t ptr ∧
    MapAVL.toList t = l ∧ t.cachedHeight = h

/-- Empty map tree represented by `0`, with cached height `0`. -/
theorem MapTreeRep.nil {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} :
    MapTreeRep w hp mem Rk Rv [] 0 0 :=
  ⟨.nil, .nil, rfl, rfl⟩

/-- Internal 6-word node `[keyW, valW, lPtr, rPtr, max hl hr + 1, l.length + 1 + r.length]`. -/
theorem MapTreeRep.node {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    {k : α} {v : β} {l r : List (α × β)} {ptr kW vW lPtr rPtr hl hr : ℕ}
    (hpos : 1 ≤ ptr) (hbound : ptr + 6 ≤ hp) (hfitPtr : Fits w ptr)
    (hfitH : Fits w (max hl hr + 1)) (hfitSz : Fits w (l.length + 1 + r.length))
    (hcell : (Block.mk ptr 6).Realizes mem
      ![kW, vW, lPtr, rPtr, max hl hr + 1, l.length + 1 + r.length])
    (hk : Rk k kW) (hv : Rv v vW)
    (hlRep : MapTreeRep w hp mem Rk Rv l hl lPtr)
    (hrRep : MapTreeRep w hp mem Rk Rv r hr rPtr) :
    MapTreeRep w hp mem Rk Rv (l ++ (k, v) :: r) (max hl hr + 1) ptr := by
  rcases hlRep with ⟨tl, htl, rfl, rfl⟩
  rcases hrRep with ⟨tr, htr, rfl, rfl⟩
  rw [← MapAVL.numNodes_eq_length_toList tl, ← MapAVL.numNodes_eq_length_toList tr]
    at hfitSz hcell
  exact ⟨.node (k, v) (max tl.cachedHeight tr.cachedHeight + 1) tl tr,
    .node hpos hbound hfitPtr hfitH hfitSz rfl hcell hk hv htl htr, rfl, rfl⟩

/-- Every represented map-tree root pointer fits in `w` bits. -/
theorem MapTreeRep.fits {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {l : List (α × β)} {h ptr : ℕ}
    (hm : MapTreeRep w hp mem Rk Rv l h ptr) : Fits w ptr :=
  hm.choose_spec.1.fits

/-- `MapTreeRep` is preserved across append-only prefix frames and monotone key/value
predicates. -/
theorem MapTreeRep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ k p, Rk k p → Rk' k p) (hRv : ∀ v p, Rv v p → Rv' v p)
    {l : List (α × β)} {h ptr : ℕ} (hm : MapTreeRep w hp mem Rk Rv l h ptr) :
    MapTreeRep w hp' mem' Rk' Rv' l h ptr :=
  let ⟨t, ht, hl, hh⟩ := hm
  ⟨t, ht.frame hext hRk hRv, hl, hh⟩

/-- If `Rk` and `Rv` are functional on words, a `MapTreeRep` root pointer in `mem` uniquely
determines both its in-order entry list and its cached height. -/
theorem MapTreeRep.unique {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    (hRk : ∀ a₁ a₂ p, Rk a₁ p → Rk a₂ p → a₁ = a₂)
    (hRv : ∀ b₁ b₂ p, Rv b₁ p → Rv b₂ p → b₁ = b₂) :
    ∀ {l₁ l₂ : List (α × β)} {h₁ h₂ ptr : ℕ},
      MapTreeRep w hp mem Rk Rv l₁ h₁ ptr → MapTreeRep w hp mem Rk Rv l₂ h₂ ptr →
      l₁ = l₂ ∧ h₁ = h₂
  | _, _, _, _, _, ⟨_, ht₁, rfl, rfl⟩, ⟨_, ht₂, rfl, rfl⟩ => by
    obtain rfl := MapAVL.Rep.unique hRk hRv ht₁ ht₂
    exact ⟨rfl, rfl⟩

/-- Single-word arena representation of a typed `CostedIR` value at frontier `hp` in `mem`. -/
@[expose] def ValRep {B : Type} {S : SortInterp B} {w : ℕ} (BRep : BaseRepr S w)
    (hp : ℕ) (mem : ℕ → ℕ) : (t : Ty B) → t.denote S → ℕ → Prop
  | .base b, x, ptr => BRep.Rep b hp mem x ptr
  | .unit, (), ptr => ptr = 0
  | .bool, b, ptr => ptr = if b then 1 else 0
  | .nat, n, ptr => ptr = n ∧ Fits w n
  | .opt _, none, ptr => ptr = 0
  | .opt t, some a, ptr =>
      1 ≤ ptr ∧ ptr + 1 ≤ hp ∧ Fits w ptr ∧
      ∃ aW, (Block.mk ptr 1).Realizes mem ![aW] ∧ ValRep BRep hp mem t a aW
  | .prod t u, (a, b), ptr =>
      1 ≤ ptr ∧ ptr + 2 ≤ hp ∧ Fits w ptr ∧
      ∃ aW bW, (Block.mk ptr 2).Realizes mem ![aW, bW] ∧
        ValRep BRep hp mem t a aW ∧ ValRep BRep hp mem u b bW
  | .sum t _, .inl a, ptr =>
      1 ≤ ptr ∧ ptr + 2 ≤ hp ∧ Fits w ptr ∧
      ∃ aW, (Block.mk ptr 2).Realizes mem ![0, aW] ∧ ValRep BRep hp mem t a aW
  | .sum _ u, .inr b, ptr =>
      1 ≤ ptr ∧ ptr + 2 ≤ hp ∧ Fits w ptr ∧
      ∃ bW, (Block.mk ptr 2).Realizes mem ![1, bW] ∧ ValRep BRep hp mem u b bW
  | .list t, xs, ptr => ListRep w hp mem (ValRep BRep hp mem t) xs ptr
  | .map cap k v, l, ptr =>
      l.length ≤ cap ∧ l.Pairwise (fun a b => a.1 ≠ b.1) ∧
      ∃ h, MapTreeRep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) l h ptr

/-- Every represented `CostedIR` value fits in a `w`-bit word (for any nontrivial width `1 < 2^w`).
-/
theorem ValRep.fits {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {hp : ℕ} {mem : ℕ → ℕ} (hw : Fits w 1) :
    ∀ {t : Ty B} {x : t.denote S} {ptr : ℕ}, ValRep BRep hp mem t x ptr → Fits w ptr
  | .base _, _, _, h => BRep.fits h
  | .unit, (), _, rfl => fits_zero w
  | .bool, true, _, rfl => hw
  | .bool, false, _, rfl => fits_zero w
  | .nat, _, _, ⟨rfl, h⟩ => h
  | .opt _, none, _, rfl => fits_zero w
  | .opt _, some _, _, ⟨_, _, h, _⟩ => h
  | .prod _ _, (_, _), _, ⟨_, _, h, _⟩ => h
  | .sum _ _, .inl _, _, ⟨_, _, h, _⟩ => h
  | .sum _ _, .inr _, _, ⟨_, _, h, _⟩ => h
  | .list _, _, _, h => ListRep.fits h
  | .map _ _ _, _, _, ⟨_, _, _, hm⟩ => hm.fits

/-- Every `ValRep` survives an append-only prefix frame. -/
theorem ValRep.frame {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {hp hp' : ℕ} {mem mem' : ℕ → ℕ} (hext : PrefixFrame hp hp hp' mem mem') :
    ∀ {t : Ty B} {x : t.denote S} {ptr : ℕ},
      ValRep BRep hp mem t x ptr → ValRep BRep hp' mem' t x ptr
  | .base _, _, _, h => BRep.frame hext h
  | .unit, (), _, h => h
  | .bool, _, _, h => h
  | .nat, _, _, h => h
  | .opt _, none, _, h => h
  | .opt _, some _, _, ⟨hpos, hb, hfit, aW, hcell, ha⟩ =>
    ⟨hpos, hb.trans hext.le, hfit, aW, hext.realizes_block hb hcell, ValRep.frame hext ha⟩
  | .prod _ _, (_, _), _, ⟨hpos, hb, hfit, aW, bW, hcell, ha, hbv⟩ =>
    ⟨hpos, hb.trans hext.le, hfit, aW, bW, hext.realizes_block hb hcell,
      ValRep.frame hext ha, ValRep.frame hext hbv⟩
  | .sum _ _, .inl _, _, ⟨hpos, hb, hfit, aW, hcell, ha⟩ =>
    ⟨hpos, hb.trans hext.le, hfit, aW, hext.realizes_block hb hcell, ValRep.frame hext ha⟩
  | .sum _ _, .inr _, _, ⟨hpos, hb, hfit, bW, hcell, hbv⟩ =>
    ⟨hpos, hb.trans hext.le, hfit, bW, hext.realizes_block hb hcell, ValRep.frame hext hbv⟩
  | .list _, _, _, h => ListRep.frame hext (fun _ _ => ValRep.frame hext) h
  | .map _ _ _, _, _, ⟨hcap, hnd, h, hm⟩ =>
    ⟨hcap, hnd, h,
      hm.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext)⟩

/-- Transport `ValRep` across a prefix frame and a pointer equality. -/
theorem ValRep.frame_eq {B : Type} {S : SortInterp B} {w hp hp' ptr₀ ptr₁ : ℕ}
    {mem mem' : ℕ → ℕ} {BRep : BaseRepr S w} {t : Ty B} {a : t.denote S}
    (hext : PrefixFrame hp hp hp' mem mem') (hptr : ptr₁ = ptr₀)
    (ha : ValRep BRep hp mem t a ptr₀) : ValRep BRep hp' mem' t a ptr₁ :=
  hptr ▸ ValRep.frame hext ha

/-- Transport `MapAVL.Rep` across a prefix frame and a pointer equality. -/
theorem MapAVL.Rep.frame_eq {B : Type} {S : SortInterp B} {w hp hp' ptr₀ ptr₁ : ℕ}
    {mem mem' : ℕ → ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {t : MapAVL (k.denote S) (v.denote S)}
    (hext : PrefixFrame hp hp hp' mem mem') (hptr : ptr₁ = ptr₀)
    (ht : MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr₀) :
    MapAVL.Rep w hp' mem' (ValRep BRep hp' mem' k) (ValRep BRep hp' mem' v) t ptr₁ :=
  hptr ▸ ht.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext)

/-- Every `(hp, mem, ptr)` determines at most one represented `CostedIR` value of type `t` (in
particular, `.map` values are uniquely determined in both entries and order), lifting
`BaseRepr.unique` structurally across all types. -/
theorem ValRep.unique {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {hp : ℕ} {mem : ℕ → ℕ} :
    ∀ {t : Ty B} {x₁ x₂ : t.denote S} {ptr : ℕ},
      ValRep BRep hp mem t x₁ ptr → ValRep BRep hp mem t x₂ ptr → x₁ = x₂
  | .base _, _, _, _, h₁, h₂ => BRep.unique h₁ h₂
  | .unit, (), (), _, _, _ => rfl
  | .bool, b₁, b₂, _, h₁, h₂ => by
    cases b₁ <;> cases b₂ <;> simp_all [ValRep]
  | .nat, _, _, _, ⟨h₁, _⟩, ⟨h₂, _⟩ => h₁.symm.trans h₂
  | .opt _, none, none, _, _, _ => rfl
  | .opt _, none, some _, _, rfl, ⟨hpos, _⟩ => by omega
  | .opt _, some _, none, _, ⟨hpos, _⟩, rfl => by omega
  | .opt _, some _, some _, _, ⟨_, _, _, aW₁, hc₁, ha₁⟩, ⟨_, _, _, aW₂, hc₂, ha₂⟩ => by
    have haW : aW₁ = aW₂ := (hc₁ 0).symm.trans (hc₂ 0)
    subst haW; exact congrArg some (ValRep.unique ha₁ ha₂)
  | .prod _ _, (_, _), (_, _), _,
      ⟨_, _, _, aW₁, bW₁, hc₁, ha₁, hb₁⟩, ⟨_, _, _, aW₂, bW₂, hc₂, ha₂, hb₂⟩ => by
    have haW : aW₁ = aW₂ := (hc₁ 0).symm.trans (hc₂ 0)
    have hbW : bW₁ = bW₂ := (hc₁ 1).symm.trans (hc₂ 1)
    subst haW; subst hbW; exact Prod.ext (ValRep.unique ha₁ ha₂) (ValRep.unique hb₁ hb₂)
  | .sum _ _, .inl _, .inl _, _, ⟨_, _, _, aW₁, hc₁, ha₁⟩, ⟨_, _, _, aW₂, hc₂, ha₂⟩ => by
    have haW : aW₁ = aW₂ := (hc₁ 1).symm.trans (hc₂ 1)
    subst haW; exact congrArg Sum.inl (ValRep.unique ha₁ ha₂)
  | .sum _ _, .inl _, .inr _, _, ⟨_, _, _, _, hc₁, _⟩, ⟨_, _, _, _, hc₂, _⟩ => by
    have : (0 : ℕ) = 1 := (hc₁ 0).symm.trans (hc₂ 0); omega
  | .sum _ _, .inr _, .inl _, _, ⟨_, _, _, _, hc₁, _⟩, ⟨_, _, _, _, hc₂, _⟩ => by
    have : (1 : ℕ) = 0 := (hc₁ 0).symm.trans (hc₂ 0); omega
  | .sum _ _, .inr _, .inr _, _, ⟨_, _, _, bW₁, hc₁, hb₁⟩, ⟨_, _, _, bW₂, hc₂, hb₂⟩ => by
    have hbW : bW₁ = bW₂ := (hc₁ 1).symm.trans (hc₂ 1)
    subst hbW; exact congrArg Sum.inr (ValRep.unique hb₁ hb₂)
  | .list _, _, _, _, h₁, h₂ =>
    ListRep.unique (fun _ _ p h₁ h₂ => ValRep.unique (hp := hp) (mem := mem) (ptr := p) h₁ h₂)
      h₁ h₂
  | .map _ _ _, _, _, _, ⟨_, _, _, hm₁⟩, ⟨_, _, _, hm₂⟩ =>
    (MapTreeRep.unique
      (fun _ _ p h₁ h₂ => ValRep.unique (hp := hp) (mem := mem) (ptr := p) h₁ h₂)
      (fun _ _ p h₁ h₂ => ValRep.unique (hp := hp) (mem := mem) (ptr := p) h₁ h₂) hm₁ hm₂).1

/-! ## 3. Certified `O(1)` Constructors and Destructors -/

section Constructors

variable {B : Type} {S : SortInterp B} {w r : ℕ} {BRep : BaseRepr S w}

/-- Allocate `Option.some a` as a 1-word arena cell `[aW]` in `5` exact instructions. -/
theorem ValRep.allocWords_some {t : Ty B} {a : t.denote S} (hp dst cursor one src : Fin r)
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (hsrc_ne : src ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 1))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![src]) x y 5 ∧
      y.regs hp = x.regs hp + 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.opt t) (some a) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![src] x hone_ne (fun i => by fin_cases i; exact hsrc_ne)
      hdst_cur hdst_one hdst_hp hhp_cur hone hfit
  have hcell' : (Block.mk (y.regs dst) 1).Realizes y.mem ![x.regs src] := by
    intro i; fin_cases i; exact hcell 0
  refine ⟨y, hy, hyhp, hext, ⟨hydst ▸ hpos, by omega, hydst ▸ by fits,
    x.regs src, hcell', ValRep.frame hext ha⟩, hyregs⟩

/-- Unpack `Option.some a` from its 1-word cell in `1` exact instruction (`dst ← *ptr`). -/
theorem ValRep.load_some {t : Ty B} {a : t.denote S} {hp : ℕ} (dst ptr : Fin r) (x : Data r)
    (h : ValRep BRep hp x.mem (.opt t) (some a) (x.regs ptr)) :
    Exec (B := .standard) w (ram[ dst ← *ptr ]) x (x.set dst (x.mem (x.regs ptr))) 1 ∧
      ValRep BRep hp x.mem t a (x.mem (x.regs ptr)) := by
  obtain ⟨-, -, -, aW, hcell, ha⟩ := h
  have h0 : x.mem (x.regs ptr) = aW := by simpa [Block.Realizes, Block.read] using hcell 0
  exact ⟨Exec.load, h0 ▸ ha⟩

/-- Allocate a pair `(a, b)` as a 2-word arena cell `[aW, bW]` in `7` exact instructions. -/
theorem ValRep.allocWords_pair {t u : Ty B} {a : t.denote S} {b : u.denote S}
    (hp dst cursor one fst snd : Fin r) (x : Data r)
    (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (hfst_ne : fst ≠ cursor)
    (hsnd_ne : snd ≠ cursor) (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp)
    (hhp_cur : hp ≠ cursor) (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs fst))
    (hb : ValRep BRep (x.regs hp) x.mem u b (x.regs snd)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![fst, snd]) x y 7 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.prod t u) (a, b) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![fst, snd] x hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hone hfit
  have hcell' : (Block.mk (y.regs dst) 2).Realizes y.mem ![x.regs fst, x.regs snd] := by
    intro i; fin_cases i <;> [exact hcell 0; exact hcell 1]
  refine ⟨y, hy, hyhp, hext, ⟨hydst ▸ hpos, by omega, hydst ▸ by fits,
    x.regs fst, x.regs snd, hcell', ValRep.frame hext ha, ValRep.frame hext hb⟩, hyregs⟩

/-- Project the first component of a represented pair in `1` exact instruction (`dst ← *ptr`). -/
theorem ValRep.load_fst {t u : Ty B} {a : t.denote S} {b : u.denote S} {hp : ℕ}
    (dst ptr : Fin r) (x : Data r)
    (h : ValRep BRep hp x.mem (.prod t u) (a, b) (x.regs ptr)) :
    Exec (B := .standard) w (ram[ dst ← *ptr ]) x (x.set dst (x.mem (x.regs ptr))) 1 ∧
      ValRep BRep hp x.mem t a (x.mem (x.regs ptr)) := by
  obtain ⟨-, -, -, aW, _, hcell, ha, _⟩ := h
  have h0 : x.mem (x.regs ptr) = aW := by simpa [Block.Realizes, Block.read] using hcell 0
  exact ⟨Exec.load, h0 ▸ ha⟩

/-- Execute `readAt cursor dst ptr one` in `2` exact instructions when `x.regs one = 1`, returning
the exact word `x.mem (x.regs ptr + 1)` in `dst` with unchanged memory and register frame. -/
theorem readAt_offset1_exec (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs ptr + 1)) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      y.regs dst = x.mem (x.regs ptr + 1) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  have hfit' : Fits w (x.regs ptr + x.regs one) := by simpa only [hone] using hfit
  refine ⟨(x.set cursor (x.regs ptr + x.regs one)).set dst (x.mem (x.regs ptr + x.regs one)),
    readAt_exec hfit', rfl, ?_, fun j hj_dst hj_cur => ?_⟩
  · simp only [Data.set_regs, Function.update_self, hone]
  · simp only [Data.set_regs, Function.update_of_ne hj_dst, Function.update_of_ne hj_cur]

private theorem load_cell_offset1 {t : Ty B} {v : t.denote S} {hp vW : ℕ}
    (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs ptr + 1))
    (h1 : x.mem (x.regs ptr + 1) = vW) (hv : ValRep BRep hp x.mem t v vW) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      ValRep BRep hp y.mem t v (y.regs dst) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hymem, hydst, hyregs⟩ := readAt_offset1_exec dst ptr cursor one x hone hfit
  exact ⟨y, hy, hymem, by rw [hymem, hydst, h1]; exact hv, hyregs⟩

/-- Project the second component of a represented pair in `2` exact instructions
(`Cslib.WordRAM.readAt cursor dst ptr one`). -/
theorem ValRep.load_snd {t u : Ty B} {a : t.denote S} {b : u.denote S} {hp : ℕ}
    (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w hp)
    (h : ValRep BRep hp x.mem (.prod t u) (a, b) (x.regs ptr)) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      ValRep BRep hp y.mem u b (y.regs dst) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨-, hb, -, _, bW, hcell, _, hbv⟩ := h
  exact load_cell_offset1 dst ptr cursor one x hone (by fits)
    (by simpa [Block.Realizes, Block.read] using hcell 1) hbv

/-- Allocate a disjoint sum injection as a 2-word cell `[tag, src]` (`tag = 0` for `inl`, `1` for
`inr`) in `8` exact instructions. -/
@[expose] def allocSum (isRight : Bool) (hp dst tag cursor one src : Fin r) : Code .standard r :=
  ram[ tag ← #(if isRight then 1 else 0); ⟪allocWords hp dst cursor one ![tag, src]⟫ ]

/-- `allocSum` preserves every register outside `{hp, dst, tag, cursor}`. -/
theorem allocSum_preserves (isRight : Bool) (hp dst tag cursor one src : Fin r)
    {j : Fin r} (hj_hp : j ≠ hp) (hj_dst : j ≠ dst) (hj_tag : j ≠ tag) (hj_cur : j ≠ cursor) :
    (allocSum isRight hp dst tag cursor one src).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, hj_tag.symm],
    allocWords_preserves hp dst cursor one ![tag, src] hj_hp hj_dst hj_cur⟩

/-- `allocSum` never reads the physical word width `w`. -/
theorem allocSum_not_readsWidth (isRight : Bool) (hp dst tag cursor one src : Fin r) :
    ¬(allocSum isRight hp dst tag cursor one src).ReadsWidth := by
  simp [allocSum, Code.ReadsWidth, Op.ReadsWidth, allocWords_not_readsWidth]

/-- `allocSum` is deterministic (`rand`-free). -/
theorem allocSum_isRandFree (isRight : Bool) (hp dst tag cursor one src : Fin r) :
    (allocSum isRight hp dst tag cursor one src).IsRandFree :=
  ⟨trivial, allocWords_isRandFree hp dst cursor one ![tag, src]⟩

/-- Execute `allocSum isRight` in `8` exact instructions, allocating the 2-word tagged cell
`[if isRight then 1 else 0, x.regs src]` at `hp`, advancing `hp` by `2`, establishing `PrefixFrame`,
and preserving every register outside `{hp, dst, tag, cursor}`. -/
theorem allocSum_exec (isRight : Bool) (hp dst tag cursor one src : Fin r)
    (x : Data r) (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor) (hsrc_cur : src ≠ cursor)
    (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (htag_fit : Fits w (if isRight then 1 else 0))
    (hfit : Fits w (x.regs hp + 2)) :
    ∃ y, Exec w (allocSum isRight hp dst tag cursor one src) x y 8 ∧
      y.regs dst = x.regs hp ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      (Block.mk (y.regs dst) 2).Realizes y.mem ![if isRight then 1 else 0, x.regs src] ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j := by
  set tval := if isRight then 1 else 0
  set x₁ := x.set tag tval
  have he1 : Exec (B := .standard) w (.op (.const tag tval)) x x₁ 1 := Exec.const htag_fit
  have hx₁hp : x₁.regs hp = x.regs hp := by update_simp [x₁, Data.set_regs]
  have hx₁one : x₁.regs one = 1 :=
    (by update_simp [x₁, Data.set_regs] : x₁.regs one = _).trans hone
  have hx₁src : x₁.regs src = x.regs src := by update_simp [x₁, Data.set_regs]
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![tag, src] x₁ hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hx₁one
      (hx₁hp ▸ hfit)
  have hcell' : (Block.mk (y.regs dst) 2).Realizes y.mem ![tval, x.regs src] := by
    intro i; fin_cases i
    · simpa [x₁, Block.Realizes, Block.read] using hcell 0
    · simpa [hx₁src, Block.Realizes, Block.read] using hcell 1
  refine ⟨y, he1.seq hy, hydst.trans hx₁hp, hyhp.trans (by rw [hx₁hp]), hx₁hp ▸ hext, hcell',
    fun j hj_hp hj_dst hj_tag hj_cur => ?_⟩
  rw [hyregs j hj_hp hj_dst hj_cur]
  simp [x₁, Function.update_of_ne hj_tag]

/-- Allocate `Sum.inl a` as a 2-word cell `[0, aW]` in `8` exact instructions. -/
theorem ValRep.allocSum_inl {t u : Ty B} {a : t.denote S} (hp dst tag cursor one src : Fin r)
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor)
    (hsrc_cur : src ≠ cursor) (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src)) :
    ∃ y, Exec w (allocSum false hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.sum t u) (.inl a) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, hext, hcell, hyregs⟩ :=
    allocSum_exec false hp dst tag cursor one src x hone_ne htag_cur hsrc_cur htag_one htag_hp
      htag_src hdst_cur hdst_one hdst_hp hhp_cur hone (fits_zero w) hfit
  exact ⟨y, hy, hyhp, hext, ⟨hydst ▸ hpos, by omega, hydst ▸ by fits,
    x.regs src, hcell, ValRep.frame hext ha⟩, hyregs⟩

/-- Allocate `Sum.inr b` as a 2-word cell `[1, bW]` in `8` exact instructions. -/
theorem ValRep.allocSum_inr {t u : Ty B} {b : u.denote S} (hp dst tag cursor one src : Fin r)
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor)
    (hsrc_cur : src ≠ cursor) (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (hb : ValRep BRep (x.regs hp) x.mem u b (x.regs src)) :
    ∃ y, Exec w (allocSum true hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.sum t u) (.inr b) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, hext, hcell, hyregs⟩ :=
    allocSum_exec true hp dst tag cursor one src x hone_ne htag_cur hsrc_cur htag_one htag_hp
      htag_src hdst_cur hdst_one hdst_hp hhp_cur hone (show Fits w 1 by fits) hfit
  exact ⟨y, hy, hyhp, hext, ⟨hydst ▸ hpos, by omega, hydst ▸ by fits,
    x.regs src, hcell, ValRep.frame hext hb⟩, hyregs⟩

/-- Read the discriminant tag (`0` for `inl`, `1` for `inr`) of a represented sum in `1` exact
instruction (`dst ← *ptr`). -/
theorem ValRep.load_sum_tag {t u : Ty B} {s : t.denote S ⊕ u.denote S} {hp : ℕ}
    (dst ptr : Fin r) (x : Data r)
    (h : ValRep BRep hp x.mem (.sum t u) s (x.regs ptr)) :
    Exec (B := .standard) w (ram[ dst ← *ptr ]) x (x.set dst (x.mem (x.regs ptr))) 1 ∧
      x.mem (x.regs ptr) = if s.isRight then 1 else 0 := by
  cases s with
  | inl a =>
    obtain ⟨-, -, -, _, hcell, _⟩ := h
    have h0 : x.mem (x.regs ptr) = 0 := by simpa [Block.Realizes, Block.read] using hcell 0
    exact ⟨Exec.load, h0⟩
  | inr b =>
    obtain ⟨-, -, -, _, hcell, _⟩ := h
    have h0 : x.mem (x.regs ptr) = 1 := by simpa [Block.Realizes, Block.read] using hcell 0
    exact ⟨Exec.load, h0⟩

/-- Load the payload of `Sum.inl a` in `2` exact instructions
(`Cslib.WordRAM.readAt cursor dst ptr one`). -/
theorem ValRep.load_sum_inl {t u : Ty B} {a : t.denote S} {hp : ℕ}
    (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w hp)
    (h : ValRep BRep hp x.mem (.sum t u) (.inl a) (x.regs ptr)) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      ValRep BRep hp y.mem t a (y.regs dst) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨-, hb, -, aW, hcell, ha⟩ := h
  exact load_cell_offset1 dst ptr cursor one x hone (by fits)
    (by simpa [Block.Realizes, Block.read] using hcell 1) ha

/-- Load the payload of `Sum.inr b` in `2` exact instructions
(`Cslib.WordRAM.readAt cursor dst ptr one`). -/
theorem ValRep.load_sum_inr {t u : Ty B} {b : u.denote S} {hp : ℕ}
    (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w hp)
    (h : ValRep BRep hp x.mem (.sum t u) (.inr b) (x.regs ptr)) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      ValRep BRep hp y.mem u b (y.regs dst) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨-, hb, -, bW, hcell, hbv⟩ := h
  exact load_cell_offset1 dst ptr cursor one x hone (by fits)
    (by simpa [Block.Realizes, Block.read] using hcell 1) hbv

private theorem readNullable_of_pos_spec (dst ptr cursor zero : Fin r) (offset val : ℕ) (x : Data r)
    (hptr_cur : ptr ≠ cursor) (hzero : x.regs zero = 0)
    (hnil : x.regs ptr = 0 → val = 0)
    (hpos : x.regs ptr ≠ 0 → x.mem (x.regs ptr + offset) = val ∧ Fits w (x.regs ptr + offset)) :
    ∃ y, ExecWithin w (readNullableField dst ptr cursor zero offset) x y 5 ∧
      y.regs dst = val ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hymem, hyregs⟩ :=
    readNullableField_execWithin dst ptr cursor zero offset x hptr_cur hzero
      (fun hne => (hpos hne).2)
  refine ⟨y, hy, ?_, hymem, hyregs⟩
  by_cases hp : x.regs ptr = 0
  · simp [hydst, hp, hnil hp]
  · simp [hydst, hp, (hpos hp).1]

/-- **`O(1)` list length routine.** Reads the cached length field (offset `2`) of a `ListRep` cell,
returning `0` on `nil`, in at most `5` instructions. -/
abbrev listLen (dst ptr cursor zero : Fin r) : Code .standard r :=
  readNullableField dst ptr cursor zero 2

/-- **`O(1)` list length.** Reads the cached length of any represented list in at most `5`
instructions (`listLen`). -/
theorem ValRep.listLen_execWithin {t : Ty B} {xs : List (t.denote S)} {hp : ℕ}
    (dst ptr cursor zero : Fin r) (x : Data r) (hptr_cur : ptr ≠ cursor)
    (hzero : x.regs zero = 0) (hfit : Fits w hp)
    (h : ValRep BRep hp x.mem (.list t) xs (x.regs ptr)) :
    ∃ y, ExecWithin w (listLen dst ptr cursor zero) x y 5 ∧
      y.regs dst = xs.length ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j :=
  readNullable_of_pos_spec dst ptr cursor zero 2 xs.length x hptr_cur hzero
    (fun hp0 => by cases hp0 ▸ h with | nil => rfl | cons hpos _ _ _ _ _ _ => omega)
    (fun hne => by
      generalize x.regs ptr = p at h hne ⊢
      cases h with
      | nil => exact absurd rfl hne
      | cons _ hb _ _ hcell _ _ => exact ⟨(hcell 2 : x.mem (p + 2) = _ + 1), by fits⟩)

/-- **`O(1)` list cons.** Reads the cached tail length via `listLen`, adds `1`, and bump-allocates
the 3-word cell `[hd, tl, len]` via `allocWords` (at most `15` instructions). -/
@[expose] def allocCons (hp dst len cursor zero one hd tl : Fin r) : Code .standard r :=
  ram[ ⟪listLen len tl cursor zero⟫; len ← len + one;
       ⟪allocWords hp dst cursor one ![hd, tl, len]⟫ ]

/-- `allocCons` preserves every register outside `{hp, dst, len, cursor}`. -/
theorem allocCons_preserves (hp dst len cursor zero one hd tl : Fin r)
    {j : Fin r} (hj_hp : j ≠ hp) (hj_dst : j ≠ dst) (hj_len : j ≠ len) (hj_cur : j ≠ cursor) :
    (allocCons hp dst len cursor zero one hd tl).Preserves j :=
  ⟨readNullableField_preserves len tl cursor zero 2 hj_len hj_cur,
    by simp [Code.Preserves, Op.dest, Op.bin, hj_len.symm],
    allocWords_preserves hp dst cursor one ![hd, tl, len] hj_hp hj_dst hj_cur⟩

/-- `allocCons` never reads the physical word width `w`. -/
theorem allocCons_not_readsWidth (hp dst len cursor zero one hd tl : Fin r) :
    ¬(allocCons hp dst len cursor zero one hd tl).ReadsWidth := by
  simp [allocCons, listLen, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    readNullableField_not_readsWidth, allocWords_not_readsWidth]

/-- `allocCons` is deterministic (`rand`-free). -/
theorem allocCons_isRandFree (hp dst len cursor zero one hd tl : Fin r) :
    (allocCons hp dst len cursor zero one hd tl).IsRandFree :=
  ⟨readNullableField_isRandFree len tl cursor zero 2, trivial,
    allocWords_isRandFree hp dst cursor one ![hd, tl, len]⟩

/-- Execute `allocCons` within `15` instructions, allocating a 3-word `[hd, tl, xs.length + 1]`
cell at `hp`, advancing `hp` by `3`, extending the arena, and exposing the allocated head and tail
cell readbacks `y.mem (y.regs dst) = x.regs hd` and `y.mem (y.regs dst + 1) = x.regs tl`. -/
theorem ValRep.allocCons_execWithin {t : Ty B} {a : t.denote S} {xs : List (t.denote S)}
    (hp dst len cursor zero one hd tl : Fin r) (x : Data r)
    (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (hone_len : one ≠ len)
    (hhp_cur : hp ≠ cursor) (hhp_len : hp ≠ len) (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one)
    (hdst_hp : dst ≠ hp) (hhd_cur : hd ≠ cursor) (hhd_len : hd ≠ len) (htl_cur : tl ≠ cursor)
    (htl_len : tl ≠ len) (hlen_cur : len ≠ cursor)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hfitHp : Fits w (x.regs hp + 3)) (hfitLen : Fits w (xs.length + 1))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs hd))
    (hxs : ValRep BRep (x.regs hp) x.mem (.list t) xs (x.regs tl)) :
    ∃ y, ExecWithin w (allocCons hp dst len cursor zero one hd tl) x y 15 ∧
      y.regs hp = x.regs hp + 3 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) (a :: xs) (y.regs dst) ∧
      y.mem (y.regs dst) = x.regs hd ∧
      y.mem (y.regs dst + 1) = x.regs tl ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ len → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y₁, hy₁, hy₁len, hy₁mem, hy₁regs⟩ :=
    ValRep.listLen_execWithin len tl cursor zero x htl_cur hzero (by fits) hxs
  have hy₁one : y₁.regs one = 1 := by rw [hy₁regs one hone_len hone_ne, hone]
  have hadd : Fits w (BinOp.add.eval (y₁.regs len) (y₁.regs one)) := by
    simpa only [BinOp.eval, hy₁len, hy₁one] using hfitLen
  set y₂ := y₁.set len (BinOp.add.eval (y₁.regs len) (y₁.regs one))
  have hy₂r : ∀ j, j ≠ len → y₂.regs j = y₁.regs j := fun j hj => by update_simp [y₂, Data.set_regs]
  have hy₂hp : y₂.regs hp = x.regs hp := (hy₂r hp hhp_len).trans (hy₁regs hp hhp_len hhp_cur)
  have hy₂one : y₂.regs one = 1 := (hy₂r one hone_len).trans hy₁one
  have hy₂hd : y₂.regs hd = x.regs hd := (hy₂r hd hhd_len).trans (hy₁regs hd hhd_len hhd_cur)
  have hy₂tl : y₂.regs tl = x.regs tl := (hy₂r tl htl_len).trans (hy₁regs tl htl_len htl_cur)
  have hy₂len : y₂.regs len = xs.length + 1 := by simp [y₂, BinOp.eval, hy₁len, hy₁one]
  obtain ⟨y₃, hy₃, hy₃dst, hy₃hp, -, hext, hcell, hy₃regs⟩ :=
    allocWords_exec hp dst cursor one ![hd, tl, len] y₂ hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hy₂one
      (hy₂hp ▸ hfitHp)
  have hcell' : (Block.mk (y₃.regs dst) 3).Realizes y₃.mem
      ![x.regs hd, x.regs tl, xs.length + 1] := by
    intro i; fin_cases i
    · simpa [hy₂hd, Block.Realizes, Block.read] using hcell 0
    · simpa [hy₂tl, Block.Realizes, Block.read] using hcell 1
    · simpa [hy₂len, Block.Realizes, Block.read] using hcell 2
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (y₃.regs hp) x.mem y₃.mem := by
    simpa only [hy₂hp, y₂, Data.set_mem, hy₁mem] using hext
  refine ⟨y₃, hy₁.seq ((Exec.bin (f := .add) (d := len) hadd).within.seq hy₃.within),
    hy₃hp.trans (by rw [hy₂hp]), hext',
    .cons (by omega) (by omega) (by rw [hy₃dst, hy₂hp]; fits) hfitLen
      hcell' (ValRep.frame hext' ha) (ValRep.frame hext' hxs),
    by simpa [Block.Realizes, Block.read] using hcell' 0,
    by simpa [Block.Realizes, Block.read] using hcell' 1,
    fun j hj_hp hj_dst hj_len hj_cur => ?_⟩
  rw [hy₃regs j hj_hp hj_dst hj_cur]
  simp [y₂, Function.update_of_ne hj_len, hy₁regs j hj_len hj_cur]

/-- Load the head of a nonempty represented list in `1` exact instruction (`dst ← *ptr`). -/
theorem ValRep.load_head {t : Ty B} {a : t.denote S} {xs : List (t.denote S)} {hp : ℕ}
    (dst ptr : Fin r) (x : Data r)
    (h : ValRep BRep hp x.mem (.list t) (a :: xs) (x.regs ptr)) :
    Exec (B := .standard) w (ram[ dst ← *ptr ]) x (x.set dst (x.mem (x.regs ptr))) 1 ∧
      ValRep BRep hp x.mem t a (x.mem (x.regs ptr)) := by
  cases h with
  | cons _ _ _ _ hcell ha _ =>
    have h0 := hcell 0
    simp only [Block.read, Fin.val_zero, Nat.add_zero, Matrix.cons_val_zero] at h0
    exact ⟨Exec.load, h0 ▸ ha⟩

/-- Load the tail pointer of a nonempty represented list in `2` exact instructions
(`Cslib.WordRAM.readAt cursor dst ptr one`). -/
theorem ValRep.load_tail {t : Ty B} {a : t.denote S} {xs : List (t.denote S)} {hp : ℕ}
    (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w hp)
    (h : ValRep BRep hp x.mem (.list t) (a :: xs) (x.regs ptr)) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      ValRep BRep hp y.mem (.list t) xs (y.regs dst) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  cases h with
  | cons _ hb _ _ hcell _ htl =>
    have h1 := hcell 1
    simp only [Block.read, Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact load_cell_offset1 dst ptr cursor one x hone (by fits) h1 htl

/-! ## 4. Certified `O(1)` 6-Word Map-Tree Node Operations -/

/-- Allocate a 6-word persistent `MapAVL` node `[key, val, left, right, height, size]` in `15`
exact instructions (`allocWords`). -/
theorem MapAVL.Rep.allocWords_node {k v : Ty B} {kVal : k.denote S} {vVal : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)}
    (hp dst cursor one kReg vReg lReg rReg hReg szReg : Fin r) (x : Data r)
    (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor)
    (hk_cur : kReg ≠ cursor) (hv_cur : vReg ≠ cursor) (hl_cur : lReg ≠ cursor)
    (hr_cur : rReg ≠ cursor) (hh_cur : hReg ≠ cursor) (hsz_cur : szReg ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfitHp : Fits w (x.regs hp + 6))
    (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hhReg : x.regs hReg = max l.cachedHeight rT.cachedHeight + 1)
    (hszReg : x.regs szReg = l.numNodes + 1 + rT.numNodes)
    (hk : ValRep BRep (x.regs hp) x.mem k kVal (x.regs kReg))
    (hv : ValRep BRep (x.regs hp) x.mem v vVal (x.regs vReg))
    (hl : MapAVL.Rep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) l (x.regs lReg))
    (hr : MapAVL.Rep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) rT (x.regs rReg)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![kReg, vReg, lReg, rReg, hReg, szReg]) x y 15 ∧
      y.regs hp = x.regs hp + 6 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      MapAVL.Rep w (y.regs hp) y.mem (ValRep BRep (y.regs hp) y.mem k)
        (ValRep BRep (y.regs hp) y.mem v)
        (.node (kVal, vVal) (max l.cachedHeight rT.cachedHeight + 1) l rT) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![kReg, vReg, lReg, rReg, hReg, szReg] x hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hone hfitHp
  have hcell' : (Block.mk (y.regs dst) 6).Realizes y.mem
      ![x.regs kReg, x.regs vReg, x.regs lReg, x.regs rReg,
        max l.cachedHeight rT.cachedHeight + 1, l.numNodes + 1 + rT.numNodes] := by
    intro i; fin_cases i
    · exact hcell 0
    · exact hcell 1
    · exact hcell 2
    · exact hcell 3
    · simpa [hhReg, Block.Realizes, Block.read] using hcell 4
    · simpa [hszReg, Block.Realizes, Block.read] using hcell 5
  have hlN := AVLTree.height_le_numNodes hl.heightConsistent
  have hrN := AVLTree.height_le_numNodes hr.heightConsistent
  have hfitH : Fits w (max l.cachedHeight rT.cachedHeight + 1) := by fits
  exact ⟨y, hy, hyhp, hext,
    .node (hydst ▸ hpos) (by omega) (hydst ▸ by fits) hfitH hfitSz rfl hcell'
      (ValRep.frame hext hk) (ValRep.frame hext hv)
      (hl.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext))
      (hr.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext)),
    hyregs⟩

/-- Allocate a 6-word persistent map-tree node `[key, val, left, right, height, size]` in `15`
exact instructions (`allocWords`). -/
theorem MapTreeRep.allocWords_node {k v : Ty B} {kVal : k.denote S} {vVal : v.denote S}
    {l rL : List (k.denote S × v.denote S)} {hl hr : ℕ}
    (hp dst cursor one kReg vReg lReg rReg hReg szReg : Fin r) (x : Data r)
    (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor)
    (hk_cur : kReg ≠ cursor) (hv_cur : vReg ≠ cursor) (hl_cur : lReg ≠ cursor)
    (hr_cur : rReg ≠ cursor) (hh_cur : hReg ≠ cursor) (hsz_cur : szReg ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfitHp : Fits w (x.regs hp + 6))
    (hfitH : Fits w (max hl hr + 1)) (hfitSz : Fits w (l.length + 1 + rL.length))
    (hhReg : x.regs hReg = max hl hr + 1) (hszReg : x.regs szReg = l.length + 1 + rL.length)
    (hk : ValRep BRep (x.regs hp) x.mem k kVal (x.regs kReg))
    (hv : ValRep BRep (x.regs hp) x.mem v vVal (x.regs vReg))
    (hlRep : MapTreeRep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) l hl (x.regs lReg))
    (hrRep : MapTreeRep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) rL hr (x.regs rReg)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![kReg, vReg, lReg, rReg, hReg, szReg]) x y 15 ∧
      y.regs hp = x.regs hp + 6 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      MapTreeRep w (y.regs hp) y.mem (ValRep BRep (y.regs hp) y.mem k)
        (ValRep BRep (y.regs hp) y.mem v) (l ++ (kVal, vVal) :: rL) (max hl hr + 1) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  rcases hlRep with ⟨tl, htl, rfl, rfl⟩
  rcases hrRep with ⟨tr, htr, rfl, rfl⟩
  rw [← MapAVL.numNodes_eq_length_toList tl, ← MapAVL.numNodes_eq_length_toList tr]
    at hfitSz hszReg
  obtain ⟨y, hy, hyhp, hext, hrep, hyregs⟩ := MapAVL.Rep.allocWords_node hp dst cursor one kReg
    vReg lReg rReg hReg szReg x hpos hone_ne hk_cur hv_cur hl_cur hr_cur hh_cur hsz_cur hdst_cur
    hdst_one hdst_hp hhp_cur hone hfitHp hfitSz hhReg hszReg hk hv htl htr
  exact ⟨y, hy, hyhp, hext, ⟨_, hrep, rfl, rfl⟩, hyregs⟩

private theorem MapTreeRep.read_cached_field {α β : Type} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    {l : List (α × β)} {h hp : ℕ} (dst ptr cursor zero : Fin r) (offset val : ℕ)
    (hoff : offset < 6) (x : Data r) (hptr_cur : ptr ≠ cursor) (hzero : x.regs zero = 0)
    (hfit : Fits w hp) (hm : MapTreeRep w hp x.mem Rk Rv l h (x.regs ptr))
    (hnil : l = [] → h = 0 → val = 0)
    (hnode : ∀ {k v l₁ r₁ p kW vW lPtr rPtr hl hr},
      l = l₁ ++ (k, v) :: r₁ → h = max hl hr + 1 →
      (Block.mk p 6).Realizes x.mem
        ![kW, vW, lPtr, rPtr, max hl hr + 1, l₁.length + 1 + r₁.length] →
      x.mem (p + offset) = val) :
    ∃ y, ExecWithin w (readNullableField dst ptr cursor zero offset) x y 5 ∧
      y.regs dst = val ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j :=
  readNullable_of_pos_spec dst ptr cursor zero offset val x hptr_cur hzero
    (fun hp0 => by
      rcases hp0 ▸ hm with ⟨t, hm, hlist, hh⟩
      cases hm with
      | nil => exact hnil (by simp [← hlist]) (by simp [← hh])
      | node hpos _ _ _ _ _ _ _ _ _ _ => omega)
    (fun hne => by
      rcases hm with ⟨t, hm, rfl, rfl⟩
      generalize x.regs ptr = p at hm hne ⊢
      cases hm with
      | nil => exact absurd rfl hne
      | node _ hb _ _ _ hhh hcell _ _ _ _ =>
        exact ⟨hnode rfl hhh (by simpa only [hhh, MapAVL.numNodes_eq_length_toList] using hcell),
          by fits⟩)

/-- **`O(1)` cached map-tree height routine.** Reads the height field (offset `4`) of a
`MapTreeRep` node, returning `0` on `nil`, in at most `5` instructions. -/
abbrev mapTreeHeight (dst ptr cursor zero : Fin r) : Code .standard r :=
  readNullableField dst ptr cursor zero 4

/-- Read the cached subtree height of a `MapTreeRep` root in at most `5` instructions
(`mapTreeHeight`). -/
theorem MapTreeRep.height_execWithin {α β : Type} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    {l : List (α × β)} {h hp : ℕ} (dst ptr cursor zero : Fin r) (x : Data r)
    (hptr_cur : ptr ≠ cursor) (hzero : x.regs zero = 0)
    (hfit : Fits w hp) (hm : MapTreeRep w hp x.mem Rk Rv l h (x.regs ptr)) :
    ∃ y, ExecWithin w (mapTreeHeight dst ptr cursor zero) x y 5 ∧
      y.regs dst = h ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j :=
  hm.read_cached_field dst ptr cursor zero 4 h (by omega) x hptr_cur hzero hfit
    (fun _ hh => hh) (fun _ hh hcell => hh ▸ (hcell 4 : x.mem (_ + 4) = max _ _ + 1))

/-- **`O(1)` cached map-tree size routine.** Reads the entry-count field (offset `5`) of a
`MapTreeRep` node, returning `0` on `nil`, in at most `5` instructions. -/
abbrev mapTreeSize (dst ptr cursor zero : Fin r) : Code .standard r :=
  readNullableField dst ptr cursor zero 5

/-- Read the cached entry count of a `MapTreeRep` root in at most `5` instructions
(`mapTreeSize`). -/
theorem MapTreeRep.size_execWithin {α β : Type} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    {l : List (α × β)} {h hp : ℕ} (dst ptr cursor zero : Fin r) (x : Data r)
    (hptr_cur : ptr ≠ cursor) (hzero : x.regs zero = 0)
    (hfit : Fits w hp) (hm : MapTreeRep w hp x.mem Rk Rv l h (x.regs ptr)) :
    ∃ y, ExecWithin w (mapTreeSize dst ptr cursor zero) x y 5 ∧
      y.regs dst = l.length ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j :=
  hm.read_cached_field dst ptr cursor zero 5 l.length (by omega) x hptr_cur hzero hfit
    (fun hl _ => by simp [hl])
    (fun hl _ hcell => by
      have h5 : x.mem (_ + 5) = _ + 1 + _ := hcell 5
      rw [h5, hl, List.length_append, List.length_cons]; omega)

/-- **`O(1)` map size.** Reads the entry count `l.length` of any represented map in at most `5`
instructions (`mapTreeSize`). -/
theorem ValRep.mapSize_execWithin {cap : ℕ} {k v : Ty B} {l : List (k.denote S × v.denote S)}
    {hp : ℕ} (dst ptr cursor zero : Fin r) (x : Data r) (hptr_cur : ptr ≠ cursor)
    (hzero : x.regs zero = 0) (hfit : Fits w hp)
    (h : ValRep BRep hp x.mem (.map cap k v) l (x.regs ptr)) :
    ∃ y, ExecWithin w (mapTreeSize dst ptr cursor zero) x y 5 ∧
      y.regs dst = l.length ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨-, -, _, hm⟩ := h
  exact hm.size_execWithin dst ptr cursor zero x hptr_cur hzero hfit

end Constructors

/-! ## 5. Certified Atomic Operation Realization (`OpsRealization`) -/

/-- Certified Word-RAM realization of an atomic operation signature `O : OpSig B` under
`OI : OpsInterp S O` and word-functional base representation `BRep : BaseRepr S w`. Each operation
`o : O.Op` compiles to a deterministic, width-independent routine `code o` whose `exec` certificate
is required for every admissible represented input `a` fitting at `W` with `W + O.widthDelta o ≤ w`
and sufficient arena headroom, executing within `timeFactor * (O.cost o + 1)` instructions and
allocating at most `spaceFactor * (O.cost o + 1)` arena words.

**Register framing convention:** `exec` omits an explicit caller-register frame clause because
`code o` owns its private register bank `Fin r`; callers embed a realization into a larger machine
register file via `OpsRealization.rename` along an injective map `f : Fin r → Fin r'`, and obtain
preservation of every register outside `Set.range f` directly from
`Cslib.WordRAM.Code.preserves_rename_of_forall_ne`. -/
structure OpsRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {w : ℕ} (BRep : BaseRepr S w) (r : ℕ) where
  /-- Register holding the input argument word. -/
  argReg : Fin r
  /-- Register receiving the output result word. -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Linear instruction-count multiplier per unit of `O.cost o + 1`. -/
  timeFactor : ℕ
  /-- Linear arena-word multiplier per unit of `O.cost o + 1`. -/
  spaceFactor : ℕ
  /-- Compiled Word-RAM routine for each atomic operation tag. -/
  code : O.Op → Code .standard r
  /-- Every routine is deterministic (`rand`-free). -/
  isRandFree : ∀ o, (code o).IsRandFree
  /-- Every routine is independent of the physical word width `w`. -/
  not_readsWidth : ∀ o, ¬(code o).ReadsWidth
  /-- Every routine preserves the constant-1 register `oneReg`. -/
  preserves_one : ∀ o, (code o).Preserves oneReg
  /-- Execution certificate required for every admissible represented input of `o`, establishing
  correctness, instruction bound, prefix frame, and arena-word bound. -/
  exec : ∀ (o : O.Op) (x : Data r) (a : (O.dom o).denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    (O.dom o).Fits S W a →
    W + O.widthDelta o ≤ w →
    ValRep BRep (x.regs hpReg) x.mem (O.dom o) a (x.regs argReg) →
    Fits w (x.regs hpReg + spaceFactor * (O.cost o + 1)) →
    ∃ y,
      ExecWithin w (code o) x y (timeFactor * (O.cost o + 1)) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * (O.cost o + 1) ∧
      ValRep BRep (y.regs hpReg) y.mem (O.cod o) (OI.eval o a) (y.regs resReg)

/-- Embed an atomic-operation realization into a larger register file along an injective register
map `f : Fin r → Fin r'`. Every caller register outside `Set.range f` is automatically preserved
via `Cslib.WordRAM.Code.preserves_rename_of_forall_ne`. -/
@[expose] def OpsRealization.rename {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w r r' : ℕ} {BRep : BaseRepr S w}
    (R : OpsRealization OI BRep r) (f : Fin r → Fin r') (hf : f.Injective) :
    OpsRealization OI BRep r' where
  argReg := f R.argReg
  resReg := f R.resReg
  hpReg := f R.hpReg
  oneReg := f R.oneReg
  timeFactor := R.timeFactor
  spaceFactor := R.spaceFactor
  code o := (R.code o).rename f
  isRandFree o := by exact Code.isRandFree_rename f (R.isRandFree o)
  not_readsWidth o := by exact mt (Code.readsWidth_rename f (R.code o)).mp (R.not_readsWidth o)
  preserves_one o := Code.preserves_rename hf (R.preserves_one o)
  exec o x a W hpos hone haFits hW haRep hSpace := by
    obtain ⟨y, hy, hext, hsp, hres⟩ :=
      R.exec o (x.comap f) a W hpos hone haFits hW haRep hSpace
    refine ⟨y.extend f x, hy.rename hf, ?_, ?_, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl,
        Data.extend_regs_of_eq hf y x R.resReg (f R.resReg) rfl, Data.extend_mem] using hres

end Cslib.Computability.CostedIR
