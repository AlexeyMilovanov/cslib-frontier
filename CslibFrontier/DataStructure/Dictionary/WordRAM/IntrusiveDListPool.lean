/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Intrusive Doubly-Linked List Pool on Word-RAM

This module implements a fixed-capacity pool of doubly-linked lists (`IntrusiveDListPool`) stored
in bit-packed Word-RAM arrays using 1-based sentinel pointers (`0` represents null, `z + 1`
represents node `z < cap`), with bump-plus-freelist node allocation and O(1) push-front,
pop-front, and arbitrary-node unlink operations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.PoolInv`: invariant of the
  bump-allocated plus intrusive-freelist node pool.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListChain`: invariant of a single
  1-based doubly-linked list over `prev`/`next` pointer maps.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListPoolConfig`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListPoolEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListPoolRep`: configuration,
  well-formedness environment, and representation invariant of the intrusive doubly-linked pool.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.walkFreeLinks`: pure bounded
  walk along an intrusive free list.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.hasQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.isEmptyProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.allocPushFrontProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.popFrontProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.removeProg`: `Memory.Prog`
  operations with defensive bounds guards.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.FreeChain.walkFreeLinks_iff_le_length`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.PoolInv.hasQuotaOf_iff`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.PoolInv.hasQuota_iff`: exact
  `q`-step and unit (`q = 1`) free-list quota characterizations under `PoolInv`.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.PoolInv.alloc`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.PoolInv.free`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListChain.push_head`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListChain.pop_head`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.DListChain.unlink`: pure freelist
  and doubly-linked list transition lemmas.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.framedTriple_hasQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.framedTriple_isEmptyProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.framedTriple_allocPushFrontProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.framedTriple_popFrontProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.framedTriple_removeProg`: framed
  correctness-and-cost specifications.
* `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.realizes_hasQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.realizes_isEmptyProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.realizes_allocPushFrontProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.realizes_popFrontProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool.realizes_removeProg`: uniform
  parameter-free `Realizes .exact` certificates with zero local work.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: Disjoint Memory Regions -/

/-- Union of half-open word intervals `[lo, hi)` for a finite family of memory regions. -/
@[expose] def regionsFootprint {n : ℕ} (R : Fin n → ℕ × ℕ) : Set ℕ :=
  ⋃ i, Set.Ico (R i).1 (R i).2

/-- Every region in `R` lies below `s.frontier`. -/
@[expose] def RegionsAllocated {n : ℕ} (R : Fin n → ℕ × ℕ) (s : Memory.State) : Prop :=
  ∀ i, (R i).2 ≤ s.frontier

/-- Distinct regions in `R` are pairwise disjoint half-open intervals. -/
@[expose] def RegionsDisjoint {n : ℕ} (R : Fin n → ℕ × ℕ) : Prop :=
  ∀ i j, i ≠ j → DisjointIntervals (R i).1 (R i).2 (R j).1 (R j).2

/-- The upper endpoint of every region in `R` fits in `w` bits. -/
@[expose] def RegionsFit (w : ℕ) {n : ℕ} (R : Fin n → ℕ × ℕ) : Prop :=
  ∀ i, Fits w (R i).2

theorem region_subset_regionsFootprint {n : ℕ} (R : Fin n → ℕ × ℕ) (i : Fin n) :
    Set.Ico (R i).1 (R i).2 ⊆ regionsFootprint R :=
  Set.subset_iUnion (fun j => Set.Ico (R j).1 (R j).2) i

theorem RegionsAllocated.mono {n : ℕ} {R : Fin n → ℕ × ℕ} {s t : Memory.State}
    (ha : RegionsAllocated R s) (hfr : s.frontier ≤ t.frontier) :
    RegionsAllocated R t :=
  fun i => (ha i).trans hfr

theorem RegionsDisjoint.abutting {n : ℕ} (R : Fin n → ℕ × ℕ)
    (hstep : ∀ i j : Fin n, i.val < j.val → (R i).2 ≤ (R j).1) :
    RegionsDisjoint R := by
  intro i j hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact Or.inl (hstep i j hlt)
  · exact Or.inr (hstep j i hlt)

private theorem region_word_ne {n a₁ a₂ : ℕ} {R : Fin n → ℕ × ℕ} {i j : Fin n} (hne : i ≠ j)
    (hdisj : RegionsDisjoint R) (hi : R i = (a₁, a₁ + 1)) (hj : R j = (a₂, a₂ + 1)) :
    a₁ ≠ a₂ := by
  have hd := hdisj i j hne
  rw [hi, hj] at hd
  rcases hd with h | h <;> omega

theorem region_word_eq_zero {n a : ℕ} {R : Fin n → ℕ × ℕ} {m : ℕ → ℕ}
    (hz : ∀ x ∈ regionsFootprint R, m x = 0) (i : Fin n) (hi : R i = (a, a + 1)) :
    m a = 0 := by
  refine hz a (region_subset_regionsFootprint R i ?_)
  rw [hi]
  exact ⟨le_rfl, Nat.lt_succ_self _⟩

theorem region_packed_eq_zero {n b o N k w : ℕ} {R : Fin n → ℕ × ℕ} {m : ℕ → ℕ}
    (hw : 0 < w) (hz : ∀ x ∈ regionsFootprint R, m x = 0) (i : Fin n)
    (hi : R i = (b + o, b + o + packedWords N k w)) {idx : ℕ} (hidx : idx < N) :
    readPacked (b + o) k w m idx = 0 := by
  refine readPacked_eq_zero_of_zero_range hw hidx fun _ ha1 ha2 =>
    hz _ (region_subset_regionsFootprint R i ?_)
  rw [hi]
  exact ⟨ha1, ha2⟩

private theorem wellFormed_update {w a v : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : Fits w v) :
    Memory.WellFormed w ⟨Function.update s.mem a v, s.frontier⟩ :=
  ⟨hwf.frontier_fits, fun x => by
    rcases eq_or_ne x a with rfl | hne
    · simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne hne] using hwf.mem_fits x⟩

theorem readPacked_write_update {base k w idx val x : ℕ}
    (hw : 0 < w) (hval : val < 2 ^ k) (f : ℕ → ℕ) (mem : ℕ → ℕ)
    (heq : readPacked base k w mem x = f x) :
    readPacked base k w (writePacked base k w mem idx val) x = Function.update f idx val x := by
  by_cases h : x = idx
  · subst h
    rw [readPacked_writePacked_self _ _ _ _ _ hval, Function.update_self]
  · rw [readPacked_writePacked_of_ne hw _ h _, Function.update_of_ne h, heq]

private theorem region_update_readPacked {n w b o₁ o₂ N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw : 0 < w) {i j : Fin n} (hne : i ≠ j) (hdisj : RegionsDisjoint R)
    (hi : R i = (b + o₁, b + o₁ + 1)) (hj : R j = (b + o₂, b + o₂ + packedWords N k w))
    (mem : ℕ → ℕ) (val : ℕ) {idx : ℕ} (hidx : idx < N) :
    readPacked (b + o₂) k w (Function.update mem (b + o₁) val) idx =
      readPacked (b + o₂) k w mem idx := by
  have hd := hdisj i j hne
  rw [hi, hj] at hd
  refine readPacked_update_outside hw hidx ?_
  rcases hd with h | h
  · left
    omega
  · right
    omega

private theorem region_update_other {n a₁ : ℕ} {R : Fin n → ℕ × ℕ} {i j : Fin n} (hne : i ≠ j)
    (hdisj : RegionsDisjoint R) (hi : R i = (a₁, a₁ + 1)) (mem : ℕ → ℕ) (val : ℕ)
    {a : ℕ} (ha1 : (R j).1 ≤ a) (ha2 : a < (R j).2) :
    Function.update mem a₁ val a = mem a := by
  have hd := hdisj i j hne
  rw [hi] at hd
  exact Function.update_of_ne (by rcases hd with h | h <;> omega) _ _

theorem region_writePacked_other {n w b o N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw : 0 < w) {i j : Fin n} (hne : i ≠ j) (hdisj : RegionsDisjoint R)
    (hi : R i = (b + o, b + o + packedWords N k w)) (mem : ℕ → ℕ) {idx : ℕ} (hidx : idx < N)
    (val : ℕ) {a : ℕ} (ha1 : (R j).1 ≤ a) (ha2 : a < (R j).2) :
    writePacked (b + o) k w mem idx val a = mem a := by
  have hd := hdisj i j hne
  rw [hi] at hd
  exact writePacked_outside hw mem hidx val (fun ⟨h1, h2⟩ => by rcases hd with h | h <;> omega)

theorem region_readPacked_of_mem_eq {n w b o N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw : 0 < w) {j : Fin n} {m₁ m₂ : ℕ → ℕ}
    (hmem : ∀ a, (R j).1 ≤ a → a < (R j).2 → m₁ a = m₂ a)
    (hj : R j = (b + o, b + o + packedWords N k w)) {x : ℕ} (hx : x < N) :
    readPacked (b + o) k w m₁ x = readPacked (b + o) k w m₂ x := by
  refine readPacked_congr hw (fun _ ha => hmem _ ?_ ?_) hx
  · rw [hj]
    exact ha.1
  · rw [hj]
    exact ha.2

theorem region_writePacked_slot_ne {n cw b o N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw_c : 0 < cw) (i j : Fin n) (hne : j ≠ i) {mem mem' : ℕ → ℕ} {v : ℕ → ℕ}
    (hother : ∀ (j' : Fin n), j' ≠ i → ∀ a, (R j').1 ≤ a → a < (R j').2 → mem' a = mem a)
    (hj : R j = (b + o, b + o + packedWords N k cw))
    (hv : ∀ x < N, readPacked (b + o) k cw mem x = v x) :
    ∀ x < N, readPacked (b + o) k cw mem' x = v x := fun x hx =>
  (region_readPacked_of_mem_eq hw_c (hother j hne) hj hx).trans (hv x hx)

/-- Writing into packed region `i` preserves all words inside every disjoint region `j ≠ i`. -/
theorem region_writePacked_mem_ne {n cw b o N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw_c : 0 < cw) {i : Fin n} (hdisj : RegionsDisjoint R)
    {mem mem' : ℕ → ℕ} {idx val : ℕ}
    (hi : R i = (b + o, b + o + packedWords N k cw))
    (hmem' : mem' = writePacked (b + o) k cw mem idx val) (hidx : idx < N)
    (j : Fin n) (hne : j ≠ i) {a : ℕ} (ha1 : (R j).1 ≤ a) (ha2 : a < (R j).2) :
    mem' a = mem a :=
  hmem' ▸ region_writePacked_other hw_c hne.symm hdisj hi mem hidx val ha1 ha2

private theorem region_writePacked_word_eq {n cw b o N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw_c : 0 < cw) {i : Fin n} (hdisj : RegionsDisjoint R)
    {mem mem' : ℕ → ℕ} {idx val : ℕ}
    (hi : R i = (b + o, b + o + packedWords N k cw))
    (hmem' : mem' = writePacked (b + o) k cw mem idx val) (hidx : idx < N)
    (j : Fin n) (hne : j ≠ i) {a v0 : ℕ} (hj : R j = (a, a + 1)) (ha : mem a = v0) :
    mem' a = v0 := by
  have h := region_writePacked_mem_ne hw_c hdisj hi hmem' hidx j hne (a := a)
  rw [hj] at h
  exact (h le_rfl (Nat.lt_succ_self _)).trans ha

/-- Writing into packed region `i` preserves a pair of single-word regions `j₀ ≠ i` and `j₁ ≠ i`. -/
theorem region_writePacked_wordPair_eq {n cw b o N k : ℕ} {R : Fin n → ℕ × ℕ}
    (hw_c : 0 < cw) {i : Fin n} (hdisj : RegionsDisjoint R)
    {mem mem' : ℕ → ℕ} {idx val : ℕ}
    (hi : R i = (b + o, b + o + packedWords N k cw))
    (hmem' : mem' = writePacked (b + o) k cw mem idx val) (hidx : idx < N)
    (j₀ j₁ : Fin n) (hne0 : j₀ ≠ i) (hne1 : j₁ ≠ i) {a₀ a₁ v₀ v₁ : ℕ}
    (h0 : R j₀ = (a₀, a₀ + 1)) (h1 : R j₁ = (a₁, a₁ + 1)) (ha₀ : mem a₀ = v₀) (ha₁ : mem a₁ = v₁) :
    mem' a₀ = v₀ ∧ mem' a₁ = v₁ :=
  ⟨region_writePacked_word_eq hw_c hdisj hi hmem' hidx j₀ hne0 h0 ha₀,
   region_writePacked_word_eq hw_c hdisj hi hmem' hidx j₁ hne1 h1 ha₁⟩

theorem RegionsFit.wordFits {n w b o : ℕ} {R : Fin n → ℕ × ℕ} (hfit : RegionsFit w R)
    (i : Fin n) (hi : R i = (b + o, b + o + 1)) : Fits w (b + o) := by
  refine (hfit i).of_le ?_
  rw [hi]
  omega

theorem RegionsFit.packedSafe {n w cw b o N k idx : ℕ} {R : Fin n → ℕ × ℕ}
    (hfit : RegionsFit w R) (hw_eq : w = cw) (hw_pos : 0 < w) (hkw : k ≤ w)
    (i : Fin n) (hi : R i = (b + o, b + o + packedWords N k cw)) (hidx : idx < N) :
    ∃ N', w = cw ∧ 0 < w ∧ k ≤ w ∧ idx < N' ∧ b + o + packedWords N' k w < 2 ^ w := by
  have hf := hfit i
  dsimp only [Fits] at hf
  exact ⟨N, hw_eq, hw_pos, hkw, hidx, by simpa only [← hw_eq, hi] using hf⟩

theorem framedTriple_regionReadPacked {n w cw b o N k idx : ℕ} {R : Fin n → ℕ × ℕ}
    {s : Memory.State} (hw_eq : cw = w) (hw_pos : 0 < w) (hall : RegionsAllocated R s)
    (i : Fin n) (hi : R i = (b + o, b + o + packedWords N k cw)) (hidx : idx < N) :
    Memory.FramedTriple w s (readPackedGenProg (((b, o), (k, cw)), idx)) 2 ∅
      fun r s' => r = readPacked (b + o) k cw s.mem idx ∧ s' = s := by
  have hp : readPackedGenProg (((b, o), (k, cw)), idx) =
      readPackedGenProg (((b, o), (k, w)), idx) := by rw [hw_eq]
  rw [hp]
  have ha : b + o + packedWords N k w ≤ s.frontier := by
    have h := hall i
    rw [hi, hw_eq] at h
    exact h
  have h := framedTriple_readPackedGen hw_pos hidx ha
  refine h.mono le_rfl fun r s' ⟨hr, hs'⟩ => ?_
  rw [hw_eq]
  exact ⟨hr, hs'⟩

theorem framedTriple_regionWritePacked {n w cw b o N k idx val : ℕ} {R : Fin n → ℕ × ℕ}
    {s : Memory.State} (hw_eq : cw = w) (hw_pos : 0 < w) (hkw : k ≤ w)
    (hwf : Memory.WellFormed w s) (hall : RegionsAllocated R s) (i : Fin n)
    (hi : R i = (b + o, b + o + packedWords N k cw)) (hidx : idx < N) :
    Memory.FramedTriple w s (writePackedGenProg ((((b, o), (k, cw)), idx), val)) 4
      (regionsFootprint R) fun _ s' =>
        s'.mem = writePacked (b + o) k cw s.mem idx val ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  have hp : writePackedGenProg ((((b, o), (k, cw)), idx), val) =
      writePackedGenProg ((((b, o), (k, w)), idx), val) := by rw [hw_eq]
  rw [hp]
  have ha : b + o + packedWords N k w ≤ s.frontier := by
    have h := hall i
    rw [hi, hw_eq] at h
    exact h
  have hsub : Set.Ico (b + o) (b + o + packedWords N k w) ⊆ regionsFootprint R := by
    have h := region_subset_regionsFootprint R i
    rw [hi, hw_eq] at h
    exact h
  refine (framedTriple_writePackedGen hw_pos hkw hidx hwf ha hsub).mono le_rfl
    fun _ s' ⟨_, hs'⟩ => ?_
  have hwf' := wellFormed_writePacked (base := b + o) (idx := idx) (val := val) hkw hwf
  have hwm : writePacked (b + o) k w s.mem idx val =
      writePacked (b + o) k cw s.mem idx val := by rw [hw_eq]
  rw [hs']
  dsimp only
  rw [hwm] at hwf' ⊢
  exact ⟨rfl, rfl, hwf'⟩

private theorem ite_bind_pure_eq {β : Type} (P : Prop) [Decidable P]
    (a : Memory.Prog Unit) (k : Unit → Memory.Prog β) :
    (if P then (a >>= k) else k ()) = (if P then a else pure ()) >>= k := by
  by_cases h : P <;> simp [h]

/-- Distribute monadic bind across an `if-then-else` on `Memory.Prog`. -/
theorem ite_bind {α β : Type} (P : Prop) [Decidable P]
    (a b : Memory.Prog α) (k : α → Memory.Prog β) :
    (if P then a else b) >>= k = if P then (a >>= k) else (b >>= k) := by
  by_cases h : P <;> simp [h]

/-! ## Section 2: Pure Free-List Pool and Doubly-Linked List Chains -/

/-- Singly-linked 1-based freelist chain (`0` = null, `x + 1` = node `x`). -/
@[expose] def FreeChain (next : ℕ → ℕ) : List ℕ → ℕ → Prop
  | [], hd => hd = 0
  | x :: xs, hd => hd = x + 1 ∧ FreeChain next xs (next x)

/-- Free-list plus bump-pointer pool invariant for capacity `cap` and active set `act`. -/
@[expose] def PoolInv (cap : ℕ) (act : Finset ℕ) (hd bp : ℕ) (next : ℕ → ℕ) : Prop :=
  ∃ L : List ℕ, L.Nodup ∧ (∀ x ∈ L, x < bp ∧ x ∉ act) ∧ (∀ x ∈ act, x < bp) ∧
    bp ≤ cap ∧ #act + L.length = bp ∧ FreeChain next L hd

/-- Doubly-linked 1-based list chain starting with predecessor `p` and head pointer `hd`. -/
@[expose] def DListChain (prev next : ℕ → ℕ) : ℕ → List ℕ → ℕ → Prop
  | _, [], hd => hd = 0
  | p, x :: xs, hd => hd = x + 1 ∧ prev x = p ∧ DListChain prev next (x + 1) xs (next x)

theorem FreeChain.congr {next₁ next₂ : ℕ → ℕ} {L : List ℕ} {hd : ℕ}
    (h : ∀ x ∈ L, next₁ x = next₂ x) (hc : FreeChain next₁ L hd) :
    FreeChain next₂ L hd := by
  induction L generalizing hd with
  | nil => exact hc
  | cons x xs ih =>
    rcases hc with ⟨rfl, hrest⟩
    refine ⟨rfl, ?_⟩
    rw [← h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hrest

theorem DListChain.congr {p₁ p₂ n₁ n₂ : ℕ → ℕ} {p : ℕ} {L : List ℕ} {hd : ℕ}
    (h : ∀ x ∈ L, p₁ x = p₂ x ∧ n₁ x = n₂ x) (hc : DListChain p₁ n₁ p L hd) :
    DListChain p₂ n₂ p L hd := by
  induction L generalizing p hd with
  | nil => exact hc
  | cons x xs ih =>
    rcases hc with ⟨rfl, hp, hrest⟩
    have hx := h x List.mem_cons_self
    exact ⟨rfl, hx.1 ▸ hp, by
      rw [← hx.2]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hrest⟩

theorem PoolInv.congr_next {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {f₁ f₂ : ℕ → ℕ}
    (h : ∀ x < bp, x ∉ act → f₁ x = f₂ x) (hp : PoolInv cap act hd bp f₁) :
    PoolInv cap act hd bp f₂ := by
  rcases hp with ⟨L, hnd, hL, hact, hbp, hcard, hch⟩
  exact ⟨L, hnd, hL, hact, hbp, hcard,
    hch.congr (fun x hx => h x (hL x hx).1 (hL x hx).2)⟩

theorem PoolInv.empty (cap : ℕ) (next : ℕ → ℕ) : PoolInv cap ∅ 0 0 next := by
  refine ⟨[], List.nodup_nil, ?_, ?_, Nat.zero_le _, rfl, rfl⟩
  · intro _ h
    cases h
  · intro _ h
    cases h

theorem PoolInv.freeHead_le {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) : hd ≤ bp := by
  rcases hp with ⟨L, _, hL, _, _, _, hch⟩
  cases L with
  | nil =>
    rw [hch]
    exact Nat.zero_le _
  | cons x xs =>
    rcases hch with ⟨rfl, _⟩
    exact (hL x List.mem_cons_self).1

theorem PoolInv.card_le {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) : #act ≤ bp := by
  rcases hp with ⟨L, _, _, _, _, hcard, _⟩
  omega

theorem PoolInv.bp_le {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) : bp ≤ cap := by
  rcases hp with ⟨_, _, _, _, hbp, _⟩
  exact hbp

theorem PoolInv.mem_lt {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) {x : ℕ} (hx : x ∈ act) : x < cap := by
  rcases hp with ⟨_, _, _, hact, hbp, _⟩
  exact lt_of_lt_of_le (hact x hx) hbp

/-- Pure bounded walk of `steps` links along `next` starting at `cur`: returns `true` iff every
visited link is non-zero (`0` = end of free list). -/
@[expose] def walkFreeLinks (next : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, cur =>
    if cur = 0 then false
    else walkFreeLinks next steps (next (cur - 1))

/-- Exact length characterization of `walkFreeLinks` over `FreeChain`. -/
theorem FreeChain.walkFreeLinks_iff_le_length {next : ℕ → ℕ} :
    ∀ {L : List ℕ} {steps hd : ℕ},
      FreeChain next L hd →
      (walkFreeLinks next steps hd = true ↔ steps ≤ L.length)
  | _, 0, _, _ => by simp only [walkFreeLinks, Nat.zero_le]
  | [], steps + 1, hd, hch => by
    subst hch
    simp only [walkFreeLinks, ↓reduceIte, Bool.false_eq_true, List.length_nil]
    exact ⟨False.elim, Nat.not_succ_le_zero steps⟩
  | x :: xs, steps + 1, hd, ⟨hhd, htl⟩ => by
    have hne : hd ≠ 0 := by omega
    have hsub : hd - 1 = x := by omega
    simp only [walkFreeLinks, hne, ↓reduceIte, hsub, List.length_cons]
    rw [FreeChain.walkFreeLinks_iff_le_length htl]
    omega

/-- Exact `q`-step free-page quota characterization under `PoolInv`: `bp + q ≤ cap` or walking
`q - (cap - bp)` non-zero links along `next` succeeds iff `#act + q ≤ cap`. -/
theorem PoolInv.hasQuotaOf_iff {cap : ℕ} {act : Finset ℕ} {hd bp q : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) :
    (decide (bp + q ≤ cap) || walkFreeLinks next (q - (cap - bp)) hd) = true ↔
      #act + q ≤ cap := by
  obtain ⟨L, _, _, _, hbp_le, hsum, hch⟩ := hp
  rw [Bool.or_eq_true, decide_eq_true_eq, FreeChain.walkFreeLinks_iff_le_length hch]
  omega

/-- Unit-quota (`q = 1`) specialization of `PoolInv.hasQuotaOf_iff` for `hasQuotaProg`. -/
theorem PoolInv.hasQuota_iff {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) : (hd ≠ 0 ∨ bp < cap) ↔ #act < cap := by
  have h1 := hp.hasQuotaOf_iff (q := 1)
  have hbp := hp.bp_le
  by_cases hbc : bp < cap
  · simp only [show bp + 1 ≤ cap by omega, decide_true, Bool.true_or, true_iff] at h1
    exact ⟨fun _ => h1, fun _ => Or.inr hbc⟩
  · have hsub : 1 - (cap - bp) = 1 := by omega
    cases hd with
    | zero =>
      simp only [hsub, walkFreeLinks, ↓reduceIte, Bool.or_false, decide_eq_true_eq,
        show ¬(bp + 1 ≤ cap) by omega, false_iff, Nat.not_le] at h1
      exact ⟨fun _ => by omega, fun _ => by omega⟩
    | succ k =>
      simp only [hsub, walkFreeLinks, Nat.succ_ne_zero, ↓reduceIte, Bool.or_true, true_iff] at h1
      exact ⟨fun _ => h1, fun _ => Or.inl (Nat.succ_ne_zero k)⟩

theorem PoolInv.alloc {cap : ℕ} {act : Finset ℕ} {hd bp : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) (hlt : #act < cap) :
    let z := if hd = 0 then bp else hd - 1
    let hd' := if hd = 0 then 0 else next (hd - 1)
    let bp' := if hd = 0 then bp + 1 else bp
    z < bp' ∧ bp' ≤ cap ∧ z ∉ act ∧ PoolInv cap (insert z act) hd' bp' next := by
  rcases hp with ⟨L, hnd, hL, hact, hbp, hcard, hch⟩
  by_cases hhd : hd = 0
  · subst hhd
    cases L with
    | nil =>
      simp only [ite_true, List.length_nil, Nat.add_zero] at hcard ⊢
      have hz : bp ∉ act := fun hm => Nat.lt_irrefl bp (hact bp hm)
      refine ⟨Nat.lt_succ_self bp, by omega, hz, [], List.nodup_nil, ?_,
        fun x hx => ?_, by omega, ?_, rfl⟩
      · intro _ h
        cases h
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hact x hx)
      · rw [Finset.card_insert_of_notMem hz, List.length_nil, hcard]
    | cons x xs =>
      rcases hch with ⟨h0, _⟩
      exact absurd h0 (Nat.zero_ne_add_one x)
  · simp only [ite_eq_right hhd]
    cases L with
    | nil => exact absurd hch hhd
    | cons z xs =>
      rcases hch with ⟨rfl, hrest⟩
      simp only [List.nodup_cons] at hnd
      have hzL := hL z List.mem_cons_self
      simp only [Nat.add_sub_cancel]
      refine ⟨hzL.1, hbp, hzL.2, xs, hnd.2, fun x hx => ?_, fun x hx => ?_, hbp, ?_, hrest⟩
      · refine ⟨(hL x (List.mem_cons_of_mem _ hx)).1, fun hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hnd.1 hx
        · exact (hL x (List.mem_cons_of_mem _ hx)).2 hm
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hzL.1
        · exact hact x hx
      · rw [Finset.card_insert_of_notMem hzL.2]
        simp only [List.length_cons] at hcard
        omega

theorem PoolInv.free {cap : ℕ} {act : Finset ℕ} {hd bp z : ℕ} {next : ℕ → ℕ}
    (hp : PoolInv cap act hd bp next) (hz : z ∈ act) :
    z < bp ∧ PoolInv cap (act.erase z) (z + 1) bp (Function.update next z hd) := by
  rcases hp with ⟨L, hnd, hL, hact, hbp, hcard, hch⟩
  have hzbp : z < bp := hact z hz
  have hzL : z ∉ L := fun hm => (hL z hm).2 hz
  have hcard1 : 1 ≤ #act := Finset.card_pos.mpr ⟨z, hz⟩
  refine ⟨hzbp, z :: L, List.nodup_cons.mpr ⟨hzL, hnd⟩, fun x hx => ?_, fun x hx => ?_,
    hbp, ?_, rfl, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hzbp, Finset.notMem_erase _ _⟩
    · exact ⟨(hL x hx).1, fun hm => (hL x hx).2 (Finset.mem_of_mem_erase hm)⟩
  · exact hact x (Finset.mem_of_mem_erase hx)
  · rw [Finset.card_erase_of_mem hz, List.length_cons]
    omega
  · rw [Function.update_self]
    exact hch.congr (fun x hx =>
      (Function.update_of_ne (fun h : x = z => hzL (h ▸ hx)) hd next).symm)

/-- Arguments for the shared freelist-or-bump allocation subroutine `poolPopProg`. -/
structure PoolPopArgs where
  /-- Base address of the pool in memory. -/
  base : ℕ
  /-- Offset of the free-list head word. -/
  fhOff : ℕ
  /-- Offset of the bump allocator pointer word. -/
  bpOff : ℕ
  /-- Offset of the packed freelist-next array. -/
  nextOff : ℕ
  /-- Bit-width of packed pointers. -/
  ptrBits : ℕ
  /-- Word width of the packed array. -/
  w : ℕ
  /-- Maximum number of slots in the pool. -/
  cap : ℕ
  deriving DecidableEq, Repr

/-- Explicit 7-word encoding of `PoolPopArgs`. -/
word_enc_structure poolPopArgsWords : PoolPopArgs where
  base : wordWords,
  fhOff : wordWords,
  bpOff : wordWords,
  nextOff : wordWords,
  ptrBits : wordWords,
  w : wordWords,
  cap : wordWords

/-- Arguments for the shared freelist push subroutine `poolPushProg`. -/
structure PoolPushArgs where
  /-- Base address of the pool in memory. -/
  base : ℕ
  /-- Offset of the free-list head word. -/
  fhOff : ℕ
  /-- Offset of the packed freelist-next array. -/
  nextOff : ℕ
  /-- Bit-width of packed pointers. -/
  ptrBits : ℕ
  /-- Word width of the packed array. -/
  w : ℕ
  /-- Slot index being pushed onto the freelist. -/
  idx : ℕ
  deriving DecidableEq, Repr

/-- Explicit 6-word encoding of `PoolPushArgs`. -/
word_enc_structure poolPushArgsWords : PoolPushArgs where
  base : wordWords,
  fhOff : wordWords,
  nextOff : wordWords,
  ptrBits : wordWords,
  w : wordWords,
  idx : wordWords

/-- Shared freelist-or-bump node/page allocation subroutine. -/
@[expose] def poolPopProg (p : PoolPopArgs) : Memory.Prog ℕ := do
  let hd ← Memory.read (p.base + p.fhOff)
  let bp ← Memory.read (p.base + p.bpOff)
  if hd = 0 then
    if bp < p.cap then do
      Memory.write (p.base + p.bpOff) (bp + 1)
      pure bp
    else pure 0
  else
    if 1 ≤ hd ∧ hd ≤ p.cap then do
      let z := hd - 1
      let nxt ← readPackedGenProg (((p.base, p.nextOff), (p.ptrBits, p.w)), z)
      Memory.write (p.base + p.fhOff) nxt
      pure z
    else pure 0

/-- Shared freelist push subroutine. -/
@[expose] def poolPushProg (p : PoolPushArgs) : Memory.Prog Unit := do
  let hdFree ← Memory.read (p.base + p.fhOff)
  writePackedGenProg ((((p.base, p.nextOff), (p.ptrBits, p.w)), p.idx), hdFree)
  Memory.write (p.base + p.fhOff) (p.idx + 1)

/-- Uniform `Realizes .exact` certificate for `poolPopProg`. -/
theorem realizes_poolPopProg :
    Realizes .exact poolPopProg poolPopArgsWords WordEncoding.encode
      (fun w p _ =>
        p.w = w ∧ 0 < w ∧ p.ptrBits ≤ w ∧ p.cap < 2 ^ p.ptrBits ∧
        Fits w (p.base + p.fhOff) ∧ Fits w (p.base + p.bpOff) ∧
        Fits w (p.base + p.nextOff + packedWords p.cap p.ptrBits w))
      (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals
    rcases h with ⟨hcw, hw, hpb, hcap, hfh, hbp, hnxt⟩
    have hcap_fit : Fits w d.cap := hcap.trans_le (Nat.pow_le_pow_right two_pos hpb)
    dsimp only [Fits] at hnxt
    first
    | exact hfh
    | exact hbp
    | exact ⟨d.cap, hcw.symm, hw, hpb, by omega, hnxt⟩
    | fits [hcap_fit]
    | omega

/-- Uniform `Realizes .exact` certificate for `poolPushProg`. -/
theorem realizes_poolPushProg :
    Realizes .exact poolPushProg poolPushArgsWords WordEncoding.encode
      (fun w p _ =>
        p.w = w ∧ 0 < w ∧ p.ptrBits ≤ w ∧
        (∃ cap, cap < 2 ^ p.ptrBits ∧ p.idx < cap ∧
          Fits w (p.base + p.nextOff + packedWords cap p.ptrBits w)) ∧
        Fits w (p.base + p.fhOff))
      (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals
    rcases h with ⟨hcw, hw, hpb, ⟨cap, hcap, hz, hnxt⟩, hfh⟩
    dsimp only [Fits] at hnxt
    have hz1 : Fits w (d.idx + 1) := (Nat.succ_le_of_lt hz).trans_lt
      (hcap.trans_le (Nat.pow_le_pow_right two_pos hpb))
    first
    | exact ⟨cap, hcw.symm, hw, hpb, hz, hnxt⟩
    | exact hfh
    | exact hz1

theorem framedTriple_poolPopProg {n w cw cap base fhOff bpOff nextOff ptrBits : ℕ}
    {R : Fin n → ℕ × ℕ} {act : Finset ℕ} {s : Memory.State}
    (iFh iBp iNext : Fin n) (h01 : iFh ≠ iBp) (h02 : iFh ≠ iNext) (h12 : iBp ≠ iNext)
    (hw_eq : cw = w) (hw_pos : 0 < w) (hpb : ptrBits ≤ w) (hcap : cap < 2 ^ ptrBits)
    (hwf : Memory.WellFormed w s) (hall : RegionsAllocated R s) (hdisj : RegionsDisjoint R)
    (hiFh : R iFh = (base + fhOff, base + fhOff + 1))
    (hiBp : R iBp = (base + bpOff, base + bpOff + 1))
    (hiNext : R iNext = (base + nextOff, base + nextOff + packedWords cap ptrBits cw))
    (hpool : PoolInv cap act (s.mem (base + fhOff)) (s.mem (base + bpOff))
      (readPacked (base + nextOff) ptrBits cw s.mem))
    (hlt : #act < cap) :
    Memory.FramedTriple w s
      (poolPopProg ⟨base, fhOff, bpOff, nextOff, ptrBits, cw, cap⟩) 5
      (regionsFootprint R) fun z s' =>
        z < cap ∧ z ∉ act ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        PoolInv cap (insert z act) (s'.mem (base + fhOff)) (s'.mem (base + bpOff))
          (readPacked (base + nextOff) ptrBits cw s'.mem) ∧
        (∀ j : Fin n, j ≠ iFh → j ≠ iBp → ∀ a, (R j).1 ≤ a → a < (R j).2 →
          s'.mem a = s.mem a) := by
  have hw_c : 0 < cw := hw_eq ▸ hw_pos
  have hne01 := region_word_ne h01 hdisj hiFh hiBp
  have hbp_le0 : s.mem (base + bpOff) ≤ cap := by
    rcases hpool with ⟨_, _, _, _, hbp, _⟩
    exact hbp
  have ha0 : base + fhOff < s.frontier := by
    have h := hall iFh
    rw [hiFh] at h
    exact Nat.lt_of_succ_le h
  have ha1 : base + bpOff < s.frontier := by
    have h := hall iBp
    rw [hiBp] at h
    exact Nat.lt_of_succ_le h
  obtain ⟨hzbp, hbp_le, hzact, hpool'⟩ := hpool.alloc hlt
  unfold poolPopProg
  by_cases hhd : s.mem (base + fhOff) = 0
  · simp only [hhd, ite_true] at hzbp hbp_le hzact hpool'
    have hcapw : cap < 2 ^ w := hcap.trans_le (Nat.pow_le_pow_right two_pos hpb)
    have hfit : Fits w (s.mem (base + bpOff) + 1) := by fits
    framed_triple [hhd, show s.mem (base + bpOff) < cap by omega]
    · exact Set.mem_iUnion.mpr ⟨iBp, hiBp ▸ ⟨le_rfl, Nat.lt_succ_self _⟩⟩
    · refine ⟨lt_of_lt_of_le hzbp hbp_le, hzact, rfl, wellFormed_update hwf hfit, ?_,
        fun j _ hjb a ha1 ha2 => region_update_other hjb.symm hdisj hiBp s.mem _ ha1 ha2⟩
      dsimp only
      rw [Function.update_of_ne hne01, Function.update_self, hhd]
      exact hpool'.congr_next (fun x hx _ => (region_update_readPacked hw_c h12 hdisj
        hiBp hiNext s.mem _ (lt_of_lt_of_le hx hbp_le)).symm)
  · simp only [ite_eq_right hhd] at hzbp hbp_le hzact hpool'
    have hhd_le : s.mem (base + fhOff) ≤ cap := (PoolInv.freeHead_le hpool).trans hbp_le0
    have hzcap : s.mem (base + fhOff) - 1 < cap := by omega
    have hnxt_fit : Fits w (readPacked (base + nextOff) ptrBits cw s.mem
        (s.mem (base + fhOff) - 1)) :=
      (readPacked_lt (base + nextOff) ptrBits cw s.mem _).trans_le
        (Nat.pow_le_pow_right two_pos hpb)
    have hrd := framedTriple_regionReadPacked hw_eq hw_pos hall iNext hiNext hzcap
    framed_triple [hhd, show 1 ≤ s.mem (base + fhOff) ∧ s.mem (base + fhOff) ≤ cap from
      ⟨Nat.pos_of_ne_zero hhd, hhd_le⟩]
    · exact Set.mem_iUnion.mpr ⟨iFh, hiFh ▸ ⟨le_rfl, Nat.lt_succ_self _⟩⟩
    · refine ⟨hzcap, hzact, rfl, wellFormed_update hwf hnxt_fit, ?_,
        fun j hjf _ a ha1 ha2 => region_update_other hjf.symm hdisj hiFh s.mem _ ha1 ha2⟩
      dsimp only
      rw [Function.update_self, Function.update_of_ne hne01.symm]
      exact hpool'.congr_next (fun x hx _ => (region_update_readPacked hw_c h02 hdisj
        hiFh hiNext s.mem _ (lt_of_lt_of_le hx hbp_le)).symm)

theorem framedTriple_poolPushProg {n w cw cap base fhOff nextOff ptrBits z : ℕ}
    {R : Fin n → ℕ × ℕ} {s : Memory.State} (iFh iNext : Fin n) (hne : iFh ≠ iNext)
    (hw_eq : cw = w) (hw_pos : 0 < w) (hpb : ptrBits ≤ w) (hcap : cap < 2 ^ ptrBits)
    (hwf : Memory.WellFormed w s) (hall : RegionsAllocated R s) (hdisj : RegionsDisjoint R)
    (hiFh : R iFh = (base + fhOff, base + fhOff + 1))
    (hiNext : R iNext = (base + nextOff, base + nextOff + packedWords cap ptrBits cw))
    (hz : z < cap) (hfh_lt : s.mem (base + fhOff) < 2 ^ ptrBits) :
    Memory.FramedTriple w s (poolPushProg ⟨base, fhOff, nextOff, ptrBits, cw, z⟩) 6
      (regionsFootprint R) fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        s'.mem (base + fhOff) = z + 1 ∧
        (∀ x < cap, readPacked (base + nextOff) ptrBits cw s'.mem x =
          Function.update (readPacked (base + nextOff) ptrBits cw s.mem) z
            (s.mem (base + fhOff)) x) ∧
        (∀ j : Fin n, j ≠ iFh → j ≠ iNext → ∀ a, (R j).1 ≤ a → a < (R j).2 →
          s'.mem a = s.mem a) := by
  have hw_c : 0 < cw := hw_eq ▸ hw_pos
  have ha0 : base + fhOff < s.frontier := by
    have h := hall iFh
    rw [hiFh] at h
    exact Nat.lt_of_succ_le h
  obtain ⟨_, s₁, -, -, hwn, -, hmem₁, hfr₁, hwf₁⟩ :=
    (framedTriple_regionWritePacked hw_eq hw_pos hpb hwf hall iNext hiNext hz).exists_eq
  have hcapw : cap < 2 ^ w := hcap.trans_le (Nat.pow_le_pow_right two_pos hpb)
  have hz1_fit : Fits w (z + 1) := by fits
  unfold poolPushProg
  framed_triple
  · exact Set.mem_iUnion.mpr ⟨iFh, hiFh ▸ ⟨le_rfl, Nat.lt_succ_self _⟩⟩
  · refine ⟨hfr₁, wellFormed_update hwf₁ hz1_fit, Function.update_self _ _ _, fun x _ => ?_,
      fun j hjf hjn a ha1 ha2 => ?_⟩
    · rw [region_update_readPacked hw_c hne hdisj hiFh hiNext s₁.mem _ (by omega), hmem₁]
      exact readPacked_write_update hw_c hfh_lt _ s.mem rfl
    · exact (region_update_other hjf.symm hdisj hiFh s₁.mem _ ha1 ha2).trans
        (hmem₁ ▸ region_writePacked_other hw_c hjn.symm hdisj hiNext s.mem hz _ ha1 ha2)

theorem DListChain.push_head {p n : ℕ → ℕ} {L : List ℕ} {h z : ℕ}
    (hnd : L.Nodup) (hz : z ∉ L) (hc : DListChain p n 0 L h) :
    (h ≠ 0 → h - 1 ∈ L) ∧
    DListChain (Function.update (if h = 0 then p else Function.update p (h - 1) (z + 1)) z 0)
      (Function.update n z h) 0 (z :: L) (z + 1) := by
  cases L with
  | nil =>
    rw [hc]
    simp only [↓reduceIte]
    refine ⟨fun h0 => False.elim (h0 rfl), rfl, Function.update_self z 0 p, ?_⟩
    dsimp only [DListChain]
    rw [Function.update_self]
  | cons y ys =>
    rcases hc with ⟨rfl, _, hrest⟩
    have hyz : y ≠ z := fun heq => hz (heq ▸ List.mem_cons_self)
    have hnd' := (List.nodup_cons.mp hnd)
    refine ⟨fun _ => by
      rw [Nat.add_sub_cancel]
      exact List.mem_cons_self, rfl, Function.update_self z 0 _,
      Function.update_self z (y + 1) n, ?_, ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [Function.update_of_ne hyz, Function.update_self]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [Function.update_of_ne hyz]
      refine hrest.congr (fun x hx => ⟨?_, ?_⟩)
      · have hxz : x ≠ z := fun heq => hz (heq ▸ List.mem_cons_of_mem _ hx)
        have hxy : x ≠ y := fun heq => hnd'.1 (heq ▸ hx)
        rw [Function.update_of_ne hxz, Function.update_of_ne hxy]
      · exact (Function.update_of_ne
          (fun heq : x = z => hz (heq ▸ List.mem_cons_of_mem _ hx)) _ _).symm

theorem DListChain.pop_head {p n : ℕ → ℕ} {z : ℕ} {ys : List ℕ} {hd : ℕ}
    (hnd : (z :: ys).Nodup) (hc : DListChain p n 0 (z :: ys) hd) :
    hd = z + 1 ∧ (n z ≠ 0 → n z - 1 ∈ ys) ∧
    DListChain (if n z = 0 then p else Function.update p (n z - 1) 0) n 0 ys (n z) := by
  rcases hc with ⟨rfl, _, hrest⟩
  have hndz := (List.nodup_cons.mp hnd)
  cases ys with
  | nil =>
    rw [hrest]
    simp only [↓reduceIte]
    exact ⟨trivial, fun h0 => False.elim (h0 rfl), rfl⟩
  | cons y ys' =>
    rcases hrest with ⟨hnz, _, hrest'⟩
    have hndy := (List.nodup_cons.mp hndz.2)
    rw [hnz]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    refine ⟨trivial, fun _ => List.mem_cons_self, rfl, Function.update_self y 0 p, ?_⟩
    exact hrest'.congr (fun x hx =>
      ⟨(Function.update_of_ne (fun heq : x = y => hndy.1 (heq ▸ hx)) 0 p).symm, rfl⟩)

private theorem DListChain.prev_ne_zero {p n : ℕ → ℕ} {p₀ : ℕ} {L : List ℕ} {hd : ℕ}
    (hp₀ : p₀ ≠ 0) (hc : DListChain p n p₀ L hd) : ∀ x ∈ L, p x ≠ 0 := by
  induction L generalizing p₀ hd with
  | nil =>
    intro x hx
    exact nomatch hx
  | cons a as ih =>
    rcases hc with ⟨_, hpa, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpa ▸ hp₀
    · exact ih (Nat.succ_ne_zero a) hrest x hx

private theorem DListChain.unlink_head {p n : ℕ → ℕ} {p₀ a : ℕ} {as : List ℕ} {hd : ℕ}
    (hnd : (a :: as).Nodup) (hc : DListChain p n p₀ (a :: as) hd) :
    (n a ≠ 0 → n a - 1 ≠ a ∧ n a - 1 ∈ as) ∧
    DListChain (if n a = 0 then p else Function.update p (n a - 1) (p a)) n p₀ as (n a) := by
  rcases hc with ⟨_, hpa, hrest⟩
  have hnda := List.nodup_cons.mp hnd
  cases as with
  | nil =>
    rw [hrest]
    simp only [↓reduceIte]
    exact ⟨fun h0 => False.elim (h0 rfl), rfl⟩
  | cons b bs =>
    rcases hrest with ⟨hnb, _, hrest'⟩
    have hndb := List.nodup_cons.mp hnda.2
    rw [hnb]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    refine ⟨fun _ => ⟨fun heq => hnda.1 (heq ▸ List.mem_cons_self), List.mem_cons_self⟩,
      rfl, ?_, ?_⟩
    · rw [Function.update_self, hpa]
    · exact hrest'.congr (fun x hx =>
        ⟨(Function.update_of_ne (fun heq : x = b => hndb.1 (heq ▸ hx)) _ _).symm, rfl⟩)

private theorem DListChain.unlink_aux {p n : ℕ → ℕ} {p₀ : ℕ} {L : List ℕ} {hd z : ℕ}
    (hnd : L.Nodup) (hz : z ∈ L) (hp₀ : ∀ b ∈ L, p₀ ≠ b + 1) (hc : DListChain p n p₀ L hd) :
    (p z ≠ p₀ → p z - 1 ≠ z ∧ p z - 1 ∈ L.erase z) ∧
    (n z ≠ 0 → n z - 1 ≠ z ∧ n z - 1 ∈ L.erase z) ∧
    DListChain (if n z = 0 then p else Function.update p (n z - 1) (p z))
      (if p z = p₀ then n else Function.update n (p z - 1) (n z))
      p₀ (L.erase z) (if p z = p₀ then n z else hd) := by
  induction L generalizing p₀ hd with
  | nil => exact nomatch hz
  | cons a as ih =>
    rcases hc with ⟨rfl, hpa, hrest⟩
    have hnda := List.nodup_cons.mp hnd
    by_cases haz : a = z
    · subst haz
      simp only [List.erase_cons_head, hpa, ↓reduceIte]
      have hnz := DListChain.unlink_head hnd ⟨rfl, hpa, hrest⟩
      refine ⟨fun h0 => absurd rfl h0, hnz.1, ?_⟩
      simpa only [← hpa] using hnz.2
    · have hzas : z ∈ as := (List.mem_cons.mp hz).resolve_left (Ne.symm haz)
      have ha_erase : (a :: as).erase z = a :: as.erase z := by
        simp only [List.erase_cons, beq_iff_eq, haz, ↓reduceIte]
      have hp₀' : ∀ b ∈ as, a + 1 ≠ b + 1 := fun b hb heq =>
        hnda.1 ((Nat.succ_inj.mp heq) ▸ hb)
      obtain ⟨ihp, ihn, ihc⟩ := ih hnda.2 hzas hp₀' hrest
      have hpz_ne0 : p z ≠ 0 := DListChain.prev_ne_zero (Nat.succ_ne_zero a) hrest z hzas
      have hpz_ne_p₀ : p z ≠ p₀ := by
        by_cases hpza : p z = a + 1
        · rw [hpza]
          exact (hp₀ a List.mem_cons_self).symm
        · obtain ⟨_, hmem⟩ := ihp hpza
          have hmem' : p z - 1 ∈ a :: as := List.mem_cons_of_mem _ (List.mem_of_mem_erase hmem)
          rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hpz_ne0)]
          exact (hp₀ (p z - 1) hmem').symm
      have hpz_prop : p z ≠ p₀ → p z - 1 ≠ z ∧ p z - 1 ∈ (a :: as).erase z := fun _ => by
        rw [ha_erase]
        by_cases hpza : p z = a + 1
        · rw [hpza, Nat.add_sub_cancel]
          exact ⟨haz, List.mem_cons_self⟩
        · obtain ⟨hne, hm⟩ := ihp hpza
          exact ⟨hne, List.mem_cons_of_mem _ hm⟩
      refine ⟨hpz_prop, fun h0 => by
        rw [ha_erase]
        obtain ⟨hne, hm⟩ := ihn h0
        exact ⟨hne, List.mem_cons_of_mem _ hm⟩, ?_⟩
      simp only [ha_erase, hpz_ne_p₀, ↓reduceIte]
      refine ⟨rfl, ?_, ?_⟩
      · by_cases hnz0 : n z = 0
        · simp only [hnz0, ite_true, hpa]
        · simp only [hnz0, ite_false]
          have hne_a : a ≠ n z - 1 := fun heq =>
            hnda.1 (heq.symm ▸ List.mem_of_mem_erase (ihn hnz0).2)
          rw [Function.update_of_ne hne_a, hpa]
      · by_cases hpza : p z = a + 1
        · simp only [hpza, ite_true, Nat.add_sub_cancel, Function.update_self] at ihc ⊢
          refine ihc.congr (fun x hx => ⟨rfl, ?_⟩)
          exact (Function.update_of_ne (fun heq : x = a => hnda.1 (heq ▸ List.mem_of_mem_erase hx))
            (n z) n).symm
        · simp only [hpza, ite_false] at ihc ⊢
          have hne_a : a ≠ p z - 1 := fun heq =>
            hnda.1 (heq.symm ▸ List.mem_of_mem_erase (ihp hpza).2)
          rwa [Function.update_of_ne hne_a]

theorem DListChain.unlink {p n : ℕ → ℕ} {L : List ℕ} {hd z : ℕ}
    (hnd : L.Nodup) (hz : z ∈ L) (hc : DListChain p n 0 L hd) :
    (p z ≠ 0 → p z - 1 ≠ z ∧ p z - 1 ∈ L.erase z) ∧
    (n z ≠ 0 → n z - 1 ≠ z ∧ n z - 1 ∈ L.erase z) ∧
    DListChain (if n z = 0 then p else Function.update p (n z - 1) (p z))
      (if p z = 0 then n else Function.update n (p z - 1) (n z))
      0 (L.erase z) (if p z = 0 then n z else hd) :=
  DListChain.unlink_aux hnd hz (fun b _ => Nat.zero_ne_add_one b) hc

/-! ## Section 3: Pool Configuration, Environment, and Representation -/

/-- Memory layout and dimensions for an intrusive doubly-linked list pool. -/
structure DListPoolConfig where
  /-- Base address of the pool in Word-RAM memory. -/
  base : ℕ
  /-- Machine word width in bits. -/
  w : ℕ
  /-- Bit-width of 1-based pointers and list IDs. -/
  ptrBits : ℕ
  /-- Number of independent lists managed by the pool. -/
  numLists : ℕ
  /-- Maximum number of simultaneously active nodes. -/
  cap : ℕ
  /-- Word offset of the free-list head pointer. -/
  freeHeadOff : ℕ
  /-- Word offset of the bump allocator pointer. -/
  bumpOff : ℕ
  /-- Word offset of the packed list-head array (`numLists` entries). -/
  headOff : ℕ
  /-- Word offset of the packed owner array (`cap` entries). -/
  ownerOff : ℕ
  /-- Word offset of the packed predecessor array (`cap` entries). -/
  prevOff : ℕ
  /-- Word offset of the packed successor array (`cap` entries). -/
  nextOff : ℕ
  deriving DecidableEq, Repr

/-- Explicit 11-word encoding of `DListPoolConfig`. -/
word_enc_structure dListPoolConfigWords : DListPoolConfig where
  base : wordWords,
  w : wordWords,
  ptrBits : wordWords,
  numLists : wordWords,
  cap : wordWords,
  freeHeadOff : wordWords,
  bumpOff : wordWords,
  headOff : wordWords,
  ownerOff : wordWords,
  prevOff : wordWords,
  nextOff : wordWords

/-- Arguments for list-indexed pool operations (`isEmpty`, `allocPushFront`, `popFront`). -/
structure DListListArgs where
  /-- Pool configuration. -/
  cfg : DListPoolConfig
  /-- Target list identifier. -/
  listId : ℕ
  deriving DecidableEq, Repr

/-- Explicit 12-word encoding of `DListListArgs`. -/
word_enc_structure dListListArgsWords : DListListArgs where
  cfg : dListPoolConfigWords,
  listId : wordWords

/-- Arguments for node-indexed pool operations (`remove`). -/
structure DListNodeArgs where
  /-- Pool configuration. -/
  cfg : DListPoolConfig
  /-- Target node index. -/
  node : ℕ
  deriving DecidableEq, Repr

/-- Explicit 12-word encoding of `DListNodeArgs`. -/
word_enc_structure dListNodeArgsWords : DListNodeArgs where
  cfg : dListPoolConfigWords,
  node : wordWords

/-- Half-open word interval `[lo, hi)` for each of the 6 arrays/scalars of `DListPoolConfig`. -/
@[expose] def DListPoolConfig.region (c : DListPoolConfig) (i : Fin 6) : ℕ × ℕ :=
  let p := match i with
    | 0 => (c.freeHeadOff, 1)
    | 1 => (c.bumpOff, 1)
    | 2 => (c.headOff, packedWords c.numLists c.ptrBits c.w)
    | 3 => (c.ownerOff, packedWords c.cap c.ptrBits c.w)
    | 4 => (c.prevOff, packedWords c.cap c.ptrBits c.w)
    | 5 => (c.nextOff, packedWords c.cap c.ptrBits c.w)
  (c.base + p.1, c.base + p.1 + p.2)

/-- Union of all word intervals owned by `c`. -/
@[expose] def DListPoolConfig.footprint (c : DListPoolConfig) : Set ℕ :=
  regionsFootprint c.region

/-- Every pool region lies below `s.frontier`. -/
@[expose] def DListPoolConfig.Allocated (c : DListPoolConfig) (s : Memory.State) : Prop :=
  RegionsAllocated c.region s

/-- Total word footprint of a contiguous packed `DListPoolConfig`. -/
@[expose] def DListPoolConfig.packedWordsTotal (nl cap pb w : ℕ) : ℕ :=
  2 + packedWords nl pb w + 3 * packedWords cap pb w

/-- Standard contiguous packed layout for `DListPoolConfig` starting at `b`. -/
@[expose] def DListPoolConfig.packed (b w pb nl cap : ℕ) : DListPoolConfig :=
  let h := packedWords nl pb w
  let k := packedWords cap pb w
  ⟨b, w, pb, nl, cap, 0, 1, 2, 2 + h, 2 + h + k, 2 + h + 2 * k⟩

/-- Well-formedness and fit environment for executing `DListPool` operations at width `w`. -/
structure DListPoolEnv (w : ℕ) (c : DListPoolConfig) : Prop where
  /-- Config width matches the machine width `w`. -/
  w_eq : c.w = w
  /-- Machine width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : c.ptrBits ≤ w
  /-- Maximum sentinel `c.cap` fits in `c.ptrBits` bits (`c.cap < 2 ^ c.ptrBits`). -/
  cap_lt : c.cap < 2 ^ c.ptrBits
  /-- List identifiers `< c.numLists` fit in `c.ptrBits` bits. -/
  numLists_le : c.numLists ≤ 2 ^ c.ptrBits
  /-- The 6 pool regions are pairwise disjoint. -/
  disjoint : RegionsDisjoint c.region
  /-- Upper bounds of all 6 pool regions fit in `w` bits. -/
  fits : RegionsFit w c.region

theorem DListPoolConfig.packed_env {w b pb nl cap : ℕ} (hw : 0 < w) (hpb : pb ≤ w)
    (hcap : cap < 2 ^ pb) (hnl : nl ≤ 2 ^ pb)
    (hfit : Fits w (b + DListPoolConfig.packedWordsTotal nl cap pb w)) :
    DListPoolEnv w (DListPoolConfig.packed b w pb nl cap) := by
  refine ⟨rfl, hw, hpb, hcap, hnl, ?_, fun i => ?_⟩
  · refine RegionsDisjoint.abutting (DListPoolConfig.packed b w pb nl cap).region fun i j hij => ?_
    fin_cases i <;> fin_cases j <;>
      simp [DListPoolConfig.packed, DListPoolConfig.region] at hij ⊢ <;> omega
  · refine hfit.of_le ?_
    fin_cases i <;>
      simp [DListPoolConfig.packed, DListPoolConfig.region,
        DListPoolConfig.packedWordsTotal] <;> omega

theorem DListPoolConfig.packed_footprint_subset (b w pb nl cap : ℕ) :
    (DListPoolConfig.packed b w pb nl cap).footprint ⊆
      Set.Ico b (b + DListPoolConfig.packedWordsTotal nl cap pb w) := by
  intro a ha
  rcases Set.mem_iUnion.mp ha with ⟨i, ha⟩
  simp only [Set.mem_Ico] at ha ⊢
  fin_cases i <;>
    simp [DListPoolConfig.packed, DListPoolConfig.region,
      DListPoolConfig.packedWordsTotal] at ha ⊢ <;>
    omega

/-- Union of all active nodes across lists `0 .. nl - 1`. -/
@[expose] def activeNodes (nl : ℕ) (ls : ℕ → List ℕ) : Finset ℕ :=
  (Finset.range nl).biUnion fun l => (ls l).toFinset

/-- Representation invariant relating logical list contents `ls` to Word-RAM memory `m`. -/
@[expose] def DListPoolRep (c : DListPoolConfig) (ls : ℕ → List ℕ) (m : ℕ → ℕ) : Prop :=
  let rp (o : ℕ) := readPacked (c.base + o) c.ptrBits c.w m
  PoolInv c.cap (activeNodes c.numLists ls) (m (c.base + c.freeHeadOff))
      (m (c.base + c.bumpOff)) (rp c.nextOff) ∧
    (∀ l < c.numLists, (ls l).Nodup ∧
      DListChain (rp c.prevOff) (rp c.nextOff) 0 (ls l) (rp c.headOff l) ∧
      ∀ z ∈ ls l, z < c.cap ∧ rp c.ownerOff z = l) ∧
    (∀ l₁ < c.numLists, ∀ l₂ < c.numLists, l₁ ≠ l₂ →
      Disjoint (ls l₁).toFinset (ls l₂).toFinset)

private theorem DListPoolRep.read_eq_of_footprint {c : DListPoolConfig} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < c.w) (hmem : ∀ a ∈ c.footprint, m₁ a = m₂ a) :
    m₁ (c.base + c.freeHeadOff) = m₂ (c.base + c.freeHeadOff) ∧
    m₁ (c.base + c.bumpOff) = m₂ (c.base + c.bumpOff) ∧
    (∀ l < c.numLists, readPacked (c.base + c.headOff) c.ptrBits c.w m₁ l =
      readPacked (c.base + c.headOff) c.ptrBits c.w m₂ l) ∧
    (∀ z < c.cap, readPacked (c.base + c.ownerOff) c.ptrBits c.w m₁ z =
      readPacked (c.base + c.ownerOff) c.ptrBits c.w m₂ z) ∧
    (∀ z < c.cap, readPacked (c.base + c.prevOff) c.ptrBits c.w m₁ z =
      readPacked (c.base + c.prevOff) c.ptrBits c.w m₂ z) ∧
    (∀ z < c.cap, readPacked (c.base + c.nextOff) c.ptrBits c.w m₁ z =
      readPacked (c.base + c.nextOff) c.ptrBits c.w m₂ z) := by
  have hr (i : Fin 6) {a : ℕ} (ha : (c.region i).1 ≤ a ∧ a < (c.region i).2) :
      m₁ a = m₂ a :=
    hmem a (region_subset_regionsFootprint c.region i ha)
  dsimp only [DListPoolConfig.region] at hr
  refine ⟨hr 0 ⟨le_rfl, Nat.lt_succ_self _⟩, hr 1 ⟨le_rfl, Nat.lt_succ_self _⟩,
    fun l hl => readPacked_congr hw (fun _ ha => hr 2 ha) hl,
    fun z hz => readPacked_congr hw (fun _ ha => hr 3 ha) hz,
    fun z hz => readPacked_congr hw (fun _ ha => hr 4 ha) hz,
    fun z hz => readPacked_congr hw (fun _ ha => hr 5 ha) hz⟩

theorem DListPoolRep.congr_mem {c : DListPoolConfig} {ls : ℕ → List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < c.w) (hmem : ∀ a ∈ c.footprint, m₁ a = m₂ a)
    (hrep : DListPoolRep c ls m₁) : DListPoolRep c ls m₂ := by
  obtain ⟨hfh, hbp, hhd, hown, hprv, hnxt⟩ := DListPoolRep.read_eq_of_footprint hw hmem
  rcases hrep with ⟨hpool, hlists, hdisj⟩
  dsimp only [DListPoolRep]
  refine ⟨?_, fun l hl => ?_, hdisj⟩
  · have hbp_le : m₁ (c.base + c.bumpOff) ≤ c.cap := by
      rcases hpool with ⟨_, _, _, _, hle, _⟩
      exact hle
    have hpool' := hpool.congr_next (fun x hx _ => hnxt x (lt_of_lt_of_le hx hbp_le))
    rwa [← hfh, ← hbp]
  · obtain ⟨hnd, hch, hmeml⟩ := hlists l hl
    change DListChain (readPacked (c.base + c.prevOff) c.ptrBits c.w m₁)
      (readPacked (c.base + c.nextOff) c.ptrBits c.w m₁) 0 (ls l)
      (readPacked (c.base + c.headOff) c.ptrBits c.w m₁ l) at hch
    change ∀ z ∈ ls l, z < c.cap ∧ readPacked (c.base + c.ownerOff) c.ptrBits c.w m₁ z = l
      at hmeml
    refine ⟨hnd, ?_, fun z hz => ⟨(hmeml z hz).1, ?_⟩⟩
    · rw [← hhd l hl]
      exact hch.congr (fun x hx => ⟨hprv x (hmeml x hx).1, hnxt x (hmeml x hx).1⟩)
    · rw [← hown z (hmeml z hz).1]
      exact (hmeml z hz).2

theorem DListPoolRep.of_zero {c : DListPoolConfig} {m : ℕ → ℕ}
    (hw : 0 < c.w) (hz : ∀ a ∈ c.footprint, m a = 0) :
    DListPoolRep c (fun _ => []) m := by
  have hact : activeNodes c.numLists (fun _ => []) = ∅ := by
    ext x
    simp [activeNodes]
  refine ⟨?_, fun l hl => ⟨List.nodup_nil,
    region_packed_eq_zero hw hz 2 rfl hl, fun _ hm => nomatch hm⟩,
    fun _ _ _ _ _ => Finset.disjoint_empty_left _⟩
  rw [hact, region_word_eq_zero hz 0 rfl, region_word_eq_zero hz 1 rfl]
  exact PoolInv.empty c.cap _

/-! ## Section 4: Helper Lemmas for `DListPool` Operations -/

private theorem mem_activeNodes_iff {nl : ℕ} {ls : ℕ → List ℕ} {z : ℕ} :
    z ∈ activeNodes nl ls ↔ ∃ l < nl, z ∈ ls l := by
  simp only [activeNodes, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]

private theorem activeNodes_insert {nl l z : ℕ} {ls : ℕ → List ℕ}
    (hl : l < nl) :
    activeNodes nl (Function.update ls l (z :: ls l)) = insert z (activeNodes nl ls) := by
  ext x
  simp only [mem_activeNodes_iff, Finset.mem_insert]
  constructor
  · rintro ⟨l', hl', hx⟩
    by_cases heq : l' = l
    · subst heq
      rw [Function.update_self] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨l', hl', hx⟩
    · rw [Function.update_of_ne heq] at hx
      exact Or.inr ⟨l', hl', hx⟩
  · rintro (rfl | ⟨l', hl', hx⟩)
    · exact ⟨l, hl, by
        rw [Function.update_self]
        exact List.mem_cons_self⟩
    · refine ⟨l', hl', ?_⟩
      by_cases heq : l' = l
      · subst heq
        rw [Function.update_self]
        exact List.mem_cons_of_mem _ hx
      · rwa [Function.update_of_ne heq]

private theorem activeNodes_erase_mem {nl l z : ℕ} {ls : ℕ → List ℕ}
    (hl : l < nl) (hz : z ∈ ls l) (hnd : (ls l).Nodup)
    (hdisj : ∀ l₁ < nl, ∀ l₂ < nl, l₁ ≠ l₂ → Disjoint (ls l₁).toFinset (ls l₂).toFinset) :
    activeNodes nl (Function.update ls l ((ls l).erase z)) = (activeNodes nl ls).erase z := by
  ext x
  simp only [mem_activeNodes_iff, Finset.mem_erase]
  constructor
  · rintro ⟨l', hl', hx⟩
    by_cases hll : l' = l
    · subst hll
      rw [Function.update_self] at hx
      have hne : x ≠ z := fun hxz => hnd.not_mem_erase (hxz ▸ hx)
      exact ⟨hne, l', hl', List.mem_of_mem_erase hx⟩
    · rw [Function.update_of_ne hll] at hx
      have hne : x ≠ z := fun hxz => by
        subst hxz
        exact Finset.disjoint_left.mp (hdisj l hl l' hl' (Ne.symm hll))
          (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hx)
      exact ⟨hne, l', hl', hx⟩
  · rintro ⟨hne, l', hl', hx⟩
    by_cases hll : l' = l
    · subst hll
      exact ⟨l', hl', by
        rw [Function.update_self]
        exact (List.mem_erase_of_ne hne).mpr hx⟩
    · exact ⟨l', hl', by rwa [Function.update_of_ne hll]⟩

private theorem activeNodes_erase_head {nl l z : ℕ} {ls : ℕ → List ℕ} {rest : List ℕ}
    (hl : l < nl) (heq : ls l = z :: rest)
    (hnd : (ls l).Nodup)
    (hdisj : ∀ l₁ < nl, ∀ l₂ < nl, l₁ ≠ l₂ → Disjoint (ls l₁).toFinset (ls l₂).toFinset) :
    activeNodes nl (Function.update ls l rest) = (activeNodes nl ls).erase z := by
  have hz : z ∈ ls l := heq ▸ List.mem_cons_self
  have her : (ls l).erase z = rest := by
    rw [heq]
    exact List.erase_cons_head z rest
  rw [← her]
  exact activeNodes_erase_mem hl hz hnd hdisj

/-! ## Section 5: `Memory.Prog` Operations and `FramedTriple` Specifications -/

/-- Query whether the pool has remaining node quota (`1` if `#act < c.cap`, `0` otherwise). -/
@[expose] def hasQuotaProg (c : DListPoolConfig) : Memory.Prog ℕ := do
  let hd ← Memory.read (c.base + c.freeHeadOff)
  let bp ← Memory.read (c.base + c.bumpOff)
  if hd ≠ 0 ∨ bp < c.cap then pure 1 else pure 0

/-- Query whether list `a.listId` is empty (`1` if empty, `0` otherwise). -/
@[expose] def isEmptyProg (a : DListListArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.listId < c.numLists then do
    let hd ← readPackedGenProg (((c.base, c.headOff), (c.ptrBits, c.w)), a.listId)
    if hd = 0 then pure 1 else pure 0
  else pure 0

/-- Allocate a fresh node and push it onto the front of list `a.listId`, returning its index. -/
def allocPushFrontProg (a : DListListArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.listId < c.numLists then do
    let z ← poolPopProg
      ⟨c.base, c.freeHeadOff, c.bumpOff, c.nextOff, c.ptrBits, c.w, c.cap⟩
    if z < c.cap then do
      writePackedGenProg ((((c.base, c.ownerOff), (c.ptrBits, c.w)), z), a.listId)
      let oldHead ← readPackedGenProg (((c.base, c.headOff), (c.ptrBits, c.w)), a.listId)
      writePackedGenProg ((((c.base, c.prevOff), (c.ptrBits, c.w)), z), 0)
      writePackedGenProg ((((c.base, c.nextOff), (c.ptrBits, c.w)), z), oldHead)
      if oldHead ≠ 0 ∧ oldHead ≤ c.cap then
        writePackedGenProg ((((c.base, c.prevOff), (c.ptrBits, c.w)), oldHead - 1), z + 1)
      else pure ()
      writePackedGenProg ((((c.base, c.headOff), (c.ptrBits, c.w)), a.listId), z + 1)
      pure z
    else pure 0
  else pure 0

/-- Pop the front node from non-empty list `a.listId`, return it to the freelist, and return its
index. -/
@[expose] def popFrontProg (a : DListListArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.listId < c.numLists then do
    let hdList ← readPackedGenProg (((c.base, c.headOff), (c.ptrBits, c.w)), a.listId)
    if 1 ≤ hdList ∧ hdList ≤ c.cap then do
      let z := hdList - 1
      let nxt ← readPackedGenProg (((c.base, c.nextOff), (c.ptrBits, c.w)), z)
      writePackedGenProg ((((c.base, c.headOff), (c.ptrBits, c.w)), a.listId), nxt)
      if nxt ≠ 0 ∧ nxt ≤ c.cap then
        writePackedGenProg ((((c.base, c.prevOff), (c.ptrBits, c.w)), nxt - 1), 0)
      else pure ()
      poolPushProg ⟨c.base, c.freeHeadOff, c.nextOff, c.ptrBits, c.w, z⟩
      pure z
    else pure 0
  else pure 0

/-- Unlink active node `a.node` from its list, push it onto the freelist, and return its owner
list ID. -/
@[expose] def removeProg (a : DListNodeArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.node < c.cap then do
    let z := a.node
    let l ← readPackedGenProg (((c.base, c.ownerOff), (c.ptrBits, c.w)), z)
    let pv ← readPackedGenProg (((c.base, c.prevOff), (c.ptrBits, c.w)), z)
    let nx ← readPackedGenProg (((c.base, c.nextOff), (c.ptrBits, c.w)), z)
    if nx ≠ 0 ∧ nx ≤ c.cap then
      writePackedGenProg ((((c.base, c.prevOff), (c.ptrBits, c.w)), nx - 1), pv)
    else pure ()
    if pv = 0 then
      if l < c.numLists then
        writePackedGenProg ((((c.base, c.headOff), (c.ptrBits, c.w)), l), nx)
      else pure ()
    else
      if pv ≤ c.cap then
        writePackedGenProg ((((c.base, c.nextOff), (c.ptrBits, c.w)), pv - 1), nx)
      else pure ()
    poolPushProg ⟨c.base, c.freeHeadOff, c.nextOff, c.ptrBits, c.w, z⟩
    pure l
  else pure 0

/-- Framed specification for `hasQuotaProg`: reads `freeHead` and `bump` in cost `2` with no
writes and returns `1` iff `#(activeNodes c.numLists ls) < c.cap`. -/
theorem framedTriple_hasQuotaProg {w : ℕ} {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {s : Memory.State} (henv : DListPoolEnv w c) (hall : c.Allocated s)
    (hrep : DListPoolRep c ls s.mem) :
    Memory.FramedTriple w s (hasQuotaProg c) 2 ∅ fun r s' =>
      r = (if #(activeNodes c.numLists ls) < c.cap then 1 else 0) ∧ s' = s := by
  have _ := henv.w_pos
  have ha0 : c.base + c.freeHeadOff < s.frontier := hall 0
  have ha1 : c.base + c.bumpOff < s.frontier := hall 1
  unfold hasQuotaProg
  framed_walk
  all_goals
    have hq := hrep.1.hasQuota_iff
    split_ifs <;> simp_all

/-- Framed specification for `isEmptyProg`: reads the packed head of list `a.listId` in cost `2`
with no writes and returns `1` iff `ls a.listId = []`. -/
theorem framedTriple_isEmptyProg {w : ℕ} {a : DListListArgs} {ls : ℕ → List ℕ}
    {s : Memory.State} (henv : DListPoolEnv w a.cfg) (hall : a.cfg.Allocated s)
    (hrep : DListPoolRep a.cfg ls s.mem) (hl : a.listId < a.cfg.numLists) :
    Memory.FramedTriple w s (isEmptyProg a) 2 ∅ fun r s' =>
      r = (if ls a.listId = [] then 1 else 0) ∧ s' = s := by
  have ha2 : a.cfg.base + a.cfg.headOff + packedWords a.cfg.numLists a.cfg.ptrBits w ≤
      s.frontier := by
    have h := hall 2
    rw [← henv.w_eq]
    exact h
  have hr := framedTriple_readPackedGen (w := w) (base := a.cfg.base) (offset := a.cfg.headOff)
    (N := a.cfg.numLists) (k := a.cfg.ptrBits) (idx := a.listId) (s := s)
    henv.w_pos hl ha2
  dsimp only [isEmptyProg]
  rw [ite_eq_left hl]
  framed_walk [henv.w_eq]
  all_goals
    have hch := (hrep.2.1 a.listId hl).2.1
    cases hls : ls a.listId with
    | nil =>
      rw [hls] at hch
      simp only [DListChain] at hch
      rw [henv.w_eq] at hch
      simp_all
    | cons y ys =>
      rw [hls] at hch
      rcases hch with ⟨hhd, _⟩
      rw [henv.w_eq] at hhd
      simp_all

private structure DListView where
  fh : ℕ
  bp : ℕ
  hd : ℕ → ℕ
  ow : ℕ → ℕ
  pv : ℕ → ℕ
  nx : ℕ → ℕ

private def DListView.ofMem (c : DListPoolConfig) (m : ℕ → ℕ) : DListView :=
  ⟨m (c.base + c.freeHeadOff), m (c.base + c.bumpOff),
    readPacked (c.base + c.headOff) c.ptrBits c.w m,
    readPacked (c.base + c.ownerOff) c.ptrBits c.w m,
    readPacked (c.base + c.prevOff) c.ptrBits c.w m,
    readPacked (c.base + c.nextOff) c.ptrBits c.w m⟩

private def DListView.Matches (c : DListPoolConfig) (v : DListView) (m : ℕ → ℕ) : Prop :=
  m (c.base + c.freeHeadOff) = v.fh ∧
  m (c.base + c.bumpOff) = v.bp ∧
  (∀ l < c.numLists, readPacked (c.base + c.headOff) c.ptrBits c.w m l = v.hd l) ∧
  (∀ x < c.cap, readPacked (c.base + c.ownerOff) c.ptrBits c.w m x = v.ow x) ∧
  (∀ x < c.cap, readPacked (c.base + c.prevOff) c.ptrBits c.w m x = v.pv x) ∧
  (∀ x < c.cap, readPacked (c.base + c.nextOff) c.ptrBits c.w m x = v.nx x)

private theorem DListView.ofMem_matches (c : DListPoolConfig) (m : ℕ → ℕ) :
    DListView.Matches c (DListView.ofMem c m) m :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem DListPoolRep.congr_view {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {m : ℕ → ℕ} (hm : DListView.Matches c v m)
    (hpool : PoolInv c.cap (activeNodes c.numLists ls) v.fh v.bp v.nx)
    (hlists : ∀ l < c.numLists, (ls l).Nodup ∧
      DListChain v.pv v.nx 0 (ls l) (v.hd l) ∧ ∀ z ∈ ls l, z < c.cap ∧ v.ow z = l)
    (hdisj : ∀ l₁ < c.numLists, ∀ l₂ < c.numLists, l₁ ≠ l₂ →
      Disjoint (ls l₁).toFinset (ls l₂).toFinset) :
    DListPoolRep c ls m := by
  rcases hm with ⟨hfh, hbp, hhd, hown, hprv, hnxt⟩
  dsimp only [DListPoolRep]
  refine ⟨?_, fun l hl => ?_, hdisj⟩
  · have hbp_le : v.bp ≤ c.cap := by
      rcases hpool with ⟨_, _, _, _, hle, _⟩
      exact hle
    rw [hfh, hbp]
    exact hpool.congr_next (fun x hx _ => (hnxt x (lt_of_lt_of_le hx hbp_le)).symm)
  · obtain ⟨hnd, hch, hmem⟩ := hlists l hl
    refine ⟨hnd, ?_, fun z hz => ⟨(hmem z hz).1, (hown z (hmem z hz).1).trans (hmem z hz).2⟩⟩
    rw [hhd l hl]
    exact hch.congr (fun x hx => ⟨(hprv x (hmem x hx).1).symm, (hnxt x (hmem x hx).1).symm⟩)

private theorem disjoint_update_subset {nl l : ℕ} {ls : ℕ → List ℕ} {ys : List ℕ}
    (hsub : ys.toFinset ⊆ (ls l).toFinset)
    (hdisj : ∀ l₁ < nl, ∀ l₂ < nl, l₁ ≠ l₂ → Disjoint (ls l₁).toFinset (ls l₂).toFinset) :
    ∀ l₁ < nl, ∀ l₂ < nl, l₁ ≠ l₂ →
      Disjoint (Function.update ls l ys l₁).toFinset (Function.update ls l ys l₂).toFinset := by
  intro l₁ hl₁ l₂ hl₂ hne
  have h1 : (Function.update ls l ys l₁).toFinset ⊆ (ls l₁).toFinset := by
    by_cases h : l₁ = l
    · subst h
      rw [Function.update_self]
      exact hsub
    · rw [Function.update_of_ne h]
  have h2 : (Function.update ls l ys l₂).toFinset ⊆ (ls l₂).toFinset := by
    by_cases h : l₂ = l
    · subst h
      rw [Function.update_self]
      exact hsub
    · rw [Function.update_of_ne h]
  exact Finset.disjoint_of_subset_left h1
    (Finset.disjoint_of_subset_right h2 (hdisj l₁ hl₁ l₂ hl₂ hne))

private theorem dListPoolRep_allocPushFront_view {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {m : ℕ → ℕ} {l z : ℕ}
    (hpool : PoolInv c.cap (insert z (activeNodes c.numLists ls)) v.fh v.bp v.nx)
    (hlists : ∀ l' < c.numLists, (ls l').Nodup ∧
      DListChain v.pv v.nx 0 (ls l') (v.hd l') ∧ ∀ x ∈ ls l', x < c.cap ∧ v.ow x = l')
    (hdisj : ∀ l₁ < c.numLists, ∀ l₂ < c.numLists, l₁ ≠ l₂ →
      Disjoint (ls l₁).toFinset (ls l₂).toFinset)
    (hl : l < c.numLists) (hz : z < c.cap) (hzact : z ∉ activeNodes c.numLists ls)
    (hm : DListView.Matches c
      { v with
        hd := Function.update v.hd l (z + 1),
        ow := Function.update v.ow z l,
        pv := Function.update (if v.hd l = 0 then v.pv
          else Function.update v.pv (v.hd l - 1) (z + 1)) z 0,
        nx := Function.update v.nx z (v.hd l) } m) :
    DListPoolRep c (Function.update ls l (z :: ls l)) m := by
  have hz_not : ∀ l' < c.numLists, z ∉ ls l' := fun l' hl' h =>
    hzact (mem_activeNodes_iff.mpr ⟨l', hl', h⟩)
  refine DListPoolRep.congr_view hm ?_ (fun l' hl' => ?_) (fun l₁ hl₁ l₂ hl₂ hne => ?_)
  · rw [activeNodes_insert hl]
    refine hpool.congr_next (fun x _ hxa => ?_)
    exact (Function.update_of_ne (fun h : x = z => hxa (h ▸ Finset.mem_insert_self _ _)) _ _).symm
  · obtain ⟨hnd, hch, hmem⟩ := hlists l' hl'
    by_cases hll : l' = l
    · subst hll
      rw [Function.update_self]
      dsimp only
      rw [Function.update_self]
      refine ⟨List.nodup_cons.mpr ⟨hz_not l' hl', hnd⟩,
        (hch.push_head hnd (hz_not l' hl')).2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hz, Function.update_self _ _ _⟩
      · have hne : x ≠ z := fun heq => hz_not l' hl' (heq ▸ hx)
        exact ⟨(hmem x hx).1, by
          rw [Function.update_of_ne hne]
          exact (hmem x hx).2⟩
    · rw [Function.update_of_ne hll]
      dsimp only
      rw [Function.update_of_ne hll]
      have hd := hdisj l hl l' hl' (Ne.symm hll)
      refine ⟨hnd, hch.congr (fun x hx => ?_), fun x hx => ⟨(hmem x hx).1, by
        rw [Function.update_of_ne (fun heq : x = z => hz_not l' hl' (heq ▸ hx))]
        exact (hmem x hx).2⟩⟩
      have hxz : x ≠ z := fun heq => hz_not l' hl' (heq ▸ hx)
      have hxp : v.hd l ≠ 0 → x ≠ v.hd l - 1 := fun h0 heq => Finset.disjoint_left.mp hd
        (List.mem_toFinset.mpr (((hlists l hl).2.1.push_head (hlists l hl).1 (hz_not l hl)).1 h0))
        (List.mem_toFinset.mpr (heq ▸ hx))
      refine ⟨?_, (Function.update_of_ne hxz _ _).symm⟩
      rw [Function.update_of_ne hxz]
      split_ifs with h0
      · rfl
      · exact (Function.update_of_ne (hxp h0) _ _).symm
  · by_cases h1 : l₁ = l <;> by_cases h2 : l₂ = l
    · exact absurd (h1.trans h2.symm) hne
    · subst h1
      rw [Function.update_self, Function.update_of_ne h2, List.toFinset_cons]
      exact Finset.disjoint_insert_left.mpr
        ⟨(List.mem_toFinset.mp · |> fun h => absurd h (hz_not l₂ hl₂)),
         hdisj l₁ hl₁ l₂ hl₂ hne⟩
    · subst h2
      rw [Function.update_self, Function.update_of_ne h1, List.toFinset_cons]
      exact Finset.disjoint_insert_right.mpr
        ⟨(List.mem_toFinset.mp · |> fun h => absurd h (hz_not l₁ hl₁)),
         hdisj l₁ hl₁ l₂ hl₂ hne⟩
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hdisj l₁ hl₁ l₂ hl₂ hne

private theorem DListPoolRep.view_pool {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {m : ℕ → ℕ} (hrep : DListPoolRep c ls m)
    (hv : DListView.Matches c v m) :
    PoolInv c.cap (activeNodes c.numLists ls) v.fh v.bp v.nx := by
  have hbp_le : v.bp ≤ c.cap := by
    rcases hrep.1 with ⟨_, _, _, _, hle, _⟩
    exact hv.2.1 ▸ hle
  exact (hv.1 ▸ hv.2.1 ▸ hrep.1).congr_next (fun x hx _ =>
    hv.2.2.2.2.2 x (lt_of_lt_of_le hx hbp_le))

private theorem DListPoolRep.view_list {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {m : ℕ → ℕ} (hrep : DListPoolRep c ls m)
    (hv : DListView.Matches c v m) {l : ℕ} (hl : l < c.numLists) :
    (ls l).Nodup ∧ DListChain v.pv v.nx 0 (ls l) (v.hd l) ∧
      ∀ x ∈ ls l, x < c.cap ∧ v.ow x = l := by
  obtain ⟨hnd, hch, hmem⟩ := hrep.2.1 l hl
  refine ⟨hnd, ?_, fun x hx => ⟨(hmem x hx).1, (hv.2.2.2.1 x (hmem x hx).1).symm.trans
    (hmem x hx).2⟩⟩
  rw [← hv.2.2.1 l hl]
  exact hch.congr (fun x hx =>
    ⟨hv.2.2.2.2.1 x (hmem x hx).1, hv.2.2.2.2.2 x (hmem x hx).1⟩)

private theorem DListPoolRep.freeHead_lt_pow {w : ℕ} {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {m : ℕ → ℕ} {fh : ℕ} (henv : DListPoolEnv w c) (hrep : DListPoolRep c ls m)
    (hfh : m (c.base + c.freeHeadOff) = fh) : fh < 2 ^ c.ptrBits := by
  rcases hrep.1 with ⟨_, _, _, _, hle, _⟩
  exact lt_of_le_of_lt (hfh ▸ (PoolInv.freeHead_le hrep.1).trans hle) henv.cap_lt

private theorem dlist_ptr_le_cap {c : DListPoolConfig} {ls : ℕ → List ℕ} {ow : ℕ → ℕ}
    {l x : ℕ} (hmem : ∀ y ∈ ls l, y < c.cap ∧ ow y = l) (hx : x ≠ 0 → x - 1 ∈ ls l) :
    x ≤ c.cap := by
  by_cases h0 : x = 0
  · omega
  · have := (hmem (x - 1) (hx h0)).1
    omega

private theorem dListPoolRep_popFront_view {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {m : ℕ → ℕ} {l z : ℕ} {rest : List ℕ}
    (hrep : DListPoolRep c ls m) (hv : DListView.Matches c v m)
    (hl : l < c.numLists) (hls : ls l = z :: rest) :
    ∀ m', DListView.Matches c
      { v with
        fh := z + 1,
        hd := Function.update v.hd l (v.nx z),
        pv := if v.nx z = 0 then v.pv else Function.update v.pv (v.nx z - 1) 0,
        nx := Function.update v.nx z v.fh } m' →
    DListPoolRep c (Function.update ls l rest) m' := by
  intro m' hm'
  obtain ⟨hnd_l, hch_l, hmem_l⟩ := hrep.view_list hv hl
  have hz_mem : z ∈ ls l := hls ▸ List.mem_cons_self
  rw [hls] at hnd_l hch_l
  obtain ⟨_, hnxt_mem, hch_pop⟩ := DListChain.pop_head hnd_l hch_l
  have hsub_rest : rest.toFinset ⊆ (ls l).toFinset := fun x hx =>
    hls ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))
  refine DListPoolRep.congr_view hm' ?_ (fun l' hl' => ?_)
    (disjoint_update_subset hsub_rest hrep.2.2)
  · rw [activeNodes_erase_head hl hls (hrep.2.1 l hl).1 hrep.2.2]
    exact ((hrep.view_pool hv).free (mem_activeNodes_iff.mpr ⟨l, hl, hz_mem⟩)).2
  · obtain ⟨hnd', hch', hmem'⟩ := hrep.view_list hv hl'
    by_cases hll : l' = l
    · subst hll
      rw [Function.update_self]
      dsimp only
      rw [Function.update_self]
      refine ⟨(List.nodup_cons.mp hnd_l).2, hch_pop.congr (fun x hx => ⟨rfl, ?_⟩), fun x hx =>
        hmem' x (hls ▸ List.mem_cons_of_mem _ hx)⟩
      exact (Function.update_of_ne (fun heq : x = z =>
        (List.nodup_cons.mp hnd_l).1 (heq ▸ hx)) _ _).symm
    · rw [Function.update_of_ne hll]
      dsimp only
      rw [Function.update_of_ne hll]
      have hd := hrep.2.2 l hl l' hl' (Ne.symm hll)
      refine ⟨hnd', hch'.congr (fun x hx => ⟨?_, ?_⟩), hmem'⟩
      · have hxn : v.nx z ≠ 0 → x ≠ v.nx z - 1 := fun h0 heq => Finset.disjoint_left.mp hd
          (List.mem_toFinset.mpr (hls ▸ List.mem_cons_of_mem _ (hnxt_mem h0)))
          (List.mem_toFinset.mpr (heq ▸ hx))
        split_ifs with h0
        · rfl
        · exact (Function.update_of_ne (hxn h0) _ _).symm
      · have hxz : x ≠ z := fun heq => Finset.disjoint_left.mp hd
          (List.mem_toFinset.mpr hz_mem) (List.mem_toFinset.mpr (heq ▸ hx))
        exact (Function.update_of_ne hxz _ _).symm

private theorem dListPoolRep_remove_pool {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {l z : ℕ} (hpool : PoolInv c.cap (activeNodes c.numLists ls) v.fh v.bp v.nx)
    (hdisj : ∀ l₁ < c.numLists, ∀ l₂ < c.numLists, l₁ ≠ l₂ →
      Disjoint (ls l₁).toFinset (ls l₂).toFinset)
    (hnd_l : (ls l).Nodup) (hl : l < c.numLists) (hz : z ∈ ls l)
    (hpv_mem : v.pv z ≠ 0 → v.pv z - 1 ≠ z ∧ v.pv z - 1 ∈ (ls l).erase z) :
    PoolInv c.cap (activeNodes c.numLists (Function.update ls l ((ls l).erase z))) (z + 1) v.bp
      (Function.update (if v.pv z = 0 then v.nx
        else Function.update v.nx (v.pv z - 1) (v.nx z)) z v.fh) := by
  rw [activeNodes_erase_mem hl hz hnd_l hdisj]
  refine (hpool.free (mem_activeNodes_iff.mpr ⟨l, hl, hz⟩)).2.congr_next (fun x _ hxa => ?_)
  by_cases hxz : x = z
  · subst hxz
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hxz, Function.update_of_ne hxz]
    split_ifs with hp0
    · rfl
    · have hne_pv : x ≠ v.pv z - 1 := fun heq => hxa (heq ▸ Finset.mem_erase.mpr
        ⟨(hpv_mem hp0).1, mem_activeNodes_iff.mpr
          ⟨l, hl, List.mem_of_mem_erase (hpv_mem hp0).2⟩⟩)
      rw [Function.update_of_ne hne_pv]

private theorem dListPoolRep_remove_view {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {m : ℕ → ℕ} {l z : ℕ}
    (hrep : DListPoolRep c ls m) (hv : DListView.Matches c v m)
    (hl : l < c.numLists) (hz : z ∈ ls l) :
    ∀ m', DListView.Matches c
      { v with
        fh := z + 1,
        hd := if v.pv z = 0 then Function.update v.hd l (v.nx z) else v.hd,
        pv := if v.nx z = 0 then v.pv else Function.update v.pv (v.nx z - 1) (v.pv z),
        nx := Function.update (if v.pv z = 0 then v.nx
          else Function.update v.nx (v.pv z - 1) (v.nx z)) z v.fh } m' →
    DListPoolRep c (Function.update ls l ((ls l).erase z)) m' := by
  intro m' hm'
  obtain ⟨hnd_l, hch_l, _⟩ := hrep.view_list hv hl
  obtain ⟨hpv_mem, hnx_mem, hch_unl⟩ := DListChain.unlink hnd_l hz hch_l
  have hsub_er : ((ls l).erase z).toFinset ⊆ (ls l).toFinset := fun _ hx =>
    List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hx))
  refine DListPoolRep.congr_view hm'
    (dListPoolRep_remove_pool (hrep.view_pool hv) hrep.2.2 hnd_l hl hz hpv_mem)
    (fun l' hl' => ?_) (disjoint_update_subset hsub_er hrep.2.2)
  obtain ⟨hnd', hch', hmem'⟩ := hrep.view_list hv hl'
  by_cases hll : l' = l
  · subst hll
    rw [Function.update_self]
    dsimp only
    rw [show (if v.pv z = 0 then Function.update v.hd l' (v.nx z) else v.hd) l' =
        if v.pv z = 0 then v.nx z else v.hd l' by split_ifs <;> simp]
    refine ⟨hnd'.erase z, hch_unl.congr (fun x hx => ⟨rfl, ?_⟩), fun x hx =>
      hmem' x (List.mem_of_mem_erase hx)⟩
    exact (Function.update_of_ne (fun heq : x = z => hnd'.not_mem_erase (heq ▸ hx)) _ _).symm
  · rw [Function.update_of_ne hll]
    dsimp only
    rw [show (if v.pv z = 0 then Function.update v.hd l (v.nx z) else v.hd) l' = v.hd l' by
      split_ifs <;> simp [Function.update_of_ne hll]]
    have hd := hrep.2.2 l hl l' hl' (Ne.symm hll)
    refine ⟨hnd', hch'.congr (fun x hx => ⟨?_, ?_⟩), hmem'⟩
    · have hxn : v.nx z ≠ 0 → x ≠ v.nx z - 1 := fun h0 heq => Finset.disjoint_left.mp hd
        (List.mem_toFinset.mpr (List.mem_of_mem_erase (hnx_mem h0).2))
        (List.mem_toFinset.mpr (heq ▸ hx))
      split_ifs with h0
      · rfl
      · exact (Function.update_of_ne (hxn h0) _ _).symm
    · have hxz : x ≠ z := fun heq => Finset.disjoint_left.mp hd
        (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr (heq ▸ hx))
      have hxp : v.pv z ≠ 0 → x ≠ v.pv z - 1 := fun h0 heq => Finset.disjoint_left.mp hd
        (List.mem_toFinset.mpr (List.mem_of_mem_erase (hpv_mem h0).2))
        (List.mem_toFinset.mpr (heq ▸ hx))
      rw [Function.update_of_ne hxz]
      split_ifs with h0
      · rfl
      · exact (Function.update_of_ne (hxp h0) _ _).symm

private inductive DListSlot
  | head | owner | prev | next

private def DListSlot.reg : DListSlot → Fin 6
  | .head => 2 | .owner => 3 | .prev => 4 | .next => 5

private def DListSlot.off (c : DListPoolConfig) : DListSlot → ℕ
  | .head => c.headOff | .owner => c.ownerOff | .prev => c.prevOff | .next => c.nextOff

private def DListSlot.len (c : DListPoolConfig) : DListSlot → ℕ
  | .head => c.numLists | .owner => c.cap | .prev => c.cap | .next => c.cap

private def DListSlot.upd (v : DListView) (idx val : ℕ) : DListSlot → DListView
  | .head => { v with hd := Function.update v.hd idx val }
  | .owner => { v with ow := Function.update v.ow idx val }
  | .prev => { v with pv := Function.update v.pv idx val }
  | .next => { v with nx := Function.update v.nx idx val }

private theorem framedTriple_dlistWrite {w : ℕ} {c : DListPoolConfig} {v : DListView}
    {idx val : ℕ} {s : Memory.State} (sl : DListSlot) (henv : DListPoolEnv w c)
    (hwf : Memory.WellFormed w s) (hall : c.Allocated s) (hv : DListView.Matches c v s.mem)
    (hidx : idx < sl.len c) (hval : val < 2 ^ c.ptrBits) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((c.base, sl.off c), (c.ptrBits, c.w)), idx), val))
      4 c.footprint fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        DListView.Matches c (sl.upd v idx val) s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  have hi : c.region sl.reg =
      (c.base + sl.off c, c.base + sl.off c + packedWords (sl.len c) c.ptrBits c.w) := by
    cases sl <;> rfl
  refine (framedTriple_regionWritePacked henv.w_eq henv.w_pos henv.ptrBits_le hwf hall
    sl.reg hi hidx).mono le_rfl fun _ s' ⟨hmem', hfr', hwf'⟩ => ?_
  have hother := region_writePacked_mem_ne hw_c henv.disjoint hi hmem' hidx
  obtain ⟨hfh, hbp⟩ := (region_writePacked_wordPair_eq hw_c henv.disjoint hi hmem' hidx 0 1
    (by cases sl <;> decide) (by cases sl <;> decide) rfl rfl hv.1 hv.2.1)
  cases sl
  · exact ⟨hfr', hwf', hfh, hbp,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.hd s.mem (hv.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.ow s.mem (hv.2.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.pv s.mem (hv.2.2.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.nx s.mem (hv.2.2.2.2.2 x hx)⟩

private theorem framedTriple_writePrev_ite {w : ℕ} {c : DListPoolConfig} {v : DListView}
    {P : Prop} [Decidable P] {z val : ℕ} {s : Memory.State}
    (henv : DListPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : DListView.Matches c v s.mem) (hz : P → z < c.cap) (hval : P → val < 2 ^ c.ptrBits) :
    Memory.FramedTriple w s (if P then
        writePackedGenProg ((((c.base, c.prevOff), (c.ptrBits, c.w)), z), val) else pure ())
      4 c.footprint fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        DListView.Matches c { v with pv := if P then Function.update v.pv z val else v.pv }
          s'.mem := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP]
    exact framedTriple_dlistWrite .prev henv hwf hall hv (hz hP) (hval hP)
  · rw [ite_eq_right hP, ite_eq_right hP]
    exact FramedTriple.pure ⟨rfl, hwf, hv⟩

private theorem framedTriple_pushFreelist {w : ℕ} {c : DListPoolConfig}
    {v : DListView} {z : ℕ} {s : Memory.State} (henv : DListPoolEnv w c)
    (hwf : Memory.WellFormed w s) (hall : c.Allocated s) (hv : DListView.Matches c v s.mem)
    (hz_cap : z < c.cap) (hfh_lt : v.fh < 2 ^ c.ptrBits) :
    Memory.FramedTriple w s
      (poolPushProg ⟨c.base, c.freeHeadOff, c.nextOff, c.ptrBits, c.w, z⟩)
      6 c.footprint fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        DListView.Matches c { v with fh := z + 1, nx := Function.update v.nx z v.fh } s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  refine (framedTriple_poolPushProg (R := c.region) 0 5 (by decide) henv.w_eq henv.w_pos
    henv.ptrBits_le henv.cap_lt hwf hall henv.disjoint rfl rfl hz_cap (hv.1.symm ▸ hfh_lt)).mono
    le_rfl fun _ s' ⟨hfr', hwf', hfh', hnx', hmem'⟩ => ⟨hfr', hwf', hfh',
      (hmem' 1 (by decide) (by decide) _ le_rfl (Nat.lt_succ_self _)).trans hv.2.1,
      fun l hl => (readPacked_congr hw_c (fun _ ha =>
        hmem' 2 (by decide) (by decide) _ ha.1 ha.2) hl).trans (hv.2.2.1 l hl),
      fun x hx => (readPacked_congr hw_c (fun _ ha =>
        hmem' 3 (by decide) (by decide) _ ha.1 ha.2) hx).trans (hv.2.2.2.1 x hx),
      fun x hx => (readPacked_congr hw_c (fun _ ha =>
        hmem' 4 (by decide) (by decide) _ ha.1 ha.2) hx).trans (hv.2.2.2.2.1 x hx),
      fun x hx => (hnx' x hx).trans (by
        by_cases hxz : x = z
        · subst hxz
          simp [hv.1]
        · simp [Function.update_of_ne hxz, hv.2.2.2.2.2 x hx])⟩

private theorem allocPushFront_hd_prop {c : DListPoolConfig} {ls : ℕ → List ℕ}
    {v : DListView} {l z : ℕ} (hl : l < c.numLists) (hz : z ∉ activeNodes c.numLists ls)
    (hlist : (ls l).Nodup ∧ DListChain v.pv v.nx 0 (ls l) (v.hd l) ∧
      ∀ x ∈ ls l, x < c.cap ∧ v.ow x = l) :
    v.hd l ≤ c.cap ∧ (v.hd l ≠ 0 → z ≠ v.hd l - 1) := by
  rcases hlist with ⟨_, hch, hmem⟩
  cases hls : ls l with
  | nil =>
    simp only [hls, DListChain] at hch
    exact ⟨by omega, fun _ => by omega⟩
  | cons y ys =>
    simp only [hls, DListChain] at hch
    have := (hmem _ (hls ▸ List.mem_cons_self)).1
    exact ⟨by omega, fun _ heq => hz (mem_activeNodes_iff.mpr
      ⟨l, hl, hls ▸ (show z = y by omega) ▸ List.mem_cons_self⟩)⟩

/-- Framed specification for `allocPushFrontProg`: allocates an unused node `z < c.cap`,
inserts it at the front of list `a.listId`, preserves the frontier and `WellFormed w`, and runs
in cost at most `27`. -/
theorem framedTriple_allocPushFrontProg {w : ℕ} {a : DListListArgs} {ls : ℕ → List ℕ}
    {s : Memory.State} (henv : DListPoolEnv w a.cfg) (hwf : Memory.WellFormed w s)
    (hall : a.cfg.Allocated s) (hrep : DListPoolRep a.cfg ls s.mem)
    (hl : a.listId < a.cfg.numLists) (hlt : #(activeNodes a.cfg.numLists ls) < a.cfg.cap) :
    Memory.FramedTriple w s (allocPushFrontProg a) 27 a.cfg.footprint fun z s' =>
      z < a.cfg.cap ∧ z ∉ activeNodes a.cfg.numLists ls ∧
      DListPoolRep a.cfg (Function.update ls a.listId (z :: ls a.listId)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  obtain ⟨z, s₁, -, -, hpop, -, hzcap, hzact, hfr₁, hwf₁, hpool₁, hmem₁⟩ :=
    (framedTriple_poolPopProg (R := a.cfg.region) 0 1 5 (by decide) (by decide) (by decide)
      henv.w_eq henv.w_pos henv.ptrBits_le henv.cap_lt hwf hall henv.disjoint rfl rfl rfl
      hrep.1 hlt).exists_eq
  have hw_c : 0 < a.cfg.w := henv.w_eq ▸ henv.w_pos
  have hall₁ : a.cfg.Allocated s₁ := hall.mono (by rw [hfr₁])
  let v₁ := DListView.ofMem a.cfg s₁.mem
  have hv₁ : DListView.Matches a.cfg v₁ s₁.mem := DListView.ofMem_matches a.cfg s₁.mem
  have hlists₁ : ∀ l' < a.cfg.numLists, (ls l').Nodup ∧
      DListChain v₁.pv v₁.nx 0 (ls l') (v₁.hd l') ∧
      ∀ x ∈ ls l', x < a.cfg.cap ∧ v₁.ow x = l' := fun l' hl' => by
    obtain ⟨hnd, hch, hmem⟩ := hrep.view_list (DListView.ofMem_matches a.cfg s.mem) hl'
    have ho : ∀ x ∈ ls l', x < a.cfg.cap ∧ v₁.ow x = l' := fun x hx => ⟨(hmem x hx).1,
      (region_readPacked_of_mem_eq hw_c (hmem₁ 3 (by decide) (by decide)) rfl (hmem x hx).1).trans
        (hmem x hx).2⟩
    refine ⟨hnd, ?_, ho⟩
    dsimp only [v₁, DListView.ofMem]
    rw [region_readPacked_of_mem_eq hw_c (hmem₁ 2 (by decide) (by decide)) rfl hl']
    exact hch.congr (fun x hx => ⟨
      (region_readPacked_of_mem_eq hw_c (hmem₁ 4 (by decide) (by decide)) rfl (hmem x hx).1).symm,
      (region_readPacked_of_mem_eq hw_c (hmem₁ 5 (by decide) (by decide)) rfl (hmem x hx).1).symm⟩)
  obtain ⟨hold_le, hold_ne⟩ := allocPushFront_hd_prop hl hzact (hlists₁ a.listId hl)
  obtain ⟨_, s₂, -, -, hw_ow, -, hfr₂, hwf₂, hv₂⟩ :=
    (framedTriple_dlistWrite .owner henv hwf₁ hall₁ hv₁ hzcap
      (lt_of_lt_of_le hl henv.numLists_le)).exists_eq
  have hall₂ : a.cfg.Allocated s₂ := hall₁.mono (by rw [hfr₂])
  have hr_hd := framedTriple_regionReadPacked henv.w_eq henv.w_pos hall₂ 2 rfl hl
  obtain ⟨_, s₃, -, -, hw_pv, -, hfr₃, hwf₃, hv₃⟩ :=
    (framedTriple_dlistWrite .prev henv hwf₂ hall₂ hv₂ hzcap (Nat.two_pow_pos _)).exists_eq
  have hall₃ : a.cfg.Allocated s₃ := hall₂.mono (by rw [hfr₃])
  obtain ⟨_, s₄, -, -, hw_nx, -, hfr₄, hwf₄, hv₄⟩ :=
    (framedTriple_dlistWrite .next henv hwf₃ hall₃ hv₃ hzcap
      (lt_of_le_of_lt hold_le henv.cap_lt)).exists_eq
  have hall₄ : a.cfg.Allocated s₄ := hall₃.mono (by rw [hfr₄])
  obtain ⟨_, s₅, -, -, hw_ite, -, hfr₅, hwf₅, hv₅⟩ := (framedTriple_writePrev_ite
    (P := v₁.hd a.listId ≠ 0 ∧ v₁.hd a.listId ≤ a.cfg.cap) (z := v₁.hd a.listId - 1)
    (val := z + 1) henv hwf₄ hall₄ hv₄ (fun h => by omega) (fun _ => by
      have := henv.cap_lt
      omega)).exists_eq
  have hall₅ : a.cfg.Allocated s₅ := hall₄.mono (by rw [hfr₅])
  obtain ⟨_, s₆, -, -, hw_hd, -, hfr₆, hwf₆, hv₆⟩ :=
    (framedTriple_dlistWrite .head (val := z + 1) henv hwf₅ hall₅ hv₅ hl (by
      have := henv.cap_lt
      omega)).exists_eq
  dsimp only [allocPushFrontProg]
  framed_triple [hl, hzcap, hv₂.2.2.1 a.listId hl, ite_bind_pure_eq]
  refine ⟨hzcap, hzact, ?_, hfr₆.trans (hfr₅.trans (hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)))),
    hwf₆⟩
  refine dListPoolRep_allocPushFront_view (hpool₁.congr_next (fun _ _ _ => rfl)) hlists₁ hrep.2.2
    hl hzcap hzact ?_
  dsimp only [DListSlot.upd] at hv₆
  by_cases h0 : v₁.hd a.listId = 0
  · simp only [h0, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hv₆ ⊢
    exact hv₆
  · simp only [h0, ne_eq, not_false_eq_true, hold_le, and_self, ↓reduceIte] at hv₆ ⊢
    simpa only [Function.update_comm (hold_ne h0)] using hv₆

/-- Framed specification for `popFrontProg`: removes and returns the head `z` of non-empty
list `a.listId`, pushes `z` onto the freelist, preserves the frontier and `WellFormed w`, and runs
in cost at most `18`. -/
theorem framedTriple_popFrontProg {w : ℕ} {a : DListListArgs} {ls : ℕ → List ℕ}
    {z : ℕ} {rest : List ℕ} {s : Memory.State} (henv : DListPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : DListPoolRep a.cfg ls s.mem)
    (hl : a.listId < a.cfg.numLists) (hls : ls a.listId = z :: rest) :
    Memory.FramedTriple w s (popFrontProg a) 18 a.cfg.footprint fun r s' =>
      r = z ∧ DListPoolRep a.cfg (Function.update ls a.listId rest) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let v := DListView.ofMem a.cfg s.mem
  have hv : DListView.Matches a.cfg v s.mem := DListView.ofMem_matches a.cfg s.mem
  have hz_cap : z < a.cfg.cap := ((hrep.2.1 a.listId hl).2.2 z (hls ▸ List.mem_cons_self)).1
  have hhd_eq : v.hd a.listId = z + 1 := (hls ▸ (hrep.2.1 a.listId hl).2.1).1
  obtain ⟨_, hnxt_mem, _⟩ := DListChain.pop_head (hls ▸ (hrep.2.1 a.listId hl).1)
    (hls ▸ (hrep.2.1 a.listId hl).2.1)
  have hnxt_le : v.nx z ≤ a.cfg.cap :=
    dlist_ptr_le_cap (hrep.2.1 a.listId hl).2.2
      (fun h0 => hls ▸ List.mem_cons_of_mem _ (hnxt_mem h0))
  have hr_hd := framedTriple_regionReadPacked henv.w_eq henv.w_pos hall 2 rfl hl
  have hr_nx := framedTriple_regionReadPacked henv.w_eq henv.w_pos hall 5 rfl hz_cap
  obtain ⟨_, s₁, -, -, hw_hd, -, hfr₁, hwf₁, hv₁⟩ :=
    (framedTriple_dlistWrite .head henv hwf hall hv hl
      (lt_of_le_of_lt hnxt_le henv.cap_lt)).exists_eq
  have hall₁ : a.cfg.Allocated s₁ := hall.mono (by rw [hfr₁])
  obtain ⟨_, s₂, -, -, hw_pv, -, hfr₂, hwf₂, hv₂⟩ := (framedTriple_writePrev_ite
    (P := v.nx z ≠ 0 ∧ v.nx z ≤ a.cfg.cap) (z := v.nx z - 1) (val := 0) henv hwf₁ hall₁ hv₁
    (fun h => by omega) (fun _ => Nat.two_pow_pos _)).exists_eq
  have hall₂ : a.cfg.Allocated s₂ := hall₁.mono (by rw [hfr₂])
  obtain ⟨_, s₃, -, -, hpush, -, hfr₃, hwf₃, hv₃⟩ := (framedTriple_pushFreelist henv hwf₂ hall₂
    hv₂ hz_cap (hrep.freeHead_lt_pow henv hv.1)).exists_eq
  dsimp only [popFrontProg]
  framed_triple [hl, hv.2.2.1 a.listId hl, hhd_eq,
    show z + 1 ≠ 0 ∧ z + 1 ≤ a.cfg.cap from ⟨by omega, by omega⟩, Nat.add_sub_cancel,
    hv.2.2.2.2.2 z hz_cap, ite_bind_pure_eq]
  refine ⟨rfl, dListPoolRep_popFront_view hrep hv hl hls s₃.mem ?_,
    hfr₃.trans (hfr₂.trans hfr₁), hwf₃⟩
  dsimp only [DListSlot.upd] at hv₃
  by_cases h0 : v.nx z = 0
  · simp only [h0, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hv₃ ⊢
    exact hv₃
  · simp only [h0, ne_eq, not_false_eq_true, hnxt_le, and_self, ↓reduceIte] at hv₃ ⊢
    exact hv₃

private theorem framedTriple_removeProg_link {w : ℕ} {c : DListPoolConfig} {v : DListView}
    {l z : ℕ} {s : Memory.State} (henv : DListPoolEnv w c) (hwf : Memory.WellFormed w s)
    (hall : c.Allocated s)
    (hv : DListView.Matches c (if v.nx z = 0 then v else
      { v with pv := Function.update v.pv (v.nx z - 1) (v.pv z) }) s.mem)
    (hl : l < c.numLists) (hpv_le : v.pv z ≤ c.cap) (hnx_le : v.nx z ≤ c.cap) :
    Memory.FramedTriple w s (if v.pv z = 0 then
        if l < c.numLists then writePackedGenProg ((((c.base, c.headOff), (c.ptrBits, c.w)), l),
          v.nx z) else pure ()
      else if v.pv z ≤ c.cap then writePackedGenProg ((((c.base, c.nextOff), (c.ptrBits, c.w)),
          v.pv z - 1), v.nx z) else pure ()) 4 c.footprint fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        DListView.Matches c { (if v.nx z = 0 then v else
          { v with pv := Function.update v.pv (v.nx z - 1) (v.pv z) }) with
          hd := if v.pv z = 0 then Function.update v.hd l (v.nx z) else v.hd,
          nx := if v.pv z = 0 then v.nx else Function.update v.nx (v.pv z - 1)
            (v.nx z) } s'.mem := by
  let v₁ := if v.nx z = 0 then v else { v with pv := Function.update v.pv (v.nx z - 1) (v.pv z) }
  have hv₁ : DListView.Matches c v₁ s.mem := hv
  by_cases hp0 : v.pv z = 0
  · simp only [hp0, ↓reduceIte, ite_eq_left hl]
    have h := framedTriple_dlistWrite .head henv hwf hall hv₁ hl (lt_of_le_of_lt hnx_le henv.cap_lt)
    refine h.mono le_rfl fun _ _ ⟨hfr, hwf', hv'⟩ => ⟨hfr, hwf', ?_⟩
    dsimp only [DListSlot.upd] at hv'
    by_cases hn0 : v.nx z = 0 <;> simp_all [v₁]
  · simp only [hp0, ↓reduceIte, ite_eq_left hpv_le]
    have h := framedTriple_dlistWrite .next (idx := v.pv z - 1) henv hwf hall hv₁
      (show v.pv z - 1 < DListSlot.len c .next by
        dsimp only [DListSlot.len]
        omega)
      (lt_of_le_of_lt hnx_le henv.cap_lt)
    refine h.mono le_rfl fun _ _ ⟨hfr, hwf', hv'⟩ => ⟨hfr, hwf', ?_⟩
    dsimp only [DListSlot.upd] at hv'
    by_cases hn0 : v.nx z = 0 <;> simp_all [v₁]

/-- Framed specification for `removeProg`: unlinks active node `a.node` from its owner list `l`,
pushes `a.node` onto the freelist, returns `l`, preserves the frontier and `WellFormed w`, and
runs in cost at most `20`. -/
theorem framedTriple_removeProg {w : ℕ} {a : DListNodeArgs} {ls : ℕ → List ℕ} {l : ℕ}
    {s : Memory.State} (henv : DListPoolEnv w a.cfg) (hwf : Memory.WellFormed w s)
    (hall : a.cfg.Allocated s) (hrep : DListPoolRep a.cfg ls s.mem)
    (hl : l < a.cfg.numLists) (hz : a.node ∈ ls l) :
    Memory.FramedTriple w s (removeProg a) 20 a.cfg.footprint fun r s' =>
      r = l ∧ DListPoolRep a.cfg (Function.update ls l ((ls l).erase a.node)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let v := DListView.ofMem a.cfg s.mem
  have hv : DListView.Matches a.cfg v s.mem := DListView.ofMem_matches a.cfg s.mem
  have hz_cap : a.node < a.cfg.cap := ((hrep.2.1 l hl).2.2 a.node hz).1
  have hown_eq : v.ow a.node = l := ((hrep.2.1 l hl).2.2 a.node hz).2
  obtain ⟨hpv_mem, hnx_mem, _⟩ := DListChain.unlink (hrep.2.1 l hl).1 hz (hrep.2.1 l hl).2.1
  have hpv_le : v.pv a.node ≤ a.cfg.cap := dlist_ptr_le_cap (hrep.2.1 l hl).2.2
    (fun h0 => List.mem_of_mem_erase (hpv_mem h0).2)
  have hnx_le : v.nx a.node ≤ a.cfg.cap := dlist_ptr_le_cap (hrep.2.1 l hl).2.2
    (fun h0 => List.mem_of_mem_erase (hnx_mem h0).2)
  have hr_ow := framedTriple_regionReadPacked henv.w_eq henv.w_pos hall 3 rfl hz_cap
  have hr_pv := framedTriple_regionReadPacked henv.w_eq henv.w_pos hall 4 rfl hz_cap
  have hr_nx := framedTriple_regionReadPacked henv.w_eq henv.w_pos hall 5 rfl hz_cap
  obtain ⟨_, s₁, -, -, hw_pv, -, hfr₁, hwf₁, hv₁⟩ := (framedTriple_writePrev_ite
    (P := v.nx a.node ≠ 0 ∧ v.nx a.node ≤ a.cfg.cap) (z := v.nx a.node - 1) (val := v.pv a.node)
    henv hwf hall hv (fun h => by omega) (fun _ => lt_of_le_of_lt hpv_le henv.cap_lt)).exists_eq
  have hall₁ : a.cfg.Allocated s₁ := hall.mono (by rw [hfr₁])
  have hv₁' : DListView.Matches a.cfg (if v.nx a.node = 0 then v else
      { v with pv := Function.update v.pv (v.nx a.node - 1) (v.pv a.node) }) s₁.mem := by
    by_cases hn0 : v.nx a.node = 0 <;> simp_all
  obtain ⟨_, s₂, -, -, hw_lk, -, hfr₂, hwf₂, hv₂⟩ :=
    (framedTriple_removeProg_link (l := l) (z := a.node) henv hwf₁ hall₁ hv₁' hl hpv_le
      hnx_le).exists_eq
  have hall₂ : a.cfg.Allocated s₂ := hall₁.mono (by rw [hfr₂])
  obtain ⟨_, s₃, -, -, hpush, -, hfr₃, hwf₃, hv₃⟩ := (framedTriple_pushFreelist henv hwf₂ hall₂ hv₂
    hz_cap (by split_ifs <;> exact hrep.freeHead_lt_pow henv hv.1)).exists_eq
  dsimp only [removeProg]
  framed_triple [hz_cap, hv.2.2.2.1 a.node hz_cap, hown_eq, hv.2.2.2.2.1 a.node hz_cap,
    hv.2.2.2.2.2 a.node hz_cap, ite_bind_pure_eq, ← ite_bind]
  refine ⟨rfl, dListPoolRep_remove_view hrep hv hl hz s₃.mem ?_,
    hfr₃.trans (hfr₂.trans hfr₁), hwf₃⟩
  dsimp only [DListSlot.upd] at hv₃
  by_cases hn0 : v.nx a.node = 0
  · simp only [hn0, ↓reduceIte] at hv₃ ⊢
    exact hv₃
  · simp only [hn0, ↓reduceIte] at hv₃ ⊢
    exact hv₃

/-! ## Section 6: Uniform Parameter-Free `Realizes .exact` Certificates -/

private theorem DListPoolEnv.cap_fits {w : ℕ} {c : DListPoolConfig}
    (h : DListPoolEnv w c) : Fits w c.cap :=
  h.cap_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)

private theorem DListPoolEnv.nextEnd_fits {w : ℕ} {c : DListPoolConfig} (h : DListPoolEnv w c) :
    Fits w (c.base + c.nextOff + packedWords c.cap c.ptrBits w) := by
  simpa only [h.w_eq, DListPoolConfig.region] using h.fits 5

private theorem DListPoolEnv.ptrSafe {w : ℕ} {c : DListPoolConfig} (h : DListPoolEnv w c)
    (i : Fin 6) {o N idx : ℕ}
    (hi : c.region i = (c.base + o, c.base + o + packedWords N c.ptrBits c.w))
    (hidx : idx < N) :
    ∃ N', w = c.w ∧ 0 < w ∧ c.ptrBits ≤ w ∧ idx < N' ∧
      c.base + o + packedWords N' c.ptrBits w < 2 ^ w :=
  h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le i hi hidx

/-- Uniform parameter-free `Realizes .exact` certificate for `hasQuotaProg`. -/
theorem realizes_hasQuotaProg :
    Realizes .exact hasQuotaProg dListPoolConfigWords WordEncoding.encode
      (fun w c _ => DListPoolEnv w c) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow h.w_pos.ne'
    | exact h.fits.wordFits 0 rfl
    | exact h.fits.wordFits 1 rfl

/-- Uniform parameter-free `Realizes .exact` certificate for `isEmptyProg`. -/
theorem realizes_isEmptyProg :
    Realizes .exact isEmptyProg dListListArgsWords WordEncoding.encode
      (fun w a _ => DListPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals first
    | exact Nat.one_lt_two_pow h.w_pos.ne'
    | exact h.ptrSafe 2 rfl (by omega)

/-- Uniform parameter-free `Realizes .exact` certificate for `allocPushFrontProg`. -/
theorem realizes_allocPushFrontProg :
    Realizes .exact allocPushFrontProg dListListArgsWords WordEncoding.encode
      (fun w a _ => DListPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPopProg, realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    (first
      | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le | exact h.cap_lt
      | exact h.fits.wordFits 0 rfl | exact h.fits.wordFits 1 rfl | exact h.nextEnd_fits
      | exact h.ptrSafe 3 rfl (by omega) | exact h.ptrSafe 2 rfl (by omega)
      | exact h.ptrSafe 4 rfl (by omega) | exact h.ptrSafe 5 rfl (by omega)
      | fits [h.cap_fits] | omega)

/-- Uniform parameter-free `Realizes .exact` certificate for `popFrontProg`. -/
theorem realizes_popFrontProg :
    Realizes .exact popFrontProg dListListArgsWords WordEncoding.encode
      (fun w a _ => DListPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPushProg, realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    (first
      | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le
      | exact ⟨d.cfg.cap, h.cap_lt, by omega, h.nextEnd_fits⟩
      | exact h.fits.wordFits 0 rfl
      | exact h.ptrSafe 2 rfl (by omega) | exact h.ptrSafe 5 rfl (by omega)
      | exact h.ptrSafe 4 rfl (by omega) | fits [h.cap_fits]
      | exact Nat.one_lt_two_pow h.w_pos.ne'
      | (simp only [Nat.not_lt] at *
         omega))

/-- Uniform parameter-free `Realizes .exact` certificate for `removeProg`. -/
theorem realizes_removeProg :
    Realizes .exact removeProg dListNodeArgsWords WordEncoding.encode
      (fun w a _ => DListPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPushProg, realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    (first
      | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le
      | exact ⟨d.cfg.cap, h.cap_lt, by omega, h.nextEnd_fits⟩
      | exact h.fits.wordFits 0 rfl
      | exact h.ptrSafe 3 rfl (by omega) | exact h.ptrSafe 4 rfl (by omega)
      | exact h.ptrSafe 5 rfl (by omega) | exact h.ptrSafe 2 rfl (by omega)
      | omega)

end Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool

end
