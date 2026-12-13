/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.SuccinctBucket
import CslibFrontier.Tactic.UpdateSimp

/-!
# Doubly-Linked Micro-Bucket Chain Invariant (`IsDLChain`)

This module defines the pure doubly-linked list invariants (`IsDLChainAux` and `IsDLChain`) for a
single micro-bucket chain `L : List ℕ` over 1-based local slot pointers `0 .. effBucketCap n_max`,
proves structural bounds (`nodup`, `length_le`, pointer bounds), and establishes pure preservation
under head prepend (`isDLChain_prepend`) and arbitrary element unlink (`isDLChain_unlink`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.IsDLChainAux`: recursive suffix invariant for a
  doubly-linked chain starting from expected 1-based predecessor pointer `prev_ptr`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.IsDLChain`: named `Prop`-valued structure
  bundling the 1-based head pointer equation (`head_eq`) and `IsDLChainAux` from `prev_ptr = 0`
  (`aux`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.IsDLChain.nodup`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.IsDLChain.length_le`: elements of a valid chain
  are pairwise distinct and bounded in count by `effBucketCap n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.isDLChain_prepend`: prepending a fresh slot
  `j_new < effBucketCap n_max` preserves `IsDLChain`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.isDLChainAux_erase`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.isDLChain_unlink`: unlinking an existing slot
  `j_del ∈ L` preserves `IsDLChain` on `L.erase j_del`.

## Implementation notes

* This module depends only on `SuccinctBucket` (for `effBucketCap`) and is completely independent
  of `Memory.Prog` and Word-RAM execution, allowing pure chain reasoning and `Access.lean` to
  elaborate in parallel.
* Pointers use a 1-based encoding (`0` for null, `j + 1` for local slot `j < effBucketCap n_max`)
  matching the bit-packed `LocalMeta` representation.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.DataStructure.Dictionary.SuccinctBucket

/-! ## Section 1: Invariant definitions and basic structural properties -/

/-- Auxiliary doubly-linked chain invariant starting with expected previous pointer `prev_ptr`
(`0` for the head node, `j_prev + 1` after node `j_prev`). -/
@[expose]
def IsDLChainAux (n_max prev_ptr : ℕ) (prev next : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | j :: rest =>
      j < effBucketCap n_max ∧
      j ∉ rest ∧
      prev j = prev_ptr ∧
      next j = (rest.head?.map (· + 1)).getD 0 ∧
      IsDLChainAux n_max (j + 1) prev next rest

/-- Doubly-linked chain invariant for a single micro-bucket chain `L : List ℕ` with head pointer
`head`, `prev` map, and `next` map. -/
structure IsDLChain (n_max head : ℕ) (prev next : ℕ → ℕ) (L : List ℕ) : Prop where
  /-- The 1-based head pointer matches the head of `L` (`0` when `L = []`). -/
  head_eq : head = (L.head?.map (· + 1)).getD 0
  /-- The chain nodes satisfy `IsDLChainAux` starting from predecessor pointer `0`. -/
  aux : IsDLChainAux n_max 0 prev next L

theorem isDLChain_nil (n_max : ℕ) (prev next : ℕ → ℕ) :
    IsDLChain n_max 0 prev next [] :=
  ⟨rfl, trivial⟩

theorem IsDLChainAux.congr {n_max prev_ptr : ℕ} {prev prev' next next' : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L)
    (hp : ∀ x ∈ L, prev' x = prev x) (hn : ∀ x ∈ L, next' x = next x) :
    IsDLChainAux n_max prev_ptr prev' next' L := by
  induction L generalizing prev_ptr with
  | nil => trivial
  | cons j rest ih =>
    rcases h with ⟨hj, hnot, hpj, hnj, hrest⟩
    refine ⟨hj, hnot, ?_, ?_, ih hrest
      (fun x hx => hp x (List.mem_cons_of_mem j hx))
      (fun x hx => hn x (List.mem_cons_of_mem j hx))⟩
    · rw [hp j List.mem_cons_self, hpj]
    · rw [hn j List.mem_cons_self, hnj]

theorem IsDLChain.congr {n_max head head' : ℕ} {prev prev' next next' : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) (hh : head' = head)
    (hp : ∀ x ∈ L, prev' x = prev x) (hn : ∀ x ∈ L, next' x = next x) :
    IsDLChain n_max head' prev' next' L :=
  ⟨hh.trans h.head_eq, h.aux.congr hp hn⟩

theorem IsDLChainAux.lt_cap_of_mem {n_max prev_ptr : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L) {x : ℕ} (hx : x ∈ L) :
    x < effBucketCap n_max := by
  induction L generalizing prev_ptr with
  | nil => contradiction
  | cons j rest ih =>
    rcases h with ⟨hj, _, _, _, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hj
    · exact ih hrest hmem

theorem IsDLChain.lt_cap_of_mem {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) {x : ℕ} (hx : x ∈ L) :
    x < effBucketCap n_max :=
  h.aux.lt_cap_of_mem hx

theorem IsDLChainAux.nodup {n_max prev_ptr : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L) : L.Nodup := by
  induction L generalizing prev_ptr with
  | nil => exact List.nodup_nil
  | cons j rest ih =>
    rcases h with ⟨_, hnot, _, _, hrest⟩
    exact List.nodup_cons.mpr ⟨hnot, ih hrest⟩

theorem IsDLChain.nodup {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) : L.Nodup :=
  h.aux.nodup

/-- The length of any chain satisfying `IsDLChainAux` is at most `effBucketCap n_max`. -/
theorem IsDLChainAux.length_le {n_max prev_ptr : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L) :
    L.length ≤ effBucketCap n_max := by
  rw [← List.toFinset_card_of_nodup h.nodup, ← Finset.card_range (effBucketCap n_max)]
  refine Finset.card_le_card fun j hj => Finset.mem_range.mpr ?_
  exact h.lt_cap_of_mem (List.mem_toFinset.mp hj)

/-- The length of any chain satisfying `IsDLChain` is at most `effBucketCap n_max`. -/
theorem IsDLChain.length_le {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) :
    L.length ≤ effBucketCap n_max :=
  h.aux.length_le

/-! ## Section 2: Pointer range and membership lemmas -/

theorem IsDLChain.head_le_cap {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) :
    head ≤ effBucketCap n_max := by
  rcases L with _ | ⟨j, rest⟩
  · have hhead : head = 0 := h.head_eq
    omega
  · have hj : j < effBucketCap n_max := h.aux.1
    have hhead : head = j + 1 := h.head_eq
    omega

theorem IsDLChain.head_sub_one_mem {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) (hpos : 0 < head) :
    head - 1 ∈ L ∧ head - 1 < effBucketCap n_max := by
  rcases L with _ | ⟨j, rest⟩
  · have : head = 0 := h.head_eq
    omega
  · have hhead : head = j + 1 := h.head_eq
    have hj : j < effBucketCap n_max := h.aux.1
    rw [hhead, Nat.add_sub_cancel]
    exact ⟨List.mem_cons_self, hj⟩

theorem IsDLChainAux.prev_pos_of_mem {n_max prev_ptr : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L) (hpos : 0 < prev_ptr)
    {x : ℕ} (hx : x ∈ L) :
    0 < prev x ∧ (prev x = prev_ptr ∨ prev x - 1 ∈ L) := by
  induction L generalizing prev_ptr with
  | nil => contradiction
  | cons j rest ih =>
    rcases h with ⟨_, _, hpj, _, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hpj]
      exact ⟨hpos, Or.inl rfl⟩
    · obtain ⟨hp_pos, hp_or⟩ := ih hrest (by omega) hmem
      refine ⟨hp_pos, ?_⟩
      rcases hp_or with hpeq | hpmem
      · right
        rw [hpeq, Nat.add_sub_cancel]
        exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem j hpmem)

theorem IsDLChainAux.prev_sub_one_mem {n_max prev_ptr : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L)
    {x : ℕ} (hx : x ∈ L) (_hpos : 0 < prev x) :
    prev x = prev_ptr ∨ prev x - 1 ∈ L := by
  induction L generalizing prev_ptr with
  | nil => contradiction
  | cons j rest _ =>
    rcases h with ⟨_, _, hpj, _, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Or.inl hpj
    · obtain ⟨_, hp_or⟩ := hrest.prev_pos_of_mem (by omega) hmem
      rcases hp_or with hpeq | hpmem
      · right
        rw [hpeq, Nat.add_sub_cancel]
        exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem j hpmem)

theorem IsDLChainAux.next_sub_one_mem {n_max prev_ptr : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L)
    {x : ℕ} (hx : x ∈ L) (hpos : 0 < next x) :
    next x - 1 ∈ L ∧ next x - 1 ≠ x := by
  induction L generalizing prev_ptr with
  | nil => contradiction
  | cons j rest ih =>
    rcases h with ⟨_, hnot, _, hnj, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · rcases rest with _ | ⟨j₁, rest'⟩
      · simp at hnj
        omega
      · simp only [List.head?_cons, Option.map_some, Option.getD_some] at hnj
        have heq : next x - 1 = j₁ := by omega
        rw [heq]
        exact ⟨List.mem_cons_of_mem x List.mem_cons_self,
          fun h_eq => hnot (h_eq ▸ List.mem_cons_self)⟩
    · obtain ⟨hn_mem, hn_ne⟩ := ih hrest hmem
      exact ⟨List.mem_cons_of_mem j hn_mem, hn_ne⟩

theorem IsDLChain.prev_le_cap {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) {x : ℕ} (hx : x ∈ L) :
    prev x ≤ effBucketCap n_max := by
  rcases Nat.eq_zero_or_pos (prev x) with hp0 | hp_pos
  · omega
  · rcases h.aux.prev_sub_one_mem hx hp_pos with hpeq | hpmem
    · omega
    · have := h.lt_cap_of_mem hpmem
      omega

theorem IsDLChain.next_le_cap {n_max head : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) {x : ℕ} (hx : x ∈ L) :
    next x ≤ effBucketCap n_max := by
  rcases Nat.eq_zero_or_pos (next x) with hn0 | hn_pos
  · omega
  · obtain ⟨hn_mem, _⟩ := h.aux.next_sub_one_mem hx hn_pos
    have := h.lt_cap_of_mem hn_mem
    omega

/-! ## Section 3: Pure preservation under prepend and unlink -/

/-- Prepending `j_new ∉ L` establishes `IsDLChain` on `j_new :: L`. -/
theorem isDLChain_prepend {n_max head j_new : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L)
    (hj_cap : j_new < effBucketCap n_max) (hj_not : j_new ∉ L) :
    let prev₁ := Function.update prev j_new 0
    let next' := Function.update next j_new head
    let prev' := if 0 < head then Function.update prev₁ (head - 1) (j_new + 1) else prev₁
    IsDLChain n_max (j_new + 1) prev' next' (j_new :: L) := by
  intro prev₁ next' prev'
  rcases h with ⟨hhead, haux⟩
  refine ⟨rfl, hj_cap, hj_not, ?_, ?_, ?_⟩
  -- New head node `j_new` has `prev' j_new = 0` and `next' j_new = head`.
  · dsimp only [prev', prev₁]
    split_ifs with hpos
    · rcases L with _ | ⟨j₀, rest⟩
      · simp at hhead
        omega
      · simp only [List.head?_cons, Option.map_some, Option.getD_some] at hhead
        have hne : j_new ≠ head - 1 := by
          intro heq
          apply hj_not
          rw [heq, hhead, Nat.add_sub_cancel]
          exact List.mem_cons_self
        rw [Function.update_of_ne hne, Function.update_self]
    · rw [Function.update_self]
  · dsimp only [next']
    rw [Function.update_self, hhead]
  -- Existing chain `L` is linked behind `j_new + 1`.
  · rcases L with _ | ⟨j₀, rest⟩
    · trivial
    · simp only [List.head?_cons, Option.map_some, Option.getD_some] at hhead
      have hpos : 0 < head := by omega
      have hsub : head - 1 = j₀ := by omega
      rcases haux with ⟨hj₀_cap, hj₀_not, _, hnj₀, hrest⟩
      have hne_new_0 : j₀ ≠ j_new := fun heq => hj_not (heq ▸ List.mem_cons_self)
      refine ⟨hj₀_cap, hj₀_not, ?_, ?_, ?_⟩
      · dsimp only [prev', prev₁]
        rw [ite_eq_left hpos, hsub, Function.update_self]
      · dsimp only [next']
        rw [Function.update_of_ne hne_new_0, hnj₀]
      · refine hrest.congr (fun x hx => ?_) (fun x hx => ?_)
        · have hx_ne_0 : x ≠ j₀ := fun heq => hj₀_not (heq ▸ hx)
          have hx_ne_new : x ≠ j_new := fun heq => hj_not (List.mem_cons_of_mem j₀ (heq ▸ hx))
          dsimp only [prev', prev₁]
          rw [ite_eq_left hpos, hsub, Function.update_of_ne hx_ne_0,
            Function.update_of_ne hx_ne_new]
        · have hx_ne_new : x ≠ j_new := fun heq => hj_not (List.mem_cons_of_mem j₀ (heq ▸ hx))
          update_simp [next']

/-- Unlinking the head element of `j_del :: rest` establishes `IsDLChainAux` on `rest`. -/
private theorem isDLChainAux_erase_head {n_max prev_ptr j_del : ℕ} {prev next : ℕ → ℕ}
    {rest : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next (j_del :: rest))
    (hprev_not : ∀ x ∈ j_del :: rest, x + 1 ≠ prev_ptr) :
    let p := prev j_del
    let n := next j_del
    let next' := if 0 < p then Function.update next (p - 1) n else next
    let prev' := if 0 < n then Function.update prev (n - 1) p else prev
    IsDLChainAux n_max prev_ptr prev' next' rest := by
  intro p n next' prev'
  rcases h with ⟨_, _, hp, hn, hrest⟩
  have hnext_rest : ∀ x ∈ rest, next' x = next x := by
    intro x hx
    dsimp only [next']
    split_ifs with hp_pos
    · rw [Function.update_of_ne]
      intro heq
      apply hprev_not x (List.mem_cons_of_mem j_del hx)
      dsimp only [p] at hp_pos ⊢
      omega
    · rfl
  rcases rest with _ | ⟨j₁, rest'⟩
  · trivial
  · simp only [List.head?_cons, Option.map_some, Option.getD_some] at hn
    have hn_pos : 0 < n := by
      dsimp only [n]
      omega
    have hn_sub : n - 1 = j₁ := by
      dsimp only [n]
      omega
    rcases hrest with ⟨hj₁_cap, hj₁_not, _, hnj₁, hrest'⟩
    refine ⟨hj₁_cap, hj₁_not, ?_, ?_, ?_⟩
    · dsimp only [prev', p]
      rw [ite_eq_left hn_pos, hn_sub, Function.update_self, hp]
    · rw [hnext_rest j₁ List.mem_cons_self, hnj₁]
    · refine hrest'.congr (fun x hx => ?_)
        (fun x hx => hnext_rest x (List.mem_cons_of_mem j₁ hx))
      have hx_ne : x ≠ j₁ := fun heq => hj₁_not (heq ▸ hx)
      dsimp only [prev']
      rw [ite_eq_left hn_pos, hn_sub, Function.update_of_ne hx_ne]

/-- Unlinking `j_del ∈ L` establishes `IsDLChainAux` on `L.erase j_del`. -/
theorem isDLChainAux_erase {n_max prev_ptr j_del : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChainAux n_max prev_ptr prev next L)
    (hmem : j_del ∈ L)
    (hprev_not : ∀ x ∈ L, x + 1 ≠ prev_ptr) :
    let p := prev j_del
    let n := next j_del
    let next' := if 0 < p then Function.update next (p - 1) n else next
    let prev' := if 0 < n then Function.update prev (n - 1) p else prev
    IsDLChainAux n_max prev_ptr prev' next' (L.erase j_del) := by
  induction L generalizing prev_ptr with
  | nil => contradiction
  | cons j rest ih =>
    by_cases hjeq : j = j_del
    · subst hjeq
      rw [List.erase_cons_head]
      exact isDLChainAux_erase_head h hprev_not
    · have hj_ne : ¬(j == j_del) = true := by simp [hjeq]
      rw [List.erase_cons_tail hj_ne]
      have hmem_rest : j_del ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hjeq)
      rcases h with ⟨hj_cap, hj_not, hpj, hnj, hrest⟩
      obtain ⟨hp_pos, _⟩ := hrest.prev_pos_of_mem (by omega) hmem_rest
      -- `prev'` leaves `j` unchanged since `next j_del - 1` (if positive) lies in `rest`.
      have hprev_j : (if 0 < next j_del then
          Function.update prev (next j_del - 1) (prev j_del) else prev) j = prev_ptr := by
        split_ifs with hn_pos
        · obtain ⟨hn_mem, _⟩ := hrest.next_sub_one_mem hmem_rest hn_pos
          have hne : j ≠ next j_del - 1 := fun heq => hj_not (heq ▸ hn_mem)
          rw [Function.update_of_ne hne, hpj]
        · exact hpj
      have hnot_erase : j ∉ rest.erase j_del :=
        fun hx => hj_not (List.mem_of_mem_erase hx)
      have hprev_not' : ∀ x ∈ rest, x + 1 ≠ j + 1 :=
        fun x hx heq => hj_not (Nat.succ.inj heq ▸ hx)
      refine ⟨hj_cap, hnot_erase, hprev_j, ?_, ih hrest hmem_rest hprev_not'⟩
      -- Case-split on whether `j_del` is the immediate successor `j₁` of `j`.
      rcases rest with _ | ⟨j₁, rest'⟩
      · contradiction
      · rcases hrest with ⟨_, _, hpj₁, hnj₁, hrest'⟩
        by_cases hj1 : j₁ = j_del
        · subst hj1
          rw [List.erase_cons_head, ite_eq_left hp_pos, hpj₁, Nat.add_sub_cancel,
            Function.update_self, hnj₁]
        · have hj1_ne : ¬(j₁ == j_del) = true := by simp [hj1]
          rw [List.erase_cons_tail hj1_ne]
          have hmem_rest' : j_del ∈ rest' :=
            (List.mem_cons.mp hmem_rest).resolve_left (Ne.symm hj1)
          obtain ⟨_, hp_or'⟩ := hrest'.prev_pos_of_mem (by omega) hmem_rest'
          have hp_ne_j : j ≠ prev j_del - 1 := by
            intro heq
            apply hj_not
            rw [heq]
            rcases hp_or' with hpeq | hpmem
            · rw [hpeq, Nat.add_sub_cancel]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem j₁ hpmem
          rw [ite_eq_left hp_pos, Function.update_of_ne hp_ne_j, hnj]
          rfl

/-- Unlinking `j_del ∈ L` establishes `IsDLChain` on `L.erase j_del`. -/
theorem isDLChain_unlink {n_max head j_del : ℕ} {prev next : ℕ → ℕ} {L : List ℕ}
    (h : IsDLChain n_max head prev next L) (hmem : j_del ∈ L) :
    let p := prev j_del
    let n := next j_del
    let head' := if 0 < p then head else n
    let next' := if 0 < p then Function.update next (p - 1) n else next
    let prev' := if 0 < n then Function.update prev (n - 1) p else prev
    IsDLChain n_max head' prev' next' (L.erase j_del) := by
  intro p n head' next' prev'
  rcases h with ⟨hhead, haux⟩
  refine ⟨?_, isDLChainAux_erase haux hmem (fun x _ => Nat.succ_ne_zero x)⟩
  rcases L with _ | ⟨j₀, rest⟩
  · contradiction
  · rcases haux with ⟨_, _, hpj₀, hnj₀, hrest⟩
    by_cases hj0 : j₀ = j_del
    · subst hj0
      rw [List.erase_cons_head]
      dsimp only [head', p, n]
      rw [ite_eq_right (by omega), hnj₀]
    · have hj0_ne : ¬(j₀ == j_del) = true := by simp [hj0]
      rw [List.erase_cons_tail hj0_ne]
      have hmem_rest : j_del ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hj0)
      obtain ⟨hp_pos, _⟩ := hrest.prev_pos_of_mem (by omega) hmem_rest
      dsimp only [head']
      rw [ite_eq_left hp_pos, hhead]
      rfl

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
