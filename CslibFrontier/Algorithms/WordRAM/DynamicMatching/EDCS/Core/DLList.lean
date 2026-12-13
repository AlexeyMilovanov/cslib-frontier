/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Layout

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits

/-!
# Doubly-Linked List Chains and Word-RAM Insert/Unlink Subroutines

This module formalizes 1-based doubly-linked adjacency lists (`DLChain`, `optSucc`), their
congruence and cardinality lemmas (`DLChain.of_mem_eq`, `DLChain.length_le_of_inj`), and
`Basis.standard` Word-RAM prepend (`dlInsertCode`) and unlink (`dlUnlinkCode`) subroutines.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.DLChain`: doubly-linked list invariant for
  1-based handles stored across `head`, `prev`, and `next` arrays.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.optSucc`: 1-based sentinel encoding of
  `Option ℕ` (`none ↦ 0`, `some n ↦ n + 1`).
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.DLMemSpec`: memory-pointer, array-disjointness,
  and word-width preconditions for doubly-linked list subroutines.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.dlInsertCode`, `dlUnlinkCode`: `Basis.standard`
  Word-RAM prepend and unlink routines (`≤ 32` steps each).

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.DLChain.of_mem_eq`, `DLChain.length_le_of_inj`:
  congruence and cardinality lemmas for doubly-linked chains.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_dlInsertCode`, `exec_dlUnlinkCode`:
  Word-RAM execution, chain-update, and memory-frame certificates.

## Implementation notes

`optSucc` is marked `@[expose]` because downstream maintenance scans unfold it directly in `simp`.
List-update and pointer-lookup lemmas (`DLChain.cons_of_notMem`, `DLChain.erase_at`,
`DLChain.prev_at_split`, `DLChain.next_at_split`) stay private to this module, while the
conditional splice branches in `exec_dlInsertCode` and `exec_dlUnlinkCode` reuse
`exec_branch_eqZero_neg_subOne_storeArr` inline.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

/-! ## Doubly-Linked Chain Invariant and List Surgery -/

/-- Doubly-linked list chain for 1-based handles at `head`, `prev`, `next`. -/
structure DLChain (head : ℕ) (prev next : ℕ → ℕ) (xs : List ℕ) : Prop where
  /-- Chain elements are pairwise distinct. -/
  nodup : xs.Nodup
  /-- Head pointer holds `0` for an empty chain or `h + 1` for the first handle `h`. -/
  head_eq : head = match xs with | [] => 0 | h :: _ => h + 1
  /-- Predecessor pointer of each element `xs[i]` (`0` at index `0`, `xs[i-1] + 1` otherwise). -/
  prev_eq : ∀ (i : ℕ) (hi : i < xs.length),
    prev (xs[i]'hi) = match i with | 0 => 0 | j + 1 => xs[j]'(by omega) + 1
  /-- Successor pointer of each element `xs[i]` (`xs[i+1] + 1` if in range, `0` at the tail). -/
  next_eq : ∀ (i : ℕ) (hi : i < xs.length),
    next (xs[i]'hi) = if hlt : i + 1 < xs.length then xs[i + 1]'hlt + 1 else 0

/-- 1-based sentinel encoding of an optional handle (`none ↦ 0`, `some n ↦ n + 1`). -/
@[expose] def optSucc : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

private theorem getLast?_cons_eq {α : Type*} (a : α) (as : List α) :
    (a :: as).getLast? = some ((a :: as)[as.length]'(by simp)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]
  rfl

private theorem DLChain.cons_of_notMem {head head' : ℕ} {prev prev' next next' : ℕ → ℕ}
    {xs : List ℕ} {h : ℕ} (hc : DLChain head prev next xs) (hnot : h ∉ xs)
    (hhead' : head' = h + 1)
    (hprev_h : prev' h = 0) (hnext_h : next' h = head)
    (hprev_hd : ∀ y ys, xs = y :: ys → prev' y = h + 1)
    (hprev_other : ∀ y ∈ xs, (∀ ys, xs ≠ y :: ys) → prev' y = prev y)
    (hnext_other : ∀ y ∈ xs, next' y = next y) :
    DLChain head' prev' next' (h :: xs) where
  nodup := List.nodup_cons.mpr ⟨hnot, hc.nodup⟩
  head_eq := hhead'
  prev_eq i hi := by
    cases i with
    | zero => exact hprev_h
    | succ j =>
      cases j with
      | zero =>
        cases xs with
        | nil => simp at hi
        | cons y ys => exact hprev_hd y ys rfl
      | succ k =>
        have hlt : k + 1 < xs.length := by
          simp at hi
          omega
        have hmem : xs[k + 1]'hlt ∈ xs := List.getElem_mem hlt
        have hnot_hd : ∀ ys, xs ≠ (xs[k + 1]'hlt) :: ys := by
          cases xs with
          | nil => simp at hlt
          | cons y ys' =>
            intro ys heq
            injection heq with hxy _
            have h0 : (y :: ys')[0]'(by simp) = (y :: ys')[k + 1]'hlt := hxy
            have heq_idx := (List.Nodup.getElem_inj_iff hc.nodup).mp h0
            omega
        simpa using (hprev_other _ hmem hnot_hd).trans (hc.prev_eq (k + 1) hlt)
  next_eq i hi := by
    cases i with
    | zero =>
      cases xs with
      | nil => simpa [hc.head_eq] using hnext_h
      | cons y ys => simpa [hc.head_eq] using hnext_h
    | succ j =>
      have hlt : j < xs.length := by
        simp at hi
        omega
      have hmem : xs[j]'hlt ∈ xs := List.getElem_mem hlt
      have h1 := (hnext_other _ hmem).trans (hc.next_eq j hlt)
      by_cases hlt2 : j + 1 < xs.length
      · simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right, hlt2,
          ↓reduceDIte] at h1 ⊢
        exact h1
      · simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right, hlt2,
          ↓reduceDIte] at h1 ⊢
        exact h1

/-- Transfer `DLChain` across head/pointer functions that agree on all chain members. -/
theorem DLChain.of_mem_eq {head head' : ℕ} {prev prev' next next' : ℕ → ℕ}
    {xs : List ℕ} (hc : DLChain head prev next xs)
    (hhead : head' = head)
    (hprev : ∀ k ∈ xs, prev' k = prev k)
    (hnext : ∀ k ∈ xs, next' k = next k) :
    DLChain head' prev' next' xs where
  nodup := hc.nodup
  head_eq := hhead.trans hc.head_eq
  prev_eq i hi := (hprev _ (List.getElem_mem hi)).trans (hc.prev_eq i hi)
  next_eq i hi := (hnext _ (List.getElem_mem hi)).trans (hc.next_eq i hi)

private theorem getElem_append_cons_right {α : Type*} {pre suf : List α} {h : α}
    (i : ℕ) (hge : pre.length ≤ i) (hj : i - pre.length < suf.length) :
    (pre ++ h :: suf)[i + 1]'(by
      simp only [List.length_append, List.length_cons]
      omega) = suf[i - pre.length]'hj := by
  rw [List.getElem_append_right (by omega)]
  have hsub : i + 1 - pre.length = (i - pre.length) + 1 := by omega
  simp [hsub]

private theorem DLChain.erase_at {head head' : ℕ} {prev prev' next next' : ℕ → ℕ}
    {pre suf : List ℕ} {h : ℕ} (hc : DLChain head prev next (pre ++ h :: suf))
    (hhead' : head' = if pre.isEmpty then optSucc suf.head? else head)
    (hnext_pre : ∀ (k : ℕ) (hk : k < pre.length),
      next' (pre[k]'hk) = if k + 1 = pre.length then optSucc suf.head? else next (pre[k]'hk))
    (hprev_pre : ∀ y ∈ pre, prev' y = prev y)
    (hprev_suf : ∀ (k : ℕ) (hk : k < suf.length),
      prev' (suf[k]'hk) = if k = 0 then optSucc pre.getLast? else prev (suf[k]'hk))
    (hnext_suf : ∀ y ∈ suf, next' y = next y) :
    DLChain head' prev' next' (pre ++ suf) := by
  obtain ⟨hnd_pre, hnd_cons, hdisj⟩ := List.nodup_append.mp hc.nodup
  obtain ⟨_, hnd_suf⟩ := List.nodup_cons.mp hnd_cons
  have hnd : (pre ++ suf).Nodup :=
    List.nodup_append.mpr ⟨hnd_pre, hnd_suf,
      fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem h hb)⟩
  have hlen1 : (pre ++ h :: suf).length = pre.length + (suf.length + 1) := by simp
  have hlen2 : (pre ++ suf).length = pre.length + suf.length := by simp
  refine ⟨hnd, ?_, ?_, ?_⟩
  · -- Head pointer after unlinking.
    cases pre with
    | nil =>
      cases suf with
      | nil => simpa [optSucc] using hhead'
      | cons y ys => simpa [optSucc] using hhead'
    | cons a as =>
      simpa [hc.head_eq] using hhead'
  · -- Predecessor pointers across `pre` and `suf`.
    intro i hi
    have hi' : i < pre.length + suf.length := by omega
    by_cases hlt : i < pre.length
    · rw [List.getElem_append_left hlt]
      have horig := hc.prev_eq i (by omega)
      rw [List.getElem_append_left hlt] at horig
      rw [hprev_pre _ (List.getElem_mem hlt), horig]
      cases i with
      | zero => rfl
      | succ j =>
        dsimp only
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · have hj : i - pre.length < suf.length := by omega
      rw [List.getElem_append_right (by omega), hprev_suf (i - pre.length) hj]
      by_cases hi0 : i = pre.length
      · subst hi0
        simp only [Nat.sub_self, ↓reduceIte]
        cases pre with
        | nil => simp [optSucc]
        | cons a as =>
          rw [getLast?_cons_eq]
          dsimp only [optSucc, List.length_cons]
          rw [List.getElem_append_left (by simp)]
      · have hne0 : i - pre.length ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have horig := hc.prev_eq (i + 1) (by omega)
        rw [getElem_append_cons_right i (by omega) hj] at horig
        rw [horig]
        cases i with
        | zero => omega
        | succ j =>
          dsimp only
          have hj_ge : pre.length ≤ j := by omega
          rw [List.getElem_append_right hj_ge, List.getElem_append_right (by omega)]
          have hsub : j + 1 - pre.length = (j - pre.length) + 1 := by omega
          simp [hsub]
  · -- Successor pointers across `pre` and `suf`.
    intro i hi
    have hi' : i < pre.length + suf.length := by omega
    by_cases hlt : i < pre.length
    · rw [List.getElem_append_left hlt, hnext_pre i hlt]
      by_cases hlast : i + 1 = pre.length
      · simp only [hlast, ↓reduceIte]
        cases suf with
        | nil => simp [optSucc]
        | cons y ys =>
          have hlt' : pre.length < (pre ++ y :: ys).length := by simp
          rw [dite_eq_left hlt', List.getElem_append_right le_rfl]
          simp [optSucc]
      · simp only [hlast, ↓reduceIte]
        have horig := hc.next_eq i (by omega)
        rw [List.getElem_append_left hlt] at horig
        have hlt1 : i + 1 < (pre ++ h :: suf).length := by omega
        have hlt2 : i + 1 < (pre ++ suf).length := by omega
        simp only [hlt1, ↓reduceDIte] at horig
        simp only [hlt2, ↓reduceDIte]
        rw [horig, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · have hj : i - pre.length < suf.length := by omega
      rw [List.getElem_append_right (by omega), hnext_suf _ (List.getElem_mem hj)]
      have horig := hc.next_eq (i + 1) (by omega)
      rw [getElem_append_cons_right i (by omega) hj] at horig
      rw [horig]
      by_cases hlt2 : i + 1 < pre.length + suf.length
      · have hlt1 : i + 1 + 1 < (pre ++ h :: suf).length := by omega
        have hlt3 : i + 1 < (pre ++ suf).length := by omega
        simp only [hlt1, ↓reduceDIte, hlt3]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub1 : i + 1 + 1 - pre.length = (i + 1 - pre.length) + 1 := by omega
        simp [hsub1]
      · have hlt1 : ¬(i + 1 + 1 < (pre ++ h :: suf).length) := by omega
        have hlt3 : ¬(i + 1 < (pre ++ suf).length) := by omega
        simp only [hlt1, ↓reduceDIte, hlt3]

/-- Upper bound on the length of a `DLChain` admitting an injective map into `[0, cap)`. -/
theorem DLChain.length_le_of_inj {head cap : ℕ} {prev next f : ℕ → ℕ} {xs : List ℕ}
    (hc : DLChain head prev next xs)
    (hlt : ∀ k ∈ xs, f k < cap)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    xs.length ≤ cap := by
  have hcard : (xs.toFinset.image f).card = xs.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hc.nodup]
    intro a ha b hb heq
    exact hinj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) heq
  have hsub : xs.toFinset.image f ⊆ Finset.range cap := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hlt a (List.mem_toFinset.mp ha))
  calc xs.length = (xs.toFinset.image f).card := hcard.symm
    _ ≤ (Finset.range cap).card := Finset.card_le_card hsub
    _ = cap := Finset.card_range cap

private theorem DLChain.prev_at_split {head : ℕ} {prev next : ℕ → ℕ}
    {pre suf : List ℕ} {h : ℕ} (hc : DLChain head prev next (pre ++ h :: suf)) :
    prev h = optSucc pre.getLast? := by
  have hpe := hc.prev_eq pre.length (by simp)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hpe
  cases pre with
  | nil => simpa [optSucc] using hpe
  | cons a as =>
    rw [getLast?_cons_eq]
    dsimp only [optSucc, List.length_cons] at hpe ⊢
    exact hpe.trans (congrArg (· + 1) (List.getElem_append_left (by simp)))

private theorem DLChain.next_at_split {head : ℕ} {prev next : ℕ → ℕ}
    {pre suf : List ℕ} {h : ℕ} (hc : DLChain head prev next (pre ++ h :: suf)) :
    next h = optSucc suf.head? := by
  have hne := hc.next_eq pre.length (by simp)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hne
  cases suf with
  | nil => simpa [optSucc] using hne
  | cons y ys =>
    have hlt : pre.length + 1 < (pre ++ h :: y :: ys).length := by simp
    simp only [hlt, ↓reduceDIte] at hne
    rw [List.getElem_append_right (by omega)] at hne
    simpa [optSucc] using hne

/-! ## Word-RAM Doubly-Linked List Subroutines -/

/-- Prepend 1-based handle `rH + 1` at the head of list `(headPtr, prevPtr, nextPtr)[vReg]`. -/
def dlInsertCode (headPtr prevPtr nextPtr : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal headPtr vReg)
    (.seq (storeArr prevPtr rH rZero)
      (.seq (storeArr nextPtr rH rVal)
        (.seq (ram[ rVal2 ← rH + rOne ])
          (.seq (storeArr headPtr vReg rVal2)
            (.branch (.eq rVal rZero)
              (ram[ rVal ← rVal ])
              (.seq (ram[ rVal ← rVal - rOne ]) (storeArr prevPtr rVal rVal2)))))))

/-- Unlink handle `rH` from list `(headPtr, prevPtr, nextPtr)[vReg]`. -/
def dlUnlinkCode (headPtr prevPtr nextPtr : ℕ) (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal prevPtr rH)
    (.seq (loadArr rVal2 nextPtr rH)
      (.seq (.branch (.eq rVal rZero)
          (storeArr headPtr vReg rVal2)
          (.seq (ram[ rVal3 ← rVal - rOne ]) (storeArr nextPtr rVal3 rVal2)))
        (.branch (.eq rVal2 rZero)
          (ram[ rVal2 ← rVal2 ])
          (.seq (ram[ rVal3 ← rVal2 - rOne ]) (storeArr prevPtr rVal3 rVal)))))

/-- Memory-pointer, disjointness, and word-width preconditions for doubly-linked list arrays
`(headPtr, prevPtr, nextPtr)` backed by `(hBase, pBase, nBase)`. -/
structure DLMemSpec (w base headPtr prevPtr nextPtr cap maxE hBase pBase nBase : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Header slot `headPtr` holds `hBase`. -/
  head_ptr : mem (base + headPtr) = hBase
  /-- Header slot `prevPtr` holds `pBase`. -/
  prev_ptr : mem (base + prevPtr) = pBase
  /-- Header slot `nextPtr` holds `nBase`. -/
  next_ptr : mem (base + nextPtr) = nBase
  /-- `head` and `prev` arrays are disjoint. -/
  disj_hp : ∀ a b, a < cap → b < maxE → hBase + a ≠ pBase + b
  /-- `head` and `next` arrays are disjoint. -/
  disj_hn : ∀ a b, a < cap → b < maxE → hBase + a ≠ nBase + b
  /-- `prev` and `next` arrays are disjoint. -/
  disj_pn : ∀ a b, a < maxE → b < maxE → pBase + a ≠ nBase + b
  /-- Header pointer slots are disjoint from `head`, `prev`, and `next` arrays. -/
  disj_ptrs : ∀ s, s ∈ ({headPtr, prevPtr, nextPtr} : Finset ℕ) →
    (∀ a < cap, base + s ≠ hBase + a) ∧
    (∀ b < maxE, base + s ≠ pBase + b ∧ base + s ≠ nBase + b)
  /-- Header slot address `base + headPtr` fits in `w` bits. -/
  fit_headPtr : Fits w (base + headPtr)
  /-- Header slot address `base + prevPtr` fits in `w` bits. -/
  fit_prevPtr : Fits w (base + prevPtr)
  /-- Header slot address `base + nextPtr` fits in `w` bits. -/
  fit_nextPtr : Fits w (base + nextPtr)
  /-- End of `head` array fits in `w` bits. -/
  fit_headArr : Fits w (hBase + cap)
  /-- End of `prev` array fits in `w` bits. -/
  fit_prevArr : Fits w (pBase + maxE)
  /-- End of `next` array fits in `w` bits. -/
  fit_nextArr : Fits w (nBase + maxE)

/-- Execution certificate for `dlInsertCode` (`≤ 32` `Basis.standard` steps). -/
theorem exec_dlInsertCode {w base headPtr prevPtr nextPtr cap maxE v h hBase pBase nBase : ℕ}
    {vReg : Fin 48} (hv_ne : vReg ∉ [rPtr, rVal, rVal2])
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h)
    (hv_lt : v < cap) (hh_lt : h < maxE)
    (hmem : DLMemSpec w base headPtr prevPtr nextPtr cap maxE hBase pBase nBase x.mem)
    {xs : List ℕ} (hxs_lt : ∀ k ∈ xs, k < maxE) (hnot : h ∉ xs)
    (hc : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k))
      (fun k => x.mem (nBase + k)) xs) :
    ∃ y, ExecWithin w (dlInsertCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (h :: xs) ∧
      (∀ a, a ≠ hBase + v → a ≠ pBase + h → a ≠ nBase + h →
        (∀ y₀ ys, xs = y₀ :: ys → a ≠ pBase + y₀) → y.mem a = x.mem a) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv_ne
  obtain ⟨hv_ptr, hv_val, hv_val2⟩ := hv_ne
  have hptr_h := hmem.disj_ptrs headPtr (by simp)
  have hptr_p := hmem.disj_ptrs prevPtr (by simp)
  have hptr_n := hmem.disj_ptrs nextPtr (by simp)
  -- Phase 1: Read old head, write `prev[h] := 0`, `next[h] := oldHead`, `head[v] := h + 1`.
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := headPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ptr hb hv_reg hmem.fit_headPtr
    (by
      rw [hmem.head_ptr]
      fits [hmem.fit_headArr])
  rw [hmem.head_ptr] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide)).trans h0
  obtain ⟨x2, e2, b2, rr2, mp2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := prevPtr) (idxVal := h) (val := 0) (idx := rH) (src := rZero)
    (by decide) (by decide) b1 hh1 h0_1 hmem.fit_prevPtr
    (by
      rw [m1, hmem.prev_ptr]
      fits [hmem.fit_prevArr])
  rw [m1, hmem.prev_ptr] at mp2 fm2
  have hh2 : x2.regs rH = h := (rr2 rH (by decide)).trans hh1
  have hrv2 : x2.regs rVal = x.mem (hBase + v) := (rr2 rVal (by decide)).trans rv1
  have hnb2 : x2.mem (base + nextPtr) = nBase := (fm2 _ (hptr_n.2 h hh_lt).1).trans hmem.next_ptr
  obtain ⟨x3, e3, b3, rr3, mn3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := nextPtr) (idxVal := h) (val := x.mem (hBase + v)) (idx := rH) (src := rVal)
    (by decide) (by decide) b2 hh2 hrv2 hmem.fit_nextPtr
    (by
      rw [hnb2]
      fits [hmem.fit_nextArr])
  rw [hnb2] at mn3 fm3
  have hh3 : x3.regs rH = h := (rr3 rH (by decide)).trans hh2
  have h1_3 : x3.regs rOne = 1 :=
    (rr3 rOne (by decide)).trans ((rr2 rOne (by decide)).trans
      ((rr1 rOne (by decide) (by decide)).trans h1))
  have e4 := exec_addOne_step (w := w) (dst := rVal2) hh3 h1_3 (by fits [hmem.fit_prevArr])
  have hv4 : (x3.set rVal2 (h + 1)).regs vReg = v := by
    simp only [Data.set, Function.update_of_ne hv_val2]
    exact (rr3 vReg hv_ptr).trans ((rr2 vReg hv_ptr).trans ((rr1 vReg hv_ptr hv_val).trans hv_reg))
  have hhb4 : (x3.set rVal2 (h + 1)).mem (base + headPtr) = hBase :=
    (fm3 _ (hptr_h.2 h hh_lt).2).trans ((fm2 _ (hptr_h.2 h hh_lt).1).trans hmem.head_ptr)
  obtain ⟨x5, e5, b5, rr5, mh5, fm5⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := headPtr) (idxVal := v) (val := h + 1) (idx := vReg) (src := rVal2)
    (x := x3.set rVal2 (h + 1)) hv_ptr (by decide) (by wram_simp [b3]) hv4 (by wram_simp)
    hmem.fit_headPtr (by
      rw [hhb4]
      fits [hmem.fit_headArr])
  rw [hhb4] at mh5 fm5
  have hrv5 : x5.regs rVal = x.mem (hBase + v) := by
    rw [rr5 rVal (by decide)]
    simp only [Data.set, Function.update_of_ne (show rVal ≠ rVal2 by decide)]
    exact (rr3 rVal (by decide)).trans hrv2
  have h0_5 : x5.regs rZero = 0 := by
    rw [rr5 rZero (by decide)]
    simp only [Data.set, Function.update_of_ne (show rZero ≠ rVal2 by decide)]
    exact (rr3 rZero (by decide)).trans ((rr2 rZero (by decide)).trans h0_1)
  have hframe5 : ∀ a, a ≠ hBase + v → a ≠ pBase + h → a ≠ nBase + h → x5.mem a = x.mem a :=
    fun a h1 h2 h3 => (fm5 a h1).trans ((fm3 a h3).trans (fm2 a h2))
  -- Phase 2: If the old list was non-empty (`y₀ :: ys`), patch `prev[y₀] := h + 1`.
  cases xs with
  | nil =>
    have hhd0 : x.mem (hBase + v) = 0 := hc.head_eq
    have hcond : (Cond.eq rVal rZero).Holds x5 := by
      rw [Cond.holds_eq, hrv5, hhd0, h0_5]
    have hdl : DLChain (x5.mem (hBase + v)) (fun k => x5.mem (pBase + k))
        (fun k => x5.mem (nBase + k)) (h :: []) := by
      refine hc.cons_of_notMem hnot mh5 ?_ ?_
        (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      · exact (fm5 _ (hmem.disj_hp v h hv_lt hh_lt).symm).trans
          ((fm3 _ (hmem.disj_pn h h hh_lt hh_lt)).trans mp2)
      · exact (fm5 _ (hmem.disj_hn v h hv_lt hh_lt).symm).trans mn3
    refine ⟨x5, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq
        ((exec_nop_step rVal x5).branch_pos hcond)))))).mono (by omega),
      b5, ?_, hdl, fun a h1 h2 h3 _ => hframe5 a h1 h2 h3⟩
    intro i hi1 hi2 hi3
    rw [rr5 i hi1]
    simp only [Data.set, Function.update_of_ne hi3]
    exact (rr3 i hi1).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))
  | cons y₀ ys =>
    have hy₀_lt : y₀ < maxE := hxs_lt y₀ (by simp)
    have hy₀_ne_h : y₀ ≠ h := fun heq => hnot (heq ▸ List.mem_cons_self)
    have hhd_eq : x.mem (hBase + v) = y₀ + 1 := hc.head_eq
    have h1_5 : x5.regs rOne = 1 := by
      rw [rr5 rOne (by decide)]
      simp only [Data.set, Function.update_of_ne (show rOne ≠ rVal2 by decide)]
      exact h1_3
    have hrv2_5 : x5.regs rVal2 = h + 1 := by
      rw [rr5 rVal2 (by decide)]
      simp [Data.set]
    have hpb5 : x5.mem (base + prevPtr) = pBase :=
      (fm5 _ (hptr_p.1 v hv_lt)).trans ((fm3 _ (hptr_p.2 h hh_lt).2).trans
        ((fm2 _ (hptr_p.2 h hh_lt).1).trans hmem.prev_ptr))
    obtain ⟨x6, e6, b6, _, rr6, mp6, fm6⟩ := exec_branch_eqZero_neg_subOne_storeArr (w := w)
      (base := base) (ptrSlot := prevPtr) (aBase := pBase) (v := y₀) (val := h + 1)
      (idx := rVal) (idxSrc := rVal) (valReg := rVal2) (thenCode := ram[ rVal ← rVal ])
      (by decide) (by decide) (by decide) (by decide) b5 h0_5 (hrv5.trans hhd_eq) h1_5 hrv2_5
      hpb5 hmem.fit_prevPtr (hmem.fit_prevArr.of_le (by omega))
    have hframe6 : ∀ a, a ≠ hBase + v → a ≠ pBase + h → a ≠ nBase + h → a ≠ pBase + y₀ →
        x6.mem a = x.mem a := fun a h1 h2 h3 h4 => (fm6 a h4).trans (hframe5 a h1 h2 h3)
    have hdl : DLChain (x6.mem (hBase + v)) (fun k => x6.mem (pBase + k))
        (fun k => x6.mem (nBase + k)) (h :: (y₀ :: ys)) := by
      refine hc.cons_of_notMem hnot
        ((fm6 _ (hmem.disj_hp v y₀ hv_lt hy₀_lt)).trans mh5)
        ((fm6 _ (by omega)).trans ((fm5 _ (hmem.disj_hp v h hv_lt hh_lt).symm).trans
          ((fm3 _ (hmem.disj_pn h h hh_lt hh_lt)).trans mp2)))
        ((fm6 _ (hmem.disj_pn y₀ h hy₀_lt hh_lt).symm).trans
          ((fm5 _ (hmem.disj_hn v h hv_lt hh_lt).symm).trans mn3))
        (fun _ _ heq => List.cons.inj heq |>.1 ▸ mp6)
        (fun y₁ hy₁ hnhd => by
          have hy₁_lt : y₁ < maxE := hxs_lt y₁ hy₁
          have hy₁_ne_y0 : y₁ ≠ y₀ := fun heq => hnhd ys (by rw [heq])
          have hy₁_ne_h : y₁ ≠ h := fun heq => hnot (heq ▸ hy₁)
          exact hframe6 _ (hmem.disj_hp v y₁ hv_lt hy₁_lt).symm (by omega)
            (hmem.disj_pn y₁ h hy₁_lt hh_lt) (by omega))
        (fun y₁ hy₁ => by
          have hy₁_lt : y₁ < maxE := hxs_lt y₁ hy₁
          have hy₁_ne_h : y₁ ≠ h := fun heq => hnot (heq ▸ hy₁)
          exact hframe6 _ (hmem.disj_hn v y₁ hv_lt hy₁_lt).symm
            (hmem.disj_pn h y₁ hh_lt hy₁_lt).symm (by omega)
            (hmem.disj_pn y₀ y₁ hy₀_lt hy₁_lt).symm)
    refine ⟨x6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by omega), b6, ?_, hdl,
      fun a h1 h2 h3 h4 => hframe6 a h1 h2 h3 (h4 y₀ ys rfl)⟩
    intro i hi1 hi2 hi3
    rw [rr6 i hi1 hi2, rr5 i hi1]
    simp only [Data.set, Function.update_of_ne hi3]
    exact (rr3 i hi1).trans ((rr2 i hi1).trans (rr1 i hi1 hi2))

/-- Execution certificate for `dlUnlinkCode` (`≤ 32` `Basis.standard` steps). -/
theorem exec_dlUnlinkCode {w base headPtr prevPtr nextPtr cap maxE v h hBase pBase nBase : ℕ}
    {vReg : Fin 48} (hv_ne : vReg ∉ [rPtr, rVal, rVal2])
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hv_lt : v < cap)
    (hmem : DLMemSpec w base headPtr prevPtr nextPtr cap maxE hBase pBase nBase x.mem)
    {pre suf : List ℕ} (hxs_lt : ∀ k ∈ pre ++ h :: suf, k < maxE)
    (hc : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k)) (fun k => x.mem (nBase + k))
      (pre ++ h :: suf)) :
    ∃ y, ExecWithin w (dlUnlinkCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (pre ++ suf) ∧
      (∀ a, a ≠ hBase + v →
        (∀ k ∈ pre, a ≠ nBase + k) → (∀ k ∈ suf, a ≠ pBase + k) → y.mem a = x.mem a) := by
  have hh_lt : h < maxE := hxs_lt h (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv_ne
  obtain ⟨hv_ptr, hv_val, hv_val2⟩ := hv_ne
  obtain ⟨hnd_pre, hnd_cons, hdisj_ps⟩ := List.nodup_append.mp hc.nodup
  obtain ⟨_, hnd_suf⟩ := List.nodup_cons.mp hnd_cons
  have hp_eq : x.mem (pBase + h) = optSucc pre.getLast? := hc.prev_at_split
  have hn_eq : x.mem (nBase + h) = optSucc suf.head? := hc.next_at_split
  -- Phase 1: Load `prev[h]` into `rVal` and `next[h]` into `rVal2`.
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := prevPtr) (idxVal := h) (dst := rVal) (idx := rH)
    (by decide) (by decide) hb hh_reg hmem.fit_prevPtr
    (by
      rw [hmem.prev_ptr]
      fits [hmem.fit_prevArr])
  rw [hmem.prev_ptr] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := nextPtr) (idxVal := h) (dst := rVal2) (idx := rH)
    (by decide) (by decide) b1 hh1 hmem.fit_nextPtr
    (by
      rw [m1, hmem.next_ptr]
      fits [hmem.fit_nextArr])
  rw [m1, hmem.next_ptr] at rv2
  have hm2 : x2.mem = x.mem := m2.trans m1
  have hrv1_2 : x2.regs rVal = x.mem (pBase + h) := (rr2 rVal (by decide) (by decide)).trans rv1
  have h0_2 : x2.regs rZero = 0 :=
    (rr2 rZero (by decide) (by decide)).trans ((rr1 rZero (by decide) (by decide)).trans h0)
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide) (by decide)).trans h1)
  have hv2 : x2.regs vReg = v :=
    (rr2 vReg hv_ptr hv_val2).trans ((rr1 vReg hv_ptr hv_val).trans hv_reg)
  -- Phase 2: Splice predecessor pointer (`head[v]` when `pre = []`, else `next[pre.last]`).
  have hbranch1 : ∃ x3, ExecWithin w
      (.branch (.eq rVal rZero) (storeArr headPtr vReg rVal2)
        (.seq (ram[ rVal3 ← rVal - rOne ]) (storeArr nextPtr rVal3 rVal2))) x2 x3 10 ∧
      x3.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal3 → x3.regs i = x2.regs i) ∧
      x3.mem (hBase + v) = (if pre.isEmpty then optSucc suf.head? else x.mem (hBase + v)) ∧
      (∀ (k : ℕ) (hk : k < pre.length), x3.mem (nBase + pre[k]'hk) =
        if k + 1 = pre.length then optSucc suf.head? else x.mem (nBase + pre[k]'hk)) ∧
      (∀ a, a ≠ hBase + v → (∀ k ∈ pre, a ≠ nBase + k) → x3.mem a = x.mem a) := by
    cases pre with
    | nil =>
      have hp0 : x.mem (pBase + h) = 0 := by simpa [optSucc] using hp_eq
      have hcond : (Cond.eq rVal rZero).Holds x2 := by rw [Cond.holds_eq, hrv1_2, hp0, h0_2]
      obtain ⟨x3, e3, b3, rr3, mh3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
        (ptrSlot := headPtr) (idxVal := v) (val := x.mem (nBase + h)) (idx := vReg) (src := rVal2)
        hv_ptr (by decide) b2 hv2 rv2 hmem.fit_headPtr
        (by
          rw [hm2, hmem.head_ptr]
          fits [hmem.fit_headArr])
      rw [hm2, hmem.head_ptr] at mh3 fm3
      exact ⟨x3, (e3.branch_pos hcond).mono (by omega), b3, fun i hi _ => rr3 i hi,
        by simpa using mh3.trans hn_eq, fun k hk => by simp at hk, fun a ha _ => fm3 a ha⟩
    | cons a as =>
      set p := (a :: as)[as.length]'(by simp)
      have hp_mem : p ∈ a :: as := List.getElem_mem (by simp)
      have hp_lt : p < maxE := hxs_lt p (List.mem_append_left _ hp_mem)
      have hp_p1 : x.mem (pBase + h) = p + 1 := by simpa [getLast?_cons_eq, optSucc] using hp_eq
      obtain ⟨x3, e3, b3, _, rr3, mn3, fm3⟩ := exec_branch_eqZero_neg_subOne_storeArr (w := w)
        (base := base) (ptrSlot := nextPtr) (aBase := nBase) (v := p) (val := x.mem (nBase + h))
        (idx := rVal3) (idxSrc := rVal) (valReg := rVal2) (thenCode := storeArr headPtr vReg rVal2)
        (by decide) (by decide) (by decide) (by decide) b2 h0_2 (hrv1_2.trans hp_p1) h1_2 rv2
        (hm2 ▸ hmem.next_ptr) hmem.fit_nextPtr (hmem.fit_nextArr.of_le (by omega))
      have hframe3 : ∀ c, c ≠ nBase + p → x3.mem c = x.mem c :=
        fun c hc => (fm3 c hc).trans (congrFun hm2 c)
      refine ⟨x3, e3.mono (by omega), b3, rr3,
        by simpa using hframe3 _ (hmem.disj_hn v p hv_lt hp_lt), ?_,
        fun c _ hc => hframe3 c (hc p hp_mem)⟩
      intro k hk
      by_cases hkl : k + 1 = (a :: as).length
      · have hk_eq : k = as.length := Nat.succ_inj.mp hkl
        subst hk_eq
        simpa only [List.length_cons, ↓reduceIte] using mn3.trans hn_eq
      · have hne_p : (a :: as)[k]'hk ≠ p := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd_pre).mp heq
          simp at hkl
          omega
        simpa only [hkl, ↓reduceIte] using hframe3 _ (by omega)
  obtain ⟨x3, e3, b3, rr3, hhd3, hnext3, hframe3⟩ := hbranch1
  have hrv1_3 : x3.regs rVal = x.mem (pBase + h) := (rr3 rVal (by decide) (by decide)).trans hrv1_2
  have hrv2_3 : x3.regs rVal2 = x.mem (nBase + h) := (rr3 rVal2 (by decide) (by decide)).trans rv2
  have h0_3 : x3.regs rZero = 0 := (rr3 rZero (by decide) (by decide)).trans h0_2
  have h1_3 : x3.regs rOne = 1 := (rr3 rOne (by decide) (by decide)).trans h1_2
  -- Phase 3: Splice successor pointer (`prev[suf.head]` when `suf ≠ []`, else no-op).
  have hbranch2 : ∃ y, ExecWithin w
      (.branch (.eq rVal2 rZero) (ram[ rVal2 ← rVal2 ])
        (.seq (ram[ rVal3 ← rVal2 - rOne ]) (storeArr prevPtr rVal3 rVal))) x3 y 10 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x3.regs i) ∧
      (∀ (k : ℕ) (hk : k < suf.length), y.mem (pBase + suf[k]'hk) =
        if k = 0 then optSucc pre.getLast? else x.mem (pBase + suf[k]'hk)) ∧
      (∀ a, (∀ k ∈ suf, a ≠ pBase + k) → y.mem a = x3.mem a) := by
    have hptr_p := hmem.disj_ptrs prevPtr (by simp)
    cases suf with
    | nil =>
      have hn0 : x.mem (nBase + h) = 0 := by simpa [optSucc] using hn_eq
      have hcond : (Cond.eq rVal2 rZero).Holds x3 := by rw [Cond.holds_eq, hrv2_3, hn0, h0_3]
      exact ⟨x3, ((exec_nop_step rVal2 x3).branch_pos hcond).mono (by omega), b3,
        fun _ _ _ _ => rfl, fun k hk => by simp at hk, fun _ _ => rfl⟩
    | cons y₀ ys =>
      have hy₀_lt : y₀ < maxE := hxs_lt y₀ (by simp)
      have hn_y0 : x.mem (nBase + h) = y₀ + 1 := by simpa [optSucc] using hn_eq
      have hpb3 : x3.mem (base + prevPtr) = pBase := by
        rw [hframe3 _ (hptr_p.1 v hv_lt)
          (fun k hk => (hptr_p.2 k (hxs_lt k (List.mem_append_left _ hk))).2)]
        exact hmem.prev_ptr
      obtain ⟨y, e4, by_, _, rry, mpy, fmy⟩ := exec_branch_eqZero_neg_subOne_storeArr (w := w)
        (base := base) (ptrSlot := prevPtr) (aBase := pBase) (v := y₀) (val := x.mem (pBase + h))
        (idx := rVal3) (idxSrc := rVal2) (valReg := rVal) (thenCode := ram[ rVal2 ← rVal2 ])
        (by decide) (by decide) (by decide) (by decide) b3 h0_3 (hrv2_3.trans hn_y0) h1_3 hrv1_3
        hpb3 hmem.fit_prevPtr (hmem.fit_prevArr.of_le (by omega))
      refine ⟨y, e4.mono (by omega), by_,
        fun i hi1 _ hi3 => rry i hi1 hi3, ?_, fun a ha => fmy a (ha y₀ (by simp))⟩
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        exact mpy.trans hp_eq
      · have hne_y0 : (y₀ :: ys)[k]'hk ≠ y₀ := fun heq => by
          have := (List.Nodup.getElem_inj_iff hnd_suf).mp
            (heq.trans (rfl : (y₀ :: ys)[0]'(by simp) = y₀).symm)
          omega
        have hk_lt : (y₀ :: ys)[k]'hk < maxE :=
          hxs_lt _ (List.mem_append_right _ (List.mem_cons_of_mem h (List.getElem_mem hk)))
        simpa only [hk0, ↓reduceIte] using (fmy _ (by omega)).trans
          (hframe3 _ (hmem.disj_hp v _ hv_lt hk_lt).symm
            (fun p hp => hmem.disj_pn _ p hk_lt (hxs_lt p (List.mem_append_left _ hp))))
  obtain ⟨y, e4, by_, rry, hprev_suf, hframe4⟩ := hbranch2
  -- Phase 4: Re-establish `DLChain` on `pre ++ suf`.
  have hdl : DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k))
      (fun k => y.mem (nBase + k)) (pre ++ suf) := by
    refine hc.erase_at ?_ ?_ ?_ hprev_suf ?_
    · exact (hframe4 _ (fun k hk => hmem.disj_hp v k hv_lt
        (hxs_lt k (List.mem_append_right _ (List.mem_cons_of_mem h hk))))).trans hhd3
    · intro k hk
      have hk_lt : pre[k]'hk < maxE := hxs_lt _ (List.mem_append_left _ (List.getElem_mem hk))
      exact (hframe4 _ (fun s hs => (hmem.disj_pn s _
        (hxs_lt s (List.mem_append_right _ (List.mem_cons_of_mem h hs))) hk_lt).symm)).trans
        (hnext3 k hk)
    · intro p hp
      have hp_lt : p < maxE := hxs_lt p (List.mem_append_left _ hp)
      have hp_not_suf : ∀ s ∈ suf, p ≠ s := fun s hs heq =>
        hdisj_ps p hp s (List.mem_cons_of_mem h hs) heq
      exact (hframe4 _ (fun s hs hEq => hp_not_suf s hs (Nat.add_left_cancel hEq))).trans
        (hframe3 _ (hmem.disj_hp v p hv_lt hp_lt).symm
          (fun q hq => hmem.disj_pn p q hp_lt (hxs_lt q (List.mem_append_left _ hq))))
    · intro s hs
      have hs_lt : s < maxE := hxs_lt s (List.mem_append_right _ (List.mem_cons_of_mem h hs))
      have hs_not_pre : ∀ p ∈ pre, s ≠ p := fun p hp heq =>
        hdisj_ps p hp s (List.mem_cons_of_mem h hs) heq.symm
      exact (hframe4 _ (fun t ht => (hmem.disj_pn t s
        (hxs_lt t (List.mem_append_right _ (List.mem_cons_of_mem h ht))) hs_lt).symm)).trans
        (hframe3 _ (hmem.disj_hn v s hv_lt hs_lt).symm
          (fun p hp hEq => hs_not_pre p hp (Nat.add_left_cancel hEq)))
  refine ⟨y, (e1.seq (e2.seq (e3.seq e4))).mono (by omega), by_, ?_, hdl,
    fun a h1 h2 h3 => (hframe4 a h3).trans (hframe3 a h1 h2)⟩
  intro i hi1 hi2 hi3 hi4
  exact (rry i hi1 hi3 hi4).trans ((rr3 i hi1 hi4).trans ((rr2 i hi1 hi3).trans (rr1 i hi1 hi2)))

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
