/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.DataStructure.Rope.WordRAM.Encoding
import CslibFrontier.DataStructure.Rope.Balance
import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.WordStack
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Rope traversal on the word RAM

`toListCode` writes `Rope.toList` of a rope stored in memory, as described in
`Rope.WordRAM.Encoding`, to an output block. It keeps the pending subtrees on a
`Cslib.WordRAM.WordStack` of one-word entries. A node pushes its right child and then its left
child. A leaf copies its elements to the output with `Cslib.WordRAM.ArrayCopy`, so every element is
copied once, not once per level.

Each node costs `21` instructions, each leaf at most `21` plus `7` per element, and the setup and
exit `10`. Write `m` for `t.toList.length`, the number of elements actually written. On a raw
rope it can differ from the cached `t.length`, which the traversal never reads. On any encoded rope
the bound is `21 * records + 7 * m + 10`, where `records` counts the constructors. A subtree with
`j` entries below it on the stack has structural height at most `H - j`, for `H` the structural
height of the root, so the stack never holds more than `H + 1` addresses. On a chunked rope with
correct caches, `m` is the cached length, there are fewer internal nodes than leaves and at most
`m` leaves, which gives `49 * length + 31`. Writing the rope into memory and loading the three
address registers are not charged.

The records lie below `L`, the stack occupies `[S, S + H + 1)` and the output `[O, O + m)`, with
`L ≤ S` and `S + H + 1 ≤ O`. Only the stack and the output are written.

## Main definitions

* `Rope.WordRAM.records`: the number of records of a rope, one per constructor.
* `Rope.WordRAM.toListCode`: traversal over `Basis.standard` with fourteen registers. The root
  address is in `rCur`, the stack base in `rStack` and the output address in `rOut`.

## Main results

* `Rope.WordRAM.toListCode_spec`: on any encoded rope, the output block holds `t.toList` after at
  most `21 * records t + 7 * t.toList.length + 10` instructions, and memory outside the stack and
  the output is unchanged.
* `Rope.WordRAM.toListCode_linear_spec`: on a chunked rope with correct caches, at most
  `49 * length + 31` instructions.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM
open Cslib.WordRAM.WordStack (wordSpec)

namespace ToListReg
/-- The record being processed; the root on entry. -/
@[expose] def rCur : Fin 14 := 0
/-- The next output address; the start of the output block on entry. -/
@[expose] def rOut : Fin 14 := 1
/-- The base of the scratch stack. -/
@[expose] def rStack : Fin 14 := 2
/-- The number of addresses on the stack. -/
private def rTop : Fin 14 := 3
/-- Scratch: a tag. -/
private def rTag : Fin 14 := 4
/-- Scratch: an address. -/
private def rTmp : Fin 14 := 5
/-- Scratch: a length. -/
private def rLen : Fin 14 := 6
/-- The constant `1`, also the width of a stack entry. -/
private def rOne : Fin 14 := 7
/-- Scratch: the first element of the leaf being copied. -/
private def rSrc : Fin 14 := 8
/-- Scratch: the copy index. -/
private def rIdx : Fin 14 := 9
/-- Scratch: a word in transit. -/
private def rVal : Fin 14 := 10
/-- Scratch: the stack cursor. -/
private def rCursor : Fin 14 := 11
/-- The constant `0`. -/
private def rZero : Fin 14 := 12
/-- Scratch: `ArrayCopy`'s constant `1`. -/
private def rCopyOne : Fin 14 := 13
end ToListReg

open ToListReg

/-- `ArrayCopy`'s seven registers, in order: source, destination, length, index, address, value
and the constant `1`. -/
private def copyBank : Fin 7 → Fin 14 := ![rSrc, rOut, rLen, rIdx, rTmp, rVal, rCopyOne]

private def copyLeaf : Code .standard 14 := ram[
  rTmp ← rCur + rOne;
  rLen ← *rTmp;
  rSrc ← rTmp + rOne;
  ⟪ArrayCopy.program.rename copyBank⟫;
  rOut ← rOut + rLen ]

private def pushChildren : Code .standard 14 := ram[
  rTmp ← #4;
  rTmp ← rCur + rTmp;
  rVal ← *rTmp;
  ⟪WordStack.push rStack rTop rCursor rOne rOne ![rVal]⟫;
  rTmp ← rTmp - rOne;
  rVal ← *rTmp;
  ⟪WordStack.push rStack rTop rCursor rOne rOne ![rVal]⟫ ]

private def dispatch : Code .standard 14 := ram[
  rTag ← *rCur;
  if rOne < rTag then [ ⟪pushChildren⟫ ] else [
    if rTag = rOne then [ ⟪copyLeaf⟫ ] else [ rTmp ← #0 ] ] ]

private def toListStep : Code .standard 14 :=
  .seq (WordStack.pop rStack rTop rCursor rOne rOne ![rCur]) dispatch

private def toListLoop : Code .standard 14 := ram[ while rZero < rTop do [ ⟪toListStep⟫ ] ]

/-- Write `Rope.toList` of the rope at `rCur` to the block at `rOut`, using a stack at `rStack`. -/
def toListCode : Code .standard 14 := ram[
  rZero ← #0;
  rOne ← #1;
  rTop ← #0;
  rVal ← rCur;
  ⟪WordStack.push rStack rTop rCursor rOne rOne ![rVal]⟫;
  ⟪toListLoop⟫ ]

private theorem pop_spec {w S a : ℕ} {as : List ℕ} {x : Data 14} (hS : x.regs rStack = S)
    (htop : x.regs rTop = as.length + 1) (hone : x.regs rOne = 1)
    (hs : WordStack.Holds wordSpec S (a :: as) x.mem) (hfit : Fits w (S + as.length)) :
    ∃ y, ExecWithin w (WordStack.pop rStack rTop rCursor rOne rOne ![rCur]) x y 4 ∧
      y.regs rTop = as.length ∧ WordStack.Holds wordSpec S as y.mem ∧ y.regs rCur = a ∧
      y.mem = x.mem ∧ ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rCur → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hs', hfv, hmem, hregs⟩ := WordStack.pop_exec wordSpec rStack rTop rCursor
    rOne rOne ![rCur] as a x (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by intro i j _; fin_cases i; fin_cases j; rfl) hS htop hone hone hs (by simpa using hfit)
  refine ⟨y, hy.within, htop', hs', by simpa using hfv 0, hmem,
    fun i h₁ h₂ h₃ => hregs i (WordStack.not_popLocal h₁ h₂ fun j => by fin_cases j; simpa)⟩

private theorem copyLeaf_spec {w L a p : ℕ} {xs : List ℕ} {x : Data 14} (hL : Fits w L)
    (hp : L ≤ p) (hfit : Fits w (p + xs.length)) (he : Encodes L x.mem a (.leaf xs))
    (hcur : x.regs rCur = a) (hout : x.regs rOut = p) (hone : x.regs rOne = 1) :
    ∃ y, ExecWithin w copyLeaf x y (7 * xs.length + 8) ∧ y.regs rOut = p + xs.length ∧
      (∀ q (hq : q < xs.length), y.mem (p + q) = xs[q]) ∧
      (∀ b, b < p ∨ p + xs.length ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rTmp → i ≠ rLen → i ≠ rSrc → i ≠ rIdx → i ≠ rVal → i ≠ rOut → i ≠ rCopyOne →
        y.regs i = x.regs i := by
  obtain ⟨hle, -, h1, hxs⟩ := he
  have hsep : a + 1 + 1 + xs.length ≤ p := by omega
  wram_exec * [copyLeaf, hcur, hone, h1]
  wram_call (ArrayCopy.exec (w := w)) renamed [hfit, hsep]
    with y ⟨⟨hmem, -, hdst, hlen⟩, hfr⟩
  simp only [copyBank, ArrayCopy.src, ArrayCopy.dst, ArrayCopy.len] at hmem hdst hlen ⊢
  wram_simp [hout] at hmem hdst hlen ⊢
  have hlen' : y.regs rLen = xs.length := hlen
  wram_exec * [hdst, hlen']
  refine ⟨by wram_simp, fun q hq => ?_, fun b hb => ?_, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · rw [Data.set_mem, hmem, ArrayCopy.copyPrefix_read hq]; exact hxs q hq
  · rw [Data.set_mem, hmem, ArrayCopy.copyPrefix_outside (by omega)]
  · wram_simp [h₆]
    rw [hfr i (by intro j hj; subst hj; fin_cases j <;> simp_all [copyBank])]
    wram_simp [h₁, h₂, h₃]

/-- The number of records of a rope, one per constructor. -/
@[expose] def records : Rope ℕ → ℕ
  | .empty | .leaf _ => 1
  | .node _ _ l r => records l + records r + 1

/-- Every pending subtree, with the subtrees below it on the stack, fits in `H + 1` words. -/
private def Deep (H : ℕ) : List (Stored) → Prop
  | [] => True
  | p :: st => p.rope.structuralHeight + st.length ≤ H ∧ Deep H st

/-- The elements still to be written for the pending subtrees `st`, top first. -/
private def pending (st : List (Stored)) : List ℕ := (st.map fun p => p.rope.toList).flatten

/-- The number of records of the pending subtrees. -/
private def pendingRecords (st : List (Stored)) : ℕ := (st.map fun p => records p.rope).sum

/-- The state of the traversal: `st` are the pending subtrees, top first, with their addresses,
and `done` has been written to the output. -/
private structure Inv (L S O H n : ℕ) (x₀ x : Data 14) (st : List (Stored))
    (done : List ℕ) : Prop where
  one : x.regs rOne = 1
  zero : x.regs rZero = 0
  stack : x.regs rStack = S
  out : x.regs rOut = O + done.length
  enc : ∀ p ∈ st, Encodes L x₀.mem p.addr p.rope
  written : ∀ q (h : q < done.length), x.mem (O + q) = done[q]
  depth : Deep H st
  frame : ∀ b, b < S ∨ S + H + 1 ≤ b ∧ b < O ∨ O + n ≤ b → x.mem b = x₀.mem b
  total : done.length + (st.map fun p => p.rope.toList.length).sum = n

private theorem pushChildren_spec {w L S O H n a m h₀ : ℕ} {l r : Rope ℕ} {x₀ x : Data 14}
    {st : List (Stored)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (⟨a, .node m h₀ l r⟩ :: st) done)
    (htop : x.regs rTop = st.length) (hs : WordStack.Holds wordSpec S (st.map Stored.addr) x.mem)
    (hcur : x.regs rCur = a) :
    ∃ y, ExecWithin w pushChildren x y 13 ∧ y.regs rTop = st.length + 2 ∧
      WordStack.Holds wordSpec S (x₀.mem (a + 3) :: x₀.mem (a + 4) :: st.map Stored.addr) y.mem ∧
      Inv L S O H n x₀ y (⟨x₀.mem (a + 3), l⟩ :: ⟨x₀.mem (a + 4), r⟩ :: st) done := by
  obtain ⟨hle, -, -, -, hl, hr⟩ : Encodes L x₀.mem a (.node m h₀ l r) := hI.enc _ (.head _)
  obtain ⟨hdep, hdeep⟩ := hI.depth
  simp only [structuralHeight] at hdep
  have m3 : x.mem (a + 3) = x₀.mem (a + 3) := hI.frame _ (.inl (by omega))
  have m4 : x.mem (a + 4) = x₀.mem (a + 4) := hI.frame _ (.inl (by omega))
  have hone := hI.one
  have hstk := hI.stack
  wram_exec * [pushChildren, hcur, hone, m4]
  wram_call (WordStack.push_within (w := w) (cap := H + 1) wordSpec rStack rTop rCursor rOne rOne
    ![rVal] (st.map Stored.addr) (x₀.mem (a + 4)) _ (by decide) (by decide) (by decide)
    (by decide) (by wram_simp [hstk]) (by wram_simp [htop, List.length_map]) (by wram_simp [hone])
    (by wram_simp [hone]) (by intro i; fin_cases i; wram_simp; simp) hs (by simp; omega)
    (by fits)) with y₁ ⟨htop₁, hs₁, hm₁, hr₁⟩
  have m₁ : y₁.mem (a + 3) = x₀.mem (a + 3) := by rw [hm₁ _ (.inl (by omega))]; exact m3
  have o₁ : y₁.regs rOne = 1 := by regs_frame
  wram_exec * [show a + 4 - 1 = a + 3 by omega]
  wram_call (WordStack.push_within (w := w) (cap := H + 1) wordSpec rStack rTop rCursor rOne rOne
    ![rVal] (x₀.mem (a + 4) :: st.map Stored.addr) (x₀.mem (a + 3)) _ (by decide) (by decide)
    (by decide) (by decide) (by wram_simp *) (by wram_simp [htop₁, List.length_cons])
    (by wram_simp [o₁]) (by wram_simp [o₁]) (by intro i; fin_cases i; wram_simp; simp) hs₁
    (by simp; omega) (by fits))
    with y₂ ⟨htop₂, hs₂, hm₂, hr₂⟩
  have hm : ∀ b, b < S ∨ S + H + 1 ≤ b → y₂.mem b = x.mem b := fun b hb => by
    rw [hm₂ b (by omega)]; simp only [Data.set_mem]; rw [hm₁ b (by omega)]; rfl
  refine ⟨by omega, by simpa using htop₂, hs₂, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, ?_,
    fun q hq => by rw [hm _ (.inr (by omega))]; exact hI.written q hq, ?_,
    fun b hb => by rw [hm b (by omega)]; exact hI.frame b hb, ?_⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hl, hr, fun p hp => hI.enc p (.tail _ hp)⟩
  · exact ⟨by simp; omega, by simp; omega, hdeep⟩
  · have := hI.total
    simp only [List.map_cons, List.sum_cons, toList_node, List.length_append] at this ⊢
    omega

private theorem Inv.congr {L S O H n : ℕ} {x₀ x y : Data 14} {st : List (Stored)}
    {done : List ℕ} (hI : Inv L S O H n x₀ x st done) (hm : y.mem = x.mem)
    (hr : ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rCur → i ≠ rTag → i ≠ rTmp → y.regs i = x.regs i) :
    Inv L S O H n x₀ y st done :=
  ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, hI.enc,
    by rw [hm]; exact hI.written, hI.depth, by rw [hm]; exact hI.frame, hI.total⟩

private theorem dispatch_node {w L S O H n a m h₀ : ℕ} {l r : Rope ℕ} {x₀ x : Data 14}
    {st : List (Stored)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (⟨a, .node m h₀ l r⟩ :: st) done)
    (htop : x.regs rTop = st.length) (hs : WordStack.Holds wordSpec S (st.map Stored.addr) x.mem)
    (hcur : x.regs rCur = a) :
    ∃ y, ExecWithin w dispatch x y 15 ∧ y.regs rTop = st.length + 2 ∧
      WordStack.Holds wordSpec S (x₀.mem (a + 3) :: x₀.mem (a + 4) :: st.map Stored.addr) y.mem ∧
      Inv L S O H n x₀ y (⟨x₀.mem (a + 3), l⟩ :: ⟨x₀.mem (a + 4), r⟩ :: st) done := by
  have he := hI.enc _ (.head _)
  dsimp only at he
  have h0 : x.mem a = 2 := (hI.frame a (.inl (by have := he.le; omega))).trans he.2.1
  wram_exec * [dispatch]
  wram_call (pushChildren_spec hLS hSO hfit (x := x.set rTag 2)
    (hI.congr rfl (by regs_frame)) (by wram_simp [htop]) hs (by wram_simp [hcur]))
    with y ⟨htop', hs', hI'⟩
  exact ⟨by omega, htop', hs', hI'⟩

private theorem dispatch_leaf {w L S O H n a : ℕ} {xs : List ℕ} {x₀ x : Data 14}
    {st : List (Stored)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (⟨a, .leaf xs⟩ :: st) done)
    (htop : x.regs rTop = st.length) (hs : WordStack.Holds wordSpec S (st.map Stored.addr) x.mem)
    (hcur : x.regs rCur = a) :
    ∃ y, ExecWithin w dispatch x y (7 * xs.length + 12) ∧ y.regs rTop = st.length ∧
      WordStack.Holds wordSpec S (st.map Stored.addr) y.mem ∧
      Inv L S O H n x₀ y st (done ++ xs) := by
  have he := hI.enc _ (.head _)
  dsimp only at he
  have htot := hI.total
  simp only [List.map_cons, List.sum_cons, toList_leaf] at htot
  have he' : Encodes L x.mem a (.leaf xs) :=
    he.congr fun b hb => (hI.frame b (.inl (by omega))).symm
  have hone := hI.one
  have hout := hI.out
  wram_exec * [dispatch, hcur, hone, he'.2.1]
  wram_call (copyLeaf_spec (w := w) (p := O + done.length) (x := x.set rTag 1) (by fits)
    (by omega) (by fits) he' (by wram_simp [hcur]) (by wram_simp [hout])
    (by wram_simp [hone])) with y ⟨hout', hw, hcf, hr⟩
  have hm : ∀ b, b < O + done.length ∨ O + done.length + xs.length ≤ b → y.mem b = x.mem b :=
    hcf
  refine ⟨by omega, by regs_frame,
    hs.keep (reads := Set.Ico S (S + (st.map Stored.addr).length * 1))
      (fun b hb => hm b (.inl (by simp at hb; have := hI.depth.1; omega))) subset_rfl,
    by regs_frame, by regs_frame, by regs_frame, by simp [hout']; omega,
    fun p hp => hI.enc p (.tail _ hp), fun q hq => ?_, hI.depth.2,
    fun b hb => by rw [hm b (by omega)]; exact hI.frame b hb, by simp; omega⟩
  by_cases hq' : q < done.length
  · rw [hm _ (.inl (by omega)), hI.written q hq', List.getElem_append_left hq']
  · have := hw (q - done.length) (by simp at hq; omega)
    rw [show O + done.length + (q - done.length) = O + q by omega] at this
    rw [this, List.getElem_append_right (by omega)]

private theorem dispatch_empty {w L S O H n a : ℕ} {x₀ x : Data 14}
    {st : List (Stored)} {done : List ℕ} (hLS : L ≤ S)
    (hI : Inv L S O H n x₀ x (⟨a, .empty⟩ :: st) done) (hcur : x.regs rCur = a) :
    ∃ y, ExecWithin w dispatch x y 6 ∧ y.mem = x.mem ∧
      (∀ i, i ≠ rTag → i ≠ rTmp → y.regs i = x.regs i) ∧
      Inv L S O H n x₀ y st done := by
  have he := hI.enc _ (.head _)
  dsimp only at he
  have h0 : x.mem a = 0 := (hI.frame a (.inl (by have := he.le; omega))).trans he.2.1
  wram_exec * [dispatch]
  refine ⟨rfl, by regs_frame, ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    fun p hp => hI.enc p (.tail _ hp), hI.written, hI.depth.2, hI.frame, ?_⟩⟩
  have := hI.total
  simpa using this

private theorem toListStep_spec {w L S O H n a : ℕ} {t : Rope ℕ} {x₀ x : Data 14}
    {st : List (Stored)} {done : List ℕ} (hLS : L ≤ S) (hSO : S + H + 1 ≤ O)
    (hfit : Fits w (O + n)) (hI : Inv L S O H n x₀ x (⟨a, t⟩ :: st) done)
    (htop : x.regs rTop = st.length + 1)
    (hs : WordStack.Holds wordSpec S (a :: st.map Stored.addr) x.mem) :
    ∃ y st' done', ExecWithin w toListStep x y (19 + 7 * (done'.length - done.length)) ∧
      y.regs rTop = st'.length ∧ WordStack.Holds wordSpec S (st'.map Stored.addr) y.mem ∧
      Inv L S O H n x₀ y st' done' ∧
      pendingRecords st' + 1 = pendingRecords (⟨a, t⟩ :: st) ∧
      done' ++ pending st' = done ++ pending (⟨a, t⟩ :: st) ∧ done.length ≤ done'.length := by
  have hlen : st.length ≤ H := by have := hI.depth.1; omega
  obtain ⟨x₁, hpop, htop₁, hs₁, hcur₁, hm₁, hr₁⟩ := pop_spec (w := w) hI.stack (by simpa using htop)
    hI.one hs (by simpa only [List.length_map] using (by fits : Fits w (S + st.length)))
  have hI₁ := hI.congr hm₁ fun i h₁ h₂ h₃ _ _ => hr₁ i h₁ h₂ h₃
  simp only [List.length_map] at htop₁
  match t with
  | .node m h₀ l r =>
    obtain ⟨y, hy, htop', hs', hI'⟩ := dispatch_node hLS hSO hfit hI₁ htop₁ hs₁ hcur₁
    exact ⟨y, _, done, (hpop.seq hy).mono (by omega), by simpa using htop', by simpa using hs',
      hI', by simp [pendingRecords, records]; omega, by simp [pending], le_rfl⟩
  | .leaf xs =>
    obtain ⟨y, hy, htop', hs', hI'⟩ := dispatch_leaf hLS hSO hfit hI₁ htop₁ hs₁ hcur₁
    exact ⟨y, st, done ++ xs, (hpop.seq hy).mono (by simp; omega), htop', hs', hI',
      by simp [pendingRecords, records, Nat.add_comm], by simp [pending], by simp⟩
  | .empty =>
    obtain ⟨y, hy, hm, hr, hI'⟩ := dispatch_empty hLS hI₁ hcur₁
    exact ⟨y, st, done, (hpop.seq hy).mono (by omega), by regs_frame, by rw [hm]; exact hs₁, hI',
      by simp [pendingRecords, records, Nat.add_comm], by simp [pending], le_rfl⟩

private theorem toListLoop_spec {w L S O H n : ℕ} {x₀ : Data 14} (hLS : L ≤ S)
    (hSO : S + H + 1 ≤ O) (hfit : Fits w (O + n)) (st : List (Stored)) (done : List ℕ)
    (x : Data 14) (hI : Inv L S O H n x₀ x st done) (htop : x.regs rTop = st.length)
    (hs : WordStack.Holds wordSpec S (st.map Stored.addr) x.mem) :
    ∃ y, ExecWithin w toListLoop x y (21 * pendingRecords st + 7 * (n - done.length) + 2) ∧
      Inv L S O H n x₀ y [] (done ++ pending st) := by
  induction h : pendingRecords st using Nat.strong_induction_on generalizing st done x with
  | _ R ih =>
    have hcond : (Cond.lt rZero rTop).Holds x ↔ st ≠ [] := by
      simp [Cond.holds_lt, hI.zero, htop, List.length_pos_iff]
    match st with
    | [] => exact ⟨x, (ExecWithin.loop_exit (by simpa using hcond)).mono (by omega),
        by simpa [pending] using hI⟩
    | ⟨a, t⟩ :: st =>
      obtain ⟨y, st', done', hy, htop', hs', hI', hrec, hpend, hle⟩ :=
        toListStep_spec hLS hSO hfit hI (by simpa using htop) (by simpa using hs)
      obtain ⟨z, hz, hIz⟩ := ih _ (by omega) st' done' y hI' htop' hs' rfl
      have htot := hI'.total
      refine ⟨z, (hy.loop_iter (hcond.2 (by simp)) hz).mono (by omega), ?_⟩
      rwa [hpend] at hIz

/-- On any encoded rope, `toListCode` writes `t.toList` to the output block within
`21 * records t + 7 * t.toList.length + 10` instructions. It changes memory only in the output
block and in a stack of `structuralHeight + 1` words. -/
theorem toListCode_spec {w L S O a : ℕ} {t : Rope ℕ} {x : Data 14} (hLS : L ≤ S)
    (hSO : S + t.structuralHeight + 1 ≤ O) (hfit : Fits w (O + t.toList.length))
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S)
    (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w toListCode x y (21 * records t + 7 * t.toList.length + 10) ∧
      y.regs rOut = O + t.toList.length ∧
      (∀ q (hq : q < t.toList.length), y.mem (O + q) = t.toList[q]) ∧
      ∀ b, b < S ∨ S + t.structuralHeight + 1 ≤ b ∧ b < O ∨ O + t.toList.length ≤ b →
        y.mem b = x.mem b := by
  wram_exec * [toListCode, hcur]
  wram_call (WordStack.push_within (w := w) (cap := t.structuralHeight + 1) wordSpec rStack rTop
    rCursor rOne rOne ![rVal] [] a _ (by decide) (by decide) (by decide) (by decide) hstack rfl rfl
    rfl (by intro i; fin_cases i; simp) trivial (Nat.zero_lt_succ _) (by fits))
    with y₁ ⟨htop₁, hs₁, hm₁, hr₁⟩
  have hI : Inv L S O t.structuralHeight t.toList.length x y₁ [⟨a, t⟩] [] :=
    ⟨by regs_frame, by regs_frame, by regs_frame, by simpa using (by regs_frame :
      y₁.regs rOut = O), by simpa using he, by simp, by simp [Deep],
      fun b hb => hm₁ b (by omega), by simp⟩
  wram_call (toListLoop_spec hLS hSO hfit [⟨a, t⟩] [] y₁ hI (by simpa using htop₁)
    (by simpa using hs₁)) with y hIy
  simp only [List.nil_append, pending, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil] at hIy
  exact ⟨by simp [pendingRecords], hIy.out, hIy.written, hIy.frame⟩

private theorem records_add_one_le {B : ℕ} :
    ∀ {t : Rope ℕ}, Chunked B t → t.isEmpty = false → records t + 1 ≤ 2 * t.leaves ∧ 1 ≤ t.leaves
  | .empty, _, h => by simp [isEmpty] at h
  | .leaf _, _, _ => by simp [records, leaves]
  | .node _ _ l r, ⟨hl, hr, hl0, hr0⟩, _ => by
    have := records_add_one_le hl hl0
    have := records_add_one_le hr hr0
    simp only [records, leaves]
    omega

/-- On a chunked rope with correct caches, `toListCode` takes at most `49 * length + 31`
instructions. -/
theorem toListCode_linear_spec {w L S O a B : ℕ} {t : Rope ℕ} {x : Data 14} (hLS : L ≤ S)
    (hSO : S + t.height + 1 ≤ O) (hfit : Fits w (O + t.length)) (hc : CacheCorrect t)
    (hk : Chunked B t) (he : Encodes L x.mem a t) (hcur : x.regs rCur = a)
    (hstack : x.regs rStack = S) (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w toListCode x y (49 * t.length + 31) ∧
      y.regs rOut = O + t.length ∧
      (∀ q (hq : q < t.toList.length), y.mem (O + q) = t.toList[q]) ∧
      ∀ b, b < S ∨ S + t.height + 1 ≤ b ∧ b < O ∨ O + t.length ≤ b → y.mem b = x.mem b := by
  rw [height_eq_structuralHeight hc] at hSO ⊢
  rw [length_eq_length_toList hc] at hfit ⊢
  obtain ⟨y, hy, hout', hw', hfr⟩ := toListCode_spec hLS hSO hfit he hcur hstack hout
  have hrec : records t ≤ 2 * t.toList.length + 1 := by
    cases h : t.isEmpty
    · have := records_add_one_le hk h
      have := leaves_le_length hc hk
      rw [length_eq_length_toList hc] at this
      omega
    · simp [isEmpty_iff.1 h, records]
  exact ⟨y, hy.mono (by omega), hout', hw', hfr⟩

end Cslib.DataStructure.Rope.WordRAM
