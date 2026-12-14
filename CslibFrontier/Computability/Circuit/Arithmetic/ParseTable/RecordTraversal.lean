/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordCheck

/-!
# A native preorder transition

Each pending node occupies two stack words. The register `top` points just past the
stack, and `cursor` points at the next six-word certificate record. A transition pops
one node and reads one record. A verified split writes the right child first and the
left child second, making the left child the next pending node.

This implements the preorder check with a stack in place of the interval test in the
proof of Lemma 16.2.

## Main definitions

* `State` describes the record, stack pointers and memory.
* `step` implements the transition specified by `advanced`.

## Main results

* `step_exec` bounds one transition by 44 ticks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal

open Cslib.WordRAM

/-- Register fields and shared memory of the native preorder traversal. -/
structure State where
  /-- The six words of the current certificate record. -/
  row : Fin 6 → ℕ
  /-- Degree of the pending node most recently popped. -/
  degree : ℕ
  /-- Gate index of the pending node most recently popped. -/
  gate : ℕ
  /-- The record test writes one for success and zero for failure. -/
  verdict : ℕ
  /-- Address of the bottom of the pending-node stack. -/
  base : ℕ
  /-- First free address above the pending nodes. -/
  top : ℕ
  /-- Address of the first word of the next certificate record. -/
  cursor : ℕ
  /-- Number of records left for the enclosing traversal. -/
  remaining : ℕ
  /-- Scratch word for address arithmetic and the right child degree. -/
  tmp : ℕ
  /-- Shared word memory for the certificate and pending-node stack. -/
  mem : ℕ → ℕ

/-- Load the traversal fields and fixed bounds into the twenty-register bank. -/
@[expose] def State.data (q : State) (m s n : ℕ) : Data 20 :=
  ⟨![q.row 0, q.row 1, q.row 2, q.row 3, q.row 4, q.row 5,
     m, s + 1, n + 1, 0, 1, q.degree, q.gate, q.verdict,
     q.base, q.top, q.cursor, q.remaining, q.tmp, 2], q.mem⟩

private def pop : Code .exact 20 :=
  .seq (.op (.exactBin .sub 15 15 19)) <|
    .seq (.op (.load 11 15)) <|
      .seq (.op (.exactBin .add 18 15 10)) (.op (.load 12 18))

private def popped (q : State) : State :=
  { q with top := q.top - 2, tmp := q.top - 2 + 1,
           degree := q.mem (q.top - 2), gate := q.mem (q.top - 2 + 1) }

private theorem pop_exec {w m s n : ℕ} (q : State) (h : 2 ≤ q.top) (hf : Fits w q.top) :
    Exec w pop (q.data m s n) ((popped q).data m s n) 4 := by
  have hsub := hf.of_le (Nat.sub_le q.top 2)
  have hadd : Fits w (q.top - 2 + 1) := by fits
  refine WP.Exact.exec ?_
  wram_exec [pop, State.data, h, hsub, hadd]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private def fetchOne (j : Fin 20) : Code .exact 20 :=
  .seq (.op (.load j 16)) (.op (.exactBin .add 16 16 10))

private def fetch : Code .exact 20 :=
  .seq (fetchOne 0) <| .seq (fetchOne 1) <| .seq (fetchOne 2) <|
    .seq (fetchOne 3) <| .seq (fetchOne 4) <| .seq (fetchOne 5) (.op (.copy 13 9))

private def fetched (q : State) : State :=
  { q with row := fun j => q.mem (q.cursor + j.val), cursor := q.cursor + 6, verdict := 0 }

private theorem fetch_exec {w m s n : ℕ} (q : State) (hf : Fits w (q.cursor + 6)) :
    Exec w fetch (q.data m s n) ((fetched q).data m s n) 13 := by
  refine WP.Exact.exec ?_
  wram_exec [fetch, fetchOne, State.data, hf]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals first | assumption | (simp only [Fin.isValue, Matrix.cons_val]; fits)

private def bank (j : Fin 14) : Fin 20 := Fin.castAdd 6 j

private def test := recordCode.rename bank

private def result (m s n : ℕ) (q : State) (g : Fin (s + 1)) : Bool :=
  ((decode m s n q.row).bind (fun a => scan [⟨q.degree, g⟩] [a])).isSome

private theorem test_exec {w m s n : ℕ} (q : State) (g : Fin (s + 1)) (hg : q.gate = g.val)
    (hz : q.verdict = 0) (hw : Fits w 1) :
    ExecWithin w test (q.data m s n)
      (({ q with verdict := (result m s n q g).toNat}).data m s n) 14 := by
  have hbank : Function.Injective bank := Fin.castAdd_injective 14 6
  have hi : (q.data m s n).comap bank = recordInput q.row m s n q.degree g q.mem := by
    apply Data.ext
    · funext i
      fin_cases i <;> simp [State.data, WordRAM.Data.comap, bank, recordInput, hg, hz]
    · rfl
  have he := recordCode_exec (m := m) (n := n) q.degree g q.row q.mem hw
  rw [← hi] at he
  have hr := he.rename hbank
  rw [Data.extend_set hbank, Data.extend_comap hbank] at hr
  unfold test
  convert hr using 2
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private def storeNext (j : Fin 20) : Code .exact 20 :=
  .seq (.op (.store 15 j)) (.op (.exactBin .add 15 15 10))

private def push : Code .exact 20 :=
  .seq (.op (.exactBin .sub 18 11 3)) <| .seq (storeNext 18) <|
    .seq (storeNext 5) <| .seq (storeNext 3) (storeNext 4)

/-- Write the four child words at the free address and advance the stack pointer. -/
@[expose] def pushed (q : State) : State :=
  { q with tmp := q.degree - q.row 3, top := q.top + 4,
           mem := writeWords q.mem q.top ![q.degree - q.row 3, q.row 5, q.row 3, q.row 4] }

private theorem push_exec {w m s n : ℕ} (q : State) (hc : q.row 3 ≤ q.degree)
    (hd : Fits w q.degree) (hf : Fits w (q.top + 4)) :
    Exec w push (q.data m s n) ((pushed q).data m s n) 9 := by
  have hs := hd.of_le (Nat.sub_le q.degree (q.row 3))
  refine WP.Exact.exec ?_
  wram_exec [push, storeNext, State.data, hc, hs, hf]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals first | assumption | (simp only [Fin.isValue, Matrix.cons_val]; fits)

/-- Pop the next pending node, fetch its six certificate words and validate them. -/
private def inspect : Code .exact 20 := .seq pop (.seq fetch test)

/-- The six words read at the current certificate cursor. -/
@[expose] def rowAt (q : State) (j : Fin 6) : ℕ := q.mem (q.cursor + j.val)

/-- The physical state after inspecting the current record. Its verdict is the preorder
scanner's decision on the fetched words. -/
@[expose] def inspected (m s n : ℕ) (q : State) (g : Fin (s + 1)) : State :=
  let top := q.top - 2
  let row := rowAt q
  let degree := q.mem top
  let verdict := ((decode m s n row).bind fun a => scan [⟨degree, g⟩] [a]).isSome.toNat
  { q with row, degree, verdict, top, gate := q.mem (top + 1), tmp := top + 1,
           cursor := q.cursor + 6 }

/-- Inspection takes at most 31 native ticks, including the loads from certificate and stack. -/
private theorem inspect_exec {w m s n : ℕ} (q : State) (g : Fin (s + 1))
    (hg : q.mem (q.top - 2 + 1) = g.val) (ht : 2 ≤ q.top)
    (hf : Fits w q.top) (hc : Fits w (q.cursor + 6)) :
    ExecWithin w inspect (q.data m s n) ((inspected m s n q g).data m s n) 31 := by
  have hw : Fits w 1 := by fits
  exact (pop_exec q ht hf).within.seq
    ((fetch_exec (popped q) hc).within.seq (test_exec (fetched (popped q)) g hg rfl hw))

private theorem cut_le {m s n : ℕ} (q : State) (g : Fin (s + 1))
    (hv : result m s n q g = true) (htag : q.row 0 ≠ 0) : q.row 3 ≤ q.degree := by
  unfold result at hv
  cases ha : decode m s n q.row with
  | none => simp [ha] at hv
  | some a =>
    have he := encode_of_decode ha
    rcases a with ⟨k, i⟩ | ⟨k, d, e, l, r⟩
    · exact (htag (congrFun he 0).symm).elim
    · simp only [ha, Option.bind_some, scan] at hv
      split at hv
      · rename_i h
        exact (congrFun he 3) ▸ h.2.2.2.le
      · contradiction

private def finish : Code .exact 20 :=
  let stay := Code.op (.copy 13 13)
  .branch (.eq 13 9) stay (.branch (.eq 0 9) stay push)

/-- Inspect one pending node, then push the two child pairs of a verified split. -/
def step : Code .exact 20 := .seq inspect finish

/-- Native poststate of a single record. On a successful split the right child is stored
below the left child, so the next pop visits the left child first. -/
@[expose] def advanced (m s n : ℕ) (q : State) (g : Fin (s + 1)) : State :=
  let z := inspected m s n q g
  if z.verdict = 0 ∨ z.row 0 = 0 then z else pushed z

/-- One physical preorder transition takes at most 44 ticks. The cursor moves past the
six input words and memory changes only for a verified split. -/
theorem step_exec {w m s n : ℕ} (q : State) (g : Fin (s + 1))
    (hg : q.mem (q.top - 2 + 1) = g.val) (ht : 2 ≤ q.top)
    (hd : Fits w (q.mem (q.top - 2))) (hf : Fits w (q.top + 2)) (hc : Fits w (q.cursor + 6)) :
    ExecWithin w step (q.data m s n) ((advanced m s n q g).data m s n) 44 := by
  let z := inspected m s n q g
  have he := inspect_exec (m := m) (n := n) q g hg ht (by fits) hc
  refine he.seq (show ExecWithin w finish (z.data m s n) _ 13 from ?_)
  by_cases hv : z.verdict = 0
  · have hz : advanced m s n q g = z := ite_eq_left (Or.inl hv)
    rw [hz]
    exact (ExecWithin.branch_pos (x := z.data m s n) (cond := .eq 13 9) hv
      (ExecWithin.copy_self (d := 13))).mono (by decide)
  · by_cases ha : z.row 0 = 0
    · have hz : advanced m s n q g = z := ite_eq_left (Or.inr ha)
      rw [hz]
      exact (ExecWithin.branch_neg (x := z.data m s n) (cond := .eq 13 9) hv
        (ExecWithin.branch_pos (x := z.data m s n) (cond := .eq 0 9) ha
          (ExecWithin.copy_self (d := 13)))).mono (by decide)
    · have hz : advanced m s n q g = pushed z := ite_eq_right (not_or.mpr ⟨hv, ha⟩)
      rw [hz]
      have hc' : result m s n (fetched (popped q)) g = true := by
        change (result m s n (fetched (popped q)) g).toNat ≠ 0 at hv
        cases hb : result m s n (fetched (popped q)) g <;> simp_all
      have hcut := cut_le (fetched (popped q)) g hc' ha
      have htop : Fits w (z.top + 4) := by
        change Fits w (q.top - 2 + 4)
        fits
      exact ExecWithin.branch_neg (x := z.data m s n) (cond := .eq 13 9) hv
        (ExecWithin.branch_neg (x := z.data m s n) (cond := .eq 0 9) ha
          (push_exec z hcut hd htop).within)

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal
