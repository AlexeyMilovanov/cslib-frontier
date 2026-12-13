/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Native expansion of padded circuit rows into active consumer records

Each checked gate or designated output supplies its arity and up to two word
indices for operands. The native loop copies exactly the active wire numbers
and computes their distinct receiving ports, in original row and operand order.
The loop treats every arity word above one as a two-operand row. The destination
must follow the source for the output agreement theorem.

* `code_exec`: the fixed loop takes at most 23 ticks per circuit row and two to finish.
* `final_words`: the output agrees with the expansion of the original rows into wire and port pairs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ConsumerIngress

namespace IngressReg

/-- Address of the next padded gate or output record. -/
private abbrev source : Fin 11 := 0
/-- Address of the next emitted two-word consumer record. -/
abbrev target : Fin 11 := 1
/-- First raw port of the next consuming vertex. -/
private abbrev owner : Fin 11 := 2
/-- Number of padded rows left to read. -/
private abbrev remaining : Fin 11 := 3
/-- Literal zero for tests. -/
private abbrev zero : Fin 11 := 4
/-- Literal one for address arithmetic. -/
private abbrev one : Fin 11 := 5
/-- Literal three to advance to the next vertex. -/
private abbrev three : Fin 11 := 6
/-- Loaded number of actual operands. -/
private abbrev mode : Fin 11 := 7
/-- Loaded first operand wire. -/
private abbrev firstArg : Fin 11 := 8
/-- Loaded second operand wire. -/
private abbrev secondArg : Fin 11 := 9
/-- The second consuming port. -/
private abbrev secondPort : Fin 11 := 10

end IngressReg

open IngressReg

private def bump (r : Fin 11) : Code .exact 11 := .op (.exactBin .add r r one)

private def nextWord (r : Fin 11) : Code .exact 11 :=
  .seq (.op (.load r source)) (bump source)

private def readRow : Code .exact 11 :=
  .seq (nextWord mode) (.seq (nextWord firstArg) (nextWord secondArg))

private def emitPair (wire port : Fin 11) : Code .exact 11 :=
  .seq (.op (.store target wire)) <|
    .seq (bump target) <|
      .seq (.op (.store target port)) (bump target)

private def idle : Code .exact 11 := .op (.copy owner owner)

private def emitSecond : Code .exact 11 :=
  .seq (.op (.exactBin .add secondPort owner one)) (emitPair secondArg secondPort)

private def emitRow : Code .exact 11 :=
  .branch (.eq mode zero) idle
    (.seq (emitPair firstArg owner) (.branch (.eq mode one) idle emitSecond))

private def advance : Code .exact 11 :=
  .seq (.op (.exactBin .add owner owner three)) (.op (.exactBin .sub remaining remaining one))

/-- Read one padded circuit row, emit each actual operand and advance to the next vertex. -/
private def body : Code .exact 11 := .seq readRow (.seq emitRow advance)

/-- The fixed expansion loop consumes padded rows in their original circuit order. -/
def code : Code .exact 11 := .loop (.lt zero remaining) body

private def readRowData (x : Data 11) : Data 11 :=
  let a := x.regs source
  (((((x.set mode (x.mem a)).set source (a + 1)).set firstArg (x.mem (a + 1))).set source
    (a + 2)).set secondArg (x.mem (a + 2))).set source (a + 3)

private def emitPairData (wire port : Fin 11) (x : Data 11) : Data 11 :=
  let a := x.regs target
  (((x.write a (x.regs wire)).set target (a + 1)).write (a + 1) (x.regs port)).set target (a + 2)

private def emitRowData (x : Data 11) : Data 11 :=
  if x.regs mode = 0 then x else
    let y := emitPairData firstArg owner x
    if x.regs mode = 1 then y else
      emitPairData secondArg secondPort (y.set secondPort (x.regs owner + 1))

private def advanceData (x : Data 11) : Data 11 :=
  (x.set owner (x.regs owner + 3)).set remaining (x.regs remaining - 1)

/-- State just after one padded circuit row has been expanded. -/
private def stepData (x : Data 11) : Data 11 := advanceData (emitRowData (readRowData x))

/-- Constant native cost and word bounds for expansion of one padded gate or output row. -/
private theorem body_exec (w : ℕ) (x : Data 11) (h₀ : x.regs zero = 0) (h₁ : x.regs one = 1)
    (h₃ : x.regs three = 3) (hs : Fits w (x.regs source + 3)) (hd : Fits w (x.regs target + 4))
    (ho : Fits w (x.regs owner + 3)) (hr : Fits w (x.regs remaining))
    (hpos : 0 < x.regs remaining) :
    ExecWithin w body x (stepData x) 21 := by
  refine WP.execWithin ?_
  wram_exec * [body, readRow, nextWord, bump, emitRow, emitPair, emitSecond, idle, advance]
  all_goals wram_simp [stepData, advanceData, emitRowData, emitPairData, readRowData,
    Data.set_set, *]

/-- The operand arity controls the number of consecutive emitted words. -/
@[expose] def wordCount (arity : ℕ) : ℕ := if arity = 0 then 0 else if arity = 1 then 2 else 4

private theorem loaded_mode (x : Data 11) : (readRowData x).regs mode = x.mem (x.regs source) := by
  wram_simp [readRowData]

/-- Registers and memory after one row, with both effects determined by its arity. -/
private theorem step_spec (x : Data 11) :
    ((stepData x).regs source = x.regs source + 3 ∧
    (stepData x).regs target = x.regs target + wordCount (x.mem (x.regs source)) ∧
    (stepData x).regs owner = x.regs owner + 3 ∧
    (stepData x).regs remaining = x.regs remaining - 1 ∧
    (stepData x).regs zero = x.regs zero ∧
    (stepData x).regs one = x.regs one ∧
    (stepData x).regs three = x.regs three) ∧
    (let a := x.regs source
     let d := x.regs target
     let v := x.regs owner
     let first := Function.update (Function.update x.mem d (x.mem (a + 1))) (d + 1) v
     (stepData x).mem = if x.mem a = 0 then x.mem else if x.mem a = 1 then first else
       Function.update (Function.update first (d + 2) (x.mem (a + 2))) (d + 3) (v + 1)) := by
  simp only [stepData, emitRowData, loaded_mode]
  split_ifs <;> wram_simp [advanceData, readRowData, emitPairData, wordCount, *]

/-- Start the source and destination cursors at the supplied regions and the owner
port at the first non-input vertex. -/
@[expose] def initial (src dst first count : ℕ) (m : ℕ → ℕ) : Data 11 :=
  ⟨![src, dst, 3 * first, count, 0, 1, 3, 0, 0, 0, 0], m⟩

/-- State after the specified number of padded source rows. -/
def afterRows : ℕ → Data 11 → Data 11
  | 0, x => x
  | k + 1, x => stepData (afterRows k x)

/-- Every row produces at most two wire and port pairs. -/
theorem wordCount_le (k : ℕ) : wordCount k ≤ 4 := by
  unfold wordCount
  split_ifs <;> decide

private theorem prefix_regs (k : ℕ) (x : Data 11) :
    (afterRows k x).regs source = x.regs source + 3 * k ∧
    (afterRows k x).regs owner = x.regs owner + 3 * k ∧
    (afterRows k x).regs remaining = x.regs remaining - k ∧
    (afterRows k x).regs zero = x.regs zero ∧
    (afterRows k x).regs one = x.regs one ∧
    (afterRows k x).regs three = x.regs three ∧
    x.regs target ≤ (afterRows k x).regs target ∧
    (afterRows k x).regs target ≤ x.regs target + 4 * k := by
  induction k with
  | zero => simp [afterRows]
  | succ k ih =>
    obtain ⟨hu, hd, ho, hr, hz, h₁, h₃⟩ := (step_spec (afterRows k x)).1
    obtain ⟨hu', ho', hr', hz', h₁', h₃', hlo, hhi⟩ := ih
    have hw := wordCount_le ((afterRows k x).mem (x.regs source + 3 * k))
    simp only [afterRows, hu, hd, ho, hr, hz, h₁, h₃, hu', ho', hr', hz', h₁', h₃']
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, ?_, ?_⟩ <;> omega

/-- The whole fixed ingress pass has a linear native time bound and only needs the
ends of the source words, raw owner indices, and worst-case destination words to fit. -/
theorem code_exec (w src dst first count : ℕ) (m : ℕ → ℕ)
    (hs : Fits w (src + 3 * count)) (hd : Fits w (dst + 4 * count))
    (hv : Fits w (3 * (first + count))) :
    ExecWithin w code (initial src dst first count m)
      (afterRows count (initial src dst first count m)) (23 * count + 2) := by
  let x := initial src dst first count m
  rw [Nat.mul_comm 23 count]
  refine ExecWithin.loop (fun i => afterRows i x) count 21 ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, _, hrem, hz, _, _, _, _⟩ := prefix_regs i x
    change _ = count - i at hrem
    change _ = 0 at hz
    simp [Cond.Holds, hrem, hz, hi]
  · obtain ⟨_, _, hrem, hz, _, _, _, _⟩ := prefix_regs count x
    change _ = count - count at hrem
    change _ = 0 at hz
    simp [Cond.Holds, hrem, hz]
  · intro i hi
    obtain ⟨hu, ho, hr, hz, h₁, h₃, _, hspan⟩ := prefix_regs i x
    change _ = src + 3 * i at hu
    change _ = 3 * first + 3 * i at ho
    change _ = count - i at hr
    change _ ≤ dst + 4 * i at hspan
    exact body_exec w _ (hz.trans rfl) (h₁.trans rfl) (h₃.trans rfl)
      (by fits) (by fits) (by fits) (by fits) (by omega)

private theorem frame_step (x : Data 11) (a : ℕ) (h : a < x.regs target) :
    (stepData x).mem a = x.mem a := by
  rw [(step_spec x).2]
  split_ifs <;> first | rfl | update_simp

/-- All source words below the separate destination stream survive every ingress prefix. -/
theorem prefix_protected (k : ℕ) (x : Data 11) (a : ℕ) (ha : a < x.regs target) :
    (afterRows k x).mem a = x.mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, _, _, _, _, _, h, _⟩ := prefix_regs k x
    exact (frame_step _ a (ha.trans_le h)).trans ih

/-- Number of active wire/port words emitted by a prefix of the original padded rows. -/
@[expose] def emittedLength (m : ℕ → ℕ) (src : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => emittedLength m src k + wordCount (m (src + 3 * k))

/-- The final output cursor charges exactly the active operands of the original circuit rows. -/
theorem prefix_emitted (src dst first count : ℕ) (m : ℕ → ℕ)
    (hsep : src + 3 * count ≤ dst) (k : ℕ) (hk : k ≤ count) :
    (afterRows k (initial src dst first count m)).regs target =
      dst + emittedLength m src k := by
  let x := initial src dst first count m
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsrc := (prefix_regs k x).1
    change (afterRows k x).regs source = src + 3 * k at hsrc
    have hw : (afterRows k x).mem (src + 3 * k) = m (src + 3 * k) :=
      prefix_protected k x (src + 3 * k) (by
        change src + 3 * k < dst
        omega)
    obtain ⟨⟨_, hz, _⟩, _⟩ := step_spec (afterRows k x)
    change (stepData (afterRows k x)).regs target = _
    rw [hz, hsrc, hw, emittedLength, ih (by omega)]
    omega

/-- The emitted record words are the two operands and their distinct gate ports. -/
@[expose] def recordWords (mem : ℕ → ℕ) (a v : ℕ) : Fin 4 → ℕ :=
  ![mem (a + 1), v, mem (a + 2), v + 1]

private theorem step_word (x : Data 11) (q : Fin 4)
    (hq : q.val < wordCount (x.mem (x.regs source))) :
    (stepData x).mem (x.regs target + q.val) =
      recordWords x.mem (x.regs source) (x.regs owner) q := by
  rw [(step_spec x).2]
  unfold wordCount at hq
  split_ifs at hq ⊢
  · omega
  · fin_cases q <;> simp at hq <;> update_simp [recordWords] using rfl
  · fin_cases q <;> update_simp [recordWords] using rfl

/-- The emitted literal words of one padded row, omitting the inactive operand columns. -/
@[expose] def rowWords (m : ℕ → ℕ) (a v : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (wordCount (m a)) => recordWords m a v (Fin.castLE (wordCount_le _) i)

/-- Literal list model of a completed active-operand tape. -/
@[expose] def expandedWords (m : ℕ → ℕ) (src first : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    expandedWords m src first k ++ rowWords m (src + 3 * k) (3 * (first + k))

/-- The literal expanded sequence has exactly the emitted length. -/
theorem expandedWords_length (m : ℕ → ℕ) (src first k : ℕ) :
    (expandedWords m src first k).length = emittedLength m src k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [expandedWords, emittedLength, ih, rowWords]

/-- Every cell of the physically emitted consumer tape equals the literal expanded word. -/
theorem final_words (src dst first count : ℕ) (m : ℕ → ℕ)
    (hsep : src + 3 * count ≤ dst) (p : ℕ) (hp : p < emittedLength m src count) :
    (afterRows count (initial src dst first count m)).mem (dst + p) =
      (expandedWords m src first count)[p]?.getD 0 := by
  let x := initial src dst first count m
  suffices ∀ k ≤ count, p < emittedLength m src k →
      (afterRows k x).mem (dst + p) = (expandedWords m src first k)[p]?.getD 0 from
    this count le_rfl hp
  intro k hk h
  induction k with
  | zero => simp [emittedLength] at h
  | succ k ih =>
    have ht := prefix_emitted src dst first count m hsep k (by omega)
    change (afterRows k x).regs target = _ at ht
    rw [expandedWords, afterRows]
    by_cases he : p < emittedLength m src k
    · rw [List.getElem?_append_left (by rwa [expandedWords_length])]
      -- This word precedes the current output cursor.
      have hlt : dst + p < (afterRows k x).regs target := by
        rw [ht]
        exact Nat.add_lt_add_left he _
      exact (frame_step _ _ hlt).trans (ih (by omega) he)
    · rw [emittedLength] at h
      have hj : p - emittedLength m src k < wordCount (m (src + 3 * k)) := by omega
      -- The word is in the current row. Its two source cells are below the destination.
      rw [List.getElem?_append_right (by rwa [expandedWords_length, ← not_lt]),
        expandedWords_length, rowWords, List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
      let j : Fin 4 := Fin.castLE (wordCount_le _) ⟨_, hj⟩
      obtain ⟨hs, hv, _⟩ := prefix_regs k x
      change _ = src + 3 * k at hs
      change _ = 3 * first + 3 * k at hv
      have hm (i : ℕ) (hi : i ≤ 2) :
          (afterRows k x).mem (src + 3 * k + i) = m (src + 3 * k + i) :=
        prefix_protected k x _ (show src + 3 * k + i < dst by omega)
      have hrow := step_word (afterRows k x) j (by
        rw [hs, show (afterRows k x).mem (src + 3 * k) = _ from hm 0 (by decide)]
        exact hj)
      have addr : dst + emittedLength m src k + j.val = dst + p := by
        simp only [j, Fin.val_castLE, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt he)]
      rw [hs, hv, ht, ← Nat.left_distrib, addr] at hrow
      rw [hrow]
      simp only [recordWords, j, hm 1 (by decide), hm 2 (by decide)]

end Cslib.WordRAM.RegisterTrace.Compiler.ConsumerIngress
