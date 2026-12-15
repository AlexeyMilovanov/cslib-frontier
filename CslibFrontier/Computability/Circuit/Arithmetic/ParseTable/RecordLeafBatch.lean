/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafProcessor
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed batch verification of signed leaf words

The outer verifier advances along rectangular arrays of preload-validated six-word records
and binary wiring words. It reuses a single leaf counter bank and retains the conjunction
of every processor's verdict.

## Main results

* `code_size` counts the flat instructions of the batch program.
* `exec` characterizes its verdict and bounds its execution time.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafBatch

open Cslib.WordRAM

private abbrev rowPtr : Fin 37 := 24
private abbrev wordPtr : Fin 37 := 25
private abbrev rowCount : Fin 37 := 26
private abbrev wordLength : Fin 37 := 27
private abbrev leafBase : Fin 37 := 28
private abbrev leafEnd : Fin 37 := 29
private abbrev rowStride : Fin 37 := 30
private abbrev left : Fin 37 := 31
/-- Global output register, containing one if every processor accepts. -/
abbrev verdict : Fin 37 := 32
private abbrev zero : Fin 37 := 33
private abbrev one : Fin 37 := 34
private abbrev six : Fin 37 := 35
private abbrev two : Fin 37 := 36

private def bank (i : Fin 24) : Fin 37 := Fin.castAdd 13 i
private theorem bank_injective : Function.Injective bank := Fin.castAdd_injective 24 13

private def sources : Fin 24 → Fin 37 :=
  ![leafBase, leafEnd, zero, one, rowPtr, rowCount, leafBase, zero, one, six, zero, zero,
    zero, two, wordPtr, leafBase, wordLength, one, one, zero, zero, zero, zero, zero]

private def prepare : Code .exact 37 := copyBank sources bank zero

private def call : Code .exact 37 := LeafProcessor.code.rename bank

private def keep : Code .exact 37 := .op (.copy verdict verdict)
private def reject : Code .exact 37 := .op (.copy verdict zero)
private def collect : Code .exact 37 := .branch (.eq (bank LeafProcessor.verdict) one) keep reject

private def advance : Code .exact 37 := ram_exact[
  rowPtr ← rowPtr + rowStride; wordPtr ← wordPtr + wordLength; left ← left - one ]

private def body : Code .exact 37 := .seq prepare (.seq call (.seq collect advance))

/-- One fixed batch program for any number of processor words or record slots. -/
def code : Code .exact 37 := .loop (.lt zero left) body

/-- The compiled outer and inner loops together use seventy-three flat instructions. -/
theorem code_size : code.size = 73 := by
  have hprep : prepare.size = 25 := rfl
  have hcollect : collect.size = 4 := rfl
  have hadvance : advance.size = 3 := rfl
  change body.size + 3 = 73
  simp only [body, Code.size_seq, hprep, call, Code.size_rename,
    LeafProcessor.code_size,
    hcollect, hadvance]

private structure State where
  scratch : Fin 24 → ℕ
  row : ℕ
  word : ℕ
  count : ℕ
  ok : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (rows n base : ℕ) : Data 37 :=
  ⟨fun i => Fin.addCases q.scratch
    ![q.row, q.word, rows, n, base, base + n * 2, 6 * rows, q.count, q.ok, 0, 1, 6, 2] i, q.mem⟩

/-- Initialize the two physical array cursors and reuse the single `2n`-cell leaf bank at `base`. -/
@[expose] def initial (src wires base rows n processors : ℕ) (mem : ℕ → ℕ) : Data 37 :=
  ⟨fun i => Fin.addCases (fun _ : Fin 24 => (0 : ℕ))
    ![src, wires, rows, n, base, base + n * 2, 6 * rows, processors, 1, 0, 1, 6, 2] i, mem⟩

private theorem bank_ne_outer (i : Fin 24) (j : Fin 13) : bank i ≠ Fin.natAdd 24 j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 24 + j.val at hv
  omega

private theorem extend_data (q : State) (rows n base : ℕ) (d : Data 24) :
    d.extend bank (q.data rows n base) =
      ({ q with scratch := d.regs, mem := d.mem }).data rows n base := by
  apply Data.ext
  · funext i
    refine Fin.addCases (m := 24) (n := 13) (motive := fun j =>
      (d.extend bank (q.data rows n base)).regs j =
        (({ q with scratch := d.regs, mem := d.mem }).data rows n base).regs j) ?_ ?_ i
    · intro j
      change Function.extend bank d.regs (q.data rows n base).regs (bank j) = _
      rw [bank_injective.extend_apply]
      simp only [State.data, Fin.addCases_left]
    · intro j
      rw [Data.extend_regs_of_forall_ne _ _ _ (fun i => bank_ne_outer i j)]
      simp only [State.data, Fin.addCases_right]
  · rfl

variable {w rows n base : ℕ}

private theorem prepare_exec (q : State) :
    ExecWithin w prepare (q.data rows n base)
      ((LeafProcessor.initial q.row q.word base rows n q.mem).extend bank (q.data rows n base))
      25 := by
  let x := q.data rows n base
  let d := LeafProcessor.initial q.row q.word base rows n q.mem
  have hsrc (i j) : sources i ≠ bank j := by
    intro h
    have hv := congrArg Fin.val h
    have hlow : (bank j).val < 24 := j.isLt
    have hhigh : 24 ≤ (sources i).val := by fin_cases i <;> decide
    omega
  obtain ⟨y, hy, hm, hout, hframe⟩ := copyBank_exec sources bank zero bank_injective hsrc w x
  have he : y = d.extend bank x := by
    apply Data.ext
    · funext i
      refine Fin.addCases (m := 24) (n := 13) (motive := fun j =>
        y.regs j = (d.extend bank x).regs j) ?_ ?_ i
      · intro j
        change y.regs (bank j) = Function.extend bank d.regs x.regs (bank j)
        rw [hout, bank_injective.extend_apply]
        fin_cases j <;> rfl
      · intro j
        rw [hframe _ (fun i => bank_ne_outer i j),
          Data.extend_regs_of_forall_ne _ _ _ (fun i => bank_ne_outer i j)]
    · exact hm
  exact he ▸ hy

private def collected (q : State) : State :=
  { q with ok := if q.scratch LeafProcessor.verdict = 1 then q.ok else 0 }

private theorem collect_exec (q : State) :
    ExecWithin w collect (q.data rows n base) ((collected q).data rows n base) 3 := by
  by_cases h : q.scratch LeafProcessor.verdict = 1
  · have hp : (Cond.eq (bank LeafProcessor.verdict) one).Holds (q.data rows n base) := h
    simp only [collected, h, ↓reduceIte, collect, keep]
    exact (Exec.copy_self.within.branch_pos hp).mono (by omega)
  · have hn : ¬(Cond.eq (bank LeafProcessor.verdict) one).Holds (q.data rows n base) := h
    have he : (collected q).data rows n base = (q.data rows n base).set verdict 0 := by
      simp only [collected, h, ↓reduceIte]
      apply Data.ext
      · funext i
        refine Fin.addCases (m := 24) (n := 13) (motive := fun j =>
          (({ q with ok := 0 }).data rows n base).regs j =
            ((q.data rows n base).set verdict 0).regs j) ?_ ?_ i
        · intro j
          have hne : Fin.castAdd 13 j ≠ verdict := bank_ne_outer j (8 : Fin 13)
          simp only [Data.set_regs, Function.update_of_ne hne, State.data, Fin.addCases_left]
        · intro j
          fin_cases j <;> rfl
      · rfl
    rw [he]
    exact Exec.copy.within.branch_neg hn

private def advanced (q : State) (rows n : ℕ) : State :=
  { q with
    row := q.row + 6 * rows
    word := q.word + n
    count := q.count - 1 }

private theorem advance_exec (q : State) (hp : 0 < q.count)
    (hr : Fits w (q.row + 6 * rows)) (hs : Fits w (q.word + n)) (hc : Fits w q.count) :
    Exec w advance (q.data rows n base) ((advanced q rows n).data rows n base) 3 := by
  have hsub := hc.of_le (Nat.sub_le q.count 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, State.data, hr, hs, hsub, (by omega : 1 ≤ q.count)]
  · apply Data.ext
    · funext i
      refine Fin.addCases (m := 24) (n := 13) ?_ ?_ i
      · intro j
        have hrow : Fin.castAdd 13 j ≠ rowPtr := bank_ne_outer j (0 : Fin 13)
        have hword : Fin.castAdd 13 j ≠ wordPtr := bank_ne_outer j (1 : Fin 13)
        have hcnt : Fin.castAdd 13 j ≠ left := bank_ne_outer j (7 : Fin 13)
        simp only [Data.set_regs, Function.update_of_ne hrow, Function.update_of_ne hword,
          Function.update_of_ne hcnt, advanced, State.data, Fin.addCases_left]
      · intro j
        fin_cases j <;> rfl
    · rfl
  all_goals assumption

private theorem one_exec {s : ℕ} (q : State) (xs : List (Param (n * 2) s n))
    (word : Fin n → Bool) (hlen : xs.length = rows) (hp : 0 < q.count) (hc : Fits w q.count)
    (hrow : q.row + 6 * rows ≤ base) (hword : q.word + n ≤ base) (hfit : Fits w (base + n * 2))
    (hin : ∀ i (hi : i < xs.length) (j : Fin 6), q.mem (q.row + 6 * i + j.val) = encode xs[i] j)
    (hbits : ∀ i : Fin n, q.mem (q.word + i.val) = (word i).toNat) :
    ∃ q' : State, ExecWithin w body (q.data rows n base) (q'.data rows n base)
        (12 * rows + 22 * n + 37) ∧
      q'.row = q.row + 6 * rows ∧ q'.word = q.word + n ∧ q'.count = q.count - 1 ∧
      (q'.ok = 1 ↔ q.ok = 1 ∧ inputHistogram xs = parseExponent word) ∧
      q'.ok ≤ q.ok ∧ ∀ j, j < base ∨ base + n * 2 ≤ j → q'.mem j = q.mem j := by
  let a := (LeafProcessor.initial q.row q.word base rows n q.mem).extend bank (q.data rows n base)
  have hprep : ExecWithin w prepare (q.data rows n base) a 25 := prepare_exec q
  obtain ⟨y, hy, hv, _, hm⟩ := LeafProcessor.exec word xs q.row q.word base q.mem
    (by simpa only [hlen] using hrow) hword hfit hin hbits
  have hi : a.comap bank = LeafProcessor.initial q.row q.word base xs.length n q.mem := by
    rw [hlen]
    exact Data.comap_extend bank_injective _ _
  rw [← hi, hlen] at hy
  have he := hy.rename bank_injective
  change ExecWithin w call a (y.extend bank a) (12 * rows + 22 * n + 6) at he
  let b : State := { q with scratch := y.regs, mem := y.mem }
  have hb : y.extend bank a = b.data rows n base := by
    dsimp only [a]
    rw [Data.extend_extend bank_injective, extend_data]
  rw [hb] at he
  let q' := advanced (collected b) rows n
  have hadv := advance_exec (rows := rows) (n := n) (base := base) (collected b) hp
    (by change Fits w (q.row + 6 * rows); fits) (by change Fits w (q.word + n); fits) hc
  refine ⟨q', (hprep.seq (he.seq ((collect_exec b).seq hadv.within))).mono (by omega),
    rfl, rfl, rfl, ?_, ?_, hm⟩
  · change (if y.regs LeafProcessor.verdict = 1 then q.ok else 0) = 1 ↔ _
    by_cases h : y.regs LeafProcessor.verdict = 1
    · simp [h, hv.mp h]
    · have hmiss : inputHistogram xs ≠ parseExponent word := fun hh => h (hv.mpr hh)
      simp [h, hmiss]
  · change (if y.regs LeafProcessor.verdict = 1 then q.ok else 0) ≤ q.ok
    split <;> omega

/-- The verified clock for a rectangular batch with `rows` record slots per processor. -/
@[expose] def ticks (rows n processors : ℕ) : ℕ := (12 * rows + 22 * n + 39) * processors + 2

private theorem loop_exec {s p : ℕ} (q : State)
    (records : Fin p → Fin rows → Param (n * 2) s n)
    (words : Fin p → Fin n → Bool) (hp : q.count = p) (hcap : Fits w p)
    (hrow : q.row + p * (6 * rows) ≤ base) (hword : q.word + p * n ≤ base)
    (hfit : Fits w (base + n * 2))
    (hin : ∀ (i : Fin p) (j : Fin rows) (f : Fin 6),
      q.mem (q.row + i.val * (6 * rows) + 6 * j.val + f.val) = encode (records i j) f)
    (hbits : ∀ (i : Fin p) (j : Fin n),
      q.mem (q.word + i.val * n + j.val) = (words i j).toNat) :
    ∃ y, ExecWithin w code (q.data rows n base) y (ticks rows n p) ∧
      (y.regs verdict = 1 ↔
        q.ok = 1 ∧ ∀ i, inputHistogram (List.ofFn (records i)) = parseExponent (words i)) ∧
      y.regs verdict ≤ q.ok ∧ ∀ j, j < base ∨ base + n * 2 ≤ j → y.mem j = q.mem j := by
  induction p generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero left).Holds (q.data rows n base) := by
      change ¬0 < q.count
      omega
    refine ⟨q.data rows n base, .loop_exit hstop, ?_, Nat.le_refl _, fun _ _ => rfl⟩
    change q.ok = 1 ↔ _
    simp
  | succ p ih =>
    have hcont : 0 < q.count := by omega
    have hcap' : Fits w q.count := hp ▸ hcap
    have hrowHead : q.row + 6 * rows ≤ base := by rw [Nat.succ_mul] at hrow; omega
    have hwordHead : q.word + n ≤ base := by rw [Nat.succ_mul] at hword; omega
    let xs := List.ofFn (records 0)
    have hlen : xs.length = rows := List.length_ofFn
    have hhead (i : ℕ) (hi : i < xs.length) (f : Fin 6) :
        q.mem (q.row + 6 * i + f.val) = encode xs[i] f := by
      have hi' : i < rows := hlen ▸ hi
      simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, xs, List.getElem_ofFn]
        using hin 0 ⟨i, hi'⟩ f
    have hwHead (i : Fin n) : q.mem (q.word + i.val) = (words 0 i).toNat := by
      simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using hbits 0 i
    obtain ⟨q', hstep, hrow', hword', hcount', hok, hmon, hframe⟩ :=
      one_exec q xs (words 0) hlen hcont hcap' hrowHead hwordHead hfit hhead hwHead
    have hp' : q'.count = p := by omega
    have hrect : q'.row + p * (6 * rows) ≤ base := by rw [Nat.succ_mul] at hrow; omega
    have hwrect : q'.word + p * n ≤ base := by rw [Nat.succ_mul] at hword; omega
    have htail (i : Fin p) (j : Fin rows) (f : Fin 6) :
        q'.mem (q'.row + i.val * (6 * rows) + 6 * j.val + f.val) = encode (records i.succ j) f := by
      have hbelow : q'.row + i.val * (6 * rows) + 6 * j.val + f.val < base := by
        have hi := Nat.mul_le_mul_right (6 * rows) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hi
        have hj := j.isLt
        have hf := f.isLt
        omega
      rw [hframe _ (Or.inl hbelow), hrow']
      have H := hin i.succ j f
      rw [Fin.val_succ, Nat.succ_mul] at H
      rw [show q.row + 6 * rows + i.val * (6 * rows) =
        q.row + (i.val * (6 * rows) + 6 * rows) by omega]
      exact H
    have hwtail (i : Fin p) (j : Fin n) :
        q'.mem (q'.word + i.val * n + j.val) = (words i.succ j).toNat := by
      have hbelow : q'.word + i.val * n + j.val < base := by
        have hi := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hi
        have hj := j.isLt
        omega
      rw [hframe _ (Or.inl hbelow), hword']
      have H := hbits i.succ j
      rw [Fin.val_succ, Nat.succ_mul] at H
      rw [show q.word + n + i.val * n = q.word + (i.val * n + n) by omega]
      exact H
    obtain ⟨y, hy, hv, hsmall, hm⟩ := ih q' (records ∘ Fin.succ) (words ∘ Fin.succ) hp'
      (by fits) hrect hwrect htail hwtail
    have hgo : (Cond.lt zero left).Holds (q.data rows n base) := hcont
    refine ⟨y, (ExecWithin.loop_iter hgo hstep hy).mono ?_, ?_, hsmall.trans hmon,
      fun j hj => (hm j hj).trans (hframe j hj)⟩
    · rw [ticks, ticks, Nat.mul_succ]
      omega
    · rw [hv, hok]
      constructor
      · rintro ⟨⟨hOk, hhead⟩, htail⟩
        exact ⟨hOk, fun i => Fin.cases hhead htail i⟩
      · rintro ⟨hOk, hAll⟩
        exact ⟨⟨hOk, hAll 0⟩, fun i => hAll i.succ⟩

/-- With no processors, the native loop takes two ticks and leaves the whole state unchanged. -/
theorem exec_zero (src wires base rows n : ℕ) (mem : ℕ → ℕ) :
    Exec w code (initial src wires base rows n 0 mem) (initial src wires base rows n 0 mem) 2 := by
  apply Exec.loop_exit
  change ¬0 < 0
  exact Nat.lt_irrefl 0

/-- The cursor endpoints, processor count, stride and six-word constant bound the input words. -/
theorem initial_fits (src wires base rows n processors : ℕ) (mem : ℕ → ℕ)
    (hrow : src ≤ base) (hword : wires ≤ base) (hfit : Fits w (base + n * 2))
    (hprocessors : Fits w processors) (hstride : Fits w (6 * rows)) (h₆ : Fits w 6)
    (i : Fin 37) : Fits w ((initial src wires base rows n processors mem).regs i) := by
  have hb : Fits w base := by fits
  have hs := hb.of_le hrow
  have hw := hb.of_le hword
  have hn : Fits w n := by fits
  have hr : Fits w rows := by fits
  have h₀ := fits_zero w
  have h₁ : Fits w 1 := h₆.of_le (by decide)
  have h₂ : Fits w 2 := h₆.of_le (by decide)
  refine Fin.addCases (m := 24) (n := 13) (motive := fun j =>
    Fits w ((initial src wires base rows n processors mem).regs j)) ?_ ?_ i
  · intro j
    simpa only [initial, Fin.addCases_left] using h₀
  · intro j
    simp only [initial, Fin.addCases_right]
    fin_cases j <;>
      first
      | exact hs
      | exact hw
      | exact hr
      | exact hn
      | exact hb
      | exact hfit
      | exact hstride
      | exact hprocessors
      | exact h₁
      | exact h₀
      | exact h₆
      | exact h₂

/-- Verify all processor words from the two rectangular arrays. A single private bank is reset
on each iteration. Zero processors accept the empty conjunction without touching memory. -/
theorem exec {s p : ℕ} (records : Fin p → Fin rows → Param (n * 2) s n)
    (words : Fin p → Fin n → Bool) (src wires base : ℕ) (mem : ℕ → ℕ)
    (hcap : Fits w p) (hrow : src + p * (6 * rows) ≤ base) (hword : wires + p * n ≤ base)
    (hfit : Fits w (base + n * 2))
    (hin : ∀ (i : Fin p) (j : Fin rows) (f : Fin 6),
      mem (src + i.val * (6 * rows) + 6 * j.val + f.val) = encode (records i j) f)
    (hbits : ∀ (i : Fin p) (j : Fin n), mem (wires + i.val * n + j.val) = (words i j).toNat) :
    ∃ y, ExecWithin w code (initial src wires base rows n p mem) y (ticks rows n p) ∧
      (y.regs verdict = 1 ↔
        ∀ i, inputHistogram (List.ofFn (records i)) = parseExponent (words i)) ∧
      y.regs verdict ≤ 1 ∧ ∀ j, j < base ∨ base + n * 2 ≤ j → y.mem j = mem j := by
  obtain ⟨y, hy, hv, hsmall, hm⟩ := loop_exec ⟨fun _ => 0, src, wires, p, 1, mem⟩ records words
    rfl hcap hrow hword hfit hin hbits
  exact ⟨y, hy, by simpa only [true_and] using hv, hsmall, hm⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafBatch

end
