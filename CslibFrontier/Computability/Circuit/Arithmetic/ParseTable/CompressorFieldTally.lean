/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Div

/-! # Scan the physical compressor counters over a finite field

Over a finite field `K` with `q` elements the
scalars are stored by their codes `enc a < q`, and three tables in memory describe the field:
the powers `a ^ e` for `e < q`, the products `a * b`, and an output value `φ a` in
`ZMod p`. A power `a ^ t` equals `a ^ redExp q t`, where a positive exponent is reduced modulo
`q - 1` into `[1, q - 1]`, so every factor costs a fixed number of instructions. The scan
returns `(φ (∏ i, s i ^ t i)).val` in `27 * L + 9` instructions for `L` scalars.
The output table may encode any function `φ : K → ZMod p`. An additive coordinate is
one application. The eight-register program leaves memory unchanged.

## Main definitions

* `accumulate`: the code of the running product, read from the tables.
* `code`: the native scan.

## Main results

* `code_exec`: the native scan computes `accumulate` and reads its coordinate.
* `code_exec_field`: with tables of a finite field, the result is the coordinate of the monomial.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorFieldTally

open WordRAM FieldTheory.Finite

/-- The code of the product of the running code `acc` with the power `scalar ^ exponent`, read
from the power table at `pow` and the product table at `mul`. -/
@[expose] def stepCode (mem : ℕ → ℕ) (q pow mul acc scalar exponent : ℕ) : ℕ :=
  mem (acc * q + mem (scalar * q + redExp q exponent + pow) + mul)

/-- The code of the running product over a list of scalar codes, with the exponents read from
consecutive counters. -/
@[expose] def accumulate (mem : ℕ → ℕ) (q pow mul : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | acc, _, [] => acc
  | acc, counter, scalar :: rest =>
    accumulate mem q pow mul (stepCode mem q pow mul acc scalar (mem counter)) (counter + 1) rest

private abbrev scalarPtr : Fin 8 := 0
private abbrev countPtr : Fin 8 := 1
private abbrev remaining : Fin 8 := 2

/-- The result register: the running code, and at the end the coordinate of the monomial,
either zero or one. -/
abbrev result : Fin 8 := 3

/-- The register holding one, the bound of the fair comparison choice. Inside a factor it is
also the scratch register of the constants. -/
abbrev unitReg : Fin 8 := 4

private abbrev value : Fin 8 := 5
private abbrev exponent : Fin 8 := 6

/-- The register holding zero, returned by the rejected branch. Inside a factor it holds the
modulus `q - 1` of the exponent reduction. -/
abbrev zeroReg : Fin 8 := 7

private def more : Cond 8 := .lt zeroReg remaining

private def reduce (q : ℕ) : Code .exact 8 :=
  .branch (.eq exponent zeroReg)
    (.seq (.op (.copy value value)) <| .seq (.op (.copy value value)) <|
      .seq (.op (.copy value value)) <| .seq (.op (.copy value value)) (.op (.copy value value)))
    (.seq (.op (.exactBin .sub exponent exponent unitReg)) <|
      .seq (.op (.const zeroReg (q - 1))) <|
      .seq (.op (.exactBin .mod exponent exponent zeroReg))
        (.op (.exactBin .add exponent exponent unitReg)))

private def body (q pow mul : ℕ) : Code .exact 8 :=
  .seq (.op (.load value scalarPtr)) <| .seq (.op (.load exponent countPtr)) <|
  .seq (reduce q) <| .seq (.op (.const zeroReg 0)) <|
  .seq (.op (.const unitReg q)) <| .seq (.op (.exactBin .mul value value unitReg)) <|
  .seq (.op (.exactBin .add value value exponent)) <| .seq (.op (.const unitReg pow)) <|
  .seq (.op (.exactBin .add value value unitReg)) <| .seq (.op (.load exponent value)) <|
  .seq (.op (.const unitReg q)) <| .seq (.op (.exactBin .mul result result unitReg)) <|
  .seq (.op (.exactBin .add result result exponent)) <| .seq (.op (.const unitReg mul)) <|
  .seq (.op (.exactBin .add result result unitReg)) <| .seq (.op (.load result result)) <|
  .seq (.op (.const unitReg 1)) <| .seq (.op (.exactBin .add scalarPtr scalarPtr unitReg)) <|
  .seq (.op (.exactBin .add countPtr countPtr unitReg))
    (.op (.exactBin .sub remaining remaining unitReg))

/-- The scan state before a factor: the pointers, the remaining count, the constants and the
running code. -/
private structure Ready (x : Data 8) (source base n a : ℕ) : Prop where
  hSource : x.regs scalarPtr = source
  hBase : x.regs countPtr = base
  hCount : x.regs remaining = n
  hUnit : x.regs unitReg = 1
  hZero : x.regs zeroReg = 0
  hAcc : x.regs result = a

private theorem scan_exec {w q pow mul : ℕ} (hq : 2 ≤ q) (words : List ℕ) (x : Data 8)
    (source base a : ℕ) (ready : Ready x source base words.length a)
    (hRead : ∀ i : Fin words.length, x.mem (source + i.val) = words[i.val])
    (hWords : ∀ i : Fin words.length, words[i.val] < q) (ha : a < q)
    (hPowT : ∀ s < q, ∀ e < q, x.mem (s * q + e + pow) < q)
    (hMulT : ∀ b < q, ∀ c < q, x.mem (b * q + c + mul) < q)
    (hMem : ∀ i, Fits w (x.mem i))
    (hPowFit : Fits w (q * q + pow)) (hMulFit : Fits w (q * q + mul))
    (hSrcEnd : Fits w (source + words.length)) (hBaseEnd : Fits w (base + words.length)) :
    ∃ y, Exec w (.loop more (body q pow mul)) x y (27 * words.length + 2) ∧ y.mem = x.mem ∧
      y.regs result = accumulate x.mem q pow mul a base words ∧
      y.regs unitReg = 1 ∧ y.regs zeroReg = 0 := by
  have fq : Fits w q := hPowFit.of_le (by nlinarith)
  have fq1 : Fits w (q - 1) := fq.of_le (by omega)
  have fp : Fits w pow := hPowFit.of_le (by omega)
  have fm : Fits w mul := hMulFit.of_le (by omega)
  have f1 : Fits w 1 := fq.of_le (by omega)
  induction words generalizing x source base a with
  | nil =>
    have hStop : ¬ more.Holds x := by simp [more, Cond.Holds, ready.hZero, ready.hCount]
    exact ⟨x, .loop_exit hStop, rfl, ready.hAcc, ready.hUnit, ready.hZero⟩
  | cons s rest ih =>
    have hContinue : more.Holds x := by simp [more, Cond.Holds, ready.hZero, ready.hCount]
    have hs : x.mem source = s := by simpa using hRead ⟨0, by simp⟩
    have hsq : s < q := by simpa using hWords ⟨0, by simp⟩
    set t := x.mem base with ht
    have hred : redExp q t < q := lt_of_le_of_lt (redExp_le hq) (by omega)
    have hpw := hPowT s hsq (redExp q t) hred
    set pw := x.mem (s * q + redExp q t + pow) with hpwDef
    have hnext := hMulT a ha pw hpw
    have hqq : s * q + redExp q t + pow < q * q + pow :=
      Nat.add_lt_add_right (List.mul_add_lt_sq hsq hred) _
    have hqq' : a * q + pw + mul < q * q + mul :=
      Nat.add_lt_add_right (List.mul_add_lt_sq ha hpw) _
    have f1 : Fits w (s * q + redExp q t + pow) := hPowFit.of_le hqq.le
    have f2 : Fits w (s * q) := f1.of_le (by omega)
    have f3 : Fits w (s * q + redExp q t) := f1.of_le (by omega)
    have f4 : Fits w (a * q + pw + mul) := hMulFit.of_le hqq'.le
    have f5 : Fits w (a * q) := f4.of_le (by omega)
    have f6 : Fits w (a * q + pw) := f4.of_le (by omega)
    have fS : Fits w (source + 1) := hSrcEnd.of_le (by simp only [List.length_cons]; omega)
    have fB : Fits w (base + 1) := hBaseEnd.of_le (by simp only [List.length_cons]; omega)
    have fT : Fits w t := hMem base
    have fR : Fits w (redExp q t) := fT.of_le (redExp_le_self q t)
    have fL : Fits w rest.length := hSrcEnd.of_le (by simp only [List.length_cons]; omega)
    refine WP.Exact.exists_exec (WP.Exact.loop_iter hContinue ?_)
    by_cases h0 : t = 0
    · have hr : redExp q t = 0 := by simp [redExp, h0]
      have e0 : x.mem (s * q + pow) = pw := by simp [pw, hr]
      have g4 : Fits w (a * q + x.mem (s * q + pow) + mul) := e0 ▸ f4
      have g6 : Fits w (a * q + x.mem (s * q + pow)) := e0 ▸ f6
      wram_exec [body, reduce, ready.hSource, ready.hBase, ready.hCount, ready.hUnit, ready.hZero,
        ready.hAcc, hs, ← ht, h0, List.length_cons]
      wram_call (ih _ (source + 1) (base + 1) (x.mem (a * q + x.mem (s * q + pow) + mul)))
        with y ⟨hm, hacc, hu, hz⟩
      · refine ⟨by simp only [List.length_cons]; omega, hm, ?_, hu, hz⟩
        rw [hacc]
        simp only [accumulate, stepCode, ← ht, hr, Nat.add_zero]
        rfl
      · intro i
        wram_simp
        simpa [Nat.add_assoc, Nat.add_comm 1] using hRead i.succ
      · exact fun i => by simpa using hWords i.succ
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hSrcEnd
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hBaseEnd
    · have hr : (t - 1) % (q - 1) + 1 = redExp q t := by simp [redExp, h0]
      wram_exec [body, reduce, ready.hSource, ready.hBase, ready.hCount, ready.hUnit, ready.hZero,
        ready.hAcc, hs, ← ht, h0, hr, List.length_cons]
      wram_call (ih _ (source + 1) (base + 1) (x.mem (a * q + pw + mul)))
        with y ⟨hm, hacc, hu, hz⟩
      · refine ⟨by simp only [List.length_cons]; omega, hm, ?_, hu, hz⟩
        rw [hacc]
        simp only [accumulate, stepCode, ← ht, ← hpwDef]
        rfl
      · intro i
        wram_simp
        simpa [Nat.add_assoc, Nat.add_comm 1] using hRead i.succ
      · exact fun i => by simpa using hWords i.succ
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hSrcEnd
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hBaseEnd

private theorem accumulate_lt {q pow mul : ℕ} (hq : 2 ≤ q) (mem : ℕ → ℕ)
    (hPowT : ∀ s < q, ∀ e < q, mem (s * q + e + pow) < q)
    (hMulT : ∀ b < q, ∀ c < q, mem (b * q + c + mul) < q) (words : List ℕ)
    (hWords : ∀ i : Fin words.length, words[i.val] < q) (a base : ℕ) (ha : a < q) :
    accumulate mem q pow mul a base words < q := by
  induction words generalizing a base with
  | nil => exact ha
  | cons s rest ih =>
    have hs : s < q := by simpa using hWords ⟨0, by simp⟩
    exact ih (fun i => by simpa using hWords i.succ) _ _
      (hMulT a ha _ (hPowT s hs _ (lt_of_le_of_lt (redExp_le hq) (by omega))))

private def init (one : ℕ) : Code .exact 8 :=
  .seq (.op (.const result one)) <| .seq (.op (.const unitReg 1)) (.op (.const zeroReg 0))

private def finish (phi : ℕ) : Code .exact 8 :=
  .seq (.op (.const unitReg phi)) <| .seq (.op (.exactBin .add result result unitReg)) <|
  .seq (.op (.load result result)) (.op (.const unitReg 1))

/-- The native scan: start from the code `one` of the field unit, multiply in every factor by
table, and read the coordinate of the product from the table at `phi`. The field size `q` and
the table bases are literals of the code. -/
def code (q pow mul phi one : ℕ) : Code .exact 8 :=
  .seq (init one) (.seq (.loop more (body q pow mul)) (finish phi))

/-- The scalar codes and the parallel exponent counters are native arrays. -/
@[expose] def initial (mem : ℕ → ℕ) (scalars counters length : ℕ) : Data 8 :=
  ⟨![scalars, counters, length, 0, 0, 0, 0, 0], mem⟩

/-- The number of instructions of the scan over `L` scalars. -/
@[expose] def ticks (L : ℕ) : ℕ := 27 * L + 9

/-- **The native field scan.** It reads the coordinate of the running product of the table
powers, in `ticks` instructions, and keeps memory. -/
theorem code_exec {w q pow mul phi one : ℕ} (hq : 2 ≤ q) (mem : ℕ → ℕ) (scalars counters : ℕ)
    (words : List ℕ) (hRead : ∀ i : Fin words.length, mem (scalars + i.val) = words[i.val])
    (hWords : ∀ i : Fin words.length, words[i.val] < q) (hone : one < q)
    (hPowT : ∀ s < q, ∀ e < q, mem (s * q + e + pow) < q)
    (hMulT : ∀ b < q, ∀ c < q, mem (b * q + c + mul) < q) (hMem : ∀ i, Fits w (mem i))
    (hPowFit : Fits w (q * q + pow)) (hMulFit : Fits w (q * q + mul))
    (hPhiFit : Fits w (q + phi)) (hScalars : Fits w (scalars + words.length))
    (hCounters : Fits w (counters + words.length)) :
    ∃ y, Exec w (code q pow mul phi one) (initial mem scalars counters words.length) y
        (ticks words.length) ∧
      y.regs result = mem (phi + accumulate mem q pow mul one counters words) ∧
      y.mem = mem ∧ y.regs unitReg = 1 ∧ y.regs zeroReg = 0 := by
  have hlt := accumulate_lt hq mem hPowT hMulT words hWords one counters hone
  have fq : Fits w q := hPowFit.of_le (by nlinarith)
  have fphi : Fits w phi := hPhiFit.of_le (by omega)
  have fo : Fits w one := fq.of_le hone.le
  have f1 : Fits w 1 := fq.of_le (by omega)
  have fA : Fits w (accumulate mem q pow mul one counters words + phi) :=
    hPhiFit.of_le (by omega)
  have hinit : (initial mem scalars counters words.length).mem = mem := rfl
  refine WP.Exact.exists_exec ?_
  wram_exec [code, init, initial]
  wram_call (scan_exec (pow := pow) (mul := mul) hq words _ scalars counters one) [hinit]
    with y ⟨hm, hacc, hu, hz⟩
  wram_exec [finish, hacc, hm, hinit, Nat.add_comm phi]
  refine ⟨by unfold ticks; omega, ?_, hm, ?_, ?_⟩ <;> wram_simp [hacc, hm, hu, hz, Nat.add_comm phi]

/-- **The table product is the field product.** With power and product tables of the
field, the running code over the codes of the scalars `s` is the code of the monomial. -/
theorem accumulate_eq {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (mem : ℕ → ℕ) (pow mul : ℕ)
    (hPowT : ∀ (a : K) (e : ℕ), e < Fintype.card K →
      mem ((enc a).val * Fintype.card K + e + pow) = (enc (a ^ e)).val)
    (hMulT : ∀ a b : K,
      mem ((enc a).val * Fintype.card K + (enc b).val + mul) = (enc (a * b)).val)
    (words : List ℕ) (s : Fin words.length → K) (hs : ∀ i, words[i.val] = (enc (s i)).val)
    (c : K) (base : ℕ) :
    accumulate mem (Fintype.card K) pow mul (enc c).val base words =
      (enc (c * ∏ i : Fin words.length, s i ^ mem (base + i.val))).val := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  induction words generalizing c base with
  | nil => simp [accumulate]
  | cons a rest ih =>
    have ha : a = (enc (s 0)).val := by simpa using hs 0
    have hprod : (∏ i : Fin (a :: rest).length, s i ^ mem (base + i.val)) =
        s 0 ^ mem base * ∏ i : Fin rest.length, s i.succ ^ mem (base + 1 + i.val) :=
      (Fin.prod_univ_succ (n := rest.length) (fun i => s i ^ mem (base + i.val))).trans
        (by simp [Nat.add_assoc, Nat.add_comm 1])
    simp only [accumulate, stepCode]
    rw [hprod, ← mul_assoc]
    conv_lhs => rw [ha, hPowT _ _ (lt_of_le_of_lt (redExp_le hq) (by omega)), hMulT, pow_redExp_eq]
    exact ih (fun i => s i.succ) (fun i => by simpa using hs i.succ) _ _

variable {p : ℕ}

/-- The tables of a finite field `K` in memory, for the codes `enc` and the coordinate `φ`:
the powers `a ^ e` for `e < q` at `pow`, the products at `mul` and the coordinates at `phi`. -/
structure Tables {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) (mem : ℕ → ℕ) (pow mul phi : ℕ) : Prop where
  /-- The power table. -/
  powT : ∀ (a : K) (e : ℕ), e < Fintype.card K →
    mem ((enc a).val * Fintype.card K + e + pow) = (enc (a ^ e)).val
  /-- The product table. -/
  mulT : ∀ a b : K, mem ((enc a).val * Fintype.card K + (enc b).val + mul) = (enc (a * b)).val
  /-- The coordinate table. -/
  phiT : ∀ a : K, mem (phi + (enc a).val) = (φ a).val

/-- The number of table cells of a field with `q` elements: `q * q` powers, `q * q` products
and `q` coordinates. -/
@[expose] def tableSize (q : ℕ) : ℕ := 2 * (q * q) + q

/-- The three tables stored one after another from `tab`. -/
abbrev TablesAt {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) (mem : ℕ → ℕ) (tab : ℕ) : Prop :=
  Tables enc φ mem tab (tab + Fintype.card K * Fintype.card K)
    (tab + 2 * (Fintype.card K * Fintype.card K))

/-- Tables stored from `tab` survive any change of memory outside their cells. -/
theorem TablesAt.of_agree {K : Type*} [Field K] [Fintype K] {enc : K ≃ Fin (Fintype.card K)}
    {φ : K → ZMod p} {mem : ℕ → ℕ} {tab : ℕ} (t : TablesAt enc φ mem tab) (mem' : ℕ → ℕ)
    (hAgree : ∀ j, tab ≤ j → j < tab + tableSize (Fintype.card K) → mem' j = mem j) :
    TablesAt enc φ mem' tab := by
  unfold tableSize at hAgree
  refine ⟨fun a e he => ?_, fun a b => ?_, fun a => ?_⟩
  · rw [hAgree _ (by omega) (by have := List.mul_add_lt_sq (enc a).isLt he; omega)]
    exact t.powT a e he
  · rw [hAgree _ (by omega) (by have := List.mul_add_lt_sq (enc a).isLt (enc b).isLt; omega)]
    exact t.mulT a b
  · rw [hAgree _ (by omega) (by have := (enc a).isLt; omega)]
    exact t.phiT a

/-- The cells of the three tables of a finite field, in the order of `TablesAt`. -/
@[expose] def tableWords {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) : List ℕ :=
  List.ofFn (fun i : Fin (Fintype.card K * Fintype.card K) =>
      (enc (enc.symm ⟨i.val / Fintype.card K, Nat.div_lt_of_lt_mul i.isLt⟩ ^
        (i.val % Fintype.card K))).val) ++
    (List.ofFn (fun i : Fin (Fintype.card K * Fintype.card K) =>
      (enc (enc.symm ⟨i.val / Fintype.card K, Nat.div_lt_of_lt_mul i.isLt⟩ *
        enc.symm ⟨i.val % Fintype.card K, Nat.mod_lt _ Fintype.card_pos⟩)).val) ++
    List.ofFn (fun i : Fin (Fintype.card K) => (φ (enc.symm i)).val))

theorem length_tableWords {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) : (tableWords enc φ).length = tableSize (Fintype.card K) := by
  simp only [tableWords, List.length_append, List.length_ofFn, tableSize]
  ring

/-- Every table cell is below the field size. -/
theorem lt_of_mem_tableWords [NeZero p] {K : Type*} [Field K] [Fintype K]
    (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p) :
    p ≤ Fintype.card K → ∀ v ∈ tableWords enc φ, v < Fintype.card K := by
  intro hq v hv
  simp only [tableWords, List.mem_append, List.mem_ofFn] at hv
  rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (enc _).isLt
  · exact (enc _).isLt
  · exact (ZMod.val_lt _).trans_le hq

/-- **Stored table words are field tables.** -/
theorem tablesAt_of_read {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) (mem : ℕ → ℕ) (tab : ℕ)
    (hRead : ∀ (k : ℕ) (hk : k < (tableWords enc φ).length),
      mem (tab + k) = (tableWords enc φ)[k]) :
    TablesAt enc φ mem tab := by
  have hlen := length_tableWords enc φ
  have hmod (b e : ℕ) (he : e < Fintype.card K) :
      (b * Fintype.card K + e) % Fintype.card K = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  unfold tableSize at hlen
  refine ⟨fun a e he => ?_, fun a b => ?_, fun a => ?_⟩
  · have hk := List.mul_add_lt_sq (enc a).isLt he
    rw [show (enc a).val * Fintype.card K + e + tab =
        tab + ((enc a).val * Fintype.card K + e) by omega,
      hRead _ (by omega)]
    simp only [tableWords]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hk),
      List.getElem_ofFn]
    congr 3
    · apply enc.injective
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext (Nat.mul_add_div_of_lt _ he)
    · exact hmod _ _ he
  · have hk := List.mul_add_lt_sq (enc a).isLt (enc b).isLt
    rw [show (enc a).val * Fintype.card K + (enc b).val + (tab + Fintype.card K * Fintype.card K) =
        tab + (Fintype.card K * Fintype.card K + ((enc a).val * Fintype.card K + (enc b).val)) by
          omega, hRead _ (by omega)]
    simp only [tableWords]
    rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hk),
      List.getElem_ofFn]
    have h1 : enc.symm ⟨((enc a).val * Fintype.card K + (enc b).val) / Fintype.card K,
        Nat.div_lt_of_lt_mul hk⟩ = a := by
      apply enc.injective
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext (Nat.mul_add_div_of_lt _ (enc b).isLt)
    have h2 : enc.symm ⟨((enc a).val * Fintype.card K + (enc b).val) % Fintype.card K,
        Nat.mod_lt _ Fintype.card_pos⟩ = b := by
      apply enc.injective
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext (hmod _ _ (enc b).isLt)
    rw [h1, h2]
  · rw [show tab + 2 * (Fintype.card K * Fintype.card K) + (enc a).val =
        tab + (2 * (Fintype.card K * Fintype.card K) + (enc a).val) by omega,
      hRead _ (by have := (enc a).isLt; omega)]
    simp only [tableWords]
    rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn]
    rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 2
    apply enc.injective
    simp only [Equiv.apply_symm_apply]
    exact Fin.ext (by simp only; omega)

/-- **The native field scan returns the coordinate of the monomial.** The scalars `s` are
stored by their codes, the tables hold the powers, products and coordinates of the field, and
the counters hold the exponents. -/
theorem code_exec_field {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) {w pow mul phi : ℕ} (mem : ℕ → ℕ) (scalars counters : ℕ) (words : List ℕ)
    (s : Fin words.length → K) (hs : ∀ i, words[i.val] = (enc (s i)).val)
    (hRead : ∀ i : Fin words.length, mem (scalars + i.val) = words[i.val])
    (tables : Tables enc φ mem pow mul phi) (hMem : ∀ i, Fits w (mem i))
    (hPowFit : Fits w (Fintype.card K * Fintype.card K + pow))
    (hMulFit : Fits w (Fintype.card K * Fintype.card K + mul))
    (hPhiFit : Fits w (Fintype.card K + phi)) (hScalars : Fits w (scalars + words.length))
    (hCounters : Fits w (counters + words.length)) :
    ∃ y, Exec w (code (Fintype.card K) pow mul phi (enc 1).val)
        (initial mem scalars counters words.length) y (ticks words.length) ∧
      y.regs result = (φ (∏ i : Fin words.length, s i ^ mem (counters + i.val))).val ∧
      y.mem = mem ∧ y.regs unitReg = 1 ∧ y.regs zeroReg = 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hPowT := tables.powT
  have hMulT := tables.mulT
  have tableLt (a : K) : (enc a).val < Fintype.card K := (enc a).isLt
  have hPowT' : ∀ b < Fintype.card K, ∀ e < Fintype.card K,
      mem (b * Fintype.card K + e + pow) < Fintype.card K := fun b hb e he => by
    have := hPowT (enc.symm ⟨b, hb⟩) e he
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
    exact tableLt _
  have hMulT' : ∀ b < Fintype.card K, ∀ c < Fintype.card K,
      mem (b * Fintype.card K + c + mul) < Fintype.card K := fun b hb c hc => by
    have := hMulT (enc.symm ⟨b, hb⟩) (enc.symm ⟨c, hc⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
    exact tableLt _
  obtain ⟨y, hy, hr, hm, hu, hz⟩ := code_exec hq mem scalars counters words hRead
    (fun i => (hs i).symm ▸ tableLt _) (tableLt 1) hPowT' hMulT' hMem hPowFit hMulFit hPhiFit
    hScalars hCounters
  refine ⟨y, hy, ?_, hm, hu, hz⟩
  rw [hr, accumulate_eq enc mem pow mul hPowT hMulT words s hs, tables.phiT, one_mul]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorFieldTally
