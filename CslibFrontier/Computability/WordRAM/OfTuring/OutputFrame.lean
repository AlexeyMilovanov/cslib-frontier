/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow
import CslibFrontier.Computability.WordRAM.OfTuring.OutputTape
import CslibFrontier.Computability.WordRAM.ScratchInput
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Tactic.Fits
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Exporting a redirected output tape as a framed native array

A fixed exact WordRAM block reads the strided symbols until their blank,
removes the symbol tag and stores their length and bits contiguously.

## Main definitions

* `Cslib.WordRAM.OutputFrame.tapeBank` locates the transducer's registers.
* `Cslib.WordRAM.OutputFrame.exportBank` locates the exporter's registers, including
  the destination register `Cslib.WordRAM.OutputFrame.dst`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_outputFrame` runs a
  polynomial-time transducer and exports its output in a disjoint caller-supplied frame.
-/

public section

namespace Cslib.WordRAM.OutputFrame

open OfTuring ScratchInput

/-- Register holding the first strided symbol address. -/
private abbrev src : Fin 9 := 0
/-- Register holding the output frame base. -/
abbrev dst : Fin 9 := 1
/-- Register holding the stride. -/
private abbrev strideReg : Fin 9 := 2
/-- Current input address. -/
private abbrev current : Fin 9 := 3
/-- Number of bits written so far. -/
private abbrev count : Fin 9 := 4
/-- Current symbol and decoded bit. -/
private abbrev value : Fin 9 := 5
/-- Address of the next output bit. -/
private abbrev addr : Fin 9 := 6
/-- Constant increment. -/
private abbrev one : Fin 9 := 7
/-- The blank symbol. -/
private abbrev zero : Fin 9 := 8

/-- Decode a current nonblank symbol, write it, and read the next symbol. -/
private def body : Code .exact 9 := ram_exact[
  value ← value - one; count ← count + one; addr ← dst + count; *addr ← value;
  current ← current + strideReg; value ← *current ]

/-- Export every symbol up to the first blank and write the final length. -/
private def program : Code .exact 9 := ram_exact[
  count ← #0; one ← #1; zero ← #0; current ← src; value ← *current;
  while zero < value do [⟪body⟫]; *dst ← count ]

/-- The native export writes the complete length-plus-bits frame. It takes at most
eight instructions per output bit plus eight, excluding a final halt. -/
private theorem exec {w : ℕ} (x : Data 9) (out : List Bool)
    (hsrc : Fits w (x.regs src + x.regs strideReg * out.length))
    (hdst : Fits w (x.regs dst + out.length))
    (hsep : x.regs src + x.regs strideReg * out.length < x.regs dst ∨
      x.regs dst + out.length < x.regs src)
    (hread : ∀ j ≤ out.length,
      x.mem (x.regs src + x.regs strideReg * j) = symCode out[j]?) :
    ∃ y, ExecWithin w program x y (8 * out.length + 8) ∧
      (∀ j ≤ out.length, y.mem (x.regs dst + j) = (Data.init (out.map Bool.toNat) : Data 9).mem j) ∧
      (∀ j, j < x.regs dst ∨ x.regs dst + out.length < j → y.mem j = x.mem j) := by
  have h1 : Fits w 1 := by fits
  let S := x.regs src
  let D := x.regs dst
  let s := x.regs strideReg
  let n := out.length
  let bits (j : ℕ) := (out[j]?.getD false).toNat
  have hr0 : x.mem S = symCode out[0]? := by simpa [S, s] using hread 0 (Nat.zero_le _)
  let P (j : ℕ) (y : Data 9) : Prop :=
    y.regs dst = D ∧ y.regs strideReg = s ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs current = S + s * j ∧ y.regs count = j ∧ y.regs value = symCode out[j]? ∧
    y.mem = installPrefix x.mem bits (D + 1) j
  have hloop : ∀ d j (y : Data 9), j + d = n → P j y →
      ∃ z, ExecWithin w (.loop (.lt zero value) body) y z (8 * d + 2) ∧ P n z := by
    intro d
    induction d with
    | zero =>
      intro j y hj hy
      have hjn : j = n := by omega
      subst j
      have ⟨_, _, _, hzero, _, _, hvalue, _⟩ := hy
      have hz : y.regs value = 0 := by
        rw [hvalue, List.getElem?_eq_none (show out.length ≤ n from le_rfl)]
        rfl
      have hc : ¬(Cond.lt zero value).Holds y := by simp [Cond.holds_lt, hzero, hz]
      exact ⟨y, by simpa using ExecWithin.loop_exit hc, hy⟩
    | succ d ih =>
      intro j y hj hy
      obtain ⟨hd, hstride, ho, hz, hcurr, hcnt, hvalue, hmem⟩ := hy
      have hjn : j < out.length := by
        change j < n
        omega
      have hle : s * (j + 1) ≤ s * n := Nat.mul_le_mul_left s hjn
      have outside : S + s * (j + 1) < D ∨ D + n < S + s * (j + 1) := by
        change S + s * n < D ∨ D + n < S at hsep
        omega
      have hBD : S + s * (j + 1) ≠ D + (j + 1) := by omega
      have hread' : y.mem (S + s * (j + 1)) = symCode out[j + 1]? := by
        rw [hmem, installPrefix_outside (by omega), hread (j + 1) hjn]
      have hA : Fits w (D + (j + 1)) := hdst.of_le (Nat.add_le_add_left hjn _)
      have hC : Fits w (j + 1) := hA.of_le (Nat.le_add_left _ _)
      have hS : Fits w (S + s * (j + 1)) :=
        hsrc.of_le (Nat.add_le_add_left hle _)
      have hV : y.regs value = bits j + 1 := by
        rw [hvalue, List.getElem?_eq_getElem hjn]
        simp [bits, List.getElem?_eq_getElem hjn, symCode]
      have hbit : Fits w (bits j) := h1.of_le (Bool.toNat_le _)
      have hc : (Cond.lt zero value).Holds y := by simp [Cond.holds_lt, hz, hV]
      have hadd : (S + s * j) + s = S + s * (j + 1) := by simp [Nat.mul_succ, Nat.add_assoc]
      obtain ⟨z, hbody, hzP⟩ : ∃ z, ExecWithin w body y z 6 ∧ P (j + 1) z := by
        wram_exec [body, hd, hstride, ho, hz, hcurr, hcnt, hV, hbit, hA, hC, hS, hadd, hread']
        dsimp only [P]
        wram_simp [hd, hstride, ho, hz, hmem, ← installPrefix_succ,
          Function.update_of_ne hBD, hread']
        rw [show D + (j + 1) = D + 1 + j by omega]
      obtain ⟨z', he, hz'⟩ := ih (j + 1) z (by omega) hzP
      exact ⟨z', (ExecWithin.loop_iter hc hbody he).mono (by omega), hz'⟩
  wram_exec [program, hr0, S, h1]
  refine WP.of_spec (hloop n 0 _ (by omega) ?_) ?_
  · dsimp only [P]
    wram_simp [Nat.mul_zero, S, D, s, hr0, installPrefix_zero]
  · rintro y ⟨hd, _, _, _, _, hcount, _, hmem⟩
    wram_exec [hd, hcount]
    constructor
    · intro j hj
      rcases j with _ | j
      · simp [Data.init_mem_zero, n, D]
      · have hjn : j < n := by omega
        have hne : D + (j + 1) ≠ D := by omega
        rw [Data.write_mem, Function.update_of_ne hne, hmem,
          show D + (j + 1) = D + 1 + j by omega, installPrefix_read hjn, Data.init_mem_succ]
        simp [bits, List.getElem?_eq_getElem (show j < out.length from hjn),
          List.getD_eq_getElem?_getD, List.getElem?_map]
    · intro j hj
      have hne : j ≠ D := by omega
      rw [Data.write_mem, Function.update_of_ne hne, hmem, installPrefix_outside]
      omega


/-- The exporter uses its own bank after the transducer's bank. -/
abbrev exportBank (r : ℕ) : Fin 9 → Fin (r + 2 + 9) := Fin.natAdd (r + 2)

/-- The transducer occupies the first registers of a framed transducer call. -/
abbrev tapeBank (r : ℕ) : Fin (r + 2) → Fin (r + 2 + 9) := Fin.castAdd 9

private def prep {r : ℕ} (offset stride : ℕ) : Code .exact (r + 2 + 9) :=
  let t := tapeBank r ExactMemoryWindow.base
  let strideWrite := exportBank r strideReg
  let countWord := exportBank r count
  let srcWord := exportBank r src
  ram_exact[
    strideWrite ← #stride; countWord ← *t; srcWord ← #offset;
    srcWord ← srcWord + countWord; srcWord ← srcWord + t ]

private theorem prep_spec {r w b n offset stride : ℕ} (x : Data (r + 2 + 9))
    (hb : x.regs (tapeBank r ExactMemoryWindow.base) = b)
    (hn : x.mem b = n) (hf : Fits w (b + (n + offset))) (hs : Fits w stride) :
    ∃ z, ExecWithin w (prep offset stride) x z 5 ∧ z.mem = x.mem ∧
      z.regs (tapeBank r ExactMemoryWindow.base) = b ∧
      z.regs (exportBank r src) = b + (n + offset) ∧
      z.regs (exportBank r dst) = x.regs (exportBank r dst) ∧
      z.regs (exportBank r strideReg) = stride := by
  have hOff : Fits w offset := by fits
  have hSum : Fits w (offset + n) := by fits
  have hFull : Fits w (offset + n + b) := by fits
  have hne {i j : Fin 9} (h : i ≠ j) : exportBank r i ≠ exportBank r j :=
    fun he => h (Fin.natAdd_injective 9 (r + 2) he)
  have hCS := hne (by decide : count ≠ src)
  have hDS := hne (by decide : dst ≠ src)
  have hDC := hne (by decide : dst ≠ count)
  have hDT := hne (by decide : dst ≠ strideReg)
  have hTS := hne (by decide : strideReg ≠ src)
  have hTC := hne (by decide : strideReg ≠ count)
  wram_exec [prep, hb, hn, hs, hOff, hSum, hFull, hCS, hDS, hDC, hDT, hTS, hTC]
  wram_simp [hb, hCS, hDS, hDC, hDT, hTS, hTC, Nat.add_comm, Nat.add_left_comm]

/-- A polynomial-time transducer on the exact WordRAM writes a length word followed by the
output bits. The caller supplies a fitting scratch window of length `L n`, initialized with
the input and zero padding, and a disjoint fitting output frame. All other memory is preserved.
Both `L` and the time bound `T` are polynomially bounded. The latter includes the five setup
instructions, simulation and export, excluding scratch initialization and a final halt. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_outputFrame
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut) :
    ∃ (r : ℕ) (code : Code .exact (r + 2 + 9)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ n, n < L n) ∧
      ∀ a w (x : Data (r + 2 + 9)),
        let n := (encIn a).length
        let input := (encIn a).map Bool.toNat
        let output := encOut (f a)
        let b := x.regs (tapeBank r ExactMemoryWindow.base)
        let d := x.regs (exportBank r dst)
        Fits w (b + L n) → Fits w (d + output.length) →
        (d + output.length < b ∨ b + L n ≤ d) →
        (∀ j < L n, x.mem (b + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w code x y (T n) ∧
          (∀ j ≤ output.length, y.mem (d + j) =
            (Data.init (output.map Bool.toNat) : Data 9).mem j) ∧
          ∀ j, (j < b ∨ b + L n ≤ j) → (j < d ∨ d + output.length < j) → y.mem j = x.mem j := by
  obtain ⟨r, offset, stride, transducer, T, S, hs, hT, hS, hnS, hcalc⟩ :=
    h.exists_exactWordRAM_outputTape
  let L (n : ℕ) := S n + stride
  let e := exportBank r
  let t := tapeBank r
  let code := (prep offset stride).seq ((transducer.rename t).seq (program.rename e))
  refine ⟨r, code, fun n => 5 + (T n + (8 * S n + 8)), L, ?_,
    hS.add (.const stride), fun n => (hnS n).trans_le (Nat.le_add_right _ _), ?_⟩
  · exact (PolynomiallyBounded.const 5).add
      (hT.add (((PolynomiallyBounded.const 8).mul hS).add (.const 8)))
  · intro a w x n input output b d hfit hd hsep hx
    have hsmall : S n ≤ L n := Nat.le_add_right _ _
    have hfit' : Fits w (b + S n) := by fits
    have ht : Function.Injective t := Fin.castAdd_injective (r + 2) 9
    have he : Function.Injective e := Fin.natAdd_injective 9 (r + 2)
    have hdisj (i : Fin (r + 2)) (j : Fin 9) : t i ≠ e j := Fin.castAdd_ne_natAdd i j
    have hn0 : x.mem b = n := by
      have := hx 0 (by have := hnS n; dsimp [L]; omega)
      simpa [input, n] using this
    have htmem : ∀ j < S n, (x.comap t).mem (b + j) = (Data.init input : Data r).mem j :=
      fun j hj => hx j (hj.trans_le hsmall)
    obtain ⟨_, _, hend, -, -⟩ := hcalc a w b (x.comap t) hfit'.le rfl htmem
    change n + offset + stride * output.length < S n at hend
    have hlen : output.length ≤ S n :=
      (Nat.le_mul_of_pos_left _ hs).trans ((Nat.le_add_left _ _).trans hend.le)
    have hstart : n + offset < S n := by omega
    have hStartFit : Fits w (b + (n + offset)) := by fits
    have hStrideFit : Fits w stride := by unfold L at hfit; fits
    obtain ⟨z, hz, hzMem, hzBase, hzSrc, hzDst, hzStride⟩ :=
      prep_spec (b := b) (offset := offset) (stride := stride) x rfl hn0 hStartFit hStrideFit
    obtain ⟨u, hu, ⟨_, huRead, huKeep⟩, huRegs⟩ :=
      ExecWithin.rename_post (Q := fun u =>
        n + offset + stride * output.length < S n ∧
        (∀ j ≤ output.length, u.mem (b + (n + offset + stride * j)) = OfTuring.symCode output[j]?) ∧
        ∀ j, j < b ∨ b + S n ≤ j → u.mem j = z.mem j) ht
        (hcalc a w b (z.comap t) hfit'.le hzBase
          (fun j hj => (congrFun hzMem (b + j)).trans (htmem j hj)))
    have huSrc : (u.comap e).regs src = b + (n + offset) :=
      (huRegs (e src) fun i => hdisj i src).trans hzSrc
    have huDst : (u.comap e).regs dst = d :=
      (huRegs (e dst) fun i => hdisj i dst).trans hzDst
    have huStride : (u.comap e).regs strideReg = stride :=
      (huRegs (e strideReg) fun i => hdisj i strideReg).trans hzStride
    have hEnd : b + (n + offset) + stride * output.length < b + S n := by omega
    have hSep : b + (n + offset) + stride * output.length < d ∨
        d + output.length < b + (n + offset) := by
      rcases hsep with h | h <;> omega
    have heMem : (u.comap e).mem = u.mem := rfl
    obtain ⟨v, hv, ⟨hread, hvKeep⟩, -⟩ :=
      ExecWithin.rename_post (Q := fun v =>
        (∀ j ≤ output.length, v.mem (d + j) = (Data.init (output.map Bool.toNat) : Data 9).mem j) ∧
        ∀ j, j < d ∨ d + output.length < j → v.mem j = u.mem j) he
        (by
          simpa only [huDst, heMem] using exec (u.comap e) output
            (by rw [huSrc, huStride]; exact hfit'.of_le hEnd.le)
            (by rw [huDst]; exact hd)
            (by rw [huSrc, huDst, huStride]; exact hSep)
            (fun j hj => by
              simp only [huSrc, huStride, Nat.add_assoc]
              have htMem : (u.comap t).mem = u.mem := rfl
              simpa only [htMem, heMem, Nat.add_assoc] using huRead j hj))
    have htime : 5 + (T n + (8 * output.length + 8)) ≤ 5 + (T n + (8 * S n + 8)) := by
      omega
    refine ⟨v, (hz.seq (hu.seq hv)).mono htime, hread, ?_⟩
    intro j hScratch hDest
    exact (hvKeep j hDest).trans ((huKeep j
      (hScratch.imp_right ((Nat.add_le_add_left hsmall b).trans ·))).trans (congrFun hzMem j))

end Cslib.WordRAM.OutputFrame

end
