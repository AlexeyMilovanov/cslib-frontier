/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow
public import CslibFrontier.Computability.WordRAM.OfTuring
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.WordRAM.AdditiveExact
import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core

/-!
# Polynomial binary transducers with native memory output

The simulator redirects output onto a new work tape. The physical scratch
window therefore contains a strided sequence of output symbols followed by
a blank. The time and reserved addresses are polynomial in the input length,
even when the full output occupies multiple physical words.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_outputTape` gives one
  callable exact program and locates every output symbol, including the final blank.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM OfTuring Multiword.Exact

/-- A polynomial-time binary transducer writes symbols into native physical memory.
The caller provides a fitting, initialized scratch region. The output symbol at
offset `j` uses address `b + (n + offset + stride * j)` and a final blank marks
the end. Physical memory outside the scratch region is preserved. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_outputTape
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut) :
    ∃ (r offset stride : ℕ) (code : Code .exact (r + 2)) (T L : ℕ → ℕ),
      0 < stride ∧ PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ n, n < L n) ∧
      ∀ a W b (x : Data (r + 2)),
        let n := (encIn a).length
        let input := (encIn a).map Bool.toNat
        let output := encOut (f a)
        b + L n ≤ 2 ^ W → x.regs ExactMemoryWindow.base = b →
        (∀ j < L n, x.mem (b + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin W code x y (T n) ∧
          n + offset + stride * output.length < L n ∧
          (∀ j ≤ output.length,
            y.mem (b + (n + offset + stride * j)) = symCode output[j]?) ∧
          ∀ j, j < b ∨ b + L n ≤ j → y.mem j = x.mem j := by
  obtain ⟨t, _, ht, -, k, Q, _, tm, hm⟩ := h
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let r := regs (k + 1)
  let delta := tm.outputToTape
  let c := simCode delta.tr delta.q₀ e
  let bound n := simBound (k + 1) (Fintype.card Q) n (t n)
  let width n := Nat.log 2 (bound n) + 1
  let L n := 2 ^ width n
  let bank := List.ofFn (Fin.castAdd 2 : Fin r → Fin (r + 2))
  have hl (n) : bound n < L n := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hn (n) : n < L n := lt_of_le_of_lt (by simp [bound, simBound, Nat.add_assoc]) (hl n)
  refine ⟨r, 1 + 2 * k, 2 * (k + 1),
    (clearCode bank).seq (ExactMemoryWindow.compile c.additiveToExact),
    fun n => r + 6 * simTime (k + 1) (Fintype.card Q) (t n), L, by positivity, ?_, ?_, hn, ?_⟩
  · unfold simTime
    fun_prop
  · have hb : PolynomiallyBounded bound := by
      unfold bound simBound
      fun_prop
    refine ((hb.add (.const 1)).mul (.const 2)).mono_of_le fun n => ?_
    exact (pow_succ 2 (Nat.log 2 (bound n))).le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_log_le_add_one 2 _))
  intro a W b x n input output hW hbase hmem
  have hinput : InputFits (width n) input := by
    refine ⟨(List.length_map Bool.toNat).le.trans_lt (hn n), ?_⟩
    exact List.forall_mem_map.mpr fun bit _ => (fits_one (Nat.succ_ne_zero _)).of_le
      (Bool.toNat_le bit)
  -- The extra work tape holds the output. The redirected output list stays empty.
  obtain ⟨hhalt, hout⟩ := (hm a).runFrom_of_le le_rfl
  beta_reduce at hhalt hout
  have hredirect : delta.runFrom (delta.initCfg (encIn a)) (t n) =
      outCfg (tm.runFrom (tm.initCfg (encIn a)) (t n)) := by
    rw [initCfg_outputToTape, ← outCfgHom_apply tm, runFrom_map, outCfgHom_apply]
  obtain ⟨z, hz, hsim⟩ := exec_simCode (tm := delta) (inp := encIn a) (t := t n)
    (fun _ _ _ => rfl) e (hredirect.symm ▸ hhalt) (w := width n) (hl n)
    (hredirect.symm ▸ (show 0 < width n from Nat.succ_pos _))
  -- Clear the simulator bank without changing the base register or the input memory.
  obtain ⟨x', hx', zero, hsame, keep⟩ := exec_clearCode (w := W) bank x
  have hmatch : ExactMemoryWindow.Matches (width n) b (Data.init input) x' := by
    refine ⟨fun i => zero _ (List.mem_ofFn.mpr ⟨i, rfl⟩), (keep _ ?_).trans hbase,
      fun j hj => (congrFun hsame (b + j)).trans (hmem j hj)⟩
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact i.isLt.ne (congrArg Fin.val hi)
  obtain ⟨y, hy, hY, hkeep⟩ := ExactMemoryWindow.execWithin hz.additiveToExact
    c.additiveToExact_not_readsWidth (Data.Bounded.init hinput) hmatch hW
  -- The head reaches the blank after the last symbol within the original time bound.
  have hlen : output.length ≤ t n := by
    rw [show output = _ from hout.symm]
    simpa [n] using length_output_runFrom_le tm (tm.initCfg (encIn a)) (t n)
  have haddr (j : ℕ) : tapeAddr (k + 1) n (Fin.last k) (j : ℤ) =
      n + (1 + 2 * k) + 2 * (k + 1) * j := by
    simp [tapeAddr, magOf, sgnOf, show ¬ (j : ℤ) < 0 by omega,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hloc (j : ℕ) (hj : j ≤ output.length) : n + (1 + 2 * k) + 2 * (k + 1) * j < L n := by
    rw [← haddr]
    apply (tapeAddr_lt _ (d := t n) (by simpa using hj.trans hlen)).trans_le
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (hl n).le
  refine ⟨y, (hx'.seq hy).mono ?_, hloc _ le_rfl, ?_, fun j h =>
    (hkeep j h).trans (congrFun hsame j)⟩
  · simp only [bank, List.length_ofFn]
    omega
  · intro j hj
    have hread := hY.mem _ (hloc j hj)
    rw [← haddr] at hread ⊢
    rw [hread, hsim.tapes.tape, hredirect, outCfg_workTapes_last, hout]
    rfl

end Cslib.WordRAM
