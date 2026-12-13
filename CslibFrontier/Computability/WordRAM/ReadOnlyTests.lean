/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Call

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Conjoining a fixed array of memory-preserving tests

Each call receives a disjoint register bank and must restore the shared memory on return.
The compiled code accumulates the verdicts in one additional register.

## Main definitions

* `initial` places one register bank per column. The wrapper `code` keeps the
  running conjunction in register `verdict`.

## Main results

* `exec` verifies that `code` from `initial` computes the conjunction in register
  `verdict` within `(T + 1) * columns + 1` ticks when each call costs at most `T`.
-/

public section

namespace Cslib.WordRAM.ReadOnlyTests

private abbrev bank {columns regs : ℕ} (col : Fin columns) (i : Fin regs) :
    Fin (columns * regs + 1) :=
  Fin.castAdd 1 (finProdFinEquiv (col, i))

/-- Verdict of the conjunction of the selected checks. -/
abbrev verdict (columns regs : ℕ) : Fin (columns * regs + 1) :=
  Fin.natAdd (columns * regs) (0 : Fin 1)

private theorem bank_inj {columns regs : ℕ} (col : Fin columns) :
    (bank (regs := regs) col).Injective := by
  intro a b h
  exact congrArg Prod.snd (finProdFinEquiv.injective ((Fin.castAdd_injective _ 1) h))

private theorem disjoint {columns regs : ℕ} {i j : Fin columns} (h : i ≠ j) (a b : Fin regs) :
    bank i a ≠ bank j b := by
  intro he
  exact h (congrArg Prod.fst (finProdFinEquiv.injective ((Fin.castAdd_injective _ 1) he)))

private theorem bank_ne_verdict {columns regs : ℕ} (c : Fin columns) (a : Fin regs) :
    bank c a ≠ verdict columns regs := by
  intro h
  have hv : (finProdFinEquiv (c, a)).val = columns * regs := congrArg Fin.val h
  exact (Nat.ne_of_lt (finProdFinEquiv (c, a)).isLt) hv

private def join {columns regs : ℕ} (out : Fin regs) (col : Fin columns) :
    Op .exact (columns * regs + 1) :=
  .exactBin .mul (verdict columns regs) (verdict columns regs) (bank col out)

private def check {columns regs : ℕ} (body : Code .exact regs) (out : Fin regs)
    (col : Fin columns) : Code .exact (columns * regs + 1) :=
  .seq (body.rename (bank col)) (.op (join out col))

private def checks {columns regs : ℕ} (body : Code .exact regs) (out : Fin regs)
    (cols : List (Fin columns)) : Code .exact (columns * regs + 1) :=
  (cols.map (check body out)).foldr Code.seq (.op (.copy (verdict columns regs)
    (verdict columns regs)))

/-- Run the same Boolean check once at every statically allocated register bank. -/
def code (columns : ℕ) {regs : ℕ} (body : Code .exact regs) (out : Fin regs) :
    Code .exact (columns * regs + 1) :=
  checks body out (List.finRange columns)

/-- Supply the actual register arguments for each check and one shared read-only memory. -/
@[expose] def initial {columns regs : ℕ} (base : Fin columns → Fin regs → ℕ)
    (mem : ℕ → ℕ) : Data (columns * regs + 1) :=
  ⟨fun j => Fin.addCases (m := columns * regs) (n := 1) (motive := fun _ => ℕ) (fun i =>
    let p := (finProdFinEquiv (m := columns) (n := regs)).symm i
    base p.1 p.2) (fun _ => 1) j, mem⟩

private theorem initial_view {columns regs : ℕ} (base : Fin columns → Data regs)
    (mem : ℕ → ℕ) (col : Fin columns) (hMem : (base col).mem = mem) :
    (initial (fun j => (base j).regs) mem).comap (bank col) = base col := by
  apply Data.ext
  · funext j
    simp only [Data.comap_regs, initial, bank, Fin.addCases_left, Equiv.symm_apply_apply]
  · exact hMem.symm

private theorem initial_verdict {columns regs : ℕ} (base : Fin columns → Fin regs → ℕ)
    (mem : ℕ → ℕ) : (initial base mem).regs (verdict columns regs) = 1 := by
  simp only [verdict, initial, Fin.addCases_right]

private theorem run_one {w T columns regs : ℕ} {x : Data (columns * regs + 1)}
    (body : Code .exact regs) (out : Fin regs)
    (col : Fin columns) (P : Prop)
    (h : ∃ z, ExecWithin w body (x.comap (bank col)) z T ∧ z.mem = x.mem ∧
      z.regs out ≤ 1 ∧ (z.regs out = 1 ↔ P))
    (hBool : x.regs (verdict columns regs) ≤ 1) (hOneFits : Fits w 1) :
    ∃ y, ExecWithin w (check body out col) x y (T + 1) ∧ y.mem = x.mem ∧
      y.regs (verdict columns regs) ≤ 1 ∧
      (y.regs (verdict columns regs) = 1 ↔ x.regs (verdict columns regs) = 1 ∧ P) ∧
      ∀ j, j ≠ col → y.comap (bank j) = x.comap (bank j) := by
  obtain ⟨z, hz, hm, hv, hp⟩ := h
  let after := z.extend (bank col) x
  have run := ExecWithin.rename (bank_inj col) hz
  have a : after.regs (verdict columns regs) = x.regs (verdict columns regs) :=
    Data.extend_regs_of_forall_ne z x _ (bank_ne_verdict col)
  have b : after.regs (bank col out) = z.regs out :=
    Data.extend_regs_of_eq (bank_inj col) z x _ _ rfl
  let product := x.regs (verdict columns regs) * z.regs out
  let y := after.set (verdict columns regs) product
  have fit : product ≤ 1 := Nat.mul_le_mul hBool hv
  have hProd : ExecWithin w (.op (join out col)) after y 1 := by
    apply ExecWithin.op
    rw [join, Op.eval_exactBin, a, b]
    exact Data.put_of_fits (hOneFits.of_le fit)
  have result : y.regs (verdict columns regs) = product := by
    dsimp only [y]
    rw [Data.set_regs, Function.update_self]
  refine ⟨y, run.seq hProd, hm, result.symm ▸ fit, ?_, ?_⟩
  · rw [result]
    constructor
    · intro h1
      exact ⟨Nat.eq_one_of_mul_eq_one_right h1, hp.mp (Nat.eq_one_of_mul_eq_one_left h1)⟩
    · rintro ⟨h1, h2⟩
      dsimp only [product]
      rw [h1, hp.mpr h2]
  · intro j hj
    change (after.set (verdict columns regs) product).comap (bank j) = _
    rw [Data.comap_set_of_forall_ne _ _ _ (bank_ne_verdict j)]
    apply Data.ext
    · funext i
      exact Data.extend_regs_of_forall_ne z x _ fun a => disjoint hj.symm a i
    · exact hm

private theorem run_checks {w T columns regs : ℕ} (body : Code .exact regs) (out : Fin regs)
    (cols : List (Fin columns))
    (x : Data (columns * regs + 1)) (P : Fin columns → Prop)
    (base : Fin columns → Data regs) (hNodup : cols.Nodup)
    (hView : ∀ j ∈ cols, x.comap (bank j) = base j)
    (hRun : ∀ j ∈ cols, ∃ z, ExecWithin w body (base j) z T ∧ z.mem = x.mem ∧
      z.regs out ≤ 1 ∧ (z.regs out = 1 ↔ P j))
    (hBool : x.regs (verdict columns regs) ≤ 1) (hOneFits : Fits w 1) :
    ∃ y, ExecWithin w (checks body out cols) x y ((T + 1) * cols.length + 1) ∧
      y.mem = x.mem ∧ y.regs (verdict columns regs) ≤ 1 ∧
      (y.regs (verdict columns regs) = 1 ↔
        x.regs (verdict columns regs) = 1 ∧ ∀ j ∈ cols, P j) := by
  induction cols generalizing x with
  | nil =>
    exact ⟨x, ExecWithin.copy_self, rfl, hBool, by simp⟩
  | cons c cs ih =>
    obtain ⟨notMem, ndup⟩ := List.nodup_cons.mp hNodup
    have hViewC := hView c (List.mem_cons_self)
    have hLocal := hRun c (List.mem_cons_self)
    rw [← hViewC] at hLocal
    obtain ⟨z, hz, hm, hb, hv, hf⟩ := run_one body out c (P c) hLocal hBool hOneFits
    have hTail j (hj : j ∈ cs) : z.comap (bank j) = base j :=
      (hf j (fun he => notMem (he ▸ hj))).trans (hView j (List.mem_cons_of_mem _ hj))
    have hrTail (j : Fin columns) (hj : j ∈ cs) : ∃ y, ExecWithin w body (base j) y T ∧
        y.mem = z.mem ∧ y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ P j) :=
      hm.symm ▸ hRun j (List.mem_cons_of_mem _ hj)
    obtain ⟨y, hy, hmem, hSmall, hEq⟩ := ih z ndup hTail hrTail hb
    refine ⟨y, (hz.seq hy).mono (by simp only [List.length_cons, Nat.mul_succ]; omega),
      hmem.trans hm, hSmall, ?_⟩
    rw [hEq, hv]
    constructor
    · rintro ⟨⟨old, hc⟩, tail⟩
      refine ⟨old, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hc
      · exact tail j hj
    · rintro ⟨old, h⟩
      exact ⟨⟨old, h _ List.mem_cons_self⟩, fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

/-- Conjoin the verdicts of memory-preserving calls with one extra instruction per call. -/
theorem exec {w T columns regs : ℕ} (body : Code .exact regs) (out : Fin regs)
    (base : Fin columns → Data regs) (P : Fin columns → Prop) (mem : ℕ → ℕ)
    (hBase : ∀ j, (base j).mem = mem)
    (hRun : ∀ j, ∃ z, ExecWithin w body (base j) z T ∧ z.mem = mem ∧
      z.regs out ≤ 1 ∧ (z.regs out = 1 ↔ P j)) (hOne : Fits w 1) :
    ∃ y, ExecWithin w (code columns body out) (initial (fun j => (base j).regs) mem) y
        ((T + 1) * columns + 1) ∧
      y.mem = mem ∧ y.regs (verdict columns regs) ≤ 1 ∧
      (y.regs (verdict columns regs) = 1 ↔ ∀ j, P j) := by
  obtain ⟨y, run, read, bit, accept⟩ := run_checks body out (List.finRange columns)
    (initial (fun j => (base j).regs) mem) P base (List.nodup_finRange columns)
    (fun j _ => initial_view base mem j (hBase j)) (fun j _ => hRun j)
    (le_of_eq (initial_verdict _ _)) hOne
  refine ⟨y, by simpa only [code, List.length_finRange] using run, read, bit, ?_⟩
  rw [accept, initial_verdict]
  simp only [true_and, List.mem_finRange, forall_true_left]

end Cslib.WordRAM.ReadOnlyTests
