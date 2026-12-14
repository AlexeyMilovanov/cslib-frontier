/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Compile
public import Mathlib.Data.Nat.Fib.Basic
import CslibFrontier.Computability.WordRAM.Procedure.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Bounded

/-!
# Fibonacci by two recursive word-RAM calls

The first child computes `fib (n - 1)`. After it returns, the procedure saves that answer
across a second call for `fib (n - 2)` and adds the two results. The closed cost counts the
actual exponential recursion tree. Its greatest number of saved frames is only `n - 1`.

## Main definitions

* `RecursiveFibonacci.body` computes both children of each non-base case.
  `RecursiveFibonacci.program` compiles it for a singleton input.

## Main results

* `RecursiveFibonacci.eval` gives the Fibonacci value, source work and maximum frame depth.
* `RecursiveFibonacci.executes` computes `Nat.fib n` within `253 * Nat.fib (n + 1)` native
  instructions when the result and the required stack addresses fit.
-/

public section

namespace Cslib.Algorithms.WordRAM.RecursiveFibonacci

open Cslib.WordRAM Cslib.WordRAM.Procedure

/-- Input register. Its caller value survives a recursive call. -/
abbrev arg : Fin 5 := 0
/-- Caller-saved first child result. -/
abbrev first : Fin 5 := 1
/-- The returned Fibonacci number. -/
abbrev result : Fin 5 := 2
/-- Register holding one. -/
abbrev one : Fin 5 := 3
/-- Register holding two. -/
abbrev two : Fin 5 := 4

/-- The input and the first child's value survive the second child. -/
abbrev saved : Fin 2 ↪ Fin 5 := Fin.castAddEmb 3

/-- Recursive Fibonacci on register `arg`. Registers 3 and 4 hold one and two. -/
@[expose] def body : Body 5 := proc[
  if arg < two then [ result ← arg; return ] else [
    call [ arg ← arg - one ];
    first ← result;
    call [ arg ← arg - two ];
    result ← first + result; return ] ]

private theorem read_arg (p c : Data 5) : (restore saved p c).regs arg = p.regs arg :=
  restore_saved saved p c 0

private theorem read_first (p c : Data 5) : (restore saved p c).regs first = p.regs first :=
  restore_saved saved p c 1

private theorem fits_regs {w : ℕ} {y : Data 5} (ha : Fits w (y.regs arg))
    (hr : Fits w (y.regs result)) (h₁ : y.regs one = 1) (h₂ : y.regs two = 2) (h2 : Fits w 2) :
    ∀ r ≠ first, Fits w (y.regs r) := by
  rintro ⟨r, _⟩ hne
  match r with
  | 0 => exact ha
  | 1 => exact absurd rfl hne
  | 2 => exact hr
  | 3 =>
    change Fits w (y.regs one)
    rw [h₁]
    fits
  | 4 => exact h₂ ▸ h2

/-- The procedure returns `Nat.fib n` and preserves the client heap. Source work plus eight is
`11 * Nat.fib (n + 1)`, while at most `n - 1` calls are suspended at once. When `2`, `n`, and
`Nat.fib n` fit in `w` bits, every interface register (`arg`, `result`, `one`, `two`) holds a
`w`-bit word on exit. -/
theorem eval {w base : ℕ} (n : ℕ) (x : Data 5) (hx : x.regs arg = n)
    (h₁ : x.regs one = 1) (h₂ : x.regs two = 2) (hf : Fits w (Nat.fib n))
    (h2 : Fits w 2) (hn : Fits w n) :
    ∃ y t, body.Eval w base saved body x y t (n - 1) ∧ t + 8 = 11 * Nat.fib (n + 1) ∧
      y.regs result = Nat.fib n ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      (∀ r ≠ first, Fits w (y.regs r)) ∧ y.mem = x.mem := by
  by_cases small : n < 2
  · have htest : (Cond.lt arg two).Holds x := by simpa [Cond.Holds, hx, h₂] using small
    have hn₀ : n - 1 = 0 := by lia
    have hres : (x.set result (x.regs arg)).regs result = Nat.fib n := by
      simp only [Data.set_regs, Function.update_self, hx]
      rcases (show n = 0 ∨ n = 1 by lia) with rfl | rfl <;> decide
    have ho : (x.set result (x.regs arg)).regs one = 1 := by simpa +decide [Data.set] using h₁
    have ht : (x.set result (x.regs arg)).regs two = 2 := by simpa +decide [Data.set] using h₂
    refine ⟨x.set result (x.regs arg), 3, ?_, ?_, hres, ho, ht,
      fits_regs (by simpa +decide [Data.set, hx] using hn) (hres ▸ hf) ho ht h2, rfl⟩
    · rw [hn₀]
      exact .branch_pos htest (.exec (ExecBounded.copy (d := result) (s := arg)) .ret)
    · rcases (show n = 0 ∨ n = 1 by lia) with rfl | rfl <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
    have hm1 : Fits w (m + 1) := hn.of_le (by lia)
    have hm : Fits w m := hm1.of_le (Nat.le_succ m)
    let a := x.set arg (m + 1)
    have prep₁ : ExecBounded w base (ram[ arg ← arg - one ]) x a 1 := by
      wram_exec bounded [a, hx, h₁, hm1]
    obtain ⟨b, t₁, run₁, cost₁, v₁, b₁, b₂, -, bm⟩ :=
      eval (m + 1) a (by simp [a]) (by simpa +decide [a, Data.set] using h₁)
        (by simpa +decide [a, Data.set] using h₂)
        (hf.of_le (Nat.fib_mono (by lia))) h2 hm1
    let p := (restore saved x b).set first (b.regs result)
    have saveFirst : ExecBounded (B := .standard) w base (ram[ first ← result ])
        (restore saved x b) p 1 := by
      wram_exec bounded [p, restore_other]
    have pa : p.regs arg = m + 2 := by simpa +decide [p, Data.set, read_arg] using hx
    have p₁ : p.regs one = 1 := by simpa +decide [p, Data.set, restore_other] using b₁
    have p₂ : p.regs two = 2 := by simpa +decide [p, Data.set, restore_other] using b₂
    let c := p.set arg m
    have prep₂ : ExecBounded w base (ram[ arg ← arg - two ]) p c 1 := by
      wram_exec bounded [c, pa, p₂, hm]
    obtain ⟨d, t₂, run₂, cost₂, v₂, d₁, d₂, -, dm⟩ := eval m c
      (by simp [c]) (by simpa +decide [c, Data.set] using p₁)
      (by simpa +decide [c, Data.set] using p₂)
      (hf.of_le (Nat.fib_mono (by lia))) h2 hm
    let q := restore saved p d
    have sum : q.regs first + q.regs result = Nat.fib (m + 2) := by
      simp +decide [q, read_first, restore_other, p, v₁, v₂, Nat.fib_add_two, Nat.add_comm]
    have add : ExecBounded w base (ram[ result ← first + result ]) q
        (q.set result (Nat.fib (m + 2))) 1 := by
      wram_exec bounded [sum, hf]
    have htest : ¬(Cond.lt arg two).Holds x := by simp [Cond.Holds, hx, h₂]
    have run := Body.EvalWith.branch_neg (yes := Body.exec (ram[ result ← arg ]) .ret) htest
      (.call prep₁ run₁ (.exec saveFirst (.call prep₂ run₂ (.exec add .ret))))
    have yo : (q.set result (Nat.fib (m + 2))).regs one = 1 := by
      simpa +decide [Data.set, q, restore_other] using d₁
    have yt : (q.set result (Nat.fib (m + 2))).regs two = 2 := by
      simpa +decide [Data.set, q, restore_other] using d₂
    refine ⟨q.set result (Nat.fib (m + 2)), t₁ + t₂ + 8, ?_, ?_, by simp, yo, yt,
      fits_regs (by simpa +decide [Data.set, q, read_arg, pa] using hn) (by simpa using hf)
        yo yt h2, ?_⟩
    · convert run using 1 <;> simp [body, ControlCosts.source]
      lia
    · rw [Nat.fib_add_two (n := m + 1)]
      lia
    · simp [q, dm, c, p, bm, a]
termination_by n

/-- The uniform flat program reads `n` from the singleton input, sets aside memory above
the input for the stack, and halts with the Fibonacci number in the result register. -/
@[expose] def program : Program .standard 13 :=
  let o := userReg one
  let t := userReg two
  let a := userReg arg
  (Code.seq (ram[ o ← #1; t ← #2; a ← *o ]) (body.compile saved two)).program (userReg result)

/-- On the ordinary singleton input, the compiled two-child recursion halts in at most
`253 * fib (n + 1)` native instructions. Three words per live frame suffice above the two
input cells. The width must accommodate the answer and stack addresses. -/
theorem executes {w n : ℕ} (hf : Fits w (Nat.fib n))
    (hs : Fits w (2 + (n - 1) * 3)) :
    ∃ steps ≤ 253 * Nat.fib (n + 1), Executes w program (.init [n]) (Nat.fib n) steps := by
  have hw : Fits w 3 := by
    have htwo : Fits w 2 := hs.of_le (by lia)
    exact Fits.mono (w := 2) (by decide) (htwo.lt_of_pow_le (k := 1) (by decide))
  let a : Data 13 := .init [n]
  let u := ((a.set (userReg one) 1).set (userReg two) 2).set (userReg arg) n
  let o := userReg one
  let t := userReg two
  let r := userReg arg
  have init : Exec w (ram[ o ← #1; t ← #2; r ← *o ] : Code .standard 13) a u 3 := by
    wram_exec [a, u, o, t, r, Data.init]
    simp +decide [a, u, o, t, r, Data.init]
  have harg : (u.comap userReg).regs arg = n := by simp [u, Data.comap]
  have hone : (u.comap userReg).regs one = 1 := by simp +decide [u, Data.comap]
  have htwo : (u.comap userReg).regs two = 2 := by simp +decide [u, Data.comap]
  obtain ⟨y, work, he, cost, val, -⟩ := eval (base := u.regs (userReg two)) n
    (u.comap userReg) harg hone htwo hf (hs.of_le (by lia)) (hs.of_le (by lia))
  obtain ⟨z, ⟨m, hm, run⟩, ready⟩ := he.execWithin two hw
    (show Fits w body.blocks.length from hw) (by simpa +decide [u] using hs)
  refine ⟨3 + m + 1, ?_, ?_⟩
  · change m ≤ 23 * work + 10 at hm
    lia
  · rw [← val, ← ready.regs result]
    exact (init.seq run).executes (userReg result)

end Cslib.Algorithms.WordRAM.RecursiveFibonacci
