/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Compile public register-layout arithmetic to exact WordRAM instructions

Layout expressions read public scalar registers and fixed literals. The evaluator uses a
disjoint temporary bank, preserves memory, and uses at most one instruction per expression node.
-/

@[expose] public section

namespace Cslib.WordRAM.LayoutExpression


/-- The three operations used in public register layouts. -/
inductive Gate | add | mul | shift

/-- The corresponding instruction in the exact word-RAM basis. -/
def Gate.op : Gate → BinOp
  | .add => .add
  | .mul => .mul
  | .shift => .shiftLeft

/-- A layout expression with a fixed number of input registers. -/
inductive Expr (n : ℕ)
  | lit (v : ℕ)
  | arg (i : Fin n)
  | app (g : Gate) (left right : Expr n)

namespace Expr

variable {n R : ℕ}

/-- Value in the given register environment, before imposing a word size. -/
def eval (env : Fin n → ℕ) : Expr n → ℕ
  | .lit v => v
  | .arg i => env i
  | .app g l r => g.op.eval (eval env l) (eval env r)

/-- Largest value at any node, including literals and inputs. -/
def peak (env : Fin n → ℕ) : Expr n → ℕ
  | .lit v => v
  | .arg i => env i
  | .app g l r => max (max (peak env l) (peak env r)) (eval env (.app g l r))

/-- Number of temporary cells, one per leaf. -/
def cells : Expr n → ℕ
  | .lit _ | .arg _ => 1
  | .app _ l r => l.cells + r.cells

/-- Instruction budget, counting the nodes of the expression. -/
def time : Expr n → ℕ
  | .lit _ | .arg _ => 1
  | .app _ l r => l.time + r.time + 1

/-- The leftmost temporary stores the result of the expression. -/
def result : (e : Expr n) → Fin e.cells
  | .lit _ | .arg _ => (0 : Fin 1)
  | .app _ l r => l.result.castAdd r.cells

/-- Evaluate children in separate temporary banks and combine into the left result. -/
def compile (src : Fin n → Fin R) : (e : Expr n) → (Fin e.cells → Fin R) → Code .exact R
  | .lit v, tmp => .op (.const (tmp (0 : Fin 1)) v)
  | .arg i, tmp => .op (.copy (tmp (0 : Fin 1)) (src i))
  | .app g l r, tmp =>
    let left := tmp ∘ Fin.castAdd r.cells
    let right := tmp ∘ Fin.natAdd l.cells
    .seq (.seq (compile src l left) (compile src r right))
      (.op (.exactBin g.op (left l.result) (left l.result) (right r.result)))

private theorem gate_exec {w a b : ℕ} (g : Gate) (u v : Fin R) (x : Data R)
    (left : x.regs u = a) (right : x.regs v = b) (fit : Fits w (g.op.eval a b)) :
    ExecWithin w (.op (.exactBin g.op u u v)) x (x.set u (g.op.eval a b)) 1 := by
  cases g <;> apply Exec.within <;> apply WP.Exact.exec <;>
    wram_exec [Gate.op, left, right] <;> first | exact fit | rfl

/-- Compilation preserves all memory and registers outside the supplied temporary bank. -/
theorem compile_exec {w : ℕ} (env : Fin n → ℕ) (src : Fin n → Fin R) (e : Expr n)
    (tmp : Fin e.cells → Fin R) (inj : Function.Injective tmp)
    (away : ∀ i q, tmp q ≠ src i) (x : Data R) (reads : ∀ i, x.regs (src i) = env i)
    (fit : Fits w (e.peak env)) :
    ∃ y, ExecWithin w (e.compile src tmp) x y e.time ∧ y.regs (tmp e.result) = e.eval env ∧
      y.mem = x.mem ∧ ∀ i, (∀ q, tmp q ≠ i) → y.regs i = x.regs i := by
  induction e generalizing x with
  | lit value =>
    refine ⟨_, ExecWithin.const fit, by simp [result, eval, Data.set], rfl, fun i hi => ?_⟩
    simp [Data.set, Function.update_of_ne (hi (0 : Fin 1)).symm]
  | arg i =>
    refine ⟨_, ExecWithin.copy, ?_, rfl, fun q hq => ?_⟩
    · simpa [result, eval, Data.set] using reads i
    · simp [Data.set, Function.update_of_ne (hq (0 : Fin 1)).symm]
  | app g l r il ir =>
    let lo := tmp ∘ Fin.castAdd r.cells
    let hi := tmp ∘ Fin.natAdd l.cells
    have disjoint (a : Fin l.cells) (b : Fin r.cells) : lo a ≠ hi b := by
      intro eq
      have same := congrArg Fin.val (inj eq)
      change a.val = l.cells + b.val at same
      omega
    have childFit := fit.of_le (Nat.le_max_left ..)
    obtain ⟨y, first, val₁, mem₁, frame₁⟩ := il lo (inj.comp (Fin.castAdd_injective ..))
      (fun i _ => away i _) x reads (childFit.of_le (Nat.le_max_left ..))
    have kept (i) := (frame₁ (src i) (fun _ => away i _)).trans (reads i)
    obtain ⟨z, second, val₂, mem₂, frame₂⟩ := ir hi (inj.comp (Fin.natAdd_injective ..))
      (fun i _ => away i _) y kept (childFit.of_le (Nat.le_max_right ..))
    have old := (frame₂ (lo l.result) (fun b => (disjoint _ b).symm)).trans val₁
    have last := gate_exec g _ _ z old val₂ (fit.of_le (Nat.le_max_right ..))
    have value : (z.set (lo l.result) ((app g l r).eval env)).regs (tmp (app g l r).result) =
        (app g l r).eval env :=
      Function.update_self ..
    refine ⟨_, (first.seq second).seq last, value,
      mem₂.trans mem₁, fun i safe => ?_⟩
    exact (Function.update_of_ne (safe _).symm ..).trans
      ((frame₂ i (fun _ => safe _)).trans (frame₁ i (fun _ => safe _)))

end Expr

end Cslib.WordRAM.LayoutExpression
