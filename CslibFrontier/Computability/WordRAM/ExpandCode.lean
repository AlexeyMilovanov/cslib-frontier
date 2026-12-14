/-
Copyright (c) 2026 Renfei Zhou, Erik Demaine, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Erik Demaine, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Instruction expansion for structured WordRAM code

`expandCode` replaces each instruction by a code block, retaining the control structure.
`exec_expandCode` lifts a simulation of individual instructions to bounded deterministic
source executions. The invariant relates data at possibly different word widths. The target
program also preserves memory on any set of addresses preserved by every translated step.

The expansion is extracted from `FourRussians.Expand` by Renfei Zhou. The proof uses the
structured execution induction from Erik Demaine's `MemoryWindow`.
-/

public section

namespace Cslib.WordRAM

/-- Replace every `.op o` in `Code B r` by `compileOp o` and rename conditions and `rand`
registers along `liftReg`. -/
@[expose] def expandCode {B B' : Basis} {r r' : ℕ}
    (compileOp : Op B r → Code B' r') (liftReg : Fin r → Fin r') : Code B r → Code B' r'
  | .skip => .skip
  | .op o => compileOp o
  | .rand dst src => .rand (liftReg dst) (liftReg src)
  | .seq c₁ c₂ => .seq (expandCode compileOp liftReg c₁) (expandCode compileOp liftReg c₂)
  | .branch t pos neg =>
    .branch (t.rename liftReg) (expandCode compileOp liftReg pos)
      (expandCode compileOp liftReg neg)
  | .loop t body => .loop (t.rename liftReg) (expandCode compileOp liftReg body)
  | .loopUntil t body => .loopUntil (t.rename liftReg) (expandCode compileOp liftReg body)

/-- Lift single-instruction simulations to structured code. Each instruction preserves the
state relation and memory at all framed addresses. The factor also pays for tests. -/
theorem exec_expandCode {B B' : Basis} {r R w W factor : ℕ}
    (translate : Op B r → Code B' R) (bank : Fin r → Fin R)
    (rel : Data r → Data R → Prop) (frame : ℕ → Prop) (hf : 0 < factor)
    (test : ∀ {x y}, rel x y → ∀ c : Cond r, (c.rename bank).Holds y ↔ c.Holds x)
    (step : ∀ {o : Op B r} {x x' y}, ¬o.ReadsWidth → o.eval w x = some x' →
      x.Bounded w → rel x y →
      ∃ y', ExecWithin W (translate o) y y' factor ∧ rel x' y' ∧
        ∀ a, frame a → y'.mem a = y.mem a)
    {c : Code B r} {x x' : Data r} {n : ℕ}
    (he : Exec w c x x' n) (hc : ¬c.ReadsWidth) (hx : x.Bounded w)
    {y : Data R} (hxy : rel x y) :
    ∃ y', ExecWithin W (expandCode translate bank c) y y' (factor * n) ∧ rel x' y' ∧
      ∀ a, frame a → y'.mem a = y.mem a := by
  induction he generalizing y with
  | skip => exact ⟨y, Cslib.Program.ExecWithin.skip,
      hxy, fun _ _ => rfl⟩
  | op ho => simpa only [expandCode, Nat.mul_one] using step hc ho hx hxy
  | seq h₁ h₂ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ (fun h => hc (Or.inl h)) hx hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ (fun h => hc (Or.inr h)) (h₁.bounded hx) hzm
    exact ⟨z', (hz.seq hz').mono
        (by simp only [Nat.mul_add]; omega),
        hz'm, fun a ha => (hz'f a ha).trans (hzf a ha)⟩
  | branch_pos hp h ih =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih (fun h => hc (Or.inl h)) hx hxy
    exact ⟨z, (ExecWithin.branch_pos ((test hxy _).2 hp) hz).mono
        (by simp only [Nat.mul_add, Nat.mul_one]; omega), hzm, hzf⟩
  | branch_neg hp h ih =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih (fun h => hc (Or.inr h)) hx hxy
    exact ⟨z, (ExecWithin.branch_neg (fun h => hp ((test hxy _).1 h)) hz).mono
        (by simp only [Nat.mul_add]; omega),
      hzm, hzf⟩
  | loop_exit hp =>
    exact ⟨y, (Exec.loop_exit (fun h => hp ((test hxy _).1 h))).within.mono
        (by omega),
      hxy, fun _ _ => rfl⟩
  | loop_iter hp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ hc hx hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ hc (h₁.bounded hx) hzm
    exact ⟨z', (ExecWithin.loop_iter ((test hxy _).2 hp) hz hz').mono
        (by simp only [Nat.mul_add]; omega), hz'm,
      fun a ha => (hz'f a ha).trans (hzf a ha)⟩
  | loopUntil_exit hp =>
    exact ⟨y, (Cslib.Program.ExecWithin.loopUntil_exit ((test hxy _).2 hp)).mono
        (by simp only [Nat.mul_one]; omega),
      hxy, fun _ _ => rfl⟩
  | loopUntil_iter hp h₁ _ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ hc hx hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ hc (h₁.bounded hx) hzm
    exact ⟨z', (Cslib.Program.ExecWithin.loopUntil_iter (fun h => hp ((test hxy _).1 h))
      hz hz').mono
        (by simp only [Nat.mul_add]; omega),
        hz'm, fun a ha => (hz'f a ha).trans (hzf a ha)⟩

end Cslib.WordRAM
