/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Store-free structured word-RAM programs

This module defines `Op.StoreFree` and `Code.StoreFree`, kernel-decidable predicates identifying
data instructions and structured programs that contain no `Op.store` (permitting `load` and
`rand`), together with their register-renaming invariance and whole-memory preservation theorems
`Exec.mem_eq` and `ExecWithin.mem_eq`. They are consumed by the `mem_frame` tactic
(`CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame`) and by read-only bounded lifting onto
decoupled address-space ports.

## Main definitions

* `Cslib.WordRAM.Op.StoreFree`, `Cslib.WordRAM.Code.StoreFree`: decidable predicates stating that
  an instruction or structured program contains no `Op.store`.

## Main results

* `Cslib.WordRAM.Op.storeFree_rename`, `Cslib.WordRAM.Code.storeFree_rename`,
  `Cslib.WordRAM.Code.StoreFree.rename`: register renaming preserves store-freeness.
* `Cslib.WordRAM.Exec.mem_eq`, `Cslib.WordRAM.ExecWithin.mem_eq`: executions of store-free
  programs preserve memory identically.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r r' : ℕ}

/-- Whether a data instruction does not write to memory (is not `Op.store`). -/
def Op.StoreFree : Op B r → Prop
  | .store _ _ => False
  | _ => True

/-- Decidability of whether a data instruction is store-free. -/
instance Op.decidableStoreFree : (o : Op B r) → Decidable o.StoreFree
  | .const _ _ | .copy _ _ | .alu _ _ _ | .load _ _ => isTrue trivial
  | .store _ _ => isFalse id

/-- A binary operation instruction is store-free. -/
@[simp]
theorem Op.storeFree_bin (f : BinOp) (d i j : Fin r) : (Op.bin f d i j).StoreFree := trivial

/-- Reading the word width is store-free. -/
@[simp]
theorem Op.storeFree_width (d : Fin r) : (Op.width d).StoreFree := trivial

/-- An exact binary operation instruction is store-free. -/
@[simp]
theorem Op.storeFree_exactBin (f : BinOp) (d i j : Fin r) : (Op.exactBin f d i j).StoreFree :=
  trivial

/-- Reading the word width over `Basis.exact` is store-free. -/
@[simp]
theorem Op.storeFree_exactWidth (d : Fin r) : (Op.exactWidth d).StoreFree := trivial

/-- Register renaming preserves store-freeness of a data instruction. -/
@[simp]
theorem Op.storeFree_rename (f : Fin r → Fin r') (o : Op B r) :
    (o.rename f).StoreFree ↔ o.StoreFree := by
  cases o <;> rfl

/-- A structured program is *store-free* when no instruction inside it is `Op.store`. -/
def Code.StoreFree : Code B r → Prop
  | .op o => o.StoreFree
  | .seq c₁ c₂ => c₁.StoreFree ∧ c₂.StoreFree
  | .branch _ pos neg => pos.StoreFree ∧ neg.StoreFree
  | .loop _ body | .loopUntil _ body => body.StoreFree
  | .skip | .rand _ _ => True

/-- Decidability of whether a structured program is store-free. -/
instance Code.decidableStoreFree : (c : Code B r) → Decidable c.StoreFree
  | .op o => o.decidableStoreFree
  | .seq c₁ c₂ =>
    have := c₁.decidableStoreFree
    have := c₂.decidableStoreFree
    inferInstanceAs (Decidable (_ ∧ _))
  | .branch _ pos neg =>
    have := pos.decidableStoreFree
    have := neg.decidableStoreFree
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => body.decidableStoreFree
  | .skip | .rand _ _ => isTrue trivial

/-- Register renaming preserves store-freeness of a structured program. -/
@[simp]
theorem Code.storeFree_rename (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).StoreFree ↔ c.StoreFree := by
  induction c with
  | op o => exact Op.storeFree_rename f o
  | seq _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | branch _ _ _ ihp ihn => exact and_congr ihp ihn
  | loop _ _ ih | loopUntil _ _ ih => exact ih
  | skip | rand _ _ => rfl

/-- A renamed store-free program is store-free. -/
theorem Code.StoreFree.rename {f : Fin r → Fin r'} {c : Code B r} (h : c.StoreFree) :
    (c.rename f).StoreFree :=
  (Code.storeFree_rename f c).2 h

private theorem Op.mem_eq {w : ℕ} {o : Op B r} {x y : Data r} (ho : o.StoreFree)
    (h : o.eval w x = some y) : y.mem = x.mem := by
  cases o with
  | const =>
    obtain ⟨-, rfl⟩ := Data.put_eq_some.1 h
    rfl
  | copy | load =>
    cases h
    rfl
  | alu =>
    obtain ⟨_, -, -, rfl⟩ := Op.eval_alu_eq_some.1 h
    rfl
  | store => exact ho.elim

/-- **Memory preservation.** A store-free structured program leaves memory unchanged. -/
theorem Exec.mem_eq {w : ℕ} {c : Code B r} {x y : Data r} {n : ℕ}
    (h : Exec w c x y n) (hc : c.StoreFree) : y.mem = x.mem := by
  induction h with
  | op ho => exact Op.mem_eq hc ho
  | seq _ _ ih₁ ih₂ => exact (ih₂ hc.2).trans (ih₁ hc.1)
  | branch_pos _ _ ih => exact ih hc.1
  | branch_neg _ _ ih => exact ih hc.2
  | skip | loop_exit _ | loopUntil_exit _ => rfl
  | loop_iter _ _ _ ihb ihl | loopUntil_iter _ _ _ ihb ihl => exact (ihl hc).trans (ihb hc)

/-- Any store-free structured program leaves memory unchanged across a bounded execution. -/
theorem ExecWithin.mem_eq {w T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) (hc : c.StoreFree) : y.mem = x.mem :=
  let ⟨_, _, he⟩ := h
  Exec.mem_eq he hc

end Cslib.WordRAM

end
