/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.WordRAM.OfTuring

/-!
# Additive programs over the exact WordRAM basis

A guarded subtraction implements truncated subtraction with at most three
instructions over the exact basis. Every successful structured additive
execution therefore transfers with its final registers and memory intact.

## Main definitions

* `Code.additiveToExact` translates a structured program to the exact basis.

## Main results

* `ExecWithin.additiveToExact` preserves the output state at a factor-three cost.
* `Code.additiveToExact_not_readsWidth` proves that the translated block never reads the width.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_bool_code` gives an exact-basis
  block and output register for a polynomial-time Boolean function.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_bool` appends a halt instruction
  to obtain a flat program.
-/

public section

namespace Cslib.WordRAM

/-- Translate an additive instruction, guarding truncated subtraction. -/
private def Op.additiveToExact {r : ℕ} : Op .additive r → Code .exact r
  | .const d v => .op (.const d v)
  | .copy d s => .op (.copy d s)
  | .load d a => .op (.load d a)
  | .store a s => .op (.store a s)
  | .alu ⟨.bin .add, _⟩ d a =>
    let i := a ⟨0, by change 0 < 2; decide⟩
    let j := a ⟨1, by change 1 < 2; decide⟩
    .op (.exactBin .add d i j)
  | .alu ⟨.bin .sub, _⟩ d a =>
    let i := a ⟨0, by change 0 < 2; decide⟩
    let j := a ⟨1, by change 1 < 2; decide⟩
    .branch (.lt i j) (.op (.const d 0)) (.op (.exactBin .sub d i j))
  | .alu ⟨.bin .mul, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .div, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .mod, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .and, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .or, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .xor, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .shiftLeft, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.bin .shiftRight, h⟩ _ _ => False.elim (absurd h (by decide))
  | .alu ⟨.width, h⟩ _ _ => False.elim (absurd h (by decide))

/-- Translate additive structured code to the exact basis. -/
def Code.additiveToExact {r : ℕ} : Code .additive r → Code .exact r
  | .skip => .skip
  | .op o => o.additiveToExact
  | .seq a b => .seq a.additiveToExact b.additiveToExact
  | .branch c a b => .branch c a.additiveToExact b.additiveToExact
  | .loop c b => .loop c b.additiveToExact
  | .loopUntil c b => .loopUntil c b.additiveToExact
  | .rand d s => .rand d s

private theorem exec_additiveOp_toExact {r w : ℕ} {o : Op .additive r} {x y : Data r}
    (h : o.eval w x = some y) : ExecWithin w o.additiveToExact x y 3 := by
  cases o with
  | const | copy | load | store =>
    exact ⟨1, by decide, .op h⟩
  | alu f d a =>
    rcases f with ⟨f, hf⟩
    cases f with
    | width => exact absurd hf (by decide)
    | bin f =>
      cases f with
      | add => exact ⟨1, by decide, .op h⟩
      | sub =>
        let i := a ⟨0, by change 0 < 2; decide⟩
        let j := a ⟨1, by change 1 < 2; decide⟩
        change x.put w d (x.regs i - x.regs j) = some y at h
        by_cases hlt : x.regs i < x.regs j
        · rw [Nat.sub_eq_zero_of_le hlt.le] at h
          exact ⟨2, by decide, .branch_pos hlt (.op h)⟩
        · refine ⟨3, le_rfl, .branch_neg hlt (.op ?_)⟩
          change ((if x.regs j ≤ x.regs i then some (x.regs i - x.regs j) else none).bind
            (x.put w d)) = _
          rw [ite_eq_left (Nat.le_of_not_gt hlt), Option.bind_some]
          exact h
      | mul | div | mod | and | or | xor | shiftLeft | shiftRight =>
        exact absurd hf (by decide)

/-- Guarding subtraction costs at most three times the additive instruction count. -/
theorem ExecWithin.additiveToExact {r w T : ℕ} {c : Code .additive r} {x y : Data r}
    (he : ExecWithin w c x y T) : ExecWithin w c.additiveToExact x y (3 * T) := by
  obtain ⟨n, hn, he⟩ := he
  suffices h : ExecWithin w c.additiveToExact x y (3 * n) by
    exact h.mono (Nat.mul_le_mul_left 3 hn)
  clear hn T
  induction he with
  | skip => exact Cslib.Program.ExecWithin.skip
  | op h => simpa only [Code.additiveToExact, mul_one] using exec_additiveOp_toExact h
  | seq _ _ ha hb =>
    exact (ha.seq hb).mono (by omega)
  | branch_pos hc _ ha =>
    exact (ExecWithin.branch_pos hc ha).mono (by omega)
  | branch_neg hc _ hb =>
    exact (ExecWithin.branch_neg hc hb).mono (by omega)
  | loop_exit hc =>
    exact (ExecWithin.loop_exit hc).mono (by decide)
  | loop_iter hc _ _ hb hl =>
    exact (ExecWithin.loop_iter hc hb hl).mono (by omega)
  | loopUntil_exit hc =>
    exact (Cslib.Program.ExecWithin.loopUntil_exit hc).mono (by decide)
  | loopUntil_iter hc _ _ hb hl =>
    exact (Cslib.Program.ExecWithin.loopUntil_iter hc hb hl).mono (by omega)

private theorem additiveOp_not_readsWidth {r : ℕ} (o : Op .additive r) :
    ¬o.additiveToExact.ReadsWidth := by
  cases o with
  | const | copy | load | store => simp [Op.additiveToExact, Code.ReadsWidth, Op.ReadsWidth]
  | alu f d a =>
    rcases f with ⟨f, hf⟩
    cases f with
    | width => exact absurd hf (by decide)
    | bin f =>
      cases f with
      | add | sub =>
        simp [Op.additiveToExact, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin]
      | mul | div | mod | and | or | xor | shiftLeft | shiftRight =>
        exact absurd hf (by decide)

/-- The exact-basis translation uses width-independent operations. -/
theorem Code.additiveToExact_not_readsWidth {r : ℕ} (c : Code .additive r) :
    ¬c.additiveToExact.ReadsWidth := by
  induction c with
  | op o => exact additiveOp_not_readsWidth o
  | skip | seq | branch | loop | loopUntil | rand =>
    simp_all [Code.additiveToExact, Code.ReadsWidth]

/-- A structured exact-basis block for a polynomial-time Boolean function, exposing the
final register before halt. The address budget also bounds the input length. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_bool_code
    {α : Type*} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn Cslib.Encoding.encBool) :
    ∃ (r : ℕ) (c : Code .exact r) (out : Fin r) (T D : ℕ → ℕ),
      ¬c.ReadsWidth ∧ PolynomiallyBounded T ∧ PolynomiallyBounded D ∧ (∀ n, n ≤ D n) ∧
      ∀ a w, D (encIn a).length < 2 ^ w →
        ∃ y, ExecWithin w c (Data.init ((encIn a).map Bool.toNat)) y (T (encIn a).length) ∧
          y.regs out = (f a).toNat := by
  open OfTuring in
  obtain ⟨t, _, hT, -, K, Q, _, tm, htm⟩ := h
  let := Fintype.ofFinite Q
  let m := Fintype.card Q
  let c := simCode tm.tr tm.q₀ (Fintype.equivFin Q)
  refine ⟨regs K, c.additiveToExact, rVal, fun n => 3 * simTime K m (t n),
    fun n => simBound K m n (t n), c.additiveToExact_not_readsWidth, ?_, ?_, ?_, ?_⟩
  · unfold simTime
    fun_prop
  · unfold simBound
    fun_prop
  · intro n
    dsimp [simBound]
    omega
  · intro a w hbound
    obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le le_rfl
    beta_reduce at hhalt hout hbound ⊢
    have hlen : (tm.runFrom (tm.initCfg (encIn a)) (t (encIn a).length)).output.length < w := by
      rw [hout, Cslib.Encoding.encBool_apply, List.length_singleton]
      by_contra! hw
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hw
      dsimp [simBound] at hbound
      omega
    obtain ⟨y, he, hsim⟩ :=
      exec_simCode (fun _ _ _ => rfl) (Fintype.equivFin Q) hhalt hbound hlen
    refine ⟨y, he.additiveToExact.mono (Nat.mul_le_mul_left 3 (Nat.sub_le _ 1)), ?_⟩
    simpa only [hout, Cslib.Encoding.encBool_apply, Cslib.BitString.lsbValue_singleton] using
      hsim.val

/-- One exact-basis program computes a polynomial-time Boolean function on its encoded input.
The running time and the quantity that must fit in a word are polynomially bounded. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_bool
    {α : Type*} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn Cslib.Encoding.encBool) :
    ∃ (r : ℕ) (p : Program .exact r) (T D : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded D ∧
      ∀ a w, D (encIn a).length < 2 ^ w →
        ∃ n ≤ T (encIn a).length,
          Executes w p (.init ((encIn a).map Bool.toNat)) (f a).toNat n := by
  obtain ⟨r, c, out, T, D, -, hT, hD, -, he⟩ := h.exists_exactWordRAM_bool_code
  refine ⟨r, c.program out, fun n => T n + 1, D, hT.add (.const 1), hD, ?_⟩
  intro a w hDfit
  obtain ⟨y, ⟨n, hn, hx⟩, hy⟩ := he a w hDfit
  exact ⟨n + 1, Nat.add_le_add_right hn 1,
    by simpa only [State.init, hy] using hx.executes out⟩

end Cslib.WordRAM
