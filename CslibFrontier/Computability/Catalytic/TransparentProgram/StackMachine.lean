/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Iterative `O(d)`-Bit Stack Machine for Transparent Matrix Powering

Eliminates recursion from `TransparentProgram.matPowProgram` using an explicit stack of at most
`d + 1` frames (`MatPowFrame`, `6` bits per frame) and a generic base-`B` natural-number stack
encoding (`encodeStackBase`, reused by `ThresholdLayer.StackMachine`):

* `Cslib.Catalytic.MatPowFrame`, `Cslib.Catalytic.matPowTarget`, `Cslib.Catalytic.matPowIterStep`,
  `Cslib.Catalytic.matPowIterSteps`: iterative 8-phase commutator stack machine terminating in
  `4 ^ (d + 1) - 3` transitions (`matPowIterStep_spec`) with stack height `≤ d + 1`
  (`matPowIterStep_stack_le`).
* `Cslib.Catalytic.encodeStackBase`: injective base-`B` stack encoding (`encodeStackBase_injective`,
  `encodeStackBase_lt_pow`).

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Explicit `O(d)`-bit iterative stack machine for `matPowProgram` -/

/-- One stack frame of the iterative matrix-powering machine (`1 + 1 + 4 = 6` bits). -/
structure MatPowFrame where
  /-- `false` targets `2 * level + 1`; `true` targets `2 * level + 2` (ignored at root). -/
  whichTarget : Bool
  /-- `true` adds `+A ^ (2 ^ level)`, `false` subtracts `-A ^ (2 ^ level)`. -/
  sign : Bool
  /-- Next phase (`0..8`) of the 8-step commutator plus pop (`8`). -/
  phase : Fin 9
  deriving @[expose] DecidableEq

/-- Target register index for a frame at level `d - restLen` with enclosing stack `rest`. -/
@[expose] def matPowTarget (d : ℕ) (restLen : ℕ) (whichTarget : Bool) : Fin (2 * d + 1) :=
  if _h0 : restLen = 0 then ⟨0, by omega⟩
  else if _hle : restLen ≤ d then
    if whichTarget then ⟨2 * (d - restLen) + 2, by omega⟩
    else ⟨2 * (d - restLen) + 1, by omega⟩
  else ⟨0, by omega⟩

/-- Positive-level phase transition body of `matPowIterStep` at level `k' + 1`. -/
@[expose] def matPowIterStepCore {R : Type*} [Ring R] (d k' : ℕ) (hk' : 2 * k' + 2 < 2 * d + 1)
    (f : MatPowFrame) (rest : List MatPowFrame) (S : Fin (2 * d + 1) → R) :
    List MatPowFrame × (Fin (2 * d + 1) → R) :=
  let dst := matPowTarget d rest.length f.whichTarget
  let a : Fin (2 * d + 1) := ⟨2 * k' + 1, by omega⟩
  let b : Fin (2 * d + 1) := ⟨2 * k' + 2, by omega⟩
  match f.phase with
  | ⟨0, _⟩ =>
    ({ f with phase := ⟨1, by decide⟩ } :: rest,
      Function.update S dst (S dst + signedOne f.sign * (S a * S b)))
  | ⟨1, _⟩ =>
    (⟨false, true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨2, by decide⟩ } :: rest, S)
  | ⟨2, _⟩ =>
    ({ f with phase := ⟨3, by decide⟩ } :: rest,
      Function.update S dst (S dst + signedOne (!f.sign) * (S a * S b)))
  | ⟨3, _⟩ =>
    (⟨true, true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨4, by decide⟩ } :: rest, S)
  | ⟨4, _⟩ =>
    ({ f with phase := ⟨5, by decide⟩ } :: rest,
      Function.update S dst (S dst + signedOne f.sign * (S a * S b)))
  | ⟨5, _⟩ =>
    (⟨false, false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨6, by decide⟩ } :: rest, S)
  | ⟨6, _⟩ =>
    ({ f with phase := ⟨7, by decide⟩ } :: rest,
      Function.update S dst (S dst + signedOne (!f.sign) * (S a * S b)))
  | ⟨7, _⟩ =>
    (⟨true, false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨8, by decide⟩ } :: rest, S)
  | ⟨8, _⟩ => (rest, S)

/-- One step of the iterative catalytic powering machine on `(stack, registers)`. -/
@[expose] def matPowIterStep {R : Type*} [Ring R] (A : R) (d : ℕ) :
    List MatPowFrame × (Fin (2 * d + 1) → R) →
      List MatPowFrame × (Fin (2 * d + 1) → R)
  | ([], S) => ([], S)
  | (f :: rest, S) =>
    match hk : d - rest.length with
    | 0 =>
      let dst := matPowTarget d rest.length f.whichTarget
      (rest, Function.update S dst (S dst + signedOne f.sign * A))
    | k' + 1 => matPowIterStepCore d k' (by omega) f rest S

/-- Exact step count `4 ^ (k + 1) - 3` executed by one level-`k` call of `matPowIterStep`. -/
@[expose] def matPowIterSteps (k : ℕ) : ℕ := 4 ^ (k + 1) - 3

theorem matPowIterSteps_zero : matPowIterSteps 0 = 1 := rfl

theorem matPowIterSteps_succ (k : ℕ) :
    matPowIterSteps (k + 1) = 4 * matPowIterSteps k + 9 := by
  simp only [matPowIterSteps]
  have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]
  omega

theorem matPowIterSteps_le (k : ℕ) : matPowIterSteps k ≤ 4 * 4 ^ k := by
  simp only [matPowIterSteps, pow_succ']
  omega

/-- At any positive level `k' + 1 = d - restLen`, the target register of the active frame is
disjoint from the two child scratch registers `2 * k' + 1` and `2 * k' + 2`. -/
theorem matPowTarget_disjoint {d restLen k' : ℕ} (wT : Bool)
    (hk : d - restLen = k' + 1) :
    matPowTarget d restLen wT ≠ ⟨2 * k' + 1, by omega⟩ ∧
    matPowTarget d restLen wT ≠ ⟨2 * k' + 2, by omega⟩ := by
  simp only [matPowTarget]
  split_ifs with h0 hle' <;> constructor <;> intro h <;>
    have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

/-- Base-level (`d - rest.length = 0`) unfolding of `matPowIterStep`. -/
theorem matPowIterStep_eq_zero {R : Type*} [Ring R] (A : R) (d : ℕ)
    (f : MatPowFrame) (rest : List MatPowFrame) (S : Fin (2 * d + 1) → R)
    (hk : d - rest.length = 0) :
    matPowIterStep A d (f :: rest, S) =
      (rest, Function.update S (matPowTarget d rest.length f.whichTarget)
        (S (matPowTarget d rest.length f.whichTarget) + signedOne f.sign * A)) := by
  unfold matPowIterStep
  dsimp only
  split
  · rfl
  · omega

private theorem matPowIterStep_eq_succ {R : Type*} [Ring R] (A : R) (d k' : ℕ)
    (f : MatPowFrame) (rest : List MatPowFrame) (S : Fin (2 * d + 1) → R)
    (hk : d - rest.length = k' + 1) :
    matPowIterStep A d (f :: rest, S) = matPowIterStepCore d k' (by omega) f rest S := by
  unfold matPowIterStep
  dsimp only
  split
  · omega
  · rename_i k'' heq
    have hkeq : k'' = k' := by omega
    subst hkeq
    rfl

private theorem matPowIterStep_run_level {R : Type*} [Ring R] (A : R) (d : ℕ) :
    ∀ (k : ℕ) (rest : List MatPowFrame) (hle : rest.length ≤ d) (hk : d - rest.length = k)
      (wT sign : Bool) (S : Fin (2 * d + 1) → R),
      (matPowIterStep A d)^[matPowIterSteps k] (⟨wT, sign, ⟨0, by decide⟩⟩ :: rest, S) =
        (rest, Function.update S (matPowTarget d rest.length wT)
          (S (matPowTarget d rest.length wT) + signedOne sign * A ^ (2 ^ k)))
  | 0, rest, _, hk, wT, sign, S => by
    rw [matPowIterSteps_zero, Function.iterate_one, matPowIterStep_eq_zero A d _ rest S hk]
    simp
  | k + 1, rest, hle, hk, wT, sign, S => by
    set dst := matPowTarget d rest.length wT
    set a : Fin (2 * d + 1) := ⟨2 * k + 1, by omega⟩
    set b : Fin (2 * d + 1) := ⟨2 * k + 2, by omega⟩
    have hdisj := matPowTarget_disjoint wT hk
    have ha : dst ≠ a := hdisj.1
    have hb : dst ≠ b := hdisj.2
    have hab : a ≠ b := fun h => by
      have hv : 2 * k + 1 = 2 * k + 2 := congrArg Fin.val h
      omega
    have hlen1 : rest.length + 1 ≤ d := by omega
    have hsub1 : d - (rest.length + 1) = k := by omega
    have hta : matPowTarget d (rest.length + 1) false = a := by
      simp [matPowTarget, hlen1, hsub1, a]
    have htb : matPowTarget d (rest.length + 1) true = b := by
      simp [matPowTarget, hlen1, hsub1, b]
    have hquarter (ph0 ph1 ph2 : Fin 9) (mulSign childWT childSign : Bool)
        (S₀ : Fin (2 * d + 1) → R)
        (hmul : matPowIterStep A d (⟨wT, sign, ph0⟩ :: rest, S₀) =
          (⟨wT, sign, ph1⟩ :: rest,
            Function.update S₀ dst (S₀ dst + signedOne mulSign * (S₀ a * S₀ b))))
        (hpush : ∀ S', matPowIterStep A d (⟨wT, sign, ph1⟩ :: rest, S') =
          (⟨childWT, childSign, ⟨0, by decide⟩⟩ :: ⟨wT, sign, ph2⟩ :: rest, S')) :
        (matPowIterStep A d)^[matPowIterSteps k + 2] (⟨wT, sign, ph0⟩ :: rest, S₀) =
          let S' := Function.update S₀ dst (S₀ dst + signedOne mulSign * (S₀ a * S₀ b))
          let tgt := if childWT then b else a
          (⟨wT, sign, ph2⟩ :: rest,
            Function.update S' tgt (S' tgt + signedOne childSign * A ^ (2 ^ k))) := by
      let S' := Function.update S₀ dst (S₀ dst + signedOne mulSign * (S₀ a * S₀ b))
      rw [show matPowIterSteps k + 2 = (matPowIterSteps k + 1) + 1 by omega,
        Function.iterate_add_apply, Function.iterate_one, hmul,
        Function.iterate_add_apply, Function.iterate_one, hpush]
      have hrec := matPowIterStep_run_level A d k (⟨wT, sign, ph2⟩ :: rest) hlen1 hsub1
        childWT childSign S'
      have htgt : matPowTarget d (rest.length + 1) childWT = if childWT then b else a := by
        cases childWT <;> simp [hta, htb]
      simpa only [List.length_cons, htgt] using hrec
    rw [matPowIterSteps_succ,
      show 4 * matPowIterSteps k + 9 =
        1 + (matPowIterSteps k + 2) + (matPowIterSteps k + 2) +
          (matPowIterSteps k + 2) + (matPowIterSteps k + 2) by omega,
      Function.iterate_add_apply,
      hquarter ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ sign false true S
        (matPowIterStep_eq_succ A d k _ rest _ hk)
        (fun _ => matPowIterStep_eq_succ A d k _ rest _ hk),
      Function.iterate_add_apply,
      hquarter ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (!sign) true true _
        (matPowIterStep_eq_succ A d k _ rest _ hk)
        (fun _ => matPowIterStep_eq_succ A d k _ rest _ hk),
      Function.iterate_add_apply,
      hquarter ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ sign false false _
        (matPowIterStep_eq_succ A d k _ rest _ hk)
        (fun _ => matPowIterStep_eq_succ A d k _ rest _ hk),
      Function.iterate_add_apply,
      hquarter ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ (!sign) true false _
        (matPowIterStep_eq_succ A d k _ rest _ hk)
        (fun _ => matPowIterStep_eq_succ A d k _ rest _ hk),
      Function.iterate_one, matPowIterStep_eq_succ A d k _ rest _ hk]
    dsimp only [matPowIterStepCore]
    congr 1
    have hpow : A ^ (2 ^ (k + 1)) = A ^ (2 ^ k) * A ^ (2 ^ k) := by
      rw [← pow_add, pow_succ]
      congr 1
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, signedOne_true, signedOne_false, one_mul, neg_mul,
      hpow]
    exact TransparentProgram.commutator_updates_eq ha hb hab sign S (A ^ (2 ^ k)) (A ^ (2 ^ k))

/-- Exact specification of the top-level iterative matrix-powering stack machine: in
`4 ^ (d + 1) - 3` steps it empties the stack, adds `signedOne sign * A ^ (2 ^ d)` into register `0`,
and restores all `2 * d` auxiliary registers. -/
theorem matPowIterStep_spec {R : Type*} [Ring R] (A : R) (d : ℕ) (sign : Bool)
    (S : Fin (2 * d + 1) → R) :
    (matPowIterStep A d)^[matPowIterSteps d] ([⟨false, sign, ⟨0, by decide⟩⟩], S) =
      ([], Function.update S (0 : Fin (2 * d + 1))
        (S (0 : Fin (2 * d + 1)) + signedOne sign * A ^ (2 ^ d))) := by
  have h := matPowIterStep_run_level A d d [] (Nat.zero_le d) (Nat.sub_zero d) false sign S
  have ht : matPowTarget d 0 false = (0 : Fin (2 * d + 1)) := rfl
  simpa only [List.length_nil, ht] using h

/-- Stack height never exceeds `d + 1` along any prefix of the iterative run. -/
theorem matPowIterStep_stack_le {R : Type*} [Ring R] (A : R) (d : ℕ) :
    ∀ t : ℕ, ∀ st : List MatPowFrame, st.length ≤ d + 1 →
      ∀ S : Fin (2 * d + 1) → R,
        ((matPowIterStep A d)^[t] (st, S)).1.length ≤ d + 1
  | 0, _, hst, _ => hst
  | t + 1, [], _, S => by
    rw [Function.iterate_succ_apply]
    exact matPowIterStep_stack_le A d t [] (Nat.zero_le _) S
  | t + 1, f :: rest, hst, S => by
    rw [Function.iterate_succ_apply]
    refine matPowIterStep_stack_le A d t _ ?_ _
    dsimp only [matPowIterStep]
    split
    · dsimp only
      simp only [List.length_cons] at hst
      omega
    · rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
      interval_cases ph <;>
        dsimp only [matPowIterStepCore] <;>
        simp only [List.length_cons] at hst ⊢ <;>
        omega

/-! ### Generic base-`B` frame-stack encoding -/

/-- Base-`B` encoding of a frame stack into a single natural number (`0` represents `[]`, shifting
each frame code `enc f` by `+ 1` so pushing a `0`-coded frame onto `[]` remains nonzero). -/
@[expose] def encodeStackBase {α : Type*} (B : ℕ) (enc : α → ℕ) : List α → ℕ
  | [] => 0
  | f :: rest => encodeStackBase B enc rest * B + (enc f + 1)

theorem encodeStackBase_nil {α : Type*} (B : ℕ) (enc : α → ℕ) :
    encodeStackBase B enc [] = 0 := rfl

theorem encodeStackBase_cons {α : Type*} (B : ℕ) (enc : α → ℕ) (f : α) (rest : List α) :
    encodeStackBase B enc (f :: rest) = encodeStackBase B enc rest * B + (enc f + 1) := rfl

theorem encodeStackBase_cons_pos {α : Type*} (B : ℕ) (enc : α → ℕ) (f : α) (rest : List α) :
    0 < encodeStackBase B enc (f :: rest) := by
  simp [encodeStackBase]

theorem encodeStackBase_cons_mod {α : Type*} {B : ℕ} {enc : α → ℕ} {f : α}
    (hf : enc f + 1 < B) (rest : List α) :
    encodeStackBase B enc (f :: rest) % B - 1 = enc f := by
  simp only [encodeStackBase]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf]
  omega

theorem encodeStackBase_cons_div {α : Type*} {B : ℕ} {enc : α → ℕ} {f : α}
    (hf : enc f + 1 < B) (rest : List α) :
    encodeStackBase B enc (f :: rest) / B = encodeStackBase B enc rest := by
  simp only [encodeStackBase]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf, Nat.add_zero]

theorem encodeStackBase_injective {α : Type*} {B : ℕ} {enc : α → ℕ}
    (hB : ∀ f, enc f + 1 < B) (hinj : Function.Injective enc) :
    Function.Injective (encodeStackBase B enc) := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ h
    cases s₂ with
    | nil => rfl
    | cons f rest => exact absurd h.symm (Nat.ne_of_gt (encodeStackBase_cons_pos B enc f rest))
  | cons f₁ rest₁ ih =>
    intro s₂ h
    cases s₂ with
    | nil => exact absurd h (Nat.ne_of_gt (encodeStackBase_cons_pos B enc f₁ rest₁))
    | cons f₂ rest₂ =>
      have hdiv : encodeStackBase B enc rest₁ = encodeStackBase B enc rest₂ := by
        have := congrArg (· / B) h
        rwa [encodeStackBase_cons_div (hB f₁), encodeStackBase_cons_div (hB f₂)] at this
      have hmod : enc f₁ = enc f₂ := by
        have := congrArg (fun n => n % B - 1) h
        rwa [encodeStackBase_cons_mod (hB f₁), encodeStackBase_cons_mod (hB f₂)] at this
      rw [hinj hmod, ih hdiv]

theorem encodeStackBase_lt_pow {α : Type*} {B : ℕ} {enc : α → ℕ}
    (hB : ∀ f, enc f + 1 < B) :
    ∀ stk : List α, encodeStackBase B enc stk < B ^ stk.length
  | [] => by simp [encodeStackBase]
  | f :: rest => by
    have ih := encodeStackBase_lt_pow hB rest
    have hf := hB f
    simp only [encodeStackBase, List.length_cons, pow_succ]
    nlinarith

/-- Positive-level (`d - rest.length = k' + 1`) phase-classified unfolding of `matPowIterStep`
over any ring `R`, grouping even multiply-accumulate phases, odd recursive-push phases, and
phase `8` pop. -/
theorem matPowIterStep_succ_eq {R : Type*} [Ring R] (A : R) (d k' : ℕ)
    (wT sgn : Bool) {ph : ℕ} (hph : ph < 9) (rest : List MatPowFrame)
    (hk : d - rest.length = k' + 1) (S : Fin (2 * d + 1) → R) :
    matPowIterStep A d (⟨wT, sgn, ⟨ph, hph⟩⟩ :: rest, S) =
      let dst := matPowTarget d rest.length wT
      let a : Fin (2 * d + 1) := ⟨2 * k' + 1, by omega⟩
      let b : Fin (2 * d + 1) := ⟨2 * k' + 2, by omega⟩
      if h8 : ph < 8 then
        if ph % 2 = 0 then
          let opSgn := if ph / 2 % 2 = 0 then sgn else !sgn
          (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest,
           Function.update S dst (S dst + signedOne opSgn * (S a * S b)))
        else
          let cw := decide (ph = 3 ∨ ph = 7)
          let cs := decide (ph = 1 ∨ ph = 3)
          (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest, S)
      else (rest, S) := by
  rw [matPowIterStep_eq_succ A d k' _ rest S hk]
  interval_cases ph <;> rfl

/-- Base-36 natural-number encoding of a `MatPowFrame` (`18 * whichTarget + 9 * sign + phase`). -/
@[expose] def encodeMatPowFrame (f : MatPowFrame) : ℕ :=
  (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) + f.phase.val

/-- Base-37 encoding of a `List MatPowFrame` stack (`encodeStackBase 37 encodeMatPowFrame`). -/
abbrev encodeMatPowStack : List MatPowFrame → ℕ :=
  encodeStackBase 37 encodeMatPowFrame

theorem encodeMatPowFrame_lt (f : MatPowFrame) : encodeMatPowFrame f < 36 := by
  have := f.phase.isLt
  unfold encodeMatPowFrame
  cases f.whichTarget <;> cases f.sign <;> simp <;> omega

theorem encodeMatPowFrame_div_18 (f : MatPowFrame) :
    encodeMatPowFrame f / 18 = if f.whichTarget then 1 else 0 := by
  have := f.phase.isLt
  unfold encodeMatPowFrame
  cases f.whichTarget <;> cases f.sign <;> simp <;> omega

theorem encodeMatPowFrame_div_9_mod_2 (f : MatPowFrame) :
    encodeMatPowFrame f / 9 % 2 = if f.sign then 1 else 0 := by
  have := f.phase.isLt
  unfold encodeMatPowFrame
  cases f.whichTarget <;> cases f.sign <;> simp <;> omega

theorem encodeMatPowFrame_mod_9 (f : MatPowFrame) : encodeMatPowFrame f % 9 = f.phase.val := by
  have := f.phase.isLt
  unfold encodeMatPowFrame
  cases f.whichTarget <;> cases f.sign <;> simp <;> omega

theorem encodeMatPowStack_le_bound {stk : List MatPowFrame} {d B : ℕ}
    (hlen : stk.length ≤ d + 1) (h37 : 37 ^ (d + 1) ≤ B) :
    encodeMatPowStack stk ≤ B :=
  ((encodeStackBase_lt_pow (fun f => Nat.succ_lt_succ (encodeMatPowFrame_lt f)) stk).le.trans
    (Nat.pow_le_pow_right (by decide) hlen)).trans h37

end Cslib.Catalytic
