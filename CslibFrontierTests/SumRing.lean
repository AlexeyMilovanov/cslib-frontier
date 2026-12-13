/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.SumRing
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.NNReal.Basic

/-! # Tests for `sum_ring` -/

set_option linter.privateModule false

namespace CslibFrontierTests.SumRing

open Finset

-- 1. Linear factor distribution (`mul_sum` / `sum_mul`) and ring rearrangement
example {ι : Type*} (s : Finset ι) (c : ℝ) (f g : ι → ℝ) :
    c * ∑ i ∈ s, f i * g i = ∑ i ∈ s, g i * (c * f i) := by
  sum_ring

-- 2. Nested product of sums with `sum_comm` (3-deep and 6-deep over `CommSemiring`)
example {ι : Type*} [Fintype ι] {d : ℕ} (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    ∑ j : Fin d, (∑ a : ι, c a * u a j) * (∑ b : ι, c b * u b j) =
      ∑ a : ι, c a * ∑ b : ι, (∑ j : Fin d, u a j * u b j) * c b := by
  sum_ring

example {R : Type*} [CommSemiring R] {X' X'' Y' Y'' Z' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z'']
    (α : X' → R) (β : Y' → R) (γ : Z' → R) (α' : X'' → X' → R) (β' : Y'' → Y' → R)
    (γ' : Z' → Z'' → R) (U : X'' → Y'' → Z'' → R) :
    ∑ x' : X', ∑ y' : Y', ∑ z' : Z', α x' * β y' * γ z' *
      (∑ x'' : X'', ∑ y'' : Y'', ∑ z'' : Z'',
        α' x'' x' * β' y'' y' * γ' z' z'' * U x'' y'' z'') =
    ∑ x'' : X'', ∑ y'' : Y'', ∑ z'' : Z'',
      (∑ x' : X', α' x'' x' * α x') * (∑ y' : Y', β' y'' y' * β y') *
        (∑ z' : Z', γ z' * γ' z' z'') * U x'' y'' z'' := by
  sum_ring

-- 3. Mixed-depth distribution, same-tower subtraction merging, and non-sum cancellation
example {α : Type*} {n : ℕ} (T : Finset α) (P : α → ℝ) (w₀ : ℝ) (w : Fin n → ℝ)
    (I : α → Fin n → ℝ) :
    ∑ y ∈ T, P y * (w₀ + ∑ i : Fin n, w i * I y i) =
      w₀ * (∑ y ∈ T, P y) + ∑ i : Fin n, w i * ∑ y ∈ T, P y * I y i := by
  sum_ring

example {N : ℕ} (u v : Fin N → ℝ) :
    (∑ j : Fin N, (u j + v j) ^ 2) - (∑ j : Fin N, (u j - v j) ^ 2) =
      4 * ∑ j : Fin N, u j * v j := by
  sum_ring

example {R α : Type*} [CommRing R] [Fintype α] (M : α → R) (x x₀ : α → R) (v : R) :
    (∑ i : α, M i * (x i - x₀ i)) =
      ((∑ i : α, M i * x i) + v) - ((∑ i : α, M i * x₀ i) + v) := by
  sum_ring

-- 4. Constant inner sums (`sum_const`), squared sums (`sq`), and `[args]` unfolding
example {w : ℕ} (q : Fin w → ℝ) :
    ∑ i : Fin w, ∑ j : Fin w, (q i + q j - 2 * q i * q j) =
      2 * (w : ℝ) * (∑ i : Fin w, q i) - 2 * (∑ i : Fin w, q i) ^ 2 := by
  sum_ring [Fintype.card_fin]

-- 5. Division (`sum_div`), unary `-`, `ℕ` products and truncated subtraction
example {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (c : ℝ) :
    ((∑ i ∈ s, f i) + (∑ i ∈ s, g i)) / c = ∑ i ∈ s, (f i + g i) / c := by
  sum_ring

example {ι : Type*} (s : Finset ι) (f : ι → ι → ℤ) (g : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i j = ∑ j ∈ s, ∑ i ∈ s, f i j) ∧
      (c - ∑ i ∈ s, g i = c + ∑ i ∈ s, (-g i)) :=
  ⟨by sum_ring, by sum_ring⟩

example {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → ℕ) (g : κ → ℕ) (a : ℕ)
    (b : NNReal) :
    ((∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ j ∈ t, ∑ i ∈ s, g j * f i) ∧
      (a - ∑ _i ∈ s, (1 : ℕ) = a - s.card) ∧
      (b - ∑ _i ∈ s, (1 : NNReal) = b - s.card) :=
  ⟨by sum_ring, by sum_ring, by sum_ring⟩

-- 6. Equal-domain swap (`[r, r + 1, r]`), dependent inner domain, and `abbrev` binder normalization
private abbrev Bits (n : ℕ) := Fin n → Bool

example {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (u : Finset ℕ)
    (f : ι → ι → ι → ℝ) (g : ι → κ → ℕ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z = ∑ z ∈ s, ∑ y ∈ s, ∑ x ∈ s, f x y z) ∧
      (∑ i ∈ s, ∑ j ∈ t i, ∑ k ∈ u, g i j k = ∑ k ∈ u, ∑ i ∈ s, ∑ j ∈ t i, g i j k) :=
  ⟨by sum_ring, by sum_ring⟩

example {n : ℕ} (f : (Fin n → Bool) → Finset (Fin n) → ℝ) :
    ∑ x : Bits n, ∑ S : Finset (Fin n), f x S =
      ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, f x S := by
  sum_ring

-- 7. Outer-metavariable preservation (caller `?x`, `?h`, `?t`, `?c` are never assigned)
example (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∃ x : ℝ, (∑ i ∈ s, f i + ∑ i ∈ s, g i = x) ∧ x = ∑ i ∈ s, (f i + g i)) ∧
      (∃ t : Finset ℕ, (∑ i ∈ s, f i = ∑ i ∈ t, f i) ∧ t = s) ∧
      (∃ h : ℕ → ℝ, (∑ i ∈ s, (f i + g i) = ∑ i ∈ s, h i) ∧ h = fun i => f i + g i) ∧
      (∃ c : ℝ, (c * ∑ i ∈ s, f i = ∑ i ∈ s, 2 * f i) ∧ c = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?x, ?h, ?e⟩
    on_goal 2 => fail_if_success sum_ring
    case x => exact ∑ i ∈ s, (f i + g i)
    case h => sum_ring
    case e => rfl
  · refine ⟨?t, ?h, ?e⟩
    on_goal 2 => fail_if_success sum_ring
    case t => exact s
    case h => rfl
    case e => rfl
  · refine ⟨?hfun, ?h, ?e⟩
    on_goal 2 => fail_if_success sum_ring
    case hfun => exact fun i => f i + g i
    case h => rfl
    case e => rfl
  · refine ⟨?c, ?h, ?e⟩
    on_goal 2 => fail_if_success sum_ring
    case c => exact 2
    case h => sum_ring
    case e => rfl

example (s : Finset ℕ) (f : ℕ → ℝ) :
    ∃ x : ℝ, (x = 7 → ∑ i ∈ s, f i = ∑ i ∈ s, f i) ∧ x = 7 := by
  refine ⟨?x, ?h, ?e⟩
  case h =>
    intro _hx
    sum_ring
  case x => exact 7
  case e => rfl

-- 8. Clean `#guard_msgs` errors (no `hsum✝` leaks, no `Neg ℕ` crash)
/-- error: sum_ring: no `Finset.sum` found in goal; use `ring` directly -/
#guard_msgs in
example (a b : ℝ) : a + b = b + a := by sum_ring

/-- error: sum_ring: expected an equality goal, got
∑ i ∈ s, i ≤ ∑ i ∈ s, i -/
#guard_msgs in
example (s : Finset ℕ) : (∑ i ∈ s, i) ≤ ∑ i ∈ s, i := by sum_ring

/-- error: sum_ring: could not close equality after `Finset.sum` normalization:
s : Finset ℕ
f g : ℕ → ℝ
⊢ ∑ i ∈ s, f i = ∑ i ∈ s, g i -/
#guard_msgs in
example (s : Finset ℕ) (f g : ℕ → ℝ) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := by sum_ring

/-- error: sum_ring: could not close equality after `Finset.sum` normalization:
s : Finset ℕ
a : ℕ
f : ℕ → ℕ
⊢ a - ∑ i ∈ s, f i = 0 -/
#guard_msgs in
example (s : Finset ℕ) (a : ℕ) (f : ℕ → ℕ) : a - ∑ i ∈ s, f i = 0 := by sum_ring

/-- error: sum_ring: could not close equality after `Finset.sum` normalization:
s : Finset ℕ
a : NNReal
f : ℕ → NNReal
⊢ a - ∑ i ∈ s, f i = 0 -/
#guard_msgs in
example (s : Finset ℕ) (a : NNReal) (f : ℕ → NNReal) : a - ∑ i ∈ s, f i = 0 := by sum_ring

-- 9. Hardening regressions: universe polymorphism, beta-exposed `no_index`, shadowed instances,
-- `CSLift` fallback, self-canceling sums, `let` outer metavariables, reducible goal wrappers,
-- and deferred post-expansion `sum_ring [...]`.
section HardeningRegressions

universe u v w

private abbrev IdxAlias (ι : Type u) := ι

example {ι : Type u} {κ : Type v} {R : Type w} [CommRing R]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → R) (g : ι → R) (c : R) :
    c * (∑ i ∈ s, ∑ j ∈ t, (f i j - g i)) =
      (∑ j ∈ t, ∑ i ∈ s, f i j * c) - ∑ i ∈ s, ∑ _j ∈ t, c * g i := by
  sum_ring

example {ι : Type u} {K : Type v} [Field K] (s : Finset ι) (f g : ι → K) (c : K) :
    ((∑ i ∈ s, f i) - (∑ i ∈ s, g i)) / c = ∑ i ∈ s, (f i - g i) / c := by
  sum_ring

example {ι : Type u} {R : Type v} [CommSemiring R] [Fintype ι] (f : ι → R) :
    ∑ i : IdxAlias ι, f i = ∑ i : ι, f i := by
  sum_ring

example {ι : Type 1} {R : Type 1} [CommRing R] (s : Finset ι) (f g : ι → R) (c : R) :
    c * ∑ x ∈ s, (f x - g x) = (∑ x ∈ s, c * f x) - (∑ x ∈ s, g x * c) := by
  sum_ring

-- Beta-exposed `no_index` metadata on both outer multiplication and inner addition.
example (s : Finset ℕ) (f g : ℕ → ℝ) (c : ℝ) :
    (fun x => no_index (c * x)) (∑ i ∈ s, (fun y => no_index (y + g i)) (f i)) =
      ∑ i ∈ s, c * f i + ∑ i ∈ s, c * g i := by
  sum_ring

-- Shadowed local instances (`Sub`/`Neg`/`Add`/`Mul`/`Semifield`/`OfNat`) and binder-local
-- `CommRing ℝ` inside a `Finset.sum` index (testing `SRState` cache isolation and `splitSpine`).
example (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) + (- ∑ i ∈ s, g i) := by
  have : Sub ℝ := ⟨fun x _ => x⟩
  have : Neg ℝ := ⟨fun x => x⟩
  sum_ring

example (s : Finset ℕ) (f g : ℕ → ℝ) (c : ℝ) (sfBad : Semifield ℝ) :
    c * ∑ i ∈ s, (f i + g i) = (∑ i ∈ s, c * f i) + (∑ i ∈ s, g i * c) := by
  have : Semifield ℝ := sfBad
  sum_ring

example (s : Finset ℕ) (f : ℕ → ℝ) :
    let inst2 : OfNat ℕ (nat_lit 2) := ⟨3⟩
    @HPow.hPow ℝ ℕ ℝ _ (∑ i ∈ s, f i) (@OfNat.ofNat ℕ (nat_lit 2) inst2) =
      @HPow.hPow ℝ ℕ ℝ _ (∑ i ∈ s, f i) (@OfNat.ofNat ℕ (nat_lit 2) inst2) := by
  intro inst2
  sum_ring

example (s : Finset (CommRing ℝ)) (t : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ _cr ∈ s, ∑ i ∈ t, (f i + g i)) + ∑ i ∈ t, (f i + g i) =
      (∑ _cr ∈ s, (∑ i ∈ t, f i + ∑ i ∈ t, g i)) + (∑ i ∈ t, g i + ∑ i ∈ t, f i) := by
  sum_ring

-- Self-canceling sums and `Zero.zero` summands.
example (s : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    (∑ _i ∈ s, (Zero.zero : ℝ)) + (a + ∑ i ∈ s, f i) - ∑ i ∈ s, f i = a := by
  sum_ring

-- True non-`CommSemiring` `CSLift` carrier exercising `proveRingEq?`'s `CSLift` fallback.
private structure LiftNat where
  val : ℕ
deriving DecidableEq

private instance : AddCommMonoid LiftNat where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  nsmul n a := ⟨n * a.val⟩
  add_assoc a b c := congrArg LiftNat.mk (Nat.add_assoc a.val b.val c.val)
  zero_add a := congrArg LiftNat.mk (Nat.zero_add a.val)
  add_zero a := congrArg LiftNat.mk (Nat.add_zero a.val)
  add_comm a b := congrArg LiftNat.mk (Nat.add_comm a.val b.val)
  nsmul_zero a := congrArg LiftNat.mk (Nat.zero_mul a.val)
  nsmul_succ n a := congrArg LiftNat.mk (Nat.succ_mul n a.val)

private meta instance : Mathlib.Tactic.Ring.CSLift LiftNat ℕ where
  lift := LiftNat.val
  inj a b h := by cases a; cases b; simpa using h

private meta instance (a b : LiftNat) (a' b' : ℕ)
    [ha : Mathlib.Tactic.Ring.CSLiftVal a a'] [hb : Mathlib.Tactic.Ring.CSLiftVal b b'] :
    Mathlib.Tactic.Ring.CSLiftVal (a + b) (a' + b') where
  eq := congrArg₂ (· + ·) ha.eq hb.eq

example (s : Finset ℕ) (f g h : ℕ → LiftNat) :
    ∑ i ∈ s, ((f i + g i) + h i) = (∑ i ∈ s, h i) + ∑ i ∈ s, (g i + f i) := by
  sum_ring

-- Outer metavariable inside a `let`-binding `d.value?`, reducible goal wrapper, and deferred
-- post-expansion `sum_ring [...]`.
example (s : Finset ℕ) (f g : ℕ → ℝ) :
    ∃ x : ℝ, (let y := x; y = y → ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, g i + ∑ i ∈ s, f i) ∧ x = 3 := by
  refine ⟨?x, ?h, ?e⟩
  case h =>
    intro y _
    sum_ring
  case x => exact 3
  case e => rfl

private abbrev MyEq {α : Type*} (a b : α) : Prop := a = b

example (s : Finset ℕ) (f g : ℕ → ℝ) :
    MyEq (∑ i ∈ s, (f i + g i)) ((∑ i ∈ s, g i) + (∑ i ∈ s, f i)) := by
  sum_ring

private def cardWrap (n : ℕ) : ℕ := n

private theorem cardWrap_eq (n : ℕ) : Fintype.card (Fin n) = cardWrap n := Fintype.card_fin n

example (w : ℕ) (q : Fin w → ℝ) :
    ∑ i : Fin w, ∑ j : Fin w, (q i + q j) = 2 * (cardWrap w : ℝ) * ∑ i : Fin w, q i := by
  sum_ring [cardWrap_eq]

-- Distinct universe levels `X : Type u`, `Y : Type v`, `K : Type w` with a beta-redex constant
-- dependent coordinate type `(fun _ : Y => K) y` (as produced by `WithLp.ofLp` / `EuclideanSpace`)
-- and a reducible constant-family carrier alias.
example {X : Type u} {Y : Type v} {K : Type w} [Fintype X] [Fintype Y] [Field K]
    (W : X → Y → K) (a : X → K) (b : Y → K) (ξ : ∀ y : Y, (fun _ : Y => K) y) (η : X → K) :
    ∑ y : Y, (ξ y / b y) * (∑ x : X, -W x y * (η x / a x)) =
      ∑ x : X, (η x / a x) * (∑ y : Y, -W x y * (ξ y / b y)) := by
  sum_ring

private abbrev ConstCarrier {Y : Type v} (_ : Y) (R : Type w) : Type w := R

example {X : Type u} {Y : Type v} {R : Type w} [Fintype X] [Fintype Y] [CommRing R]
    (W : X → Y → R) (ξ : ∀ y : Y, ConstCarrier y R) (η : X → R) :
    ∑ y : Y, ξ y * (∑ x : X, -W x y * η x) =
      ∑ x : X, η x * (∑ y : Y, -W x y * ξ y) := by
  sum_ring

-- Empty goal list hits `throwNoGoalsToBeSolved` cleanly.
/-- error: No goals to be solved -/
#guard_msgs in
example : True := by
  trivial
  sum_ring

end HardeningRegressions

end CslibFrontierTests.SumRing
