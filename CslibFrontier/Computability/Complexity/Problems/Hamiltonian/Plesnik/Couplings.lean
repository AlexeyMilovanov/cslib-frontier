/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Slots

/-!
# Composing exclusive-or constraints on arc slots

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikCouplings.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.SlotGraph

variable {V : Type} {n : ℕ}

/-- The two outgoing slot tags to be coupled by an XOR gadget. -/
abbrev Coupling (V : Type) := Tag V × Tag V

/-- The vertex type obtained by adjoining eight fresh vertices at each of `n` steps. -/
@[expose] def expanded : Nat → Type → Type
  | 0, V => V
  | n + 1, V => expanded n (Sum V (Fin 8))

instance expandedDecidable (n : Nat) (V : Type) [DecidableEq V] : DecidableEq (expanded n V) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 => expandedDecidable n (Sum V (Fin 8))

/-- The inclusion of an original vertex after `n` XOR expansions. -/
@[expose] def oldVertex {V : Type} : (n : Nat) → V → expanded n V
  | 0, v => v
  | n + 1, v => oldVertex n (.inl v)

/-- Lift both slot tags of a coupling through one XOR expansion. -/
@[expose] def liftPair : Coupling V → Coupling (Sum V (Fin 8))
  | ((u, a), (v, b)) => ((.inl u, a), (.inl v, b))

/-- Lifting a coupling preserves distinctness of its two slot tags. -/
theorem liftPair_ne {c : Coupling V} (h : c.1 ≠ c.2) :
    (liftPair c).1 ≠ (liftPair c).2 := by
  rcases c with ⟨⟨u, a⟩, ⟨v, b⟩⟩
  simpa only [liftPair, ne_eq, Prod.mk.injEq, Sum.inl.injEq] using h

/-- Attach named XOR couplings in the specified order. Repetitions of the
    same named slot in different couplings are allowed. The corresponding
    entry slot remains available at its original outside vertex. -/
@[expose] def wireAll {V : Type} [DecidableEq V] (g : SlotGraph V) :
    (n : Nat) → (Fin n → Coupling V) → SlotGraph (expanded n V)
  | 0, _ => g
  | n + 1, c => wireAll (g.xor (c 0).1 (c 0).2) n (fun i => liftPair (c i.succ))

/-- A wire sequence retains the enabled flags at its original vertices. -/
theorem wireAll_enabled_old {V : Type} [DecidableEq V] (g : SlotGraph V) (n : Nat)
    (c : Fin n → Coupling V) (v : V) (b : Bool) :
    (wireAll g n c).enabled (oldVertex n v) b = g.enabled v b := by
  match n with
  | 0 => rfl
  | k + 1 =>
    exact wireAll_enabled_old (g.xor (c 0).1 (c 0).2) k (fun i => liftPair (c i.succ)) (.inl v) b

/-- Exactly one of the coupling's two tags is selected. -/
@[expose] def agrees {V} (p : V → Bool) (c : Coupling V) : Prop := selected p c.1 ↔ ¬selected p c.2

theorem wireAll_fixed_iff {V : Type} [DecidableEq V] (g : SlotGraph V)
    (n : Nat) (couple : Fin n → Coupling V) (different : ∀ i, (couple i).1 ≠ (couple i).2)
    (p : V → Bool) :
    (∃ out, (wireAll g n couple).Uses out ∧ ∀ u, out (oldVertex n u) = p u) ↔
      g.Uses p ∧ ∀ i, agrees p (couple i) := by
  match n with
  | 0 =>
    constructor
    · rintro ⟨q, h, eq⟩
      have e : q = p := funext eq
      exact ⟨e ▸ h, fun i => Fin.elim0 i⟩
    · rintro ⟨h, _⟩;exact ⟨p, h, fun _ => rfl⟩
  | n + 1 =>
    let rest := fun i : Fin n => liftPair (couple i.succ)
    let g' := g.xor (couple 0).1 (couple 0).2
    have diff (i : Fin n) : (rest i).1 ≠ (rest i).2 := liftPair_ne (different i.succ)
    have ih (p' : Sum V (Fin 8) → Bool) := wireAll_fixed_iff g' n rest diff p'
    constructor
    · rintro ⟨out, h, keep⟩
      let q := fun i : Fin 8 => out (oldVertex n (.inr i : Sum V (Fin 8)))
      let p' := Sum.elim p q
      have kept : ∀ z, out (oldVertex n z) = p' z := by
        rintro (v|i)
        · exact keep v
        · rfl
      obtain ⟨active, more⟩ := (ih p').mp ⟨out, h, kept⟩
      obtain ⟨original, zero⟩ := (xor_fixed_iff g _ _ (different 0) p).mp ⟨q, active⟩
      exact ⟨original, Fin.cases zero (fun i => more i)⟩
    · rintro ⟨active, all⟩
      obtain ⟨q, hq⟩ := (xor_fixed_iff g _ _ (different 0) p).mpr ⟨active, all 0⟩
      obtain ⟨out, hout, keep⟩ := (ih (Sum.elim p q)).mpr ⟨hq, fun i => all i.succ⟩
      exact ⟨out, hout, fun u => keep (.inl u)⟩

end Cslib.Complexity.Plesnik.SlotGraph
