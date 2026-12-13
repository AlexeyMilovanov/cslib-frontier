/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTagScan
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log

/-!
# Offsets and colors of an indexed directed base

The outgoing and incoming slots of a directed base permutation give a two-sided rotation
map. The two incidences of a base arc have the same binary displacement. One color scan
and one offset scan separate the two endpoint mask tests and the tags of opposite roles.

## Main definitions

* `incidences` pairs the two ends of each directed arc.
* `tagBits` is a sufficient width depending only on the degree.

## Main results

* `exists_base_placement_at` gives colors and offsets for any sufficiently large width.

## References

* A step in the shrinking construction of [OpenAI2026EuclideanSpectrum],
  `compressor-appendix.tex` lines 29–37 and 56–72.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

variable {m d : ℕ} (base : Equiv.Perm (Fin m × Fin d))

/-- Two incidences per directed slot, with the inverse permutation at incoming slots. -/
def incidences : RotationMap (Fin m) (Fin d ⊕ Fin d) where
  rot
    | (v, .inl i) => let (w,j) := base (v,i); (w,.inr j)
    | (v, .inr i) => let (w,j) := base.symm (v,i); (w,.inl j)
  rot_involutive := by rintro ⟨v, i | i⟩ <;> simp

/-- Both incidences of a loop-free base have distinct endpoints. -/
theorem incidences_loopless (h : ∀ p, (base p).1 ≠ p.1)
    (v : Fin m) (i : Fin d ⊕ Fin d) : (incidences base).neighbor v i ≠ v := by
  cases i with
  | inl i => exact h (v,i)
  | inr i =>
    intro he
    have hn := h (base.symm (v,i))
    rw [base.apply_symm_apply] at hn
    exact hn he.symm

/-- Read the displacement in the original outgoing numbering at either incidence. -/
def incidenceShift {T : Type*} (shift : Fin m × Fin d → T) : Fin m × (Fin d ⊕ Fin d) → T
  | (v,.inl i) => shift (v,i)
  | (v,.inr i) => shift (base.symm (v,i))

/-- Reversing an incidence preserves the stored tag displacement. -/
theorem incidenceShift_reverse {T : Type*} (shift : Fin m × Fin d → T)
    (p : Fin m × (Fin d ⊕ Fin d)) :
    incidenceShift base shift ((incidences base).rot p) = incidenceShift base shift p := by
  obtain ⟨v, i | i⟩ := p <;> simp [incidences, incidenceShift]

/-- Zero and each outgoing tag displacement are exactly the possible shifts of the
assigned bundle's two endpoints. -/
def localShift {T : Type*} [Zero T] (shift : Fin m × Fin d → T) (v : Fin m) : Fin (d + 1) → T :=
  Fin.cases 0 (fun i => shift (v,i))

/-- A tag dimension chosen entirely from the input degree before seeing any base graph. -/
def tagBits (d : ℕ) : ℕ := Nat.log 2 (2 * d * ((d + 1) + (d + 1) ^ 2)) + 1

/-- The public tag space is larger than the greedy scan's forbidden set. -/
theorem tagBits_capacity (d : ℕ) : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ tagBits d :=
  Nat.lt_pow_succ_log_self (by decide) _

/-- The separation works at every preassigned tag dimension with sufficient capacity. -/
theorem exists_base_placement_at {k : ℕ} (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k)
    (h : ∀ p, (base p).1 ≠ p.1) :
    ∃ color : Fin m → Fin (2 * d + 1),
      (∀ v i, color v ≠ color ((incidences base).neighbor v i)) ∧
        ∀ shift : Fin m × Fin d → (Fin k → ZMod 2), ∃ t : Fin m → (Fin k → ZMod 2),
          (∀ v i a, t v + localShift shift v a ≠ incidenceShift base shift (v,i)) ∧
          ∀ v i a b, t v + localShift shift v a ≠ incidenceShift base shift (v,i) +
            t ((incidences base).neighbor v i) +
              localShift shift ((incidences base).neighbor v i) b := by
  let G := incidences base
  have nl := incidences_loopless base h
  have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp [two_mul]
  obtain ⟨c, hc⟩ := exists_base_coloring G nl
  let color (v : Fin m) : Fin (2 * d + 1) := Fin.cast (congrArg (· + 1) hcard) (c v)
  refine ⟨color, fun v i => (Fin.cast_injective (congrArg (· + 1) hcard)).ne (hc v i), ?_⟩
  intro shift
  let T := Fin k → ZMod 2
  have binary (x : T) : x + x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)
  have cap : Fintype.card (Fin d ⊕ Fin d) * ((d + 1) + (d + 1) * (d + 1)) < Fintype.card T := by
    simpa only [T, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcard, ← sq] using
      hk
  exact exists_separated_tags binary G nl (incidenceShift base shift)
    (incidenceShift_reverse base shift) (localShift shift) cap

end Cslib.Circuits.Frontier.ShrinkPacking
