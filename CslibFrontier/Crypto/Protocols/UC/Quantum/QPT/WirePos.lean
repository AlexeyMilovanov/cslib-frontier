/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Embedding.Basic

/-!
# Word positions of quantum wires

The native quantum device (`Cslib.Quantum.DeviceRequest`) addresses its wires by unary natural
numbers. A typed quantum program names its wires by a type `W`. A `WirePos W` is the word encoding
of that type: an injection `W ↪ ℕ`, the device position of each wire. It plays the part, for wires,
that the word encodings of states, operations and replies play in a classical PPT certificate.

Positions are their own data. They are not taken from the semantic placement `Wires`: a large
register placed by `Wires` after another one pushes that other register to large positions, whereas
interleaving keeps every touched position polynomial in the positions of the parts.

## Modelling decisions

* **Activation frame (`WirePos.frame`).** An activation acts on its own wires `O` and on the wires
  `Λ` lent to it. Lent wires come first, in an explicit lending order `Λ ≃ Fin L`; own wire `o` is
  at `L + own o`.
* **Joins interleave (`WirePos.interleave`, `WirePos.join`).** The left part of a binary join is at
  the even positions, the right part at the odd ones. A flat `k`-ary join puts wire `w` of family
  `i` at `k * pos w + i`. Positions at most double per binary nesting level, so composites must
  have constant depth, or be one flat join.
* **Translation (`outerShift`).** The word translation from an outer activation's frame to the
  frame of the composite moves own position `L + p` to `L + 2 * p` and keeps lent positions.
  `outerShift_frame` states that it commutes with the position maps.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.WirePos`: word positions of a wire type.
* `WirePos.interleave`, `WirePos.frame`, `WirePos.comap`, `WirePos.join`.
* `Cslib.Crypto.Protocols.UC.Quantum.outerShift`: the outer word translation of a composite.

## Main results

* `WirePos.interleave_le`, `WirePos.frame_lt`, `WirePos.join_lt`: touched-position bounds.
* `outerShift_frame`: the translation is the position map of the composite.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

/-- Word positions of the wires `W`: the unary device address of each wire, injective. -/
abbrev WirePos (W : Type) := W ↪ ℕ

namespace WirePos

variable {A B O Λ : Type}

/-- Positions of a binary join: the left part at even positions, the right part at odd ones. -/
@[expose]
def interleave (a : WirePos A) (b : WirePos B) : WirePos (A ⊕ B) where
  toFun
    | .inl x => 2 * a x
    | .inr y => 2 * b y + 1
  inj' := by
    rintro (x | y) (x' | y') h <;> simp only at h
    · exact congrArg Sum.inl (a.injective (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (b.injective (by omega))

@[simp] theorem interleave_inl (a : WirePos A) (b : WirePos B) (x : A) :
    interleave a b (.inl x) = 2 * a x := rfl

@[simp] theorem interleave_inr (a : WirePos A) (b : WirePos B) (y : B) :
    interleave a b (.inr y) = 2 * b y + 1 := rfl

/-- **Interleaving at most doubles positions**: parts at positions at most `t` give a join at
positions at most `2 * t + 1`. -/
theorem interleave_le (a : WirePos A) (b : WirePos B) {t : ℕ} (ha : ∀ x, a x ≤ t)
    (hb : ∀ y, b y ≤ t) (x : A ⊕ B) : interleave a b x ≤ 2 * t + 1 := by
  rcases x with x | y
  · have := ha x
    rw [interleave_inl]
    omega
  · have := hb y
    rw [interleave_inr]
    omega

/-- The frame of an activation with own wires `O` and lent wires `Λ`: the `L` lent wires first, in
the lending order `lend`, then own wire `o` at `L + own o`. -/
@[expose]
def frame (own : WirePos O) (L : ℕ) (lend : Λ ≃ Fin L) : WirePos (O ⊕ Λ) where
  toFun
    | .inl o => L + own o
    | .inr l => lend l
  inj' := by
    rintro (x | y) (x' | y') h <;> simp only at h
    · exact congrArg Sum.inl (own.injective (by omega))
    · have := (lend y').isLt
      omega
    · have := (lend y).isLt
      omega
    · exact congrArg Sum.inr (lend.injective (Fin.ext h))

@[simp] theorem frame_inl (own : WirePos O) (L : ℕ) (lend : Λ ≃ Fin L) (o : O) :
    frame own L lend (.inl o) = L + own o := rfl

@[simp] theorem frame_inr (own : WirePos O) (L : ℕ) (lend : Λ ≃ Fin L) (l : Λ) :
    frame own L lend (.inr l) = lend l := rfl

/-- Own positions below `t` put the whole frame below `L + t`. -/
theorem frame_lt (own : WirePos O) (L : ℕ) (lend : Λ ≃ Fin L) {t : ℕ} (h : ∀ o, own o < t)
    (x : O ⊕ Λ) : frame own L lend x < L + t := by
  rcases x with o | l
  · have := h o
    rw [frame_inl]
    omega
  · have := (lend l).isLt
    rw [frame_inr]
    omega

/-- Positions along an embedding: wire `x` of `A` at the position of `e x`. -/
@[expose]
def comap (p : WirePos B) (e : A ↪ B) : WirePos A :=
  e.trans p

@[simp] theorem comap_apply (p : WirePos B) (e : A ↪ B) (x : A) : comap p e x = p (e x) := rfl

/-- Positions of a flat `k`-ary join: wire `w` of family `i` at `k * pos i w + i`. -/
@[expose]
def join {k : ℕ} {W : Fin k → Type} (pos : ∀ i, WirePos (W i)) : WirePos (Σ i, W i) where
  toFun x := k * pos x.1 x.2 + x.1
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hi := i.isLt
    have hj := j.isLt
    have hij : (i : ℕ) = j := by
      have h1 := congrArg (· % k) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
      exact h1
    obtain rfl : i = j := Fin.ext hij
    have hk : 0 < k := by omega
    have h2 : pos i x = pos i y := by
      have := Nat.eq_of_mul_eq_mul_left hk (by simpa only [Nat.add_right_cancel_iff] using h)
      exact this
    rw [(pos i).injective h2]

@[simp] theorem join_apply {k : ℕ} {W : Fin k → Type} (pos : ∀ i, WirePos (W i)) (i : Fin k)
    (w : W i) : join pos ⟨i, w⟩ = k * pos i w + i := rfl

/-- Parts at positions below `t` give a flat join below `k * t`. -/
theorem join_lt {k : ℕ} {W : Fin k → Type} (pos : ∀ i, WirePos (W i)) {t : ℕ}
    (h : ∀ i w, pos i w < t) (x : Σ i, W i) : join pos x < k * t := by
  obtain ⟨i, w⟩ := x
  have h1 := h i w
  have h2 := i.isLt
  rw [join_apply]
  calc k * pos i w + i < k * pos i w + k := by omega
    _ = k * (pos i w + 1) := (Nat.mul_succ k _).symm
    _ ≤ k * t := Nat.mul_le_mul_left k h1

end WirePos

/-- The word translation from an outer activation's frame, with `L` lent wires, to the frame of the
composite: a lent position stays, an own position `L + p` goes to `L + 2 * p`, the position of the
same wire among the interleaved own wires of the composite. -/
@[expose]
def outerShift (L p : ℕ) : ℕ := if p < L then p else L + 2 * (p - L)

/-- **The outer translation is the position map of the composite**: a wire of the outer activation
(own or lent), placed by the outer frame and then translated by `outerShift`, is at the position of
the same wire in the frame of the composite, whose own wires interleave the outer and inner
registers. The map `Sum.map Sum.inl id` is `compWires`, where `QMachine.comp` puts the wires of an
outer activation. -/
theorem outerShift_frame {OA OP Λ : Type} (ownA : WirePos OA) (ownP : WirePos OP) (L : ℕ)
    (lend : Λ ≃ Fin L) (x : OA ⊕ Λ) :
    outerShift L (WirePos.frame ownA L lend x) =
      WirePos.frame (WirePos.interleave ownA ownP) L lend (Sum.map Sum.inl id x) := by
  rcases x with a | l
  · rw [WirePos.frame_inl, Sum.map_inl, WirePos.frame_inl, WirePos.interleave_inl, outerShift]
    split_ifs <;> omega
  · have := (lend l).isLt
    rw [WirePos.frame_inr, Sum.map_inr, WirePos.frame_inr, id]
    simp only [outerShift, this, ↓reduceIte]

end Cslib.Crypto.Protocols.UC.Quantum
