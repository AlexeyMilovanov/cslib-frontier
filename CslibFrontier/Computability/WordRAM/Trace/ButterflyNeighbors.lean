/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLayers
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRowMasks

/-!
# Reading the previous bucket on a closed butterfly

The last row of every bucket is copied into one field for each possible carry
length. At a noninitial lane exactly one such field carries the last row of the
preceding bucket. These extra physical labels are uniquely fixed by the row checks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Neighbors

open Layers

variable {h low width n : ℕ}

/-- Row cells and copies of the last row for the possible carry masks. -/
abbrev Slot (h low width n : ℕ) := Cell n low width ⊕ (Fin h × Fin width)

/-- Actual bit slots on one physical stay or flip port, including the carry copies. -/
theorem card_slot (h low width n : ℕ) :
    Fintype.card (Slot h low width n) = ((n + 1) * 2 ^ low + h) * width := by
  simp only [Slot, Cell, Offset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.add_mul ((n + 1) * 2 ^ low) h width, Nat.mul_assoc]

/-- Offset of the last row in a bucket. -/
def last (low : ℕ) : Offset low := ⟨2 ^ low - 1, by have := Nat.two_pow_pos low; omega⟩

/-- The preceding lane, clipped at zero. -/
def previous (l : Lane h) : Lane h := ⟨l.val - 1, lt_of_le_of_lt (Nat.sub_le ..) l.isLt⟩

/-- Physical lane displacement for the ordinary rows and the predecessor copies. -/
def mask (p : Schedule h low width n) : Slot h low width n → Lane h
  | .inl s => p.mask s.1
  | .inr (j, _) => ⟨rowMask (.inr j), rowMask_lt _⟩

/-- At each nonzero lane, one suffix-mask type reaches the preceding lane. -/
theorem exists_carry (l : Lane h) (hl : 0 < l.val) :
    ∃ j : ℕ, j < h ∧ l.val ^^^ (2 ^ (j + 1) - 1) = (previous l).val := by
  have he : (previous l).val + 1 = l.val := by change l.val - 1 + 1 = _; omega
  obtain ⟨j, hj⟩ := successor_mask (h := h) (row := (previous l).val) (he ▸ l.isLt)
  rw [he] at hj
  refine ⟨j.val, j.isLt, ?_⟩
  rw [← hj, Nat.xor_comm l.val _, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Least carry index whose XOR route returns the predecessor. -/
def carry (l : Lane h) (hl : 0 < l.val) : Fin h :=
  ⟨Nat.find (exists_carry l hl), (Nat.find_spec (exists_carry l hl)).1⟩

private theorem carry_source (l : Lane h) (hl : 0 < l.val) :
    (route (⟨rowMask (.inr (carry l hl)), rowMask_lt _⟩ : Lane h) h).symm l = previous l := by
  apply Fin.ext
  exact (route_end _ l).trans (Nat.find_spec (exists_carry l hl)).2

/-- The local tensor sees the previous terminal word when its first row has a predecessor. -/
def predecessor (l : Lane h) (inc : Slot h low width n → Bool) : Option (BitString width) :=
  if hl : 0 < l.val then some (fun b => inc (.inr (carry l hl, b))) else none

/-- The weight can use every local terminal row and the immediately preceding word. -/
abbrev Weight (h low width : ℕ) (R : Type*) :=
  Lane h → (Offset low → BitString width) → Option (BitString width) → R

/-- The local row constraints and the equality of every copy to the last row. -/
def checks (p : Schedule h low width n) (x : Lane h → Offset low → BitString width)
    (l : Lane h) (out inc : Slot h low width n → Bool) : Prop :=
  Checks p x l (out ∘ Sum.inl) (inc ∘ Sum.inl) ∧
    ∀ (j : Fin h) (b : Fin width), out (.inr (j, b)) = out (.inl (Fin.last n, last low, b))

open Classical in
/-- Local update, copying, and terminal tests, all read at one physical bucket. -/
noncomputable def factor {R : Type*} [Zero R] (p : Schedule h low width n)
    (x : Lane h → Offset low → BitString width) (weight : Weight h low width R)
    (l : Lane h) (out inc : Slot h low width n → Bool) : R :=
  if checks p x l out inc then
    weight l (fun o b => out (.inl (Fin.last n, o, b))) (predecessor l inc) else 0

private abbrev occupied (_ : Lane h) (_ : Slot h low width n) : Bool := true

private def launch (p : Schedule h low width n) (x : Lane h → Offset low → BitString width) :
    BucketBits (occupied (h := h) (low := low) (width := width) (n := n)) :=
  ⟨fun l => Sum.elim ((history p x).val l) (fun s => rows p x (Fin.last n) l (last low) s.2),
    by simp [occupied]⟩

private def inc (p : Schedule h low width n) (d : Lane h → Slot h low width n → Bool)
    (l : Lane h) (s : Slot h low width n) : Bool := d ((route (mask p s) h).symm l) s

private theorem unique_launch (p : Schedule h low width n)
    (x : Lane h → Offset low → BitString width)
    (d : BucketBits (occupied (h := h) (low := low) (width := width) (n := n)))
    (hd : ∀ l, checks p x l (d.val l) (inc p d.val l)) : d = launch p x := by
  let ordinary : BucketBits (full (h := h) (low := low) (width := width) (layers := n)) :=
    ⟨fun l s => d.val l (.inl s), by simp [full]⟩
  have he := history_unique p x ordinary (fun l => (hd l).1)
  have bit (l) (s) := congrFun (congrFun (congrArg Subtype.val he) l) s
  apply Subtype.ext
  funext l s
  cases s with
  | inl s => exact bit l s
  | inr s => exact ((hd l).2 s.1 s.2).trans (bit l _)

/-- Physical contraction with cross-bucket predecessor tests. All carry slots, sorting
cells and relays have exactly one extension from the inputs. -/
theorem contraction {R : Type*} [CommSemiring R] (p : Schedule h low width n) (hh : 0 < h)
    (x : Lane h → Offset low → BitString width) (weight : Weight h low width R) :
    (network (mask p) (fun _ _ => true) (factor p x weight)).contraction =
      ∏ l, weight l (rows p x (Fin.last n) l)
        (if 0 < l.val then some (rows p x (Fin.last n) (previous l) (last low)) else none) := by
  classical
  let occ := occupied (h := h) (low := low) (width := width) (n := n)
  let : Fintype (BucketBits occ) := Fintype.ofFinite _
  rw [contraction_network (R := R) hh (mask p) occ, Finset.sum_eq_single (launch p x)]
  · apply Finset.prod_congr rfl
    intro l _
    have hc : checks p x l ((launch p x).val l) (inc p (launch p x).val l) :=
      ⟨checks_history p x l, fun _ _ => rfl⟩
    change factor p x weight l ((launch p x).val l) (inc p (launch p x).val l) = _
    rw [factor, ite_eq_left hc]
    congr 1
    by_cases hl : 0 < l.val
    · simp only [predecessor, hl, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
      funext b
      change rows p x (Fin.last n) ((route _ h).symm l) (last low) b = _
      exact congrArg (fun k => rows p x (Fin.last n) k (last low) b) (carry_source l hl)
    · simp [predecessor, hl]
  · intro a _ hne
    obtain ⟨l, hl⟩ : ∃ l, ¬ checks p x l (a.val l) (inc p a.val l) := by
      by_contra! ht
      exact hne (unique_launch p x a ht)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)
  · simp

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Neighbors
