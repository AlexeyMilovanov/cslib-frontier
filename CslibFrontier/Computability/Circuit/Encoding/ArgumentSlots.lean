/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# Argument positions in raw circuit codes

`Circuit.argSlots` enumerates pairs of a gate index and a position in its argument list.
The order is the order in which the gate and argument lists appear in the code. Two uses
of the same wire occupy different positions. Nullary gates have no slots but still
contribute to the offsets of later gate indices.

These original results work for any operation alphabet. They refer to the literal lists,
so they require neither a typing derivation nor a bound on wire numbers.

## Main results

* `Circuit.getElem?_flatMap_args` reads the corresponding wire through a slot.
* `Circuit.argSlots_appendCode` and `Circuit.argSlots_compCode` relocate the second block
  without inspecting the renamed wires.
* `Circuit.argSlots_appendCodes` and `Circuit.argSlots_replicateCode` describe the slots of
  an entire family.
* `Circuit.length_argSlots_balancedCode` counts the slots of the leaves and joins of a
  nonempty balanced tree.
-/

public section

namespace Cslib.Circuits.Circuit

variable {Op : Type*}

/-- Enumerate argument positions in order, with both coordinates numbered from zero. -/
@[expose] def argSlots : List (Op × List ℕ) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (List.range x.2.length).map (0, ·) ++ (argSlots xs).map (Prod.map Nat.succ _root_.id)

-- A nullary first gate shifts both occurrences of a repeated wire in the next gate.
private example : argSlots [((), []), ((), [4, 4])] = [(1, 0), (1, 1)] := by decide

/-- The slot count is the sum of the lengths of the argument lists. -/
theorem length_argSlots (l : List (Op × List ℕ)) :
    (argSlots l).length = (l.map fun x => x.2.length).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [argSlots, ih]

/-- A slot reads the wire at the same position in the flattened argument lists.
Out-of-range positions give `none` on both sides. -/
theorem getElem?_flatMap_args (l : List (Op × List ℕ)) (k : ℕ) :
    (l.flatMap Prod.snd)[k]? =
      ((argSlots l)[k]?.bind fun p => l[p.1]?.bind fun x => x.2[p.2]?) := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [argSlots, List.flatMap_cons, List.getElem?_append, List.getElem?_append,
      List.length_map, List.length_range]
    split_ifs with hk
    · simp [hk]
    · rw [List.getElem?_map, ih]
      cases (argSlots xs)[k - x.2.length]? <;> rfl

/-- A wire renaming preserves argument positions. -/
theorem argSlots_map {β : Type*} (l : List (Op × List ℕ)) (φ : Op × List ℕ → β × List ℕ)
    (h : ∀ x ∈ l, (φ x).2.length = x.2.length) : argSlots (l.map φ) = argSlots l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, argSlots, argSlots, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      h x List.mem_cons_self]

/-- Appending a block shifts its gate numbers while leaving argument numbers unchanged. -/
theorem argSlots_append (l r : List (Op × List ℕ)) :
    argSlots (l ++ r) = argSlots l ++ (argSlots r).map (Prod.map (· + l.length) _root_.id) := by
  induction l with
  | nil => exact (List.map_id _).symm
  | cons x xs ih =>
    rw [List.cons_append, argSlots, argSlots, ih, List.map_append, List.map_map, List.append_assoc]
    rfl

/-- Shared-input append places the arguments of the right code after those of the left. -/
theorem argSlots_appendCode (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) :
    argSlots (appendCode n c d).1 =
      argSlots c.1 ++ (argSlots d.1).map (Prod.map (· + c.1.length) _root_.id) := by
  rw [appendCode, argSlots_append, argSlots_map _ _ (fun _ _ => List.length_map _)]

/-- In sequential composition the inner circuit supplies the first block of gates. -/
theorem argSlots_compCode (n : ℕ) (d c : List (Op × List ℕ) × List ℕ) :
    argSlots (compCode n d c).1 =
      argSlots c.1 ++ (argSlots d.1).map (Prod.map (· + c.1.length) _root_.id) := by
  rw [compCode, argSlots_append, argSlots_map _ _ (fun _ _ => List.length_map _)]

/-- All argument positions of a shared-input family are those of its concatenated gate lists,
even though the combined code shifts the wire references of each member. -/
theorem argSlots_appendCodes (n : ℕ) (codes : List (List (Op × List ℕ) × List ℕ)) :
    argSlots (appendCodes n codes).1 = argSlots (codes.flatMap Prod.fst) := by
  induction codes using List.reverseRecOn with
  | nil => rfl
  | append_singleton codes c ih =>
    rw [appendCodes_append_singleton, argSlots_appendCode, ih, length_appendCodes,
      List.flatMap_append, List.flatMap_singleton, argSlots_append]

/-- The block starting at index `t` is shifted by the number of gates in earlier blocks. -/
theorem argSlots_flatMap_range (B : ℕ → List (Op × List ℕ)) (k : ℕ) :
    argSlots ((List.range k).flatMap B) = (List.range k).flatMap fun t =>
      (argSlots (B t)).map (Prod.map (· + ((List.range t).flatMap B).length) _root_.id) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, argSlots_append, ih, List.flatMap_append]
    simp

/-- In a disjoint-input replication each block has the same gate count. -/
theorem argSlots_replicateCode (n k : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    argSlots (replicateCode n k code).1 = (List.range k).flatMap fun t =>
      (argSlots code.1).map (Prod.map (· + t * code.1.length) _root_.id) := by
  rw [replicateCode, argSlots_flatMap_range]
  refine List.flatMap_congr fun t _ => ?_
  rw [argSlots_map _ _ (fun _ _ => List.length_map _)]
  simp [List.length_flatMap]

/-- Each leaf contributes its own argument slots and each internal join contributes the
slots of the operator. The fallback code is unused on a nonempty family. -/
theorem length_argSlots_balancedCode (n : ℕ) (op unit : List (Op × List ℕ) × List ℕ)
    {leaves : List (List (Op × List ℕ) × List ℕ)} (hl : leaves ≠ []) :
    (argSlots (balancedCode n op unit leaves).1).length =
      (leaves.map fun c => (argSlots c.1).length).sum +
        (leaves.length - 1) * (argSlots op.1).length := by
  -- Count a spare operator at the root so that the count is additive at each join.
  let w := (argSlots op.1).length
  have h : (argSlots (balancedCode n op unit leaves).1).length + w =
      (leaves.map fun c => (argSlots c.1).length).sum + leaves.length * w := by
    rw [balancedCode_eq_balancedFold]
    refine List.balancedFold_induction (f := _root_.id)
      (op := fun c d => compCode n op (appendCode n c d)) (e := unit)
      (p := fun l (c : List (Op × List ℕ) × List ℕ) => l ≠ [] →
        (argSlots c.1).length + w = (l.map fun a => (argSlots a.1).length).sum + l.length * w)
      (fun h => (h rfl).elim) (fun c _ => by simp) ?_ leaves hl
    intro l r c d h₁ h₂ hc hd _
    simp only [argSlots_compCode, argSlots_appendCode, List.length_append, List.length_map,
      List.map_append, List.sum_append, Nat.add_mul]
    have := hc h₁
    have := hd h₂
    omega
  apply Nat.add_right_cancel (m := w)
  rw [h, Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (List.length_pos_iff.mpr hl)]

end Cslib.Circuits.Circuit
