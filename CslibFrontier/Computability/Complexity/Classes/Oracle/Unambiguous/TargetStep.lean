/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Parameters
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Groups
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Window
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.LastBlock
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game

/-!
# Removing the last quantifier of the target

In every live row exactly one child has the value that settles its gate. Erasing
this child reverses that value. Alternation makes a discarded row neutral at
the next gate, so the surviving rows form a smaller instance of the same target.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset HiddenValues BitString

/-- Read an encoded matrix as a Boolean oracle, returning `false` outside the encoding. -/
@[expose] noncomputable def writeMatrix {P : Type*} (f : P → List Bool) (x : P → Bool) :
    List Bool → Bool :=
  Function.extend f x fun _ => false

@[simp] theorem writeMatrix_apply {P : Type*} {f : P → List Bool} (hf : Function.Injective f)
    (x : P → Bool) (p : P) : writeMatrix f x (f p) = x p :=
  hf.extend_apply x _ p

open Classical in
/-- Single-mark matrix bits: entry `(i, y)` is `true` iff row `i` is not erased and `X i = y`. -/
@[expose] noncomputable def matrixBits {A : Type*} {W : A → Type*} (X : ∀ a, W a)
    (D : Finset A) (p : Σ a, W a) : Bool :=
  decide (p.1 ∉ D ∧ X p.1 = p.2)

private theorem length_lengths (k b) : (lengths k b).length = k + 1 := by
  simp [lengths, widths]

/-- Number of bits preceding the current last block. -/
@[expose] noncomputable def before : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (lengths k b).sum

theorem before_add (k b) : before k b + 4 ^ k * b = (lengths k b).sum := by
  cases k with
  | zero => simp [before]
  | succ k => rw [lengths_succ, List.sum_append, List.sum_singleton]; rfl

theorem before_gap (k l) : before k (2 * l) + 2 * l ≤ 4 ^ k * (2 * l) := by
  cases k with
  | zero => simp [before]
  | succ k => exact le_trans (Nat.add_le_add_left (by omega) _) (widths_sum_bounds k (2 * l)).2

/-- A set `S` of available leaves. Only a selected leaf of `S` can settle the last gate. -/
@[expose] def masked (k b : ℕ) (S : Finset (List Bool)) (y : List Bool → Bool) : Prop :=
  Alternation false (lengths k b) fun w => ((w ∈ S ∧ y w = true) ↔ lastGate false k = true)

variable {k b : ℕ} {S : Finset (List Bool)}

private theorem drop_last (k b : ℕ) (P : List Bool → Prop)
    (U : Finset (Rows (lengths k b).sum)) (y : List Bool → Bool)
    (h : ∀ i : Rows (lengths k b).sum,
      (∃ z : List Bool, z.length = 4 ^ (k + 1) * b ∧
        (P (i.val ++ z) ↔ lastGate false (k + 1) = true)) ↔ i ∉ U.filter fun i => y i.val) :
    Alternation false (lengths (k + 1) b) P ↔ masked k b (U.image Subtype.val) y := by
  rw [lengths_succ, alternation_snoc, length_lengths]
  refine alternation_congr_of_length fun w hw => ?_
  let i : Rows (lengths k b).sum := ⟨w, mem_wordsOfLength.mpr hw⟩
  have he : w ∈ U.image Subtype.val ↔ i ∈ U :=
    ⟨fun h => by
      obtain ⟨j, hj, hjw⟩ := mem_image.mp h
      exact (show j = i from Subtype.ext hjw) ▸ hj,
      fun hi => mem_image.mpr ⟨i, hi, rfl⟩⟩
  rw [h i, he, mem_filter, lastGate_succ, Bool.not_eq_true']
  change (¬(i ∈ U ∧ y w = true) ↔ _) ↔ _
  cases lastGate false k <;> simp

/-- A single-exception restriction of the surviving leaves removes a target block. -/
theorem masked_step (k b : ℕ) (S : Finset (List Bool))
    (X : ∀ i : Rows (lengths k b).sum, Columns S (4 ^ (k + 1) * b) i)
    (U : Finset (Rows (lengths k b).sum)) (y : List Bool → Bool) :
    masked (k + 1) b S (writeMatrix (layout S (lengths k b).sum (4 ^ (k + 1) * b))
      (matrixBits X (U.filter fun i => y i.val))) ↔
      masked k b (U.image Subtype.val) y := by
  apply drop_last k b
  intro i
  let c := 4 ^ (k + 1) * b
  let D := U.filter fun i => y i.val
  let f := layout S (lengths k b).sum c
  have he (z : Columns S c i) :
      writeMatrix f (matrixBits X D) (i.val ++ z.val) = true ↔ i ∉ D ∧ X i = z := by
    change writeMatrix f _ (f ⟨i, z⟩) = _ ↔ _
    rw [writeMatrix_apply (layout_injective _ _ _)]
    simp [matrixBits]
  have elim (P Q : Prop) : ((P ↔ Q) ↔ Q) ↔ P := by tauto
  simp only [elim]
  constructor
  · rintro ⟨z, hz, hz'⟩
    have hc : z ∈ children S i.val c := mem_filter.mpr ⟨mem_wordsOfLength.mpr hz, hz'.1⟩
    exact ((he ⟨z, hc⟩).mp hz'.2).1
  intro hi
  exact ⟨(X i).val, mem_wordsOfLength.mp (mem_filter.mp (X i).property).1,
    (mem_filter.mp (X i).property).2, (he (X i)).mpr ⟨hi, rfl⟩⟩

/-- At the bottom block the matrix is realized by the free part of the password oracle. -/
theorem stage_target (B : ℕ → Block) (k b : ℕ) {n u : ℕ} (hn : (lengths (k + 1) b).sum + 1 = n)
    (X : Choices (fun i : Rows (lengths k b).sum =>
      Columns (wordsOfLength ((lengths k b).sum + 4 ^ (k + 1) * b)) (4 ^ (k + 1) * b) i) n u)
    (U : Finset (Rows (lengths k b).sum)) (y : List Bool → Bool)
    (x : List Bool) (hx : x.length = b) :
    x ∈ target (oracle (stage B (layout (wordsOfLength ((lengths k b).sum + 4 ^ (k + 1) * b))
      (lengths k b).sum (4 ^ (k + 1) * b)) (lastGate false (k + 1)) X
      (U.filter fun i => y i.val))) (k + 1) ↔ masked k b (U.image Subtype.val) y := by
  unfold target
  rw [Set.mem_ofPred, hx]
  apply drop_last k b
  intro i
  let c := 4 ^ (k + 1) * b
  let S := wordsOfLength ((lengths k b).sum + c)
  let f := layout S (lengths k b).sum c
  let D := U.filter fun i => y i.val
  let q := lastGate false (k + 1)
  have he (z : Columns S c i) :
      (false :: (i.val ++ z.val) ∈ oracle (stage B f q X D) ↔ q = true) ↔
        i ∉ D ∧ X (.inl i) = z := by
    change (false :: f ⟨i, z⟩ ∈ _ ↔ _) ↔ _
    have hl : (f ⟨i, z⟩).length + 1 = n := by
      rw [lengths_succ, List.sum_append, List.sum_singleton] at hn
      rw [length_layout]
      exact hn
    rw [stage_row _ _ _ (layout_injective _ _ _) _ _ _ hl]
    tauto
  constructor
  · rintro ⟨z, hz, hp⟩
    have hc : z ∈ children S i.val c := mem_filter.mpr ⟨mem_wordsOfLength.mpr hz,
      mem_wordsOfLength.mpr (by rw [List.length_append, mem_wordsOfLength.mp i.property, hz])⟩
    exact ((he ⟨z, hc⟩).mp hp).1
  intro hi
  let z : Columns S c i := X (.inl i)
  exact ⟨z.val, mem_wordsOfLength.mp (mem_filter.mp z.property).1, (he z).mpr ⟨hi, rfl⟩⟩

end Cslib.Complexity.PasswordOracle
