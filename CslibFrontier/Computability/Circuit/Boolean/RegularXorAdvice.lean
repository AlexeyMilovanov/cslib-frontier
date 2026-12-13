/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RegularSyndrome
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.InnerSize
import Mathlib.Tactic.Linarith

/-!
# Advice and circuit selection for regular XOR sums

After seeing the lists, fix a family of circuits with ordinary inputs and advice inputs.
After seeing the independent matrix and the shift, choose a circuit and an arbitrary advice
string. The string is fixed while the ordinary input ranges over both sides of the promise.

A circuit of size `s` has at most `s + 1` supporting inputs, even with unrestricted sharing.
Thus its advice selects at most `2^(s+1)` tests, regardless of the length or computational
cost of the advice. Applying the regular XOR discrepancy estimate gives a tradeoff between
gate count and the bits needed to select the circuit. This is an original counting argument.

## Main results

* `Cslib.Code.exists_small_exceptional_set_regularXor_advice` bounds the sum of the gate
  count and selection bits from below by `40 ⌊log₂ m⌋ m⁴` outside a small exceptional set.
  The family must be fixed before the matrix. Allowing every circuit of a given size
  incurs the usual logarithmic description cost per gate.
-/

public section

open Finset

namespace Cslib.Code

open Circuits

/-- Hardwiring arbitrary advice into a fixed full binary circuit with one output yields
at most `2^(1 + C.size)` distinct functions, for any advice length. -/
private theorem card_image_eval_append_le {n a : ℕ}
    (C : Circuit (fullSignature 2 Bool) (n + a) 1) :
    #(univ.image fun w : Fin a → Bool => fun x : Fin n → Bool =>
      C.eval fullInterpretation (Fin.append x w) 0) ≤ 2 ^ (1 + C.size) := by
  let read := fun (t : C.inputSupport → Bool) (j : Fin a) =>
    if h : Fin.natAdd n j ∈ C.inputSupport then t ⟨_, h⟩ else false
  let run := fun (w : Fin a → Bool) (x : Fin n → Bool) =>
    C.eval fullInterpretation (Fin.append x w) 0
  have sub : univ.image run ⊆ univ.image (run ∘ read) := by
    intro f hf
    obtain ⟨w, _, rfl⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨fun i => Fin.append (fun _ : Fin n => false) w i.val, mem_univ _, ?_⟩
    funext x
    simp only [Function.comp_apply, run]
    refine congrFun (C.dependsOn_eval fullInterpretation ?_) 0
    intro i hi
    cases i using Fin.addCases with
    | left j => simp
    | right j =>
      simp only [Fin.append_right, read, dite_eq_left (show _ ∈ C.inputSupport from hi)]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  apply Nat.pow_le_pow_right (by decide)
  simpa using C.card_inputSupport_le_size C.fanInAtMost_fullSignature

/-- Outside a fraction at most `2⁻ⁿ` of list and matrix pairs, any separator from a family of
at most `2^k` full binary circuits needs at least `40 ⌊log₂ m⌋ m⁴ - k` gates. The family can
depend on all lists. The circuit, advice and shift can depend on the matrix as well. -/
theorem exists_small_exceptional_set_regularXor_advice {m n b a k : ℕ}
    (hm : 2 ^ 16 ≤ m) (hn : n ^ 2 ≤ m ^ 3) (hb : 2048 * m ^ 2 ≤ b)
    (family : (Fin m → Fin b → Fin n → Bool) → Finset (Circuit (fullSignature 2 Bool) (n + a) 1))
    (hk : ∀ g, #(family g) ≤ 2 ^ k) :
    ∃ bad : Finset ((Fin m → Fin b → Fin n → Bool) × Matrix (Fin n) (Fin m × Fin b) Bool),
      (bad.dens : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      ∀ p ∉ bad, ∀ z : Fin n → Bool, ∀ C ∈ family p.1, ∀ w : Fin a → Bool,
        (∀ u ∈ regularXorSums p.1 p.2, C.eval fullInterpretation (Fin.append u w) 0 = true) →
        (∀ v ∈ regularXorSums p.1 p.2, C.eval fullInterpretation (Fin.append (v + z) w) 0 = false) →
        40 * Nat.log 2 m * m ^ 4 ≤ k + C.size := by
  classical
  let L := 40 * Nat.log 2 m * m ^ 4
  let small := fun g => (family g).filter fun C => k + C.size < L
  let tests := fun g => (small g).biUnion fun C =>
    univ.image fun w : Fin a → Bool => fun x : Fin n → Bool =>
      C.eval fullInterpretation (Fin.append x w) 0
  have count (g) : #(tests g) ≤ 2 ^ L := by
    by_cases h : k ≤ L
    · refine (card_biUnion_le_card_mul _ _ (2 ^ (L - k)) ?_).trans ?_
      · intro C hC
        have := (mem_filter.mp hC).2
        exact (card_image_eval_append_le C).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · refine (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (hk g))).trans ?_
        rw [← pow_add, Nat.add_sub_of_le h]
    · have hempty : small g = ∅ := by
        ext C
        simp only [small, mem_filter, notMem_empty, iff_false]
        omega
      simp [tests, hempty]
  obtain ⟨bad, hdens, good⟩ :=
    exists_small_exceptional_set_regularXor_tests hm hn hb tests count
  refine ⟨bad, hdens, ?_⟩
  intro p hp z C hC w hyes hno
  by_contra! h
  let f := fun u => C.eval fullInterpretation (Fin.append u w) 0
  have hf : f ∈ tests p.1 :=
    mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hC, h⟩, mem_image_of_mem _ (mem_univ w)⟩
  exact not_separates_regularXor_of_discrepancy (by omega) (by nlinarith)
    (f := f) (g := p.1) (H := p.2) (g' := p.1) (H' := p.2) (z := z)
    (good p hp f hf 0) (good p hp f hf z) hyes hno

end Cslib.Code
