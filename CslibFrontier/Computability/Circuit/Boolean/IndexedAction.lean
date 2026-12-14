/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Foundations.Data.BitString
public import Mathlib.InformationTheory.Hamming
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Minterms
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis

/-!
# Repairing words produced by an indexed Boolean action

The same action circuit serves every output address. At each address it can either halt and
return a bit, or invoke an arbitrary continuation that has access to its action at that address.
For example, the continuation could read a fixed seed and query further actions on the evolving
transcript. We measure only the De Morgan gates of the action circuit.

The repair cost depends on the width of the address, independently of the remaining query
width. Test the addresses that must change to zero separately from those that must change to
one. At a marked address, force an immediate halt. Returning zero needs just one literal to
separate the halt query from the payload query. Unmarked addresses retain the entire action,
including all answers that the continuation might request.

## Main definitions

* `Cslib.Circuits.Boolean.runIndexedAction` evaluates the output word with the continuation fixed.
* `Cslib.Circuits.Boolean.indexedRepairCost` takes the cheaper lookup bound.

## Main results

* `Cslib.Circuits.Boolean.exists_runIndexedAction_eq` repairs any word for at most
  `2 * w + 2` gates per disagreement plus eight gates, or two gates per disagreement
  after table setup plus the same eight gates.

This is an original finite bound.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {ι : Type*} {w m : ℕ} (code : ι ↪ BitString w) (halt value : BitString m)
  (resume : ι → BooleanFunction m → Bool)

/-- The action at address `code i` answers queries on an `m`-bit suffix. A true halt bit
returns the payload bit immediately. Otherwise the continuation sees the whole local action. -/
@[expose] def runIndexedAction (f : BooleanFunction (w + m)) (i : ι) : Bool :=
  let act := fun z => f (Fin.append (code i) z)
  if act halt then act value else resume i act

/-- Gate budget to repair `d` answers at `w`-bit addresses. Direct comparisons are
cheaper for sparse repairs. Otherwise the zero and one tests share both lookup tables. -/
@[expose] def indexedRepairCost (w d : ℕ) : ℕ :=
  let p := w / 2
  let q := w - p
  min (d * (2 * w + 2)) ((4 * 2 ^ p - 3) + (4 * 2 ^ q - 3) + d * 2) + 8

/-- Paying for more disagreeing addresses cannot lower the repair budget. -/
theorem indexedRepairCost_mono (w : ℕ) : Monotone (indexedRepairCost w) := by
  intro a b hab
  dsimp only [indexedRepairCost]
  exact Nat.add_le_add_right (min_le_min (Nat.mul_le_mul_right _ hab)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _)) _

/-- Choose a setup and a single-address test. After building two tables of half-address
matches, one conjunction tests both halves. An unshared test needs no setup. -/
private theorem exists_matcher (d p q : ℕ) (hp : p = w / 2) (hq : q = w - p) :
    ∃ (T : Set (BooleanFunction (w + m))) (a b : ℕ) (hit : ι → BooleanFunction (w + m)),
      Synthesis interpretation (inputs _) T a ∧
      (∀ i, Synthesis interpretation (inputs _ ∪ T) {hit i} b) ∧
      (∀ i j (z : BitString m), hit i (Fin.append (code j) z) = true ↔ j = i) ∧
      a + d * (b + 1) + 8 = indexedRepairCost w d := by
  have hw : w = p + q := by omega
  dsimp only [indexedRepairCost]
  rw [← hp, ← hq]
  rcases le_total (d * (2 * w + 2))
      ((4 * 2 ^ p - 3) + (4 * 2 ^ q - 3) + d * 2) with hd | hs
  · refine ⟨∅, 0, 2 * w + 1, fun i x => decide ((fun j => x (Fin.castAdd m j)) = code i),
      Synthesis.of_subset (Set.empty_subset _), fun i => ?_, fun i j z => ?_, ?_⟩
    · exact (synthesis_minterm (Fin.castAdd m) (code i)).mono Set.subset_union_left .rfl le_rfl
    · simp
    · rw [min_eq_left hd, zero_add]
  rw [min_eq_right hs]
  subst w
  let eqBits {k : ℕ} (u : Fin k → Fin (p + q)) (b : BitString k)
      (x : BitString (p + q + m)) := decide ((fun j => x (Fin.castAdd m (u j))) = b)
  have table {k : ℕ} (u : Fin k → Fin (p + q)) :
      Synthesis interpretation (inputs (p + q + m)) (Set.range (eqBits u))
        (4 * 2 ^ k - 3) :=
    synthesis_mintermCircuit _ (fun x i => x (Fin.castAdd m (u i)))
      (fun i => ⟨Fin.castAdd m (u i), rfl⟩)
  let left : Fin p → Fin (p + q) := Fin.castAdd q
  let right : Fin q → Fin (p + q) := Fin.natAdd p
  let hit := fun (i : ι) (x : BitString (p + q + m)) =>
    eqBits left (code i ∘ left) x && eqBits right (code i ∘ right) x
  refine ⟨_, _, 1, hit, (table left).union (table right), fun i => ?_, fun i j z => ?_, rfl⟩
  · refine Synthesis.and (f := eqBits left (code i ∘ left)) (g := eqBits right (code i ∘ right))
      (a := 0) (b := 0) (.of_mem ?_) (.of_mem ?_)
    · exact Or.inr (Or.inl ⟨code i ∘ left, rfl⟩)
    · exact Or.inr (Or.inr ⟨code i ∘ right, rfl⟩)
  · simp only [hit, eqBits, Fin.append_left, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨hl, hr⟩ => code.injective ?_, ?_⟩
    · exact funext fun k => Fin.addCases (fun a => congrFun hl a) (fun a => congrFun hr a) k
    · rintro rfl
      exact ⟨rfl, rfl⟩

/-- Share the table setup between the two disjoint sets of addresses. -/
private theorem exists_tests [DecidableEq ι] (s t : Finset ι) :
    ∃ neg pos : BooleanFunction (w + m),
      (∀ i (z : BitString m), neg (Fin.append (code i) z) = decide (i ∈ s)) ∧
      (∀ i (z : BitString m), pos (Fin.append (code i) z) = decide (i ∈ t)) ∧
      ∃ k, Synthesis interpretation (inputs _) ({neg} ∪ {pos}) k ∧
        k + 6 = indexedRepairCost w (#s + #t) := by
  obtain ⟨T, a, b, hit, setup, one, spec, h⟩ :=
    exists_matcher (m := m) code (#s + #t) _ _ rfl rfl
  have test (u : Finset ι) : ∃ f : BooleanFunction (w + m),
      (∀ i (z : BitString m), f (Fin.append (code i) z) = decide (i ∈ u)) ∧
      Synthesis interpretation (inputs _ ∪ T) {f} (#u * (b + 1) + 1) := by
    obtain ⟨f, hf, cost⟩ := Synthesis.exists_exists_mem u hit (le_refl #u) (fun i _ => one i)
    refine ⟨f, fun i z => Bool.eq_iff_iff.mpr ?_, cost⟩
    simp [hf, spec]
  obtain ⟨neg, hn, cn⟩ := test s
  obtain ⟨pos, hp, cp⟩ := test t
  refine ⟨neg, pos, hn, hp, _, setup.trans (cn.union cp), ?_⟩
  rw [Nat.add_mul] at h
  omega

private theorem exists_haltLiteral (hne : halt ≠ value) :
    ∃ lit : BooleanFunction (w + m),
      (∀ x : BitString w, lit (Fin.append x halt) = true ∧ lit (Fin.append x value) = false) ∧
      Synthesis interpretation (inputs _) {lit} 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hin : (fun x : BitString (w + m) => x (Fin.natAdd w k)) ∈ inputs (w + m) :=
    ⟨Fin.natAdd w k, rfl⟩
  exact ⟨_, fun x => by simp [Ne.symm hk], Synthesis.literal hin (halt k)⟩

variable [Fintype ι]

/-- Any target word can be produced by changing the action at the disagreeing addresses.
The cost counts the original circuit once, even for an adaptive continuation. -/
theorem exists_runIndexedAction_eq (hne : halt ≠ value) (f : BooleanFunction (w + m))
    (y : ι → Bool) :
    ∃ g : BooleanFunction (w + m), runIndexedAction code halt value resume g = y ∧
      complexity interpretation (single g) ≤ complexity interpretation (single f) +
        indexedRepairCost w (hammingDist (runIndexedAction code halt value resume f) y) := by
  classical
  let E := univ.filter fun i => runIndexedAction code halt value resume f i ≠ y i
  obtain ⟨neg, pos, hn, hp, k, tests, hk⟩ := exists_tests (m := m) code
    (E.filter fun i => y i = false) (E.filter fun i => ¬ y i = false)
  obtain ⟨lit, hl, cl⟩ := exists_haltLiteral (w := w) halt value hne
  refine ⟨fun x => (neg x && lit x) || (!neg x && (f x || pos x)), ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ E
    · cases hy : y i <;> simp [runIndexedAction, hn, hp, hi, hy, (hl _).1, (hl _).2]
    · have hf : runIndexedAction code halt value resume f i = y i := by simpa [E] using hi
      simpa [runIndexedAction, hn, hp, hi] using hf
  · let W := inputs (w + m) ∪ ({neg} ∪ {pos})
    have n : Synthesis interpretation W {neg} 0 := .of_mem (by simp [W])
    have p : Synthesis interpretation W {pos} 0 := .of_mem (by simp [W])
    have l := cl.mono (show inputs (w + m) ⊆ W from Set.subset_union_left) .rfl le_rfl
    obtain ⟨c, hc, hsize⟩ :=
      exists_computes_size_eq_complexity (I := interpretation) (f := single f)
    have orig : Synthesis interpretation W {f} c.size := by
      refine (Synthesis.circuit (s := W) c (fun i x => x i)
        (fun i => Set.mem_union_left _ ⟨i, rfl⟩)).mono .rfl ?_ le_rfl
      exact Set.singleton_subset_iff.mpr ⟨0, funext (Circuit.computes_single_iff.mp hc)⟩
    have hall := tests.trans ((n.and l).or (n.not.and (orig.or p)))
    refine hall.complexity_le.trans ?_
    rw [card_filter_add_card_filter_not] at hk
    change _ ≤ complexity interpretation (single f) + indexedRepairCost w #E
    omega

-- With one address bit and one suffix bit, the two projections produce the two constant
-- words. One projection resumes on just one address and the other always resumes.
private example (f : BooleanFunction 2) (hf : complexity interpretation (single f) ≤ 0) :
    runIndexedAction (Function.Embedding.refl (BitString 1)) (fun _ : Fin 1 => false)
      (fun _ => true) (fun _ act => !act (fun _ => true)) f ≠ fun i => i 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, f = fun x => x j := by
    by_contra! h
    have : 1 ≤ complexity interpretation (single f) := one_le_complexity_single h
    omega
  intro heq
  by_cases hj : j = 0
  · subst j
    exact Bool.false_ne_true (congrFun heq (fun _ => false)).symm
  · obtain rfl : j = 1 := by omega
    exact Bool.false_ne_true (congrFun heq (fun _ => true))

end Cslib.Circuits.Boolean
