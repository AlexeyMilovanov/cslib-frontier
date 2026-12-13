/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyGrouping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Repeating the base six-party equations with demand padding

The two demand equalities hold exactly when their padded copies agree at every
slice. Expanding the repeated base equations, then sorting the terms by total
payload, gives the finite sum of physical grouped contractions. Both layouts
can be used for each width term independently. Widths with no compatible
selector sequence contribute zero.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  “Conversion of a fixed motif” (24 November 2026, `compressor.tex`, lines 102–122).
  Here the base equations are inputs and we allow an entire box of payload widths.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

variable {R : Type*}

open scoped Classical in
/-- The old two-wire tensor on its four exterior half-wire fields. -/
@[expose] noncomputable def demandKernel [One R] [Zero R] (width : Demand → ℕ)
    (x : TargetFields width) : R :=
  if (x .a : BitString (width .ab)) = x .b ∧
      (x .c : BitString (width .cd)) = x .d then 1 else 0

/-- Two strings agree exactly when all equal-width slices of their zero padding agree. -/
theorem zeroExtend_slices_eq_iff {u a b : ℕ} (h : a ≤ ∑ _i : Fin u, b) {x y : BitString a} :
    (∀ i, sliceFields (fun _ : Fin u => b) (BitString.zeroExtend x) i =
      sliceFields (fun _ : Fin u => b) (BitString.zeroExtend y) i) ↔ x = y := by
  rw [← funext_iff, Equiv.apply_eq_iff_eq, (BitString.zeroExtend_injective h).eq_iff]

/-- Padding and slicing the same demand wire identically at its two endpoints preserves its
entire equality tensor, including the case of zero-width fields. -/
theorem demandKernel_slices [CommMonoidWithZero R] {u : ℕ} (old base : Demand → ℕ)
    (x : TargetFields old) (fits : ∀ d, old d ≤ u * base d) :
    (∏ i : Fin u, demandKernel (R := R) base (fun v => targetSlices (u := u) old base x v i)) =
      demandKernel old x := by
  classical
  have hs (d : Demand) (a b : BitString (old d)) :
      (∀ i, sliceFields (fun _ : Fin u => base d) (BitString.zeroExtend a) i =
        sliceFields (fun _ : Fin u => base d) (BitString.zeroExtend b) i) ↔ a = b :=
    zeroExtend_slices_eq_iff (by simpa using fits d)
  unfold demandKernel
  rw [Fintype.prod_boole]
  congr 1
  exact propext (forall_and.trans ((hs .ab (x .a) (x .b)).and (hs .cd (x .c) (x .d))))

variable [CommSemiring R]
variable {N u s D : ℕ}

variable {E : Type*}

/-- The bounded rectangular outer description of one total payload vector. -/
abbrev PayloadVector (u D : ℕ) := Supply → Fin (u * D + 1)

/-- Reindex a list of base terms and its shared wire strings by the total payload on
each wire. This includes zero-width wires and payloads reached by several lists. -/
@[expose] def groupSequenceFields (width : Fin N → E → ℕ) (hD : ∀ k e, width k e ≤ D) :
    (Fin u → (Σ k : Fin N, (e : E) → BitString (width k e))) ≃
      (Σ v : E → Fin (u * D + 1), SequenceFields (u := u) width (fun e => (v e).val)) :=
  let code (seq : Fin u → Fin N) (e : E) : Fin (u * D + 1) :=
    ⟨payloadWidth width seq e, Nat.lt_succ_of_le (by
      calc
        (∑ i : Fin u, width (seq i) e) ≤ ∑ _i : Fin u, D :=
          Finset.sum_le_sum fun i _ => hD (seq i) e
        _ = u * D := by simp)⟩
  { toFun := fun x => ⟨code (fun i => (x i).1), ⟨fun i => (x i).1, rfl⟩, fun e i => (x i).2 e⟩
    invFun := fun ⟨_, ⟨seq, _⟩, fields⟩ i => ⟨seq i, fun e => fields e i⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨v, ⟨seq, hv⟩, fields⟩
      have he : code seq = v := funext fun e => Fin.ext (congrFun hv e)
      subst v
      rfl }

open scoped Classical in
/-- Expanding the supplied fixed base equations gives exactly the physical grouped
contractions, summed over bounded total payloads. The equation is over the same semiring
as the base tables, and each width term may use either of the actual absorption layouts.
The premise is the one-copy entry equation, with no repeated or compressed network assumed. -/
theorem demandKernel_eq_grouped_absorption (old base : Demand → ℕ)
    (x : TargetFields old) (fits : ∀ d, old d ≤ u * base d)
    (width : Fin N → Supply → ℕ) (hD : ∀ k e, width k e ≤ D) (hN : N ≤ 2 ^ s)
    (scalar : EntryIndex width base → R) (layout : PayloadVector u D → Bool)
    (baseEquation : ∀ y : TargetFields base,
      demandKernel base y = ∑ k : Fin N, contract (width k)
        (fun v source => scalar ⟨k, v, source, y v⟩)) :
    demandKernel old x = ∑ v : PayloadVector u D,
      absorb (layout v) (fun e => u * s + (v e).val)
        (packedLocalMap (s := s) width base (fun e => (v e).val) scalar
          (targetSlices (u := u) old base x)) := by
  classical
  let output := targetSlices (u := u) old base x
  let baseTerm (i : Fin u) (a : Σ k : Fin N, (e : Supply) → BitString (width k e)) :=
    ∏ v : Party, scalar ⟨a.1, v, fun e => a.2 e.val, output v i⟩
  have baseLaw (i : Fin u) : demandKernel base (fun v => output v i) = ∑ a, baseTerm i a := by
    rw [baseEquation, Fintype.sum_sigma]
    rfl
  calc
    _ = ∏ i : Fin u, ∑ a, baseTerm i a := by
      rw [← demandKernel_slices old base x fits]
      exact Finset.prod_congr rfl fun i _ => baseLaw i
    _ = ∑ y : Fin u → (Σ k : Fin N, (e : Supply) → BitString (width k e)),
        ∏ i, baseTerm i (y i) := Fintype.prod_sum _
    _ = _ := by
      rw [← (groupSequenceFields (u := u) width hD).symm.sum_comp]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [absorb_selectors (layout v) width base _ hN]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_comm

end Cslib.Circuits.Frontier.SixPartyLayout

end
