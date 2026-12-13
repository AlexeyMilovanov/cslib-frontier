/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshSelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireCoverEntries

/-!
# Repetition and padding on a port graph

The old demand fields may have distinct widths on every tie, including ties returning to
the same port. Each end is padded and sliced independently. A fixed table identity on the
base demands then gives a sum of physical port contractions indexed by total arc payload.

## Main results

* `wireKernel_slices` preserves the equality kernel under slicing.
* `wireKernel_eq_grouped_ports` realizes the padded kernel by grouped port contractions.
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset PartyTensor Circuits.Frontier.SixPartyLayout

variable {V D T : Type} {K : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [Fintype T] [CommSemiring K] {u N s B : ℕ}

/-- Pad each exterior half-wire and extract the indicated base copy. -/
def demandSlice (src dst : T → V) (old base : T → ℕ)
    (x : (v : V) → WireEnds src dst old v)
    (i : Fin u) (v : V) : WireEnds src dst base v :=
  fun a j => sliceFields (fun _ : Fin u => base a) (BitString.zeroExtend (x v a j)) i

omit [Fintype V] [DecidableEq V] in
/-- The product of the sliced demand kernels is exactly the original equality tensor. -/
theorem wireKernel_slices (src dst : T → V) (old base : T → ℕ)
    (fits : ∀ a, old a ≤ ∑ _ : Fin u, base a) (x : (v : V) → WireEnds src dst old v) :
    (∏ i, wireKernel (K := K) src dst base (demandSlice (u := u) src dst old base x i)) =
      wireKernel src dst old x := by
  classical
  unfold wireKernel
  rw [prod_comm]
  apply prod_congr rfl
  intro a _
  unfold demandSlice
  rw [Fintype.prod_boole]
  simp only [zeroExtend_slices_eq_iff (fits a)]

open scoped Classical in
/-- Repeat the local table equations and regroup by the announced arc widths. Every
occurrence uses the same fixed tables, with both selector verification and demand padding
implemented on the physical port inputs. -/
theorem wireKernel_eq_grouped_ports (G : RotationMap V D) (conn : G.toSimpleGraph.Connected)
    (i₀ : D) (src dst : T → V) (old base : T → ℕ)
    (fits : ∀ a, old a ≤ ∑ _ : Fin u, base a) (x : (v : V) → WireEnds src dst old v)
    (w : Fin N → V × D → ℕ) (hB : ∀ k e, w k e ≤ B) (hN : N ≤ 2 ^ s)
    (L : (k : Fin N) → (v : V) → WireEnds src dst base v →
      ((e : G.PortArcs v) → BitString (w k e.val)) → K)
    (law : ∀ y, wireKernel src dst base y = ∑ k, ∑ z : (e : V × D) → BitString (w k e),
      ∏ v, L k v (y v) (fun e => z e.val)) :
    wireKernel src dst old x = ∑ p : V × D → Fin (u * B + 1),
      ∑ z : (e : V × D) → BitString (u * s + (p e).val),
        ∏ v, G.portMap (s := s) i₀ w (fun e => (p e).val)
          (fun i k v => L k v (demandSlice (u := u) src dst old base x i v))
            v (fun e => z e.val) := by
  classical
  let output := demandSlice (u := u) src dst old base x
  let term (i : Fin u) (a : Σ k : Fin N, (e : V × D) → BitString (w k e)) :=
    ∏ v, L a.1 v (output i v) (fun e => a.2 e.val)
  have baseLaw (i : Fin u) : wireKernel src dst base (output i) = ∑ a, term i a := by
    rw [law, Fintype.sum_sigma]
  calc
    _ = ∏ i : Fin u, ∑ a, term i a := by
      rw [← wireKernel_slices src dst old base fits x]
      exact prod_congr rfl fun i _ => baseLaw i
    _ = ∑ y : Fin u → (Σ k : Fin N, (e : V × D) → BitString (w k e)),
        ∏ i, term i (y i) := Fintype.prod_sum _
    _ = ∑ g : Σ p : V × D → Fin (u * B + 1), SequenceFields (u := u) w (fun e => (p e).val),
        ∏ v, ∏ i, L (g.2.1.val i) v (output i v) (fun e => g.2.2 e.val i) := by
      apply Fintype.sum_equiv (groupSequenceFields w hB)
      intro _
      exact prod_comm
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun p _ => ?_
      exact (G.contract_portMap conn i₀ w (fun e => (p e).val) hN
        (fun i k v => L k v (output i v))).symm

end Cslib.RotationMap
