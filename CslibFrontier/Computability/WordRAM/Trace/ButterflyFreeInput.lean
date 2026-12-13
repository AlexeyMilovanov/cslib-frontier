/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNeighbors

/-!
# Unpinned input rows of a single butterfly tensor network

One fixed network sums over input rows at the cursor-zero buckets. The local
tensors can reject malformed inputs or attach the number of hidden assignments
for each candidate. Every internal sorting row and carry copy remains forced.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.FreeInput

open Layers Neighbors

variable {h low width n : ℕ} {R : Type*} [CommSemiring R]

/-- Input row word on the local outgoing port. -/
def input (out : Neighbors.Slot h low width n → Bool) (o : Offset low) (b : Fin width) : Bool :=
  out (.inl (0, o, b))

/-- The tensor reads its own input guess, applies its local input weight and checks
the computation and the boundary word against its physical return port. -/
noncomputable def factor (p : Schedule h low width n)
    (start : Lane h → (Offset low → BitString width) → R) (finish : Weight h low width R)
    (l : Lane h) (out inc : Neighbors.Slot h low width n → Bool) : R :=
  start l (input out) * Neighbors.factor p (fun _ => input out) finish l out inc

private theorem pin (p : Schedule h low width n)
    (x : Lane h → Offset low → BitString width) (finish : Weight h low width R) (l : Lane h)
    (out inc : Neighbors.Slot h low width n → Bool) :
    Neighbors.factor p x finish l out inc =
      if x l = input out then Neighbors.factor p (fun _ => input out) finish l out inc else 0 := by
  classical
  by_cases equal : x l = input out
  · simp only [equal, ite_true, Neighbors.factor, Neighbors.checks, Layers.Checks]
    congr 1
  · have bad : ¬ Neighbors.checks p x l out inc := by
      intro ok
      exact equal (funext fun o => funext fun b => ((ok.1.1 o b)).symm)
    rw [ite_eq_right equal, Neighbors.factor, ite_eq_right bad]

/-- Each bucket guesses its hidden witnesses internally, emits their encoded rows and
retains their multiplicity. Distinct witnesses may emit the same row words. -/
noncomputable def localFactor {A : Lane h → Type*} [∀ l, Fintype (A l)]
    (p : Schedule h low width n) (encode : ∀ l, A l → Offset low → BitString width)
    (weight : ∀ l, A l → R) (finish : Weight h low width R)
    (l : Lane h) (out inc : Neighbors.Slot h low width n → Bool) : R :=
  ∑ a, weight l a * Neighbors.factor p (fun _ => encode l a) finish l out inc

open Classical in
/-- When the outgoing layer-zero row recovers its local witness, summation can be
replaced by one deterministic candidate and its exact row check. -/
theorem localFactor_readback {A : Lane h → Type*} [∀ l, Fintype (A l)]
    (p : Schedule h low width n) (encode : ∀ l, A l → Offset low → BitString width)
    (weight : ∀ l, A l → R) (finish : Weight h low width R)
    (l : Lane h) (out inc : Neighbors.Slot h low width n → Bool)
    (read : (Offset low → BitString width) → A l)
    (read_encode : ∀ a, read (encode l a) = a) :
    let a := read (input out)
    localFactor p encode weight finish l out inc =
      if encode l a = input out then
        weight l a * Neighbors.factor p (fun _ => input out) finish l out inc
      else 0 := by
  intro a
  rw [localFactor, Finset.sum_eq_single a]
  · rw [pin]
    split <;> simp
  · intro x _ different
    rw [pin, ite_eq_right, mul_zero]
    intro eq
    exact different ((read_encode x).symm.trans (congrArg read eq))
  · simp

/-- The closed physical network with those local hidden witnesses expands to the exact
sum of pinned contractions, including the product of their local multiplicities. -/
theorem contraction_local {A : Lane h → Type*} [∀ l, Fintype (A l)] (hh : 0 < h)
    (p : Schedule h low width n) (encode : ∀ l, A l → Offset low → BitString width)
    (weight : ∀ l, A l → R) (finish : Weight h low width R) :
    (Butterfly.network (Neighbors.mask p) (fun _ _ => true)
      (localFactor p encode weight finish)).contraction =
      ∑ a : ∀ l, A l, (∏ l, weight l (a l)) *
        (Butterfly.network (Neighbors.mask p) (fun _ _ => true)
          (Neighbors.factor p (fun l => encode l (a l)) finish)).contraction := by
  classical
  let occ (_ : Lane h) (_ : Neighbors.Slot h low width n) := true
  let : Fintype (BucketBits occ) := Fintype.ofFinite _
  rw [contraction_network (R := R) hh (Neighbors.mask p) occ]
  simp only [localFactor, Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [contraction_network (R := R) hh (Neighbors.mask p) occ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [Finset.prod_mul_distrib]
  rfl

/-- One unrestricted physical contraction sums the weighted deterministic computations
over all locally guessed rows. It never chooses the input outside the network. -/
theorem contraction {h low width n : ℕ} (hh : 0 < h) (p : Schedule h low width n)
    (start : Lane h → (Offset low → BitString width) → R) (finish : Weight h low width R) :
    (Butterfly.network (Neighbors.mask p) (fun _ _ => true) (factor p start finish)).contraction =
      ∑ x : Lane h → Offset low → BitString width, (∏ l, start l (x l)) *
        ∏ l, finish l (rows p x (Fin.last n) l)
          (if 0 < l.val then some (rows p x (Fin.last n) (previous l) (last low)) else none) := by
  let enc : ∀ _ : Lane h, (Offset low → BitString width) → Offset low → BitString width :=
    fun _ => id
  have eq : factor p start finish = localFactor p enc start finish := by
    funext l out inc
    simpa [factor, enc] using
      (localFactor_readback p enc start finish l out inc id (fun _ => rfl)).symm
  rw [eq, contraction_local hh]
  simp only [enc, id_eq, Neighbors.contraction p hh]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.FreeInput
