/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Truncated
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TruncatedPolyTime
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

/-!
# Tests for contraction at truncation order `ℓ`

The networks have one edge between a row and a column, with tables of `V`-coefficient lists.
With row entries `1, V` and column entries `1 + V, 2`, the contraction is `1 + 3 V`; with row
entries `1 + V, 0` and column entries `1 + V, 5`, it is `(1 + V) ^ 2 = 1 + 2 V + V ^ 2`. The
reduction contracts the networks specialized at digit points of
`A_P = (ℤ / 2 ^ P)[U] / (U ^ 2 + U + 1)` by direct summation and interpolates. At a modulus with
enough residues it returns the truncated contraction; through `DescribedNetwork.interpContract_eq`
at the irreducible trinomial `U ^ 2 + U + 1` (`Cslib.irreducible_trinomial 0`) this computes
`truncContraction`, which is not computable by itself.
-/

@[expose] public section

namespace CslibFrontierTests.TensorNetworkTruncated

open Cslib Cslib.Circuits.Frontier Cslib.Circuits.Frontier.DescribedNetwork

/-- Tables of `V`-coefficient lists, read little-endian. -/
def entry (table : List (List ℕ)) (bs : List Bool) : List ℕ :=
  table.getD (BitString.lsbValue bs) []

/-- Direct summation in `A_P` of a specialized network, at the input `(P, fl, r, G)`. -/
def direct : ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc (List (List ℕ))) → List ℕ
  | (P, fl, _, G) => sumValue SumOps.galois (specEntry entry) (P, fl) G

/-- Row entries `1, V` and column entries `1 + V, 2`: the contraction `1 + 3 V`. -/
def G₁ : DescribedNetwork (List (List ℕ)) := ⟨1, [([0], [[1], [0, 1]]), ([0], [[1, 1], [2]])]⟩

/-- Row entries `1 + V, 0` and column entries `1 + V, 5`: the contraction `1 + 2 V + V ^ 2`. -/
def G₂ : DescribedNetwork (List (List ℕ)) := ⟨1, [([0], [[1, 1], [0]]), ([0], [[1, 1], [5]])]⟩

/-! ### The reduction, computed -/

-- Three points of `A_3 = (ℤ / 8)[U] / (U ^ 2 + U + 1)` recover `1 + 3 V` at `ℓ = 2`.
example : pointCount 2 G₁ = 3 := rfl

private theorem interp_G₁ : interpContract direct [1, 1] 3 2 1 G₁ = [1, 3] := by decide +kernel

-- At `ℓ = 1` only the constant coefficient is kept.
example : interpContract direct [1, 1] 3 1 1 G₁ = [1] := by decide +kernel

-- Entries of `(1 + V) ^ 2` are cut to `ℓ = 2` coefficients (`1 + 2 V`) and reduced mod `2 ^ 1`.
example : interpContract direct [1, 1] 3 2 1 G₂ = [1, 2] := by decide +kernel

example : interpContract direct [1, 1] 1 2 1 G₂ = [1, 0] := by decide +kernel

/-! ### The truncated contraction, through correctness -/

/-- Direct summation in `A_P` is correct on every specialized network. -/
theorem direct_correct (P : ℕ) (fl : List ℕ) (r : ℕ)
    (G : DescribedNetwork (SpecDesc (List (List ℕ)))) :
    GaloisRingArith.val P fl (direct (P, fl, r, G)) =
      G.contraction fun d bs => GaloisRingArith.val P fl (specEntry entry d bs) :=
  val_sumValue_galois _ (P, fl) G

/-- The truncated contraction of `G₁` at `ℓ = 2` modulo `8` is `1 + 3 V`. -/
example : G₁.truncContraction entry 3 2 = [1, 3] := by
  have hirr : Irreducible ((GaloisRingArith.monicOf [1, 1]).map (Int.castRingHom (ZMod 2))) := by
    have h : (GaloisRingArith.monicOf [1, 1]).map (Int.castRingHom (ZMod 2)) =
        Cslib.trinomial 0 := by
      simp [GaloisRingArith.monicOf_eq_sum, Cslib.trinomial, Finset.sum_range_succ, add_assoc,
        add_comm]
    exact h ▸ Cslib.irreducible_trinomial 0
  rw [← interpContract_eq (core := direct) (r := 1) hirr G₁
    (by decide) fun k _ => direct_correct _ _ _ _]
  exact interp_G₁

/-- The truncated contraction depends only on the entries in `B_{P,ℓ}`: changing the entries by
multiples of `2 ^ P` and past `V ^ ℓ` does not change it. -/
example : G₁.truncContraction entry 1 1 =
    G₁.truncContraction (fun t bs => (entry t bs).map (· + 2)) 1 1 :=
  truncContraction_congr G₁ fun t bs i hi => by
    obtain rfl : i = 0 := by omega
    cases entry t bs <;> simp

open Turing.MultiTapeTM in
/-- `encSpecDesc` preserves the exact bitstring of the former right-nested tuple encoding. -/
example {T : Type} (encT : T ↪ List Bool) (d : SpecDesc T) :
    encSpecDesc encT d =
      encProd encT (encProd encUnary (encProd encUnary (encProd (encList encNat) (encList encNat))))
        (d.desc, d.prec, d.order, d.modulus, d.point) :=
  rfl

end CslibFrontierTests.TensorNetworkTruncated
