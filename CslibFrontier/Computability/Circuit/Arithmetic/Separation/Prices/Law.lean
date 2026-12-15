/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireCoverEntries

/-!
# Covers of wires as identities between functions of bits

For the proof of Theorem G.2 (thm:laws) of *VP ≠ VNP over every field* [AnthropicVPVNP2026]. A cover
of a product of wires by products of wires is an identity between functions of bits
(`Separation.Prices.WireId`, `Separation.Prices.exists_wireId`). The packing of repeated wires
used before extracting this identity lives in `Cslib.PartyTensor.pack_width_cover`.

## Main definitions

* `Separation.Prices.WireId`.

## Main results

* `Separation.Prices.exists_wireId`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem G.2 of the paper; module `Nc.Price.Law`
-/

@[expose] public section


namespace Cslib.Circuits.Arithmetic.Separation.Prices

open Cslib.PartyTensor Finset

/-- An identity that rewrites wires. Parties V; old wires e with ends a e, b e and n e bits; new
wires ν with ends c ν, d ν. For all copies X p (of the bits of the old wires at p, for every party
p): [for every old wire the two copies agree] = Σ_i Σ_(bits g of all new wires) ∏_p tab i p (X p) (g
at p); in the term i the new wire ν has len i ν bits. -/
def WireId (R : Type) [CommSemiring R] {V E N ι : Type} [Fintype V] [Fintype E] [Fintype N]
    [DecidableEq N] [Fintype ι] (a b : E → V) (c d : N → V) (n : E → ℕ) (len : ι → N → ℕ)
    (tab : ∀ (i : ι) (p : V), (∀ e : {e // a e = p ∨ b e = p}, Fin (n e) → Bool) →
      (∀ ν : {ν // c ν = p ∨ d ν = p}, Fin (len i ν) → Bool) → R) : Prop :=
  ∀ X : ∀ p, ∀ e : {e // a e = p ∨ b e = p}, Fin (n e) → Bool,
    (if ∀ e, X (a e) ⟨e, Or.inl rfl⟩ = X (b e) ⟨e, Or.inr rfl⟩ then (1 : R) else 0) =
      ∑ i, ∑ g : ∀ ν, Fin (len i ν) → Bool, ∏ p, tab i p (X p) (fun ν => g ν)

section Bits

variable {K : Type} [CommSemiring K] {V : Type} [Fintype V] [DecidableEq V]

variable {E N : Type} [Fintype E] [DecidableEq E] [Fintype N] [DecidableEq N]

/-- A sum of restrictions of wires is an identity between functions of bits. -/
theorem exists_wireId {ι : Type} [Fintype ι] {a b : E → V} {c d : N → V} {n : E → ℕ}
    {len : ι → N → ℕ}
    (h : (wires K a b fun e => 2 ^ n e).CoveredBy fun i => wires K c d fun ν => 2 ^ len i ν) :
    ∃ tab, WireId K a b c d n len tab := by
  classical
  obtain ⟨L, hL⟩ := binaryWireProduct_coveredBy_iff.mp h
  -- WireId gives a demand loop a single external copy. Read it at both ends.
  refine ⟨fun i p x => L i p (WireEnds.ofIncident a b n p x), fun X => ?_⟩
  have he := hL (fun p => WireEnds.ofIncident a b n p (X p))
  rw [wireKernel, Finset.prod_ite_zero] at he
  simpa only [mem_univ, forall_const, prod_const_one] using! he

end Bits

end Cslib.Circuits.Arithmetic.Separation.Prices
