/-
Copyright (c) 2026 Anthropic, PBC, Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic

/-!
# Tensor powers of binary wires

An edge of width `n` carries a label with `2 ^ n` possible values. Tensor powers multiply
widths and products add them. This packs a cover without increasing the number of summands
(`pack_width_cover`) and identifies powers of the binary triangle with larger matrix products
via `antisymmRel_wires_pow`. The packing argument comes from [AnthropicVPVNP2026], proof of
Theorem G.2, module `Nc.Price.Law`.
-/

public section

namespace Cslib.PartyTensor

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The product of the wires of dimensions `2 ^ width e` over the parties. -/
abbrev binaryWireProduct (K : Type*) [CommSemiring K] {E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → I) (width : E → ℕ) : PartyTensor K I :=
  wires K src dst fun e => 2 ^ width e

omit [Fintype I] in
/-- Binary wire dimensions are positive, so the all-zero index has nonzero entry. -/
theorem binaryWireProduct_ne_zero (K : Type*) [CommSemiring K] [Nontrivial K]
    {E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → I) (w : E → ℕ) :
    ∃ x, (binaryWireProduct K src dst w).entry x ≠ 0 := by
  refine ⟨fun _ e _ => ⟨0, by positivity⟩, ?_⟩
  simp [binaryWireProduct, wires, PartyTensor.prod, wire, push, unit]

section Powers

variable {K : Type*} [CommSemiring K] {V : Type} [Fintype V] [DecidableEq V]
  {E N : Type} [Fintype E] [DecidableEq E] [Fintype N] [DecidableEq N]

/-- Wires with the ends p, q, as a homomorphism from numbers to classes of tensors. -/
private noncomputable def wireClass (K : Type*)
    [CommSemiring K] (p q : V) : ℕ →* Antisymmetrization (PartyTensor K V) (· ≤ ·) where
  toFun n := toAntisymmetrization (· ≤ ·) (wire K n p q)
  map_one' := (toAntisymmetrization_eq _ _ _).2 (antisymmRel_wire_one p q)
  map_mul' m n := by
    rw [← toAntisymmetrization_mul]
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_wire_mul m n p q)

private theorem toAntisymmetrization_wires (a b : E → V) (n : E → ℕ) :
    toAntisymmetrization (· ≤ ·) (wires K a b n) = ∏ e,
        wireClass K (a e) (b e) (n e) := toAntisymmetrization_prod _

/-- Taking a tensor power multiplies every bit width by the power. -/
theorem antisymmRel_wires_pow (a b : E → V) (n : E → ℕ) (q : ℕ) :
    AntisymmRel (· ≤ ·) ((wires K a b fun e => 2 ^ n e) ^ q)
        (wires K a b fun e => 2 ^ (q * n e)) := by
  refine (toAntisymmetrization_eq _ _ _).1 ?_
  rw [toAntisymmetrization_pow, toAntisymmetrization_wires, toAntisymmetrization_wires,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← map_pow, ← pow_mul, mul_comm]

private theorem antisymmRel_prod_wires_pow {B : Type} [Fintype B] [DecidableEq B] (c d : N → V)
    (ℬ : B → N → ℕ)
    (v : B → ℕ) :
    AntisymmRel (· ≤ ·) (prod fun β => (wires K c d fun ν => 2 ^ ℬ β ν) ^ v β)
      (wires K c d fun ν => 2 ^ ∑ β, v β * ℬ β ν) := by
  refine (toAntisymmetrization_eq _ _ _).1 ?_
  rw [toAntisymmetrization_prod, toAntisymmetrization_wires]
  simp only [toAntisymmetrization_pow, toAntisymmetrization_wires, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← map_pow, ← pow_mul, mul_comm]

end Powers

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The price of wires of `n e` bits. -/
theorem SpectralPoint.apply_wires_two_pow {K : Type*} [CommSemiring K]
    (F : SpectralPoint K V) (a b : E → V) (n : E → ℕ) :
    F (binaryWireProduct K a b n) = 2 ^ ∑ e, (n e : ℝ) * F.wireExponent (a e) (b e) := by
  rw [binaryWireProduct, SpectralPoint.apply_wires F a b fun e => Nat.one_le_two_pow,
    Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Real.rpow_mul (by norm_num)]
  norm_num

variable {K : Type*} [CommSemiring K]

/-- Pack repeated factors of each wire into a single wire of the total bit width on each
edge. The cover after packing has the original number of local-map summands. -/
theorem pack_width_cover {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (demandSrc demandTgt : D → I) (supplySrc supplyTgt : S → I) {n : ℕ}
    {κ : Type} [Fintype κ]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : D → ℕ) (w : ι → S → ℕ) (v : κ → ι → ℕ)
    (h : ((binaryWireProduct K demandSrc demandTgt b) ^ n).CoveredBy
      (fun k => PartyTensor.prod fun i => binaryWireProduct K supplySrc supplyTgt (w i) ^ v k i)) :
    (binaryWireProduct K demandSrc demandTgt (fun e => n * b e)).CoveredBy
      (fun k => binaryWireProduct K supplySrc supplyTgt (fun e => ∑ i, v k i * w i e)) := by
  exact (h.of_le (antisymmRel_wires_pow demandSrc demandTgt b n).2).mono fun k =>
    (antisymmRel_prod_wires_pow supplySrc supplyTgt w (v k)).1

end Cslib.PartyTensor
