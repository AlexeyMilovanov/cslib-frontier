/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ActiveCall
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CauchyModes
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Deformation
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IntegralCoordinates
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ModeExpansion
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PacketEntry
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TaperedRecovery
import CslibFrontier.Foundations.NumberTheory.Padics.RatValuation

/-!
# Tests for deformed contractions, local coordinates, mode expansion, and tapered recovery

Concrete checks and boundary witnesses for deformed contractions, non-`2`-integrality of the raw
Cauchy kernel vs. integrality in local coordinates, mode budgets and child contractions, Cauchy
mode forms/vanishing, packet entry boundaries, tapered Hermite recovery, and active-call
non-vacuity.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkModes

open Cslib.Circuits.Frontier TensorNetwork Polynomial
open scoped WithZero Cslib.Circuits.Frontier.TensorNetwork

/-! ### Deformed contractions and Cauchy kernel -/

private def oneEdge : TensorNetwork ℤ Bool (Fin 2) (Fin 1) where
  src _ := 0
  tgt _ := 1
  tensor v x := if v = 0 then (if x 0 then 2 else 1) else (if x 0 then 5 else 3)
  tensor_congr v x y h := by rw [h 0 (by fin_cases v <;> simp)]

private def oneEdgeSide (v : Fin 2) : Bool := v = 0

example : oneEdge.deformedContraction oneEdgeSide (fun _ _ => 2) = 18 ∧
    oneEdge.deformedContraction oneEdgeSide 1 = 13 ∧ oneEdge.contraction = 13 := by
  decide

example : (oneEdge.map (Int.castRingHom (ZMod 8))).contraction = 5 := by
  rw [TensorNetwork.contraction_map]
  decide

example : (cauchyKernel 1 (-1)).eval 1 = 1 ∧ (cauchyKernel 1 0).eval 1 = 2 := by
  have hS : cauchyGrid 1 = {-1, 0} := by decide
  have h0 : ({-1, 0} : Finset ℤ).erase 0 = {-1} := by decide
  have h1 : ({-1, 0} : Finset ℤ).erase (-1) = {0} := by decide
  simp only [cauchyKernel, hS, h0, h1, eval_mul, eval_C, Lagrange.eval_nodal,
    Finset.prod_singleton]
  norm_num

/-! ### Integral local coordinates (negative vs. positive witness) -/

private theorem cauchyGrid_two : cauchyGrid 2 = {-2, -1, 0, 1} := by decide

private theorem coeff_cauchyKernel_two_one : (cauchyKernel 2 1).coeff 3 = -1 / 2 := by
  have hmem : (1 : ℤ) ∈ cauchyGrid 2 := by decide
  have hdeg := natDegree_cauchyKernel hmem
  have hlead : (cauchyKernel 2 1).leadingCoeff =
      ((Lagrange.nodal ((cauchyGrid 2).erase 0) (Int.cast : ℤ → ℚ)).eval 0)⁻¹ := by
    rw [cauchyKernel, leadingCoeff_mul, leadingCoeff_C, Lagrange.nodal_monic.leadingCoeff,
      mul_one]
  rw [leadingCoeff, hdeg] at hlead
  rw [show 3 = 2 * 2 - 1 from rfl, hlead, Lagrange.eval_nodal, cauchyGrid_two]
  rw [show ({-2, -1, 0, 1} : Finset ℤ).erase 0 = {-2, -1, 1} by decide]
  simp only [Finset.prod_insert (by decide : (-2 : ℤ) ∉ ({-1, 1} : Finset ℤ)),
    Finset.prod_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.prod_singleton]
  norm_num

private theorem padicValRat_two : padicValRat 2 (2 : ℚ) = 1 := by
  exact_mod_cast padicValRat.self (p := 2) one_lt_two

-- The raw kernel is NOT `2`-integral, whereas in local coordinates `T = 1 + 4 z` it is.
example : cauchyKernel 2 1 ∉ lifts (Rat.padicValuation 2).integer.subtype := by
  rw [lifts_iff_coeff_lifts]
  intro h
  obtain ⟨c, hc⟩ := h 3
  have hle := c.property
  rw [Valuation.mem_integer_iff] at hle
  change Rat.padicValuation 2 (c : ℚ) ≤ 1 at hle
  have hv : Rat.padicValuation 2 (-1 / 2 : ℚ) = WithZero.exp 1 := by
    rw [neg_div, Valuation.map_neg]
    simp [Rat.padicValuation, padicValRat_two]
  rw [show (c : ℚ) = -1 / 2 by rw [← coeff_cauchyKernel_two_one]; exact hc, hv,
    ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  exact absurd hle (by norm_num)

example :
    (cauchyKernel 2 1).comp (C 1 + C 4 * X) ∈ lifts (Rat.padicValuation 2).integer.subtype := by
  have h := cauchyKernel_comp_mem_lifts (a := 1) (t := 1) (d := 1) (by decide) (by decide)
  norm_num at h
  exact h

example (h : Rat.padicValuation 2 ((3 : ℚ)⁻¹) ≤ 1) :
    Rat.padicIntegerToZModPow 2 3 ⟨(3 : ℚ)⁻¹, h⟩ = 3 := by
  have h3 := Rat.padicIntegerToZModPow_mul_den 2 3 ⟨(3 : ℚ)⁻¹, h⟩
  have hden : ((3 : ℚ)⁻¹).den = 3 := by simp
  have hnum : ((3 : ℚ)⁻¹).num = 1 := by simp
  simp only [hden, hnum, Nat.cast_ofNat, Int.cast_one] at h3
  have h9 : (3 * 3 : ZMod (2 ^ 3)) = 1 := by decide
  calc Rat.padicIntegerToZModPow 2 3 ⟨(3 : ℚ)⁻¹, h⟩
      = Rat.padicIntegerToZModPow 2 3 ⟨(3 : ℚ)⁻¹, h⟩ * (3 * 3) := by rw [h9, mul_one]
    _ = 3 := by rw [← mul_assoc, h3, one_mul]

/-! ### Mode expansion and child contractions -/

private def edgeAt (v : Fin 4) : Fin 2 := ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩

private def modeNet : TensorNetwork (ZMod 4) Bool (Fin 4) (Fin 2) where
  src e := ⟨e.val, by omega⟩
  tgt e := ⟨e.val + 2, by omega⟩
  tensor v x := if x (edgeAt v) then (v.val + 1 : ZMod 4) else 1
  tensor_congr v x y h := by rw [h (edgeAt v) (by fin_cases v <;> decide)]

private def W : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![1, 2; 2, 3]

private def S : modeNet.ModeSplitting W (Fin 2) Unit (Fin 2) where
  side v := decide (v.val < 2)
  group := edgeAt
  packet _ := ()
  localPart e e' := if e = e' then W e e else 0
  modePacket _ := ()
  source Z := Z + 1
  target Z := Z
  coeff e Z := if e = Z then W Z (Z + 1) else 0
  form Z e' := if e' = Z + 1 then 1 else 0
  side_src := by decide
  side_tgt := by decide
  apply_eq e e' := by fin_cases e <;> fin_cases e' <;> decide
  localPart_ne_zero e e' := by fin_cases e <;> fin_cases e' <;> decide
  coeff_ne_zero e Z := by fin_cases e <;> fin_cases Z <;> decide
  form_ne_zero Z e := by fin_cases Z <;> fin_cases e <;> decide

example : modeBudget (fun _ : Fin 2 => 1) 2 = {![0, 0], ![1, 0], ![0, 1]} ∧
    modeNet.deformedContraction S.side W = 2 ∧
    (S.child ![0, 0] 0).contraction = 0 ∧ (S.child ![0, 0] 1).contraction = 1 ∧
    (S.child ![1, 0] 0).contraction = 0 ∧
    (S.child ![0, 1] 0).contraction = 3 ∧ (S.child ![0, 1] 1).contraction = 2 := by
  decide

/-! ### Cauchy modes and packet entries -/

private def cauchySlot (e : Fin 2) : ℕ := e.val
private def cauchySym (_ : Unit) : Bool × Bool := (false, true)
private noncomputable abbrev κ := Rat.padicIntegerToZModPow 2 2

example :
    Fintype.card (CauchyMode (Fin 2) 4 3) = 24 ∧
    (⟨(0 : Fin 2), 1, 2⟩ : CauchyMode (Fin 2) 4 3) ≠ ⟨1, 1, 2⟩ ∧
    (⟨(0 : Fin 2), 1, 2⟩ : CauchyMode (Fin 2) 4 3) ≠ ⟨0, 2, 2⟩ ∧
    (⟨(0 : Fin 2), 1, 2⟩ : CauchyMode (Fin 2) 4 3) ≠ ⟨0, 1, 0⟩ ∧
    Finset.card (Finset.univ.filter fun Z : CauchyMode (Fin 2) 4 3 =>
      Z.packet = 1 ∧ Z.deg = 0) = 4 := by
  decide

example :
    (modeBudget (fun Z : CauchyMode Unit (2 ^ (0 + 1)) 2 => (Z.deg : ℕ) + 1) 2).card = 3 ∧
    cauchyModeForm (ZMod (2 ^ 2)) 0 (fun _ : Fin 2 => ()) cauchySlot cauchySym (p := 2)
      ⟨(), 1, 0⟩ 1 = 1 ∧
    cauchyModeForm (ZMod (2 ^ 2)) 0 (fun _ : Fin 2 => ()) cauchySlot cauchySym (p := 2)
      ⟨(), 0, 0⟩ 1 = 0 := by
  decide

example (ζ : ZMod (2 ^ 2)) :
    cauchyModeCoeff κ ζ 1 0 1 (fun _ : Fin 2 => ()) cauchySlot cauchySym (p := 2) 0
      ⟨(), 1, 0⟩ = 0 := by
  simp [cauchyModeCoeff, cauchySlot]

example : listCoeff (R := ℤ) ({()} : Finset Unit)
      [fun o => o.elim 2 fun _ => 3, fun o => o.elim 5 fun _ => 7] (fun _ => 1) = 29 ∧
    listCoeff (R := ℤ) ({()} : Finset Unit)
      [fun o => o.elim 2 fun _ => 3, fun o => o.elim 5 fun _ => 7] (fun _ => 2) = 21 ∧
    listCoeff (R := ℤ) ({()} : Finset Unit)
      [fun o => o.elim 2 fun _ => 3, fun o => o.elim 5 fun _ => 7] (fun _ => 3) = 0 := by
  simp [listCoeff]

example (ζ : ZMod (2 ^ 2)) :
    packetEntry (p := 2) κ ζ 1 0 1 true false true (fun _ => 0) [] [] = 1 := by
  simp [packetEntry]

/-! ### Tapered recovery and active-call non-vacuity -/

example : recoveryNodes 1 = {-2, -1, 1} := by decide

example : taperMult 2 3 1 = 6 ∧ taperMult 2 3 (-1) = 6 ∧ taperMult 2 3 (-2) = 3 := by
  simp [taperMult, padicValInt]

example (p : ℕ) :
    ∃ b ∈ ℤ₍₂₎, taperedRecovery 0 1 3
      (fun t => (X : ℚ[X]).comp (C (t : ℚ) + C (2 ^ (0 + 1)) * X)) =
        (X : ℚ[X]).eval 0 + 2 ^ p * b :=
  exists_taperedRecovery_eq_add_of_params (K := ℚ) (M := 1) ℤ₍₂₎ (fun c hc => hc) le_rfl le_rfl
    (by norm_num) (by norm_num) (by rw [natDegree_X]; norm_num) _
    (fun _ _ _ _ => ⟨0, zero_mem _, by rw [mul_zero, add_zero]⟩)

private noncomputable def activeNet₁ : TensorNetwork ℤ₍₂₎ Bool (Fin 2) (Fin 1) where
  src _ := 0
  tgt _ := 1
  tensor v x := if v = 0 ∧ x 0 then 2 else 1
  tensor_congr v x y h := by rw [h 0 (by fin_cases v <;> simp)]

private noncomputable def activeζ (k : Fin 2) : ℤ₍₂₎ := k.val

private theorem active_hζ : Pairwise fun k l => IsUnit (activeζ k - activeζ l) := by
  intro k l hkl
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · simp [activeζ]
  · simp [activeζ]
  · exact absurd rfl hkl

example (p : ℕ) : ∃ b ∈ ℤ₍₂₎,
    recoverFromValues ℤ₍₂₎ 0 1 3 activeζ (fun t k =>
      (activeNet₁.localDeformation (fun v => decide (v = 0)) (integerHom ℤ₍₂₎ fun _ hc => hc) 0 t
        (fun _ => ()) (fun _ => 0)).eval (activeζ k)) =
      ((activeNet₁.contraction : ℤ₍₂₎) : ℚ) + 2 ^ p * b :=
  exists_recoverFromValues_eq_add_of_mk (K := ℚ) ℤ₍₂₎ (fun _ hc => hc) activeNet₁ _
    (fun _ => by decide) (fun e e' _ _ => Subsingleton.elim e e') le_rfl le_rfl (by simp)
    (by simp) activeζ active_hζ (by simp) _ fun t _ _ k =>
      mk_eval_localDeformation activeNet₁ _ _ 0 t _ _ _ (activeζ k)

end CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkModes
