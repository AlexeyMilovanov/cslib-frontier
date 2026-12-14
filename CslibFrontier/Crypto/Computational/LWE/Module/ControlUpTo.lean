/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete

import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded-length finite-control Module-LWE infrastructure and zero-secret breaks

Extends `CslibFrontier.Crypto.Computational.LWE.Module.Concrete` with scalar
`StageControlBudget` bounded-length admissibility (`WithinModuleLWEControlUpTo`), zero-overhead
word-distinguisher lifting (`withinModuleLWEControl_ofWords`, `withinModuleLWEControlUpTo_ofWords`),
and the uniform strict-PPT `zeroTargetDistinguisher` breaking `ModuleLWE` under zero secret and
zero error with exact advantage `1 - (q κ : ℝ≥0)⁻¹`.

## Main definitions

* `Cslib.Crypto.WithinModuleLWEControlUpTo`: bounded-length scalar `StageControlBudget`
  admissibility for `ModuleLWE.Distinguisher m d n q` over `ModuleLWE.encInput`.
* `Cslib.Crypto.zeroTargetDistinguisher`: uniform strict-PPT distinguisher testing `b[0][0] = 0`.

## Main results

* `Cslib.Crypto.withinModuleLWEControl_ofWords`,
  `Cslib.Crypto.withinModuleLWEControlUpTo_ofWords`: zero-overhead lifting of word-level
  distinguisher bounds to `WithinModuleLWEControl` and `WithinModuleLWEControlUpTo`.
* `Cslib.Crypto.isPPT_zeroTargetDistinguisher`,
  `Cslib.Crypto.advantage_moduleLWE_zeroTargetDistinguisher`,
  `Cslib.Crypto.not_moduleLWEControlWithin_zeroSecretError`: strict-PPT certificate, exact
  `1 - (q κ : ℝ≥0)⁻¹` advantage, and `ControlProfile` refutation of `ModuleLWE` with zero secret
  and zero error.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*,
  Section 4][LangloisStehle2015].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM ControlTime
open scoped ENNReal NNReal

/-- Bounded-length scalar `StageControlBudget` admissibility for `ModuleLWE.Distinguisher m d n q`
over `ModuleLWE.encInput`. -/
abbrev WithinModuleLWEControlUpTo (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (maxLen : ℕ → ℕ) (κ : ℕ) (b : StageControlBudget)
    (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfileUpTo (ModuleLWE.encInput m d n q) encBool maxLen κ b
    fun x => D x.secParam x.matrix x.target

/-- Word-level `WithinDistinguisherControl` lifts directly to `WithinModuleLWEControl` via
`ModuleLWE.Distinguisher.ofWords` with zero overhead. -/
theorem withinModuleLWEControl_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {κ : ℕ} {B : ControlProfile} {W : Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinModuleLWEControl m d n q κ B
      (ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q) W) := by
  obtain ⟨k, State, hfin, machine, hk, hs, hrun⟩ := hW
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (ModuleLWE.Input.words x)⟩

/-- Word-level `WithinDistinguisherControlUpTo` lifts directly to `WithinModuleLWEControlUpTo` via
`ModuleLWE.Distinguisher.ofWords` with zero overhead. -/
theorem withinModuleLWEControlUpTo_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {maxLen : ℕ → ℕ} {κ : ℕ} {b : StageControlBudget} {W : Distinguisher}
    (hW : WithinDistinguisherControlUpTo maxLen κ b W) :
    WithinModuleLWEControlUpTo m d n q maxLen κ b
      (ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q) W) := by
  obtain ⟨T, hT, k, State, hfin, machine, hk, hs, hrun⟩ := hW
  exact ⟨T, hT, k, State, hfin, machine, hk, hs, fun x => hrun (ModuleLWE.Input.words x)⟩

/-- First coordinate residue of `flattenPolyVec b` when `0 < m` and `0 < d`. -/
theorem ModuleLWE.flattenPolyVec_headD_zero {m d q : ℕ} (hm : 0 < m) (hd : 0 < d)
    (b : Fin m → Fin d → ZMod q) :
    ((List.ofFn fun c : Fin (m * d) => (flattenPolyVec b c).val).headD 0) =
      (b ⟨0, hm⟩ ⟨0, hd⟩).val := by
  have h0 : 0 < m * d := Nat.mul_pos hm hd
  rw [List.headD_eq_head?, List.head?_eq_getElem?]
  simp only [List.getElem?_ofFn, h0, ↓reduceDIte, Option.getD_some, flattenPolyVec,
    Function.comp_apply, Function.uncurry, finProdFinEquiv_symm_apply]
  have h1 : (⟨0, h0⟩ : Fin (m * d)).divNat = ⟨0, hm⟩ := Fin.ext (Nat.zero_div d)
  have h2 : (⟨0, h0⟩ : Fin (m * d)).modNat = ⟨0, hd⟩ := Fin.ext (Nat.zero_mod d)
  rw [h1, h2]

/-- Distinguisher returning `true` iff the first target entry `b[0][0]` equals `0`. -/
@[expose] def zeroTargetDistinguisher : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  pure (decide (p.2.headD 0 = 0))

/-- `zeroTargetDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_zeroTargetDistinguisher : IsPPT encBool zeroTargetDistinguisher := by
  have _ := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hfn : ComputableInPolyTime (fun word : List Bool =>
      decide (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.headD 0 = 0))
      encBits encBool := by
    polytime
  exact hfn.isPPT

private theorem prob_uniform_coord_zero {m d q : ℕ} [NeZero q] (hm : 0 < m) (hd : 0 < d) :
    ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).toOuterMeasure
      {b | b ⟨0, hm⟩ ⟨0, hd⟩ = 0}) = (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let e1 : (Fin (m' + 1) → Fin (d' + 1) → ZMod q) ≃
      (Fin (d' + 1) → ZMod q) × (Fin m' → Fin (d' + 1) → ZMod q) :=
    (Fin.insertNthEquiv (fun _ => Fin (d' + 1) → ZMod q) 0).symm
  let e2 : (Fin (d' + 1) → ZMod q) ≃ ZMod q × (Fin d' → ZMod q) :=
    (Fin.insertNthEquiv (fun _ => ZMod q) 0).symm
  let e : (Fin (m' + 1) → Fin (d' + 1) → ZMod q) ≃
      ZMod q × ((Fin d' → ZMod q) × (Fin m' → Fin (d' + 1) → ZMod q)) :=
    (e1.trans (e2.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
  have hset : {b : Fin (m' + 1) → Fin (d' + 1) → ZMod q | b ⟨0, hm⟩ ⟨0, hd⟩ = 0} =
      {b | (e b).1 = 0} := by
    ext b
    rfl
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun x => x = 0),
    PMF.toOuterMeasure_apply, tsum_eq_single (0 : ZMod q)]
  · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem, PMF.uniformOfFintype_apply, ZMod.card]
  · intro x hx
    simp only [Set.mem_ofPred_eq, hx, not_false_eq_true, Set.indicator_of_notMem]

/-- Exact advantage of `zeroTargetDistinguisher` against rank/dimension `ModuleLWE` with zero
secret and zero error when `0 < m κ` and `0 < n κ`: equals `1 - (q κ : ℝ≥0)⁻¹`. -/
theorem advantage_moduleLWE_zeroTargetDistinguisher (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hm : 0 < m κ) (hd : 0 < n κ) :
    ModuleLWE.advantage (m := m κ) (d := d κ) (n := n κ) (q := q κ) (PMF.pure 0) (PMF.pure 0)
        (ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q)
          zeroTargetDistinguisher κ) =
      1 - (q κ : ℝ≥0)⁻¹ := by
  let D := ModuleLWE.Distinguisher.ofWords (m := m) (d := d) (n := n) (q := q)
    zeroTargetDistinguisher κ
  have hreal : (ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) D) true = 1 := by
    simp only [D, ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.Distinguisher.ofWords,
      zeroTargetDistinguisher, ModuleLWE.encodeSample, Decoder.decode_enc, ProbComp.eval_pure,
      pmf_norm, ModuleLWE.sample, moduleSISMap_zero, add_zero,
      ModuleLWE.flattenPolyVec_headD_zero hm hd, Pi.zero_apply, ZMod.val_zero, decide_true,
      PMF.bind_const, PMF.pure_apply_self]
  have hrand : (ModuleLWE.randomGame D) true = (q κ : ℝ≥0∞)⁻¹ := by
    rw [ModuleLWE.randomGame_eq, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    have hinner (A : Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ))) :
        (((PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).map (Prod.mk A)).bind
          fun p => ProbComp.eval (D p.1 p.2)) true = (q κ : ℝ≥0∞)⁻¹ := by
      simp only [PMF.bind_map, Function.comp_def, D, ModuleLWE.Distinguisher.ofWords,
        zeroTargetDistinguisher, ModuleLWE.encodeSample, Decoder.decode_enc, ProbComp.eval_pure,
        ModuleLWE.flattenPolyVec_headD_zero hm hd, ZMod.val_eq_zero]
      rw [Cslib.Probability.PMF.bind_pure_decide_apply_true, prob_uniform_coord_zero hm hd]
    rw [PMF.bind_apply]
    simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hrand_nn : Game.succProbability (ModuleLWE.randomGame D) = (q κ : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, hrand, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))), ENNReal.toNNReal_coe]
  have hreal_nn : Game.succProbability (ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) D) = 1 := by
    rw [Game.succProbability, hreal, ENNReal.toNNReal_one]
  change Game.advantage (ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) D) (ModuleLWE.randomGame D) =
    1 - (q κ : ℝ≥0)⁻¹
  rw [Game.advantage_eq_tsub_of_le (by
      rw [hrand_nn, hreal_nn]; exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)),
    hrand_nn, hreal_nn]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting `WithinModuleLWEControl`
under zero secret and zero error whenever `0 < m κ`, `0 < n κ`, and `ε κ B < 1 - (q κ : ℝ≥0)⁻¹`.
-/
theorem not_moduleLWEControlWithin_zeroSecretError :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ), 0 < m κ → 0 < n κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < 1 - (q κ : ℝ≥0)⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun (D : ModuleLWE.Distinguisher m d n q) k =>
              ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) (D k))
            (fun D k => ModuleLWE.randomGame (D k))
            (WithinModuleLWEControl m d n q) ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_zeroTargetDistinguisher.on
  exact ⟨B, hB, fun m d n q _ κ hm hd ε hε => Game.IndistinguishableWithin.not_of_lt κ B
    (ModuleLWE.Distinguisher.ofWords zeroTargetDistinguisher)
    (withinModuleLWEControl_ofWords (hw κ))
    (hε.trans_eq (advantage_moduleLWE_zeroTargetDistinguisher m d n q κ hm hd).symm)⟩

end Cslib.Crypto
