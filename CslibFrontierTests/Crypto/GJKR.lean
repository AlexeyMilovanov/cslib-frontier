/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR

/-!
# Checked instances for Joint-Feldman rushing bias and abstracted Phase-1 `New-DKG`

Concrete non-vacuity and boundary witnesses for
`CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR`:
- Balanced predicate bias on `ZMod 4`: `3/4` vs `1/2`, non-uniformity, and the multi-dealer bridge
  `rushingJointPublicKeyDist_eq` on `Fin 3`.
- Non-injective surjective scalar-action witness (`F = ZMod 4`, `G = ZMod 2`, `g = 1`), checking
  that `Function.Surjective` suffices without injectivity (`3/4` vs `1/2`).
- Odd-order near-balanced predicate bias on `ZMod 11`: `85/121` vs `5/11`.
- Trivial predicate boundary (`P = fun _ => true`, `Finset.dens = 1`): zero bias.
- `schnorrGroups` (`p = 23`, `q = 11`, `g = 2`, `h = 3 • g`, `Party = Fin 5`, `t = 2`,
  `I = {0, 1}`, `i₀ = 2`) with a genuinely input-reading rushing Phase-1 adversary that inspects
  honest dealer `2`'s Phase-1 share for party `0` to decide whether corrupt dealer `0` stays in
  `QUAL` and to choose `out.secret 0`, exercising `newDKGPhase1_jointSecret_uniform_of_keepsHonest`,
  `newDKGPhase1_publicKey_uniform_of_keepsHonest`,
  `newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest`, and
  `newDKGPhase1_viewDist_eq_simDist_of_keepsHonest`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG
open Cslib.Crypto.Protocols.Threshold.DKG.GJKR
open scoped ENNReal

/-- Balanced predicate on `ZMod 4` (`P x = decide (x.val < 2)`): rushing bias reaches `3/4`
instead of `1/2`, the distribution is non-uniform, and the 3-dealer Joint-Feldman attack equals
`rushingBiasKeyDist`. -/
example :
    let P : ZMod 4 → Bool := fun x => decide (x.val < 2)
    ((rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P).toOuterMeasure {y | P y = true}).toReal =
        3 / 4 ∧
      ((PMF.uniformOfFintype (ZMod 4)).toOuterMeasure {y | P y = true}).toReal = 1 / 2 ∧
      rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P ≠ PMF.uniformOfFintype (ZMod 4) ∧
      (PMF.uniformOfFintype (Fin 3 → ZMod 4)).map (fun z =>
          let A0 := fun i => z i • (1 : ZMod 4)
          jointPublicKey A0 (if P (jointPublicKey A0 Finset.univ) = true then Finset.univ
            else Finset.univ.erase (0 : Fin 3))) =
        rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P := by
  intro P
  have hg : Function.Surjective fun a : ZMod 4 => a • (1 : ZMod 4) := fun a => ⟨a, by simp⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 4 => P y = true).card =
      Fintype.card (ZMod 4) := by decide
  have hpos : 0 < (Finset.univ.filter fun y : ZMod 4 => P y = true).card := by decide
  have hlt : (Finset.univ.filter fun y : ZMod 4 => P y = true).card <
      Fintype.card (ZMod 4) := by decide
  have hH : (Finset.univ.erase (0 : Fin 3)).Nonempty := ⟨1, by decide⟩
  have ⟨h1, h2⟩ := rushingBias_balanced (1 : ZMod 4) hg P hbal
  exact ⟨h1, h2, rushingBiasKeyDist_ne_uniform (1 : ZMod 4) hg P hpos hlt,
    rushingJointPublicKeyDist_eq (1 : ZMod 4) hg P 0 hH⟩

/-- Non-injective surjective action (`F = ZMod 4`, `G = ZMod 2`, `g = 1`): `rushingBias_balanced`
still yields `3/4` vs `1/2` without bijectivity. -/
example :
    letI : Module (ZMod 4) (ZMod 2) :=
      Module.compHom (ZMod 2) (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
    let P : ZMod 2 → Bool := fun x => decide (x = 0)
    ¬ Function.Injective (fun a : ZMod 4 => a • (1 : ZMod 2)) ∧
      ((rushingBiasKeyDist (ZMod 4) (1 : ZMod 2) P).toOuterMeasure {y | P y = true}).toReal =
        3 / 4 ∧
      ((PMF.uniformOfFintype (ZMod 2)).toOuterMeasure {y | P y = true}).toReal = 1 / 2 := by
  let _ : Module (ZMod 4) (ZMod 2) :=
    Module.compHom (ZMod 2) (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
  let P : ZMod 2 → Bool := fun x => decide (x = 0)
  have hnotinj : ¬ Function.Injective fun a : ZMod 4 => a • (1 : ZMod 2) := fun hinj => by
    have h02 : (0 : ZMod 4) • (1 : ZMod 2) = (2 : ZMod 4) • (1 : ZMod 2) := by decide
    exact absurd (hinj h02) (by decide)
  have hsurj : Function.Surjective fun a : ZMod 4 => a • (1 : ZMod 2) := fun y => by
    fin_cases y
    · exact ⟨0, by dsimp; rw [zero_smul]; rfl⟩
    · exact ⟨1, by dsimp; rw [one_smul]; rfl⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 2 => P y = true).card =
      Fintype.card (ZMod 2) := by decide
  exact ⟨hnotinj, rushingBias_balanced (1 : ZMod 2) hsurj P hbal⟩

/-- Odd-order near-balanced predicate on `ZMod 11` (`P x = decide (x.val < 5)`): rushing bias
reaches `10 * 34 / (4 * 121) = 85 / 121` instead of `5 / 11`. -/
example :
    let P : ZMod 11 → Bool := fun x => decide (x.val < 5)
    ((rushingBiasKeyDist (ZMod 11) (1 : ZMod 11) P).toOuterMeasure {y | P y = true}).toReal =
        85 / 121 ∧
      ((PMF.uniformOfFintype (ZMod 11)).toOuterMeasure {y | P y = true}).toReal = 5 / 11 := by
  intro P
  have hg : Function.Surjective fun a : ZMod 11 => a • (1 : ZMod 11) := fun a => ⟨a, by simp⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 11 => P y = true).card + 1 =
      Fintype.card (ZMod 11) := by decide
  have ⟨h1, h2⟩ := rushingBias_balanced_odd (1 : ZMod 11) hg P hbal
  have hcard : (Fintype.card (ZMod 11) : ℝ) = 11 := by norm_num
  rw [hcard] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Boundary check: a constant predicate (`Finset.dens = 1`) exhibits zero rushing bias. -/
example :
    ((rushingBiasKeyDist (ZMod 5) (1 : ZMod 5) (fun _ => true)).toOuterMeasure
        {_y | true = true}).toReal -
      ((PMF.uniformOfFintype (ZMod 5)).toOuterMeasure {_y | true = true}).toReal = 0 := by
  have hg : Function.Surjective fun a : ZMod 5 => a • (1 : ZMod 5) := fun a => ⟨a, by simp⟩
  rw [rushingBias_sub_uniform (1 : ZMod 5) hg (fun _ => true)]
  have hd : ((Finset.univ.filter fun _ : ZMod 5 => true = true).dens : ℝ) = 1 := by
    simp [Finset.dens]
  rw [hd]
  norm_num

private def d23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

private def params11 : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 5) :=
  ({ threshold := 2
     threshold_lt_card := by decide
     point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
     point_injective := by
       intro i j hij
       fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
     point_nonzero := by
       intro i
       fin_cases i <;> decide } : Shamir.Params (ZMod 11) (Fin 5))

/-- Non-vacuity witness for the abstracted Phase-1 rushing `New-DKG` step on `schnorrGroups`
(`p = 23`, `q = 11`, `g = 2`, `h = 3 • g`, `Party = Fin 5`, threshold `t = 2`, corrupt coalition
`I = {0, 1}`, honest dealer `i₀ = 2`) with a genuinely input-reading rushing adversary `adv`: it
inspects honest dealer `2`'s Phase-1 share for party `0`, dropping corrupt dealer `0` from `QUAL`
iff that share is `0` and setting `out.secret 0` to that share value (verified non-constant on
actual `phase1View` outputs from distinct `DealerCoins`). Exercises
`newDKGPhase1_jointSecret_uniform_of_keepsHonest`,
`newDKGPhase1_publicKey_uniform_of_keepsHonest`,
`newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest`, and
`newDKGPhase1_viewDist_eq_simDist_of_keepsHonest`. -/
example :
    ∃ (d : schnorrGroups.Desc),
      letI : Fintype (schnorrGroups.Carrier d) :=
        Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective d)
      ∃ (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
        (h : schnorrGroups.Carrier d)
        (I : Finset (Fin 5))
        (i₀ : Fin 5)
        (adv : Adversary params (schnorrGroups.Carrier d) I),
        h ≠ 0 ∧
        KeepsHonest adv ∧
        (∃ ω₁ ω₂ : Fin 5 → DealerCoins params,
          adv (phase1View params (schnorrGroups.generator d) h I ω₁) ≠
            adv (phase1View params (schnorrGroups.generator d) h I ω₂)) ∧
        jointSecretDist params (schnorrGroups.generator d) h I adv =
          PMF.uniformOfFintype (ZMod (schnorrGroups.order d)) ∧
        publicKeyDist params (schnorrGroups.generator d) h I adv =
          PMF.uniformOfFintype (schnorrGroups.Carrier d) ∧
        realViewKeyDist params (schnorrGroups.generator d) h I adv =
          ((PMF.uniformOfFintype (schnorrGroups.Carrier d)).bind fun y =>
            (simViewDist params (schnorrGroups.generator d) h I I i₀ adv y).map (·, y)) ∧
        ∀ v y, realViewKeyDist params (schnorrGroups.generator d) h I adv (v, y) =
          (Fintype.card (schnorrGroups.Carrier d) : ℝ≥0∞)⁻¹ *
            simViewDist params (schnorrGroups.generator d) h I I i₀ adv y v := by
  let _ : Fintype (schnorrGroups.Carrier d23) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective d23)
  let h : schnorrGroups.Carrier d23 :=
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
  have h3 : (3 : ZMod (schnorrGroups.order d23)) ≠ 0 := by change (3 : ZMod 11) ≠ 0; decide
  have hh : h ≠ 0 := fun h0 =>
    h3 (schnorrGroups.smul_generator_injective d23 (by simpa [h] using h0))
  let I : Finset (Fin 5) := {0, 1}
  have hI : I.card = params11.threshold := by change ({0, 1} : Finset (Fin 5)).card = 2; decide
  have h0I : (0 : Fin 5) ∈ I := by decide
  have h2H : (2 : Fin 5) ∈ (Finset.univ \ I : Finset (Fin 5)) := by decide
  have hi₀ : (2 : Fin 5) ∉ I := by decide
  let outOf : Phase1View params11 (schnorrGroups.Carrier d23) I →
      Phase1Outcome (ZMod (schnorrGroups.order d23)) (Fin 5) params11.threshold := fun v =>
    let s20 := ((v ⟨2, h2H⟩).shares ⟨0, h0I⟩).value
    { qual := if s20 = 0 then Finset.univ.erase 0 else Finset.univ
      secret := fun i => if i = 0 then s20 else 0
      tail := 0 }
  let adv : Adversary params11 (schnorrGroups.Carrier d23) I := fun v => PMF.pure (outOf v)
  have hadv : KeepsHonest adv := fun v out hout => by
    simp only [adv, PMF.mem_support_pure_iff] at hout
    rw [hout]
    dsimp only [outOf]
    split_ifs
    · intro i hi
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ i⟩
      exact (Finset.mem_sdiff.mp hi).2 (h0 ▸ h0I)
    · exact Finset.subset_univ _
  have hnonconst : ∃ ω₁ ω₂,
      adv (phase1View params11 (schnorrGroups.generator d23) h I ω₁) ≠
        adv (phase1View params11 (schnorrGroups.generator d23) h I ω₂) := by
    let ω₁ : Fin 5 → DealerCoins params11 := fun _ => ⟨0, 0, 0, 0⟩
    let ω₂ : Fin 5 → DealerCoins params11 := fun _ => ⟨1, 0, 0, 0⟩
    refine ⟨ω₁, ω₂, fun heq => ?_⟩
    have hout : outOf (phase1View params11 (schnorrGroups.generator d23) h I ω₁) ∈
        (adv (phase1View params11 (schnorrGroups.generator d23) h I ω₂)).support :=
      heq ▸ by simp [adv]
    simp only [adv, PMF.mem_support_pure_iff] at hout
    have hq := congrArg Phase1Outcome.qual hout
    have h10 : (1 : ZMod (schnorrGroups.order d23)) ≠ 0 := by change (1 : ZMod 11) ≠ 0; decide
    simp only [outOf, phase1View, ω₁, ω₂, Shamir.share, Shamir.Polynomial.sharingPolynomial,
      Shamir.Polynomial.tailPolynomial, map_zero, ZeroMemClass.coe_zero, Polynomial.eval_C,
      Polynomial.eval_zero, mul_zero, add_zero, ↓reduceIte, h10] at hq
    have hmem : (0 : Fin 5) ∈ Finset.univ.erase (0 : Fin 5) :=
      hq.symm ▸ Finset.mem_univ (0 : Fin 5)
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hsurj := schnorrGroups.smul_generator_surjective d23
  exact ⟨d23, params11, h, I, 2, adv, hh, hadv, hnonconst,
    newDKGPhase1_jointSecret_uniform_of_keepsHonest params11 (schnorrGroups.generator d23) h hI.le
      ⟨3, h3, rfl⟩ adv hadv,
    newDKGPhase1_publicKey_uniform_of_keepsHonest params11 (schnorrGroups.generator d23) h hsurj
      hI.le ⟨3, h3, rfl⟩ adv hadv,
    newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest params11 (schnorrGroups.generator d23)
      h hsurj ⟨3, h3, rfl⟩ Finset.Subset.rfl hI hi₀ adv hadv,
    newDKGPhase1_viewDist_eq_simDist_of_keepsHonest params11 (schnorrGroups.generator d23) h
      hsurj ⟨3, h3, rfl⟩ Finset.Subset.rfl hI hi₀ adv hadv⟩
