/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Threshold.DKG
public import Mathlib.Data.Finset.Density

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Joint-Feldman Rushing Bias and Abstracted Phase-1 Rushing `New-DKG` Step

**Intermediate abstracted-Phase-1 step** complementing the non-rushing `Π_sdkg` model in
`CslibFrontier.Crypto.Protocols.Threshold.DKG` (tracked under #5684; **not** full GJKR
`New-DKG` / `[BonehShoup2023]` Theorem 22.12 security). This module formalizes two components of
Gennaro, Jarecki, Krawczyk, and Rabin's discrete-logarithm DKG analysis over an arbitrary ring or
field `F` and `F`-module `G` (written additively):

1. **Joint-Feldman rushing-adversary bias attack:** when every dealer publishes `A_{i,0} = z_i • g`
   and the key is `jointPublicKey A0 QUAL = ∑_{i ∈ QUAL} A_{i,0}`, a rushing corrupted dealer
   `iStar` that sees the honest sum `Y` before deciding whether to disqualify itself induces
   `rushingKey g P Y z` (`rushingKey_eq_jointPublicKey`, `rushingJointPublicKeyDist_eq`). Whenever
   `a ↦ a • g` is surjective, for every predicate `P` of density
   `p = (univ.filter (P · = true)).dens` on `G`, it forces `P` with probability exactly `2p - p²`
   (`rushingBias_prob_eq`), a strict bias `p(1 - p) > 0` for every non-trivial `P`
   (`rushingBias_gt_uniform`, `rushingBiasKeyDist_ne_uniform`), including `3/4` vs `1/2` for
   balanced predicates (`rushingBias_balanced`) and `(|G| - 1)(3|G| + 1)/(4|G|²)` vs
   `(|G| - 1)/(2|G|)` for odd-order near-balanced predicates (`rushingBias_balanced_odd`).
2. **Phase-2 recovery and abstracted Phase-1 rushing `New-DKG` step:** Phase-2 public polynomial
   and Feldman-commitment recovery for a cheating dealer (`recoveryPoly`, `recoveredCommit`,
   `newDKG_phase2_recovery_unique`, `newDKG_phase2_recovery_verifiable`), plus exact uniformity of
   the joint secret and public key (`newDKGPhase1_jointSecret_uniform_of_keepsHonest`,
   `newDKGPhase1_publicKey_uniform_of_keepsHonest`) and zero-error joint/conditional simulatability
   from the public key alone (`newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest`,
   `newDKGPhase1_viewDist_eq_simDist_of_keepsHonest`) against every computationally unbounded,
   randomized, rushing Phase-1 adversary satisfying `KeepsHonest`.

## Remaining gaps and source verification status (tracked under #5684)

* **Source verification status:** Attributions to `[BonehShoup2023]` Section 22.4 (printed
  pp. 959–969) and Theorem 22.12 (printed p. 969) follow the Chapter 22 index in `#5684` rather
  than direct PDF verification (matching `Threshold.DKG`); GJKR (EUROCRYPT '99 / J. Cryptology
  2007) is cited for historical provenance without direct PDF verification of internal theorem
  numbers. No `CslibFrontierResults/` registration is claimed here.
* **Abstracted Phase-1 extraction (`KeepsHonest` premise):** a rushing `Adversary` directly outputs
  `out.qual` together with clean degree-`≤ t` corrupt polynomials `(out.secret, out.tail)`,
  `phase2Commit` hardcodes `Feldman.commit`, and every security theorem assumes the type-(iv)
  premise `KeepsHonest adv` rather than deriving `Finset.univ \ I ⊆ QUAL` from `2t < n`,
  interactive broadcast complaints, Phase-2 rushing/recovery, and discrete-log binding.
* **Standalone interface & no honest outputs / PPT certificate:** `realViewKeyDist` covers the
  adversary's view and joint public key without honest parties' secret shares/outputs, does not
  instantiate `Threshold.DKG.PerfectlySecure`, and supplies no `IsPPTOn` simulator certificate.

## Main definitions

* `jointPublicKey`, `rushingKey`, `rushingBiasKeyDist`: Joint-Feldman key and the
  rushing-adversary key distribution.
* `jointSecret`, `newDKGPublicKey`: aggregated `New-DKG` secret and public key.
* `recoveryPoly`, `recoveredCommit`: Phase-2 public polynomial/commitment recovery.
* `Phase1Outcome`, `Phase1View`, `Adversary`, `phase1View`, `dealerSecret`, `dealerTail`,
  `phase2Commit`, `KeepsHonest`, `jointSecretDist`, `publicKeyDist`: abstracted rushing Phase-1
  model reusing `Threshold.DKG.DealerCoins` and `Shamir.Pedersen.Dealing`.
* `AdvView`, `realViewKeyDist`, `simPhase2Commit`, `simViewDist`: real `(view, pk)` law and the
  exact simulator reusing `Shamir.Feldman.interpCoeffCommit`.

## Main results

* `rushingKey_eq_jointPublicKey`, `honestSum_uniform`, `rushingJointPublicKeyDist_eq`,
  `rushingBias_prob_eq`, `rushingBias_sub_uniform`, `rushingBias_gt_uniform`,
  `rushingBiasKeyDist_ne_uniform`, `rushingBias_balanced`, `rushingBias_balanced_odd`: exact
  Joint-Feldman rushing bias attack under surjective `a ↦ a • g`.
* `newDKG_phase2_recovery_unique`, `newDKG_phase2_recovery_verifiable`: Phase-2 cheat recovery.
* `newDKGPhase1_jointSecret_uniform_of_keepsHonest`,
  `newDKGPhase1_publicKey_uniform_of_keepsHonest`: intermediate abstracted-Phase-1 uniformity
  against rushing adversaries satisfying `KeepsHonest`.
* `newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest`,
  `newDKGPhase1_viewDist_eq_simDist_of_keepsHonest`: intermediate abstracted-Phase-1 zero-error
  joint and conditional simulation from the public key alone.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 22.4 (Chapter 22 index in `#5684`: printed pp. 959–969; Theorem 22.12, p. 969).
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
* R. Gennaro, S. Jarecki, H. Krawczyk, and T. Rabin, *Secure Distributed Key Generation for
  Discrete-Log Based Cryptosystems*, EUROCRYPT '99 / J. Cryptology 20(1), 2007 (cited for
  historical provenance; exact page numbers not verified directly against PDFs).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.DKG.GJKR

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG
open scoped NNReal ENNReal

/-! ### Part 1: Joint-Feldman DKG and the rushing-adversary bias attack -/

section JointFeldman

variable {F G : Type*}

/-- Joint public key of Pedersen's Joint-Feldman DKG: the sum of the published constant-term
commitments `A_{i,0} = z_i • g` of all dealers in the qualified set `QUAL`. -/
@[expose] def jointPublicKey {Party : Type*} [AddCommMonoid G] (A0 : Party → G)
    (QUAL : Finset Party) : G :=
  ∑ i ∈ QUAL, A0 i

variable [Ring F] [AddCommGroup G] [Module F G]

private theorem uniform_map_smul [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) :
    (PMF.uniformOfFintype F).map (· • g) = PMF.uniformOfFintype G :=
  Cslib.Probability.PMF.uniformOfFintype_map_addHom
    { toFun := (· • g), map_zero' := zero_smul F g, map_add' := fun _ _ => add_smul _ _ g } hg

/-- Outcome of the rushing attack: after seeing the honest sum `Y`, the corrupted dealer with
committed contribution `z` stays in `QUAL` iff the resulting key `Y + z • g` satisfies `P`, and
disqualifies itself otherwise (leaving key `Y`). -/
@[expose] def rushingKey (g : G) (P : G → Bool) (Y : G) (z : F) : G :=
  if P (Y + z • g) = true then Y + z • g else Y

/-- The rushing key equals the Joint-Feldman public key for the qualified set the attacker induces.
-/
theorem rushingKey_eq_jointPublicKey {Party : Type*} [Fintype Party] [DecidableEq Party]
    (g : G) (P : G → Bool) (A0 : Party → G) (iStar : Party) (z : F) (hz : A0 iStar = z • g) :
    rushingKey g P (jointPublicKey A0 (Finset.univ.erase iStar)) z =
      jointPublicKey A0
        (if P (jointPublicKey A0 (Finset.univ.erase iStar) + z • g) = true then Finset.univ
          else Finset.univ.erase iStar) := by
  have huniv : jointPublicKey A0 Finset.univ =
      jointPublicKey A0 (Finset.univ.erase iStar) + z • g := by
    rw [jointPublicKey, jointPublicKey, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), hz,
      add_comm]
  unfold rushingKey
  split_ifs <;> simp_all

/-- The rushing-adversary key distribution: the honest sum `Y ← U(G)` and the corrupted dealer's
committed contribution `z ← U(F)` are independent, and the key is `rushingKey g P Y z`. -/
@[expose] noncomputable def rushingBiasKeyDist (F : Type*) [Ring F] [Fintype F] [Module F G]
    [Fintype G] (g : G) (P : G → Bool) : PMF G :=
  (PMF.uniformOfFintype (G × F)).map fun yz => rushingKey g P yz.1 yz.2

/-- For a nonempty honest set `H` and uniform contributions, the honest partial key
`∑_{i ∈ H} z_i • g` is uniform whenever `a ↦ a • g` is surjective. -/
theorem honestSum_uniform {Party : Type*} [DecidableEq Party] [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) {H : Finset Party} (hH : H.Nonempty) :
    (PMF.uniformOfFintype (H → F)).map (fun z => ∑ i : H, z i • g) =
      PMF.uniformOfFintype G := by
  classical
  obtain ⟨i₀, hi₀⟩ := hH
  let f : (H → F) →+ G :=
    { toFun := fun z => ∑ i : H, z i • g
      map_zero' := by simp
      map_add' := fun z w => by simp [add_smul, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => by
    obtain ⟨a, rfl⟩ := hg y
    exact ⟨Pi.single ⟨i₀, hi₀⟩ a, by simp [f, Pi.single_apply, ite_smul]⟩
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom f hf

/-- Multi-dealer bridge: when every dealer draws a uniform `z i : F` and rushing corrupt dealer
`iStar` disqualifies itself iff the full sum fails `P`, the induced `jointPublicKey` distribution
equals `rushingBiasKeyDist F g P` whenever at least one other dealer exists and `a ↦ a • g` is
surjective. -/
theorem rushingJointPublicKeyDist_eq {Party : Type*} [Fintype Party] [DecidableEq Party]
    [Fintype F] [Fintype G] (g : G) (hg : Function.Surjective fun a : F => a • g)
    (P : G → Bool) (iStar : Party) (hH : (Finset.univ.erase iStar).Nonempty) :
    (PMF.uniformOfFintype (Party → F)).map (fun z =>
        let A0 := fun i => z i • g
        jointPublicKey A0 (if P (jointPublicKey A0 Finset.univ) = true then Finset.univ
          else Finset.univ.erase iStar)) =
      rushingBiasKeyDist F g P := by
  let H := Finset.univ.erase iStar
  let e : (Party → F) ≃ (H → F) × F :=
    { toFun := fun z => (fun i => z i.val, z iStar)
      invFun := fun (zh, zs) i =>
        if hi : i = iStar then zs else zh ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      left_inv := fun z => funext fun i => by by_cases hi : i = iStar <;> simp [hi]
      right_inv := fun (zh, zs) => Prod.ext (funext fun ⟨i, hi⟩ => by
        simp [(Finset.mem_erase.mp hi).1]) (by simp) }
  have hfun : ∀ z : Party → F,
      (let A0 := fun i => z i • g
       jointPublicKey A0 (if P (jointPublicKey A0 Finset.univ) = true then Finset.univ
         else H)) = rushingKey g P (∑ i : H, (e z).1 i • g) (e z).2 := fun z => by
    have hsum : jointPublicKey (fun i => z i • g) H = ∑ i : H, (e z).1 i • g :=
      (Finset.sum_coe_sort H fun i => z i • g).symm
    have huniv : jointPublicKey (fun i => z i • g) Finset.univ =
        jointPublicKey (fun i => z i • g) H + z iStar • g := by
      rw [jointPublicKey, jointPublicKey, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar),
        add_comm]
    dsimp only
    rw [← hsum, huniv]
    exact (rushingKey_eq_jointPublicKey g P (fun i => z i • g) iStar (z iStar) rfl).symm
  rw [show (fun z : Party → F =>
        let A0 := fun i => z i • g
        jointPublicKey A0 (if P (jointPublicKey A0 Finset.univ) = true then Finset.univ
          else Finset.univ.erase iStar)) =
      (fun p : (H → F) × F => rushingKey g P (∑ i : H, p.1 i • g) p.2) ∘ e from funext hfun,
    ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, rushingBiasKeyDist,
    ← PMF.uniformOfFintype_bind_map
      (f := fun (zh : H → F) (zs : F) => rushingKey g P (∑ i : H, zh i • g) zs),
    ← PMF.uniformOfFintype_bind_map (f := rushingKey g P), ← honestSum_uniform g hg hH,
    PMF.bind_map]
  rfl

private theorem rushingBiasKeyDist_eq_map_prod [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool) :
    rushingBiasKeyDist F g P =
      (PMF.uniformOfFintype (G × G)).map fun ab => if P ab.2 = true then ab.2 else ab.1 := by
  let φ : G × F →+ G × G :=
    { toFun := fun (y, z) => (y, y + z • g)
      map_zero' := by simp
      map_add' := fun (y₁, z₁) (y₂, z₂) => by
        simp only [Prod.mk_add_mk, add_smul, Prod.mk.injEq, true_and]
        abel }
  have hφ : Function.Surjective φ := fun (a, b) => by
    obtain ⟨z, hz⟩ := hg (b - a)
    exact ⟨(a, z), Prod.ext rfl (by dsimp [φ] at hz ⊢; rw [hz, add_sub_cancel])⟩
  rw [rushingBiasKeyDist, ← Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hφ, PMF.map_comp]
  rfl

omit [AddCommGroup G] in
private theorem dens_filter_cast [Fintype G] (P : G → Bool) :
    ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) =
      ((Finset.univ.filter fun y : G => P y = true).card : ℝ) / Fintype.card G := by
  simp [Finset.dens]

private theorem uniform_prob_eq [Fintype G] (P : G → Bool) :
    ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
      ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, dens_filter_cast]
  congr 2

/-- Exact rushing bias in Joint-Feldman DKG: for every predicate `P` of density
`p = (univ.filter (P · = true)).dens`, when `a ↦ a • g` is surjective the rushing adversary forces
`P` on the resulting key with probability `2p - p² = p + p(1 - p)`. -/
theorem rushingBias_prob_eq [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal =
      2 * ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) -
        ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) ^ 2 := by
  classical
  let pos := Finset.univ.filter fun y : G => P y = true
  let neg := Finset.univ.filter fun y : G => P y = false
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsplit : (neg.card : ℝ) = Fintype.card G - pos.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (fun y : G => P y = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at h
    cast_linarith [h]
  have hpre : (Finset.univ.filter fun ab : G × G =>
      ab ∈ (fun ab : G × G => if P ab.2 = true then ab.2 else ab.1) ⁻¹' {y | P y = true}) =
      Finset.univ.filter fun ab : G × G => ¬ (ab.1 ∈ neg ∧ ab.2 ∈ neg) := by
    ext ⟨a, b⟩
    simp only [neg, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases ha : P a <;> cases hb : P b <;> simp [ha, hb]
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (G × G)))
    (fun ab : G × G => ab.1 ∈ neg ∧ ab.2 ∈ neg)
  have hprod : (Finset.univ.filter fun ab : G × G => ab.1 ∈ neg ∧ ab.2 ∈ neg) = neg ×ˢ neg := by
    ext ⟨a, b⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod] at hcompl
  have hcardR : ((Finset.univ.filter fun ab : G × G => ¬ (ab.1 ∈ neg ∧ ab.2 ∈ neg)).card : ℝ) =
      (Fintype.card G : ℝ) ^ 2 - (neg.card : ℝ) ^ 2 := by
    cast_nlinarith [hcompl]
  rw [rushingBiasKeyDist_eq_map_prod g hg P, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hpre, hcardR, hsplit,
    Fintype.card_prod, dens_filter_cast]
  field_simp
  push_cast
  ring

/-- The rushing bias over the uniform key is `p(1 - p)`. -/
theorem rushingBias_sub_uniform [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal -
        ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
      ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) *
        (1 - ((Finset.univ.filter fun y : G => P y = true).dens : ℝ)) := by
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P]
  ring

/-- Strict rushing bias: for every non-trivial predicate (`0 < |{y | P y}| < |G|`), the rushing
adversary strictly increases the probability of `P` by `p(1 - p) > 0`. -/
theorem rushingBias_gt_uniform [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool)
    (hpos : 0 < (Finset.univ.filter fun y => P y = true).card)
    (hlt : (Finset.univ.filter fun y => P y = true).card < Fintype.card G) :
    0 < ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) *
          (1 - ((Finset.univ.filter fun y : G => P y = true).dens : ℝ)) ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal <
        ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hp0 : 0 < ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) := by
    rw [dens_filter_cast]
    exact div_pos (by exact_mod_cast hpos) hN
  have hp1 : ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) < 1 := by
    rw [dens_filter_cast]
    exact (div_lt_one hN).2 (by exact_mod_cast hlt)
  have hb : 0 < ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) *
      (1 - ((Finset.univ.filter fun y : G => P y = true).dens : ℝ)) := mul_pos hp0 (by linarith)
  exact ⟨hb, by linarith [rushingBias_sub_uniform g hg P]⟩

/-- For every non-trivial predicate, the rushing key distribution is not uniform. -/
theorem rushingBiasKeyDist_ne_uniform [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool)
    (hpos : 0 < (Finset.univ.filter fun y => P y = true).card)
    (hlt : (Finset.univ.filter fun y => P y = true).card < Fintype.card G) :
    rushingBiasKeyDist F g P ≠ PMF.uniformOfFintype G := fun heq => by
  have hlt' := (rushingBias_gt_uniform g hg P hpos hlt).2
  rw [heq] at hlt'
  exact lt_irrefl _ hlt'

/-- Balanced predicates: when `2 |{y | P y}| = |G|`, the rushing adversary forces `P` with
probability `3/4` instead of `1/2`. -/
theorem rushingBias_balanced [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card = Fintype.card G) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal = 3 / 4 ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = 1 / 2 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hp : ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) = 1 / 2 := by
    rw [dens_filter_cast, div_eq_iff hN.ne']
    cast_linarith [hbal]
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P, hp]
  norm_num

/-- Odd-order near-balanced predicates: when `2 |{y | P y}| + 1 = |G|`, the rushing adversary
forces `P` with probability `(|G| - 1)(3|G| + 1) / (4|G|²)` instead of `(|G| - 1) / (2|G|)`. -/
theorem rushingBias_balanced_odd [Fintype F] [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card + 1 = Fintype.card G) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal =
        ((Fintype.card G : ℝ) - 1) * (3 * Fintype.card G + 1) / (4 * (Fintype.card G : ℝ) ^ 2) ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
        ((Fintype.card G : ℝ) - 1) / (2 * Fintype.card G) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hk : ((Finset.univ.filter fun y => P y = true).card : ℝ) =
      ((Fintype.card G : ℝ) - 1) / 2 := by
    cast_linarith [hbal]
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P, dens_filter_cast, hk]
  exact ⟨by field_simp; ring, by field_simp⟩

end JointFeldman

/-! ### Part 2: Phase-2 recovery and abstracted Phase-1 rushing `New-DKG` step -/

private theorem honest_nonempty {F Party : Type*} [Fintype Party] [DecidableEq Party] [Zero F]
    (params : Shamir.Params F Party) {I : Finset Party} (hI : I.card ≤ params.threshold) :
    (Finset.univ \ I).Nonempty := by
  rw [← Finset.card_pos, Finset.card_univ_sdiff]
  have := params.threshold_lt_card
  omega

/-! #### Aggregated secrets and commitments -/

/-- The joint secret `x = ∑_{i ∈ QUAL} z_i`. -/
@[expose] def jointSecret {F Party : Type*} [AddCommMonoid F] (QUAL : Finset Party)
    (z : Party → F) : F :=
  ∑ i ∈ QUAL, z i

section Correctness

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommMonoid G] [Module F G]

/-- The `New-DKG` public key `y = A_0 = ∑_{i ∈ QUAL} A_{i,0}`. -/
@[expose] def newDKGPublicKey {t : ℕ} (QUAL : Finset Party) (A : Party → Fin (t + 1) → G) : G :=
  ∑ i ∈ QUAL, A i 0

omit [Fintype Party] in
private theorem newDKGPublicKey_eq_jointSecret_smul {t : ℕ} (g : G) (QUAL : Finset Party)
    (z : Party → F) (A : Party → Fin (t + 1) → G) (hA : ∀ i ∈ QUAL, A i 0 = z i • g) :
    newDKGPublicKey QUAL A = jointSecret QUAL z • g := by
  rw [newDKGPublicKey, jointSecret, Finset.sum_smul]
  exact Finset.sum_congr rfl hA

end Correctness

/-! #### Phase-2 cheat recovery -/

section Recovery

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommMonoid G] [Module F G]

/-- Lagrange polynomial of degree `< T.card` interpolating `σ : T → F` on `T`. -/
@[expose] noncomputable def recoveryPoly (params : Shamir.Params F Party) (T : Finset Party)
    (σ : T → F) : _root_.Polynomial F :=
  open scoped Classical in
  Lagrange.interpolate T params.point fun i => if hi : i ∈ T then σ ⟨i, hi⟩ else 0

/-- Phase-2 Feldman commitments publicly recovered for a cheating dealer from shares `σ : T → F`.
-/
@[expose] noncomputable def recoveredCommit (params : Shamir.Params F Party) (g : G)
    (T : Finset Party) (σ : T → F) : Fin (params.threshold + 1) → G :=
  Shamir.Feldman.commitPoly params.threshold g (recoveryPoly params T σ)

/-- Phase-2 cheat-recovery uniqueness: if a dealer's Phase-1 shares on an authorized set `T` come
from a degree-`≤ t` polynomial `(tail, s)`, the publicly recovered commitments equal
`Shamir.Feldman.commit params g tail s`. -/
theorem newDKG_phase2_recovery_unique (params : Shamir.Params F Party) (g : G)
    {T : Finset Party} (hT : Shamir.authorized params T) (tail : Shamir.Randomness params)
    (s : F) :
    recoveredCommit params g T (fun j => Shamir.share params tail s j.val) =
      Shamir.Feldman.commit params g tail s := by
  classical
  rw [recoveredCommit, Shamir.Feldman.commit_eq_commitPoly]
  congr 1
  unfold recoveryPoly
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ params.point_injective.injOn ?_ fun i hi => by
    simp [hi, Shamir.share]
  exact lt_of_lt_of_le
    (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s _ tail)
    (by exact_mod_cast hT)

/-- Recovery under Pedersen verification: from `t + 1` share pairs verified against any Phase-1
Pedersen commitment vector `C`, the recovered Feldman commitments satisfy
`recoveredCommit_k + (recoveryPoly blinding).coeff k • h = C k` (via
`Shamir.Feldman.commit_entry_eq_sum_coeff_basis_smul`) and pass Feldman verification on every
share in `T`. -/
theorem newDKG_phase2_recovery_verifiable (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) {T : Finset Party}
    (hT : T.card = params.threshold + 1) (σ : T → Shamir.Pedersen.Share F)
    (hσ : ∀ i : T, Shamir.Pedersen.verifyShare params g h C i.val (σ i).value (σ i).blinding) :
    (∀ k, recoveredCommit params g T (fun i => (σ i).value) k +
        (recoveryPoly params T (fun i => (σ i).blinding)).coeff k.val • h = C k) ∧
      ∀ i : T, Shamir.Feldman.verifyShare params g
        (recoveredCommit params g T (fun i => (σ i).value)) i.val (σ i).value := by
  classical
  have hinj : Set.InjOn params.point (T : Set Party) := params.point_injective.injOn
  refine ⟨fun k => ?_, fun i => ?_⟩
  · rw [Shamir.Feldman.commit_entry_eq_sum_coeff_basis_smul params C hT k]
    simp only [recoveredCommit, Shamir.Feldman.commitPoly, recoveryPoly,
      Lagrange.interpolate_apply, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
      Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hj, ↓reduceDIte]
    rw [← (hσ ⟨j, hj⟩ : _ = _), smul_add, smul_smul, smul_smul, mul_comm _ (σ ⟨j, hj⟩).value,
      mul_comm _ (σ ⟨j, hj⟩).blinding]
  · have hdeg : (recoveryPoly params T fun j => (σ j).value).degree <
        (params.threshold + 1 : WithBot ℕ) := by
      rw [recoveryPoly]
      have hlt := Lagrange.degree_interpolate_lt
        (fun j => if hj : j ∈ T then (σ ⟨j, hj⟩).value else 0) hinj
      rw [hT] at hlt
      exact_mod_cast hlt
    rw [Shamir.Feldman.verifyShare, recoveredCommit,
      Shamir.Feldman.evalCommit_commitPoly g hdeg (params.point i.val),
      recoveryPoly, Lagrange.eval_interpolate_at_node _ hinj i.property]
    simp [i.property]

end Recovery

/-! #### Abstracted probabilistic Phase-1 model of `New-DKG` -/

section Experiment

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]

private noncomputable def dealerDealing (params : Shamir.Params F Party) (g h : G)
    (K : Finset Party) (c : DealerCoins params) :
    Shamir.Pedersen.Dealing F G K params.threshold where
  commitments := Shamir.Pedersen.commit params g h c.secretTail c.secret c.blindTail c.blind
  shares j :=
    ⟨Shamir.share params c.secretTail c.secret j.val,
     Shamir.share params c.blindTail c.blind j.val⟩

private def coinsEquiv (params : Shamir.Params F Party) :
    DealerCoins params ≃ F × (F × Shamir.Randomness params × Shamir.Randomness params) where
  toFun c := (c.secret, (c.blind, c.secretTail, c.blindTail))
  invFun | (s, b, st, bt) => ⟨s, st, b, bt⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

omit [DecidableEq Party] in
private theorem uniform_coins_bind_dealing {β : Type*} (params : Shamir.Params F Party) (g h : G)
    {K : Finset Party} (hK : K.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (k : F → Shamir.Pedersen.Dealing F G K params.threshold → PMF β) :
    ((PMF.uniformOfFintype (DealerCoins params)).bind fun c =>
        k c.secret (dealerDealing params g h K c)) =
      (PMF.uniformOfFintype F).bind fun s =>
        (Shamir.Pedersen.coalitionViewDist params g h K 0).bind (k s) := by
  have h_eq : ∀ s : F, (Shamir.Pedersen.coalitionViewDist params g h K 0).bind (k s) =
      (PMF.uniformOfFintype (F × Shamir.Randomness params × Shamir.Randomness params)).bind
        fun ⟨b, st, bt⟩ => k s (dealerDealing params g h K ⟨s, st, b, bt⟩) := fun s => by
    rw [Shamir.Pedersen.coalitionViewDist_eq params hh K hK 0 s,
      Shamir.Pedersen.coalitionViewDist, Shamir.Pedersen.dealDist, PMF.map_comp, PMF.bind_map]
    rfl
  simp_rw [h_eq]
  relabel_uniform (coinsEquiv params) with c

private theorem uniform_smul_shift {β γ : Type*} [Fintype G] (g : G)
    (hg : Function.Surjective fun a : F => a • g) (M : PMF β) (R : β → G) (f : β → G → γ) :
    ((PMF.uniformOfFintype F).bind fun s => M.map fun b => f b (s • g + R b)) =
      (PMF.uniformOfFintype G).bind fun y => M.map fun b => f b y := by
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm _ M, PMF.bind_comm _ M]
  refine congrArg M.bind (funext fun b => ?_)
  dsimp only [Function.comp_def]
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_add_right (R b) (fun y => PMF.pure (f b y)),
    ← uniform_map_smul g hg, PMF.bind_map]
  rfl

/-- Decisions of a rushing adversary at the end of the abstracted Phase 1. -/
structure Phase1Outcome (F Party : Type*) (t : ℕ) where
  /-- Qualified dealer set `QUAL`. -/
  qual : Finset Party
  /-- Effective constant terms `z_i` of the corrupted dealers' polynomials. -/
  secret : Party → F
  /-- Effective tail coefficients of the corrupted dealers' polynomials. -/
  tail : Party → Fin t → F

/-- Adversary's Phase-1 view: every honest dealer's `Pedersen.Dealing` restricted to `I`. -/
abbrev Phase1View (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  (Finset.univ \ I : Finset Party) → Shamir.Pedersen.Dealing F G I params.threshold

/-- Rushing Phase-1 adversary: randomized, computationally unbounded map from `Phase1View` to
`Phase1Outcome`. -/
abbrev Adversary (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  Phase1View params G I → PMF (Phase1Outcome F Party params.threshold)

/-- Phase-1 view generated by the dealers' coins `ω`. -/
@[expose] noncomputable def phase1View (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (ω : Party → DealerCoins params) : Phase1View params G I :=
  fun i =>
    { commitments := Shamir.Pedersen.commit params g h (ω i.val).secretTail (ω i.val).secret
        (ω i.val).blindTail (ω i.val).blind
      shares j :=
        ⟨Shamir.share params (ω i.val).secretTail (ω i.val).secret j.val,
         Shamir.share params (ω i.val).blindTail (ω i.val).blind j.val⟩ }

/-- Dealer `i`'s secret: chosen by `out` for `i ∈ I`, from `ω` otherwise. -/
@[expose] def dealerSecret (params : Shamir.Params F Party) (I : Finset Party)
    (ω : Party → DealerCoins params) (out : Phase1Outcome F Party params.threshold) (i : Party) :
    F :=
  if i ∈ I then out.secret i else (ω i).secret

/-- Dealer `i`'s tail coefficients: chosen by `out` for `i ∈ I`, from `ω` otherwise. -/
@[expose] def dealerTail (params : Shamir.Params F Party) (I : Finset Party)
    (ω : Party → DealerCoins params) (out : Phase1Outcome F Party params.threshold) (i : Party) :
    Shamir.Randomness params :=
  if i ∈ I then out.tail i else (ω i).secretTail

/-- Phase-2 Feldman commitments of every dealer. -/
@[expose] def phase2Commit (params : Shamir.Params F Party) (g : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (out : Phase1Outcome F Party params.threshold) :
    Party → Fin (params.threshold + 1) → G :=
  fun i => Shamir.Feldman.commit params g (dealerTail params I ω out i)
    (dealerSecret params I ω out i)

/-- Type-(iv) abstraction premise: the adversary never disqualifies an honest dealer. -/
@[expose] def KeepsHonest {params : Shamir.Params F Party} {I : Finset Party}
    (adv : Adversary params G I) : Prop :=
  ∀ v, ∀ out ∈ (adv v).support, Finset.univ \ I ⊆ out.qual

/-- Law of the abstracted Phase-1 `New-DKG` joint secret `∑_{i ∈ QUAL} z_i` against `adv`. -/
@[expose] noncomputable def jointSecretDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (adv : Adversary params G I) : PMF F :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      jointSecret out.qual (dealerSecret params I ω out)

/-- Law of the abstracted Phase-1 `New-DKG` public key `∑_{i ∈ QUAL} A_{i,0}` against `adv`. -/
@[expose] noncomputable def publicKeyDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (adv : Adversary params G I) : PMF G :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      newDKGPublicKey out.qual (phase2Commit params g I ω out)

private noncomputable def viewWith (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (i₀ : Party)
    (v : Shamir.Pedersen.Dealing F G I params.threshold) : Phase1View params G I :=
  fun i => if i.val = i₀ then v else dealerDealing params g h I (ω i.val)

omit [Fintype F] in
private theorem phase1View_update (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (i₀ : Party) (x : DealerCoins params) :
    phase1View params g h I (Function.update ω i₀ x) =
      viewWith params g h I ω i₀ (dealerDealing params g h I x) := by
  funext i
  by_cases hi : i.val = i₀ <;> simp [phase1View, viewWith, dealerDealing, hi]

omit [Fintype F] in
private theorem phase2Commit_update_of_ne (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (ω : Party → DealerCoins params)
    (out : Phase1Outcome F Party params.threshold) {i₀ k : Party} (x : DealerCoins params)
    (hk : k ≠ i₀) :
    phase2Commit params g I (Function.update ω i₀ x) out k = phase2Commit params g I ω out k := by
  simp [phase2Commit, dealerSecret, dealerTail, Function.update_of_ne hk]

omit [Fintype F] in
private theorem phase2Commit_update_self (params : Shamir.Params F Party) (g : G)
    {I : Finset Party} (ω : Party → DealerCoins params)
    (out : Phase1Outcome F Party params.threshold) {i₀ : Party} (hi₀ : i₀ ∉ I)
    (x : DealerCoins params) :
    phase2Commit params g I (Function.update ω i₀ x) out i₀ =
      Shamir.Feldman.commit params g x.secretTail x.secret := by
  simp [phase2Commit, dealerSecret, dealerTail, hi₀]

/-- **Intermediate abstracted-Phase-1 step** toward GJKR / `[BonehShoup2023]` Theorem 22.12
(tracked under #5684; **not** full GJKR `New-DKG` security): exact uniformity of the abstracted
`New-DKG` joint secret against every randomized, computationally unbounded, rushing Phase-1
adversary satisfying `KeepsHonest`, whenever `|I| ≤ params.threshold` and `h = γ • g` with
`γ ≠ 0`. -/
theorem newDKGPhase1_jointSecret_uniform_of_keepsHonest (params : Shamir.Params F Party) (g h : G)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    jointSecretDist params g h I adv = PMF.uniformOfFintype F := by
  obtain ⟨i₀, hi₀⟩ := honest_nonempty params hI
  have hi₀I : i₀ ∉ I := (Finset.mem_sdiff.mp hi₀).2
  rw [jointSecretDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i₀) (fun _ _ => rfl)]
  drop_uniform with ω
  let K : Shamir.Pedersen.Dealing F G I params.threshold → PMF F := fun v =>
    (adv (viewWith params g h I ω i₀ v)).map fun out =>
      jointSecret (out.qual.erase i₀) (dealerSecret params I ω out)
  have hx : ∀ x : DealerCoins params,
      ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
        jointSecret out.qual (dealerSecret params I (Function.update ω i₀ x) out)) =
        (K (dealerDealing params g h I x)).map (x.secret + ·) := fun x => by
    rw [phase1View_update, PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun out hout => ?_
    change ∑ k ∈ out.qual, dealerSecret params I (Function.update ω i₀ x) out k =
      x.secret + ∑ k ∈ out.qual.erase i₀, dealerSecret params I ω out k
    rw [← Finset.add_sum_erase _ _ (hadv _ out hout hi₀)]
    congr 1
    · simp [dealerSecret, hi₀I]
    · exact Finset.sum_congr rfl fun k hk => by
        simp [dealerSecret, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [hx]
  rw [uniform_coins_bind_dealing params g h hI hh (fun s v => (K v).map (s + ·))]
  simp_rw [← PMF.map_bind]
  have h1 : Function.Surjective fun a : F => a • (1 : F) := fun a => ⟨a, by simp⟩
  simpa only [id, smul_eq_mul, mul_one, PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure]
    using uniform_smul_shift (1 : F) h1
      ((Shamir.Pedersen.coalitionViewDist params g h I 0).bind K) id (fun _ y => y)

/-- **Intermediate abstracted-Phase-1 step** toward GJKR / `[BonehShoup2023]` Theorem 22.12
(tracked under #5684; **not** full GJKR `New-DKG` security): exact uniformity of the abstracted
`New-DKG` public key against every rushing Phase-1 adversary satisfying `KeepsHonest`, whenever
`a ↦ a • g` is surjective and `h = γ • g` with `γ ≠ 0`. -/
theorem newDKGPhase1_publicKey_uniform_of_keepsHonest [Fintype G] (params : Shamir.Params F Party)
    (g h : G) (hg : Function.Surjective fun a : F => a • g)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    publicKeyDist params g h I adv = PMF.uniformOfFintype G := by
  have hmap : publicKeyDist params g h I adv = (jointSecretDist params g h I adv).map (· • g) := by
    rw [publicKeyDist, jointSecretDist, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ω => ?_)
    rw [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun out =>
      newDKGPublicKey_eq_jointSecret_smul g out.qual _ _ fun _ _ => Shamir.Feldman.commit_zero ..)
  rw [hmap, newDKGPhase1_jointSecret_uniform_of_keepsHonest params g h hI hh adv hadv]
  exact uniform_map_smul g hg

/-! #### Zero-error simulation of the adversary's view from the public key -/

/-- Complete view of the rushing Phase-1 `New-DKG` adversary: Phase-1 view, its own Phase-1
decisions, and honest dealers' Phase-2 Feldman commitments (omitting honest parties' outputs). -/
@[ext] structure AdvView (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) where
  /-- Honest dealers' Phase-1 Pedersen dealings restricted to `I`. -/
  phase1 : Phase1View params G I
  /-- Adversary's Phase-1 decisions (`QUAL` and corrupt effective polynomials). -/
  outcome : Phase1Outcome F Party params.threshold
  /-- Honest dealers' Phase-2 Feldman commitments. -/
  phase2 : (Finset.univ \ I : Finset Party) → Fin (params.threshold + 1) → G

/-- Joint law of `(view, publicKey)` in the abstracted Phase-1 `New-DKG` execution. -/
@[expose] noncomputable def realViewKeyDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (adv : Adversary params G I) : PMF (AdvView params G I × G) :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      (⟨phase1View params g h I ω, out, fun i => phase2Commit params g I ω out i.val⟩,
        newDKGPublicKey out.qual (phase2Commit params g I ω out))

/-- GJKR simulator's Phase-2 broadcasts on target key `y`: every honest dealer `i ≠ i₀` commits
honestly, while `i₀`'s Feldman commitments are interpolated via `Shamir.Feldman.interpCoeffCommit`
from `y - ∑_{k ∈ QUAL \ {i₀}} A_{k,0}` and `i₀`'s Phase-1 shares on `J ⊇ I` (`|J| = t`). -/
@[expose] noncomputable def simPhase2Commit (params : Shamir.Params F Party) (g : G)
    (I J : Finset Party) (i₀ : Party) (ω : Party → DealerCoins params)
    (out : Phase1Outcome F Party params.threshold) (y : G) :
    (Finset.univ \ I : Finset Party) → Fin (params.threshold + 1) → G :=
  fun i => if i.val = i₀ then
      Shamir.Feldman.interpCoeffCommit params J
        (y - ∑ k ∈ out.qual.erase i₀, phase2Commit params g I ω out k 0)
        (fun j => if _ : j ∈ J then
          Shamir.share params (ω i₀).secretTail (ω i₀).secret j • g else 0)
    else phase2Commit params g I ω out i.val

/-- GJKR simulator on target public key `y` (abstracted Phase-1 step). -/
@[expose] noncomputable def simViewDist (params : Shamir.Params F Party) (g h : G)
    (I J : Finset Party) (i₀ : Party) (adv : Adversary params G I) (y : G) :
    PMF (AdvView params G I) :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      ⟨phase1View params g h I ω, out, simPhase2Commit params g I J i₀ ω out y⟩

private noncomputable def honestCommitsWith (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (ω : Party → DealerCoins params) (i₀ : Party)
    (out : Phase1Outcome F Party params.threshold) (a : Fin (params.threshold + 1) → G) :
    (Finset.univ \ I : Finset Party) → Fin (params.threshold + 1) → G :=
  fun i => if i.val = i₀ then a else phase2Commit params g I ω out i.val

private def restKey (params : Shamir.Params F Party) (g : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (i₀ : Party) (out : Phase1Outcome F Party params.threshold) :
    G :=
  ∑ k ∈ out.qual.erase i₀, phase2Commit params g I ω out k 0

private def projDealing {params : Shamir.Params F Party} {I J : Finset Party} (hIJ : I ⊆ J)
    (w : Shamir.Pedersen.Dealing F G J params.threshold) :
    Shamir.Pedersen.Dealing F G I params.threshold where
  commitments := w.commitments
  shares j := w.shares ⟨j.val, hIJ j.property⟩

private noncomputable def simPair (params : Shamir.Params F Party) (g h : G)
    {I J : Finset Party} (hIJ : I ⊆ J) (i₀ : Party) (ω : Party → DealerCoins params)
    (w : Shamir.Pedersen.Dealing F G J params.threshold)
    (out : Phase1Outcome F Party params.threshold) (y : G) : AdvView params G I × G :=
  (⟨viewWith params g h I ω i₀ (projDealing hIJ w), out,
    honestCommitsWith params g I ω i₀ out
      (Shamir.Feldman.interpCoeffCommitOfShares params g J (y - restKey params g I ω i₀ out)
        (fun l => (w.shares l).value))⟩, y)

private noncomputable def simBody (params : Shamir.Params F Party) (g h : G)
    {I J : Finset Party} (hIJ : I ⊆ J) (i₀ : Party) (adv : Adversary params G I)
    (ω : Party → DealerCoins params) (w : Shamir.Pedersen.Dealing F G J params.threshold)
    (y : G) : PMF (AdvView params G I × G) :=
  (adv (viewWith params g h I ω i₀ (projDealing hIJ w))).map fun out =>
    simPair params g h hIJ i₀ ω w out y

omit [Fintype F] in
private theorem realBody_eq (params : Shamir.Params F Party) (g h : G) {I J : Finset Party}
    (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card) {i₀ : Party} (hi₀ : i₀ ∉ I)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) (ω : Party → DealerCoins params)
    (x : DealerCoins params) :
    ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
      (⟨phase1View params g h I (Function.update ω i₀ x), out,
        fun i => phase2Commit params g I (Function.update ω i₀ x) out i.val⟩,
        newDKGPublicKey out.qual (phase2Commit params g I (Function.update ω i₀ x) out))) =
      (adv (viewWith params g h I ω i₀ (projDealing hIJ (dealerDealing params g h J x)))).map
        fun out => simPair params g h hIJ i₀ ω (dealerDealing params g h J x) out
          (x.secret • g + restKey params g I ω i₀ out) := by
  have hsim : Shamir.Feldman.interpCoeffCommitOfShares params g J (x.secret • g)
      (fun l => ((dealerDealing params g h J x).shares l).value) =
      Shamir.Feldman.commit params g x.secretTail x.secret :=
    Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ x.secret x.secretTail
  rw [phase1View_update]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun out hout => ?_
  have hq : i₀ ∈ out.qual := hadv _ out hout (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩)
  refine Prod.ext (AdvView.ext rfl rfl (funext fun i => ?_)) ?_
  · simp only [simPair, add_sub_cancel_right, hsim, honestCommitsWith]
    split_ifs with hi
    · subst hi; exact phase2Commit_update_self params g ω out hi₀ x
    · exact phase2Commit_update_of_ne params g I ω out x hi
  · simp only [simPair, newDKGPublicKey, restKey]
    rw [← Finset.add_sum_erase _ _ hq, phase2Commit_update_self params g ω out hi₀ x,
      Shamir.Feldman.commit_zero]
    exact congrArg (x.secret • g + ·) (Finset.sum_congr rfl fun k hk =>
      congrFun (phase2Commit_update_of_ne params g I ω out x (Finset.ne_of_mem_erase hk)) 0)

omit [Fintype F] in
private theorem simBody_eq (params : Shamir.Params F Party) (g h : G) {I J : Finset Party}
    (hIJ : I ⊆ J) (i₀ : Party) (adv : Adversary params G I) (ω : Party → DealerCoins params)
    (x : DealerCoins params) (y : G) :
    ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
      (⟨phase1View params g h I (Function.update ω i₀ x), out,
        simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y⟩ :
        AdvView params G I)).map (·, y) =
      simBody params g h hIJ i₀ adv ω (dealerDealing params g h J x) y := by
  rw [PMF.map_comp, phase1View_update]
  refine congrArg (PMF.map · _) (funext fun out => Prod.ext (AdvView.ext rfl rfl (funext fun i =>
    ?_)) rfl)
  simp only [Function.comp_apply, simPair, simPhase2Commit, honestCommitsWith]
  split_ifs with hi
  · have hrest : ∑ k ∈ out.qual.erase i₀,
        phase2Commit params g I (Function.update ω i₀ x) out k 0 = restKey params g I ω i₀ out :=
      Finset.sum_congr rfl fun k hk =>
        congrFun (phase2Commit_update_of_ne params g I ω out x (Finset.ne_of_mem_erase hk)) 0
    simp only [dealerDealing, hrest, Function.update_self]
    rfl
  · exact phase2Commit_update_of_ne params g I ω out x hi

/-- **Intermediate abstracted-Phase-1 step** toward GJKR / `[BonehShoup2023]` Theorem 22.12
(tracked under #5684; **not** full GJKR `New-DKG` security): zero-error joint simulatability of
the abstracted Phase-1 adversary view and public key from a uniformly random public key against
every rushing Phase-1 adversary satisfying `KeepsHonest`, whenever `I ⊆ J`,
`|J| = params.threshold`, `i₀ ∉ I`, `a ↦ a • g` is surjective, and `h = γ • g` with `γ ≠ 0`. -/
theorem newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest [Fintype G]
    (params : Shamir.Params F Party) (g h : G) (hg : Function.Surjective fun a : F => a • g)
    (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g) {I J : Finset Party} (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {i₀ : Party} (hi₀ : i₀ ∉ I)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    realViewKeyDist params g h I adv =
      (PMF.uniformOfFintype G).bind fun y =>
        (simViewDist params g h I J i₀ adv y).map (·, y) := by
  have hreal : ∀ ω : Party → DealerCoins params,
      ((PMF.uniformOfFintype (DealerCoins params)).bind fun x =>
        (adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          (⟨phase1View params g h I (Function.update ω i₀ x), out,
            fun i => phase2Commit params g I (Function.update ω i₀ x) out i.val⟩,
            newDKGPublicKey out.qual (phase2Commit params g I (Function.update ω i₀ x) out))) =
        (Shamir.Pedersen.coalitionViewDist params g h J 0).bind fun w =>
          (PMF.uniformOfFintype G).bind fun y => simBody params g h hIJ i₀ adv ω w y := fun ω => by
    simp_rw [realBody_eq params g h hIJ hJ.ge hi₀ adv hadv ω]
    rw [uniform_coins_bind_dealing params g h hJ.le hh (fun s w =>
      (adv (viewWith params g h I ω i₀ (projDealing hIJ w))).map fun out =>
        simPair params g h hIJ i₀ ω w out (s • g + restKey params g I ω i₀ out))]
    pmf_swap
    rename_i w
    exact uniform_smul_shift g hg (adv (viewWith params g h I ω i₀ (projDealing hIJ w)))
      (restKey params g I ω i₀) (simPair params g h hIJ i₀ ω w)
  have hsim : ∀ (ω : Party → DealerCoins params) (y : G),
      ((PMF.uniformOfFintype (DealerCoins params)).bind fun x =>
        ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          (⟨phase1View params g h I (Function.update ω i₀ x), out,
            simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y⟩ :
            AdvView params G I)).map (·, y)) =
        (Shamir.Pedersen.coalitionViewDist params g h J 0).bind fun w =>
          simBody params g h hIJ i₀ adv ω w y := fun ω y => by
    simp_rw [simBody_eq params g h hIJ i₀ adv ω _ y]
    rw [uniform_coins_bind_dealing params g h hJ.le hh
      (fun _ w => simBody params g h hIJ i₀ adv ω w y), PMF.bind_const]
  rw [realViewKeyDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i₀) (fun _ _ => rfl)]
  simp_rw [hreal]
  have hrhs : ∀ y : G, (simViewDist params g h I J i₀ adv y).map (·, y) =
      (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
        (Shamir.Pedersen.coalitionViewDist params g h J 0).bind fun w =>
          simBody params g h hIJ i₀ adv ω w y := fun y => by
    rw [simViewDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (fun _ => i₀) (fun _ _ => rfl), PMF.map_bind]
    simp_rw [PMF.map_bind, hsim]
  simp_rw [hrhs]
  rw [PMF.bind_comm (PMF.uniformOfFintype G)]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

/-- **Intermediate abstracted-Phase-1 step** toward GJKR / `[BonehShoup2023]` Theorem 22.12
(tracked under #5684; **not** full GJKR `New-DKG` security): zero-error conditional simulation of
the abstracted Phase-1 view, `Pr_real[view = v ∧ key = y] = |G|⁻¹ * Pr_sim(y)[view = v]`. -/
theorem newDKGPhase1_viewDist_eq_simDist_of_keepsHonest [Fintype G]
    (params : Shamir.Params F Party) (g h : G) (hg : Function.Surjective fun a : F => a • g)
    (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g) {I J : Finset Party} (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {i₀ : Party} (hi₀ : i₀ ∉ I)
    (adv : Adversary params G I) (hadv : KeepsHonest adv)
    (v : AdvView params G I) (y : G) :
    realViewKeyDist params g h I adv (v, y) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * simViewDist params g h I J i₀ adv y v := by
  rw [newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest params g h hg hh hIJ hJ hi₀ adv hadv,
    Probability.PMF.bind_map_apply_eq_of_unique (a₀ := y) (b₀ := v) _ rfl
      fun _ _ _ _ h => (Prod.mk.inj h).symm,
    PMF.uniformOfFintype_apply]

end Experiment

end Cslib.Crypto.Protocols.Threshold.DKG.GJKR
