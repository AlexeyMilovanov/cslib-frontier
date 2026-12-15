/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Crypto.Computational.LinearEncryption.DLIN
public import CslibFrontier.Crypto.Computational.LinearEncryption.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Chosen-Plaintext Security of Boneh–Boyen–Shacham Linear Encryption

This module proves word-level IND-CPA, bitwise word-IND-CPA (`Encryption.WordINDCPA`), and
chosen-plaintext oracle security (`Encryption.WordINDCPAOracle`) for Boneh–Boyen–Shacham Linear
Encryption ([BonehBoyenShacham2004], Section 3.2.1, p. 4 of the authors' copy; `linearKeyGenProb`,
`linearEncryptGroupProb`, `linearBitEncryptProb`, `linearWordEncryptProb`) under Decision Linear
(`DLIN`) (and thus under `DDH` via `DDH.dlin`).

## Main definitions

* `Cslib.Crypto.LinearEncryption.cpaToDLINDistinguisher`: 1-call uniform strict-PPT DLIN
  distinguisher simulating an IND-CPA adversary against Linear Encryption.

## Main results

* `Cslib.Crypto.LinearEncryption.isPPT_cpaToDLINDistinguisher`: uniform strict-PPT certificate for
  `cpaToDLINDistinguisher`.
* `Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le`: explicit quantitative CPA-to-DLIN
  reduction bound.
* `Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb`: security under
  `DLIN`.
-/

public section

namespace Cslib.Crypto.LinearEncryption

open Probability Turing.MultiTapeTM PrimeOrderGroupFamily Encryption
open scoped ENNReal NNReal

section KeyTripleDistribution

private noncomputable def keyExpTriplePMF (q : ℕ) [NeZero q] :
    PMF (ZMod q × ZMod q × ZMod q) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (ZMod q)).bind fun y =>
      (PMF.uniformOfFintype (ZMod q)).bind fun z =>
        PMF.pure (y * z, x * z, x * y * z)

private theorem keyExpTriplePMF_apply_nz (q : ℕ) [Fact q.Prime]
    {u v h : ZMod q} (hu : u ≠ 0) (hv : v ≠ 0) (hh : h ≠ 0) :
    keyExpTriplePMF q (u, v, h) = (q : ℝ≥0∞)⁻¹ ^ 3 := by
  have huniq (x y z : ZMod q) :
      (u, v, h) = (y * z, x * z, x * y * z) ↔
        x = h * u⁻¹ ∧ y = h * v⁻¹ ∧ z = u * v * h⁻¹ := by
    refine ⟨?_, ?_⟩ <;> simp only [Prod.mk.injEq]
    · rintro ⟨rfl, rfl, rfl⟩
      have hx : x ≠ 0 := fun h0 => by simp [h0] at hh
      have hy : y ≠ 0 := fun h0 => by simp [h0] at hh
      have hz : z ≠ 0 := fun h0 => by simp [h0] at hh
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
  rw [show (q : ℝ≥0∞)⁻¹ ^ 3 =
      (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * 1)) by ring]
  simp only [keyExpTriplePMF, PMF.bind_apply, PMF.pure_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, ZMod.card, ← Finset.mul_sum]
  congr 3
  rw [Finset.sum_eq_single (h * u⁻¹) (fun x _ hx => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun z _ => by simp [(huniq x y z).not.mpr (fun h0 => hx h0.1)])
    (by simp)]
  rw [Finset.sum_eq_single (h * v⁻¹) (fun y _ hy => Finset.sum_eq_zero fun z _ => by
      simp [(huniq (h * u⁻¹) y z).not.mpr (fun h0 => hy h0.2.1)])
    (by simp)]
  rw [Finset.sum_eq_single (u * v * h⁻¹) (fun z _ hz => by
      simp [(huniq (h * u⁻¹) (h * v⁻¹) z).not.mpr (fun h0 => hz h0.2.2)])
    (by simp)]
  simp [(huniq _ _ _).mpr ⟨rfl, rfl, rfl⟩]

private def badTriples (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q × ZMod q) :=
  Finset.univ.filter fun p => p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0

private theorem badTriple_card_le (q : ℕ) [Fact q.Prime] :
    ((badTriples q).card : ℝ) ≤ 3 * q ^ 2 := by
  let f1 (yz : ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q := (0, yz.1, yz.2)
  let f2 (xz : ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q := (xz.1, 0, xz.2)
  let f3 (xy : ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q := (xy.1, xy.2, 0)
  have hsub : badTriples q ⊆
      Finset.image f1 Finset.univ ∪
        (Finset.image f2 Finset.univ ∪ Finset.image f3 Finset.univ) := by
    intro ⟨a, b, c⟩ h
    simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with rfl | rfl | rfl <;> simp [f1, f2, f3]
  have hcard {f : ZMod q × ZMod q → ZMod q × ZMod q × ZMod q} :
      (Finset.image f Finset.univ).card ≤ q ^ 2 :=
    Finset.card_image_le.trans (by simp [ZMod.card, sq])
  exact_mod_cast (by finset_card [hsub, hcard (f := f1), hcard (f := f2), hcard (f := f3)] :
    (badTriples q).card ≤ 3 * q ^ 2)

private theorem closeTo_keyExpTriple_uniform (q : ℕ) [Fact q.Prime] :
    CloseTo (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)) (keyExpTriplePMF q)
      ((3 / (q : ℝ≥0) : ℝ≥0)) := by
  let bad : Set (ZMod q × ZMod q × ZMod q) := {p | p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0}
  refine (CloseTo.of_le_off_event bad fun ⟨u, v, h⟩ hp => ?_).mono ?_
  · simp only [bad, Set.mem_ofPred_eq, not_or] at hp
    rw [keyExpTriplePMF_apply_nz q hp.1 hp.2.1 hp.2.2, PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_prod, ZMod.card,
      show q * (q * q) = q ^ 3 by ring, Nat.cast_pow, ENNReal.inv_pow]
  · rw [PMF.toOuterMeasure_apply, show (bad : Set (ZMod q × ZMod q × ZMod q)) = badTriples q from
        by ext p; simp [bad, badTriples], tsum_fintype]
    simp only [Finset.mem_coe, Set.indicator_apply, PMF.uniformOfFintype_apply, Fintype.card_prod,
      ZMod.card, show q * (q * q) = q ^ 3 by ring, Nat.cast_pow, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    have hfin : ((badTriples q).card : ENNReal) * ((q : ENNReal) ^ 3)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.mpr (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)))
    have hcard := badTriple_card_le q
    ennreal_to_real
    calc ((badTriples q).card : ℝ) * ((q : ℝ) ^ 3)⁻¹
        ≤ (3 * (q : ℝ) ^ 2) * ((q : ℝ) ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 / (q : ℝ) := by field_simp

end KeyTripleDistribution

section CPAToDLIN

variable (F : PrimeOrderGroupFamily)

/-- Uniform strict-PPT DLIN distinguisher built from an IND-CPA adversary against
Boneh–Boyen–Shacham Linear Encryption: embeds the DLIN challenge `(u, v, h)` into the public key
`encodeLinearPublicKey F d u v h` and the challenge tuple `(t₁, t₂, t₃)` into the challenge
ciphertext `(encode t₁, encode t₂, encodeMsg d m + encode t₃)`. -/
@[expose] noncomputable def cpaToDLINDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : DLINDistinguisher F :=
  fun n d u v h t₁ t₂ t₃ => do
    let pk := encodeLinearPublicKey F d u v h
    let choice ← adversary.choose n pk
    if valid n pk choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let t₃' := F.add (d, encodeMsg d m, F.encode d t₃)
      let ct := encProd encBits (encProd encBits encBits)
        (F.encode d t₁, F.encode d t₂, t₃')
      adversary.guess n choice.state ct
    else
      return false

/-- `cpaToDLINDistinguisher` is uniform strict PPT whenever `valid`, `encodeMsg`, and `adversary`
are computable / uniform strict PPT. -/
theorem isPPT_cpaToDLINDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (cpaToDLINDistinguisher F valid encodeMsg adversary bit).IsPPT := by
  realize_ppt [DLINDistinguisher.IsPPT, cpaToDLINDistinguisher, encodeLinearPublicKey]

private noncomputable def idealCPAGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game :=
  let q := F.order (d n); let g := F.generator (d n)
  (keyExpTriplePMF q).bind fun ⟨xu, xv, xh⟩ =>
    let pk := encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g)
    (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
      if valid n pk choice.msg₀ choice.msg₁ then
        let m := if bit then choice.msg₁ else choice.msg₀
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            let ct := encProd encBits (encProd encBits encBits)
              (F.encode (d n) (α • (xu • g)), F.encode (d n) (β • (xv • g)),
                F.add (d n, encodeMsg (d n) m, F.encode (d n) ((α + β) • (xh • g))))
            ProbComp.eval (adversary.guess n choice.state ct)
      else
        PMF.pure false

private noncomputable def cpaTail {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (x y z : ZMod (F.order (d n))) : Game :=
  let g := F.generator (d n)
  let pk := encodeLinearPublicKey F (d n) ((y * z) • g) ((x * z) • g) ((x * y * z) • g)
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) (α • ((y * z) • g)), F.encode (d n) (β • ((x * z) • g)),
              F.add (d n, encodeMsg (d n) m, F.encode (d n) ((α + β) • ((x * y * z) • g))))
          ProbComp.eval (adversary.guess n choice.state ct)
    else
      PMF.pure false

private theorem advantage_gameOn_cpaMid_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F encodeMsg d) adversary bit n))
      ((ProbComp.eval (F.sampleExp n (d n))).bind fun x =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun y =>
          (ProbComp.eval (F.sampleExp n (d n))).bind fun z =>
            cpaTail F valid encodeMsg d adversary bit n x y z) ≤ 2 / 2 ^ n := by
  dsimp only [Encryption.gameOn, linearKeyGenProb, linearEncryptGroupProb,
    encodeLinearPublicKey, cpaTail]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval,
    undelimit_encProd, dropDelimited_encProd, encBits_apply, F.smul_encode, Nat.cast_add,
    PMF.bind_bind, PMF.pure_bind]
  peel_binds x y z choice
  by_cases hv :
      valid n (encodeLinearPublicKey F (d n)
          (((y : ZMod (F.order (d n))) * (z : ZMod (F.order (d n)))) • F.generator (d n))
          (((x : ZMod (F.order (d n))) * (z : ZMod (F.order (d n)))) • F.generator (d n))
          (((x : ZMod (F.order (d n))) * (y : ZMod (F.order (d n))) *
            (z : ZMod (F.order (d n)))) • F.generator (d n)))
        choice.msg₀ choice.msg₁ = true
  · dsimp only [encodeLinearPublicKey] at hv
    simp only [hv, ↓reduceIte]
    exact F.advantage_bind_sampleExp_pair_le n (d n) fun α β =>
      let m := if bit = true then choice.msg₁ else choice.msg₀
      let ct := encProd encBits (encProd encBits encBits)
        (F.encode (d n) (α • (((y : ZMod (F.order (d n))) *
            (z : ZMod (F.order (d n)))) • F.generator (d n))),
         F.encode (d n) (β • (((x : ZMod (F.order (d n))) *
            (z : ZMod (F.order (d n)))) • F.generator (d n))),
         F.add (d n, encodeMsg (d n) m,
           F.encode (d n) ((α + β) • (((x : ZMod (F.order (d n))) *
            (y : ZMod (F.order (d n))) * (z : ZMod (F.order (d n)))) • F.generator (d n)))))
      ProbComp.eval (adversary.guess n choice.state ct)
  · dsimp only [encodeLinearPublicKey] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

private theorem advantage_gameOn_idealCPAGame_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F encodeMsg d) adversary bit n))
      (idealCPAGame F valid encodeMsg d adversary bit n) ≤ 5 / 2 ^ n := by
  let q := F.order (d n)
  let mid : Game :=
    (ProbComp.eval (F.sampleExp n (d n))).bind fun x =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun y =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun z =>
          cpaTail F valid encodeMsg d adversary bit n x y z
  have h1 := advantage_gameOn_cpaMid_le F valid encodeMsg d adversary bit n
  have h2 : Game.advantage mid (idealCPAGame F valid encodeMsg d adversary bit n) ≤ 3 / 2 ^ n := by
    have hideal : idealCPAGame F valid encodeMsg d adversary bit n =
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).bind fun z =>
              cpaTail F valid encodeMsg d adversary bit n x y z := by
      dsimp only [idealCPAGame, keyExpTriplePMF, cpaTail, q]
      simp only [PMF.bind_bind, PMF.pure_bind]
    rw [hideal]
    exact F.advantage_bind_sampleExp_triple_le n (d n) (cpaTail F valid encodeMsg d adversary bit n)
  exact (Game.advantage_triangle _ mid _).trans
    ((add_le_add h1 h2).trans_eq (by rw [← add_div]; norm_num))

private theorem advantage_idealCPAGame_dlinReal_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage (idealCPAGame F valid encodeMsg d adversary bit n)
      (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n) ≤
      3 / (F.order (d n) : ℝ≥0) := by
  let q := F.order (d n)
  let g := F.generator (d n)
  let K (p : ZMod q × ZMod q × ZMod q) : Game :=
    let pk := encodeLinearPublicKey F (d n) (p.1 • g) (p.2.1 • g) (p.2.2 • g)
    (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
      if valid n pk choice.msg₀ choice.msg₁ then
        let m := if bit then choice.msg₁ else choice.msg₀
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            let ct := encProd encBits (encProd encBits encBits)
              (F.encode (d n) (α • (p.1 • g)), F.encode (d n) (β • (p.2.1 • g)),
                F.add (d n, encodeMsg (d n) m, F.encode (d n) ((α + β) • (p.2.2 • g))))
            ProbComp.eval (adversary.guess n choice.state ct)
      else
        PMF.pure false
  have hL : idealCPAGame F valid encodeMsg d adversary bit n = (keyExpTriplePMF q).bind K := by
    dsimp only [idealCPAGame, keyExpTriplePMF, K]
  have hR : dlinRealGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
      (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)).bind K := by
    have hprod : (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)).bind K =
        (PMF.uniformOfFintype (ZMod q)).bind fun xu =>
          (PMF.uniformOfFintype (ZMod q)).bind fun xv =>
            (PMF.uniformOfFintype (ZMod q)).bind fun xh => K (xu, xv, xh) := by
      rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
      simp only [pmf_norm]
    rw [hprod]
    dsimp only [dlinRealGame, Game.withSetup, dlinRealExperiment, cpaToDLINDistinguisher, q, g]
    simp only [PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      apply_ite ProbComp.eval]
    peel_binds xu xv xh
    dsimp only [K, g]
    pmf_swap with choice
    by_cases hv :
        valid n (encodeLinearPublicKey F (d n) (xu • F.generator (d n))
            (xv • F.generator (d n)) (xh • F.generator (d n)))
          choice.msg₀ choice.msg₁ = true
    · simp only [hv, ↓reduceIte]
      peel_binds a b
      simp only [mul_smul]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  rw [hL, hR]
  exact Game.advantage_bind_le_of_closeTo (closeTo_keyExpTriple_uniform q).symm K

private noncomputable def dlinRandomBranch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (xh : ZMod (F.order (d n))) (bit : Bool) : Game :=
  let q := F.order (d n); let g := F.generator (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun xu =>
    (PMF.uniformOfFintype (ZMod q)).bind fun xv =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          let pk := encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk choice.msg₀ choice.msg₁ then
              let m := if bit then choice.msg₁ else choice.msg₀
              (PMF.uniformOfFintype (ZMod q)).bind fun c =>
                let ct := encProd encBits (encProd encBits encBits)
                  (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
                    F.add (d n, encodeMsg (d n) m, F.encode (d n) ((c * xh) • g)))
                ProbComp.eval (adversary.guess n choice.state ct)
            else PMF.pure false

private theorem dlinRandomGame_eq_bind_branch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ) (bit : Bool) :
    dlinRandomGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind
      fun xh => dlinRandomBranch F valid encodeMsg d adversary n xh bit := by
  dsimp only [dlinRandomGame, Game.withSetup, dlinRandomExperiment, cpaToDLINDistinguisher,
    dlinRandomBranch]
  simp only [PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod (F.order (d n))))
  peel_binds xh xu xv a b choice
  split_ifs <;> simp [PMF.bind_const]

private theorem dlinRandomBranch_nz_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (xh : ZMod (F.order (d n))) (hxh : xh ≠ 0) :
    dlinRandomBranch F valid encodeMsg d adversary n xh false =
      dlinRandomBranch F valid encodeMsg d adversary n xh true := by
  let q := F.order (d n)
  let g := F.generator (d n)
  dsimp only [dlinRandomBranch]
  peel_binds xu xv a b choice
  by_cases hv :
      valid n (encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g))
        choice.msg₀ choice.msg₁ = true
  · dsimp only [g] at hv
    obtain ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ := hsound (xu • g) (xv • g) (xh • g) _ _ hv
    have hmask (mG : F.Carrier (d n)) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun c =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
              F.encode (d n) (mG + (c * xh) • g))
          ProbComp.eval (adversary.guess n choice.state ct)) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          let ct := encProd encBits (encProd encBits encBits)
            (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
              F.encode (d n) (r • g))
          ProbComp.eval (adversary.guess n choice.state ct)) := by
      obtain ⟨α, hα⟩ := F.smul_generator_surjective (d n) mG
      relabel_uniform ((Equiv.mulRight₀ xh hxh).trans (Equiv.addLeft α)) with c
      simp only [Equiv.trans_apply, Equiv.coe_addLeft, add_smul, hα, g]
      rfl
    simp only [hv, ↓reduceIte, Bool.false_eq_true, hm₀, hm₁, F.add_encode]
    rw [hmask m₀, hmask m₁]
  · dsimp only [g] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- **Quantitative `DLIN → INDCPAOn` bound**: the chosen-plaintext distinguishing advantage of
`adversary` against `(linearKeyGenProb F d, linearEncryptGroupProb F encodeMsg d)` at parameter
`n` is at most the sum of the two `DLIN` advantages of `cpaToDLINDistinguisher` (`bit = false` and
`bit = true`) plus `10 / 2 ^ n + 7 / F.order (d n)`. -/
theorem advantage_cpa_dlin_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) :
    Encryption.advantage
      (Encryption.gameOn valid (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d)
        adversary) n ≤
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n) +
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) +
      10 / 2 ^ n + 7 / (F.order (d n) : ℝ≥0) := by
  let L0 : Game := ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
    (linearEncryptGroupProb F encodeMsg d) adversary false n)
  let L1 : Game := ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
    (linearEncryptGroupProb F encodeMsg d) adversary true n)
  let I0 := idealCPAGame F valid encodeMsg d adversary false n
  let I1 := idealCPAGame F valid encodeMsg d adversary true n
  let D0 := dlinRealGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary false) n
  let R0 := dlinRandomGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary false) n
  let D1 := dlinRealGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary true) n
  let R1 := dlinRandomGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary true) n
  have h01 := advantage_gameOn_idealCPAGame_le F valid encodeMsg d adversary false n
  have h02 := advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary false n
  have h34 : Game.advantage R0 R1 ≤ 1 / (F.order (d n) : ℝ≥0) := by
    dsimp only [R0, R1]
    rw [dlinRandomGame_eq_bind_branch F valid encodeMsg d adversary n false,
      dlinRandomGame_eq_bind_branch F valid encodeMsg d adversary n true]
    exact Game.advantage_uniform_bind_of_eq_of_ne 0 _ _
      (dlinRandomBranch_nz_eq F valid encodeMsg d adversary n hsound)
  have h56 := advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary true n
  have h67 := advantage_gameOn_idealCPAGame_le F valid encodeMsg d adversary true n
  have hchain : L0.advantage L1 ≤
      5 / 2 ^ n + 3 / (F.order (d n) : ℝ≥0) + D0.advantage R0 + 1 / (F.order (d n) : ℝ≥0) +
        D1.advantage R1 + 3 / (F.order (d n) : ℝ≥0) + 5 / 2 ^ n := by
    game_trans [I0, D0, R0, R1, D1, I1] using [h01, h02, le_rfl, h34, le_rfl, h56, h67]
  exact hchain.trans_eq (by ring)

/-- **Semantic security of Boneh–Boyen–Shacham Linear Encryption under `DLIN`**
([BonehBoyenShacham2004], Section 3.2.1, p. 4 of the authors' copy): uniform strict-PPT reduction
from `DLIN` to `Encryption.INDCPAOn` for group-element Linear Encryption
`(linearKeyGenProb F d, linearEncryptGroupProb F encodeMsg d)` over deterministic group schedule
`d : ℕ → F.Desc`. -/
theorem DLIN.indcpaOn_linearEncryptGroupProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : ∀ n (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d) := by
  intro adversary hA
  have h0 := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA false)
  have h1 := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA true)
  have hinv := DLIN.negligible_inv_order_pure hDLIN
  have h7 : Negligible fun n => (7 : ℝ≥0) / (F.order (d n) : ℝ≥0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 7
  have hpow : Negligible fun n => (10 : ℝ≥0) / 2 ^ n := by
    negligible
  have hsum : Negligible fun n =>
      Game.advantage (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n) +
      Game.advantage (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary true) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) +
      10 / 2 ^ n + 7 / (F.order (d n) : ℝ≥0) :=
    ((h0.add h1).add hpow).add h7
  negligible using fun n => advantage_cpa_dlin_le F valid encodeMsg d adversary n (hsound n)

/-- Uniform strict-PPT reduction from `DLIN` to single-bit `Encryption.INDCPA` for Linear
Encryption `(linearKeyGenProb F d, linearBitEncryptProb F d)`. -/
theorem DLIN.indcpa_linearBitEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n))) :
    INDCPA (linearKeyGenProb F d) (linearBitEncryptProb F d) :=
  hDLIN.indcpaOn_linearEncryptGroupProb (ComputableInPolyTime.const true)
    (fun _ _ _ _ m₀ m₁ _ =>
      ⟨⟨F.bitElement _ m₀, F.encodeBit_eq_encode_bitElement _ m₀⟩,
       ⟨F.bitElement _ m₁, F.encodeBit_eq_encode_bitElement _ m₁⟩⟩)
    F.computableInPolyTime_encodeBit

/-- Uniform strict-PPT reduction from `DLIN` to multi-bit `Encryption.WordINDCPA` for bitwise
Linear Encryption `(linearKeyGenProb F d, linearWordEncryptProb F d)` whenever `d` is computable in
polynomial time. -/
theorem DLIN.wordINDCPA_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (hDLIN.indcpa_linearBitEncryptProb).wordINDCPA_bitwiseEncrypt
    (isPPTOn_linearKeyGenProb F hd) (isPPTOn_linearBitEncryptProb F hd)

/-- Uniform strict-PPT reduction from `DLIN` to chosen-plaintext oracle security
`Encryption.WordINDCPAOracle` for bitwise Linear Encryption
`(linearKeyGenProb F d, linearWordEncryptProb F d)` whenever `d` is computable in polynomial
time. -/
theorem DLIN.wordINDCPAOracle_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (hDLIN.wordINDCPA_linearWordEncryptProb hd).wordINDCPAOracle
    (isPPTOn_linearWordEncryptProb F hd)

end CPAToDLIN

end Cslib.Crypto.LinearEncryption
