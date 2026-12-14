/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.WatersIBE.Partition
public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
public import CslibFrontier.Crypto.Computational.WatersIBE.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform-Exponent Coupling and Identical-Until-Bad Trace Equivalence for Waters IBE

This module bridges the approximate-exponent real Waters IBE and Decision BDH experiments to their
exact-uniform counterparts and couples the adaptive Decision BDH simulator trace to the real
uniform-exponent IBE game until an aborting key query occurs. It is an internal component of the
unregistered adaptive-ID security development step in `WatersIBE.Security` (primary-source locator
verification and registration tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.WatersIBE.watersMPKLenOf`, `Cslib.Crypto.WatersIBE.watersCTLenOf`: explicit
  master-public-key and ciphertext bit-length formulas given a group-element encoding cap.
* `Cslib.Crypto.WatersIBE.WatersAdvBounds`, `Cslib.Crypto.WatersIBE.WatersAdvBoundsAt`,
  `Cslib.Crypto.WatersIBE.IsCanonicalWatersMPK`: polynomial family-wide and fixed-`n` query and
  bit-length bounds, plus canonical MPK predicate, for adaptive encoded-message IBE adversaries.
* `Cslib.Crypto.WatersIBE.watersIBEUnifGame`,
  `Cslib.Crypto.WatersIBE.watersDBDHDistinguisherUnifGame`: exact-uniform-exponent versions of the
  real IND-ID-CPA game and the real Decision BDH distinguisher game.
* `Cslib.Crypto.WatersIBE.WatersOutcome`, `Cslib.Crypto.WatersIBE.watersOutcomePMF`: joint
  distribution of the real uniform-exponent IBE game outcome, challenge identity, and queried log.

## Main results

* `Cslib.Crypto.WatersIBE.watersAdvBounds_exists`: uniform strict-PPT adversaries satisfy
  `WatersAdvBounds`.
* `Cslib.Crypto.WatersIBE.advantage_privateIBEGameOn_watersIBEUnifGame_le_at`,
  `Cslib.Crypto.WatersIBE.advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at`: replacing
  `sampleExp` draws with exact uniform `ZMod q` draws shifts game advantage by `O((ℓ + Q) / 2^n)`.
* `Cslib.Crypto.WatersIBE.watersIBEUnifGame_eq_watersOutcome`,
  `Cslib.Crypto.WatersIBE.watersDBDHDistinguisherUnifGame_eq_watersOutcome`: decoupled
  characterization of the real and simulated uniform games over `watersOutcomePMF` and an
  independent partition seed.
* `Cslib.Crypto.WatersIBE.waters_decouple_window_at`,
  `Cslib.Crypto.WatersIBE.waters_dbdh_adv_sum_hi_at`: Bellare–Ristenpart fixed-`n` concrete
  advantage decoupling and triangle-inequality aggregation into the two Decision BDH worlds.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; tracked in `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  tracked in `#5293`).
-/

public section

namespace Cslib.Crypto.WatersIBE

open Cslib Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal PairingGroupFamily

/-! ### Adversary Query and Encoding-Length Bounds -/

/-- Explicit packed master public key length cap for group-element encoding bound `cap` and
identity length `len`. -/
@[expose] def watersMPKLenOf (cap len : ℕ) : ℕ :=
  4 * cap + 3 * (len + 1) * (2 * cap + 3) + 12

/-- Explicit packed encoded ciphertext length cap for group-element encoding bound `cap`. -/
@[expose] def watersCTLenOf (cap : ℕ) : ℕ :=
  6 * cap + 8

/-- Packing-length upper bound for `packMPK` given per-element cap `B` and vector length cap `L`. -/
theorem length_packMPK_le_of_caps {g1 g2 : List Bool} {u0 u1 : List (List Bool)}
    {B L : ℕ} (hg1 : g1.length ≤ B) (hg2 : g2.length ≤ B)
    (hu0len : u0.length ≤ L) (hu1len : u1.length ≤ L)
    (hu0 : ∀ x ∈ u0, x.length ≤ B) (hu1 : ∀ x ∈ u1, x.length ≤ B) :
    (packMPK g1 g2 u0 u1).length ≤ 4 * B + 3 * L * (2 * B + 3) + 12 := by
  have hl0 : (encList encBits u0).length ≤ L * (2 * B + 3) :=
    (Turing.MultiTapeTM.length_encList_le encBits u0
      (by simpa only [encBits_apply] using hu0)).trans (Nat.mul_le_mul hu0len (by omega))
  have hl1 : (encList encBits u1).length ≤ L * (2 * B + 3) :=
    (Turing.MultiTapeTM.length_encList_le encBits u1
      (by simpa only [encBits_apply] using hu1)).trans (Nat.mul_le_mul hu1len (by omega))
  have hl2 : 2 * g1.length + 1 + (2 * g2.length + 1 + (2 * (encList encBits u0).length + 1 +
      (encList encBits u1).length)) ≤ 4 * B + 3 * (L * (2 * B + 3)) + 12 := by omega
  calc (packMPK g1 g2 u0 u1).length
      ≤ 4 * B + 3 * (L * (2 * B + 3)) + 12 := by
        simpa only [packMPK, length_encProd, encBits_apply] using hl2
    _ = 4 * B + 3 * L * (2 * B + 3) + 12 := by ring

/-- Any `packCT` built from `cap`-bounded words fits within `watersCTLenOf cap`. -/
theorem length_packCT_le_of_caps {c0 c1 c2 : List Bool} {cap : ℕ}
    (hc0 : c0.length ≤ cap) (hc1 : c1.length ≤ cap) (hc2 : c2.length ≤ cap) :
    (packCT c0 c1 c2).length ≤ watersCTLenOf cap := by
  enc_len [packCT, watersCTLenOf]

private noncomputable def watersElemCapLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ℕ :=
  P.G₀.elemLenBound (d n) + P.G₁.toFamily.elemLenBound (d n) + P.GT.toFamily.elemLenBound (d n)

private noncomputable def watersMPKLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) : ℕ :=
  watersMPKLenOf (watersElemCapLen P d n) (ℓ n)

private noncomputable def watersCTLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ) : ℕ :=
  watersCTLenOf (watersElemCapLen P d n)

private theorem length_encode_g0_le_watersElemCapLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) (x : P.G₀.Carrier (d n)) :
    (P.G₀.encode (d n) x).length ≤ watersElemCapLen P d n :=
  (P.G₀.length_encode_le_elemLenBound (d n) x).trans (by dsimp only [watersElemCapLen]; omega)

private theorem length_encode_g1_le_watersElemCapLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) (x : P.G₁.Carrier (d n)) :
    (P.G₁.encode (d n) x).length ≤ watersElemCapLen P d n :=
  (P.G₁.toFamily.length_encode_le_elemLenBound (d n) x).trans
    (by dsimp only [watersElemCapLen]; omega)

private theorem length_encode_gt_le_watersElemCapLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) (x : P.GT.Carrier (d n)) :
    (P.GT.encode (d n) x).length ≤ watersElemCapLen P d n :=
  (P.GT.toFamily.length_encode_le_elemLenBound (d n) x).trans
    (by dsimp only [watersElemCapLen]; omega)

private theorem length_packMPK_le_watersMPKLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) {g1 g2 : List Bool} {u0 u1 : List (List Bool)}
    (hg1 : g1.length ≤ watersElemCapLen P d n) (hg2 : g2.length ≤ watersElemCapLen P d n)
    (hu0len : u0.length ≤ ℓ n + 1) (hu1len : u1.length ≤ ℓ n + 1)
    (hu0 : ∀ x ∈ u0, x.length ≤ watersElemCapLen P d n)
    (hu1 : ∀ x ∈ u1, x.length ≤ watersElemCapLen P d n) :
    (packMPK g1 g2 u0 u1).length ≤ watersMPKLen P d ℓ n :=
  length_packMPK_le_of_caps hg1 hg2 hu0len hu1len hu0 hu1

private theorem length_packCT_le_watersCTLen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {c0 c1 c2 : List Bool} (hc0 : c0.length ≤ watersElemCapLen P d n)
    (hc1 : c1.length ≤ watersElemCapLen P d n) (hc2 : c2.length ≤ watersElemCapLen P d n) :
    (packCT c0 c1 c2).length ≤ watersCTLen P d n :=
  length_packCT_le_of_caps hc0 hc1 hc2

private theorem computableInPolyTime_watersElemCapLen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (watersElemCapLen P d) encUnary encUnary := by
  have _ := P.G₀.computableInPolyTime_elemLenBound hd
  have _ := P.G₁.toFamily.computableInPolyTime_elemLenBound hd
  have _ := P.GT.toFamily.computableInPolyTime_elemLenBound hd
  realize_ppt [watersElemCapLen]

private theorem computableInPolyTime_watersMPKLen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime (watersMPKLen P d ℓ) encUnary encUnary := by
  have _ := computableInPolyTime_watersElemCapLen P hd
  realize_ppt [watersMPKLen, watersMPKLenOf]

private theorem computableInPolyTime_watersCTLen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (watersCTLen P d) encUnary encUnary := by
  have _ := computableInPolyTime_watersElemCapLen P hd
  realize_ppt [watersCTLen, watersCTLenOf]

/-- Polynomial encoding-length and oracle query-count bounds for an adaptive Waters IBE
adversary. -/
structure WatersAdvBounds (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (adv : IBEAdversaryOf (List Bool)) where
  /-- Common group-element encoding bound across `G₀`, `G₁`, and `G_T`. -/
  capLen : ℕ → ℕ
  /-- Upper bound on packed master public key length. -/
  mpkLen : ℕ → ℕ
  /-- Upper bound on packed ciphertext length. -/
  ctLen : ℕ → ℕ
  /-- Upper bound on carried stage-1 adversary state length. -/
  stateLen : ℕ → ℕ
  /-- Stage-1 key-extraction query bound. -/
  qChoose : ℕ → ℕ
  /-- Stage-2 key-extraction query bound. -/
  qGuess : ℕ → ℕ
  /-- Unary polynomial-time certificate for `qChoose`. -/
  hQ_choose_cpt : ComputableInPolyTime qChoose encUnary encUnary
  /-- Unary polynomial-time certificate for `qGuess`. -/
  hQ_guess_cpt : ComputableInPolyTime qGuess encUnary encUnary
  /-- `capLen` dominates every encoded `G₀` element. -/
  cap_g0 : ∀ n (x : P.G₀.Carrier (d n)), (P.G₀.encode (d n) x).length ≤ capLen n
  /-- `capLen` dominates every encoded `G₁` element. -/
  cap_g1 : ∀ n (x : P.G₁.Carrier (d n)), (P.G₁.encode (d n) x).length ≤ capLen n
  /-- `capLen` dominates every encoded `G_T` element. -/
  cap_gt : ∀ n (x : P.GT.Carrier (d n)), (P.GT.encode (d n) x).length ≤ capLen n
  /-- `mpkLen` dominates any canonically bounded `packMPK`. -/
  mpk_bound : ∀ n {g1 g2 u0 u1},
    g1.length ≤ capLen n → g2.length ≤ capLen n →
    u0.length ≤ ℓ n + 1 → u1.length ≤ ℓ n + 1 →
    (∀ x ∈ u0, x.length ≤ capLen n) → (∀ x ∈ u1, x.length ≤ capLen n) →
    (packMPK g1 g2 u0 u1).length ≤ mpkLen n
  /-- `ctLen` dominates any canonically bounded `packCT`. -/
  ct_bound : ∀ n {c0 c1 c2},
    c0.length ≤ capLen n → c1.length ≤ capLen n → c2.length ≤ capLen n →
    (packCT c0 c1 c2).length ≤ ctLen n
  /-- Stage-1 query bound on length-bounded `mpk`. -/
  choose_q : ∀ n mpk, mpk.length ≤ mpkLen n →
    ProbOracleComp.IsQueryBounded (adv.choose n mpk) (qChoose n)
  /-- Stage-1 carried-state length bound on length-bounded `mpk`. -/
  choose_state : ∀ n mpk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : (List Bool × List Bool × List Bool) × List Bool),
    mpk.length ≤ mpkLen n →
    (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
    res.2.length ≤ stateLen n
  /-- Stage-2 query bound on length-bounded `(state, ct)`. -/
  guess_q : ∀ n state ct, state.length ≤ stateLen n → ct.length ≤ ctLen n →
    ProbOracleComp.IsQueryBounded (adv.guess n state ct) (qGuess n)

/-- A packed master public key has canonical Waters format when all embedded group elements are
valid encodings over `P` at description `dn` and both hash vectors have length `len + 1`. -/
@[expose] def IsCanonicalWatersMPK (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk : List Bool) : Prop :=
  ∃ (g1 : P.G₁.Carrier dn) (g2 : P.G₀.Carrier dn)
    (u0 : List (P.G₀.Carrier dn)) (u1 : List (P.G₁.Carrier dn)),
    mpk = packMPK (P.G₁.encode dn g1) (P.G₀.encode dn g2)
      (u0.map (P.G₀.encode dn)) (u1.map (P.G₁.encode dn)) ∧
    u0.length = len + 1 ∧ u1.length = len + 1

/-- Fixed-`n` encoding-length and oracle query-count bounds for an adaptive Waters IBE
adversary. -/
structure WatersAdvBoundsAt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (adv : IBEAdversaryOf (List Bool)) (n : ℕ) where
  /-- Common group-element encoding bound across `G₀`, `G₁`, and `G_T` at `n`. -/
  capLen : ℕ
  /-- Upper bound on packed master public key length at `n`. -/
  mpkLen : ℕ
  /-- Upper bound on packed ciphertext length at `n`. -/
  ctLen : ℕ
  /-- Upper bound on carried stage-1 adversary state length at `n`. -/
  stateLen : ℕ
  /-- Stage-1 key-extraction query bound at `n`. -/
  qChoose : ℕ
  /-- Stage-2 key-extraction query bound at `n`. -/
  qGuess : ℕ
  /-- `capLen` dominates every encoded `G₀` element at `n`. -/
  cap_g0 : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ capLen
  /-- `capLen` dominates every encoded `G₁` element at `n`. -/
  cap_g1 : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ capLen
  /-- `capLen` dominates every encoded `G_T` element at `n`. -/
  cap_gt : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ capLen
  /-- `mpkLen` dominates any canonically bounded `packMPK` at `n`. -/
  mpk_bound : ∀ {g1 g2 u0 u1},
    g1.length ≤ capLen → g2.length ≤ capLen →
    u0.length ≤ ℓ n + 1 → u1.length ≤ ℓ n + 1 →
    (∀ x ∈ u0, x.length ≤ capLen) → (∀ x ∈ u1, x.length ≤ capLen) →
    (packMPK g1 g2 u0 u1).length ≤ mpkLen
  /-- `ctLen` dominates any canonically bounded `packCT` at `n`. -/
  ct_bound : ∀ {c0 c1 c2},
    c0.length ≤ capLen → c1.length ≤ capLen → c2.length ≤ capLen →
    (packCT c0 c1 c2).length ≤ ctLen
  /-- Stage-1 query bound on canonical length-bounded `mpk` at `n`. -/
  choose_q : ∀ mpk, IsCanonicalWatersMPK P (d n) (ℓ n) mpk → mpk.length ≤ mpkLen →
    ProbOracleComp.IsQueryBounded (adv.choose n mpk) qChoose
  /-- Stage-1 carried-state length bound on canonical length-bounded `mpk` at `n`. -/
  choose_state : ∀ mpk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : (List Bool × List Bool × List Bool) × List Bool),
    IsCanonicalWatersMPK P (d n) (ℓ n) mpk → mpk.length ≤ mpkLen →
    (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
    res.2.length ≤ stateLen
  /-- Stage-2 query bound on length-bounded `(state, ct)` at `n`. -/
  guess_q : ∀ state ct, state.length ≤ stateLen → ct.length ≤ ctLen →
    ProbOracleComp.IsQueryBounded (adv.guess n state ct) qGuess

/-- Project a family-wide `WatersAdvBounds` certificate to a fixed security parameter `n`. -/
@[expose] def WatersAdvBounds.at {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ) :
    WatersAdvBoundsAt P d ℓ adv n where
  capLen := B.capLen n
  mpkLen := B.mpkLen n
  ctLen := B.ctLen n
  stateLen := B.stateLen n
  qChoose := B.qChoose n
  qGuess := B.qGuess n
  cap_g0 := B.cap_g0 n
  cap_g1 := B.cap_g1 n
  cap_gt := B.cap_gt n
  mpk_bound := B.mpk_bound n
  ct_bound := B.ct_bound n
  choose_q mpk _ hmpk := B.choose_q n mpk hmpk
  choose_state mpk State oracle s s' res _ hmpk hmem :=
    B.choose_state n mpk State oracle s s' res hmpk hmem
  guess_q := B.guess_q n

/-- Every uniform strict-PPT adaptive encoded-message IBE adversary satisfies `WatersAdvBounds`. -/
theorem watersAdvBounds_exists (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {adv : IBEAdversaryOf (List Bool)} (hadv : adv.IsPPT encBits) :
    Nonempty (WatersAdvBounds P d ℓ adv) := by
  obtain ⟨cq1, dq1, hq1⟩ := hadv.choose.query_bounds
  obtain ⟨cs1, ds1, hs1⟩ := hadv.choose.length_le
  obtain ⟨cq2, dq2, hq2⟩ := hadv.guess.query_bounds
  let stateLen (n : ℕ) : ℕ := cs1 * (2 * n + watersMPKLen P d ℓ n + 4) ^ ds1
  let qChoose (n : ℕ) : ℕ := cq1 * (2 * n + watersMPKLen P d ℓ n + 4) ^ dq1
  let qGuess (n : ℕ) : ℕ := cq2 * (2 * n + 2 * stateLen n + watersCTLen P d n + 8) ^ dq2
  have _ := computableInPolyTime_watersMPKLen P hd hℓ
  have _ := computableInPolyTime_watersCTLen P hd
  have _ : ComputableInPolyTime stateLen encUnary encUnary := by realize_ppt [stateLen]
  refine ⟨⟨watersElemCapLen P d, watersMPKLen P d ℓ, watersCTLen P d, stateLen, qChoose, qGuess,
    by realize_ppt [qChoose], by realize_ppt [qGuess],
    length_encode_g0_le_watersElemCapLen P d,
    length_encode_g1_le_watersElemCapLen P d,
    length_encode_gt_le_watersElemCapLen P d,
    length_packMPK_le_watersMPKLen P d ℓ,
    length_packCT_le_watersCTLen P d, ?_, ?_, ?_⟩⟩
  · intro n mpk hm
    exact (hq1 n mpk).1.mono (Nat.mul_le_mul_left cq1 (Nat.pow_le_pow_left (by omega) dq1))
  · intro n mpk State oracle s s' res hm hmem
    have hres := hs1 (n, mpk) State oracle s s' res hmem
    have hlen : res.2.length ≤ (encIBEChoice encBits res).length := by
      enc_len [encIBEChoice]
    have hin : (encProd encUnary encBits (n, mpk)).length + 1 ≤
        2 * n + watersMPKLen P d ℓ n + 4 := by
      enc_len
    exact hlen.trans (hres.trans (Nat.mul_le_mul_left cs1 (Nat.pow_le_pow_left hin ds1)))
  · intro n state ct hs hct
    have hin : (encGuessInput (n, state, ct)).length + 1 ≤
        2 * n + 2 * stateLen n + watersCTLen P d n + 8 := by
      enc_len [encGuessInput]
    exact (hq2 (n, state, ct)).1.mono (Nat.mul_le_mul_left cq2 (Nat.pow_le_pow_left hin dq2))

/-! ### Shared Group-Family Hash and Zip Algebra -/

/-- Evaluating `watersHashWord` on `zH • g :: List.ofFn (zT · • g)` yields the encoded group
element with exponent `zH + watersSumXT (List.ofFn (fun i => (zT i).val)) ident`. -/
private theorem watersHashWord_ofFn_smul (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (zH : ZMod (F.order dn)) (zT : Fin len → ZMod (F.order dn)) (ident : List Bool) :
    watersHashWord F dn
      (F.encode dn (zH • F.generator dn) ::
        List.ofFn fun i => F.encode dn (zT i • F.generator dn)) ident =
      F.encode dn ((zH + (watersSumXT (List.ofFn fun i => (zT i).val) ident :
        ZMod (F.order dn))) • F.generator dn) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  have hhd : zH • F.generator dn = (zH.val : ZMod (F.order dn)) • F.generator dn := by
    rw [ZMod.natCast_zmod_val]
  have htl : (List.ofFn fun i => F.encode dn (zT i • F.generator dn)) =
      (List.map (fun z : ℕ => (z : ZMod (F.order dn)) • F.generator dn)
        (List.ofFn fun i => (zT i).val)).map (F.encode dn) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [hhd, htl, ← List.map_cons, watersHashWord_encode, watersTypedHash_smul,
    watersScalarHash_eq_nat, Nat.cast_add, ZMod.natCast_zmod_val]

private theorem map_zip_smul_zmod_val (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (a : ZMod (F.order dn)) (xT : List ℕ) (yT : Fin len → ℕ) :
    ((xT.zip (List.ofFn yT)).map fun p => F.add (dn,
        F.smul (dn, p.1, F.encode dn (a • F.generator dn)),
        F.smul (dn, p.2, F.encode dn (F.generator dn)))) =
      (xT.zip (List.ofFn fun i : Fin len => (yT i : ZMod (F.order dn)).val)).map fun p =>
        F.add (dn, F.smul (dn, p.1, F.encode dn (a • F.generator dn)),
          F.smul (dn, p.2, F.encode dn (F.generator dn))) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode,
    ZMod.natCast_zmod_val]

private theorem smul_add_encode_affine (F : PrimeOrderGroupFamily) (dn : F.Desc)
    (a y : ZMod (F.order dn)) (x : ℕ) :
    F.add (dn, F.smul (dn, x, F.encode dn (a • F.generator dn)),
        F.smul (dn, y.val, F.encode dn (F.generator dn))) =
      F.encode dn (((x : ZMod (F.order dn)) * a + y) • F.generator dn) := by
  have _ : NeZero (F.order dn) := ⟨(F.prime_order dn).ne_zero⟩
  rw [F.smul_encode, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, ← mul_smul, ← add_smul]

private theorem map_zip_affine_encode (F : PrimeOrderGroupFamily) (dn : F.Desc) {len : ℕ}
    (a : ZMod (F.order dn)) (xT : Fin len → ℕ) (yT : Fin len → ZMod (F.order dn)) :
    ((List.ofFn xT).zip (List.ofFn fun i => (yT i).val)).map (fun p =>
        F.add (dn, F.smul (dn, p.1, F.encode dn (a • F.generator dn)),
          F.smul (dn, p.2, F.encode dn (F.generator dn)))) =
      List.ofFn fun i : Fin len =>
        F.encode dn (((xT i : ZMod (F.order dn)) * a + yT i) • F.generator dn) :=
  List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, smul_add_encode_affine]

/-! ### Uniform-Exponent Real IBE Game and Closeness Bound -/

private def watersSetupDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (a b zH : ZMod (P.G₀.order dn)) (zT : Fin len → ZMod (P.G₀.order dn)) :
    List Bool × List Bool :=
  let g1Pub := P.G₁.encode dn (a • P.G₁.generator dn)
  let g2Pub := P.G₀.encode dn (b • P.G₀.generator dn)
  let mskElem := P.G₀.encode dn ((a * b) • P.G₀.generator dn)
  let uZero := P.G₀.encode dn (zH • P.G₀.generator dn) ::
    List.ofFn fun i => P.G₀.encode dn (zT i • P.G₀.generator dn)
  let uOne := P.G₁.encode dn (zH • P.G₁.generator dn) ::
    List.ofFn fun i => P.G₁.encode dn (zT i • P.G₁.generator dn)
  (packMPK g1Pub g2Pub uZero uOne, packMSK mskElem uZero)

private noncomputable def watersSetupUnif (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len : ℕ) : PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).bind fun zH =>
        (PMF.uniformOfFintype (Fin len → ZMod (P.G₀.order dn))).map fun zT =>
          watersSetupDet P dn len a b zH zT

private noncomputable def watersKeyGenDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk ident : List Bool) (r : ZMod (P.G₀.order dn)) : List Bool :=
  if ident.length == len then
    let hZero := watersHashWord P.G₀ dn (mskUZero msk) ident
    let d1 := P.G₀.add (dn, mskSecretWord msk, P.G₀.smul (dn, r.val, hZero))
    let d2 := P.G₀.smul (dn, r.val, P.G₀.encode dn (P.G₀.generator dn))
    packSK d1 d2
  else []

private noncomputable def watersKeyGenUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk ident : List Bool) : PMF (List Bool) :=
  if ident.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).map (watersKeyGenDet P dn len msk ident)
  else PMF.pure []

private noncomputable def watersEncryptDet (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk ident mWord : List Bool) (t : ZMod (P.G₀.order dn)) : List Bool :=
  if ident.length == len then
    let hOne := watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let c0 := P.GT.add (dn, mWord, P.GT.smul (dn, t.val, pairGT))
    let c1 := P.G₁.smul (dn, t.val, P.G₁.encode dn (P.G₁.generator dn))
    let c2 := P.G₁.smul (dn, t.val, hOne)
    packCT c0 c1 c2
  else []

private noncomputable def watersEncryptUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (mpk ident mWord : List Bool) : PMF (List Bool) :=
  if ident.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order dn))).map (watersEncryptDet P dn len mpk ident mWord)
  else PMF.pure []

private noncomputable def ibeKeyOracleUnif (P : PairingGroupFamily) (dn : P.G₀.Desc) (len : ℕ)
    (msk : List Bool) (request : Unit × List Bool) (queried : List (List Bool)) :
    PMF (List Bool × List (List Bool)) :=
  (watersKeyGenUnif P dn len msk request.2).map fun sk => (sk, request.2 :: queried)

/-- Real Waters encoded-message IBE game with exact uniform `ZMod q` exponents. -/
noncomputable def watersIBEUnifGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool) (adv : IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) : Game :=
  (watersSetupUnif P (d n) (ℓ n)).bind fun keys =>
    (ProbOracleComp.runWith (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
      (adv.choose n keys.1) []).bind fun out1 =>
    if watersValidEncoded P d ℓ isElemT n keys.1
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true then
      (watersEncryptUnif P (d n) (ℓ n) keys.1 (choiceId out1)
        (if bit then choiceMsg₁ out1 else choiceMsg₀ out1)).bind fun ct =>
      (ProbOracleComp.runWith (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
        (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
        out2.1 && !(out2.2.contains (choiceId out1))
    else PMF.pure false

private theorem isCanonicalWatersMPK_watersSetupDet (P : PairingGroupFamily)
    (dn : P.G₀.Desc) (len : ℕ) (a b zH : ZMod (P.G₀.order dn))
    (zT : Fin len → ZMod (P.G₀.order dn)) :
    IsCanonicalWatersMPK P dn len (watersSetupDet P dn len a b zH zT).1 :=
  ⟨a • P.G₁.generator dn, b • P.G₀.generator dn,
    zH • P.G₀.generator dn :: List.ofFn fun i => zT i • P.G₀.generator dn,
    zH • P.G₁.generator dn :: List.ofFn fun i => zT i • P.G₁.generator dn, by
      simp only [watersSetupDet, List.map_cons, List.map_ofFn, Function.comp_def],
    by simp, by simp⟩

private theorem IsCanonicalWatersMPK.length_le_with {P : PairingGroupFamily} {dn : P.G₀.Desc}
    {len cap mpkLen : ℕ} {mpk : List Bool} (hcanon : IsCanonicalWatersMPK P dn len mpk)
    (hG₀ : ∀ x : P.G₀.Carrier dn, (P.G₀.encode dn x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier dn, (P.G₁.encode dn x).length ≤ cap)
    (hbound : ∀ {g1 g2 u0 u1}, g1.length ≤ cap → g2.length ≤ cap →
      u0.length ≤ len + 1 → u1.length ≤ len + 1 →
      (∀ x ∈ u0, x.length ≤ cap) → (∀ x ∈ u1, x.length ≤ cap) →
      (packMPK g1 g2 u0 u1).length ≤ mpkLen) :
    mpk.length ≤ mpkLen := by
  rcases hcanon with ⟨g1, g2, u0, u1, rfl, hu0, hu1⟩
  refine hbound (hG₁ g1) (hG₀ g2) (by simp [hu0]) (by simp [hu1]) ?_ ?_
  · rintro _ hx
    rcases List.mem_map.mp hx with ⟨x, _, rfl⟩
    exact hG₀ x
  · rintro _ hx
    rcases List.mem_map.mp hx with ⟨x, _, rfl⟩
    exact hG₁ x

/-- Any canonical Waters MPK over `P` at `(dn, len)` with group encodings bounded by `cap` has
bit length at most `watersMPKLenOf cap len`. -/
theorem IsCanonicalWatersMPK.length_le_of_caps {P : PairingGroupFamily} {dn : P.G₀.Desc}
    {len cap : ℕ} {mpk : List Bool} (hcanon : IsCanonicalWatersMPK P dn len mpk)
    (hG₀ : ∀ x : P.G₀.Carrier dn, (P.G₀.encode dn x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier dn, (P.G₁.encode dn x).length ≤ cap) :
    mpk.length ≤ watersMPKLenOf cap len :=
  hcanon.length_le_with hG₀ hG₁ length_packMPK_le_of_caps

private theorem IsCanonicalWatersMPK.length_le {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)} {n : ℕ}
    (B : WatersAdvBoundsAt P d ℓ adv n) {mpk : List Bool}
    (hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) mpk) :
    mpk.length ≤ B.mpkLen :=
  hcanon.length_le_with B.cap_g0 B.cap_g1 B.mpk_bound

private theorem watersSetupDet_mpk_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (a b zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSetupDet P (d n) (ℓ n) a b zH zT).1.length ≤ B.mpkLen :=
  (isCanonicalWatersMPK_watersSetupDet P (d n) (ℓ n) a b zH zT).length_le B

private theorem watersEncryptDet_ct_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (a b zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n)))
    (ident : List Bool) {mWord : List Bool} (mLog : P.GT.Carrier (d n))
    (hm : mWord = P.GT.encode (d n) mLog) (t : ZMod (P.G₀.order (d n))) :
    (watersEncryptDet P (d n) (ℓ n) (watersSetupDet P (d n) (ℓ n) a b zH zT).1
      ident mWord t).length ≤ B.ctLen := by
  dsimp only [watersEncryptDet, watersSetupDet]
  by_cases hc : ident.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte, mpkG2Zero_packMPK, mpkG1One_packMPK,
      mpkUOne_packMPK, P.pairEncoded_encode, hm]
    rw [watersHashWord_ofFn_smul P.G₁.toFamily (d n) zH zT ident]
    simp only [P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode]
    exact B.ct_bound (B.cap_gt _) (B.cap_g1 _) (B.cap_g1 _)
  · simp [hc]

private theorem closeTo_iid_sampleExp_fin (P : PairingGroupFamily) (dn : P.G₀.Desc) (n len : ℕ) :
    CloseTo (PMF.iid ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod (P.G₀.order dn))) len)
      (PMF.uniformOfFintype (Fin len → ZMod (P.G₀.order dn)))
      ((len : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  simpa only [PMF.iid_uniformOfFintype] using (P.G₀.closeTo_uniform_sampleExp n dn).symm.iid len

private theorem closeTo_watersSetup_unif (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) :
    CloseTo (ProbComp.eval (watersSetup P d ℓ n)) (watersSetupUnif P (d n) (ℓ n))
      ((((3 + ℓ n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let dn := d n
  let q := P.G₀.order dn
  have h1 : ProbComp.eval (watersSetup P d ℓ n) =
      ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).bind fun a =>
        ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).bind fun b =>
          ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).bind fun zH =>
            (PMF.iid ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)) (ℓ n)).map fun zT =>
              watersSetupDet P dn (ℓ n) a b zH zT := by
    simp only [watersSetup, watersSetupDet, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_replicate_iid, PMF.iid_map, PMF.map_comp, PMF.bind_map, Function.comp_def]
    simp only [PMF.map, List.map_cons, List.map_ofFn, Function.comp_def,
      P.G₀.smul_encode, P.G₁.smul_encode, Nat.cast_mul]
    rfl
  have ha := (P.G₀.closeTo_uniform_sampleExp n dn).symm
  have hb := closeTo_iid_sampleExp_fin P dn n (ℓ n)
  rw [h1]
  refine (ha.bind fun a _ => ha.bind fun b _ => ha.bind fun zH _ =>
    hb.map (watersSetupDet P dn (ℓ n) a b zH)).mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ← ENNReal.coe_add]
  exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

private theorem closeTo_ibeKeyOracle_unif (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (n : ℕ) (a b zH : ZMod (P.G₀.order (d n)))
    (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) (req : Unit × List Bool)
    (q : List (List Bool)) :
    let msk := (watersSetupDet P (d n) (ℓ n) a b zH zT).2
    CloseTo (ProbComp.eval (ibeKeyOracle (watersEncodedIBE P d ℓ) n msk req q))
      (ibeKeyOracleUnif P (d n) (ℓ n) msk req q)
      ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have _ : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  intro msk
  change CloseTo ((ibeKeyOracle (watersEncodedIBE P d ℓ) n msk req).run q).eval _ _
  simp only [run_ibeKeyOracle, watersEncodedIBE, watersKeyGen, ibeKeyOracleUnif, watersKeyGenUnif]
  by_cases hc : req.2.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hhash : watersHashWord P.G₀ (d n) (mskUZero msk) req.2 =
        P.G₀.encode (d n) ((zH + (watersSumXT (List.ofFn fun i => (zT i).val) req.2 :
          ZMod (P.G₀.order (d n)))) • P.G₀.generator (d n)) := by
      dsimp only [msk, watersSetupDet]
      rw [mskUZero_packMSK, watersHashWord_ofFn_smul P.G₀ (d n) zH zT req.2]
    have hmap : (((P.G₀.sampleExp n (d n)).eval.bind fun r =>
          PMF.pure (packSK (P.G₀.add (d n, mskSecretWord msk,
            P.G₀.smul (d n, r, watersHashWord P.G₀ (d n) (mskUZero msk) req.2)))
            (P.G₀.smul (d n, r, P.G₀.encode (d n) (P.G₀.generator (d n)))))).bind
          fun sk => PMF.pure (sk, req.2 :: q)) =
        (((P.G₀.sampleExp n (d n)).eval.map (↑· : ℕ → ZMod (P.G₀.order (d n)))).map
          (watersKeyGenDet P (d n) (ℓ n) msk req.2)).map (·, req.2 :: q) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, watersKeyGenDet, hc,
        beq_self_eq_true, ↓reduceIte, hhash, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    rw [hmap]
    exact ((P.G₀.closeTo_uniform_sampleExp n (d n)).symm.map _).map _
  · simp only [hc, beq_iff_eq, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.pure_map]
    exact (CloseTo.refl _).mono bot_le

private theorem closeTo_watersEncrypt_unif (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) (a b zH : ZMod (P.G₀.order (d n)))
    (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) (ident mWord : List Bool) :
    let mpk := (watersSetupDet P (d n) (ℓ n) a b zH zT).1
    CloseTo (ProbComp.eval (watersEncryptEncoded P d ℓ n mpk ident mWord))
      (watersEncryptUnif P (d n) (ℓ n) mpk ident mWord)
      ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have _ : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  intro mpk
  dsimp only [watersEncryptEncoded, watersEncryptUnif]
  by_cases hc : ident.length = ℓ n
  · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hhash : watersHashWord P.G₁.toFamily (d n) (mpkUOne mpk) ident =
        P.G₁.encode (d n) ((zH + (watersSumXT (List.ofFn fun i => (zT i).val) ident :
          ZMod (P.G₀.order (d n)))) • P.G₁.generator (d n)) := by
      dsimp only [mpk, watersSetupDet]
      rw [mpkUOne_packMPK, watersHashWord_ofFn_smul P.G₁.toFamily (d n) zH zT ident]
    have hmap : ((P.G₀.sampleExp n (d n)).eval.bind fun t =>
          PMF.pure (packCT (P.GT.add (d n, mWord, P.GT.smul (d n, t,
            P.pairEncoded (d n, mpkG2Zero mpk, mpkG1One mpk))))
            (P.G₁.smul (d n, t, P.G₁.encode (d n) (P.G₁.generator (d n))))
            (P.G₁.smul (d n, t, watersHashWord P.G₁.toFamily (d n) (mpkUOne mpk) ident)))) =
        ((P.G₀.sampleExp n (d n)).eval.map (↑· : ℕ → ZMod (P.G₀.order (d n)))).map
          (watersEncryptDet P (d n) (ℓ n) mpk ident mWord) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, watersEncryptDet, hc,
        beq_self_eq_true, ↓reduceIte, hhash]
      simp only [mpk, watersSetupDet, mpkG2Zero_packMPK, mpkG1One_packMPK, P.pairEncoded_encode,
        P.GT.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
    rw [hmap]
    exact (P.G₀.closeTo_uniform_sampleExp n (d n)).symm.map _
  · simp only [hc, beq_iff_eq, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono bot_le

/-- Replacing approximate `sampleExp` exponents by exact uniform `ZMod q` exponents in the real
Waters IND-ID-CPA game changes distinguishing advantage by at most `(4 + ℓ + Q₁ + Q₂) / 2^n`. -/
theorem advantage_privateIBEGameOn_watersIBEUnifGame_le_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool) :
    Game.advantage (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
        adv.toPrivate bit n).eval
      (watersIBEUnifGame P d ℓ isElemT adv bit n) ≤
      ((4 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  rw [privateIBEGameOn_toPrivate]
  dsimp only [watersIBEUnifGame]
  simp only [ProbComp.eval_bind, watersEncodedIBE, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine ((closeTo_watersSetup_unif P d ℓ n).bind
    (δ := ((((B.qChoose + (1 + B.qGuess) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    fun keys hk => ?_).mono (le_of_eq ?_)
  · supp_cases hk [watersSetupUnif] with ⟨a, b, zH, zT, rfl⟩
    let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
    have hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) keys.1 :=
      isCanonicalWatersMPK_watersSetupDet P (d n) (ℓ n) a b zH zT
    have hmpk : keys.1.length ≤ B.mpkLen := watersSetupDet_mpk_len P B a b zH zT
    have hstep := closeTo_ibeKeyOracle_unif P n a b zH zT
    have hch := ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
      (B.choose_q keys.1 hcanon hmpk) []
    refine (hch.bind (δ := ((((1 + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
      fun out1 hout1 => ?_).mono (le_of_eq ?_)
    · rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
      dsimp only [choiceId, choiceMsg₀, choiceMsg₁, choiceState]
      by_cases hv : watersValidEncoded P d ℓ isElemT n (watersSetupDet P (d n) (ℓ n) a b zH zT).1
          (ident, m0) (ident, m1) = true
      · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]
        have hv' := hv
        simp only [watersValidEncoded, Bool.and_eq_true] at hv'
        obtain ⟨mLog, hmW⟩ : ∃ mLog : P.GT.Carrier (d n),
            (if bit then m1 else m0) = P.GT.encode (d n) mLog := by
          cases bit
          · exact hisElem_sound (d n) m0 hv'.1.2
          · exact hisElem_sound (d n) m1 hv'.2
        have hstate : state1.length ≤ B.stateLen :=
          B.choose_state keys.1 _ (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
            [] st1 ((ident, m0, m1), state1) hcanon hmpk hout1
        refine ((closeTo_watersEncrypt_unif P d ℓ n a b zH zT ident
            (if bit then m1 else m0)).bind
            (δ := (B.qGuess : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
            fun ct hct => ?_).mono (le_of_eq ?_)
        · have hctLen : ct.length ≤ B.ctLen := by
            dsimp only [watersEncryptUnif] at hct
            by_cases hc : ident.length = ℓ n
            · simp only [hc, beq_self_eq_true, ↓reduceIte] at hct
              supp_cases hct with ⟨t, _, rfl⟩
              exact watersEncryptDet_ct_len P B a b zH zT ident mLog hmW t
            · simp only [hc, beq_iff_eq, ↓reduceIte] at hct
              supp_cases hct with ⟨rfl⟩
              exact Nat.zero_le _
          exact (ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
            (B.guess_q state1 ct hstate hctLen) st1).map _
        · rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
          exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
        exact (CloseTo.refl _).mono bot_le
    · rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)
  · rw [← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

/-! ### Uniform-Exponent DBDH Distinguisher Game and Closeness Bound -/

private noncomputable def watersSimCallerUnifM (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n mMod : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ZMod (P.G₀.order dn)) (yT : Fin len → ZMod (P.G₀.order dn)) : WatersSimCaller P :=
  let q := P.G₀.order dn
  let g0Word := P.G₀.encode dn (P.G₀.generator dn)
  let g1Word := P.G₁.encode dn (P.G₁.generator dn)
  let u0Word := P.G₀.encode dn (a • P.G₀.generator dn)
  let u1Word := P.G₁.encode dn (a • P.G₁.generator dn)
  let v0Word := P.G₀.encode dn (b • P.G₀.generator dn)
  let fH := (xH + (q - (kIdx * mMod) % q)) % q
  let yTList := List.ofFn fun i => (yT i).val
  let u0Head := P.G₀.add (dn, P.G₀.smul (dn, fH, u0Word), P.G₀.smul (dn, yH.val, g0Word))
  let u1Head := P.G₁.add (dn, P.G₁.smul (dn, fH, u1Word), P.G₁.smul (dn, yH.val, g1Word))
  let u0Tail := (xT.zip yTList).map fun p =>
    P.G₀.add (dn, P.G₀.smul (dn, p.1, u0Word), P.G₀.smul (dn, p.2, g0Word))
  let u1Tail := (xT.zip yTList).map fun p =>
    P.G₁.add (dn, P.G₁.smul (dn, p.1, u1Word), P.G₁.smul (dn, p.2, g1Word))
  ⟨n, dn, v0Word, packMPK u1Word v0Word (u0Head :: u0Tail) (u1Head :: u1Tail),
    kIdx, mMod, xH, xT, yH.val, yTList, u0Head :: u0Tail⟩

private noncomputable def watersSimKeyHandlerUnif (P : PairingGroupFamily) (len : ℕ)
    (c : WatersSimCaller P) (request : Unit × List Bool) (state : WatersSimState) :
    PMF (List Bool × WatersSimState) :=
  if request.2.length == len then
    (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r : ZMod (P.G₀.order c.desc) =>
      let res := watersSimKeyWord P c request.2 r.val
      (res.1, ⟨state.aborted || res.2, request.2 :: state.queried⟩)
  else
    PMF.pure ([], ⟨state.aborted, request.2 :: state.queried⟩)

private noncomputable def watersSimBody (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) : Game :=
  let dn := d n
  let q := P.G₀.order dn
  let caller := watersSimCallerUnifM P dn (ℓ n) n (Cslib.Probability.dyadicSize (M_bound n))
    a b kIdx.val xH.val (List.ofFn fun i => (xT i).val) yH yT
  (ProbOracleComp.runWith (watersSimKeyHandlerUnif P (ℓ n) caller)
    (adv.choose n caller.mpk) ⟨false, []⟩).bind fun out1 =>
  let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
    (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
    (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) caller.yH caller.yT (choiceId out1)
  (ProbOracleComp.runWith (watersSimKeyHandlerUnif P (ℓ n) caller)
    (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
    !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n caller.mpk
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
      !(out2.2.queried.contains (choiceId out1)) &&
      (watersSimFMod q caller.kIdx caller.mMod caller.xH caller.xT (choiceId out1) == 0) &&
      out2.1

/-- Real Decision BDH distinguisher game with exact uniform `ZMod q` exponents. -/
noncomputable def watersDBDHDistinguisherUnifGame (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  let q := P.G₀.order (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
          (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind fun xH =>
            (PMF.uniformOfFintype (Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind
              fun xT =>
              (PMF.uniformOfFintype (ZMod q)).bind fun yH =>
                (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
                  watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT

private theorem watersSimCallerNat_equiv (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (ℓ M_bound : ℕ → ℕ) (n : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ) (xT : List ℕ)
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let cNat := watersSimBuild P M_bound n dn (P.G₀.encode dn (a • P.G₀.generator dn))
      (P.G₁.encode dn (a • P.G₁.generator dn)) (P.G₀.encode dn (b • P.G₀.generator dn))
      kIdx xH xT yH (List.ofFn yT)
    let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx xH xT yH (fun i => yT i)
    cNat.mpk = cUnif.mpk ∧
    (∀ ident r, watersSimKeyWord P cNat ident r =
      watersSimKeyWord P cUnif ident (r : ZMod (P.G₀.order dn)).val) ∧
    (∀ w1 z mW ident,
      watersSimChallengeCT P dn w1 z mW cNat.yH cNat.yT ident =
        watersSimChallengeCT P dn w1 z mW cUnif.yH cUnif.yT ident) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro m cNat cUnif
  have hu0 : cNat.u0Words = cUnif.u0Words := by
    dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM]
    rw [map_zip_smul_zmod_val P.G₀ dn a xT yT]
    simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]
  have hmpk : cNat.mpk = cUnif.mpk := by
    dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM]
    rw [map_zip_smul_zmod_val P.G₀ dn a xT yT, map_zip_smul_zmod_val P.G₁.toFamily dn a xT yT]
    simp only [P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hjMod (ident : List Bool) :
      (cNat.yH + watersSumXT cNat.yT ident) % P.G₀.order dn =
        (cUnif.yH + watersSumXT cUnif.yT ident) % P.G₀.order dn := by
    have hz : ((yH + watersSumXT (List.ofFn yT) ident : ℕ) : ZMod (P.G₀.order dn)) =
        (((yH : ZMod (P.G₀.order dn)).val +
          watersSumXT (List.ofFn fun i => (yT i : ZMod (P.G₀.order dn)).val) ident : ℕ) :
            ZMod (P.G₀.order dn)) := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val, watersSumXT_mod_zmod]
    simpa only [cNat, cUnif, watersSimBuild, watersSimCallerUnifM, ZMod.val_natCast] using
      congrArg ZMod.val hz
  refine ⟨hmpk, fun ident r => ?_, fun w1 z mW ident => by
    dsimp only [watersSimChallengeCT]; rw [hjMod ident]⟩
  let q := P.G₀.order dn
  let fH := (xH + (q - (kIdx * m) % q)) % q
  let hd := (fH : ZMod q) • (a • P.G₀.generator dn) + (yH : ZMod q) • P.G₀.generator dn
  let tl := (xT.zip (List.ofFn fun i => (yT i : ZMod q).val)).map fun p =>
    (p.1 : ZMod q) • (a • P.G₀.generator dn) + (p.2 : ZMod q) • P.G₀.generator dn
  have hh0 : watersHashWord P.G₀ dn cUnif.u0Words ident =
      P.G₀.encode dn (watersTypedHash hd tl ident) := by
    have hlist : cUnif.u0Words = P.G₀.encode dn hd :: List.map (P.G₀.encode dn) tl := by
      dsimp only [cUnif, watersSimCallerUnifM, hd, tl, fH, q]
      simp only [P.G₀.smul_encode, P.G₀.add_encode, List.map_map, Function.comp_def,
        ZMod.natCast_zmod_val]
    rw [hlist, ← List.map_cons, watersHashWord_encode]
  dsimp only [watersSimKeyWord]
  rw [show cNat.desc = dn from rfl, show cUnif.desc = dn from rfl, hu0, hjMod ident, hh0]
  dsimp only [cNat, cUnif, m, watersSimBuild, watersSimCallerUnifM]
  simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]

private theorem isCanonicalWatersMPK_watersSimCallerUnifM (P : PairingGroupFamily)
    (dn : P.G₀.Desc) (len n m : ℕ) (a b : ZMod (P.G₀.order dn)) (kIdx xH : ℕ)
    {xT : List ℕ} (hxT : xT.length = len)
    (yH : ZMod (P.G₀.order dn)) (yT : Fin len → ZMod (P.G₀.order dn)) :
    IsCanonicalWatersMPK P dn len
      (watersSimCallerUnifM P dn len n m a b kIdx xH xT yH yT).mpk := by
  let q := P.G₀.order dn
  let fH := (xH + (q - (kIdx * m) % q)) % q
  let yTList := List.ofFn fun i => (yT i).val
  refine ⟨a • P.G₁.generator dn, b • P.G₀.generator dn,
    ((fH : ZMod q) • (a • P.G₀.generator dn) + (yH.val : ZMod q) • P.G₀.generator dn) ::
      (xT.zip yTList).map (fun p =>
        (p.1 : ZMod q) • (a • P.G₀.generator dn) + (p.2 : ZMod q) • P.G₀.generator dn),
    ((fH : ZMod q) • (a • P.G₁.generator dn) + (yH.val : ZMod q) • P.G₁.generator dn) ::
      (xT.zip yTList).map (fun p =>
        (p.1 : ZMod q) • (a • P.G₁.generator dn) + (p.2 : ZMod q) • P.G₁.generator dn),
    ?_, ?_, ?_⟩
  · simp only [watersSimCallerUnifM, List.map_cons, List.map_map, Function.comp_def,
      P.G₀.smul_encode, P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode, q, fH, yTList]
  · simp [yTList, hxT]
  · simp [yTList, hxT]

private theorem watersSimCallerUnifM_mpk_len (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (m : ℕ) (a b : ZMod (P.G₀.order (d n))) (kIdx xH : ℕ)
    {xT : List ℕ} (hxT : xT.length = ℓ n)
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx xH xT yH yT).mpk.length ≤ B.mpkLen :=
  (isCanonicalWatersMPK_watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx xH hxT yH yT).length_le B

private theorem closeTo_watersDBDHDistinguisher_caller (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ℕ) (yT : Fin (ℓ n) → ℕ) :
    let dn := d n
    let q := P.G₀.order dn
    let cNat := watersSimBuild P M_bound n dn (P.G₀.encode dn (a • P.G₀.generator dn))
      (P.G₁.encode dn (a • P.G₁.generator dn)) (P.G₀.encode dn (b • P.G₀.generator dn))
      kIdx.val xH.val (List.ofFn fun i => (xT i).val) yH (List.ofFn yT)
    CloseTo
      ((ProbOracleComp.runWith (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st))
          (adv.choose n cNat.mpk) ⟨false, []⟩).bind fun out1 =>
        let ct := watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
          (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
          (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) cNat.yH cNat.yT (choiceId out1)
        (ProbOracleComp.runWith (fun req st => ProbComp.eval (watersSimKeyHandler P ℓ cNat req st))
          (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
          !out2.2.aborted &&
            watersValidEncoded P d ℓ isElemT n cNat.mpk
              (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
            !(out2.2.queried.contains (choiceId out1)) &&
            (watersSimFMod q cNat.kIdx cNat.mMod cNat.xH cNat.xT (choiceId out1) == 0) && out2.1)
      (watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH (fun i => yT i))
      ((((B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro dn q cNat
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let cUnif := watersSimCallerUnifM P dn (ℓ n) n m a b kIdx.val xH.val
    (List.ofFn fun i => (xT i).val) yH (fun i => yT i)
  have heq := watersSimCallerNat_equiv P dn ℓ M_bound n a b kIdx.val xH.val
    (List.ofFn fun i => (xT i).val) yH yT
  have hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) cUnif.mpk :=
    isCanonicalWatersMPK_watersSimCallerUnifM P dn (ℓ n) n m a b kIdx.val xH.val (by simp) _ _
  have hmpk : cUnif.mpk.length ≤ B.mpkLen :=
    watersSimCallerUnifM_mpk_len P B m a b kIdx.val xH.val (by simp) _ _
  have hstep : ∀ req st, CloseTo (ProbComp.eval (watersSimKeyHandler P ℓ cNat req st))
      (watersSimKeyHandlerUnif P (ℓ n) cUnif req st) ((((1 : ℝ≥0) / 2 ^ n : ℝ≥0)) : ℝ≥0∞) := by
    intro req st
    dsimp only [watersSimKeyHandler, watersSimKeyHandlerUnif]
    rw [show cNat.secParam = n from rfl, show cNat.desc = dn from rfl]
    by_cases hc : req.2.length = ℓ n
    · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
      have hk := heq.2.1 req.2
      rw [show ((P.G₀.sampleExp n dn).eval.bind fun r => _) =
          ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).map (fun r =>
            ((watersSimKeyWord P cUnif req.2 r.val).1,
              WatersSimState.mk (st.aborted || (watersSimKeyWord P cUnif req.2 r.val).2)
                (req.2 :: st.queried))) from by
        simp only [PMF.map, pmf_norm, cNat, cUnif, m, hk]]
      exact (P.G₀.closeTo_uniform_sampleExp n dn).symm.map _
    · simp only [hc, beq_iff_eq, ↓reduceIte, ProbComp.eval_pure]
      exact (CloseTo.refl _).mono bot_le
  have hch := ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
    (B.choose_q cUnif.mpk hcanon hmpk) ⟨false, []⟩
  dsimp only [watersSimBody]
  rw [heq.1]
  refine (hch.bind (δ := ((((B.qGuess : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    fun ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩ hout1 => ?_).mono (le_of_eq ?_)
  · dsimp only [choiceId, choiceMsg₀, choiceMsg₁, choiceState]
    rw [heq.2.2]
    by_cases hv : watersValidEncoded P d ℓ isElemT n cUnif.mpk (ident, m0) (ident, m1) = true
    · obtain ⟨mLog, hmLog⟩ : ∃ mLog : P.GT.Carrier dn,
          (if bit then m1 else m0) = P.GT.encode dn mLog := by
        simp only [watersValidEncoded, Bool.and_eq_true] at hv
        cases bit <;> [exact hisElem_sound dn m0 hv.1.2; exact hisElem_sound dn m1 hv.2]
      have hstate : state1.length ≤ B.stateLen := B.choose_state cUnif.mpk _
        (watersSimKeyHandlerUnif P (ℓ n) cUnif) ⟨false, []⟩ st1 ((ident, m0, m1), state1)
        hcanon hmpk hout1
      have hctLen : (watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
          (P.GT.encode dn ((a * b * c) • P.GT.generator dn))
          (if bit then m1 else m0) cUnif.yH cUnif.yT ident).length ≤ B.ctLen := by
        dsimp only [watersSimChallengeCT]; rw [hmLog, P.GT.add_encode, P.G₁.smul_encode]
        exact B.ct_bound (B.cap_gt _) (B.cap_g1 _) (B.cap_g1 _)
      refine ((ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
        (B.guess_q state1 _ hstate hctLen) st1).map _).mono (le_of_eq ?_)
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by rw [mul_one_div])
    · have hvf := Bool.eq_false_iff.mpr hv
      dsimp only [cUnif, m, dn] at hvf ⊢
      simp only [hvf, Bool.and_false, Bool.false_and, PMF.map, Function.comp_def, PMF.bind_const]
      exact (CloseTo.refl _).mono bot_le
  · rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

/-- Replacing approximate `sampleExp` exponents by exact uniform `ZMod q` exponents in the real
DBDH distinguisher game shifts distinguishing advantage by at most `(1 + ℓ + Q₁ + Q₂) / 2^n`. -/
theorem advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool) :
    Game.advantage (P.dbdhRealGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit) n)
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) ≤
      ((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  let dn := d n
  let q := P.G₀.order dn
  dsimp only [PairingGroupFamily.dbdhRealGame, Game.withSetup, watersDBDHDistinguisherUnifGame]
  rw [PMF.pure_bind, eval_dbdhRealExperiment]
  peel_binds a b c
  simp only [watersDBDHDistinguisher, watersSimSetup, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicate_iid, ProbComp.eval_sampleDyadicIndex, PMF.iid_uniformOfFintype,
    PMF.iid_map, ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
  peel_binds kIdx xH xT
  have h2 : ((P.G₀.sampleExp n dn).eval.bind fun yH =>
        (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n)).bind fun yT =>
          watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH (fun i => yT i)) =
      ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)).bind fun yH' =>
        (PMF.iid ((P.G₀.sampleExp n dn).eval.map (↑· : ℕ → ZMod q)) (ℓ n)).bind fun yT' =>
          watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH' yT' := by
    simp only [PMF.iid_map, PMF.bind_map, Function.comp_def]
  have ha := (P.G₀.closeTo_uniform_sampleExp n dn).symm
  have hb := closeTo_iid_sampleExp_fin P dn n (ℓ n)
  refine (CloseTo.trans
    (ν := ((P.G₀.sampleExp n dn).eval.bind fun yH =>
      (PMF.iid (P.G₀.sampleExp n dn).eval (ℓ n)).bind fun yT =>
        watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH (fun i => yT i)))
    (ε := ((((B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    ?_ (by rw [h2]; exact ha.bind fun yH' _ => hb.bind fun yT' _ => CloseTo.refl _)).mono
    (le_of_eq ?_)
  · peel_binds yH yT
    simpa only [PMF.map, Function.comp_def] using
      closeTo_watersDBDHDistinguisher_caller P M_bound hisElem_sound B bit a b c kIdx xH xT yH yT
  · rw [add_zero, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by push_cast; ring)

/-! ### Exact Algebraic Coupling and Identical-Until-Bad Trace Equivalence -/

private theorem watersSimCallerUnifM_eq_watersSetupDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let keys := watersSetupDet P dn len a b zH zT
    c.mpk = keys.1 ∧ c.u0Words = mskUZero keys.2 := by
  intro q fH zH zT c keys
  have hh0 := smul_add_encode_affine P.G₀ dn a yH fH
  have hh1 := smul_add_encode_affine P.G₁.toFamily dn a yH fH
  have ht0 := map_zip_affine_encode P.G₀ dn a xT yT
  have ht1 := map_zip_affine_encode P.G₁.toFamily dn a xT yT
  dsimp only [c, keys, watersSimCallerUnifM, watersSetupDet]
  rw [show P.G₀.add (dn, _, _) = _ from hh0, show P.G₁.add (dn, _, _) = _ from hh1,
    ht0, show ((List.ofFn xT).zip _).map _ = _ from ht1, mskUZero_packMSK]
  exact ⟨rfl, rfl⟩

private theorem watersSimKeyWord_eq_keyGenDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (ident : List Bool) (hlen : ident.length = len)
    (r : ZMod (P.G₀.order dn))
    (hf : watersSimFMod (P.G₀.order dn) kIdx m xH (List.ofFn xT) ident ≠ 0) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b zH zT).2
    let fZ : ZMod q := (watersSimFMod q kIdx m xH (List.ofFn xT) ident : ZMod q)
    watersSimKeyWord P c ident r.val =
      (watersKeyGenDet P dn len msk ident (r - b * fZ⁻¹), false) := by
  have _ : Fact (P.G₀.order dn).Prime := ⟨P.G₀.prime_order dn⟩
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c msk fZ
  have hpos : 0 < q := (P.G₀.prime_order dn).pos
  have hlt : watersSimFMod q kIdx m xH (List.ofFn xT) ident < q := Nat.mod_lt _ hpos
  have hfZ_ne : fZ ≠ 0 := fun h0 =>
    hf (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ q).mp h0) hlt)
  have hcop : Nat.Coprime (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q :=
    ((P.G₀.prime_order dn).coprime_iff_not_dvd.mpr fun hd =>
      hf (Nat.eq_zero_of_dvd_of_lt hd hlt)).symm
  have hinvF : (BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q : ZMod q) =
      fZ⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hcop, ZMod.natCast_zmod_val]
  have heqv := watersSimCallerUnifM_eq_watersSetupDet P dn len n m kIdx xH xT a b yH yT
  have hhash : watersHashWord P.G₀ dn (mskUZero msk) ident =
      P.G₀.encode dn ((fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) •
        P.G₀.generator dn) := by
    dsimp only [msk, watersSetupDet]
    rw [mskUZero_packMSK, watersHashWord_ofFn_smul P.G₀ dn zH zT ident,
      watersScalarHash_linear q len a xT yT zT (fun _ => rfl)]
    congr 2
    dsimp only [fZ, zH]
    rw [zmod_watersSimFMod]; ring
  have hjMod : (((c.yH + watersSumXT c.yT ident) % q : ℕ) : ZMod q) =
      yH + (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q) := by
    change (((yH.val + watersSumXT (List.ofFn fun i => (yT i).val) ident) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  have hcoeff1 : (((q - ((c.yH + watersSumXT c.yT ident) % q *
      BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q) % q) % q : ℕ) :
      ZMod q) = -((yH + (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q)) * fZ⁻¹) := by
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, Nat.cast_mul, hjMod, hinvF]
  have hcoeff2 : (((q - BinaryGcd.modInv (watersSimFMod q kIdx m xH (List.ofFn xT) ident) q % q) %
      q : ℕ) : ZMod q) = -fZ⁻¹ := by
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, hinvF]
  dsimp only [watersSimKeyWord, watersKeyGenDet]
  rw [show c.desc = dn from rfl, show watersSimFMod q c.kIdx c.mMod c.xH c.xT ident =
      watersSimFMod q kIdx m xH (List.ofFn xT) ident from rfl, beq_false_of_ne hf, heqv.2, hhash,
    show mskSecretWord msk = P.G₀.encode dn ((a * b) • P.G₀.generator dn) from by
      dsimp only [msk, watersSetupDet]; rw [mskSecretWord_packMSK],
    show c.rightZeroWord = P.G₀.encode dn (b • P.G₀.generator dn) from rfl]
  dsimp only [q] at hcoeff1 hcoeff2 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, hlen, beq_self_eq_true, Prod.mk.injEq, and_true,
    P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val, hcoeff1, hcoeff2, ← mul_smul,
    ← add_smul]
  have h1 : r * (fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) +
        -((yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) * fZ⁻¹) * b =
      a * b + (r - b * fZ⁻¹) *
        (fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) := by
    calc _ = b * (fZ⁻¹ * fZ) * a +
          (r - b * fZ⁻¹) * (fZ * a + (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident)) := by
            ring
      _ = _ := by rw [inv_mul_cancel₀ hfZ_ne, mul_one]; ring
  rw [h1, show r + -fZ⁻¹ * b = r - b * fZ⁻¹ by ring]

private theorem watersSimChallengeCT_eq_encryptDet (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b c yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) (ident mWord : List Bool) (hlen : ident.length = len)
    (hf : watersSimFMod (P.G₀.order dn) kIdx m xH (List.ofFn xT) ident = 0) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let keys := watersSetupDet P dn len a b zH zT
    watersSimChallengeCT P dn (P.G₁.encode dn (c • P.G₁.generator dn))
      (P.GT.encode dn ((a * b * c) • P.GT.generator dn)) mWord yH.val
      (List.ofFn fun i => (yT i).val) ident =
      watersEncryptDet P dn len keys.1 ident mWord c := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT keys
  have hf0 : (fH : ZMod q) + (watersSumXT (List.ofFn xT) ident : ZMod q) = 0 := by
    rw [← zmod_watersSimFMod, hf, Nat.cast_zero]
  have hhash : watersHashWord P.G₁.toFamily dn (mpkUOne keys.1) ident =
      P.G₁.encode dn ((yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) •
        P.G₁.generator dn) := by
    dsimp only [keys, watersSetupDet]
    rw [mpkUOne_packMPK, watersHashWord_ofFn_smul P.G₁.toFamily dn zH zT ident,
      watersScalarHash_linear q len a xT yT zT (fun _ => rfl)]
    congr 2
    calc zH + ((watersSumXT (List.ofFn xT) ident : ZMod q) * a +
            (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q))
        = ((fH : ZMod q) + (watersSumXT (List.ofFn xT) ident : ZMod q)) * a +
            (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) := by dsimp only [zH]; ring
      _ = _ := by rw [hf0, zero_mul, zero_add]
  dsimp only [watersSimChallengeCT, watersEncryptDet]
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  rw [hhash]
  dsimp only [keys, watersSetupDet]
  simp only [mpkG2Zero_packMPK, mpkG1One_packMPK, P.pairEncoded_encode,
    P.pair_smul_generator_smul_generator]
  rw [P.GT.smul_encode, P.G₁.smul_encode, P.G₁.smul_encode, P.G₁.smul_encode,
    ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val,
    ← mul_smul, ← mul_smul, ← mul_smul]
  simp only [show c * (b * a) = a * b * c by ring,
    show c * (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) =
      (yH + watersSumXT (List.ofFn fun i => (yT i).val) ident) * c by ring]

private noncomputable def realLoggingKeyHandler (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len kIdx mMod xH : ℕ) (xT : List ℕ) (msk : List Bool)
    (request : Unit × List Bool) (state : WatersSimState) : PMF (List Bool × WatersSimState) :=
  let q := P.G₀.order dn
  if request.2.length == len then
    let fZero := watersSimFMod q kIdx mMod xH xT request.2 == 0
    (watersKeyGenUnif P dn len msk request.2).map fun sk =>
      (sk, ⟨state.aborted || fZero, request.2 :: state.queried⟩)
  else
    PMF.pure ([], ⟨state.aborted, request.2 :: state.queried⟩)

private theorem absorb_sumHandler_of_step
    {h : Unit × List Bool → StateT WatersSimState PMF (List Bool)}
    (hstep : ∀ req (s : WatersSimState), s.aborted = true →
      ∀ x ∈ (h req s).support, x.2.aborted = true) :
    ∀ q (s : WatersSimState), s.aborted = true →
      ∀ x ∈ (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h q s).support,
        x.2.aborted = true := by
  intro q s hs x hx
  cases q with
  | inl _ =>
    supp_cases hx [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure] with ⟨_, _, rfl⟩
    exact hs
  | inr qry => exact hstep qry s hs x hx

private theorem identicalUntilBad_watersSim_realLogging (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len n m kIdx xH : ℕ) (xT : Fin len → ℕ) (a b yH : ZMod (P.G₀.order dn))
    (yT : Fin len → ZMod (P.G₀.order dn)) :
    let q := P.G₀.order dn
    let fH := (xH + (q - (kIdx * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i : Fin len => (xT i : ZMod q) * a + yT i
    let c := watersSimCallerUnifM P dn len n m a b kIdx xH (List.ofFn xT) yH yT
    let msk := (watersSetupDet P dn len a b zH zT).2
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (watersSimKeyHandlerUnif P len c))
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (realLoggingKeyHandler P dn len kIdx m xH (List.ofFn xT) msk))
      (fun st => st.aborted = true) := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro q fH zH zT c msk
  refine ⟨?_, absorb_sumHandler_of_step fun req s hs x hx => ?_,
    absorb_sumHandler_of_step fun req s hs x hx => ?_⟩
  · intro req st _ res st' hst'
    cases req with
    | inl _ => rfl
    | inr qry =>
      change (watersSimKeyHandlerUnif P len c qry st) (res, st') =
        (realLoggingKeyHandler P dn len kIdx m xH (List.ofFn xT) msk qry st) (res, st')
      dsimp only [watersSimKeyHandlerUnif, realLoggingKeyHandler]
      by_cases hlen : qry.2.length = len
      · simp only [hlen, beq_self_eq_true, ↓reduceIte, watersKeyGenUnif]
        by_cases hf : watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 = 0
        · refine ((PMF.apply_eq_zero_iff _ _).mpr fun hm => ?_).trans
            ((PMF.apply_eq_zero_iff _ _).mpr fun hm => ?_).symm
          · supp_cases hm with ⟨r, _, hprod⟩
            have hwa : (watersSimKeyWord P c qry.2 r.val).2 = true := by
              dsimp only [watersSimKeyWord, c, watersSimCallerUnifM]
              change (if (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0) = true then
                ([], true) else _).2 = true
              simp only [hf, beq_self_eq_true, ↓reduceIte]
            exact hst' (by simpa [hwa] using (congrArg WatersSimState.aborted hprod).symm)
          · supp_cases hm with ⟨_, ⟨_, _, rfl⟩, hprod⟩
            exact hst' (by
              have ha := congrArg WatersSimState.aborted hprod.2
              dsimp only [q] at ha; rw [hf, beq_self_eq_true, Bool.or_true] at ha; exact ha.symm)
        · refine congrArg (fun p : PMF (List Bool × WatersSimState) => p (res, st')) ?_
          have heqR (r : ZMod q) : ((watersSimKeyWord P c qry.2 r.val).1,
              WatersSimState.mk (st.aborted || (watersSimKeyWord P c qry.2 r.val).2)
                (qry.2 :: st.queried)) =
              (watersKeyGenDet P dn len msk qry.2
                (r - b * (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹),
                WatersSimState.mk
                  (st.aborted || (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 == 0))
                  (qry.2 :: st.queried)) := by
            rw [watersSimKeyWord_eq_keyGenDet P dn len n m kIdx xH xT a b yH yT qry.2 hlen r hf,
              beq_false_of_ne hf]
          change PMF.map (fun r : ZMod q => ((watersSimKeyWord P c qry.2 r.val).1,
              WatersSimState.mk (st.aborted || (watersSimKeyWord P c qry.2 r.val).2)
                (qry.2 :: st.queried))) (PMF.uniformOfFintype (ZMod q)) = _
          simp_rw [heqR, PMF.map_comp]
          relabel_uniform
            (Equiv.subRight (b * (watersSimFMod q kIdx m xH (List.ofFn xT) qry.2 : ZMod q)⁻¹))
            with r
      · simp only [beq_false_of_ne hlen, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [watersSimKeyHandlerUnif] at hx
    split_ifs at hx
    · supp_cases hx with ⟨_, _, rfl⟩; simp [hs]
    · supp_cases hx with ⟨rfl⟩; exact hs
  · dsimp only [realLoggingKeyHandler] at hx
    split_ifs at hx
    · supp_cases hx [watersKeyGenUnif] with ⟨_, _, rfl⟩; simp [hs]
    · supp_cases hx with ⟨rfl⟩; exact hs

/-- Joint outcome of the exact-uniform Waters IBE game: whether the adversary won, its chosen
challenge identity, and the full list of queried identities. -/
structure WatersOutcome where
  /-- Whether the adversary won (valid challenge, unqueried challenge identity, output `true`). -/
  win : Bool
  /-- Challenge identity produced by the adversary's first stage. -/
  challengeId : List Bool
  /-- All identities queried to the key-extraction oracle across both stages. -/
  queried : List (List Bool)

private noncomputable def watersOutcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c zH : ZMod (P.G₀.order (d n))) (zT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    PMF WatersOutcome :=
  let dn := d n
  let keys := watersSetupDet P dn (ℓ n) a b zH zT
  (ProbOracleComp.runWith (ibeKeyOracleUnif P dn (ℓ n) keys.2)
    (adv.choose n keys.1) []).bind fun out1 =>
  if watersValidEncoded P d ℓ isElemT n keys.1
      (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true then
    let ct := watersEncryptDet P dn (ℓ n) keys.1 (choiceId out1)
      (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) c
    (ProbOracleComp.runWith (ibeKeyOracleUnif P dn (ℓ n) keys.2)
      (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
      ⟨out2.1 && !(out2.2.contains (choiceId out1)), choiceId out1, out2.2⟩
  else PMF.pure ⟨false, choiceId out1, out1.2⟩

/-- Joint outcome `WatersOutcome` of the exact-uniform real Waters IBE game. -/
noncomputable def watersOutcomePMF (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    PMF WatersOutcome :=
  let q := P.G₀.order (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
          (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
            watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT

/-- The real uniform-exponent IBE game is the `WatersOutcome.win` marginal of `watersOutcomePMF`. -/
theorem watersIBEUnifGame_eq_watersOutcome (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    watersIBEUnifGame P d ℓ isElemT adv bit n =
      (watersOutcomePMF P d ℓ isElemT adv bit n).map WatersOutcome.win := by
  dsimp only [watersIBEUnifGame, watersSetupUnif, watersOutcomePMF, watersOutcomeStep]
  simp only [pmf_norm]
  peel_binds a b
  let q := P.G₀.order (d n)
  let tail zH zT out1 c :=
    PMF.map WatersOutcome.win (if watersValidEncoded P d ℓ isElemT n
        (watersSetupDet P (d n) (ℓ n) a b zH zT).1
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true then
      PMF.map (fun out2 => WatersOutcome.mk (out2.1 && !out2.2.contains (choiceId out1))
          (choiceId out1) out2.2)
        (ProbOracleComp.runWith
          (ibeKeyOracleUnif P (d n) (ℓ n) (watersSetupDet P (d n) (ℓ n) a b zH zT).2)
          (adv.guess n (choiceState out1) (watersEncryptDet P (d n) (ℓ n)
            (watersSetupDet P (d n) (ℓ n) a b zH zT).1 (choiceId out1)
            (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) c)) out1.2)
    else PMF.pure ⟨false, choiceId out1, out1.2⟩)
  have hswap : ((PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
          (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
            (ProbOracleComp.runWith
                (ibeKeyOracleUnif P (d n) (ℓ n) (watersSetupDet P (d n) (ℓ n) a b zH zT).2)
                (adv.choose n (watersSetupDet P (d n) (ℓ n) a b zH zT).1) []).bind fun out1 =>
              tail zH zT out1 c) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun zH =>
        (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
          (ProbOracleComp.runWith
              (ibeKeyOracleUnif P (d n) (ℓ n) (watersSetupDet P (d n) (ℓ n) a b zH zT).2)
              (adv.choose n (watersSetupDet P (d n) (ℓ n) a b zH zT).1) []).bind fun out1 =>
            (PMF.uniformOfFintype (ZMod q)).bind fun c => tail zH zT out1 c) := by pmf_swap
  rw [hswap]
  peel_binds zH zT out1
  dsimp only [tail]
  by_cases hv : watersValidEncoded P d ℓ isElemT n (watersSetupDet P (d n) (ℓ n) a b zH zT).1
      (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) = true
  · have hlen : ((choiceId out1).length == ℓ n) = true := by
      simp only [watersValidEncoded, Bool.and_eq_true] at hv; exact hv.1.1.1
    dsimp only [watersEncryptUnif]
    simp only [hv, ↓reduceIte, hlen, pmf_norm]; rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]

private noncomputable def watersRealLogBody (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) : PMF Bool :=
  let dn := d n
  let q := P.G₀.order dn
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let xTList := List.ofFn fun i => (xT i).val
  let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
  let keys := watersSetupDet P dn (ℓ n) a b ((fH : ZMod q) * a + yH)
    (fun i => (xT i : ZMod q) * a + yT i)
  let oLog := realLoggingKeyHandler P dn (ℓ n) kIdx.val m xH.val xTList keys.2
  (ProbOracleComp.runWith oLog (adv.choose n keys.1) ⟨false, []⟩).bind fun out1 =>
    let ct := watersEncryptDet P dn (ℓ n) keys.1 (choiceId out1)
      (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) c
    (ProbOracleComp.runWith oLog (adv.guess n (choiceState out1) ct) out1.2).map fun out2 =>
      !out2.2.aborted &&
        watersValidEncoded P d ℓ isElemT n keys.1
          (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
        !(out2.2.queried.contains (choiceId out1)) &&
        (watersSimFMod q kIdx.val m xH.val xTList (choiceId out1) == 0) && out2.1

private theorem watersSimBody_eq_realLogBody_true (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    (watersSimBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true =
      (watersRealLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT) true := by
  let dn := d n
  let q := P.G₀.order dn
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let xTList := List.ofFn fun i => (xT i).val
  let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
  let keys := watersSetupDet P dn (ℓ n) a b ((fH : ZMod q) * a + yH)
    (fun i => (xT i : ZMod q) * a + yT i)
  have heqv := watersSimCallerUnifM_eq_watersSetupDet P dn (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT
  have hib := identicalUntilBad_watersSim_realLogging P dn (ℓ n) n m kIdx.val xH.val
    (fun i => (xT i).val) a b yH yT
  dsimp only [watersSimBody, watersRealLogBody, PMF.map]
  simp only [PMF.bind_apply, PMF.pure_apply, Function.comp_def, mul_ite, mul_one, mul_zero,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun out1 => tsum_congr fun out2 => ?_
  have hmpkEq : (watersSimCallerUnifM P (d n) (ℓ n) n (Cslib.Probability.dyadicSize (M_bound n))
      a b kIdx.val xH.val (List.ofFn fun i => (xT i).val) yH yT).mpk = keys.1 := heqv.1
  simp only [eq_comm (a := true), hmpkEq]
  have hfields :
      (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx.val xH.val xTList yH yT).kIdx = kIdx.val ∧
      (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx.val xH.val xTList yH yT).mMod = m ∧
      (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx.val xH.val xTList yH yT).xH = xH.val ∧
      (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx.val xH.val xTList yH yT).xT = xTList ∧
      (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx.val xH.val xTList yH yT).yH = yH.val ∧
      (watersSimCallerUnifM P (d n) (ℓ n) n m a b kIdx.val xH.val xTList yH yT).yT =
        List.ofFn (fun i => (yT i).val) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [keys, dn, q, m, xTList, fH] at hfields ⊢
  rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1, hfields.2.2.2.2.2]
  by_cases hcond : (!out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n keys.1
        (choiceId out1, choiceMsg₀ out1) (choiceId out1, choiceMsg₁ out1) &&
      !(out2.2.queried.contains (choiceId out1)) &&
      (watersSimFMod q kIdx.val m xH.val xTList (choiceId out1) == 0) && out2.1) = true
  · dsimp only [keys, dn, q, m, xTList, fH] at hcond
    simp only [hcond, ↓reduceIte]
    have hcond' := hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond'
    have hna2 : ¬out2.2.aborted = true := by simp [hcond'.1.1.1.1]
    have hlen : (choiceId out1).length = ℓ n := by
      have hv := hcond'.1.1.1.2
      simp only [watersValidEncoded, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.1
    have hct := watersSimChallengeCT_eq_encryptDet P dn (ℓ n) m kIdx.val xH.val
      (fun i => (xT i).val) a b c yH yT (choiceId out1)
      (if bit then choiceMsg₁ out1 else choiceMsg₀ out1) hlen (beq_iff_eq.mp hcond'.1.2)
    simp only [ProbOracleComp.runWith_eq_run_interpret]
    by_cases hna1 : out1.2.aborted = true
    · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => hna2
          (OracleComp.bad_of_mem_support_run hib.absorb_first _ hna1 out2 hm),
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hna2
          (OracleComp.bad_of_mem_support_run hib.absorb_second _ hna1 out2 hm),
        mul_zero, mul_zero]
    · rw [hct, hib.run_apply (adv.choose n keys.1) ⟨false, []⟩ out1.1 out1.2 hna1,
        hib.run_apply (adv.guess n (choiceState out1) _) out1.2 out2.1 out2.2 hna2]
  · dsimp only [keys, dn, q, m, xTList, fH] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem watersRealLogBody_eq_outcomeStep (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a b c : ZMod (P.G₀.order (d n))) (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n)))
    (xH : Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (xT : Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))
    (yH : ZMod (P.G₀.order (d n))) (yT : Fin (ℓ n) → ZMod (P.G₀.order (d n))) :
    let q := P.G₀.order (d n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let fH := (xH.val + (q - (kIdx.val * m) % q)) % q
    let zH := (fH : ZMod q) * a + yH
    let zT := fun i => (xT i : ZMod q) * a + yT i
    let xTList := List.ofFn fun i => (xT i).val
    watersRealLogBody P d ℓ M_bound isElemT adv bit n a b c kIdx xH xT yH yT =
      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map fun r =>
        r.win && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val xTList r.challengeId r.queried := by
  intro q m fH zH zT xTList
  let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
  let oLog := realLoggingKeyHandler P (d n) (ℓ n) kIdx.val m xH.val xTList keys.2
  let inv (st : WatersSimState) : Prop :=
    st.aborted = st.queried.any fun qry =>
      qry.length == ℓ n && watersSimFMod q kIdx.val m xH.val xTList qry == 0
  have hinvStep : ∀ {α : Type} (prog : FunctionOracleComp Unit α) (st : WatersSimState)
      (x : α × WatersSimState), inv st → x ∈ (ProbOracleComp.runWith oLog prog st).support →
      inv x.2 := fun prog st x hst hx =>
    ProbOracleComp.runWith_invariant oLog inv (fun req s hs a s' hstep => by
      dsimp only [oLog, realLoggingKeyHandler] at hstep
      by_cases hl : req.2.length = ℓ n
      · simp only [hl, beq_self_eq_true, ↓reduceIte] at hstep
        supp_cases hstep with ⟨_, _, ⟨rfl, rfl⟩⟩
        simp only [inv, List.any_cons, hl, beq_self_eq_true, Bool.true_and, ← hs, Bool.or_comm]; rfl
      · simp only [hl, beq_iff_eq, ↓reduceIte] at hstep
        supp_cases hstep with ⟨_, hmk⟩; subst hmk
        simp only [inv, List.any_cons, beq_false_of_ne hl, Bool.false_and, Bool.false_or, hs])
      prog st hst x.1 x.2 hx
  have hmapQ : ∀ {α : Type} (prog : FunctionOracleComp Unit α) (st : WatersSimState),
      (ProbOracleComp.runWith oLog prog st).map (fun x => (x.1, x.2.queried)) =
        ProbOracleComp.runWith (ibeKeyOracleUnif P (d n) (ℓ n) keys.2) prog st.queried :=
    fun prog st => ProbOracleComp.runWith_map_state oLog (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
      WatersSimState.queried (fun req s => by
        dsimp only [oLog, realLoggingKeyHandler, ibeKeyOracleUnif, watersKeyGenUnif]
        split_ifs <;> simp [pmf_norm]) prog st
  dsimp only [watersRealLogBody, watersOutcomeStep]
  rw [PMF.map_bind, ← hmapQ (adv.choose n keys.1) ⟨false, []⟩, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out1 ho1 => ?_
  have hab1 := hinvStep (adv.choose n keys.1) ⟨false, []⟩ out1 rfl ho1
  dsimp only [Function.comp_def, choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  by_cases hv : watersValidEncoded P d ℓ isElemT n keys.1
      (out1.1.1.1, out1.1.1.2.1) (out1.1.1.1, out1.1.1.2.2) = true
  · dsimp only [keys, q, m, xTList, fH, zH, zT] at hv ⊢
    simp only [hv, ↓reduceIte, Bool.and_true]
    rw [← hmapQ (adv.guess n out1.1.2 _) out1.2, PMF.map_comp, PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun out2 ho2 => ?_
    have hab2 := hinvStep (adv.guess n out1.1.2 _) out1.2 out2 hab1 ho2
    have hnot : (!out2.2.aborted) = out2.2.queried.all (fun qry =>
        !(qry.length == ℓ n && watersSimFMod q kIdx.val m xH.val xTList qry == 0)) := by
      rw [hab2]; induction out2.2.queried <;> simp_all
    dsimp only [Function.comp_def, goodWatersSeedPred]
    rw [hnot]
    simp only [Bool.and_assoc]
    exact (by decide : ∀ A B C D : Bool, (A && (B && (C && D))) = (D && (B && (C && A)))) _ _ _ _
  · dsimp only [keys, q, m, xTList, fH, zH, zT] at hv ⊢
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, pmf_norm]
    exact PMF.map_const _ false

/-- **Decoupling theorem**: the uniform-exponent real Decision BDH distinguisher acceptance
probability equals the expectation over `watersOutcomePMF` of winning and drawing a good partition
seed. -/
theorem watersDBDHDistinguisherUnifGame_eq_watersOutcome (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) true =
      ((watersOutcomePMF P d ℓ isElemT adv bit n).bind fun r =>
        if r.win then
          ((PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
            (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (M_bound n)))).bind fun xH =>
              (PMF.uniformOfFintype
                  (Fin (ℓ n) → Fin (Cslib.Probability.dyadicSize (M_bound n)))).map
                fun xT => goodWatersSeedPred (P.G₀.order (d n)) (ℓ n) kIdx.val
                  (Cslib.Probability.dyadicSize (M_bound n)) xH.val (List.ofFn fun i => (xT i).val)
                  r.challengeId r.queried)
        else PMF.pure false) true := by
  let q := P.G₀.order (d n)
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let pred (kIdx : Fin (Cslib.Probability.dyadicSize (ℓ n))) (xH : Fin m)
      (xT : Fin (ℓ n) → Fin m) (r : WatersOutcome) : Bool :=
    r.win && goodWatersSeedPred q (ℓ n) kIdx.val m xH.val (List.ofFn fun i => (xT i).val)
      r.challengeId r.queried
  have hunroll : (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv bit n) true =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (PMF.uniformOfFintype (ZMod q)).bind fun c =>
            (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (ℓ n)))).bind fun kIdx =>
              (PMF.uniformOfFintype (Fin m)).bind fun xH =>
                (PMF.uniformOfFintype (Fin (ℓ n) → Fin m)).bind fun xT =>
                  (PMF.uniformOfFintype (ZMod q)).bind fun zH =>
                    (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
                      (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map
                        (pred kIdx xH xT)) true := by
    dsimp only [watersDBDHDistinguisherUnifGame]
    simp only [PMF.bind_apply, watersSimBody_eq_realLogBody_true, watersRealLogBody_eq_outcomeStep]
    refine tsum_congr fun a => congrArg _ (tsum_congr fun b => congrArg _ (tsum_congr fun c =>
      congrArg _ (tsum_congr fun kIdx => congrArg _ (tsum_congr fun xH => congrArg _
        (tsum_congr fun xT => congrArg _ ?_)))))
    have hshift : ((PMF.uniformOfFintype (ZMod q)).bind fun yH =>
          (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun yT =>
            (watersOutcomeStep P d ℓ isElemT adv bit n a b c
              ((((xH.val + (q - (kIdx.val * m) % q)) % q : ℕ) : ZMod q) * a + yH)
              (fun i => (xT i : ZMod q) * a + yT i)).map (pred kIdx xH xT)) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun zH =>
          (PMF.uniformOfFintype (Fin (ℓ n) → ZMod q)).bind fun zT =>
            (watersOutcomeStep P d ℓ isElemT adv bit n a b c zH zT).map (pred kIdx xH xT)) := by
      relabel_uniform
        (Equiv.addLeft ((((xH.val + (q - (kIdx.val * m) % q)) % q : ℕ) : ZMod q) * a)) with zH
      relabel_uniform (Equiv.addLeft fun i : Fin (ℓ n) => (xT i : ZMod q) * a) with zT
    simpa only [PMF.bind_apply] using congrArg (fun p : PMF Bool => p true) hshift
  rw [hunroll]
  refine congrArg (fun p : PMF Bool => p true) ?_
  dsimp only [watersOutcomePMF]
  simp only [pmf_norm]
  peel_binds a b c
  simp only [PMF.map, Function.comp_def]
  peel_binds zH zT r
  dsimp only [pred]
  cases r.win
  · simp [pmf_norm, PMF.bind_const]
  · simp only [↓reduceIte, Bool.true_and]; rfl

private theorem queried_len_le_of_isQueryBounded (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (len : ℕ) (msk : List Bool) {α : Type} {prog : FunctionOracleComp Unit α} {Q : ℕ}
    (hq : prog.IsQueryBounded Q) (s : List (List Bool)) (res : α × List (List Bool))
    (hmem : res ∈ (ProbOracleComp.runWith (ibeKeyOracleUnif P dn len msk) prog s).support) :
    res.2.length ≤ s.length + Q := by
  rw [← ProbOracleComp.run_interpret_withTranscript (ibeKeyOracleUnif P dn len msk) prog s []]
    at hmem
  supp_cases hmem with ⟨⟨a, s', tr⟩, htr, rfl⟩
  have hlen := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript (ibeKeyOracleUnif P dn len msk))
    (fun st => st.1.length = s.length + st.2.length)
    (fun req st hst a' st' hx => by
      supp_cases hx [OracleComp.withTranscript, ibeKeyOracleUnif] with ⟨⟨sk, q'⟩, hq', hmk⟩
      rcases hmk with ⟨rfl, rfl⟩
      obtain ⟨_, _, hmk2⟩ := hq'
      rcases hmk2 with ⟨rfl, rfl⟩
      simp [hst]; omega)
    prog (s, []) (by simp) a (s', tr) htr
  have htr_le := hq.length_transcript_le (ibeKeyOracleUnif P dn len msk) htr
  dsimp only at hlen ⊢
  omega

private theorem watersOutcomePMF_support_spec_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (bit : Bool)
    {r : WatersOutcome}
    (hr : r ∈ (watersOutcomePMF P d ℓ isElemT adv bit n).support) (hr1 : r.win = true) :
    r.challengeId.length = ℓ n ∧ ¬r.queried.contains r.challengeId ∧
      r.queried.length ≤ B.qChoose + B.qGuess := by
  supp_cases hr [watersOutcomePMF, watersOutcomeStep] with
    ⟨a, b, c, zH, zT, out1, ho1, hr'⟩
  rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
  dsimp only [choiceId, choiceMsg₀, choiceMsg₁, choiceState] at hr'
  let keys := watersSetupDet P (d n) (ℓ n) a b zH zT
  rcases hr' with ⟨hv, out2, ho2, rfl⟩ | ⟨_, rfl⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr1
    have hv' := hv
    simp only [watersValidEncoded, Bool.and_eq_true, beq_iff_eq] at hv'
    have hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) keys.1 :=
      isCanonicalWatersMPK_watersSetupDet P (d n) (ℓ n) a b zH zT
    have hmpk : keys.1.length ≤ B.mpkLen := watersSetupDet_mpk_len P B a b zH zT
    have hq1 : st1.length ≤ B.qChoose := by
      simpa only [List.length_nil, zero_add] using
        queried_len_le_of_isQueryBounded P (d n) (ℓ n) keys.2 (B.choose_q keys.1 hcanon hmpk) []
          (((ident, m0, m1), state1), st1) ho1
    have hstate : state1.length ≤ B.stateLen :=
      B.choose_state keys.1 _ (ibeKeyOracleUnif P (d n) (ℓ n) keys.2)
        [] st1 ((ident, m0, m1), state1) hcanon hmpk ho1
    obtain ⟨mLog, hm⟩ : ∃ mLog : P.GT.Carrier (d n),
        (if bit then m1 else m0) = P.GT.encode (d n) mLog := by
      cases bit
      · exact hisElem_sound (d n) m0 hv'.1.2
      · exact hisElem_sound (d n) m1 hv'.2
    have hctLen := watersEncryptDet_ct_len P B a b zH zT ident mLog hm c
    have hq2 := queried_len_le_of_isQueryBounded P (d n) (ℓ n) keys.2
      (B.guess_q state1 _ hstate hctLen) st1 out2 ho2
    dsimp only
    exact ⟨hv'.1.1.1, Bool.eq_false_iff.mp hr1.2, by omega⟩
  · exact absurd hr1 Bool.false_ne_true

/-! ### Bellare–Ristenpart Advantage Decoupling and DBDH Sum Bounds -/

private theorem waters_decouple_bit_bound (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) (b : Bool)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hqm : B.qChoose + B.qGuess ≤ Cslib.Probability.dyadicSize (M_bound n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.qChoose + B.qGuess : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    ((γ : ℝ) - (δ : ℝ)) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ∧
    ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ≤
      (γ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal := by
  intro L m γ δ
  have hm : 0 < m := Cslib.Probability.dyadicSize_pos _
  have hL : ℓ n < L := Cslib.Probability.lt_dyadicSize _
  have hδγ : δ ≤ γ := waters_delta_le_gamma (lt_of_le_of_lt (Nat.zero_le _) hL) hm hqm
  have hbit :
      ((γ - δ : ℝ≥0) : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true ≤
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ∧
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ≤
        (γ : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true := by
    rw [watersIBEUnifGame_eq_watersOutcome, watersDBDHDistinguisherUnifGame_eq_watersOutcome]
    dsimp only [PMF.map]
    simp only [PMF.bind_apply, PMF.pure_apply, Function.comp_def, ← ENNReal.tsum_mul_left]
    refine (fun h : ∀ r, _ ∧ _ =>
      ⟨tsum_le_tsum fun r => (h r).1, tsum_le_tsum fun r => (h r).2⟩) fun r => ?_
    by_cases hsupp : r ∈ (watersOutcomePMF P d ℓ isElemT adv b n).support
    · by_cases hr1 : r.win = true
      · obtain ⟨hident, hnq, hqlen⟩ :=
          watersOutcomePMF_support_spec_at P hisElem_sound B b hsupp hr1
        have : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) hL).ne'⟩
        have : NeZero m := ⟨hm.ne'⟩
        have hw := goodWatersSeed_prob_window hq hL hqm hident hnq hqlen
        simp only [hr1, ↓reduceIte, mul_one]
        rw [mul_comm ((γ - δ : ℝ≥0) : ℝ≥0∞), mul_comm (γ : ℝ≥0∞)]
        exact ⟨by gcongr; exact hw.1, by gcongr; exact hw.2⟩
      · have hrf : r.win = false := Bool.eq_false_iff.mpr hr1
        simp only [hrf, Bool.false_eq_true, eq_comm (a := true), ↓reduceIte, PMF.pure_apply,
          mul_zero, le_refl, and_self]
    · have hz : watersOutcomePMF P d ℓ isElemT adv b n r = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hsupp
      simp only [hz, zero_mul, mul_zero, le_refl, and_self]
  constructor
  · have ht1 := hbit.1
    ennreal_to_real at ht1
    rwa [NNReal.coe_sub hδγ] at ht1
  · have ht2 := hbit.2
    ennreal_to_real at ht2
    exact ht2

/-- Bellare–Ristenpart concrete advantage decoupling between the uniform-exponent real Waters
IBE game and the uniform-exponent DBDH distinguisher game at fixed security parameter `n`. -/
theorem waters_decouple_window_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.qChoose + B.qGuess : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) ≤
      (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) + (δ : ℝ) := by
  intro L m γ δ
  by_cases hqm : B.qChoose + B.qGuess ≤ m
  · have hreal (b : Bool) :=
      waters_decouple_bit_bound P hisElem_sound (M_bound := M_bound) B b hq hqm
    have hδS (b : Bool) : (δ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤ δ :=
      mul_le_of_le_one_right (NNReal.coe_nonneg δ) (by
        have h1 : (watersIBEUnifGame P d ℓ isElemT adv b n) true ≤ 1 := PMF.coe_le_one _ _
        ennreal_to_real at h1
        exact h1)
    dsimp only [L, m, γ, δ] at hreal hδS ⊢
    rw [Game.coe_advantage, Game.coe_advantage]
    change (γ : ℝ) * |((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal -
        ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal| ≤
      |((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n) true).toReal -
        ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) true).toReal| + (δ : ℝ)
    have hb (b₁ b₂ : Bool) :
        (γ : ℝ) * (((watersIBEUnifGame P d ℓ isElemT adv b₁ n) true).toReal -
          ((watersIBEUnifGame P d ℓ isElemT adv b₂ n) true).toReal) ≤
        ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b₁ n) true).toReal -
          ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b₂ n) true).toReal +
            (δ : ℝ) := by
      have ha := (hreal b₂).2
      have hb' := (hreal b₁).1
      have hs := hδS b₁
      dsimp only [L, m, γ, δ] at ha hb' hs ⊢
      rw [sub_mul] at hb'
      rw [mul_sub]
      linarith
    rcases le_total ((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal
        ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      linarith [hb true false, neg_le_abs (((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
        adv false n) true).toReal - ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
        adv true n) true).toReal)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hb false true, le_abs_self (((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
        adv false n) true).toReal - ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
        adv true n) true).toReal)]
  · have hm : 0 < m := Cslib.Probability.dyadicSize_pos _
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (Cslib.Probability.lt_dyadicSize _)
    have hγδ : (γ : ℝ) ≤ δ := by
      dsimp only [γ, δ]
      simp only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_mul]
      have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) = ((m : ℝ) / ((L : ℝ) * m * m)) * ((L : ℝ) * m) := by field_simp
        _ ≤ (((B.qChoose + B.qGuess : ℕ) : ℝ) / ((L : ℝ) * m * m)) * ((L : ℝ) * m) := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.lt_of_not_ge hqm).le)
              (by positivity))
            (by positivity)
    have hadv : (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) ≤ 1 := by
      exact_mod_cast Game.advantage_le_one _ _
    exact ((mul_le_of_le_one_right (NNReal.coe_nonneg γ) hadv).trans hγδ).trans
      (le_add_of_nonneg_left (NNReal.coe_nonneg _))

/-- Triangle inequality bounding the uniform-exponent DBDH distinguisher advantage by the two real
Decision BDH distinguisher advantages plus `2 * (1 + ℓ n + Q) / 2 ^ n` exponent slack. -/
theorem waters_dbdh_adv_sum_hi_at (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n) :
    (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) ≤
      ((Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) : ℝ) +
      (Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) : ℝ)) +
      2 * (((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ) / 2 ^ n) := by
  have htri : Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) ≤
      ((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) +
        ((1 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n := by
    game_trans [P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n,
      P.dbdhRandomGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n,
      P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n]
    · exact (Game.advantage_comm _ _).trans_le
        (advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at P M_bound hisElem_sound B
          false)
    · exact le_rfl
    · exact le_of_eq (by
        rw [dbdhRandomGame_watersDBDHDistinguisher_eq P d ℓ M_bound isElemT hisElem_sound adv n,
          Game.advantage_comm])
    · exact advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le_at P M_bound hisElem_sound B
        true
    · exact le_rfl
  cast_linarith [htri]

end Cslib.Crypto.WatersIBE
