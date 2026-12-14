/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Computational.WatersIBE.Coupling
public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
public import CslibFrontier.Crypto.Computational.WatersIBE.Security
public import CslibFrontier.Crypto.Computational.WatersIBE.Simulator
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, q, ε)` Bounds, Finite-Control Recovery, and Refutations for Waters IBE

Packages the adaptive-ID Decision BDH security reduction for Waters-style IBE (`WatersIBE.Coupling`,
`WatersIBE.Simulator`, and `WatersIBE.Security`) into concrete `(t, q, ε)` inequalities, non-vacuous
`< 1` error regimes, finite-control Decision BDH certificates and asymptotic recovery
(`PairingGroupFamily.WithinDBDHControl` / `PairingGroupFamily.dbdh_of_controlWithin`), and
`0`-query sharpness/refutation witnesses across `watersEncodedIBE`, `watersBitIBE`, and
`watersWordIBE` (after Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009):

## Scope and honest caveats

* This module is an **unregistered development step** toward Waters (EUROCRYPT 2005) and
  Bellare–Ristenpart (EUROCRYPT 2009); primary-source verification of theorem/section locators and
  `references.bib` / `register_result` registration remain tracked in `#5293`.
* The concrete `advantage_waters*IBE_le_of_*` inequalities are pointwise fixed-`n` bounds against
  explicit `stepEnvelope` / query bounds; they do not construct a concrete `ControlProfile` overhead
  map for `watersDBDHDistinguisher` from the adversary's stages (`#4088`, `#5285`).
* `exists_withinDBDHControl_watersDBDHDistinguisher` unpacks `isPPT_watersDBDHDistinguisher`
  existentially into some polynomially bounded `ControlProfile` rather than deriving an explicit
  concrete overhead map from adversary stage resources.

## Main definitions

* `Cslib.Crypto.WatersIBE.watersEncodedChooseInputLen`,
  `Cslib.Crypto.WatersIBE.watersEncodedGuessInputLen`,
  `Cslib.Crypto.WatersIBE.watersWordMaxCTLen`: stage input-length envelopes and reconstructed
  multi-bit ciphertext envelope.
* `Cslib.Crypto.WatersIBE.watersEncodedConcreteError`,
  `Cslib.Crypto.WatersIBE.watersEncodedConcreteBound`,
  `Cslib.Crypto.WatersIBE.watersWordConcreteBound`: concrete Bellare–Ristenpart decoupling errors
  and full advantage upper bounds.
* `Cslib.Crypto.WatersIBE.watersZeroQueryDLogAdversary`,
  `Cslib.Crypto.WatersIBE.watersBitZeroQueryDLogAdversary`,
  `Cslib.Crypto.WatersIBE.watersWordZeroQueryDLogAdversary`: `0`-query uniform strict-PPT
  adversaries exploiting efficiently decodable `G₁` generator exponents.

## Main results

* `Cslib.Crypto.WatersIBE.watersEncodedConcreteError_lt_one`,
  `Cslib.Crypto.WatersIBE.watersEncodedConcreteBound_lt_one`,
  `Cslib.Crypto.WatersIBE.watersWordConcreteBound_lt_one`: explicit non-vacuous `< 1` regime
  criteria.
* `Cslib.Crypto.WatersIBE.advantage_watersEncodedIBE_le_of_advBoundsAt`,
  `Cslib.Crypto.WatersIBE.advantage_watersEncodedIBE_le_of_queryBounds`,
  `Cslib.Crypto.WatersIBE.advantage_watersEncodedIBE_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.WatersIBE.advantage_watersEncodedIBE_le_of_computesOracleInTimeOn` (and their
  `watersBitIBE` / `watersWordIBE` counterparts): concrete `(t, q, ε)` reduction inequalities.
* `Cslib.Crypto.WatersIBE.exists_withinDBDHControl_watersDBDHDistinguisher`,
  `Cslib.Crypto.WatersIBE.ibeSemanticOn_watersEncodedIBE_of_controlWithin`,
  `Cslib.Crypto.WatersIBE.ibeSemanticOn_watersBitIBE_of_controlWithin`,
  `Cslib.Crypto.WatersIBE.ibeSemanticOn_watersWordIBE_of_controlWithin`: existential finite-control
  DBDH extraction and asymptotic recovery via `Pairing.ControlConcrete`.
* `Cslib.Crypto.WatersIBE.advantage_watersZeroQueryDLogAdversary_eq_one`,
  `Cslib.Crypto.WatersIBE.advantage_watersBitZeroQueryDLogAdversary_eq_one`,
  `Cslib.Crypto.WatersIBE.advantage_watersWordZeroQueryDLogAdversary_eq_one`, and their
  `not_*_indistinguishableWithin_of_zeroQueryDLog` / `not_ibeSemanticOn_*_of_zeroQueryDLog`
  refutations.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; tracked in `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  tracked in `#5293`).
-/

public section

namespace Cslib.Crypto.WatersIBE

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Probability Probability.ControlTime
  Turing.MultiTapeTM Encryption
open scoped NNReal

/-! ### Concrete Envelopes, Error Formulas, and `< 1` Regimes -/

/-- Encoded stage-1 input-length envelope passed to `adv.choose` given MPK length cap `mpkLen`. -/
@[expose] def watersEncodedChooseInputLen (n mpkLen : ℕ) : ℕ :=
  2 * n + 1 + mpkLen

/-- Encoded stage-2 input-length envelope passed to `adv.guess` given carried state length cap
`stateLen` and ciphertext length cap `ctLen`. -/
@[expose] def watersEncodedGuessInputLen (n stateLen ctLen : ℕ) : ℕ :=
  2 * n + 1 + (2 * stateLen + 1 + ctLen)

/-- Reconstructed multi-bit word ciphertext length envelope passed to `adv.guess` inside
`watersWordToBit` (`isQueryBounded_watersWordToBit_guess`). -/
@[expose] def watersWordMaxCTLen (maxLen bitCTLen stateLenA : ℕ) : ℕ :=
  2 * watersWordStateLen maxLen bitCTLen stateLenA + 2 * bitCTLen + 4

/-- Concrete Bellare–Ristenpart additive error for `watersEncodedIBE` and `watersBitIBE` at
identity length `len`, partition parameter `mB`, stage query caps `(q₁, q₂)`, and security
parameter `n`. -/
@[expose] noncomputable def watersEncodedConcreteError (len mB q₁ q₂ n : ℕ) : ℝ≥0 :=
  ((q₁ + q₂ : ℕ) : ℝ≥0) / (dyadicSize mB : ℝ≥0) +
    (dyadicSize len * dyadicSize mB : ℕ) *
      (2 * (((1 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) +
    2 * (((4 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)

/-- Full concrete advantage upper bound for `watersEncodedIBE` and `watersBitIBE` given DBDH
distinguisher advantage cap `ε`. -/
@[expose] noncomputable def watersEncodedConcreteBound (len mB q₁ q₂ n : ℕ) (ε : ℝ≥0) : ℝ≥0 :=
  (dyadicSize len * dyadicSize mB : ℕ) * (2 * ε) + watersEncodedConcreteError len mB q₁ q₂ n

/-- Full concrete advantage upper bound for `watersWordIBE` with maximum challenge message length
`maxL`, adding the `dyadicSize maxL` coordinate-hybrid factor. -/
@[expose] noncomputable def watersWordConcreteBound (len maxL mB q₁ q₂ n : ℕ) (ε : ℝ≥0) : ℝ≥0 :=
  (dyadicSize maxL : ℝ≥0) * watersEncodedConcreteBound len mB q₁ q₂ n ε

private theorem watersEncodedConcreteError_mul_lt (factor len mB q₁ q₂ n : ℕ)
    (hqm : 4 * factor * (q₁ + q₂) ≤ dyadicSize mB)
    (hn : 4 * factor * (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) +
      (4 + len + q₁ + q₂)) < 2 ^ n) :
    (factor : ℝ≥0) * watersEncodedConcreteError len mB q₁ q₂ n < (3 : ℝ≥0) / 4 := by
  have hm_pos : (0 : ℝ≥0) < dyadicSize mB := by exact_mod_cast dyadicSize_pos mB
  have h1 : (factor : ℝ≥0) * (((q₁ + q₂ : ℕ) : ℝ≥0) / (dyadicSize mB : ℝ≥0)) ≤ 1 / 4 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hm_pos)]
    have hmul : (factor * (q₁ + q₂) * 4 : ℕ) ≤ dyadicSize mB := by nlinarith
    have hmulR : ((factor : ℝ) * ((q₁ : ℝ) + q₂)) * 4 ≤ (dyadicSize mB : ℝ) := by
      exact_mod_cast hmul
    linarith
  have h2 : (factor : ℝ≥0) * ((dyadicSize len * dyadicSize mB : ℕ) *
        (2 * (((1 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) +
      2 * (((4 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) < 1 / 2 := by
    have hnum : 2 * factor * (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) +
        (4 + len + q₁ + q₂)) * 2 < 2 ^ n := by nlinarith
    have hsum : (factor : ℝ≥0) * ((dyadicSize len * dyadicSize mB : ℕ) *
          (2 * (((1 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) +
        2 * (((4 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) =
        ((2 * factor * (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) +
          (4 + len + q₁ + q₂)) : ℕ) : ℝ≥0) / 2 ^ n := by
      push_cast
      ring
    rw [hsum, ← NNReal.coe_lt_coe]
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    have hnumR : ((2 * factor * (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) +
        (4 + len + q₁ + q₂)) : ℕ) : ℝ) * 2 < (2 : ℝ) ^ n := by
      exact_mod_cast hnum
    cast_linarith [hnumR]
  have hsplit : (factor : ℝ≥0) * watersEncodedConcreteError len mB q₁ q₂ n =
      (factor : ℝ≥0) * (((q₁ + q₂ : ℕ) : ℝ≥0) / (dyadicSize mB : ℝ≥0)) +
      (factor : ℝ≥0) * ((dyadicSize len * dyadicSize mB : ℕ) *
        (2 * (((1 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) +
        2 * (((4 + len + q₁ + q₂ : ℕ) : ℝ≥0) / 2 ^ n)) := by
    dsimp only [watersEncodedConcreteError]
    ring
  rw [hsplit]
  exact (add_lt_add_of_le_of_lt h1 h2).trans_eq (by norm_num)

/-- Non-vacuous `< 1` regime criterion for `watersEncodedConcreteError`. -/
theorem watersEncodedConcreteError_lt_one {len mB q₁ q₂ n : ℕ}
    (hqm : 4 * (q₁ + q₂) ≤ dyadicSize mB)
    (hn : 4 * (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) +
      (4 + len + q₁ + q₂)) < 2 ^ n) :
    watersEncodedConcreteError len mB q₁ q₂ n < 1 := by
  have h := watersEncodedConcreteError_mul_lt 1 len mB q₁ q₂ n
    (by simpa using hqm) (by simpa using hn)
  simp only [Nat.cast_one, one_mul] at h
  exact h.trans (by norm_num)

/-- Non-vacuous `< 1` regime criterion for `watersEncodedConcreteBound`. -/
theorem watersEncodedConcreteBound_lt_one {len mB q₁ q₂ n : ℕ} {ε : ℝ≥0}
    (hε : 8 * (dyadicSize len * dyadicSize mB : ℕ) * ε ≤ 1)
    (hqm : 4 * (q₁ + q₂) ≤ dyadicSize mB)
    (hn : 4 * (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) +
      (4 + len + q₁ + q₂)) < 2 ^ n) :
    watersEncodedConcreteBound len mB q₁ q₂ n ε < 1 := by
  have herr := watersEncodedConcreteError_mul_lt 1 len mB q₁ q₂ n
    (by simpa using hqm) (by simpa using hn)
  simp only [Nat.cast_one, one_mul] at herr
  have hterm : ((dyadicSize len * dyadicSize mB : ℕ) : ℝ≥0) * (2 * ε) ≤ 1 / 4 := by
    rw [← NNReal.coe_le_coe]
    have hε' : (8 : ℝ) * ((dyadicSize len * dyadicSize mB : ℕ) : ℝ) * (ε : ℝ) ≤ 1 := by
      exact_mod_cast hε
    cast_linarith [hε']
  dsimp only [watersEncodedConcreteBound]
  exact (add_lt_add_of_le_of_lt hterm herr).trans_eq (by norm_num)

/-- Non-vacuous `< 1` regime criterion for `watersWordConcreteBound`. -/
theorem watersWordConcreteBound_lt_one {len maxL mB q₁ q₂ n : ℕ} {ε : ℝ≥0}
    (hε : 8 * (dyadicSize maxL * dyadicSize len * dyadicSize mB : ℕ) * ε ≤ 1)
    (hqm : 4 * dyadicSize maxL * (q₁ + q₂) ≤ dyadicSize mB)
    (hn : 4 * dyadicSize maxL *
      (dyadicSize len * dyadicSize mB * (1 + len + q₁ + q₂) + (4 + len + q₁ + q₂)) < 2 ^ n) :
    watersWordConcreteBound len maxL mB q₁ q₂ n ε < 1 := by
  have herr := watersEncodedConcreteError_mul_lt (dyadicSize maxL) len mB q₁ q₂ n hqm hn
  have hterm : (dyadicSize maxL : ℝ≥0) * ((dyadicSize len * dyadicSize mB : ℕ) * (2 * ε)) ≤
      1 / 4 := by
    have hmul : (dyadicSize maxL : ℝ≥0) * ((dyadicSize len * dyadicSize mB : ℕ) * (2 * ε)) =
        2 * (((dyadicSize maxL * dyadicSize len * dyadicSize mB : ℕ) : ℝ≥0) * ε) := by
      push_cast
      ring
    have hε' : 8 * (((dyadicSize maxL * dyadicSize len * dyadicSize mB : ℕ) : ℝ≥0) * ε) ≤ 1 := by
      simpa only [mul_assoc] using hε
    rw [hmul, ← NNReal.coe_le_coe]
    have hε'' : (8 : ℝ) *
        (((dyadicSize maxL * dyadicSize len * dyadicSize mB : ℕ) : ℝ) * (ε : ℝ)) ≤ 1 := by
      exact_mod_cast hε'
    cast_linarith [hε'']
  dsimp only [watersWordConcreteBound, watersEncodedConcreteBound]
  rw [mul_add]
  exact (add_lt_add_of_le_of_lt hterm herr).trans_eq (by norm_num)

/-! ### Internal Setup, Encryption-Length, and Stage-Envelope Helpers -/

private theorem isCanonicalWatersMPK_watersSetup (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support) :
    IsCanonicalWatersMPK P (d n) (ℓ n) keys.1 := by
  have _ : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  dsimp only [watersSetup] at hkeys
  rw [ProbComp.eval_bind] at hkeys
  supp_cases hkeys with ⟨a, _, b, _, zHead, _, zTail, hzTail, rfl⟩
  have hlen : zTail.length = ℓ n :=
    ((ProbComp.mem_support_replicate_iff (ℓ n) (P.G₀.sampleExp n (d n)) zTail).mp hzTail).1
  refine ⟨(a : ZMod (P.G₀.order (d n))) • P.G₁.generator (d n),
    (b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n),
    (zHead :: zTail).map fun z => (z : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n),
    (zHead :: zTail).map fun z => (z : ZMod (P.G₀.order (d n))) • P.G₁.generator (d n),
    ?_, by simp [hlen], by simp [hlen]⟩
  have hdo : ∀ xs : List ℕ, (do let a ← xs; pure (a : ZMod (P.G₀.order (d n)))) =
      xs.map (Nat.cast : ℕ → ZMod (P.G₀.order (d n))) := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [Bind.bind, Pure.pure, List.flatMap_cons, List.singleton_append, List.map_cons]
        at ih ⊢
      rw [ih]
  rw [hdo]
  simp only [List.map_map, Function.comp_def, P.G₀.smul_encode, P.G₁.smul_encode]

private theorem length_watersBitEncrypt_le_of_canonical (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {n cap : ℕ} {mpk ident : List Bool} {b : Bool}
    (hcanon : IsCanonicalWatersMPK P (d n) (ℓ n) mpk)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hid : ident.length = ℓ n)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt mpk ident b)).support) :
    ct.length ≤ watersCTLenOf cap := by
  rcases hcanon with ⟨g1, g2, u0, u1, rfl, _, hu1⟩
  rcases hu1_cons : u1 with _ | ⟨u1h, u1t⟩
  · simp [hu1_cons] at hu1
  dsimp only [watersBitIBE, watersEncryptEncoded] at hct
  simp only [hid, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hct
  supp_cases hct with ⟨t, _, rfl⟩
  rw [mpkG2Zero_packMPK, mpkG1One_packMPK, mpkUOne_packMPK, hu1_cons,
    watersHashWord_encode, P.pairEncoded_encode, P.GT.smul_encode, P.G₁.smul_encode,
    P.G₁.smul_encode]
  have hm : ∃ mLog : P.GT.Carrier (d n), bitToGTWord P (d n) b = P.GT.encode (d n) mLog := by
    cases b <;> [exact ⟨0, rfl⟩; exact ⟨P.GT.generator (d n), rfl⟩]
  rcases hm with ⟨mLog, hmEq⟩
  rw [hmEq, P.GT.add_encode]
  exact length_packCT_le_of_caps (hGT _) (hG₁ _) (hG₁ _)

private theorem watersBitToEncodedAdv_runWith_support (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (adv : Encryption.IBEAdversaryOf Bool) {n : ℕ}
    {mpk : List Bool} {State : Type}
    {oracle : Unit × List Bool → StateT State PMF (List Bool)} {s s' : State}
    {res : (List Bool × List Bool × List Bool) × List Bool}
    (hmem : (res, s') ∈ (ProbOracleComp.runWith oracle
      ((watersBitToEncodedAdv P d adv).choose n mpk) s).support) :
    ∃ out : (List Bool × Bool × Bool) × List Bool,
      (out, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support ∧ out.2 = res.2 := by
  dsimp only [watersBitToEncodedAdv] at hmem
  rw [ProbOracleComp.runWith_map] at hmem
  supp_cases hmem with ⟨⟨out, st'⟩, hout, hEq⟩
  simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact ⟨out, hout, rfl⟩

private theorem waters_choose_query_stepEnvelope {Msg : Type} (encMsg : Msg ↪ List Bool)
    {adv : Encryption.IBEAdversaryOf Msg} {n cap : ℕ} {t₁ q₁ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary encBits) (encIBEChoice encMsg)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun x => q₁ (encProd encUnary encBits x).length)
      (fun ⟨k, mpk⟩ => adv.choose k mpk))
    {mpk : List Bool} (hmpk : mpk.length ≤ cap) :
    (adv.choose n mpk).IsQueryBounded (stepEnvelope q₁ (watersEncodedChooseInputLen n cap)) := by
  have hlen : (encProd encUnary encBits (n, mpk)).length ≤ watersEncodedChooseInputLen n cap := by
    dsimp only [watersEncodedChooseInputLen]
    enc_len
  exact (hChoose.2 (n, mpk)).mono (le_stepEnvelope q₁ hlen)

private theorem waters_choose_encChoice_stepEnvelope {Msg : Type} (encMsg : Msg ↪ List Bool)
    {adv : Encryption.IBEAdversaryOf Msg} {n cap : ℕ} {t₁ q₁ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary encBits) (encIBEChoice encMsg)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun x => q₁ (encProd encUnary encBits x).length)
      (fun ⟨k, mpk⟩ => adv.choose k mpk))
    {mpk : List Bool} {State : Type}
    {oracle : Unit × List Bool → StateT State PMF (List Bool)} {s s' : State}
    {res : (List Bool × Msg × Msg) × List Bool}
    (hmpk : mpk.length ≤ cap)
    (hmem : (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support) :
    (encIBEChoice encMsg res).length ≤ stepEnvelope t₁ (watersEncodedChooseInputLen n cap) := by
  have hlen : (encProd encUnary encBits (n, mpk)).length ≤ watersEncodedChooseInputLen n cap := by
    dsimp only [watersEncodedChooseInputLen]
    enc_len
  exact (hChoose.1.length_le (n, mpk) oracle s s' hmem).trans (le_stepEnvelope t₁ hlen)

private theorem waters_guess_query_stepEnvelope {Msg : Type} {adv : Encryption.IBEAdversaryOf Msg}
    {n stateCap ctCap : ℕ} {q₂ : ℕ → ℕ}
    (hGuess : ∀ state ct,
      (adv.guess n state ct).IsQueryBounded (q₂ (encGuessInput (n, state, ct)).length))
    {state ct : List Bool} (hst : state.length ≤ stateCap) (hct : ct.length ≤ ctCap) :
    (adv.guess n state ct).IsQueryBounded
      (stepEnvelope q₂ (watersEncodedGuessInputLen n stateCap ctCap)) := by
  have hlen : (encGuessInput (n, state, ct)).length ≤
      watersEncodedGuessInputLen n stateCap ctCap := by
    dsimp only [watersEncodedGuessInputLen, encGuessInput]
    enc_len
  exact (hGuess state ct).mono (le_stepEnvelope q₂ hlen)

/-! ### Concrete `(t, q, ε)` Advantage Bounds -/

/-- Core Bellare–Ristenpart concrete `(q₁, q₂, ε)` DBDH-to-`watersEncodedIBE` bound from
`WatersAdvBoundsAt`. -/
theorem advantage_watersEncodedIBE_le_of_advBoundsAt (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} {n : ℕ} (B : WatersAdvBoundsAt P d ℓ adv n)
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) B.qChoose B.qGuess n := by
  let L := dyadicSize (ℓ n)
  let m := dyadicSize (M_bound n)
  have hLpos : 0 < L := dyadicSize_pos _
  have hmpos : 0 < m := dyadicSize_pos _
  have hLm_pos : (0 : ℝ) < ((L * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hLpos hmpos
  have htri : Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ) adv.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ) adv.toPrivate true n)) ≤
      ((4 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n +
        Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
          (watersIBEUnifGame P d ℓ isElemT adv true n) +
        ((4 + ℓ n + B.qChoose + B.qGuess : ℕ) : ℝ≥0) / 2 ^ n := by
    game_trans [watersIBEUnifGame P d ℓ isElemT adv false n,
      watersIBEUnifGame P d ℓ isElemT adv true n]
    · exact advantage_privateIBEGameOn_watersIBEUnifGame_le_at P hisElem_sound B false
    · exact le_rfl
    · exact (Game.advantage_comm _ _).trans_le
        (advantage_privateIBEGameOn_watersIBEUnifGame_le_at P hisElem_sound B true)
    · exact le_rfl
  have hdec := waters_decouple_window_at P hisElem_sound (M_bound := M_bound) B hq
  have hsum := waters_dbdh_adv_sum_hi_at P M_bound hisElem_sound B
  have hdec' : (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) ≤
      ((L * m : ℕ) : ℝ) *
        (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
          (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) +
        ((B.qChoose + B.qGuess : ℕ) : ℝ) / (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdec hLm_pos.le
    dsimp only [L, m] at hmul ⊢
    simp only [mul_add, ← mul_assoc, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, Nat.cast_mul] at hmul
    rw [mul_inv_cancel₀ (mul_ne_zero (by exact_mod_cast hLpos.ne') (by exact_mod_cast hmpos.ne')),
      one_mul] at hmul
    have hcancel : (((dyadicSize (ℓ n) : ℝ) * (dyadicSize (M_bound n) : ℝ)) *
        (((B.qChoose + B.qGuess : ℕ) : ℝ) /
          (((dyadicSize (ℓ n) : ℝ) * (dyadicSize (M_bound n) : ℝ)) *
            (dyadicSize (M_bound n) : ℝ)))) =
        ((B.qChoose + B.qGuess : ℕ) : ℝ) / (dyadicSize (M_bound n) : ℝ) := by
      have hLne : (dyadicSize (ℓ n) : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
      have hmne : (dyadicSize (M_bound n) : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
      field_simp [hLne, hmne]
    rw [hcancel] at hmul
    simpa only [Nat.cast_mul] using hmul
  have hsum_scaled := mul_le_mul_of_nonneg_left hsum hLm_pos.le
  rw [mul_add] at hsum_scaled
  rw [← NNReal.coe_le_coe]
  dsimp only [watersEncodedConcreteError]
  dsimp only [L, m] at hdec' hsum_scaled
  cast_linarith [htri, hdec', hsum_scaled]

/-- Concrete `(q₁, q₂, stateLen)` reduction bound for `watersEncodedIBE` at security parameter `n`
from explicit group-encoding cap `cap` and adversary stage bounds. -/
theorem advantage_watersEncodedIBE_le_of_queryBounds (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    (adv : IBEAdversaryOf (List Bool)) (n cap stateLen q₁ q₂ : ℕ)
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChooseQ : ∀ mpk, mpk.length ≤ watersMPKLenOf cap (ℓ n) →
      (adv.choose n mpk).IsQueryBounded q₁)
    (hChooseState : ∀ mpk (State : Type)
        (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
        (res : (List Bool × List Bool × List Bool) × List Bool),
      mpk.length ≤ watersMPKLenOf cap (ℓ n) →
      (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
      res.2.length ≤ stateLen)
    (hGuessQ : ∀ state ct, state.length ≤ stateLen → ct.length ≤ watersCTLenOf cap →
      (adv.guess n state ct).IsQueryBounded q₂)
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) q₁ q₂ n :=
  advantage_watersEncodedIBE_le_of_advBoundsAt P M_bound hisElem_sound
    { capLen := cap
      mpkLen := watersMPKLenOf cap (ℓ n)
      ctLen := watersCTLenOf cap
      stateLen := stateLen
      qChoose := q₁
      qGuess := q₂
      cap_g0 := hG₀
      cap_g1 := hG₁
      cap_gt := hGT
      mpk_bound := fun hg1 hg2 hu0len hu1len hu0 hu1 =>
        length_packMPK_le_of_caps hg1 hg2 hu0len hu1len hu0 hu1
      ct_bound := fun hc0 hc1 hc2 => length_packCT_le_of_caps hc0 hc1 hc2
      choose_q := fun mpk _ hmpk => hChooseQ mpk hmpk
      choose_state := fun mpk State oracle s s' res _ hmpk hmem =>
        hChooseState mpk State oracle s s' res hmpk hmem
      guess_q := hGuessQ }
    hq

/-- Concrete `(t, q, ε)` reduction bound for `watersEncodedIBE` from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap, tracking the exact
`stepEnvelope` stage query counts `(Q₁, Q₂)` and carried-state bound `LO`. -/
theorem advantage_watersEncodedIBE_le_of_computesOracleInTimeAndQueriesOn (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    (adv : IBEAdversaryOf (List Bool)) (n cap : ℕ) {t₁ q₁ q₂ : ℕ → ℕ}
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary encBits) (encIBEChoice encBits)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun x => q₁ (encProd encUnary encBits x).length)
      (fun ⟨n, mpk⟩ => adv.choose n mpk))
    (hGuess : ∀ state ct,
      (adv.guess n state ct).IsQueryBounded (q₂ (encGuessInput (n, state, ct)).length))
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let I₁ := watersEncodedChooseInputLen n (watersMPKLenOf cap (ℓ n))
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (watersEncodedGuessInputLen n LO (watersCTLenOf cap))
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) Q₁ Q₂ n := by
  intro I₁ Q₁ LO Q₂
  refine advantage_watersEncodedIBE_le_of_queryBounds P M_bound hisElem_sound adv n cap LO Q₁ Q₂
    hG₀ hG₁ hGT
    (fun _ hmpk => waters_choose_query_stepEnvelope encBits hChoose hmpk)
    (fun _ _ _ _ _ res hmpk hmem =>
      (by enc_len [encIBEChoice] : res.2.length ≤ (encIBEChoice encBits res).length).trans
        (waters_choose_encChoice_stepEnvelope encBits hChoose hmpk hmem))
    (fun _ _ hst hct => waters_guess_query_stepEnvelope hGuess hst hct) hq

/-- Concrete `(t, ε)` reduction bound for `watersEncodedIBE` from native `ComputesOracleInTimeOn`
clocks alone. -/
theorem advantage_watersEncodedIBE_le_of_computesOracleInTimeOn (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    (adv : IBEAdversaryOf (List Bool)) (n cap : ℕ) {t₁ t₂ : ℕ → ℕ}
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChoose : ComputesOracleInTimeOn (encProd encUnary encBits) (encIBEChoice encBits)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun ⟨n, mpk⟩ => adv.choose n mpk))
    (hGuess : ComputesOracleInTimeOn encGuessInput encBool
      (fun x => t₂ (encGuessInput x).length)
      (fun ⟨n, state, ct⟩ => adv.guess n state ct))
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let I₁ := watersEncodedChooseInputLen n (watersMPKLenOf cap (ℓ n))
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (watersEncodedGuessInputLen n Q₁ (watersCTLenOf cap))
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) Q₁ Q₂ n :=
  advantage_watersEncodedIBE_le_of_computesOracleInTimeAndQueriesOn P M_bound hisElem_sound adv
    n cap hG₀ hG₁ hGT ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    (fun state ct => hGuess.isQueryBounded (n, state, ct)) hq

/-- Concrete `(q₁, q₂, stateLen)` reduction bound for single-bit `watersBitIBE`, derived directly
via `eval_privateIBEGameOn_watersBitIBE_eq`. -/
theorem advantage_watersBitIBE_le_of_queryBounds (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    (adv : Encryption.IBEAdversaryOf Bool) (n cap stateLen q₁ q₂ : ℕ)
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChooseQ : ∀ mpk, mpk.length ≤ watersMPKLenOf cap (ℓ n) →
      (adv.choose n mpk).IsQueryBounded q₁)
    (hChooseState : ∀ mpk (State : Type)
        (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
        (res : (List Bool × Bool × Bool) × List Bool),
      mpk.length ≤ watersMPKLenOf cap (ℓ n) →
      (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
      res.2.length ≤ stateLen)
    (hGuessQ : ∀ state ct, state.length ≤ stateLen → ct.length ≤ watersCTLenOf cap →
      (adv.guess n state ct).IsQueryBounded q₂)
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) q₁ q₂ n := by
  rw [eval_privateIBEGameOn_watersBitIBE_eq P d ℓ adv false n,
    eval_privateIBEGameOn_watersBitIBE_eq P d ℓ adv true n]
  refine advantage_watersEncodedIBE_le_of_queryBounds P M_bound (watersBitIsElem_sound P)
    (watersBitToEncodedAdv P d adv) n cap stateLen q₁ q₂ hG₀ hG₁ hGT ?_ ?_ hGuessQ hq
  · intro mpk hmpk
    dsimp only [watersBitToEncodedAdv]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hChooseQ mpk hmpk)
  · intro mpk State oracle s s' res hmpk hmem
    obtain ⟨out, hout, heq⟩ := watersBitToEncodedAdv_runWith_support P d adv hmem
    exact heq ▸ hChooseState mpk State oracle s s' out hmpk hout

/-- Concrete `(t, q, ε)` reduction bound for `watersBitIBE` from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap. -/
theorem advantage_watersBitIBE_le_of_computesOracleInTimeAndQueriesOn (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    (adv : Encryption.IBEAdversaryOf Bool) (n cap : ℕ) {t₁ q₁ q₂ : ℕ → ℕ}
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary encBits) (encIBEChoice encBool)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun x => q₁ (encProd encUnary encBits x).length)
      (fun ⟨n, mpk⟩ => adv.choose n mpk))
    (hGuess : ∀ state ct,
      (adv.guess n state ct).IsQueryBounded (q₂ (encGuessInput (n, state, ct)).length))
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let I₁ := watersEncodedChooseInputLen n (watersMPKLenOf cap (ℓ n))
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (watersEncodedGuessInputLen n LO (watersCTLenOf cap))
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) Q₁ Q₂ n := by
  intro I₁ Q₁ LO Q₂
  refine advantage_watersBitIBE_le_of_queryBounds P M_bound adv n cap LO Q₁ Q₂ hG₀ hG₁ hGT
    (fun _ hmpk => waters_choose_query_stepEnvelope encBool hChoose hmpk)
    (fun _ _ _ _ _ res hmpk hmem =>
      (by enc_len [encIBEChoice] : res.2.length ≤ (encIBEChoice encBool res).length).trans
        (waters_choose_encChoice_stepEnvelope encBool hChoose hmpk hmem))
    (fun _ _ hst hct => waters_guess_query_stepEnvelope hGuess hst hct) hq

/-- Concrete `(t, ε)` reduction bound for `watersBitIBE` from native `ComputesOracleInTimeOn`
clocks alone. -/
theorem advantage_watersBitIBE_le_of_computesOracleInTimeOn (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    (adv : Encryption.IBEAdversaryOf Bool) (n cap : ℕ) {t₁ t₂ : ℕ → ℕ}
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChoose : ComputesOracleInTimeOn (encProd encUnary encBits) (encIBEChoice encBool)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun ⟨n, mpk⟩ => adv.choose n mpk))
    (hGuess : ComputesOracleInTimeOn encGuessInput encBool
      (fun x => t₂ (encGuessInput x).length)
      (fun ⟨n, state, ct⟩ => adv.guess n state ct))
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let I₁ := watersEncodedChooseInputLen n (watersMPKLenOf cap (ℓ n))
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (watersEncodedGuessInputLen n Q₁ (watersCTLenOf cap))
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
        (Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) false) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) false) n) +
          Game.advantage
            (P.dbdhRealGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) true) n)
            (P.dbdhRandomGame (fun j => PMF.pure (d j))
              (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                (watersBitToEncodedAdv P d adv) true) n)) +
        watersEncodedConcreteError (ℓ n) (M_bound n) Q₁ Q₂ n :=
  advantage_watersBitIBE_le_of_computesOracleInTimeAndQueriesOn P M_bound adv n cap hG₀ hG₁ hGT
    ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    (fun state ct => hGuess.isQueryBounded (n, state, ct)) hq

/-- Concrete `(q₁, q₂, maxLen, stateLenA)` reduction bound for arbitrary-bitstring
`watersWordIBE` at security parameter `n`. -/
theorem advantage_watersWordIBE_le_of_queryBounds (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ maxLen : ℕ → ℕ} (M_bound : ℕ → ℕ)
    (adv : Encryption.IBEAdversaryOf (List Bool)) (n cap stateLenA q₁ q₂ : ℕ)
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChooseQ : ∀ mpk, mpk.length ≤ watersMPKLenOf cap (ℓ n) →
      (adv.choose n mpk).IsQueryBounded q₁)
    (hChooseState : ∀ mpk (State : Type)
        (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
        (res : (List Bool × List Bool × List Bool) × List Bool),
      mpk.length ≤ watersMPKLenOf cap (ℓ n) →
      (res, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n mpk) s).support →
      res.2.length ≤ stateLenA)
    (hChooseMsg : ∀ keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support,
      ∀ ident m₀ m₁ st log₁, (((ident, m₀, m₁), st), log₁) ∈
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
          (adv.choose n keys.1) []).support →
        m₀.length ≤ maxLen n)
    (hGuessQ : ∀ state ct,
      state.length ≤ watersWordStateLen (maxLen n) (watersCTLenOf cap) stateLenA →
      ct.length ≤ watersWordMaxCTLen (maxLen n) (watersCTLenOf cap) stateLenA →
      (adv.guess n state ct).IsQueryBounded q₂)
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (dyadicSize (maxLen n) : ℝ≥0) *
        ((dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
          (Game.advantage
              (P.dbdhRealGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ maxLen adv)) false) n)
              (P.dbdhRandomGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ maxLen adv)) false) n) +
            Game.advantage
              (P.dbdhRealGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ maxLen adv)) true) n)
              (P.dbdhRandomGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ maxLen adv)) true) n)) +
          watersEncodedConcreteError (ℓ n) (M_bound n) q₁ q₂ n) := by
  have hhyb := advantage_watersWordIBE_le_watersBitIBE P d ℓ maxLen adv n hChooseMsg
  rw [eval_privateIBEGameOn_watersBitIBE_eq P d ℓ (watersWordToBit P d ℓ maxLen adv) false n,
    eval_privateIBEGameOn_watersBitIBE_eq P d ℓ (watersWordToBit P d ℓ maxLen adv) true n] at hhyb
  let advEnc := watersBitToEncodedAdv P d (watersWordToBit P d ℓ maxLen adv)
  let B : WatersAdvBoundsAt P d ℓ advEnc n :=
    { capLen := cap
      mpkLen := watersMPKLenOf cap (ℓ n)
      ctLen := watersCTLenOf cap
      stateLen := watersWordStateLen (maxLen n) (watersCTLenOf cap) stateLenA
      qChoose := q₁
      qGuess := q₂
      cap_g0 := hG₀
      cap_g1 := hG₁
      cap_gt := hGT
      mpk_bound := fun hg1 hg2 hu0len hu1len hu0 hu1 =>
        length_packMPK_le_of_caps hg1 hg2 hu0len hu1len hu0 hu1
      ct_bound := fun hc0 hc1 hc2 => length_packCT_le_of_caps hc0 hc1 hc2
      choose_q := fun mpk _ hmpk => by
        dsimp only [advEnc, watersBitToEncodedAdv]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isQueryBounded_watersWordToBit_choose P d ℓ maxLen adv (hChooseQ mpk hmpk))
      choose_state := fun mpk State oracle s s' res hcanon hmpk hmem => by
        obtain ⟨out, hout, heq⟩ := watersBitToEncodedAdv_runWith_support P d _ hmem
        exact heq ▸ choose_state_watersWordToBit P d ℓ maxLen adv n (watersCTLenOf cap) stateLenA
          oracle hout (fun out' st'' h => hChooseState mpk State oracle s st'' out' hmpk h)
          (fun ident b hid ct hct =>
            length_watersBitEncrypt_le_of_canonical P hcanon hG₁ hGT hid hct)
      guess_q := fun state ct hst hct => by
        dsimp only [advEnc, watersBitToEncodedAdv]
        refine isQueryBounded_watersWordToBit_guess P d ℓ maxLen adv n q₂ ?_
        intro stateA ctW hstA hctW
        exact hGuessQ stateA ctW (hstA.trans hst)
          (hctW.trans (by dsimp only [watersWordMaxCTLen]; omega)) }
  have hbit := advantage_watersEncodedIBE_le_of_advBoundsAt P M_bound (watersBitIsElem_sound P) B hq
  exact hhyb.trans (mul_le_mul_of_nonneg_left hbit (by positivity))

/-- Concrete `(t, q, ε)` reduction bound for `watersWordIBE` from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap, deriving the challenge message
and carried-state length envelope `LO = stepEnvelope t₁ I₁` directly from stage 1. -/
theorem advantage_watersWordIBE_le_of_computesOracleInTimeAndQueriesOn (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    (adv : Encryption.IBEAdversaryOf (List Bool)) (n cap : ℕ) {t₁ q₁ q₂ : ℕ → ℕ}
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChoose : ComputesOracleInTimeAndQueriesOn (encProd encUnary encBits) (encIBEChoice encBits)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun x => q₁ (encProd encUnary encBits x).length)
      (fun ⟨n, mpk⟩ => adv.choose n mpk))
    (hGuess : ∀ state ct,
      (adv.guess n state ct).IsQueryBounded (q₂ (encGuessInput (n, state, ct)).length))
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let I₁ := watersEncodedChooseInputLen n (watersMPKLenOf cap (ℓ n))
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let stateW := watersWordStateLen LO (watersCTLenOf cap) LO
    let ctW := watersWordMaxCTLen LO (watersCTLenOf cap) LO
    let Q₂ := stepEnvelope q₂ (watersEncodedGuessInputLen n stateW ctW)
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (dyadicSize LO : ℝ≥0) *
        ((dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
          (Game.advantage
              (P.dbdhRealGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => LO) adv)) false) n)
              (P.dbdhRandomGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => LO) adv)) false) n) +
            Game.advantage
              (P.dbdhRealGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => LO) adv)) true) n)
              (P.dbdhRandomGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => LO) adv)) true) n)) +
          watersEncodedConcreteError (ℓ n) (M_bound n) Q₁ Q₂ n) := by
  intro I₁ Q₁ LO stateW ctW Q₂
  refine advantage_watersWordIBE_le_of_queryBounds P (maxLen := fun _ => LO) M_bound adv n cap
    LO Q₁ Q₂ hG₀ hG₁ hGT
    (fun _ hmpk => waters_choose_query_stepEnvelope encBits hChoose hmpk)
    (fun _ _ _ _ _ res hmpk hmem =>
      (by enc_len [encIBEChoice] : res.2.length ≤ (encIBEChoice encBits res).length).trans
        (waters_choose_encChoice_stepEnvelope encBits hChoose hmpk hmem))
    (fun keys hkeys ident m₀ m₁ st log₁ hout =>
      (by
        enc_len [encIBEChoice] :
          m₀.length ≤ (encIBEChoice encBits ((ident, m₀, m₁), st)).length).trans
        (waters_choose_encChoice_stepEnvelope encBits hChoose
          ((isCanonicalWatersMPK_watersSetup P d ℓ n hkeys).length_le_of_caps hG₀ hG₁) hout))
    (fun _ _ hst hct => waters_guess_query_stepEnvelope hGuess hst hct) hq

/-- Concrete `(t, ε)` reduction bound for `watersWordIBE` from native `ComputesOracleInTimeOn`
clocks alone. -/
theorem advantage_watersWordIBE_le_of_computesOracleInTimeOn (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    (adv : Encryption.IBEAdversaryOf (List Bool)) (n cap : ℕ) {t₁ t₂ : ℕ → ℕ}
    (hG₀ : ∀ x : P.G₀.Carrier (d n), (P.G₀.encode (d n) x).length ≤ cap)
    (hG₁ : ∀ x : P.G₁.Carrier (d n), (P.G₁.encode (d n) x).length ≤ cap)
    (hGT : ∀ x : P.GT.Carrier (d n), (P.GT.encode (d n) x).length ≤ cap)
    (hChoose : ComputesOracleInTimeOn (encProd encUnary encBits) (encIBEChoice encBits)
      (fun x => t₁ (encProd encUnary encBits x).length)
      (fun ⟨n, mpk⟩ => adv.choose n mpk))
    (hGuess : ComputesOracleInTimeOn encGuessInput encBool
      (fun x => t₂ (encGuessInput x).length)
      (fun ⟨n, state, ct⟩ => adv.guess n state ct))
    (hq : (dyadicSize (ℓ n) + ℓ n + 1) * dyadicSize (M_bound n) < P.G₀.order (d n)) :
    let I₁ := watersEncodedChooseInputLen n (watersMPKLenOf cap (ℓ n))
    let Q₁ := stepEnvelope t₁ I₁
    let stateW := watersWordStateLen Q₁ (watersCTLenOf cap) Q₁
    let ctW := watersWordMaxCTLen Q₁ (watersCTLenOf cap) Q₁
    let Q₂ := stepEnvelope t₂ (watersEncodedGuessInputLen n stateW ctW)
    Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          adv.toPrivate true n)) ≤
      (dyadicSize Q₁ : ℝ≥0) *
        ((dyadicSize (ℓ n) * dyadicSize (M_bound n) : ℕ) *
          (Game.advantage
              (P.dbdhRealGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => Q₁) adv)) false) n)
              (P.dbdhRandomGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => Q₁) adv)) false) n) +
            Game.advantage
              (P.dbdhRealGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => Q₁) adv)) true) n)
              (P.dbdhRandomGame (fun j => PMF.pure (d j))
                (watersDBDHDistinguisher P d ℓ M_bound (watersBitIsElem P)
                  (watersBitToEncodedAdv P d (watersWordToBit P d ℓ (fun _ => Q₁) adv)) true) n)) +
          watersEncodedConcreteError (ℓ n) (M_bound n) Q₁ Q₂ n) :=
  advantage_watersWordIBE_le_of_computesOracleInTimeAndQueriesOn P M_bound adv n cap hG₀ hG₁ hGT
    ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    (fun state ct => hGuess.isQueryBounded (n, state, ct)) hq

/-! ### Finite-Control DBDH Extraction and Asymptotic Recovery -/

/-- Existential finite-control `WithinDBDHControl` extraction unpacking asymptotic
`isPPT_watersDBDHDistinguisher` for a uniform strict-PPT adversary `adv` and polynomial-time
`d`, `ℓ`, `M_bound`, `isElemT` (yielding some polynomially bounded `ControlProfile` for both
`bit ∈ {false, true}`, rather than an explicit concrete overhead map). -/
theorem exists_withinDBDHControl_watersDBDHDistinguisher (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {adv : IBEAdversaryOf (List Bool)}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hadv : adv.IsPPT encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n bit, WithinDBDHControl P n B (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit) := by
  obtain ⟨b₀, hb₀, hw₀⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_watersDBDHDistinguisher P hd hℓ hM hisElem hadv false)
  obtain ⟨b₁, hb₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_watersDBDHDistinguisher P hd hℓ hM hisElem hadv true)
  let B : ControlProfile :=
    ⟨max b₀.tapes b₁.tapes, max b₀.states b₁.states, fun m => b₀.profile m + b₁.profile m⟩
  refine ⟨B, hb₀.add hb₁, fun n bit => ?_⟩
  cases bit
  · exact (hw₀ n).mono (le_max_left _ _) (le_max_left _ _) fun _ => Nat.le_add_right _ _
  · exact (hw₁ n).mono (le_max_right _ _) (le_max_right _ _) fun _ => Nat.le_add_left _ _

/-- **Asymptotic recovery for `watersEncodedIBE`** from concrete finite-control DBDH bounds via
`dbdh_of_controlWithin` and `PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE`. -/
theorem ibeSemanticOn_watersEncodedIBE_of_controlWithin (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => PMF.pure (d n))
      (P.dbdhRandomGame fun n => PMF.pure (d n))
      (WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDBDH n B)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m) :
    Encryption.IBESemanticOn (watersValidEncoded P d ℓ isElemT) encBits
      (watersEncodedIBE P d ℓ) :=
  PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE P
    (dbdh_of_controlWithin hDBDH hneg) hd hℓ hisElem hisElem_sound

/-- **Asymptotic recovery for `watersBitIBE`** from concrete finite-control DBDH bounds via
`dbdh_of_controlWithin` and `PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE`. -/
theorem ibeSemanticOn_watersBitIBE_of_controlWithin (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => PMF.pure (d n))
      (P.dbdhRandomGame fun n => PMF.pure (d n))
      (WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDBDH n B)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValid ℓ) encBool (watersBitIBE P d ℓ) :=
  PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE P
    (dbdh_of_controlWithin hDBDH hneg) hd hℓ

/-- **Asymptotic recovery for `watersWordIBE`** from concrete finite-control DBDH bounds via
`dbdh_of_controlWithin` and `PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE`. -/
theorem ibeSemanticOn_watersWordIBE_of_controlWithin (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin
      (P.dbdhRealGame fun n => PMF.pure (d n))
      (P.dbdhRandomGame fun n => PMF.pure (d n))
      (WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDBDH n B)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValidWord ℓ) encBits (watersWordIBE P d ℓ) :=
  PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE P
    (dbdh_of_controlWithin hDBDH hneg) hd hℓ

/-! ### `0`-Query Sharpness and Refutation Witnesses -/

/-- A `0`-query adaptive adversary against `watersEncodedIBE` exploiting any deterministic
`G₁`-exponent extractor `decodeG1Exp`: it picks `List.replicate (ℓ n) false`, chooses
`(m₀ (d n), m₁ (d n))`, saves `mpk` in its state, extracts `t = decodeG1Exp (d n, c₁)` from
`c₁ = t • g₁`, computes `expected = m₁ + t • e(mpkG2Zero mpk, mpkG1One mpk)`, and outputs
`c₀ == expected`. -/
@[expose] def watersZeroQueryDLogAdversary (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (m₀ m₁ : P.G₀.Desc → List Bool) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) :
    IBEAdversaryOf (List Bool) where
  choose n mpk :=
    let dn := d n
    pure ⟨⟨List.replicate (ℓ n) false, m₀ dn, m₁ dn⟩, mpk⟩
  guess n mpk ct :=
    let dn := d n
    let (c₀, c₁, _) := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode ct
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let expected := P.GT.add (dn, m₁ dn, P.GT.smul (dn, decodeG1Exp (dn, c₁), pairGT))
    pure (c₀ == expected)

/-- `watersZeroQueryDLogAdversary` makes `0` key-oracle queries in both stages. -/
theorem isQueryBounded_watersZeroQueryDLogAdversary (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (m₀ m₁ : P.G₀.Desc → List Bool) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (mpk st ct : List Bool) :
    ((watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp).choose n mpk).IsQueryBounded 0 ∧
      ((watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

private theorem isPPT_zeroQueryDLog_choose {Msg : Type} (encMsg : Msg ↪ List Bool)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {m₀ m₁ : ℕ → Msg}
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg) :
    IsOraclePPT (Operation := Unit) (encIBEChoice encMsg)
      (fun n mpk =>
        (pure ⟨⟨List.replicate (ℓ n) false, m₀ n, m₁ n⟩, mpk⟩ :
          FunctionOracleComp Unit ((List Bool × Msg × Msg) × List Bool))) := by
  exact (by realize_ppt [encIBEChoice] :
    IsOraclePPTOn (encProd encUnary encBits) (encIBEChoice encMsg)
      (fun p => (pure ⟨⟨List.replicate (ℓ p.1) false, m₀ p.1, m₁ p.1⟩, p.2⟩ :
        FunctionOracleComp Unit ((List Bool × Msg × Msg) × List Bool)))).isOraclePPT

/-- `watersZeroQueryDLogAdversary` is uniform strict (oracle) PPT whenever `d`, `ℓ`, `m₀`, `m₁`,
and `decodeG1Exp` are computable in polynomial time. -/
theorem isPPT_watersZeroQueryDLogAdversary (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁ : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp).IsPPT encBits where
  choose := isPPT_zeroQueryDLog_choose encBits hℓ (hm₀.comp hd) (hm₁.comp hd)
  guess := by
    have _ : ComputableInPolyTime
        (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode encBits
        (encProd encBits (encProd encBits encBits)) :=
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).computableInPolyTime
    realize_ppt [watersZeroQueryDLogAdversary]

private theorem eval_watersZeroQueryDLogAdversary_ct (P : PairingGroupFamily) (dn : P.G₀.Desc)
    {a b t : ℕ} {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ s : ZMod (P.G₀.order dn),
      (decodeG1Exp (dn, P.G₁.encode dn (s • P.G₁.generator dn)) : ZMod (P.G₀.order dn)) = s)
    {x₀ x₁ : P.GT.Carrier dn} (hxne : x₀ ≠ x₁)
    (hx₀ : m₀ dn = P.GT.encode dn x₀) (hx₁ : m₁ dn = P.GT.encode dn x₁)
    (mpk : List Bool)
    (hg2 : mpkG2Zero mpk = P.G₀.encode dn ((a : ZMod (P.G₀.order dn)) • P.G₀.generator dn))
    (hg1 : mpkG1One mpk = P.G₁.encode dn ((b : ZMod (P.G₀.order dn)) • P.G₁.generator dn))
    (bit : Bool) (c₂ : List Bool) :
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let c₀ := P.GT.add (dn, if bit then m₁ dn else m₀ dn, P.GT.smul (dn, t, pairGT))
    let c₁ := P.G₁.smul (dn, t, P.G₁.encode dn (P.G₁.generator dn))
    let dec := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode (packCT c₀ c₁ c₂)
    let expected := P.GT.add (dn, m₁ dn, P.GT.smul (dn, decodeG1Exp (dn, dec.2.1), pairGT))
    (dec.1 == expected) = bit := by
  have _ : NeZero (P.G₀.order dn) := ⟨(P.G₀.prime_order dn).ne_zero⟩
  intro pairGT c₀ c₁ dec expected
  have hdec : dec = (c₀, c₁, c₂) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc (c₀, c₁, c₂)
  dsimp only [dec, expected] at hdec ⊢
  rw [hdec]
  dsimp only
  have hpair : pairGT = P.GT.encode dn (P.pair dn
      ((a : ZMod (P.G₀.order dn)) • P.G₀.generator dn)
      ((b : ZMod (P.G₀.order dn)) • P.G₁.generator dn)) := by
    dsimp only [pairGT]
    rw [hg2, hg1, P.pairEncoded_encode]
  have hc1 : c₁ = P.G₁.encode dn ((t : ZMod (P.G₀.order dn)) • P.G₁.generator dn) := by
    dsimp only [c₁]
    rw [P.G₁.smul_encode]
  rw [hc1, hpair, P.GT.smul_encode, hExp (t : ZMod (P.G₀.order dn))]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, c₀, hpair, P.GT.smul_encode, hx₀, hx₁,
      P.GT.add_encode]
    have hne : P.GT.encode dn (x₀ + (t : ZMod (P.G₀.order dn)) •
          P.pair dn ((a : ZMod (P.G₀.order dn)) • P.G₀.generator dn)
            ((b : ZMod (P.G₀.order dn)) • P.G₁.generator dn)) ≠
        P.GT.encode dn (x₁ + (t : ZMod (P.G₀.order dn)) •
          P.pair dn ((a : ZMod (P.G₀.order dn)) • P.G₀.generator dn)
            ((b : ZMod (P.G₀.order dn)) • P.G₁.generator dn)) :=
      fun h => hxne (add_right_cancel ((P.GT.encode_injective dn) h))
    exact beq_eq_false_iff_ne.mpr hne
  · simp only [↓reduceIte, c₀, hpair, P.GT.smul_encode, hx₁, P.GT.add_encode, beq_self_eq_true]

private theorem watersSetup_bind_eq_pure_bit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) (bit : Bool) (k : List Bool × List Bool → PMF Bool)
    (hk : ∀ a b zH : ℕ, ∀ zT : List ℕ,
      let mpk := packMPK (P.G₁.smul (d n, a, P.G₁.encode (d n) (P.G₁.generator (d n))))
        (P.G₀.smul (d n, b, P.G₀.encode (d n) (P.G₀.generator (d n))))
        ((zH :: zT).map fun z => P.G₀.smul (d n, z, P.G₀.encode (d n) (P.G₀.generator (d n))))
        ((zH :: zT).map fun z => P.G₁.smul (d n, z, P.G₁.encode (d n) (P.G₁.generator (d n))))
      k (mpk, packMSK (P.G₀.smul (d n, a * b, P.G₀.encode (d n) (P.G₀.generator (d n))))
        ((zH :: zT).map fun z => P.G₀.smul (d n, z, P.G₀.encode (d n) (P.G₀.generator (d n))))) =
        PMF.pure bit) :
    (ProbComp.eval (watersSetup P d ℓ n)).bind k = PMF.pure bit := by
  dsimp only [watersSetup]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun zH _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun zT _ => hk a b zH zT

private theorem eval_watersZeroQueryDLogAdversary (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (n : ℕ)
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s)
    (hmValid : isElemT (d n, m₀ (d n)) = true ∧ isElemT (d n, m₁ (d n)) = true)
    (hmGt : ∃ x₀ x₁ : P.GT.Carrier (d n),
      x₀ ≠ x₁ ∧ m₀ (d n) = P.GT.encode (d n) x₀ ∧ m₁ (d n) = P.GT.encode (d n) x₁)
    (bit : Bool) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ)
        (watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp).toPrivate bit n) =
      PMF.pure bit := by
  rw [Encryption.privateIBEGameOn_toPrivate]
  simp only [watersEncodedIBE, watersZeroQueryDLogAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, OracleComp.interpret_pure, StateT.run_pure, PMF.pure_bind]
  refine watersSetup_bind_eq_pure_bit P d ℓ n bit _ fun a b zH zT => ?_
  intro mpk
  have hval : watersValidEncoded P d ℓ isElemT n mpk (List.replicate (ℓ n) false, m₀ (d n))
      (List.replicate (ℓ n) false, m₁ (d n)) = true := by
    simp only [watersValidEncoded, List.length_replicate, beq_self_eq_true, hmValid.1, hmValid.2,
      Bool.and_self]
  rw [hval]
  simp only [↓reduceIte, watersEncryptEncoded, List.length_replicate, beq_self_eq_true,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun t _ => ?_
  simp only [List.contains_nil, Bool.not_false, Bool.and_true]
  rcases hmGt with ⟨x₀, x₁, hxne, hx₀, hx₁⟩
  have hct := eval_watersZeroQueryDLogAdversary_ct P (d n) (a := b) (b := a) (t := t) hExp hxne
    hx₀ hx₁ mpk
    (by simp [mpk, mpkG2Zero_packMPK, P.G₀.smul_encode])
    (by simp [mpk, mpkG1One_packMPK, P.G₁.smul_encode])
    bit (P.G₁.smul (d n, t, watersHashWord P.G₁.toFamily (d n) (mpkUOne mpk)
      (List.replicate (ℓ n) false)))
  simp only [hct]

/-- `watersZeroQueryDLogAdversary` achieves exact adaptive advantage `1` against `watersEncodedIBE`.
-/
theorem advantage_watersZeroQueryDLogAdversary_eq_one (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (n : ℕ)
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s)
    (hmValid : isElemT (d n, m₀ (d n)) = true ∧ isElemT (d n, m₁ (d n)) = true)
    (hmGt : ∃ x₀ x₁ : P.GT.Carrier (d n),
      x₀ ≠ x₁ ∧ m₀ (d n) = P.GT.encode (d n) x₀ ∧ m₁ (d n) = P.GT.encode (d n) x₁) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ)
        (watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp).toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ)
        (watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp).toPrivate true n)) =
      1 := by
  rw [eval_watersZeroQueryDLogAdversary P d ℓ isElemT m₀ m₁ n hExp hmValid hmGt false,
    eval_watersZeroQueryDLogAdversary P d ℓ isElemT m₀ m₁ n hExp hmValid hmGt true]
  simp [Game.succProbability]

/-- Any concrete resource predicate `Within` admitting `watersZeroQueryDLogAdversary` at `(n, r)`
cannot satisfy `Game.IndistinguishableWithin` below `1` for `watersEncodedIBE`. -/
theorem not_watersEncodedIBE_indistinguishableWithin_of_zeroQueryDLog (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (m₀ m₁ : P.G₀.Desc → List Bool) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    {Resource : Type*} {Within : ℕ → Resource → IBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s)
    (hW : Within n r (watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp))
    (hmValid : isElemT (d n, m₀ (d n)) = true ∧ isElemT (d n, m₁ (d n)) = true)
    (hmGt : ∃ x₀ x₁ : P.GT.Carrier (d n),
      x₀ ≠ x₁ ∧ m₀ (d n) = P.GT.encode (d n) x₀ ∧ m₁ (d n) = P.GT.encode (d n) x₁)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ) A.toPrivate false k))
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (watersEncodedIBE P d ℓ) A.toPrivate true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r
    (watersZeroQueryDLogAdversary P d ℓ m₀ m₁ decodeG1Exp) hW (by
      rwa [advantage_watersZeroQueryDLogAdversary_eq_one P d ℓ isElemT m₀ m₁ n hExp hmValid hmGt])

/-- Asymptotic adaptive-ID refutation for `watersEncodedIBE` via
`watersZeroQueryDLogAdversary`: any efficient `G₁` exponent decoder refutes
`Encryption.IBESemanticOn`. -/
theorem not_ibeSemanticOn_watersEncodedIBE_of_zeroQueryDLog (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (isElemT : P.G₀.Desc × List Bool → Bool)
    {m₀ m₁ : P.G₀.Desc → List Bool} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime m₀ P.G₀.encDesc encBits)
    (hm₁ : ComputableInPolyTime m₁ P.G₀.encDesc encBits)
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ n (s : ZMod (P.G₀.order (d n))),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s)
    (hmValid : ∀ n, isElemT (d n, m₀ (d n)) = true ∧ isElemT (d n, m₁ (d n)) = true)
    (hmGt : ∀ n, ∃ x₀ x₁ : P.GT.Carrier (d n),
      x₀ ≠ x₁ ∧ m₀ (d n) = P.GT.encode (d n) x₀ ∧ m₁ (d n) = P.GT.encode (d n) x₁) :
    ¬ Encryption.IBESemanticOn (watersValidEncoded P d ℓ isElemT) encBits
      (watersEncodedIBE P d ℓ) := by
  intro hSem
  have hAdvPPT := isPPT_watersZeroQueryDLogAdversary P hd hℓ hm₀ hm₁ hExpPoly
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine (hSem _ hAdvPPT).congr fun n => ?_
  exact advantage_watersZeroQueryDLogAdversary_eq_one P d ℓ isElemT m₀ m₁ n (hExp n)
    (hmValid n) (hmGt n)

/-- A `0`-query adaptive adversary against single-bit `watersBitIBE` exploiting any deterministic
`G₁`-exponent extractor `decodeG1Exp`: chooses `(List.replicate (ℓ n) false, false, true)` and
runs the `watersZeroQueryDLogAdversary` guess on `bitToGTWord P dn false` vs
`bitToGTWord P dn true`. -/
@[expose] def watersBitZeroQueryDLogAdversary (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : Encryption.IBEAdversaryOf Bool where
  choose n mpk := pure ⟨⟨List.replicate (ℓ n) false, false, true⟩, mpk⟩
  guess := (watersZeroQueryDLogAdversary P d ℓ
    (fun dn => bitToGTWord P dn false) (fun dn => bitToGTWord P dn true) decodeG1Exp).guess

/-- `watersBitZeroQueryDLogAdversary` makes `0` key-oracle queries in both stages. -/
theorem isQueryBounded_watersBitZeroQueryDLogAdversary (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (mpk st ct : List Bool) :
    ((watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).choose n mpk).IsQueryBounded 0 ∧
      ((watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- `watersBitZeroQueryDLogAdversary` is uniform strict (oracle) PPT whenever `d`, `ℓ`, and
`decodeG1Exp` are computable in polynomial time. -/
theorem isPPT_watersBitZeroQueryDLogAdversary (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).IsPPT encBool where
  choose := isPPT_zeroQueryDLog_choose encBool hℓ
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
  guess := by
    have _ : ComputableInPolyTime
        (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode encBits
        (encProd encBits (encProd encBits encBits)) :=
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).computableInPolyTime
    have _ := computableInPolyTime_bitToGTWord P
    realize_ppt [watersBitZeroQueryDLogAdversary, watersZeroQueryDLogAdversary]

/-- `watersBitZeroQueryDLogAdversary` achieves exact adaptive advantage `1` against
`watersBitIBE`. -/
theorem advantage_watersBitZeroQueryDLogAdversary_eq_one (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (n : ℕ)
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).toPrivate true n)) =
      1 := by
  have heq (bit : Bool) :
      ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).toPrivate bit n) =
        ProbComp.eval (Encryption.privateIBEGameOn
          (watersValidEncoded P d ℓ (watersBitIsElem P)) (watersEncodedIBE P d ℓ)
          (watersZeroQueryDLogAdversary P d ℓ
            (fun dn => bitToGTWord P dn false) (fun dn => bitToGTWord P dn true)
            decodeG1Exp).toPrivate bit n) := by
    rw [eval_privateIBEGameOn_watersBitIBE_eq]
    rfl
  rw [heq false, heq true]
  exact advantage_watersZeroQueryDLogAdversary_eq_one P d ℓ (watersBitIsElem P)
    (fun dn => bitToGTWord P dn false) (fun dn => bitToGTWord P dn true) n hExp
    ⟨by simp [watersBitIsElem, bitToGTWord], by simp [watersBitIsElem, bitToGTWord]⟩
    ⟨0, P.GT.generator (d n), (P.GT.generator_ne_zero (d n)).symm, rfl, rfl⟩

/-- Any concrete resource predicate `Within` admitting `watersBitZeroQueryDLogAdversary` at `(n, r)`
cannot satisfy `Game.IndistinguishableWithin` below `1` for `watersBitIBE`. -/
theorem not_watersBitIBE_indistinguishableWithin_of_zeroQueryDLog (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    {Resource : Type*} {Within : ℕ → Resource → Encryption.IBEAdversaryOf Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s)
    (hW : Within n r (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ)
        (watersBitIBE P d ℓ) A.toPrivate false k))
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ)
        (watersBitIBE P d ℓ) A.toPrivate true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp) hW
    (by rwa [advantage_watersBitZeroQueryDLogAdversary_eq_one P d ℓ n hExp])

/-- Asymptotic adaptive-ID refutation for `watersBitIBE`: any efficient `G₁` exponent decoder
refutes `Encryption.IBESemanticOn`. -/
theorem not_ibeSemanticOn_watersBitIBE_of_zeroQueryDLog (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ n (s : ZMod (P.G₀.order (d n))),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s) :
    ¬ Encryption.IBESemanticOn (watersValid ℓ) encBool (watersBitIBE P d ℓ) := by
  intro hSem
  have hAdvPPT := isPPT_watersBitZeroQueryDLogAdversary P hd hℓ hExpPoly
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine (hSem _ hAdvPPT).congr fun n => ?_
  exact advantage_watersBitZeroQueryDLogAdversary_eq_one P d ℓ n (hExp n)

/-- A `0`-query adaptive adversary against arbitrary-bitstring `watersWordIBE` exploiting any
deterministic `G₁`-exponent extractor `decodeG1Exp`: chooses `(List.replicate (ℓ n) false, [false],
[true])` and checks the first framed ciphertext via `watersBitZeroQueryDLogAdversary`. -/
@[expose] def watersWordZeroQueryDLogAdversary (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : IBEAdversaryOf (List Bool) where
  choose n mpk := pure ⟨⟨List.replicate (ℓ n) false, [false], [true]⟩, mpk⟩
  guess n mpk ctWord :=
    (watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp).guess n mpk ((frames ctWord.tail).headD [])

/-- `watersWordZeroQueryDLogAdversary` makes `0` key-oracle queries in both stages. -/
theorem isQueryBounded_watersWordZeroQueryDLogAdversary (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (decodeG1Exp : P.G₀.Desc × List Bool → ℕ)
    (n : ℕ) (mpk st ct : List Bool) :
    ((watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp).choose n mpk).IsQueryBounded 0 ∧
      ((watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp).guess n st ct).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0,
    (isQueryBounded_watersBitZeroQueryDLogAdversary P d ℓ decodeG1Exp n mpk st
      ((frames ct.tail).headD [])).2⟩

/-- `watersWordZeroQueryDLogAdversary` is uniform strict (oracle) PPT whenever `d`, `ℓ`, and
`decodeG1Exp` are computable in polynomial time. -/
theorem isPPT_watersWordZeroQueryDLogAdversary (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp).IsPPT encBits where
  choose := isPPT_zeroQueryDLog_choose encBits hℓ
    (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
  guess := by
    have _ := (isPPT_watersBitZeroQueryDLogAdversary P hd hℓ hExp).guess
    have _ : ComputableInPolyTime (fun ctWord : List Bool => (frames ctWord.tail).headD [])
        encBits encBits := by
      polytime
    realize_ppt [watersWordZeroQueryDLogAdversary]

/-- `watersWordZeroQueryDLogAdversary` achieves exact adaptive advantage `1` against
`watersWordIBE`. -/
theorem advantage_watersWordZeroQueryDLogAdversary_eq_one (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (n : ℕ)
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
        (watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp).toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
        (watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp).toPrivate true n)) =
      1 := by
  have heval (bit : Bool) :
      ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
          (watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp).toPrivate bit n) =
        PMF.pure bit := by
    rw [Encryption.privateIBEGameOn_toPrivate]
    simp only [watersWordIBE, watersWordZeroQueryDLogAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, OracleComp.interpret_pure, StateT.run_pure, PMF.pure_bind]
    refine watersSetup_bind_eq_pure_bit P d ℓ n bit _ fun a b zH zT => ?_
    intro mpk
    have hval : watersValidWord ℓ n mpk (List.replicate (ℓ n) false, [false])
        (List.replicate (ℓ n) false, [true]) = true := by
      simp [watersValidWord]
    rw [hval]
    simp only [↓reduceIte, watersEncryptWord, List.length_replicate, beq_self_eq_true]
    rw [show (if bit then [true] else [false]) = [bit] from by cases bit <;> rfl]
    simp only [↓reduceIte, List.mapM_cons, List.mapM_nil, watersEncryptEncoded,
      List.length_replicate, beq_self_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun t _ => ?_
    simp only [watersBitZeroQueryDLogAdversary, watersZeroQueryDLogAdversary,
      List.tail_cons, frames_encList, List.map_cons, List.map_nil, List.headD_cons,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      List.contains_nil, Bool.not_false, Bool.and_true]
    have hct := eval_watersZeroQueryDLogAdversary_ct P (d n) (a := b) (b := a) (t := t)
      (m₀ := fun dn => bitToGTWord P dn false) (m₁ := fun dn => bitToGTWord P dn true)
      hExp (P.GT.generator_ne_zero (d n)).symm rfl rfl mpk
      (by simp [mpk, mpkG2Zero_packMPK, P.G₀.smul_encode])
      (by simp [mpk, mpkG1One_packMPK, P.G₁.smul_encode])
      bit (P.G₁.smul (d n, t, watersHashWord P.G₁.toFamily (d n) (mpkUOne mpk)
        (List.replicate (ℓ n) false)))
    dsimp only [bitToGTWord] at hct
    exact congrArg PMF.pure hct
  rw [heval false, heval true]
  simp [Game.succProbability]

/-- Any concrete resource predicate `Within` admitting `watersWordZeroQueryDLogAdversary` at
`(n, r)` cannot satisfy `Game.IndistinguishableWithin` below `1` for `watersWordIBE`. -/
theorem not_watersWordIBE_indistinguishableWithin_of_zeroQueryDLog (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    {Resource : Type*} {Within : ℕ → Resource → IBEAdversaryOf (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hExp : ∀ s : ZMod (P.G₀.order (d n)),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s)
    (hW : Within n r (watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ)
        (watersWordIBE P d ℓ) A.toPrivate false k))
      (fun A k => ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ)
        (watersWordIBE P d ℓ) A.toPrivate true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (watersWordZeroQueryDLogAdversary P d ℓ decodeG1Exp) hW
    (by rwa [advantage_watersWordZeroQueryDLogAdversary_eq_one P d ℓ n hExp])

/-- Asymptotic adaptive-ID refutation for `watersWordIBE`: any efficient `G₁` exponent decoder
refutes `Encryption.IBESemanticOn`. -/
theorem not_ibeSemanticOn_watersWordIBE_of_zeroQueryDLog (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ n (s : ZMod (P.G₀.order (d n))),
      (decodeG1Exp (d n, P.G₁.encode (d n) (s • P.G₁.generator (d n))) :
        ZMod (P.G₀.order (d n))) = s) :
    ¬ Encryption.IBESemanticOn (watersValidWord ℓ) encBits (watersWordIBE P d ℓ) := by
  intro hSem
  have hAdvPPT := isPPT_watersWordZeroQueryDLogAdversary P hd hℓ hExpPoly
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine (hSem _ hAdvPPT).congr fun n => ?_
  exact advantage_watersWordZeroQueryDLogAdversary_eq_one P d ℓ n (hExp n)

end Cslib.Crypto.WatersIBE
