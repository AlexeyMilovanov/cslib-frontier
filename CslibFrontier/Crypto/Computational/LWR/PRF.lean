/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.GGM.Security
public import CslibFrontier.Crypto.Computational.LWR
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LWR Almost Key-Homomorphism, Random-Oracle PRF, and GGM PRF

This module formalizes three pseudorandom-function constructions from Learning With Rounding (note
that the constructions patterned on `[BonehLewiMontgomeryRaghunathan2013]` are **unregistered
intermediate steps** pending primary-source PDF inspection, not source-registered BLMR '13
endpoints):

1. **Almost key-homomorphism** (unregistered helper after [BonehLewiMontgomeryRaghunathan2013]):
   coordinatewise nearest rounding satisfies `⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ -
   ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈ {-1, 0, 1}` modulo `p` (`lwr_modulusSwitch_almostAdd`,
   `lwr_almostKeyHomomorphic`).
2. **Random-oracle PRF security** (unregistered intermediate step after
   [BonehLewiMontgomeryRaghunathan2013] and [BanerjeePeikertRosen2012], Section 3, Definition 3.1,
   printed p. 11 / PDF p. 11): for `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` on `inLen κ`-bit queries in
   the random-oracle model, `lwrRomWordDistinguisher` reduces every uniform strict oracle-PPT
   adversary making at most `Q κ` queries to `Q κ`-sample rank-`d κ` decision Module-LWR
   (`n = 1`), yielding both the concrete advantage bound (`lwrRomWordPRF_advantage_le`) and
   asymptotic security (`lwrRomWordPRF_secure_of_decisionModuleLWRWith`).
3. **Standard-model GGM PRF from fixed-matrix binary-secret LWR** ([GGM1986], Sections 3.2–3.3,
   Theorem 3; [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7): bit-packing
   `lwrPRG m q wp A` gives a deterministic polynomial-time length-doubling generator
   (`computableInPolyTime_lwrPRG`) whose GGM tree is a `PseudorandomFunction` under
   `FixedMatrixBinaryLWR` (`lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`).

## Main definitions

* `Cslib.Crypto.LWRRomAdversary`, `Cslib.Crypto.lwrRomFunctionOracle`,
  `Cslib.Crypto.lwrRomWordRealGame`, `Cslib.Crypto.lwrRomWordIdealGame`: word-level two-oracle
  (`H` on `false`, `O` on `true`) random-oracle PRF games for `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉`.
* `Cslib.Crypto.lwrRomWordDistinguisher`: uniform strict PPT `Q`-sample Module-LWR (`n = 1`)
  reduction lazily allocating slots to fresh random-oracle queries.
* `Cslib.Crypto.lwrBinarySecret`, `Cslib.Crypto.lwrPRGVec`, `Cslib.Crypto.lwrPackModPow2Vec`,
  `Cslib.Crypto.lwrPRG`, `Cslib.Crypto.lwrPRGOutputDist`: binary-secret LWR generator and its output
  distribution.
* `Cslib.Crypto.FixedMatrixBinaryLWR`: fixed-matrix binary-secret LWR pseudorandom-generator
  hardness assumption (`novel to this library`).

## Main results

* `Cslib.Crypto.lwr_modulusSwitch_almostAdd`, `Cslib.Crypto.lwr_almostKeyHomomorphic`:
  unregistered almost key-homomorphism lemmas over `ZMod p` (after
  `[BonehLewiMontgomeryRaghunathan2013]`, pending primary-source inspection).
* `Cslib.Crypto.isPPT_lwrRomWordDistinguisher`: uniform strict PPT certification of
  `lwrRomWordDistinguisher`.
* `Cslib.Crypto.lwrRomWordPRF_advantage_le`,
  `Cslib.Crypto.lwrRomWordPRF_secure_of_decisionModuleLWRWith`: unregistered concrete and asymptotic
  ROM PRF security steps from `DecisionModuleLWRWith` (after `[BonehLewiMontgomeryRaghunathan2013]`,
  pending primary-source inspection).
* `Cslib.Crypto.computableInPolyTime_lwrPRG`,
  `Cslib.Crypto.lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`:
  polynomial-time evaluation and GGM adaptive PRF security of `lwrPRG`.

## Deviations from [BanerjeePeikertRosen2012] and [BonehLewiMontgomeryRaghunathan2013]

* For `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`, `[BanerjeePeikertRosen2012]` Eq. (1.6)
  (printed p. 7 / PDF p. 7) uses a uniform secret `s ∈ ℤ_q^n` (rather than binary `s ∈ {0, 1}^κ`)
  and derives LWR pseudorandomness from random-matrix LWE parameters, whereas `FixedMatrixBinaryLWR`
  fixes a deterministic polynomial-time computable matrix family `A κ` and draws binary secrets
  `s ∈ {0, 1}^κ` so `lwrPRG` depends only on the `κ`-bit seed; neither `FixedMatrixBinaryLWR` nor
  random-matrix `DecisionModuleLWRWith` is proved to imply the other without fixing `A` and taking
  binary secrets, and `FixedMatrixBinaryLWR` is marked `novel to this library`.
* `Cslib.Crypto.lwr_almostKeyHomomorphic`, `Cslib.Crypto.lwrRomWordPRF_advantage_le`, and
  `Cslib.Crypto.lwrRomWordPRF_secure_of_decisionModuleLWRWith` are **unregistered intermediate
  steps** (not source-registered BLMR '13 endpoints): `[BonehLewiMontgomeryRaghunathan2013]` relies
  on Crossref/OpenAlex bibliographic metadata only, because the primary article PDF was not
  inspected locally (ePrint anti-bot gate), so internal BLMR '13 theorem/page locators remain
  unverified.
* For the ROM PRF, queries are fixed-width `inLen κ`-bit words with `encList encNat` /
  `encNat` wire encodings (`lwrRomFunctionOracle`), rejecting malformed words with `[]`.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 (PDF p. 7) and Section 3,
  Definition 3.1, printed p. 11 (PDF p. 11 in the September 29, 2011 version).
* [D. Boneh, K. Lewi, H. Montgomery, A. Raghunathan, *Key Homomorphic PRFs and Their
  Applications*][BonehLewiMontgomeryRaghunathan2013] (bibliographic metadata verified only; internal
  theorem/page locators unverified).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3, Theorem 3.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

/-! ### 1. BLMR '13 Almost Key-Homomorphism -/

section AlmostKeyHomomorphism

private theorem lwrRound_add_sub_mem (u v : ℚ) :
    round u + round v - round (u + v) ∈ ({(-1 : ℤ), 0, 1} : Set ℤ) := by
  have hu := abs_le.mp (abs_sub_round u)
  have hv := abs_le.mp (abs_sub_round v)
  have huv := abs_le.mp (abs_sub_round (u + v))
  set k : ℤ := round u + round v - round (u + v)
  have hkQ : (k : ℚ) = ((u + v) - round (u + v)) - (u - round u) - (v - round v) := by
    simp only [k]
    push_cast
    ring
  have h1 : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℚ) < k)
  have h2 : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℚ) < 2)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Coordinatewise almost-additivity of `ZMod.modulusSwitch`: the rounding discrepancy lies in
`{-1, 0, 1} ⊆ ZMod p` ([BonehLewiMontgomeryRaghunathan2013]). -/
theorem lwr_modulusSwitch_almostAdd {q p : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    (ZMod.modulusSwitch p x + ZMod.modulusSwitch p y - ZMod.modulusSwitch p (x + y) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs y, ← Int.cast_add,
    ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq]
  set a : ℤ := x.valMinAbs
  set b : ℤ := y.valMinAbs
  rw [show (p : ℚ) / q * ((a + b : ℤ) : ℚ) = (p : ℚ) / q * a + (p : ℚ) / q * b by
      push_cast; ring,
    ← Int.cast_add, ← Int.cast_sub]
  have hmem := lwrRound_add_sub_mem ((p : ℚ) / q * a) ((p : ℚ) / q * b)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h <;> simp [h]

/-- Unregistered almost key-homomorphism lemma over `ZMod p` (after
`[BonehLewiMontgomeryRaghunathan2013]`; primary PDF not inspected locally, awaiting primary-source
check): for all `s₁, s₂, a : Fin d → ZMod q` (`q ≠ 0`),
`⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ - ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈ {-1, 0, 1} ⊆ ZMod p`. -/
theorem lwr_almostKeyHomomorphic {d q p : ℕ} (hq : q ≠ 0) (s₁ s₂ a : Fin d → ZMod q) :
    (ZMod.modulusSwitch p (a ⬝ᵥ s₁) + ZMod.modulusSwitch p (a ⬝ᵥ s₂) -
      ZMod.modulusSwitch p (a ⬝ᵥ (s₁ + s₂)) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [dotProduct_add]
  exact lwr_modulusSwitch_almostAdd hq (a ⬝ᵥ s₁) (a ⬝ᵥ s₂)

end AlmostKeyHomomorphism

/-! ### 2. BLMR '13 Random-Oracle PRF Security -/

section ROMPRF

/-- Adaptive word-level adversary with a unary security parameter, auxiliary word, and two channels:
`false` queries the random oracle `H(x)` and `true` queries the keyed/ideal oracle `O(x)`. -/
abbrev LWRRomAdversary : Type := ℕ → List Bool → FunctionOracleComp Bool Bool

/-- Word-level two-oracle interface for `H : BitString inLen → Fin d → ZMod q` (on channel `false`)
and `O : BitString inLen → ZMod p` (on channel `true`). Valid queries are `inLen`-bit words;
malformed queries receive `[]`. -/
@[expose] def lwrRomFunctionOracle (inLen d q p : ℕ) (H : BitString inLen → Fin d → ZMod q)
    (O : BitString inLen → ZMod p) : Bool × List Bool → List Bool
  | (false, x) =>
    if x.length = inLen then
      encList encNat (List.ofFn fun j => (H (BitString.ofList inLen x) j).val)
    else []
  | (true, x) =>
    if x.length = inLen then encNat (O (BitString.ofList inLen x)).val else []

/-- Real ROM PRF game for `F_s(x) = ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s)` on `inLen κ`-bit inputs
([BonehLewiMontgomeryRaghunathan2013]). -/
@[expose] noncomputable def lwrRomWordRealGame (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ) : Game :=
  (secretLaw κ).bind fun s =>
    (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind fun H =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomFunctionOracle (inLen κ) (d κ) (q κ) (p κ) H
          (fun x => ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s)) req))

/-- Ideal ROM PRF game: independent uniform random oracle `H` and uniform random function `F`
([BonehLewiMontgomeryRaghunathan2013]). -/
@[expose] noncomputable def lwrRomWordIdealGame (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] (A : LWRRomAdversary) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind fun H =>
    (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind fun F =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomFunctionOracle (inLen κ) (d κ) (q κ) (p κ) H F req))

private def lwrRomWordCacheStep (inLen : ℕ) (rows : List (List ℕ)) (flat : List ℕ)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    List Bool × List (List Bool × ℕ) :=
  if req.2.length == inLen then
    match cache.lookup req.2 with
    | some slot =>
      (if req.1 then encNat (flat.getD slot 0) else encList encNat (rows.getD slot []), cache)
    | none =>
      let slot := cache.length
      if slot < flat.length then
        (if req.1 then encNat (flat.getD slot 0) else encList encNat (rows.getD slot []),
          (req.2, slot) :: cache)
      else ([], cache)
  else ([], cache)

/-- Module-LWR (`n = 1`) distinguisher lazily allocating sequential sample slots in `(rows, flat)`
to fresh random-oracle queries of `A`. -/
def lwrRomWordDistinguisher (Q d q p inLen : ℕ → ℕ) (A : LWRRomAdversary) :
    ModuleLWR.Distinguisher Q d (fun _ => 1) q p :=
  fun κ mat b =>
    let pair := ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (mat, b))
    let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req cache => pure (lwrRomWordCacheStep (inLen κ) rows pair.2 req cache)))
      (A κ [])).run []

private theorem length_flat_le_encInput {Q d q p : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] (x : ModuleLWR.Input Q d (fun _ => 1) q p) :
    (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2.length ≤
      (ModuleLWR.encInput Q d (fun _ => 1) q p x).length := by
  have hdec : (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2 =
      List.ofFn fun c : Fin (Q x.secParam * 1) => (flattenPolyVec x.target c).val := by
    rw [ModuleLWR.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
  have h1 := length_le_length_encList encNat
    (List.ofFn fun c : Fin (Q x.secParam * 1) => (flattenPolyVec x.target c).val)
  rw [hdec]
  have h2 : (encList encNat (List.ofFn fun c : Fin (Q x.secParam * 1) =>
        (flattenPolyVec x.target c).val)).length ≤
      (ModuleLWR.encInput Q d (fun _ => 1) q p x).length := by
    simp only [ModuleLWR.encInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      ModuleLWR.Input.words, ModuleLWR.encodeSample]
    enc_len
  omega

private theorem lwrRomWordDistinguisher_entry_le
    {Q d q p : ℕ → ℕ} [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (inLen : ℕ → ℕ) (x : ModuleLWR.Input Q d (fun _ => 1) q p)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ))
    {res : List Bool × List (List Bool × ℕ)}
    (hres : res = lwrRomWordCacheStep (inLen x.secParam)
      ((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).1)
      (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2
      req cache) :
    res.2 = cache ∨ ∃ entry,
      res.2 = entry :: cache ∧
        (encProd encBits encUnary entry).length ≤
          2 * req.2.length + (ModuleLWR.encInput Q d (fun _ => 1) q p x).length + 4 := by
  subst hres
  dsimp only [lwrRomWordCacheStep]
  by_cases hlen : (req.2.length == inLen x.secParam) = true
  · simp only [hlen, ↓reduceIte]
    rcases cache.lookup req.2 with _ | slot
    · by_cases hslot : cache.length < (ModuleLWE.sampleDecoder.decode
          (ModuleLWR.encodeSample (x.matrix, x.target))).2.length
      · simp only [hslot, ↓reduceIte]
        refine Or.inr ⟨(req.2, cache.length), rfl, ?_⟩
        have hflat := length_flat_le_encInput x
        enc_len
      · simp [hslot]
    · simp
  · simp [hlen]

/-- Every uniform strict oracle-PPT adversary induces a uniform strict PPT `ModuleLWR` (`n = 1`)
distinguisher `lwrRomWordDistinguisher`. -/
theorem isPPT_lwrRomWordDistinguisher (Q d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {A : LWRRomAdversary} (hA : IsOraclePPT encBool A) :
    (lwrRomWordDistinguisher Q d q p inLen A).IsPPT := by
  let encCaller := ModuleLWR.encInput Q d (fun _ => 1) q p
  let encCache := encList (encProd encBits encUnary)
  have hwords : ComputableInPolyTime ModuleLWR.Input.words encCaller (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hκ : ComputableInPolyTime ModuleLWR.Input.secParam encCaller encUnary := hwords.fst'
  have hpair : ComputableInPolyTime (fun x : ModuleLWR.Input Q d (fun _ => 1) q p =>
      ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target)))
      encCaller (encProd encBits (encList encNat)) :=
    (Decoder.computableInPolyTime ModuleLWE.sampleDecoder).comp hwords.snd'
  have hrows : ComputableInPolyTime (fun x : ModuleLWR.Input Q d (fun _ => 1) q p =>
      (Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).1)
      encCaller (encList (encList encNat)) :=
    (Decoder.computableInPolyTime (Decoder.list (Decoder.list Decoder.nat))).comp hpair.fst'
  let encCall := encHandlerCall encCaller encBool encCache
  have hstepPoly : ComputableInPolyTime
      (fun u : ModuleLWR.Input Q d (fun _ => 1) q p × (Bool × List Bool) ×
          List (List Bool × ℕ) =>
        lwrRomWordCacheStep (inLen u.1.secParam)
          ((Decoder.list (Decoder.list Decoder.nat)).decode
            (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (u.1.matrix, u.1.target))).1)
          (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (u.1.matrix, u.1.target))).2
          u.2.1 u.2.2)
      encCall (encProd encBits encCache) := by
    have _ := hκ
    have _ := hinLen
    have _ := hrows
    have _ := hpair.snd'
    realize_ppt [lwrRomWordCacheStep]
  exact (IsOraclePPTOn.run_interpret_preprocess_of_cons_le
    (input := encCaller) (operationEncoding := encBool)
    (entryEncoding := encProd encBits encUnary)
    (prepare := fun x => (x.secParam, []))
    (initial := fun _ => ([] : List (List Bool × ℕ)))
    (entryBound := fun x w => 2 * w.length + (encCaller x).length + 4)
    (handler := fun x req cache => pure (lwrRomWordCacheStep (inLen x.secParam)
      ((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).1)
      (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2
      req cache))
    hA.on (hκ.prod (ComputableInPolyTime.const [])) hstepPoly.isPPTOn
      (ComputableInPolyTime.const [])
    (by growth_poly) (fun x req cache res hres =>
      lwrRomWordDistinguisher_entry_le inLen x req cache
        (by simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres))).map
    (ComputableInPolyTime.fst _ _)

private def lwrReply (op : Bool) {d q p : ℕ} (v : (Fin d → ZMod q) × ZMod p) : List Bool :=
  if op then encNat v.2.val else encList encNat (List.ofFn fun j => (v.1 j).val)

private def lwrWordQuery (inLen d q p : ℕ) :
    Bool × List Bool →
      ProbOracleComp (fun _ : BitString inLen => (Fin d → ZMod q) × ZMod p) (List Bool)
  | (op, x) =>
    if x.length = inLen then
      lwrReply op <$> ProbOracleComp.query (BitString.ofList inLen x)
    else pure []

private theorem decode_encodeMatrix_one_getD {Q d q : ℕ}
    (mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q)) (slot : ℕ) (hslot : slot < Q) :
    ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix mat)).getD slot [] =
      List.ofFn fun j : Fin d => (mat ⟨slot, hslot⟩ j 0).val := by
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  have hsl : slot < Q * 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hsl, dite_true, Option.getD_some]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hj' : j < d := by simpa using hj
  have hi : (⟨slot, hsl⟩ : Fin (Q * 1)) = finProdFinEquiv (⟨slot, hslot⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hjFin : (⟨j, by omega⟩ : Fin (d * 1)) = finProdFinEquiv (⟨j, hj'⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp [hi, hjFin, expandModuleMatrix_apply, rotMatrix]

private theorem flatten_one_getD {Q p : ℕ}
    (b : Fin Q → Fin 1 → ZMod p) (slot : ℕ) (hslot : slot < Q) :
    (List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec b c).val).getD slot 0 =
      (b ⟨slot, hslot⟩ 0).val := by
  have hsl : slot < Q * 1 := by omega
  have hc : (⟨slot, hsl⟩ : Fin (Q * 1)) = finProdFinEquiv (⟨slot, hslot⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp [List.getD_eq_getElem?_getD, hslot, hc, flattenPolyVec_apply]

private theorem lwrRomWordCache_reply_eq {Q d q p : ℕ}
    (mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q)) (b : Fin Q → Fin 1 → ZMod p)
    (op : Bool) (slot : ℕ) (hslot : slot < Q) :
    let rows := (Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix mat)
    let flat := List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec b c).val
    (if op then encNat (flat.getD slot 0) else encList encNat (rows.getD slot [])) =
      lwrReply op (fun j => mat ⟨slot, hslot⟩ j 0, b ⟨slot, hslot⟩ 0) := by
  cases op
  · dsimp only [lwrReply]
    rw [decode_encodeMatrix_one_getD mat slot hslot]
    rfl
  · dsimp only [lwrReply]
    rw [flatten_one_getD b slot hslot]
    rfl

private noncomputable def lwrCompleteFrom {Q : ℕ} {V : Type} [Finite V]
    (dist : PMF V) (k : ℕ) (pre : Fin Q → V) : PMF (Fin Q → V) :=
  PMF.pi fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist

private theorem lwrCompleteFrom_update {Q : ℕ} {V : Type}
    (dist : PMF V) {k : ℕ} (hkt : k < Q) (pre : Fin Q → V) (v : V) :
    Function.update (fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist)
      ⟨k, hkt⟩ (PMF.pure v) =
    fun i : Fin Q =>
      if i.val < k + 1 then PMF.pure (Function.update pre ⟨k, hkt⟩ v i) else dist := by
  funext i
  by_cases hij : i = ⟨k, hkt⟩
  · subst hij
    simp
  · have : i.val ≠ k := fun h => hij (Fin.ext h)
    simp [Function.update_of_ne hij, show (i.val < k + 1) ↔ (i.val < k) by omega]

private def lwrROCache {inLen Q : ℕ} {V : Type}
    (cache : List (List Bool × ℕ)) (pre : Fin Q → V) : BitString inLen → Option V :=
  fun y => (cache.lookup (List.ofFn y)).bind fun s =>
    if h : s < Q then some (pre ⟨s, h⟩) else none

private theorem lwrROCache_update {inLen Q : ℕ} {V : Type} {w : List Bool}
    {cache : List (List Bool × ℕ)} {pre : Fin Q → V}
    (hlen : w.length = inLen) (hkt : cache.length < Q)
    (hinv : ∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) (v : V) :
    Function.update (lwrROCache cache pre) (BitString.ofList inLen w) (some v) =
      lwrROCache ((w, cache.length) :: cache) (Function.update pre ⟨cache.length, hkt⟩ v) := by
  funext z
  simp only [lwrROCache, List.lookup_cons]
  by_cases hz : z = BitString.ofList inLen w
  · subst hz
    simp [BitString.ofFn_ofList hlen, hkt]
  · have hne : (List.ofFn z == w) = false := beq_false_of_ne fun heq => hz <| by
      simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList inLen) heq
    rw [Function.update_of_ne hz, hne]
    cases hlook : cache.lookup (List.ofFn z) with
    | none => simp [lwrROCache, hlook]
    | some s =>
      have hs := (hinv _ _ hlook).2
      have hlt : s < Q := hs.trans hkt
      have hneIdx : (⟨s, hlt⟩ : Fin Q) ≠ ⟨cache.length, hkt⟩ := by simp [Fin.ext_iff]; omega
      simp only [lwrROCache, hlook, Option.bind_some, hlt, dite_true, Function.update_of_ne hneIdx]

private theorem lwrRomWordCache_inv1_cons {inLen : ℕ} {req : List Bool}
    {cache : List (List Bool × ℕ)} (hlen : req.length = inLen)
    (hinv1 : ∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) :
    ∀ x s, ((req, cache.length) :: cache).lookup x = some s →
      x.length = inLen ∧ s < cache.length + 1 := by
  intro x s hx
  simp only [List.lookup_cons] at hx
  cases hxr : (x == req) <;> simp only [hxr] at hx
  · exact ⟨(hinv1 x s hx).1, Nat.lt_succ_of_lt (hinv1 x s hx).2⟩
  · simp only [Option.some.injEq] at hx
    subst hx
    exact ⟨(beq_iff_eq.mp hxr) ▸ hlen, by simp⟩

private def lwrSamplesMat {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) :=
  fun i j _ => (samples i).1 j

private def lwrSamplesVec {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) : Fin Q → Fin 1 → ZMod p :=
  fun i _ => (samples i).2

private def lwrCacheStep (inLen : ℕ) {Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    List Bool × List (List Bool × ℕ) :=
  lwrRomWordCacheStep inLen
    ((Decoder.list (Decoder.list Decoder.nat)).decode
      (ModuleSIS.encodeMatrix (lwrSamplesMat samples)))
    (List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec (lwrSamplesVec samples) c).val)
    req cache

private theorem lwrCacheStep_invalid {inLen Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) {op : Bool} {req : List Bool}
    (cache : List (List Bool × ℕ)) (hlen : req.length ≠ inLen) :
    lwrCacheStep inLen samples (op, req) cache = ([], cache) := by
  simp only [lwrCacheStep, lwrRomWordCacheStep, beq_false_of_ne hlen,
    Bool.false_eq_true, ↓reduceIte]

private theorem lwrCacheStep_some {inLen Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) {op : Bool} {req : List Bool}
    {cache : List (List Bool × ℕ)} {slot : ℕ} (hlen : req.length = inLen)
    (hlook : cache.lookup req = some slot) (hslotQ : slot < Q) :
    lwrCacheStep inLen samples (op, req) cache = (lwrReply op (samples ⟨slot, hslotQ⟩), cache) := by
  simp only [lwrCacheStep, lwrRomWordCacheStep, beq_iff_eq, hlen, ↓reduceIte, hlook]
  exact congrArg (·, cache) (lwrRomWordCache_reply_eq (lwrSamplesMat samples)
    (lwrSamplesVec samples) op slot hslotQ)

private theorem lwrCacheStep_none {inLen Q d q p : ℕ}
    (samples : Fin Q → (Fin d → ZMod q) × ZMod p) {op : Bool} {req : List Bool}
    {cache : List (List Bool × ℕ)} (hlen : req.length = inLen)
    (hlook : cache.lookup req = none) (hkt : cache.length < Q) :
    lwrCacheStep inLen samples (op, req) cache =
      (lwrReply op (samples ⟨cache.length, hkt⟩), (req, cache.length) :: cache) := by
  have hflat : (List.ofFn fun c : Fin (Q * 1) =>
      (flattenPolyVec (lwrSamplesVec samples) c).val).length = Q := by simp
  simp only [lwrCacheStep, lwrRomWordCacheStep, beq_iff_eq, hlen, ↓reduceIte, hlook, hflat, hkt]
  exact congrArg (·, (req, cache.length) :: cache) (lwrRomWordCache_reply_eq (lwrSamplesMat samples)
    (lwrSamplesVec samples) op cache.length hkt)

private theorem lwrRomWordCache_eq_lazy {inLen Q d q p : ℕ} [NeZero q] [NeZero p]
    (dist : PMF ((Fin d → ZMod q) × ZMod p)) {prog : FunctionOracleComp Bool Bool} {rem : ℕ}
    (hrem : prog.IsQueryBounded rem) :
    ∀ (cache : List (List Bool × ℕ)) (pre : Fin Q → (Fin d → ZMod q) × ZMod p),
      cache.length + rem ≤ Q →
      (∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) →
      (lwrCompleteFrom dist cache.length pre).bind (fun samples =>
        (ProbOracleComp.runWith (fun req st => PMF.pure (lwrCacheStep inLen samples req st))
          prog cache).map Prod.fst) =
      (ProbOracleComp.runWith (RandomOracle.answer fun _ => dist)
        (ProbOracleComp.simulate (lwrWordQuery inLen d q p) prog)
        (lwrROCache cache pre)).map Prod.fst := by
  induction hrem with
  | pure a _ =>
    intro cache pre _ _
    simp [ProbOracleComp.runWith_pure, ProbOracleComp.simulate_pure]
  | liftBind req cont n _ ih =>
    intro cache pre hk hinv
    cases req with
    | inl m =>
      simp only [(ProbOracleComp.sample_unifFin m).symm, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      pmf_swap with r
      exact ih r cache pre (by simp at hk; omega) hinv
    | inr request =>
      rcases request with ⟨op, req⟩
      have hq : (OracleComp.query (Sum.inr (op, req)) : FunctionOracleComp Bool (List Bool)) =
          ProbOracleComp.query (op, req) := rfl
      rw [hq]
      conv_lhs =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind,
          PMF.map_bind]
      conv_rhs =>
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, lwrWordQuery]
      by_cases hlen : req.length = inLen
      · simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, PMF.map_bind]
        cases hlook : cache.lookup req with
        | some slot =>
          have hslotC : slot < cache.length := (hinv req slot hlook).2
          have hslotQ : slot < Q := by simp at hk; omega
          have hro : lwrROCache cache pre (BitString.ofList inLen req) =
              some (pre ⟨slot, hslotQ⟩) := by
            simp [lwrROCache, BitString.ofFn_ofList hlen, hlook, hslotQ]
          conv_rhs =>
            simp only [RandomOracle.answer, hro, PMF.bind_map, PMF.pure_bind, Function.comp_def,
              Prod.map_apply, id_eq]
          rw [← ih (lwrReply op (pre ⟨slot, hslotQ⟩)) cache pre (by simp at hk; omega) hinv]
          refine PMF.bind_congr_on_support _ _ _ fun samples hs => ?_
          have hpre : samples ⟨slot, hslotQ⟩ = pre ⟨slot, hslotQ⟩ := by
            simpa [lwrCompleteFrom, hslotC] using
              (PMF.mem_support_pi_iff _ _).mp hs ⟨slot, hslotQ⟩
          rw [lwrCacheStep_some samples hlen hlook hslotQ, hpre]
        | none =>
          have hkt : cache.length < Q := by simp at hk; omega
          let j : Fin Q := ⟨cache.length, hkt⟩
          have hro : lwrROCache cache pre (BitString.ofList inLen req) = none := by
            simp [lwrROCache, BitString.ofFn_ofList hlen, hlook]
          simp only [RandomOracle.answer, hro, PMF.bind_map, Function.comp_def, Prod.map_apply,
            id_eq, lwrCacheStep_none _ hlen hlook hkt]
          rw [lwrCompleteFrom, ← PMF.bind_pi_update (F := fun v samples =>
            (ProbOracleComp.runWith (fun req st => PMF.pure (lwrCacheStep inLen samples req st))
              (cont (lwrReply op v)) ((req, cache.length) :: cache)).map Prod.fst) _ j]
          simp only [j, lt_self_iff_false, ↓reduceIte]
          refine congrArg (PMF.bind dist) (funext fun v => ?_)
          rw [lwrCompleteFrom_update dist hkt pre v, lwrROCache_update hlen hkt hinv v]
          simpa only [List.length_cons, lwrCompleteFrom] using
            ih (lwrReply op v) ((req, cache.length) :: cache) (Function.update pre j v)
              (by simp only [List.length_cons]; simp at hk; omega)
              (lwrRomWordCache_inv1_cons hlen hinv)
      · simp only [hlen, ↓reduceIte, lwrCacheStep_invalid _ _ hlen]
        exact ih [] cache pre (by simp at hk; omega) hinv

private theorem moduleSISMap_one_dotProduct {m d q : ℕ}
    (mat : Matrix (Fin m) (Fin d) (Fin 1 → ZMod q)) (s : Fin d → ZMod q) (i : Fin m) :
    moduleSISMap mat (fun j _ => s j) i 0 = (fun j => mat i j 0) ⬝ᵥ s := by
  simp [moduleSISMap, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]

private theorem lwrRomWordPRF_eq_lwr_core {Q d q p inLen : ℕ} [NeZero q] [NeZero p]
    {A : LWRRomAdversary} {κ : ℕ} (hQ : (A κ []).IsQueryBounded Q)
    (dist : PMF ((Fin d → ZMod q) × ZMod p)) :
    (PMF.pi fun _ : Fin Q => dist).bind (fun samples =>
      let mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) := fun i j _ => (samples i).1 j
      let b : Fin Q → Fin 1 → ZMod p := fun i _ => (samples i).2
      let pair := ModuleLWE.sampleDecoder.decode
        (ModuleLWR.encodeSample (m := Q) (d := d) (n := 1) (q := q) (p := p) (mat, b))
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req cache => pure (lwrRomWordCacheStep inLen rows pair.2 req cache)))
        (A κ [])).run [])) =
    (PMF.pi fun _ : BitString inLen => dist).bind (fun table =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomFunctionOracle inLen d q p
          (fun x => (table x).1) (fun x => (table x).2) req))) := by
  have hcache := lwrRomWordCache_eq_lazy (inLen := inLen) (Q := Q) dist hQ []
    (fun _ => ((0 : Fin d → ZMod q), (0 : ZMod p))) (by simp) (fun _ _ h => by simp at h)
  rw [show lwrCompleteFrom dist ([] : List (List Bool × ℕ)).length
      (fun _ => ((0 : Fin d → ZMod q), (0 : ZMod p))) = PMF.pi fun _ => dist by
    simp [lwrCompleteFrom],
    show lwrROCache ([] : List (List Bool × ℕ)) (Q := Q)
      (fun _ => ((0 : Fin d → ZMod q), (0 : ZMod p))) = fun _ => none from rfl] at hcache
  have hlhs : (PMF.pi fun _ : Fin Q => dist).bind (fun samples =>
      let mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) := fun i j _ => (samples i).1 j
      let b : Fin Q → Fin 1 → ZMod p := fun i _ => (samples i).2
      let pair := ModuleLWE.sampleDecoder.decode
        (ModuleLWR.encodeSample (m := Q) (d := d) (n := 1) (q := q) (p := p) (mat, b))
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req cache => pure (lwrRomWordCacheStep inLen rows pair.2 req cache)))
        (A κ [])).run [])) =
      (PMF.pi fun _ : Fin Q => dist).bind (fun samples =>
        (ProbOracleComp.runWith (fun req st => PMF.pure (lwrCacheStep inLen samples req st))
          (A κ []) []).map Prod.fst) := by
    refine congrArg (PMF.bind _) (funext fun samples => ?_)
    simp only [ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_pure,
      ModuleLWR.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
    rfl
  rw [hlhs, hcache, ← RandomOracle.interpret_prob_eq_lazy (fun _ : BitString inLen => dist)
    (ProbOracleComp.simulate (lwrWordQuery inLen d q p) (A κ []))]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  have hpure : (fun req => pure (lwrRomFunctionOracle inLen d q p
      (fun x => (table x).1) (fun x => (table x).2) req) :
        Bool × List Bool → ProbComp (List Bool)) =
      fun req => (lwrWordQuery inLen d q p req).run fun x => pure (table x) := by
    funext ⟨op, x⟩
    dsimp only [lwrRomFunctionOracle, lwrWordQuery, lwrReply]
    cases op <;> by_cases hx : x.length = inLen <;>
      simp [hx, ProbOracleComp.run_map, ProbOracleComp.run_query, lwrReply]
  rw [hpure, ← ProbOracleComp.run_simulate, ProbOracleComp.eval_run]
  rfl

/-- Real-world game identity equating `lwrRomWordRealGame` with `ModuleLWR.realGame` for
`lwrRomWordDistinguisher`. -/
theorem lwrRomWordRealGame_eq (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (hQ : (A κ []).IsQueryBounded (Q κ)) :
    lwrRomWordRealGame d q p inLen secretLaw A κ =
      ModuleLWR.realGame (p κ) ((secretLaw κ).map fun s j _ => s j)
        (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  simp only [lwrRomWordRealGame, ModuleLWR.realGame, PMF.bind_map, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind (secretLaw κ)) (funext fun s => ?_)
  let f (a : Fin (d κ) → ZMod (q κ)) : (Fin (d κ) → ZMod (q κ)) × ZMod (p κ) :=
    (a, ZMod.modulusSwitch (p κ) (a ⬝ᵥ s))
  have hb := lwrRomWordPRF_eq_lwr_core (Q := Q κ) (d := d κ) (q := q κ) (p := p κ)
    (inLen := inLen κ) hQ ((PMF.uniformOfFintype (Fin (d κ) → ZMod (q κ))).map f)
  rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.pi_map, PMF.pi_uniformOfFintype,
    PMF.bind_map, PMF.bind_map] at hb
  simp only [Function.comp_def] at hb ⊢
  rw [← hb]
  let eM : Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)) ≃
      (Fin (Q κ) → Fin (d κ) → ZMod (q κ)) :=
    ⟨fun M i j => M i j 0, fun M i j _ => M i j,
      fun M => funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k],
      fun _ => rfl⟩
  have hM : PMF.uniformOfFintype (Fin (Q κ) → Fin (d κ) → ZMod (q κ)) =
      (PMF.uniformOfFintype (Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)))).map eM := by
    rw [← PMF.map_id (PMF.uniformOfFintype (Fin (Q κ) → Fin (d κ) → ZMod (q κ)))]
    relabel_uniform eM.symm with M
  rw [hM, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun M => ?_)
  have hM1 : (fun i j _ => (f (eM M i)).1 j) = M :=
    funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k]; rfl
  have hM2 : (fun i _ => (f (eM M i)).2) = ModuleLWR.sample (p κ) M (fun j _ => s j) := by
    ext i k
    rw [Fin.eq_zero k]
    change ZMod.modulusSwitch (p κ) (eM M i ⬝ᵥ s) =
      ZMod.modulusSwitch (p κ) (moduleSISMap M (fun j _ => s j) i 0)
    rw [moduleSISMap_one_dotProduct]
    rfl
  dsimp only [lwrRomWordDistinguisher]
  simp only [Function.comp_apply, hM1, hM2]

/-- Ideal-world game identity equating `lwrRomWordIdealGame` with `ModuleLWR.randomGame` for
`lwrRomWordDistinguisher`. -/
theorem lwrRomWordIdealGame_eq (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (A : LWRRomAdversary) (κ : ℕ) (hQ : (A κ []).IsQueryBounded (Q κ)) :
    lwrRomWordIdealGame d q p inLen A κ =
      ModuleLWR.randomGame (p κ) (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  have hb := lwrRomWordPRF_eq_lwr_core (Q := Q κ) (d := d κ) (q := q κ) (p := p κ)
    (inLen := inLen κ) hQ
    (PMF.uniformOfFintype ((Fin (d κ) → ZMod (q κ)) × ZMod (p κ)))
  rw [PMF.pi_uniformOfFintype, PMF.pi_uniformOfFintype] at hb
  let eX : ((BitString (inLen κ) → Fin (d κ) → ZMod (q κ)) ×
        (BitString (inLen κ) → ZMod (p κ))) ≃
      (BitString (inLen κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) :=
    ⟨fun u x => (u.1 x, u.2 x), fun t => (fun x => (t x).1, fun x => (t x).2),
      fun _ => rfl, fun _ => rfl⟩
  let eQ : (Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)) ×
        (Fin (Q κ) → Fin 1 → ZMod (p κ))) ≃
      (Fin (Q κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) :=
    ⟨fun u i => (fun j => u.1 i j 0, u.2 i 0),
      fun t => (fun i j _ => (t i).1 j, fun i _ => (t i).2),
      fun u => Prod.ext
        (funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k])
        (funext fun i => funext fun k => by rw [Fin.eq_zero k]),
      fun _ => rfl⟩
  have hX : (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind (fun H =>
        (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).map (eX ⟨H, ·⟩)) =
      PMF.uniformOfFintype (BitString (inLen κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) := by
    have hX' : (PMF.uniformOfFintype
          ((BitString (inLen κ) → Fin (d κ) → ZMod (q κ)) ×
            (BitString (inLen κ) → ZMod (p κ)))).map eX =
        PMF.uniformOfFintype (BitString (inLen κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) := by
      rw [← PMF.map_id (PMF.uniformOfFintype (BitString (inLen κ) → _))]
      relabel_uniform eX with u
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind] at hX'
    simpa only [PMF.map_comp, Function.comp_def] using hX'
  have hQ' : (PMF.uniformOfFintype (Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)))).bind
        (fun M => (PMF.uniformOfFintype (Fin (Q κ) → Fin 1 → ZMod (p κ))).map (eQ ⟨M, ·⟩)) =
      PMF.uniformOfFintype (Fin (Q κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) := by
    have hQ'' : (PMF.uniformOfFintype
          (Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)) ×
            (Fin (Q κ) → Fin 1 → ZMod (p κ)))).map eQ =
        PMF.uniformOfFintype (Fin (Q κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) := by
      rw [← PMF.map_id (PMF.uniformOfFintype (Fin (Q κ) → _))]
      relabel_uniform eQ with u
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind] at hQ''
    simpa only [PMF.map_comp, Function.comp_def] using hQ''
  rw [← hX, ← hQ'] at hb
  simp only [pmf_norm] at hb
  refine (?_ : _ = _).trans (hb.symm.trans ?_)
  · rw [lwrRomWordIdealGame]
    rfl
  · simp only [ModuleLWR.randomGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun M => congrArg (PMF.bind _) (funext fun v => ?_))
    have h1 : (fun i j (_ : Fin 1) => (eQ (M, v) i).1 j) =
        (M : Fin (Q κ) → Fin (d κ) → Fin 1 → ZMod (q κ)) :=
      funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k]; rfl
    have h2 : (fun i (_ : Fin 1) => (eQ (M, v) i).2) = v :=
      funext fun i => funext fun k => by rw [Fin.eq_zero k]; rfl
    rw [show (ModuleLWR.encodeSample (m := Q κ) (d := d κ) (n := 1) (q := q κ) (p := p κ)
        (fun i j _ => (eQ (M, v) i).1 j, fun i _ => (eQ (M, v) i).2)) =
        ModuleLWR.encodeSample (M, v) from
      congrArg₂ (fun a b => ModuleLWR.encodeSample (a, b)) h1 h2]
    simp [lwrRomWordDistinguisher]

/-- Unregistered concrete ROM PRF security step from `Q`-sample Module-LWR (`n = 1`), patterned
on `[BonehLewiMontgomeryRaghunathan2013]` (primary PDF not inspected locally): any word-level
adversary `A` making at most `Q κ` oracle queries has ROM PRF advantage against
`F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` bounded by `lwrRomWordDistinguisher` against `Q κ`-sample
Module-LWR (`n = 1`). -/
theorem lwrRomWordPRF_advantage_le (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (hQ : (A κ []).IsQueryBounded (Q κ)) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw A κ)
        (lwrRomWordIdealGame d q p inLen A κ) ≤
      ModuleLWR.advantage (p κ) ((secretLaw κ).map fun s j _ => s j)
        (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  rw [ModuleLWR.advantage, lwrRomWordRealGame_eq Q d q p inLen secretLaw A κ hQ,
    lwrRomWordIdealGame_eq Q d q p inLen A κ hQ]

/-- Unregistered asymptotic ROM PRF security step from `DecisionModuleLWRWith`, patterned on
`[BonehLewiMontgomeryRaghunathan2013]` (primary PDF not inspected locally, awaiting primary-source
check) and `[BanerjeePeikertRosen2012]` (Section 3, Definition 3.1, printed p. 11 / PDF p. 11):
for any polynomial-time input-width schedule `inLen`, if `DecisionModuleLWRWith` holds at rank `d`
(`n = 1`) for every polynomially bounded sample count `m`, then no uniform strict oracle-PPT
adversary distinguishes `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` from a random function in the
random-oracle model. -/
theorem lwrRomWordPRF_secure_of_decisionModuleLWRWith {d q p inLen : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))}
    (hlwr : ∀ {m : ℕ → ℕ}, PolynomiallyBounded m →
      DecisionModuleLWRWith m d (fun _ => 1) q p
        (fun κ => (secretLaw κ).map fun s j _ => s j))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    Game.Indistinguishable
      (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen)
      (IsOraclePPT encBool) := by
  intro A hA
  obtain ⟨c, e, hbounds⟩ := hA.query_bounds
  let Q : ℕ → ℕ := fun κ => c * (κ + 2) ^ e
  have hQ : ∀ κ, (A κ []).IsQueryBounded (Q κ) := fun κ => by
    simpa [Q] using (hbounds κ []).1
  have hQPoly : PolynomiallyBounded Q :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨c * 2 ^ e, e, fun κ => by
      have h2 : κ + 2 ≤ 2 * (κ + 1) := by omega
      calc c * (κ + 2) ^ e ≤ c * (2 * (κ + 1)) ^ e :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 e)
        _ = c * 2 ^ e * (κ + 1) ^ e := by rw [mul_pow, mul_assoc]⟩
  exact negligible_of_le
    (hlwr hQPoly _ (isPPT_lwrRomWordDistinguisher Q d q p inLen hinLen hA))
    (fun κ => lwrRomWordPRF_advantage_le Q d q p inLen secretLaw A κ (hQ κ))

end ROMPRF

/-! ### 3. Standard-Model Adaptive PRF via GGM on the Binary-Secret LWR PRG -/

section GGMPRF

/-- Interpret a bit string `seed : List Bool` as a binary LWR secret vector in `(ZMod q)^κ`. -/
@[expose] def lwrBinarySecret (q : ℕ) (seed : List Bool) : Fin seed.length → ZMod q :=
  fun j => if seed[j] then 1 else 0

/-- Algebraic LWR PRG output `s ↦ (i ↦ ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ s))`
([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7). -/
@[expose] def lwrPRGVec (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    Fin (m seed.length) → ZMod (2 ^ wp seed.length) := fun i =>
  ZMod.modulusSwitch (2 ^ wp seed.length) (A seed.length i ⬝ᵥ lwrBinarySecret (q seed.length) seed)

/-- Bit-pack a vector in `(ZMod (2 ^ wp))^m` into `m * wp` bits via `BitString.lowBits`. -/
@[expose] def lwrPackModPow2Vec {m : ℕ} (wp : ℕ) (v : Fin m → ZMod (2 ^ wp)) : List Bool :=
  (List.ofFn fun i => BitString.lowBits wp (v i).val).flatten

/-- Bit-level LWR PRG obtained by packing `lwrPRGVec m q wp A seed` into `2 * seed.length` bits
([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7). -/
@[expose] def lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) : List Bool :=
  lwrPackModPow2Vec (wp seed.length) (lwrPRGVec m q wp A seed)

/-- Binary encoding of nested natural-number matrix rows `List (List ℕ)` (a framed list of framed
rows, each entry encoded in binary) used by `lwrPRG`. -/
abbrev encLWRMatrix : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Output distribution of the algebraic LWR PRG on a uniform binary seed in `{0, 1}^κ`. -/
@[expose] noncomputable def lwrPRGOutputDist (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    PMF (Fin (m κ) → ZMod (2 ^ wp κ)) :=
  (PMF.uniformOfFintype (Fin κ → Bool)).map fun s i =>
    ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ fun j => if s j then 1 else 0)

/-- The bit-packed LWR PRG doubles the seed length when `m κ * wp κ = 2 * κ`. -/
theorem length_lwrPRG {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) (seed : List Bool) :
    (lwrPRG m q wp A seed).length = 2 * seed.length := by
  simp only [lwrPRG, lwrPackModPow2Vec, List.length_flatten, List.map_ofFn, Function.comp_def,
    BitString.length_lowBits, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hmwp]

/-- Packing a uniform vector in `(ZMod (2 ^ wp))^m` gives `BitString.uniformList (m * wp)`. -/
theorem map_lwrPackModPow2Vec_uniform (m wp : ℕ) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ wp))).map (lwrPackModPow2Vec wp) =
      BitString.uniformList (m * wp) := by
  induction m with
  | zero => simp [lwrPackModPow2Vec, PMF.map, Function.comp_def]
  | succ m ih =>
    rw [show (m + 1) * wp = wp + m * wp by ring, BitString.uniformList_add,
      ← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.map_bind,
      ← BitString.uniformOfFintype_map_lowBits wp, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun hd => ?_)
    simp only [PMF.map_comp, PMF.pi_uniformOfFintype, ← ih, Function.comp_def]
    exact congrArg (PMF.map · _) (funext fun tl => by simp [lwrPackModPow2Vec, List.ofFn_succ])

/-- The generator ensemble of `lwrPRG` is the bit-packed pushforward of `lwrPRGOutputDist`. -/
theorem generatorEnsemble_lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    generatorEnsemble (lwrPRG m q wp A) κ =
      (lwrPRGOutputDist m q wp A κ).map (lwrPackModPow2Vec (wp κ)) := by
  simp only [generatorEnsemble, BitString.uniformList, lwrPRGOutputDist, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun s => ?_)
  have hstep : ∀ (seed : List Bool) (h : seed.length = κ),
      lwrPRG m q wp A seed = lwrPackModPow2Vec (wp κ) fun i =>
        ZMod.modulusSwitch (2 ^ wp κ)
          (A κ i ⬝ᵥ fun j : Fin κ => if seed[j.val]'(by omega) then 1 else 0) := by
    intro seed h
    subst h
    rfl
  rw [Function.comp_apply, Function.comp_apply, hstep (List.ofFn s) List.length_ofFn]
  congr 1
  funext i
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp

private def lwrPRGWord (q wp : ℕ → ℕ) (rows : ℕ → List (List ℕ)) (seed : List Bool) : List Bool :=
  (rows seed.length).flatMap fun row =>
    BitString.lowBits (wp seed.length)
      (ZMod.modulusSwitchResidue (q seed.length) (2 ^ wp seed.length)
        (Int.ofNat ((row.zip seed).map fun p => if p.2 then p.1 else 0).sum))

private theorem lwrPRG_eq_lwrPRGWord {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    lwrPRG m q wp A seed = lwrPRGWord q wp
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val) seed := by
  rw [lwrPRG, lwrPackModPow2Vec, lwrPRGWord, List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  dsimp only [Function.comp_apply, id_eq, lwrPRGVec]
  rw [ZMod.modulusSwitchResidue_eq_val (NeZero.pos (q seed.length)) (by positivity)]
  congr 3
  rw [show ((List.ofFn fun j : Fin seed.length => (A seed.length i j).val).zip seed).map
        (fun p => if p.2 then p.1 else 0) =
      List.ofFn fun j : Fin seed.length => if seed[j] then (A seed.length i j).val else 0 by
      apply List.ext_getElem (by simp)
      intro k hk _
      simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hk
      simp [List.getElem_zip],
    List.sum_ofFn, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl fun (j : Fin seed.length) _ => by
    cases h : seed[j] <;> simp [lwrBinarySecret, h]

private theorem computableInPolyTime_lwrPRGWord {q wp : ℕ → ℕ} {rows : ℕ → List (List ℕ)}
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hrows : ComputableInPolyTime rows encUnary encLWRMatrix) :
    ComputableInPolyTime (lwrPRGWord q wp rows) encBits encBits := by
  let E := encProd encBits (encList encNat)
  have hmask : ComputableInPolyTime (fun p : ℕ × Bool => if p.2 then p.1 else 0)
      (encProd encNat encBool) encNat := by
    realize_ppt
  have hzip : ComputableInPolyTime (fun z : List Bool × List ℕ => z.2.zip z.1)
      E (encList (encProd encNat encBool)) := by
    realize_ppt
  have hsumZ : ComputableInPolyTime
      (fun z : List Bool × List ℕ =>
        Int.ofNat ((z.2.zip z.1).map fun p => if p.2 then p.1 else 0).sum) E encIntBin := by
    simpa only [Function.comp_def, Int.ofNat_eq_natCast] using
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_sum.comp ((ComputableInPolyTime.map hmask).comp hzip))
  have _ := hq
  have _ := hwp
  have _ := hrows
  realize_ppt [lwrPRGWord]

/-- Evaluating `lwrPRG m q wp A` is deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lwrPRG {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix) :
    ComputableInPolyTime (lwrPRG m q wp A) encBits encBits :=
  (computableInPolyTime_lwrPRGWord hq hwp hA).of_enc_eq fun seed =>
    congrArg encBits (lwrPRG_eq_lwrPRGWord A seed)

/-- Fixed-matrix binary-secret LWR pseudorandom-generator hardness assumption (novel to this
library; closest source: [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7): for
uniform binary secrets `s ∈ {0, 1}^κ`, `lwrPRGOutputDist m q wp A κ` is computationally
indistinguishable from uniform over `(ZMod (2^{wp κ}))^{m κ}` (encoded via `encList encNat`).
Differs from Eq. (1.6) (uniform secrets `s ∈ ℤ_q^n`, random-matrix LWE parameters) by fixing a
deterministic matrix family `A κ` and restricting to binary secrets; neither form implies the other
without fixing `A` and taking binary secrets, and plausibility holds for well-chosen hard `A κ`
(not for degenerate `A = 0`). -/
@[expose] def FixedMatrixBinaryLWR (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (fun κ => (lwrPRGOutputDist m q wp A κ).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val))
    (fun κ => (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val))

/-- Word-level bit-packing map turning an `encList encNat`-encoded residue vector into packed
`BitString.lowBits (wp κ)` bit strings. -/
@[expose] def lwrPackWord (wp : ℕ → ℕ) (κ : ℕ) (w : List Bool) : List Bool :=
  ((Decoder.list Decoder.nat).decode w).flatMap (BitString.lowBits (wp κ))

/-- Evaluating `lwrPackWord wp` is polynomial-time computable when `wp` is unary polynomial-time. -/
theorem computableInPolyTime_lwrPackWord {wp : ℕ → ℕ}
    (hwp : ComputableInPolyTime wp encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => lwrPackWord wp p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := hwp
  realize_ppt [lwrPackWord]

/-- Pushing an encoded residue-vector distribution through `lwrPackWord wp κ` yields the
bit-packed pushforward under `lwrPackModPow2Vec (wp κ)`. -/
theorem map_lwrPackWord_encodeVec {m : ℕ} (wp : ℕ → ℕ) (κ : ℕ)
    (μ : PMF (Fin m → ZMod (2 ^ wp κ))) :
    (μ.map fun v => encList encNat (List.ofFn fun i => (v i).val)).map (lwrPackWord wp κ) =
      μ.map (lwrPackModPow2Vec (wp κ)) := by
  rw [PMF.map_comp]
  refine congrArg (PMF.map · μ) (funext fun v => ?_)
  simp only [Function.comp_apply, lwrPackWord, Decoder.decode_enc, lwrPackModPow2Vec,
    List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]
  rfl

/-- Fixed-matrix binary-secret LWR GGM instantiation step under `FixedMatrixBinaryLWR`: whenever
`m * wp = 2κ`, `q, wp, A` are polynomial-time computable, and `FixedMatrixBinaryLWR m q wp A`
holds, instantiating the GGM construction ([GGM1986]) with `lwrPRG` (patterned on
[BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7) yields a `PseudorandomFunction`. -/
theorem lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR
    {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    (hprg : FixedMatrixBinaryLWR m q wp A) :
    PseudorandomFunction (GGM.eval (lwrPRG m q wp A)) := by
  have hind := hprg.map (f := lwrPackWord wp) (computableInPolyTime_lwrPackWord hwp)
  simp only [map_lwrPackWord_encodeVec, ← generatorEnsemble_lwrPRG,
    map_lwrPackModPow2Vec_uniform, hmwp] at hind
  exact GGM.pseudorandomFunction_of_indistinguishable
    (computableInPolyTime_lwrPRG A hq hwp hA) (length_lwrPRG A hmwp) hind

end GGMPRF

end Cslib.Crypto
