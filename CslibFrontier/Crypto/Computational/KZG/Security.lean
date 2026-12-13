/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KZG.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Asymptotic t-SDH and KZG Evaluation-Binding Security

This module formalizes the novel bilateral asymptotic `t`-Strong Diffie–Hellman (`TSDH`)
assumption and single-point evaluation-binding security (`EvalBindingSecure`) for word-level KZG
polynomial commitments over any `P : Cslib.Crypto.PairingGroupFamily`:

* **`PairingGroupFamily.TSDH`**: novel to this library; asymptotic bilateral `t`-SDH assumption
  parameterized by an arbitrary group setup law `setup : ℕ → PMF P.G₀.Desc` and arbitrary degree
  schedule `deg : ℕ → ℕ`. Given `[τ ^ i]₀, [τ ^ i]₁` for `0 ≤ i ≤ deg n` and `g1Tau = τ • g₁`
  (even at `deg n = 0`) for uniform `τ : ZMod q` (including `0`), a uniform strict PPT adversary
  outputs `(z, w)` with `e(w, [τ]₁ - z • g₁) = g_T` (matching `(τ + c)⁻¹ • g₀` under `c = -z`).
* **`PairingGroupFamily.EvalBindingSecure`**: novel to this library; asymptotic single-point
  evaluation-binding security for any SRS distribution `srsSetup : ℕ → PMF (KZGInstance P)`,
  requiring negligible probability that a uniform strict PPT adversary outputs a typed
  `EvalEquivocation` `(comm, z, y₁, π₁, y₂, π₂)` with `y₁ ≠ y₂` where both openings pass
  `kzgVerifySingle`.
* **`PairingGroupFamily.evalBindingToTSDH` & `evalBindingSecure_of_tSDH`**: explicit certified PPT
  reduction step via `extractTrapdoor_of_equivocation` and statistical closeness of
  `kzgSampleInstance` to uniform `τ : ZMod q` within `1 / 2 ^ n`.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Protocols.KZG Turing.MultiTapeTM
open scoped ENNReal NNReal

section TSDH

/-- Public input passed to an asymptotic `t`-SDH or KZG evaluation-binding adversary: unary
security parameter `n`, group parameters `d`, unary degree bound `deg n`, and the SRS. -/
structure TSDHInput (P : PairingGroupFamily) where
  /-- Security parameter passed in unary. -/
  secParam : ℕ
  /-- Public pairing-group parameters. -/
  groupParameters : P.G₀.Desc
  /-- Supported maximum degree passed in unary. -/
  degree : ℕ
  /-- Degree-`degree` structured reference string. -/
  srs : KZGSRS P groupParameters degree

/-- Framed encoding of `TSDHInput P`. -/
enc_structure encTSDHInput (P : PairingGroupFamily) : TSDHInput P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  degree : encUnary,
  srs : (encKZGSRS P groupParameters degree) using (encKZGSRS P groupParameters degree).injective

/-- Typed output of a `t`-SDH adversary: a shift scalar `point` and group element `witness`. -/
@[ext] structure TSDHOutput (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Scalar shift `z : ZMod q` targeting `(τ - z)⁻¹ • g₀`. -/
  point : ZMod (P.G₀.order d)
  /-- Witness group element in `P.G₀`. -/
  witness : P.G₀.Carrier d

/-- Raw bit-string representation of `TSDHOutput`: binary scalar followed by encoded `G₀` element.
-/
@[ext] structure TSDHOutputWord where
  /-- Binary natural representative of `point`. -/
  point : ℕ
  /-- Encoded group element in `P.G₀`. -/
  witness : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `TSDHOutputWord`. -/
enc_structure encTSDHOutputWord : TSDHOutputWord where
  point : encNat,
  witness : encBits

/-- Encode a typed `TSDHOutput` into `TSDHOutputWord`. -/
@[expose] def TSDHOutput.encode {P : PairingGroupFamily} (d : P.G₀.Desc)
    (out : TSDHOutput P d) : TSDHOutputWord where
  point := out.point.val
  witness := P.G₀.encode d out.witness

/-- An asymptotic `t`-SDH adversary over `P`. -/
abbrev TSDHAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp (TSDHOutput P d)

/-- Uniform strict-PPT efficiency predicate for `TSDHAdversary`. -/
@[expose] def TSDHAdversary.IsPPT {P : PairingGroupFamily} (adversary : P.TSDHAdversary) : Prop :=
  IsPPTOn (P.encTSDHInput) encTSDHOutputWord fun x =>
    TSDHOutput.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Asymptotic `t`-SDH experiment for group setup `setup` and degree schedule `deg`: draws `d`,
samples uniform trapdoor `τ`, gives `KZGSRS.setup P d (deg n) τ`, and accepts when
`e(out.witness, [τ]₁ - out.point • g₁) = g_T`. -/
@[expose] noncomputable def tsdhGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (adversary : P.TSDHAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let srs := KZGSRS.setup P d (deg n) τ
  let out ← ProbComp.eval (adversary n d (deg n) srs)
  return decide (P.pair d out.witness (srs.g1Tau - out.point • P.G₁.generator d) = P.GT.generator d)

/-- The asymptotic bilateral `t`-Strong Diffie–Hellman assumption (`t`-SDH) over a pairing group
family `P` for setup law `setup` and degree schedule `deg`: novel to this library, asking every
uniform strict PPT adversary given `(1^n, d, 1^(deg n), KZGSRS.setup P d (deg n) τ)` for uniform
`τ : ZMod (P.G₀.order d)` to find `(z, w)` with `e(w, [τ]₁ - z • g₁) = g_T` (matching
`(τ + c)⁻¹ • g₀` under `c = -z`, cf. [KateZaveruchaGoldberg2010] and Boneh–Boyen 2004/2008) with
only negligible probability.

Differs from asymmetric Boneh–Boyen `q`-SDH (and `BonehBoyenSig.QSDHHard`) in three respects:
1. `KZGSRS.setup` exposes `[τ ^ i]₁` for all `0 ≤ i ≤ deg n` in `G₁` (bilateral `t`-SDH, strictly
   stronger than asymmetric `q`-SDH which only gives `[τ]₁`) and still exposes `g1Tau = τ • g₁`
   when `deg n = 0`;
2. `τ` is sampled from `ZMod q` including `0` (where recognizing `g1Tau = 0` lets a PPT adversary
   win via `(1, -g₀)` with probability `1 / q`) rather than `(ZMod q)ˣ`;
3. `setup` and `deg` are arbitrary (superpolynomial `deg n` grants PPT adversaries superpolynomial
   time via unary `degree`/`srs`, and `setup` need not be efficiently samplable) against uniform
   strict PPT adversaries.

Computing `τ` solves `TSDH` for any `z ≠ τ`, so `TSDH` is stronger than
`PrimeOrderGroupFamily.DiscreteLog`; no formal implication to or from `DiscreteLog`, `CDH`,
`CoCDH`, `DecisionBDH`, or `BonehBoyenSig.QSDHHard` is proved here. Plausible in the generic
bilinear group model on cryptographic pairing families for polynomially bounded `deg`, efficiently
samplable nondegenerate `setup`, and superpolynomially growing `q`. This is a hypothesis, not a
theorem. -/
@[expose] def TSDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) : Prop :=
  ∀ adversary : P.TSDHAdversary, adversary.IsPPT →
    Negligible fun n => (P.tsdhGame setup deg adversary n).succProbability

end TSDH

section EvalBinding

/-- Typed output of a KZG single-point evaluation-binding adversary: commitment, evaluation point,
and two candidate openings `(value₁, proof₁)` and `(value₂, proof₂)`. -/
@[ext] structure EvalEquivocation (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Target KZG commitment in `P.G₀`. -/
  commitment : P.G₀.Carrier d
  /-- Evaluation point in `ZMod (P.G₀.order d)`. -/
  point : ZMod (P.G₀.order d)
  /-- First claimed evaluation value. -/
  value₁ : ZMod (P.G₀.order d)
  /-- First evaluation proof in `P.G₀`. -/
  proof₁ : P.G₀.Carrier d
  /-- Second claimed evaluation value. -/
  value₂ : ZMod (P.G₀.order d)
  /-- Second evaluation proof in `P.G₀`. -/
  proof₂ : P.G₀.Carrier d

/-- Raw bit-string representation of `EvalEquivocation`. -/
@[ext] structure EvalEquivocationWord where
  /-- Encoded commitment in `P.G₀`. -/
  commitment : List Bool
  /-- Binary natural representative of `point`. -/
  point : ℕ
  /-- Binary natural representative of `value₁`. -/
  value₁ : ℕ
  /-- Encoded first proof in `P.G₀`. -/
  proof₁ : List Bool
  /-- Binary natural representative of `value₂`. -/
  value₂ : ℕ
  /-- Encoded second proof in `P.G₀`. -/
  proof₂ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `EvalEquivocationWord`. -/
enc_structure encEvalEquivocationWord : EvalEquivocationWord where
  commitment : encBits,
  point : encNat,
  value₁ : encNat,
  proof₁ : encBits,
  value₂ : encNat,
  proof₂ : encBits

/-- Encode a typed `EvalEquivocation` into `EvalEquivocationWord`. -/
@[expose] def EvalEquivocation.encode {P : PairingGroupFamily} (d : P.G₀.Desc)
    (e : EvalEquivocation P d) : EvalEquivocationWord where
  commitment := P.G₀.encode d e.commitment
  point := e.point.val
  value₁ := e.value₁.val
  proof₁ := P.G₀.encode d e.proof₁
  value₂ := e.value₂.val
  proof₂ := P.G₀.encode d e.proof₂

/-- An evaluation-binding adversary against KZG over `P`. -/
abbrev EvalBindingAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp (EvalEquivocation P d)

/-- Uniform strict-PPT efficiency predicate for `EvalBindingAdversary`. -/
@[expose] def EvalBindingAdversary.IsPPT {P : PairingGroupFamily}
    (adversary : P.EvalBindingAdversary) : Prop :=
  IsPPTOn P.encTSDHInput encEvalEquivocationWord fun x =>
    EvalEquivocation.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Honest PPT KZG SRS generator: draws group parameters from `setup n` and samples a degree-`deg n`
SRS using `kzgSampleInstance P n d (deg n)`. -/
@[expose] noncomputable def kzgHonestSetup (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) : PMF (KZGInstance P) := do
  let d ← setup n
  ProbComp.eval (P.kzgSampleInstance n d (deg n))

/-- Ideal typed-SRS setup distribution used in security proofs: draws group parameters from
`setup n` and samples a uniform trapdoor `τ : ZMod (P.G₀.order d)`. -/
@[expose] noncomputable def kzgIdealSetup (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) : PMF (KZGInstance P) := do
  let d ← setup n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
    ⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩

/-- Asymptotic single-point evaluation-binding game for an SRS distribution `srsSetup`: draws a
`KZGInstance`, runs the adversary on `(n, inst.desc, inst.degree, inst.srs)`, and accepts when two
distinct values `e.value₁ ≠ e.value₂` both verify against the same commitment and point. -/
@[expose] noncomputable def evalBindingGame (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) (adversary : P.EvalBindingAdversary) (n : ℕ) : Game := do
  let inst ← srsSetup n
  let e ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
  return decide (e.value₁ ≠ e.value₂ ∧
    kzgVerifySingle inst.srs e.commitment e.point e.value₁ e.proof₁ = true ∧
    kzgVerifySingle inst.srs e.commitment e.point e.value₂ e.proof₂ = true)

/-- Asymptotic single-point evaluation-binding security for KZG polynomial commitments over `P`
under SRS setup distribution `srsSetup`: novel to this library, requiring that every uniform strict
PPT adversary produces a valid typed `EvalEquivocation` with negligible probability.

Differs from standard KZG evaluation binding (cf. [KateZaveruchaGoldberg2010]) by covering
single-point evaluation binding only (leaving polynomial binding, multi-point binding, and hiding
outside its scope), quantifying over typed `EvalEquivocation` outputs (valid group encodings)
rather than arbitrary words passed to `kzgVerifySingleWord`, allowing arbitrary `srsSetup`, and
clocking adversaries in `|(1^n, d, 1^deg, srs)|`. Plausible under `kzgHonestSetup setup deg`
whenever `TSDH setup deg` holds (`evalBindingSecure_of_tSDH`). This is a security definition
(hypothesis/target property), not a theorem. -/
@[expose] def EvalBindingSecure (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) : Prop :=
  ∀ adversary : P.EvalBindingAdversary, adversary.IsPPT →
    Negligible fun n => (P.evalBindingGame srsSetup adversary n).succProbability

end EvalBinding

section Reduction

/-- Explicit `t`-SDH reduction built from any single-point evaluation-binding adversary `A`: runs
`A` to obtain `(comm, z, y₁, π₁, y₂, π₂)` and outputs `(z, kzgExtractTrapdoor y₁ π₁ y₂ π₂)`. -/
@[expose] def evalBindingToTSDH (P : PairingGroupFamily) (adversary : P.EvalBindingAdversary) :
    P.TSDHAdversary :=
  fun n d deg srs => do
    let e ← adversary n d deg srs
    return ⟨e.point, kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂⟩

private def evalEquivocationWordExtract (P : PairingGroupFamily) (d : P.G₀.Desc)
    (w : EvalEquivocationWord) : TSDHOutputWord :=
  let q := P.G₀.order d
  let invDiff := PrimeOrderGroupFamily.extractNatOrZero q w.value₂ 1 w.value₁ 0
  let negProof₂ := P.G₀.smul (d, q - 1, w.proof₂)
  let diffProof := P.G₀.add (d, w.proof₁, negProof₂)
  ⟨w.point, P.G₀.smul (d, invDiff, diffProof)⟩

private theorem evalEquivocationWordExtract_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (e : EvalEquivocation P d) :
    evalEquivocationWordExtract P d (EvalEquivocation.encode d e) =
      TSDHOutput.encode d ⟨e.point, kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂⟩ := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have hinv : ((PrimeOrderGroupFamily.extractNatOrZero (P.G₀.order d) e.value₂.val 1
      e.value₁.val 0 : ℕ) : ZMod (P.G₀.order d)) = (e.value₂ - e.value₁)⁻¹ := by
    simp [PrimeOrderGroupFamily.extractNatOrZero_cast]
  unfold evalEquivocationWordExtract
  dsimp only [EvalEquivocation.encode, TSDHOutput.encode, kzgExtractTrapdoor]
  rw [P.G₀.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg,
    P.G₀.smul_encode, hinv]

private theorem computableInPolyTime_evalEquivocationWordExtract (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.TSDHInput × EvalEquivocationWord =>
        evalEquivocationWordExtract P p.1.groupParameters p.2)
      (encProd P.encTSDHInput encEvalEquivocationWord) encTSDHOutputWord := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_smul
  realize_ppt [evalEquivocationWordExtract]

/-- Converting an evaluation-binding adversary to a `t`-SDH adversary via `evalBindingToTSDH`
preserves uniform strict PPT. -/
theorem isPPT_evalBindingToTSDH (P : PairingGroupFamily) {adversary : P.EvalBindingAdversary}
    (hA : adversary.IsPPT) : (P.evalBindingToTSDH adversary).IsPPT := by
  have heq :
      (fun x : P.TSDHInput => TSDHOutput.encode x.groupParameters <$>
        P.evalBindingToTSDH adversary x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => evalEquivocationWordExtract P x.groupParameters <$>
        (EvalEquivocation.encode x.groupParameters <$>
          adversary x.secParam x.groupParameters x.degree x.srs) := by
    funext x
    simp only [evalBindingToTSDH, Functor.map_map, evalEquivocationWordExtract_encode,
      bind_pure_comp]
  rw [TSDHAdversary.IsPPT, heq]
  exact hA.map_with (computableInPolyTime_evalEquivocationWordExtract P)

theorem evalBindingGame_honest_ideal_advantage_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    Game.advantage (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
      (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) ≤ (1 / 2 ^ n : ℝ≥0) := by
  let test : KZGInstance P → Game := fun inst => do
    let e ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
    return decide (e.value₁ ≠ e.value₂ ∧
      kzgVerifySingle inst.srs e.commitment e.point e.value₁ e.proof₁ = true ∧
      kzgVerifySingle inst.srs e.commitment e.point e.value₂ e.proof₂ = true)
  have hhon : P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n =
      (setup n).bind fun d => (ProbComp.eval (P.kzgSampleInstance n d (deg n))).bind test := by
    simp only [evalBindingGame, kzgHonestSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  have hideal : P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n =
      (setup n).bind fun d => ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
        (⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩ : KZGInstance P)).bind test := by
    simp only [evalBindingGame, kzgIdealSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  rw [hhon, hideal]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [Game.advantage_comm]
  exact Game.advantage_bind_le_of_closeTo (P.closeTo_kzgSampleInstance n d (deg n)) test

theorem succProbability_evalBindingGame_ideal_le_tsdhGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n).succProbability := by
  let μ : PMF (Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) :=
    (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ => ⟨d, τ⟩
  let run : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → PMF (P.EvalEquivocation x.1) :=
    fun x => ProbComp.eval (adversary n x.1 (deg n) (KZGSRS.setup P x.1 (deg n) x.2))
  let p : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → P.EvalEquivocation x.1 → Prop :=
    fun x e => e.value₁ ≠ e.value₂ ∧
      kzgVerifySingle (KZGSRS.setup P x.1 (deg n) x.2)
        e.commitment e.point e.value₁ e.proof₁ = true ∧
      kzgVerifySingle (KZGSRS.setup P x.1 (deg n) x.2)
        e.commitment e.point e.value₂ e.proof₂ = true
  let q : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → P.EvalEquivocation x.1 → Prop :=
    fun x e =>
      P.pair x.1 (kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂)
        ((KZGSRS.setup P x.1 (deg n) x.2).g1Tau - e.point • P.G₁.generator x.1) =
        P.GT.generator x.1
  have hdecide {P : Prop} {inst₁ inst₂ : Decidable P} :
      @decide P inst₁ = @decide P inst₂ := decide_eq_decide.mpr Iff.rfl
  have h1 : P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n =
      μ.bind fun x => (run x).map fun e => @decide (p x e) (Classical.propDecidable _) := by
    simp only [evalBindingGame, kzgIdealSetup, μ, run, p, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure hdecide)))
  have h2 : P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n =
      μ.bind fun x => (run x).map fun e => @decide (q x e) (Classical.propDecidable _) := by
    simp only [tsdhGame, evalBindingToTSDH, μ, run, q, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure hdecide)))
  rw [h1, h2]
  refine Game.succProbability_bind_le_of_imp μ run p q fun ⟨d, τ⟩ _ e _ h => ?_
  exact (extractTrapdoor_of_equivocation (P := P) (desc := d) (d := deg n) τ e.commitment e.point
    e.value₁ e.proof₁ e.value₂ e.proof₂ h.1 h.2.1 h.2.2).2.2

theorem succProbability_evalBindingGame_le_tsdhGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n).succProbability +
        (1 / 2 ^ n : ℝ≥0) := by
  have hadv := P.evalBindingGame_honest_ideal_advantage_le setup deg adversary n
  have hdist : (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n).succProbability +
        Game.advantage (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
          (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) := by
    simpa only [Game.advantage_pure_false, add_comm] using
      Game.advantage_triangle
        (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
        (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) (PMF.pure false)
  exact hdist.trans (add_le_add (P.succProbability_evalBindingGame_ideal_le_tsdhGame setup deg
    adversary n) hadv)

/-- Single-point evaluation-binding reduction step under the novel bilateral `TSDH` assumption
(leaving polynomial binding, multi-point binding, hiding, and arbitrary-word verification outside
its scope; `#5293`): for any group setup `setup` and degree schedule `deg`, `P.TSDH setup deg`
implies `P.EvalBindingSecure (P.kzgHonestSetup setup deg)`. -/
theorem evalBindingSecure_of_tSDH {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {deg : ℕ → ℕ} (hTSDH : P.TSDH setup deg) :
    P.EvalBindingSecure (P.kzgHonestSetup setup deg) := by
  intro adversary hA
  have htsdhNeg := hTSDH (P.evalBindingToTSDH adversary) (P.isPPT_evalBindingToTSDH hA)
  negligible using fun n => P.succProbability_evalBindingGame_le_tsdhGame setup deg adversary n

end Reduction

end Cslib.Crypto.PairingGroupFamily
