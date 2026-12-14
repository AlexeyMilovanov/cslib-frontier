/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete
public import CslibFrontier.Crypto.Computational.GPVIBE.IBE
public import CslibFrontier.Crypto.Computational.LWE.Concrete
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop

/-!
# Query-Cap Compilation, Conditional LWE Transfers, and Sharpness for `GPVIBE`

Packages the idealized Dual-Regev IBE reduction (`gpvIBE_ideal_ind_id_cpa_advantage_le` in
`CslibFrontier.Crypto.Computational.GPVIBE.IBE`) with:

* normalized error surface `gpvIBEConcreteError` (`gpvIBE_advantage_le_concreteError`);
* conditional algebraic transfer helpers bridging `noncomputable` `gpvIBELWEProb` to any
  `δ`-close computable finite-control `LWE.Distinguisher` (`#13801`);
* untruncated word-level query-cap compilation (`GPVWordAdversary.toTyped`) from native
  `ComputesOracleInTimeAndQueriesOn` / `ComputesOracleInTimeOn` stage certificates;
* explicit sharpness and refutation witnesses for `w = 0` correctness collapse, `kCache`
  self-query collapse, and noiseless `η = 0` (`0`-query and `(1, 0)`-query) IBE breaks.

General `DecisionLWE` finite-control recovery and noiseless-LWE refutations live in
`CslibFrontier.Crypto.Computational.LWE.Concrete`.

## Scope and honest security caveats

* `gpvIBEGame` and `gpvIBELWEAdv` (`IBESim.lean`, `IBEEager.lean`) are `noncomputable` `PMF` /
  `OracleComp` experiments parameterized by an abstract `DualRegev.GPVTrapdoor`. Machine-level
  PPT realization of `gpvIBELWEAdv` and asymptotic `DecisionLWE` lifting remain deferred in
  `#13801` alongside `#6861`, `#1213`, and `#640`.
* Accordingly, `gpvIBELWEProb_le_of_reduction_closeTo_lweControl` and
  `gpvIBE_advantage_le_of_reduction_closeTo_lweControl` are **conditional algebraic transfer
  helpers** (not self-contained concrete security reductions) taking a caller-supplied computable
  `LWE.Distinguisher`, its `LWE.WithinLWEControl` certificate, and a pointwise `CloseTo` distance
  `δ` to `gpvIBELWEAdv`.
* `advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn` and
  `advantage_gpvWordAdversary_le_of_computesOracleInTimeOn` are query-cap compilation lemmas onto
  `gpvIBE_advantage_le_concreteError` leaving `noncomputable` `gpvIBELWEProb` on the right-hand
  side (not standalone concrete `(t, q, ε)` LWE reductions).

## Main definitions

* `Cslib.Crypto.GPVIBE.gpvIBEConcreteError`: normalized IND-ID-CPA error surface combining
  `ε_keyGen`, `ε_pre`, `ε_syn`, query budgets `(q₁, q₂)`, and `ε_lwe`.
* `Cslib.Crypto.GPVIBE.encGPVChallenge`: framed `enc_structure` encoding for
  `GPVIBEChallenge (List Bool)`.
* `Cslib.Crypto.GPVIBE.GPVWordAdversary`, `Cslib.Crypto.GPVIBE.GPVWordAdversary.toTyped`,
  `Cslib.Crypto.GPVIBE.gpvChooseInputLen`, `Cslib.Crypto.GPVIBE.gpvGuessInputLen`: untruncated
  word-stage adversary wrapper and input-length envelopes for `GPVIBE`.
* `Cslib.Crypto.GPVIBE.gpvZeroQueryNoiselessAdv`, `Cslib.Crypto.GPVIBE.gpvSelfExtractAdv`,
  `Cslib.Crypto.GPVIBE.gpvOneQueryNoiselessAdv`: explicit sharpness and refutation witnesses.

## Main results

* `Cslib.Crypto.GPVIBE.gpvIBE_advantage_le_concreteError`: normalized form of
  `gpvIBE_ideal_ind_id_cpa_advantage_le`.
* `Cslib.Crypto.GPVIBE.gpvIBELWEProb_le_of_reduction_closeTo_lweControl`,
  `Cslib.Crypto.GPVIBE.gpvIBE_advantage_le_of_reduction_closeTo_lweControl`: conditional algebraic
  transfer helpers from a `δ`-close finite-control `LWE.Distinguisher` (`#13801`).
* `Cslib.Crypto.GPVIBE.advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.GPVIBE.advantage_gpvWordAdversary_le_of_computesOracleInTimeOn`: query-cap
  compilation bounds for untruncated `GPVWordAdversary.toTyped`.
* `Cslib.Crypto.GPVIBE.succProbability_decryptionErrorGame_w_zero`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_decryptionError_succWithin_w_zero`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_correct_w_zero`: `w = 0` correctness collapse witnesses.
* `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_indistinguishableWithin_n_zero`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_indistinguishableWithin_noiseless`: `kCache` self-query
  collapse and noiseless `η = 0` IBE refutations.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### Normalized Error Surface and Conditional LWE Transfer Helpers (`#13801`) -/

section ConcreteGPVIBE

/-- Concrete IND-ID-CPA error surface combining trapdoor regularity `ε_keyGen`, preimage distance
`ε_pre`, leftover-hash syndrome error `ε_syn`, query budgets `(q₁, q₂)`, and LWE distinguishing
advantage `ε_lwe`. -/
@[expose] noncomputable def gpvIBEConcreteError
    (q₁ q₂ : ℕ) (ε_keyGen ε_pre ε_syn ε_lwe : ℝ≥0) : ℝ≥0 :=
  2 * ε_keyGen +
    2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
    2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
    2 * ((q₁ + 1 : ℕ) : ℝ≥0) * ε_lwe

/-- Normalizes `gpvIBE_ideal_ind_id_cpa_advantage_le` in terms of `gpvIBEConcreteError`. -/
theorem gpvIBE_advantage_le_concreteError {n m w η q₁ q₂ : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η q₁ D adv) := by
  refine (gpvIBE_ideal_ind_id_cpa_advantage_le T D adv hq hkey hpre hsyn).trans_eq ?_
  unfold gpvIBEConcreteError
  push_cast
  ring

private theorem advantage_gpvLWEReal_realGame_le {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (κ : ℕ) {δ : ℝ≥0}
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q_1 D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    Game.advantage
      ((LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q_1 D adv))
      (LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ)) ≤ δ := by
  have heq :
      LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ) =
        (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind fun M =>
          ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0)) := by
    simp only [LWE.realGame, LWE.eval_realExperiment, LWE.publicMatrixLaw,
      LWE.publicMatrix_eq_augmentedMatrix, PMF.monad_bind_eq_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun e _ =>
      PMF.bind_congr_on_support _ _ _ fun A _ => ?_
    simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, LWE.augmentedMatrix, Fin.cons_zero,
      Fin.cons_succ]
  rw [heq]
  exact Game.closeTo_iff_advantage_le.mp
    ((CloseTo.bind_right (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η))
      fun M _ => hclose M).mono (by simp))

private theorem advantage_gpvLWEUniform_randomGame_le {n m w q_1 : ℕ} {ID : Type}
    [DecidableEq ID] (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (κ : ℕ) {δ : ℝ≥0}
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q_1 D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    Game.advantage
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
        (gpvIBELWEAdv q_1 D adv))
      (LWE.randomGame (DLWE κ)) ≤ δ := by
  have heq :
      LWE.randomGame (DLWE κ) =
        (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
          fun M => ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0)) := by
    rw [LWE.randomGame, LWE.eval_randomExperiment, ← LWE.uniformOfFintype_augmentedMatrix]
    simp only [PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
    rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    simp [LWE.augmentedMatrix]
  rw [heq]
  exact Game.closeTo_iff_advantage_le.mp
    ((CloseTo.bind_right (PMF.uniformOfFintype _) fun M _ => hclose M).mono (by simp))

/-- **Conditional algebraic transfer helper (not a self-contained concrete security reduction;
machine realization of `gpvIBELWEAdv` remains tracked in `#13801`):** transfers a finite-control
`LWE.WithinLWEControl` bound on any caller-supplied `δ`-close computable `(m + 1)`-sample
`LWE.Distinguisher` `DLWE` directly to `gpvIBELWEProb η q_1 D adv`. -/
theorem gpvIBELWEProb_le_of_reduction_closeTo_lweControl {n m w η q_1 : ℕ} {ID : Type}
    [DecidableEq ID] (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ))
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.randomGame (DLWE κ))
      (LWE.WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w)) εLWE)
    (κ : ℕ) (B : ControlProfile)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (hB : LWE.WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w) κ B DLWE)
    {δ : ℝ≥0}
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q_1 D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    gpvIBELWEProb η q_1 D adv ≤ εLWE κ B + 2 * δ := by
  unfold gpvIBELWEProb
  have h1 := advantage_gpvLWEReal_realGame_le (η := η) D adv DLWE κ hclose
  have h2 := hLWE κ B DLWE hB
  have h3 := advantage_gpvLWEUniform_randomGame_le D adv DLWE κ hclose
  game_trans
    [LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
      (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ),
     LWE.randomGame (DLWE κ)] using [h1, h2, h3]

/-- **Conditional algebraic transfer helper (not a self-contained concrete security reduction;
machine realization of `gpvIBELWEAdv` remains tracked in `#13801`):** combines
`gpvIBE_advantage_le_concreteError` with `gpvIBELWEProb_le_of_reduction_closeTo_lweControl` for a
caller-supplied `δ`-close finite-control `LWE.Distinguisher` `DLWE`. -/
theorem gpvIBE_advantage_le_of_reduction_closeTo_lweControl {n m w η q₁ q₂ : ℕ}
    {Trapdoor ID : Type} [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ))
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.randomGame (DLWE κ))
      (LWE.WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w)) εLWE)
    (κ : ℕ) (B : ControlProfile) (δ : ℝ≥0)
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (hB : LWE.WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w) κ B DLWE)
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q₁ D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn (εLWE κ B + 2 * δ) := by
  refine (gpvIBE_advantage_le_concreteError T D adv hq hkey hpre hsyn).trans ?_
  have hl := gpvIBELWEProb_le_of_reduction_closeTo_lweControl D adv hLWE κ B DLWE hB hclose
  unfold gpvIBEConcreteError
  gcongr

/-! ### Untruncated Word-Adversary Query-Cap Compilation -/

/-- Framed encoding of `GPVIBEChallenge (List Bool)` into bit lists via `enc_structure`. -/
enc_structure encGPVChallenge : GPVIBEChallenge (List Bool) where
  idStar : encBits, m₀ : encBool, m₁ : encBool, state : encBits

/-- Exact `choose` stage encoded input length (`m * n * w`) over `Cslib.Matrix.encBinary m n w`. -/
@[expose] def gpvChooseInputLen (n m w : ℕ) : ℕ := m * n * w

/-- Exact `guess` stage encoded input length envelope given saved-state length `≤ LO`. -/
@[expose] def gpvGuessInputLen (m w LO : ℕ) : ℕ := 2 * LO + 1 + (m + 1) * w

/-- Word-level two-stage oracle adversary over `Operation := Bool` (`false` = `Extract`,
`true` = `H`) for `GPVIBE`. -/
structure GPVWordAdversary where
  /-- Stage 1: given encoded public matrix `A`, query `Extract`/`H` and output a challenge. -/
  choose : List Bool → FunctionOracleComp Bool (GPVIBEChallenge (List Bool))
  /-- Stage 2: given `(state, serialized ct)`, query `Extract`/`H` and output a bit. -/
  guess : List Bool → List Bool → FunctionOracleComp Bool Bool

/-- Compile a `GPVWordAdversary` without state truncation to a typed
`GPVIBEAdversary n m w (List Bool)` using preimage and digest encoders (`encodePre`, `encodeH`). -/
@[expose] def GPVWordAdversary.toTyped (n m w : ℕ)
    (encodePre : (Fin m → ℤ) → List Bool)
    (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) : GPVIBEAdversary n m w (List Bool) where
  choose A := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (adv.choose (Cslib.Matrix.toBinary A))
  guess st ct := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (adv.guess st (DualRegev.serializeCiphertext ct))

private theorem length_gpvGuessInput_le {m w LO : ℕ} {st : List Bool}
    (ct : DualRegev.Ciphertext m w) (hst : st.length ≤ LO) :
    (encProd encBits encBits (st, DualRegev.serializeCiphertext ct)).length ≤
      gpvGuessInputLen m w LO := by
  dsimp only [gpvGuessInputLen]
  have hlen : (encProd encBits encBits (st, DualRegev.serializeCiphertext ct)).length =
      2 * st.length + 1 + (m + 1) * w := by
    enc_len [DualRegev.length_serializeCiphertext]
  rw [hlen]
  gcongr

private theorem choose_state_length_le_of_computesOracleInTimeOn {n m w : ℕ}
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    {State : Type}
    (O : (q : List Bool ⊕ List Bool) → StateT State PMF (GPVIBEOracleSpec n m w (List Bool) q))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s₀ : State)
    {ch : GPVIBEChallenge (List Bool)} {s₁ : State}
    (hmem : (ch, s₁) ∈
      (ProbOracleComp.runWith O ((adv.toTyped n m w encodePre encodeH).choose A) s₀).support) :
    ch.state.length ≤ stepEnvelope t₁ (gpvChooseInputLen n m w) := by
  dsimp only [GPVWordAdversary.toTyped] at hmem
  rw [ProbOracleComp.runWith_simulate] at hmem
  have hout := hChoose.length_le A (fun q => ProbOracleComp.runWith O (if q.1 then
    encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
  else
    encodePre <$>
      ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2)))
    s₀ s₁ hmem
  have hlenA : (Cslib.Matrix.encBinary m n w A).length ≤ gpvChooseInputLen n m w := by
    dsimp only [Cslib.Matrix.encBinary, Function.Embedding.coeFn_mk, gpvChooseInputLen]
    rw [Cslib.Matrix.length_toBinary]
  have hst : ch.state.length ≤ (encGPVChallenge ch).length := by
    simpa [encBits] using encGPVChallenge_state_length_le ch
  exact hst.trans (hout.trans (le_stepEnvelope t₁ hlenA))

/-- **Query-cap compilation onto `gpvIBE_advantage_le_concreteError` from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap:** uses `hChoose.1.length_le` to
bound the untruncated saved state length `ch.state.length ≤ LO` and compiles `adv.toTyped` onto
`gpvIBEConcreteError` (leaving `noncomputable` `gpvIBELWEProb` on the right-hand side; `#13801`).
-/
theorem advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn
    {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ q₁ q₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => q₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    (hGuess : ∀ st ct,
      (adv.guess st ct).IsQueryBounded (q₂ (encProd encBits encBits (st, ct)).length))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let I₁ := gpvChooseInputLen n m w
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (gpvGuessInputLen m w LO)
    let advT := adv.toTyped n m w encodePre encodeH
    Game.advantage (gpvIBEGame T η advT false) (gpvIBEGame T η advT true) ≤
      gpvIBEConcreteError Q₁ Q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η Q₁ D advT) := by
  intro I₁ Q₁ LO Q₂ advT
  let advTrunc : GPVIBEAdversary n m w (List Bool) :=
    { choose := advT.choose, guess := fun st ct => advT.guess (st.take LO) ct }
  have hstep : ∀ q : Bool × List Bool, ProbOracleComp.IsQueryBounded
      (if q.1 then encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool))
          (Sum.inr q.2)
       else encodePre <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool))
          (Sum.inl q.2)) 1 := fun ⟨isH, _⟩ => by
    cases isH <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)
  have hq : advTrunc.QueryBounded Q₁ Q₂ :=
    ⟨fun A => ProbOracleComp.IsQueryBounded.simulate hstep ((hChoose.2 A).mono
        (le_stepEnvelope q₁ (by simp [Cslib.Matrix.encBinary, I₁, gpvChooseInputLen,
          Cslib.Matrix.length_toBinary]))),
     fun st ct => ProbOracleComp.IsQueryBounded.simulate hstep
        ((hGuess (st.take LO) (DualRegev.serializeCiphertext ct)).mono
          (le_stepEnvelope q₂ (length_gpvGuessInput_le ct (List.length_take_le LO st))))⟩
  have hgame (bit : Bool) : gpvIBEGame T η advT bit = gpvIBEGame T η advTrunc bit := by
    unfold gpvIBEGame gpvIBEGameCore
    refine PMF.bind_congr_on_support _ _ _ fun ⟨A, tr⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨⟨idStar, m₀, m₁, st⟩, st₁⟩ hmem => ?_
    dsimp only [advTrunc]
    rw [List.take_of_length_le
      (choose_state_length_le_of_computesOracleInTimeOn encodePre encodeH adv hChoose.1 _ A _ hmem)]
  have hlwe : gpvIBELWEProb η Q₁ D advT = gpvIBELWEProb η Q₁ D advTrunc := by
    have hadv : gpvIBELWEAdv Q₁ D advT = gpvIBELWEAdv Q₁ D advTrunc := funext fun M => by
      unfold gpvIBELWEAdv gpvIBESimPhase
      refine PMF.bind_congr_on_support _ _ _ fun bit _ => congrArg (PMF.map fun x => x ^^ bit)
        (PMF.bind_congr_on_support _ _ _ fun iStar _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₁⟩ hmem => ?_)
      dsimp only [advTrunc]
      rw [List.take_of_length_le
        (choose_state_length_le_of_computesOracleInTimeOn encodePre encodeH adv hChoose.1 _ _ _
          hmem)]
    simp only [gpvIBELWEProb, hadv]
  rw [hgame false, hgame true, hlwe]
  exact gpvIBE_advantage_le_concreteError T D advTrunc hq hkey hpre hsyn

/-- **Query-cap compilation onto `gpvIBE_advantage_le_concreteError` from native
`ComputesOracleInTimeOn` stage clocks alone:** derives stage query caps via
`ComputesOracleInTimeOn.isQueryBounded` and applies
`advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn` to untruncated `adv.toTyped`.
-/
theorem advantage_gpvWordAdversary_le_of_computesOracleInTimeOn
    {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ t₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    (hGuess : ComputesOracleInTimeOn (encProd encBits encBits) encBool
      (fun p => t₂ (encProd encBits encBits p).length)
      (fun p => adv.guess p.1 p.2))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let I₁ := gpvChooseInputLen n m w
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (gpvGuessInputLen m w Q₁)
    let advT := adv.toTyped n m w encodePre encodeH
    Game.advantage (gpvIBEGame T η advT false) (gpvIBEGame T η advT true) ≤
      gpvIBEConcreteError Q₁ Q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η Q₁ D advT) :=
  advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn T D
    encodePre encodeH adv ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    (fun st ct => hGuess.isQueryBounded (st, ct)) hkey hpre hsyn

end ConcreteGPVIBE

/-! ### Sharpness and Refutation Witnesses -/

section SharpnessAndRefutations

private theorem encodeBit_true_ne_zero {w : ℕ} (hw : 1 ≤ w) :
    LWE.encodeBit w true ≠ 0 := by
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (w - 1) := by positivity
  intro h
  have hval := congrArg ZMod.val h
  simp only [LWE.encodeBit, Bool.toNat_true, Nat.cast_one, one_mul, ZMod.val_zero] at hval
  have hcast : ((2 ^ (w - 1) : ZMod (2 ^ w)).val) = 2 ^ (w - 1) := by
    rw [show (2 ^ (w - 1) : ZMod (2 ^ w)) = ((2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) by push_cast; rfl,
      ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

/-- **Width `w = 0` correctness refutation:** at modulus `2 ^ 0 = 1`, `gpvIBE.decrypt` collapses
every ciphertext to `some false` (`LWE.decode_zero`), so `IBE.decryptionErrorGame` wins with exact
probability `1`. -/
theorem succProbability_decryptionErrorGame_w_zero {n m η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) (id₀ : ID) :
    Game.succProbability
      ((gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true))) = 1 := by
  have heval :
      (gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true)) = PMF.pure true := by
    unfold IBE.decryptionErrorGame gpvIBE
    simp only [pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    simp [DualRegev.decrypt]
  rw [heval]
  simp [Game.succProbability]

/-- Any concrete `Game.SuccWithin` bound strictly below `1` on `decryptionErrorGame` at `w = 0`
is refuted (matching `IBE.succWithin_decryptionErrorGame_of_correct`). -/
theorem not_gpvIBE_decryptionError_succWithin_w_zero {n m η : ℕ} {Trapdoor ID Resource : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) (id₀ : ID)
    {Within : ℕ → Resource →
      (ℕ → _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ 0)) → ProbComp (ID × Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hadmit : Within κ r (fun _ _ => pure (id₀, true))) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (fun A k => (gpvIBE T η H).decryptionErrorGame (A k)) Within ε := by
  intro hsucc
  have h1 := succProbability_decryptionErrorGame_w_zero T H id₀ (η := η)
  exact not_lt_of_ge ((h1.symm.le).trans (hsucc κ r _ hadmit)) hlt

/-- `w = 0` sharpness: `gpvIBE T η H` fails `(gpvIBE T η H).Correct` whenever `w = 0`. -/
theorem not_gpvIBE_correct_w_zero {n m η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) [Nonempty ID] :
    ¬ (gpvIBE T η H).Correct := by
  intro hcorr
  obtain ⟨id₀⟩ := ‹Nonempty ID›
  have h0 : Game.succProbability
      ((gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true))) = 0 :=
    (IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero _).mp hcorr _
  have h1 := succProbability_decryptionErrorGame_w_zero T H id₀ (η := η)
  exact absurd (h0.symm.trans h1) zero_ne_one

/-- Deterministic `0`-query adversary breaking `n = 0, η = 0` `gpvIBEGame` with exact advantage
`1` for any `w ≥ 1`. -/
@[expose] def gpvZeroQueryNoiselessAdv (m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary 0 m w ID where
  choose _ := pure ⟨id₀, false, true, []⟩
  guess _ ct := pure (decide (ct.scalar = LWE.encodeBit w true))

/-- `gpvZeroQueryNoiselessAdv` makes `0` queries in both phases. -/
theorem isQueryBounded_gpvZeroQueryNoiselessAdv (m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvZeroQueryNoiselessAdv m w id₀).QueryBounded 0 0 :=
  ⟨fun _ => .pure _ 0, fun _ _ => .pure _ 0⟩

/-- At dimension `n = 0` and noise `η = 0` (`1 ≤ w`), `gpvZeroQueryNoiselessAdv` achieves exact
advantage `1` in `gpvIBEGame` using `0` queries. -/
theorem advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one {m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor 0 m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w) :
    Game.advantage
      (gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) false)
      (gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) true) = 1 := by
  have heval (bit : Bool) :
      gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) bit = PMF.pure bit := by
    unfold gpvIBEGame gpvIBEGameCore gpvZeroQueryNoiselessAdv
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨A, tr⟩ _ => ?_
    simp only [pmf_norm, ProbOracleComp.runWith_pure, memoize, List.lookup_nil]
    refine PMF.bind_eq_pure_of_forall_mem_support fun uStar _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
    have hx₀0 : x₀ = 0 := by omega
    have hdot : uStar ⬝ᵥ s = 0 := by simp [dotProduct]
    simp only [hx₀0, DualRegev.encryptWithCoins, LWE.encodeBit, hdot, Int.cast_zero, zero_add,
      add_zero, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, zero_mul,
        Bool.toNat_true, Nat.cast_one, one_mul]
      exact congrArg PMF.pure (decide_eq_false (by
        simpa [LWE.encodeBit] using (encodeBit_true_ne_zero hw).symm))
    · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, one_mul, decide_true]
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Concrete `0`-query IND-ID-CPA refutation at `n = 0, η = 0, 1 ≤ w`: no query-bounded
`IndistinguishableWithin` bound can drop strictly below `1`. -/
theorem not_gpvIBE_indistinguishableWithin_n_zero {m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor 0 m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (κ q₁ q₂ : ℕ) (hlt : ε κ (q₁, q₂) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (adv : GPVIBEAdversary 0 m w ID) _ => gpvIBEGame T 0 adv false)
      (fun (adv : GPVIBEAdversary 0 m w ID) _ => gpvIBEGame T 0 adv true)
      (fun _ q adv => adv.QueryBounded q.1 q.2) ε :=
  Game.IndistinguishableWithin.not_of_lt κ (q₁, q₂) (gpvZeroQueryNoiselessAdv m w id₀)
    ⟨fun A => ((isQueryBounded_gpvZeroQueryNoiselessAdv m w id₀).1 A).mono (Nat.zero_le _),
     fun st ct => ((isQueryBounded_gpvZeroQueryNoiselessAdv m w id₀).2 st ct).mono (Nat.zero_le _)⟩
    (by simpa [advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one T id₀ hw] using hlt)

/-- Target-identity `Extract` self-query adversary `(q₁ = 0, q₂ = 1)` exercising the `kCache` log
guard. -/
@[expose] def gpvSelfExtractAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary n m w ID where
  choose _ := pure ⟨id₀, false, true, []⟩
  guess _ _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (Sum.inl id₀)
    return true

/-- Querying `Extract id₀` voids the adversary's challenge output via the `kCache` guard, yielding
exact `0` advantage for all parameters. -/
theorem advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) :
    Game.advantage
      (gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) false)
      (gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) true) = 0 := by
  have heval (bit : Bool) :
      gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, gpvSelfExtractAdv, gpvIBEHandler, memoize,
      Function.comp_def, PMF.map, PMF.bind_const]
  rw [heval false, heval true, Game.advantage_self]

open Classical in
/-- `(1, 0)`-query noiseless IBE adversary querying `H id₀`, forwarding `(u₀; A)` in its saved
state, and checking `∃ s, A *ᵥ s = ct.vector ∧ u₀ ⬝ᵥ s + LWE.encodeBit w true = ct.scalar`. -/
@[expose] noncomputable def gpvOneQueryNoiselessAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary n m w ID where
  choose A := do
    let u₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (Sum.inr id₀)
    return ⟨id₀, false, true,
      Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i))⟩
  guess st ct :=
    let M := Cslib.Matrix.ofBinary (m + 1) n w st
    let A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j => M i.succ j
    let u₀ : Fin n → ZMod (2 ^ w) := fun j => M 0 j
    pure (decide (∃ s : Fin n → ZMod (2 ^ w),
      A *ᵥ s = ct.vector ∧ u₀ ⬝ᵥ s + LWE.encodeBit w true = ct.scalar))

/-- `gpvOneQueryNoiselessAdv` makes `(1, 0)` oracle queries. -/
theorem isQueryBounded_gpvOneQueryNoiselessAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvOneQueryNoiselessAdv n m w id₀).QueryBounded 1 0 :=
  ⟨fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (Sum.inr id₀)).bind fun _ => .pure _ 0,
    fun _ _ => .pure _ 0⟩

/-- Under noiseless encryption `η = 0` (`1 ≤ w`), whenever every trapdoor-generated matrix `A`
has trivial right kernel (`∀ s, A *ᵥ s = 0 → s = 0`), `gpvOneQueryNoiselessAdv` breaks
`gpvIBEGame` with exact advantage `1` in `(1, 0)` queries. -/
theorem advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one {n m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    (hinj : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ s : Fin n → ZMod (2 ^ w), keys.1 *ᵥ s = 0 → s = 0) :
    Game.advantage
      (gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) false)
      (gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) true) = 1 := by
  classical
  have heval (bit : Bool) :
      gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) bit = PMF.pure bit := by
    unfold gpvIBEGame gpvIBEGameCore gpvOneQueryNoiselessAdv
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨A, tr⟩ hkeys => ?_
    simp only [pmf_norm, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, gpvIBEHandler, memoize, List.lookup]
    refine PMF.bind_eq_pure_of_forall_mem_support fun u₀ _ => ?_
    simp only [beq_self_eq_true, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
    have hx0 : x = 0 := funext fun i => Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hx i))
    have hx₀0 : x₀ = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hx₀)
    have hcast0 : DualRegev.castVector w (0 : Fin m → ℤ) = 0 := by
      ext i; simp [DualRegev.castVector]
    have hM : Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i))) =
        _root_.Matrix.of (Fin.cons u₀ fun i => A i) := Cslib.Matrix.ofBinary_toBinary _
    have hdecA : (fun i j => (Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i)))) i.succ j) = A := by
      ext i j; simp [hM]
    have hdecU : (fun j => (Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i)))) 0 j) = u₀ := by
      ext j; simp [hM]
    simp only [hx0, hx₀0, DualRegev.encryptWithCoins, hcast0, Int.cast_zero, add_zero, hdecA,
      hdecU, show (fun j => u₀ j) = u₀ from rfl, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, LWE.encodeBit, Bool.toNat_false, Nat.cast_zero,
        zero_mul, add_zero, Bool.toNat_true, Nat.cast_one, one_mul]
      have hno : ¬ ∃ s' : Fin n → ZMod (2 ^ w),
          A *ᵥ s' = A *ᵥ s ∧ u₀ ⬝ᵥ s' + LWE.encodeBit w true = u₀ ⬝ᵥ s := by
        rintro ⟨s', hvec, hsc⟩
        have hdiff : A *ᵥ (s' - s) = 0 := by
          rw [Matrix.mulVec_sub, hvec, sub_self]
        have hs' : s' = s := sub_eq_zero.mp (hinj ⟨A, tr⟩ hkeys (s' - s) hdiff)
        subst hs'
        exact encodeBit_true_ne_zero hw (by simpa using hsc)
      have hno' : ¬ ∃ s' : Fin n → ZMod (2 ^ w),
          A *ᵥ s' = A *ᵥ s ∧ u₀ ⬝ᵥ s' + 2 ^ (w - 1) = u₀ ⬝ᵥ s := by
        simpa [LWE.encodeBit] using hno
      exact congrArg PMF.pure (decide_eq_false hno')
    · simp only [↓reduceIte, LWE.encodeBit, Bool.toNat_true, Nat.cast_one, one_mul]
      exact congrArg PMF.pure (decide_eq_true ⟨s, rfl, rfl⟩)
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Concrete `(1, 0)`-query refutation under noiseless `η = 0` (`1 ≤ w`) for any full-column-rank
trapdoor generator `T`: no query-bounded `IndistinguishableWithin` bound admitting at least one
stage-1 query (`1 ≤ q₁`) can drop strictly below `1`. -/
theorem not_gpvIBE_indistinguishableWithin_noiseless {n m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    (hinj : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ s : Fin n → ZMod (2 ^ w), keys.1 *ᵥ s = 0 → s = 0)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (κ q₁ q₂ : ℕ) (hq₁ : 1 ≤ q₁) (hlt : ε κ (q₁, q₂) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (adv : GPVIBEAdversary n m w ID) _ => gpvIBEGame T 0 adv false)
      (fun (adv : GPVIBEAdversary n m w ID) _ => gpvIBEGame T 0 adv true)
      (fun _ q adv => adv.QueryBounded q.1 q.2) ε :=
  Game.IndistinguishableWithin.not_of_lt κ (q₁, q₂) (gpvOneQueryNoiselessAdv n m w id₀)
    ⟨fun A => ((isQueryBounded_gpvOneQueryNoiselessAdv n m w id₀).1 A).mono hq₁,
     fun st ct => ((isQueryBounded_gpvOneQueryNoiselessAdv n m w id₀).2 st ct).mono (Nat.zero_le _)⟩
    (by simpa [advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one T id₀ hw hinj] using hlt)

end SharpnessAndRefutations

end Cslib.Crypto.GPVIBE
