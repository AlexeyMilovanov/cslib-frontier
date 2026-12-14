/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.CorruptSender
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.HonestSender
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.GameHop

/-!
# CRS-Hybrid 1-out-of-2 Oblivious Transfer: Fair-Coin (`sampleExp`) Protocol and Concrete DDH Bounds

This module assembles the honest-run completeness and abort correctness for both the ideal-sampling
protocol `pvwOTProtocolIdeal` and the fair-coin (`PrimeOrderGroupFamily.sampleExp`) sanitized
protocol `pvwOTProtocol`, the statistical switching bridge (`advantage_pvwOTProtocol_ideal_le`),
exact `0`-error simulation for `pvwOTProtocolIdeal` under a corrupted sender, and concrete
DDH-advantage bounds (`DDHAdv + q⁻¹`) for both `pvwOTProtocolIdeal` and `pvwOTProtocol` — for a
shifted-key variant of the dual-mode DDH cryptosystem of [PeikertVaikuntanathanWaters2008]
(Sections 3–5; locator not verified) against `fot Bool` with simulators `pvwOTSimIdeal` and
`pvwOTSim` and the dummy adversary across all four static corruption sets in the
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model
(`CslibFrontier.Crypto.Protocols.UC.Execution`, #8377 / #5293). Strict-PPT (`IsPPT`)
certificates and asymptotic `Computational.EmulatesOn` composition are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Certificates.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean`.

## Model and scope

* **Not Canetti (2020) ITM UC:** All bounds hold in Frontier's static-corruption, pull-based,
  single-session local `fcrs`-hybrid port model for every environment (no call bound is assumed).
* **Concrete advantage reduction (no `IsPPT` hypothesis; `IsPPT` certificates are in downstream
  modules):**
  Because `PrimeOrderGroupFamily.DDH` requires a uniform strict-PPT witness
  `DDHDistinguisher.IsPPT`, whereas `UC.EmulatesWithin` / `UC.RealizesWithin` / `UC.Realizes`
  quantify over computationally unbounded environments, the unified four-corruption theorems here
  state concrete advantage inequalities directly against `pvwDDHDistinguisher` /
  `pvwDDHDistinguisherSampled` (in the same concrete reduction style as `CRSCommitment.Security`'s
  `advantage_crsCommit_dummy_le`). No `DDHDistinguisher.IsPPT` hypothesis is assumed; strict-PPT
  certificates for `pvwOTSim` and `pvwDDHDistinguisherSampled` and asymptotic
  `Computational.EmulatesOn` composition are proved in `Certificates.lean` and `Realize.lean`
  (#8377 / #5293). Exact `0`-error simulation for `pvwOTProtocolIdeal` holds unconditionally even
  for unbounded environments whenever `0 ∈ C` (`C = {0}` or `C = {0, 1}`).
  Alongside `pvwOTProtocolIdeal`, the fair-coin (`PrimeOrderGroupFamily.sampleExp`) sanitized
  protocol `pvwOTProtocol` satisfies exact probability-1 completeness and abort correctness, and
  `advantage_pvwOTProtocol_ideal_le` bounds its distinguishing distance from `pvwOTProtocolIdeal`
  by `(2 + (if 1 ∈ C then 0 else 1) + (if 0 ∈ C then 0 else 4)) / 2 ^ κ` (`7 / 2 ^ κ`, `3 / 2 ^ κ`,
  `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`).
* **Authenticated channels and validation:** Honest-party messages on `1 → 0` (`deliverPK`) and
  `0 → 1` (`deliverCT`) are delivered authentically. Corrupted-receiver keys are validated with
  `DecodablePrimeOrderGroupFamily.isElem` on both coordinates; honest receiver `1` applies total
  word decryption without validating sender ciphertexts and never aborts on malformed words.
* **Explicit abort:** `PVWNetQ.abort` mirrors `fot`'s explicit `OTBackdoor.abort` / `.aborted`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestPVWOTEnv`: canonical 7-step honest-execution environment.
* `Cslib.Crypto.Protocols.UC.abortPVWOTEnv`: canonical abort-execution environment.
* `Cslib.Crypto.Protocols.UC.pvwBothHonestMachineSampled`: fair-coin (`sampleExp`), clamped
  both-honest machine (`C = ∅`).
* `Cslib.Crypto.Protocols.UC.pvwDDHDistinguisherSampled`: fair-coin (`sampleExp`) explicit DDH
  distinguisher for the honest-sender reduction (`0 ∉ C`).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete_ideal`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete`: honest-run completeness with
  probability `1` for both `pvwOTProtocolIdeal` and the fair-coin (`sampleExp`) sanitized protocol
  `pvwOTProtocol` for every `msgs : OTMessages Bool`, `b : Bool`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete_ideal`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete`: on the canonical abort schedule
  `abortPVWOTEnv` (`send`, `choose`, `abort`, `query`, `C = ∅`, honest receiver), `PVWNetQ.abort`
  delivers `some .aborted` with probability `1` for both `pvwOTProtocolIdeal` and `pvwOTProtocol`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: statistical switching bound
  (re-exported from `Sampling.lean`) between `pvwOTProtocol` and `pvwOTProtocolIdeal`, equal to
  `7 / 2 ^ κ` (`∅`), `3 / 2 ^ κ` (`{0}`), `6 / 2 ^ κ` (`{1}`), or `2 / 2 ^ κ` (`{0, 1}`).
* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_dummy_sampled_le_ideal`: unified 4-corruption concrete
  bound for `pvwOTProtocolIdeal` against `dummyAdversary` under any auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_dummy_sampled_le`: unified 4-corruption concrete
  advantage bound for the fair-coin (`sampleExp`) protocol `pvwOTProtocol` and simulator `pvwOTSim`
  against `dummyAdversary` under `pvwDDHDistinguisherSampled`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Honest completeness and abort correctness -/

/-- Canonical 7-step honest-execution environment (`C = ∅`) for `pvwOTProtocolIdeal` and
`pvwOTProtocol`: sender `0` submits `msgs`, receiver `1` submits `b`, the dummy adversary relays
`pk` and `ct`, and receiver `1` checks that its output is `some (.delivered (msgs.select b))`. -/
@[expose] def honestPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let rpk ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .readPK)))
  match rpk with
  | .inr (.inl (.pk (some pk))) =>
    let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl (.deliverPK pk))))
    let rct ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .readCT)))
    match rct with
    | .inr (.inl (.ct (some ct))) =>
      let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl (.deliverCT ct))))
      let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
      return decide (out = some (.delivered (msgs.select b)))
    | _ => return false
  | _ => return false

/-- Canonical abort environment (`C = ∅`) for `pvwOTProtocolIdeal` and `pvwOTProtocol`: sender `0`
submits `msgs`, receiver `1` submits `b`, the adversary aborts, and receiver `1` checks for
`some .aborted`. -/
@[expose] def abortPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .abort)))
  let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
  return decide (out = some .aborted)

private theorem runFrom_fixedCRS_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (msgs : OTMessages Bool) (b : Bool) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachine F desc crs ∅).run (honestPVWOTEnv msgs b 0 [])).eval = PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  let M := pvwFixedCRSMachine F desc crs ∅
  change Machine.closeEval (M.link (honestPVWOTEnv msgs b 0 [])) = _
  simp only [Machine.link, honestPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, M, pvwFixedCRSMachine, pvwSampleEncPair, Finset.notMem_empty, h10,
    ↓reduceIte, StateT.run, pure_bind, bind_assoc, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_pure, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, Option.map_some, beq_self_eq_true, Bool.or_true, PMF.map_bind,
    PMF.pure_map]
  have hconst : ∀ r s₀ t₀ s₁ t₁ : ℕ,
      PMF.pure (decide (some (OTOutput.delivered (pvwDecrypt F.toPrimeOrderGroupFamily desc b r
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r) s₀ t₀ s₁ t₁ msgs))) =
        some (.delivered (msgs.select b)))) = PMF.pure true := fun r s₀ t₀ s₁ t₁ => by
    rw [pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) b r s₀ t₀ s₁ t₁ msgs,
      decide_eq_true rfl]
  simp only [hconst, PMF.bind_const]

private theorem runFrom_fixedCRSSampled_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (κ : ℕ) (msgs : OTMessages Bool) (b : Bool) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachineSampled F desc crs κ ∅).run (honestPVWOTEnv msgs b 0 [])).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  change Machine.closeEval ((pvwFixedCRSMachineSampled F desc
    (crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) κ ∅).link
    (honestPVWOTEnv msgs b 0 [])) = _
  uc_norm [Machine.link, honestPVWOTEnv, pvwFixedCRSMachineSampled, pvwStep, Finset.notMem_empty,
    h10, ↓reduceIte, StateT.run, sanitizePVWState, clampCRS_crsOfExponents, Option.map_none,
    Option.map_some, pvwClampRecvMsg_idem, pvwClampSendMsg_idem, beq_self_eq_true, Bool.or_true,
    Nat.mod_mod]
  have hconst : ∀ r s₀ t₀ s₁ t₁ : ℕ,
      let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
      let pk := pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
      let ct := pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs pk s₀ t₀ s₁ t₁ msgs)
      PMF.pure (decide (some (OTOutput.delivered
        (pvwDecrypt F.toPrimeOrderGroupFamily desc b (r % F.order desc) ct)) =
        some (.delivered (msgs.select b)))) = PMF.pure true := fun r s₀ t₀ s₁ t₁ => by
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    have hpk := pvwClampRecvMsg_choosePK_ofExponents F.toPrimeOrderGroupFamily desc α y (α * y) b
      (r % F.order desc)
    have hct : pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
          s₀ t₀ s₁ t₁ msgs) =
        pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
          s₀ t₀ s₁ t₁ msgs := by
      rw [pvwChoosePK_crsOfExponents]
      cases b <;>
        exact pvwClampSendMsg_encryptPair_encode F.toPrimeOrderGroupFamily desc α y (α * y) _ _
          s₀ t₀ s₁ t₁ msgs
    dsimp only
    rw [hpk, hct, pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) b
      (r % F.order desc) s₀ t₀ s₁ t₁ msgs, decide_eq_true rfl]
  simp only [hconst, PMF.bind_const]

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): honest-run
completeness of `pvwOTProtocolIdeal` in the static-corruption, pull-based `fcrs`-hybrid port model
with exact uniform exponent sampling (#8377 / #5293). With `C = ∅` and the dummy adversary relaying
`pk` and `ct`, honest receiver `1` recovers `some (.delivered (msgs.select b))` with probability
`1` for every `msgs`, `b`, `κ`, and `z`. -/
theorem eval_exec_pvwOT_honest_complete_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval]
  simp only [PMF.bind_bind, PMF.pure_bind]
  have h : ∀ α y : ZMod (F.order (d κ)),
      ((pvwFixedCRSMachine F (d κ)
        (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) ∅).run
          (honestPVWOTEnv msgs b κ z)).eval = PMF.pure true :=
    fun α y => runFrom_fixedCRS_honest F (d κ) α y msgs b
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result): honest-run completeness of the fair-coin (`sampleExp`)
sanitized protocol `pvwOTProtocol` in the static-corruption, pull-based `fcrs`-hybrid port model
(#8377 / #5293). With `C = ∅` and the dummy adversary relaying `pk` and `ct`, honest receiver `1`
recovers `some (.delivered (msgs.select b))` with exact probability `1` for every `msgs`, `b`, `κ`,
and `z`. -/
theorem eval_exec_pvwOT_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs ∈ (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.support,
      ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).run (honestPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := fun crs hcrs => by
    obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS F.toPrimeOrderGroupFamily d κ hcrs
    exact runFrom_fixedCRSSampled_honest F (d κ) α y κ msgs b
  rw [Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) h, PMF.bind_const]

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): explicit abort
correctness of `pvwOTProtocolIdeal` in the static-corruption, pull-based `fcrs`-hybrid port model
with exact uniform exponent sampling (#8377 / #5293). Running `abortPVWOTEnv` (`send`, `choose`,
`abort`, `query`, `C = ∅`, honest receiver) yields `some .aborted` with probability `1`. -/
theorem eval_exec_pvwOT_abort_complete_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS]
  have h : ∀ crs : CRSTriple,
      ((pvwFixedCRSMachine F (d κ) crs ∅).run (abortPVWOTEnv msgs b κ z)).eval = PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachine F (d κ) crs ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    simp only [Machine.link, abortPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, pvwFixedCRSMachine, Finset.notMem_empty, h10, ↓reduceIte, StateT.run,
      pure_bind, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
      Machine.closeEval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, eq_self, decide_true, PMF.bind_const]
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result): explicit abort correctness of the fair-coin
(`sampleExp`) sanitized protocol `pvwOTProtocol` in the static-corruption, pull-based `fcrs`-hybrid
port model (#8377 / #5293). Running `abortPVWOTEnv` (`send`, `choose`, `abort`, `query`, `C = ∅`,
honest receiver) yields `some .aborted` with exact probability `1`. -/
theorem eval_exec_pvwOT_abort_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs : CRSTriple,
      ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).run (abortPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    uc_norm [Machine.link, abortPVWOTEnv, pvwFixedCRSMachineSampled, pvwStep, Finset.notMem_empty,
      h10, ↓reduceIte, StateT.run, sanitizePVWState, Option.map_none, eq_self, decide_true,
      PMF.bind_const]
  simp only [h, PMF.bind_const]

/-! ### Unified four-corruption concrete advantage bounds -/

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): unified
four-corruption concrete distinguishing advantage bound for `pvwOTProtocolIdeal` against `fot Bool`
with the single straight-line simulator `pvwOTSimIdeal` for the dummy adversary under any
auxiliary-input sampler `draw`, in the static-corruption, pull-based single-session local
`fcrs`-hybrid port model for every environment `Z` (no call bound is assumed), with authenticated
honest channels, `DecodablePrimeOrderGroupFamily.isElem` validation on adversarial keys, explicit
abort, and exact uniform exponent sampling (`pvwUnifExp`). The bound is `0` if `0 ∈ C` (`{0}`,
`{0, 1}`), otherwise the DDH advantage of `pvwDDHDistinguisher F C Z draw` plus `(F.order (d κ))⁻¹`
(`∅`, `{1}`). No `DDHDistinguisher.IsPPT` hypothesis is assumed, and the efficiency witness of the
reduction is not proved here; the fair-coin (`PrimeOrderGroupFamily.sampleExp`) upgrade is
established in `advantage_pvwOT_dummy_sampled_le`, and the strict-PPT certificates and asymptotic
`Computational.EmulatesOn` composition are proved in `Certificates.lean` and `Realize.lean`
(#8377 / #5293). -/
theorem advantage_pvwOT_dummy_sampled_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C : Finset (Fin 2)) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then 0
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C Z draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C Z draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    have heq : ((draw κ).eval.bind fun z =>
          (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) =
        ((draw κ).eval.bind fun z =>
          (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) :=
      congrArg _ (funext fun z => eval_exec_pvwOT_corruptSender_ideal F d h0 Z κ z)
    rw [heq, Game.advantage_self]
  · simp only [h0, ↓reduceIte]
    exact advantage_pvwOT_honestSender_ideal F d h0 Z draw κ

/-! ### Fair-coin (`sampleExp`) both-honest machine, sampled distinguisher, and unified bound -/

/-- Fair-coin (`sampleExp`), clamped version of `pvwBothHonestMachine` for `C = ∅` with fixed `crs`
and pre-fixed receiver key `pk₀` (#8377 / #5293). -/
@[expose] noncomputable def pvwBothHonestMachineSampled (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg) (dummy : Bool) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWBothHonestState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b =>
          if st.recvBit.isNone then pure (none, { st with recvBit := some b })
          else pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if st.recvBit.isSome then
        some (pvwClampRecvMsg (F.elemLenBound desc) pk₀) else none))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      let B := F.elemLenBound desc
      match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        if st.recvBit.isSome && (pk == pvwClampRecvMsg B pk₀) then do
          let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPairSampled F desc κ (clampCRS B crs) (pvwClampRecvMsg B pk₀) payload)
          pure (.inr (.inl .ack), { st with senderCT := some (pvwClampSendMsg B ct) })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st =>
      pure (.inr (.inl (.ct (st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc))))), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      match st.recvOut, st.senderMsgs, st.recvBit with
      | none, some msgs, some b =>
        if st.senderCT == some ct then
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
        else pure (.inr (.inl .ack), st)
      | _, _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl _))), st => pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))), st =>
      pure (.inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs))), st)

/-- Fair-coin (`sampleExp`) explicit DDH distinguisher for the honest-sender reduction (`0 ∉ C`):
embeds `(h, u, v)` as the CRS in `pvwFixedCRSMachineSampled` when `1 ∈ C` (`C = {1}`), or draws
fresh `y ← F.sampleExp κ desc` for `crs = (h, y • g, y • h)` and embeds `(a, b)` as `pk₀` in
`pvwBothHonestMachineSampled ... false` when `1 ∉ C` (`C = ∅`). -/
@[expose] noncomputable def pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  if (1 : Fin 2) ∈ C then
    fun κ desc h u v => do
      let z ← draw κ
      let crs : CRSTriple := { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v }
      (pvwFixedCRSMachineSampled F desc crs κ C).run (Z κ z)
  else
    fun κ desc h a b => do
      let y ← F.toPrimeOrderGroupFamily.sampleExp κ desc
      let z ← draw κ
      let wg := F.encode desc (F.generator desc)
      let wh := F.encode desc h
      let crs : CRSTriple := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }
      let pk₀ : PVWRecvMsg := { a := F.encode desc a, b := F.encode desc b }
      (pvwBothHonestMachineSampled F.toPrimeOrderGroupFamily desc crs κ pk₀ false).run (Z κ z)

private noncomputable def pvwBothHonestBudget (κ : ℕ) (st : PVWBothHonestState) : ℝ≥0∞ :=
  (((if st.senderCT.isNone then (4 : ℝ≥0) else 0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private theorem closeTo_pvwBothHonest_deliverPK {β : Type} (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (κ : ℕ)
    (dummy : Bool) (pk : PVWRecvMsg) (st : PVWBothHonestState)
    (hst : ∀ ct, st.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWBothHonestState → PMF β}
    (hk : ∀ r s₁ s₂,
      s₁ = s₂ ∧ (∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct) →
      CloseTo (k₁ (r, s₁)) (k₂ (r, s₂)) (pvwBothHonestBudget κ s₁)) :
    let crs := crsOfExponents F desc α y z
    let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    CloseTo
      ((Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₁)
      ((Machine.closeEval
        (((pvwBothHonestMachine F desc crs pk₀ dummy).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₂)
      (pvwBothHonestBudget κ st) := by
  let crs := crsOfExponents F desc α y z
  let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  rcases hsm : st.senderMsgs with _ | msgs <;> rcases hct : st.senderCT with _ | ct
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩
  · have hcrs := clampCRS_crsOfExponents F desc α y z
    have hpk := pvwClampRecvMsg_encode F desc A B
    have hst0 : ∀ c, st.senderCT = some c → pvwClampSendMsg (F.elemLenBound desc) c = c :=
      fun _ hc => by rw [hct] at hc; cases hc
    by_cases hcond : (st.recvBit.isSome && (pk == pk₀)) = true
    · obtain ⟨hrb, hpkEq⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct, hcrs, hpk,
        hrb, hpkEq, pk₀, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      have h4 : pvwBothHonestBudget κ st = (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + 0 := by
        simp [pvwBothHonestBudget, hct]
      rw [h4]
      exact closeTo_pvwSampleEncPairSampled F desc κ ⟨α, y, z, rfl⟩ A B
        (if dummy then ⟨false, false⟩ else msgs) (ε := (0 : ℝ≥0∞))
        (fun c => k₁ (.inr (.inl .ack),
          { senderMsgs := some msgs, senderCT := some c, recvBit := st.recvBit,
            recvOut := st.recvOut }))
        (fun c => k₂ (.inr (.inl .ack),
          { senderMsgs := some msgs, senderCT := some c, recvBit := st.recvBit,
            recvOut := st.recvOut }))
        fun c hc => (hk _ _ _ ⟨rfl, fun c' hc' => by cases hc'; exact hc⟩).mono
          (by simp [pvwBothHonestBudget])
    · have hcondF : (st.recvBit.isSome && (pk == pk₀)) = false := Bool.eq_false_iff.mpr hcond
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct, hpk, pk₀,
        hcondF, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst0⟩
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩

private theorem closeTo_pvwBothHonest_inl {β : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg) (dummy : Bool) (i : Fin 2)
    (x : OTInput Bool) (st : PVWBothHonestState)
    (hst : ∀ ct, st.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    {k₁ k₂ : Option (OTOutput Bool) × PVWBothHonestState → PMF β}
    (hk : ∀ r s₁ s₂,
      s₁ = s₂ ∧ (∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct) →
      CloseTo (k₁ (r, s₁)) (k₂ (r, s₂)) (pvwBothHonestBudget κ s₁)) :
    CloseTo
      ((Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).handle (.inl (i, x))).run
          st)).bind k₁)
      ((Machine.closeEval
        (((pvwBothHonestMachine F desc crs pk₀ dummy).handle (.inl (i, x))).run st)).bind k₂)
      (pvwBothHonestBudget κ st) := by
  by_cases hi : i = 0
  · subst hi
    simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, ↓reduceIte]
    cases x <;> cases st.senderMsgs <;> simp only [Machine.closeEval_pure, PMF.pure_bind] <;>
      exact hk _ _ _ ⟨rfl, fun c hc => hst c hc⟩
  · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hi, ↓reduceIte]
    cases x
    · simp only [Machine.closeEval_pure, PMF.pure_bind]; exact hk _ _ _ ⟨rfl, hst⟩
    · by_cases hrb : st.recvBit.isNone <;>
        simp only [hrb, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure,
          PMF.pure_bind] <;> exact hk _ _ _ ⟨rfl, hst⟩
    · simp only [Machine.closeEval_pure, PMF.pure_bind]; exact hk _ _ _ ⟨rfl, hst⟩

/-- On canonical CRS and public key encodings, `pvwBothHonestMachineSampled` and
`pvwBothHonestMachine` are within statistical distance `4 / 2 ^ κ` for any client program type `β`
(#8377 / #5293). -/
private theorem closeTo_eval_run_pvwBothHonestMachineSampled {β : Type} (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (κ : ℕ)
    (dummy : Bool) (prog : ProbOracleComp PVWExecSpec β) :
    let crs := crsOfExponents F desc α y z
    let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    CloseTo ((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).run prog).eval
      ((pvwBothHonestMachine F desc crs pk₀ dummy).run prog).eval
      (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let crs := crsOfExponents F desc α y z
  let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  have h4 : (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) = pvwBothHonestBudget κ {} := by
    simp [pvwBothHonestBudget]
  rw [h4]
  refine Machine.closeTo_eval_run (pvwBothHonestMachineSampled F desc crs κ pk₀ dummy)
    (pvwBothHonestMachine F desc crs pk₀ dummy)
    (fun s₁ s₂ => s₁ = s₂ ∧
      ∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    (pvwBothHonestBudget κ) (pvwBothHonestBudget κ {}) prog ?_ ?_
  · intro k₁ k₂ hk
    dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine] at k₁ k₂ hk ⊢
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact hk {} {} ⟨rfl, fun _ h => by cases h⟩
  · intro q s₁ st k₁ k₂ ⟨hEq, hst⟩ hk
    dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine] at s₁ st k₁ k₂ hEq hst hk
    subst s₁
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
    · exact closeTo_pvwBothHonest_inl F desc crs κ pk₀ dummy i x st hst hk
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
        Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, pk₀,
        pvwClampRecvMsg_encode, Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · exact closeTo_pvwBothHonest_deliverPK F desc α y z A B κ dummy pk st hst hk
    · have hmap : st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc)) = st.senderCT := by
        cases hct : st.senderCT with
        | none => rfl
        | some c => exact congrArg some (hst c hct)
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hmap,
        Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · obtain ⟨sm, sct, rb, ro⟩ := st
      cases ro <;> cases sm <;> cases rb <;>
        simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
          Machine.closeEval_pure, PMF.pure_bind]
      all_goals try (split_ifs <;> simp only [Machine.closeEval_pure, PMF.pure_bind])
      all_goals exact hk _ _ _ ⟨rfl, hst⟩
    · obtain ⟨sm, sct, rb, ro⟩ := st
      cases ro <;>
        simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
          Machine.closeEval_pure, PMF.pure_bind] <;>
        exact hk _ _ _ ⟨rfl, hst⟩
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
        Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, crs,
        clampCRS_crsOfExponents, Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩

private theorem closeTo_pvwDDHDistinguisherSampled_pt (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) (α b c : ZMod (F.order (d κ))) :
    let g := F.generator (d κ)
    CloseTo
      (pvwDDHDistinguisherSampled F C Z draw κ (d κ) (α • g) (b • g) (c • g)).eval
      (pvwDDHDistinguisher F C Z draw κ (d κ) (α • g) (b • g) (c • g)).eval
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [pvwDDHDistinguisherSampled, pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind]
    refine (CloseTo.bind_right (draw κ).eval fun z _ =>
      closeTo_eval_run_pvwFixedCRSMachineSampled F (d κ) α b c κ C (Z κ z)).mono ?_
    simp [h0, h1]
  · let Fp := F.toPrimeOrderGroupFamily
    have hL : (pvwDDHDistinguisherSampled F C Z draw κ (d κ) (α • F.generator (d κ))
          (b • F.generator (d κ)) (c • F.generator (d κ))).eval =
        ((Fp.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ)))).bind fun y =>
          (draw κ).eval.bind fun z =>
            ((pvwBothHonestMachineSampled Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y)) κ
              { a := F.encode (d κ) (b • F.generator (d κ)),
                b := F.encode (d κ) (c • F.generator (d κ)) } false).run (Z κ z)).eval := by
      simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ProbComp.eval_bind, PMF.bind_map,
        Function.comp_def, F.smul_encode, smul_smul, crsOfExponents, Fp]
      refine congrArg _ (funext fun y => ?_)
      rw [mul_comm (y : ZMod (F.order (d κ))) α]
    have hR : (pvwDDHDistinguisher F C Z draw κ (d κ) (α • F.generator (d κ))
          (b • F.generator (d κ)) (c • F.generator (d κ))).eval =
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun y =>
          (draw κ).eval.bind fun z =>
            ((pvwBothHonestMachine Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y))
              { a := F.encode (d κ) (b • F.generator (d κ)),
                b := F.encode (d κ) (c • F.generator (d κ)) } false).run (Z κ z)).eval := by
      simp only [pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind, bind_eval_pvwUnifExp,
        F.smul_encode, ZMod.natCast_zmod_val, smul_smul, crsOfExponents, Fp]
      refine congrArg _ (funext fun y => ?_)
      rw [mul_comm y α]
    rw [hL, hR]
    simp only [h1, ↓reduceIte]
    have h5 : (((5 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
        (1 / 2 ^ κ : ℝ≥0) + (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← add_div]; congr 1; norm_num
    rw [h5]
    exact (Fp.closeTo_uniform_sampleExp κ (d κ)).symm.bind fun y _ =>
      CloseTo.bind_right (draw κ).eval fun z _ =>
        closeTo_eval_run_pvwBothHonestMachineSampled Fp (d κ) α y (α * y)
          (b • F.generator (d κ)) (c • F.generator (d κ)) κ false (Z κ z)

private theorem closeTo_ddhReal_pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    CloseTo
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment]
  peel_binds
  exact closeTo_pvwDDHDistinguisherSampled_pt F d h0 Z draw κ _ _ _

private theorem closeTo_ddhRandom_pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    CloseTo
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure, eval_ddhRandomExperiment]
  peel_binds
  exact closeTo_pvwDDHDistinguisherSampled_pt F d h0 Z draw κ _ _ _

private theorem ddh_adv_pvwDDHDistinguisher_le_sampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ) ≤
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ) +
    (if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ := by
  have hreal := Game.closeTo_iff_advantage_le.mp
    (closeTo_ddhReal_pvwDDHDistinguisherSampled F d h0 Z draw κ).symm
  have hrand := Game.closeTo_iff_advantage_le.mp
    (closeTo_ddhRandom_pvwDDHDistinguisherSampled F d h0 Z draw κ)
  game_trans using [hreal, le_rfl, hrand]
  rw [add_right_comm, add_comm ((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ + _)]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, ← add_div] <;> norm_num

private theorem advantage_pvwOT_corruptSender_only_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      (6 : ℝ≥0) / 2 ^ κ := by
  have hp : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) ≤
      (3 : ℝ≥0) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (advantage_pvwOTProtocol_ideal_le F d C Z κ z).trans_eq (by simp [h0, h1]; norm_num)
  have hid := advantage_pvwOT_dummy_sampled_le_ideal F d C Z draw κ
  simp only [h0, ↓reduceIte] at hid
  have hs : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      (3 : ℝ≥0) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (Game.closeTo_iff_advantage_le.mp
        (closeTo_eval_exec_pvwOTSim_ideal F d C Z κ z).symm).trans_eq (by simp [h0, h1]; norm_num)
  game_trans using [hp, hid, hs]

private theorem advantage_pvwOT_honestSender_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ +
      (25 : ℝ≥0) / 2 ^ κ := by
  have hp : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) ≤
      (if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (advantage_pvwOTProtocol_ideal_le F d C Z κ z).trans_eq (by
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1] <;> norm_num)
  have hs : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (Game.closeTo_iff_advantage_le.mp
        (closeTo_eval_exec_pvwOTSim_ideal F d C Z κ z).symm).trans_eq (by
          by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1] <;> norm_num)
  have hid := advantage_pvwOT_dummy_sampled_le_ideal F d C Z draw κ
  simp only [h0, ↓reduceIte] at hid
  have hddh := ddh_adv_pvwDDHDistinguisher_le_sampled F d h0 Z draw κ
  have hslack : (if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ +
      ((if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ +
        (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ) ≤ (25 : ℝ≥0) / 2 ^ κ := by
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, ← add_div]
    · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · norm_num
  game_trans using [hp, hid.trans (add_le_add hddh le_rfl), hs]
  calc _ = Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ +
      ((if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ +
        ((if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ +
          (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ)) := by ring
    _ ≤ _ := add_le_add le_rfl hslack

/-- Unified four-corruption concrete distinguishing advantage bound for the fair-coin (`sampleExp`)
sanitized protocol `pvwOTProtocol` against `fot Bool` with simulator `pvwOTSim` for the dummy
adversary under any auxiliary-input sampler `draw` (#8377 / #5293). The bound is `0` on
`C = {0, 1}`, `6 / 2 ^ κ` on `C = {0}`, and `ddhAdv(pvwDDHDistinguisherSampled) + q⁻¹ + 25 / 2 ^ κ`
whenever `0 ∉ C` (`21 / 2 ^ κ ≤ 25 / 2 ^ κ` on `C = {1}`, `25 / 2 ^ κ` on `C = ∅`). -/
theorem advantage_pvwOT_dummy_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C : Finset (Fin 2)) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (6 : ℝ≥0) / 2 ^ κ
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C Z draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C Z draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ +
        (25 : ℝ≥0) / 2 ^ κ := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte]
      have heq : ((draw κ).eval.bind fun z =>
            (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval) =
          ((draw κ).eval.bind fun z =>
            (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) :=
        congrArg _ (funext fun z => eval_exec_pvwOT_corruptBoth F d h0 h1 Z κ z)
      rw [heq, Game.advantage_self]
    · simp only [h0, h1, ↓reduceIte]
      exact advantage_pvwOT_corruptSender_only_sampled_le F d h0 h1 Z draw κ
  · simp only [h0, ↓reduceIte]
    exact advantage_pvwOT_honestSender_sampled_le F d h0 Z draw κ

end Cslib.Crypto.Protocols.UC
