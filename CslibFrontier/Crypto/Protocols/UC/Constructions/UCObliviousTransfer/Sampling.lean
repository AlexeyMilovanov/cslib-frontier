/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Sampling Bridge between Fair-Coin (`sampleExp`) and Ideal-Sampling PVW08 OT Protocol

Connects the fair-coin (`PrimeOrderGroupFamily.sampleExp`), state-sanitized protocol
`pvwOTProtocol`, simulator `pvwOTSim`, and fixed-CRS machine `pvwFixedCRSMachineSampled` — for a
shifted-key variant of [PeikertVaikuntanathanWaters2008] (Sections 3–5; locator not verified) — to
their exact-sampling counterparts `pvwOTProtocolIdeal`, `pvwOTSimIdeal`, and `pvwFixedCRSMachine`
(`pvwUnifExp`) in the static-corruption, pull-based, single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293). The sanitized `sampleExp`
protocol is built so that strict-PPT (`IsPPT`) certificates can be proved; no `IsPPT` statement or
computational emulation theorem is proved in this module.

## Key mechanism

1. **Fixed-CRS reduction (`eval_exec_pvwOTProtocol_eq_fixedCRS`)**: pulls the `pvwCRS` draw out of
   `corruptRouter C (pvwOTProtocol F d κ C)` into a single run of `pvwFixedCRSMachineSampled`.
2. **Corrupt-both exact identity (`eval_exec_pvwOT_corruptBoth`)**: when `0 ∈ C ∧ 1 ∈ C`,
   `pvwOTProtocol` with `dummyAdversary` matches `fot Bool` with `pvwOTSim` identically.
3. **One-pass closeness (`Machine.closeTo_eval_run`)**: pairs both `pvwFixedCRSMachineSampled`
   and `pvwOTSim` against their exact-sampling counterparts via canonical invariants and remaining
   draw budgets (`1 / 2 ^ κ` per key coordinate, `4 / 2 ^ κ` via `closeTo_pvwSampleEncPairSampled`),
   composes with `CloseTo.iid` on the initial CRS draw for any result type `α`, and derives the
   `Game.advantage` bounds via `Game.closeTo_iff_advantage_le`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: fixed-CRS reduction for the
  fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` over any client program type `α`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_run_pvwFixedCRSMachineSampled`: arbitrary-type
  `CloseTo` distance bound between `pvwFixedCRSMachineSampled` and `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTProtocol_ideal`: arbitrary-type `CloseTo`
  distance bound between `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: `Game.advantage` bound between
  `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_corruptBoth`: exact execution identity between
  `pvwOTProtocol` (`dummyAdversary`) and `fot Bool` (`pvwOTSim`) when `0 ∈ C ∧ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.closeTo_pvwSampleEncPairSampled`: `4 / 2 ^ κ` closeness bridge
  between `pvwSampleEncPairSampled` and `pvwSampleEncPair`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTSim_ideal`: `CloseTo` distance bound between
  `pvwOTSim` and `pvwOTSimIdeal` against `fot Bool`.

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

open Cslib.Crypto Probability PVWOTInternal
open scoped ENNReal NNReal

/-! ### Fixed-CRS reduction for `pvwOTProtocol` -/

private noncomputable abbrev fixedCRSWithSampleS (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ) ({} : PVWState)
    fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle

private theorem pvwStep_ocrs_irrel_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (crs : CRSTriple) (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (h : (match x with
      | .choose _ => decide (i ∈ C) || decide (i = 0) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).recvChoice.isSome
      | _ => true) = true) :
    pvwStep F desc κ C none (.inl (i, x)) st = pvwStep F desc κ C (some crs) (.inl (i, x)) st := by
  dsimp only [pvwStep]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
  · by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
    · simp only [hi, hi0, ↓reduceIte]
      cases x with
      | send _ | query => rfl
      | choose b =>
        simp only [hi, hi0, decide_false, Bool.false_or] at h
        cases hrc : (sanitizePVWState _ _ st).recvChoice with
        | none => simp only [hrc, Option.isSome_none, Bool.false_eq_true] at h
        | some _ => rfl

private theorem pvwStep_ocrs_irrel_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (crs : CRSTriple) (nq : PVWNetQ) (st : PVWState)
    (h : (match nq with
      | .deliverPK _ => decide ((0 : Fin 2) ∈ C) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderMsgs.isNone ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderCT.isSome
      | _ => true) = true) :
    pvwStep F desc κ C none (.inr nq) st = pvwStep F desc κ C (some crs) (.inr nq) st := by
  dsimp only [pvwStep]
  cases nq with
  | readPK | readCT | deliverCT _ | abort => rfl
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
    · simp only [h0, decide_false, Bool.false_or] at h
      simp only [h0, ↓reduceIte]
      cases hsm : (sanitizePVWState _ _ st).senderMsgs <;>
        cases hct : (sanitizePVWState _ _ st).senderCT <;> try rfl
      simp only [hsm, hct, Option.isNone_some, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true] at h

private theorem evalFcrs_guard_sample {α : Type} (crsD : ℕ → ProbComp CRSTriple) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (crs : CRSTriple) (cond : Bool)
    (f : Option CRSTriple → ProbComp α)
    (hnone : cond = true → f none = f (some crs)) (hni : cond = false → i ∉ C) :
    evalFcrs crsD κ C
      (if cond then ProbOracleComp.sample (f none)
        else ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (i, ()) >>= fun o =>
          ProbOracleComp.sample (f o)) crs =
      (f (some crs)).eval.map (·, crs) := by
  cases hc : cond
  · simp only [Bool.false_eq_true, ↓reduceIte, evalFcrs_bind,
      evalFcrs_query_of_notMem _ κ (hni hc), PMF.pure_bind, evalFcrs_sample]
  · simp only [↓reduceIte, evalFcrs_sample, hnone hc]

private theorem fixedCRSS_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : CRSTriple)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    uc_norm [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, pvwStep, hi,
      ↓reduceIte, StateT.run, hst]
  · refine (closeEval_corruptRouter_compose_fcrs_inl_of_notMem (pvwOTHybrid F d)
      (pvwCRS F.toPrimeOrderGroupFamily d) κ hi x st crs).trans ?_
    change (evalFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
      (((pvwOTHybridAt F (d κ) κ C).handle (.inl (i, x))).run st) crs).map
      (fun ((r, st'), crs') => (r, ((st', crs') : PVWState × CRSTriple))) = _
    dsimp only [pvwOTHybridAt, fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
      StateT.run]
    cases x with
    | send _ | query =>
      rw [evalFcrs_sample, pvwStep_ocrs_irrel_inl F (d κ) κ C crs i _ st rfl]
      simp only [Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
    | choose b =>
      rw [evalFcrs_guard_sample (pvwCRS F.toPrimeOrderGroupFamily d) κ C 1 crs _
        (fun o => pvwStep F (d κ) κ C o (.inl (i, .choose b)) st)
        (fun hc => pvwStep_ocrs_irrel_inl F (d κ) κ C crs i (.choose b) st hc)
        (fun hc => by
          have hi0 : i ≠ 0 := fun h0 => by
            simp only [h0, decide_true, Bool.or_true, Bool.true_or, Bool.true_eq_false] at hc
          exact (show i = 1 by fin_cases i <;> [exact (hi0 rfl).elim; rfl]) ▸ hi)]
      simp only [Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]

private theorem fixedCRSS_step_inr_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : CRSTriple)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inr (.inl (i, x)))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle (.inr (.inl (i, x)))).run
        (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [closeEval_corruptRouter_inr_inl_mem C (pvwOTProtocol F d κ C) hi x (st, crs)]
    cases x <;>
      uc_norm [pvwOTProtocol, compose, Machine.comp, hybridWrap, pvwOTHybrid, pvwOTHybridAt,
        pvwStep, hi, decide_true, Bool.true_or, ↓reduceIte, StateT.run, fixedCRSWithSampleS,
        paramInitMachine, pvwFixedCRSMachineSampled, hst]
  · refine (closeEval_corruptRouter_inr_inl_notMem C _ hi x _).trans ?_
    simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, StateT.run, hst,
      map_pure, Machine.closeEval_pure]
    rfl

private theorem fixedCRSS_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  refine (closeEval_corruptRouter_compose_fcrs_net (pvwOTHybrid F d)
    (pvwCRS F.toPrimeOrderGroupFamily d) κ C nq st crs).trans ?_
  change (evalFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
    (((pvwOTHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × CRSTriple))) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs))
  dsimp only [pvwOTHybridAt, fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
    StateT.run]
  cases nq with
  | readPK | readCT | deliverCT _ | abort =>
    rw [evalFcrs_sample, pvwStep_ocrs_irrel_inr F (d κ) κ C crs _ st rfl]
    simp only [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
  | deliverPK pk =>
    rw [evalFcrs_guard_sample (pvwCRS F.toPrimeOrderGroupFamily d) κ C 0 crs _
      (fun o => pvwStep F (d κ) κ C o (.inr (.deliverPK pk)) st)
      (fun hc => pvwStep_ocrs_irrel_inr F (d κ) κ C crs (.deliverPK pk) st hc)
      (fun hc hm => by simp only [hm, decide_true, Bool.true_or, Bool.true_eq_false] at hc)]
    simp only [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]

private theorem pvwStep_sanitized (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (ocrs : Option CRSTriple) (q) (st : PVWState)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState}
    (hy : y ∈ (pvwStep F desc κ C ocrs q st).eval.support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  dsimp only [pvwStep] at hy
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨z, -, rfl⟩
  exact sanitizePVWState_idem _ _ z.2

private theorem pvwFixedCRSMachineSampled_handle_sanitized (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) (q) (st : PVWState)
    {y : PVWExecSpec q × PVWState}
    (hy : y ∈ (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle q).run
      st)).support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  rcases q with ⟨i, inp⟩ | _ | nq | _ | _
  case inl =>
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_sample] at hy
    exact pvwStep_sanitized F desc κ C (some crs) (.inl (i, inp)) st hy
  case inr.inr.inl =>
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact pvwStep_sanitized F desc κ C (some crs) (.inr nq) st hz
  all_goals
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact sanitizePVWState_idem _ _ st

private theorem fixedCRSS_step (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q) (st : PVWState) (crs : CRSTriple)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) crs = crs)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle q).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle q).run (st, crs)) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
  · exact fixedCRSS_step_inl F d κ C i x st crs hst
  · exact fixedCRSS_step_inr_inl F d κ C i x st crs hst
  · exact fixedCRSS_step_net F d κ C nq st crs
  · refine (closeEval_corruptRouter_compose_fcrs_sub (pvwOTHybrid F d)
      (pvwCRS F.toPrimeOrderGroupFamily d) κ C fq st crs).trans ?_
    rcases fq with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, StateT.run,
        hcrs, hst, map_pure, Machine.closeEval_pure] <;> rfl

/-- Running the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` with `dummyAdversary`
is identically distributed to sampling `crs` from `pvwCRS` and running `pvwFixedCRSMachineSampled`
on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocol_eq_fixedCRS {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocol F d κ C)
  let M₂ := fixedCRSWithSampleS F d κ C
  let castS : M₂.State → M₁.State := fun s => s
  let Inv : M₂.State → Prop := fun p =>
    clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) p.2 = p.2 ∧
      sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ)) p.1 = p.1
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (castS s))
      (fun q ⟨st, crs⟩ hs => by
        have hstep : Machine.closeEval ((M₁.handle q).run (castS (st, crs))) =
            Machine.closeEval ((M₂.handle q).run (st, crs)) :=
          fixedCRSS_step F d κ C q st crs hs.1 hs.2
        rw [PMF.pure_bind, hstep]
        simp only [PMF.pure_map]
        exact (PMF.bind_pure _).symm)
      (fun q ⟨st, crs⟩ hs y hm => by
        have hm' : y ∈ (Machine.closeEval ((fun x => (x.1, (x.2, crs))) <$>
            ((pvwFixedCRSMachineSampled F (d κ) crs κ C).handle q).run st)).support := hm
        rw [Machine.closeEval_map] at hm'
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
        exact ⟨hs.1, pvwFixedCRSMachineSampled_handle_sanitized F (d κ) crs κ C q st hz⟩)
      (by
        simp only [M₁, M₂, castS, corruptRouter, pvwOTProtocol, compose, Machine.comp, hybridWrap,
          pvwOTHybrid, pvwOTHybridAt, fcrs, IdealFunctionality.toProtocol, fixedCRSWithSampleS,
          paramInitMachine, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
          PMF.pure_bind, PMF.bind_pure, ← PMF.bind_pure_comp]
        rfl)
      (fun s hs => by
        have hs' : s ∈ (ProbComp.eval ((fun p => (({} : PVWState), p)) <$>
          pvwCRS F.toPrimeOrderGroupFamily d κ)).support := hs
        rw [ProbComp.eval_map] at hs'
        obtain ⟨crs, hcrs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
        obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS _ _ _ hcrs
        exact ⟨clampCRS_crsOfExponents _ _ _ _ _, rfl⟩) prog
  exact heq.trans (eval_run_paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ)
    ({} : PVWState) (fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle) prog)

/-! ### Canonical state invariant, draw budget, and one-pass `Machine.closeTo_eval_run` bridge -/

private structure PVWCanonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (st : PVWState) :
    Prop where
  hct : ∀ sm, st.senderCT = some sm →
    pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) sm = sm
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      ∃ A B : F.Carrier desc, rc.pk = { a := F.encode desc A, b := F.encode desc B }

private theorem PVWCanonInv.sanitize {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (h : PVWCanonInv F desc st) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st = st := by
  cases st with
  | mk sm ct rc ro =>
    simp only [sanitizePVWState, PVWState.mk.injEq, true_and, and_true]
    exact ⟨by cases ct with | none => rfl | some s => simp [h.hct s rfl],
      by cases rc with
      | none => rfl
      | some r =>
        obtain ⟨hlt, A, B, hpk⟩ := h.hrc r rfl
        have hcl : pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) r.pk = r.pk :=
          hpk ▸ pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
        simp [Nat.mod_eq_of_lt hlt, hcl]⟩

private theorem pvwCanon_with_recvChoice {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (hst : PVWCanonInv F desc st) (α y z : ZMod (F.order desc)) (b : Bool)
    (r : ZMod (F.order desc)) :
    PVWCanonInv F desc { st with recvChoice := some ⟨b, r.val, pvwChoosePK
      F.toPrimeOrderGroupFamily desc (crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
      b r.val⟩ } :=
  ⟨hst.hct, fun _ heq => by
    cases heq
    refine ⟨r.val_lt, ?_⟩
    rw [pvwChoosePK_crsOfExponents]
    cases b <;> exact ⟨_, _, rfl⟩⟩

private theorem pvwCanon_with_senderCT {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (hst : PVWCanonInv F desc st) (α y z : ZMod (F.order desc))
    (A B : F.Carrier desc) (s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) :
    PVWCanonInv F desc { st with senderCT := some (pvwEncryptPair F.toPrimeOrderGroupFamily desc
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
      { a := F.encode desc A, b := F.encode desc B } s₀ t₀ s₁ t₁ msgs) } :=
  ⟨fun _ heq => by
    cases heq
    exact pvwClampSendMsg_encryptPair_encode _ _ α y z A B s₀ t₀ s₁ t₁ msgs, hst.hrc⟩

private theorem iid_two_bind {α β : Type} (μ : PMF α) (f : α → α → PMF β) :
    (Probability.PMF.iid μ 2).bind (fun a => f (a 0) (a 1)) =
      μ.bind fun a₀ => μ.bind fun a₁ => f a₀ a₁ := by
  simp only [Probability.PMF.iid, pmf_norm]
  rfl

private theorem iid_four_bind {α β : Type} (μ : PMF α) (f : α → α → α → α → PMF β) :
    (Probability.PMF.iid μ 4).bind (fun a => f (a 0) (a 1) (a 2) (a 3)) =
      μ.bind fun a₀ => μ.bind fun a₁ => μ.bind fun a₂ => μ.bind fun a₃ => f a₀ a₁ a₂ a₃ := by
  simp only [Probability.PMF.iid, pmf_norm]
  rfl

private noncomputable def pvwSampleBudgetNN (C : Finset (Fin 2)) (κ : ℕ) (st : PVWState) : ℝ≥0 :=
  ((if (1 : Fin 2) ∉ C ∧ st.recvChoice.isNone then (1 : ℝ≥0) else 0) +
    (if (0 : Fin 2) ∉ C ∧ st.senderCT.isNone then 4 else 0)) / 2 ^ κ

private noncomputable def pvwSampleBudget (C : Finset (Fin 2)) (κ : ℕ) (st : PVWState) : ℝ≥0∞ :=
  pvwSampleBudgetNN C κ st

private theorem coe_pvwFixedBudget (C : Finset (Fin 2)) (κ : ℕ) :
    pvwSampleBudget C κ {} =
      ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
    simp [pvwSampleBudget, pvwSampleBudgetNN, h1, h0]

private theorem closeTo_det_step {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {C : Finset (Fin 2)} {κ : ℕ} {R β : Type} {r : R} {st st' : PVWState}
    (hst' : PVWCanonInv F desc st')
    {k₁ k₂ : R × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁))
    {p : ProbComp (R × PVWState)}
    (hp : p.eval = PMF.pure (r, sanitizePVWState
      (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st') := by uc_norm)
    (hb : pvwSampleBudget C κ st' = pvwSampleBudget C κ st := by rfl) :
    CloseTo ((Machine.closeEval (ProbOracleComp.sample p)).bind k₁)
      ((Machine.closeEval (pure (r, st'))).bind k₂) (pvwSampleBudget C κ st) := by
  simp only [Machine.closeEval_sample, Machine.closeEval_pure, hp, PMF.pure_bind, hst'.sanitize,
    ← hb]
  exact hk r st' st' ⟨rfl, hst'⟩

private theorem exists_encode_of_deliverPK_ok {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {C : Finset (Fin 2)} {pk : PVWRecvMsg} {st : PVWState} (hst : PVWCanonInv F desc st)
    (hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
      else st.recvChoice.map (·.pk) == some pk) = true) :
    ∃ A B : F.Carrier desc, pk = { a := F.encode desc A, b := F.encode desc B } := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
    obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem hok.1
    obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem hok.2
    refine ⟨A, B, ?_⟩
    cases pk
    simp only [hA, hB]
  · simp only [h1, ↓reduceIte, beq_iff_eq] at hok
    cases hrc : st.recvChoice with
    | none => simp only [hrc, Option.map_none, reduceCtorEq] at hok
    | some rc =>
      obtain ⟨_, A, B, hAB⟩ := hst.hrc rc hrc
      exact ⟨A, B, (Option.some.inj (by simpa [hrc] using hok)).symm.trans hAB⟩

private theorem closeTo_fixedCRSS_choose {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (b : Bool) (st : PVWState) (hst : PVWCanonInv F desc st)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) =
      crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
    (hi : i ∉ C) (hi0 : i ≠ 0) (hrc : st.recvChoice = none)
    {k₁ k₂ : Option (OTOutput Bool) × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let Fp := F.toPrimeOrderGroupFamily
    let crs := crsOfExponents Fp desc α y z
    CloseTo ((Machine.closeEval (ProbOracleComp.sample (Prod.map id
        (sanitizePVWState (Fp.elemLenBound desc) (F.order desc)) <$> do
        let r ← Fp.sampleExp κ desc
        let r' := r % F.order desc
        let pk := pvwChoosePK Fp desc (clampCRS (Fp.elemLenBound desc) crs) b r'
        pure (none, { st with recvChoice := some ⟨b, r', pk⟩ })))).bind k₁)
      ((Machine.closeEval (do
        let r ← ProbOracleComp.sample (pvwUnifExp (F.order desc))
        let pk := pvwChoosePK Fp desc crs b r
        pure (none, { st with recvChoice := some ⟨b, r, pk⟩ }))).bind k₂)
      (pvwSampleBudget C κ st) := by
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  let stR (r : ZMod (F.order desc)) : PVWState :=
    { st with
      recvChoice := some ⟨b, r.val, pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r.val⟩ }
  uc_norm [hcrs, bind_eval_pvwUnifExp]
  have hL : ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun r =>
      k₁ (none, sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
        { st with recvChoice := some ⟨b, r % F.order desc,
          pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc)⟩ })) =
      ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map
        (Nat.cast : ℕ → ZMod (F.order desc))).bind fun r => k₁ (none, stR r) := by
    rw [PMF.bind_map]
    congr 1
    funext r
    have hz := (pvwCanon_with_recvChoice hst α y z b (r : ZMod (F.order desc))).sanitize
    simp only [ZMod.val_natCast] at hz
    simp only [Function.comp_def, stR, crs, ZMod.val_natCast, hz]
  rw [hL]
  let rem : ℝ≥0 := (if (0 : Fin 2) ∉ C ∧ st.senderCT.isNone then 4 else 0) / 2 ^ κ
  refine ((F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ desc).symm.bind (δ := rem)
    fun r _ => (hk none (stR r) _ ⟨rfl, pvwCanon_with_recvChoice hst α y z b r⟩).mono (by
      simp only [stR, pvwSampleBudget, pvwSampleBudgetNN, rem, Option.isNone_some,
        Bool.false_eq_true, and_false, ↓reduceIte, zero_add, le_rfl])).mono ?_
  have hi1 : (1 : Fin 2) ∉ C := (show i = 1 by fin_cases i <;> [exact (hi0 rfl).elim; rfl]) ▸ hi
  rw [← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
  simp only [pvwSampleBudgetNN, rem, hrc, Option.isNone_none, hi1, not_false_eq_true, and_self,
    ↓reduceIte, add_div]

private theorem closeTo_fixedCRSS_deliverPK_ok {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (pk : PVWRecvMsg)
    (st : PVWState) (hst : PVWCanonInv F desc st)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) =
      crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
    (msgs : OTMessages Bool) (h0 : (0 : Fin 2) ∉ C) (hct : st.senderCT = none)
    (hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
      else st.recvChoice.map (·.pk) == some pk) = true)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let Fp := F.toPrimeOrderGroupFamily
    let crs := crsOfExponents Fp desc α y z
    CloseTo ((Machine.closeEval (ProbOracleComp.sample ((fun p =>
        ((.inr (.inl p.1) : RoutedNetR (OTOutput Bool) PVWFullNetR), p.2)) <$>
        (Prod.map id (sanitizePVWState (Fp.elemLenBound desc) (F.order desc)) <$> do
        let s₀ ← Fp.sampleExp κ desc
        let t₀ ← Fp.sampleExp κ desc
        let s₁ ← Fp.sampleExp κ desc
        let t₁ ← Fp.sampleExp κ desc
        let ct := pvwEncryptPair Fp desc (clampCRS (Fp.elemLenBound desc) crs)
          (pvwClampRecvMsg (Fp.elemLenBound desc) pk) s₀ t₀ s₁ t₁ msgs
        pure (PVWNetR.ack, { st with senderCT := some ct }))))).bind k₁)
      ((Machine.closeEval (do
        let ct ← ProbOracleComp.sample (pvwSampleEncPair Fp desc crs pk msgs)
        pure (.inr (.inl .ack), { st with senderCT := some ct }))).bind k₂)
      (pvwSampleBudget C κ st) := by
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  obtain ⟨A, B, rfl⟩ := exists_encode_of_deliverPK_ok hst hok
  have hcl := pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
  let pkE : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  let stCT (a₀ a₁ a₂ a₃ : ZMod (F.order desc)) : PVWState :=
    { st with senderCT := some (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs pkE
        a₀.val a₁.val a₂.val a₃.val msgs) }
  uc_norm [hcrs, hcl, pvwSampleEncPair, bind_eval_pvwUnifExp]
  have hL : ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun s₀ =>
      (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun t₀ =>
      (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun s₁ =>
      (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun t₁ =>
        k₁ (.inr (.inl .ack), sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
          (F.order desc) { st with
            senderCT := some (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs pkE
              s₀ t₀ s₁ t₁ msgs) })) =
      (Probability.PMF.iid ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map
        (Nat.cast : ℕ → ZMod (F.order desc))) 4).bind fun v =>
          k₁ (.inr (.inl .ack), stCT (v 0) (v 1) (v 2) (v 3)) := by
    rw [iid_four_bind (f := fun a₀ a₁ a₂ a₃ => k₁ (.inr (.inl .ack), stCT a₀ a₁ a₂ a₃))]
    uc_norm [stCT, pkE, crs]
    refine congrArg _ (funext fun s₀ => congrArg _ (funext fun t₀ =>
      congrArg _ (funext fun s₁ => congrArg _ (funext fun t₁ => ?_))))
    have hz := (pvwCanon_with_senderCT hst α y z A B s₀ t₀ s₁ t₁ msgs).sanitize
    have hm := pvwEncryptPair_mod F.toPrimeOrderGroupFamily desc (α • F.generator desc)
      (y • F.generator desc) (z • F.generator desc) A B s₀ t₀ s₁ t₁ msgs
    rw [hz]
    dsimp only [crsOfExponents] at hm ⊢
    rw [hm]
  rw [hL, ← iid_four_bind (f := fun a₀ a₁ a₂ a₃ => k₂ (.inr (.inl .ack), stCT a₀ a₁ a₂ a₃))]
  let rem : ℝ≥0 := (if (1 : Fin 2) ∉ C ∧ st.recvChoice.isNone then 1 else 0) / 2 ^ κ
  refine (((F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ desc).symm.iid 4).bind (δ := rem)
    fun v _ => (hk (.inr (.inl .ack)) (stCT (v 0) (v 1) (v 2) (v 3)) _
      ⟨rfl, pvwCanon_with_senderCT hst α y z A B _ _ _ _ msgs⟩).mono (by
        simp only [stCT, pvwSampleBudget, pvwSampleBudgetNN, rem, Option.isNone_some,
          Bool.false_eq_true, and_false, ↓reduceIte, add_zero, le_rfl])).mono ?_
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
  simp only [pvwSampleBudgetNN, rem, hct, Option.isNone_none, h0, not_false_eq_true, and_self,
    ↓reduceIte, Nat.cast_ofNat, mul_one_div, add_div, add_comm]

private theorem closeTo_fixedCRSS_inl {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput Bool) (st : PVWState) (hst : PVWCanonInv F desc st)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) =
      crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
    {k₁ k₂ : Option (OTOutput Bool) × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inl (i, x))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inl (i, x))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
  rw [hst.sanitize]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · exact closeTo_det_step hst hk
  · by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
    · cases x <;> cases st.senderMsgs
      case send.none =>
        exact closeTo_det_step (st' := { st with senderMsgs := some _ }) ⟨hst.hct, hst.hrc⟩ hk
      all_goals exact closeTo_det_step hst hk
    · cases x
      case choose b =>
        cases hrc : st.recvChoice
        · exact closeTo_fixedCRSS_choose F desc α y z κ C i b st hst hcrs hi hi0 hrc hk
        · exact closeTo_det_step hst hk
      all_goals exact closeTo_det_step hst hk

private theorem closeTo_fixedCRSS_net {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ)
    (st : PVWState) (hst : PVWCanonInv F desc st)
    (hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) =
      crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl nq)))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inr (.inr (.inl nq)))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
  rw [hst.sanitize]
  cases nq with
  | readPK | readCT => exact closeTo_det_step hst hk
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · exact closeTo_det_step hst hk
    · cases hsm : st.senderMsgs <;> cases hct : st.senderCT
      case some.none msgs =>
        dsimp only
        by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
            else st.recvChoice.map (·.pk) == some pk) = true
        · simp only [hok, ↓reduceIte]
          rw [← hsm]
          exact closeTo_fixedCRSS_deliverPK_ok F desc α y z κ C pk st hst hcrs msgs h0 hct hok hk
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact closeTo_det_step hst hk
      all_goals exact closeTo_det_step hst hk
  | deliverCT ct =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact closeTo_det_step hst hk
    · cases st.recvOut <;> cases hrc : st.recvChoice
      case none.some rc =>
        dsimp only
        split_ifs
        · rw [← hrc]
          exact closeTo_det_step (st' := { st with recvOut := some (.delivered _) })
            ⟨hst.hct, hst.hrc⟩ hk
        · exact closeTo_det_step hst hk
      all_goals exact closeTo_det_step hst hk
  | abort =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact closeTo_det_step hst hk
    · cases st.recvOut
      · exact closeTo_det_step (st' := { st with recvOut := some .aborted }) ⟨hst.hct, hst.hrc⟩ hk
      · exact closeTo_det_step hst hk

/-- On any canonical CRS `crsOfExponents`, `pvwFixedCRSMachineSampled` (`sampleExp` +
sanitization) and `pvwFixedCRSMachine` (`pvwUnifExp`) are statistically close in `CloseTo` for any
client program type `β`, with distance at most
`((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`5 / 2 ^ κ`, `1 / 2 ^ κ`, `4 / 2 ^ κ`, `0` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem closeTo_eval_run_pvwFixedCRSMachineSampled {β : Type}
    (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (α y z : ZMod (F.order desc))
    (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec β) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((pvwFixedCRSMachineSampled F desc crs κ C).run prog).eval
      ((pvwFixedCRSMachine F desc crs C).run prog).eval
      ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  have hcrs : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc) crs = crs :=
    clampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  rw [← coe_pvwFixedBudget C κ]
  refine Machine.closeTo_eval_run (pvwFixedCRSMachineSampled F desc crs κ C)
    (pvwFixedCRSMachine F desc crs C) (fun s₁ s₂ => s₁ = s₂ ∧ PVWCanonInv F desc s₂)
    (pvwSampleBudget C κ) (pvwSampleBudget C κ {}) prog ?_ ?_
  · intro k₁ k₂ hk
    dsimp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine] at k₁ k₂ hk ⊢
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact hk {} {} ⟨rfl, ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
  · intro q s₁ st k₁ k₂ ⟨hEq, hst⟩ hk
    dsimp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine] at s₁ st k₁ k₂ hEq hst hk
    subst s₁
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨i, ⟨⟩⟩ | ⟨⟩
    · exact closeTo_fixedCRSS_inl F desc α y z κ C i x st hst hcrs hk
    · simp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure,
        hst.sanitize, PMF.pure_bind]
      exact hk (.inl none) st st ⟨rfl, hst⟩
    · exact closeTo_fixedCRSS_net F desc α y z κ C nq st hst hcrs hk
    all_goals
      simp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure,
        hcrs, hst.sanitize, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` yields `CloseTo` distance at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
for any client program type `α`. -/
theorem closeTo_eval_exec_pvwOTProtocol_ideal {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    CloseTo ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval
      ((corruptRouter C (pvwOTProtocolIdeal F d κ C)).run prog).eval
      (((2 + (if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let Fp := F.toPrimeOrderGroupFamily
  have hL : ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (Probability.PMF.iid ((Fp.sampleExp κ (d κ)).eval.map
        (Nat.cast : ℕ → ZMod (F.order (d κ)))) 2).bind fun v =>
          ((pvwFixedCRSMachineSampled F (d κ)
            (crsOfExponents Fp (d κ) (v 0) (v 1) (v 0 * v 1)) κ C).run prog).eval := by
    rw [eval_exec_pvwOTProtocol_eq_fixedCRS, iid_two_bind (f := fun a₀ a₁ =>
      ((pvwFixedCRSMachineSampled F (d κ)
        (crsOfExponents Fp (d κ) a₀ a₁ (a₀ * a₁)) κ C).run prog).eval)]
    simp only [pvwCRS, crsOfExponents, Fp, pmf_norm]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    simp only [F.toPrimeOrderGroupFamily.smul_encode, smul_smul, mul_comm]
  have hR : ((corruptRouter C (pvwOTProtocolIdeal F d κ C)).run prog).eval =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d κ)))) 2).bind fun v =>
        ((pvwFixedCRSMachine F (d κ)
          (crsOfExponents Fp (d κ) (v 0) (v 1) (v 0 * v 1)) C).run prog).eval := by
    rw [eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval, iid_two_bind (f := fun a₀ a₁ =>
      ((pvwFixedCRSMachine F (d κ)
        (crsOfExponents Fp (d κ) a₀ a₁ (a₀ * a₁)) C).run prog).eval)]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rfl
  rw [hL, hR]
  refine (((Fp.closeTo_uniform_sampleExp κ (d κ)).symm.iid 2).bind fun v _ =>
    closeTo_eval_run_pvwFixedCRSMachineSampled F (d κ) (v 0) (v 1) (v 0 * v 1) κ C prog).mono
    ?_
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
  rw [Nat.cast_ofNat, mul_one_div, ← add_div, ← add_assoc]

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` changes the output distribution by at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`7 / 2 ^ κ`, `3 / 2 ^ κ`, `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem advantage_pvwOTProtocol_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval ≤
      (2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  exact Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_pvwOTProtocol_ideal F d κ C (Z κ z))

/-! ### Simulator sampling closeness and exact corrupt-both identity -/

private noncomputable def pvwSimFromInit (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWSimState × OTState Bool
  init := pure (s₀, {})
  handle := (execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).handle

private theorem eval_exec_pvwSim_eq_bind_init {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).run prog).eval =
      (pvwOTSimAt F (d κ) κ C).init.eval.bind fun s₀ =>
        ((pvwSimFromInit F d κ C s₀).run prog).eval := by
  have hinit : (execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).init.eval =
      (pvwOTSimAt F (d κ) κ C).init.eval.map (·, ({} : OTState Bool)) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fot, pvwOTSim]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  change (Machine.closeEval ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).link prog)) =
    (pvwOTSimAt F (d κ) κ C).init.eval.bind fun s₀ =>
      Machine.closeEval (Prod.fst <$> (execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).runFrom
        prog (s₀, {}))
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample]
  erw [hinit, PMF.bind_map]
  rfl

private structure PVWSimCanonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (st : PVWSimState) : Prop where
  hcrs : ∃ α y z : ZMod (F.order desc),
    st.crs = crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  hcrsH : st.crs.h = F.encode desc ((st.alpha : ZMod (F.order desc)) • F.generator desc)
  halpha : st.alpha < F.order desc
  hy : st.y < F.order desc
  hpk : ∀ sp, st.simPK = some sp →
    (∃ ga gb : F.Carrier desc, sp.pk = { a := F.encode desc ga, b := F.encode desc gb }) ∧
      sp.trap < F.order desc
  hct : ∀ ct, st.simCT = some ct →
    pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) ct = ct

private theorem PVWSimCanonInv.sanitize {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWSimState} (hst : PVWSimCanonInv F desc st) :
    sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st = st := by
  let Fp := F.toPrimeOrderGroupFamily
  let B := Fp.elemLenBound desc
  obtain ⟨α, y, z, hcrs⟩ := hst.hcrs
  have hcrsC : clampCRS B st.crs = st.crs := by
    rw [hcrs]; exact clampCRS_crsOfExponents Fp desc α y z
  have hpkC : st.simPK.map (fun sp =>
      { pk := pvwClampRecvMsg B sp.pk, trap := sp.trap % F.order desc }) = st.simPK := by
    cases hp : st.simPK with
    | none => rfl
    | some sp =>
      obtain ⟨⟨ga, gb, hpkEq⟩, htr⟩ := hst.hpk sp hp
      have hpc : pvwClampRecvMsg B sp.pk = sp.pk := by
        rw [hpkEq]; exact pvwClampRecvMsg_encode Fp desc ga gb
      simp only [Option.map_some, hpc, Nat.mod_eq_of_lt htr]
  have hctC : st.simCT.map (pvwClampSendMsg B) = st.simCT := by
    cases hc : st.simCT with
    | none => rfl
    | some ct =>
      have hctEq := hst.hct ct hc
      dsimp only [B] at *; rw [Option.map_some, hctEq]
  cases st; simp only [sanitizePVWSimState, B] at hcrsC hpkC hctC ⊢
  rw [hcrsC, Nat.mod_eq_of_lt hst.halpha, Nat.mod_eq_of_lt hst.hy, hpkC, hctC]

private theorem closeEval_corruptRouter_liftNet_pure {κ : ℕ} {C : Finset (Fin 2)}
    (r : RoutedNetR (OTOutput Bool) PVWFullNetR) (stS : PVWSimState) (fSt : OTState Bool) :
    Machine.closeEval
      ((fun x : (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState) × OTState Bool =>
          (x.1.1, (x.1.2, x.2))) <$>
        (corruptRouter C ((fot Bool).toProtocol κ C)).runFrom (liftNet (pure (r, stS))) fSt) =
      PMF.pure (r, (stS, fSt)) := by
  erw [Machine.closeEval_map, closeEval_runFrom_liftNet, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem eval_pvwOT_corruptBoth_net_step (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (s₀ : PVWSimState)
    (hsanS : sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) s₀ = s₀) (nq : PVWNetQ) :
    ∃ r,
      Machine.closeEval (((pvwFixedCRSMachineSampled F (d κ) s₀.crs κ C).handle
        (.inr (.inr (.inl nq)))).run {}) = PMF.pure (r, {}) ∧
      Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle
        (.inr (.inr (.inl nq)))).run (s₀, {})) = PMF.pure (r, (s₀, {})) := by
  have hsanP : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) ({} : PVWState) = {} := rfl
  let r : RoutedNetR (OTOutput Bool) PVWFullNetR := match nq with
    | .readPK => .inr (.inl (.pk none))
    | .readCT => .inr (.inl (.ct none))
    | _ => .inr (.inl .ack)
  refine ⟨r, ?_, ?_⟩
  · cases nq <;>
      (simp only [r, pvwFixedCRSMachineSampled, pvwStep, hsanP, StateT.run]
       try simp only [h0, ↓reduceIte]
       try simp only [h1, ↓reduceIte]
       simp only [hsanP, Prod.map_apply, id_eq, Machine.closeEval_sample, ProbComp.eval_map,
         ProbComp.eval_pure, PMF.pure_map])
  · cases nq <;>
      (erw [execMachine_handle_inr]
       simp only [r, pvwOTSim, pvwOTSimAt, hsanS, StateT.run]
       try simp only [h0, ↓reduceIte]
       try simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
       exact closeEval_corruptRouter_liftNet_pure _ s₀ {})

private theorem eval_pvwOT_corruptBoth_step (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (s₀ : PVWSimState)
    (hclampC : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) s₀.crs = s₀.crs)
    (hsanS : sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) s₀ = s₀)
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) :
    ∃ r,
      Machine.closeEval (((pvwFixedCRSMachineSampled F (d κ) s₀.crs κ C).handle q).run {}) =
        PMF.pure (r, {}) ∧
      Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle q).run (s₀, {})) =
        PMF.pure (r, (s₀, {})) := by
  have hsanP : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) ({} : PVWState) = {} := rfl
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨i, ⟨⟩⟩ | ⟨⟩
  · have hi : i ∈ C := by fin_cases i <;> assumption
    refine ⟨none, ?_, ?_⟩
    · simp only [pvwFixedCRSMachineSampled, pvwStep, hi, ↓reduceIte, hsanP, StateT.run,
        Prod.map_apply, id_eq, Machine.closeEval_sample, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_map]
    · erw [execMachine_handle_inl_of_mem _ _ _ _ hi]
      simp only [StateT.run]; exact Machine.closeEval_pure _
  · refine ⟨Sum.inl none, ?_, ?_⟩
    · simp only [pvwFixedCRSMachineSampled, StateT.run, hsanP, Machine.closeEval_pure]
    · erw [execMachine_handle_inr]
      simp only [pvwOTSim, pvwOTSimAt, hsanS, StateT.run, Pure.pure]
      exact closeEval_corruptRouter_liftNet_pure _ s₀ {}
  · exact eval_pvwOT_corruptBoth_net_step F d κ h0 h1 s₀ hsanS nq
  · have hi : i ∈ C := by fin_cases i <;> assumption
    refine ⟨Sum.inr (Sum.inr (Sum.inl (some s₀.crs))), ?_, ?_⟩
    · simp only [pvwFixedCRSMachineSampled, hsanP, hclampC, hi, ↓reduceIte, StateT.run,
        Machine.closeEval_pure]
    · erw [execMachine_handle_inr]
      simp only [pvwOTSim, pvwOTSimAt, hsanS, hi, ↓reduceIte, StateT.run, Pure.pure]
      exact closeEval_corruptRouter_liftNet_pure _ s₀ {}
  · refine ⟨Sum.inr (Sum.inr (Sum.inr s₀.crs)), ?_, ?_⟩
    · simp only [pvwFixedCRSMachineSampled, hsanP, hclampC, StateT.run, Machine.closeEval_pure]
    · erw [execMachine_handle_inr]
      simp only [pvwOTSim, pvwOTSimAt, hsanS, StateT.run, Pure.pure]
      exact closeEval_corruptRouter_liftNet_pure _ s₀ {}

private theorem eval_pvwOTProtocol_corruptBoth_crs {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (s₀ : PVWSimState)
    (hcrs : ∃ a y z : ZMod (F.order (d κ)),
      s₀.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) a y z)
    (halpha : s₀.alpha < F.order (d κ)) (hy : s₀.y < F.order (d κ))
    (hs₀ : s₀.simPK = none ∧ s₀.simCT = none ∧ s₀.recDone = false)
    (prog : ProbOracleComp PVWExecSpec α) :
    ((pvwFixedCRSMachineSampled F (d κ) s₀.crs κ C).run prog).eval =
      ((pvwSimFromInit F d κ C s₀).run prog).eval := by
  obtain ⟨a, y, z, hcrsEq⟩ := hcrs
  have hclampC : clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) s₀.crs = s₀.crs := by
    rw [hcrsEq]; exact clampCRS_crsOfExponents F.toPrimeOrderGroupFamily (d κ) a y z
  have hsanS : sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) s₀ = s₀ := by
    cases s₀; dsimp only at hs₀
    simp only [sanitizePVWSimState, hclampC, Nat.mod_eq_of_lt halpha, Nat.mod_eq_of_lt hy,
      hs₀.1, hs₀.2.1, Option.map_none]
  have hsanP : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) ({} : PVWState) = {} := rfl
  let M₁ := pvwFixedCRSMachineSampled F (d κ) s₀.crs κ C
  let M₂ := pvwSimFromInit F d κ C s₀
  refine Machine.eval_run_eq_of_kernel M₁ M₂ (fun st => st = (s₀, {})) (fun _ => PMF.pure {})
    ?_ ?_
    (by
      dsimp only [M₁, M₂, pvwSimFromInit, pvwFixedCRSMachineSampled]
      rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_bind])
    (fun _ hst => by
      dsimp only [M₂, pvwSimFromInit] at hst
      simp only [ProbComp.eval_pure, PMF.support_pure] at hst; exact hst)
    prog
  · intro q s₂ hEq
    subst hEq
    obtain ⟨r, h₁, h₂⟩ :=
      eval_pvwOT_corruptBoth_step F d κ h0 h1 s₀ hclampC hsanS q
    erw [PMF.pure_bind, h₁, h₂, PMF.pure_bind, PMF.pure_map]
  · intro q s₂ hEq y hy
    subst hEq
    obtain ⟨r', _, h₂⟩ :=
      eval_pvwOT_corruptBoth_step F d κ h0 h1 s₀ hclampC hsanS q
    erw [h₂, PMF.mem_support_pure_iff] at hy
    cases hy; rfl

/-- When both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`), running `pvwOTProtocol` with `dummyAdversary`
is identically distributed to running `fot Bool` with `pvwOTSim`. -/
theorem eval_exec_pvwOT_corruptBoth (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval := by
  have hnot' : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)) = false := by
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]; exact Or.inl h0
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS, exec, eval_exec_pvwSim_eq_bind_init]
  dsimp only [pvwOTSimAt]
  simp only [hnot', Bool.false_eq_true, ↓reduceIte, pvwCRS, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun y => ?_))
  let q := F.order (d κ)
  have hltα : α % q < q := Nat.mod_lt α (F.prime_order (d κ)).pos
  have hlty : y % q < q := Nat.mod_lt y (F.prime_order (d κ)).pos
  let s₀ : PVWSimState :=
    { crs := ⟨F.smul (d κ, α % q, F.encode (d κ) (F.generator (d κ))),
        F.smul (d κ, y % q, F.encode (d κ) (F.generator (d κ))),
        F.smul (d κ, y % q, F.smul (d κ, α % q, F.encode (d κ) (F.generator (d κ))))⟩,
      alpha := α % q, y := y % q }
  have hsEq : s₀.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ)
      (α : ZMod q) (y : ZMod q) ((α : ZMod q) * (y : ZMod q)) := by
    dsimp only [s₀, crsOfExponents, q]
    simp only [← ZMod.val_natCast, F.toPrimeOrderGroupFamily.smul_encode,
      ZMod.natCast_zmod_val, smul_smul, mul_comm]
  have hcrsEq :
      (⟨F.smul (d κ, α, F.encode (d κ) (F.generator (d κ))),
        F.smul (d κ, y, F.encode (d κ) (F.generator (d κ))),
        F.smul (d κ, y, F.smul (d κ, α,
          F.encode (d κ) (F.generator (d κ))))⟩ : CRSTriple) = s₀.crs := by
    rw [hsEq]
    simp only [crsOfExponents, F.toPrimeOrderGroupFamily.smul_encode, smul_smul, mul_comm]
  rw [hcrsEq]
  exact eval_pvwOTProtocol_corruptBoth_crs F d κ h0 h1 s₀
    ⟨(α : ZMod q), (y : ZMod q), (α : ZMod q) * (y : ZMod q), hsEq⟩
    hltα hlty ⟨rfl, rfl, rfl⟩ (Z κ z)

private noncomputable def pvwSimBudget (C : Finset (Fin 2)) (κ : ℕ) (stS : PVWSimState) :
    ℝ≥0∞ :=
  ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0)
      else if stS.simPK.isSome then 0
      else if (0 : Fin 2) ∈ C then 1 else 2) +
    (if (0 : Fin 2) ∈ C then (0 : ℝ≥0)
      else if stS.simCT.isSome then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private theorem pvwSimBudget_mono_recDone {C : Finset (Fin 2)} {κ : ℕ} (stS : PVWSimState) :
    pvwSimBudget C κ { stS with recDone := true } ≤ pvwSimBudget C κ stS := by
  simp [pvwSimBudget]

private theorem pvwSimBudget_add_simPK_eq {C : Finset (Fin 2)} {κ : ℕ}
    (h1 : (1 : Fin 2) ∉ C) (stS : PVWSimState) (hpk : stS.simPK = none) (sp : PVWSimPK) :
    (((if (0 : Fin 2) ∈ C then (1 : ℝ≥0) else 2) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) +
        pvwSimBudget C κ { stS with simPK := some sp } =
      pvwSimBudget C κ stS := by
  simp only [pvwSimBudget, h1, ↓reduceIte, hpk, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ← ENNReal.coe_add, ← add_div]
  congr 1; split_ifs <;> ring

private theorem pvwSimBudget_add_simCT_eq {C : Finset (Fin 2)} {κ : ℕ}
    (h0 : (0 : Fin 2) ∉ C) (stS : PVWSimState) (hct : stS.simCT = none) (ct : PVWSendMsg) :
    (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + pvwSimBudget C κ { stS with simCT := some ct } =
      pvwSimBudget C κ stS := by
  simp only [pvwSimBudget, h0, ↓reduceIte, hct, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ← ENNReal.coe_add, ← add_div]
  congr 1; ring

private theorem closeTo_sampleExp_unif {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → PMF α)
    (hf : ∀ r, CloseTo (f r) (g r) ε) :
    CloseTo ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun r =>
        f (r : ZMod (F.order desc)))
      ((pvwUnifExp (F.order desc)).eval.bind fun r => g (r : ZMod (F.order desc)))
      ((((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have hL : ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun r =>
        f (r : ZMod (F.order desc))) =
      ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map
        (Nat.cast : ℕ → ZMod (F.order desc))).bind f := by
    rw [PMF.bind_map]; rfl
  have hR : ((pvwUnifExp (F.order desc)).eval.bind fun r => g (r : ZMod (F.order desc))) =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind g := by
    rw [bind_eval_pvwUnifExp]
    simp only [ZMod.natCast_zmod_val]
  rw [hL, hR]
  exact ((F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ desc).symm.bind
    fun r _ => hf r)

private theorem closeTo_sampleExp_iid2 {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) {ε : ℝ≥0∞}
    (f g : ZMod (F.order desc) → ZMod (F.order desc) → PMF α)
    (hf : ∀ r₁ r₂, CloseTo (f r₁ r₂) (g r₁ r₂) ε) :
    CloseTo
      ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun r₁ =>
        (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun r₂ =>
          f (r₁ : ZMod (F.order desc)) (r₂ : ZMod (F.order desc)))
      ((pvwUnifExp (F.order desc)).eval.bind fun r₁ =>
        (pvwUnifExp (F.order desc)).eval.bind fun r₂ =>
          g (r₁ : ZMod (F.order desc)) (r₂ : ZMod (F.order desc)))
      ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have h2 : (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      ((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) + ((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
    rw [← ENNReal.coe_add, ← add_div]; congr 1; norm_num
  rw [h2, add_assoc]
  exact closeTo_sampleExp_unif F desc κ
    (fun r₁ => (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun r₂ =>
      f r₁ (r₂ : ZMod (F.order desc)))
    (fun r₁ => (pvwUnifExp (F.order desc)).eval.bind fun r₂ =>
      g r₁ (r₂ : ZMod (F.order desc)))
    fun r₁ => closeTo_sampleExp_unif F desc κ (f r₁) (g r₁) fun r₂ => hf r₁ r₂

/-- Switching `pvwSampleEncPairSampled` (`F.sampleExp`) with clamped ciphertexts to exact uniform
`pvwSampleEncPair` (`pvwUnifExp`) incurs statistical distance at most `4 / 2 ^ κ`, preserving any
`ε`-close continuation over `pvwClampSendMsg`-invariant ciphertexts. -/
theorem closeTo_pvwSampleEncPairSampled {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {crs : CRSTriple}
    (hcrs : ∃ a y z : ZMod (F.order desc), crs = crsOfExponents F desc a y z)
    (ga gb : F.Carrier desc) (msgs : OTMessages Bool) {ε : ℝ≥0∞} (f g : PVWSendMsg → PMF α)
    (hfg : ∀ ct, pvwClampSendMsg (F.elemLenBound desc) ct = ct → CloseTo (f ct) (g ct) ε) :
    let B := F.elemLenBound desc
    let pk : PVWRecvMsg := { a := F.encode desc ga, b := F.encode desc gb }
    CloseTo ((pvwSampleEncPairSampled F desc κ crs pk msgs).eval.bind
        fun ct => f (pvwClampSendMsg B ct))
      ((pvwSampleEncPair F desc crs pk msgs).eval.bind g)
      ((((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  rcases hcrs with ⟨a, y, z, rfl⟩
  let q := F.order desc; let B := F.elemLenBound desc
  let crs := crsOfExponents F desc a y z
  let pk : PVWRecvMsg := { a := F.encode desc ga, b := F.encode desc gb }
  let ctOf : ZMod q → ZMod q → ZMod q → ZMod q → PVWSendMsg := fun a₀ a₁ a₂ a₃ =>
    pvwEncryptPair F desc crs pk a₀.val a₁.val a₂.val a₃.val msgs
  have hL :
      ((pvwSampleEncPairSampled F desc κ crs pk msgs).eval.bind
          fun ct => f (pvwClampSendMsg B ct)) =
        (Probability.PMF.iid ((F.sampleExp κ desc).eval.map ((↑) : ℕ → ZMod q)) 4).bind
          fun v => f (ctOf (v 0) (v 1) (v 2) (v 3)) := by
    rw [iid_four_bind (f := fun a₀ a₁ a₂ a₃ => f (ctOf a₀ a₁ a₂ a₃))]
    simp only [pvwSampleEncPairSampled, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm, Function.comp_def, crs, pk, ctOf, B]
    refine congrArg _ (funext fun s₀ => congrArg _ (funext fun t₀ =>
      congrArg _ (funext fun s₁ => congrArg _ (funext fun t₁ => ?_))))
    rw [pvwClampSendMsg_encryptPair_encode F desc a y z ga gb s₀ t₀ s₁ t₁ msgs]
    simp only [crsOfExponents]
    rw [pvwEncryptPair_mod F desc (a • F.generator desc) (y • F.generator desc)
      (z • F.generator desc) ga gb s₀ t₀ s₁ t₁ msgs]
  have hR :
      ((pvwSampleEncPair F desc crs pk msgs).eval.bind g) =
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod q)) 4).bind fun v =>
          g (ctOf (v 0) (v 1) (v 2) (v 3)) := by
    rw [iid_four_bind (f := fun a₀ a₁ a₂ a₃ => g (ctOf a₀ a₁ a₂ a₃))]
    simp only [pvwSampleEncPair, ProbComp.eval_bind, ProbComp.eval_pure,
      bind_eval_pvwUnifExp, pmf_norm, crs, pk, ctOf, q]
  dsimp only; rw [hL, hR]
  refine (((F.closeTo_uniform_sampleExp κ desc).symm.iid 4).bind fun v _ =>
    hfg _ (pvwClampSendMsg_encryptPair_encode F desc a y z ga gb
      (v 0).val (v 1).val (v 2).val (v 3).val msgs)).mono ?_
  simp only [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
  refine add_le_add_left (ENNReal.coe_le_coe.mpr (le_of_eq ?_)) _
  rw [Nat.cast_ofNat, mul_one_div]

private theorem simStep_closeEval_eq {F : DecodablePrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool) :
    Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt)) =
      (evalFotSimProg C (((pvwOTSimAt F (d κ) κ C).handle nq).run stS) fSt).map
        (fun x => (x.1.1, (x.1.2, x.2))) := by
  dsimp only [pvwSimFromInit]
  erw [execMachine_handle_inr (fot Bool).toProtocol (pvwOTSim F d) κ C nq (stS, fSt),
    Machine.closeEval_map]
  exact congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem idealStep_closeEval_eq {F : DecodablePrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool) :
    Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt)) =
      (evalFotSimProg C (((pvwOTSimAtIdeal F (d κ) C).handle nq).run stS) fSt).map
        (fun x => (x.1.1, (x.1.2, x.2))) := by
  change pvwIdealStep F d κ C (.inr nq) (stS, fSt) = _
  rw [pvwIdealStep_inr]
  exact congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem simStep_bind_eq {α : Type} {F : DecodablePrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool)
    (k : PVWExecSpec (.inr nq) × (PVWSimState × OTState Bool) → PMF α) :
    (Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt))).bind k =
      (evalFotSimProg C (((pvwOTSimAt F (d κ) κ C).handle nq).run stS) fSt).bind
        fun x => k (x.1.1, (x.1.2, x.2)) := by
  rw [simStep_closeEval_eq]; erw [PMF.bind_map]; rfl

private theorem idealStep_bind_eq {α : Type} {F : DecodablePrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool)
    (k : PVWExecSpec (.inr nq) × (PVWSimState × OTState Bool) → PMF α) :
    (Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt))).bind k =
      (evalFotSimProg C (((pvwOTSimAtIdeal F (d κ) C).handle nq).run stS) fSt).bind
        fun x => k (x.1.1, (x.1.2, x.2)) := by
  rw [idealStep_closeEval_eq]; erw [PMF.bind_map]; rfl

private theorem closeTo_simStep_det {α : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ : ℕ} {C : Finset (Fin 2)} {s₀ : PVWSimState}
    {q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (r : PVWExecSpec q) {s₁ s₂ st₁' st₂' : PVWSimState × OTState Bool}
    {k₁ k₂ : PVWExecSpec q × (PVWSimState × OTState Bool) → PMF α}
    (h1 : Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle q).run s₁) = PMF.pure (r, st₁'))
    (h2 : Machine.closeEval (((pvwIdealFromInit F d κ C s₀).handle q).run s₂) = PMF.pure (r, st₂'))
    (hk : CloseTo (k₁ (r, st₁')) (k₂ (r, st₂')) (pvwSimBudget C κ st₂'.1))
    (hle : pvwSimBudget C κ st₂'.1 ≤ pvwSimBudget C κ s₂.1) :
    CloseTo ((Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle q).run s₁)).bind k₁)
      ((Machine.closeEval (((pvwIdealFromInit F d κ C s₀).handle q).run s₂)).bind k₂)
      (pvwSimBudget C κ s₂.1) := by
  rw [h1, h2]; erw [PMF.pure_bind, PMF.pure_bind]
  exact hk.mono hle

private theorem sanitize_simCT_canon {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {stS : PVWSimState} (hst : PVWSimCanonInv F desc stS) (ct : PVWSendMsg) :
    sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
        { stS with simCT := some ct } =
      { stS with simCT := some (pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        ct) } := by
  have hcl := hst.sanitize
  cases stS
  simp only [sanitizePVWSimState, PVWSimState.mk.injEq] at hcl ⊢
  exact ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, rfl, trivial⟩

private theorem closeTo_samplePK_corrupt0 {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (h0 : (0 : Fin 2) ∈ C) (stS : PVWSimState) (hst : PVWSimCanonInv F desc stS)
    (hpk : stS.simPK = none) (rd : Bool) {f g : PVWRecvMsg × ℕ × PVWSimState → PMF α}
    (hfg : ∀ w : ZMod (F.order desc),
      let pk : PVWRecvMsg := ⟨F.encode desc (w • F.generator desc),
        F.encode desc ((w * (stS.alpha : ZMod (F.order desc))) • F.generator desc)⟩
      let st' : PVWSimState := { stS with simPK := some ⟨pk, w.val⟩, recDone := rd }
      PVWSimCanonInv F desc st' →
      CloseTo (f (pk, w.val, st')) (g (pk, w.val, st')) (pvwSimBudget C κ st')) :
    let Fp := F.toPrimeOrderGroupFamily; let q := F.order desc
    let wg := F.encode desc (F.generator desc)
    CloseTo
      ((Fp.sampleExp κ desc).eval.bind fun w =>
        let w' := w % q
        let pk : PVWRecvMsg :=
          { a := F.smul (desc, w', wg), b := F.smul (desc, (w' * stS.alpha) % q, wg) }
        f (pk, w', sanitizePVWSimState (Fp.elemLenBound desc) q
          { stS with simPK := some ⟨pk, w'⟩, recDone := rd }))
      ((pvwUnifExp q).eval.bind fun w =>
        let pk : PVWRecvMsg := { a := F.smul (desc, w, wg), b := F.smul (desc, w, stS.crs.h) }
        g (pk, w, { stS with simPK := some ⟨pk, w⟩, recDone := rd }))
      (pvwSimBudget C κ stS) := by
  intro Fp q wg
  let pkOf : ZMod q → PVWRecvMsg := fun w =>
    ⟨F.encode desc (w • F.generator desc),
      F.encode desc ((w * (stS.alpha : ZMod q)) • F.generator desc)⟩
  let mkS : ZMod q → PVWSimState := fun w =>
    { stS with simPK := some ⟨pkOf w, w.val⟩, recDone := rd }
  have hinv : ∀ w : ZMod q, PVWSimCanonInv F desc (mkS w) := fun w =>
    { hst with hpk := (fun sp h => by
        simp only [mkS, Option.some.injEq] at h; subst h; exact ⟨⟨_, _, rfl⟩, w.val_lt⟩) }
  have hL : ∀ w : ℕ,
      let w' := w % q
      let pk : PVWRecvMsg :=
        { a := F.smul (desc, w', wg), b := F.smul (desc, (w' * stS.alpha) % q, wg) }
      (pk, w', sanitizePVWSimState (Fp.elemLenBound desc) q
          { stS with simPK := some ⟨pk, w'⟩, recDone := rd }) =
        (pkOf (w : ZMod q), (w : ZMod q).val, mkS (w : ZMod q)) := fun w => by
    have hpkEq : (⟨F.smul (desc, w % q, wg),
        F.smul (desc, (w % q * stS.alpha) % q, wg)⟩ : PVWRecvMsg) = pkOf (w : ZMod q) := by
      dsimp only [pkOf, wg, q]
      simp only [← ZMod.val_natCast, F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val]
      congr 2; simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    have hwq : w % q = (w : ZMod q).val := (ZMod.val_natCast (n := q) w).symm
    dsimp only; rw [hpkEq, hwq, (hinv (w : ZMod q)).sanitize]
  have hR : ∀ w : ZMod q,
      let pk : PVWRecvMsg := { a := F.smul (desc, w.val, wg), b := F.smul (desc, w.val, stS.crs.h) }
      (pk, w.val, { stS with simPK := some { pk := pk, trap := w.val }, recDone := rd }) =
        (pkOf w, w.val, mkS w) := fun w => by
    have hb : F.smul (desc, w.val, stS.crs.h) =
        F.encode desc ((w * (stS.alpha : ZMod q)) • F.generator desc) := by
      rw [hst.hcrsH, F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val, smul_smul]
    dsimp only [pkOf, mkS, wg]
    simp only [F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val, hb]
  have hR' :
      ((pvwUnifExp q).eval.bind fun w =>
        let pkR : PVWRecvMsg := { a := F.smul (desc, w, wg), b := F.smul (desc, w, stS.crs.h) }
        g (pkR, w, { stS with simPK := some { pk := pkR, trap := w }, recDone := rd })) =
        (pvwUnifExp q).eval.bind fun w =>
          g (pkOf (w : ZMod q), (w : ZMod q).val, mkS (w : ZMod q)) := by
    simp only [bind_eval_pvwUnifExp, hR, ZMod.natCast_zmod_val]
  rw [← pvwSimBudget_add_simPK_eq h1 stS hpk ⟨{ a := [], b := [] }, 0⟩]
  simp only [h0, ↓reduceIte, hL]
  rw [hR']
  exact closeTo_sampleExp_unif F desc κ
    (fun w => f (pkOf w, w.val, mkS w)) (fun w => g (pkOf w, w.val, mkS w))
    fun w => (hfg w (hinv w)).mono (by simp [pvwSimBudget])

private theorem closeTo_samplePK_honest0 {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (h0 : (0 : Fin 2) ∉ C) (stS : PVWSimState) (hst : PVWSimCanonInv F desc stS)
    (hpk : stS.simPK = none) {f g : PVWRecvMsg → PVWSimState → PMF α}
    (hfg : ∀ w₁ w₂ : ZMod (F.order desc),
      let pk : PVWRecvMsg := ⟨F.encode desc (w₁ • F.generator desc),
        F.encode desc (w₂ • F.generator desc)⟩
      let st' : PVWSimState := { stS with simPK := some ⟨pk, 0⟩ }
      PVWSimCanonInv F desc st' →
      CloseTo (f pk st') (g pk st') (pvwSimBudget C κ st')) :
    let Fp := F.toPrimeOrderGroupFamily; let q := F.order desc
    let wg := F.encode desc (F.generator desc)
    CloseTo
      ((Fp.sampleExp κ desc).eval.bind fun w₁ => (Fp.sampleExp κ desc).eval.bind fun w₂ =>
        let pk : PVWRecvMsg := { a := F.smul (desc, w₁ % q, wg), b := F.smul (desc, w₂ % q, wg) }
        f pk { stS with simPK := some ⟨pk, 0⟩ })
      ((pvwUnifExp q).eval.bind fun w₁ => (pvwUnifExp q).eval.bind fun w₂ =>
        let pk : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
        g pk { stS with simPK := some ⟨pk, 0⟩ })
      (pvwSimBudget C κ stS) := by
  intro Fp q wg
  let pkOf : ZMod q → ZMod q → PVWRecvMsg := fun w₁ w₂ =>
    ⟨F.encode desc (w₁ • F.generator desc), F.encode desc (w₂ • F.generator desc)⟩
  let mkS : ZMod q → ZMod q → PVWSimState := fun w₁ w₂ =>
    { stS with simPK := some ⟨pkOf w₁ w₂, 0⟩ }
  have hinv : ∀ w₁ w₂ : ZMod q, PVWSimCanonInv F desc (mkS w₁ w₂) := fun w₁ w₂ =>
    { hst with hpk := (fun sp h => by
        simp only [mkS, Option.some.injEq] at h; subst h
        exact ⟨⟨_, _, rfl⟩, (F.prime_order desc).pos⟩) }
  have hpkL : ∀ w₁ w₂ : ℕ,
      ({ a := F.smul (desc, w₁ % q, wg), b := F.smul (desc, w₂ % q, wg) } : PVWRecvMsg) =
        pkOf (w₁ : ZMod q) (w₂ : ZMod q) := fun w₁ w₂ => by
    dsimp only [pkOf, wg, q]
    simp only [← ZMod.val_natCast, F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val]
  have hpkR : ∀ w₁ w₂ : ZMod q,
      ({ a := F.smul (desc, w₁.val, wg), b := F.smul (desc, w₂.val, wg) } : PVWRecvMsg) =
        pkOf w₁ w₂ := fun w₁ w₂ => by
    dsimp only [pkOf, wg]
    simp only [F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val]
  have hR' :
      ((pvwUnifExp q).eval.bind fun w₁ => (pvwUnifExp q).eval.bind fun w₂ =>
        let pkR : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
        g pkR { stS with simPK := some ⟨pkR, 0⟩ }) =
        (pvwUnifExp q).eval.bind fun w₁ => (pvwUnifExp q).eval.bind fun w₂ =>
          g (pkOf (w₁ : ZMod q) (w₂ : ZMod q)) (mkS (w₁ : ZMod q) (w₂ : ZMod q)) := by
    simp only [bind_eval_pvwUnifExp, hpkR, ZMod.natCast_zmod_val]; rfl
  rw [← pvwSimBudget_add_simPK_eq h1 stS hpk ⟨{ a := [], b := [] }, 0⟩]
  simp only [h0, ↓reduceIte, hpkL]
  rw [hR']
  exact closeTo_sampleExp_iid2 F desc κ
    (fun w₁ w₂ => f (pkOf w₁ w₂) (mkS w₁ w₂)) (fun w₁ w₂ => g (pkOf w₁ w₂) (mkS w₁ w₂))
    fun w₁ w₂ => hfg w₁ w₂ (hinv w₁ w₂)

private theorem closeTo_simStep_det_inr {α : Type}
    {nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (s₀ : PVWSimState) (stS : PVWSimState) (fSt : OTState Bool)
    (hst : PVWSimCanonInv F (d κ) stS)
    (r : RoutedNetR (OTOutput Bool) PVWFullNetR)
    (hsim : ((pvwOTSimAt F (d κ) κ C).handle nq).run stS = pure (r, stS))
    (hideal : ((pvwOTSimAtIdeal F (d κ) C).handle nq).run stS = pure (r, stS))
    {k₁ k₂ : PVWExecSpec (.inr nq) × (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt))).bind k₁)
      ((Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) :=
  closeTo_simStep_det r
    (by
      rw [simStep_closeEval_eq, hsim]
      erw [evalFotSimProg_pure, PMF.pure_map]
      rfl)
    (by
      rw [idealStep_closeEval_eq, hideal]
      erw [evalFotSimProg_pure, PMF.pure_map]
      rfl)
    (hk _ _ _ rfl hst) le_rfl

private theorem closeTo_simStep_readPK {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (stS : PVWSimState) (fSt : OTState Bool) (hst : PVWSimCanonInv F (d κ) stS)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl .readPK))) × (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle
        (.inr (.inr (.inl .readPK)))).run (stS, fSt))).bind k₁)
      ((Machine.closeEval (((pvwIdealFromInit F d κ C s₀).handle
        (.inr (.inr (.inl .readPK)))).run (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl (.pk none)))
      (by simp only [pvwOTSimAt, hst.sanitize, h1, ↓reduceIte, StateT.run])
      (by simp only [pvwOTSimAtIdeal, h1, ↓reduceIte, StateT.run]) hk
  · cases hpk : stS.simPK with
    | some sp =>
      exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl (.pk (some sp.pk))))
        (by simp only [pvwOTSimAt, hst.sanitize, h1, ↓reduceIte, hpk, StateT.run])
        (by simp only [pvwOTSimAtIdeal, h1, ↓reduceIte, hpk, StateT.run]) hk
    | none =>
      rw [simStep_bind_eq, idealStep_bind_eq]
      simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, h1, ↓reduceIte, hpk, StateT.run,
        evalFotSimProg_bind, PMF.bind_bind]
      refine CloseTo.bind_right _ fun ⟨r, fSt'⟩ _ => ?_
      rcases r with _ | br
      · dsimp only
        simp only [evalFotSimProg_pure, PMF.pure_bind]
        exact hk _ _ _ rfl hst
      · cases br with
        | status sr =>
          dsimp only
          by_cases hrr : sr.receiverReady = true
          · by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [hrr, ↓reduceIte, h0, evalFotSimProg_bind, evalFotSimProg_sample,
                evalFotSimProg_pure, pmf_norm]
              exact closeTo_samplePK_corrupt0 F (d κ) κ h1 h0 stS hst hpk stS.recDone
                (f := fun x => k₁ (.inr (.inl (.pk (some x.1))), (x.2.2, fSt')))
                (g := fun x => k₂ (.inr (.inl (.pk (some x.1))), (x.2.2, fSt')))
                fun _ hinv => (hk _ _ _ rfl hinv).mono le_rfl
            · simp only [hrr, ↓reduceIte, h0, evalFotSimProg_bind, evalFotSimProg_sample,
                evalFotSimProg_pure, pmf_norm]
              exact closeTo_samplePK_honest0 F (d κ) κ h1 h0 stS hst hpk
                (f := fun pk st' => k₁ (.inr (.inl (.pk (some pk))),
                  (sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
                    (F.order (d κ)) st', fSt')))
                (g := fun pk st' => k₂ (.inr (.inl (.pk (some pk))), (st', fSt')))
                fun _ _ hinv => hk _ _ _ (by rw [hinv.sanitize]) hinv
          · have hrrF : sr.receiverReady = false := Bool.eq_false_iff.mpr hrr
            simp only [hrrF, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_bind]
            exact hk _ _ _ rfl hst
        | _ =>
          dsimp only
          simp only [evalFotSimProg_pure, PMF.pure_bind]
          exact hk _ _ _ rfl hst

private theorem closeTo_simStep_deliverPK_corrupt1 {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (s₀ : PVWSimState) (pk : PVWRecvMsg) (stS : PVWSimState) (fSt : OTState Bool)
    (hst : PVWSimCanonInv F (d κ) stS) (hct : stS.simCT = none)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverPK pk)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverPK pk))))).run
          (stS, fSt))).bind k₁)
      ((Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverPK pk))))).run
          (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  by_cases hv : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = true
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨ga, hga⟩ := (F.isElem_eq_true_iff (d κ) pk.a).mp ha
    obtain ⟨gb, hgb⟩ := (F.isElem_eq_true_iff (d κ) pk.b).mp hb
    have hpkEq : pk = { a := F.encode (d κ) ga, b := F.encode (d κ) gb } := by
      cases pk
      simp only [PVWRecvMsg.mk.injEq]
      exact ⟨hga.symm, hgb.symm⟩
    rw [simStep_bind_eq, idealStep_bind_eq]
    simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, h0, hct, h1, ↓reduceIte, hv, StateT.run,
      evalFotSimProg_bind, PMF.bind_bind]
    refine CloseTo.bind_right _ fun ⟨r, fSt1⟩ _ => ?_
    rcases r with _ | br
    · dsimp only
      simp only [evalFotSimProg_pure, PMF.pure_bind]
      exact hk _ _ _ rfl hst
    · cases br with
      | status sr =>
        dsimp only
        by_cases hsr : sr.senderReady = true
        · simp only [hsr, ↓reduceIte, evalFotSimProg_bind, PMF.bind_bind]
          refine CloseTo.bind_right _ fun ⟨_, fSt2⟩ _ => ?_
          refine CloseTo.bind_right _ fun ⟨_, fSt3⟩ _ => ?_
          refine CloseTo.bind_right _ fun ⟨rq, fSt4⟩ _ => ?_
          simp only [evalFotSimProg_sample, evalFotSimProg_pure, pmf_norm,
            sanitize_simCT_canon hst, hpkEq]
          rw [← pvwSimBudget_add_simCT_eq h0 stS hct ⟨⟨[], []⟩, ⟨[], []⟩⟩]
          let bit := match rq with | Sum.inl (some (.delivered b)) => b | _ => false
          let msgs : OTMessages Bool :=
            if pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) stS.alpha
                { a := F.encode (d κ) ga, b := F.encode (d κ) gb } = true
            then { m₀ := false, m₁ := bit } else { m₀ := bit, m₁ := false }
          refine closeTo_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily (d κ) κ hst.hcrs ga gb
            msgs (ε := pvwSimBudget C κ { stS with simCT := some ⟨⟨[], []⟩, ⟨[], []⟩⟩ })
            (fun ct => k₁ ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
              ({ stS with simCT := some ct }, fSt4)))
            (fun ct => k₂ ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
              ({ stS with simCT := some ct }, fSt4)))
            fun ct hbd => (hk _ _ _ rfl ({ hst with
              hct := (fun c hc => by cases hc; exact hbd) } :
              PVWSimCanonInv F (d κ) { stS with simCT := some ct })).mono rfl.le
        · have hsrF : sr.senderReady = false := Bool.eq_false_iff.mpr hsr
          simp only [hsrF, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_bind]
          exact hk _ _ _ rfl hst
      | _ =>
        dsimp only
        simp only [evalFotSimProg_pure, PMF.pure_bind]
        exact hk _ _ _ rfl hst
  · have hvF : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = false :=
      Bool.eq_false_iff.mpr hv
    exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl .ack))
      (by simp only [pvwOTSimAt, hst.sanitize, h0, ↓reduceIte, hct, h1, hvF, Bool.false_eq_true,
        StateT.run])
      (by simp only [pvwOTSimAtIdeal, h0, ↓reduceIte, hct, h1, hvF, Bool.false_eq_true, StateT.run])
      hk

private theorem closeTo_simStep_deliverPK_honest1_some {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (pk : PVWRecvMsg) (stS : PVWSimState) (fSt : OTState Bool)
    (hst : PVWSimCanonInv F desc stS) {sp : PVWSimPK} (hpk : stS.simPK = some sp)
    (hct : stS.simCT = none)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverPK pk)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F desc s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((evalFotSimProg C (if pk = sp.pk then do
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPairSampled F.toPrimeOrderGroupFamily desc κ stS.crs sp.pk
              ⟨false, false⟩)
          pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
            sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
              { stS with simCT := some ct })
        else pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
          sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) stS))
        fSt).bind fun x => k₁ (x.1.1, (x.1.2, x.2)))
      ((evalFotSimProg C (if pk = sp.pk then do
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPair F.toPrimeOrderGroupFamily desc stS.crs sp.pk ⟨false, false⟩)
          pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
            { stS with simCT := some ct })
        else pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR), stS)) fSt).bind
        fun x => k₂ (x.1.1, (x.1.2, x.2)))
      (pvwSimBudget C κ stS) := by
  by_cases heq : pk = sp.pk
  · obtain ⟨⟨ga, gb, hpkEq⟩, _⟩ := hst.hpk sp hpk
    simp only [heq, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure,
      pmf_norm, sanitize_simCT_canon hst, hpkEq]
    rw [← pvwSimBudget_add_simCT_eq h0 stS hct ⟨⟨[], []⟩, ⟨[], []⟩⟩]
    exact closeTo_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily desc κ hst.hcrs ga gb
      ⟨false, false⟩ (ε := pvwSimBudget C κ { stS with simCT := some ⟨⟨[], []⟩, ⟨[], []⟩⟩ })
      (fun ct => k₁ ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
        ({ stS with simCT := some ct }, fSt)))
      (fun ct => k₂ ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
        ({ stS with simCT := some ct }, fSt)))
      fun ct hbd => (hk _ _ _ rfl ({ hst with
        hct := (fun c hc => by cases hc; exact hbd) } :
        PVWSimCanonInv F desc { stS with simCT := some ct })).mono rfl.le
  · simp only [heq, ↓reduceIte, evalFotSimProg_pure, PMF.pure_bind, hst.sanitize]
    exact hk _ _ _ rfl hst

private theorem closeTo_simStep_deliverPK_honest1_none {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∉ C) (pk : PVWRecvMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (hst : PVWSimCanonInv F desc stS) (hpk : stS.simPK = none)
    (hct : stS.simCT = none)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverPK pk)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F desc s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    let Fp := F.toPrimeOrderGroupFamily; let q := F.order desc
    let wg := F.encode desc (F.generator desc)
    CloseTo
      ((Fp.sampleExp κ desc).eval.bind fun w₁ => (Fp.sampleExp κ desc).eval.bind fun w₂ =>
        let pk' : PVWRecvMsg := { a := F.smul (desc, w₁ % q, wg), b := F.smul (desc, w₂ % q, wg) }
        (evalFotSimProg C (if pk = pk' then do
            let ct ← ProbOracleComp.sample
              (pvwSampleEncPairSampled Fp desc κ stS.crs pk' ⟨false, false⟩)
            pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
              sanitizePVWSimState (Fp.elemLenBound desc) q
                { stS with simPK := some ⟨pk', 0⟩, simCT := some ct })
          else pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
            sanitizePVWSimState (Fp.elemLenBound desc) q
              { stS with simPK := some ⟨pk', 0⟩ })) fSt).bind
          fun x => k₁ (x.1.1, (x.1.2, x.2)))
      ((pvwUnifExp q).eval.bind fun w₁ => (pvwUnifExp q).eval.bind fun w₂ =>
        let pk' : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
        (evalFotSimProg C (if pk = pk' then do
            let ct ← ProbOracleComp.sample
              (pvwSampleEncPair Fp desc stS.crs pk' ⟨false, false⟩)
            pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
              { stS with simPK := some ⟨pk', 0⟩, simCT := some ct })
          else pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
            { stS with simPK := some ⟨pk', 0⟩ })) fSt).bind
          fun x => k₂ (x.1.1, (x.1.2, x.2)))
      (pvwSimBudget C κ stS) := by
  intro Fp q wg
  let f : PVWRecvMsg → PVWSimState → PMF α := fun pk' st' =>
    (evalFotSimProg C (if pk = pk' then do
        let ct ← ProbOracleComp.sample
          (pvwSampleEncPairSampled Fp desc κ stS.crs pk' ⟨false, false⟩)
        pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
          sanitizePVWSimState (Fp.elemLenBound desc) q { st' with simCT := some ct })
      else pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
        sanitizePVWSimState (Fp.elemLenBound desc) q st')) fSt).bind
      fun x => k₁ (x.1.1, (x.1.2, x.2))
  let g : PVWRecvMsg → PVWSimState → PMF α := fun pk' st' =>
    (evalFotSimProg C (if pk = pk' then do
        let ct ← ProbOracleComp.sample (pvwSampleEncPair Fp desc stS.crs pk' ⟨false, false⟩)
        pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
          { st' with simCT := some ct })
      else pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR), st')) fSt).bind
      fun x => k₂ (x.1.1, (x.1.2, x.2))
  refine closeTo_samplePK_honest0 F desc κ h1 h0 stS hst hpk (f := f) (g := g)
    fun w₁ w₂ hinv => ?_
  exact closeTo_simStep_deliverPK_honest1_some F desc κ h0 pk _ fSt hinv rfl hct hk

private theorem closeTo_simStep_deliverPK {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (pk : PVWRecvMsg) (stS : PVWSimState) (fSt : OTState Bool)
    (hst : PVWSimCanonInv F (d κ) stS)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverPK pk)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverPK pk))))).run
          (stS, fSt))).bind k₁)
      ((Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverPK pk))))).run
          (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl .ack))
      (by simp only [pvwOTSimAt, hst.sanitize, h0, ↓reduceIte, StateT.run])
      (by simp only [pvwOTSimAtIdeal, h0, ↓reduceIte, StateT.run]) hk
  · cases hct : stS.simCT with
    | some _ =>
      exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl .ack))
        (by simp only [pvwOTSimAt, hst.sanitize, h0, ↓reduceIte, hct, StateT.run])
        (by simp only [pvwOTSimAtIdeal, h0, ↓reduceIte, hct, StateT.run]) hk
    | none =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · exact closeTo_simStep_deliverPK_corrupt1 F d κ h0 h1 s₀ pk stS fSt hst hct hk
      · rw [simStep_bind_eq, idealStep_bind_eq]
        simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, h0, ↓reduceIte, hct, h1,
          StateT.run, evalFotSimProg_bind, PMF.bind_bind]
        refine CloseTo.bind_right _ fun ⟨r, fSt1⟩ _ => ?_
        rcases r with _ | br
        · dsimp only
          simp only [evalFotSimProg_pure, PMF.pure_bind]
          exact hk _ _ _ rfl hst
        · cases br with
          | status sr =>
            dsimp only
            by_cases hboth : (sr.senderReady && sr.receiverReady) = true
            · simp only [hboth, ↓reduceIte]
              cases hpk : stS.simPK with
              | some sp =>
                simp only [evalFotSimProg_bind, evalFotSimProg_pure, PMF.pure_bind]
                exact closeTo_simStep_deliverPK_honest1_some F (d κ) κ h0 pk stS fSt1 hst hpk hct
                  hk
              | none =>
                simp only [evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure,
                  pmf_norm]
                have hstSim : ∀ pk' : PVWRecvMsg,
                    ({ crs := stS.crs, alpha := stS.alpha, y := stS.y,
                       simPK := some ⟨pk', 0⟩, recDone := stS.recDone } : PVWSimState) =
                      { stS with simPK := some ⟨pk', 0⟩ } :=
                  fun _ => by cases stS; cases hct; rfl
                simp only [hstSim]
                exact closeTo_simStep_deliverPK_honest1_none F (d κ) κ h1 h0 pk stS fSt1 hst hpk
                  hct hk
            · have hbothF : (sr.senderReady && sr.receiverReady) = false :=
                Bool.eq_false_iff.mpr hboth
              simp only [hbothF, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_bind]
              exact hk _ _ _ rfl hst
          | _ =>
            dsimp only
            simp only [evalFotSimProg_pure, PMF.pure_bind]
            exact hk _ _ _ rfl hst

private theorem closeTo_simStep_deliverCT_corrupt0_none {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∈ C) (ct : PVWSendMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (hst : PVWSimCanonInv F (d κ) stS) (hpk : stS.simPK = none)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverCT ct)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    let desc := d κ; let Fp := F.toPrimeOrderGroupFamily; let q := F.order desc
    let wg := F.encode desc (F.generator desc)
    CloseTo
      ((evalFotSimProg C (do
          let w ← ProbOracleComp.sample (Fp.sampleExp κ desc)
          let w' := w % q
          let pk : PVWRecvMsg :=
            { a := F.smul (desc, w', wg), b := F.smul (desc, (w' * stS.alpha) % q, wg) }
          let m₀ := pvwDecrypt Fp desc false w' ct
          let m₁ := pvwDecrypt Fp desc true ((w' + q - stS.y) % q) ct
          let _ ← queryNet (.inl (0, .send ⟨m₀, m₁⟩))
          let _ ← queryNet (.inr .deliver)
          pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
            sanitizePVWSimState (Fp.elemLenBound desc) q
              { stS with simPK := some ⟨pk, w'⟩, recDone := true })) fSt).bind
        fun x => k₁ (x.1.1, (x.1.2, x.2)))
      ((evalFotSimProg C (do
          let w ← ProbOracleComp.sample (pvwUnifExp q)
          let pk : PVWRecvMsg := { a := F.smul (desc, w, wg), b := F.smul (desc, w, stS.crs.h) }
          let m₀ := pvwDecrypt Fp desc false w ct
          let m₁ := pvwDecrypt Fp desc true ((w + q - stS.y) % q) ct
          let _ ← queryNet (.inl (0, .send ⟨m₀, m₁⟩))
          let _ ← queryNet (.inr .deliver)
          pure ((.inr (.inl .ack) : RoutedNetR (OTOutput Bool) PVWFullNetR),
            { stS with simPK := some ⟨pk, w⟩, recDone := true })) fSt).bind
        fun x => k₂ (x.1.1, (x.1.2, x.2)))
      (pvwSimBudget C κ stS) := by
  intro desc Fp q wg
  simp only [evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure, pmf_norm]
  refine closeTo_samplePK_corrupt0 F desc κ h1 h0 stS hst hpk true
    (f := fun x =>
      (evalFotSimProg C (queryNet (.inl (0, .send
        ⟨pvwDecrypt Fp desc false x.2.1 ct,
          pvwDecrypt Fp desc true ((x.2.1 + q - stS.y) % q) ct⟩))) fSt).bind fun y =>
        (evalFotSimProg C (queryNet (.inr .deliver)) y.2).bind fun z =>
          k₁ (.inr (.inl .ack), (x.2.2, z.2)))
    (g := fun x =>
      (evalFotSimProg C (queryNet (.inl (0, .send
        ⟨pvwDecrypt Fp desc false x.2.1 ct,
          pvwDecrypt Fp desc true ((x.2.1 + q - stS.y) % q) ct⟩))) fSt).bind fun y =>
        (evalFotSimProg C (queryNet (.inr .deliver)) y.2).bind fun z =>
          k₂ (.inr (.inl .ack), (x.2.2, z.2)))
    fun _ hinv => ?_
  refine CloseTo.bind_right _ fun ⟨_, fSt2⟩ _ => CloseTo.bind_right _ fun ⟨_, fSt3⟩ _ => ?_
  exact hk _ _ _ rfl hinv

private theorem closeTo_simStep_deliverCT_corrupt0 {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∈ C) (s₀ : PVWSimState) (ct : PVWSendMsg)
    (stS : PVWSimState) (fSt : OTState Bool) (hst : PVWSimCanonInv F (d κ) stS)
    (hdone : stS.recDone = false)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverCT ct)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverCT ct))))).run
          (stS, fSt))).bind k₁)
      ((Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverCT ct))))).run
          (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  rw [simStep_bind_eq, idealStep_bind_eq]
  simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, h1, hdone, h0, decide_false,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, StateT.run, evalFotSimProg_bind, PMF.bind_bind]
  refine CloseTo.bind_right _ fun ⟨r, fSt1⟩ _ => ?_
  rcases r with _ | br
  · dsimp only
    simp only [evalFotSimProg_pure, PMF.pure_bind]
    exact hk _ _ _ rfl hst
  · cases br with
    | status sr =>
      dsimp only
      by_cases hrr : sr.receiverReady = true
      · simp only [hrr, ↓reduceIte]
        cases hpk : stS.simPK with
        | some sp =>
          have hst' : PVWSimCanonInv F (d κ) { stS with recDone := true } :=
            { hst with hpk := hst.hpk }
          simp only [evalFotSimProg_bind, evalFotSimProg_pure, PMF.pure_bind, PMF.bind_bind]
          refine CloseTo.bind_right _ fun ⟨_, fSt2⟩ _ => CloseTo.bind_right _ fun ⟨_, fSt3⟩ _ => ?_
          refine (hk _ _ _ ?_ hst').mono (pvwSimBudget_mono_recDone stS)
          exact Prod.ext hst'.sanitize rfl
        | none =>
          exact closeTo_simStep_deliverCT_corrupt0_none F d κ h1 h0 ct stS fSt1 hst hpk hk
      · have hrrF : sr.receiverReady = false := Bool.eq_false_iff.mpr hrr
        simp only [hrrF, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_bind]
        exact hk _ _ _ rfl hst
    | _ =>
      dsimp only
      simp only [evalFotSimProg_pure, PMF.pure_bind]
      exact hk _ _ _ rfl hst

private theorem closeTo_simStep_deliverCT {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) (ct : PVWSendMsg)
    (stS : PVWSimState) (fSt : OTState Bool) (hst : PVWSimCanonInv F (d κ) stS)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverCT ct)))) ×
      (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverCT ct))))).run
          (stS, fSt))).bind k₁)
      ((Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inr (.inr (.inl (.deliverCT ct))))).run
          (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  by_cases hg : (decide ((1 : Fin 2) ∈ C) || stS.recDone) = true
  · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl .ack))
      (by simp only [pvwOTSimAt, hst.sanitize, hg, ↓reduceIte, StateT.run])
      (by simp only [pvwOTSimAtIdeal, hg, ↓reduceIte, StateT.run]) hk
  · have hgF : (decide ((1 : Fin 2) ∈ C) || stS.recDone) = false := Bool.eq_false_iff.mpr hg
    obtain ⟨h1d, hdone⟩ := Bool.or_eq_false_iff.mp hgF
    have h1 : (1 : Fin 2) ∉ C := decide_eq_false_iff_not.mp h1d
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact closeTo_simStep_deliverCT_corrupt0 F d κ h1 h0 s₀ ct stS fSt hst hdone hk
    · by_cases hmatch : (stS.simCT == some ct) = true
      · have hst' : PVWSimCanonInv F (d κ) { stS with recDone := true } :=
          { hst with hpk := hst.hpk }
        rw [simStep_bind_eq, idealStep_bind_eq]
        simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, hgF, h0, hmatch,
          Bool.false_eq_true, ↓reduceIte, StateT.run, evalFotSimProg_bind, evalFotSimProg_pure,
          PMF.pure_bind, PMF.bind_bind, hst'.sanitize]
        exact CloseTo.bind_right _ fun ⟨_, fSt1⟩ _ =>
          (hk _ _ _ rfl hst').mono (pvwSimBudget_mono_recDone stS)
      · have hmatchF : (stS.simCT == some ct) = false := Bool.eq_false_iff.mpr hmatch
        exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl .ack))
          (by simp only [pvwOTSimAt, hst.sanitize, hgF, h0, hmatchF, Bool.false_eq_true,
            ↓reduceIte, StateT.run])
          (by simp only [pvwOTSimAtIdeal, hgF, h0, hmatchF, Bool.false_eq_true, ↓reduceIte,
            StateT.run]) hk

private theorem closeTo_simStep_inl {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (i : Fin 2) (x : OTInput Bool) (stS : PVWSimState) (fSt : OTState Bool)
    (hst : PVWSimCanonInv F (d κ) stS)
    {k₁ k₂ : PVWExecSpec (.inl (i, x)) × (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval
        (((pvwSimFromInit F d κ C s₀).handle (.inl (i, x))).run (stS, fSt))).bind k₁)
      ((Machine.closeEval
        (((pvwIdealFromInit F d κ C s₀).handle (.inl (i, x))).run (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  by_cases hi : i ∈ C
  · refine closeTo_simStep_det (none : Option (OTOutput Bool)) ?_ ?_ (hk _ _ _ rfl hst) le_rfl
    · dsimp only [pvwSimFromInit]; erw [execMachine_handle_inl_of_mem _ _ _ _ hi]
      simp only [StateT.run]; exact Machine.closeEval_pure _
    · dsimp only [pvwIdealFromInit]; erw [execMachine_handle_inl_of_mem _ _ _ _ hi]
      simp only [StateT.run]; exact Machine.closeEval_pure _
  · have hEq :
        Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle (.inl (i, x))).run (stS, fSt)) =
          Machine.closeEval
            (((pvwIdealFromInit F d κ C s₀).handle (.inl (i, x))).run (stS, fSt)) := by
      simp only [pvwSimFromInit, pvwIdealFromInit]; rfl
    rw [hEq]
    refine CloseTo.bind_right _ fun ⟨r, ⟨stS', fSt'⟩⟩ hr => ?_
    have hstEq : stS' = stS := by
      dsimp only [pvwIdealFromInit] at hr
      erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.mem_support_closeEval_map] at hr
      rcases hr with ⟨_, _, h⟩; cases h; rfl
    subst hstEq; exact hk r (stS', fSt') (stS', fSt') rfl hst

private theorem closeTo_simStep_abort {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (stS : PVWSimState) (fSt : OTState Bool) (hst : PVWSimCanonInv F (d κ) stS)
    {k₁ k₂ : PVWExecSpec (.inr (.inr (.inl .abort))) × (PVWSimState × OTState Bool) → PMF α}
    (hk : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
      CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1)) :
    CloseTo
      ((Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle (.inr (.inr (.inl .abort)))).run
        (stS, fSt))).bind k₁)
      ((Machine.closeEval (((pvwIdealFromInit F d κ C s₀).handle (.inr (.inr (.inl .abort)))).run
        (stS, fSt))).bind k₂)
      (pvwSimBudget C κ stS) := by
  cases hg : decide ((1 : Fin 2) ∈ C) || stS.recDone with
  | true =>
    exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inl .ack))
      (by simp only [pvwOTSimAt, hst.sanitize, hg, ↓reduceIte, StateT.run])
      (by simp only [pvwOTSimAtIdeal, hg, ↓reduceIte, StateT.run]) hk
  | false =>
    have hst' : PVWSimCanonInv F (d κ) { stS with recDone := true } :=
      { hst with hpk := hst.hpk }
    rw [simStep_bind_eq, idealStep_bind_eq]
    simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, hg, Bool.false_eq_true, ↓reduceIte,
      StateT.run, evalFotSimProg_bind, evalFotSimProg_pure, PMF.pure_bind, PMF.bind_bind,
      hst'.sanitize]
    exact CloseTo.bind_right _ fun ⟨_, fSt1⟩ _ =>
      (hk _ _ _ rfl hst').mono (pvwSimBudget_mono_recDone stS)

private theorem closeTo_eval_run_pvwSimFromInit {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (hs₀ : PVWSimCanonInv F (d κ) s₀) (prog : ProbOracleComp PVWExecSpec β) :
    CloseTo ((pvwSimFromInit F d κ C s₀).run prog).eval
      ((pvwIdealFromInit F d κ C s₀).run prog).eval
      (pvwSimBudget C κ s₀) := by
  refine Machine.closeTo_eval_run (pvwSimFromInit F d κ C s₀) (pvwIdealFromInit F d κ C s₀)
    (fun s₁ s₂ => s₁ = s₂ ∧ PVWSimCanonInv F (d κ) s₂.1)
    (fun s => pvwSimBudget C κ s.1) (pvwSimBudget C κ s₀) prog ?_ ?_
  · intro k₁ k₂ hk
    change CloseTo ((PMF.pure (s₀, {})).bind k₁) ((PMF.pure (s₀, {})).bind k₂)
      (pvwSimBudget C κ s₀)
    erw [PMF.pure_bind, PMF.pure_bind]
    exact hk (s₀, {}) (s₀, {}) ⟨rfl, hs₀⟩
  · intro q s₁ ⟨stS, fSt⟩ k₁ k₂ ⟨hEq, hst⟩ hk
    subst s₁
    have hk' : ∀ r s₁' s₂', s₁' = s₂' → PVWSimCanonInv F (d κ) s₂'.1 →
        CloseTo (k₁ (r, s₁')) (k₂ (r, s₂')) (pvwSimBudget C κ s₂'.1) :=
      fun r s₁' s₂' heq hi => heq ▸ hk r s₁' s₂' ⟨heq, hi⟩
    rcases q with ⟨i, x⟩ | nq
    · exact closeTo_simStep_inl F d κ C s₀ i x stS fSt hst hk'
    · rcases nq with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
      · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inl none)
          (by simp only [pvwOTSimAt, hst.sanitize, StateT.run])
          (by simp only [pvwOTSimAtIdeal, StateT.run]) hk'
      · exact closeTo_simStep_readPK F d κ C s₀ stS fSt hst hk'
      · exact closeTo_simStep_deliverPK F d κ C s₀ pk stS fSt hst hk'
      · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst
          (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else stS.simCT))))
          (by simp only [pvwOTSimAt, hst.sanitize, StateT.run])
          (by simp only [pvwOTSimAtIdeal, StateT.run]) hk'
      · exact closeTo_simStep_deliverCT F d κ C s₀ ct stS fSt hst hk'
      · exact closeTo_simStep_abort F d κ C s₀ stS fSt hst hk'
      · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst
          (.inr (.inr (.inl (if (i : Fin 2) ∈ C then some stS.crs else none))))
          (by simp only [pvwOTSimAt, hst.sanitize, StateT.run])
          (by simp only [pvwOTSimAtIdeal, StateT.run]) hk'
      · exact closeTo_simStep_det_inr F d κ C s₀ stS fSt hst (.inr (.inr (.inr stS.crs)))
          (by simp only [pvwOTSimAt, hst.sanitize, StateT.run])
          (by simp only [pvwOTSimAtIdeal, StateT.run]) hk'

private noncomputable def pvwSimInitState (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) : PVWSimState :=
  { crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z, alpha := α.val, y := y.val }

private theorem pvwSimInitState_canonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) : PVWSimCanonInv F desc (pvwSimInitState F desc α y z) :=
  ⟨⟨α, y, z, rfl⟩, by simp [pvwSimInitState, crsOfExponents], α.val_lt, y.val_lt,
    (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem pvwSimInitState_eq_of_mod (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) :
    (⟨⟨F.smul (desc, α.val, F.encode desc (F.generator desc)),
        F.smul (desc, y.val, F.encode desc (F.generator desc)),
        F.smul (desc, z.val, F.encode desc (F.generator desc))⟩,
      α.val, y.val, none, none, false⟩ : PVWSimState) = pvwSimInitState F desc α y z := by
  dsimp only [pvwSimInitState, crsOfExponents]
  simp only [F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val]

private theorem pvwSimInitState_eq_ddh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) :
    (⟨⟨F.smul (desc, α.val, F.encode desc (F.generator desc)),
        F.smul (desc, y.val, F.encode desc (F.generator desc)),
        F.smul (desc, y.val, F.smul (desc, α.val, F.encode desc (F.generator desc)))⟩,
      α.val, y.val, none, none, false⟩ : PVWSimState) = pvwSimInitState F desc α y (α * y) := by
  dsimp only [pvwSimInitState, crsOfExponents]
  simp only [F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]

private theorem closeTo_simInit_corrupt1 (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C)
    (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    CloseTo
      ((pvwOTSimAt F (d κ) κ C).init.eval.bind fun s₀ =>
        ((pvwSimFromInit F d κ C s₀).run (Z κ z)).eval)
      ((pvwOTSimAtIdeal F (d κ) C).init.eval.bind fun s₀ =>
        ((pvwIdealFromInit F d κ C s₀).run (Z κ z)).eval)
      ((((3 : ℝ≥0) + 4) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let desc := d κ; let Fp := F.toPrimeOrderGroupFamily; let q := F.order desc
  let sOf := pvwSimInitState F desc
  have hC' : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true_iff.mpr hC.1, decide_eq_true_iff.mpr hC.2⟩
  dsimp only [pvwOTSimAt, pvwOTSimAtIdeal]
  simp only [hC', ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  have h3 : ((((3 : ℝ≥0) + 4) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) +
        pvwSimBudget C κ (sOf 0 0 0)) := by
    dsimp only [pvwSimBudget, sOf, pvwSimInitState]
    simp only [hC.1, hC.2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
      ← ENNReal.coe_add, ← add_div]
    congr 1; ring
  have hR :
      ((pvwUnifExp q).eval.bind fun α =>
        (pvwUnifExp q).eval.bind fun y => (pvwUnifExp q).eval.bind fun z' =>
          ((pvwIdealFromInit F d κ C ⟨⟨F.smul (desc, α, F.encode desc (F.generator desc)),
              F.smul (desc, y, F.encode desc (F.generator desc)),
              F.smul (desc, z', F.encode desc (F.generator desc))⟩, α, y,
              none, none, false⟩).run (Z κ z)).eval) =
      (pvwUnifExp q).eval.bind fun α => (pvwUnifExp q).eval.bind fun y =>
        (pvwUnifExp q).eval.bind fun z' =>
          ((pvwIdealFromInit F d κ C (sOf (α : ZMod q) (y : ZMod q) (z' : ZMod q))).run
            (Z κ z)).eval := by
    simp only [bind_eval_pvwUnifExp]
    refine congrArg _ (funext fun α => congrArg _ (funext fun y =>
      congrArg _ (funext fun z' => ?_)))
    simp only [ZMod.natCast_zmod_val, sOf, pvwSimInitState_eq_of_mod F desc]
  rw [hR]
  simp_rw [← ZMod.val_natCast (n := F.order (d κ)),
    pvwSimInitState_eq_of_mod F (d κ)]
  rw [h3]
  exact closeTo_sampleExp_unif F (d κ) κ
    (fun α => (Fp.sampleExp κ (d κ)).eval.bind fun y => (Fp.sampleExp κ (d κ)).eval.bind fun z' =>
      ((pvwSimFromInit F d κ C (sOf α (y : ZMod q) (z' : ZMod q))).run (Z κ z)).eval)
    (fun α => (pvwUnifExp q).eval.bind fun y => (pvwUnifExp q).eval.bind fun z' =>
      ((pvwIdealFromInit F d κ C (sOf α (y : ZMod q) (z' : ZMod q))).run (Z κ z)).eval)
    fun α => closeTo_sampleExp_iid2 F (d κ) κ
      (fun y z' => ((pvwSimFromInit F d κ C (sOf α y z')).run (Z κ z)).eval)
      (fun y z' => ((pvwIdealFromInit F d κ C (sOf α y z')).run (Z κ z)).eval)
      fun y z' =>
        (closeTo_eval_run_pvwSimFromInit F d κ C (sOf α y z')
          (pvwSimInitState_canonInv F (d κ) α y z') (Z κ z)).mono
          (by dsimp only [pvwSimBudget, sOf, pvwSimInitState]; exact le_rfl)

private theorem closeTo_simInit_else (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (hC : ¬((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C))
    (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    CloseTo
      ((pvwOTSimAt F (d κ) κ C).init.eval.bind fun s₀ =>
        ((pvwSimFromInit F d κ C s₀).run (Z κ z)).eval)
      ((pvwOTSimAtIdeal F (d κ) C).init.eval.bind fun s₀ =>
        ((pvwIdealFromInit F d κ C s₀).run (Z κ z)).eval)
      ((((2 : ℝ≥0) + (if (1 : Fin 2) ∈ C then 0 else if (0 : Fin 2) ∈ C then 1 else 2) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let desc := d κ; let q := F.order desc; let sOf := pvwSimInitState F desc
  have hC' : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)) = false := by
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
  dsimp only [pvwOTSimAt, pvwOTSimAtIdeal]
  simp only [hC', Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  have h2 : ((((2 : ℝ≥0) + (if (1 : Fin 2) ∈ C then 0 else if (0 : Fin 2) ∈ C then 1 else 2) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + pvwSimBudget C κ (sOf 0 0 0) := by
    dsimp only [pvwSimBudget, sOf, pvwSimInitState]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_add, ← add_div]
    congr 1; ring
  have hR :
      ((pvwUnifExp q).eval.bind fun α => (pvwUnifExp q).eval.bind fun y =>
        ((pvwIdealFromInit F d κ C ⟨⟨F.smul (desc, α, F.encode desc (F.generator desc)),
            F.smul (desc, y, F.encode desc (F.generator desc)),
            F.smul (desc, y, F.smul (desc, α, F.encode desc (F.generator desc)))⟩,
            α, y, none, none, false⟩).run (Z κ z)).eval) =
      (pvwUnifExp q).eval.bind fun α => (pvwUnifExp q).eval.bind fun y =>
        ((pvwIdealFromInit F d κ C (sOf (α : ZMod q) (y : ZMod q)
            ((α : ZMod q) * (y : ZMod q)))).run (Z κ z)).eval := by
    simp only [bind_eval_pvwUnifExp]
    refine congrArg _ (funext fun α => congrArg _ (funext fun y => ?_))
    simp only [ZMod.natCast_zmod_val, sOf, pvwSimInitState_eq_ddh F desc]
  rw [hR]
  simp_rw [← ZMod.val_natCast (n := F.order (d κ)), pvwSimInitState_eq_ddh F (d κ)]
  rw [h2]
  exact closeTo_sampleExp_iid2 F (d κ) κ
    (fun α y => ((pvwSimFromInit F d κ C (sOf α y (α * y))).run (Z κ z)).eval)
    (fun α y => ((pvwIdealFromInit F d κ C (sOf α y (α * y))).run (Z κ z)).eval)
    fun α y =>
      (closeTo_eval_run_pvwSimFromInit F d κ C (sOf α y (α * y))
        (pvwSimInitState_canonInv F (d κ) α y (α * y)) (Z κ z)).mono
        (by dsimp only [pvwSimBudget, sOf, pvwSimInitState]; exact le_rfl)

/-- Switching the fair-coin (`sampleExp`) sanitized simulator `pvwOTSim` to `pvwOTSimIdeal` against
`fot Bool` yields `CloseTo` distance at most
`((if 0 ∉ C ∧ 1 ∈ C then 3 else 2) + (if 1 ∈ C then 0 else if 0 ∈ C then 1 else 2) +
  (if 0 ∈ C then 0 else 4)) / 2 ^ κ`
(`8 / 2 ^ κ`, `3 / 2 ^ κ`, `7 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem closeTo_eval_exec_pvwOTSim_ideal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    CloseTo (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval
      (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval
      ((((if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then (3 : ℝ≥0) else 2) +
        (if (1 : Fin 2) ∈ C then 0 else if (0 : Fin 2) ∈ C then 1 else 2) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  rw [exec, eval_exec_pvwSim_eq_bind_init, exec, eval_exec_pvwIdeal_eq_bind_init]
  by_cases hC : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
  · convert closeTo_simInit_corrupt1 F d hC Z κ z using 2
    simp [hC.1, hC.2]
  · convert closeTo_simInit_else F d hC Z κ z using 2
    simp [hC]

end Cslib.Crypto.Protocols.UC
