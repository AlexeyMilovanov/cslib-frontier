/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Exact `0`-Error UC Simulation of `fvssCommitted` by `vssProtocol`

This module constructs the constant `2`-call dummy-adversary simulator `vssSim` and proves exact
`0`-error execution equality (`eval_exec_vssProtocol_eq_ideal`) between the `(fsmt, fbc)`-hybrid
Feldman VSS protocol `vssProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`) with `dummyAdversary` and
the committed-secret ideal VSS functionality `fvssCommitted`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`) with `vssSim` in this library's
statistical, call-bounded, static-corruption, pull-only UC port model (`#6043`, `#11047`).

## Model and scope

* **Statistical, call-bounded port model (`#6043`, `#11047`).** Participants have unbounded local
  computation; call budgets (`vssSim_isBounded`, `Machine.IsBounded`) count external oracle queries
  and private random samples only. Corruptions `C : Finset (Fin n)` are static, and message
  delivery is pull-only.
* **Corruption bounds (`dealer ∉ C → C.card ≤ params.threshold` and
  `dealer ∈ C → params.threshold + C.card < n`).** When the dealer is honest (`dealer ∉ C`),
  `vssSim` samples uniform shares on a `params.threshold`-element superset `T ⊇ C`, interpolates
  the unique Feldman commitment vector `Shamir.Feldman.interpCoeffCommitOfShares` from
  `stS.submittedLeak = some (s • g)` and those shares, and answers honest-party openings using
  `stS.openedSecret`. When the dealer is
  corrupt (`dealer ∈ C`), `vssSim` extracts the committed secret from the
  `n - C.card ≥ params.threshold + 1` verified honest shares.
* **Early-open limitation of `fvssCommitted` (`#11047`).** As documented in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`, `fvssCommitted` unlocks
  `openedSecret` on the **first single honest `.openReq`** after `.deliverDeal` without tracking a
  threshold `t` in the functionality itself; thus `simOpenCont` gives full `(n, t)`-threshold
  privacy (no leakage beyond `s • g`, which uniquely determines `s` when `g ≠ 0` in the
  unbounded-computation statistical model) during dealing and at maximal corruption
  `C.card = params.threshold`, and strictly weaker partial-open privacy when
  `C.card < params.threshold`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim`: constant `2`-call dummy-adversary simulator against
  `fvssCommitted`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_isBounded`: every activation of `vssSim` makes at most
  `2` calls (counting backdoor queries and private coin samples).
* `Cslib.Crypto.Protocols.UC.UCVSS.eval_exec_vssProtocol_eq_ideal`: exact `0`-error execution
  equality between `corruptRouter C (vssProtocol ...)` and `execMachine (fvssCommitted ...) vssSim`
  for every environment program whenever `dealer ∉ C → C.card ≤ params.threshold` and
  `dealer ∈ C → params.threshold + C.card < n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and dummy-adversary
  completeness.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Simulator `vssSim` and its `2`-call bound -/

private noncomputable def vssSimT {n : ℕ} {F : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n)) : Finset (Fin n) :=
  if hC : C.card ≤ params.threshold then
    Classical.choose (Finset.exists_superset_card_eq hC
      (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))
  else ∅

private theorem vssSimT_subset {n : ℕ} {F : Type} [Field F]
    {params : Shamir.Params F (Fin n)} {C : Finset (Fin n)} (hC : C.card ≤ params.threshold) :
    C ⊆ vssSimT params C := by
  dsimp only [vssSimT]; split_ifs
  exact (Classical.choose_spec (Finset.exists_superset_card_eq hC
    (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))).1

private theorem vssSimT_card {n : ℕ} {F : Type} [Field F]
    {params : Shamir.Params F (Fin n)} {C : Finset (Fin n)} (hC : C.card ≤ params.threshold) :
    (vssSimT params C).card = params.threshold := by
  dsimp only [vssSimT]; split_ifs
  exact (Classical.choose_spec (Finset.exists_superset_card_eq hC
    (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))).2

private noncomputable def honestShareAtDeal {n : ℕ} {F G : Type} [Field F]
    (dealer : Fin n) (params : Shamir.Params F (Fin n))
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) (j : Fin n) : F :=
  let rc := stN.onInput dealer codec i .pollCommit
  let compl := (pollComplainMap i rc.2).getD (fun _ => none)
  if compl j == some true then
    match (rc.2.onInput dealer codec i .pollResolve).1 with
    | some (.resolveOut (.delivered (some rm))) => (rm j).getD 0
    | _ => 0
  else (stH.partyShare j).getD 0

private noncomputable def extractCorruptSecret {n : ℕ} {F G : Type} [Field F]
    (dealer : Fin n) (params : Shamir.Params F (Fin n))
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) : F :=
  Shamir.reconstruct params (Finset.univ \ C) fun j =>
    honestShareAtDeal dealer params codec i stH stN j.val

private structure VSSSimState (n : ℕ) (F G : Type) [Field F]
    (params : Shamir.Params F (Fin n)) : Type where
  hybrid : VSSHybridState n F G params := {}
  net : VSSNetState n F G params.threshold
  simTShares : Option (Fin n → F) := none

private abbrev vssBackSpec (n : ℕ) (F G : Type) :
    OracleSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) :=
  netSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G))

private noncomputable def simStepDealerCont {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSSimState n F G params) :
    RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
  | .inr (.status stS) => match stS.submittedLeak with
    | none => return (.inr (.inl .ack), st)
    | some C₀ => do
      let σT ← ProbOracleComp.sample (ProbComp.uniform (↥(vssSimT params C) → F))
      let C_vec := Shamir.Feldman.interpCoeffCommitOfShares params g (vssSimT params C) C₀ σT
      let net₁ := (st.net.onInput dealer codec dealer (.sendCommit C_vec)).2
      let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
      let net₂ := sendSharesNet dealer codec σDummy (List.finRange n) net₁
      return (.inr (.inl .ack),
        { hybrid := { st.hybrid with dealerSent := true }
          net := net₂
          simTShares := some σDummy })
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simStepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if dealer ∈ C then pure (.inr (.inl .ack), st)
  else if st.hybrid.dealerSent then
    pure (.inr (.inl .ack),
      { st with net := flushSharesNet dealer codec (List.finRange n) st.net })
  else ProbOracleComp.query (.inr .poll) >>= simStepDealerCont dealer params g codec C st

private def simStepPartyCheck {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    VSSSimState n F G params :=
  if i ∈ C || st.hybrid.checked i then st
  else if dealer ∈ C then
    let p := stepPartyCheckPure dealer params g codec i st.hybrid st.net
    { st with hybrid := p.1, net := p.2 }
  else
    let rc := st.net.onInput dealer codec i .pollCommit
    let rs := rc.2.onInput dealer codec i .recvShare
    match rc.1, rs.1 with
    | some (.commitOut (.delivered (some _))), some (.shareOut _) =>
      { st with
          hybrid := { st.hybrid with checked := Function.update st.hybrid.checked i true }
          net := (rs.2.onInput dealer codec i (.sendComplain false)).2 }
    | _, _ => { st with net := rs.2 }

private def simStepDealerResolve {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (st : VSSSimState n F G params) : VSSSimState n F G params :=
  if dealer ∈ C || st.hybrid.dealerResolved || !st.hybrid.dealerSent then st
  else match st.simTShares with
    | none => st
    | some σT =>
      match pollComplainMap dealer st.net with
      | none => st
      | some compl =>
        if hasComplaint compl then
          let resMap : Fin n → Option F := fun j =>
            if compl j == some true then some (σT j) else none
          { st with
              hybrid := { st.hybrid with dealerResolved := true }
              net := (st.net.onInput dealer codec dealer (.sendResolve resMap)).2 }
        else st

private noncomputable def simStepFinishDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if i ∈ C || (st.hybrid.dealOut i).isSome then pure (.inr (.inl .ack), st)
  else
    let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
    match p.1.dealOut i with
    | none => pure (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
    | some true =>
      if dealer ∈ C then do
        let val := extractCorruptSecret dealer params codec C i st.hybrid st.net
        let _ ← ProbOracleComp.query (.inr (.corruptDeal (some val)))
        let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
        return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
      else do
        let _ ← ProbOracleComp.query (.inr .finalizeDeal)
        let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
        return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
    | some false => do
      let _ ← ProbOracleComp.query (.inr (.corruptDeal none))
      let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
      return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })

private noncomputable def simOpenCont {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n)
    (st : VSSSimState n F G params) (r : RoutedNetR (VSSOutput F) (VSSBackR n F G)) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  match r with
  | .inr (.status stS) =>
    if i ∉ stS.openReqs then return (.inr (.inl .ack), st)
    else if dealer ∈ C then
      match st.hybrid.partyShare i with
      | none => return (.inr (.inl .ack), st)
      | some σ =>
        return (.inr (.inl .ack),
          { st with
              hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
              net := (st.net.onInput dealer codec i (.sendOpen σ)).2 })
    else
      match stS.openedSecret, st.simTShares with
      | some s, some σT =>
        if hT : (vssSimT params C).card = params.threshold then
          let rCoins := Shamir.interpCoeffs params (vssSimT params C) hT.le s fun j => σT j.val
          let σ := Shamir.share params rCoins s i
          return (.inr (.inl .ack),
            { st with
                hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
                net := (st.net.onInput dealer codec i (.sendOpen σ)).2 })
        else return (.inr (.inl .ack), st)
      | _, _ => return (.inr (.inl .ack), st)
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simStepOpen {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n)
    (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if i ∈ C || st.hybrid.openSent i || st.hybrid.dealOut i != some true then
    pure (.inr (.inl .ack), st)
  else ProbOracleComp.query (.inr .poll) >>= simOpenCont dealer params codec C i st

private noncomputable def simFinishOpenCont {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (C_vec : Fin (params.threshold + 1) → G) (st : VSSSimState n F G params)
    (r : RoutedNetR (VSSOutput F) (VSSBackR n F G)) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  match r with
  | .inr (.status stS) =>
    if i ∉ stS.openReqs then return (.inr (.inl .ack), st)
    else match reconstructFromOpens params g C_vec (pollOpenMap i st.net) with
      | none => return (.inr (.inl .ack), st)
      | some v => do
        let _ ← ProbOracleComp.query (.inr (.deliverOpen i))
        return (.inr (.inl .ack), { st with
          hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some v) } })
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simStepFinishOpen {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if i ∈ C || (st.hybrid.openOut i).isSome then pure (.inr (.inl .ack), st)
  else match st.hybrid.dealOut i, st.hybrid.dealCommit i with
    | some true, some C_vec =>
      ProbOracleComp.query (.inr .poll) >>= simFinishOpenCont params g i C_vec st
    | _, _ => pure (.inr (.inl .ack), st)

/-- Constant `2`-call dummy-adversary simulator for `vssProtocol` realizing `fvssCommitted`. -/
noncomputable def vssSim (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G)) :=
  fun κ C =>
    { State := VSSSimState n F G params
      init := pure { net := VSSNetState.init n dealer F G params.threshold κ C }
      handle := fun q st =>
        match q with
        | .inl _ => pure (.inl none, st)
        | .inr (.inr subQ) =>
          let res := st.net.stepRouted dealer codec C subQ
          pure (.inr (.inr res.1), { st with net := res.2 })
        | .inr (.inl .stepDealer) => simStepDealer dealer params g codec C st
        | .inr (.inl (.stepPartyCheck i)) =>
          pure (.inr (.inl .ack), simStepPartyCheck dealer params g codec C i st)
        | .inr (.inl .stepDealerResolve) =>
          pure (.inr (.inl .ack), simStepDealerResolve dealer params codec C st)
        | .inr (.inl (.stepFinishDeal i)) => simStepFinishDeal dealer params g codec C i st
        | .inr (.inl (.stepOpen i)) => simStepOpen dealer params codec C i st
        | .inr (.inl (.stepFinishOpen i)) => simStepFinishOpen params g C i st }

private theorem simStepDealer_isBounded {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSSimState n F G params) :
    OracleComp.IsQueryBounded (simStepDealer dealer params g codec C st) 2 := by
  dsimp only [simStepDealer]
  split_ifs <;> try exact OracleComp.IsCostBounded.pure _ 2
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => ?_
  rcases r with _ | (⟨stS⟩ | ⟨⟩) <;> dsimp only [simStepDealerCont] <;>
    try exact OracleComp.IsCostBounded.pure _ 1
  cases stS.submittedLeak
  · exact OracleComp.IsCostBounded.pure _ 1
  · refine (Machine.isQueryBounded_sample (by
      simp only [OracleComp.IsQueryBounded, ProbComp.uniform, PFunctor.FreeM.map_eq_map,
        OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query _)).bind (m := 0) fun _ => .pure _ 0

private theorem simStepFinishOpen_isBounded {n : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    OracleComp.IsQueryBounded (simStepFinishOpen params g C i st) 2 := by
  dsimp only [simStepFinishOpen]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ 2
  · cases st.hybrid.dealOut i <;> try exact OracleComp.IsCostBounded.pure _ 2
    rename_i b; cases b <;> try exact OracleComp.IsCostBounded.pure _ 2
    cases st.hybrid.dealCommit i <;> try exact OracleComp.IsCostBounded.pure _ 2
    refine (OracleComp.IsCostBounded.query _).bind (m := 1) fun r => ?_
    rcases r with _ | (⟨stS⟩ | ⟨⟩) <;> dsimp only [simFinishOpenCont] <;>
      try exact OracleComp.IsCostBounded.pure _ 1
    by_cases hreq : i ∈ stS.openReqs <;> simp only [hreq]
    · rename_i Cv
      cases reconstructFromOpens params g Cv (pollOpenMap i st.net)
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1

/-- Every activation of `vssSim` makes at most `2` calls (counting backdoor queries and coins). -/
theorem vssSim_isBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) :
    (vssSim n dealer F G params g codec κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with p | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ
  · exact OracleComp.IsCostBounded.pure _ 2
  · exact simStepDealer_isBounded dealer params g codec C st
  · exact OracleComp.IsCostBounded.pure _ 2
  · exact OracleComp.IsCostBounded.pure _ 2
  · dsimp only [vssSim, StateT.run, simStepFinishDeal]
    by_cases hdone : (decide (i ∈ C) || (st.hybrid.dealOut i).isSome) = true
    · simp only [hdone, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 2
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      cases (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i
      · exact OracleComp.IsCostBounded.pure _ 2
      · rename_i b; cases b <;> split_ifs
        all_goals exact (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · dsimp only [vssSim, StateT.run, simStepOpen]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 2
    · refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r => ?_).mono (by omega)
      rcases r with _ | (⟨stS⟩ | ⟨⟩) <;> dsimp only [simOpenCont] <;>
        try exact OracleComp.IsCostBounded.pure _ 0
      by_cases hreq : i ∈ stS.openReqs <;> simp only [hreq]
      · by_cases hC : dealer ∈ C <;> simp only [hC, ↓reduceIte]
        · cases st.hybrid.partyShare i <;> exact OracleComp.IsCostBounded.pure _ 0
        · cases stS.openedSecret <;> cases st.simTShares <;> try exact .pure _ 0
          split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 0
  · exact simStepFinishOpen_isBounded params g C i st
  · exact OracleComp.IsCostBounded.pure _ 2

/-! ### 2. Shared ideal-step evaluation and kernel bridge -/

private theorem runWith_fvss_backdoor {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (g : G) (C : Finset (Fin n)) (bq : VSSBackQ n F) {α : Type}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ProbOracleComp (vssBackSpec n F G) α)
    (stF : VSSState n F) :
    ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
        (ProbOracleComp.query (.inr bq) >>= k) stF =
      ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
        (k (.inr (stF.onBackdoor dealer (fun s => s • g) bq).1))
        (stF.onBackdoor dealer (fun s => s • g) bq).2 := by
  refine (ProbOracleComp.runWith_bind (idealNetOracle (fvssCommitted n dealer F G g) C)
    (ProbOracleComp.query (.inr bq)) k stF).trans ?_
  have hb : idealNetOracle (fvssCommitted n dealer F G g) C (.inr bq) stF =
      PMF.pure (.inr (stF.onBackdoor dealer (fun s => s • g) bq).1,
        (stF.onBackdoor dealer (fun s => s • g) bq).2) :=
    (idealNetOracle_inr (fvssCommitted n dealer F G g) C bq stF).trans
      ((congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _))
  have hq : ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
      (ProbOracleComp.query (.inr bq)) stF =
      PMF.pure (.inr (stF.onBackdoor dealer (fun s => s • g) bq).1,
        (stF.onBackdoor dealer (fun s => s • g) bq).2) :=
    (ProbOracleComp.runWith_query (idealNetOracle (fvssCommitted n dealer F G g) C)
      (.inr bq) stF).trans hb
  exact (congrArg (PMF.bind · _) hq).trans (PMF.pure_bind _ _)

private theorem closeEval_exec_ideal_party {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (st : VSSSimState n F G params) (stF : VSSState n F) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF)) =
      if i ∈ C then PMF.pure (none, (st, stF))
      else PMF.pure ((stF.onInput dealer i x).1, (st, (stF.onInput dealer i x).2)) := by
  refine (closeEval_execMachine_ideal_inl (fvssCommitted n dealer F G g)
    (vssSim n dealer F G params g codec) κ C i x (st, stF)).trans ?_
  by_cases hi : i ∈ C
  · exact (ite_eq_left_of_eq_true _ _ (eq_true hi)).trans
      (ite_eq_left_of_eq_true _ _ (eq_true hi)).symm
  · exact (ite_eq_right_of_eq_false _ _ (eq_false hi)).trans
      ((congrArg (PMF.map _) (ProbComp.eval_pure _)).trans
        ((PMF.pure_map _ _).trans (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm))

private theorem closeEval_exec_ideal_party_eq {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (st : VSSSimState n F G params) (stF : VSSState n F)
    {r : Option (VSSOutput F)} {stF' : VSSState n F}
    (h : (if i ∈ C then PMF.pure (none, (st, stF))
        else PMF.pure ((stF.onInput dealer i x).1, (st, (stF.onInput dealer i x).2))) =
      PMF.pure (r, (st, stF'))) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF)) =
      PMF.pure (r, (st, stF')) :=
  (closeEval_exec_ideal_party dealer params g codec κ C i x st stF).trans h

private theorem closeEval_exec_ideal_inr {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    (q : RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
    (st : VSSSimState n F G params) (stF : VSSState n F) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr q)).run (st, stF)) =
      (ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
        (((vssSim n dealer F G params g codec κ C).handle q).run st) stF).map
        (fun ((r, st'), stF') => (r, (st', stF'))) :=
  closeEval_execMachine_ideal_inr (fvssCommitted n dealer F G g)
    (vssSim n dealer F G params g codec) κ C q st stF

private theorem closeEval_exec_ideal_pure {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    {q : RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold)}
    {r : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)}
    {st st' : VSSSimState n F G params} {stF : VSSState n F}
    (hS : ((vssSim n dealer F G params g codec κ C).handle q).run st = pure (r, st')) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr q)).run (st, stF)) =
      PMF.pure (r, (st', stF)) :=
  (closeEval_exec_ideal_inr q st stF).trans
    ((congrArg (PMF.map _) ((congrArg (fun p => ProbOracleComp.runWith
      (idealNetOracle (fvssCommitted n dealer F G g) C) p stF) hS).trans
      (ProbOracleComp.runWith_pure _ (r, st') stF))).trans (PMF.pure_map _ _))

private theorem closeEval_exec_ideal_two_backdoor {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F) (bq₁ bq₂ : VSSBackQ n F)
    (res : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st = (do
      let _ ← ProbOracleComp.query (.inr bq₁)
      let _ ← ProbOracleComp.query (.inr bq₂)
      return res)) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      PMF.pure (res.1, (res.2,
        ((stF.onBackdoor dealer (fun s => s • g) bq₁).2.onBackdoor dealer
          (fun s => s • g) bq₂).2)) := by
  refine (closeEval_exec_ideal_inr (.inr (.inl q)) st stF).trans ?_
  have h1 : ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
      (((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st) stF =
      PMF.pure (res, ((stF.onBackdoor dealer (fun s => s • g) bq₁).2.onBackdoor dealer
        (fun s => s • g) bq₂).2) :=
    (congrArg (fun p => ProbOracleComp.runWith
        (idealNetOracle (fvssCommitted n dealer F G g) C) p stF) hS).trans
      ((runWith_fvss_backdoor dealer g C bq₁ _ stF).trans
        ((runWith_fvss_backdoor dealer g C bq₂ _ _).trans (ProbOracleComp.runWith_pure _ res _)))
  exact (congrArg (PMF.map _) h1).trans (PMF.pure_map _ _)

private theorem closeEval_exec_ideal_poll {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n) (st : VSSSimState n F G params)
    (stF : VSSState n F)
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    {d : PMF ((RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) ×
      VSSSimState n F G params) × VSSState n F)}
    (hk : ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
      (k (.inr (.status (stF.status (fun s => s • g))))) stF = d) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      d.map fun x => (x.1.1, x.1.2, x.2) :=
  (closeEval_exec_ideal_inr (.inr (.inl q)) st stF).trans <| congrArg (PMF.map _) <|
    (congrArg (fun p => ProbOracleComp.runWith
        (idealNetOracle (fvssCommitted n dealer F G g) C) p stF) hS).trans <|
      (runWith_fvss_backdoor dealer g C .poll k stF).trans hk

private theorem closeEval_exec_ideal_poll_ret {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F)
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (res : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status (fun s => s • g)))) = pure res) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      PMF.pure (res.1, res.2, stF) :=
  (closeEval_exec_ideal_poll dealer params g codec κ C q st stF k hS <|
    (congrArg (fun p => ProbOracleComp.runWith
        (idealNetOracle (fvssCommitted n dealer F G g) C) p stF) hk).trans
      (ProbOracleComp.runWith_pure _ res stF)).trans (PMF.pure_map _ _)

private theorem closeEval_exec_ideal_poll_backdoor {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F) (bq : VSSBackQ n F)
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (res : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status (fun s => s • g)))) =
      (ProbOracleComp.query (.inr bq) >>= fun _ => pure res)) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      PMF.pure (res.1, res.2, (stF.onBackdoor dealer (fun s => s • g) bq).2) :=
  (closeEval_exec_ideal_poll dealer params g codec κ C q st stF k hS <|
    (congrArg (fun p => ProbOracleComp.runWith
        (idealNetOracle (fvssCommitted n dealer F G g) C) p stF) hk).trans
      ((runWith_fvss_backdoor dealer g C bq _ stF).trans
        (ProbOracleComp.runWith_pure _ res _))).trans (PMF.pure_map _ _)

private theorem closeEval_exec_ideal_poll_sample {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F) {α : Type} [Fintype α] [Nonempty α]
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (f : α → RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) ×
      VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status (fun s => s • g)))) =
      f <$> ProbOracleComp.sample (ProbComp.uniform α)) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      (ProbComp.uniform α).eval.map fun a => ((f a).1, (f a).2, stF) :=
  (closeEval_exec_ideal_poll dealer params g codec κ C q st stF k hS <|
    (congrArg (fun p => ProbOracleComp.runWith
        (idealNetOracle (fvssCommitted n dealer F G g) C) p stF) hk).trans
      ((ProbOracleComp.runWith_map _ _ _ stF).trans
        ((congrArg (PMF.map _) (ProbOracleComp.runWith_sample _ _ stF)).trans
          (PMF.map_comp _ _ _)))).trans (PMF.map_comp _ _ _)

private abbrev VSSStepRel {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (Inv : VSSSimState n F G params → VSSState n F → Prop)
    (proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F)
    (q : Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold)) :
    Prop :=
  (PMF.pure (proj (st, stF))).bind (fun s₁ =>
      Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
        q).run s₁)) =
    (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF))).bind
      (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁)) ∧
  ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF))).support,
    Inv y.2.1 y.2.2

private theorem step_of_pure_eq {n : ℕ} {dealer : Fin n} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    {Inv : VSSSimState n F G params → VSSState n F → Prop}
    (proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold)
    {q : Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold)}
    {st st' : VSSSimState n F G params} {stF stF' : VSSState n F}
    (r : execSpec n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) q)
    {realEval : PMF (execSpec n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) q ×
      (VSSHybridState n F G params × VSSNetState n F G params.threshold))}
    (hClose : Machine.closeEval (((corruptRouter C
      (vssProtocol n dealer F G params g codec κ C)).handle q).run (proj (st, stF))) = realEval)
    (hL : realEval = PMF.pure (r, proj (st', stF')))
    (hR : Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF)) =
      PMF.pure (r, (st', stF')))
    (hInv : Inv st' stF') :
    VSSStepRel dealer params g codec κ C Inv proj st stF q := by
  have hL' : Machine.closeEval (((corruptRouter C
      (vssProtocol n dealer F G params g codec κ C)).handle q).run (proj (st, stF))) =
      PMF.pure (r, proj (st', stF')) := hClose.trans hL
  refine ⟨?_, fun y hy => ?_⟩
  · refine (PMF.pure_bind _ _).trans (hL'.trans ?_)
    have hB : (PMF.pure (r, (st', stF'))).bind
        (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁)) =
        PMF.pure (r, proj (st', stF')) :=
      (PMF.pure_bind _ _).trans (PMF.pure_map _ _)
    exact hB.symm.trans (congrArg (fun p => p.bind
      (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁))) hR.symm)
  · obtain rfl : y = (r, (st', stF')) := (PMF.mem_support_pure_iff _ _).mp (hR ▸ hy)
    exact hInv

private theorem eval_exec_vssProtocol_eq_of_kernel {n : ℕ} {dealer : Fin n} {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    {params : Shamir.Params F (Fin n)} {g : G} {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    (Inv : VSSSimState n F G params → VSSState n F → Prop)
    (proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (hstep : ∀ q (st : VSSSimState n F G params) (stF : VSSState n F), Inv st stF →
      VSSStepRel dealer params g codec κ C Inv proj st stF q)
    (hproj : proj ({ net := VSSNetState.init n dealer F G params.threshold κ C },
      { corrupt := C }) =
      ({ }, VSSNetState.init n dealer F G params.threshold κ C))
    (hinit : Inv { net := VSSNetState.init n dealer F G params.threshold κ C } { corrupt := C })
    {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  refine Machine.eval_run_eq_of_kernel
    (corruptRouter C (vssProtocol n dealer F G params g codec κ C))
    (execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec) κ C)
    (fun s => Inv s.1 s.2) (fun s => PMF.pure (proj s))
    (fun q s hs => (hstep q s.1 s.2 hs).1) (fun q s hs => (hstep q s.1 s.2 hs).2) ?_ ?_ program
  · uc_norm [corruptRouter, vssProtocol, compose, vssHybrid, hybridWrap, fvssNet,
      execMachine, Machine.comp, liftAdversary, Machine.liftRight, vssSim, fvssCommitted, fvss,
      IdealFunctionality.toProtocol, hproj]
  · intro s hs
    uc_norm [execMachine, Machine.comp, vssSim, fvssCommitted, fvss,
      IdealFunctionality.toProtocol, corruptRouter, liftAdversary, Machine.liftRight] at hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    exact hinit

private theorem partyView_eq_of_sync {n : ℕ} {F G : Type} [Field F]
    {params : Shamir.Params F (Fin n)} {h : VSSHybridState n F G params} {stF : VSSState n F}
    {j : Fin n} (hoN : h.openOut j = none ↔ j ∉ stF.openDelivered)
    (hoS : ∀ v, h.openOut j = some v → stF.dealOutcome = some (some v))
    (hdN : h.dealOut j = none ↔ j ∉ stF.dealtDelivered)
    (hfalse : h.dealOut j = some false → stF.dealOutcome = some none)
    (htrue : h.dealOut j = some true → ∃ v, stF.dealOutcome = some (some v)) :
    h.partyView j = stF.partyView j := by
  dsimp only [VSSHybridState.partyView, VSSState.partyView]
  cases hoo : h.openOut j with
  | some v =>
    rw [hoS v hoo]
    simp [not_not.mp (hoN.not.mp (by simp [hoo]))]
  | none =>
    have hnot := hoN.mp hoo
    cases hd : h.dealOut j with
    | none =>
      have hnd := hdN.mp hd
      cases stF.dealOutcome with
      | none => rfl
      | some o => cases o <;> simp [hnot, hnd]
    | some b =>
      have hdd : j ∈ stF.dealtDelivered := not_not.mp (hdN.not.mp (by simp [hd]))
      cases b with
      | false => rw [hfalse hd]; simp [hdd]
      | true =>
        obtain ⟨v, hv⟩ := htrue hd
        rw [hv]; simp [hnot, hdd]

private theorem openOutSync_deliverOpen {n : ℕ} {F : Type} (C : Finset (Fin n))
    (openOut : Fin n → Option F) (stF : VSSState n F) {i : Fin n} {w v : F} (hw : w = v)
    (hv : stF.dealOutcome = some (some v))
    (h : (∀ j ∉ C, openOut j = none ↔ j ∉ stF.openDelivered) ∧
      (∀ j ∉ C, ∀ u, openOut j = some u → stF.dealOutcome = some (some u))) :
    (∀ j ∉ C, Function.update openOut i (some w) j = none ↔
        j ∉ insert i stF.openDelivered) ∧
      (∀ j ∉ C, ∀ u, Function.update openOut i (some w) j = some u →
        ({ stF with openDelivered := insert i stF.openDelivered } : VSSState n F).dealOutcome =
          some (some u)) :=
  ⟨fun j hj => by
      rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *, h.1 j hj],
    fun j hj u hu => by
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, Option.some.injEq] at hu
        subst hu; subst hw; exact hv
      · exact h.2 j hj u (by simpa [Function.update_of_ne hji] using hu)⟩

private structure SharedOpenInv {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (C : Finset (Fin n))
    (st : VSSSimState n F G params) (stF : VSSState n F) : Prop where
  corruptEq : stF.corrupt = C
  dealNone : ∀ j ∉ C, st.hybrid.dealOut j = none ↔ j ∉ stF.dealtDelivered
  dealFalseAbort : ∀ j ∉ C, st.hybrid.dealOut j = some false → stF.dealOutcome = some none
  dealTrueOk : ∀ j ∉ C, st.hybrid.dealOut j = some true →
    ∃ Cv v, st.hybrid.dealCommit j = some Cv ∧ stF.dealOutcome = some (some v) ∧ v • g = Cv 0
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  openReqHonest : (∃ j ∉ C, j ∈ stF.openReqs) → stF.honestOpen = true
  openOutSync : (∀ j ∉ C, st.hybrid.openOut j = none ↔ j ∉ stF.openDelivered) ∧
    (∀ j ∉ C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

private structure SharedOpenOps {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (C : Finset (Fin n))
    (Inv : VSSSimState n F G params → VSSState n F → Prop)
    (proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold) : Prop where
  toShared : ∀ {st stF}, Inv st stF → SharedOpenInv params g C st stF
  proj_eq : ∀ st stF, Inv st stF →
    (proj (st, stF)).1.dealOut = st.hybrid.dealOut ∧
    (proj (st, stF)).1.dealCommit = st.hybrid.dealCommit ∧
    (proj (st, stF)).1.openSent = st.hybrid.openSent ∧
    (proj (st, stF)).1.openOut = st.hybrid.openOut ∧
    (proj (st, stF)).1.openReq =
      (fun j => if j ∈ C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)) ∧
    (∀ j, (proj (st, stF)).1.partyView j = st.hybrid.partyView j) ∧
    (proj (st, stF)).2.openBcast = st.net.openBcast
  insertOpenReq : ∀ {st stF i v}, Inv st stF → i ∉ C →
    stF.dealOutcome = some (some v) → i ∈ stF.dealtDelivered →
    Inv st { stF with openReqs := insert i stF.openReqs, honestOpen := true } ∧
      ({ (proj (st, stF)).1 with
          openReq := Function.update (proj (st, stF)).1.openReq i true },
        (proj (st, stF)).2) =
        proj (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true })
  deliverOpen : ∀ {st stF i v w}, Inv st stF → i ∉ C → st.hybrid.dealOut i = some true →
    stF.dealOutcome = some (some v) → w = v →
    let st' := { st with hybrid :=
      { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
    let stF' := { stF with openDelivered := insert i stF.openDelivered }
    Inv st' stF' ∧
      ({ (proj (st, stF)).1 with
          openOut := Function.update (proj (st, stF)).1.openOut i (some w) },
        (proj (st, stF)).2) = proj (st', stF')

private theorem sharedOpenInv_dealTrue_not_mem_openReqs {n : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {C : Finset (Fin n)} {st : VSSSimState n F G params} {stF : VSSState n F}
    (sh : SharedOpenInv params g C st stF) {i : Fin n} (hi : i ∉ C) :
    st.hybrid.dealOut i = some true ↔
      (∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered := by
  constructor
  · intro h
    obtain ⟨_, v, _, hv, _⟩ := sh.dealTrueOk i hi h
    exact ⟨⟨v, hv⟩, not_not.mp ((sh.dealNone i hi).not.mp (by simp [h]))⟩
  · rintro ⟨⟨v, hv⟩, hdd⟩
    cases h : st.hybrid.dealOut i with
    | none => exact False.elim (((sh.dealNone i hi).mp h) hdd)
    | some b => cases b with
      | false => have ha := sh.dealFalseAbort i hi h; rw [ha] at hv; cases hv
      | true => rfl

private theorem shared_partyView_eq {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G} {C : Finset (Fin n)}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (sh : SharedOpenInv params g C st stF) {j : Fin n} (hj : j ∉ C) :
    st.hybrid.partyView j = stF.partyView j :=
  partyView_eq_of_sync (sh.openOutSync.1 j hj) (sh.openOutSync.2 j hj) (sh.dealNone j hj)
    (sh.dealFalseAbort j hj) fun hd =>
      let ⟨_, v, _, hv, _⟩ := sh.dealTrueOk j hj hd
      ⟨v, hv⟩

private theorem step_party_shared {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    {Inv : VSSSimState n F G params → VSSState n F → Prop}
    {proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold}
    (ops : SharedOpenOps params g C Inv proj) (i : Fin n) (x : VSSInput F)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : Inv st stF)
    (hdeal : ∀ m, i ∉ C →
      VSSStepRel dealer params g codec κ C Inv proj st stF (.inl (i, .deal m))) :
    VSSStepRel dealer params g codec κ C Inv proj st stF (.inl (i, x)) := by
  have sh := ops.toShared inv
  obtain ⟨hdo, -, -, -, hor, hpv, -⟩ := ops.proj_eq st stF inv
  by_cases hi : i ∈ C
  · refine step_of_pure_eq proj none (closeEval_real_party dealer params g codec κ C i x _ _)
      ?_ (closeEval_exec_ideal_party_eq dealer params g codec κ C i x st stF (by simp [hi])) inv
    simp only [hi, ↓reduceIte]
  · cases x with
    | deal m => exact hdeal m hi
    | poll =>
      refine step_of_pure_eq proj (stF.partyView i)
        (closeEval_real_party dealer params g codec κ C i .poll _ _) ?_
        (closeEval_exec_ideal_party_eq dealer params g codec κ C i .poll st stF
          (by simp [hi, VSSState.onInput])) inv
      simp only [hi, ↓reduceIte, hpv i, shared_partyView_eq sh hi]
    | openReq =>
      by_cases hdi : st.hybrid.dealOut i = some true
      · obtain ⟨⟨v, hv⟩, hdd⟩ := (sharedOpenInv_dealTrue_not_mem_openReqs sh hi).mp hdi
        have hst : stF.onInput dealer i .openReq =
            (none, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
          simp [VSSState.onInput, hv, hdd, sh.corruptEq, hi]
        obtain ⟨hInv', hproj'⟩ := ops.insertOpenReq inv hi hv hdd
        refine step_of_pure_eq proj none
          (closeEval_real_party dealer params g codec κ C i .openReq _ _) ?_
          (closeEval_exec_ideal_party_eq dealer params g codec κ C i .openReq st stF
            (by simp [hi, hst])) hInv'
        dsimp only
        have hdi' : (proj (st, stF)).1.dealOut i = some true := (congrFun hdo i).trans hdi
        simp only [hi, ↓reduceIte, hdi']
        exact congrArg (fun x => PMF.pure (none, x)) hproj'
      · have hnot : ¬((∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered) :=
          fun h => hdi ((sharedOpenInv_dealTrue_not_mem_openReqs sh hi).mpr h)
        have hst : stF.onInput dealer i .openReq = (none, stF) := by
          dsimp only [VSSState.onInput]
          rcases hdoF : stF.dealOutcome with _ | (_ | v)
          · rfl
          · rfl
          · simp [show i ∉ stF.dealtDelivered from fun hd' => hnot ⟨⟨v, hdoF⟩, hd'⟩]
        refine step_of_pure_eq proj none
          (closeEval_real_party dealer params g codec κ C i .openReq _ _) ?_
          (closeEval_exec_ideal_party_eq dealer params g codec κ C i .openReq st stF
            (by simp [hi, hst])) inv
        simp [hi, hdo, hdi]

private theorem step_open_shared {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    {Inv : VSSSimState n F G params → VSSState n F → Prop}
    {proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold}
    (ops : SharedOpenOps params g C Inv proj) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : Inv st stF)
    (hactive : i ∉ C → st.hybrid.openSent i = false → st.hybrid.dealOut i = some true →
      i ∈ stF.openReqs →
      VSSStepRel dealer params g codec κ C Inv proj st stF (.inr (.inr (.inl (.stepOpen i))))) :
    VSSStepRel dealer params g codec κ C Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))) := by
  have sh := ops.toShared inv
  obtain ⟨hdo, -, hos, -, hor, -⟩ := ops.proj_eq st stF inv
  by_cases hskip : i ∈ C ∨ st.hybrid.openSent i = true ∨ st.hybrid.dealOut i ≠ some true
  · refine step_of_pure_eq proj (.inr (.inl .ack))
      (closeEval_real_stepOpen dealer params g codec κ C i _ _) ?_
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
        rcases hskip with hi | hosi | hdoi
        · simp [vssSim, simStepOpen, StateT.run, hi]
        · simp [vssSim, simStepOpen, StateT.run, hosi]
        · simp [vssSim, simStepOpen, StateT.run, hdoi])) inv
    rcases hskip with hi | hosi | hdoi
    · simp [hi]
    · by_cases hi : i ∈ C <;> simp [hi, stepOpenPure, hos, hosi]
    · by_cases hi : i ∈ C
      · simp [hi]
      · have hno : i ∉ stF.openReqs := fun hm =>
          hdoi ((sharedOpenInv_dealTrue_not_mem_openReqs sh hi).mpr (sh.openReqDealt i hm))
        simp [hi, stepOpenPure, hor, hno]
  · push Not at hskip; obtain ⟨hi, hosF, hdoi⟩ := hskip
    have hosF' : st.hybrid.openSent i = false := Bool.eq_false_iff.mpr hosF
    by_cases hmem : i ∈ stF.openReqs
    · exact hactive hi hosF' hdoi hmem
    · let k := simOpenCont dealer params codec C i st
      have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl (.stepOpen i)))).run
          st = ProbOracleComp.query (.inr .poll) >>= k := by
        simp [vssSim, simStepOpen, StateT.run, hi, hosF', hdoi, k]
      refine step_of_pure_eq proj (.inr (.inl .ack))
        (closeEval_real_stepOpen dealer params g codec κ C i _ _) ?_
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
          (.inr (.inl .ack), st) hS (by simp [k, simOpenCont, VSSState.status, hmem])) inv
      simp [hi, stepOpenPure, hor, hmem]

private theorem step_finishOpen_shared {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) {g : G}
    (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    {Inv : VSSSimState n F G params → VSSState n F → Prop}
    {proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold}
    (ops : SharedOpenOps params g C Inv proj) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : Inv st stF) :
    VSSStepRel dealer params g codec κ C Inv proj st stF
      (.inr (.inr (.inl (.stepFinishOpen i)))) := by
  have sh := ops.toShared inv
  obtain ⟨hdo, hdc, -, hoo, hor, -, hopen⟩ := ops.proj_eq st stF inv
  have hpo : pollOpenMap i (proj (st, stF)).2 = pollOpenMap i st.net :=
    funext fun _ => by simp [pollOpenMap, hopen]
  let real := closeEval_real_stepFinishOpen dealer params g codec κ C i
    (proj (st, stF)).1 (proj (st, stF)).2
  by_cases hi : i ∈ C
  · exact step_of_pure_eq proj (.inr (.inl .ack)) real (by simp [hi])
      (closeEval_exec_ideal_pure (by simp [vssSim, simStepFinishOpen, StateT.run, hi])) inv
  by_cases hooF : (st.hybrid.openOut i).isSome
  · exact step_of_pure_eq proj (.inr (.inl .ack)) real
      (by simp [hi, stepFinishOpenPure, hoo, hooF])
      (closeEval_exec_ideal_pure (by simp [vssSim, simStepFinishOpen, StateT.run, hooF])) inv
  have hooF' : (st.hybrid.openOut i).isSome = false := Bool.eq_false_iff.mpr hooF
  by_cases hdi : st.hybrid.dealOut i = some true
  · obtain ⟨Cv, v, hdci, hv, hvCv⟩ := sh.dealTrueOk i hi hdi
    let k := simFinishOpenCont params g i Cv st
    have hS : ((vssSim n dealer F G params g codec κ C).handle
        (.inr (.inl (.stepFinishOpen i)))).run st = ProbOracleComp.query (.inr .poll) >>= k := by
      simp [vssSim, simStepFinishOpen, StateT.run, hi, hooF', hdi, hdci, k]
    by_cases hmem : i ∈ stF.openReqs
    · cases hrec : reconstructFromOpens params g Cv (pollOpenMap i st.net) with
      | none =>
        exact step_of_pure_eq proj (.inr (.inl .ack)) real
          (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', hmem, (congrFun hdo i).trans hdi,
            (congrFun hdc i).trans hdci, hpo, hrec])
          (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepFinishOpen i) st stF k
            (.inr (.inl .ack), st) hS <| by simp [k, simFinishOpenCont, VSSState.status, hrec]) inv
      | some w =>
        have hwv : w = v := (smul_left_inj hg).mp
          ((reconstructFromOpens_smul_eq params g Cv _ hrec).trans hvCv.symm)
        obtain ⟨hInv', hproj'⟩ := ops.deliverOpen inv hi hdi hv hwv
        let st' : VSSSimState n F G params := { st with
          hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
        refine step_of_pure_eq proj (.inr (.inl .ack)) real ?_
          ((closeEval_exec_ideal_poll_backdoor dealer params g codec κ C (.stepFinishOpen i) st
            stF (.deliverOpen i) k (.inr (.inl .ack), st') hS <| by
              simp [k, simFinishOpenCont, VSSState.status, hmem, hrec, st']).trans <|
            congrArg (fun x => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), (st', x))) <| by
              simp [VSSState.onBackdoor, hv, sh.openReqHonest ⟨i, hi, hmem⟩,
                not_not.mp ((sh.dealNone i hi).not.mp (by simp [hdi])), hmem]) hInv'
        simp only [stepFinishOpenPure, hi, ↓reduceIte,
          show (!(proj (st, stF)).1.openReq i || ((proj (st, stF)).1.openOut i).isSome) = false
            by simp [hor, hmem, hi, hoo, hooF'], Bool.false_eq_true,
          (congrFun hdo i).trans hdi, (congrFun hdc i).trans hdci, hpo, hrec]
        exact congrArg (PMF.pure ∘ (Sum.inr (Sum.inl VSSHybridNetR.ack), ·))
          (by simpa [st'] using hproj')
    · exact step_of_pure_eq proj (.inr (.inl .ack)) real
        (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', hmem])
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepFinishOpen i) st stF k
          (.inr (.inl .ack), st) hS <| by simp [k, simFinishOpenCont, VSSState.status, hmem]) inv
  · exact step_of_pure_eq proj (.inr (.inl .ack)) real
      (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', show i ∉ stF.openReqs from
        fun hm => hdi ((sharedOpenInv_dealTrue_not_mem_openReqs sh hi).mpr
          (sh.openReqDealt i hm))])
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
        cases hdo' : st.hybrid.dealOut i <;>
          simp_all [vssSim, simStepFinishOpen, StateT.run])) inv

private def HonestBcast {n : ℕ} {M : Type} (b : BroadcastState n M) : Prop :=
  b.senderCorrupt = false ∧
    ∀ v, b.outcome = some v → ∃ m, b.submitted = some m ∧ v = some m

private theorem HonestBcast.of_stepRel {n : ℕ} {M : Type} {b b' : BroadcastState n M}
    (h : HonestBcast b) (hr : BroadcastStepRel b b') : HonestBcast b' :=
  ⟨hr.honest_iff.mpr h.1, hr.honest_outcome h.1 h.2⟩

private theorem HonestBcast.outcome_eq_none {n : ℕ} {M : Type} {b : BroadcastState n M}
    (h : HonestBcast b) (hsub : b.submitted = none) : b.outcome = none := by
  by_contra ho
  cases hco : b.outcome with
  | none => exact ho hco
  | some v => obtain ⟨_, hm, _⟩ := h.2 v hco; rw [hsub] at hm; cases hm

/-! ### 3. Corrupt-dealer kernel (`dealer ∈ C`) -/

private def NetStepRel {n : ℕ} {F G : Type} {t : ℕ} (s₁ s₂ : VSSNetState n F G t) : Prop :=
  BroadcastStepRel s₁.commitBcast s₂.commitBcast ∧
    (∀ k, BroadcastStepRel (s₁.complainBcast k) (s₂.complainBcast k)) ∧
    BroadcastStepRel s₁.resolveBcast s₂.resolveBcast

private theorem netStepRel_refl {n : ℕ} {F G : Type} {t : ℕ}
    (s : VSSNetState n F G t) : NetStepRel s s :=
  ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
    SubmitLatchRel.refl _ _ _ _⟩

private theorem netStepRel_trans {n : ℕ} {F G : Type} {t : ℕ}
    {s₁ s₂ s₃ : VSSNetState n F G t} (h₁₂ : NetStepRel s₁ s₂) (h₂₃ : NetStepRel s₂ s₃) :
    NetStepRel s₁ s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun k => (h₁₂.2.1 k).trans (h₂₃.2.1 k), h₁₂.2.2.trans h₂₃.2.2⟩

private theorem netStepRel_stepRouted {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (q : RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)) (s : VSSNetState n F G t) :
    NetStepRel s (s.stepRouted dealer codec C q).2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · simpa [NetStepRel, VSSNetState.stepRouted, routedPure_inl, hi] using
        vssNet_onInput_broadcastStepRel dealer codec i x s
    · simp [VSSNetState.stepRouted, routedPure_inl, hi, netStepRel_refl]
  · cases bq with
    | commitB q =>
      exact ⟨broadcastStepRel_onBackdoor q s.commitBcast,
        fun _ => SubmitLatchRel.refl _ _ _ _, SubmitLatchRel.refl _ _ _ _⟩
    | complainB j q =>
      refine ⟨SubmitLatchRel.refl _ _ _ _, fun k => ?_, SubmitLatchRel.refl _ _ _ _⟩
      rcases eq_or_ne k j with rfl | hkj
      · dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
        rw [Function.update_self]
        exact broadcastStepRel_onBackdoor q (s.complainBcast k)
      · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor,
          Function.update_of_ne hkj, SubmitLatchRel.refl]
    | resolveB q =>
      exact ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
        broadcastStepRel_onBackdoor q s.resolveBcast⟩
    | shareB _ _ | openB _ _ =>
      dsimp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact netStepRel_refl s

private def netAborted {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (stN : VSSNetState n F G params.threshold) : Prop :=
  stN.commitBcast.outcome = some none ∨
    ∃ C_vec, stN.commitBcast.outcome = some (some C_vec) ∧
      (∃ k, (stN.complainBcast k).outcome = some (some true)) ∧
      (stN.resolveBcast.outcome = some none ∨
        ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
          (∀ k, (stN.complainBcast k).outcome.isSome) ∧
          ¬validResMap params g C_vec (fun k => (stN.complainBcast k).outcome.getD none) rm)

private def netCommitted {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (stN : VSSNetState n F G params.threshold) (C_vec : Fin (params.threshold + 1) → G) : Prop :=
  stN.commitBcast.outcome = some (some C_vec) ∧
    (∀ k, (stN.complainBcast k).outcome.isSome) ∧
    let compl := fun k => (stN.complainBcast k).outcome.getD none
    (¬hasComplaint compl ∨ ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
      validResMap params g C_vec compl rm = true)

private theorem complainOutcome_eq_of_isSome {n : ℕ} {F G : Type} {t : ℕ}
    {s₁ s₂ : VSSNetState n F G t} (hm : NetStepRel s₁ s₂)
    (hks : ∀ j, (s₁.complainBcast j).outcome.isSome) :
    (∀ j, (s₂.complainBcast j).outcome.isSome) ∧
      (fun j => (s₂.complainBcast j).outcome.getD none) =
        fun j => (s₁.complainBcast j).outcome.getD none :=
  ⟨fun j =>
      let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks j)
      by simp [(hm.2.1 j).outcome_mono v hv],
    funext fun j =>
      let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks j)
      by simp [hv, (hm.2.1 j).outcome_mono v hv]⟩

private theorem netAborted_mono {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {s₁ s₂ : VSSNetState n F G params.threshold} (hm : NetStepRel s₁ s₂)
    (h : netAborted params g s₁) : netAborted params g s₂ := by
  rcases h with h0 | ⟨C_vec, hC, ⟨k, hk⟩, hres⟩
  · exact Or.inl (hm.1.outcome_mono none h0)
  · refine Or.inr ⟨C_vec, hm.1.outcome_mono (some C_vec) hC,
      ⟨k, (hm.2.1 k).outcome_mono (some true) hk⟩, ?_⟩
    rcases hres with hr0 | ⟨rm, hrm, hks, hbad⟩
    · exact Or.inl (hm.2.2.outcome_mono none hr0)
    · obtain ⟨hks', hfn⟩ := complainOutcome_eq_of_isSome hm hks
      exact Or.inr ⟨rm, hm.2.2.outcome_mono (some rm) hrm, hks', hfn ▸ hbad⟩

private theorem netCommitted_mono {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {s₁ s₂ : VSSNetState n F G params.threshold} {C_vec : Fin (params.threshold + 1) → G}
    (hm : NetStepRel s₁ s₂) (h : netCommitted params g s₁ C_vec) :
    netCommitted params g s₂ C_vec := by
  rcases h with ⟨hC, hks, hok⟩
  obtain ⟨hks', hfn⟩ := complainOutcome_eq_of_isSome hm hks
  refine ⟨hm.1.outcome_mono (some C_vec) hC, hks', hfn ▸ ?_⟩
  rcases hok with hnc | ⟨rm, hrm, hval⟩
  · exact Or.inl hnc
  · exact Or.inr ⟨rm, hm.2.2.outcome_mono (some rm) hrm, hval⟩

private theorem not_netAborted_of_netCommitted {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {stN : VSSNetState n F G params.threshold} {C_vec : Fin (params.threshold + 1) → G}
    (hc : netCommitted params g stN C_vec) (ha : netAborted params g stN) : False := by
  rcases hc with ⟨hC, _, hok⟩
  rcases ha with h0 | ⟨C_vec', hC', ⟨k, hk⟩, hres⟩
  · simp [hC] at h0
  · obtain rfl : C_vec = C_vec' := by simpa [hC] using hC'
    have hcomp : hasComplaint (fun j => (stN.complainBcast j).outcome.getD none) = true :=
      List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hk]⟩
    rcases hok with hnc | ⟨rm, hrm, hval⟩
    · exact hnc hcomp
    · rcases hres with hr0 | ⟨rm', hrm', _, hbad⟩
      · simp [hrm] at hr0
      · obtain rfl : rm = rm' := by simpa [hrm] using hrm'
        exact hbad hval

private def HonestComplainBcastInv {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (params : Shamir.Params F (Fin n)) (g : G) (j : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) : Prop :=
  HonestBcast (stN.complainBcast j) ∧
    (!stH.checked j →
      (stN.complainBcast j).submitted = none ∧ (stN.complainBcast j).outcome = none ∧
        stH.partyShare j = none) ∧
    ((stN.complainBcast j).submitted = some false →
      ∃ C_vec σ, stN.commitBcast.outcome = some (some C_vec) ∧
        stH.partyShare j = some σ ∧ Shamir.Feldman.verifyShare params g C_vec j σ)

private def vssProj {n : ℕ} {F G : Type} [Field F] (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (s : VSSSimState n F G params × VSSState n F) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  ({ s.1.hybrid with
      openReq := fun j => if j ∈ C then s.1.hybrid.openReq j else decide (j ∈ s.2.openReqs) },
    s.1.net)

private theorem vssProj_insert_openReq {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n)) (st : VSSSimState n F G params)
    (stF : VSSState n F) {i : Fin n} (hi : i ∉ C) :
    (({ (vssProj params C (st, stF)).1 with
          openReq := Function.update (vssProj params C (st, stF)).1.openReq i true },
        st.net) : VSSHybridState n F G params × VSSNetState n F G params.threshold) =
      vssProj params C
        (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
  dsimp only [vssProj]; congr 2; funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [hi]
  · by_cases hjC : j ∈ C <;> simp [hjC, hji]

private structure InvCorrupt {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (C : Finset (Fin n))
    (st : VSSSimState n F G params) (stF : VSSState n F) : Prop where
  corruptEq : stF.corrupt = C
  notSent : ¬st.hybrid.dealerSent
  notResolved : ¬st.hybrid.dealerResolved
  dealerInputNone : st.hybrid.dealerInput = none
  dealerRandNone : st.hybrid.dealerRand = none
  complainHonest : ∀ j ∉ C, HonestComplainBcastInv params g j st.hybrid st.net
  dealNone : ∀ j ∉ C, st.hybrid.dealOut j = none ↔ j ∉ stF.dealtDelivered
  dealAbort : (stF.dealOutcome = some none → netAborted params g st.net) ∧
    (∀ j ∉ C, st.hybrid.dealOut j = some false → stF.dealOutcome = some none)
  dealOk : (∀ v, stF.dealOutcome = some (some v) →
      ∃ C_vec, netCommitted params g st.net C_vec ∧ v • g = C_vec 0) ∧
    (∀ j ∉ C, st.hybrid.dealOut j = some true →
      ∃ C_vec v, st.hybrid.dealCommit j = some C_vec ∧ stF.dealOutcome = some (some v) ∧
        netCommitted params g st.net C_vec ∧ v • g = C_vec 0)
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  openReqHonest : (∃ j ∉ C, j ∈ stF.openReqs) → stF.honestOpen = true
  openOutSync : (∀ j ∉ C, st.hybrid.openOut j = none ↔ j ∉ stF.openDelivered) ∧
    (∀ j ∉ C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

private theorem invCorrupt_init {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (κ : ℕ)
    (C : Finset (Fin n)) :
    InvCorrupt params g C { net := VSSNetState.init n dealer F G params.threshold κ C }
      { corrupt := C } :=
  { corruptEq := rfl
    notSent := Bool.false_ne_true
    notResolved := Bool.false_ne_true
    dealerInputNone := rfl
    dealerRandNone := rfl
    complainHonest := fun j hj => by
      simp [HonestComplainBcastInv, HonestBcast, VSSNetState.init, hj]
    dealNone := fun _ _ => by simp
    dealAbort := ⟨nofun, fun _ _ h => nomatch h⟩
    dealOk := ⟨nofun, fun _ _ h => by cases h⟩
    openReqDealt := fun _ h => by simp at h
    openReqHonest := fun ⟨_, _, h⟩ => by simp at h
    openOutSync := ⟨fun _ _ => by simp, fun _ _ _ h => by cases h⟩ }

private theorem invCorrupt_openOps {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C : Finset (Fin n)) :
    SharedOpenOps params g C (InvCorrupt params g C) (vssProj params C) where
  toShared inv :=
    { corruptEq := inv.corruptEq
      dealNone := inv.dealNone
      dealFalseAbort := inv.dealAbort.2
      dealTrueOk := fun j hj h =>
        let ⟨Cv, v, hdc, hv, _, hvCv⟩ := inv.dealOk.2 j hj h
        ⟨Cv, v, hdc, hv, hvCv⟩
      openReqDealt := inv.openReqDealt
      openReqHonest := inv.openReqHonest
      openOutSync := inv.openOutSync }
  proj_eq _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  insertOpenReq inv hi hv hdd :=
    ⟨{ inv with
        openReqDealt := fun j hj => (Finset.mem_insert.mp hj).elim
          (fun h => h.symm ▸ ⟨⟨_, hv⟩, hdd⟩) (inv.openReqDealt j)
        openReqHonest := fun _ => rfl },
      vssProj_insert_openReq params C _ _ hi⟩
  deliverOpen inv _ _ hv hw :=
    ⟨{ inv with openOutSync := openOutSync_deliverOpen C _ _ hw hv inv.openOutSync }, rfl⟩

private theorem invCorrupt_step_party {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (i : Fin n)
    (x : VSSInput F) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvCorrupt params g C st stF) :
    VSSStepRel dealer params g codec κ C (InvCorrupt params g C) (vssProj params C)
      st stF (.inl (i, x)) :=
  step_party_shared dealer params g codec κ C (invCorrupt_openOps params g C) i x inv
    fun m hi =>
      have hne : i ≠ dealer := fun he => hi (he ▸ hd)
      step_of_pure_eq (vssProj params C) none
        (closeEval_real_party dealer params g codec κ C i (.deal m) _ _)
        (by simp [vssProj, hi, hne])
        (closeEval_exec_ideal_party_eq dealer params g codec κ C i (.deal m) st stF
          (by simp [hi, VSSState.onInput, hne])) inv

private theorem invCorrupt_of_netStep {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G} {C : Finset (Fin n)}
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    {stH' : VSSHybridState n F G params} {stN' : VSSNetState n F G params.threshold}
    (hm : NetStepRel st.net stN') (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH' stN')
    (hk : stH'.dealerSent = st.hybrid.dealerSent ∧ stH'.dealerResolved = st.hybrid.dealerResolved ∧
      stH'.dealerInput = st.hybrid.dealerInput ∧ stH'.dealerRand = st.hybrid.dealerRand ∧
      stH'.openOut = st.hybrid.openOut ∧ stH'.dealOut = st.hybrid.dealOut)
    (hdc : ∀ j ∉ C, st.hybrid.dealOut j = some true → stH'.dealCommit j = st.hybrid.dealCommit j) :
    InvCorrupt params g C { st with hybrid := stH', net := stN' } stF := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  exact
    { corruptEq := inv.corruptEq
      notSent := h1 ▸ inv.notSent
      notResolved := h2 ▸ inv.notResolved
      dealerInputNone := h3.trans inv.dealerInputNone
      dealerRandNone := h4.trans inv.dealerRandNone
      complainHonest := hc
      dealNone := h6 ▸ inv.dealNone
      dealAbort := ⟨fun h => netAborted_mono hm (inv.dealAbort.1 h), h6 ▸ inv.dealAbort.2⟩
      dealOk := ⟨fun v hv =>
          let ⟨Cv, hnc, hvg⟩ := inv.dealOk.1 v hv
          ⟨Cv, netCommitted_mono hm hnc, hvg⟩,
        fun j hj hd =>
          let ⟨Cv, v, hdc', hdo, hnc, hvg⟩ := inv.dealOk.2 j hj (h6 ▸ hd)
          ⟨Cv, v, (hdc j hj (h6 ▸ hd)).trans hdc', hdo, netCommitted_mono hm hnc, hvg⟩⟩
      openReqDealt := inv.openReqDealt
      openReqHonest := inv.openReqHonest
      openOutSync := h5 ▸ inv.openOutSync }

private theorem honestComplainBcastInv_of_unchanged {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] {params : Shamir.Params F (Fin n)} {g : G} {j : Fin n}
    {stH stH' : VSSHybridState n F G params} {stN stN' : VSSNetState n F G params.threshold}
    (h : HonestComplainBcastInv params g j stH stN) (hc : stH'.checked j = stH.checked j)
    (hp : (stN.complainBcast j).outcome ≠ some (some true) →
      stH'.partyShare j = stH.partyShare j)
    (hcb : stN'.complainBcast j = stN.complainBcast j)
    (hcm : ∀ v, stN.commitBcast.outcome = some v → stN'.commitBcast.outcome = some v) :
    HonestComplainBcastInv params g j stH' stN' := by
  obtain ⟨⟨hsc, hout⟩, hbef, hsub⟩ := h
  refine ⟨⟨hcb ▸ hsc, hcb ▸ hout⟩, fun hchk => ?_, fun hsf => ?_⟩
  · obtain ⟨a, b, c⟩ := hbef (hc ▸ hchk)
    exact ⟨hcb ▸ a, hcb ▸ b, (hp (by simp [b])).trans c⟩
  · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsub (hcb ▸ hsf)
    refine ⟨Cv, σ, hcm (some Cv) hCv, (hp ?_).trans hps, hv⟩
    cases hco : (stN.complainBcast j).outcome with
    | none => simp
    | some v =>
      obtain ⟨b, hsb, rfl⟩ := hout v hco
      obtain rfl := Option.some.inj (hsb.symm.trans (hcb ▸ hsf))
      simp

private theorem honestComplainBcastInv_stepRouted {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold)
      (VSSNetBackQ n F G params.threshold))
    {stH : VSSHybridState n F G params} {stN : VSSNetState n F G params.threshold}
    {j : Fin n} (hj : j ∉ C) (h : HonestComplainBcastInv params g j stH stN) :
    HonestComplainBcastInv params g j stH (stN.stepRouted dealer codec C subQ).2 := by
  obtain ⟨hb0, hbef, hsubF⟩ := h
  have hnet := netStepRel_stepRouted dealer codec C subQ stN
  have hb' : HonestBcast ((stN.stepRouted dealer codec C subQ).2.complainBcast j) :=
    hb0.of_stepRel (hnet.2.1 j)
  have hcb_sub :
      ((stN.stepRouted dealer codec C subQ).2.complainBcast j).submitted =
        (stN.complainBcast j).submitted := by
    rcases subQ with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte]
        exact (vssNet_onInput_ne_submitted dealer codec hi x stN).1 j hj
      · simp [VSSNetState.stepRouted, routedPure_inl, hi]
    · cases bq with
      | complainB k q =>
        dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
        rcases eq_or_ne k j with rfl | hkj
        · rw [Function.update_self]; exact BroadcastState.onBackdoor_submitted_eq q _
        · simp [Function.update_of_ne hkj.symm]
      | commitB _ | shareB _ _ | resolveB _ | openB _ =>
        simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
  refine ⟨hb', fun hchk => ?_, fun hsf => ?_⟩
  · obtain ⟨h1, -, h3⟩ := hbef hchk
    have hsub' : ((stN.stepRouted dealer codec C subQ).2.complainBcast j).submitted = none :=
      hcb_sub.trans h1
    exact ⟨hsub', hb'.outcome_eq_none hsub', h3⟩
  · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsubF (hcb_sub.symm.trans hsf)
    exact ⟨Cv, σ, hnet.1.outcome_mono (some Cv) hCv, hps, hv⟩

private theorem stepPartyCheckPure_props {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) {C : Finset (Fin n)} (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold)
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH stN) :
    let p := stepPartyCheckPure dealer params g codec i stH stN
    (∃ c ps, p.1 = { stH with checked := c, partyShare := ps }) ∧ NetStepRel stN p.2 ∧
      ∀ j ∉ C, HonestComplainBcastInv params g j p.1 p.2 := by
  dsimp only [stepPartyCheckPure]
  by_cases hchk : stH.checked i
  · simp only [hchk, ↓reduceIte]; exact ⟨⟨_, _, rfl⟩, netStepRel_refl stN, hc⟩
  simp only [hchk, Bool.false_eq_true, ↓reduceIte]
  have h12 := netStepRel_trans (vssNet_onInput_broadcastStepRel dealer codec i .pollCommit stN)
    (vssNet_onInput_broadcastStepRel dealer codec i .recvShare _)
  have hnone : ∀ j ∉ C, HonestComplainBcastInv params g j stH
      ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i .recvShare).2 :=
    fun j hj => honestComplainBcastInv_of_unchanged (hc j hj) rfl (fun _ => rfl) rfl (fun _ => id)
  rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
      .recvShare).1 with _ | ⟨_ | w | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  have leaf (b : Bool) (ps : Fin n → Option F) (hps : ∀ j ≠ i, ps j = stH.partyShare j)
      (hb : b = false → ∃ σ, ps i = some σ ∧ Shamir.Feldman.verifyShare params g Cv i σ) :
      let s' := (((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .recvShare).2.onInput dealer codec i (.sendComplain b)).2
      let h' := { stH with checked := Function.update stH.checked i true, partyShare := ps }
      (∃ c ps', h' = { stH with checked := c, partyShare := ps' }) ∧ NetStepRel stN s' ∧
        ∀ j ∉ C, HonestComplainBcastInv params g j h' s' := by
    refine ⟨⟨_, _, rfl⟩,
      netStepRel_trans h12 (vssNet_onInput_broadcastStepRel _ _ _ _ _), fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨hb0, hbef, -⟩ := hc j hj
      obtain ⟨h1, h2, -⟩ := hbef (by simp [hchk])
      have hsr := broadcastStepRel_onInput j j (.broadcast b) (stN.complainBcast j)
      refine ⟨?_, fun hfalse => by simp at hfalse, fun hsf => ?_⟩
      · simpa [VSSNetState.onInput] using hb0.of_stepRel hsr
      · have hb0' : b = false :=
          Option.some.inj (by simpa [VSSNetState.onInput, BroadcastState.onInput, h1, h2] using
            hsf.symm)
        obtain ⟨σ, hσ, hv⟩ := hb hb0'
        exact ⟨Cv, σ, commitOut_delivered_outcome dealer codec j stN hrc, hσ, hv⟩
    · exact honestComplainBcastInv_of_unchanged (hc j hj) (by simp [Function.update_of_ne hji])
        (fun _ => hps j hji) (by simp [VSSNetState.onInput, Function.update_of_ne hji])
        (fun _ => id)
  dsimp only
  cases codec.dec w with
  | none => exact leaf true stH.partyShare (fun _ _ => rfl) nofun
  | some σ =>
    dsimp only; split_ifs with hv
    · exact leaf false _ (fun j hji => Function.update_of_ne hji _ _) fun _ => ⟨σ, by simp, hv⟩
    · exact leaf true stH.partyShare (fun _ _ => rfl) nofun

private theorem verifyShare_honestShareAtDeal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) {i : Fin n} {stH : VSSHybridState n F G params}
    {stN : VSSNetState n F G params.threshold} {Cv : Fin (params.threshold + 1) → G}
    {compl : Fin n → Option Bool} (hCv : stN.commitBcast.outcome = some (some Cv))
    (hpc : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 = some compl)
    (hres : ¬hasComplaint compl ∨
      ∃ rm, ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i .pollResolve).1 =
        some (.resolveOut (.delivered (some rm))) ∧ validResMap params g Cv compl rm = true)
    {k : Fin n} (hk : HonestComplainBcastInv params g k stH stN) :
    Shamir.Feldman.verifyShare params g Cv k
      (honestShareAtDeal dealer params codec i stH stN k) := by
  obtain ⟨hks, hcompl⟩ := pollComplainMap_props i hpc
  obtain ⟨⟨-, hout⟩, -, hsub⟩ := hk
  cases ho : (stN.complainBcast k).outcome with
  | none => exact False.elim (by have hs := hks k; simp [VSSNetState.onInput, ho] at hs)
  | some v =>
    obtain ⟨b, hsb, rfl⟩ := hout v ho
    have hck : compl k = some b := by simp [hcompl, VSSNetState.onInput, ho]
    dsimp only [honestShareAtDeal]; rw [hpc, Option.getD_some, hck]
    cases b
    · obtain ⟨Cv', σ, hCv', hps, hver⟩ := hsub hsb
      obtain rfl : Cv = Cv' := by simpa [hCv] using hCv'
      simpa [hps] using hver
    · have hhas : hasComplaint compl = true :=
        List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hck]⟩
      obtain ⟨rm, _, hval⟩ := hres.resolve_left (not_not.mpr hhas)
      have hkval := (List.all_eq_true.mp hval) k (List.mem_finRange k)
      cases hrm : rm k <;> simp_all

private theorem stepFinishDealPure_true_committed_aux {n : ℕ} (dealer : Fin n) {F G : Type}
    [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) {C : Finset (Fin n)} (hSum : params.threshold + C.card < n)
    {i : Fin n} {stH : VSSHybridState n F G params} {stN : VSSNetState n F G params.threshold}
    {Cv : Fin (params.threshold + 1) → G} {compl : Fin n → Option Bool}
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH stN)
    (hCv : stN.commitBcast.outcome = some (some Cv))
    (hpc : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 = some compl)
    (hres : ¬hasComplaint compl ∨
      ∃ rm, ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i .pollResolve).1 =
        some (.resolveOut (.delivered (some rm))) ∧ validResMap params g Cv compl rm = true) :
    (extractCorruptSecret dealer params codec C i stH stN) • g = Cv 0 := by
  have hauth : Shamir.authorized params (Finset.univ \ C) := by
    rw [Shamir.authorized, Finset.card_sdiff]
    simp [Finset.subset_univ]; omega
  exact Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params g Cv hauth _ fun k =>
    verifyShare_honestShareAtDeal dealer params g codec hCv hpc hres
      (hc k.val (Finset.mem_sdiff.mp k.property).2)

private theorem stepFinishDealPure_some {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) {C : Finset (Fin n)} (hSum : params.threshold + C.card < n) {i : Fin n}
    {stH : VSSHybridState n F G params} {stN : VSSNetState n F G params.threshold}
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH stN) (hdn : stH.dealOut i = none)
    {b : Bool} (hb : (stepFinishDealPure dealer params g codec i stH stN).1.dealOut i = some b) :
    let p := stepFinishDealPure dealer params g codec i stH stN
    (b = false → netAborted params g p.2) ∧
      (b = true → ∃ Cv, p.1.dealCommit i = some Cv ∧ netCommitted params g p.2 Cv ∧
        (extractCorruptSecret dealer params codec C i stH stN) • g = Cv 0) := by
  dsimp only [stepFinishDealPure] at hb ⊢
  simp only [hdn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> simp only [hrc] at hb ⊢ <;> try (simp [hdn] at hb; done)
  · simp only [Function.update_self, Option.some.injEq] at hb; subst hb
    exact ⟨fun _ => Or.inl (commitOut_delivered_outcome dealer codec i stN hrc), nofun⟩
  cases hpc : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
  | none => simp [hpc, hdn] at hb
  | some compl =>
    have hCv := commitOut_delivered_outcome dealer codec i stN hrc
    have aux := stepFinishDealPure_true_committed_aux dealer params g codec hSum hc hCv hpc
    obtain ⟨hks, rfl⟩ := pollComplainMap_props i hpc
    simp only [hpc] at hb ⊢
    split_ifs at hb ⊢ with hnc
    · simp only [Function.update_self, Option.some.injEq] at hb; subst hb
      have hno : ¬hasComplaint (fun k => ((stN.onInput dealer codec i
          .pollCommit).2.complainBcast k).outcome.getD none) := by simpa using hnc
      exact ⟨nofun, fun _ => ⟨Cv, by simp, ⟨hCv, hks, Or.inl hno⟩, aux (Or.inl hno)⟩⟩
    have hc' : hasComplaint (fun k => ((stN.onInput dealer codec i
        .pollCommit).2.complainBcast k).outcome.getD none) = true := by simpa using hnc
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hc'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks k)
    dsimp [VSSNetState.onInput] at hv hk
    rw [hv, Option.getD_some, beq_iff_eq] at hk
    have hcomp : ∃ k, (stN.complainBcast k).outcome = some (some true) := ⟨k, hk ▸ hv⟩
    dsimp only [finishDealOfReplies] at hb ⊢
    rcases hrr : ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .pollResolve).1 with _ | ⟨_ | _ | _ | ⟨⟨_ | rm⟩⟩ | _⟩ <;>
      simp only [hrr] at hb ⊢ <;> try (simp [hdn] at hb; done)
    · simp only [Function.update_self, Option.some.injEq] at hb; subst hb
      exact ⟨fun _ => Or.inr ⟨Cv, hCv, hcomp,
        Or.inl (resolveOut_delivered_outcome dealer codec i _ hrr)⟩, nofun⟩
    have hres := resolveOut_delivered_outcome dealer codec i _ hrr
    by_cases hval : validResMap params g Cv (fun k => ((stN.onInput dealer codec i
        .pollCommit).2.complainBcast k).outcome.getD none) rm = true
    · simp only [hval, ↓reduceIte, Function.update_self, Option.some.injEq] at hb ⊢; subst hb
      exact ⟨nofun, fun _ => ⟨Cv, by simp, ⟨hCv, hks, Or.inr ⟨rm, hres, hval⟩⟩,
        aux (Or.inr ⟨rm, hrr, hval⟩)⟩⟩
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        Option.some.injEq] at hb; subst hb
      exact ⟨fun _ => Or.inr ⟨Cv, hCv, hcomp, Or.inr ⟨rm, hres, hks,
        by simpa [VSSNetState.onInput] using hval⟩⟩, nofun⟩

private theorem invCorrupt_of_deliverDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G} {C : Finset (Fin n)}
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    {stH' : VSSHybridState n F G params}
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH' st.net)
    (hk : stH'.dealerSent = st.hybrid.dealerSent ∧ stH'.dealerResolved = st.hybrid.dealerResolved ∧
      stH'.dealerInput = st.hybrid.dealerInput ∧ stH'.dealerRand = st.hybrid.dealerRand ∧
      stH'.openOut = st.hybrid.openOut)
    {i : Fin n} (hoth : ∀ j ≠ i, stH'.dealOut j = st.hybrid.dealOut j ∧
      stH'.dealCommit j = st.hybrid.dealCommit j ∧ stH'.partyShare j = st.hybrid.partyShare j)
    {b : Bool} (hp : stH'.dealOut i = some b) (val : F)
    (hab : b = false → netAborted params g st.net)
    (hcom : b = true → ∃ Cv, stH'.dealCommit i = some Cv ∧ netCommitted params g st.net Cv ∧
      val • g = Cv 0) :
    InvCorrupt params g C { st with hybrid := stH' } { stF with
      dealOutcome := some (stF.dealOutcome.getD (if b then some val else none)),
      dealtDelivered := insert i stF.dealtDelivered } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  generalize ho : stF.dealOutcome.getD (if b then some val else none) = o
  have hold : ∀ x, stF.dealOutcome = some x → x = o := fun x h => by
    rw [← ho, h, Option.getD_some]
  have hG : (o = none → netAborted params g st.net) ∧
      ∀ v, o = some v → ∃ Cv, netCommitted params g st.net Cv ∧ v • g = Cv 0 := by
    rcases hdo : stF.dealOutcome with _ | _ | v₀
    · cases b <;> simp only [hdo, Option.getD_none, Bool.false_eq_true, ↓reduceIte] at ho <;>
        subst ho
      · exact ⟨fun _ => hab rfl, nofun⟩
      · obtain ⟨Cv, -, hnc, hv⟩ := hcom rfl
        exact ⟨nofun, fun v h => ⟨Cv, hnc, Option.some.inj h ▸ hv⟩⟩
    · rw [← hold _ hdo]; exact ⟨fun _ => inv.dealAbort.1 hdo, nofun⟩
    · obtain ⟨Cv, hnc, hv⟩ := inv.dealOk.1 v₀ hdo
      rw [← hold _ hdo]; exact ⟨nofun, fun v h => ⟨Cv, hnc, Option.some.inj h ▸ hv⟩⟩
  have hb0 : b = false → o = none := fun hb => by
    cases o with
    | none => rfl
    | some v => exact (not_netAborted_of_netCommitted (hG.2 v rfl).choose_spec.1 (hab hb)).elim
  have hb1 : b = true → ∃ Cv v, stH'.dealCommit i = some Cv ∧ o = some v ∧
      netCommitted params g st.net Cv ∧ v • g = Cv 0 := fun hb => by
    obtain ⟨Cv, hdc, hnc, -⟩ := hcom hb
    cases o with
    | none => exact (not_netAborted_of_netCommitted hnc (hG.1 rfl)).elim
    | some v =>
      obtain ⟨Cv', hnc', hv⟩ := hG.2 v rfl
      obtain rfl : Cv = Cv' := by simpa [hnc.1] using hnc'.1
      exact ⟨Cv, v, hdc, rfl, hnc, hv⟩
  exact
    { corruptEq := inv.corruptEq, notSent := h1 ▸ inv.notSent, notResolved := h2 ▸ inv.notResolved
      dealerInputNone := h3.trans inv.dealerInputNone
      dealerRandNone := h4.trans inv.dealerRandNone, complainHonest := hc
      dealNone := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [hp]
        · simp [(hoth j hji).1, hji, inv.dealNone j hj]
      dealAbort := ⟨fun h => hG.1 (Option.some.inj h), fun j hj h => congrArg some <| by
        rcases eq_or_ne j i with rfl | hji
        · exact hb0 (by simpa [hp] using h)
        · exact (hold _ (inv.dealAbort.2 j hj ((hoth j hji).1 ▸ h))).symm⟩
      dealOk := ⟨fun v h => hG.2 v (Option.some.inj h), fun j hj h => by
        rcases eq_or_ne j i with rfl | hji
        · obtain ⟨Cv, v, hdc, hv, hnc, hvg⟩ := hb1 (by simpa [hp] using h)
          exact ⟨Cv, v, hdc, congrArg some hv, hnc, hvg⟩
        · obtain ⟨Cv, v, hdc, hv, hnc, hvg⟩ := inv.dealOk.2 j hj ((hoth j hji).1 ▸ h)
          exact ⟨Cv, v, (hoth j hji).2.1.trans hdc, congrArg some (hold _ hv).symm, hnc, hvg⟩⟩
      openReqDealt := fun j hj =>
        let ⟨⟨v, hv⟩, hdd⟩ := inv.openReqDealt j hj
        ⟨⟨v, congrArg some (hold _ hv).symm⟩, Finset.mem_insert_of_mem hdd⟩
      openReqHonest := inv.openReqHonest
      openOutSync := ⟨fun j hj => h5 ▸ inv.openOutSync.1 j hj,
        fun j hj v h => congrArg some (hold _ (inv.openOutSync.2 j hj v (h5 ▸ h))).symm⟩ }

private theorem invCorrupt_step_partyCheck {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    VSSStepRel dealer params g codec κ C (InvCorrupt params g C) (vssProj params C)
      st stF (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  by_cases hi : i ∈ C
  · refine step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
      (closeEval_real_stepPartyCheck dealer params g codec κ C i _ _) (by simp [vssProj, hi])
      (closeEval_exec_ideal_pure (by simp [vssSim, simStepPartyCheck, hi, StateT.run])) inv
  · by_cases hchk : st.hybrid.checked i
    · exact step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
        (closeEval_real_stepPartyCheck dealer params g codec κ C i _ _)
        (by simp [vssProj, hi, stepPartyCheckPure, hchk])
        (closeEval_exec_ideal_pure (by simp [vssSim, simStepPartyCheck, hi, hchk, StateT.run])) inv
    · obtain ⟨⟨c, ps, hp1⟩, hm, hc⟩ :=
        stepPartyCheckPure_props dealer params g codec i st.hybrid st.net inv.complainHonest
      have hInv' := invCorrupt_of_netStep inv hm hc (hp1 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
        fun _ _ _ => hp1 ▸ rfl
      refine step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
        (closeEval_real_stepPartyCheck dealer params g codec κ C i _ _)
        (by simp [vssProj, hi, stepPartyCheckPure_openReq, hp1])
        (closeEval_exec_ideal_pure (by simp [vssSim, simStepPartyCheck, hi, hd, hchk, StateT.run]))
        hInv'

private theorem invCorrupt_step_finishDeal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C)
    (hSum : params.threshold + C.card < n) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    VSSStepRel dealer params g codec κ C (InvCorrupt params g C) (vssProj params C)
      st stF (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  by_cases hskip : (decide (i ∈ C) || (st.hybrid.dealOut i).isSome) = true
  · refine step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
      (closeEval_real_stepFinishDeal dealer params g codec κ C i _ _) ?_
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack))
        (by simp [vssSim, simStepFinishDeal, StateT.run, hskip])) inv
    by_cases hi : i ∈ C
    · simp only [vssProj, hi, ↓reduceIte]
    · have hdo : (st.hybrid.dealOut i).isSome = true := by simpa [hi] using hskip
      simp only [vssProj, hi, ↓reduceIte, stepFinishDealPure, hdo]
  have hi : i ∉ C := fun h => by simp [h] at hskip
  have hdn : st.hybrid.dealOut i = none := by simpa [hi, Option.isSome_iff_ne_none] using hskip
  let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
  have hp2 : p.2 = st.net := stepFinishDealPure_snd dealer params g codec i st.hybrid st.net
  obtain ⟨h1, h2, h3, h4, hchk, hor, -, hoo, hoth, hps⟩ :=
    stepFinishDealPure_fields dealer params g codec i st.hybrid st.net
  have hc : ∀ j ∉ C, HonestComplainBcastInv params g j p.1 st.net := fun j hj =>
    honestComplainBcastInv_of_unchanged (inv.complainHonest j hj) (congrFun hchk j)
      (fun ho => (eq_or_ne j i).elim (fun h => by subst h; exact not_not.mp fun hne => ho (hps hne))
        fun hji => (hoth j hji).2.2) rfl (fun _ => id)
  cases hp : p.1.dealOut i with
  | none =>
    refine step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
      (closeEval_real_stepFinishDeal dealer params g codec κ C i _ _)
      (by simp [vssProj, hi, p, stepFinishDealPure_openReq, hor, hp2])
      (closeEval_exec_ideal_pure (by
        simp [vssSim, simStepFinishDeal, StateT.run, hskip, p, hp, hp2]))
      (invCorrupt_of_netStep inv (netStepRel_refl st.net) hc
        ⟨h1, h2, h3, h4, hoo, funext fun j => (eq_or_ne j i).elim (fun h => h ▸ hp.trans hdn.symm)
          fun hji => (hoth j hji).1⟩
        fun j _ hj => (hoth j fun h => by simp [h, hdn] at hj).2.1)
  | some b =>
    have hstF (w : Option F) :
        ((stF.onBackdoor dealer (fun s => s • g) (.corruptDeal w)).2.onBackdoor dealer
          (fun s => s • g) (.deliverDeal i)).2 = { stF with
          dealOutcome := some (stF.dealOutcome.getD w),
          dealtDelivered := insert i stF.dealtDelivered } := by
      cases hdo : stF.dealOutcome <;> simp [VSSState.onBackdoor, inv.corruptEq, hd, hdo]
    have hS : ((vssSim n dealer F G params g codec κ C).handle
        (.inr (.inl (.stepFinishDeal i)))).run st =
        (do let _ ← ProbOracleComp.query (.inr (VSSBackQ.corruptDeal (if b then
              some (extractCorruptSecret dealer params codec C i st.hybrid st.net) else none)))
            let _ ← ProbOracleComp.query (.inr (VSSBackQ.deliverDeal i))
            return (.inr (.inl .ack), { st with hybrid := p.1 })) := by
      cases b <;> simp [vssSim, simStepFinishDeal, StateT.run, hskip, hd, p, hp, hp2]
    refine step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
      (closeEval_real_stepFinishDeal dealer params g codec κ C i _ _)
      (by simp [vssProj, hi, p, stepFinishDealPure_openReq, hor, hp2])
      ((closeEval_exec_ideal_two_backdoor dealer params g codec κ C _ st stF _ _ _ hS).trans
        (congrArg (fun x => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack),
          ({ st with hybrid := p.1 }, x))) (hstF _))) ?_
    obtain ⟨hbf, hbt⟩ :=
      stepFinishDealPure_some dealer params g codec hSum inv.complainHonest hdn hp
    cases b
    · exact invCorrupt_of_deliverDeal inv hc ⟨h1, h2, h3, h4, hoo⟩ hoth hp _
        (fun hb => hp2 ▸ hbf hb) nofun
    · exact invCorrupt_of_deliverDeal inv hc ⟨h1, h2, h3, h4, hoo⟩ hoth hp _ nofun fun hb =>
        let ⟨Cv, hdc, hnc, hval⟩ := hbt hb; ⟨Cv, hdc, hp2 ▸ hnc, hval⟩

private theorem invCorrupt_step_open {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    VSSStepRel dealer params g codec κ C (InvCorrupt params g C) (vssProj params C)
      st stF (.inr (.inr (.inl (.stepOpen i)))) :=
  step_open_shared dealer params g codec κ C (invCorrupt_openOps params g C) i inv
    fun hi hos hdo hmem =>
      let k := simOpenCont dealer params codec C i st
      have hS : ((vssSim n dealer F G params g codec κ C).handle
          (.inr (.inl (.stepOpen i)))).run st = ProbOracleComp.query (.inr .poll) >>= k := by
        simp [vssSim, simStepOpen, StateT.run, hi, hos, hdo, k]
      match hps : st.hybrid.partyShare i with
      | none =>
        step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
          (closeEval_real_stepOpen dealer params g codec κ C i _ _)
          (by simp [vssProj, hi, stepOpenPure, hmem, hos, hdo, hps])
          (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
            (.inr (.inl .ack), st) hS (by simp [k, simOpenCont, VSSState.status, hmem, hd, hps]))
          inv
      | some σ =>
        let st' : VSSSimState n F G params :=
          { st with
              hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
              net := (st.net.onInput dealer codec i (.sendOpen σ)).2 }
        step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
          (closeEval_real_stepOpen dealer params g codec κ C i _ _)
          (by simp [vssProj, hi, stepOpenPure, hmem, hos, hdo, hps, st'])
          (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
            (.inr (.inl .ack), st') hS
            (by simp [k, simOpenCont, VSSState.status, hmem, hps, hd, st']))
          { inv with
            complainHonest := fun j hj => honestComplainBcastInv_of_unchanged
              (inv.complainHonest j hj) rfl (fun _ => rfl) rfl (fun _ => id) }

private theorem invCorrupt_step_finishOpen {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    (hg : g ≠ 0) :
    VSSStepRel dealer params g codec κ C (InvCorrupt params g C) (vssProj params C)
      st stF (.inr (.inr (.inl (.stepFinishOpen i)))) :=
  step_finishOpen_shared dealer params hg codec κ C (invCorrupt_openOps params g C) i inv

private theorem invCorrupt_step_subNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold)
      (VSSNetBackQ n F G params.threshold))
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    VSSStepRel dealer params g codec κ C (InvCorrupt params g C) (vssProj params C)
      st stF (.inr (.inr (.inr subQ))) := by
  have hInv' : InvCorrupt params g C
      ({ st with net := (st.net.stepRouted dealer codec C subQ).2 }) stF :=
    invCorrupt_of_netStep inv (netStepRel_stepRouted dealer codec C subQ st.net)
      (fun j hj => honestComplainBcastInv_stepRouted dealer params g codec C subQ hj
        (inv.complainHonest j hj)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ _ => rfl
  exact step_of_pure_eq (vssProj params C)
    (.inr (.inr (st.net.stepRouted dealer codec C subQ).1))
    (closeEval_real_subNet dealer params g codec κ C subQ _ _) rfl
    (closeEval_exec_ideal_pure rfl) hInv'

private theorem eval_exec_vssProtocol_eq_ideal_corrupt {n : ℕ} (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (hSum : params.threshold + C.card < n)
    {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  refine eval_exec_vssProtocol_eq_of_kernel (InvCorrupt params g C) (vssProj params C)
    (fun q st stF inv => ?_) ?_ (invCorrupt_init dealer params g κ C) program
  · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact invCorrupt_step_party dealer params g codec κ C hd i x inv
    · exact step_of_pure_eq (vssProj params C) (.inl none)
        (closeEval_real_routed_party dealer params g codec κ C i x _ _) rfl
        (closeEval_exec_ideal_pure rfl) inv
    · exact step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
        (closeEval_real_stepDealer dealer params g codec κ C _ _) (by simp [vssProj, hd])
        (closeEval_exec_ideal_pure (by simp [vssSim, simStepDealer, hd, StateT.run])) inv
    · exact invCorrupt_step_partyCheck dealer params g codec κ C hd i inv
    · exact step_of_pure_eq (vssProj params C) (.inr (.inl .ack))
        (closeEval_real_stepDealerResolve dealer params g codec κ C _ _) (by simp [vssProj, hd])
        (closeEval_exec_ideal_pure (by simp [vssSim, simStepDealerResolve, hd, StateT.run])) inv
    · exact invCorrupt_step_finishDeal dealer params g codec κ C hd hSum i inv
    · exact invCorrupt_step_open dealer params g codec κ C hd i inv
    · exact invCorrupt_step_finishOpen dealer params g codec κ C i inv hg
    · exact invCorrupt_step_subNet dealer params g codec κ C subQ inv
  · simp only [vssProj, Prod.mk.injEq, and_true]; congr 1; funext j; simp

/-! ### 4. Honest-dealer kernel (`dealer ∉ C`) -/

private noncomputable def rSimOf {n : ℕ} {F : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (s : F) (σT : Fin n → F) :
    Shamir.Randomness params :=
  Shamir.interpCoeffs params (vssSimT params C) hT.le s fun j => σT j.val

private theorem share_rSimOf {n : ℕ} {F : Type} [Field F] (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hT : (vssSimT params C).card = params.threshold) (s : F)
    (σT : Fin n → F) {j : Fin n} (hj : j ∈ vssSimT params C) :
    Shamir.share params (rSimOf params C hT s σT) s j = σT j :=
  Shamir.share_interpCoeffs params (vssSimT params C) hT.le s (fun k => σT k.val) ⟨j, hj⟩

private noncomputable def honestHybridOf {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F) : VSSHybridState n F G params :=
  let rand := if st.hybrid.dealerSent then
      match stF.submitted, st.simTShares with
      | some s, some σT => some (rSimOf params C hT s σT)
      | _, _ => none
    else none
  { dealerInput := stF.submitted
    dealerRand := rand
    dealerSent := st.hybrid.dealerSent
    dealerResolved := st.hybrid.dealerResolved
    checked := st.hybrid.checked
    partyShare := fun j =>
      match stF.submitted, rand with
      | some s, some r => if st.hybrid.checked j then some (Shamir.share params r s j) else none
      | _, _ => none
    dealOut := st.hybrid.dealOut
    dealCommit := st.hybrid.dealCommit
    openReq := fun j => if j ∈ C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)
    openSent := st.hybrid.openSent
    openOut := st.hybrid.openOut }

private noncomputable def honestNetOf {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F) : VSSNetState n F G params.threshold :=
  if st.hybrid.dealerSent then
    match stF.submitted, st.simTShares with
    | some s, some σT =>
      let r := rSimOf params C hT s σT
      { st.net with
        shareChan := fun j =>
          let c := st.net.shareChan j
          if j ∈ C then c else { c with msg := some (codec.enc (Shamir.share params r s j)) } }
    | _, _ => st.net
  else st.net

private noncomputable def honestProj {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    (s : VSSSimState n F G params × VSSState n F) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  (honestHybridOf params C hT s.1 s.2, honestNetOf params codec C hT s.1 s.2)

private structure InvHonest {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (C : Finset (Fin n)) (hT : (vssSimT params C).card = params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F) : Prop where
  corruptEq : stF.corrupt = C
  notSent : ¬st.hybrid.dealerSent →
    st.simTShares = none ∧ stF.dealOutcome = none ∧ ¬st.hybrid.dealerResolved ∧
      (∀ j, j ∉ C → st.hybrid.checked j = false ∧ st.hybrid.dealOut j = none ∧
        st.hybrid.dealCommit j = none ∧ ¬st.hybrid.openSent j ∧ st.hybrid.openOut j = none) ∧
      st.net.commitBcast.submitted = none ∧ st.net.resolveBcast.submitted = none ∧
      (∀ j, (st.net.shareChan j).msg = none ∧ (st.net.shareChan j).live = false ∧
        (st.net.shareChan j).delivered = false)
  notSentChecked : ¬st.hybrid.dealerSent → ∀ j ∈ C, st.hybrid.checked j = false
  sentOk : st.hybrid.dealerSent = true →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      st.net.commitBcast.submitted =
        some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s) ∧
      (∀ j, (st.net.shareChan j).msg =
        some (codec.enc (if j ∈ vssSimT params C then σT j else 0)))
  commitHonest : HonestBcast st.net.commitBcast
  resolveHonest : HonestBcast st.net.resolveBcast
  notResolved : ¬st.hybrid.dealerResolved → st.net.resolveBcast.submitted = none
  resolveSubmitted : ∀ rm, st.net.resolveBcast.submitted = some rm →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      ∃ compl : Fin n → Option Bool,
        (∀ k, compl k = (st.net.complainBcast k).outcome.getD none ∧
          (st.net.complainBcast k).outcome.isSome) ∧
        hasComplaint compl = true ∧
        rm = fun j => if compl j == some true then some (σT j) else none
  complainHonest : ∀ j ∉ C, HonestBcast (st.net.complainBcast j) ∧
    ((st.net.complainBcast j).submitted = none ∨ (st.net.complainBcast j).submitted = some false) ∧
    (st.hybrid.checked j = true ↔ (st.net.complainBcast j).submitted = some false)
  dealOutcomeSync :
    stF.dealOutcome = none ∨ ∃ s, stF.submitted = some s ∧ stF.dealOutcome = some (some s)
  dealNone : ∀ j ∉ C, st.hybrid.dealOut j = none ↔ j ∉ stF.dealtDelivered
  dealTrue : ∀ j ∉ C, st.hybrid.dealOut j = some true →
    st.hybrid.checked j = true ∧ ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      stF.dealOutcome = some (some s) ∧
      st.hybrid.dealCommit j = some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s)
  dealNeFalse : ∀ j ∉ C, st.hybrid.dealOut j ≠ some false
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  openReqHonest : (∃ j ∉ C, j ∈ stF.openReqs) → stF.honestOpen = true
  openOutSync : (∀ j ∉ C, st.hybrid.openOut j = none ↔ j ∉ stF.openDelivered) ∧
    (∀ j ∉ C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

private theorem InvHonest.sent_of_commit {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {Cv : Fin (params.threshold + 1) → G}
    (h : st.net.commitBcast.submitted = some Cv) : st.hybrid.dealerSent = true := by
  by_contra hns; obtain ⟨-, -, -, -, h0, -⟩ := inv.notSent hns; simp [h0] at h

private theorem InvHonest.sent_of_dealOut {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {j : Fin n} (hj : j ∉ C) {b : Bool}
    (h : st.hybrid.dealOut j = some b) : st.hybrid.dealerSent = true := by
  by_contra hns; obtain ⟨-, -, -, hpar, -⟩ := inv.notSent hns; simp [(hpar j hj).2.1] at h

private theorem InvHonest.of_shareChan {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {net : VSSNetState n F G params.threshold}
    (hc : net.commitBcast = st.net.commitBcast) (hco : net.complainBcast = st.net.complainBcast)
    (hr : net.resolveBcast = st.net.resolveBcast)
    (hm : ∀ j, (net.shareChan j).msg = (st.net.shareChan j).msg)
    (hns : ¬st.hybrid.dealerSent → ∀ j, (net.shareChan j).live = false ∧
      (net.shareChan j).delivered = false) :
    InvHonest dealer params g codec C hT { st with net := net } stF :=
  { inv with
    notSent := fun hn =>
      let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.notSent hn
      ⟨h1, h2, h3, h4, hc ▸ h5, hr ▸ h6, fun j => ⟨(hm j).trans (h7 j).1, hns hn j⟩⟩
    sentOk := fun hd =>
      let ⟨s, σT, hs, hsim, hcb, hmsg⟩ := inv.sentOk hd
      ⟨s, σT, hs, hsim, hc ▸ hcb, fun j => (hm j).trans (hmsg j)⟩
    commitHonest := hc ▸ inv.commitHonest, resolveHonest := hr ▸ inv.resolveHonest
    notResolved := fun hn => hr ▸ inv.notResolved hn
    resolveSubmitted := fun rm h =>
      let ⟨s, σT, hs, hsim, compl, hck, hhas, hrm⟩ := inv.resolveSubmitted rm (hr ▸ h)
      ⟨s, σT, hs, hsim, compl, fun k => hco ▸ hck k, hhas, hrm⟩
    complainHonest := fun j hj => hco ▸ inv.complainHonest j hj }

private theorem invHonest_init {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) :
    InvHonest dealer params g codec C hT
      { net := VSSNetState.init n dealer F G params.threshold κ C } { corrupt := C } :=
  { corruptEq := rfl
    notSent := fun _ => ⟨rfl, rfl, Bool.false_ne_true,
      fun _ _ => ⟨rfl, rfl, rfl, Bool.false_ne_true, rfl⟩,
      rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    notSentChecked := fun _ _ _ => rfl, sentOk := fun h => by simp at h
    commitHonest := ⟨by simp [VSSNetState.init, hd], fun _ h => by simp [VSSNetState.init] at h⟩
    resolveHonest := ⟨by simp [VSSNetState.init, hd], fun _ h => by simp [VSSNetState.init] at h⟩
    notResolved := fun _ => rfl, resolveSubmitted := fun _ h => by cases h
    complainHonest := fun j hj =>
      ⟨⟨by simp [VSSNetState.init, hj], fun _ h => by simp [VSSNetState.init] at h⟩, Or.inl rfl,
        ⟨Bool.false_ne_true.elim, fun h => by cases h⟩⟩
    dealOutcomeSync := Or.inl rfl, dealNone := fun _ _ => by simp
    dealTrue := fun _ _ h => nomatch h
    dealNeFalse := fun _ _ h => nomatch h
    openReqDealt := fun _ h => by simp at h, openReqHonest := fun ⟨_, _, h⟩ => by simp at h
    openOutSync := ⟨fun _ _ => by simp, fun _ _ _ h => by cases h⟩ }

private theorem honestProj_insert_openReq {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (st : VSSSimState n F G params)
    (stF : VSSState n F) {i : Fin n} (hi : i ∉ C) :
    (({ (honestProj params codec C hT (st, stF)).1 with
          openReq := Function.update (honestProj params codec C hT (st, stF)).1.openReq i true },
        (honestProj params codec C hT (st, stF)).2) :
        VSSHybridState n F G params × VSSNetState n F G params.threshold) =
      honestProj params codec C hT
        (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
  dsimp only [honestProj, honestHybridOf, honestNetOf]
  simp only [Prod.mk.injEq, VSSHybridState.mk.injEq, true_and, and_true]
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [hi]
  · by_cases hjC : j ∈ C <;> simp [Function.update_of_ne, hji, hjC]

private theorem invHonest_openOps {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) :
    SharedOpenOps params g C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) where
  toShared inv :=
    { corruptEq := inv.corruptEq
      dealNone := inv.dealNone
      dealFalseAbort := fun j hj h => absurd h (inv.dealNeFalse j hj)
      dealTrueOk := fun j hj h =>
        let ⟨_, s, σT, _, _, hdo, hdc⟩ := inv.dealTrue j hj h
        ⟨_, s, hdc, hdo, Shamir.Feldman.commit_zero params g (rSimOf params C hT s σT) s⟩
      openReqDealt := inv.openReqDealt
      openReqHonest := inv.openReqHonest
      openOutSync := inv.openOutSync }
  proj_eq st stF _ :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      fun _ => by simp [honestProj, VSSHybridState.partyView, honestHybridOf],
      by
        dsimp only [honestProj, honestNetOf]
        split_ifs
        · cases stF.submitted <;> cases st.simTShares <;> rfl
        · rfl⟩
  insertOpenReq inv hi hv hdd :=
    ⟨{ inv with
        openReqDealt := fun j hj => (Finset.mem_insert.mp hj).elim
          (fun h => h.symm ▸ ⟨⟨_, hv⟩, hdd⟩) (inv.openReqDealt j)
        openReqHonest := fun _ => rfl },
      honestProj_insert_openReq params codec C hT _ _ hi⟩
  deliverOpen inv hi hdi hv hw :=
    ⟨{ inv with
        notSent := fun hn => False.elim (hn (inv.sent_of_dealOut hi hdi))
        notSentChecked := fun hn => False.elim (hn (inv.sent_of_dealOut hi hdi))
        openOutSync := openOutSync_deliverOpen C _ _ hw hv inv.openOutSync }, rfl⟩

private theorem invHonest_step_party_deal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C) (m : F)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inl (i, .deal m)) := by
  by_cases hact : i = dealer ∧ stF.submitted.isNone = true ∧ !st.hybrid.dealerSent = true
  · obtain ⟨rfl, hsub, hns⟩ := hact
    have hns' : ¬st.hybrid.dealerSent := by simpa using hns
    obtain ⟨-, hdo, -, -, -, hres0, -⟩ := inv.notSent hns'
    have hst : stF.onInput i i (.deal m) = (none, { stF with submitted := some m }) := by
      simp [VSSState.onInput, hsub, hdo]
    have hInv' : InvHonest i params g codec C hT st { stF with submitted := some m } :=
      { inv with
        sentOk := fun hs => False.elim (hns' hs)
        resolveSubmitted := fun rm hr => by rw [hres0] at hr; cases hr
        dealOutcomeSync := Or.inl hdo
        dealTrue := fun j hj hdt => absurd (inv.sent_of_dealOut hj hdt) hns' }
    exact step_of_pure_eq (honestProj params codec C hT) none
      (closeEval_real_party i params g codec κ C i (.deal m) _ _)
      (by simp [honestProj, hi, honestHybridOf, honestNetOf, hsub,
        show st.hybrid.dealerSent = false from Bool.eq_false_iff.mpr hns'])
      (closeEval_exec_ideal_party_eq i params g codec κ C i (.deal m) st stF
        (by simp [hi, hst])) hInv'
  · have hst : stF.onInput dealer i (.deal m) = (none, stF) := by
      dsimp only [VSSState.onInput]; split_ifs with hc
      · exfalso; apply hact; refine ⟨hc.1, hc.2.1, ?_⟩
        by_contra hds
        obtain ⟨_, _, hsub, _⟩ := inv.sentOk (Bool.eq_true_of_not_eq_false (by simpa using hds))
        rw [hsub] at hc; simp at hc
      · rfl
    have hLnone : (i = dealer && stF.submitted.isNone && !st.hybrid.dealerSent) = false := by
      by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true] at h
      exact hact ⟨of_decide_eq_true h.1.1, h.1.2, h.2⟩
    exact step_of_pure_eq (honestProj params codec C hT) none
      (closeEval_real_party dealer params g codec κ C i (.deal m) _ _)
      (by simp [honestProj, hi, honestHybridOf, hLnone])
      (closeEval_exec_ideal_party_eq dealer params g codec κ C i (.deal m) st stF
        (by simp [hi, hst])) inv

private theorem invHonest_step_party {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (x : VSSInput F)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inl (i, x)) :=
  step_party_shared dealer params g codec κ C (invHonest_openOps dealer params g codec C hT) i x
    inv fun m hi => invHonest_step_party_deal dealer params g codec κ C hT i hi m inv

private theorem shareChan_override_update {n : ℕ} {F : Type} (C : Finset (Fin n))
    (f : Fin n → F) (codec : ShareCodec F) (j : Fin n) (ch : Fin n → SmtState)
    (c' : SmtState) :
    (fun k =>
      let c := Function.update ch j c' k
      if k ∈ C then c else { c with msg := some (codec.enc (f k)) }) =
      Function.update (fun k =>
        let c := ch k
        if k ∈ C then c else { c with msg := some (codec.enc (f k)) })
        j (if j ∈ C then c' else { c' with msg := some (codec.enc (f j)) }) := by
  funext k; rcases eq_or_ne k j with rfl | hkj
  · simp [Function.update_self]
  · simp [Function.update_of_ne hkj]

private theorem honestNetOf_stepRouted {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hd : dealer ∉ C) (hT : (vssSimT params C).card = params.threshold)
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold) (VSSNetBackQ n F G params.threshold))
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (hsent : st.hybrid.dealerSent = true → ∃ s σT, stF.submitted = some s ∧
      st.simTShares = some σT ∧ ∀ j, (st.net.shareChan j).msg.isSome = true) :
    (honestNetOf params codec C hT st stF).stepRouted dealer codec C subQ =
      ((st.net.stepRouted dealer codec C subQ).1,
        honestNetOf params codec C hT ({ st with net := (st.net.stepRouted dealer codec C subQ).2 })
          stF) := by
  by_cases hds : st.hybrid.dealerSent
  · obtain ⟨s, σT, hsub, hsim, hmsg⟩ := hsent hds
    rcases subQ with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · have hne : i ≠ dealer := fun he => hd (he ▸ hi)
        cases x
        case recvShare =>
          simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput,
            honestNetOf, hds, hsub, hsim, Prod.mk.injEq, VSSNetState.mk.injEq, true_and, and_true]
          simpa [hi] using (shareChan_override_update C (Shamir.share params
            (rSimOf params C hT s σT) s) codec i st.net.shareChan _).symm
        all_goals
          simp [VSSNetState.stepRouted, routedPure_inl, hi, honestNetOf, hds, hsub, hsim,
            VSSNetState.onInput, hne]
      · simp [VSSNetState.stepRouted, routedPure_inl, hi, honestNetOf, hds, hsub, hsim]
    · cases bq with
      | shareB j q =>
        by_cases hj : j ∈ C
        · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor, honestNetOf,
            hds, hsub, hsim, ↓reduceIte, hj, Prod.mk.injEq, VSSNetState.mk.injEq, true_and,
            and_true]
          simpa [hj] using (shareChan_override_update C (Shamir.share params
            (rSimOf params C hT s σT) s) codec j st.net.shareChan _).symm
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
          simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor,
            honestNetOf, hds, hsub, hsim, ↓reduceIte, hj]
          have h₁ : (SmtState.backdoor q { st.net.shareChan j with
              msg := some (codec.enc (Shamir.share params (rSimOf params C hT s σT) s j)) }).1 =
              (SmtState.backdoor q (st.net.shareChan j)).1 := by
            cases q with
            | status | arm => simp [SmtState.backdoor, hw]
            | deliver => simp only [SmtState.backdoor, hw]; split_ifs <;> simp [hw]
          have h₂ : (SmtState.backdoor q { st.net.shareChan j with
              msg := some (codec.enc (Shamir.share params (rSimOf params C hT s σT) s j)) }).2 =
              { (SmtState.backdoor q (st.net.shareChan j)).2 with
                msg := some (codec.enc (Shamir.share params (rSimOf params C hT s σT) s j)) } := by
            cases q with
            | status | arm => rfl
            | deliver => simp only [SmtState.backdoor]; split_ifs <;> rfl
          refine Prod.ext (congrArg (Sum.inr ∘ VSSNetBackR.shareR) h₁)
            (congrArg (fun ch => { st.net with shareChan := ch }) ?_)
          rw [h₂]
          funext k
          rcases eq_or_ne k j with rfl | hkj
          · simp [hj]
          · simp [hkj]
      | commitB _ | complainB _ _ | resolveB _ | openB _ =>
        simp [VSSNetState.stepRouted, routedPure_inr, honestNetOf, hds, hsub, hsim,
          VSSNetState.onBackdoor]
  · simp [honestNetOf, hds]

private theorem shareChan_onInput_ne {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) {i : Fin n} (hne : i ≠ dealer) (x : VSSSubIn n F G t)
    (net : VSSNetState n F G t) (j : Fin n) :
    let s' := (net.onInput dealer codec i x).2
    ((net.shareChan j).msg = none → (net.shareChan j).live = false →
        (net.shareChan j).delivered = false →
        (s'.shareChan j).msg = none ∧ (s'.shareChan j).live = false ∧
          (s'.shareChan j).delivered = false) ∧
      (∀ w, (net.shareChan j).msg = some w → (s'.shareChan j).msg = some w) := by
  cases x
  case recvShare =>
    simp only [VSSNetState.onInput]
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨fun h1 h2 h3 => ?_, fun w h => ?_⟩ <;> simp [SmtState.input, *]
    · exact ⟨fun h1 h2 h3 => by simp [hji, h1, h2, h3], fun _ h => by simp [hji, h]⟩
  all_goals
    simp only [VSSNetState.onInput, hne, ↓reduceIte]
    exact ⟨fun h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ h => h⟩

private theorem vssNet_stepRouted_preserves {n d : ℕ} (dealer : Fin n) {F G : Type}
    (codec : ShareCodec F) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (subQ : RoutedNetQ n (VSSSubIn n F G d) (VSSNetBackQ n F G d))
    (net : VSSNetState n F G d) :
    let s' := (net.stepRouted dealer codec C subQ).2
    s'.commitBcast.submitted = net.commitBcast.submitted ∧
    s'.resolveBcast.submitted = net.resolveBcast.submitted ∧
    (∀ j, (net.shareChan j).msg = none → (net.shareChan j).live = false →
      (net.shareChan j).delivered = false →
      (s'.shareChan j).msg = none ∧ (s'.shareChan j).live = false ∧
        (s'.shareChan j).delivered = false) ∧
    (∀ j w, (net.shareChan j).msg = some w → (s'.shareChan j).msg = some w) ∧
    (∀ j ∉ C, (s'.complainBcast j).submitted = (net.complainBcast j).submitted) := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hne : i ≠ dealer := fun he => hd (he ▸ hi)
      have hsub := vssNet_onInput_ne_submitted dealer codec hi x net
      dsimp only; simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte]
      exact ⟨(hsub.2 hd).1, (hsub.2 hd).2,
        fun j => (shareChan_onInput_ne dealer codec hne x net j).1,
        fun j => (shareChan_onInput_ne dealer codec hne x net j).2, hsub.1⟩
    · rw [VSSNetState.stepRouted, routedPure_inl, ite_eq_right_of_eq_false _ _ (eq_false hi)]
      exact ⟨rfl, rfl, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h, fun _ _ => rfl⟩
  · cases bq with
    | commitB q =>
      dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact ⟨BroadcastState.onBackdoor_submitted_eq q net.commitBcast, rfl,
        fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h, fun _ _ => rfl⟩
    | resolveB q =>
      dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact ⟨rfl, BroadcastState.onBackdoor_submitted_eq q net.resolveBcast,
        fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h, fun _ _ => rfl⟩
    | complainB j q =>
      dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      refine ⟨rfl, rfl, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h, fun k _ => ?_⟩
      rcases eq_or_ne k j with rfl | hkj
      · rw [Function.update_self]; exact BroadcastState.onBackdoor_submitted_eq q _
      · simp [hkj]
    | openB _ =>
      dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact ⟨rfl, rfl, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h, fun _ _ => rfl⟩
    | shareB j q =>
      dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      refine ⟨rfl, rfl, fun k h1 h2 h3 => ?_, fun k w h => ?_, fun _ _ => rfl⟩
      · rcases eq_or_ne k j with rfl | hkj
        · cases q <;> simp [SmtState.backdoor, h1, h2, h3]
        · simp [hkj, h1, h2, h3]
      · rcases eq_or_ne k j with rfl | hkj
        · cases q <;> by_cases hl : (net.shareChan k).live <;> simp [SmtState.backdoor, h, hl]
        · simp [hkj, h]

private theorem invHonest_step_subNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold)
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold) (VSSNetBackQ n F G params.threshold))
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inr subQ))) := by
  have hnet := netStepRel_stepRouted dealer codec C subQ st.net
  have hr := honestNetOf_stepRouted params codec C hd hT subQ fun hds =>
    let ⟨s, σT, hsub, hsim, _, hmsg⟩ := inv.sentOk hds
    ⟨s, σT, hsub, hsim, fun j => by simp [hmsg j]⟩
  obtain ⟨hpc, hpr, hpch, hpm, hpcb⟩ := vssNet_stepRouted_preserves dealer codec C hd subQ st.net
  have hInv' : InvHonest dealer params g codec C hT
      ({ st with net := (st.net.stepRouted dealer codec C subQ).2 }) stF :=
    { inv with
      notSent := fun hn =>
        let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.notSent hn
        ⟨h1, h2, h3, h4, hpc ▸ h5, hpr ▸ h6, fun j => hpch j (h7 j).1 (h7 j).2.1 (h7 j).2.2⟩
      sentOk := fun hds =>
        let ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
        ⟨s, σT, hsub, hsim, hpc ▸ hcb, fun j => hpm j _ (hmsg j)⟩
      commitHonest := inv.commitHonest.of_stepRel hnet.1
      resolveHonest := inv.resolveHonest.of_stepRel hnet.2.2
      notResolved := fun hn => hpr ▸ inv.notResolved hn
      resolveSubmitted := fun rm hrm => by
        obtain ⟨s, σT, hsub, hsim, compl, hck, hhas, hrmeq⟩ :=
          inv.resolveSubmitted rm (hpr ▸ hrm)
        exact ⟨s, σT, hsub, hsim, compl, fun k => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hck k).2
          simp [(hck k).1, hv, (hnet.2.1 k).outcome_mono v hv], hhas, hrmeq⟩
      complainHonest := fun j hj =>
        let ⟨h1, h2, h3⟩ := inv.complainHonest j hj
        ⟨h1.of_stepRel (hnet.2.1 j), hpcb j hj ▸ h2, hpcb j hj ▸ h3⟩ }
  exact step_of_pure_eq (honestProj params codec C hT)
    (.inr (.inr (st.net.stepRouted dealer codec C subQ).1))
    (closeEval_real_subNet dealer params g codec κ C subQ _ _)
    (by simp only [honestProj, hr]; rfl)
    (closeEval_exec_ideal_pure rfl) hInv'

private noncomputable def overrideSharesNet {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (net : VSSNetState n F G params.threshold) :
    VSSNetState n F G params.threshold :=
  { net with
    shareChan := fun j =>
      let c := net.shareChan j
      if j ∈ C then c else { c with msg := some (codec.enc (Shamir.share params r s j)) } }

private theorem overrideSharesNet_eq_honestNetOf {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (hds : st.hybrid.dealerSent = true) {s : F} (hsub : stF.submitted = some s)
    {σT : Fin n → F} (hsim : st.simTShares = some σT) :
    honestNetOf params codec C hT st stF =
      overrideSharesNet params codec C (rSimOf params C hT s σT) s st.net := by
  simp [honestNetOf, hds, hsub, hsim, overrideSharesNet]

private theorem flushSharesNet_overrideSharesNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (ps : List (Fin n))
    (net : VSSNetState n F G params.threshold)
    (hmsg : ∀ j, (net.shareChan j).msg.isSome = true) :
    flushSharesNet dealer codec ps (overrideSharesNet params codec C r s net) =
      overrideSharesNet params codec C r s (flushSharesNet dealer codec ps net) := by
  induction ps generalizing net with
  | nil => rfl
  | cons a rest ih =>
    have hfl' : ((overrideSharesNet params codec C r s net).onInput dealer codec dealer
        (.flushShare a)).2 = overrideSharesNet params codec C r s
          (net.onInput dealer codec dealer (.flushShare a)).2 := by
      simp only [VSSNetState.onInput, ↓reduceIte, overrideSharesNet]; congr 1; funext j
      rcases eq_or_ne j a with rfl | hja
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
        by_cases hj : j ∈ C <;> by_cases harm : (net.shareChan j).armed <;>
          simp [hj, SmtState.input, hw, harm]
      · simp [hja]
    obtain ⟨-, -, -, -, hm1⟩ := flushSharesNet_fields dealer codec [a] net
    dsimp only [flushSharesNet]; rw [List.foldl_cons, hfl']
    exact ih _ fun j => (congrArg Option.isSome (hm1 j)).trans (hmsg j)

private theorem sendSharesNet_overrideSharesNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (m₂ : Fin n → F)
    (hm : ∀ j ∈ C, m₂ j = Shamir.share params r s j)
    (net : VSSNetState n F G params.threshold) (hnone : ∀ j, (net.shareChan j).msg = none) :
    sendSharesNet dealer codec (Shamir.share params r s) (List.finRange n) net =
      overrideSharesNet params codec C r s (sendSharesNet dealer codec m₂ (List.finRange n) net) ∧
    ∀ j, ((sendSharesNet dealer codec m₂ (List.finRange n) net).shareChan j).msg =
      some (codec.enc (m₂ j)) := by
  obtain ⟨h1cb, h1c, h1r, h1o, h1s⟩ := sendSharesNet_fields dealer codec (Shamir.share params r s)
    (List.finRange n) net
  obtain ⟨h2cb, h2c, h2r, h2o, h2s⟩ :=
    sendSharesNet_fields dealer codec m₂ (List.finRange n) net
  refine ⟨?_, fun j => ?_⟩
  · dsimp only [overrideSharesNet]; rw [VSSNetState.mk.injEq]
    refine ⟨h1cb.trans h2cb.symm, ?_, h1c.trans h2c.symm, h1r.trans h2r.symm, h1o.trans h2o.symm⟩
    funext j; rw [h1s j, h2s j]; simp only [List.mem_finRange, ↓reduceIte]
    by_cases hj : j ∈ C
    · simp [hj, hm j hj]
    · by_cases harm : (net.shareChan j).armed <;>
        simp [hj, SmtState.input, shareDom, codec.dec_enc, hnone j, harm]
  · rw [h2s j]; simp only [List.mem_finRange, SmtState.input, shareDom, codec.dec_enc, hnone j]
    by_cases harm : (net.shareChan j).armed <;> simp [harm]

private theorem sendDummy_facts {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) {C : Finset (Fin n)} (hC : C.card ≤ params.threshold)
    (hT : (vssSimT params C).card = params.threshold) (s : F) (σT : ↥(vssSimT params C) → F)
    (net : VSSNetState n F G params.threshold) (hnone : ∀ j, (net.shareChan j).msg = none) :
    let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
    let C_vec := Shamir.Feldman.interpCoeffCommitOfShares params g (vssSimT params C) (s • g) σT
    let net₁ := (net.onInput dealer codec dealer (.sendCommit C_vec)).2
    Shamir.interpCoeffs params (vssSimT params C) hT.le s (fun j => σT j) =
        rSimOf params C hT s σDummy ∧
      C_vec = Shamir.Feldman.commit params g (rSimOf params C hT s σDummy) s ∧
      sendSharesNet dealer codec (Shamir.share params (rSimOf params C hT s σDummy) s)
          (List.finRange n) net₁ = overrideSharesNet params codec C (rSimOf params C hT s σDummy) s
          (sendSharesNet dealer codec σDummy (List.finRange n) net₁) ∧
      ∀ j, ((sendSharesNet dealer codec σDummy (List.finRange n) net₁).shareChan j).msg =
        some (codec.enc (σDummy j)) := by
  intro σDummy C_vec net₁
  have hr : Shamir.interpCoeffs params (vssSimT params C) hT.le s (fun j => σT j) =
      rSimOf params C hT s σDummy := by
    dsimp only [rSimOf]; congr 1; funext ⟨j, hj⟩; simp [σDummy, hj]
  exact ⟨hr, (Shamir.Feldman.interpCoeffCommitOfShares_interpCoeffs params g hT.le s σT).trans
      (by rw [hr]),
    sendSharesNet_overrideSharesNet dealer params codec C _ s σDummy
      (fun j hj => (share_rSimOf params C hT s σDummy (vssSimT_subset hC hj)).symm) net₁
      fun j => by simp [net₁, VSSNetState.onInput, hnone j]⟩

private theorem invHonest_of_dealerSent {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {C : Finset (Fin n)} (hC : C.card ≤ params.threshold)
    {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF)
    (hns : ¬st.hybrid.dealerSent) {s : F} (hsub : stF.submitted = some s)
    (σT : ↥(vssSimT params C) → F) :
    let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
    let C_vec := Shamir.Feldman.interpCoeffCommitOfShares params g (vssSimT params C) (s • g) σT
    let net₁ := (st.net.onInput dealer codec dealer (.sendCommit C_vec)).2
    let net₂ := sendSharesNet dealer codec σDummy (List.finRange n) net₁
    InvHonest dealer params g codec C hT
      { hybrid := { st.hybrid with dealerSent := true }, net := net₂,
        simTShares := some σDummy } stF := by
  intro σDummy C_vec net₁ net₂
  obtain ⟨-, -, -, hpar, hcb0, hres0, hch⟩ := inv.notSent hns
  obtain ⟨-, hcb_eq, -, hmsg⟩ :=
    sendDummy_facts dealer params g codec hC hT s σT st.net fun j => (hch j).1
  have hfields := sendSharesNet_fields dealer codec σDummy (List.finRange n) net₁
  have hcb' : net₂.commitBcast =
      (BroadcastState.onInput dealer dealer (.broadcast C_vec) st.net.commitBcast).2 :=
    hfields.1
  have hnone_o : st.net.commitBcast.outcome = none := inv.commitHonest.outcome_eq_none hcb0
  exact { inv with
    notSent := nofun, notSentChecked := nofun
    sentOk := fun _ => ⟨s, σDummy, hsub, rfl,
      hcb_eq ▸ by simp [hcb', BroadcastState.onInput, hcb0, hnone_o, C_vec],
      fun j => (hmsg j).trans (by by_cases hj : j ∈ vssSimT params C <;> simp [σDummy, hj])⟩
    commitHonest := hcb' ▸ inv.commitHonest.of_stepRel (broadcastStepRel_onInput _ _ _ _)
    resolveHonest := hfields.2.2.1 ▸ inv.resolveHonest
    notResolved := fun hn => hfields.2.2.1 ▸ inv.notResolved hn
    resolveSubmitted := fun rm hr => by cases hres0.symm.trans (hfields.2.2.1 ▸ hr)
    dealTrue := fun j hj hdt => by cases (hpar j hj).2.1.symm.trans hdt
    complainHonest := fun j hj => hfields.2.1 ▸ inv.complainHonest j hj }

private theorem invHonest_step_dealer_sent {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    {hT : (vssSimT params C).card = params.threshold} {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF)
    (hds : st.hybrid.dealerSent = true) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl .stepDealer))) := by
  obtain ⟨s, σT, hsub, hsim, -, hmsg⟩ := inv.sentOk hds
  have hfl := flushSharesNet_overrideSharesNet dealer params codec C (rSimOf params C hT s σT) s
    (List.finRange n) st.net (fun j => by simp [hmsg j])
  obtain ⟨hfc, hfco, hfr, -, hfm⟩ := flushSharesNet_fields dealer codec (List.finRange n) st.net
  have hnetR := overrideSharesNet_eq_honestNetOf params codec C hT (st := ⟨st.hybrid,
    flushSharesNet dealer codec (List.finRange n) st.net, st.simTShares⟩) hds hsub hsim
  exact step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
    (closeEval_real_stepDealer dealer params g codec κ C _ _) (by
      simp only [honestProj, hd, ↓reduceIte, honestHybridOf, hds]
      rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim, hfl, ← hnetR])
    (closeEval_exec_ideal_pure (by simp [vssSim, simStepDealer, hd, hds, StateT.run]))
    (inv.of_shareChan hfc hfco hfr hfm fun hn => absurd hds hn)

private theorem invHonest_step_dealer {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl .stepDealer))) := by
  by_cases hds : st.hybrid.dealerSent = true
  · exact invHonest_step_dealer_sent dealer params g codec κ C hd inv hds
  · have hns : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
    have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl .stepDealer))).run st =
        ProbOracleComp.query (.inr .poll) >>= simStepDealerCont dealer params g codec C st :=
      by simp [vssSim, simStepDealer, hd, StateT.run, hns]
    cases hsub : stF.submitted with
    | none =>
      exact step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
        (closeEval_real_stepDealer dealer params g codec κ C _ _)
        (by simp [honestProj, honestHybridOf, honestNetOf, hd, hns, hsub])
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C .stepDealer st stF _
          (.inr (.inl .ack), st) hS (by simp [simStepDealerCont, VSSState.status, hsub])) inv
    | some s =>
      obtain ⟨-, hdo0, -, hpar, -, -, hch⟩ := inv.notSent hds
      let gSim : (↥(vssSimT params C) → F) → RoutedNetR (VSSOutput F)
          (VSSFullNetR n F G params.threshold) × (VSSSimState n F G params × VSSState n F) :=
        fun σT => let σ : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
        (.inr (.inl .ack), (⟨{ st.hybrid with dealerSent := true }, sendSharesNet dealer codec σ
          (List.finRange n) (st.net.onInput dealer codec dealer (.sendCommit
            (Shamir.Feldman.interpCoeffCommitOfShares params g (vssSimT params C)
              (s • g) σT))).2, some σ⟩, stF))
      have hR : Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
          (vssSim n dealer F G params g codec) κ C).handle
            (.inr (.inr (.inl .stepDealer)))).run (st, stF)) =
          (ProbComp.uniform (↥(vssSimT params C) → F)).eval.map gSim :=
        closeEval_exec_ideal_poll_sample dealer params g codec κ C .stepDealer st stF _ _ hS (by
          simp only [simStepDealerCont, VSSState.status, hsub, hdo0, bind_pure_comp, Functor.map]
          rfl)
      refine ⟨?_, fun y hy => ?_⟩
      · refine (PMF.pure_bind _ _).trans ((closeEval_real_stepDealer dealer params g codec κ C
          (honestHybridOf params C hT st stF) (honestNetOf params codec C hT st stF)).trans ?_)
        rw [ite_eq_right hd, ite_eq_right (by simp [honestHybridOf, hns]), show
          (honestHybridOf params C hT st stF).dealerInput = some s by simp [honestHybridOf, hsub]]
        have hMid : ((ProbComp.uniform (Shamir.Randomness params)).eval.map fun r => (Sum.inr
            (Sum.inl VSSHybridNetR.ack), stepDealerWithRand dealer params g codec r s
              (honestHybridOf params C hT st stF) (honestNetOf params codec C hT st stF))) =
            ((ProbComp.uniform (↥(vssSimT params C) → F)).eval.map gSim).bind fun y =>
              (PMF.pure (honestProj params codec C hT y.2)).map (y.1, ·) := by
          simp only [honestHybridOf, honestNetOf, hns, hsub, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_uniform, ← Shamir.uniformOfFintype_map_interpCoeffs params hT s,
            PMF.map_comp, gSim]
          rw [PMF.bind_map]
          simp only [Function.comp_def, PMF.pure_map]
          refine congrArg (PMF.map · _) (funext fun σT => ?_)
          obtain ⟨hr_eq, hc_eq, hsend, -⟩ :=
            sendDummy_facts dealer params g codec hC hT s σT st.net fun j => (hch j).1
          simp only [hr_eq, stepDealerWithRand, ← hc_eq, hsend]
          exact congrArg (Sum.inr (Sum.inl VSSHybridNetR.ack), ·) (Prod.ext
            (by simp [honestProj, honestHybridOf, hsub,
              fun j => if hj : j ∈ C then inv.notSentChecked hds j hj else (hpar j hj).1])
            (by simp [honestProj, honestNetOf, overrideSharesNet, hsub]))
        exact hMid.trans (congrArg (fun p => p.bind fun y =>
          (PMF.pure (honestProj params codec C hT y.2)).map (y.1, ·)) hR.symm)
      · obtain ⟨σT, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hR ▸ hy)
        exact invHonest_of_dealerSent hC inv hds hsub σT

private def IsBcastSubIn {n : ℕ} {F G : Type} {d : ℕ} : VSSSubIn n F G d → Prop
  | .sendShare .. | .flushShare .. | .recvShare => False
  | _ => True

private theorem overrideSharesNet_nonShare {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (i : Fin n) (x : VSSSubIn n F G params.threshold)
    (hx : IsBcastSubIn x) (net : VSSNetState n F G params.threshold) :
    ((overrideSharesNet params codec C r s net).onInput dealer codec i x).1 =
      (net.onInput dealer codec i x).1 ∧
    ((overrideSharesNet params codec C r s net).onInput dealer codec i x).2 =
      overrideSharesNet params codec C r s (net.onInput dealer codec i x).2 := by
  cases x <;> simp_all [IsBcastSubIn, VSSNetState.onInput, overrideSharesNet]

private theorem overrideSharesNet_recvShare {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) {σ : Fin n → F} {i : Fin n} (hi : i ∉ C)
    (net : VSSNetState n F G params.threshold)
    (hmsg : (net.shareChan i).msg = some (codec.enc (σ i))) :
    ((overrideSharesNet params codec C r s net).onInput dealer codec i .recvShare).2 =
      overrideSharesNet params codec C r s (net.onInput dealer codec i .recvShare).2 ∧
    ((overrideSharesNet params codec C r s net).onInput dealer codec i .recvShare).1 =
      (if (net.shareChan i).delivered then
        some (.shareOut (codec.enc (Shamir.share params r s i))) else none) ∧
    (net.onInput dealer codec i .recvShare).1 =
      (if (net.shareChan i).delivered then some (.shareOut (codec.enc (σ i))) else none) := by
  let ch' := Function.update net.shareChan i
    (SmtState.input (shareDom codec) 1 .recv (net.shareChan i)).2
  have hch :
      Function.update (overrideSharesNet params codec C r s net).shareChan i
        (SmtState.input (shareDom codec) 1 .recv
          ((overrideSharesNet params codec C r s net).shareChan i)).2 =
      (overrideSharesNet params codec C r s { net with shareChan := ch' }).shareChan := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [overrideSharesNet, hi, SmtState.input, ch']
    · simp [overrideSharesNet, hji, ch']
  simp only [VSSNetState.onInput, overrideSharesNet, hi, ↓reduceIte]
  refine ⟨congrArg (fun ch => { net with shareChan := ch })
    (by simpa [overrideSharesNet, hi, ch'] using hch), ?_, ?_⟩ <;>
    by_cases hdel : (net.shareChan i).delivered <;> simp [SmtState.input, hmsg, hdel]

private theorem honestBcast_poll_channel {n : ℕ} {M : Type} {dealer i : Fin n}
    {b : BroadcastState n M} (h : HonestBcast b) :
    (∀ {m}, (b.onInput dealer i .poll).1 = some (.delivered (some m)) → b.submitted = some m) ∧
      ((b.onInput dealer i .poll).1 = none ∨
        ∃ m, (b.onInput dealer i .poll).1 = some (.delivered (some m))) := by
  dsimp only [BroadcastState.onInput]
  split_ifs
  · cases ho : b.outcome with
    | none => exact ⟨by simp, Or.inl rfl⟩
    | some v =>
      obtain ⟨m, hm, rfl⟩ := h.2 v ho
      exact ⟨fun hp => by cases hp; exact hm, Or.inr ⟨m, by simp⟩⟩
  · exact ⟨by simp, Or.inl rfl⟩

private theorem honestBcast_poll_eq {n : ℕ} {dealer : Fin n} {F G : Type} {d : ℕ}
    {codec : ShareCodec F} {i : Fin n} {net : VSSNetState n F G d}
    (hcb : HonestBcast net.commitBcast) (hrb : HonestBcast net.resolveBcast) :
    (∀ {Cv}, (net.onInput dealer codec i .pollCommit).1 =
      some (.commitOut (.delivered (some Cv))) → net.commitBcast.submitted = some Cv) ∧
    ((net.onInput dealer codec i .pollCommit).1 = none ∨
      ∃ Cv, (net.onInput dealer codec i .pollCommit).1 =
        some (.commitOut (.delivered (some Cv)))) ∧
    (∀ {rm}, (net.onInput dealer codec i .pollResolve).1 =
      some (.resolveOut (.delivered (some rm))) → net.resolveBcast.submitted = some rm) ∧
    ((net.onInput dealer codec i .pollResolve).1 = none ∨
      ∃ rm, (net.onInput dealer codec i .pollResolve).1 =
        some (.resolveOut (.delivered (some rm)))) := by
  obtain ⟨hc1, hc2⟩ := honestBcast_poll_channel (dealer := dealer) (i := i) hcb
  obtain ⟨hr1, hr2⟩ := honestBcast_poll_channel (dealer := dealer) (i := i) hrb
  refine ⟨fun hp => hc1 ?_, ?_, fun hp => hr1 ?_, ?_⟩
  · simpa [VSSNetState.onInput] using hp
  · rcases hc2 with h0 | ⟨Cv, hCv⟩ <;> [left; right] <;> simp [VSSNetState.onInput, *]
  · simpa [VSSNetState.onInput] using hp
  · rcases hr2 with h0 | ⟨rm, hrm⟩ <;> [left; right] <;> simp [VSSNetState.onInput, *]

private theorem invHonest_recvShare {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    (i : Fin n) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    InvHonest dealer params g codec C hT
      { st with net := (st.net.onInput dealer codec i .recvShare).2 } stF := by
  let r2 := (st.net.onInput dealer codec i .recvShare).2
  have h1 : ∀ j, (r2.shareChan j).msg = (st.net.shareChan j).msg := fun j => by
    simp only [r2, VSSNetState.onInput]
    rcases eq_or_ne j i with rfl | hji
    · by_cases hdel : (st.net.shareChan j).delivered <;> simp [SmtState.input, hdel]
    · simp [hji]
  have h2 : ∀ j, (st.net.shareChan j).live = false → (st.net.shareChan j).delivered = false →
      (r2.shareChan j).live = false ∧ (r2.shareChan j).delivered = false := fun j hl hd' => by
    simp only [r2, VSSNetState.onInput]
    rcases eq_or_ne j i with rfl | hji
    · simp [SmtState.input, hl, hd']
    · simp [hji, hl, hd']
  exact inv.of_shareChan rfl rfl rfl h1 fun hn j =>
    let ⟨_, _, _, _, _, _, h7⟩ := inv.notSent hn
    h2 j (h7 j).2.1 (h7 j).2.2

private theorem invHonest_step_partyCheck_noop {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F} (hchk : st.hybrid.checked i = false)
    (inv : InvHonest dealer params g codec C hT st stF)
    (hno : ¬(st.hybrid.dealerSent = true ∧ (∃ C_vec, (st.net.onInput dealer codec i .pollCommit).1 =
      some (.commitOut (.delivered (some C_vec)))) ∧ (st.net.shareChan i).delivered = true)) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  let r2 := (st.net.onInput dealer codec i .recvShare).2
  have hpc2 : (st.net.onInput dealer codec i .pollCommit).2 = st.net := by
    simp [VSSNetState.onInput, BroadcastState.onInput]
  obtain ⟨hpc1, hpc_cases, -⟩ := honestBcast_poll_eq
    (dealer := dealer) (codec := codec) (i := i) inv.commitHonest inv.resolveHonest
  have hSim : ((vssSim n dealer F G params g codec κ C).handle
      (.inr (.inl (.stepPartyCheck i)))).run st =
      pure (.inr (.inl .ack), { st with net := r2 }) := by
    simp only [vssSim, simStepPartyCheck, hi, hchk, hd, ↓reduceIte, StateT.run, r2, hpc2]
    rcases hpc_cases with hp | ⟨C_vec, hp⟩
    · simp [hp]
    · have hdelF : (st.net.shareChan i).delivered = false :=
        Bool.eq_false_iff.mpr fun hdel => hno ⟨inv.sent_of_commit (hpc1 hp), ⟨C_vec, hp⟩, hdel⟩
      simp [hp, show (st.net.onInput dealer codec i .recvShare).1 = none by
        simp [VSSNetState.onInput, SmtState.input, hdelF]]
  refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
    (closeEval_real_stepPartyCheck dealer params g codec κ C i _ _) ?_
    (closeEval_exec_ideal_pure hSim) (invHonest_recvShare i inv)
  by_cases hds : st.hybrid.dealerSent = true
  · obtain ⟨s, σT, hsub, hsim, _, hmsg⟩ := inv.sentOk hds
    have hp1 := overrideSharesNet_nonShare dealer params codec C (rSimOf params C hT s σT) s
      i .pollCommit trivial st.net
    have hp2 := overrideSharesNet_recvShare dealer params codec C (rSimOf params C hT s σT) s
      (σ := fun j => if j ∈ vssSimT params C then σT j else 0) hi st.net (hmsg i)
    have hnetR : overrideSharesNet params codec C (rSimOf params C hT s σT) s r2 =
        honestNetOf params codec C hT { hybrid := st.hybrid, net := r2, simTShares := some σT }
          stF :=
      (overrideSharesNet_eq_honestNetOf params codec C hT
        (st := { hybrid := st.hybrid, net := r2, simTShares := some σT }) hds hsub rfl).symm
    dsimp only [honestProj, stepPartyCheckPure]
    rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim]
    simp only [hi, ↓reduceIte, honestHybridOf, hds, hchk, Bool.false_eq_true, hsub, hsim,
      hp1.1, hp1.2, hpc2, hp2.1, hp2.2.1]
    rcases hpc_cases with hp | ⟨C_vec, hp⟩
    · rw [hp]; cases (st.net.shareChan i).delivered <;> rw [hnetR]
    · have hdelF : (st.net.shareChan i).delivered = false :=
        Bool.eq_false_iff.mpr fun hd1 => hno ⟨hds, ⟨C_vec, hp⟩, hd1⟩
      rw [hp]; simp only [hdelF, Bool.false_eq_true, ↓reduceIte]; rw [hnetR]
  · have hdsF : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
    simp only [honestProj, hi, ↓reduceIte, stepPartyCheckPure, honestHybridOf, honestNetOf, hchk,
      hdsF, Bool.false_eq_true, hpc2]
    rcases hpc_cases with hp | ⟨C_vec, hp⟩
    · simp only [hp]; cases (st.net.onInput dealer codec i .recvShare).1 <;> rfl
    · exact absurd (inv.sent_of_commit (hpc1 hp)) hds

private theorem broadcast_onInput_submitted {n : ℕ} (j : Fin n) (s : BroadcastState n Bool)
    (h : s.submitted = none ∨ s.submitted = some false)
    (ho : s.submitted = none → s.outcome = none) :
    (BroadcastState.onInput j j (.broadcast false) s).2.submitted = some false := by
  rcases h with hno | hsf
  · simp [BroadcastState.onInput, hno, ho hno]
  · simp [BroadcastState.onInput, hsf]

private theorem invHonest_step_partyCheck_complain {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F} (hchk : st.hybrid.checked i = false)
    (inv : InvHonest dealer params g codec C hT st stF) (hds : st.hybrid.dealerSent = true)
    {C_vec : Fin (params.threshold + 1) → G}
    (hCvec : (st.net.onInput dealer codec i .pollCommit).1 =
      some (.commitOut (.delivered (some C_vec))))
    (hdel : (st.net.shareChan i).delivered = true) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  obtain ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
  obtain ⟨hpc1, -⟩ := honestBcast_poll_eq inv.commitHonest inv.resolveHonest
  let r := rSimOf params C hT s σT
  have hCeq := Option.some.inj ((hpc1 hCvec).symm.trans hcb)
  have hpc2 : (st.net.onInput dealer codec i .pollCommit).2 = st.net := by
    simp [VSSNetState.onInput, BroadcastState.onInput]
  let r2 := (st.net.onInput dealer codec i .recvShare).2
  let r3 := (r2.onInput dealer codec i (.sendComplain false)).2
  have hp1 := overrideSharesNet_nonShare dealer params codec C r s i .pollCommit trivial st.net
  have hp2 := overrideSharesNet_recvShare dealer params codec C r s
    (σ := fun j => if j ∈ vssSimT params C then σT j else 0) hi st.net (hmsg i)
  have hp3 :=
    overrideSharesNet_nonShare dealer params codec C r s i (.sendComplain false) trivial r2
  have hInv2 := invHonest_recvShare i inv
  let st' : VSSSimState n F G params := ⟨{ st.hybrid with
    checked := (Function.update st.hybrid.checked i true) }, r3, st.simTShares⟩
  have hInv' : InvHonest dealer params g codec C hT st' stF :=
    { hInv2 with
      notSent := fun hn => False.elim (hn hds), notSentChecked := fun hn => False.elim (hn hds)
      resolveSubmitted := fun rm hr =>
        let ⟨s', σ', hs', hsim', compl, hck, hhas, hrm⟩ := hInv2.resolveSubmitted rm hr
        ⟨s', σ', hs', hsim', compl, fun k => (by
          rcases eq_or_ne k i with rfl | hki
          · dsimp only [r3, VSSNetState.onInput]
            rw [Function.update_self]
            exact BroadcastState.onInput_outcome_eq k k (.broadcast false) (r2.complainBcast k)
          · simp only [r3, VSSNetState.onInput, Function.update_of_ne hki] :
            (r3.complainBcast k).outcome = (r2.complainBcast k).outcome) ▸ hck k, hhas, hrm⟩
      complainHonest := fun j hj => by
        simp only [st', r3, VSSNetState.onInput]
        rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self, Function.update_self]
          have hsubf := broadcast_onInput_submitted j (r2.complainBcast j)
            (hInv2.complainHonest j hj).2.1 (hInv2.complainHonest j hj).1.outcome_eq_none
          have hb : HonestBcast (r2.complainBcast j) := (hInv2.complainHonest j hj).1
          exact ⟨hb.of_stepRel (broadcastStepRel_onInput _ _ _ _),
            .inr hsubf, by simp [hsubf]⟩
        · simpa [Function.update_of_ne hji] using hInv2.complainHonest j hj
      dealTrue := fun j hj hdt =>
        ⟨(eq_or_ne j i).elim (fun h => by simp [st', h]) fun hji => by
          simpa [st', hji] using (hInv2.dealTrue j hj hdt).1, (hInv2.dealTrue j hj hdt).2⟩ }
  refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
    (closeEval_real_stepPartyCheck dealer params g codec κ C i _ _) ?_ (closeEval_exec_ideal_pure
      (r := .inr (.inl .ack)) (st' := st') (by simp [vssSim, simStepPartyCheck, hi, hchk, hd,
        hpc2, hCvec, hp2.2.2, hdel, r2, r3, st', StateT.run])) hInv'
  have hnetR := (overrideSharesNet_eq_honestNetOf params codec C hT
    (st := ⟨st'.hybrid, r3, some σT⟩) hds hsub rfl).symm
  have hps : Function.update (fun j => if st.hybrid.checked j = true then
        some (Shamir.share params r s j) else none) i (some (Shamir.share params r s i)) =
      fun j => if Function.update st.hybrid.checked i true j = true then
        some (Shamir.share params r s j) else none := funext fun j =>
    (eq_or_ne j i).elim (fun h => by simp [h]) fun hji => by simp [hji]
  dsimp only [honestProj, stepPartyCheckPure, r, r2, r3] at hp3 hnetR hps ⊢
  rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim]
  simp only [r, hi, ↓reduceIte, honestHybridOf, hds, hchk, Bool.false_eq_true, hsub, hsim, hp1.1,
    hp1.2, hpc2, hCvec, hp2.1, hp2.2.1, hdel, codec.dec_enc, hCeq,
    Shamir.Feldman.verifyShare_commit, hp3.2, hnetR]
  congr 1
  simp only [st', hds, hsim, r3, r2, ↓reduceIte, hps]

private theorem invHonest_step_partyCheck {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  by_cases hact : i ∈ C ∨ st.hybrid.checked i = true
  · have hSim : ((vssSim n dealer F G params g codec κ C).handle
        (.inr (.inl (.stepPartyCheck i)))).run st = pure (.inr (.inl .ack), st) := by
      rcases hact with hi | hchk
      · simp [vssSim, simStepPartyCheck, hd, hi, StateT.run]
      · simp [vssSim, simStepPartyCheck, hd, hchk, StateT.run]
    refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
      (closeEval_real_stepPartyCheck dealer params g codec κ C i _ _) ?_
      (closeEval_exec_ideal_pure hSim) inv
    rcases hact with hi | hchk
    · simp [honestProj, hi]
    · by_cases hi : i ∈ C
      · simp [honestProj, hi]
      · simp [honestProj, hi, stepPartyCheckPure, honestHybridOf, hchk]
  · push Not at hact; obtain ⟨hi, hchk⟩ := hact
    have hchkF : st.hybrid.checked i = false := Bool.eq_false_iff.mpr hchk
    by_cases hds : st.hybrid.dealerSent = true
    · by_cases hcond : (∃ C_vec, (st.net.onInput dealer codec i .pollCommit).1 =
          some (.commitOut (.delivered (some C_vec)))) ∧ (st.net.shareChan i).delivered = true
      · obtain ⟨⟨_, hCvec⟩, hdel⟩ := hcond
        exact invHonest_step_partyCheck_complain dealer params g codec κ C hd hT i hi hchkF inv
          hds hCvec hdel
      · exact invHonest_step_partyCheck_noop dealer params g codec κ C hd hT i hi hchkF inv
          fun h => hcond ⟨h.2.1, h.2.2⟩
    · exact invHonest_step_partyCheck_noop dealer params g codec κ C hd hT i hi hchkF inv
        fun h => hds h.1

private theorem pollComplainMap_true_mem_corrupt {n : ℕ} {dealer : Fin n} {F G : Type}
    [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {C : Finset (Fin n)}
    {hT : (vssSimT params C).card = params.threshold} {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF) {i j : Fin n}
    {compl : Fin n → Option Bool} (hpc : pollComplainMap i st.net = some compl)
    (hj : compl j = some true) : j ∈ C := by
  obtain ⟨hk, hkeq⟩ := pollComplainMap_props i hpc
  have hjk := congrFun hkeq j
  by_contra hjC
  cases ho' : (st.net.complainBcast j).outcome with
  | none => simpa [ho'] using hk j
  | some v =>
    obtain ⟨m, hm, rfl⟩ := (inv.complainHonest j hjC).1.2 v ho'
    rw [hj, ho', Option.getD_some] at hjk
    obtain rfl : m = true := Option.some.inj hjk.symm
    rcases (inv.complainHonest j hjC).2.1 with hs | hs <;> simp [hs] at hm

private theorem invHonest_step_dealerResolve_active {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (hdrF : st.hybrid.dealerResolved ≠ true)
    (hds : st.hybrid.dealerSent = true) {compl : Fin n → Option Bool}
    (hpc : pollComplainMap dealer st.net = some compl) (hc : hasComplaint compl = true) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl .stepDealerResolve))) := by
  have hdr0 : st.hybrid.dealerResolved = false := Bool.eq_false_iff.mpr hdrF
  obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
  let r := rSimOf params C hT s σT
  let resMap : Fin n → Option F := fun j => if compl j == some true then some (σT j) else none
  let r' := (st.net.onInput dealer codec dealer (.sendResolve resMap)).2
  have hp := overrideSharesNet_nonShare dealer params codec C r s dealer (.sendResolve resMap)
    trivial st.net
  have hres_eq : (fun j => if compl j == some true then some (Shamir.share params r s j)
      else none) = resMap := funext fun j => by
    by_cases hj : compl j = some true
    · have hs_eq := share_rSimOf params C hT s σT
        (vssSimT_subset hC (pollComplainMap_true_mem_corrupt inv hpc hj))
      simp only [resMap, hj, r, hs_eq, beq_self_eq_true, ↓reduceIte]
    · simp only [resMap, hj, beq_iff_eq, ↓reduceIte]
  let st' : VSSSimState n F G params :=
    { st with hybrid := { st.hybrid with dealerResolved := true }, net := r' }
  have hsub0 := inv.notResolved hdrF
  have hno0 : st.net.resolveBcast.outcome = none := inv.resolveHonest.outcome_eq_none hsub0
  have hInv' : InvHonest dealer params g codec C hT st' stF :=
    { inv with
      notSent := fun hn => False.elim (hn hds), notSentChecked := fun hn => False.elim (hn hds)
      notResolved := fun hn => False.elim (hn rfl)
      resolveHonest := by
        simpa [st', r', VSSNetState.onInput] using
          inv.resolveHonest.of_stepRel (broadcastStepRel_onInput _ _ _ _)
      resolveSubmitted := fun rm hrm => ⟨s, σT, hsub, hsim, compl, fun k =>
        ⟨congrFun (pollComplainMap_props dealer hpc).2 k, (pollComplainMap_props dealer hpc).1 k⟩,
        hc, Option.some.inj (hrm.symm.trans (by
          simp [st', r', VSSNetState.onInput, BroadcastState.onInput, hsub0, hno0, resMap,
            beq_iff_eq]))⟩ }
  refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
      (closeEval_real_stepDealerResolve dealer params g codec κ C _ _) ?_
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
    simp [vssSim, simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hc, StateT.run, resMap, r',
      st'])) hInv'
  have hnet0 := overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim
  have hnetR : overrideSharesNet params codec C r s r' = honestNetOf params codec C hT
      { hybrid := st'.hybrid, net := r', simTShares := some σT } stF :=
    (overrideSharesNet_eq_honestNetOf params codec C hT
      (st := { hybrid := st'.hybrid, net := r', simTShares := some σT }) hds hsub rfl).symm
  dsimp only [honestProj, stepDealerResolvePure]; rw [hnet0]
  dsimp only [r, resMap, r', st'] at hres_eq hp hnetR
  simp only [hd, ↓reduceIte, honestHybridOf, hds, hdr0, Bool.false_eq_true, hsub, hsim,
    show pollComplainMap dealer (overrideSharesNet params codec C (rSimOf params C hT s σT) s
      st.net) = some compl from hpc, hc, hres_eq, hp.2, hnetR, st', r']; rfl

private theorem invHonest_step_dealerResolve {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl .stepDealerResolve))) := by
  by_cases hnoop : st.hybrid.dealerResolved = true ∨ ¬st.hybrid.dealerSent
  · have hnoop' : st.hybrid.dealerResolved = true ∨ st.hybrid.dealerSent = false :=
      hnoop.imp id Bool.eq_false_iff.mpr
    exact step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
      (closeEval_real_stepDealerResolve dealer params g codec κ C _ _)
      (by rcases hnoop' with h | h <;>
            simp [honestProj, hd, stepDealerResolvePure, honestHybridOf, h])
      (closeEval_exec_ideal_pure (by
        rcases hnoop' with h | h <;> simp [vssSim, simStepDealerResolve, hd, h, StateT.run])) inv
  · push Not at hnoop; obtain ⟨hdrF, hds⟩ := hnoop
    have hdr0 : st.hybrid.dealerResolved = false := Bool.eq_false_iff.mpr hdrF
    obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
    have hnet0 := overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim
    have noop_step : ∀ (hnoop : match pollComplainMap dealer st.net with
          | none => True | some compl => hasComplaint compl = false),
        VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
          (honestProj params codec C hT) st stF (.inr (.inr (.inl .stepDealerResolve))) :=
      fun hnoop => step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
        (closeEval_real_stepDealerResolve dealer params g codec κ C _ _)
        (by
          simp only [honestProj, hd, ↓reduceIte, stepDealerResolvePure, hnet0, honestHybridOf,
            hds, hdr0, hsub, hsim]
          rw [show pollComplainMap dealer (overrideSharesNet params codec C
            (rSimOf params C hT s σT) s st.net) = pollComplainMap dealer st.net from rfl]
          cases hpc : pollComplainMap dealer st.net with
          | none => simp
          | some compl => simp only [hpc] at hnoop ⊢; simp [hnoop])
        (closeEval_exec_ideal_pure (by
          cases hpc : pollComplainMap dealer st.net with
          | none => simp [vssSim, simStepDealerResolve, hd, hdr0, hds, hsim, hpc, StateT.run]
          | some compl =>
            simp only [hpc] at hnoop
            simp [vssSim, simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hnoop, StateT.run]))
        inv
    cases hpc : pollComplainMap dealer st.net with
    | none => exact noop_step (by simp [hpc])
    | some compl =>
      by_cases hc : hasComplaint compl = true
      · exact invHonest_step_dealerResolve_active dealer params g codec κ C hd hC hT inv hdrF hds
          hpc hc
      · exact noop_step (by simp [hpc, Bool.eq_false_iff.mpr hc])

private theorem finishDeal_honest_cases {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {i : Fin n} (hi : i ∉ C) (hC : C.card ≤ params.threshold) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF)
    (hdoN : st.hybrid.dealOut i = none) :
    stepFinishDealPure dealer params g codec i st.hybrid st.net = (st.hybrid, st.net) ∨
      ∃ s σT, st.hybrid.dealerSent = true ∧ stF.submitted = some s ∧ st.simTShares = some σT ∧
        st.hybrid.checked i = true ∧
        (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i = some true ∧
        (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealCommit i =
          some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s) := by
  have hpc2 : (st.net.onInput dealer codec i .pollCommit).2 = st.net := by
    simp [VSSNetState.onInput, BroadcastState.onInput]
  have hpr2 : (st.net.onInput dealer codec i .pollResolve).2 = st.net := by
    simp [VSSNetState.onInput, BroadcastState.onInput]
  obtain ⟨hcp1, hrc_cases, hpr1, hrr_cases⟩ := honestBcast_poll_eq
    (dealer := dealer) (codec := codec) (i := i) inv.commitHonest inv.resolveHonest
  dsimp only [stepFinishDealPure]
  simp only [hdoN, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases hrc_cases with hrc | ⟨Cv, hrc⟩
  · simp [hrc, hpc2]
  have hds := inv.sent_of_commit (hcp1 hrc)
  obtain ⟨s, σT, hsub, hsim, hcb, _⟩ := inv.sentOk hds
  obtain rfl : Cv = Shamir.Feldman.commit params g (rSimOf params C hT s σT) s :=
    Option.some.inj ((hcp1 hrc).symm.trans hcb)
  simp only [hrc, hpc2]
  cases hpc : pollComplainMap i st.net with
  | none => simp
  | some compl =>
    obtain ⟨⟨-, hout⟩, hsub', hchk⟩ := inv.complainHonest i hi
    replace hchk := hchk.mpr <| hsub'.resolve_left fun hn => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((pollComplainMap_props i hpc).1 i)
      obtain ⟨_, hm, _⟩ := hout v (by simpa [VSSNetState.onInput] using hv)
      simp [hn] at hm
    cases hhc : hasComplaint compl with
    | false => refine Or.inr ⟨s, σT, hds, hsub, hsim, hchk, ?_, ?_⟩ <;> simp [hhc]
    | true =>
      simp only [hhc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hrr_cases with hrr | ⟨rm, hrr⟩
      · simp [hrr, hpr2, finishDealOfReplies]
      · obtain ⟨_, _, _, hsim', _, hck₀, _, hrm⟩ := inv.resolveSubmitted rm (hpr1 hrr)
        have hvr : validResMap params g
            (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s) compl rm = true := by
          rw [validResMap, List.all_eq_true]; intro j _
          by_cases hc : compl j = some true
          · have hrmj : rm j = some (σT j) := by
              rw [hrm, Option.some.inj (hsim.symm.trans hsim')]
              simp [(hck₀ j).1, ← congrFun (pollComplainMap_props i hpc).2 j, hc]
            simp [hc, hrmj, ← share_rSimOf params C hT s σT
              (vssSimT_subset hC (pollComplainMap_true_mem_corrupt inv hpc hc)),
              Shamir.Feldman.verifyShare_commit]
          · simp [hc]
        refine Or.inr ⟨s, σT, hds, hsub, hsim, hchk, ?_, ?_⟩ <;>
          simp [hrr, hvr, finishDealOfReplies]

private theorem stepFinishDealPure_honest_eq {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (hT : (vssSimT params C).card = params.threshold)
    (i : Fin n) (hi : i ∉ C) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    stepFinishDealPure dealer params g codec i (honestHybridOf params C hT st stF)
        (honestNetOf params codec C hT st stF) =
      honestProj params codec C hT
        ({ st with hybrid := (stepFinishDealPure dealer params g codec i st.hybrid st.net).1 },
          stF) := by
  refine Prod.ext ?_ ?_
  · obtain ⟨hcp1, hrc_cases, -, hrr_cases⟩ := honestBcast_poll_eq
      (dealer := dealer) (codec := codec) (i := i) inv.commitHonest inv.resolveHonest
    by_cases hdo : (st.hybrid.dealOut i).isSome
    · simp [stepFinishDealPure, honestProj, honestHybridOf, hdo]
    · by_cases hds : st.hybrid.dealerSent = true
      · obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
        let r := rSimOf params C hT s σT
        have hp1 := overrideSharesNet_nonShare dealer params codec C r s i .pollCommit trivial
          st.net
        have hp3 := overrideSharesNet_nonShare dealer params codec C r s i .pollResolve trivial
          st.net
        have hnet0 := overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim
        have hpc2 : (st.net.onInput dealer codec i .pollCommit).2 = st.net := by
          simp [VSSNetState.onInput, BroadcastState.onInput]
        dsimp only [stepFinishDealPure, honestProj, honestHybridOf]
        simp only [hdo, Bool.false_eq_true, ↓reduceIte]; rw [hnet0]
        rcases hrc_cases with hrc | ⟨Cv, hrc⟩
        · rw [hp1.1, hrc]
        · have hnc : ∀ {compl : Fin n → Option Bool}, pollComplainMap i st.net = some compl →
              (compl i == some true) = false := fun hpc => Bool.eq_false_iff.mpr fun hci =>
            hi (pollComplainMap_true_mem_corrupt inv hpc (beq_iff_eq.mp hci))
          rw [hp1.1, hp1.2, hpc2, hrc]
          cases hpc : pollComplainMap i st.net with
          | none =>
            rw [show pollComplainMap i (overrideSharesNet params codec C r s st.net) = none
              from hpc]
          | some compl =>
            rw [show pollComplainMap i (overrideSharesNet params codec C r s st.net) = some compl
              from hpc]
            cases hhc : hasComplaint compl with
            | false => simp [hhc, hds, hsub, hsim]
            | true =>
              simp only [hhc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finishDealOfReplies,
                hp3.1]
              rcases hrr_cases with hrr | ⟨rm, hrr⟩
              · simp [hrr, hds, hsub, hsim]
              · simp only [hrr, hnc hpc, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
                by_cases hvr : validResMap params g Cv compl rm = true <;>
                  simp [hvr, hds, hsub, hsim]
      · have hdsF : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
        dsimp only [stepFinishDealPure, honestProj]
        simp only [honestHybridOf, honestNetOf, hdo, Bool.false_eq_true, ↓reduceIte, hdsF]
        rcases hrc_cases with hrc | ⟨Cv, hrc⟩
        · simp [hrc, hdsF]
        · exact absurd (inv.sent_of_commit (hcp1 hrc)) hds
  · have hfs := (stepFinishDealPure_fields dealer params g codec i st.hybrid st.net).1
    exact (stepFinishDealPure_snd dealer params g codec i _ _).trans (by
      simp [honestProj, honestNetOf, hfs])

private theorem invHonest_step_finishDeal_true {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (hdoN : st.hybrid.dealOut i = none)
    {s : F} {σT : Fin n → F} (hds : st.hybrid.dealerSent = true) (hsub : stF.submitted = some s)
    (hsim : st.simTShares = some σT) (hchk_i : st.hybrid.checked i = true)
    (hp : (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i = some true)
    (hcom_i : (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealCommit i =
      some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s)) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
  have hp2 : p.2 = st.net := stepFinishDealPure_snd dealer params g codec i st.hybrid st.net
  have heq := stepFinishDealPure_honest_eq params g codec C hT i hi inv
  obtain ⟨hfs, hfr, -, -, hfc, -, -, hoo, hfo, -⟩ :=
    stepFinishDealPure_fields dealer params g codec i st.hybrid st.net
  have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl (.stepFinishDeal i)))).run
      st = (do let _ ← ProbOracleComp.query (.inr .finalizeDeal)
               let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
               return (.inr (.inl .ack), { st with hybrid := p.1 })) := by
    simp [vssSim, simStepFinishDeal, StateT.run, hi, hdoN, hd, p, hp, hp2]
  have hdo_step : ((stF.onBackdoor dealer (fun x => x • g) .finalizeDeal).2.onBackdoor dealer
      (fun x => x • g) (.deliverDeal i)).2 =
      { stF with dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered } := by
    rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hdoF⟩
    · simp [VSSState.onBackdoor, hsub, hd, inv.corruptEq, h0]
    · simp [VSSState.onBackdoor, hsub, hdoF, Option.some.inj (hs'.symm.trans hsub)]
  let st' : VSSSimState n F G params := { st with hybrid := p.1 }
  have hInv' : InvHonest dealer params g codec C hT st'
      { stF with dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered } :=
    { inv with
      notSent := fun hn => False.elim (hn (hfs.trans hds)),
      notSentChecked := fun hn => False.elim (hn (hfs.trans hds))
      sentOk := fun _ => inv.sentOk hds, notResolved := fun hn => inv.notResolved (hfr ▸ hn)
      complainHonest := fun j hj => by simpa [st', p, hfc] using inv.complainHonest j hj
      dealOutcomeSync := Or.inr ⟨s, hsub, rfl⟩
      dealNone := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [st', p, hp]
        · simp [st', p, hji, (hfo j hji).1, inv.dealNone j hj]
      dealTrue := fun j hj hdt => by
        rcases eq_or_ne j i with rfl | hji
        · exact ⟨hfc ▸ hchk_i, s, σT, hsub, hsim, rfl, hcom_i⟩
        · obtain ⟨hc0, s', σ', a, b, _, d⟩ := inv.dealTrue j hj ((hfo j hji).1 ▸ hdt)
          exact ⟨hfc ▸ hc0, s', σ', a, b, by rw [a] at hsub; cases hsub; rfl,
            (hfo j hji).2.1 ▸ d⟩
      dealNeFalse := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [st', p, hp]
        · exact (hfo j hji).1 ▸ inv.dealNeFalse j hj
      openReqDealt := fun j hj => ⟨⟨s, rfl⟩, Finset.mem_insert_of_mem (inv.openReqDealt j hj).2⟩
      openOutSync := ⟨fun j hj => by simpa [st', p, hoo] using inv.openOutSync.1 j hj,
        fun j hj v hv => by
          have hdo0 := inv.openOutSync.2 j hj v (hoo ▸ hv)
          rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hds'⟩
          · simp [h0] at hdo0
          · rw [Option.some.inj (hs'.symm.trans hsub)] at hds'; rw [hds'] at hdo0; exact hdo0⟩ }
  exact step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
    (closeEval_real_stepFinishDeal dealer params g codec κ C i _ _)
    (by simp only [honestProj, hi, ↓reduceIte]
        exact congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) heq)
    ((closeEval_exec_ideal_two_backdoor dealer params g codec κ C _ st stF .finalizeDeal
      (.deliverDeal i) (.inr (.inl .ack), st') hS).trans
      (congrArg (fun x => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), (st', x))) hdo_step)) hInv'

private theorem invHonest_step_finishDeal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    (i : Fin n) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  by_cases hact : i ∈ C ∨ (st.hybrid.dealOut i).isSome
  · refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
      (closeEval_real_stepFinishDeal dealer params g codec κ C i _ _) ?_
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack))
        (by simp [vssSim, simStepFinishDeal, StateT.run, hact])) inv
    by_cases hi : i ∈ C
    · simp [honestProj, hi]
    · simp [honestProj, hi, stepFinishDealPure, honestHybridOf, hact.resolve_left hi]
  · obtain ⟨hi, hdo⟩ := not_or.mp hact
    have hdoN : st.hybrid.dealOut i = none := Option.not_isSome_iff_eq_none.mp hdo
    rcases finishDeal_honest_cases hi hC inv hdoN with hp_eq | ⟨s, σT, hds, hsub, hsim, hchk, hp⟩
    · have heq := stepFinishDealPure_honest_eq params g codec C hT i hi inv
      rw [hp_eq] at heq
      refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
        (closeEval_real_stepFinishDeal dealer params g codec κ C i _ _)
        (by simp [honestProj, hi, heq])
        (closeEval_exec_ideal_pure (by
          simp [vssSim, simStepFinishDeal, hi, hdoN, hp_eq, StateT.run])) inv
    · exact invHonest_step_finishDeal_true dealer params g codec κ C hd hT i hi inv hdoN hds hsub
        hsim hchk hp.1 hp.2

private theorem invHonest_step_open {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepOpen i)))) :=
  step_open_shared dealer params g codec κ C (invHonest_openOps dealer params g codec C hT) i inv
    fun hi hos hdo hmem => by
      obtain ⟨hchk, s, σT, hsub, hsim, hdoF, _⟩ := inv.dealTrue i hi hdo
      have hds := inv.sent_of_dealOut hi hdo
      let r := rSimOf params C hT s σT
      let k := simOpenCont dealer params codec C i st
      have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl (.stepOpen i)))).run
          st = ProbOracleComp.query (.inr .poll) >>= k := by
        simp [vssSim, simStepOpen, StateT.run, hi, hos, hdo, k]
      let r' := (st.net.onInput dealer codec i (.sendOpen (Shamir.share params r s i))).2
      let st' : VSSSimState n F G params := { st with
        hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
        net := r' }
      have hp := overrideSharesNet_nonShare dealer params codec C r s i
        (.sendOpen (Shamir.share params r s i)) trivial st.net
      have hInv' : InvHonest dealer params g codec C hT st' stF :=
        { inv with
          notSent := fun hn => False.elim (hn hds)
          notSentChecked := fun hn => False.elim (hn hds) }
      refine step_of_pure_eq (honestProj params codec C hT) (.inr (.inl .ack))
        (closeEval_real_stepOpen dealer params g codec κ C i _ _) ?_
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
          (.inr (.inl .ack), st') hS (by
            simp [k, simOpenCont, VSSState.status, inv.openReqHonest ⟨i, hi, hmem⟩, hdoF, hmem,
              hd, hsim, hT, r, rSimOf, r', st'])) hInv'
      have hnetR : overrideSharesNet params codec C r s r' = honestNetOf params codec C hT
          { hybrid := st'.hybrid, net := r', simTShares := some σT } stF :=
        (overrideSharesNet_eq_honestNetOf params codec C hT
          (st := { hybrid := st'.hybrid, net := r', simTShares := some σT }) hds hsub rfl).symm
      dsimp only [honestProj, stepOpenPure]
      rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim]
      dsimp only [r, r', st'] at hp hnetR
      simp [hi, honestHybridOf, hmem, hos, hdo, hds, hsub, hsim, hchk, hp.2, hnetR, st', r, r']

private theorem invHonest_step_finishOpen {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF) :
    VSSStepRel dealer params g codec κ C (InvHonest dealer params g codec C hT)
      (honestProj params codec C hT) st stF (.inr (.inr (.inl (.stepFinishOpen i)))) :=
  step_finishOpen_shared dealer params hg codec κ C
    (invHonest_openOps dealer params g codec C hT) i inv

private theorem eval_exec_vssProtocol_eq_ideal_honest {n : ℕ} (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C) (hC : C.card ≤ params.threshold)
    {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  have hT := vssSimT_card hC
  refine eval_exec_vssProtocol_eq_of_kernel (InvHonest dealer params g codec C hT)
    (honestProj params codec C hT) (fun q st stF inv => ?_) ?_
    (invHonest_init dealer params g codec κ C hd hT) program
  · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact invHonest_step_party dealer params g codec κ C hT i x inv
    · exact step_of_pure_eq (honestProj params codec C hT) (.inl none)
        (closeEval_real_routed_party dealer params g codec κ C i x _ _) rfl
        (closeEval_exec_ideal_pure rfl) inv
    · exact invHonest_step_dealer dealer params g codec κ C hd hC hT inv
    · exact invHonest_step_partyCheck dealer params g codec κ C hd hT i inv
    · exact invHonest_step_dealerResolve dealer params g codec κ C hd hC hT inv
    · exact invHonest_step_finishDeal dealer params g codec κ C hd hC hT i inv
    · exact invHonest_step_open dealer params g codec κ C hd hT i inv
    · exact invHonest_step_finishOpen dealer params hg codec κ C hT i inv
    · exact invHonest_step_subNet dealer params g codec κ C hd hT subQ inv
  · simp only [honestProj, honestHybridOf, honestNetOf, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, and_true]
    congr 1; funext j; simp

/-- **Exact `0`-error execution simulation of `vssProtocol` against `fvssCommitted`:** for every
static corruption set `C` satisfying `dealer ∉ C → C.card ≤ params.threshold` and
`dealer ∈ C → params.threshold + C.card < n`, every `g ≠ 0`, and every environment program,
running `vssProtocol` with `dummyAdversary` matches running `fvssCommitted` with `vssSim`. -/
theorem eval_exec_vssProtocol_eq_ideal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hC : dealer ∉ C → C.card ≤ params.threshold)
    (hSum : dealer ∈ C → params.threshold + C.card < n) {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  by_cases hd : dealer ∈ C
  · exact eval_exec_vssProtocol_eq_ideal_corrupt dealer params hg codec κ C hd (hSum hd) program
  · exact eval_exec_vssProtocol_eq_ideal_honest dealer params hg codec κ C hd (hC hd) program

end Cslib.Crypto.Protocols.UC.UCVSS

end
