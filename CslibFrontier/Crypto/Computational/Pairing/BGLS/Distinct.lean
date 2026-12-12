/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BGLS
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop

/-!
# BGLS distinct-message aggregate security: fixed-group typed ROM step

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS` by formalizing the
**fixed-group typed random-oracle model (ROM) intermediate step** for distinct-message BGLS
aggregate unforgeability without knowledge-of-secret-key (KOSK) registration (after
[BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): given a `ZMod q`-linear pairing
homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` satisfying `ψ g₁ = g₀` (generalizing symmetric Type-1 pairings
`G₁ = G₀` with `ψ = LinearMap.id`), any call-bounded aggregate forger making at most `Qs` signing
queries and `Qro` random-oracle hash queries and outputting at most `N` keys on pairwise distinct
messages (`ms.Nodup`) has forging probability `Game.succProbability (distinctGame P d N A)` at most
`2.72 * (Qs + N)` times the co-CDH success probability of the explicit banked Coron co-CDH
reduction `bankedReduction`.

This module is a fixed-group typed ROM step: `bankedReduction` is certified at the word level by
`bglsDistinctBankedCoCDHAdversary` (`isPPT_bglsDistinctBankedCoCDHAdversary`) and yields the
asymptotic distinct-message EUF-CMA theorem `CoCDH.wordDistinctEufCma_bgls` in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`.

## Main definitions

* `Cslib.Crypto.BGLS.distinctGame`: fixed-group typed ROM distinct-message BGLS aggregate EUF-CMA
  game (`ms.Nodup`, no KOSK).
* `Cslib.Crypto.BGLS.bankedLookupList`, `Cslib.Crypto.BGLS.bankedReductionFinish`,
  `Cslib.Crypto.BGLS.bankedReduction`: exposed presampled Coron co-CDH reduction for
  distinct-message BGLS aggregate forgers.

## Main results

* `Cslib.Crypto.BGLS.succProbability_distinctGame_le_of_banked`,
  `Cslib.Crypto.BGLS.succProbability_distinctGame_le_of_expLaw`,
  `Cslib.Crypto.BGLS.succProbability_distinctGame_le_coCdh`: intermediate fixed-group typed ROM
  Coron co-CDH bounds for distinct-message BGLS (no KOSK, assuming `ψ : G₁ →ₗ[ZMod q] G₀` with
  `ψ g₁ = g₀`).

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.2 (pp. 631–633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.PairingGroupFamily
open scoped ENNReal NNReal

section DistinctMessage

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

private abbrev FSpec :=
  ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)

private abbrev BankTable (Val : Type) := List (List Bool × (Val × ℕ))

/-- Fixed-group typed ROM distinct-message BGLS aggregate EUF-CMA game (intermediate model step
after [BonehGentryLynnShacham2003], without KOSK): accepts iff `pks.length ≤ N`, the forged
messages `ms` are pairwise distinct (`ms.Nodup`), `AggregateSignature.asigFresh` holds, and
`verify` passes under the shared lazy random oracle. -/
noncomputable def distinctGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : Forger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let ⟨forged, cache, signed⟩ ←
    (interpret (handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
  let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
  return (decide (forged.pks.length ≤ N) && decide forged.ms.Nodup &&
    AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig))

/-- Specification equation for `distinctGame`. -/
theorem distinctGame_eq [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : Forger P d) :
    distinctGame P d N A = do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let c ← A.coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
      let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
      return (decide (forged.pks.length ≤ N) && decide forged.ms.Nodup &&
        AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig)) := by
  rfl

/-- Sequentially look up (or allocate from `vals` with `fallback`) the banked value for each
message in `ms`, advancing the step counter by `1` per entry. -/
@[expose] def bankedLookupList {Val : Type} (fallback : Val) (vals : List Val) :
    List (List Bool) → List (List Bool × (Val × ℕ)) × ℕ → List Val
  | [], _ => []
  | m :: ms, (table, count) =>
    match table.lookup m with
    | some (val, _) => val :: bankedLookupList fallback vals ms (table, count + 1)
    | none =>
      let val := vals.getD count fallback
      val :: bankedLookupList fallback vals ms ((m, (val, count)) :: table, count + 1)

/-- Finish the banked Coron co-CDH reduction for a distinct-message BGLS aggregate forger:
if un-aborted and `out.pks.length = out.ms.length ≤ N`, look up the Coron samples `(cᵢ, ρᵢ)` of
`out.ms` and return `out.sig - ∑ᵢ (if cᵢ then ρᵢ • u₀ else ρᵢ • ψ pkᵢ)`. -/
@[expose] def bankedReductionFinish
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (u₀ : P.G₀.Carrier d) (samples : List (Bool × ZMod (P.G₀.order d)))
    (out : Forgery P d) :
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d
  | (table, aborted, count) =>
    if aborted then 0
    else if out.pks.length = out.ms.length ∧ out.ms.length ≤ N then
      let entries := bankedLookupList (false, 0) samples out.ms (table, count)
      out.sig - (List.zipWith
        (fun e pk => if e.1 then e.2 • u₀ else e.2 • ψ pk) entries out.pks).sum
    else 0

/-- Fixed-group typed ROM banked Coron co-CDH reduction for distinct-message BGLS
(exposed to match `PairingGroupFamily.blsBankedReduction`): samples `K` i.i.d. coins `cs ~ coin`
and scalars `rhos ~ expLaw` (defaulting to exact uniform on `ZMod q`), runs `A` under
`PairingGroupFamily.blsBankedReductionStep`, and extracts `(α * β) • g₀` via
`bankedReductionFinish`. Word-level strict-PPT certification and asymptotic security live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`. -/
@[expose] noncomputable def bankedReduction
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (A : Forger P d) (K : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (expLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    PMF (P.G₀.Carrier d) :=
  A.coins.bind fun s =>
    (PMF.iid coin K).bind fun cs =>
      (PMF.iid expLaw K).map fun rhos =>
        let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
        let res := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
          (A.forge u₁ s)).run ([], false, 0)
        bankedReductionFinish P d ψ N u₀ samples res.1 res.2

/-! #### Algebraic extraction using `ψ : G₁ →ₗ[ZMod q] G₀` -/

private theorem pair_psi_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (pk : P.G₁.Carrier d) :
    P.pair d (ψ pk) (P.G₁.generator d) = P.pair d (P.G₀.generator d) pk := by
  obtain ⟨x, hx⟩ := P.G₁.toFamily.smul_generator_surjective d pk
  let x' : ZMod (P.G₀.order d) := x
  have hx' : x' • P.G₁.generator d = pk := hx
  rw [← hx', map_smul, hψ, map_smul, LinearMap.smul_apply, map_smul]

private theorem pair_coronSampleElem_false
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d))
    {e : Bool × ZMod (P.G₀.order d)} (he : e.1 = false) (pk : P.G₁.Carrier d) :
    P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk =
      P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) (P.G₁.generator d) := by
  simp only [coronSampleElem, he, Bool.false_eq_true, ↓reduceIte,
    map_smul, LinearMap.smul_apply, pair_psi_eq P d ψ hψ pk]

private theorem pair_sub_banked_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d)) :
    ∀ (es : List (Bool × ZMod (P.G₀.order d))) (pks : List (P.G₁.Carrier d)) (idx : Option ℕ)
      (hlen : es.length = pks.length),
      (∀ j, idx = some j → ∃ hj : j < pks.length,
        pks[j] = α • P.G₁.generator d ∧ (es[j]'(by omega)).1 = true) →
      (∀ (i : ℕ) (hi : i < es.length), idx ≠ some i → es[i].1 = false) →
      (List.zipWith (fun e pk => P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk)
        es pks).sum - P.pair d (List.zipWith (fun e pk =>
          if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) es pks).sum
          (P.G₁.generator d) =
        if idx.isSome then P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) else 0
  | [], [], none, _, _, _ => by simp
  | [], _, some j, hlen, hidx, _ => by
    obtain ⟨hj, _⟩ := hidx j rfl
    simp only [List.length_nil] at hlen
    omega
  | _ :: _, [], _, hlen, _, _ => by cases hlen
  | e :: es, pk :: pks, idx, hlen, hidx, hf => by
    by_cases h0 : idx = some 0
    · subst h0
      obtain ⟨_, hpk, ht⟩ := hidx 0 rfl
      simp only [List.getElem_cons_zero] at hpk ht
      subst hpk
      have hh : P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) (α • P.G₁.generator d) -
          P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ (α • P.G₁.generator d))
            (P.G₁.generator d) = P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) := by
        simp only [coronSampleElem, ht, ↓reduceIte, map_add, LinearMap.add_apply,
          map_smul, LinearMap.smul_apply, smul_add, smul_smul, mul_comm e.2 α, add_sub_cancel_right]
      have ih := pair_sub_banked_eq ψ hψ α β es pks none (by simpa using hlen)
        (fun _ h => by cases h) (fun i hi _ => hf (i + 1) (Nat.succ_lt_succ hi) (by simp))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ih
      simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply,
        Option.isSome_some, ↓reduceIte]
      rw [add_sub_add_comm, hh, ih, add_zero]
    · have hh := pair_coronSampleElem_false P d ψ hψ α β (e := e) (hf 0 (Nat.succ_pos _) h0) pk
      have ih := pair_sub_banked_eq ψ hψ α β es pks (idx.map Nat.pred) (by simpa using hlen)
        (fun k hk => by
          cases idx with
          | none => simp at hk
          | some j =>
            cases j with
            | zero => exact absurd rfl h0
            | succ j =>
              simp only [Option.map_some, Nat.pred_succ, Option.some.injEq] at hk
              subst hk
              obtain ⟨hj, hpk, ht⟩ := hidx (j + 1) rfl
              exact ⟨by simpa using hj, by simpa using hpk, by simpa using ht⟩)
        (fun i hi hne => hf (i + 1) (Nat.succ_lt_succ hi) fun h => hne (by simp [h]))
      simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply,
        Option.isSome_map] at ih ⊢
      rw [hh, add_sub_add_left_eq_sub, ih]

/-! #### Banked presampling bridge reusing `PairingGroupFamily` banked helpers -/

private structure CoreOut where
  forged : Forgery P d
  signed : List (List Bool)
  hashes : List (P.G₀.Carrier d)

private def runCore (N : ℕ) (α : ZMod (P.G₀.order d))
    (prog : OracleComp (FSpec P d) (Forgery P d)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (CoreOut P d) := do
  let ⟨forged, signed⟩ ← (OracleComp.interpret (P.blsCoreHandler d α) prog).run []
  if forged.ms.length ≤ N then
    let hs ← hashAll P d forged.ms
    return ⟨forged, signed, hs⟩
  else
    return ⟨forged, signed, []⟩

private def wonPred (N : ℕ) (α : ZMod (P.G₀.order d)) (x : CoreOut P d) : Bool :=
  decide (x.forged.pks.length ≤ N) && decide x.forged.ms.Nodup &&
    AggregateSignature.asigFresh (α • P.G₁.generator d) x.forged.pks x.forged.ms x.signed &&
    decide (verify (P.pair d) (P.G₁.generator d) x.forged.pks x.hashes x.forged.sig)

private theorem isQueryBounded_runCore (N : ℕ) (α : ZMod (P.G₀.order d))
    {prog : OracleComp (FSpec P d) (Forgery P d)} {Qs Qro : ℕ}
    (hs : prog.IsCostBounded signingCost Qs) (hh : prog.IsCostBounded hashCost Qro) :
    (runCore P d N α prog).IsQueryBounded (Qs + Qro + N) := by
  refine (P.isQueryBounded_blsCoreHandler d α hs hh []).bind fun ⟨forged, signed⟩ => ?_
  dsimp only
  split_ifs with hlen
  · have hhash := IsCostBounded.mapM (cost := fun _ => 1) (n := 1) (inputs := forged.ms)
      fun m _ => IsCostBounded.query (spec := fun _ : List Bool => P.G₀.Carrier d) m
    exact (hhash.mono (by simp [hlen])).bind fun _ => IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ N

private theorem run_interpret_runCore [Fintype (P.G₀.Carrier d)] (N : ℕ)
    (α : ZMod (P.G₀.order d)) (prog : OracleComp (FSpec P d) (Forgery P d))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (oracle (P.G₀.Carrier d)) (runCore P d N α prog)).run cache).map
        (wonPred P d N α ∘ Prod.fst) =
      (do
        let ⟨forged, cache', signed⟩ ←
          (interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, [])
        let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache'
        return wonPred P d N α ⟨forged, signed, hs.1⟩) := by
  simp only [runCore, StateT.run_bind, interpret_bind, pmf_norm,
    P.run_interpret_blsCoreHandler d α prog cache []]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨forged, c', s'⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hlen
  · simp only [interp_norm, pmf_norm]
  · have hf : ∀ hs, wonPred P d N α ⟨forged, s', hs⟩ = false := fun hs =>
      Bool.eq_false_iff.mpr fun h => by
        simp only [wonPred, Bool.and_eq_true, decide_eq_true_eq] at h
        have hfr := (AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp h.1.2
        omega
    simp only [interp_norm, pmf_norm, hf, PMF.bind_const]

private theorem bankStep_hashAll_spec {Val : Type} (proj : Val → P.G₀.Carrier d) (fallback : Val)
    (vals : List Val) (ms : List (List Bool)) (st : BankTable Val × ℕ)
    (hinv : BankInv fallback vals st.1 st.2) :
    let es := bankedLookupList fallback vals ms st
    let r := (OracleComp.interpret (bankStepHandler proj fallback vals) (hashAll P d ms)).run st
    es.length = ms.length ∧ r.1 = es.map proj ∧ r.2.2 = st.2 + ms.length ∧
      BankInv fallback vals r.2.1 r.2.2 ∧
      (∀ q e, st.1.lookup q = some e → r.2.1.lookup q = some e) ∧
      (∀ (j : ℕ) (hj : j < ms.length) (hj' : j < es.length),
        ∃ slot, r.2.1.lookup ms[j] = some (es[j], slot) ∧ slot < r.2.2) := by
  induction ms generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, hinv, fun _ _ h => h, fun _ hj => by simp at hj⟩
  | cons m ms ih =>
    rcases st with ⟨table, count⟩
    have hcons : (OracleComp.interpret (bankStepHandler proj fallback vals)
        (hashAll P d (m :: ms))).run (table, count) =
        let s := bankStepIndexed proj fallback vals m (table, count)
        let t := (OracleComp.interpret (bankStepHandler proj fallback vals)
          (hashAll P d ms)).run s.2
        (s.1 :: t.1, t.2) := by
      simp only [hashAll, List.mapM_cons, interp_norm]
      rfl
    dsimp only
    rw [hcons]
    dsimp only [bankedLookupList, bankStepIndexed, bankStep]
    have hmono1 := bankStepIndexed_lookup_mono proj fallback vals m (table, count)
    have hst1 := bankStepIndexed_step_inv proj fallback vals m hinv
    cases hlook : table.lookup m with
    | some e =>
      simp only [bankStepIndexed, bankStep, hlook] at hst1
      obtain ⟨hinv1, ⟨im, hmlook, _, _⟩, _⟩ := hst1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih (table, count + 1) hinv1
      refine ⟨by simp [hl], by simp [hm], by rw [hc]; simp; omega, hi, hp, fun j hj hj' => ?_⟩
      cases j with
      | zero =>
        have hlt := (hinv.1 m e.1 e.2 (List.mem_of_lookup_eq_some hlook)).1
        exact ⟨e.2, hp m e hlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')
    | none =>
      simp only [bankStepIndexed, bankStep, hlook] at hst1 hmono1
      obtain ⟨hinv1, ⟨im, hmlook, _, _⟩, _⟩ := hst1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih ((m, (vals.getD count fallback, count)) :: table,
        count + 1) hinv1
      refine ⟨by rw [List.length_cons, List.length_cons, hl],
        by rw [List.map_cons, hm], by rw [hc]; simp; omega, hi,
        fun q e h => hp q e (hmono1 q e h), fun j hj hj' => ?_⟩
      cases j with
      | zero => exact ⟨im, hp m _ hmlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')

private theorem interpret_bankStep_runCore {Val : Type} (N : ℕ) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (FSpec P d) (Forgery P d)) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
        (runCore P d N α prog)).run ([], 0) =
      let ⟨⟨forged, signed⟩, st⟩ := P.runBankedForge d α proj fallback vals prog [] [] 0
      if forged.ms.length ≤ N then
        let h := (OracleComp.interpret (bankStepHandler proj fallback vals)
          (hashAll P d forged.ms)).run st
        (⟨forged, signed, h.1⟩, h.2)
      else (⟨forged, signed, []⟩, st) := by
  simp only [runCore, StateT.run_bind, interpret_bind,
    P.runBankedForge_eq_interpret_blsCoreHandler]
  change (match P.runBankedForge d α proj fallback vals prog [] [] 0 with
    | ((forged, signed), st) =>
      (OracleComp.interpret (bankStepHandler proj fallback vals)
        (if forged.ms.length ≤ N then
          hashAll P d forged.ms >>= fun hs => pure (CoreOut.mk forged signed hs)
        else pure (CoreOut.mk forged signed []))).run st) = _
  rcases P.runBankedForge d α proj fallback vals prog [] [] 0 with ⟨⟨forged, signed⟩, st⟩
  by_cases h : forged.ms.length ≤ N <;> simp only [h, ↓reduceIte, interp_norm] <;> rfl

private theorem findIdx_fresh_spec (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (ms signed : List (List Bool)) (hf : AggregateSignature.asigFresh pk pks ms signed = true) :
    let j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
    j < pks.length ∧ j < ms.length ∧ (∀ hj : j < pks.length, pks[j] = pk) ∧
      (∀ hj' : j < ms.length, ms[j] ∉ signed) := by
  rw [AggregateSignature.asigFresh_eq_true_iff] at hf
  obtain ⟨hlen, j₀, _, hj₀', hpk₀, hm₀⟩ := hf
  have hex : ∃ p ∈ pks.zip ms, decide (p.1 = pk ∧ p.2 ∉ signed) = true :=
    ⟨(pks[j₀], ms[j₀]), List.mem_iff_getElem.mpr ⟨j₀, by simp [hlen, hj₀'], by simp⟩,
      by simp [hpk₀, hm₀]⟩
  set j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
  have hjz : j < (pks.zip ms).length := List.findIdx_lt_length.mpr hex
  have hjpk : j < pks.length := by
    simp only [List.length_zip, hlen, min_self] at hjz
    omega
  have hp : decide ((pks.zip ms)[j].1 = pk ∧ (pks.zip ms)[j].2 ∉ signed) = true :=
    List.findIdx_getElem (w := hjz)
  simp only [List.getElem_zip, decide_eq_true_eq] at hp
  exact ⟨hjpk, by omega, fun _ => hp.1, fun _ => hp.2⟩

private def distinctRes (N K : ℕ) (A : Forger P d) (α : ZMod (P.G₀.order d)) (s : A.Coins)
    (hs : Fin K → P.G₀.Carrier d) : CoreOut P d × (BankTable (P.G₀.Carrier d) × ℕ) :=
  (OracleComp.interpret (bankStepHandler id 0 (List.ofFn hs))
    (runCore P d N α (A.forge (α • P.G₁.generator d) s))).run ([], 0)

private def distinctJStar (N K : ℕ) (A : Forger P d) (α : ZMod (P.G₀.order d)) (s : A.Coins)
    (hs : Fin K → P.G₀.Carrier d) : ℕ :=
  let out := (distinctRes P d N K A α s hs).1
  (out.forged.pks.zip out.forged.ms).findIdx
    fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ out.signed)

private def distinctAvoid (N K : ℕ) (A : Forger P d) (α : ZMod (P.G₀.order d)) (s : A.Coins)
    (hs : Fin K → P.G₀.Carrier d) : Finset (Fin K) :=
  let ⟨out, table, _⟩ := distinctRes P d N K A α s hs
  ((out.signed ++ out.forged.ms.eraseIdx (distinctJStar P d N K A α s hs)).filterMap fun m =>
    (table.lookup m).bind fun e => if h : e.2 < K then some ⟨e.2, h⟩ else none).toFinset

private def distinctIdx (N K : ℕ) (hK : 0 < K) (A : Forger P d) (α : ZMod (P.G₀.order d))
    (s : A.Coins) (hs : Fin K → P.G₀.Carrier d) : Fin K :=
  let ⟨out, table, _⟩ := distinctRes P d N K A α s hs
  match table.lookup (out.forged.ms.getD (distinctJStar P d N K A α s hs) []) with
  | some e => if h : e.2 < K then ⟨e.2, h⟩ else ⟨0, hK⟩
  | none => ⟨0, hK⟩

private noncomputable abbrev bankedResult
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (N K : ℕ) (A : Forger P d) (α β : ZMod (P.G₀.order d)) (s : A.Coins)
    (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
  let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
    (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
  bankedReductionFinish P d ψ N (α • P.G₀.generator d) samples res.1 res.2

private theorem wonPred_ms_length_le {N : ℕ} {α : ZMod (P.G₀.order d)} {out : CoreOut P d}
    (hwon : wonPred P d N α out = true) :
    out.forged.pks.length = out.forged.ms.length ∧ out.forged.ms.length ≤ N := by
  simp only [wonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon
  have hlen := ((AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp hwon.1.2).1
  exact ⟨hlen, hlen ▸ hwon.1.1.1⟩

private theorem distinctGame_eq_presampled [Fintype (P.G₀.Carrier d)]
    {N Qs Qro : ℕ} (A : Forger P d) (hA : A.CallBounded Qs Qro) :
    distinctGame P d N A =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        A.coins.bind fun s =>
          (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (Qs + Qro + N)).map fun hs =>
            wonPred P d N α (distinctRes P d N (Qs + Qro + N) A α s hs).1 := by
  unfold distinctGame
  simp only [pmf_norm]
  peel_binds α s
  have hcore := run_interpret_runCore P d N α (A.forge (α • P.G₁.generator d) s) []
  simp only [pmf_norm] at hcore
  change ((interpret (handler (P.blsTypedROMScheme d) α)
      (A.forge (α • P.G₁.generator d) s)).run ([], [])).bind (fun ⟨forged, cache, signed⟩ =>
    ((interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache).bind fun hs =>
      PMF.pure (wonPred P d N α ⟨forged, signed, hs.1⟩)) = _
  rw [← hcore]
  simpa only [distinctRes, pmf_norm] using congrArg (PMF.map (wonPred P d N α))
    (run_interpret_oracle_map_fst_eq_iid_bankStep 0
      (isQueryBounded_runCore P d N α
        (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2))

/-- Shared winning-run unpacking over an arbitrary banked value space `Val`: establishes table
simulation, length/count invariants, `bankStep_hashAll_spec`, and `findIdx_fresh_spec` once for
both the marked-coin bound (`Val = G₀`) and pointwise extraction (`Val = Bool × ZMod q`). -/
private theorem distinct_winning_unpack {Val : Type} {N Qs Qro K : ℕ}
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (A : Forger P d) (hA : A.CallBounded Qs Qro)
    (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d)
    (hproj0 : proj fallback = 0) (hvals : vals.map proj = List.ofFn hs)
    (hwon : wonPred P d N α (distinctRes P d N K A α s hs).1 = true) :
    ∃ (forged : Forgery P d) (signed : List (List Bool)) (tab : BankTable Val) (cnt : ℕ)
      (hvals' : List (P.G₀.Carrier d)) (htab : BankTable Val) (hcnt j : ℕ),
      let entries := bankedLookupList fallback vals forged.ms (tab, cnt)
      P.runBankedForge d α proj fallback vals (A.forge (α • P.G₁.generator d) s) [] [] 0 =
        ((forged, signed), tab, cnt) ∧
      distinctRes P d N K A α s hs =
        (⟨forged, signed, hvals'⟩, htab.map (fun e => (e.1, Prod.map proj id e.2)), hcnt) ∧
      signed.length ≤ Qs ∧ cnt ≤ Qs + Qro ∧
      forged.pks.length = forged.ms.length ∧ forged.ms.length ≤ N ∧
      forged.ms.Nodup ∧ verify (P.pair d) (P.G₁.generator d) forged.pks hvals' forged.sig ∧
      entries.length = forged.ms.length ∧ hvals' = entries.map proj ∧
      hcnt = cnt + forged.ms.length ∧ BankInv fallback vals htab hcnt ∧
      (∀ q e, tab.lookup q = some e → htab.lookup q = some e) ∧
      (∀ (i : ℕ) (hi : i < forged.ms.length) (hi' : i < entries.length),
        ∃ slot, htab.lookup forged.ms[i] = some (entries[i], slot) ∧ slot < hcnt) ∧
      j < forged.pks.length ∧ j < forged.ms.length ∧
      (∀ hj : j < forged.pks.length, forged.pks[j] = α • P.G₁.generator d) ∧
      (∀ hj' : j < forged.ms.length, forged.ms[j] ∉ signed) ∧
      distinctJStar P d N K A α s hs = j ∧
      (∀ (hKpos : 0 < K) (hj : j < forged.ms.length) (v : P.G₀.Carrier d)
        (slot : ℕ) (hsK : slot < K),
        (htab.map fun e => (e.1, Prod.map proj id e.2)).lookup forged.ms[j] = some (v, slot) →
        distinctIdx P d N K hKpos A α s hs = ⟨slot, hsK⟩) := by
  have hrel := interpret_bankStepHandler_map proj fallback vals
    (runCore P d N α (A.forge (α • P.G₁.generator d) s)) [] 0
  simp only [hproj0, hvals, List.map_nil,
    interpret_bankStep_runCore P d N α proj fallback vals] at hrel
  rcases hfr : P.runBankedForge d α proj fallback vals
    (A.forge (α • P.G₁.generator d) s) [] [] 0 with ⟨⟨forged, signed⟩, tab, cnt⟩
  have ⟨hs_le, hcnt_le, hinv0⟩ := hfr ▸ P.runBankedForge_bounds d α proj fallback vals
    (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0 ⟨by simp, by simp⟩
  simp only [List.length_nil, Nat.zero_add] at hs_le hcnt_le
  rw [hfr] at hrel
  dsimp only at hrel
  have hms_ok : forged.pks.length = forged.ms.length ∧ forged.ms.length ≤ N := by
    have hwon' := hwon
    rw [distinctRes, hrel] at hwon'
    split_ifs at hwon' <;> exact wonPred_ms_length_le P d hwon'
  simp only [hms_ok.2, ↓reduceIte] at hrel
  rcases hres_eq : (OracleComp.interpret (bankStepHandler proj fallback vals)
    (hashAll P d forged.ms)).run (tab, cnt) with ⟨hvals, htab, hcnt⟩
  rw [hres_eq] at hrel
  have ⟨hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get⟩ :=
    hres_eq ▸ bankStep_hashAll_spec P d proj fallback vals forged.ms (tab, cnt) hinv0
  simp only [distinctRes, hrel, wonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon
  obtain ⟨⟨⟨_, hnd⟩, hfresh⟩, hver⟩ := hwon
  have hjs := findIdx_fresh_spec P d (α • P.G₁.generator d) forged.pks forged.ms signed hfresh
  have hj_eq : distinctJStar P d N K A α s hs =
      (forged.pks.zip forged.ms).findIdx
        fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ signed) := by
    simp [distinctJStar, distinctRes, hrel]
  refine ⟨forged, signed, tab, cnt, hvals, htab, hcnt, _, rfl, hrel, hs_le, hcnt_le, hms_ok.1,
    hms_ok.2, hnd, hver, hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get, hjs.1, hjs.2.1,
    hjs.2.2.1, hjs.2.2.2, hj_eq, fun hKpos hj v slot hsK hlk => ?_⟩
  simp only [distinctIdx, distinctRes, hrel, hj_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, hlk, hsK, ↓reduceDIte]

private theorem distinct_marked_event {N Qs Qro K : ℕ} (hK : Qs + Qro + N ≤ K)
    (hKpos : 0 < K) (A : Forger P d) (hA : A.CallBounded Qs Qro)
    (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d)
    (hwon : wonPred P d N α (distinctRes P d N K A α s hs).1 = true) :
    distinctIdx P d N K hKpos A α s hs ∉ distinctAvoid P d N K A α s hs ∧
      ((distinctAvoid P d N K A α s hs).card : ℝ) + 1 ≤ (Qs + N : ℝ) := by
  obtain ⟨forged, signed, tab, cnt, _, htab, hcnt, j, _, hres_eq, hs_le, hcnt_le, _, hms_le, hnd,
    _, hent_len, _, hhcnt, hhinv, _, hent_get, _, hj_ms, _, hj_fresh, hj_eq, hidx⟩ :=
    distinct_winning_unpack P d id (0 : P.G₀.Carrier d) (List.ofFn hs) A hA α s hs
      rfl (by simp) hwon
  have htab_id : htab.map (fun e => (e.1, Prod.map id id e.2)) = htab := by simp
  rw [htab_id] at hres_eq hidx
  obtain ⟨iStar, hlookStar, hiStar_lt⟩ := hent_get j hj_ms (hent_len.symm ▸ hj_ms)
  have hidx_eq := hidx hKpos hj_ms _ iStar (by omega) hlookStar
  refine ⟨fun hmem => ?_, ?_⟩
  · simp only [distinctAvoid, hres_eq, hj_eq, List.mem_toFinset, List.mem_filterMap,
      Option.bind_eq_some_iff] at hmem
    obtain ⟨m, hm_list, em, hml, hm_eq⟩ := hmem
    split_ifs at hm_eq with hmK
    have hi : em.2 = iStar := by
      simpa only [hidx_eq] using congrArg Fin.val (Option.some.inj hm_eq)
    rw [hhinv.2 m em.1 _ _ iStar (hi ▸ hml) hlookStar] at hm_list
    refine (List.mem_append.mp hm_list).elim (hj_fresh hj_ms) fun hmem' => ?_
    obtain ⟨i, hi', hne, heq⟩ := List.mem_eraseIdx_iff_getElem.mp hmem'
    exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)
  · have h1 : (distinctAvoid P d N K A α s hs).card ≤ (signed ++ forged.ms.eraseIdx j).length := by
      simp only [distinctAvoid, hres_eq, hj_eq]
      exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
    rw [List.length_append, List.length_eraseIdx_of_lt hj_ms] at h1
    exact_mod_cast (show (distinctAvoid P d N K A α s hs).card + 1 ≤ Qs + N by omega)

private theorem distinct_pointwise_extract
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N Qs Qro K : ℕ} (hK : Qs + Qro + N ≤ K)
    (hKpos : 0 < K) (A : Forger P d) (hA : A.CallBounded Qs Qro)
    (α β : ZMod (P.G₀.order d)) (s : A.Coins)
    (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d))
    (hwon : wonPred P d N α (distinctRes P d N K A α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))).1 = true)
    (hcsStar : cs (distinctIdx P d N K hKpos A α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))) = true)
    (hcsR : ∀ i ∈ distinctAvoid P d N K A α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)), cs i = false) :
    bankedResult P d ψ N K A α β s cs rhos = (α * β) • P.G₀.generator d := by
  let proj := P.coronSampleElem d (β • P.G₀.generator d)
  let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
  let hs : Fin K → P.G₀.Carrier d := fun i => proj (cs i, rhos i)
  obtain ⟨forged, signed, tab, cnt, _, htab, hcnt, j, hfr, hrel, _, hcnt_le, hlen_eq, hms_le, _,
    hver, hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get, hj_pk, hj_ms, hj_key, _, hj_eq,
    hidx⟩ :=
    distinct_winning_unpack P d proj (false, 0) samples A hA α s hs
      (by simp [proj, coronSampleElem])
      (by simp [samples, hs, List.map_ofFn, Function.comp_def]) hwon
  set entries := bankedLookupList (false, 0) samples forged.ms (tab, cnt)
  have hcoin : ∀ m c ρ i, htab.lookup m = some ((c, ρ), i) →
      ∃ hi : i < K, c = cs ⟨i, hi⟩ ∧
        (htab.map fun e => (e.1, Prod.map proj id e.2)).lookup m =
          some (proj (c, ρ), i) := fun m c ρ i hlk => by
    have ⟨hlt, hv⟩ := hhinv.1 m (c, ρ) i (List.mem_of_lookup_eq_some hlk)
    have hiK : i < K := by omega
    exact ⟨hiK, (Prod.mk.inj (hv.trans (List.getD_ofFn_of_lt _ hiK _))).1,
      (List.lookup_map_snd _ _ m).trans (by simp [hlk])⟩
  have havoid_mem : ∀ m c ρ i, m ∈ signed ++ forged.ms.eraseIdx j →
      htab.lookup m = some ((c, ρ), i) → c = false := fun m c ρ i hm hlk => by
    obtain ⟨hiK, hc_eq, hlm⟩ := hcoin m c ρ i hlk
    exact hc_eq.trans (hcsR ⟨i, hiK⟩ (by
      change ⟨i, hiK⟩ ∈ distinctAvoid P d N K A α s hs
      simp only [distinctAvoid, hrel, hj_eq, List.mem_toFinset, List.mem_filterMap]
      exact ⟨m, hm, by simp [hlm, hiK]⟩))
  have hstep := P.blsBankedReductionStep_eq_runBankedForge d α β samples
    (A.forge (α • P.G₁.generator d) s) [] [] 0
  rw [show P.runBankedForge d α (P.coronSampleElem d (β • P.G₀.generator d)) (false, 0) samples
      (A.forge (α • P.G₁.generator d) s) [] [] 0 = ((forged, signed), tab, cnt) from hfr] at hstep
  dsimp only [bankedResult, samples] at hstep ⊢
  rw [hstep fun m hm c ρ i hlk => havoid_mem m c ρ i (List.mem_append_left _ hm) (hhpres m _ hlk)]
  simp only [bankedReductionFinish, Bool.false_eq_true, ↓reduceIte, hlen_eq, hms_le, and_self]
  have hent_true : (entries[j]'(hent_len.symm ▸ hj_ms)).1 = true := by
    obtain ⟨slot, hslook, _⟩ := hent_get j hj_ms (hent_len.symm ▸ hj_ms)
    obtain ⟨hsK, hc_eq, hlm⟩ := hcoin _ _ _ _ hslook
    exact hc_eq.trans (hidx hKpos hj_ms _ slot hsK hlm ▸ hcsStar)
  have hent_false : ∀ (i : ℕ) (hi : i < entries.length),
      some j ≠ some i → entries[i].1 = false := fun i hi hne => by
    obtain ⟨slot, hslook, _⟩ := hent_get i (by omega) hi
    exact havoid_mem _ _ _ _ (List.mem_append_right _
      (List.mem_eraseIdx_iff_getElem.mpr ⟨i, by omega, by simpa [eq_comm] using hne, rfl⟩)) hslook
  apply P.pair_right_generator_injective d
  dsimp only
  rw [map_sub, LinearMap.sub_apply, hver.2, hmap_h, List.zipWith_map_left]
  simpa [entries] using pair_sub_banked_eq P d ψ hψ α β entries forged.pks (some j) (by omega)
    (fun | _, rfl => ⟨hj_pk, hj_key hj_pk, hent_true⟩) hent_false

/-- **Intermediate fixed-group typed ROM step (distinct-message BGLS to co-CDH, arbitrary coin)**
(after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): not an asymptotic
word-level security theorem (word-level `IsPPT` certification via `bglsDistinctBankedCoCDHAdversary`
and asymptotic security `CoCDH.wordDistinctEufCma_bgls` live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`). For any bound `N`, call-bounded
aggregate forger `A` (`Qs` signing calls, `Qro` hash calls), `ZMod q`-linear pairing homomorphism
`ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and coin with `(coin true).toReal = a⁻¹` and
`Qs + N ≤ a`, the distinct-message forging probability is at most `2.72 * a` times the co-CDH
success probability of `bankedReduction`. -/
theorem succProbability_distinctGame_le_of_banked [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have ha0 : 0 ≤ a := le_trans (by positivity) ha
    have hzero : distinctGame P d 0 A = PMF.pure false := by
      have hfalse (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
          (ms signed : List (List Bool)) :
          (decide (pks.length ≤ 0) && decide ms.Nodup &&
            AggregateSignature.asigFresh pk pks ms signed) = false := by
        cases pks <;> simp [AggregateSignature.asigFresh]
      simp only [distinctGame, pmf_norm, hfalse, Bool.false_and, PMF.bind_const]
    rw [hzero]
    simp only [Game.coe_succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero]
    positivity
  · have hKpos : 0 < Qs + Qro + N := by omega
    rw [distinctGame_eq_presampled P d A hA]
    simpa only [bankedReduction, bankedResult, pmf_norm, PMF.map, Function.comp_def] using
      P.coron_banked_succProbability_le d A.coins coin hcoin
        (fun α s hs => wonPred P d N α (distinctRes P d N (Qs + Qro + N) A α s hs).1)
        (distinctIdx P d N (Qs + Qro + N) hKpos A) (distinctAvoid P d N (Qs + Qro + N) A)
        (bankedResult P d ψ N (Qs + Qro + N) A)
        (fun α s hs hwon =>
          let ⟨hnot, hcard⟩ := distinct_marked_event P d le_rfl hKpos A hA α s hs hwon
          ⟨hnot, hcard.trans ha⟩)
        (fun α β s cs rhos hwon hcsStar hcsR =>
          distinct_pointwise_extract P d ψ hψ le_rfl hKpos A hA α β s cs rhos hwon hcsStar hcsR)

/-- **Intermediate fixed-group typed ROM step (distinct-message BGLS to co-CDH, no KOSK)**
(after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): not an asymptotic
word-level security theorem (word-level `IsPPT` certification via `bglsDistinctBankedCoCDHAdversary`
and asymptotic security `CoCDH.wordDistinctEufCma_bgls` live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`). For any nonzero `N`, pairing
homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and call-bounded aggregate forger `A` (`Qs`
signing queries, `Qro` hash queries), `Game.succProbability (distinctGame P d N A)` is at most
`2.72 * (Qs + N)` times the co-CDH success probability of `bankedReduction` with coin probability
`1 / (Qs + N)`. -/
theorem succProbability_distinctGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} [NeZero N] (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * (Qs + N : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N)
          ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  have hN : 1 ≤ N := NeZero.one_le
  refine succProbability_distinctGame_le_of_banked P d ψ hψ A hA
    ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
    (a := (Qs + N : ℝ)) ?_ le_rfl
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := ⟨0, by omega⟩) (b := true) rfl
    fun _ _ h => Fin.ext (of_decide_eq_true h)]
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_add]

/-- Helper generalizing the exponent law of `succProbability_distinctGame_le_of_banked` to any
`expLaw` within statistical distance `δ` of uniform on `ZMod (P.G₀.order d)`: incurs
`(Qs + Qro + N) * δ` additional loss inside the `2.72 * a` factor (library infrastructure, not a
source inequality). -/
theorem succProbability_distinctGame_le_of_expLaw [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a)
    (expLaw : PMF (ZMod (P.G₀.order d))) {δ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))) expLaw δ) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d)) +
        ((Qs + Qro + N : ℕ) : ℝ) * (δ : ℝ)) := by
  have ha_nonneg : 0 ≤ a := le_trans (by positivity) ha
  have hdist : CloseTo
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d))
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d))
      (((Qs + Qro + N : ℕ) * δ : ℝ≥0)) := by
    simp only [bankedReduction, pmf_norm]
    peel_binds
    simpa only [← ENNReal.coe_natCast, ← ENNReal.coe_mul] using
      (hexp.iid (Qs + Qro + N)).bind_left _
  have hgap := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hdist))
  rw [NNReal.coe_mul, NNReal.coe_natCast] at hgap
  exact (succProbability_distinctGame_le_of_banked P d ψ hψ A hA coin hcoin ha).trans
    (mul_le_mul_of_nonneg_left hgap (by positivity))

end DistinctMessage

end Cslib.Crypto.BGLS
