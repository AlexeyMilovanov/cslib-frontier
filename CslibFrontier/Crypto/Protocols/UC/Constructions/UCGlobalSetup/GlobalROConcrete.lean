/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Call-Cost Budgets and Quantitative `gRO` Separations

Concrete call-cost, coin-bit-budget, local-realization, and sharp quantitative non-programmability
infrastructure for the shared non-programmable Global Random Oracle (`gRO` in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO`) atop
`CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete`.

## Model and scope

* **Originality:** All definitions and theorems in this module are **original library
  infrastructure** (not a formalization of a cited theorem from [CanettiDPW2007] or
  [Canetti2020], which are cited for model context only).
* **Statistical, call-bounded global-setup port model (#6043, #11047):** Participants have
  unbounded local computation, fixed party count `n`, static corruptions `C : Finset (Fin n)`, and
  pull-only communication sharing one live `gRO outLen` instance. Both `Machine.IsBounded` and
  `gWithinCalls` (`OracleComp.IsQueryBounded`) charge `1` per **external oracle query and private
  random sample** on every path (contrast `ProbOracleComp.IsQueryBounded`), while `gROCoinBitCost`
  charges `Nat.clog 2 (k + 1)` coin bits per `ProbComp.unifFin k` draw (`0` on `gRO` cache hits
  and exact `outLen κ` on misses).
* **Tight multi-query and composite execution bounds:** Because `(gRO outLen κ).init` makes `0`
  calls (`pure []`) and every activation makes at most `1` call (`0` on hit, `1` on miss),
  `gRO_runFrom_isQueryBounded`, `gRO_run_isQueryBounded`, and `globalExec_gRO_isQueryBounded` avoid
  the factor-`2` overhead of generic `Machine.isQueryBounded_runFrom` / `IsBounded.comp`.
* **Local realization and `1`-vs-`2` separations:** `localROProto` realizes `indepROFunc` with
  `0` distinguishing error (`localROProto_indistinguishableWithin_indepROFunc` over arbitrary
  `{Resource : Type*}` and `Within`, and `localROProto_realizesWithin_indepROFunc` /
  `localROProto_realizes_indepROFunc`). For any corruption set `C : Finset (Fin 1)`, `1`-query
  environments (`ProbOracleComp.IsQueryBounded · 1`) achieve `0` advantage against
  `gDummyAdversary`, whereas `2`-query `roMismatchEnv` achieves exact advantage
  `1 - (2⁻¹ : ℝ≥0) ^ (outLen κ)` against arbitrary simulators for `indepROFunc` (and exact `1`
  for `flipROProto` whenever `1 ≤ outLen κ`); similarly `sameKeyCheckProg` achieves advantage
  `1 - (2⁻¹ : ℝ≥0) ^ (outLen κ)` separating `gRO` from `uncachedROSetup`, whereas every `1`-query
  distinguisher (`ProbOracleComp.IsQueryBounded · 1`) gets `0` advantage.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gROCoinBitCost`: coin-bit cost charging `Nat.clog 2 (k + 1)` bits per
  `unifFin k` draw (`0` on `gRO` cache hit, `outLen κ` on cache miss).
* `Cslib.Crypto.Protocols.UC.gROReaderProto`, `Cslib.Crypto.Protocols.UC.indepROFunc`,
  `Cslib.Crypto.Protocols.UC.localROProto`: `1`-party global `gRO`-reading protocol, local
  private-RO ideal functionality, and plain-UC closed local-RO protocol.
* `Cslib.Crypto.Protocols.UC.flipROProto`, `Cslib.Crypto.Protocols.UC.roMismatchEnv`:
  bit-complementing deviating protocol and minimal `2`-query non-programmability environment.
* `Cslib.Crypto.Protocols.UC.uncachedROSetup`, `Cslib.Crypto.Protocols.UC.sameKeyCheckProg`:
  stateless uncached oracle setup and `2`-query cache-consistency distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.gRO_handle_isCostBounded_of_lookup_some`,
  `Cslib.Crypto.Protocols.UC.gRO_handle_isCostBounded_coinBits`: exact cache-hit (`0` cost for
  arbitrary `cost`) and per-activation (`outLen κ` coin bits) characterizations of `gRO`.
* `Cslib.Crypto.Protocols.UC.gRO_runFrom_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.gRO_run_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_isCostBounded_of_cached`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_isCostBounded_coinBits`,
  `Cslib.Crypto.Protocols.UC.globalExec_gRO_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.globalExec_gRO_gCompose_isQueryBounded`: tight factor-`1` query and
  coin-bit bounds for `gRO` runs, cached runs (`0` cost for arbitrary `cost`), and composed GUC
  executions.
* `Cslib.Crypto.Protocols.UC.gRO_closeEval_handle_miss_apply`: exact `(2 ^ outLen κ)⁻¹` fresh
  miss mass per length-`outLen κ` digest.
* `Cslib.Crypto.Protocols.UC.localROProto_indistinguishableWithin_indepROFunc`,
  `Cslib.Crypto.Protocols.UC.localROProto_realizesWithin_indepROFunc`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_indepRO_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_indepRO_eq`,
  `Cslib.Crypto.Protocols.UC.not_gIndistinguishableWithin_gROReader_indepRO`,
  `Cslib.Crypto.Protocols.UC.not_gRealizesWithin_gROReader_indepRO`: minimal `q = 2`
  non-programmability separation (`1 - (2⁻¹) ^ outLen κ`, `0` at `q = 1`), contrasting with
  `0`-error local-RO realization.
* `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_flipRO_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_flipRO_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_gIndistinguishableWithin_gROReader_flipRO`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_uncached_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_uncached_twoQueries_eq`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_gRO_uncached`: minimal `q = 2` exact-`1`
  deviating-protocol separation (for `1 ≤ outLen κ`) and `1 - (2⁻¹) ^ outLen κ` uncached-oracle
  separation (`0` at `q = 1`).

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (ePrint 2006/432): shared global-RO model context.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC and call-bounded execution
  context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Cache-hit / cache-miss budgets, coin-bit budgets, and tight `gRO` query bounds -/

/-- Random-coin bit cost on closed `ProbOracleComp OracleSpec.empty` programs: each uniform choice
`ProbComp.unifFin k` from `Fin (k + 1)` charges `Nat.clog 2 (k + 1)` bits. -/
@[expose] def gROCoinBitCost : ℕ ⊕ Empty → ℕ
  | .inl k => Nat.clog 2 (k + 1)
  | .inr e => e.elim

/-- On a cache hit `cache.lookup q = some v`, `gRO` returns `(v, cache)` without sampling. -/
theorem gRO_handle_of_lookup_some (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (v : List Bool) (h : cache.lookup q = some v) :
    ((gRO outLen κ).handle q).run cache = pure (v, cache) := by
  dsimp only [gRO, StateT.run]
  rw [memoize_of_some _ _ _ _ h, ProbOracleComp.sample_pure]

/-- On a cache miss `cache.lookup q = none`, `gRO` draws one `BitString.uniformBits (outLen κ)`
digest and prepends `(q, v)` to the cache. -/
theorem gRO_handle_of_lookup_none (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (h : cache.lookup q = none) :
    ((gRO outLen κ).handle q).run cache =
      (fun v => (v, (q, v) :: cache)) <$>
        ProbOracleComp.sample (BitString.uniformBits (outLen κ)) := by
  dsimp only [gRO, StateT.run]
  rw [memoize_of_none _ _ _ h, ProbOracleComp.sample_bind]
  simp only [ProbOracleComp.sample_pure, bind_pure_comp]

/-- Exact cache-hit cost (`0` for arbitrary `cost`): when `q` is in `cache`, `gRO` spends `0`
cost. -/
theorem gRO_handle_isCostBounded_of_lookup_some {cost : ℕ ⊕ Empty → ℕ}
    (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool) (cache : List (List Bool × List Bool))
    (v : List Bool) (h : cache.lookup q = some v) :
    OracleComp.IsCostBounded cost (((gRO outLen κ).handle q).run cache) 0 := by
  rw [gRO_handle_of_lookup_some outLen κ q cache v h]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Exact `outLen κ`-bit sampling budget for `ProbOracleComp.sample (BitString.uniformBits m)`. -/
private theorem gRO_uniformBits_isCostBounded_coinBits (m : ℕ) :
    OracleComp.IsCostBounded gROCoinBitCost
      (ProbOracleComp.sample (spec := OracleSpec.empty) (BitString.uniformBits m)) m := by
  rw [BitString.uniformBits, ProbOracleComp.sample_map, OracleComp.isCostBounded_map_iff,
    ProbOracleComp.sample_unifFin]
  have hq : OracleComp.IsCostBounded gROCoinBitCost
      (OracleComp.query (spec := probOracleSpec OracleSpec.empty) (.inl (2 ^ m - 1)))
      (gROCoinBitCost (.inl (2 ^ m - 1))) :=
    OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl (2 ^ m - 1))
  simpa only [gROCoinBitCost, Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.clog_pow 2 m Nat.one_lt_two] using hq

/-- Every `gRO` activation spends at most `outLen κ` coin bits from any cache state. -/
theorem gRO_handle_isCostBounded_coinBits (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    OracleComp.IsCostBounded gROCoinBitCost (((gRO outLen κ).handle q).run cache) (outLen κ) := by
  cases h : cache.lookup q with
  | some v =>
    exact (gRO_handle_isCostBounded_of_lookup_some outLen κ q cache v h).mono (Nat.zero_le _)
  | none =>
    rw [gRO_handle_of_lookup_none outLen κ q cache h]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (gRO_uniformBits_isCostBounded_coinBits (outLen κ))

/-- Tight factor-`1` query-budget preservation for `gRO.runFrom`: running an `m`-call program
over `gRO` from any cache preserves `OracleComp.IsQueryBounded m` without factor-`2` overhead. -/
theorem gRO_runFrom_isQueryBounded (outLen : ℕ → ℕ) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool)) {m : ℕ} (h : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((gRO outLen κ).runFrom prog cache) m := by
  refine OracleComp.IsCostBounded.run_interpret (fun q s => ?_) h cache
  rcases q with k | q₀
  · change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) 1
    rw [StateT.run_lift, bind_pure_comp, ProbOracleComp.sample_unifFin]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl k))
  · exact (gRO_isBounded outLen κ).2 q₀ s

/-- Tight factor-`1` query-budget preservation for `gRO.run`: since `(gRO outLen κ).init = pure []`
has `0` cost, closing `prog` of budget `m` against `gRO` stays within `m` calls. -/
theorem gRO_run_isQueryBounded (outLen : ℕ → ℕ) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    {m : ℕ} (h : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((gRO outLen κ).run prog) m := by
  refine Machine.isQueryBounded_closeProgram ?_
  dsimp only [Machine.link, gRO]
  rw [ProbOracleComp.sample_pure, pure_bind]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (gRO_runFrom_isQueryBounded outLen κ prog [] h)

/-- Coin-bit budget preservation for `(gRO outLen κ).runFrom`: each `unifFin k` draw charges
`Nat.clog 2 (k + 1)` bits and each `gRO` query charges at most `outLen κ` bits. -/
theorem gRO_runFrom_isCostBounded_coinBits (outLen : ℕ → ℕ) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool)) {B : ℕ}
    (h : OracleComp.IsCostBounded
      (Sum.elim (fun k => Nat.clog 2 (k + 1)) (fun _ => outLen κ)) prog B) :
    OracleComp.IsCostBounded gROCoinBitCost ((gRO outLen κ).runFrom prog cache) B := by
  refine OracleComp.IsCostBounded.run_interpret (fun q s => ?_) h cache
  rcases q with k | q₀
  · change OracleComp.IsCostBounded gROCoinBitCost
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) (Nat.clog 2 (k + 1))
    rw [StateT.run_lift, bind_pure_comp, ProbOracleComp.sample_unifFin]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl k))
  · exact gRO_handle_isCostBounded_coinBits outLen κ q₀ s

/-- A query-only program whose queries all hit `cache` incurs `0` cost under `gRO` for arbitrary
cost function `cost`. -/
theorem gRO_runFrom_isCostBounded_of_cached {cost : ℕ ⊕ Empty → ℕ}
    (outLen : ℕ → ℕ) (κ : ℕ) {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool))
    (hc : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) (fun q => (cache.lookup q).isSome)) prog) :
    OracleComp.IsCostBounded cost ((gRO outLen κ).runFrom prog cache) 0 := by
  induction prog using OracleComp.induction with
  | pure a => exact OracleComp.IsCostBounded.pure _ 0
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hc
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hc
    rcases q with k | q₀
    · exact False.elim hq.1
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq.1
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        gRO_handle_of_lookup_some outLen κ q₀ cache v hv, pure_bind]
      exact ih v (hq.2 v)

private theorem gRO_run_link_shareRight_isQueryBounded (outLen : ℕ → ℕ) (κ : ℕ) {n : ℕ}
    {In Out NetQ NetR : Type} (C : Finset (Fin n))
    {M : Machine (netSpec (List Bool) (List Bool)) (protocolSpec n In Out NetQ NetR)}
    {env : ProbOracleComp
      (execSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ
        netSpec (List Bool) (List Bool)) Bool}
    {qM qE : ℕ} (hM : M.IsBounded qM) (hE : OracleComp.IsQueryBounded env qE) :
    OracleComp.IsQueryBounded
      ((gRO outLen κ).run (Machine.link (shareRight (routeCorrupt C M)) env))
      (ucAbsorbBound qE qM) := by
  refine gRO_run_isQueryBounded outLen κ _ ?_
  have hrc := (isBounded_routeCorrupt C hM).mono (Nat.le_succ qM)
  have hShare := isBounded_shareRight hrc
  refine (Machine.isQueryBounded_link hShare hE).mono (le_of_eq ?_)
  dsimp only [ucAbsorbBound]

/-- Tight total-call budget for `GlobalExec` against `gRO`: connects `ucAbsorbBound` for `π`,
`A`, and `test` without losing a factor of `2` on `gRO`. -/
theorem globalExec_gRO_isQueryBounded {outLen : ℕ → ℕ} {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type}
    {π : GlobalProtocol n In Out NetQ NetR (netSpec (List Bool) (List Bool))}
    {A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (netSpec (List Bool) (List Bool))}
    {κ qπ qA qZ : ℕ}
    {test : GlobalTest n In Out AdvQ AdvR (netSpec (List Bool) (List Bool))}
    (hπ : (π κ test.corrupted).IsBounded qπ) (hA : (A κ test.corrupted).IsBounded qA)
    (hZ : gWithinCalls κ qZ test) :
    OracleComp.IsQueryBounded (GlobalExec (gRO outLen) π A test.corrupted test.env κ test.aux)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) := by
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary]
  exact gRO_run_link_shareRight_isQueryBounded outLen κ test.corrupted hπ
    (gAbsorbAdversary_isBounded_at test.corrupted hA hZ)

/-- Tight total-call budget for composed `gCompose ρ σ` executions against `gRO`. -/
theorem globalExec_gRO_gCompose_isQueryBounded {outLen : ℕ → ℕ} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR : Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut (netSpec (List Bool) (List Bool))}
    {σ : GlobalProtocol n SubIn SubOut NQ NR (netSpec (List Bool) (List Bool))}
    {A : GlobalExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR (netSpec (List Bool) (List Bool))}
    {κ qρ qσ qA qZ : ℕ}
    {test : GlobalTest n In Out AdvQ AdvR (netSpec (List Bool) (List Bool))}
    (hρ : (ρ κ test.corrupted).IsBounded qρ) (hσ : (σ κ test.corrupted).IsBounded qσ)
    (hA : (A κ test.corrupted).IsBounded qA) (hZ : gWithinCalls κ qZ test) :
    OracleComp.IsQueryBounded
      (GlobalExec (gRO outLen) (gCompose ρ σ) A test.corrupted test.env κ test.aux)
      (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound qZ qA) qρ) qσ) := by
  rw [gExec_eq_gExec_dummy, gExec_gCompose_dummy, gExec_dummyAdversary]
  exact gRO_run_link_shareRight_isQueryBounded outLen κ test.corrupted hσ
    (gAbsorbHybrid_isBounded_at test.corrupted hρ
      (gAbsorbAdversary_isBounded_at test.corrupted hA hZ))

/-- Exact mass `(2 ^ outLen κ)⁻¹` for every length-`outLen κ` fresh cache-miss output
`(v, (q, v) :: cache)`. -/
theorem gRO_closeEval_handle_miss_apply (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (v : List Bool)
    (hmiss : cache.lookup q = none) (hlen : v.length = outLen κ) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) (v, (q, v) :: cache) =
      ((2 : ℝ≥0∞) ^ outLen κ)⁻¹ := by
  rw [closeEval_gRO_handle, memoize_of_none _ _ _ hmiss]
  change ((BitString.uniformList (outLen κ)).map fun w => (w, (q, w) :: cache))
      (v, (q, v) :: cache) = _
  rw [Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [← hlen, BitString.uniformList]
  have hv :
      ((Probability.PMF.uniformOfFintype (Fin v.length → Bool)).map List.ofFn) v =
        (Probability.PMF.uniformOfFintype (Fin v.length → Bool)) v.get := by
    have h := Probability.PMF.map_apply_of_injective
      (p := Probability.PMF.uniformOfFintype (Fin v.length → Bool)) List.ofFn_injective v.get
    rwa [List.ofFn_get] at h
  rw [hv, Probability.PMF.uniformOfFintype_apply]
  simp

/-! ### Non-programmability, deviating-protocol, and uncached-oracle separations -/

/-- `1`-party global-setup protocol reading the shared `gRO` at the party's bitstring query. -/
@[expose] def gROReaderProto :
    GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => StateT.lift (some <$> ProbOracleComp.query
          (spec := netSpec (List Bool) (List Bool)) x)
      | .inr _ => pure () }

/-- Ideal `1`-party random-oracle functionality maintaining its own private list cache `memoize`
(independent of any global `gRO` instance). -/
@[expose] def indepROFunc (outLen : ℕ → ℕ) :
    IdealFunctionality 1 (List Bool) (List Bool) Unit Unit where
  State := ℕ × List (List Bool × List Bool)
  init κ _ := pure (κ, [])
  onInput _ x s := do
    let (v, cache') ← (memoize (fun _ => BitString.uniformBits (outLen s.1)) x).run s.2
    return (some v, (s.1, cache'))
  onBackdoor _ s := pure ((), s)

/-- Plain-UC protocol closing `gROReaderProto`'s query port against a **local** private `gRO`
instance via `HybridFunctionality.close`. -/
@[expose] def localROProto (outLen : ℕ → ℕ) :
    Protocol 1 (List Bool) (List Bool) Unit Unit :=
  HybridFunctionality.close
    { State := Unit
      init := fun _ _ => pure ()
      onInput := fun _ x => StateT.lift (some <$> ProbOracleComp.query
        (spec := netSpec (List Bool) (List Bool)) x)
      onBackdoor := fun _ => pure () }
    (fun κ _ => gRO outLen κ)

/-- Deviating `1`-party global protocol reading shared `gRO` at `x` and flipping every digest bit.
-/
@[expose] def flipROProto :
    GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => StateT.lift ((fun v => some (v.map Bool.not)) <$> ProbOracleComp.query
          (spec := netSpec (List Bool) (List Bool)) x)
      | .inr _ => pure () }

/-- Stateless uncached random-oracle setup drawing a fresh `BitString.uniformBits (outLen κ)`
digest on every query without memoization. -/
@[expose] def uncachedROSetup (outLen : ℕ → ℕ) :
    GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := Unit
    init := pure ()
    handle := fun _ s => (·, s) <$> ProbOracleComp.sample (BitString.uniformBits (outLen κ)) }

/-- Minimal `2`-query global-setup environment querying party `0` on `q₀` and then querying shared
`gRO` directly on `q₀`, checking whether the two digests match. -/
@[expose] def roMismatchEnv {AdvQ AdvR : Type} (q₀ : List Bool) :
    GlobalEnvironment 1 (List Bool) (List Bool) AdvQ AdvR (netSpec (List Bool) (List Bool)) :=
  fun _ _ => do
    let pOut ← ProbOracleComp.query
      (spec := execSpec 1 (List Bool) (List Bool) AdvQ AdvR ⊕ₒ netSpec (List Bool) (List Bool))
      (.inl (.inl ((0 : Fin 1), q₀)))
    let gDigest ← ProbOracleComp.query
      (spec := execSpec 1 (List Bool) (List Bool) AdvQ AdvR ⊕ₒ netSpec (List Bool) (List Bool))
      (.inr q₀)
    return decide (pOut = some gDigest)

/-- Minimal `2`-query cache-consistency distinguisher querying `q₀` twice and testing equality. -/
@[expose] def sameKeyCheckProg (q₀ : List Bool) :
    ProbOracleComp (netSpec (List Bool) (List Bool)) Bool := do
  let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q₀
  let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q₀
  return decide (v₁ = v₂)

/-- `roMismatchEnv q₀` makes at most `2` calls under `gWithinCalls`. -/
theorem roMismatchEnv_withinCalls {AdvQ AdvR : Type} (q₀ : List Bool) (κ : ℕ)
    (C : Finset (Fin 1)) (z : List Bool) :
    gWithinCalls κ 2 (⟨C, roMismatchEnv (AdvQ := AdvQ) (AdvR := AdvR) q₀, z⟩ :
      GlobalTest 1 (List Bool) (List Bool) AdvQ AdvR (netSpec (List Bool) (List Bool))) :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).mono (by omega)

/-- `sameKeyCheckProg q₀` makes at most `2` external queries (`ProbOracleComp.IsQueryBounded`). -/
theorem sameKeyCheckProg_isQueryBounded (q₀ : List Bool) :
    ProbOracleComp.IsQueryBounded (sameKeyCheckProg q₀) 2 :=
  ((ProbOracleComp.IsQueryBounded.query q₀).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query q₀)).mono (by omega)

private theorem memoize_nil_pmf {Key Value : Type} [BEq Key]
    (compute : Key → PMF Value) (key : Key) :
    memoize compute key ([] : List (Key × Value)) =
      (compute key).map (fun value => (value, [(key, value)])) := by
  rw [memoize_of_none compute key [] rfl]
  rfl

private theorem indepRO_handle_eq_localRO (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × List Bool) ⊕ RoutedNetQ 1 (List Bool) Unit)
    (s : PUnit × List (List Bool × List Bool)) :
    ((corruptRouter C ((indepROFunc outLen).toProtocol κ C)).handle q).run (κ, s.2) =
      Prod.map _root_.id (fun p : PUnit × List (List Bool × List Bool) => (κ, p.2)) <$>
        ((corruptRouter C (localROProto outLen κ C)).handle q).run s := by
  refine handle_corruptRouter_map_state C ((indepROFunc outLen).toProtocol κ C)
    (localROProto outLen κ C) (fun p => (κ, p.2)) (fun q₀ s₀ => ?_) q s
  rcases q₀ with ⟨i, x⟩ | _
  · dsimp only [IdealFunctionality.toProtocol, indepROFunc, localROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, gRO,
      protocolSpec, StateT.run, StateT.lift, StateT.map]
    simp only [Machine.runFrom_map, Machine.runFrom_query, ProbOracleComp.sample_map,
      bind_pure_comp, Functor.map_map]
    rfl
  · simp only [IdealFunctionality.toProtocol, indepROFunc, localROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, StateT.run,
      ProbOracleComp.sample_pure]
    erw [Machine.runFrom_pure]
    rfl

private theorem eval_exec_localROProto (outLen : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (localROProto outLen) A C Z κ z).eval =
      (exec (indepROFunc outLen).toProtocol A C Z κ z).eval := by
  let f : (execMachine (localROProto outLen) A κ C).State →
      (execMachine (indepROFunc outLen).toProtocol A κ C).State :=
    Prod.map _root_.id fun p => (κ, p.2)
  have hinit : f <$> (execMachine (localROProto outLen) A κ C).init =
      (execMachine (indepROFunc outLen).toProtocol A κ C).init := by
    dsimp only [f, execMachine, Machine.comp, corruptRouter, localROProto,
      HybridFunctionality.close, HybridFunctionality.toMachine, gRO, indepROFunc,
      IdealFunctionality.toProtocol]
    simp only [map_bind, pure_bind]
    rfl
  have hstep : ∀ q s,
      ((execMachine (indepROFunc outLen).toProtocol A κ C).handle q).run (f s) =
        Prod.map _root_.id f <$> ((execMachine (localROProto outLen) A κ C).handle q).run s :=
    fun q s => Machine.comp_handle_map_state (liftAdversary (A κ C))
      (corruptRouter C ((indepROFunc outLen).toProtocol κ C))
      (corruptRouter C (localROProto outLen κ C))
      (fun p => (κ, p.2)) (indepRO_handle_eq_localRO outLen κ C) q s
  symm
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, ← hinit,
    ProbComp.eval_map, PMF.bind_map]
  congr 1 with s : 1
  dsimp only [Function.comp_apply]
  rw [Machine.runFrom_map_state _ _ f hstep (Z κ z) s, Machine.closeEval_map, PMF.map_comp]
  rfl

/-- Unconditional `0`-error concrete realization of `indepROFunc outLen` by `localROProto
outLen` for every adversary `A`, universe-polymorphic `Resource : Type*`, and predicate
`Within`. -/
theorem localROProto_indistinguishableWithin_indepROFunc (outLen : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit AdvQ AdvR)
    {Resource : Type*}
    (Within : ℕ → Resource → UCTest 1 (List Bool) (List Bool) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (localROProto outLen) A)
      (ucGame (indepROFunc outLen).toProtocol A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    dsimp only [ucGame]
    rw [eval_exec_localROProto, Game.advantage_self]

/-- With a **local** private `gRO` instance, `localROProto` UC-realizes `indepROFunc` with zero
distinguishing error (`advantage = 0`). -/
theorem localROProto_realizesWithin_indepROFunc (outLen : ℕ → ℕ) :
    RealizesWithin (localROProto outLen) (indepROFunc outLen) Polynomial.X (fun _ _ _ => 0) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z pZ hZ κ z => ?_⟩
  rw [advantage, eval_exec_localROProto, Game.advantage_self]

/-- With a **local** private `gRO` instance, `localROProto` asymptotically UC-realizes
`indepROFunc`. -/
theorem localROProto_realizes_indepROFunc (outLen : ℕ → ℕ) :
    Realizes (localROProto outLen) (indepROFunc outLen) :=
  (localROProto_realizesWithin_indepROFunc outLen).emulates fun _ _ => negligible_zero

/-- Helper for `1`-query minimality: two pure-init closed machines whose single-query marginals
agree induce identical distributions on every `1`-external-query program
(`ProbOracleComp.IsQueryBounded · 1`, allowing arbitrary private coins). -/
private theorem eval_run_eq_of_probQueryBounded_one {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁₀ : M₁.State) (s₂₀ : M₂.State)
    (hi₁ : M₁.init = pure s₁₀) (hi₂ : M₂.init = pure s₂₀)
    (h1 : ∀ q,
      (Machine.closeEval ((M₁.handle q).run s₁₀)).map Prod.fst =
        (Machine.closeEval ((M₂.handle q).run s₂₀)).map Prod.fst)
    {α : Type} (prog : ProbOracleComp E α) (hp : ProbOracleComp.IsQueryBounded prog 1) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  have hrun : ∀ {n : ℕ} {p : ProbOracleComp E α},
      ProbOracleComp.IsQueryBounded p n → n ≤ 1 →
      (Machine.closeEval (M₁.runFrom p s₁₀)).map Prod.fst =
        (Machine.closeEval (M₂.runFrom p s₂₀)).map Prod.fst := by
    intro n p hn hle
    induction hn with
    | pure a m => simp
    | liftBind q cont m hcont ih =>
      rcases q with k | qE
      · simp only [Sum.elim_inl, Nat.add_zero] at hle
        erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, Machine.runFrom_bind,
          Machine.runFrom_query_inl, bind_map_left]
        simp only [Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
        congr 1 with a : 1
        exact ih a hle
      · simp only [Sum.elim_inr] at hle
        have hm : m = 0 := by omega
        subst hm
        erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_bind,
          Machine.runFrom_query]
        simp only [Machine.closeEval_bind, PMF.map_bind]
        have hf : ∀ (M : Machine OracleSpec.empty E) (s₀ : M.State),
            ((Machine.closeEval ((M.handle qE).run s₀)).bind fun y =>
              (Machine.closeEval (M.runFrom (cont y.1) y.2)).map Prod.fst) =
            ((Machine.closeEval ((M.handle qE).run s₀)).map Prod.fst).bind fun r =>
              (Machine.closeEval (M₁.runFrom (cont r) s₁₀)).map Prod.fst := fun M s₀ => by
          rw [PMF.bind_map]
          congr 1 with y : 1
          rw [Function.comp_apply, Machine.closeEval_runFrom, Machine.closeEval_runFrom]
          exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ (hcont y.1) y.2 s₁₀
        rw [hf M₁ s₁₀, hf M₂ s₂₀, h1 qE]
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, hi₁, hi₂]
  simpa only [ProbComp.eval_pure, PMF.pure_bind] using hrun hp le_rfl

private theorem closeEval_gROReader_party (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (x : List Bool) :
    (Machine.closeEval ((((shareRight (gROReaderProto κ C)).comp (gRO outLen κ)).handle
        (.inl (.inl ((0 : Fin 1), x)))).run ((), []))).map Prod.fst =
      (BitString.uniformList (outLen κ)).map some := by
  dsimp only [Machine.comp, shareRight, gROReaderProto, gRO, execSpec, protocolSpec, partySpec,
    netSpec, OracleSpec.sum]
  simp only [StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query, bind_pure_comp,
    Functor.map_map, Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_memoize,
    memoize_nil_pmf, BitString.eval_uniformBits, PMF.map_comp, Function.comp_def,
    Equiv.prodAssoc_apply, Prod.map_apply]

private theorem gExec_gROReader_within_one_eq_zero (outLen : ℕ → ℕ)
    (π : GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (C : Finset (Fin 1)) (sπ₀ : (π κ C).State)
    (hinit : (π κ C).init = pure sπ₀)
    (hback : ((π κ C).handle (.inr ())).run sπ₀ = pure ((), sπ₀))
    (hparty : ∀ x,
      (Machine.closeEval ((((shareRight (π κ C)).comp (gRO outLen κ)).handle
          (.inl (.inl ((0 : Fin 1), x)))).run (sπ₀, []))).map Prod.fst =
        (BitString.uniformList (outLen κ)).map some)
    (Z : GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (gRO outLen) gROReaderProto π
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  rw [gAdvantage, gExec_dummyAdversary, gExec_dummyAdversary, ← Machine.run_comp,
    ← Machine.run_comp]
  have hEq := eval_run_eq_of_probQueryBounded_one
    ((shareRight (routeCorrupt C (gROReaderProto κ C))).comp (gRO outLen κ))
    ((shareRight (routeCorrupt C (π κ C))).comp (gRO outLen κ))
    (PUnit.unit, ([] : List (List Bool × List Bool)))
    (sπ₀, ([] : List (List Bool × List Bool)))
    (by simp [Machine.comp, shareRight, routeCorrupt, gROReaderProto, gRO])
    (by simp [Machine.comp, shareRight, routeCorrupt, gRO, hinit])
    (fun q => ?_) (Z κ z) hZ
  · rw [hEq, Game.advantage_self]
  · rcases q with (⟨i, x⟩ | ⟨i, x⟩ | u) | g₀
    · obtain rfl : i = 0 := Fin.eq_zero i
      by_cases hi : (0 : Fin 1) ∈ C
      · dsimp only [Machine.comp, shareRight, routeCorrupt, gRO]
        simp only [hi, ↓reduceIte]
        erw [StateT.run_pure, StateT.run_pure]
        simp only [Machine.closeEval_pure, PMF.pure_map]
      · dsimp only [Machine.comp, shareRight, routeCorrupt]
        simp only [hi, ↓reduceIte]
        exact (closeEval_gROReader_party outLen κ C x).trans (hparty x).symm
    · obtain rfl : i = 0 := Fin.eq_zero i
      by_cases hi : (0 : Fin 1) ∈ C
      · have hroute (P : Machine (netSpec (List Bool) (List Bool))
            (protocolSpec 1 (List Bool) (List Bool) Unit Unit))
            (s₀ : P.State) (c₀ : (gRO outLen κ).State) :
            (Machine.closeEval ((((shareRight (routeCorrupt C P)).comp (gRO outLen κ)).handle
                (.inl (.inr (.inl ((0 : Fin 1), x))))).run (s₀, c₀))).map Prod.fst =
              ((Machine.closeEval ((((shareRight P).comp (gRO outLen κ)).handle
                  (.inl (.inl ((0 : Fin 1), x)))).run (s₀, c₀))).map Prod.fst).map Sum.inl := by
          dsimp only [Machine.comp, shareRight, routeCorrupt, routeNet]
          simp only [hi, ↓reduceIte, StateT.run_map]
          dsimp only [StateT.run]
          erw [Machine.runFrom_map]
          simp only [Machine.closeEval_map, PMF.map_comp]
          rfl
        rw [hroute (gROReaderProto κ C) () [], hroute (π κ C) sπ₀ [],
          closeEval_gROReader_party, hparty x]
      · dsimp only [Machine.comp, shareRight, routeCorrupt, routeNet, gRO]
        simp only [hi, ↓reduceIte]
        erw [StateT.run_pure, StateT.run_pure]
        simp only [Machine.closeEval_pure, PMF.pure_map]
    · cases u
      dsimp only [Machine.comp, shareRight, routeCorrupt, routeNet, gROReaderProto, gRO]
      simp only [StateT.run_map, StateT.run_pure, map_pure]
      dsimp only [StateT.run] at hback ⊢
      erw [hback]
      simp only [map_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
    · dsimp only [Machine.comp, shareRight, gRO, execSpec, protocolSpec, partySpec, netSpec,
        OracleSpec.sum]
      simp only [StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
        bind_pure_comp, Functor.map_map, Machine.closeEval_map, Machine.closeEval_sample,
        ProbComp.eval_memoize, memoize_nil_pmf, BitString.eval_uniformBits, PMF.map_comp,
        Function.comp_def, Equiv.prodAssoc_apply, Prod.map_apply]

/-- Query minimality (`q = 1`): against `gDummyAdversary` for any corruption set
`C : Finset (Fin 1)`, every `1`-query environment achieves exact advantage `0` between
`gROReaderProto` and `(indepROFunc outLen).toGlobalProtocol`. -/
theorem gRO_advantage_reader_indepRO_within_one_eq_zero (outLen : ℕ → ℕ)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (gRO outLen) gROReaderProto (indepROFunc outLen).toGlobalProtocol
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gExec_gROReader_within_one_eq_zero outLen (indepROFunc outLen).toGlobalProtocol κ C
    (κ, []) rfl (by simp [IdealFunctionality.toGlobalProtocol, indepROFunc, StateT.run,
      ProbOracleComp.sample_pure]) (fun x => ?_) Z z hZ
  dsimp only [Machine.comp, shareRight, IdealFunctionality.toGlobalProtocol,
    indepROFunc, gRO, execSpec, protocolSpec, partySpec, netSpec, OracleSpec.sum]
  simp only [StateT.run, Machine.runFrom_sample,
    Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_memoize, memoize_nil_pmf, BitString.eval_uniformBits, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, Function.comp_def, Equiv.prodAssoc_apply]
  rfl

/-- Exact distinguishing advantage `1 - (2⁻¹ : ℝ≥0) ^ m` between `PMF.pure true` and two
independent `uniformList m` equality checks. -/
private theorem advantage_pure_true_uniform_diag (m : ℕ) :
    Game.advantage (PMF.pure true) ((BitString.uniformList m).bind fun r₁ =>
      (BitString.uniformList m).map fun r₂ => decide (r₁ = r₂)) = 1 - (2⁻¹ : ℝ≥0) ^ m := by
  have hdiag :
      ((BitString.uniformList m).bind fun r₁ =>
        (BitString.uniformList m).map fun r₂ => decide (r₁ = r₂)) true = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [BitString.uniformList, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hpair :
        ((Probability.PMF.uniformOfFintype (Fin m → Bool)).bind fun f₁ =>
          ((Probability.PMF.uniformOfFintype (Fin m → Bool)).map List.ofFn).map fun r₂ =>
            decide (List.ofFn f₁ = r₂)) =
          (Probability.PMF.uniformOfFintype (Fin m → Bool)).bind fun f₁ =>
            (Probability.PMF.uniformOfFintype (Fin m → Bool)).bind fun f₂ =>
              PMF.pure (decide (f₁ = f₂)) := by
      refine congrArg ((Probability.PMF.uniformOfFintype (Fin m → Bool)).bind ·)
        (funext fun f₁ => ?_)
      rw [PMF.map_comp]
      simp only [Function.comp_def, List.ofFn_injective.eq_iff]
      rfl
    rw [hpair]
    refine Probability.PMF.bind_apply_of_forall _ fun f₁ => ?_
    rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true f₁]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability, hdiag]
  congr 1
  refine ENNReal.coe_inj.mp ?_
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (pow_ne_zero m (by norm_num))),
    inv_pow, ENNReal.coe_inv (pow_ne_zero m (by norm_num)), ENNReal.coe_pow, ENNReal.coe_ofNat]

private theorem eval_gExec_gROReader_dummy (outLen : ℕ → ℕ) (q₀ : List Bool)
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) gROReaderProto
      (gDummyAdversary 1 (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
        (netSpec (List Bool) (List Bool)))
      ∅ (roMismatchEnv q₀) κ z).eval = PMF.pure true := by
  have hprog :
      (shareRight (routeCorrupt ∅ (gROReaderProto κ ∅))).link (roMismatchEnv q₀ κ z) =
        (do let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q₀
            let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q₀
            pure (decide (some v₁ = some v₂))) := by
    dsimp only [Machine.link, roMismatchEnv]
    simp only [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_map, shareRight, routeCorrupt, gROReaderProto,
      Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift, bind_pure_comp, map_bind,
      bind_map_left, Functor.map_map]
    rfl
  rw [gExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hprog]
  have hinit : ((gRO outLen κ).init).eval = PMF.pure [] := rfl
  erw [hinit, PMF.pure_bind]
  rw [gRO_runFrom_query_bind_query outLen κ q₀ []
    (fun v₁ v₂ => pure (decide (some v₁ = some v₂)))]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, gRO, StateT.run,
    Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, decide_true,
    PMF.map_bind, PMF.pure_map, PMF.bind_const]

private theorem eval_gExec_indepRO_any (outLen : ℕ → ℕ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) (indepROFunc outLen).toGlobalProtocol S ∅
      (roMismatchEnv q₀) κ z).eval =
      (BitString.uniformList (outLen κ)).bind fun r₁ =>
        (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
  let M := gExecMachine (gRO outLen) (indepROFunc outLen).toGlobalProtocol S κ ∅
  have hinit : M.init.eval =
      (S κ ∅).init.eval.bind fun sS => PMF.pure ((sS, (κ, [])), []) := by
    dsimp only [M, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary, gRO,
      indepROFunc, IdealFunctionality.toGlobalProtocol]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  have hbody (sS : (S κ ∅).State) :
      (Machine.closeEval (M.runFrom (roMismatchEnv q₀ κ z) ((sS, (κ, [])), []))).map Prod.fst =
        (BitString.uniformList (outLen κ)).bind fun r₁ =>
          (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
    dsimp only [roMismatchEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have hq1 :
        (M.handle (Sum.inl (Sum.inl ((0 : Fin 1), q₀)))).run ((sS, (κ, [])), []) =
          (fun a => (some a.1, ((sS, (κ, a.2)), []))) <$>
            ProbOracleComp.sample
              ((memoize (fun _ => BitString.uniformBits (outLen κ)) q₀).run []) := by
      dsimp only [M, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
        IdealFunctionality.toGlobalProtocol, indepROFunc, gRO]
      simp only [StateT.run, StateT.lift, ProbOracleComp.sample_pure, bind_pure_comp]
      rfl
    erw [hq1, bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample,
      ProbComp.eval_memoize, memoize_nil_pmf, BitString.eval_uniformBits]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1 with r₁ : 1
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have hq2 :
        (M.handle (Sum.inr q₀)).run ((sS, (κ, [(q₀, r₁)])), []) =
          (fun a => (a.1, ((sS, (κ, [(q₀, r₁)])), a.2))) <$>
            ProbOracleComp.sample
              (memoize (fun _ => BitString.uniformBits (outLen κ)) q₀ []) := by
      dsimp only [M, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
        IdealFunctionality.toGlobalProtocol, indepROFunc, gRO]
      simp only [StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
        bind_pure_comp, Functor.map_map, Equiv.prodAssoc, Equiv.coe_fn_mk, Prod.map_apply, id_eq]
      rfl
    erw [hq2, bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample,
      ProbComp.eval_memoize, memoize_nil_pmf, BitString.eval_uniformBits]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def, Option.some.injEq]
    congr 1 with a : 1
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  rw [GlobalExec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind _ = _
  erw [hinit, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun sS _ => ?_).trans
    (PMF.bind_const _ _)
  erw [PMF.pure_bind]
  exact hbody sS

/-- **Exact non-programmability separation (`q = 2`):** against shared `gRO outLen`, every
(unbounded) simulator `S` incurs distinguishing advantage `1 - (2⁻¹ : ℝ≥0) ^ outLen κ` against
the `2`-query environment `roMismatchEnv q₀` separating `gROReaderProto` from `indepROFunc`. -/
theorem gRO_advantage_reader_indepRO_eq (outLen : ℕ → ℕ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (gRO outLen) gROReaderProto (indepROFunc outLen).toGlobalProtocol
      (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z =
      1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  rw [gAdvantage, eval_gExec_gROReader_dummy, eval_gExec_indepRO_any,
    advantage_pure_true_uniform_diag]

/-- Universe-polymorphic `{Resource : Type*}` non-programmability separation for `gRO` vs.
`indepROFunc`: refutes any `Game.IndistinguishableWithin` bound strictly below
`1 - (2⁻¹) ^ outLen κ` whenever `Within` admits the single witness `⟨∅, roMismatchEnv q₀, z⟩`. -/
theorem not_gIndistinguishableWithin_gROReader_indepRO {Resource : Type*}
    {Within : ℕ → Resource → GlobalTest 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)) → Prop}
    (outLen : ℕ → ℕ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (z : List Bool)
    (hWithin : Within κ r ⟨∅, roMismatchEnv q₀, z⟩)
    (hε : ε κ r < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame (gRO outLen) gROReaderProto)
      (gGame (gRO outLen) (indepROFunc outLen).toGlobalProtocol S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, roMismatchEnv q₀, z⟩ hWithin ?_
  simpa only [show Game.advantage
      (gDummyGame (gRO outLen) gROReaderProto ⟨∅, roMismatchEnv q₀, z⟩ κ)
      (gGame (gRO outLen) (indepROFunc outLen).toGlobalProtocol S
        ⟨∅, roMismatchEnv q₀, z⟩ κ) =
      gAdvantage (gRO outLen) gROReaderProto (indepROFunc outLen).toGlobalProtocol
        (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z from rfl,
    gRO_advantage_reader_indepRO_eq] using hε

/-- Concrete `GRealizesWithin` non-programmability separation for `gROReaderProto` vs.
`indepROFunc` against shared `gRO` below `1 - (2⁻¹) ^ outLen κ` at `pA = 1`, `pZ = 2`. -/
theorem not_gRealizesWithin_gROReader_indepRO (outLen : ℕ → ℕ) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hε : ε 1 2 κ < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ GRealizesWithin (gRO outLen) gROReaderProto (indepROFunc outLen) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _ (gDummyAdversary 1 _ _ _) 1
    (gDummyAdversary_polyBounded 1 _ _ _)
  have hle := hadv ∅ (roMismatchEnv []) 2 (fun κ' z' => by
    rw [Polynomial.eval_ofNat]
    exact roMismatchEnv_withinCalls [] κ' ∅ z') κ []
  rw [gRO_advantage_reader_indepRO_eq] at hle
  exact not_lt_of_ge hle hε

/-- Query minimality (`q = 1`) for `flipROProto`: every `1`-query environment gets exact advantage
`0` against `gDummyAdversary` for any corruption set `C : Finset (Fin 1)`, since bit complement
preserves `BitString.uniformList`. -/
theorem gRO_advantage_reader_flipRO_within_one_eq_zero (outLen : ℕ → ℕ)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (gRO outLen) gROReaderProto flipROProto
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gExec_gROReader_within_one_eq_zero outLen flipROProto κ C PUnit.unit rfl rfl
    (fun x => ?_) Z z hZ
  have hbij : Function.Bijective (List.map Bool.not) :=
    Function.Involutive.bijective fun l => by simp [List.map_map, Function.comp_def]
  have hlen (l : List Bool) : (l.map Bool.not).length = l.length := by simp
  have hmap :
      (BitString.uniformList (outLen κ)).map (some ∘ List.map Bool.not) =
        (BitString.uniformList (outLen κ)).map some := by
    rw [← PMF.map_comp, BitString.uniformList_map_of_bijective _ hbij hlen]
  dsimp only [Machine.comp, shareRight, flipROProto, gRO, execSpec, protocolSpec,
    partySpec, netSpec, OracleSpec.sum]
  simp only [StateT.run, StateT.lift,
    Machine.runFrom_map, Machine.runFrom_query, bind_pure_comp, Functor.map_map,
    Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_memoize, memoize_nil_pmf,
    BitString.eval_uniformBits, PMF.map_comp, Function.comp_def, Equiv.prodAssoc_apply]
  exact hmap

/-- Helper: flipping every bit of a nonempty `List Bool` never fixes the list. -/
private theorem list_map_not_ne_self {v : List Bool} (hv : 1 ≤ v.length) :
    v.map Bool.not ≠ v := by
  cases v with
  | nil => simp at hv
  | cons b bs =>
    intro h
    have hb := (List.cons.inj h).1
    cases b <;> cases hb

private theorem eval_gExec_flipRO_any {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ)
    (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (z : List Bool) :
    (GlobalExec (gRO outLen) flipROProto S ∅ (roMismatchEnv q₀) κ z).eval = PMF.pure false := by
  let M := gExecMachine (gRO outLen) flipROProto S κ ∅
  have hinit : M.init.eval = (S κ ∅).init.eval.bind fun sS => PMF.pure ((sS, PUnit.unit), []) :=
  by
    dsimp only [M, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary, gRO,
      flipROProto]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  have hbody (sS : (S κ ∅).State) :
      (Machine.closeEval (M.runFrom (roMismatchEnv q₀ κ z) ((sS, ()), []))).map Prod.fst =
        PMF.pure false := by
    dsimp only [roMismatchEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have hq1 :
        (M.handle (Sum.inl (Sum.inl ((0 : Fin 1), q₀)))).run ((sS, ()), []) =
          (fun a => (some (a.1.map Bool.not), ((sS, ()), a.2))) <$>
            ProbOracleComp.sample
              ((memoize (fun _ => BitString.uniformBits (outLen κ)) q₀).run []) := by
      dsimp only [M, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
        flipROProto, gRO]
      simp only [StateT.run, StateT.lift, Finset.notMem_empty, ↓reduceIte, Machine.runFrom_map,
        Machine.runFrom_query, bind_pure_comp, Functor.map_map, Equiv.prodAssoc, Equiv.coe_fn_mk]
      rfl
    erw [hq1, bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample,
      ProbComp.eval_memoize, memoize_nil_pmf, BitString.eval_uniformBits]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_const (BitString.uniformList (outLen κ)) (PMF.pure false)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    have hvlen : 1 ≤ v.length := (BitString.length_of_mem_support_uniformList hv).symm ▸ hlen
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have hhit : ([(q₀, v)] : List (List Bool × List Bool)).lookup q₀ = some v := by
      simp [List.lookup]
    have hq2 : (M.handle (Sum.inr q₀)).run ((sS, ()), [(q₀, v)]) =
        pure (v, ((sS, ()), [(q₀, v)])) := by
      dsimp only [M, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
        flipROProto, gRO]
      simp only [StateT.run, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
        bind_pure_comp, Functor.map_map, Equiv.prodAssoc, Equiv.coe_fn_mk,
        memoize_of_some _ _ _ _ hhit, ProbOracleComp.sample_pure, map_pure]
      rfl
    erw [hq2, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [list_map_not_ne_self hvlen]
  rw [GlobalExec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind _ = _
  erw [hinit, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun sS _ => ?_).trans
    (PMF.bind_const _ _)
  erw [PMF.pure_bind]
  exact hbody sS

/-- **Exact-`1` deviating-protocol separation (`q = 2`):** whenever `1 ≤ outLen κ`, `roMismatchEnv`
achieves exact advantage `1` separating `(gROReaderProto, gDummyAdversary)` from `(flipROProto, S)`
for every (unbounded) simulator `S`. -/
theorem gRO_advantage_reader_flipRO_eq_one {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ)
    (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (z : List Bool) :
    gAdvantage (gRO outLen) gROReaderProto flipROProto
      (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z = 1 := by
  rw [gAdvantage, eval_gExec_gROReader_dummy, eval_gExec_flipRO_any hlen]
  simp [Game.advantage, Game.succProbability]

/-- Universe-polymorphic `{Resource : Type*}` refutation of any `Game.IndistinguishableWithin`
bound `< 1` between `gROReaderProto` and `flipROProto` whenever `1 ≤ outLen κ` and `Within`
admits the single witness `⟨∅, roMismatchEnv q₀, z⟩`. -/
theorem not_gIndistinguishableWithin_gROReader_flipRO {Resource : Type*}
    {Within : ℕ → Resource → GlobalTest 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)) → Prop}
    {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    {ε : ℕ → Resource → ℝ≥0} (r : Resource) (z : List Bool)
    (hWithin : Within κ r ⟨∅, roMismatchEnv q₀, z⟩) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame (gRO outLen) gROReaderProto)
      (gGame (gRO outLen) flipROProto S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, roMismatchEnv q₀, z⟩ hWithin ?_
  simpa only [show Game.advantage
      (gDummyGame (gRO outLen) gROReaderProto ⟨∅, roMismatchEnv q₀, z⟩ κ)
      (gGame (gRO outLen) flipROProto S ⟨∅, roMismatchEnv q₀, z⟩ κ) =
      gAdvantage (gRO outLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z from rfl,
    gRO_advantage_reader_flipRO_eq_one hlen] using hε

/-- Query minimality (`q = 1`) for memoized `gRO` vs. stateless `uncachedROSetup`: every `1`-query
program (`ProbOracleComp.IsQueryBounded D 1`, allowing arbitrary private coins) has exact
advantage `0` between `gRO` and `uncachedROSetup`. -/
theorem gRO_advantage_uncached_within_one_eq_zero (outLen : ℕ → ℕ) (κ : ℕ)
    (D : ProbOracleComp (netSpec (List Bool) (List Bool)) Bool)
    (hD : ProbOracleComp.IsQueryBounded D 1) :
    Game.advantage ((gRO outLen κ).run D).eval ((uncachedROSetup outLen κ).run D).eval = 0 := by
  have hEq := eval_run_eq_of_probQueryBounded_one (gRO outLen κ) (uncachedROSetup outLen κ)
    [] () rfl rfl (fun q => ?_) D hD
  · rw [hEq, Game.advantage_self]
  · simp only [gRO, uncachedROSetup, StateT.run, Machine.closeEval_map,
      Machine.closeEval_sample, ProbComp.eval_memoize, memoize_nil_pmf, BitString.eval_uniformBits,
      PMF.map_comp, Function.comp_def]

/-- Exact fresh-miss vs. cache-hit advantage (`1 - (2⁻¹) ^ outLen κ`) separating memoized `gRO`
from stateless `uncachedROSetup` in `2` queries (`sameKeyCheckProg q₀`). -/
theorem gRO_advantage_uncached_twoQueries_eq (outLen : ℕ → ℕ) (q₀ : List Bool) (κ : ℕ) :
    Game.advantage ((gRO outLen κ).run (sameKeyCheckProg q₀)).eval
        ((uncachedROSetup outLen κ).run (sameKeyCheckProg q₀)).eval =
      1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  have hRO : ((gRO outLen κ).run (sameKeyCheckProg q₀)).eval = PMF.pure true := by
    rw [Machine.eval_run_eq_bind_closeEval]
    have hinit : ((gRO outLen κ).init).eval = PMF.pure [] := rfl
    erw [hinit, PMF.pure_bind]
    rw [sameKeyCheckProg,
      gRO_runFrom_query_bind_query outLen κ q₀ [] (fun v₁ v₂ => pure (decide (v₁ = v₂)))]
    simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, gRO, StateT.run,
      Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, decide_true,
      PMF.map_bind, PMF.pure_map, PMF.bind_const]
  have hUncached :
      ((uncachedROSetup outLen κ).run (sameKeyCheckProg q₀)).eval =
        (BitString.uniformList (outLen κ)).bind fun r₁ =>
          (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
    rw [Machine.eval_run_eq_bind_closeEval]
    simp only [uncachedROSetup, sameKeyCheckProg, ProbComp.eval_pure, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
      Machine.closeEval_pure, BitString.eval_uniformBits, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    rfl
  rw [hRO, hUncached, advantage_pure_true_uniform_diag]

/-- Universe-polymorphic `{Resource : Type*}` refutation of any `Game.IndistinguishableWithin`
bound `< 1 - (2⁻¹) ^ outLen κ` between memoized `gRO` and stateless `uncachedROSetup` whenever
`Within` admits `fun _ _ => sameKeyCheckProg q₀`. -/
theorem not_indistinguishableWithin_gRO_uncached {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) → Prop}
    (outLen : ℕ → ℕ) (q₀ : List Bool)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hWithin : Within κ r (fun _ _ => sameKeyCheckProg q₀))
    (hε : ε κ r < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
        ((gRO outLen k).run (D k [])).eval)
      (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
        ((uncachedROSetup outLen k).run (D k [])).eval)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r (fun _ _ => sameKeyCheckProg q₀) hWithin ?_
  simpa only [gRO_advantage_uncached_twoQueries_eq] using hε

end Cslib.Crypto.Protocols.UC

end
