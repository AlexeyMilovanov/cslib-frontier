/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tests for Stuttering Simulation, Node Reindexing, and Concrete Step Budgets (`UC.TypedPush`)

Concrete witness suite exercising `Cslib.Crypto.Protocols.UC.TypedPush.Simulation` and
`Cslib.Crypto.Protocols.UC.TypedPush.Concrete`:

* **Stuttering `k = 2` burst simulation across distinct node types**: `directRelaySys` (1-hop node
  over `Unit`) vs. `bufferedRelaySys` (2-hop relay over `Bool`), proving a `BurstSim` with factor
  `k = 2`, fuel-3 halting vs. divergence separation (`run bufferedRelaySys aux 3 ≠ run
  directRelaySys aux 3`), and concrete `eval_run_burst_le` probability-1 transfer at `fuel = 6`.
* **Node reindexing & signature congruence**: `reindexSystem` along `boolSwapEquiv : Bool ≃ Bool`
  on `bufferedRelaySys`, verifying `run_congr_sig` (via `reindexDest_toEnv_heq` and
  `reindexDest_toNode_heq`) and end-to-end `eval_exec_reindexSystem` invariance on
  `bufferedRelaySys`.
* **Concrete step-budget security, sharpness, and pull-to-push transfers (`TypedPush.Concrete`)**:
  exercises all `13` public declarations in `TypedPush/Concrete.lean` — two-fuel truncation,
  `reindexSystem` zero-error invariance, factor-`1` burst equivalence (`bufferedRelaySys` vs.
  `bufferedRelaySwapped`), parameterized `k`-burst (`k ≥ 3`) sub-`k` advantage-`1` sharpness,
  exact `m / (d + 1)` non-halting tail sharpness at `1 / 2 < 1` (`1 / 4` and `3 / 4` refutations),
  and `ucTypedPushGame` pull-to-push transfers (`echoProto` / `altEchoProto` / `constProto`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCTypedPushSimulation

open Cslib
open Cslib.Probability
open Cslib.Crypto.Protocols.UC.TypedPush

private instance : FinEnum Bool :=
  FinEnum.ofList [false, true] (by rintro (_ | _) <;> decide)

/-! ### Direct vs. 2-hop buffered relay systems -/

private abbrev relayPortSig : PortSig :=
  ⟨Unit, fun _ => Bool, Unit, fun _ => Bool⟩

private def relayEnv : EnvComponent relayPortSig :=
  EnvComponent.stateless fun
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false

private def relayNodeComp : PushComponent relayPortSig :=
  PushComponent.stateless fun ⟨(), b⟩ => .emit () b

private def directRelaySys : TypedSystem relayPortSig (fun _ : Unit => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode () ()
      fromNode := fun _ _ => .toEnv () }

private def bufferedRelaySys : TypedSystem relayPortSig (fun _ : Bool => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode false ()
      fromNode := fun i _ => if i then .toEnv () else .toNode true () }

private def relayInitState₁ : SystemState directRelaySys :=
  ⟨(), fun _ => ()⟩

private def relayInitState₂ : SystemState bufferedRelaySys :=
  ⟨(), fun _ => ()⟩

private theorem relayInitState₁_pure :
    (initSystem directRelaySys).eval = PMF.pure relayInitState₁ :=
  eval_initSystem_of_pure directRelaySys relayInitState₁ rfl (fun _ => rfl)

private theorem relayInitState₂_pure :
    (initSystem bufferedRelaySys).eval = PMF.pure relayInitState₂ :=
  eval_initSystem_of_pure bufferedRelaySys relayInitState₂ rfl (fun _ => rfl)

private theorem directRelay_run3 (aux : List Bool) :
    (run directRelaySys aux 3).eval = PMF.pure (some true) := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init directRelaySys aux 3 relayInitState₁ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure directRelaySys 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure directRelaySys 1 rfl rfl (Finset.notMem_empty ()) (by rfl),
    runFrom_succ_env_of_pure directRelaySys 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem bufferedRelay_run3 (aux : List Bool) :
    (run bufferedRelaySys aux 3).eval = PMF.pure none := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init bufferedRelaySys aux 3 relayInitState₂ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 1 rfl rfl (Finset.notMem_empty false) (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 0 rfl rfl (Finset.notMem_empty true) (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem bufferedRelay_run4 (aux : List Bool) :
    (run bufferedRelaySys aux 4).eval = PMF.pure (some true) := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init bufferedRelaySys aux 4 relayInitState₂ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 3 rfl rfl (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 2 rfl rfl (Finset.notMem_empty false) (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 1 rfl rfl (Finset.notMem_empty true) (by rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-! ### Stuttering `k = 2` `BurstSim` witnessing `directRelaySys` vs. `bufferedRelaySys` -/

private def relayBurstRel (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys) : Prop :=
  (x₁.1.output = none ∧ x₂.1.output = none ∧ x₁.1.halted = ∅ ∧ x₂.1.halted = ∅ ∧
    ((∃ d, x₁.1.token = .env d ∧ x₂.1.token = .env d) ∨
      (∃ b, x₁.1.token = .node () ⟨(), b⟩ ∧ x₂.1.token = .node false ⟨(), b⟩))) ∨
  (∃ c, x₁.1.output = some c ∧ x₂.1.output = some c)

private theorem relayBurst_envStep (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys)
    (d : EnvDelivery relayPortSig)
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hh₁ : x₁.1.halted = ∅) (hh₂ : x₂.1.halted = ∅)
    (ht₁ : x₁.1.token = .env d) (ht₂ : x₂.1.token = .env d) :
    BurstStepMatch 2 relayBurstRel x₁ x₂ := by
  let out : EnvOutcome relayPortSig :=
    match d with
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false
  let y₁ : SysCfg directRelaySys :=
    (x₁.1.stepEnv directRelaySys.wiring out, { x₁.2 with env := () })
  let y₂ : SysCfg bufferedRelaySys :=
    (x₂.1.stepEnv bufferedRelaySys.wiring out, { x₂.2 with env := () })
  refine BurstSim.step_of_eq (k := 2) (by decide) relayBurstRel (PMF.pure (y₁, y₂))
    (fun y hy => ?_) ?_ ?_
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    cases d with
    | start aux =>
      exact Or.inl ⟨ho₁, ho₂, hh₁, hh₂, Or.inr ⟨true, rfl, rfl⟩⟩
    | deliver msg =>
      rcases msg with ⟨⟨⟩, b⟩
      exact Or.inr ⟨b, rfl, rfl⟩
    | resume =>
      exact Or.inr ⟨false, rfl, rfl⟩
  · rw [PMF.pure_map, step_env directRelaySys ho₁ ht₁, ProbComp.eval_bind]
    cases d <;>
      simp only [directRelaySys, relayEnv, EnvComponent.stateless, EnvComponent.ofPure,
        ProbComp.eval_pure, PMF.pure_bind] <;> rfl
  · rw [PMF.pure_map, step_env bufferedRelaySys ho₂ ht₂, ProbComp.eval_bind]
    cases d <;>
      simp only [bufferedRelaySys, relayEnv, EnvComponent.stateless, EnvComponent.ofPure,
        ProbComp.eval_pure, PMF.pure_bind] <;> rfl

private theorem relayBurst_hopStep (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys)
    (b : Bool)
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hh₁ : x₁.1.halted = ∅) (hh₂ : x₂.1.halted = ∅)
    (ht₁ : x₁.1.token = .node () ⟨(), b⟩) (ht₂ : x₂.1.token = .node false ⟨(), b⟩) :
    BurstStepMatch 2 relayBurstRel x₁ x₂ := by
  let y₁ : SysCfg directRelaySys :=
    (x₁.1.stepNode directRelaySys.wiring () (.emit () b), x₁.2.updateNode () ())
  let mid : SysCfg bufferedRelaySys :=
    (x₂.1.stepNode bufferedRelaySys.wiring false (.emit () b), x₂.2.updateNode false ())
  let y₂ : SysCfg bufferedRelaySys :=
    (mid.1.stepNode bufferedRelaySys.wiring true (.emit () b), mid.2.updateNode true ())
  have hmidOut : mid.1.output = none := ho₂
  have hmidHalted : true ∉ mid.1.halted := by simp only [mid, SchedulerState.stepNode_emit, hh₂,
    Finset.notMem_empty, not_false_eq_true]
  have hmidTok : mid.1.token = .node true ⟨(), b⟩ := rfl
  have hfnot : false ∉ x₂.1.halted := by simp only [hh₂, Finset.notMem_empty, not_false_eq_true]
  have hunot : () ∉ x₁.1.halted := by simp only [hh₁, Finset.notMem_empty, not_false_eq_true]
  refine ⟨PMF.pure (y₁, y₂), fun y hy => ?_, ?_, ?_, ?_⟩
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact Or.inl ⟨ho₁, hmidOut, hh₁, hh₂, Or.inl ⟨.deliver ⟨(), b⟩, rfl, rfl⟩⟩
  · rw [PMF.pure_map, step_node_of_not_mem_halted directRelaySys ho₁ ht₁ hunot,
      ProbComp.eval_bind]
    simp only [directRelaySys, relayNodeComp, PushComponent.stateless, PushComponent.ofPure,
      ProbComp.eval_pure, PMF.pure_bind]
    rfl
  · intro m hm c
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [PMF.pure_map, PMF.pure_bind]
    have hrun : runFrom bufferedRelaySys (m' + 2) x₂.1 x₂.2 =
        runFrom bufferedRelaySys m' y₂.1 y₂.2 := by
      rw [runFrom_succ_node_of_pure bufferedRelaySys (m' + 1) ho₂ ht₂ hfnot (s' := ()) (by rfl),
        runFrom_succ_node_of_pure bufferedRelaySys m' hmidOut hmidTok hmidHalted (s' := ())
          (by rfl)]
    rw [hrun, show m' + 2 - 2 = m' by omega]
  · intro m hm c
    rw [PMF.pure_map, PMF.pure_bind]
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hrun1 : runFrom bufferedRelaySys 1 x₂.1 x₂.2 = pure mid := by
          rw [runFrom_succ_node_of_pure bufferedRelaySys 0 ho₂ ht₂ hfnot (s' := ()) (by rfl),
            runFrom_zero]
        rw [hrun1, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, hmidOut]
        simp only [reduceCtorEq, ↓reduceIte, zero_le]
      | succ m'' =>
        have hrun : runFrom bufferedRelaySys (m'' + 2) x₂.1 x₂.2 =
            runFrom bufferedRelaySys m'' y₂.1 y₂.2 := by
          rw [runFrom_succ_node_of_pure bufferedRelaySys (m'' + 1) ho₂ ht₂ hfnot (s' := ())
              (by rfl),
            runFrom_succ_node_of_pure bufferedRelaySys m'' hmidOut hmidTok hmidHalted (s' := ())
              (by rfl)]
        rw [hrun, show m'' + 1 + 1 - 1 = m'' + 1 by omega]
        exact eval_runFrom_some_mono bufferedRelaySys (Nat.le_succ m'') y₂.1 y₂.2 c

private def relayBurstSim : BurstSim directRelaySys bufferedRelaySys 2 where
  Rel := relayBurstRel
  output_eq h := by
    rcases h with ⟨ho₁, ho₂, _⟩ | ⟨c, hc₁, hc₂⟩
    · exact ho₁.trans ho₂.symm
    · exact hc₁.trans hc₂.symm
  step_match {x₁ x₂} h hNone := by
    rcases h with ⟨ho₁, ho₂, hh₁, hh₂, ⟨d, ht₁, ht₂⟩ | ⟨b, ht₁, ht₂⟩⟩ | ⟨c, hc₁, _⟩
    · exact relayBurst_envStep x₁ x₂ d ho₁ ho₂ hh₁ hh₂ ht₁ ht₂
    · exact relayBurst_hopStep x₁ x₂ b ho₁ ho₂ hh₁ hh₂ ht₁ ht₂
    · cases hNone.symm.trans hc₁

private theorem relayBurst_distribution_and_separation (aux : List Bool) :
    (run bufferedRelaySys aux 3).eval ≠ (run directRelaySys aux 3).eval ∧
      (run bufferedRelaySys aux 6).eval (some true) = 1 ∧
      (exec bufferedRelaySys aux 4).eval = PMF.pure true := by
  have hInit : ∃ μ₀ : PMF (SystemState directRelaySys × SystemState bufferedRelaySys),
      (∀ st ∈ μ₀.support, relayBurstSim.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem directRelaySys).eval ∧
      μ₀.map Prod.snd = (initSystem bufferedRelaySys).eval := by
    refine ⟨PMF.pure (relayInitState₁, relayInitState₂), fun st hst => ?_, ?_, ?_⟩
    · rw [PMF.mem_support_pure_iff] at hst
      subst hst
      exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl ⟨.start aux, rfl, rfl⟩⟩
    · rw [PMF.pure_map, relayInitState₁_pure]
    · rw [PMF.pure_map, relayInitState₂_pure]
  have hle : (run directRelaySys aux 3).eval (some true) ≤
      (run bufferedRelaySys aux 6).eval (some true) :=
    (eval_run_burst_le relayBurstSim aux hInit).1 3 true
  simp only [directRelay_run3, PMF.pure_apply, ↓reduceIte] at hle
  have hRun6 : (run bufferedRelaySys aux 6).eval (some true) = 1 :=
    le_antisymm (PMF.coe_le_one _ _) hle
  have hSep : (run bufferedRelaySys aux 3).eval ≠ (run directRelaySys aux 3).eval := by
    rw [bufferedRelay_run3, directRelay_run3]
    intro heq
    have h := congrArg (fun p : PMF (Option Bool) => p none) heq
    simp only [PMF.pure_apply, ↓reduceIte, reduceCtorEq] at h
    exact one_ne_zero h
  have hExec4 : (exec bufferedRelaySys aux 4).eval = PMF.pure true := by
    rw [eval_exec, bufferedRelay_run4, PMF.pure_map]
    rfl
  exact ⟨hSep, hRun6, hExec4⟩

/-! ### `reindexSystem` and `congr_sig` tests -/

private def boolSwapEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def bufferedRelaySwapped : TypedSystem relayPortSig (fun _ : Bool => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode true ()
      fromNode := fun i _ => if i then .toNode false () else .toEnv () }

private theorem bufferedRelay_congr_sig (aux : List Bool) (fuel : ℕ) :
    (exec (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel).eval =
        (exec bufferedRelaySwapped aux fuel).eval ∧
      (exec bufferedRelaySys aux fuel).eval = (exec bufferedRelaySwapped aux fuel).eval := by
  have hrun :
      run (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel =
        run bufferedRelaySwapped aux fuel := by
    refine run_congr_sig (rfl : (fun _ : Bool => relayPortSig) = fun _ : Bool => relayPortSig)
      (reindexSystem boolSwapEquiv bufferedRelaySys) bufferedRelaySwapped rfl
      (fun _ => HEq.rfl) (fun q => ?_) (fun i p₁ p₂ _ => ?_) aux fuel
    · cases q
      dsimp [reindexSystem, reindexWiring, bufferedRelaySys, bufferedRelaySwapped, boolSwapEquiv]
      exact reindexDest_toNode_heq boolSwapEquiv rfl rfl HEq.rfl
    · cases i <;> cases p₁ <;> cases p₂ <;>
        dsimp [reindexSystem, reindexWiring, bufferedRelaySys, bufferedRelaySwapped, boolSwapEquiv]
      · exact reindexDest_toEnv_heq boolSwapEquiv rfl
      · exact reindexDest_toNode_heq boolSwapEquiv rfl rfl HEq.rfl
  have hexec : (exec (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel).eval =
      (exec bufferedRelaySwapped aux fuel).eval := by
    rw [eval_exec, eval_exec, hrun]
  exact ⟨hexec, (eval_exec_reindexSystem boolSwapEquiv bufferedRelaySys aux fuel).symm.trans hexec⟩

/-! ### Concrete step-budget security, sharpness, and pull-to-push transfers (`#11047`) -/

section ConcreteTypedPushTests

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev burstEnvSig : PortSig where
  InPort := Unit
  inMsg _ := Unit
  OutPort := Unit
  outMsg _ := Unit

private abbrev burstNodeSig : PortSig where
  InPort := Unit
  inMsg _ := Unit
  OutPort := Bool
  outMsg _ := Unit

private abbrev burstWiring : Wiring burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  fromEnv _ := .toNode 0 ()
  fromNode _ b := if b then .toEnv () else .toNode 0 ()

private abbrev burstFastSystem : TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env := EnvComponent.stateless fun _ => .decide true
  comp _ := PushComponent.stateless fun _ => .emit true ()
  wiring := burstWiring

private abbrev burstSlowSystem (k : ℕ) :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env := EnvComponent.stateless fun
    | .start _ => .emit () ()
    | .deliver _ => .decide true
    | .resume => .decide true
  comp _ :=
    { State := ℕ
      init := pure 0
      handle := fun _ c =>
        if c + 3 < k then pure (.emit false (), c + 1) else pure (.emit true (), c) }
  wiring := burstWiring

private theorem runFrom_burstSlow_node {k : ℕ} :
    ∀ (r m : ℕ) (ts : SchedulerState burstEnvSig (fun _ : Fin 1 => burstNodeSig))
      (st : SystemState (burstSlowSystem k)) (c : ℕ),
      ts.output = none → ts.token = .node 0 ⟨(), ()⟩ → (0 : Fin 1) ∉ ts.halted →
      c + r + 3 = k → st.node 0 = c →
      ((runFrom (burstSlowSystem k) m ts st).eval.map (·.1.output)) =
        PMF.pure (if r + 2 ≤ m then some true else none) := by
  intro r
  induction r with
  | zero =>
    intro m ts st c ho ht hh hsum hc
    rcases m with _ | m
    · simp [ho]
    · have hnot : ¬ c + 3 < k := by omega
      have hstep : ((burstSlowSystem k).comp 0).handle ⟨(), ()⟩ (st.node 0) =
          pure (.emit true (), st.node 0) := by
        simp only [burstSlowSystem, hc, hnot, ↓reduceIte]
      rw [runFrom_succ_node_of_pure (burstSlowSystem k) m ho ht hh hstep]
      rcases m with _ | m
      · rw [runFrom_zero]
        simp [SchedulerState.stepNode_emit, ho]
      · have hstepE : (burstSlowSystem k).env.handle (.deliver ⟨(), ()⟩) () =
            pure (.decide true, ()) := rfl
        rw [runFrom_succ_env_of_pure (burstSlowSystem k) m
          (by simp [SchedulerState.stepNode_emit, ho]) (by rfl) hstepE,
          runFrom_of_output_isSome (burstSlowSystem k) m (by simp [SchedulerState.stepEnv_decide])]
        simp [SchedulerState.stepEnv_decide]
  | succ r ih =>
    intro m ts st c ho ht hh hsum hc
    rcases m with _ | m
    · simp [ho]
    · have hlt : c + 3 < k := by omega
      have hstep : ((burstSlowSystem k).comp 0).handle ⟨(), ()⟩ (st.node 0) =
          pure (.emit false (), c + 1) := by
        simp only [burstSlowSystem, hc, hlt, ↓reduceIte]
      rw [runFrom_succ_node_of_pure (burstSlowSystem k) m ho ht hh hstep,
        ih m _ _ (c + 1) (by simp [SchedulerState.stepNode_emit, ho]) (by rfl)
          (by simp [SchedulerState.stepNode_emit, hh]) (by omega)
          (by simp [SystemState.updateNode])]
      simp only [show (r + 2 ≤ m) ↔ (r + 1 + 2 ≤ m + 1) by omega]

private theorem runFrom_burstSlow_start {k m : ℕ} (hk : 3 ≤ k) (aux : List Bool)
    (ts : SchedulerState burstEnvSig (fun _ : Fin 1 => burstNodeSig))
    (ho : ts.output = none) (ht : ts.token = .env (.start aux)) (hh : (0 : Fin 1) ∉ ts.halted)
    (st : SystemState (burstSlowSystem k)) (hc : st.node 0 = 0) :
    ((runFrom (burstSlowSystem k) m ts st).eval.map (·.1.output)) =
      PMF.pure (if k ≤ m then some true else none) := by
  rcases m with _ | m
  · have hnot : ¬ k ≤ 0 := by omega
    simp [ho, hnot]
  · have hstepE : (burstSlowSystem k).env.handle (.start aux) st.env =
        pure (.emit () (), st.env) := rfl
    rw [runFrom_succ_env_of_pure (burstSlowSystem k) m ho ht hstepE]
    simpa only [show (k - 3 + 2 ≤ m) ↔ (k ≤ m + 1) by omega] using
      runFrom_burstSlow_node (k - 3) m _ _ 0 (by simp [SchedulerState.stepEnv_emit, ho]) rfl
        (by simp [SchedulerState.stepEnv_emit, hh]) (by omega) hc

private theorem eval_run_burstFast (aux : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    (run burstFastSystem aux n).eval = PMF.pure (some true) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hinit : (initSystem burstFastSystem).eval = PMF.pure ⟨(), fun _ => ()⟩ :=
    eval_initSystem_of_pure burstFastSystem ⟨(), fun _ => ()⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  have hstep : burstFastSystem.env.handle (.start aux) () = pure (.decide true, ()) := rfl
  rw [runFrom_succ_env_of_pure burstFastSystem n' rfl rfl hstep,
    runFrom_of_output_isSome burstFastSystem n' (by simp [SchedulerState.stepEnv_decide])]
  simp [SchedulerState.stepEnv_decide]

private theorem eval_run_burstSlow {k m : ℕ} (hk : 3 ≤ k) (aux : List Bool) :
    (run (burstSlowSystem k) aux m).eval = PMF.pure (if k ≤ m then some true else none) := by
  have hinit : (initSystem (burstSlowSystem k)).eval = PMF.pure ⟨(), fun _ => 0⟩ :=
    eval_initSystem_of_pure (burstSlowSystem k) ⟨(), fun _ => 0⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  exact runFrom_burstSlow_start hk aux (SchedulerState.initial aux) rfl rfl
    (Finset.notMem_empty _) _ rfl

private def BurstFastSlowRel (k : ℕ)
    (x₁ : SysCfg burstFastSystem) (x₂ : SysCfg (burstSlowSystem k)) : Prop :=
  (x₁.1.output = none ∧ x₂.1.output = none ∧
    (∃ d, x₁.1.token = .env d) ∧ (∃ aux, x₂.1.token = .env (.start aux)) ∧
    (0 : Fin 1) ∉ x₂.1.halted ∧ x₂.2.node 0 = 0) ∨
    (x₁.1.output = some true ∧ x₂.1.output = some true)

private theorem burstFastSlow_step_match {k : ℕ} (hk : 3 ≤ k) :
    ∀ {x₁ : SysCfg burstFastSystem} {x₂ : SysCfg (burstSlowSystem k)},
      BurstFastSlowRel k x₁ x₂ → x₁.1.output = none →
      BurstStepMatch k (BurstFastSlowRel k) x₁ x₂ := by
  rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩
    (⟨ho1, ho2, ⟨d, ht1⟩, ⟨aux, ht2⟩, hh2, hc2⟩ | ⟨ho1, _⟩) hnone
  · have hst1 : step burstFastSystem ts₁ st₁ =
        pure (ts₁.stepEnv burstWiring (.decide true), st₁) := by
      rw [step_env burstFastSystem ho1 ht1 st₁]
      have hhd : burstFastSystem.env.handle d st₁.env = pure (.decide true, st₁.env) := rfl
      rw [hhd, pure_bind]
    let x₁' : SysCfg burstFastSystem := (ts₁.stepEnv burstWiring (.decide true), st₁)
    let x₂' : SysCfg (burstSlowSystem k) := ({ ts₂ with output := some true }, st₂)
    have hx2 (r' : ℕ) : ((runFrom (burstSlowSystem k) r' x₂'.1 x₂'.2).eval.map (·.1.output)) =
        PMF.pure (some true) := by
      rw [runFrom_of_output_isSome (burstSlowSystem k) _ (by simp [x₂'])]
      simp [x₂']
    have hts (r' : ℕ) (hge : k ≤ r') :
        ((runFrom (burstSlowSystem k) r' ts₂ st₂).eval.map (·.1.output)) =
          PMF.pure (some true) := by
      rw [runFrom_burstSlow_start hk aux ts₂ ho2 ht2 hh2 st₂ hc2]
      simp [hge]
    refine ⟨PMF.pure (x₁', x₂'), ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [PMF.mem_support_pure_iff] at hy
      subst hy
      exact Or.inr ⟨rfl, rfl⟩
    · simp [hst1, x₁']
    · intro m hm b
      rw [PMF.pure_map]
      dsimp only
      rw [PMF.pure_bind, hx2 (m - k), hts m hm]
    · intro m _ b
      by_cases hmk : m < k
      · rw [runFrom_burstSlow_start hk aux ts₂ ho2 ht2 hh2 st₂ hc2]
        simp [Nat.not_le.mpr hmk, PMF.pure_apply]
      · rw [PMF.pure_map]
        dsimp only
        rw [PMF.pure_bind, hts m (Nat.le_of_not_lt hmk), hx2 (m - 1)]
  · exact absurd (ho1.symm.trans hnone) (by decide)

private def burstFastSlowSim {k : ℕ} (hk : 3 ≤ k) :
    BurstSim burstFastSystem (burstSlowSystem k) k where
  Rel := BurstFastSlowRel k
  output_eq := by rintro x₁ x₂ (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> rw [h1, h2]
  step_match := burstFastSlow_step_match hk

private theorem burstFast_halts_within_one (n : ℕ) (hn : 1 ≤ n) (aux : List Bool) :
    Game.succProbability (typedPushTimeoutGame burstFastSystem aux n) ≤ 0 := by
  rw [Game.succProbability, eval_typedPushTimeoutGame_true, eval_run_burstFast aux hn,
    PMF.pure_apply]
  simp

private def relaySwapTok (t : ActiveToken relayPortSig (fun _ : Bool => relayPortSig)) :
    ActiveToken relayPortSig (fun _ : Bool => relayPortSig) :=
  match t with
  | .env d => .env d
  | .node i inp => .node (!i) inp

private def RelaySwapRel (x₁ : SysCfg bufferedRelaySys) (x₂ : SysCfg bufferedRelaySwapped) : Prop :=
  x₂.1.token = relaySwapTok x₁.1.token ∧
  x₂.1.halted = x₁.1.halted.map boolSwapEquiv.toEmbedding ∧
  x₂.1.output = x₁.1.output

private def relaySwapBurstOne : BurstSim bufferedRelaySys bufferedRelaySwapped 1 where
  Rel := RelaySwapRel
  output_eq h := h.2.2.symm
  step_match := by
    rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩ ⟨htok, hhalt, hout⟩ ho₁
    have ho₂ : ts₂.output = none := hout.trans ho₁
    have hstep : ∃ y₁ y₂, step bufferedRelaySys ts₁ st₁ = pure y₁ ∧
        step bufferedRelaySwapped ts₂ st₂ = pure y₂ ∧ RelaySwapRel y₁ y₂ := by
      cases ht₁ : ts₁.token with
      | env d =>
        have ht₂ : ts₂.token = .env d := by simpa [relaySwapTok, ht₁] using htok
        rw [step_env bufferedRelaySys ho₁ ht₁ st₁, step_env bufferedRelaySwapped ho₂ ht₂ st₂]
        cases d with
        | start aux =>
          refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩
          simp [SchedulerState.stepEnv_emit, ActiveToken.ofDest, relaySwapTok,
            bufferedRelaySys, bufferedRelaySwapped]
        | deliver msg => exact ⟨_, _, rfl, rfl, htok, hhalt, rfl⟩
        | resume => exact ⟨_, _, rfl, rfl, htok, hhalt, rfl⟩
      | node i inp =>
        have ht₂ : ts₂.token = .node (!i) inp := by simpa [relaySwapTok, ht₁] using htok
        have hmem : (!i) ∈ ts₂.halted ↔ i ∈ ts₁.halted := by
          rw [hhalt, Finset.mem_map]
          constructor
          · rintro ⟨j, hj, hji⟩
            have : j = i := by
              have hnot : (!j) = (!i) := hji
              cases i <;> cases j <;> simp_all
            exact this ▸ hj
          · intro hi
            exact ⟨i, hi, rfl⟩
        by_cases hh : i ∈ ts₁.halted
        · rw [step_node_of_mem_halted bufferedRelaySys ho₁ ht₁ hh st₁,
            step_node_of_mem_halted bufferedRelaySwapped ho₂ ht₂ (hmem.mpr hh) st₂]
          exact ⟨_, _, rfl, rfl, rfl, hhalt, hout⟩
        · rw [step_node_of_not_mem_halted bufferedRelaySys ho₁ ht₁ hh st₁,
            step_node_of_not_mem_halted bufferedRelaySwapped ho₂ ht₂ (fun h => hh (hmem.mp h)) st₂]
          cases i <;> refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩ <;>
            simp [SchedulerState.stepNode_emit, ActiveToken.ofDest, relaySwapTok,
              bufferedRelaySys, bufferedRelaySwapped]
    rcases hstep with ⟨y₁, y₂, h1, h2, hy⟩
    refine BurstSim.step_of_eq (le_refl 1) RelaySwapRel (PMF.pure (y₁, y₂)) ?_ ?_ ?_
    · intro p hp
      simp only [PMF.mem_support_pure_iff] at hp
      subst hp
      exact hy
    · simp [h1]
    · simp [h2]

example :
    typedPushGame burstFastSystem [] 1 true = 1 ∧
    typedPushTimeoutGame burstFastSystem [] 1 true = 0 ∧
    Game.advantage (typedPushGame burstFastSystem [] 1)
      (typedPushGame burstFastSystem [] 5) = 0 ∧
    typedPushGame bufferedRelaySys [] 4 true = 1 ∧
    typedPushGame (reindexSystem boolSwapEquiv bufferedRelaySys) [] 4 true = 1 ∧
    Game.advantage (typedPushGame (reindexSystem boolSwapEquiv bufferedRelaySys) [] 4)
      (typedPushGame bufferedRelaySys [] 4) = 0 ∧
    Game.IndistinguishableWithin (typedPushGame bufferedRelaySys)
      (typedPushGame bufferedRelaySwapped) (fun n (_ : Unit) _ => n = 4) (fun _ _ => 0) ∧
    typedPushGame bufferedRelaySwapped [] 4 true = 1 := by
  have hfuel := typedPush_fuel_indistinguishableWithin burstFastSystem (fun n => n + 4)
    (fun _ _ _ _ => by omega) (Within := fun n (_ : Unit) _ => 1 ≤ n) (tail := fun _ _ => 0)
    fun n _ aux hn => burstFast_halts_within_one n hn aux
  have hre := typedPush_reindexSystem_indistinguishableWithin boolSwapEquiv bufferedRelaySys
    (fun n (_ : Unit) _ => n = 4)
  have hinit1 : ∀ aux, ∃ μ₀ : PMF (SystemState bufferedRelaySys × SystemState bufferedRelaySwapped),
      (∀ st ∈ μ₀.support, relaySwapBurstOne.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem bufferedRelaySys).eval ∧
      μ₀.map Prod.snd = (initSystem bufferedRelaySwapped).eval := fun aux => by
    refine ⟨PMF.pure (relayInitState₂, ⟨(), fun _ => ()⟩), ?_, ?_, ?_⟩
    · intro st hst
      simp only [PMF.mem_support_pure_iff] at hst
      subst hst
      exact ⟨rfl, rfl, rfl⟩
    · rw [PMF.pure_map, relayInitState₂_pure]
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure bufferedRelaySwapped ⟨(), fun _ => ()⟩ rfl fun _ => rfl).symm
  have hb1 := typedPush_burstSim_one_indistinguishableWithin
    (Within := fun n (_ : Unit) _ => n = 4) relaySwapBurstOne fun _ _ aux _ => hinit1 aux
  have hbuf : typedPushGame bufferedRelaySys [] 4 true = 1 := by
    rw [eval_typedPushGame_true, bufferedRelay_run4]
    simp
  have hswap : typedPushGame bufferedRelaySwapped [] 4 true = 1 := by
    rw [eval_typedPushGame_true, ← eval_run_burst_eq_of_one relaySwapBurstOne [] 4 (hinit1 []),
      bufferedRelay_run4]
    simp
  refine ⟨?_, ?_, nonpos_iff_eq_zero.mp (hfuel 1 () [] (le_refl 1)), hbuf, ?_,
    nonpos_iff_eq_zero.mp (hre 4 () [] rfl), hb1, hswap⟩
  · rw [eval_typedPushGame_true, eval_run_burstFast [] (le_refl 1)]
    simp
  · rw [eval_typedPushTimeoutGame_true, eval_run_burstFast [] (le_refl 1)]
    simp
  · rw [typedPushGame, eval_exec_reindexSystem]
    exact hbuf

example {k s : ℕ} (hk : 3 ≤ k) (hs : s < k) :
    Game.IndistinguishableWithin (typedPushGame burstFastSystem)
      (fun aux n => typedPushGame (burstSlowSystem k) aux (k * n))
      (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 0) ∧
    typedPushGame (burstSlowSystem 4) [] 4 = PMF.pure true ∧
    typedPushGame (burstSlowSystem 4) [] 3 = PMF.pure false ∧
    ¬ Game.IndistinguishableWithin (typedPushGame burstFastSystem)
        (fun aux n => typedPushGame (burstSlowSystem k) aux (s * n))
        (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 1 / 2) := by
  have hInit : ∀ aux, ∃ μ₀ : PMF (SystemState burstFastSystem × SystemState (burstSlowSystem k)),
      (∀ st ∈ μ₀.support, (burstFastSlowSim hk).Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem burstFastSystem).eval ∧
      μ₀.map Prod.snd = (initSystem (burstSlowSystem k)).eval := fun aux => by
    refine ⟨PMF.pure (⟨(), fun _ => ()⟩, ⟨(), fun _ => 0⟩), ?_, ?_, ?_⟩
    · intro st hst
      simp only [PMF.mem_support_pure_iff] at hst
      subst hst
      exact Or.inl ⟨rfl, rfl, ⟨.start aux, rfl⟩, ⟨aux, rfl⟩, Finset.notMem_empty _, rfl⟩
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure burstFastSystem ⟨(), fun _ => ()⟩ rfl fun _ => rfl).symm
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure (burstSlowSystem k) ⟨(), fun _ => 0⟩ rfl fun _ => rfl).symm
  have hpos := typedPush_burstSim_indistinguishableWithin (burstFastSlowSim hk)
    (fun _ _ aux _ => hInit aux) (Within := fun n (_ : Unit) _ => 1 ≤ n) (tail := fun _ _ => 0)
    fun n _ aux hn => burstFast_halts_within_one n hn aux
  have hnot : ¬ Game.IndistinguishableWithin (typedPushGame burstFastSystem)
      (fun aux n => typedPushGame (burstSlowSystem k) aux (s * n))
      (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 1 / 2) := by
    refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) (le_refl 1) ?_
    have h1 : typedPushGame burstFastSystem [] 1 = PMF.pure true := by
      simp [typedPushGame, eval_exec, eval_run_burstFast [] (le_refl 1)]
    have h2 : typedPushGame (burstSlowSystem k) [] (s * 1) = PMF.pure false := by
      simp [typedPushGame, eval_exec, eval_run_burstSlow (m := s) hk [], Nat.not_le.mpr hs]
    rw [h1, h2, Game.advantage_pure_false, Game.succProbability]
    norm_num
  refine ⟨hpos, ?_, ?_, hnot⟩
  · simp [typedPushGame, eval_exec, eval_run_burstSlow (k := 4) (m := 4) (by omega) []]
  · simp [typedPushGame, eval_exec, eval_run_burstSlow (k := 4) (m := 3) (by omega) []]

private abbrev tailSharpSystem (m d : ℕ) :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env :=
    { State := Unit
      init := pure ()
      handle := fun
        | .start _, () => do
          let r ← ProbComp.unifFin d
          if r.val < m then return (.emit () (), ())
          else return (.decide false, ())
        | _, () => return (.decide true, ()) }
  comp _ := PushComponent.stateless fun _ => .emit true ()
  wiring := burstWiring

private theorem eval_run_tailSharp_succ (m d n : ℕ) (aux : List Bool)
    (f : Bool → PMF (Option Bool))
    (htrue : ((runFrom (tailSharpSystem m d) n
        ((SchedulerState.initial aux).stepEnv burstWiring (.emit () ()))
        ⟨(), fun _ => ()⟩).eval.map (·.1.output)) = f true)
    (hfalse : ((runFrom (tailSharpSystem m d) n
        ((SchedulerState.initial aux).stepEnv burstWiring (.decide false))
        ⟨(), fun _ => ()⟩).eval.map (·.1.output)) = f false) :
    (run (tailSharpSystem m d) aux (n + 1)).eval =
      (ProbComp.unifFin d).eval.bind fun r => f (decide (r.val < m)) := by
  let st₀ : SystemState (tailSharpSystem m d) := ⟨(), fun _ => ()⟩
  have hinit : (initSystem (tailSharpSystem m d)).eval = PMF.pure st₀ :=
    eval_initSystem_of_pure (tailSharpSystem m d) st₀ rfl fun _ => rfl
  have hstart : (tailSharpSystem m d).env.handle (.start aux) () =
      (ProbComp.unifFin d >>= fun r : Fin (d + 1) =>
        if r.val < m then pure (EnvOutcome.emit () (), ()) else pure (.decide false, ())) := rfl
  rw [eval_run, hinit, PMF.pure_bind, runFrom_succ_env (tailSharpSystem m d) n rfl rfl,
    hstart, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  refine congrArg (ProbComp.unifFin d).eval.bind (funext fun r => ?_)
  by_cases hr : r.val < m
  · simp only [hr, ↓reduceIte, decide_true, pure_bind]
    exact htrue
  · simp only [hr, ↓reduceIte, decide_false, pure_bind]
    exact hfalse

private theorem eval_run_tailSharp_one (m d : ℕ) (aux : List Bool) :
    (run (tailSharpSystem m d) aux 1).eval =
      (ProbComp.unifFin d).eval.bind fun r =>
        PMF.pure (if r.val < m then none else some false) := by
  refine (eval_run_tailSharp_succ m d 0 aux
    (fun b => PMF.pure (if b then none else some false)) ?_ ?_).trans ?_
  · simp [runFrom_zero, SchedulerState.stepEnv_emit, SchedulerState.initial]
  · simp [runFrom_zero, SchedulerState.stepEnv_decide]
  · simp

private theorem eval_run_tailSharp_three (m d : ℕ) (aux : List Bool) :
    (run (tailSharpSystem m d) aux 3).eval =
      (ProbComp.unifFin d).eval.bind fun r => PMF.pure (some (decide (r.val < m))) := by
  refine eval_run_tailSharp_succ m d 2 aux (fun b => PMF.pure (some b)) ?_ ?_
  · have hstepN : ((tailSharpSystem m d).comp 0).handle ⟨(), ()⟩ () =
        pure (.emit true (), ()) := rfl
    rw [runFrom_succ_node_of_pure (tailSharpSystem m d) 1
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) rfl
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) hstepN]
    have hstepE : (tailSharpSystem m d).env.handle (.deliver ⟨(), ()⟩) () =
        pure (.decide true, ()) := rfl
    rw [runFrom_succ_env_of_pure (tailSharpSystem m d) 0
      (by simp [SchedulerState.stepNode_emit, SchedulerState.stepEnv_emit,
        SchedulerState.initial]) rfl hstepE, runFrom_zero]
    simp [SchedulerState.stepEnv_decide]
  · rw [runFrom_of_output_isSome (tailSharpSystem m d) 2 (by simp [SchedulerState.stepEnv_decide])]
    simp [SchedulerState.stepEnv_decide]

private theorem unifFin_lt_prob (m d : ℕ) (hm : m ≤ d + 1) :
    ((ProbComp.unifFin d).eval.bind fun r => PMF.pure (decide (r.val < m))) true =
      (((m : ℝ≥0) / (d + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hcard : (Finset.univ.filter fun r : Fin (d + 1) => r.val < m).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right hm]
  rw [ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
    eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one]
  rw [ENNReal.coe_div (by positivity : (d + 1 : ℝ≥0) ≠ 0), ENNReal.coe_natCast,
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, div_eq_mul_inv]

private theorem tailSharp_timeout_and_adv (m d : ℕ) (hm : m ≤ d + 1) (aux : List Bool) :
    typedPushGame (tailSharpSystem m d) aux 1 = PMF.pure false ∧
    Game.succProbability (typedPushTimeoutGame (tailSharpSystem m d) aux 1) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) ∧
    Game.advantage (typedPushGame (tailSharpSystem m d) aux 1)
      (typedPushGame (tailSharpSystem m d) aux 3) = (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
  have h1 : typedPushGame (tailSharpSystem m d) aux 1 = PMF.pure false := by
    rw [typedPushGame, eval_exec, eval_run_tailSharp_one, PMF.map_bind]
    drop_uniform with r
    by_cases hr : r.val < m <;> simp [hr]
  have hto : Game.succProbability (typedPushTimeoutGame (tailSharpSystem m d) aux 1) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
    rw [Game.succProbability, eval_typedPushTimeoutGame_true, eval_run_tailSharp_one]
    have hnone : ((ProbComp.unifFin d).eval.bind fun r =>
          PMF.pure (if r.val < m then none else some false)) none =
        ((ProbComp.unifFin d).eval.bind fun r => PMF.pure (decide (r.val < m))) true := by
      simp only [PMF.bind_apply]
      refine tsum_congr fun r => congrArg _ ?_
      by_cases hr : r.val < m <;> simp [hr]
    rw [hnone, unifFin_lt_prob m d hm, ENNReal.toNNReal_coe]
  have h3 : Game.succProbability (typedPushGame (tailSharpSystem m d) aux 3) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
    rw [Game.succProbability, typedPushGame, eval_exec, eval_run_tailSharp_three, PMF.map_bind]
    simp only [PMF.pure_map, Option.getD_some]
    rw [unifFin_lt_prob m d hm, ENNReal.toNNReal_coe]
  refine ⟨h1, hto, ?_⟩
  rw [h1, Game.advantage_pure_false_left, h3]

example :
    ((1 : ℝ≥0) / 2 < 1) ∧
    Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux _ => typedPushGame (tailSharpSystem 1 1) aux 3)
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) ∧
    Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) ∧
    ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
        (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
        (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 4) ∧
    ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 0))
        (fun aux n => typedPushGame (tailSharpSystem 1 0) aux (3 * n))
        (fun n (_ : Unit) _ => n = 1) (fun _ _ => 3 / 4) := by
  have hTail : Game.SuccWithin (typedPushTimeoutGame (tailSharpSystem 1 1))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) := by
    rintro n _ aux rfl
    rw [(tailSharp_timeout_and_adv 1 1 (by omega) aux).2.1]
    norm_num
  let selfSim : BurstSim (tailSharpSystem 1 1) (tailSharpSystem 1 1) 3 :=
    { Rel := Eq
      output_eq := fun h => h ▸ rfl
      step_match := fun {x₁ x₂} hrel _ => by
        subst hrel
        exact BurstSim.step_of_eq (by omega : 1 ≤ 3) Eq
          ((step (tailSharpSystem 1 1) x₁.1 x₁.2).eval.map fun x => (x, x))
          (fun y hy => by
            simp only [PMF.mem_support_map_iff] at hy
            rcases hy with ⟨z, _, rfl⟩
            rfl)
          ((PMF.map_comp _ _ _).trans (PMF.map_id _))
          ((PMF.map_comp _ _ _).trans (PMF.map_id _)) }
  have hInit : ∀ aux, ∃ μ₀ : PMF (SystemState (tailSharpSystem 1 1) ×
        SystemState (tailSharpSystem 1 1)),
      (∀ st ∈ μ₀.support, selfSim.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (tailSharpSystem 1 1)).eval ∧
      μ₀.map Prod.snd = (initSystem (tailSharpSystem 1 1)).eval := fun aux =>
    ⟨(initSystem (tailSharpSystem 1 1)).eval.map fun s => (s, s),
      fun st hst => by
        simp only [PMF.mem_support_map_iff] at hst
        rcases hst with ⟨s, _, rfl⟩
        rfl,
      (PMF.map_comp _ _ _).trans (PMF.map_id _),
      (PMF.map_comp _ _ _).trans (PMF.map_id _)⟩
  refine ⟨by norm_num,
    typedPush_fuel_indistinguishableWithin (tailSharpSystem 1 1) (fun _ => 3)
      (fun n _ _ hn => by omega) hTail,
    typedPush_burstSim_indistinguishableWithin selfSim (fun _ _ aux _ => hInit aux) hTail, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) rfl ?_
    rw [Nat.mul_one, (tailSharp_timeout_and_adv 1 1 (by omega) []).2.2]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) rfl ?_
    rw [Nat.mul_one, (tailSharp_timeout_and_adv 1 0 (by omega) []).2.2]
    norm_num

private def echoProto : UC.Protocol 1 Bool Bool Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun | .inl (_, x) => return some x | .inr q => return q }

private def altEchoProto : UC.Protocol 1 Bool Bool Bool Bool := fun _ _ =>
  { State := Bool
    init := pure false
    handle := fun | .inl (_, x) => return some x | .inr q => do modify Bool.not; return q }

private def constProto (b : Bool) : UC.Protocol 1 Bool Bool Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun | .inl _ => return some b | .inr _ => return b }

private def pingAdv : UC.ExecAdversary 1 Bool Bool Bool Bool Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q s => (fun _ => (q, s)) <$> ProbOracleComp.query (.inr q) }

private theorem pingAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) : (pingAdv κ C).IsBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure () 1, fun q _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q)))⟩

private def echoProbeEnv : UC.Environment 1 Bool Bool Bool Bool := fun _ _ => do
  let o ← queryParty 0 true
  return o == some true

private theorem echoProbe_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (echoProbeEnv κ z) 1 :=
  ((OracleComp.IsCostBounded.query (cost := fun q => Sum.elim (fun _ => 0) (fun _ => 1) q)
    (spec := probOracleSpec (execSpec 1 Bool Bool Bool Bool))
    (Sum.inr (Sum.inl (0, true)))).bind fun o =>
      OracleComp.IsCostBounded.pure (o == some true) 0).mono (by simp)

private def coinQueryEnv : UC.Environment 1 Bool Bool Bool Bool := fun _ _ => do
  let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let o ← queryParty 0 true
  return o == some true

private theorem coinQueryEnv_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (coinQueryEnv κ z) 1 := by
  have h1 := ProbOracleComp.IsQueryBounded.sample
    (spec := execSpec 1 Bool Bool Bool Bool) (ProbComp.unifFin 1)
  refine (h1.bind fun _ => ?_).mono (Nat.zero_add 1).le
  exact echoProbe_extBounded κ z

private theorem coinQueryEnv_not_withinCalls_one (κ : ℕ) :
    ¬ ucWithinCalls κ 1 ⟨∅, coinQueryEnv, []⟩ := by
  intro h
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 ⟨0, by omega⟩
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
  omega

private theorem eval_exec_probe {P : UC.Protocol 1 Bool Bool Bool Bool} {κ : ℕ}
    {sP : (P κ ∅).State} {out : Bool}
    (hinit : (P κ ∅).init = pure sP)
    (hhandle : (P κ ∅).handle (.inl (0, true)) sP = pure (some out, sP)) :
    (UC.exec P pingAdv ∅ echoProbeEnv κ []).eval = PMF.pure out := by
  let M := execMachine P pingAdv κ ∅
  let s₀ : M.State := ((), sP)
  have hMinit : M.init.eval = PMF.pure s₀ := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, liftAdversary, Machine.liftRight,
      pingAdv, s₀]
    rw [hinit]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hrun : M.runFrom (echoProbeEnv κ []) s₀ = pure (out, s₀) := by
    change M.runFrom (ProbOracleComp.query (.inl (0, true)) >>= fun o =>
      pure (o == some true)) s₀ = pure (out, s₀)
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
    change (do
      let x ← (fun (p : Option Bool × (P κ ∅).State) => (p.1, ((), p.2))) <$>
        ((P κ ∅).handle (.inl (0, true)) sP)
      M.runFrom (pure (x.1 == some true)) x.2) = pure (out, s₀)
    rw [hhandle]
    simp only [map_pure, pure_bind]
    cases out <;> rfl
  rw [UC.exec]
  change (M.run (echoProbeEnv κ [])).eval = PMF.pure out
  rw [Machine.eval_run_eq_bind_closeEval, hMinit, PMF.pure_bind, hrun, Machine.closeEval_pure,
    PMF.pure_map]

private theorem echo_altEcho_dummy_indist {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool) (UC.RoutedNetR Bool Bool) → Prop) :
    Game.IndistinguishableWithin (ucDummyGame echoProto)
      (ucGame altEchoProto (UC.dummyAdversary 1 _ _)) Within (fun _ _ => 0) := by
  intro κ _ test _
  let P₁ := corruptRouter test.corrupted (echoProto κ test.corrupted)
  let P₂ := corruptRouter test.corrupted (altEchoProto κ test.corrupted)
  have hstep :
      ∀ (q : (Fin 1 × Bool) ⊕ UC.RoutedNetQ 1 Bool Bool) (s₁ : Unit) (s₂ : Bool)
        (k₁ : (protocolSpec 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool)
            (UC.RoutedNetR Bool Bool)) q × Unit → ProbOracleComp OracleSpec.empty Bool)
        (k₂ : (protocolSpec 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool)
            (UC.RoutedNetR Bool Bool)) q × Bool → ProbOracleComp OracleSpec.empty Bool),
        True → True → (∀ r s₁' s₂', True → k₁ (r, s₁') = k₂ (r, s₂')) →
        ((P₁.handle q).run s₁ >>= k₁) = ((P₂.handle q).run s₂ >>= k₂) := by
    intro q s₁ s₂ k₁ k₂ _ _ hk
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | b⟩
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      by_cases hi : i ∈ test.corrupted <;> simp only [hi, ↓reduceIte]
      · rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk none s₁ s₂ trivial
      · rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk (some x) s₁ s₂ trivial
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      by_cases hi : i ∈ test.corrupted <;> simp only [hi, ↓reduceIte]
      · rw [StateT.run_map, StateT.run_map, StateT.run_pure, StateT.run_pure, map_pure, map_pure,
          pure_bind, pure_bind]
        exact hk (Sum.inl (some x)) s₁ s₂ trivial
      · rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk (Sum.inl none) s₁ s₂ trivial
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      rw [StateT.run_map, StateT.run_map, StateT.run_pure, StateT.run_bind,
        show (modify Bool.not : StateT Bool (ProbOracleComp OracleSpec.empty) Unit).run s₂ =
          pure ((), !s₂) from rfl,
        pure_bind, StateT.run_pure, map_pure, map_pure, pure_bind, pure_bind]
      exact hk (Sum.inr b) s₁ (!s₂) trivial
  let s₁₀ : P₁.State := ()
  let s₂₀ : P₂.State := false
  have hcl := congrArg Machine.closeEval (Machine.runFrom_intertwine P₁ P₂ (fun _ => True)
    (fun _ _ => True) (test.env κ test.aux)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s₁₀ s₂₀ trivial (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl) hstep)
  simp only [bind_pure_comp, Machine.closeEval_map] at hcl
  have heval : (UC.exec echoProto (dummyAdversary 1 _ _) test.corrupted test.env κ test.aux).eval =
      (UC.exec altEchoProto (dummyAdversary 1 _ _) test.corrupted test.env κ test.aux).eval := by
    simp only [UC.exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    change P₁.init.eval.bind (fun s => (Machine.closeEval (P₁.runFrom (test.env κ test.aux) s)).map
        Prod.fst) =
      P₂.init.eval.bind (fun s => (Machine.closeEval (P₂.runFrom (test.env κ test.aux) s)).map
        Prod.fst)
    rw [show P₁.init.eval = PMF.pure s₁₀ from ProbComp.eval_pure s₁₀,
      show P₂.init.eval = PMF.pure s₂₀ from ProbComp.eval_pure s₂₀,
      PMF.pure_bind, PMF.pure_bind]
    exact hcl
  rw [ucDummyGame, ucGame, ucGame, heval, Game.advantage_self]

example :
    (∀ κ C, ((UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) κ C).IsBounded
        (ucCompSimBound 1 1)) ∧
    Game.IndistinguishableWithin
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 25))
      (ucTypedPushGame altEchoProto (UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) (fun _ _ => 25))
      (fun κ (qZ : ℕ) test => qZ ≤ 3 ∧ ucWithinCalls κ qZ test)
      (fun _ qZ => (ucAbsorbBound qZ 1 : ℝ≥0) / 100) ∧
    Game.IndistinguishableWithin
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 5))
      (ucTypedPushGame altEchoProto (UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) (fun _ _ => 9))
      (fun κ (qZ : ℕ) test =>
        test.corrupted = ∅ ∧ qZ ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ)
      (fun _ _ => 0) ∧
    ¬ ucWithinCalls 0 1 ⟨∅, coinQueryEnv, []⟩ ∧
    Game.advantage
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 5) ⟨∅, coinQueryEnv, []⟩ 0)
      (ucGame echoProto pingAdv ⟨∅, coinQueryEnv, []⟩ 0) = 0 ∧
    ucTypedPushGame echoProto pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 = PMF.pure true ∧
    Game.advantage
      (ucTypedPushGame (constProto true) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0)
      (ucTypedPushGame (constProto false) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0) = 1 := by
  have hcomp := ucTypedPushGame_compSim_indistinguishableWithin
    (fun _ _ => Machine.isBounded_id _)
    ((echo_altEcho_dummy_indist ucWithinCalls).mono
      (ε₂ := fun _ (qZ : ℕ) => (qZ : ℝ≥0) / 100) fun _ _ => zero_le)
    pingAdv pingAdv_isBounded
    (Within := fun κ (qZ : ℕ) test => qZ ≤ 3 ∧ ucWithinCalls κ qZ test)
    (bZ := fun _ qZ => qZ) (fuel₁ := fun _ _ => 25) (fuel₂ := fun _ _ => 25)
    (fun _ _ _ h => h.2)
    (fun _ _ _ ⟨hq, _⟩ => by simp [ucPullBridgeFuel]; omega)
    (fun _ _ _ ⟨hq, _⟩ => by simp [ucCompSimBound, ucPullBridgeFuel]; omega)
  have hAext : ∀ κ C q s,
      ProbOracleComp.IsQueryBounded (((pingAdv κ C).handle q).run s) 1 := fun κ C q s =>
    ((pingAdv_isBounded κ C).2 q s).of_le fun q' => by cases q' <;> simp
  have hSext : ∀ κ C q s,
      ProbOracleComp.IsQueryBounded
        ((((UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) κ C).handle q).run s) 3 :=
    fun κ C q s => ((hcomp.1 κ C).2 q s).of_le fun q' => by cases q' <;> simp
  let WithinExt : ℕ → ℕ → UCTest 1 Bool Bool Bool Bool → Prop := fun κ qZ test =>
    test.corrupted = ∅ ∧ qZ ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ
  have hdirect := ucTypedPushGame_indistinguishableWithin
    (compSim_indistinguishableWithin_of_transfer (WithinOut := WithinExt)
      (WithinSub := fun _ (_ : Unit) _ => True) (mapRes := fun _ _ => ()) pingAdv
      (fun _ _ _ _ => trivial) (echo_altEcho_dummy_indist _))
    (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 9)
    (fun κ qZ test ⟨_, hq, hZ⟩ =>
      ⟨qZ, 1, hZ, hAext κ test.corrupted, by simp [ucPullBridgeFuel]; omega⟩)
    (fun κ qZ test ⟨_, hq, hZ⟩ =>
      ⟨qZ, 3, hZ, hSext κ test.corrupted, by simp [ucPullBridgeFuel]; omega⟩)
  have hbridge := ucTypedPushGame_indistinguishableWithin_ucGame echoProto pingAdv (fun _ _ => 5)
    (Within := WithinExt) fun κ qZ test ⟨_, hq, hZ⟩ =>
      ⟨qZ, 1, hZ, hAext κ test.corrupted, by simp [ucPullBridgeFuel]; omega⟩
  have heq : ucTypedPushGame echoProto pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame echoProto pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame echoProto pingAdv (fun _ _ => 5)
      (echoProbe_extBounded 0 []) (hAext 0 ∅) (by simp [ucPullBridgeFuel])
  have ht : ucTypedPushGame (constProto true) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame (constProto true) pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame (constProto true) pingAdv (fun _ _ => 5)
      (echoProbe_extBounded 0 []) (hAext 0 ∅) (by simp [ucPullBridgeFuel])
  have hf : ucTypedPushGame (constProto false) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame (constProto false) pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame (constProto false) pingAdv (fun _ _ => 5)
      (echoProbe_extBounded 0 []) (hAext 0 ∅) (by simp [ucPullBridgeFuel])
  refine ⟨hcomp.1, hcomp.2, hdirect, coinQueryEnv_not_withinCalls_one 0,
    nonpos_iff_eq_zero.mp (hbridge 0 1 ⟨∅, coinQueryEnv, []⟩
      ⟨rfl, le_rfl, coinQueryEnv_extBounded 0 []⟩),
    heq.trans (eval_exec_probe (P := echoProto) rfl rfl), ?_⟩
  rw [ht, hf, ucGame, ucGame, eval_exec_probe (P := constProto true) rfl rfl,
    eval_exec_probe (P := constProto false) rfl rfl]
  simp [Game.advantage_pure_false, Game.succProbability]

end ConcreteTypedPushTests

end CslibFrontierTests.Crypto.UCTypedPushSimulation
