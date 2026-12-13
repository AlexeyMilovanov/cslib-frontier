/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete plain-UC emulation: bridges to games and the simulator overhead

Original library infrastructure (no cited result) in the statistical, call-bounded,
static-corruption, fixed-`n`-party, pull-only UC port model (#6043, #11047).

## Bridges

`EmulatesWithin π φ g ε` quantifies over polynomially bounded adversaries and environments. The
concrete view fixes an adversary `A` with an arbitrary call budget `qA : ℕ → ℕ` and states a
`Game.IndistinguishableWithin` bound under `ucWithinCalls` against a simulator of budget
`g.eval (κ + qA κ)`. `emulatesWithin_to_game` and `emulatesWithin_of_game` pass between the two,
and `emulates_of_game` reaches the asymptotic `Emulates`. They are the plain-UC counterparts of
`adaptiveEmulatesWithin_to_game`, `adaptiveEmulatesWithin_of_game` and `adaptiveEmulates_of_game`
in `CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete`; the dummy-adversary bridges
`emulatesDummyWithin_to_game` and `emulatesDummyWithin_of_game` are in
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.

## Tests without oracle queries

`advantage_eq_zero_of_isQueryBounded_zero`: an environment that makes no oracle query cannot
distinguish any two executions, whatever the protocols and adversaries, even if it samples private
random coins.

## The simulator overhead cannot be dropped

The overhead polynomial `g` of `EmulatesWithin` lets the simulator make more calls than the
adversary. `netThreshProto B` counts network queries and outputs `true` once the count reaches
`B`. It emulates `netThreshProto (d * B)` with error `0` and overhead `(d + 1) * X + d`
(`netThreshProto_emulatesWithin`): the simulator `scaleNetSim d` repeats each network query `d`
times. Conversely an adversary making `B` network queries reaches the source threshold, and no
simulator with fewer than `d * B` calls per activation reaches the target threshold
(`advantage_netThreshProto_eq_one`), so every valid overhead satisfies
`g.eval (κ + B) ≥ d * B` (`not_emulatesWithin_netThreshProto`).

Call budgets (`ucWithinCalls`, `Machine.IsBounded`) charge `1` for each external oracle query and
each private random sample; they do not bound local computation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.netThreshProto`: the one-party protocol that outputs `true` once it
  has received `B` network queries.
* `Cslib.Crypto.Protocols.UC.repeatNetAdv`, `Cslib.Crypto.Protocols.UC.scaleNetSim`: the adversary
  making `m` network queries per activation, and the simulator repeating each network query `d`
  times.
* `Cslib.Crypto.Protocols.UC.probeSimEnv`: the `2`-call environment that activates the adversary
  once and then asks the party for its output.

## Main results

* `Cslib.Crypto.Protocols.UC.emulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.emulatesWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.emulates_of_game`: bridges between `EmulatesWithin`, `Emulates` and
  concrete `Game.IndistinguishableWithin` bounds under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.advantage_eq_zero_of_isQueryBounded_zero`: tests without oracle
  queries have advantage `0`.
* `Cslib.Crypto.Protocols.UC.netThreshProto_scale_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.netThreshProto_emulatesWithin`: scaling the threshold by `d` costs no
  error with a simulator overhead linear in `d`.
* `Cslib.Crypto.Protocols.UC.advantage_netThreshProto_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_emulatesWithin_netThreshProto`: that overhead is necessary.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section Bridges

variable {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}

/-! ### Bridges between `EmulatesWithin`, `Emulates` and concrete games -/

/-- Every `EmulatesWithin` witness gives, for each adversary `A` with a call budget `qA κ` that
need not be polynomial, a simulator of call budget `g.eval (κ + qA κ)` and a concrete
`Game.IndistinguishableWithin` bound under `ucWithinCalls`. -/
theorem emulatesWithin_to_game {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : EmulatesWithin π φ g ε)
    {AdvQ AdvR : Type} (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
      (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls
          (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C'
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    exact (hS κ C).mono (by simpa only [Polynomial.eval_C] using hSim κ)
  · obtain ⟨_, _, _, hadv⟩ := (ex κ).choose_spec
    let Z_fix : Environment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      simpa only [Polynomial.eval_C, ucWithinCalls] using hZ
    exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- A family of concrete `Game.IndistinguishableWithin` bounds under `ucWithinCalls`, one for each
adversary and call budget `qA`, with simulators of call budget `g.eval (κ + qA κ)`, lifts to
`EmulatesWithin` with overhead `g`. -/
theorem emulatesWithin_of_game {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (qA : ℕ → ℕ),
      (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
        (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls (ε qA)) :
    EmulatesWithin π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-- A family of concrete `Game.IndistinguishableWithin` bounds under `ucWithinCalls` whose
simulator overhead `simOverhead` maps polynomial budgets to polynomially bounded ones and whose
error is negligible along all polynomial budgets lifts to the asymptotic `Emulates`. -/
theorem emulates_of_game {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {simOverhead : ℕ → ℕ → ℕ}
    {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (qA : ℕ → ℕ),
      (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
        (∀ κ C, (S κ C).IsBounded (simOverhead κ (qA κ))) ∧
          Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls (ε qA))
    (hpoly : ∀ pA : Polynomial ℕ, ∃ pS : Polynomial ℕ, ∀ κ, simOverhead κ (pA.eval κ) ≤ pS.eval κ)
    (hε : ∀ pA pZ : Polynomial ℕ, Negligible (fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ))) :
    Emulates π φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  obtain ⟨pS, hpS⟩ := hpoly pA
  exact ⟨S, pS, fun κ C => (hS κ C).mono (hpS κ),
    fun pZ => ⟨fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ), hε pA pZ,
      fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩⟩

/-! ### Tests without oracle queries -/

/-- An environment that makes no oracle query has advantage `0` between any two executions,
whatever the protocols and adversaries. The premise counts external oracle queries only
(`ProbOracleComp.IsQueryBounded`), so the environment may sample private random coins. -/
theorem advantage_eq_zero_of_isQueryBounded_zero {AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 0) :
    advantage π φ A S C Z κ z = 0 := by
  rw [advantage, eval_exec_eq_of_isExtQueryBounded_zero π φ A S C C hZ, Game.advantage_self]

end Bridges

/-! ### The simulator overhead cannot be dropped (`netThreshProto`) -/

/-- Repeat the oracle query `q` sequentially `k` times, discarding the replies. -/
@[expose] def repeatQuery {ι : Type} {spec : ι → Type} (q : ι) : ℕ → ProbOracleComp spec Unit
  | 0 => pure ()
  | k + 1 => ProbOracleComp.query q >>= fun _ => repeatQuery q k

/-- `repeatQuery q k` makes at most `k` calls. -/
theorem repeatQuery_isQueryBounded {ι : Type} {spec : ι → Type} (q : ι) (k : ℕ) :
    OracleComp.IsQueryBounded (repeatQuery (spec := spec) q k) k := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ k ih =>
    change OracleComp.IsQueryBounded
      (OracleComp.query (spec := probOracleSpec spec) (.inr q) >>= fun _ =>
        repeatQuery (spec := spec) q k) (k + 1)
    exact ((OracleComp.IsCostBounded.query
      (spec := probOracleSpec spec) (.inr q) : OracleComp.IsQueryBounded _ 1).bind
      fun _ => ih).mono (by omega)

/-- One-party threshold protocol counting network queries: each `.inr ()` network query increments
the counter by `1`, and party `0` outputs `decide (B ≤ count)`. -/
@[expose] def netThreshProto (B : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun
        | .inl (_, ()) => get >>= fun c => pure (some (decide (B ≤ c)))
        | .inr () => modify (· + 1) }

/-- Adversary making `m` sequential `.inr ()` network queries per adversary activation. -/
@[expose] def repeatNetAdv (m : ℕ) : ExecAdversary 1 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () => do
        let _ ← StateT.lift (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit)
          (RoutedNetR Bool Unit)) (.inr ()) m)
        pure () }

private theorem repeatNetQuery_isQueryBounded (m : ℕ) {α : Type} (a : α) :
    OracleComp.IsQueryBounded
      ((StateT.lift (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit)
        (RoutedNetR Bool Unit)) (.inr ()) m) >>= fun _ => pure a).run ()) m := by
  rw [StateT.run_bind, StateT.run_lift]
  exact (((repeatQuery_isQueryBounded (spec := netSpec (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit)) (.inr ()) m).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- `repeatNetAdv m` makes at most `m` calls per activation and none at initialization. -/
theorem repeatNetAdv_isBounded (m : ℕ) (κ : ℕ) (C : Finset (Fin 1)) :
    ((repeatNetAdv m) κ C).IsBounded m :=
  ⟨OracleComp.IsCostBounded.pure () m, fun () () => repeatNetQuery_isQueryBounded m ()⟩

/-- Multiplicative network simulator forwarding each routed `.inl` party query once and each routed
`.inr ()` network query `d` times. -/
def scaleNetSim (d : ℕ) :
    Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl q => StateT.lift (queryNet (.inl q))
        | .inr () => do
          let _ ← StateT.lift (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit)
            (RoutedNetR Bool Unit)) (.inr ()) d)
          pure (.inr ()) }

/-- `scaleNetSim d` makes at most `d` calls per activation whenever `1 ≤ d`. -/
theorem scaleNetSim_isBounded {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) (C : Finset (Fin 1)) :
    ((scaleNetSim d) κ C).IsBounded d := by
  refine ⟨OracleComp.IsCostBounded.pure () d, fun q () => ?_⟩
  dsimp only [scaleNetSim]
  rcases q with q | ⟨⟩
  · rw [StateT.run_lift]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
        (.inr (.inl q)))).mono hd
  · exact repeatNetQuery_isQueryBounded d (Sum.inr () : RoutedNetR Bool Unit)

/-- Running `d` sequential `.inr ()` network queries through `corruptRouter C` against
`netThreshProto B` increments its counter by `d`. -/
theorem corruptRouter_netThresh_runFrom_repeatQuery (B d c κ : ℕ) (C : Finset (Fin 1)) :
    (corruptRouter C (netThreshProto B κ C)).runFrom
        (liftNet (repeatQuery (.inr ()) d)) c =
      pure ((), c + d) := by
  induction d generalizing c with
  | zero =>
    erw [repeatQuery, liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure]
    rfl
  | succ d ih =>
    simp only [repeatQuery, liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query]
    erw [Machine.runFrom_bind]
    have h1 : (corruptRouter C (netThreshProto B κ C)).runFrom
        (ProbOracleComp.query (Sum.inr (Sum.inr ()))) c =
        pure ((Sum.inr () :
          protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
            (.inr (.inr ()))),
          ((c + 1 : ℕ) : (corruptRouter C (netThreshProto B κ C)).State)) := by
      erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
      rfl
    erw [h1, pure_bind, ih (c + 1), Nat.add_assoc, Nat.add_comm 1 d]

private theorem liftNet_scaleNetSim_inl (d κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) :
    liftNet (n := 1) (In := Unit) (Out := Bool)
        (((scaleNetSim d κ C).handle (.inl (i, ()))).run ()) =
      (fun a => (a, (() : (scaleNetSim d κ C).State))) <$>
        ProbOracleComp.query
          (spec := protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
          (.inr (.inl (i, ()))) := by
  simp [scaleNetSim, queryNet, StateT.run_lift, liftNet, Machine.liftRightProgram_map,
    Machine.liftRightProgram_query]

private theorem liftNet_scaleNetSim_inr (d κ : ℕ) (C : Finset (Fin 1)) :
    liftNet (n := 1) (In := Unit) (Out := Bool)
        (((scaleNetSim d κ C).handle (.inr ())).run ()) =
      (fun _ => ((Sum.inr () :
        netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (.inr ())),
          (() : (scaleNetSim d κ C).State))) <$>
        liftNet (n := 1) (In := Unit) (Out := Bool)
          (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
            (.inr ()) d) := by
  simp [scaleNetSim, StateT.run_lift, liftNet, Machine.liftRightProgram_map]

private theorem netThreshProto_handle_inl (B κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) (c : ℕ) :
    ((netThreshProto B κ C).handle (.inl (i, ()))).run c =
      pure (some (decide (B ≤ c)), c) := rfl

private theorem scaleNetSim_handle_inl (B d κ : ℕ) (C : Finset (Fin 1)) (i : Fin 1) (c₀ : ℕ) :
    (((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
        (corruptRouter C (netThreshProto (d * B) κ C))).handle (.inr (.inl (i, ())))).run
        ((), d * c₀) =
      Equiv.prodAssoc _ ((scaleNetSim d κ C).State) _ <$>
        Prod.map (fun a => (a, ())) _root_.id <$>
          ((corruptRouter C (netThreshProto (d * B) κ C)).handle
            (.inr (.inl (i, ())))).run (d * c₀) := by
  change Equiv.prodAssoc _ ((scaleNetSim d κ C).State) _ <$> (corruptRouter C
    (netThreshProto (d * B) κ C)).runFrom
    (liftNet (((scaleNetSim d κ C).handle (.inl (i, ()))).run ())) (d * c₀) = _
  erw [liftNet_scaleNetSim_inl, Machine.runFrom_map, Machine.runFrom_query]
  rfl

private theorem netThreshProto_scale_exec_eq {B d : ℕ} (hd : 1 ≤ d)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (netThreshProto (d * B)) (compSim (scaleNetSim d) A) C Z κ z =
      exec (netThreshProto B) A C Z κ z := by
  have hd0 : 0 < d := by omega
  rw [exec_compSim, exec_eq_exec_dummy (netThreshProto B) A, exec_dummyAdversary]
  simp only [exec, execMachine, liftAdversary, Machine.run, Machine.link]
  let f : (corruptRouter C (netThreshProto B κ C)).State →
      ((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
        (corruptRouter C (netThreshProto (d * B) κ C))).State := fun (c : ℕ) => ((), d * c)
  have hcomp : ∀ (prog : ProbOracleComp (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit)) Bool) (c : (corruptRouter C (netThreshProto B κ C)).State),
      ((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
          (corruptRouter C (netThreshProto (d * B) κ C))).runFrom prog (f c) =
        Prod.map _root_.id f <$> (corruptRouter C (netThreshProto B κ C)).runFrom prog c := by
    refine Machine.runFrom_map_state _ _ f (fun q (c₀ : ℕ) => ?_)
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
    · by_cases hi : i ∈ C
      · change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (netThreshProto (d * B) κ C)).runFrom
          ((·, ()) <$> ProbOracleComp.query (.inl (i, ()))) (d * c₀) = _
        erw [Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inl_of_mem _ _ hi,
          corruptRouter_handle_inl_of_mem _ _ hi]
        rfl
      · change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (netThreshProto (d * B) κ C)).runFrom
          ((·, ()) <$> ProbOracleComp.query (.inl (i, ()))) (d * c₀) = _
        erw [Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi,
          corruptRouter_handle_inl_of_notMem _ _ hi, netThreshProto_handle_inl,
          netThreshProto_handle_inl]
        simp only [f, Nat.mul_le_mul_left_iff hd0]
        rfl
    · by_cases hi : i ∈ C
      · erw [scaleNetSim_handle_inl, corruptRouter_handle_inr_inl_of_mem _ _ hi,
          corruptRouter_handle_inr_inl_of_mem _ _ hi, StateT.run_map, StateT.run_map,
          netThreshProto_handle_inl, netThreshProto_handle_inl]
        simp only [f, Equiv.prodAssoc_apply, Functor.map_map, Nat.mul_le_mul_left_iff hd0]
        rfl
      · erw [scaleNetSim_handle_inl, corruptRouter_handle_inr_inl_of_notMem _ _ hi,
          corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        rfl
    · change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (netThreshProto (d * B) κ C)).runFrom
        (liftNet (((scaleNetSim d κ C).handle (.inr ())).run ())) (d * c₀) = _
      erw [liftNet_scaleNetSim_inr, Machine.runFrom_map,
        corruptRouter_netThresh_runFrom_repeatQuery (d * B) d (d * c₀) κ C, StateT.run_map,
        (rfl : ((netThreshProto B κ C).handle (.inr ())).run c₀ = pure ((), c₀ + 1)),
        (by rw [Nat.mul_succ] : d * c₀ + d = d * (c₀ + 1))]
      simp only [f]
      rfl
  let z0 : (corruptRouter C (netThreshProto B κ C)).State := (0 : ℕ)
  have hinit : ((Machine.liftRight (partySpec 1 Unit Bool) (scaleNetSim d κ C)).comp
      (corruptRouter C (netThreshProto (d * B) κ C))).init = pure (f z0) := by
    simp [f, z0, Machine.comp, Machine.liftRight, scaleNetSim, corruptRouter, netThreshProto]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map]
  erw [hinit, (rfl : (corruptRouter C (netThreshProto B κ C)).init = pure z0),
    pure_bind, pure_bind, hcomp, Machine.closeProgram_map, Functor.map_map]
  rfl

/-- **Scaling the threshold costs no error.** For every factor `1 ≤ d` and every adversary `A`,
`netThreshProto B` against `A` has exactly the same executions as `netThreshProto (d * B)` against
`compSim (scaleNetSim d) A`, so the two are indistinguishable with error `0` under every admission
predicate. `scaleNetSim_isBounded` gives the simulator call budget `ucCompSimBound d qA` for an
adversary of budget `qA`. -/
theorem netThreshProto_scale_indistinguishableWithin (B : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) {Resource : Type*}
    (Within : ℕ → Resource → UCTest 1 Unit Bool AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin (ucGame (netThreshProto B) A)
      (ucGame (netThreshProto (d * B)) (compSim (scaleNetSim d) A)) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    rw [ucGame, ucGame, ← UC.advantage, advantage_comm, advantage,
      netThreshProto_scale_exec_eq hd A test.corrupted test.env κ test.aux, Game.advantage_self]

/-- **A simulator overhead linear in `d` suffices.** `netThreshProto B` emulates
`netThreshProto (d * B)` with error `0` and simulator overhead `(d + 1) * X + d`: the simulator
`compSim (scaleNetSim d) A` has call budget `ucCompSimBound d qA = qA * (d + 1) + d`. -/
theorem netThreshProto_emulatesWithin (B : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    EmulatesWithin (netThreshProto B) (netThreshProto (d * B))
      (Polynomial.C (d + 1) * Polynomial.X + Polynomial.C d) (fun _ _ _ => 0) :=
  emulatesWithin_of_game (ε := fun _ _ _ => 0) fun _ _ A qA hA =>
    ⟨compSim (scaleNetSim d) A, fun κ C => ((hA κ C).comp (scaleNetSim_isBounded hd κ C)).mono (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        nlinarith [Nat.zero_le (d * κ), Nat.zero_le κ]),
      netThreshProto_scale_indistinguishableWithin B hd A ucWithinCalls⟩

/-- `2`-query distinguishing environment invoking the adversary once and then polling party `0`. -/
@[expose] def probeSimEnv : Environment 1 Unit Bool Unit Unit :=
  fun _ _ => do
    let _ ← queryAdv ()
    let r ← queryParty 0 ()
    return decide (r = some true)

/-- `probeSimEnv` makes at most `2` oracle queries under `ucWithinCalls`. -/
theorem probeSimEnv_withinCalls (C : Finset (Fin 1)) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 2 ⟨C, probeSimEnv, z⟩ := by
  apply OracleComp.IsCostBounded.mono
  · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit)) (.inr (.inr ()))).bind
      fun () => (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit))
        (.inr (.inl ((0 : Fin 1), ())))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  · simp

/-- Against `probeSimEnv` with no corruption, an adversary making `m ≥ B` network queries per
activation drives `netThreshProto B` to output `true` with certainty. -/
theorem eval_exec_netThreshProto_repeatNetAdv {B m : ℕ} (hm : B ≤ m)
    (κ : ℕ) (z : List Bool) :
    (exec (netThreshProto B) (repeatNetAdv m) ∅ probeSimEnv κ z).eval = PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hi : (execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).init.eval =
      PMF.pure (((), (0 : ℕ)) : (execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).State) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      repeatNetAdv, netThreshProto]
  have h1 : (execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).runFrom
      (ProbOracleComp.query (.inr ())) ((), (0 : ℕ)) = pure ((), ((), m)) := by
    erw [Machine.runFrom_query, execMachine_handle_inr,
      (by simp [repeatNetAdv, StateT.run_lift, liftNet] :
        liftNet (n := 1) (In := Unit) (Out := Bool) ((((repeatNetAdv m) κ ∅).handle ()).run ()) =
          (fun _ => ((), ())) <$> liftNet (n := 1) (In := Unit) (Out := Bool)
            (repeatQuery (spec := netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
              (.inr ()) m)),
      Machine.runFrom_map, corruptRouter_netThresh_runFrom_repeatQuery B m 0 κ ∅, Nat.zero_add]
    rfl
  have h2 : ((execMachine (netThreshProto B) (repeatNetAdv m) κ ∅).handle
      (.inl ((0 : Fin 1), ()))).run ((), m) = pure (some true, ((), m)) := by
    erw [execMachine_handle_inl_of_notMem _ _ _ _ (by simp)]
    have hp : ((netThreshProto B κ ∅).handle (.inl ((0 : Fin 1), ()))).run m =
        pure (some (decide (B ≤ m)), m) := rfl
    erw [hp, decide_eq_true_iff.mpr hm]
    rfl
  erw [hi, PMF.pure_bind, Machine.runFrom_bind, h1, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, h2, pure_bind, Machine.runFrom_pure]
  simp [Machine.closeEval_pure, PMF.pure_map]

private theorem netThreshProto_corruptRouter_step_le (B κ : ℕ)
    (q : Fin 1 × Unit ⊕ RoutedNetQ 1 Unit Unit) (c : (corruptRouter ∅ (netThreshProto B κ ∅)).State)
    (r : protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) q)
    (c' : (corruptRouter ∅ (netThreshProto B κ ∅)).State)
    (hmem_step : (r, c') ∈ (Machine.closeEval
      (((corruptRouter ∅ (netThreshProto B κ ∅)).handle q).run c)).support) :
    (show ℕ from c') ≤ (show ℕ from c) + 1 := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · rw [corruptRouter_handle_inl_of_notMem _ _ (by simp)] at hmem_step
    erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hmem_step
    cases hmem_step
    exact Nat.le_succ _
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (by simp)] at hmem_step
    erw [StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hmem_step
    cases hmem_step
    exact Nat.le_succ _
  · rw [corruptRouter_handle_inr_inr] at hmem_step
    erw [StateT.run_map, Machine.mem_support_closeEval_map] at hmem_step
    rcases hmem_step with ⟨⟨_, c''⟩, hc'', hEq⟩
    cases hEq
    erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hc''
    cases hc''
    exact le_rfl

/-- Against `probeSimEnv` with no corruption, a simulator whose machine has call budget `b < B`
per activation cannot reach the threshold: `netThreshProto B` outputs `false` with certainty. -/
theorem eval_exec_netThreshProto_of_isBounded_lt {B b : ℕ} (hbB : b < B)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) (κ : ℕ)
    (hS : (S κ ∅).IsBounded b) (z : List Bool) :
    (exec (netThreshProto B) S ∅ probeSimEnv κ z).eval = PMF.pure false := by
  apply Cslib.Probability.PMF.ext_bool
  rw [PMF.pure_apply, ite_eq_right (by decide)]
  by_contra hne
  have hmem := (PMF.mem_support_iff _ _).mpr hne
  rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨st₀, hst₀, hrun⟩
  have hst0_eq : (show ℕ from st₀.2) = 0 := by
    have hmem0 := (mem_support_execMachine_init hst₀).2
    erw [ProbComp.eval_pure, PMF.support_pure] at hmem0
    exact Set.mem_singleton_iff.mp hmem0
  rw [PMF.mem_support_map_iff] at hrun
  rcases hrun with ⟨⟨out, st₂⟩, hrun, rfl⟩
  erw [Machine.runFrom_bind, Machine.mem_support_closeEval_bind] at hrun
  rcases hrun with ⟨⟨_, st₁⟩, hq1, hq2⟩
  erw [Machine.runFrom_query, execMachine_handle_inr, Machine.mem_support_closeEval_map] at hq1
  rcases hq1 with ⟨⟨⟨_, _⟩, c₁⟩, hc1, hst1⟩
  have hc1_le : (show ℕ from st₁.2) ≤ b := by
    rw [(congrArg (·.2.2) hst1).symm]
    simpa [hst0_eq, Nat.zero_add] using
      Machine.count_le_of_mem_support_closeEval_runFrom (corruptRouter ∅ (netThreshProto B κ ∅))
        (fun (c : (corruptRouter ∅ (netThreshProto B κ ∅)).State) => (show ℕ from c))
        (netThreshProto_corruptRouter_step_le B κ)
        (liftNet (((S κ ∅).handle ()).run st₀.1))
        (Machine.isQueryBounded_liftRightProgram (L := partySpec 1 Unit Bool) (hS.2 () st₀.1))
        st₀.2 hc1
  erw [Machine.runFrom_bind, Machine.mem_support_closeEval_bind] at hq2
  rcases hq2 with ⟨⟨r0, st1'⟩, hr0, hfin⟩
  erw [Machine.runFrom_pure, Machine.mem_support_closeEval_pure] at hfin
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ (by simp),
    Machine.mem_support_closeEval_map] at hr0
  rcases hr0 with ⟨⟨x0, c2⟩, hc2, hEq⟩
  erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hc2
  rcases hc2 with ⟨rfl, rfl⟩
  have hdec : decide (r0 = some true) = true := (Prod.mk.inj hfin).1.symm
  rw [(Prod.mk.inj hEq).1.symm] at hdec
  have hB : B ≤ (show ℕ from st₁.2) := by simpa using hdec
  omega

/-- **Exact advantage `1` against every under-budgeted simulator.** For a source threshold
`B_src ≤ qA`, the adversary `repeatNetAdv qA` and the `2`-call environment `probeSimEnv`
distinguish `netThreshProto B_src` from `netThreshProto B_tgt` with advantage exactly `1` against
every simulator whose machine has call budget `b < B_tgt` per activation. -/
theorem advantage_netThreshProto_eq_one {B_src B_tgt qA b : ℕ}
    (hsrc : B_src ≤ qA) (hb : b < B_tgt)
    (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) (κ : ℕ)
    (hS : (S κ ∅).IsBounded b) (z : List Bool) :
    advantage (netThreshProto B_src) (netThreshProto B_tgt) (repeatNetAdv qA) S
      ∅ probeSimEnv κ z = 1 := by
  simp [advantage, eval_exec_netThreshProto_repeatNetAdv hsrc,
    eval_exec_netThreshProto_of_isBounded_lt hb S κ hS, Game.succProbability, PMF.pure_apply]

/-- **The simulator overhead must reach the target threshold.** If the overhead polynomial `g`
allows a simulator budget `g.eval (κ + B_src) < B_tgt` for adversaries of budget `B_src`, and the
claimed error for such adversaries and `2`-call environments is below `1` at `κ`, then
`netThreshProto B_src` does not emulate `netThreshProto B_tgt` with overhead `g` and error `ε`.
With `B_tgt = d * B_src` this bounds every valid overhead below by `d * B_src`, against the
upper bound `(d + 1) * (κ + B_src) + d` of `netThreshProto_emulatesWithin`. -/
theorem not_emulatesWithin_netThreshProto {B_src B_tgt : ℕ} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hg : g.eval (κ + B_src) < B_tgt)
    (hε : ε (Polynomial.C B_src) (Polynomial.C 2) κ < 1) :
    ¬ EmulatesWithin (netThreshProto B_src) (netThreshProto B_tgt) g ε := fun h => by
  obtain ⟨S, hS, hInd⟩ := emulatesWithin_to_game h (repeatNetAdv B_src) (fun _ => B_src)
    (repeatNetAdv_isBounded B_src)
  have hone := advantage_netThreshProto_eq_one (le_refl B_src) hg S κ (hS κ ∅) []
  exact absurd (hone.symm.le.trans
    (hInd κ 2 ⟨∅, probeSimEnv, []⟩ (probeSimEnv_withinCalls ∅ [] κ))) (not_le.mpr hε)

end Cslib.Crypto.Protocols.UC
