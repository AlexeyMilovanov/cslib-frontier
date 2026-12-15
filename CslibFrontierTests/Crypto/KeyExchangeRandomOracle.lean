/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.AdaptiveEve
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.TwoTurnAttack

import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Concrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and Non-Vacuity Witnesses for Random-Oracle Key Exchange Core and Two-Turn Attack

Concrete and boundary checks for `OracleLog`, `Model`, `AdaptiveEve`, `HeavyQuery`, and
`TwoTurnAttack`:

* `HasIntersection` and `roAgreesCache_prob_toReal` on concrete `Fin 2 → Bool` caches/logs.
* Concrete `0`-round protocol checking `toKeyExchange.Correct`, `agreementProb = 1`, and
  `eve_key_recovery_ge` with the empty-cache eavesdropper.
* Concrete `2`-turn (`rounds = 2`, oracle-free `aliceKey`/`bobKey`) protocol checking
  `totalBudget = 2`, `toKeyExchange.Correct`, `agreementProb = 1`, `eve_key_recovery_ge` with a
  non-empty adaptive cache `eveCache H T` covering `{T 0}`, `heavyQueryEve` (`δ = 1 / 8`, expected
  queries `≤ 16`, success `≥ 3 / 4`), and the Markov-truncated `IsQueryBounded 256` 2-turn attack
  (`ε = 1 / 4`, expected queries `≤ 32`, success `≥ 3 / 4`).
* Concrete adaptive-loop, `Q_max = 0` budget-truncation, and active `Q_max = 1` cache-truncation
  boundary checks.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.KeyExchangeRandomOracle

open Cslib Cslib.Probability Cslib.Crypto.KeyExchange.RandomOracle Finset

/-! ### OracleLog Concrete Checks -/

/-- `HasIntersection` separates covered vs. uncovered intersection queries on `Fin 2`. -/
theorem hasIntersection_concrete :
    HasIntersection ({(0 : Fin 2)} : Finset (Fin 2)) {0} ∅ ∧
      ¬ HasIntersection ({(0 : Fin 2)} : Finset (Fin 2)) {0} {0} := by
  constructor
  · exact ⟨0, by simp, by simp, by simp⟩
  · rw [not_hasIntersection_iff_inter_subset]
    simp

/-- Cache agreement probability for a singleton cache on `Fin 2 → Bool` equals `1 / 2`. -/
theorem roAgreesCache_singleton_prob :
    ((PMF.uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
      {H | roAgreesCache H (fun x : Fin 2 => if x = 0 then some true else none)}).toReal =
    1 / 2 := by
  rw [roAgreesCache_prob_toReal]
  have hdom : roCacheDom (fun x : Fin 2 => if x = 0 then some true else none) = {0} := by
    ext x
    fin_cases x <;> simp [roCacheDom]
  rw [hdom, Finset.card_singleton, Fintype.card_bool]
  norm_num

/-! ### Concrete `0`-Round and `1`-Round `ROMKeyAgreement` Protocols -/

/-- Trivial `0`-round protocol outputting constant shared key `true : Bool`. -/
abbrev trivialROKA : ROMKeyAgreement (Fin 2) Bool Bool Bool where
  rounds := 0
  speaker r := r.elim0
  StateA := Bool
  StateB := Bool
  initA := true
  initB := true
  aliceStep r := r.elim0
  bobStep r := r.elim0
  aliceKey _ _ := true
  bobKey _ _ := true
  stepBound r := r.elim0
  aliceStep_bounded r := r.elim0
  bobStep_bounded r := r.elim0

/-- `trivialROKA` satisfies `KeyExchange.Correct`, `agreementProb = 1`, and full `1`-recovery by
the empty-cache eavesdropper via `eve_key_recovery_ge`. -/
theorem trivialROKA_properties :
    trivialROKA.totalBudget = 0 ∧
      trivialROKA.toKeyExchange.Correct ∧
      trivialROKA.agreementProb = 1 ∧
      let μ := trivialROKA.fullPrefixLaw trivialROKA.rounds le_rfl
      (∑ x, let (H, T, vA, vB) := x
        (μ (H, T, vA, vB)).toReal *
          trivialROKA.alicePosteriorKeyProb (fun _ => none) T
            (trivialROKA.bobKey vB.lastState (List.ofFn T))) ≥ 1 := by
  have hcorr : trivialROKA.toKeyExchange.Correct := by
    intro _ out hout
    simp only [ROMKeyAgreement.toKeyExchange, ROMKeyAgreement.jointFullLaw,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, rfl⟩
    rfl
  have hagree : trivialROKA.agreementProb = 1 :=
    (ROMKeyAgreement.toKeyExchange_correct_iff trivialROKA).mp hcorr
  refine ⟨by decide, hcorr, hagree, ?_⟩
  classical
  intro μ
  have hrec := ROMKeyAgreement.eve_key_recovery_ge trivialROKA (fun _ _ _ => none)
    (fun _ E => E = fun _ => none)
    (fun _ _ E => ⟨by rintro h; exact ⟨h.symm, fun _ _ hx => by rw [← h] at hx; cases hx⟩,
      fun ⟨h, _⟩ => h.symm⟩)
  dsimp only at hrec
  have hzero1 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if HasIntersection vA.queries vB.queries
          (roCacheDom (Query := Fin 2) (Digest := Bool) fun _ => none) then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    have hq : vA.queries = ∅ := by
      simp [ROMKeyAgreement.PartyRun.queries, ROMKeyAgreement.PartyRun.allLog, roLogQueries]
    have hni : ¬ HasIntersection vA.queries vB.queries
        (roCacheDom (Query := Fin 2) (Digest := Bool) fun _ => none) := by
      simp [HasIntersection, hq]
    simp [hni]
  have hzero2 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        trivialROKA.indepIntersectionCondProb (fun _ => none) T vB) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    have hi : trivialROKA.indepIntersectionCondProb (fun _ => none) T vB = 0 := by
      unfold ROMKeyAgreement.indepIntersectionCondProb
      dsimp only
      split_ifs
      · rfl
      · rw [Finset.sum_eq_zero fun vA' _ => ?_, zero_div]
        have hq : vA'.queries = ∅ := by
          simp [ROMKeyAgreement.PartyRun.queries, ROMKeyAgreement.PartyRun.allLog, roLogQueries]
        simp [HasIntersection, hq]
    simp [hi]
  rw [hagree, hzero1, hzero2] at hrec
  simpa using hrec

/-- Alice's turn-0 step for the concrete 1-round protocol: sample `x : Fin 4`, query `H(x)`. -/
def oneRoundAliceStep : ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.sample (OracleComp.query 3) >>= fun x =>
    ProbOracleComp.query x >>= fun d => pure (x, d)

/-- Bob's turn-1 step for the concrete 1-round protocol: query `H(pref.headD 0)`. -/
def oneRoundBobStep (pref : List (Fin 4)) :
    ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.query (pref.headD 0) >>= fun d => pure (0, d)

/-- Concrete 1-round (2-turn) ROM key-agreement protocol over `Fin 4 → Fin 2`
(`stepBound _ = 1`). -/
abbrev concreteOneRoundROKA : ROMKeyAgreement (Fin 4) (Fin 2) (Fin 4) (Fin 2) where
  rounds := 2
  speaker r := r.val == 1
  StateA := Fin 2
  StateB := Fin 2
  initA := 0
  initB := 0
  aliceStep _ _ _ := oneRoundAliceStep
  bobStep _ _ pref := oneRoundBobStep pref
  aliceKey s _ := s
  bobKey s _ := s
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ := by
    have h0 : (ProbOracleComp.sample (spec := ROSpec (Fin 4) (Fin 2))
        (OracleComp.query 3)).IsQueryBounded 0 :=
      ProbOracleComp.IsQueryBounded.sample (OracleComp.query 3)
    have h1 : ∀ x : Fin 4, (ProbOracleComp.query (spec := ROSpec (Fin 4) (Fin 2)) x >>=
        fun d => pure (x, d)).IsQueryBounded 1 := fun x => by
      simpa using (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) x).bind
        fun d => OracleComp.IsCostBounded.pure (x, d) 0
    simpa [oneRoundAliceStep] using h0.bind h1
  bobStep_bounded _ _ pref _ := by
    simpa [oneRoundBobStep] using
      (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) (pref.headD 0)).bind
        fun d => OracleComp.IsCostBounded.pure ((0 : Fin 4), d) 0

private theorem oneRoundAliceStep_support (H : Fin 4 → Fin 2)
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈
      (ProbComp.eval (oneRoundAliceStep.runLog fun q => pure (H q))).support) :
    s = H m := by
  unfold oneRoundAliceStep at hmem
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨x, tr1⟩, _, h2⟩
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at h2
  simp only [ProbComp.eval_pure, map_pure, PMF.pure_bind, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
  rcases h2 with ⟨⟨rfl, rfl⟩, _⟩
  rfl

private theorem oneRoundBobStep_support (H : Fin 4 → Fin 2) (pref : List (Fin 4))
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈
      (ProbComp.eval ((oneRoundBobStep pref).runLog fun q => pure (H q))).support) :
    s = H (pref.headD 0) ∧ tr = [(pref.headD 0, H (pref.headD 0))] := by
  unfold oneRoundBobStep at hmem
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query] at hmem
  simp only [ProbComp.eval_pure, map_pure, List.nil_append, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem concreteOneRoundROKA_exec_support {H : Fin 4 → Fin 2} {T : Fin 2 → Fin 4}
    {vA : concreteOneRoundROKA.PartyRun false 2 le_rfl}
    {vB : concreteOneRoundROKA.PartyRun true 2 le_rfl}
    (hrun : (T, vA, vB) ∈ (concreteOneRoundROKA.execPrefix 2 le_rfl H).support) :
    vA.lastState = vB.lastState ∧ ∀ q ∈ vB.queries, q = T 0 := by
  rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_bind_iff] at hrun
  rcases hrun with ⟨⟨T1, vA1, vB1⟩, h1, h2⟩
  dsimp only [concreteOneRoundROKA, ROMKeyAgreement.activeState] at h2
  simp only [show ((1 : ℕ) == 1) = true from rfl, PMF.mem_support_map_iff] at h2
  rcases h2 with ⟨⟨⟨m1, sB1⟩, tr1⟩, hbob, heq1⟩
  rcases oneRoundBobStep_support H (List.ofFn T1) hbob with ⟨hsB, htr1⟩
  rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_bind_iff] at h1
  rcases h1 with ⟨⟨T0, vA0, vB0⟩, h0', h0⟩
  dsimp only [concreteOneRoundROKA, ROMKeyAgreement.activeState] at h0
  simp only [show ((0 : ℕ) == 1) = false from rfl, PMF.mem_support_map_iff] at h0
  rcases h0 with ⟨⟨⟨m0, sA0⟩, tr0⟩, halice, heq0⟩
  have hsA : sA0 = H m0 := oneRoundAliceStep_support H halice
  rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_pure_iff] at h0'
  rcases h0' with ⟨rfl, rfl, rfl⟩
  rcases Prod.mk.inj heq1 with ⟨rfl, hv1⟩
  rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj heq0 with ⟨rfl, hv0⟩
  rcases Prod.mk.inj hv0 with ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [ROMKeyAgreement.extendRuns, ROMKeyAgreement.PartyRun.lastState,
      ROMKeyAgreement.PartyRun.snoc, Fin.snoc] using hsA.trans hsB.symm
  · intro q hq
    simp only [ROMKeyAgreement.PartyRun.queries, ROMKeyAgreement.PartyRun.allLog, roLogQueries,
      List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_finRange] at hq
    rcases hq with ⟨e, ⟨i, _, hi⟩, rfl⟩
    cases i using Fin.lastCases with
    | last =>
      simp only [ROMKeyAgreement.PartyRun.snoc, Fin.snoc_last, ROMKeyAgreement.partyTurnBound,
        concreteOneRoundROKA, beq_self_eq_true, ↓reduceIte, htr1, List.length_singleton,
        le_refl, ↓reduceDIte, List.mem_singleton] at hi
      subst hi
      simp [List.ofFn_succ, Fin.snoc]
    | cast j =>
      cases j using Fin.lastCases with
      | last =>
        simp only [ROMKeyAgreement.PartyRun.snoc, Fin.snoc_castSucc, Fin.snoc_last] at hi
        cases hi
      | cast k => exact k.elim0

/-- `concreteOneRoundROKA` has `totalBudget = 2`, satisfies `KeyExchange.Correct`,
and achieves `agreementProb = 1`. -/
theorem concreteOneRoundROKA_properties :
    concreteOneRoundROKA.totalBudget = 2 ∧
      concreteOneRoundROKA.toKeyExchange.Correct ∧
      concreteOneRoundROKA.agreementProb = 1 := by
  have hcorr : concreteOneRoundROKA.toKeyExchange.Correct := by
    intro _ out hout
    simp only [ROMKeyAgreement.toKeyExchange, ROMKeyAgreement.jointFullLaw,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨T, vA, vB⟩, ⟨H, _, hrun⟩, rfl⟩
    exact (concreteOneRoundROKA_exec_support hrun).1
  exact ⟨by decide, hcorr,
    (ROMKeyAgreement.toKeyExchange_correct_iff concreteOneRoundROKA).mp hcorr⟩

/-- Non-empty adaptive cache for `concreteOneRoundROKA` recording only `H (T 0)`. -/
@[expose] def oneRoundEveCache (H : Fin 4 → Fin 2) (T : Fin 2 → Fin 4) :
    ROCache (Fin 4) (Fin 2) :=
  fun q => if q = T 0 then some (H (T 0)) else none

/-- Valid non-empty caches for `concreteOneRoundROKA` on transcript `T`. -/
private def oneRoundEveValid (T : Fin 2 → Fin 4) (E : ROCache (Fin 4) (Fin 2)) : Prop :=
  ∃ d : Fin 2, E = fun q => if q = T 0 then some d else none

/-- Adaptive eavesdropper caching `{T 0}` recovers Bob's key on `concreteOneRoundROKA` with
probability `≥ 1` via `eve_key_recovery_ge`. -/
theorem concreteOneRoundROKA_eve_recovery :
    (∀ H T, roCacheDom (oneRoundEveCache H T) = {T 0}) ∧
      let μ := concreteOneRoundROKA.fullPrefixLaw concreteOneRoundROKA.rounds le_rfl
      (∑ x, let (H, T, vA, vB) := x
        (μ (H, T, vA, vB)).toReal *
          concreteOneRoundROKA.alicePosteriorKeyProb (oneRoundEveCache H T) T
            (concreteOneRoundROKA.bobKey vB.lastState (List.ofFn T))) ≥ 1 := by
  have hdom : ∀ H T, roCacheDom (oneRoundEveCache H T) = {T 0} := fun H T => by
    ext q; simp [roCacheDom, oneRoundEveCache]
  refine ⟨hdom, ?_⟩
  classical
  have heve : ∀ H T E,
      oneRoundEveCache H T = E ↔ oneRoundEveValid T E ∧ roAgreesCache H E := by
    intro H T E
    constructor
    · rintro rfl
      refine ⟨⟨H (T 0), rfl⟩, fun q d hq => ?_⟩
      simp only [oneRoundEveCache] at hq
      split_ifs at hq with hq0
      · subst hq0; exact Option.some.inj hq
    · rintro ⟨⟨d, rfl⟩, hag⟩
      have hd : H (T 0) = d := hag (T 0) d (by simp)
      funext q; simp [oneRoundEveCache, hd]
  have hrec := ROMKeyAgreement.eve_key_recovery_ge concreteOneRoundROKA
    oneRoundEveCache oneRoundEveValid heve
  dsimp only at hrec ⊢
  let μ := concreteOneRoundROKA.fullPrefixLaw concreteOneRoundROKA.rounds le_rfl
  have hmem_vB : ∀ H T vA vB,
      (H, T, vA, vB) ∈ μ.support → ∀ q ∈ vB.queries, q = T 0 := by
    intro H T vA vB hmem
    simp only [μ, ROMKeyAgreement.fullPrefixLaw, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨H', _, ⟨⟨T', vA', vB'⟩, hrun, heq⟩⟩
    rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, hv⟩
    rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
    exact (concreteOneRoundROKA_exec_support hrun).2
  have hzero1 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if HasIntersection vA.queries vB.queries
          (roCacheDom (oneRoundEveCache H T)) then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    by_cases hmem : (H, T, vA, vB) ∈ μ.support
    · have hni : ¬ HasIntersection vA.queries vB.queries (roCacheDom (oneRoundEveCache H T)) := by
        rintro ⟨q, _, hqB, hqE⟩
        exact hqE ((hdom H T).symm ▸ by simp [hmem_vB H T vA vB hmem q hqB])
      simp [hni]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  have hzero2 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        concreteOneRoundROKA.indepIntersectionCondProb (oneRoundEveCache H T) T vB) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    by_cases hmem : (H, T, vA, vB) ∈ μ.support
    · have hi : concreteOneRoundROKA.indepIntersectionCondProb (oneRoundEveCache H T) T vB = 0 := by
        unfold ROMKeyAgreement.indepIntersectionCondProb
        dsimp only
        split_ifs
        · rfl
        · rw [Finset.sum_eq_zero fun vA' _ => ?_, zero_div]
          have hni : ¬ HasIntersection vA'.queries vB.queries
              (roCacheDom (oneRoundEveCache H T)) := by
            rintro ⟨q, _, hqB, hqE⟩
            exact hqE ((hdom H T).symm ▸ by simp [hmem_vB H T vA vB hmem q hqB])
          simp [hni]
      simp [hi]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  rw [concreteOneRoundROKA_properties.2.2, hzero1, hzero2] at hrec
  simpa using hrec

/-- Non-vacuous witness for `heavyQueryEve` on `concreteOneRoundROKA` (`δ = 1 / 8`): expected
queries `≤ 16` and key-recovery probability `≥ 3 / 4` (beating random `Fin 2` guessing `1 / 2`). -/
theorem concreteOneRoundROKA_heavyQuery_witness :
    let μ := ROMKeyAgreement.fullPrefixLaw concreteOneRoundROKA concreteOneRoundROKA.rounds le_rfl
    (∑ x : (Fin 4 → Fin 2) × (Fin 2 → Fin 4) ×
        concreteOneRoundROKA.PartyRun false 2 le_rfl ×
        concreteOneRoundROKA.PartyRun true 2 le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal *
        ((roCacheDom (ROMKeyAgreement.heavyQueryEve concreteOneRoundROKA (1 / 8) H T)).card : ℝ)) ≤
      16 ∧
    (∑ x : (Fin 4 → Fin 2) × (Fin 2 → Fin 4) ×
        concreteOneRoundROKA.PartyRun false 2 le_rfl ×
        concreteOneRoundROKA.PartyRun true 2 le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ROMKeyAgreement.alicePosteriorKeyProb concreteOneRoundROKA
          (ROMKeyAgreement.heavyQueryEve concreteOneRoundROKA (1 / 8) H T) T
          (concreteOneRoundROKA.bobKey vB.lastState (List.ofFn T))) ≥ 3 / 4 := by
  intro μ
  have hbud : concreteOneRoundROKA.totalBudget = 2 := concreteOneRoundROKA_properties.1
  have hq := ROMKeyAgreement.heavyQueryEve_expected_queries_le concreteOneRoundROKA (1 / 8)
    (by norm_num)
  have hs := ROMKeyAgreement.heavyQueryEve_twoTurn_success_ge concreteOneRoundROKA rfl rfl rfl
    (1 / 8) (by norm_num)
  have hagree := concreteOneRoundROKA_properties.2.2
  dsimp only [μ] at hq hs hagree ⊢
  rw [hbud] at hq hs
  norm_num at hq hs
  exact ⟨hq, by linarith only [hs, hagree]⟩

/-- Concrete witness for `heavyQueryEve_twoTurn_truncated_attack` and
`heavyQueryEve_expected_queries_quad` on `concreteOneRoundROKA` (`ε = 1 / 4`): strictly
`IsQueryBounded 256` eavesdropper achieving key recovery `≥ 3 / 4`. -/
theorem concreteOneRoundROKA_truncated_attack_witness :
    let δ := (1 / 4 : ℝ) / (2 * (concreteOneRoundROKA.totalBudget : ℝ))
    let Q_max := Nat.ceil (4 * (concreteOneRoundROKA.totalBudget : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2)
    let μ := ROMKeyAgreement.fullPrefixLaw concreteOneRoundROKA concreteOneRoundROKA.rounds le_rfl
    Q_max = 256 ∧
    (∑ x : (Fin 4 → Fin 2) × (Fin 2 → Fin 4) ×
        concreteOneRoundROKA.PartyRun false 2 le_rfl ×
        concreteOneRoundROKA.PartyRun true 2 le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal *
        ((roCacheDom (ROMKeyAgreement.heavyQueryEve concreteOneRoundROKA δ H T)).card : ℝ)) ≤
      32 ∧
    (∀ T, (ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA
      (ROMKeyAgreement.heavyQueryPick concreteOneRoundROKA δ) T Q_max).IsQueryBounded Q_max) ∧
    (∑ x : (Fin 4 → Fin 2) × (Fin 2 → Fin 4) ×
        concreteOneRoundROKA.PartyRun false 2 le_rfl ×
        concreteOneRoundROKA.PartyRun true 2 le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache (Fin 4) (Fin 2),
          (((ProbComp.eval ((ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA
              (ROMKeyAgreement.heavyQueryPick concreteOneRoundROKA δ) T Q_max).runLog
              fun q => pure (H q))).map Prod.fst) E').toReal *
            ROMKeyAgreement.alicePosteriorKeyProb concreteOneRoundROKA
              E' T (concreteOneRoundROKA.bobKey vB.lastState (List.ofFn T))) ≥ 3 / 4 := by
  intro δ Q_max μ
  have hbud : concreteOneRoundROKA.totalBudget = 2 := concreteOneRoundROKA_properties.1
  have hbudR : (concreteOneRoundROKA.totalBudget : ℝ) = 2 := by rw [hbud]; norm_num
  have hQ : Q_max = 256 := by simp only [Q_max, hbudR]; norm_num
  have hqQuad := ROMKeyAgreement.heavyQueryEve_expected_queries_quad concreteOneRoundROKA (1 / 4)
    (by norm_num) (by rw [hbud]; omega)
  have ⟨hb, hrec⟩ := ROMKeyAgreement.heavyQueryEve_twoTurn_truncated_attack concreteOneRoundROKA
    rfl rfl rfl (1 / 4) (by norm_num) (by rw [hbud]; omega)
  have hagree := concreteOneRoundROKA_properties.2.2
  refine ⟨hQ, ?_, hb, ?_⟩
  · exact le_trans hqQuad (le_of_eq (by rw [hbudR]; norm_num))
  · have h1 := hrec
    dsimp only [δ, Q_max, μ] at h1 hagree ⊢
    have h2 : (3 / 4 : ℝ) ≤ concreteOneRoundROKA.agreementProb - 1 / 4 := by
      rw [hagree]; norm_num
    exact h2.trans h1

/-- Boundary test for `evePhaseLoop` and `eveTruncatedOracleComp`: zero fuel stops at the empty
cache, fuel `1` queries at most one entry, and `Q_max = 0` executes zero oracle queries. -/
theorem concrete_evePhaseLoop_boundary (H : Fin 2 → Fin 2) :
    let pick : ROCache (Fin 2) (Fin 2) → Option (Fin 2) :=
      fun E => if E 0 = none then some 0 else none
    let E0 : ROCache (Fin 2) (Fin 2) := fun _ => none
    ROMKeyAgreement.evePhaseLoop pick H 0 E0 0 = none ∧
    ROMKeyAgreement.evePhaseLoop pick H 1 E0 0 = some (H 0) ∧
    ROMKeyAgreement.evePhaseLoop pick H 1 E0 1 = none ∧
    (∀ T, (ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA
      (fun _ _ _ => none) T 0).IsQueryBounded 0) := by
  refine ⟨rfl, ?_, ?_, fun T =>
    ROMKeyAgreement.eveTruncatedOracleComp_isQueryBounded concreteOneRoundROKA _ T 0⟩
  · simp [ROMKeyAgreement.evePhaseLoop]
  · simp [ROMKeyAgreement.evePhaseLoop]

/-- Active truncation test: an adaptive `pick` requesting 2 distinct queries (`0` then `1`) stops
after querying only `0` under budget `Q_max = 1`, while the untruncated cache has size `2`. -/
theorem concrete_eveTruncatedOracleComp_truncates (H : Fin 4 → Fin 2) (T : Fin 2 → Fin 4) :
    let pick : (r : Fin concreteOneRoundROKA.rounds) → (Fin (r.val + 1) → Fin 4) →
        ROCache (Fin 4) (Fin 2) → Option (Fin 4) :=
      fun _ _ E => if E 0 = none then some 0 else if E 1 = none then some 1 else none
    let E0 : ROCache (Fin 4) (Fin 2) := fun _ => none
    let ETrunc : ROCache (Fin 4) (Fin 2) := Function.update E0 0 (some (H 0))
    (ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA pick T 1).IsQueryBounded 1 ∧
    (roCacheDom (ROMKeyAgreement.eveMultiRoundCache concreteOneRoundROKA pick H T)).card = 2 ∧
    ((ProbComp.eval ((ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA pick T 1).runLog
      fun q => pure (H q))).map Prod.fst) ETrunc = 1 := by
  intro pick E0 ETrunc
  refine ⟨ROMKeyAgreement.eveTruncatedOracleComp_isQueryBounded
      concreteOneRoundROKA pick T 1, ?_, ?_⟩
  · have hcache : ROMKeyAgreement.eveMultiRoundCache concreteOneRoundROKA pick H T =
        Function.update (Function.update E0 0 (some (H 0))) 1 (some (H 1)) := by
      simp [ROMKeyAgreement.eveMultiRoundCache, ROMKeyAgreement.evePrefixCache,
        ROMKeyAgreement.evePhaseLoop, pick, E0]
    have hdom : roCacheDom (Function.update (Function.update E0 0 (some (H 0))) 1 (some (H 1))) =
        {0, 1} := by
      ext q
      fin_cases q <;> simp [roCacheDom, E0]
    rw [hcache, hdom]
    decide
  · have hprog : ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA pick T 1 =
        ProbOracleComp.query 0 >>= fun d => pure (Function.update E0 0 (some d)) := by
      simp [ROMKeyAgreement.eveTruncatedOracleComp, ROMKeyAgreement.evePrefixOracleComp,
        ROMKeyAgreement.evePhaseOracleComp, pick, E0]
    have hrun : (ROMKeyAgreement.eveTruncatedOracleComp concreteOneRoundROKA pick T 1).runLog
        (fun q => pure (H q)) = pure (ETrunc, [(0, H 0)]) := by
      rw [hprog, ProbOracleComp.runLog]
      simp only [bind_pure_comp, ProbOracleComp.runState_map, ProbOracleComp.runState_query,
        map_pure, StateT.run_map]
      simp [StateT.run, ETrunc]
    rw [hrun, ProbComp.eval_pure, PMF.map_apply, tsum_eq_single (ETrunc, [(0, H 0)])]
    · simp [PMF.pure_apply]
    · intro b hb
      simp [PMF.pure_apply, hb]

section MerkleConcreteTests

open Cslib Cslib.Crypto Cslib.Crypto.KeyExchange.RandomOracle
open scoped NNReal

example :
    1 / 2 ≤ (merklePuzzles 4 2 (by omega) (Fin 64)).agreementProb ∧
      Game.advantage
          (merkleRealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64)))
          (merkleIdealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64))) ≤
        (1 : ℝ≥0) / 4 ∧
      (1 - (merklePuzzles 4 2 (by omega) (Fin 64)).agreementProb) +
        (Game.advantage
          (merkleRealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64)))
          (merkleIdealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64))) : ℝ) <
        1 := by
  have hhalf : 1 / 2 ≤ (merklePuzzles 4 2 (by omega) (Fin 64)).agreementProb :=
    merklePuzzles_agreement_ge_half (N := 4) (q := 2) (by omega) (by norm_num)
      (Digest := Fin 64) (by norm_num)
  have hadv : Game.advantage
      (merkleRealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64)))
      (merkleIdealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64))) ≤
      (1 : ℝ≥0) / 4 := by
    simpa using merklePuzzles_eav_ror_within (fun _ => 4) (fun _ => 2) (fun _ => by omega)
      (fun _ => Fin 64) 0 1 (fun _ => merkleKeyPrefixEve 4 2 1 (Fin 64))
      (withinMerkleQueries_merkleKeyPrefixEve (fun _ => 4) (fun _ => 2) (fun _ => 1)
        (fun _ => Fin 64) 0)
  have hadvR : (Game.advantage
      (merkleRealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64)))
      (merkleIdealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 1 (Fin 64))) : ℝ) ≤
      (1 : ℝ) / 4 := by
    exact_mod_cast hadv
  refine ⟨hhalf, hadv, ?_⟩
  linarith

example :
    Game.IndistinguishableWithin
      (fun eve n => merkleRealGame 4 2 (by omega) (Fin 64) (eve n))
      (fun eve n => merkleIdealGame 4 2 (by omega) (Fin 64) (eve n))
      (WithinMerkleQueries (fun _ => 4) (fun _ => 2) (fun _ => Fin 64))
      (fun _ t => (t : ℝ≥0) / 4) ∧
    WithinMerkleQueries (fun _ => 4) (fun _ => 2) (fun _ => Fin 64) 0 1
      (fun _ => merkleKeyPrefixEve 4 2 1 (Fin 64)) ∧
    ¬ Game.IndistinguishableWithin
        (fun eve n => merkleRealGame 4 2 (by omega) (Fin 64) (eve n))
        (fun eve n => merkleIdealGame 4 2 (by omega) (Fin 64) (eve n))
        (WithinMerkleQueries (fun _ => 4) (fun _ => 2) (fun _ => Fin 64))
        (fun _ t => (t : ℝ≥0) / 8) ∧
    (15 : ℝ≥0) / 16 ≤
      Game.advantage
        (merkleRealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 4 (Fin 64)))
        (merkleIdealGame 4 2 (by omega) (Fin 64) (merkleKeyPrefixEve 4 2 4 (Fin 64))) ∧
    ¬ Game.IndistinguishableWithin
        (fun eve n => merkleRealGame 4 2 (by omega) (Fin 64) (eve n))
        (fun eve n => merkleIdealGame 4 2 (by omega) (Fin 64) (eve n))
        (WithinMerkleQueries (fun _ => 4) (fun _ => 2) (fun _ => Fin 64))
        (fun _ _ => (7 : ℝ≥0) / 8) := by
  refine ⟨merklePuzzles_eav_ror_within (fun _ => 4) (fun _ => 2) (fun _ => by omega)
      (fun _ => Fin 64),
    withinMerkleQueries_merkleKeyPrefixEve (fun _ => 4) (fun _ => 2) (fun _ => 1)
      (fun _ => Fin 64) 0,
    not_merklePuzzles_eav_ror_within_of_lt (fun _ => 4) (fun _ => 2) (fun _ => by omega)
      (fun _ => Fin 64) (ε := fun _ t => (t : ℝ≥0) / 8) 0 1
      (by rw [Fintype.card_fin, min_eq_left (by decide), pow_one, ← NNReal.coe_lt_coe,
            NNReal.coe_mul, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
          norm_num),
    merklePuzzles_fullRead_advantage_ge (N := 4) (q := 2) (by omega)
      (Digest := Fin 64) (by norm_num),
    not_merklePuzzles_eav_ror_quad_break (fun _ => 4) (fun _ => 2) (fun _ => by omega)
      (fun _ => Fin 64) (ε := fun _ _ => (7 : ℝ≥0) / 8) 0 (by norm_num) (by norm_num)
      (by norm_num)⟩

end MerkleConcreteTests

end CslibFrontierTests.Crypto.KeyExchangeRandomOracle
