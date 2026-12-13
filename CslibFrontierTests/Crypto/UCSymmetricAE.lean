/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryptionConcrete

/-!
# Tests for Ideal Symmetric AE (`fae`) and UC Realization (`aeProtocol`)

Strict private `module` client exercising `faeFixedLen`, `aeProtocol`, `aeSim`, `ucToAEAdversary`,
non-dummy adversary admission, and `UC.Computational.EmulatesOn`:
* honest (`C = ∅`) length-only leakage, replay tolerance, first-write-wins collision immutability,
  immediate-poll rejection of unknown ciphertexts, and late-registration freshness;
* corrupted-party (`C = {0}`, `C = {1}`) key exposure, plaintext leakage, valid-length delivery,
  invalid-length `deliverRecv` filtering, and concrete real/ideal agreement via
  `eval_exec_aeProtocol_of_nonempty`;
* tight `1:1` honest-case reduction `advantage_uc_ae_eq_realIdealAE` witnessing unit advantage `1`
  on the non-hiding `taggedCipher`;
* admission of a concrete non-dummy strict-PPT adversary `keyProbeAdv` on custom control port
  `unitNetControlPort` (with `Computational.AdversaryCap` for `C = ∅` and unconditional admission
  for `C = {0}`) under `emulatesOn_aeProtocol`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCSymmetricAE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

private noncomputable def taggedCipher : SymmetricCipher where
  keyGen κ := pure (List.replicate κ true)
  encrypt _ _ msg := pure (true :: msg)
  decrypt _ _ ct := match ct with | true :: msg => some msg | _ => none
  keyGen_ppt :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
      (f := fun κ => List.replicate κ true) fun _ => rfl).isPPTOn
  encrypt_ppt :=
    ((((ComputableInPolyTime.sumInr encBits encBits).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).of_enc_eq
      fun ⟨_, _, _⟩ => rfl) :
      ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => true :: x.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits).isPPTOn
  decrypt_polyTime := by
    have hct : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hhead : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2.headD false)
        (encProd encUnary (encProd encBits encBits)) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hct
    have htail : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2.tail)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      (ListEncoding.tail (enc₁ := encBool) (enc := encBits)).computableInPolyTime.comp hct
    exact (ComputableInPolyTime.ite hhead
      ((ComputableInPolyTime.optionSome encBits).comp htail)
      (ComputableInPolyTime.const none)).of_enc_eq fun ⟨_, _, ct⟩ => by
        cases ct with | nil => rfl | cons b _ => cases b <;> rfl
  decrypt_encrypt := by
    intro _ _ _ _ _ _ hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct; subst hct; rfl

private theorem taggedCipher_keyGen (κ : ℕ) :
    taggedCipher.keyGen κ = pure (List.replicate κ true) := rfl
private theorem taggedCipher_encrypt (κ : ℕ) (k msg : List Bool) :
    taggedCipher.encrypt κ k msg = pure (true :: msg) := rfl
private theorem taggedCipher_decrypt (κ : ℕ) (k ct : List Bool) :
    taggedCipher.decrypt κ k ct = match ct with | true :: msg => some msg | _ => none := rfl
private theorem taggedCipher_ctLenLE (n : ℕ) : taggedCipher.CiphertextLengthLE n (n + 1) := by
  intro _ _ msg hmsg ct hct
  rw [taggedCipher_encrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct; simp [hmsg]
private theorem taggedCipher_keyLenBound_two : 2 ≤ keyLenBound taggedCipher 2 := by
  simpa using keyLenBound_ge taggedCipher 2 [true, true]
    (by simp [taggedCipher_keyGen, ProbComp.eval_pure])
private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = Prod.map f id <$> x s := StateT.run_map f x s

local macro "run_fae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, IdealFunctionality.toProtocol,
    faeFixedLen, fae, AEState.input, AEState.backdoor, AEReady1.resolve,
    insertTableIfAbsent, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    StateT.run_map, ProbOracleComp.sample_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  simp only [StateT.run, stateT_map_apply, map_pure, ProbOracleComp.sample_pure,
    Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Fin.isValue,
    Finset.not_nonempty_empty, Finset.singleton_nonempty, Finset.notMem_empty,
    Finset.mem_singleton, zero_ne_one, one_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Bool.and_eq_true,
    Option.isNone_iff_eq_none, beq_iff_eq, List.lookup_isSome_iff, Prod.exists, exists_and_right,
    exists_eq_right', exists_eq_right, exists_eq_left', Option.filter_none,
    Option.filter_eq_some_iff, Option.filter_eq_none_iff, forall_eq', not_false_eq_true,
    Bool.decide_and, Option.some.injEq, AEOutput.received.injEq, Bool.and_self_left,
    Sum.inl.injEq, Sum.inr.injEq, AEBackR.pendingSend.injEq, Option.map_eq_some_iff,
    Option.map_eq_none_iff, and_false, decide_true, decide_false, and_self, Bool.false_eq_true,
    AEBackPending.leakage.injEq, AEBackPending.plaintext.injEq, List.lookup_nil,
    Option.isSome_none, List.lookup_cons_self, Option.isSome_some, List.lookup_singleton,
    List.cons_beq_cons, beq_true, BEq.rfl, Bool.and_true, Bool.and_self, Prod.map_fst,
    Prod.map_snd, id_eq]))

private abbrev faeSpec :=
  execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR)
private abbrev realAESpec :=
  execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
private abbrev qFae (q : (Fin 2 × AEInput) ⊕ RoutedNetQ 2 AEInput AEBackQ) :
    ProbOracleComp faeSpec (faeSpec q) :=
  ProbOracleComp.query (spec := faeSpec) q
private abbrev qReal (q : (Fin 2 × AEInput) ⊕ RoutedNetQ 2 AEInput AENetQ) :
    ProbOracleComp realAESpec (realAESpec q) :=
  ProbOracleComp.query (spec := realAESpec) q

private def faeHonestSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inl (0, .send [true]))
    let r0 ← qFae (.inr (.inr .readPendingSend))
    let _ ← qFae (.inl (0, .send [true, false]))
    let r1 ← qFae (.inr (.inr .readPendingSend))
    let _ ← qFae (.inr (.inr (.deliverSend [true, true])))
    let _ ← qFae (.inr (.inr (.deliverRecv [true, true] none)))
    let p1 ← qFae (.inl (1, .poll))
    let _ ← qFae (.inr (.inr (.deliverRecv [true, true] none)))
    let p2 ← qFae (.inl (1, .poll))
    let _ ← qFae (.inl (0, .send [false, true]))
    let _ ← qFae (.inr (.inr (.deliverSend [true, true])))
    let _ ← qFae (.inr (.inr (.deliverRecv [true, true] none)))
    let p3 ← qFae (.inl (1, .poll))
    let _ ← qFae (.inr (.inr (.deliverRecv [false, false] (some [false, false]))))
    let p4 ← qFae (.inl (1, .poll))
    return decide (r0 = Sum.inr (.pendingSend none) ∧
      r1 = Sum.inr (.pendingSend (some (.leakage 2))) ∧
      p1 = some (.received (some [true, false])) ∧ p2 = some (.received (some [true, false])) ∧
      p3 = some (.received (some [true, false])) ∧ p4 = some (.received none))

/-- Concrete honest (`C = ∅`) execution of `faeFixedLen`: wrong-length filtering, length-only
leakage, replay tolerance, first-write-wins collision immutability, and immediate-poll rejection. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) ∅ faeHonestSchedule 2 []).eval =
    PMF.pure true := by unfold faeHonestSchedule qFae; run_fae

private def faeLateRegSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inr (.inr (.deliverRecv [false, true] none)))
    let _ ← qFae (.inl (0, .send [true, false]))
    let _ ← qFae (.inr (.inr (.deliverSend [false, true])))
    let p ← qFae (.inl (1, .poll))
    return decide (p = some (.received (some [true, false])))

/-- Late-registration freshness distinction under `C = ∅`: registering an initially unknown
ciphertext between `deliverRecv` and `poll` opens the pending slot to the registered message. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) ∅ faeLateRegSchedule 2 []).eval =
    PMF.pure true := by unfold faeLateRegSchedule qFae; run_fae

private def faeCorruptSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inl (0, .send [true, false]))
    let r ← qFae (.inr (.inr .readPendingSend))
    let _ ← qFae (.inr (.inr (.deliverRecv [false] (some [false, true]))))
    let p ← qFae (.inr (.inl (1, .poll)))
    return decide (r = Sum.inr (.pendingSend (some (.plaintext [true, false]))) ∧
      p = Sum.inl (some (.received (some [false, true]))))

/-- Corrupted (`C = {1}`) behavior of `faeFixedLen`: plaintext leakage and valid-length delivery. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1} faeCorruptSchedule 2 []).eval =
    PMF.pure true := by unfold faeCorruptSchedule qFae; run_fae

private def faeCorruptInvalidLenSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inr (.inr (.deliverRecv [false] (some [true]))))
    let p ← qFae (.inr (.inl (1, .poll)))
    return decide (p = Sum.inl (some (.received none)))

/-- Corrupted (`C = {1}`) `deliverRecv` filters out invalid-length payloads on `faeFixedLen`. -/
example :
    (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1}
      faeCorruptInvalidLenSchedule 2 []).eval = PMF.pure true := by
  unfold faeCorruptInvalidLenSchedule qFae; run_fae

private def honestAESchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let k? ← qReal (.inr (.inr .getKey))
    let _ ← qReal (.inl (0, .send [true, false]))
    let c? ← qReal (.inr (.inr .deliverSend))
    match (c? : RoutedNetR AEOutput AENetR) with
    | Sum.inr (some c) =>
      let _ ← qReal (.inr (.inr (.deliverRecv c)))
      let pGood ← qReal (.inl (1, .poll))
      let _ ← qReal (.inr (.inr (.deliverRecv [false, true, false])))
      let pBad ← qReal (.inl (1, .poll))
      return decide (k? = Sum.inr none ∧ pGood = some (.received (some [true, false])) ∧
        pBad = some (.received none))
    | _ => return false

local macro "run_real_ae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, aeProtocol, RealAEState.partyStep,
    RealAEState.netStep, taggedCipher_keyGen, taggedCipher_encrypt, taggedCipher_decrypt,
    SymmetricCipher.decryptChecked, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, Machine.closeProgram_sample, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_map, Machine.runFrom_pure, StateT.run_map, StateT.run,
    stateT_map_apply, map_pure, bind_pure_comp, ProbOracleComp.sample_pure, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
    List.reduceReplicate, Fin.isValue, Finset.not_nonempty_empty, Finset.singleton_nonempty,
    Finset.notMem_empty, Finset.mem_singleton, one_ne_zero, ↓reduceIte, ↓dreduceIte,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, BEq.rfl, Bool.and_true,
    Bool.true_and, Option.isNone_iff_eq_none, Bool.and_eq_true, beq_iff_eq, Bool.decide_and,
    decide_true, Function.comp_apply, Prod.map_apply, Prod.map_snd, id_eq, Option.filter_none,
    Option.some.injEq, AEOutput.received.injEq, Option.filter_eq_some_iff, Sum.inr.injEq,
    and_self]))

/-- Real `aeProtocol taggedCipher` passes all honest checks. -/
example : (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅ honestAESchedule 2 []).eval =
    PMF.pure true := by unfold honestAESchedule qReal; run_real_ae

/-- Ideal `faeFixedLen` + `aeSim taggedCipher` passes all honest functional checks. -/
example :
    (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅
      honestAESchedule 2 []).eval = PMF.pure true := by
  simp only [exec, execMachine, compSim, dummyAdversary, Machine.run_comp, Machine.liftRight_comp,
    Machine.liftRight_id, Machine.link_comp, Machine.link_id]
  simp only [Machine.link, Machine.liftRight, honestAESchedule, qReal, aeSim, aeSimOf,
    taggedCipher_keyGen, taggedCipher_encrypt, Machine.runFrom_bind, Machine.runFrom_query,
    ProbOracleComp.sample_pure]
  simp only [Machine.run, Machine.link, faeFixedLen, fae, AEState.input, Fin.isValue,
    Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, AEReady1.resolve, AEState.backdoor,
    insertTableIfAbsent, List.lookup_isSome_iff, Prod.exists, exists_and_right, exists_eq_right',
    IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, corruptRouter,
    Finset.notMem_empty, ↓dreduceIte, Finset.not_nonempty_empty, decide_false, List.reduceReplicate,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure, StateT.lift,
    bind_pure_comp, pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Bool.decide_and, bind_assoc, bind_map_left, decide_true, Bool.true_and, map_bind,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, taggedCipher_keyLenBound_two,
    Machine.runFrom_bind, Machine.runFrom_query, routeNet_inr, stateT_map_apply, map_pure,
    Prod.map_apply, id_eq, Machine.runFrom_map, Functor.map_map, Prod.map_fst, and_self,
    Option.map_some, Machine.liftRightProgram_map, List.lookup_nil, Option.isSome_none,
    Option.filter_none, one_ne_zero, Option.some.injEq, AEOutput.received.injEq,
    List.lookup_cons_self, List.lookup_singleton, List.cons_beq_cons, beq_true, beq_false,
    Bool.not_true, BEq.rfl, Bool.and_true, Bool.and_self, Machine.closeProgram_pure,
    ProbComp.eval_pure]

/-! ### Honest-case `1:1` reduction bridge and unit-advantage separation -/

private def distinguishEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let _ ← qReal (.inl (0, .send [true, false]))
    let c? ← qReal (.inr (.inr .deliverSend))
    return decide (c? = Sum.inr (some [true, true, false]))

/-- Real/ideal unit-advantage equality for `distinguishEnv` on the non-hiding `taggedCipher` at
`κ = 2`, `C = ∅`, both in UC execution and through `ucToAEAdversary`. -/
private theorem distinguishEnv_uc_and_ae_advantage :
    Game.advantage
      (Computational.sampled (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅
        distinguishEnv) (fun _ => pure []) 2)
      (Computational.sampled (exec faeFixedLen.toProtocol
        (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅ distinguishEnv)
        (fun _ => pure []) 2) = 1 ∧
    Game.advantage
      (ProbComp.eval (taggedCipher.aeRealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2))
      (ProbComp.eval (taggedCipher.aeIdealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2)) = 1 := by
  have hReal : Computational.sampled
      (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅ distinguishEnv)
      (fun _ => pure []) 2 = PMF.pure true := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    unfold distinguishEnv qReal; run_real_ae
  have hIdeal : Computational.sampled
      (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅
        distinguishEnv) (fun _ => pure []) 2 = PMF.pure false := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    simp only [exec, execMachine, compSim, dummyAdversary, Machine.run_comp,
      Machine.liftRight_comp, Machine.liftRight_id, Machine.link_comp, Machine.link_id]
    simp only [Machine.link, Machine.liftRight, distinguishEnv, qReal, aeSim, aeSimOf,
      taggedCipher_keyGen, taggedCipher_encrypt, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, ProbOracleComp.sample_pure]
    simp only [Machine.run, Machine.link, faeFixedLen, fae, AEState.input, Fin.isValue,
      Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, AEReady1.resolve, AEState.backdoor,
      insertTableIfAbsent, List.lookup_isSome_iff, Prod.exists, exists_and_right, exists_eq_right',
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, corruptRouter,
      Finset.notMem_empty, ↓dreduceIte, Finset.not_nonempty_empty, decide_false,
      List.reduceReplicate, StateT.lift, bind_pure_comp, pure_bind, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, map_bind, bind_map_left, Functor.map_map, List.length_cons,
      List.length_nil, zero_add, Nat.reduceAdd, taggedCipher_keyLenBound_two, ↓reduceIte,
      Machine.runFrom_bind, Machine.runFrom_query, routeNet_inr, stateT_map_apply, map_pure,
      Prod.map_apply, id_eq, Machine.runFrom_map, Prod.map_fst, and_self, Bool.false_eq_true,
      Option.map_some, Machine.liftRightProgram_map, List.lookup_nil, Option.isSome_none,
      Sum.inr.injEq, Option.some.injEq, List.cons.injEq, and_true, and_false,
      Machine.closeProgram_pure, ProbComp.eval_pure]
  have hUC : Game.advantage
      (Computational.sampled (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅
        distinguishEnv) (fun _ => pure []) 2)
      (Computational.sampled (exec faeFixedLen.toProtocol
        (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅ distinguishEnv)
        (fun _ => pure []) 2) = 1 := by
    rw [hReal, hIdeal]; simp [Game.advantage, Game.succProbability]
  refine ⟨hUC, ?_⟩
  rw [← advantage_uc_ae_eq_realIdealAE taggedCipher (fun n => n + 1) taggedCipher_ctLenLE]
  exact hUC

/-- Distinguisher checking whether the emitted ciphertext equals `true :: [true, false]` achieves
advantage `1` on the non-hiding `taggedCipher`, matched identically by `ucToAEAdversary` via
`advantage_uc_ae_eq_realIdealAE`. -/
example :
    Game.advantage
      (ProbComp.eval (taggedCipher.aeRealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2))
      (ProbComp.eval (taggedCipher.aeIdealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2)) = 1 :=
  distinguishEnv_uc_and_ae_advantage.2

/-! ### Corrupted-party concrete execution (`C = {0}`) -/

private def corrupt0Schedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let k? ← qReal (.inr (.inr .getKey))
    let _ ← qReal (.inr (.inl (0, .send [true, false])))
    let c? ← qReal (.inr (.inr .deliverSend))
    let _ ← qReal (.inr (.inr (.deliverRecv [true, false, true])))
    let p1 ← qReal (.inl (1, .poll))
    return decide (k? = Sum.inr (some [true, true]) ∧ c? = Sum.inr (some [true, true, false]) ∧
      p1 = some (.received (some [false, true])))

/-- Real and ideal worlds both evaluate to `PMF.pure true` for `C = {0}` and coincide via
`eval_exec_aeProtocol_of_nonempty`. -/
example :
    (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0} corrupt0Schedule 2 []).eval =
      PMF.pure true ∧
    (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) {0}
      corrupt0Schedule 2 []).eval = PMF.pure true := by
  have hReal : (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0}
      corrupt0Schedule 2 []).eval = PMF.pure true := by unfold corrupt0Schedule qReal; run_real_ae
  refine ⟨hReal, ?_⟩
  rw [← eval_exec_aeProtocol_of_nonempty taggedCipher (dummyAdversary 2 _ _)
    (by simp : ({0} : Finset (Fin 2)).Nonempty) corrupt0Schedule 2 []]; exact hReal

/-! ### Non-dummy strict-PPT adversary admission and `AdversaryCap` -/

private def unitNetControlPort : WordPort Unit AENetR where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encSilentOption encBits
  replyDecoder := Decoder.option Decoder.bits

private def keyProbeAdv :
    ExecAdversary 2 AEInput AEOutput AENetQ AENetR Unit AENetR :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun () () => do
      match ← ProbOracleComp.query (spec := netSpec _ _) (.inr .getKey) with
      | .inr r => pure (r, ())
      | .inl _ => pure (none, ())
  }

private theorem keyProbeAdv_isPPT : keyProbeAdv.IsPPT aeRealNetPort unitNetControlPort := by
  let Call := PPTParam 2 × ((WordInterface.net unitNetControlPort).Channel × List Bool) × List Bool
  let encC : Call ↪ List Bool :=
    encHandlerCall (encPPTParam 2)
      (encFinite (WordInterface.net unitNetControlPort).Channel) encBits
  have hRb : ComputableInPolyTime (fun x : Call => x.1.replyBound) encC encUnary :=
    encPPTParam_replyBound_polyTime 2 (ComputableInPolyTime.fst _ _)
  have hDec :
      ComputableInPolyTime (fun z : Call × List Bool => aeRealNetPort.replyDecoder.decode z.2)
      (encProd encC encBits) (encSum aePartyPort.reply (encSilentOption encBits)) :=
    (aeRealNetPort.replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd encC encBits)).of_enc_eq fun _ => by
        simp [aeRealNetPort, WordPort.sum, aeNetPort]
  have hPost : ComputableInPolyTime (fun z : Call × List Bool =>
      match aeRealNetPort.replyDecoder.decode z.2 with
      | .inr r => (unitNetControlPort.reply r, encUnit ())
      | .inl _ => (unitNetControlPort.reply none, encUnit ()))
      (encProd encC encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.sumElimWithInput
      (left := fun _ (_ : Option AEOutput) => (unitNetControlPort.reply none, encUnit ()))
      (right := fun _ (r : Option (List Bool)) => (unitNetControlPort.reply r, encUnit ()))
      hDec (ComputableInPolyTime.const (unitNetControlPort.reply none, encUnit ()))
      ((ComputableInPolyTime.snd (encProd encC encBits)
        (encSilentOption encBits)).encoding_comp.prod
        (ComputableInPolyTime.const (encUnit ())))).of_enc_eq fun z => by
          cases aeRealNetPort.replyDecoder.decode z.2 <;> rfl
  have hHandle : IsOraclePPTOn (Operation := (WordInterface.net aeRealNetPort).Channel)
      encC (encProd encBits encBits)
      (fun x => wordHandle keyProbeAdv (WordInterface.net aeRealNetPort)
        (WordInterface.net unitNetControlPort) (fun _ _ => WordCodec.ofDecoder Decoder.unit)
        x.1 x.2.1 x.2.2) :=
    ((IsOraclePPTOn.query_take () (ComputableInPolyTime.const (aeRealNetPort.query (.inr .getKey)))
      hRb).map_with (f := fun _ w => match aeRealNetPort.replyDecoder.decode w with
        | .inr r => (unitNetControlPort.reply r, encUnit ())
        | .inl _ => (unitNetControlPort.reply none, encUnit ())) hPost).congr
      fun ⟨p, ⟨⟨⟩, req⟩, st⟩ _ oracle s => by
        dsimp only [wordHandle, keyProbeAdv, WordCodec.ofDecoder, Decoder.unit, WordInterface.net,
          StateT.run]
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          PMF.bind_map, Function.comp_def, Prod.map, id_eq]
        rw [PMF.map]; congr 1; funext ⟨w, s'⟩
        dsimp only [Function.comp_def, Prod.map, id_eq]
        cases aeRealNetPort.replyDecoder.decode (List.take p.replyBound w) <;>
          simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
            Prod.map, id_eq] <;> rfl
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.unit
    init := (ComputableInPolyTime.const (encUnit ())).isPPTOn.congr fun _ => by
      simp [keyProbeAdv]; rfl
    handle := hHandle
    normalize := ComputableInPolyTime.const (encUnit ())
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p ⟨⟨⟩, req⟩ () ⟨r, s'⟩ hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨⟨_, ⟨⟩⟩, _, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      cases (Prod.mk.inj hEq).2; simp }⟩

private theorem keyProbeAdv_isReplyBounded :
    Machine.IsReplyBounded keyProbeAdv
      (WordInterface.net aeRealNetPort) (WordInterface.net unitNetControlPort) := by
  obtain ⟨bTake, hbTake_poly, hbTake⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net aeRealNetPort)
  refine ⟨bTake, hbTake_poly, fun p () () x hx => ?_⟩
  dsimp only [keyProbeAdv, StateT.run] at hx
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.net] at hx
  obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  obtain ⟨t, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
  cases hr' : aeRealNetPort.replyDecoder.decode (List.take p.replyBound w) with
  | inl _ =>
    simp only [hr', ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    simp [WordInterface.net, unitNetControlPort]
  | inr o =>
    simp only [hr', ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have h1 := hbTake p (.inr .getKey) w
    dsimp only [WordInterface.net] at h1; rw [hr'] at h1
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, unitNetControlPort,
      encSum_inr, List.length_cons] at h1 ⊢; omega

private theorem keyProbeAdv_cap (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput Unit AENetR) :
    Computational.AdversaryCap aePartyPort aeRealNetPort unitNetControlPort keyProbeAdv C Z :=
  Computational.ReplyCap.of_global Z C keyProbeAdv_isReplyBounded.liftRight

/-- Non-dummy strict-PPT adversary `keyProbeAdv` on custom control port `unitNetControlPort`
is admitted by `emulatesOn_aeProtocol` (using `keyProbeAdv_cap` when `C = ∅`, and without needing
any reply cap when `C.Nonempty`). -/
example (E : SymmetricCipher) (hAE : E.RealIdealAE)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Unit AENetR)
    (hZ : Z.IsPPT aePartyPort unitNetControlPort) :
    ∃ S, Computational.Close (exec (aeProtocol E) keyProbeAdv C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_aeProtocol E unitNetControlPort hAE keyProbeAdv
    ⟨keyProbeAdv_isPPT, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, fun _ => keyProbeAdv_cap C Z⟩⟩

/-! ### Concrete `1:1` query-bounded UC bounds and `C = ∅` non-vacuity -/

private theorem distinguishEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    (distinguishEnv κ z).IsQueryBounded 2 := by
  unfold distinguishEnv qReal
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)

/-- Applying `uc_ae_indistinguishableWithin_of_queryWithin` on `C = ∅` with the evaluated
`2`-query tester `distinguishEnv` gives a `2`-query `ucToAEAdversary` for arbitrary `aux` and
refutes `1 / 2`-security for `taggedCipher`. -/
example (aux : List Bool) :
    (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
      (fun _ => pure []) 2 aux).IsQueryBounded 2 ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (taggedCipher.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (taggedCipher.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) (fun _ _ => (1 / 2 : NNReal)) := by
  have hqA : ∀ z ∈ (ProbComp.eval (pure [] : ProbComp (List Bool))).support,
      (absorbAdversary ∅ (dummyAdversary 2 _ _) distinguishEnv 2 z).IsQueryBounded 2 :=
    fun z _ => by simpa only [absorbAdversary_dummy] using distinguishEnv_isQueryBounded 2 z
  refine ⟨isQueryBounded_ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _)
      distinguishEnv (fun _ => pure []) 2 2 aux hqA, fun hAE => ?_⟩
  have huc := uc_ae_indistinguishableWithin_of_queryWithin hAE (dummyAdversary 2 _ _) ∅
    2 2 (distinguishEnv, fun _ => pure []) (fun _ => hqA)
  dsimp only at huc
  rw [distinguishEnv_uc_and_ae_advantage.1] at huc
  have hlt : (1 : ℝ) ≤ 1 / 2 := by simpa using NNReal.coe_le_coe.mpr huc
  norm_num at hlt

/-- External-`module` unfolding witness for `@[expose]` on `aeConfAttack` and `aeForgeAttack` in
`AuthenticatedEncryptionConcrete.lean`: under plain `import`, both two-query attack environments
unfold definitionally to their exact `do` blocks. -/
example (κ : ℕ) (z : List Bool) :
    aeConfAttack κ z =
      (do
        let _ ← queryParty (n := 2) (In := AEChallengeInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEChallengeInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          0 (.sendPair (List.replicate κ false) (List.replicate κ true))
        let r ← queryAdv (n := 2) (In := AEChallengeInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEChallengeInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          (.inr .readPendingSend)
        pure <| decide (r = .inr (.pendingSend (some (.plaintext (List.replicate κ false)))))) ∧
    aeForgeAttack κ z =
      (do
        let _ ← queryAdv (n := 2) (In := AEInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          (.inr (.deliverRecv [] (some [true])))
        let _ ← queryParty (n := 2) (In := AEInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          1 .poll
        pure true) :=
  ⟨rfl, rfl⟩

end CslibFrontierTests.Crypto.UCSymmetricAE
