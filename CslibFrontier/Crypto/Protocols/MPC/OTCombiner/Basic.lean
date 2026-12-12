/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Leaky Candidate OT Oracles and Ideal Unwrapping

This module defines the passive leaky candidate `k`-parallel 1-out-of-2 oblivious transfer (OT)
oracle interface shared by all OT combiners in `Cslib.Crypto.Protocols.MPC`, together with the
single-call identity wrapper (`singleLeakyOTProtocol`) and the leakage-stripping wrapper
(`unleakOTProtocol`).

## Main definitions

* `OTLeakage`, `OTLeakage.senderPrivate`, `OTLeakage.receiverPrivate`: leakage profiles for
  functionally correct candidate OT oracles (`.ideal`, `.senderLeaky`, `.receiverLeaky`,
  `.bothLeaky`).
* `leakyBatchOTSpec`, `candidateOTAnswer`, `otBehaviorWorld`: multi-oracle specification and
  deterministic memoryless world modeling candidate OT oracles with per-oracle leakage `mode`.
* `singleOTSchedule`, `singleLeakyOTProtocol`, `singleLeakyOTSim`: single-call identity wrapper
  forwarding queries directly to candidate `op : Op`.
* `unleakOTProtocol`, `unleakOTSim`: single-call wrapper stripping the leakage fields to realize
  `batchOTFunctionality k L`.

## Main results

* `evalWith_singleLeakyOTProtocol`, `perfectSemiHonestPrivate_singleLeakyOT`: exact joint
  view-and-output evaluation and trivial simulation for `singleLeakyOTProtocol`.
* `evalWith_unleakOTProtocol`, `perfectSemiHonestPrivate_unleakOT`: exact joint view-and-output
  evaluation and full 4-coalition `PerfectSemiHonestPrivate` for `unleakOTProtocol` when
  `mode op = .ideal`.
* `mem_support_realJoint_unleakOT_compose`: composition-support lemma for leakage counterexamples.

## Implementation notes

* `candidateOTAnswer_zero` and `candidateOTAnswer_one` are registered as `@[simp]` normal-form
  lemmas so combiner proofs simplify slot-0 and slot-1 candidate oracle outputs without unfolding
  `Fin.cases`.
* `evalWith_singleOT_steps` factors the shared single-oracle execution semantics of
  `singleLeakyOTProtocol` and `unleakOTProtocol` directly over `Round.receivedOracleRefl` and
  `Round.deliverOracle_refl_eq`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### Candidate OT leakage profiles and oracle world -/

/-- Leakage profile of a functionally correct candidate OT oracle. -/
inductive OTLeakage where
  /-- Ideal OT: leaks nothing to either party. -/
  | ideal
  /-- Leaks all sender message tables `q 0` to the receiver (slot `1`). -/
  | senderLeaky
  /-- Leaks all receiver choice bits `q 1` to the sender (slot `0`). -/
  | receiverLeaky
  /-- Leaks both `q 1` to slot `0` and `q 0` to slot `1`. -/
  | bothLeaky
  deriving DecidableEq, Repr

/-- Whether `mode` hides unchosen sender inputs from the receiver (`slot 1`). -/
@[expose] def OTLeakage.senderPrivate : OTLeakage → Bool
  | .ideal => true
  | .receiverLeaky => true
  | .senderLeaky => false
  | .bothLeaky => false

/-- Whether `mode` hides receiver choice bits from the sender (`slot 0`). -/
@[expose] def OTLeakage.receiverPrivate : OTLeakage → Bool
  | .ideal => true
  | .senderLeaky => true
  | .receiverLeaky => false
  | .bothLeaky => false

/-- Multi-oracle specification for candidate `k`-parallel 1-out-of-2 OT oracles indexed by
`op : Op`, returning optional choice-bit leakage to slot `0` and chosen outputs paired with
optional full-table leakage to slot `1`. -/
@[expose, reducible] def leakyBatchOTSpec (Op : Type) (k : ℕ) (L : Type) : MultiOracleSpec where
  Op := Op
  arity _ := 2
  Query _ := (batchOTSpec k L).Query ()
  Answer _ :=
    Fin.cases (Option (Fin k → Bool)) (fun _ => (Fin k → L) × Option (Fin k → Bool → L))

section CandidateAnswer

variable {k : ℕ} {L : Type}

/-- Deterministic answer of a candidate OT oracle with leakage profile `mode`. -/
@[expose] def candidateOTAnswer (mode : OTLeakage)
    (q : (s : Fin 2) → (batchOTSpec k L).Query () s) (s : Fin 2) :
    (leakyBatchOTSpec Unit k L).Answer () s :=
  let chosen : Fin k → L := fun j => q 0 j (q 1 j)
  let leak0 : Option (Fin k → Bool) := if mode.receiverPrivate then none else some (q 1)
  let leak1 : Option (Fin k → Bool → L) := if mode.senderPrivate then none else some (q 0)
  Fin.cases leak0 (fun _ => (chosen, leak1)) s

/-- Sender (slot `0`) answer of `candidateOTAnswer`: choice-bit leakage iff not receiver-private. -/
@[simp] theorem candidateOTAnswer_zero (mode : OTLeakage)
    (q : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    candidateOTAnswer mode q 0 = if mode.receiverPrivate then none else some (q 1) := rfl

/-- Receiver (slot `1`) answer of `candidateOTAnswer`: chosen messages plus optional full table. -/
@[simp] theorem candidateOTAnswer_one (mode : OTLeakage)
    (q : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    candidateOTAnswer mode q 1 =
      (fun j => q 0 j (q 1 j), if mode.senderPrivate then none else some (q 0)) := rfl

end CandidateAnswer

/-- Memoryless candidate OT world with per-oracle leakage `mode : Op → OTLeakage`. -/
@[expose] def otBehaviorWorld {Op : Type} (k : ℕ) (L : Type) (mode : Op → OTLeakage) :
    MultiOracleWorld (leakyBatchOTSpec Op k L) :=
  fun op q => pure (candidateOTAnswer (mode op) q)

/-! ### Single-call identity wrapper and ideal unwrapping -/

/-- Single-round oracle schedule calling `op : Op` on parties `0` and `1`. -/
@[expose, reducible] def singleOTSchedule (Op : Type) (op : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [Round.oracle op (Function.Embedding.refl (Fin 2))]

/-- Shared query adapter forwarding party `s`'s state across `Function.Embedding.refl (Fin 2)`. -/
private def singleOTQuery (k : ℕ) (L : Type) (s : Fin 2)
    (st : (batchOTSpec k L).Query () ((Function.Embedding.refl (Fin 2)) s) × Unit) :
    (batchOTSpec k L).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  hrefl ▸ st.fst

private theorem singleOTQuery_refl {k : ℕ} {L : Type}
    (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    (fun s => singleOTQuery k L s (x ((Function.Embedding.refl (Fin 2)) s), ())) = x :=
  funext fun s => by fin_cases s <;> rfl

private theorem evalWith_singleOT_steps {Op : Type} {op : Op} {k : ℕ} {L : Type}
    {Out : Fin 2 → Type}
    (done : (i : Fin 2) →
      ((batchOTSpec k L).Query () i × Unit) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
          (Function.Embedding.refl (Fin 2))).Received i →
      Out i)
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k L).Query () s)
    (ansf : (i : Fin 2) → Out i)
    (hans : ∀ i : Fin 2, done i ((x i, ()),
      Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) i
        (candidateOTAnswer (mode op) x i)) = ansf i) :
    ({ sampleCoins := fun _ => pure ()
       steps := .oracle (singleOTQuery k L) (.done done) } :
      Protocol 2 (leakyBatchOTSpec Op k L) (singleOTSchedule Op op k L)
        ((batchOTSpec k L).Query ()) (fun _ => Unit) Out).evalWith
      (otBehaviorWorld k L mode) x =
      PMF.pure
        (fun i : Fin 2 =>
          ⟨x i, (),
            (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) i
              (candidateOTAnswer (mode op) x i), ())⟩,
         ansf) := by
  rw [Protocol.evalWith_eq]
  simp only [ProbComp.eval_pi_pure, Steps.evalWith_oracle, Steps.evalWith_done,
    otBehaviorWorld, pmf_norm]
  simp only [singleOTQuery_refl, pmf_norm]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact PartyView.ext rfl rfl
      (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k L) (op := op)
        (candidateOTAnswer (mode op) x) i) rfl)
  · dsimp only [Protocol.outputOfView, Steps.outputAt]
    rw [Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k L) (op := op)
      (candidateOTAnswer (mode op) x) i]
    exact hans i

section SingleOT

variable (Op : Type) (op : Op) (k : ℕ) (L : Type)

/-- Identity single-call wrapper passing queries straight through to candidate `op : Op`. -/
def singleLeakyOTProtocol :
    Protocol 2 (leakyBatchOTSpec Op k L) (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((leakyBatchOTSpec Unit k L).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (singleOTQuery k L) <|
      .done fun i st =>
        let (_, ans) := st
        match i with
        | ⟨0, _⟩ => ans 0 rfl
        | ⟨1, _⟩ => ans 1 rfl

/-- Coalition simulator for `singleLeakyOTProtocol`. -/
@[expose] def singleLeakyOTSim (I : Finset (Fin 2)) :
    CoalitionSimulator (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((leakyBatchOTSpec Unit k L).Answer ()) I :=
  fun xI yI =>
    pure fun i =>
      ⟨xI i, (),
        (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) i.val
          (yI i : (leakyBatchOTSpec Op k L).Answer op i.val), ())⟩

/-- Exact joint view-and-output evaluation of `singleLeakyOTProtocol` under `otBehaviorWorld`. -/
theorem evalWith_singleLeakyOTProtocol
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    (singleLeakyOTProtocol Op op k L).evalWith (otBehaviorWorld k L mode) x =
      PMF.pure
        (fun i : Fin 2 =>
          ⟨x i, (),
            (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) i
              (candidateOTAnswer (mode op) x i), ())⟩,
         candidateOTAnswer (mode op) x) :=
  evalWith_singleOT_steps _ mode x _ fun i => by fin_cases i <;> rfl

/-- `singleLeakyOTProtocol Op op k L` trivially realizes `otBehaviorWorld k L mode op`. -/
theorem perfectSemiHonestPrivate_singleLeakyOT (mode : Op → OTLeakage) :
    PerfectSemiHonestPrivate (singleLeakyOTProtocol Op op k L) (otBehaviorWorld k L mode)
      (fun q => otBehaviorWorld k L mode op q) (singleLeakyOTSim Op op k L) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    simp only [singleLeakyOTSim, evalWith_singleLeakyOTProtocol, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · intro x r hr
    rw [evalWith_singleLeakyOTProtocol] at hr
    supp_cases hr
    rfl

/-- Single-round protocol unwrapping an ideal `leakyBatchOTSpec` oracle into `batchOTFunctionality`
by discarding the auxiliary leakage slots. -/
def unleakOTProtocol :
    Protocol 2 (leakyBatchOTSpec Op k L) (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((batchOTSpec k L).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (singleOTQuery k L) <|
      .done fun i st =>
        let (_, ans) := st
        match i with
        | ⟨0, _⟩ => ()
        | ⟨1, _⟩ => (ans 1 rfl).fst

/-- Coalition simulator for `unleakOTProtocol` when the underlying oracle does not leak to the
corrupted party. -/
@[expose] def unleakOTSim (I : Finset (Fin 2)) :
    CoalitionSimulator (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((batchOTSpec k L).Answer ()) I :=
  fun xI yI =>
    pure fun i =>
      match i with
      | ⟨⟨0, _⟩, h0⟩ =>
        ⟨xI ⟨0, h0⟩, (),
          (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) 0
            (none : (leakyBatchOTSpec Op k L).Answer op 0), ())⟩
      | ⟨⟨1, _⟩, h1⟩ =>
        ⟨xI ⟨1, h1⟩, (),
          (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) 1
            ((yI ⟨1, h1⟩, none) : (leakyBatchOTSpec Op k L).Answer op 1), ())⟩

/-- Exact joint view-and-output evaluation of `unleakOTProtocol` under `otBehaviorWorld`. -/
theorem evalWith_unleakOTProtocol
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    (unleakOTProtocol Op op k L).evalWith (otBehaviorWorld k L mode) x =
      PMF.pure
        (fun i : Fin 2 =>
          ⟨x i, (),
            (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k L) (op := op) i
              (candidateOTAnswer (mode op) x i), ())⟩,
         batchOTAnswer x) :=
  evalWith_singleOT_steps _ mode x _ fun i => by fin_cases i <;> rfl

/-- When `mode op = .ideal`, `unleakOTProtocol` is fully `PerfectSemiHonestPrivate` for
`batchOTFunctionality k L`. -/
theorem perfectSemiHonestPrivate_unleakOT
    (mode : Op → OTLeakage) (hideal : mode op = .ideal) :
    PerfectSemiHonestPrivate (unleakOTProtocol Op op k L) (otBehaviorWorld k L mode)
      (batchOTFunctionality k L) (unleakOTSim Op op k L) := by
  intro I x
  rw [idealJoint, Protocol.realJoint, evalWith_unleakOTProtocol]
  simp only [batchOTFunctionality, Functionality.ofDeterministic, unleakOTSim, pure_bind,
    ProbComp.eval_pure, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
  fin_cases i
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    rw [hideal]
    rfl
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    rw [hideal]
    rfl

end SingleOT

/-- Unpacks a supported real execution of `(unleakOTProtocol Unit () k L).compose (fun _ => P₂)`
into a supported execution of `P₂` with the corresponding lifted coalition views. -/
theorem mem_support_realJoint_unleakOT_compose {k : ℕ} {L : Type}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (P₂ : Protocol 2 spec₂ sc₂ ((batchOTSpec k L).Query ()) Coins₂
      ((leakyBatchOTSpec Unit k L).Answer ()))
    (W₂ : MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (s : Fin 2) → (batchOTSpec k L).Query () s)
    {vTop ansTop}
    (hTop : (vTop, ansTop) ∈
      (((unleakOTProtocol Unit () k L).compose (fun _ => P₂)).realJoint W₂ I x).support) :
    ∃ (vSub : (s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec k L).Query ()) Coins₂ sc₂ s.val)
      (ansSub : (s : Fin 2) → (leakyBatchOTSpec Unit k L).Answer () s),
      (vSub, ansSub) ∈ (P₂.realJoint W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) x).support ∧
        vTop = fun i =>
          ⟨x i.val,
            ((), (Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
              (fun s => (vSub s).coins) i, ())),
            Schedule.Received.append
              (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
                sc₂ (fun s => (vSub s).received) i) ()⟩ := by
  rw [Protocol.realJoint_compose_eq_kernelRun] at hTop
  simp only [unleakOTProtocol, ProbComp.eval_pi_pure, PMF.pure_bind, Composition.kernelRun,
    pmf_norm] at hTop
  obtain ⟨⟨vSub, ansSub⟩, hSub, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hTop
  rw [singleOTQuery_refl] at hSub
  exact ⟨vSub, ansSub, hSub, (Prod.mk.inj hEq).1.symm⟩

end Cslib.Crypto.Protocols.MPC
