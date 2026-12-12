/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# (1, 2)-Receiver-Privacy OT Combiner

This module formalizes the `(1, 2)`-receiver-privacy oblivious transfer combiner over any finite
additive commutative group `R`, using choice-bit splitting `c = xor b₀ b₁` and a 4-entry masked
payload table across two candidate OT oracles `op₀, op₁`.

## Main definitions

* `rcLeakage`: effective leakage profile of `receiverOTCombiner` on two candidate leakages `a, b`
  when both candidates are sender-private.
* `receiverOTSchedule`, `ReceiverOTSenderCoins`, `receiverOTCoins`, `receiverOTCombiner`,
  `receiverOTCombinerSim`: the 4-round `(1, 2)`-receiver-privacy combiner realizing
  `otBehaviorWorld` at leakage `rcLeakage`.
* `receiverBatchOTCombiner`: composed wrapper `unleakOTProtocol ∘ receiverOTCombiner` realizing
  `batchOTFunctionality k R`.

## Main results

* `rcLeakage_senderPrivate`, `rcLeakage_eq_ideal_iff`: algebraic characterizations of `rcLeakage`.
* `perfectSemiHonestPrivate_receiverOTCombiner`: full 4-coalition `PerfectSemiHonestPrivate`
  whenever both candidates are sender-private.
* `perfectSemiHonestPrivate_receiverBatchOTCombiner`: full `PerfectSemiHonestPrivate` realizing
  `batchOTFunctionality k R` when both candidates are sender-private and at least one is
  receiver-private.
* `mem_support_realJoint_receiverOTCombiner_compose`,
  `receiverOTCombiner_unchosen_of_not_senderPrivate`: composition-support and leakage extraction
  lemmas used by the `2×2` combiner counterexamples.

## Implementation notes

* `receiverOTMaskTable` takes a bundled `ReceiverOTSenderCoins k R` record rather than three loose
  pad tables, keeping `receiverOTMaskTable_shift` free of `let`-bindings in its statement.
* `receiverOTView1` retains optional full-table leakages `ml₀₀, ml₀₁, ml₁`, so
  `evalWith_receiverOTCombiner` holds unconditionally for arbitrary candidate leakage profiles
  `mode` and serves both the security proof (when `senderPrivate = true`) and the sender-leaky
  counterexample extraction (when `senderPrivate = false`).
* In `perfectSemiHonestPrivate_receiverOTCombiner`, each coalition branch resolves
  `receiverOTCombinerSim` via `dite_eq_left`/`dite_eq_right` and `pmf_norm`, avoiding over-squeezed
  `simp only` blocks while keeping the full 4-coalition privacy proof self-contained.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### Leakage algebra, schedule, and coin types -/

/-- Effective leakage of `receiverOTCombiner` on two candidate leakage profiles `a, b` when both
are sender-private: sender-privacy is always preserved, while receiver-privacy holds iff at least
one of `a` or `b` is receiver-private. -/
@[expose] def rcLeakage (a b : OTLeakage) : OTLeakage :=
  if a.receiverPrivate || b.receiverPrivate then .ideal else .receiverLeaky

theorem rcLeakage_senderPrivate (a b : OTLeakage) : (rcLeakage a b).senderPrivate = true := by
  unfold rcLeakage
  cases a.receiverPrivate <;> cases b.receiverPrivate <;> rfl

theorem rcLeakage_eq_ideal_iff (a b : OTLeakage) :
    rcLeakage a b = .ideal ↔ a.receiverPrivate = true ∨ b.receiverPrivate = true := by
  unfold rcLeakage
  cases ha : a.receiverPrivate <;> cases hb : b.receiverPrivate <;> simp

/-- Synchronous schedule of `receiverOTCombiner`: call `op₀` twice, call `op₁` once, then send
the 4-entry masked payload table from sender `0` to receiver `1`. -/
@[expose, reducible] def receiverOTSchedule (Op : Type) (op₀ op₁ : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [ .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₁ (Function.Embedding.refl (Fin 2)),
    .message 0 1 (Bool → Bool → Fin k → L) ]

/-- Sender `0`'s three independent additive pad tables `(r₀₀, r₀₁, t)` for
`receiverOTCombiner`. -/
@[ext] structure ReceiverOTSenderCoins (k : ℕ) (R : Type) where
  /-- Mask table for choice bit `0` in the first `op₀` call. -/
  r₀₀ : Fin k → Bool → R
  /-- Mask table for choice bit `1` in the second `op₀` call. -/
  r₀₁ : Fin k → Bool → R
  /-- Mask table for the third call `op₁` on masked bit `b₁ = c ⊕ b₀`. -/
  t : Fin k → Bool → R

noncomputable instance {k : ℕ} {R : Type} [Fintype R] : Fintype (ReceiverOTSenderCoins k R) :=
  Fintype.ofEquiv ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R))
    { toFun := fun (r₀₀, r₀₁, t) => ⟨r₀₀, r₀₁, t⟩
      invFun := fun s => (s.r₀₀, s.r₀₁, s.t)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance {k : ℕ} {R : Type} [Nonempty R] : Nonempty (ReceiverOTSenderCoins k R) :=
  ⟨⟨fun _ _ => Classical.arbitrary R, fun _ _ => Classical.arbitrary R,
    fun _ _ => Classical.arbitrary R⟩⟩

/-- Party coin type family for `receiverOTCombiner`: sender `0` samples `ReceiverOTSenderCoins`,
and receiver `1` samples one masking bit vector `b₀ : Fin k → Bool`. -/
@[expose, reducible] def receiverOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => ReceiverOTSenderCoins k R
  | ⟨1, _⟩ => Fin k → Bool

/-! ### Masked table, protocol steps, and canonical views -/

/-- Sender's 4-entry masked table for `receiverOTCombiner`. -/
private def receiverOTMaskTable {k : ℕ} {R : Type} [AddCommGroup R]
    (m : Fin k → Bool → R) (s : ReceiverOTSenderCoins k R) : Bool → Bool → Fin k → R :=
  fun u₀ u₁ j => m j (xor u₀ u₁) + (if u₁ then s.r₀₁ j u₀ else s.r₀₀ j u₀) + s.t j u₁

private def receiverOTQuery0 (k : ℕ) (R : Type) (s : Fin 2)
    (st : (batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (_, pads) => pads.r₀₀
  | ⟨1, _⟩, (_, b₀) => b₀

private def receiverOTQuery1 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) (s : Fin 2)
    (st : ((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, ((_, pads), _) => pads.r₀₁
  | ⟨1, _⟩, ((_, b₀), _) => b₀

private def receiverOTQuery2 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) (s : Fin 2)
    (st : (((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (((_, pads), _), _) => pads.t
  | ⟨1, _⟩, (((c, b₀), _), _) => fun j => xor (c j) (b₀ j)

section ReceiverSteps

variable {Op : Type} (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R]

/-- Output map for `receiverOTCombiner`: receiver unmasks the selected table entry. -/
private def receiverOTDone :
    (i : Fin 2) →
      (((((batchOTSpec k R).Query () i × receiverOTCoins k R i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₁
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.message (m := 2) (spec := leakyBatchOTSpec Op k R) 0 1
          (Bool → Bool → Fin k → R)).Received i →
      (leakyBatchOTSpec Unit k R).Answer () i
  | ⟨0, _⟩ => fun st =>
    let ((((_, rA0), rA1), rB), _) := st
    let a0 : Option (Fin k → Bool) := rA0 0 rfl
    let a1 : Option (Fin k → Bool) := rA1 0 rfl
    let l₀ : Option (Fin k → Bool) := a0 <|> a1
    let l₁ : Option (Fin k → Bool) := rB 0 rfl
    match l₀, l₁ with
    | some b₀, some b₁ => some (fun j => xor (b₀ j) (b₁ j))
    | _, _ => none
  | ⟨1, _⟩ => fun st =>
    let ((((stInit, rA0), rA1), rB), msg) := st
    let (c, b₀) := stInit
    let b₁ := fun j => xor (c j) (b₀ j)
    let z₀₀ := (rA0 1 rfl).fst
    let z₀₁ := (rA1 1 rfl).fst
    let z₁ := (rB 1 rfl).fst
    let table := msg rfl
    (fun j => table (b₀ j) (b₁ j) j - (if b₁ j then z₀₁ j else z₀₀ j) - z₁ j, none)

/-- Steps of `receiverOTCombiner`. -/
private def receiverOTSteps :
    Steps (fun i => (batchOTSpec k R).Query () i × receiverOTCoins k R i)
      ((leakyBatchOTSpec Unit k R).Answer ()) (receiverOTSchedule Op op₀ op₁ k R) :=
  @Steps.oracle 2 (leakyBatchOTSpec Op k R)
    (fun i => (batchOTSpec k R).Query () i × receiverOTCoins k R i)
    ((leakyBatchOTSpec Unit k R).Answer ()) op₀ (Function.Embedding.refl (Fin 2))
    [Round.oracle op₀ (Function.Embedding.refl (Fin 2)),
      Round.oracle op₁ (Function.Embedding.refl (Fin 2)),
      Round.message 0 1 (Bool → Bool → Fin k → R)]
    (receiverOTQuery0 k R)
    (@Steps.oracle 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
      op₀ (Function.Embedding.refl (Fin 2))
      [Round.oracle op₁ (Function.Embedding.refl (Fin 2)),
        Round.message 0 1 (Bool → Bool → Fin k → R)]
      (receiverOTQuery1 op₀ k R)
      (@Steps.oracle 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
        op₁ (Function.Embedding.refl (Fin 2))
        [Round.message 0 1 (Bool → Bool → Fin k → R)]
        (receiverOTQuery2 op₀ k R)
        (@Steps.message 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
          0 1 (Bool → Bool → Fin k → R) []
          (fun st =>
            let (((stInit, _), _), _) := st
            let (m, pads) := stInit
            receiverOTMaskTable m pads)
          (Steps.done (receiverOTDone op₀ op₁ k R)))))

end ReceiverSteps

section ReceiverViews

variable {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]

private def receiverOTView0 (m : (batchOTSpec k R).Query () 0) (pads : ReceiverOTSenderCoins k R)
    (l₀ l'₀ l₁ : Option (Fin k → Bool)) :
    PartyView ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      (receiverOTSchedule Op op₀ op₁ k R) 0 where
  input := m
  coins := pads
  received :=
    (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₀) 0 l₀,
     (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₀) 0 l'₀,
     (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₁) 0 l₁,
     (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
        (fun _ _ _ => 0) 0, ()))))

private def receiverOTView1 (c : (batchOTSpec k R).Query () 1) (b₀ : Fin k → Bool)
    (z₀₀ z₀₁ z₁ : Fin k → R) (ml₀₀ ml₀₁ ml₁ : Option (Fin k → Bool → R))
    (table : Bool → Bool → Fin k → R) :
    PartyView ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      (receiverOTSchedule Op op₀ op₁ k R) 1 where
  input := c
  coins := b₀
  received :=
    (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₀) 1 (z₀₀, ml₀₀),
     (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₀) 1 (z₀₁, ml₀₁),
     (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₁) 1 (z₁, ml₁),
     (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
        table 1, ()))))

/-- Canonical party views produced by `receiverOTCombiner` for coins `(pads, b₀)`. -/
private def receiverOTRealViews (mode₀ mode₁ : OTLeakage)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (p : ReceiverOTSenderCoins k R × (Fin k → Bool)) :
    (i : Fin 2) → PartyView ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      (receiverOTSchedule Op op₀ op₁ k R) i
  | 0 =>
    let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else some p.2
    let l₁ : Option (Fin k → Bool) :=
      if mode₁.receiverPrivate then none else some (fun j => xor (x 1 j) (p.2 j))
    receiverOTView0 (x 0) p.1 l₀ l₀ l₁
  | 1 =>
    let b₁ : Fin k → Bool := fun j => xor (x 1 j) (p.2 j)
    receiverOTView1 (x 1) p.2
      (fun j => p.1.r₀₀ j (p.2 j))
      (fun j => p.1.r₀₁ j (p.2 j))
      (fun j => p.1.t j (b₁ j))
      (if mode₀.senderPrivate then none else some p.1.r₀₀)
      (if mode₀.senderPrivate then none else some p.1.r₀₁)
      (if mode₁.senderPrivate then none else some p.1.t)
      (receiverOTMaskTable (x 0) p.1)

end ReceiverViews

/-! ### Uniform relabeling bijections for simulation -/

section ReceiverRelabel

variable {k : ℕ} {R : Type} [AddCommGroup R]

private def receiverOTShift (c : Fin k → Bool) (δ : Fin k → R) (b₀ : Fin k → Bool)
    (s : ReceiverOTSenderCoins k R) : ReceiverOTSenderCoins k R where
  r₀₀ j bit :=
    if bit = !(b₀ j) then s.r₀₀ j bit + (if xor (c j) (b₀ j) then -(δ j) else δ j)
    else s.r₀₀ j bit
  r₀₁ j bit :=
    if bit = !(b₀ j) then s.r₀₁ j bit + (if xor (c j) (b₀ j) then δ j else -(δ j))
    else s.r₀₁ j bit
  t j bit :=
    if bit = !(xor (c j) (b₀ j)) then s.t j bit + δ j else s.t j bit

private def receiverOTShiftEquiv (m : Fin k → Bool → R) (c : Fin k → Bool) :
    (ReceiverOTSenderCoins k R × (Fin k → Bool)) ≃
      (ReceiverOTSenderCoins k R × (Fin k → Bool)) :=
  let δ : Fin k → R := fun j => m j (!(c j))
  { toFun := fun (s, b₀) => (receiverOTShift c δ b₀ s, b₀)
    invFun := fun (s, b₀) => (receiverOTShift c (-δ) b₀ s, b₀)
    left_inv := fun (s, b₀) => by
      ext j bit <;> dsimp only [receiverOTShift, Pi.neg_apply] <;> split_ifs <;> abel
    right_inv := fun (s, b₀) => by
      ext j bit <;> dsimp only [receiverOTShift, Pi.neg_apply] <;> split_ifs <;> abel }

private theorem receiverOTShift_chosen (c : Fin k → Bool) (δ : Fin k → R) (b₀ : Fin k → Bool)
    (s : ReceiverOTSenderCoins k R) :
    (fun j => (receiverOTShift c δ b₀ s).r₀₀ j (b₀ j)) = (fun j => s.r₀₀ j (b₀ j)) ∧
      (fun j => (receiverOTShift c δ b₀ s).r₀₁ j (b₀ j)) = (fun j => s.r₀₁ j (b₀ j)) ∧
      (fun j => (receiverOTShift c δ b₀ s).t j (xor (c j) (b₀ j))) =
        (fun j => s.t j (xor (c j) (b₀ j))) := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
    simp [receiverOTShift]

private theorem receiverOTMaskTable_shift (m : Fin k → Bool → R) (c b₀ : Fin k → Bool)
    (s : ReceiverOTSenderCoins k R) :
    receiverOTMaskTable (fun j bit => if bit = c j then m j (c j) else 0)
        (receiverOTShift c (fun j => m j (!(c j))) b₀ s) =
      receiverOTMaskTable m s := by
  ext u₀ u₁ j
  dsimp only [receiverOTMaskTable, receiverOTShift]
  cases u₀ <;> cases u₁ <;> cases b₀ j <;> cases c j <;> simp <;> abel

end ReceiverRelabel

private def receiverOTFlipEquiv {k : ℕ} {R : Type} (c : Fin k → Bool) :
    (ReceiverOTSenderCoins k R × (Fin k → Bool)) ≃
      (ReceiverOTSenderCoins k R × (Fin k → Bool)) :=
  Equiv.prodCongr (Equiv.refl _)
    { toFun := fun b₀ j => xor (c j) (b₀ j)
      invFun := fun b₁ j => xor (c j) (b₁ j)
      left_inv := fun b₀ => funext fun j => by
        dsimp only
        cases c j <;> cases b₀ j <;> rfl
      right_inv := fun b₁ => funext fun j => by
        dsimp only
        cases c j <;> cases b₁ j <;> rfl }

/-! ### Protocol, simulator, and security -/

section ReceiverCombiner

variable (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]

/-- (1, 2)-Receiver-privacy OT combiner over `leakyBatchOTSpec Op k R` for any finite additive
commutative group `R`. -/
noncomputable def receiverOTCombiner :
    Protocol 2 (leakyBatchOTSpec Op k R) (receiverOTSchedule Op op₀ op₁ k R)
      ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ()) where
  sampleCoins
    | ⟨0, _⟩ => ProbComp.uniform (ReceiverOTSenderCoins k R)
    | ⟨1, _⟩ => ProbComp.uniform (Fin k → Bool)
  steps := receiverOTSteps op₀ op₁ k R

private theorem eval_pi_receiverOTCoins :
    ProbComp.eval (OracleComp.pi (receiverOTCombiner Op op₀ op₁ k R).sampleCoins) =
      (PMF.uniformOfFintype (ReceiverOTSenderCoins k R × (Fin k → Bool))).map
        (fun p (i : Fin 2) => match i with | ⟨0, _⟩ => p.fst | ⟨1, _⟩ => p.snd) := by
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [receiverOTCombiner, Fin.succ_zero_eq_one, pmf_norm, ProbComp.eval_uniform]
  relabel_uniform (Equiv.refl (ReceiverOTSenderCoins k R × (Fin k → Bool))) with ab
  exact congrArg PMF.pure (funext fun i => by fin_cases i <;> rfl)

private theorem evalWith_receiverOTCombiner
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    (receiverOTCombiner Op op₀ op₁ k R).evalWith (otBehaviorWorld k R mode) x =
      (PMF.uniformOfFintype (ReceiverOTSenderCoins k R × (Fin k → Bool))).map fun p =>
        (receiverOTRealViews (op₀ := op₀) (op₁ := op₁) (mode op₀) (mode op₁) x p,
         candidateOTAnswer (rcLeakage (mode op₀) (mode op₁)) x) := by
  -- Evaluate the three deterministic oracle rounds and the masked-table message round.
  rw [Protocol.evalWith_eq, eval_pi_receiverOTCoins, PMF.bind_map]
  dsimp only [receiverOTCombiner, receiverOTSteps]
  simp only [Steps.evalWith_oracle, Steps.evalWith_message, Steps.evalWith_done,
    otBehaviorWorld, ProbComp.eval_pure, pmf_norm]
  refine PMF.map_congr_on_support _ _ _ fun ⟨pads, b₀⟩ _ => ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · -- Match both party views against `receiverOTRealViews`.
    fin_cases i
    · exact PartyView.ext rfl rfl
        (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₀) _ 0)
          (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₀) _ 0)
            (Prod.ext
              (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₁) _ 0)
              (Prod.ext (Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _) rfl))))
    · exact PartyView.ext rfl rfl
        (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₀) _ 1)
          (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₀) _ 1)
            (Prod.ext
              (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₁) _ 1) rfl)))
  · -- Verify output correctness and slot-0 choice-bit leakage propagation.
    fin_cases i
    · dsimp only [Protocol.outputOfView, Steps.outputAt, receiverOTDone, Round.deliverOracle]
      cases hr0 : (mode op₀).receiverPrivate <;> cases hr1 : (mode op₁).receiverPrivate
      · simp only [candidateOTAnswer_zero, rcLeakage, hr0, hr1]
        refine congrArg some (funext fun j => ?_)
        change xor (b₀ j) (xor (x 1 j) (b₀ j)) = x 1 j
        rw [Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
      · simp only [candidateOTAnswer_zero, rcLeakage, hr0, hr1]
        rfl
      · simp only [candidateOTAnswer_zero, rcLeakage, hr0, hr1]
        rfl
      · simp only [candidateOTAnswer_zero, rcLeakage, hr0, hr1]
        rfl
    · dsimp only [Protocol.outputOfView, Steps.outputAt, receiverOTDone, Round.deliverOracle,
        Round.deliverMessage]
      simp only [Fin.mk_one, candidateOTAnswer_one, rcLeakage_senderPrivate, ↓reduceIte]
      refine Prod.ext (funext fun j => ?_) rfl
      change receiverOTMaskTable (x 0) pads (b₀ j) (xor (x 1 j) (b₀ j)) j -
          (if xor (x 1 j) (b₀ j) then pads.r₀₁ j (b₀ j) else pads.r₀₀ j (b₀ j)) -
          pads.t j (xor (x 1 j) (b₀ j)) =
        x 0 j (x 1 j)
      simp only [receiverOTMaskTable]
      rw [Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
      abel

/-- Coalition simulator for `receiverOTCombiner` parameterized by candidate leakages `mode₀, mode₁`.
-/
noncomputable def receiverOTCombinerSim (mode₀ mode₁ : OTLeakage) (I : Finset (Fin 2)) :
    CoalitionSimulator (receiverOTSchedule Op op₀ op₁ k R) ((batchOTSpec k R).Query ())
      (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let pads ← ProbComp.uniform (ReceiverOTSenderCoins k R)
        let b₀ ← ProbComp.uniform (Fin k → Bool)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else some b₀
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some b₁
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => receiverOTView0 (xI ⟨0, h0⟩) pads l₀ l₀ l₁
          | ⟨⟨1, _⟩, _⟩ => receiverOTView1 (xI ⟨1, h1⟩) b₀ (fun j => pads.r₀₀ j (b₀ j))
              (fun j => pads.r₀₁ j (b₀ j)) (fun j => pads.t j (b₁ j)) none none none
              (receiverOTMaskTable m pads)
      else do
        let pads ← ProbComp.uniform (ReceiverOTSenderCoins k R)
        let b ← ProbComp.uniform (Fin k → Bool)
        let m := xI ⟨0, h0⟩
        if mode₀.receiverPrivate then
          let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some b
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m pads none none l₁
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
        else if mode₁.receiverPrivate then
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m pads (some b) (some b) none
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
        else
          let b₁ : Fin k → Bool :=
            match yI ⟨0, h0⟩ with
            | some c => fun j => xor (c j) (b j)
            | none => b
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m pads (some b) (some b) (some b₁)
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let pads ← ProbComp.uniform (ReceiverOTSenderCoins k R)
        let b₀ ← ProbComp.uniform (Fin k → Bool)
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let z : Fin k → R := (yI ⟨1, h1⟩).fst
        let mSim : Fin k → Bool → R := fun j bit => if bit = c j then z j else 0
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => receiverOTView1 (xI ⟨1, h1⟩) b₀ (fun j => pads.r₀₀ j (b₀ j))
              (fun j => pads.r₀₁ j (b₀ j)) (fun j => pads.t j (b₁ j)) none none none
              (receiverOTMaskTable mSim pads)
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition perfect semi-honest privacy of `receiverOTCombiner` realizing
`otBehaviorWorld (fun _ => rcLeakage (mode op₀) (mode op₁)) ()` whenever both candidates are
sender-private. -/
theorem perfectSemiHonestPrivate_receiverOTCombiner (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true) :
    PerfectSemiHonestPrivate (receiverOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (fun x => otBehaviorWorld k R (fun _ => rcLeakage (mode op₀) (mode op₁)) () x)
      (receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁)) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    rw [evalWith_receiverOTCombiner, PMF.map_comp]
    dsimp only [receiverOTCombinerSim]
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · -- Coalition `{0, 1}`: simulator runs with both real inputs directly.
      rw [dite_eq_left h0, dite_eq_left h1]
      simp only [pmf_norm, ProbComp.eval_uniform, bind_pure_comp, PMF.uniformOfFintype_bind_map]
      refine PMF.map_congr_on_support _ _ _ fun ⟨pads, b₀⟩ _ => funext fun ⟨i, hi⟩ => by
        fin_cases i
        · rfl
        · simp [Finset.restrict, receiverOTRealViews, hsp0, hsp1]
    · -- Coalition `{0}`: relabel `b₀ ↦ c ⊕ b₀` if `op₀` is receiver-private.
      rw [dite_eq_left h0, dite_eq_right h1]
      cases hrp0 : (mode op₀).receiverPrivate
      · cases hrp1 : (mode op₁).receiverPrivate <;>
          · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, ProbComp.eval_uniform,
              bind_pure_comp, PMF.uniformOfFintype_bind_map]
            refine PMF.map_congr_on_support _ _ _ fun ⟨pads, b₀⟩ _ => funext fun ⟨i, hi⟩ => by
              fin_cases i
              · dsimp only [Function.comp_apply, Finset.restrict, receiverOTRealViews]
                simp only [candidateOTAnswer_zero, rcLeakage, hrp0, hrp1]
                rfl
              · exact absurd hi h1
      · simp only [↓reduceIte, pmf_norm, ProbComp.eval_uniform, bind_pure_comp,
          PMF.uniformOfFintype_bind_map]
        relabel_uniform ← (receiverOTFlipEquiv (x 1)) with p
        funext ⟨i, hi⟩
        fin_cases i
        · simp [Finset.restrict, receiverOTRealViews, receiverOTFlipEquiv, hrp0]
        · exact absurd hi h1
    · -- Coalition `{1}`: shift the unchosen pads via `receiverOTShiftEquiv`.
      rw [dite_eq_right h0, dite_eq_left h1]
      simp only [pmf_norm, ProbComp.eval_uniform, bind_pure_comp, PMF.uniformOfFintype_bind_map]
      relabel_uniform ← (receiverOTShiftEquiv (x 0) (x 1)) with p
      funext ⟨i, hi⟩
      fin_cases i
      · exact absurd hi h0
      · obtain ⟨hz0, hz1, hzt⟩ :=
          receiverOTShift_chosen (x 1) (fun j => x 0 j (!(x 1 j))) p.2 p.1
        dsimp only [receiverOTShiftEquiv, Equiv.coe_fn_mk, Finset.restrict, receiverOTRealViews]
        simp only [candidateOTAnswer_one, rcLeakage_senderPrivate, hsp0, hsp1, ↓reduceIte]
        rw [hz0, hz1, hzt, receiverOTMaskTable_shift (x 0) (x 1) p.2 p.1]
    · -- Coalition `∅`: constant map on empty subtype.
      rw [dite_eq_right h0, dite_eq_right h1, ProbComp.eval_pure]
      refine ((PMF.map_congr_on_support _ _ (Function.const _ _) fun p _ =>
        funext fun ⟨i, hi⟩ => by
          fin_cases i
          · exact absurd hi h0
          · exact absurd hi h1).trans (PMF.map_const _ _)).symm
  · -- Output correctness: every supported run produces `candidateOTAnswer (rcLeakage ...)`.
    intro x r hr
    rw [evalWith_receiverOTCombiner] at hr
    supp_cases hr with ⟨_, -, rfl⟩
    rfl

/-- Composed `(1, 2)`-receiver-privacy combiner realizing `batchOTFunctionality k R`. -/
noncomputable def receiverBatchOTCombiner :=
  (unleakOTProtocol Unit () k R).compose (fun _ => receiverOTCombiner Op op₀ op₁ k R)

/-- When both candidates are sender-private AND at least one is receiver-private,
`receiverBatchOTCombiner` is fully `PerfectSemiHonestPrivate` for `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_receiverBatchOTCombiner (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (hrp : (mode op₀).receiverPrivate = true ∨ (mode op₁).receiverPrivate = true) :
    PerfectSemiHonestPrivate (receiverBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R)
      (fun I => composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R I)
        (fun _ => receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) :=
  PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => rcLeakage (mode op₀) (mode op₁))
      ((rcLeakage_eq_ideal_iff _ _).mpr hrp))
    (fun _ => perfectSemiHonestPrivate_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1)

/-! ### Support and leakage extraction lemmas -/

/-- Unpacks a supported real execution of `(receiverOTCombiner Op op₀ op₁ k R).compose Sub` into
coins `(pads, b₀)` and three supported sub-executions on `(pads.r₀₀, b₀)`, `(pads.r₀₁, b₀)`, and
`(pads.t, c ⊕ b₀)`. -/
theorem mem_support_realJoint_receiverOTCombiner_compose
    {spec₂ : MultiOracleSpec} {sc₂ : Op → Schedule 2 spec₂} {Coins₂ : Op → Fin 2 → Type}
    (Sub : (op : Op) → Protocol 2 spec₂ (sc₂ op) ((batchOTSpec k R).Query ()) (Coins₂ op)
      ((leakyBatchOTSpec Unit k R).Answer ()))
    (W₂ : MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s)
    {vMid ansMid}
    (hMid : (vMid, ansMid) ∈
      (((receiverOTCombiner Op op₀ op₁ k R).compose Sub).realJoint W₂ I x).support) :
    ∃ (pads : ReceiverOTSenderCoins k R) (b₀ : Fin k → Bool)
      (vA0 : (s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec k R).Query ()) (Coins₂ op₀) (sc₂ op₀) s.val)
      (ansA0 : (s : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () s)
      (vA1 : (s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec k R).Query ()) (Coins₂ op₀) (sc₂ op₀) s.val)
      (ansA1 : (s : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () s)
      (vB : (s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec k R).Query ()) (Coins₂ op₁) (sc₂ op₁) s.val)
      (ansB : (s : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () s)
      (table : Bool → Bool → Fin k → R),
      (vA0, ansA0) ∈ ((Sub op₀).realJoint W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)
          (Fin.cases pads.r₀₀ (fun _ => b₀))).support ∧
      (vA1, ansA1) ∈ ((Sub op₀).realJoint W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)
          (Fin.cases pads.r₀₁ (fun _ => b₀))).support ∧
      (vB, ansB) ∈ ((Sub op₁).realJoint W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)
          (Fin.cases pads.t (fun _ j => xor (x 1 j) (b₀ j)))).support ∧
      vMid = fun i =>
        ⟨x i.val,
          ((match i.val with | ⟨0, _⟩ => pads | ⟨1, _⟩ => b₀),
            (Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
              (fun s => (vA0 s).coins) i,
             Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
              (fun s => (vA1 s).coins) i,
             Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
              (fun s => (vB s).coins) i, ())),
          Schedule.Received.append
            (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
              (sc₂ op₀) (fun s => (vA0 s).received) i)
            (Schedule.Received.append
              (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
                (sc₂ op₀) (fun s => (vA1 s).received) i)
              (Schedule.Received.append
                (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
                  (sc₂ op₁) (fun s => (vB s).received) i)
                (Round.deliverMessage (spec := spec₂) (sender := 0) (receiver := 1)
                  table i.val, ())))⟩ := by
  rw [Protocol.realJoint_compose_eq_kernelRun, eval_pi_receiverOTCoins, PMF.bind_map] at hMid
  simp only [receiverOTCombiner, receiverOTSteps, Composition.kernelRun, pmf_norm] at hMid
  supp_cases hMid with ⟨⟨pads, b₀⟩, ⟨vA0, ansA0⟩, hA0, ⟨vA1, ansA1⟩, hA1, ⟨vB, ansB⟩, hB, hEq⟩
  have hqA0 : (fun s => receiverOTQuery0 k R s
      (x ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => pads | ⟨1, _⟩ => b₀)
          ((Function.Embedding.refl (Fin 2)) s))) = Fin.cases pads.r₀₀ (fun _ => b₀) :=
    funext fun s => by fin_cases s <;> rfl
  have hqA1 : (fun s => receiverOTQuery1 op₀ k R s
      ((x ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => pads | ⟨1, _⟩ => b₀)
          ((Function.Embedding.refl (Fin 2)) s)),
        Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) ansA0 ((Function.Embedding.refl (Fin 2)) s))) =
      Fin.cases pads.r₀₁ (fun _ => b₀) :=
    funext fun s => by fin_cases s <;> rfl
  have hqB : (fun s => receiverOTQuery2 op₀ k R s
      (((x ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => pads | ⟨1, _⟩ => b₀)
          ((Function.Embedding.refl (Fin 2)) s)),
        Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) ansA0 ((Function.Embedding.refl (Fin 2)) s)),
        Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) ansA1 ((Function.Embedding.refl (Fin 2)) s))) =
      Fin.cases pads.t (fun _ j => xor (x 1 j) (b₀ j)) :=
    funext fun s => by fin_cases s <;> rfl
  rw [hqA0] at hA0
  rw [hqA1] at hA1
  rw [hqB] at hB
  exact ⟨pads, b₀, vA0, ansA0, vA1, ansA1, vB, ansB, receiverOTMaskTable (x 0) pads,
    hA0, hA1, hB, hEq.1⟩

/-- When candidate `op₀` is not sender-private, every supported corrupt-receiver view of
`receiverOTCombiner` exposes both pad tables `r₀₀, r₀₁` and lets the receiver unmask the unchosen
sender message `x 0 j (!(x 1 j))` from the 4-entry table. -/
theorem receiverOTCombiner_unchosen_of_not_senderPrivate (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = false) (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s)
    {v ans}
    (hv : (v, ans) ∈ ((receiverOTCombiner Op op₀ op₁ k R).realJoint
      (otBehaviorWorld k R mode) J x).support) :
    match (v ⟨1, h1⟩).received with
    | (r0, r1, r2, msg, ()) =>
      ∃ r₀₀ r₀₁ : Fin k → Bool → R,
        (r0 1 rfl).snd = some r₀₀ ∧
        (r1 1 rfl).snd = some r₀₁ ∧
        ∀ j,
          msg rfl (!((v ⟨1, h1⟩).coins j)) (xor (x 1 j) ((v ⟨1, h1⟩).coins j)) j -
            (if xor (x 1 j) ((v ⟨1, h1⟩).coins j)
              then r₀₁ j (!((v ⟨1, h1⟩).coins j))
              else r₀₀ j (!((v ⟨1, h1⟩).coins j))) -
            (r2 1 rfl).fst j = x 0 j (!(x 1 j)) := by
  rw [Protocol.realJoint, evalWith_receiverOTCombiner, PMF.map_comp] at hv
  supp_cases hv with ⟨⟨pads, b₀⟩, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  refine ⟨pads.r₀₀, pads.r₀₁, ?_, ?_, fun j => ?_⟩
  · dsimp only [Finset.restrict, receiverOTRealViews, receiverOTView1, Round.receivedOracleRefl]
    simp only [hsp0]
    rfl
  · dsimp only [Finset.restrict, receiverOTRealViews, receiverOTView1, Round.receivedOracleRefl]
    simp only [hsp0]
    rfl
  · change receiverOTMaskTable (x 0) pads (!(b₀ j)) (xor (x 1 j) (b₀ j)) j -
        (if xor (x 1 j) (b₀ j) then pads.r₀₁ j (!(b₀ j)) else pads.r₀₀ j (!(b₀ j))) -
        pads.t j (xor (x 1 j) (b₀ j)) =
      x 0 j (!(x 1 j))
    simp only [receiverOTMaskTable]
    rw [Bool.xor_left_comm, Bool.not_xor_self, Bool.xor_true]
    abel

end ReceiverCombiner

end Cslib.Crypto.Protocols.MPC
