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
# (1, 2)-Sender-Privacy OT Combiner

This module formalizes the `(1, 2)`-sender-privacy oblivious transfer combiner over any finite
additive commutative group `R`, using additive message splitting `m = r + (m - r)` across two
candidate OT oracles `op₀, op₁`.

## Main definitions

* `scLeakage`: effective leakage profile of `senderOTCombiner` on two candidate leakages `a, b`
  when at least one candidate is sender-private.
* `senderOTSchedule`, `senderOTCoins`, `senderOTCombiner`, `senderOTCombinerSim`: the 2-round
  `(1, 2)`-sender-privacy combiner realizing `otBehaviorWorld` at leakage `scLeakage`.
* `senderBatchOTCombiner`: composed wrapper `unleakOTProtocol ∘ senderOTCombiner` realizing
  `batchOTFunctionality k R`.

## Main results

* `scLeakage_senderPrivate`, `scLeakage_eq_ideal_iff`: algebraic characterizations of `scLeakage`.
* `perfectSemiHonestPrivate_senderOTCombiner`: full 4-coalition `PerfectSemiHonestPrivate`
  whenever at least one candidate is sender-private.
* `perfectSemiHonestPrivate_senderBatchOTCombiner`: full `PerfectSemiHonestPrivate` realizing
  `batchOTFunctionality k R` when at least one candidate is sender-private and both are
  receiver-private.
* `senderBatchOTCombiner_eq`, `mem_support_realJoint_senderOTCombiner_compose`,
  `senderOTCombiner_round0_leak_eq`, `senderOTCombiner_unchosen_sum_eq`: unfolding,
  composition-support, and leakage extraction lemmas used by the `2×2` combiner counterexamples.

## Implementation notes

* `senderOTRealViews` encapsulates the joint party views of `senderOTCombiner` so
  `evalWith_senderOTCombiner` avoids inline `let`-bindings in its statement.
* In `perfectSemiHonestPrivate_senderOTCombiner`, each coalition branch resolves
  `senderOTCombinerSim` via `dite_eq_left`/`dite_eq_right` and `pmf_norm`, avoiding over-squeezed
  `simp only` blocks while keeping the full 4-coalition privacy proof self-contained.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### Leakage algebra and schedule -/

/-- Effective leakage of `senderOTCombiner` on two candidate leakage profiles `a, b` when at
least one is sender-private: sender-privacy is always preserved, while receiver-privacy holds iff
both `a` and `b` are receiver-private. -/
@[expose] def scLeakage (a b : OTLeakage) : OTLeakage :=
  if a.receiverPrivate && b.receiverPrivate then .ideal else .receiverLeaky

theorem scLeakage_senderPrivate (a b : OTLeakage) : (scLeakage a b).senderPrivate = true := by
  unfold scLeakage
  cases a.receiverPrivate <;> cases b.receiverPrivate <;> rfl

theorem scLeakage_eq_ideal_iff (a b : OTLeakage) :
    scLeakage a b = .ideal ↔ a.receiverPrivate = true ∧ b.receiverPrivate = true := by
  unfold scLeakage
  cases ha : a.receiverPrivate <;> cases hb : b.receiverPrivate <;> simp

/-- Synchronous schedule of `senderOTCombiner`: call `op₀` then call `op₁`. -/
@[expose, reducible] def senderOTSchedule (Op : Type) (op₀ op₁ : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [ .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₁ (Function.Embedding.refl (Fin 2)) ]

/-- Party coin type family for `senderOTCombiner`: sender `0` samples an additive split mask
`r : Fin k → Bool → R`, receiver `1` is deterministic. -/
@[expose, reducible] def senderOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k → Bool → R
  | ⟨1, _⟩ => Unit

/-! ### Protocol steps and canonical views -/

/-- Round-0 query map for `senderOTCombiner`: sender queries `op₀` on its pad `r`. -/
private def senderOTQuery0 (k : ℕ) (R : Type) (s : Fin 2)
    (st : (batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      senderOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (_, r) => r
  | ⟨1, _⟩, (c, _) => c

section SenderSteps

variable {Op : Type} (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R]

/-- Round-1 query map for `senderOTCombiner`: sender queries `op₁` on `m - r`. -/
private def senderOTQuery1 (s : Fin 2)
    (st : ((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      senderOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, ((m, r), _) => fun j bit => m j bit - r j bit
  | ⟨1, _⟩, ((c, _), _) => c

/-- Output map for `senderOTCombiner`: receiver sums the two candidate OT outputs. -/
private def senderOTDone :
    (i : Fin 2) →
      ((((batchOTSpec k R).Query () i × senderOTCoins k R i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₁
          (Function.Embedding.refl (Fin 2))).Received i) →
      (leakyBatchOTSpec Unit k R).Answer () i
  | ⟨0, _⟩ => fun st =>
    let ((_, r0), r1) := st
    let l0 : Option (Fin k → Bool) := r0 0 rfl
    let l1 : Option (Fin k → Bool) := r1 0 rfl
    l0 <|> l1
  | ⟨1, _⟩ => fun st =>
    let ((_, r0), r1) := st
    (fun j => (r0 1 rfl).fst j + (r1 1 rfl).fst j, none)

/-- Steps of `senderOTCombiner`: split sender input `m = r + (m - r)` across `op₀` and `op₁`
while passing choice bits `c` to both, combining outputs additively and propagating any slot-0
choice-bit leakage. -/
private def senderOTSteps :
    Steps (fun i => (batchOTSpec k R).Query () i × senderOTCoins k R i)
      ((leakyBatchOTSpec Unit k R).Answer ()) (senderOTSchedule Op op₀ op₁ k R) :=
  @Steps.oracle 2 (leakyBatchOTSpec Op k R)
    (fun i => (batchOTSpec k R).Query () i × senderOTCoins k R i)
    ((leakyBatchOTSpec Unit k R).Answer ()) op₀ (Function.Embedding.refl (Fin 2))
    [Round.oracle op₁ (Function.Embedding.refl (Fin 2))] (senderOTQuery0 k R)
    (@Steps.oracle 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
      op₁ (Function.Embedding.refl (Fin 2)) [] (senderOTQuery1 op₀ k R)
      (Steps.done (senderOTDone op₀ op₁ k R)))

end SenderSteps

section SenderViews

variable {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}

private def senderOTView0 (m : (batchOTSpec k R).Query () 0) (r : Fin k → Bool → R)
    (l₀ l₁ : Option (Fin k → Bool)) :
    PartyView ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      (senderOTSchedule Op op₀ op₁ k R) 0 where
  input := m
  coins := r
  received :=
    (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₀) 0 l₀,
     (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₁) 0 l₁,
      ()))

private def senderOTView1 (c : (batchOTSpec k R).Query () 1) (z₀ z₁ : Fin k → R)
    (ml₀ ml₁ : Option (Fin k → Bool → R)) :
    PartyView ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      (senderOTSchedule Op op₀ op₁ k R) 1 where
  input := c
  coins := ()
  received :=
    (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₀) 1 (z₀, ml₀),
     (Round.receivedOracleRefl (spec := leakyBatchOTSpec Op k R) (op := op₁) 1 (z₁, ml₁),
      ()))

/-- Canonical party views produced by `senderOTCombiner` for pad `r`. -/
private def senderOTRealViews [AddCommGroup R] (mode₀ mode₁ : OTLeakage)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s) (r : Fin k → Bool → R) :
    (i : Fin 2) → PartyView ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      (senderOTSchedule Op op₀ op₁ k R) i
  | 0 =>
    senderOTView0 (x 0) r
      (if mode₀.receiverPrivate then none else some (x 1))
      (if mode₁.receiverPrivate then none else some (x 1))
  | 1 =>
    let m₁ : Fin k → Bool → R := fun j bit => x 0 j bit - r j bit
    senderOTView1 (x 1) (fun j => r j (x 1 j)) (fun j => m₁ j (x 1 j))
      (if mode₀.senderPrivate then none else some r)
      (if mode₁.senderPrivate then none else some m₁)

end SenderViews

/-! ### Protocol, simulator, and security -/

section SenderCombiner

variable (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]

/-- (1, 2)-Sender-privacy OT combiner over `leakyBatchOTSpec Op k R`. -/
noncomputable def senderOTCombiner :
    Protocol 2 (leakyBatchOTSpec Op k R) (senderOTSchedule Op op₀ op₁ k R)
      ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ()) where
  sampleCoins
    | ⟨0, _⟩ => ProbComp.uniform (Fin k → Bool → R)
    | ⟨1, _⟩ => pure ()
  steps := senderOTSteps op₀ op₁ k R

private theorem eval_pi_senderOTCoins :
    ProbComp.eval (OracleComp.pi (senderOTCombiner Op op₀ op₁ k R).sampleCoins) =
      (PMF.uniformOfFintype (Fin k → Bool → R)).map (fun r (i : Fin 2) =>
        match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => ()) := by
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [senderOTCombiner, Fin.succ_zero_eq_one, pmf_norm, ProbComp.eval_uniform]
  refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
  funext i
  fin_cases i <;> rfl

private theorem evalWith_senderOTCombiner
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    (senderOTCombiner Op op₀ op₁ k R).evalWith (otBehaviorWorld k R mode) x =
      (PMF.uniformOfFintype (Fin k → Bool → R)).map fun r =>
        (senderOTRealViews (op₀ := op₀) (op₁ := op₁) (mode op₀) (mode op₁) x r,
         candidateOTAnswer (scLeakage (mode op₀) (mode op₁)) x) := by
  -- Evaluate the two deterministic oracle rounds given uniform sender mask `r`.
  rw [Protocol.evalWith_eq, eval_pi_senderOTCoins, PMF.bind_map]
  dsimp only [senderOTCombiner, senderOTSteps]
  simp only [Steps.evalWith_oracle, Steps.evalWith_done, otBehaviorWorld, ProbComp.eval_pure,
    pmf_norm]
  refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · -- Match both party views against `senderOTRealViews`.
    fin_cases i
    · exact PartyView.ext rfl rfl
        (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₀) _ 0)
          (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₁) _ 0)
            rfl))
    · exact PartyView.ext rfl rfl
        (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₀) _ 1)
          (Prod.ext (Round.deliverOracle_refl_eq (spec := leakyBatchOTSpec Op k R) (op := op₁) _ 1)
            rfl))
  · -- Verify output correctness and slot-0 leakage propagation.
    fin_cases i
    · dsimp only [Protocol.outputOfView, Steps.outputAt, senderOTDone, Round.deliverOracle]
      cases h0 : (mode op₀).receiverPrivate <;> cases h1 : (mode op₁).receiverPrivate <;>
        · simp only [candidateOTAnswer_zero, scLeakage, h0, h1]
          rfl
    · dsimp only [Protocol.outputOfView, Steps.outputAt, senderOTDone, Round.deliverOracle]
      simp only [Fin.mk_one, candidateOTAnswer_one, scLeakage_senderPrivate, ↓reduceIte]
      refine Prod.ext (funext fun j => ?_) rfl
      change r j (x 1 j) + (x 0 j (x 1 j) - r j (x 1 j)) = x 0 j (x 1 j)
      abel

/-- Coalition simulator for `senderOTCombiner` parameterized by candidate leakages `mode₀, mode₁`.
When simulating `{1}`, branches on which candidate is sender-private (`mode₀` or `mode₁`). -/
noncomputable def senderOTCombinerSim (mode₀ mode₁ : OTLeakage) (I : Finset (Fin 2)) :
    CoalitionSimulator (senderOTSchedule Op op₀ op₁ k R) ((batchOTSpec k R).Query ())
      (senderOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else some c
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some c
        let ml₀ : Option (Fin k → Bool → R) := if mode₀.senderPrivate then none else some r
        let ml₁ : Option (Fin k → Bool → R) :=
          if mode₁.senderPrivate then none else some (fun j bit => m j bit - r j bit)
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => senderOTView0 (xI ⟨0, h0⟩) r l₀ l₁
          | ⟨⟨1, _⟩, _⟩ =>
            senderOTView1 (xI ⟨1, h1⟩) (fun j => r j (c j))
              (fun j => m j (c j) - r j (c j)) ml₀ ml₁
      else do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let m := xI ⟨0, h0⟩
        let y₀ : Option (Fin k → Bool) := yI ⟨0, h0⟩
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else y₀
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else y₀
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => senderOTView0 m r l₀ l₁
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then
        if mode₀.senderPrivate then do
          let s ← ProbComp.uniform (Fin k → Bool → R)
          let c : Fin k → Bool := xI ⟨1, h1⟩
          let z : Fin k → R := (yI ⟨1, h1⟩).fst
          let ml₁ : Option (Fin k → Bool → R) := if mode₁.senderPrivate then none else some s
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
            | ⟨⟨1, _⟩, _⟩ =>
              senderOTView1 (xI ⟨1, h1⟩) (fun j => z j - s j (c j)) (fun j => s j (c j)) none ml₁
        else do
          let r ← ProbComp.uniform (Fin k → Bool → R)
          let c : Fin k → Bool := xI ⟨1, h1⟩
          let z : Fin k → R := (yI ⟨1, h1⟩).fst
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
            | ⟨⟨1, _⟩, _⟩ =>
              senderOTView1 (xI ⟨1, h1⟩) (fun j => r j (c j)) (fun j => z j - r j (c j))
                (some r) none
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition perfect semi-honest privacy of `senderOTCombiner` realizing
`otBehaviorWorld (fun _ => scLeakage (mode op₀) (mode op₁)) ()` whenever at least one candidate is
sender-private. -/
theorem perfectSemiHonestPrivate_senderOTCombiner (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true) :
    PerfectSemiHonestPrivate (senderOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (fun x => otBehaviorWorld k R (fun _ => scLeakage (mode op₀) (mode op₁)) () x)
      (senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁)) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    rw [evalWith_senderOTCombiner, PMF.map_comp]
    dsimp only [senderOTCombinerSim]
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · -- Coalition `{0, 1}`: simulator runs with both real inputs directly.
      rw [dite_eq_left h0, dite_eq_left h1]
      simp only [pmf_norm, ProbComp.eval_uniform, bind_pure_comp]
      refine PMF.map_congr_on_support _ _ _ fun r _ => funext fun ⟨i, hi⟩ => by
        fin_cases i <;> rfl
    · -- Coalition `{0}`: choice-bit leakage matches `scLeakage`.
      rw [dite_eq_left h0, dite_eq_right h1]
      simp only [pmf_norm, ProbComp.eval_uniform, bind_pure_comp]
      refine PMF.map_congr_on_support _ _ _ fun r _ => funext fun ⟨i, hi⟩ => by
        fin_cases i
        · cases hr0 : (mode op₀).receiverPrivate <;> cases hr1 : (mode op₁).receiverPrivate <;>
            · dsimp only [Function.comp_apply, Finset.restrict, senderOTRealViews]
              simp only [candidateOTAnswer_zero, scLeakage, hr0, hr1]
              rfl
        · exact absurd hi h1
    · -- Coalition `{1}`: relabel the pad on the sender-private candidate.
      rw [dite_eq_right h0, dite_eq_left h1]
      by_cases hsp0 : (mode op₀).senderPrivate = true
      · let m : Fin k → Bool → R := x 0
        rw [ite_eq_left hsp0]
        simp only [pmf_norm, ProbComp.eval_uniform, bind_pure_comp]
        relabel_uniform ← (fun r : Fin k → Bool → R => m - r) with r
        funext ⟨i, hi⟩
        fin_cases i
        · exact absurd hi h0
        · dsimp only [Function.comp_apply, Finset.restrict, senderOTRealViews]
          simp only [candidateOTAnswer_one, scLeakage_senderPrivate, hsp0, ↓reduceIte]
          congr 1
          funext j
          exact sub_sub_cancel (x 0 j (x 1 j)) (r j (x 1 j))
      · have hsp1 : (mode op₁).senderPrivate = true := hsp.resolve_left hsp0
        rw [ite_eq_right hsp0]
        simp only [pmf_norm, ProbComp.eval_uniform, bind_pure_comp]
        refine PMF.map_congr_on_support _ _ _ fun r _ => funext fun ⟨i, hi⟩ => by
          fin_cases i
          · exact absurd hi h0
          · simp [Finset.restrict, senderOTRealViews, hsp0, hsp1]
    · -- Coalition `∅`: constant map on empty subtype.
      rw [dite_eq_right h0, dite_eq_right h1, ProbComp.eval_pure]
      refine ((PMF.map_congr_on_support _ _ (Function.const _ _) fun r _ =>
        funext fun ⟨i, hi⟩ => by
          fin_cases i
          · exact absurd hi h0
          · exact absurd hi h1).trans (PMF.map_const _ _)).symm
  · -- Output correctness: every supported run produces `candidateOTAnswer (scLeakage ...)`.
    intro x r hr
    rw [evalWith_senderOTCombiner] at hr
    supp_cases hr with ⟨_, -, rfl⟩
    rfl

/-- Composed `(1, 2)`-sender-privacy combiner realizing `batchOTFunctionality k R`. -/
noncomputable def senderBatchOTCombiner :=
  (unleakOTProtocol Unit () k R).compose (fun _ => senderOTCombiner Op op₀ op₁ k R)

/-- Definitional unfolding of `senderBatchOTCombiner` as `unleakOTProtocol ∘ senderOTCombiner`. -/
theorem senderBatchOTCombiner_eq :
    senderBatchOTCombiner Op op₀ op₁ k R =
      (unleakOTProtocol Unit () k R).compose (fun _ => senderOTCombiner Op op₀ op₁ k R) := by
  rfl

/-- When at least one candidate is sender-private AND both are receiver-private,
`senderBatchOTCombiner` is fully `PerfectSemiHonestPrivate` for `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_senderBatchOTCombiner (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true)
    (hrp0 : (mode op₀).receiverPrivate = true) (hrp1 : (mode op₁).receiverPrivate = true) :
    PerfectSemiHonestPrivate (senderBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R)
      (fun I => composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R I)
        (fun _ => senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) :=
  PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => scLeakage (mode op₀) (mode op₁))
      ((scLeakage_eq_ideal_iff _ _).mpr ⟨hrp0, hrp1⟩))
    (fun _ => perfectSemiHonestPrivate_senderOTCombiner Op op₀ op₁ k R mode hsp)

/-! ### Support and leakage extraction lemmas -/

/-- Unpacks a supported real execution of `(senderOTCombiner Op op₀ op₁ k R).compose Sub` into
the sender's pad `r` and two supported sub-executions on `(r, x 1)` and `(x 0 - r, x 1)`. -/
theorem mem_support_realJoint_senderOTCombiner_compose
    {spec₂ : MultiOracleSpec} {sc₂ : Op → Schedule 2 spec₂} {Coins₂ : Op → Fin 2 → Type}
    (Sub : (op : Op) → Protocol 2 spec₂ (sc₂ op) ((batchOTSpec k R).Query ()) (Coins₂ op)
      ((leakyBatchOTSpec Unit k R).Answer ()))
    (W₂ : MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s)
    {vMid ansMid}
    (hMid : (vMid, ansMid) ∈
      (((senderOTCombiner Op op₀ op₁ k R).compose Sub).realJoint W₂ I x).support) :
    ∃ (r : Fin k → Bool → R)
      (vA : (s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec k R).Query ()) (Coins₂ op₀) (sc₂ op₀) s.val)
      (ansA : (s : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () s)
      (vB : (s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec k R).Query ()) (Coins₂ op₁) (sc₂ op₁) s.val)
      (ansB : (s : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () s),
      (vA, ansA) ∈ ((Sub op₀).realJoint W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)
          (Fin.cases r (fun _ => x 1))).support ∧
      (vB, ansB) ∈ ((Sub op₁).realJoint W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)
          (Fin.cases (fun j bit => x 0 j bit - r j bit) (fun _ => x 1))).support ∧
      vMid = fun i =>
        ⟨x i.val,
          ((match i.val with | ⟨0, _⟩ => r | ⟨1, _⟩ => ()),
            (Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
              (fun s => (vA s).coins) i,
             Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
              (fun s => (vB s).coins) i, ())),
          Schedule.Received.append
            (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
              (sc₂ op₀) (fun s => (vA s).received) i)
            (Schedule.Received.append
              (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
                (sc₂ op₁) (fun s => (vB s).received) i) ())⟩ := by
  rw [Protocol.realJoint_compose_eq_kernelRun, eval_pi_senderOTCoins, PMF.bind_map] at hMid
  simp only [senderOTCombiner, senderOTSteps, Composition.kernelRun, pmf_norm] at hMid
  supp_cases hMid with ⟨r, ⟨vA, ansA⟩, hA, ⟨vB, ansB⟩, hB, hEq⟩
  have hqA : (fun s => senderOTQuery0 k R s
      (x ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => ())
          ((Function.Embedding.refl (Fin 2)) s))) = Fin.cases r (fun _ => x 1) :=
    funext fun s => by fin_cases s <;> rfl
  have hqB : (fun s => senderOTQuery1 op₀ k R s
      ((x ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => ())
          ((Function.Embedding.refl (Fin 2)) s)),
        Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) ansA ((Function.Embedding.refl (Fin 2)) s))) =
      Fin.cases (fun j bit => x 0 j bit - r j bit) (fun _ => x 1) :=
    funext fun s => by fin_cases s <;> rfl
  rw [hqA] at hA
  rw [hqB] at hB
  exact ⟨r, vA, ansA, vB, ansB, hA, hB, hEq.1⟩

/-- When candidate `op₀` is not receiver-private, party `0`'s first oracle message in every
supported run of `senderOTCombiner` leaks the receiver's choice vector `x 1`. -/
theorem senderOTCombiner_round0_leak_eq (mode : Op → OTLeakage)
    (hrp0 : (mode op₀).receiverPrivate = false) (I : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ I)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s)
    {v ans}
    (hv : (v, ans) ∈ ((senderOTCombiner Op op₀ op₁ k R).realJoint
      (otBehaviorWorld k R mode) I x).support) :
    (v ⟨0, h0⟩).received.1 0 rfl = some (x 1) := by
  rw [Protocol.realJoint, evalWith_senderOTCombiner, PMF.map_comp] at hv
  supp_cases hv with ⟨r, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  dsimp only [Finset.restrict, senderOTRealViews, senderOTView0, Round.receivedOracleRefl]
  simp only [hrp0]
  rfl

/-- When neither candidate is sender-private, party `1`'s two oracle messages in every supported
run of `senderOTCombiner` leak additive shares `t0, t1` summing to `x 0`. -/
theorem senderOTCombiner_unchosen_sum_eq (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = false) (hsp1 : (mode op₁).senderPrivate = false)
    (I : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ I)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s)
    {v ans}
    (hv : (v, ans) ∈ ((senderOTCombiner Op op₀ op₁ k R).realJoint
      (otBehaviorWorld k R mode) I x).support) :
    match (v ⟨1, h1⟩).received with
    | (r0, r1, ()) =>
      ∃ t0 t1 : Fin k → Bool → R,
        (r0 1 rfl).snd = some t0 ∧
        (r1 1 rfl).snd = some t1 ∧
        ∀ j bit, t0 j bit + t1 j bit = x 0 j bit := by
  rw [Protocol.realJoint, evalWith_senderOTCombiner, PMF.map_comp] at hv
  supp_cases hv with ⟨r, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  refine ⟨r, fun j bit => x 0 j bit - r j bit, ?_, ?_, fun j bit => add_sub_cancel _ _⟩
  · dsimp only [Finset.restrict, senderOTRealViews, senderOTView1, Round.receivedOracleRefl]
    simp only [hsp0]
    rfl
  · dsimp only [Finset.restrict, senderOTRealViews, senderOTView1, Round.receivedOracleRefl]
    simp only [hsp1]
    rfl

end SenderCombiner

end Cslib.Crypto.Protocols.MPC
