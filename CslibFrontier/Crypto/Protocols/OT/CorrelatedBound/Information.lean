/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Probability.PMF.Independence
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Tactic.UniformRelabel

/-!
# Information-theoretic upper bound on oblivious transfer from correlated randomness

For a joint law of a correlated source `(A, B)`, Alice's and Bob's final views `(V_A, V_B)`, a
public transcript `T`, and `k` random oblivious transfer (ROT) outputs `(S, R)`:

1. Conditional mutual information satisfies deterministic data processing
   (`condMutualInfo_map_le_of_comp`) and transcript monotonicity
   (`condMutualInfo_map_pair_fst_le_of_eq_zero`, `condMutualInfo_map_pair_snd_le_of_eq_zero`),
   provided in `Cslib.Probability.MutualInformation.DataProcessing`.
2. For `k` independent, correct, and perfectly private random OTs with public transcript `T`, the
   conditional mutual information `I(S; R | T)` equals `k` bits (`condMutualInfo_rot_eq`).
3. Combining data processing and transcript non-increase yields the Ahlswede–Csiszár-style bound
   `k ≤ I(A; B)` (`natCast_le_mutualInfo_of_rot`)
   [AhlswedeCsiszar1993; NascimentoWinter2008; CoverThomas2006].

## Main definitions

* `Cslib.Crypto.Protocols.OT.otSelect`: 1-out-of-2 bit selection from a pair.
* `Cslib.Crypto.Protocols.OT.rotChoices`: receiver choice vector extracted from `k` ROT outputs.
* `Cslib.Crypto.Protocols.OT.rotReceived`: receiver selected bits extracted from `k` ROT outputs.
* `Cslib.Crypto.Protocols.OT.rotUnselected`: sender unselected bits with respect to `rotChoices`.

## Main results

* `Cslib.Crypto.Protocols.OT.condMutualInfo_le_mutualInfo_of_internal_le_external`: bridge from
  `Cslib.Communication.internalInfoCost ≤ Cslib.Communication.externalInfoCost` to
  `I(X; Y | T) ≤ I(X; Y)`.
* `Cslib.Crypto.Protocols.OT.condMutualInfo_rot_eq`: `I(S; R | T) = k` for `k` correct and
  perfectly private random OTs.
* `Cslib.Crypto.Protocols.OT.natCast_le_mutualInfo_of_rot`: the upper bound `(k : ℝ) ≤ I(A; B)`.

## Implementation notes

* Entropy and mutual information are measured in bits (`Real.logb 2`), matching
  `Cslib.Probability.PMF` and `Cslib.Communication`.
* Party privacy hypotheses are expressed directly with `Cslib.Probability.PMF.IndepUniform` rather
  than a separate wrapper predicate.
* The observables `otSelect`, `rotChoices`, `rotReceived`, and `rotUnselected` are marked
  `@[expose]` so downstream protocol proofs can unfold them definitionally.

## References

* [R. Ahlswede and I. Csiszár, *Common Randomness in Information Theory and Cryptography.
  Part I: Secret Sharing*][AhlswedeCsiszar1993] (bibliographic metadata verified; primary full text
  uninspected; locators unverified).
* [A. C. A. Nascimento and A. Winter, *On the Oblivious-Transfer Capacity of Noisy
  Resources*][NascimentoWinter2008] (bibliographic metadata verified; primary full text uninspected;
  locators unverified).
* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
  (information-theoretic background; locators unverified).
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib.Probability Cslib.Probability.PMF Cslib.Communication
open scoped ENNReal

variable {Ω α β γ δ τ : Type*}

/-! ### Communication cost bridge and OT observables -/

/-- Bridge from `Cslib.Communication`: whenever `internalInfoCost ≤ externalInfoCost`, the
conditional mutual information between the inputs given the transcript is at most the input
mutual information: `I(X; Y | T) ≤ I(X; Y)`. -/
theorem condMutualInfo_le_mutualInfo_of_internal_le_external [Finite α] [Finite β] [Finite τ]
    (law : PMF (α × β × τ)) (hle : internalInfoCost law ≤ externalInfoCost law) :
    condMutualInfo (law.map fun (x, y, t) => (t, x, y)) ≤
      mutualInfo (law.map fun (x, y, _) => (x, y)) := by
  have hid := externalInfoCost_sub_internalInfoCost law
  linarith

/-! ### Oblivious transfer observables and the `k ≤ I(A; B)` lower bound -/

/-- 1-out-of-2 selection from a pair `pair = (m₀, m₁)` by choice bit `c`. -/
@[expose] def otSelect (pair : Bool × Bool) (c : Bool) : Bool :=
  if c then pair.2 else pair.1

/-- Selecting bit `0` from `pair = (m₀, m₁)` returns `m₀`. -/
@[simp] theorem otSelect_false (pair : Bool × Bool) : otSelect pair false = pair.1 := rfl

/-- Selecting bit `1` from `pair = (m₀, m₁)` returns `m₁`. -/
@[simp] theorem otSelect_true (pair : Bool × Bool) : otSelect pair true = pair.2 := rfl

/-- Two bit pairs agreeing on both `c` and `!c` under `otSelect` are equal. -/
theorem pair_eq_of_otSelect_eq {a b : Bool × Bool} (c : Bool)
    (h : otSelect a c = otSelect b c) (h' : otSelect a (!c) = otSelect b (!c)) :
    a = b := by
  cases c
  · exact Prod.ext h h'
  · exact Prod.ext h' h

/-- The receiver choice vector `(c₀, ..., c_{k-1})` extracted from `k` ROT receiver outputs. -/
@[expose] def rotChoices {k : ℕ} (R : Fin k → Bool × Bool) : Fin k → Bool :=
  fun j => (R j).1

/-- The receiver output vector `(y₀, ..., y_{k-1})` extracted from `k` ROT receiver outputs. -/
@[expose] def rotReceived {k : ℕ} (R : Fin k → Bool × Bool) : Fin k → Bool :=
  fun j => (R j).2

/-- The sender's unselected bits `(m_{j, !c_j})_{j < k}` relative to receiver outputs `R`. -/
@[expose] def rotUnselected {k : ℕ} (S R : Fin k → Bool × Bool) : Fin k → Bool :=
  fun j => otSelect (S j) (!(R j).1)

private def bitFlip {k : ℕ} : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun c j := !(c j)
  invFun c j := !(c j)
  left_inv c := funext fun j => Bool.not_not (c j)
  right_inv c := funext fun j => Bool.not_not (c j)

private theorem indepUniform_comp_fst [Fintype β] [Nonempty β] {ν : PMF Ω} {X : Ω → α}
    {Y : Ω → β} (f : α → γ) (h : IndepUniform ν X Y) :
    IndepUniform ν (fun ω => f (X ω)) Y := by
  refine ⟨?_⟩
  simpa [PMF.map_comp, PMF.map_bind, PMF.bind_map, Function.comp_def] using
    congrArg (PMF.map (Prod.map f id)) h.map_pair_eq

private theorem indepUniform_map_snd_equiv [Fintype β] [Nonempty β] {ν : PMF Ω} {X : Ω → α}
    {Y : Ω → β} (e : β ≃ β) (h : IndepUniform ν X Y) :
    (ν.map fun ω => (X ω, Y ω)).map (Prod.map id e) = ν.map fun ω => (X ω, Y ω) := by
  rw [h.map_pair_eq, PMF.map_bind]
  congr 1 with x : 1
  relabel_uniform e

private theorem condMutualInfo_eq_zero_of_indepUniform [Finite τ] [Finite α] [Fintype β]
    [Nonempty β] (ν : PMF Ω) (T : Ω → τ) (A : Ω → α) (B : Ω → β)
    (h : IndepUniform ν (fun ω => (A ω, T ω)) B) :
    condMutualInfo (ν.map fun ω => (T ω, A ω, B ω)) = 0 := by
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun t a => (ν.map fun ω => (A ω, T ω)) (a, t))
    (fun _ b => (PMF.uniformOfFintype β) b) fun t a b => ?_
  let e : (α × τ) × β ≃ τ × α × β :=
    ((Equiv.prodComm α τ).prodCongr (Equiv.refl β)).trans (Equiv.prodAssoc τ α β)
  have hmap : ν.map (fun ω => (T ω, A ω, B ω)) = (ν.map fun ω => ((A ω, T ω), B ω)).map e := by
    rw [PMF.map_comp]
    rfl
  rw [hmap, h.map_pair_eq, map_equiv_apply]
  exact bind_map_prodMk_apply _ _ ((a, t), b)

private theorem condMutualInfo_eq_entropy_sub_of_determined [Finite τ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → τ) (A : Ω → α) (B : Ω → β)
    (f : τ → α → β) (hdet : ∀ ω ∈ ν.support, B ω = f (C ω) (A ω)) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      entropy (ν.map fun ω => (C ω, B ω)) - entropy (ν.map C) := by
  rw [condMutualInfo_map,
    entropy_map_eq_of_comp ν (F := fun ω => (C ω, A ω)) (G := fun ω => (C ω, A ω, B ω))
      (e := fun (c, a) => (c, a, f c a))
      (fun ⟨_, _⟩ ⟨_, _⟩ h => by
        cases h
        rfl)
      (fun ω hω => Prod.ext rfl (Prod.ext rfl (hdet ω hω)))]
  ring

private theorem rotReceived_indepUniform {k : ℕ} (ν : PMF Ω)
    (T : Ω → τ) (S R : Ω → Fin k → Bool × Bool)
    (hCorrect : ∀ ω ∈ ν.support, ∀ j : Fin k, (R ω j).2 = otSelect (S ω j) (R ω j).1)
    (hAlicePriv : IndepUniform ν (fun ω => (S ω, T ω)) (fun ω => rotChoices (R ω)))
    (hBobPriv : IndepUniform ν (fun ω => (T ω, R ω)) (fun ω => rotUnselected (S ω) (R ω))) :
    IndepUniform ν (fun ω => (T ω, rotChoices (R ω))) (fun ω => rotReceived (R ω)) := by
  have hFlipST := indepUniform_map_snd_equiv bitFlip hAlicePriv
  have hTC_flip : (ν.map fun ω => (T ω, rotChoices (R ω))).map (Prod.map id (bitFlip (k := k))) =
      ν.map fun ω => (T ω, rotChoices (R ω)) :=
    indepUniform_map_snd_equiv bitFlip (indepUniform_comp_fst Prod.snd hAlicePriv)
  have hTCU : IndepUniform ν (fun ω => (T ω, rotChoices (R ω)))
      (fun ω => rotUnselected (S ω) (R ω)) :=
    indepUniform_comp_fst (fun p => (p.1, rotChoices p.2)) hBobPriv
  have hEq : ν.map (fun ω => ((T ω, rotChoices (R ω)), rotReceived (R ω))) =
      (ν.map fun ω => ((T ω, rotChoices (R ω)), rotUnselected (S ω) (R ω))).map
        (Prod.map (Prod.map id bitFlip) id) := by
    have hLHS : ν.map (fun ω => ((T ω, rotChoices (R ω)), rotReceived (R ω))) =
        (ν.map fun ω => ((S ω, T ω), rotChoices (R ω))).map fun ((s, t), c) =>
          ((t, c), fun j => otSelect (s j) (c j)) := by
      rw [PMF.map_comp]
      exact map_congr_on_support ν _ _ fun ω hω =>
        Prod.ext rfl (funext fun j => hCorrect ω hω j)
    rw [hLHS, ← hFlipST, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  refine ⟨?_⟩
  rw [hEq, hTCU.map_pair_eq, PMF.map_bind]
  conv_rhs => rw [← hTC_flip, PMF.bind_map]
  congr 1 with tc : 1
  rw [PMF.map_comp]
  rfl

/-- For `k` independent correct and perfectly private random OTs over a public transcript `T`,
the conditional mutual information `I(S; R | T)` equals `k` bits.

Here `hAlicePriv` states that the receiver's choice vector `rotChoices (R ω)` is uniform and
independent of `(S ω, T ω)` (implied by Alice's semi-honest simulation), and `hBobPriv` states
that the sender's unselected bits `rotUnselected (S ω) (R ω)` are uniform and independent of
`(T ω, R ω)` (implied by Bob's semi-honest simulation). -/
theorem condMutualInfo_rot_eq [Finite τ] {k : ℕ} (ν : PMF Ω)
    (T : Ω → τ) (S R : Ω → Fin k → Bool × Bool)
    (hCorrect : ∀ ω ∈ ν.support, ∀ j : Fin k, (R ω j).2 = otSelect (S ω j) (R ω j).1)
    (hAlicePriv : IndepUniform ν (fun ω => (S ω, T ω)) (fun ω => rotChoices (R ω)))
    (hBobPriv : IndepUniform ν (fun ω => (T ω, R ω)) (fun ω => rotUnselected (S ω) (R ω))) :
    condMutualInfo (ν.map fun ω => (T ω, S ω, R ω)) = k := by
  have hCR : condMutualInfo (ν.map fun ω => (T ω, S ω, R ω)) =
      condMutualInfo (ν.map fun ω => (T ω, S ω, (rotChoices (R ω), rotReceived (R ω)))) :=
    (condMutualInfo_map_congr ν T S (T := R)
      (T' := fun ω => (rotChoices (R ω), rotReceived (R ω)))
      (e := fun r => (rotChoices r, rotReceived r)) (fun _ _ h => funext fun j =>
        Prod.ext (congrFun (congrArg Prod.fst h) j) (congrFun (congrArg Prod.snd h) j))
      (fun _ _ => rfl)).symm
  have hSC := condMutualInfo_eq_zero_of_indepUniform ν T S (fun ω => rotChoices (R ω)) hAlicePriv
  have hSY := condMutualInfo_eq_entropy_sub_of_determined ν
    (fun ω => (T ω, rotChoices (R ω))) S (fun ω => rotReceived (R ω))
    (fun tc s j => otSelect (s j) (tc.2 j)) fun ω hω => funext (hCorrect ω hω)
  have hTCY := rotReceived_indepUniform ν T S R hCorrect hAlicePriv hBobPriv
  rw [hCR, condMutualInfo_map_prodMk_right_eq_add, hSC, zero_add, hSY, hTCY.map_pair_eq,
    entropy_prod, entropy_uniform, BitString.logb_card]
  ring

/-- **Ahlswede–Csiszár-style upper bound on oblivious transfer from correlated randomness**:
any two-party public-transcript execution over correlated source `(A, B)` whose views satisfy
`I(V_A; V_B | T) ≤ I(A; B)` and that produces `k` independent, correct, perfectly semi-honest
private random OTs satisfies `(k : ℝ) ≤ I(A; B)`. -/
theorem natCast_le_mutualInfo_of_rot
    [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite τ] {k : ℕ} (ν : PMF Ω)
    (A : Ω → α) (B : Ω → β) (VA : Ω → γ) (VB : Ω → δ) (T : Ω → τ)
    (S R : Ω → Fin k → Bool × Bool)
    (hTranscript : condMutualInfo (ν.map fun ω => (T ω, VA ω, VB ω)) ≤
      mutualInfo (ν.map fun ω => (A ω, B ω)))
    (outA : γ → Fin k → Bool × Bool) (hOutA : ∀ ω ∈ ν.support, S ω = outA (VA ω))
    (outB : δ → Fin k → Bool × Bool) (hOutB : ∀ ω ∈ ν.support, R ω = outB (VB ω))
    (hCorrect : ∀ ω ∈ ν.support, ∀ j : Fin k, (R ω j).2 = otSelect (S ω j) (R ω j).1)
    (hAlicePriv : IndepUniform ν (fun ω => (S ω, T ω)) (fun ω => rotChoices (R ω)))
    (hBobPriv : IndepUniform ν (fun ω => (T ω, R ω)) (fun ω => rotUnselected (S ω) (R ω))) :
    (k : ℝ) ≤ mutualInfo (ν.map fun ω => (A ω, B ω)) := by
  calc (k : ℝ)
      = condMutualInfo (ν.map fun ω => (T ω, S ω, R ω)) :=
        (condMutualInfo_rot_eq ν T S R hCorrect hAlicePriv hBobPriv).symm
    _ ≤ condMutualInfo (ν.map fun ω => (T ω, VA ω, VB ω)) :=
        condMutualInfo_map_le_of_comp ν T VA S VB R outA hOutA outB hOutB
    _ ≤ mutualInfo (ν.map fun ω => (A ω, B ω)) := hTranscript

end Cslib.Crypto.Protocols.OT
