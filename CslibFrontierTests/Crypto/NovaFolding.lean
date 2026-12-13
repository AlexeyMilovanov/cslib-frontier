/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.NovaFolding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for Nova Relaxed R1CS Folding

Concrete `ZMod 17`, `PrimeOrderGroupFamily`, and free-module checks exercising
`CslibFrontier.Crypto.Protocols.NovaFolding`:
1. Satisfying two standard cubic R1CS instances (`x₀ = w₀³`) with nonzero cross-term
   `T = ![16, 12]`, folding completeness (`nova_fold_complete`), and 3-challenge extraction
   recovering `(W₁, W₂, T, 4)`.
2. Two-step iterated folding completeness from `novaTrivialInstance` / `novaTrivialWitness`,
   yielding `u = 5`, `E ≠ 0`, and agreement with `novaIVCVerifierFold`.
3. Discrete-log collision branch on `gW`: both via
   `novaExtractThreeChallenge_eq_inr_of_foldWitness_ne` and via a genuine 3-satisfying `ZMod 17`
   colliding instance exercising `nova_fold_threeChallenge_extract` and
   `nova_fold_threeChallenge_extract_standard`.
4. Concrete `schnorrGroups` `(23, 11, 2)` witness composing `nova_fold_threeChallenge_extract`,
   `extractDL_of_fin_one_dlRelation`, `extractDL_of_dlRelation`, and
   `vecPedersenLaw_perfectHiding`.
5. Free `ZMod 17`-module (`Fin 5 → ZMod 17`) instantiation witnessing `ck.gW`-binding non-vacuously
   and firing `nova_fold_accepting_card_le_two_of_gW_binding` and
   `nova_fold_interactive_soundness_le_of_gW_binding` on an unsatisfiable target.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NovaFolding

open Cslib.Crypto Cslib.Crypto.Protocols.NovaFolding Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete R1CS over `ZMod 17` (`m = 2, l = 1, n = 2`) encoding `x₀ = w₀³` via `w₀ * w₀ = w₁`
and `w₀ * w₁ = x₀`. -/
def exR1CS17 : R1CSInstance (ZMod 17) 2 1 2 where
  A := ![![0, 0, 1, 0], ![0, 0, 1, 0]]
  B := ![![0, 0, 1, 0], ![0, 0, 0, 1]]
  C := ![![0, 0, 0, 1], ![0, 1, 0, 0]]

/-- Concrete commitment key over `ZMod 17`. -/
def exKey17 : NovaCommitmentKey 17 (ZMod 17) 2 2 where
  gW := ![1, 3]
  gE := ![5, 7]
  h := 11

/-- First concrete public input `x₁ = ![8]`. -/
def exX₁ : Fin 1 → ZMod 17 := ![8]

/-- First concrete witness `W₁ = ![2, 4]`. -/
def exW₁ : Fin 2 → ZMod 17 := ![2, 4]

/-- Second concrete public input `x₂ = ![10]` (`3^3 = 27 ≡ 10 (mod 17)`). -/
def exX₂ : Fin 1 → ZMod 17 := ![10]

/-- Second concrete witness `W₂ = ![3, 9]`. -/
def exW₂ : Fin 2 → ZMod 17 := ![3, 9]

theorem ex_sat_standard₁ : exR1CS17.IsSatisfied exX₁ exW₁ := by
  unfold R1CSInstance.IsSatisfied exR1CS17 exX₁ exW₁ assembleZ
  decide

theorem ex_sat_standard₂ : exR1CS17.IsSatisfied exX₂ exW₂ := by
  unfold R1CSInstance.IsSatisfied exR1CS17 exX₂ exW₂ assembleZ
  decide

theorem ex_crossTerm_ne_zero :
    novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂ = ![16, 12] ∧
      novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · unfold novaCrossTerm exR1CS17 exX₁ exW₁ exX₂ exW₂ assembleZ
    decide
  · unfold novaCrossTerm exR1CS17 exX₁ exW₁ exX₂ exW₂ assembleZ
    decide

theorem novaFold_zmod17_complete_and_extract :
    let U₁ : CommittedRelaxedR1CS 17 (ZMod 17) 2 1 :=
      toCommittedRelaxed (vecPedersen exKey17.gW exKey17.h exW₁ 2) exX₁
    let U₂ : CommittedRelaxedR1CS 17 (ZMod 17) 2 1 :=
      toCommittedRelaxed (vecPedersen exKey17.gW exKey17.h exW₂ 5) exX₂
    let W₁ : RelaxedR1CSWitness 17 2 2 := toRelaxedWitness exW₁ 2
    let W₂ : RelaxedR1CSWitness 17 2 2 := toRelaxedWitness exW₂ 5
    let T := novaCrossTerm exR1CS17 U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W
    let commT := vecPedersen exKey17.gE exKey17.h T 4
    let W'₀ := novaFoldWitness W₁ W₂ T 4 1
    let W'₁ := novaFoldWitness W₁ W₂ T 4 2
    let W'₂ := novaFoldWitness W₁ W₂ T 4 3
    (novaFoldInstance U₁ U₂ commT 1).IsSatisfied exR1CS17 exKey17 W'₀ ∧
      (novaFoldInstance U₁ U₂ commT 2).IsSatisfied exR1CS17 exKey17 W'₁ ∧
      (novaFoldInstance U₁ U₂ commT 3).IsSatisfied exR1CS17 exKey17 W'₂ ∧
      novaExtractThreeChallenge (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂ = Sum.inl (W₁, W₂, T, 4) ∧
      novaExtractThreeChallengeStandard (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂ =
        Sum.inl (W₁, exW₂, 5) ∧
      T = ![16, 12] := by
  have hU₁ : (toCommittedRelaxed (m := 2) (vecPedersen exKey17.gW exKey17.h exW₁ 2)
      exX₁).IsSatisfied exR1CS17 exKey17 (toRelaxedWitness (m := 2) exW₁ 2) :=
    (isSatisfied_toCommittedRelaxed_iff exR1CS17 exKey17 _ exX₁ exW₁ 2).mpr ⟨rfl, ex_sat_standard₁⟩
  have hU₂ : (toCommittedRelaxed (m := 2) (vecPedersen exKey17.gW exKey17.h exW₂ 5)
      exX₂).IsSatisfied exR1CS17 exKey17 (toRelaxedWitness (m := 2) exW₂ 5) :=
    (isSatisfied_toCommittedRelaxed_iff exR1CS17 exKey17 _ exX₂ exW₂ 5).mpr ⟨rfl, ex_sat_standard₂⟩
  have hExt : novaExtractThreeChallenge (1 : ZMod 17) 2 3
      (novaFoldWitness (toRelaxedWitness exW₁ 2) (toRelaxedWitness exW₂ 5)
        (novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂) 4 1)
      (novaFoldWitness (toRelaxedWitness exW₁ 2) (toRelaxedWitness exW₂ 5)
        (novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂) 4 2)
      (novaFoldWitness (toRelaxedWitness exW₁ 2) (toRelaxedWitness exW₂ 5)
        (novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂) 4 3) =
      Sum.inl (toRelaxedWitness exW₁ 2, toRelaxedWitness exW₂ 5,
        novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂, 4) :=
    novaExtractThreeChallenge_novaFoldWitness
      (by decide : (1 : ZMod 17) ≠ 2) (by decide) (by decide) _ _ _ _
  refine ⟨nova_fold_complete exR1CS17 exKey17 _ _ _ _ hU₁ hU₂ 4 1,
    nova_fold_complete exR1CS17 exKey17 _ _ _ _ hU₁ hU₂ 4 2,
    nova_fold_complete exR1CS17 exKey17 _ _ _ _ hU₁ hU₂ 4 3,
    hExt, ?_, ex_crossTerm_ne_zero.1⟩
  dsimp only [novaExtractThreeChallengeStandard, toCommittedRelaxed]
  rw [show (toRelaxedWitness (m := 2) (q := 17) exW₁ 2).W = exW₁ from rfl,
    show (toRelaxedWitness (m := 2) (q := 17) exW₂ 5).W = exW₂ from rfl, hExt]
  simp only [toRelaxedWitness, ↓reduceIte]

theorem novaIVC_zmod17_twoStep_witness :
    let steps : List (NovaIVCStep 17 1 2) := [⟨exX₁, exW₁, 2, 1, 2⟩, ⟨exX₂, exW₂, 5, 4, 3⟩]
    let init := (novaTrivialInstance (q := 17) (G := ZMod 17) (m := 2) (l := 1),
      novaTrivialWitness (q := 17) (m := 2) (n := 2))
    let final := novaIVCFold exR1CS17 exKey17 init steps
    final.1.IsSatisfied exR1CS17 exKey17 final.2 ∧
      final.1 = novaIVCVerifierFold novaTrivialInstance
        (novaIVCProverTranscript exR1CS17 exKey17 init steps) ∧
      final.1.u = 5 ∧ final.2.E ≠ 0 := by
  let steps : List (NovaIVCStep 17 1 2) := [⟨exX₁, exW₁, 2, 1, 2⟩, ⟨exX₂, exW₂, 5, 4, 3⟩]
  have hsteps : ∀ st ∈ steps, exR1CS17.IsSatisfied st.x st.W := by
    intro st hst
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact ex_sat_standard₁
    · exact ex_sat_standard₂
  have hvals : (novaIVCFold exR1CS17 exKey17 (novaTrivialInstance, novaTrivialWitness)
      steps).1.u = 5 ∧
      (novaIVCFold exR1CS17 exKey17 (novaTrivialInstance, novaTrivialWitness)
        steps).2.E ≠ 0 := by
    unfold novaIVCFold novaIVCFoldStep novaFoldInstance novaFoldWitness toCommittedRelaxed
      toRelaxedWitness novaTrivialInstance novaTrivialWitness novaCrossTerm exR1CS17 exKey17
      exX₁ exW₁ exX₂ exW₂ assembleZ vecPedersen
    decide
  exact ⟨nova_ivc_from_trivial_invariant exR1CS17 exKey17 steps hsteps,
    novaIVCFold_fst_eq_verifierFold exR1CS17 exKey17 _ steps, hvals.1, hvals.2⟩

/-- R1CS over `ZMod 17` (`m = 1, l = 1, n = 2`) with constraint `w₀ * u = u * x₀` (leaving `w₁`
unconstrained), permitting a genuinely satisfying third folded witness carrying a `gW` collision. -/
def colR1CS17 : R1CSInstance (ZMod 17) 1 1 2 where
  A := ![![0, 0, 1, 0]]
  B := ![![1, 0, 0, 0]]
  C := ![![0, 1, 0, 0]]

/-- Commitment key over `ZMod 17` with explicit collision `1 * gW 1 + 6 * h = 11 + 6 = 0`. -/
def colKey17 : NovaCommitmentKey 17 (ZMod 17) 1 2 where
  gW := ![1, 11]
  gE := ![5]
  h := 1

theorem novaFold_zmod17_dlRelation_witness :
    let W₁ : RelaxedR1CSWitness 17 1 2 := toRelaxedWitness ![2, 0] 1
    let W₂ : RelaxedR1CSWitness 17 1 2 := toRelaxedWitness ![3, 0] 2
    let T := novaCrossTerm colR1CS17 1 ![2] W₁.W 1 ![3] W₂.W
    let commT := vecPedersen colKey17.gE colKey17.h T 4
    let U₁ : CommittedRelaxedR1CS 17 (ZMod 17) 1 1 :=
      toCommittedRelaxed (vecPedersen colKey17.gW colKey17.h W₁.W 1) ![2]
    let U₂ : CommittedRelaxedR1CS 17 (ZMod 17) 1 1 :=
      toCommittedRelaxed (vecPedersen colKey17.gW colKey17.h W₂.W 2) ![3]
    let W'₀ := novaFoldWitness W₁ W₂ T 4 1
    let W'₁ := novaFoldWitness W₁ W₂ T 4 2
    let W'₂_cheat : RelaxedR1CSWitness 17 1 2 :=
      { novaFoldWitness W₁ W₂ T 4 3 with
        W := (novaFoldWitness W₁ W₂ T 4 3).W + ![0, 1]
        rW := (novaFoldWitness W₁ W₂ T 4 3).rW + 6 }
    (novaFoldInstance U₁ U₂ commT 1).IsSatisfied colR1CS17 colKey17 W'₀ ∧
      (novaFoldInstance U₁ U₂ commT 2).IsSatisfied colR1CS17 colKey17 W'₁ ∧
      (novaFoldInstance U₁ U₂ commT 3).IsSatisfied colR1CS17 colKey17 W'₂_cheat ∧
      ∃ rel : DLRelation 17 1 2,
        novaExtractThreeChallenge (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂_cheat = Sum.inr rel ∧
        novaExtractThreeChallengeStandard (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂_cheat = Sum.inr rel ∧
        IsNontrivialDLRelation colKey17 rel ∧ rel.aW ≠ 0 ∧ rel.aE = 0 := by
  intro W₁ W₂ T commT U₁ U₂ W'₀ W'₁ W'₂_cheat
  have hs₁ : colR1CS17.IsSatisfied ![2] ![2, 0] := by
    unfold R1CSInstance.IsSatisfied colR1CS17 assembleZ; decide
  have hs₂ : colR1CS17.IsSatisfied ![3] ![3, 0] := by
    unfold R1CSInstance.IsSatisfied colR1CS17 assembleZ; decide
  have hU₁ : U₁.IsSatisfied colR1CS17 colKey17 W₁ :=
    (isSatisfied_toCommittedRelaxed_iff colR1CS17 colKey17 _ ![2] W₁.W 1).mpr ⟨rfl, hs₁⟩
  have hU₂ : U₂.IsSatisfied colR1CS17 colKey17 W₂ :=
    (isSatisfied_toCommittedRelaxed_iff colR1CS17 colKey17 _ ![3] W₂.W 2).mpr ⟨rfl, hs₂⟩
  have hsat₀ := nova_fold_complete colR1CS17 colKey17 U₁ U₂ W₁ W₂ hU₁ hU₂ 4 1
  have hsat₁ := nova_fold_complete colR1CS17 colKey17 U₁ U₂ W₁ W₂ hU₁ hU₂ 4 2
  have hsat₂ : (novaFoldInstance U₁ U₂ commT 3).IsSatisfied colR1CS17 colKey17 W'₂_cheat := by
    unfold novaFoldInstance W'₂_cheat novaFoldWitness commT T U₁ U₂ W₁ W₂ toCommittedRelaxed
      toRelaxedWitness novaCrossTerm colR1CS17 colKey17 assembleZ vecPedersen
    decide
  have hne : W₁.W + (3 : ZMod 17) • W₂.W ≠ W'₂_cheat.W := by
    unfold W'₂_cheat novaFoldWitness W₁ W₂ toRelaxedWitness
    decide
  have hext_eq := novaExtractThreeChallenge_eq_inr_of_foldWitness_ne (q := 17) (r₂ := 3)
    (by decide : (1 : ZMod 17) ≠ 2) W₁ W₂ T 4 W'₂_cheat hne
  have hext_std_eq : novaExtractThreeChallengeStandard (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂_cheat =
      Sum.inr ⟨W₁.W + (3 : ZMod 17) • W₂.W - W'₂_cheat.W, 0,
        W₁.rW + (3 : ZMod 17) * W₂.rW - W'₂_cheat.rW⟩ := by
    dsimp only [W'₀, W'₁]
    simp only [novaExtractThreeChallengeStandard, hext_eq]
  have hext_spec := nova_fold_threeChallenge_extract colR1CS17 colKey17 U₁ U₂ commT
    (by decide : (1 : ZMod 17) ≠ 2) (by decide) (by decide) W'₀ W'₁ W'₂_cheat hsat₀ hsat₁ hsat₂
  have hext_std := nova_fold_threeChallenge_extract_standard colR1CS17 colKey17 U₁
    (vecPedersen colKey17.gW colKey17.h W₂.W 2) ![3] commT
    (by decide : (1 : ZMod 17) ≠ 2) (by decide) (by decide) W'₀ W'₁ W'₂_cheat hsat₀ hsat₁ hsat₂
  rw [hext_eq] at hext_spec
  rw [hext_std_eq] at hext_std
  obtain ⟨-, haW, haE⟩ := hext_spec
  exact ⟨hsat₀, hsat₁, hsat₂, _, hext_eq, hext_std_eq, hext_std, haW, haE⟩

private def schnorrDesc23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private abbrev Q23 : Type := ZMod (schnorrGroups.order schnorrDesc23)

private abbrev G23 : Type := schnorrGroups.Carrier schnorrDesc23

private def schnorrKey23 : NovaCommitmentKey (schnorrGroups.order schnorrDesc23) G23 1 1 where
  gW _ := (1 : Q23) • schnorrGroups.generator schnorrDesc23
  gE _ := (1 : Q23) • schnorrGroups.generator schnorrDesc23
  h := (2 : Q23) • schnorrGroups.generator schnorrDesc23

private def zeroR1CS11 : R1CSInstance Q23 1 1 1 where
  A := 0
  B := 0
  C := 0

/-- Concrete `schnorrGroups` (`(23, 11, 2)`) witness discharging all hypotheses of
`nova_fold_threeChallenge_extract`, `extractDL_of_fin_one_dlRelation`, `extractDL_of_dlRelation`,
and `vecPedersenLaw_perfectHiding` for trapdoor `α = 2` and `γE = ![1]`. -/
theorem novaFold_schnorr23_dl_extract_and_hiding :
    let g := schnorrGroups.generator schnorrDesc23
    let W₁ : RelaxedR1CSWitness (schnorrGroups.order schnorrDesc23) 1 1 :=
      toRelaxedWitness ![3] 1
    let W₂ : RelaxedR1CSWitness (schnorrGroups.order schnorrDesc23) 1 1 :=
      toRelaxedWitness ![4] 2
    let U₁ : CommittedRelaxedR1CS (schnorrGroups.order schnorrDesc23) G23 1 1 :=
      toCommittedRelaxed (vecPedersen schnorrKey23.gW schnorrKey23.h W₁.W 1) ![3]
    let U₂ : CommittedRelaxedR1CS (schnorrGroups.order schnorrDesc23) G23 1 1 :=
      toCommittedRelaxed (vecPedersen schnorrKey23.gW schnorrKey23.h W₂.W 2) ![4]
    let commT : G23 := 0
    let W'₀ := novaFoldWitness W₁ W₂ 0 0 1
    let W'₁ := novaFoldWitness W₁ W₂ 0 0 2
    let W'₂_cheat : RelaxedR1CSWitness (schnorrGroups.order schnorrDesc23) 1 1 :=
      { novaFoldWitness W₁ W₂ 0 0 3 with
        W := (novaFoldWitness W₁ W₂ 0 0 3).W + ![2]
        rW := (novaFoldWitness W₁ W₂ 0 0 3).rW + (-1) }
    vecPedersenLaw schnorrGroups schnorrDesc23 (fun _ : Fin 1 => g) ((2 : Q23) • g) ![0] =
        vecPedersenLaw schnorrGroups schnorrDesc23 (fun _ : Fin 1 => g) ((2 : Q23) • g) ![1] ∧
      (novaFoldInstance U₁ U₂ commT 1).IsSatisfied zeroR1CS11 schnorrKey23 W'₀ ∧
      (novaFoldInstance U₁ U₂ commT 2).IsSatisfied zeroR1CS11 schnorrKey23 W'₁ ∧
      (novaFoldInstance U₁ U₂ commT 3).IsSatisfied zeroR1CS11 schnorrKey23 W'₂_cheat ∧
      ∃ rel : DLRelation (schnorrGroups.order schnorrDesc23) 1 1,
        novaExtractThreeChallenge (1 : Q23) 2 3 W'₀ W'₁ W'₂_cheat = Sum.inr rel ∧
        IsNontrivialDLRelation schnorrKey23 rel ∧ rel.aE = 0 ∧ rel.b ≠ 0 ∧
        (-rel.b)⁻¹ * rel.aW 0 = (2 : Q23) ∧
        (-rel.b)⁻¹ * ((∑ i, rel.aW i * (1 : Q23)) + ∑ j, rel.aE j * (1 : Q23)) =
          (2 : Q23) := by
  intro g W₁ W₂ U₁ U₂ commT W'₀ W'₁ W'₂_cheat
  have hh : (2 : Q23) • g ≠ 0 := by
    intro h0
    have h0' : (2 : Q23) • schnorrGroups.generator schnorrDesc23 =
        (0 : Q23) • schnorrGroups.generator schnorrDesc23 := by
      simpa only [zero_smul] using h0
    exact (by decide : (2 : Q23) ≠ 0)
      (schnorrGroups.smul_generator_injective schnorrDesc23 h0')
  have hU₁ : U₁.IsSatisfied zeroR1CS11 schnorrKey23 W₁ :=
    (isSatisfied_toCommittedRelaxed_iff zeroR1CS11 schnorrKey23 _ ![3] W₁.W 1).mpr
      ⟨rfl, by simp [R1CSInstance.IsSatisfied, zeroR1CS11]⟩
  have hU₂ : U₂.IsSatisfied zeroR1CS11 schnorrKey23 W₂ :=
    (isSatisfied_toCommittedRelaxed_iff zeroR1CS11 schnorrKey23 _ ![4] W₂.W 2).mpr
      ⟨rfl, by simp [R1CSInstance.IsSatisfied, zeroR1CS11]⟩
  have hT0 : (0 : Fin 1 → Q23) = novaCrossTerm zeroR1CS11 U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W := by
    ext i; simp [novaCrossTerm, zeroR1CS11]
  have hcommT0 : commT = vecPedersen schnorrKey23.gE schnorrKey23.h (0 : Fin 1 → Q23) 0 := by
    simp [commT]
  have hsat₀ : (novaFoldInstance U₁ U₂ commT 1).IsSatisfied zeroR1CS11 schnorrKey23 W'₀ := by
    simpa only [← hT0, ← hcommT0] using
      nova_fold_complete zeroR1CS11 schnorrKey23 U₁ U₂ W₁ W₂ hU₁ hU₂ 0 1
  have hsat₁ : (novaFoldInstance U₁ U₂ commT 2).IsSatisfied zeroR1CS11 schnorrKey23 W'₁ := by
    simpa only [← hT0, ← hcommT0] using
      nova_fold_complete zeroR1CS11 schnorrKey23 U₁ U₂ W₁ W₂ hU₁ hU₂ 0 2
  have hsat₂_honest : (novaFoldInstance U₁ U₂ commT 3).IsSatisfied zeroR1CS11 schnorrKey23
      (novaFoldWitness W₁ W₂ 0 0 3) := by
    simpa only [← hT0, ← hcommT0] using
      nova_fold_complete zeroR1CS11 schnorrKey23 U₁ U₂ W₁ W₂ hU₁ hU₂ 0 3
  have hshift0 : vecPedersen schnorrKey23.gW schnorrKey23.h (![2] : Fin 1 → Q23) (-1) = 0 := by
    have hcoeff : ((2 : Q23) * 1 + (-1 : Q23) * 2) = 0 := by decide
    calc vecPedersen schnorrKey23.gW schnorrKey23.h (![2] : Fin 1 → Q23) (-1)
        = (2 : Q23) • ((1 : Q23) • g) + (-1 : Q23) • ((2 : Q23) • g) := by
            simp [vecPedersen, schnorrKey23, g]
      _ = ((2 : Q23) * 1 + (-1 : Q23) * 2) • g := by
            rw [smul_smul, smul_smul, add_smul]
      _ = 0 := by rw [hcoeff, zero_smul]
  have hsat₂ : (novaFoldInstance U₁ U₂ commT 3).IsSatisfied zeroR1CS11 schnorrKey23 W'₂_cheat := by
    rcases hsat₂_honest with ⟨hE, hW, -⟩
    refine ⟨hE, ?_, by
      simp [RelaxedR1CS.IsSatisfied, zeroR1CS11, W'₂_cheat, novaFoldWitness, W₁, W₂,
        toRelaxedWitness]⟩
    simpa only [W'₂_cheat, vecPedersen_add, hshift0, add_zero] using hW
  have hne : W₁.W + (3 : Q23) • W₂.W ≠ W'₂_cheat.W := by
    unfold W'₂_cheat novaFoldWitness W₁ W₂ toRelaxedWitness
    decide
  have hext_eq := novaExtractThreeChallenge_eq_inr_of_foldWitness_ne
    (q := schnorrGroups.order schnorrDesc23) (r₂ := 3)
    (by decide : (1 : Q23) ≠ 2) W₁ W₂ 0 0 W'₂_cheat hne
  have hext_spec := nova_fold_threeChallenge_extract zeroR1CS11 schnorrKey23 U₁ U₂ commT
    (by decide : (1 : Q23) ≠ 2) (by decide) (by decide) W'₀ W'₁ W'₂_cheat hsat₀ hsat₁ hsat₂
  rw [hext_eq] at hext_spec
  rcases hext_spec with ⟨hrel, haW, haE⟩
  have hfin1 := extractDL_of_fin_one_dlRelation schnorrGroups schnorrDesc23
    (fun j => (1 : Q23) • g) 2 (by simpa only [schnorrKey23, one_smul] using hrel.sum_eq_zero)
    haE haW
  have hgen := extractDL_of_dlRelation schnorrGroups schnorrDesc23 (fun _ => 1) (fun _ => 1) 2
    (by simpa only [schnorrKey23] using hrel.sum_eq_zero) hfin1.1
  exact ⟨vecPedersenLaw_perfectHiding schnorrGroups schnorrDesc23 _ hh ![0] ![1],
    hsat₀, hsat₁, hsat₂, _, hext_eq, hrel, haE, hfin1.1, hfin1.2, hgen⟩

/-- Standard-basis commitment key in the rank-5 free `ZMod 17`-module `Fin 5 → ZMod 17`. -/
def freeKey17 : NovaCommitmentKey 17 (Fin 5 → ZMod 17) 2 2 where
  gW i := Pi.single ⟨i.val, by omega⟩ 1
  gE j := Pi.single ⟨2 + j.val, by omega⟩ 1
  h := Pi.single 4 1

theorem freeKey17_gW_binding :
    ∀ (v₁ v₂ : Fin 2 → ZMod 17) (r₁ r₂ : ZMod 17),
      vecPedersen freeKey17.gW freeKey17.h v₁ r₁ = vecPedersen freeKey17.gW freeKey17.h v₂ r₂ →
        v₁ = v₂ := by
  intro v₁ v₂ r₁ r₂ heq
  ext i
  have hi := congr_fun heq ⟨i.val, by omega⟩
  fin_cases i <;>
    simpa [freeKey17, vecPedersen, Fin.sum_univ_two, Fin.isValue] using hi

theorem novaFold_zmod17_freeModule_interactive_soundness :
    let U₁ : CommittedRelaxedR1CS 17 (Fin 5 → ZMod 17) 2 1 :=
      toCommittedRelaxed (vecPedersen freeKey17.gW freeKey17.h exW₁ 2) exX₁
    let U_bad : CommittedRelaxedR1CS 17 (Fin 5 → ZMod 17) 2 1 :=
      toCommittedRelaxed
        (vecPedersen freeKey17.gW freeKey17.h (![1, 1] : Fin 2 → ZMod 17) (0 : ZMod 17))
        (![5] : Fin 1 → ZMod 17)
    ∀ (commT : Fin 5 → ZMod 17) (P : ZMod 17 → RelaxedR1CSWitness 17 2 2),
      (Finset.univ.filter fun r : ZMod 17 =>
          (novaFoldInstance U₁ U_bad commT r).IsSatisfied exR1CS17 freeKey17 (P r)).card ≤ 2 ∧
        ((PMF.uniformOfFintype (ZMod 17)).map fun r =>
            decide ((novaFoldInstance U₁ U_bad commT r).IsSatisfied exR1CS17 freeKey17
              (P r))) true ≤ (2 : ENNReal) / 17 := by
  intro U₁ U_bad commT P
  have hunsat : ¬ ∃ W_bad, U_bad.IsSatisfied exR1CS17 freeKey17 W_bad := by
    rintro ⟨W_bad, hE, hW, hR⟩
    have hE0 : W_bad.E = 0 := by
      have hE' : (∑ j : Fin 2, W_bad.E j • freeKey17.gE j) + W_bad.rE • freeKey17.h = 0 := by
        simpa [U_bad, toCommittedRelaxed, vecPedersen] using hE
      ext j
      have hj := congr_fun hE' ⟨2 + j.val, by omega⟩
      fin_cases j <;> simpa [freeKey17, Fin.sum_univ_two] using hj
    have hWval : W_bad.W = (![1, 1] : Fin 2 → ZMod 17) :=
      freeKey17_gW_binding W_bad.W _ W_bad.rW 0 hW
    simp only [RelaxedR1CS.IsSatisfied, U_bad, toCommittedRelaxed, hE0, hWval,
      one_smul, add_zero] at hR
    have hrow1 := congr_fun hR 1
    revert hrow1
    unfold exR1CS17 assembleZ
    decide
  exact ⟨nova_fold_accepting_card_le_two_of_gW_binding exR1CS17 freeKey17 U₁ U_bad commT
      (Or.inr hunsat) freeKey17_gW_binding P,
    nova_fold_interactive_soundness_le_of_gW_binding exR1CS17 freeKey17 U₁ U_bad commT
      (Or.inr hunsat) freeKey17_gW_binding P⟩

end CslibFrontierTests.Crypto.NovaFolding
