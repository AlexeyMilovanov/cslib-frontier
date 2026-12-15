/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy
import CslibFrontier.Crypto.Protocols.MPC.DPF
import CslibFrontier.Crypto.Protocols.MPC.DPF.Concrete
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Distributed Point Functions (DPF), Distributed Comparison Functions (DCF), and DIF

Concrete evaluations and negative boundary witnesses for:
1. Full-domain `tableDPF` 2-server PIR and depth-3 BGI `treeDPF` over `ZMod 7` and `ZMod 2`.
2. Negative DPF witness: flipping a single CW control bit breaks off-path cancellation
   (`¬ brokenTreeDPF.Correct`).
3. DCF (`<` and `≤`) and DIF over `ZMod 7` and `ZMod 8` (top endpoint `b = 111`, empty `a > b`,
   singleton `a = b`, depth `d = 0`, and exact wire lengths `35` / `70`).
4. Concrete DPF/PIR exact boundaries, parameter regimes, and separations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCDPF

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.DCF Probability

/-! ### 1. `tableDPF` 2-server PIR, depth-3 `treeDPF`, and broken-CW negative witness -/

private def toyPRG :
    PRG.Generator (BitString 4) ((BitString 4 × Bool) × (BitString 4 × Bool)) where
  toFun s :=
    ((![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true], xor (s 0) (s 3)),
     (![s 2, xor (s 1) (s 3), !(s 0), s 1], xor (s 1) (s 2)))

private def convZMod7 (s : BitString 4) : ZMod 7 := ((equivFin 4 s).val : ZMod 7)
private def convZMod2 (s : BitString 4) : ZMod 2 := if s 0 then 1 else 0
private def seed0 : BitString 4 := ![true, false, true, false]
private def seed1 : BitString 4 := ![false, true, true, true]
private def targetAlpha : Fin 3 → Bool := ![true, false, true]

private def keysZMod7 : DPFTreeKey 4 3 (ZMod 7) × DPFTreeKey 4 3 (ZMod 7) :=
  treeDPFGenOfSeeds toyPRG convZMod7 seed0 seed1 targetAlpha 5

private def keysZMod2 : DPFTreeKey 4 3 (ZMod 2) × DPFTreeKey 4 3 (ZMod 2) :=
  treeDPFGenOfSeeds toyPRG convZMod2 seed0 seed1 targetAlpha 1

example :
    (let P := (tableDPF (Fin 4) (ZMod 7)).toPIRScheme (M := ZMod 7)
     let db4 : Fin 4 → ZMod 7 := ![3, 6, 1, 5]
     let k0 : Fin 4 → ZMod 7 := ![2, 5, 4, 1]
     P.reconstruct 2 () (fun b => P.answer b db4 (if b then fun x => pointFn 2 1 x - k0 x else k0))
       = db4 2) ∧
    (∀ x : Fin 3 → Bool,
      dpfLeafShare convZMod7 false
        (dpfEvalState toyPRG ⟨keysZMod7.1.initSeed, false⟩ keysZMod7.1.cws x) keysZMod7.1.cwOut +
      dpfLeafShare convZMod7 true
        (dpfEvalState toyPRG ⟨keysZMod7.2.initSeed, true⟩ keysZMod7.2.cws x) keysZMod7.2.cwOut =
        pointFn targetAlpha (5 : ZMod 7) x) ∧
    (∀ x : Fin 3 → Bool,
      dpfLeafShare convZMod2 false
        (dpfEvalState toyPRG ⟨keysZMod2.1.initSeed, false⟩ keysZMod2.1.cws x) keysZMod2.1.cwOut +
      dpfLeafShare convZMod2 true
        (dpfEvalState toyPRG ⟨keysZMod2.2.initSeed, true⟩ keysZMod2.2.cws x) keysZMod2.2.cwOut =
        pointFn targetAlpha (1 : ZMod 2) x) := by decide

private def flipLevel0CtrlL (k : DPFTreeKey 4 3 (ZMod 2)) : DPFTreeKey 4 3 (ZMod 2) :=
  { k with cws := fun i => if i = 0 then { k.cws 0 with ctrlL := !(k.cws 0).ctrlL } else k.cws i }

private noncomputable def brokenTreeDPF :
    TwoPartyDPF (Fin 3 → Bool) (ZMod 2) (DPFTreeKey 4 3 (ZMod 2)) where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString 4)
    let s₁ ← ProbComp.uniform (BitString 4)
    let (k₀, k₁) := treeDPFGenOfSeeds toyPRG convZMod2 s₀ s₁ α β
    pure (flipLevel0CtrlL k₀, flipLevel0CtrlL k₁)
  eval b k x := dpfLeafShare convZMod2 b (dpfEvalState toyPRG ⟨k.initSeed, b⟩ k.cws x) k.cwOut

example : ¬ brokenTreeDPF.Correct := by
  intro hcorr
  have hbad : ∃ xOff : Fin 3 → Bool,
      let k₀' := flipLevel0CtrlL keysZMod2.fst
      let k₁' := flipLevel0CtrlL keysZMod2.snd
      xOff ≠ targetAlpha ∧
        dpfLeafShare convZMod2 false
          (dpfEvalState toyPRG ⟨k₀'.initSeed, false⟩ k₀'.cws xOff) k₀'.cwOut +
        dpfLeafShare convZMod2 true
          (dpfEvalState toyPRG ⟨k₁'.initSeed, true⟩ k₁'.cws xOff) k₁'.cwOut ≠ 0 := by decide
  obtain ⟨xOff, hxne, hnonzero⟩ := hbad
  have hk : (flipLevel0CtrlL keysZMod2.fst, flipLevel0CtrlL keysZMod2.snd) ∈
      (ProbComp.eval (brokenTreeDPF.gen targetAlpha 1)).support := by
    simp only [brokenTreeDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨seed0, PMF.mem_support_uniformOfFintype _,
      seed1, PMF.mem_support_uniformOfFintype _, rfl⟩
  have heval := hcorr targetAlpha 1 xOff _ _ hk
  rw [pointFn_of_ne 1 hxne] at heval
  exact hnonzero heval

/-! ### 2. DCF and DIF over `ZMod 7` and `ZMod 8` (wire lengths, top/empty/depth-0 boundaries) -/

private def toyDCFExp (m : ℕ) (s : List Bool) : List Bool :=
  let pref := (List.range m).map fun i => s.getD i false
  s ++ pref ++ [false] ++ s ++ pref ++ [false]

example :
    let α : BitString 3 := ![true, false, false]
    let xLt : BitString 3 := ![false, true, true]
    let xGt : BitString 3 := ![true, false, true]
    let conv : BitString 3 → ZMod 7 := fun s => ((equivFin 3 s).val : ZMod 7)
    let leaf : BitString 4 → ZMod 7 := fun s => ((equivFin 4 s).val : ZMod 7)
    (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 xLt + dcfEval (toyDCFExp 3) conv leaf k.2 xLt = 2 ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 0 ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 xGt + dcfEval (toyDCFExp 3) conv leaf k.2 xGt = 0) ∧
    (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
      k ∈ (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 2) ∧
    (∃ k : DCFKey 4 0 (ZMod 7) × DCFKey 4 0 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 Fin.elim0 +
        dcfEval (toyDCFExp 3) conv leaf k.2 Fin.elim0 = 4) := by
  intro α xLt xGt conv leaf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support_nonempty
    have hc := dcfEval_add_eq_compFn (toyDCFExp 3) 4 3 3 conv leaf α 2 hk
    exact ⟨k, hk, by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support_nonempty
    have hc := dcfEval_add_eq_compLeFn (toyDCFExp 3) 4 3 3 conv leaf α 2 hk
    exact ⟨k, hk, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ :=
      (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4)).support_nonempty
    have hc := dcfEval_add_eq_genCompFn (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4 hk Fin.elim0
    exact ⟨k, hk, by simpa [genCompFn] using hc⟩

example :
    let a : BitString 3 := ![true, true, false]
    let bTop : BitString 3 := fun _ => true
    let bLow : BitString 3 := ![false, true, true]
    let conv : BitString 3 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    let leaf : BitString 4 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    (∃ k : DCFKey 4 3 (ZMod (2 ^ 3)) × DCFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 a 3)).support ∧
      (encDCFKey 4 3 3 k.1).length = 35 ∧ decodeDCFKey 4 3 3 (encodeDCFKey 3 k.1) = k.1) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support ∧
      (encDIFKey 4 3 3 k.1).length = 70 ∧
      difEval (toyDCFExp 3) conv leaf k.1 a + difEval (toyDCFExp 3) conv leaf k.2 a = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bTop + difEval (toyDCFExp 3) conv leaf k.2 bTop = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bLow + difEval (toyDCFExp 3) conv leaf k.2 bLow = 0) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support ∧
      ∀ x, difEval (toyDCFExp 3) conv leaf k.1 x + difEval (toyDCFExp 3) conv leaf k.2 x = 0) := by
  intro a bTop bLow conv leaf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 a 3)).support_nonempty
    exact ⟨k, hk, by simp [encDCFKey], decodeDCFKey_encodeDCFKey k.1⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bTop 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, by rw [encDIFKey_apply]; simp, by rw [hi]; decide, by rw [hi]; decide,
      by rw [hi]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bLow 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, fun x => by rw [hi, intervalFn_of_gt (by decide)]⟩

section DPFConcreteSecurity

open Turing.MultiTapeTM
open scoped NNReal

/-! ### 3. Concrete DPF/PIR exact boundaries, parameter regimes, and separations -/

example :
    (dyadicSize 4 : ℝ≥0) * (1 / 16) < 1 ∧
    2 * (dyadicSize 4 : ℝ≥0) * (1 / 32) < 1 ∧
    (3 / 4 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0)⁻¹) ^ (1 * (0 + 2)) ∧
    (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0)⁻¹) ^ 1 := by
  have hdy : dyadicSize 4 = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdy]; norm_num
  · rw [hdy]; norm_num
  · rw [one_mul, pow_two]
    exact le_tsub_of_add_le_left (by norm_num)
  · rw [pow_one]
    exact le_tsub_of_add_le_left (by norm_num)

example (b : Bool) (α₀ α₁ : ℕ → Fin 2) (β : ℕ → ZMod 3)
    (Within : ℕ → Unit → ((n : ℕ) → (Fin 2 → ZMod 3) → ProbComp Bool) → Prop)
    (WithinR : ℕ → Unit → ((n : ℕ) → (Fin 2 → ZMod 2) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => (ProbComp.eval
        ((tableDPF (Fin 2) (ZMod 3)).gen (α₀ n) (β n) >>= fun p =>
          pure (if b then p.snd else p.fst))).bind
        fun k => ProbComp.eval (D n k))
      (fun D n => (ProbComp.eval (ProbComp.uniform (Fin 2 → ZMod 3))).bind
        fun k => ProbComp.eval (D n k))
      Within (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun D n => (ProbComp.eval
        (((tableDPF (Fin 2) (ZMod 2)).toPIRScheme (M := ZMod 2)).serverQuery b (α₀ n))).bind
        fun k => ProbComp.eval (D n k))
      (fun D n => (ProbComp.eval
        (((tableDPF (Fin 2) (ZMod 2)).toPIRScheme (M := ZMod 2)).serverQuery b (α₁ n))).bind
        fun k => ProbComp.eval (D n k))
      WithinR (fun _ _ => 0) :=
  ⟨tableDPF_indistinguishableWithin (X := fun _ => Fin 2) (G := fun _ => ZMod 3)
      b α₀ β Within,
   tableDPF_pir_indistinguishableWithin (X := fun _ => Fin 2) (R := fun _ => ZMod 2)
      (M := fun _ => ZMod 2) b α₀ α₁ WithinR⟩

example (b : Bool) (β : ℕ → List Bool) (hβ : ∀ κ, (β κ).length = κ)
    (Within : ℕ → Unit → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        (ProbComp.eval (treeDPFKeyWord constZeroGenerator b (fun _ => []) β κ)) (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + 0 * (κ + 2) + κ)) (D κ))
      Within (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b (fun _ => 0) (fun _ => []) κ))
        (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + 1 + 0 * (κ + 3) + 1)) (D κ))
      Within (fun _ _ => 0) :=
  ⟨treeDPF_word_depth_zero_indistinguishableWithin constZeroGenerator b (fun _ => 0)
      (fun _ => []) β (fun _ => rfl) (fun _ => rfl) hβ Within,
   treeDPF_pir_depth_zero_indistinguishableWithin constZeroGenerator b (fun _ => 0)
      (fun _ => []) (fun _ => rfl) (fun _ => rfl) Within⟩

example (b : Bool) :
    ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [false]) (fun _ => []) m)) (D m))
        (fun (D : Distinguisher) m =>
          distinguishingGame (BitString.uniformList (m + 1 * (m + 2) + m)) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [false]) (fun _ => []) m)) (D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + 1 * (m + 2) + m)) (D m))
        (fun _ (_ : Unit) D => IsPPT encBool D) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [false]) (fun _ => []) m)) (D m))
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [true]) (fun _ => []) m)) (D m))
        (fun _ (_ : Unit) D => IsPPT encBool D) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
            (fun _ => 1) (fun _ => [false]) m)) (D m))
        (fun (D : Distinguisher) m =>
          distinguishingGame (BitString.uniformList (m + 1 + 1 * (m + 3) + 1)) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
            (fun _ => 1) (fun _ => [false]) m)) (D m))
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
            (fun _ => 1) (fun _ => [true]) m)) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
        (fun κ => ProbComp.eval (treeDPFKeyWord constZeroGenerator b
          (fun _ => [false]) (fun _ => []) κ))
        (fun κ => BitString.uniformList (κ + 1 * (κ + 2) + κ)) ∧
    ¬ ComputationallyIndistinguishable
        (fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
          (fun _ => 1) (fun _ => [false]) κ))
        (fun κ => BitString.uniformList (κ + 1 + 1 * (κ + 3) + 1)) := by
  have hquarter : (1 / 4 : ℝ≥0) < 1 - ((2 : ℝ≥0)⁻¹) ^ (1 * (0 + 2)) := by
    rw [one_mul, pow_two]
    exact lt_tsub_iff_right.mpr (by norm_num)
  have hhalf_lt : (1 / 4 : ℝ≥0) < 1 - ((2 : ℝ≥0)⁻¹) ^ (1 : ℕ) := by
    rw [pow_one]
    exact lt_tsub_iff_right.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_treeDPF_word_indistinguishableWithin_of_unbounded constZeroGenerator
      length_constZeroGenerator b (fun _ => 1) (fun _ => [false]) (fun _ => [])
      (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 4 : ℝ≥0)) 0 () rfl rfl
      trivial hquarter
  · exact not_treeDPF_word_indistinguishableWithin_zeroPRG b (depth := fun _ => 1)
      (α := fun _ => [false]) (β := fun _ => [])
      (Within := fun _ (_ : Unit) D => IsPPT encBool D) (ε := fun _ _ => (1 / 4 : ℝ≥0))
      1 () le_rfl rfl isPPT_zeroPRGSeedCWZeroDist hhalf_lt
  · exact not_treeDPF_word_targetPrivacy_zeroPRG b
      (α₀ := fun _ => [false]) (β₀ := fun _ => [])
      (α₁ := fun _ => [true]) (β₁ := fun _ => [])
      (Within := fun _ (_ : Unit) D => IsPPT encBool D) (ε := fun _ _ => (1 / 2 : ℝ≥0))
      1 () le_rfl rfl rfl isPPT_zeroPRGCtrlBitDist (by norm_num)
  · exact not_treeDPF_pir_indistinguishableWithin_zeroPRG b (depth := fun _ => 1)
      (α := fun _ => [false]) (Within := fun _ (_ : Unit) _ => True)
      (ε := fun _ _ => (1 / 4 : ℝ≥0)) 0 () le_rfl rfl trivial hhalf_lt
  · exact not_treeDPF_pir_queryPrivacy_zeroPRG b (depth := fun _ => 1)
      (α₀ := fun _ => [false]) (α₁ := fun _ => [true]) (Within := fun _ (_ : Unit) _ => True)
      (ε := fun _ _ => (1 / 2 : ℝ≥0)) 0 () le_rfl rfl rfl rfl rfl trivial (by norm_num)
  · exact not_computationallyIndistinguishable_treeDPF_zeroPRG b (depth := fun _ => 1)
      (β := fun _ => []) (fun _ => le_rfl) (fun _ => rfl)
  · exact not_computationallyIndistinguishable_treeDPF_pir_zeroPRG b (depth := fun _ => 1)
      (fun _ => le_rfl) (fun _ => rfl)

end DPFConcreteSecurity

end CslibFrontierTests.Crypto.MPCDPF
