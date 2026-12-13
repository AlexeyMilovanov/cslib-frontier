/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity, Adaptive Strategy & Negative Privacy Tests for `OfflineOnlineCPIR`

External-module client tests for `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnline`,
tracked under `#12909`:

* `witness_simplePIROfflineOnline`: concrete non-vacuity witness for true offline-hint SimplePIR
  at `r = 2, c = 2, n = 2, B = 1, w = 8, η = 1` (`8 < 256`, `setupUpload = 0`, `hint = 32`,
  `upload = 16`, `download = 16`, `IsCorrectFor 3`, total wire `≤ 128`).
* `witness_hintlessPIROfflineOnline`: concrete non-vacuity witness for zero-hint HintlessPIR at
  `r = 2, c = 2, n = 1, B = 1, w = 6, m = 1, Q = 2 ^ 20 + 1` (odd), `η = 1, η_rlwe = 1`
  (`setupUpload = 0`, `hint = 0`, `upload = 96`, `download = 96`, `IsCorrectFor 3`, plus
  anti-smuggling `clientInit` DB-independence).
* `adaptiveStrategy_hintAndHistory_isPolyTime`: `Q = 2` input-reading
  `AdaptiveQueryStrategy.IsPolyTime` witness branching dynamically on `hintWire` and prior
  `queryWires`.
* `indexLeakingOfflineOnline_multiQueryAdvantage_eq_one`,
  `not_isMultiQueryCompPrivate_indexLeaking`, and `not_isMultiQueryCompPrivate_hintPadLeaking`:
  negative privacy witnesses linked from `manual/programs-crypto-and-probability/assumptions.md`,
  verifying that `IsMultiQueryCompPrivate` rejects both direct index leakage and OTP mask smuggling
  through `(setupUploadWire, hintWire)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PIROfflineOnline

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open scoped NNReal

/-! ### 1. SimplePIR Concrete Non-Vacuity Witness -/

/-- Concrete offline-hint SimplePIR instance at `r = 2, c = 2, n = 2, B = 1, w = 8, η = 1`. -/
private noncomputable def simplePIRWitness :
    OfflineOnlineCPIR (Fin 2 × Fin 2) (Fin (2 ^ 1)) :=
  simplePIROfflineOnline (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1

/-- Non-vacuity witness for `simplePIROfflineOnline`: simultaneously verifies `0` setup upload,
`32`-bit offline DB hint, `16`-bit per-query upload and download, `3`-query exact correctness,
and total `3`-query communication `≤ 128` bits. -/
private theorem witness_simplePIROfflineOnline :
    simplePIRWitness.HasSetupUploadBound 0 ∧
      simplePIRWitness.HasHintBound (fun _ => 32) ∧
      simplePIRWitness.HasUploadBound 3 (fun _ => 16) ∧
      simplePIRWitness.HasDownloadBound 3 (fun _ => 16) ∧
      simplePIRWitness.IsCorrectFor 3 ∧
      ∀ κ D is tr, tr ∈ (ProbComp.eval (simplePIRWitness.runTrace κ D 3 is)).support →
        tr.totalComm ≤ 128 := by
  have hsetup : simplePIRWitness.HasSetupUploadBound 0 :=
    hasSetupUploadBound_simplePIROfflineOnline _ _ _ 2 2 1
  have hhint : simplePIRWitness.HasHintBound (fun _ => 32) := by
    simpa [simplePIRWitness] using hasHintBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
  have hup : simplePIRWitness.HasUploadBound 3 (fun _ => 16) := by
    simpa [simplePIRWitness] using hasUploadBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1 3
  have hdown : simplePIRWitness.HasDownloadBound 3 (fun _ => 16) := by
    simpa [simplePIRWitness] using hasDownloadBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1 3
  have hcorr : simplePIRWitness.IsCorrectFor 3 :=
    isCorrect_simplePIROfflineOnline (fun _ => by norm_num) 3
  refine ⟨hsetup, hhint, hup, hdown, hcorr, fun κ D is tr htr => ?_⟩
  have htot := OfflineOnlineCPIR.totalComm_le_of_bounds hsetup hhint hup hdown κ D is tr htr
  simpa using htot

/-! ### 2. HintlessPIR Concrete Non-Vacuity Witness (Odd `Q = 2 ^ 20 + 1`) -/

/-- Concrete HintlessPIR parameter witness with odd RLWE modulus:
`r = 2, c = 2, n = 1, B = 1, w = 6, m = 1, Q = 2 ^ 20 + 1`. -/
private def hintlessWitnessParams : HintlessPIRParams where
  r := 2
  c := 2
  n := 1
  B := 1
  w := 6
  m := 1
  Q := 2 ^ 20 + 1

private instance : NeZero hintlessWitnessParams.Q :=
  ⟨by norm_num [hintlessWitnessParams]⟩

/-- Concrete zero-hint HintlessPIR instance at `hintlessWitnessParams` with `η = 1, η_rlwe = 1`. -/
private noncomputable def hintlessPIRWitness :
    OfflineOnlineCPIR (Fin 2 × Fin 2) (Fin (2 ^ 1)) :=
  hintlessPIROfflineOnline (fun _ => 1) (fun _ => 6) (fun _ => 1) (fun _ => 1)
    (fun _ => 2 ^ 20 + 1) (fun _ => 1) 2 2 1

/-- Exact fixed-width wire bit counts for `hintlessWitnessParams` (`up = 96`, `down = 96`). -/
private theorem hintlessWitnessParams_comm_bits :
    hintlessUploadBits hintlessWitnessParams = 96 ∧
      hintlessDownloadBits hintlessWitnessParams = 96 := by
  have hQsize : Nat.size (2 ^ 20 + 1) = 21 := by decide
  constructor <;>
    simp only [hintlessUploadBits, hintlessDownloadBits, hintlessWitnessParams,
      HintlessPIRParams.d, HintlessPIRParams.numBlocks, hQsize] <;>
    norm_num

/-- Non-vacuity witness for `hintlessPIROfflineOnline`: simultaneously verifies `0` setup upload,
`0` offline DB hint, `96`-bit per-query upload and download, `3`-query exact correctness, and
anti-smuggling database-independence of `clientInit`. -/
private theorem witness_hintlessPIROfflineOnline :
    hintlessPIRWitness.HasSetupUploadBound 0 ∧
      hintlessPIRWitness.HasHintBound 0 ∧
      hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.IsCorrectFor 3 ∧
      ∀ κ D crs cst0 setupWire,
        crs ∈ (ProbComp.eval (hintlessPIRWitness.sampleCRS κ)).support →
        (cst0, setupWire) ∈ (ProbComp.eval (hintlessPIRWitness.clientSetup κ crs)).support →
        hintlessPIRWitness.clientInit κ cst0 crs
            (hintlessPIRWitness.serverPreprocess κ D crs setupWire).2 =
          hintlessPIRWitness.clientInit κ cst0 crs [] := by
  have hsetup : hintlessPIRWitness.HasSetupUploadBound 0 :=
    hasSetupUploadBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1
  have hhint : hintlessPIRWitness.HasHintBound 0 :=
    hasHintBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1
  have hup : hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) :=
    hintlessWitnessParams_comm_bits.1 ▸
      hasUploadBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1 3
  have hdown : hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) :=
    hintlessWitnessParams_comm_bits.2 ▸
      hasDownloadBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1 3
  have hcorr : hintlessPIRWitness.IsCorrectFor 3 := by
    refine isCorrect_hintlessPIROfflineOnline (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num) 3
  refine ⟨hsetup, hhint, hup, hdown, hcorr, fun κ D crs cst0 setupWire h1 h2 => ?_⟩
  exact OfflineOnlineCPIR.clientInit_db_indep_of_hintBound_zero hhint h1 h2

/-! ### 3. Input-Reading `Q = 2` `AdaptiveQueryStrategy.IsPolyTime` Witness -/

/-- Index encoding for `Fin 2` via `encNat`. -/
private def encFin2 : Fin 2 ↪ List Bool :=
  ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

private def fin2OfBool (b : Bool) : Fin 2 := if b then 1 else 0

/-- Witness of a genuinely input-reading `Q = 2` adaptive query strategy: query 0 branches on
`hintWire.headD false`, and query 1 branches on the prior query wire `(hist 0).headD false`. -/
private theorem adaptiveStrategy_hintAndHistory_isPolyTime
    {P : OfflineOnlineCPIR (Fin 2) Bool} (encCRS : ∀ κ, P.CRS κ ↪ List Bool) :
    OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime (Q := 2) encCRS encFin2 fun _ =>
      { choose := fun k _ _ hintWire hist =>
          if h : k.val = 0 then fin2OfBool (hintWire.headD false)
          else fin2OfBool ((hist ⟨0, Nat.pos_of_ne_zero h⟩).headD false) } := by
  have hfin2 : ComputableInPolyTime fin2OfBool encBool encFin2 := by
    refine ComputableInPolyTime.of_finite (encOut := encFin2) fin2OfBool
  intro k
  fin_cases k
  · refine ⟨fun p => fin2OfBool (p.2.2.2.1.headD false), ?_, fun κ crs sw hw hist => by simp⟩
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  · refine ⟨fun p => fin2OfBool ((p.2.2.2.2.headD []).headD false), ?_,
        fun κ crs sw hw hist => ?_⟩
    · unfold OfflineOnlineCPIR.encAdaptiveInput
      realize_ppt
    · simp [List.ofFn_succ, List.ofFn_zero]

/-! ### 4. Negative Privacy Witnesses (`assumptions.md`) -/

/-- Trivially insecure zero-hint `OfflineOnlineCPIR` scheme that sends `encNat i.val` in the clear
as `queryWire` and answers with `[D i]`. -/
private def indexLeakingOfflineOnline : OfflineOnlineCPIR (Fin 2) Bool where
  CRS _ := Unit
  ClientSetupState _ := Unit
  ServerState _ := Unit
  ClientState _ := Unit
  QueryState _ := Unit
  sampleCRS _ := pure ()
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ _ _ _ := ((), [])
  clientInit _ _ _ _ := ()
  query _ _ i := pure ((), (), encNat i.val)
  answer _ D _ qWord :=
    ((), [D ⟨(Decoder.nat.decode qWord) % 2, Nat.mod_lt _ (by decide)⟩])
  reconstruct _ _ _ _ aWord := aWord.headD false

/-- `indexLeakingOfflineOnline` is perfectly correct for every query count `Q`. -/
private theorem isCorrect_indexLeakingOfflineOnline : indexLeakingOfflineOnline.IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace,
    indexLeakingOfflineOnline] at htr
  supp_cases htr with ⟨u, st, hst, rfl⟩
  cases u
  refine funext fun j => (OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := indexLeakingOfflineOnline) (fun _ _ _ => True) trivial
    (fun k hk _ _ _ _ cst' qst qW hq => by
      simp only [indexLeakingOfflineOnline, AdaptiveQueryStrategy.ofStatic, ProbComp.eval_pure,
        PMF.support_pure] at hq
      rcases hq with ⟨rfl, rfl, rfl⟩
      refine ⟨trivial, ?_⟩
      simp only [indexLeakingOfflineOnline, AdaptiveQueryStrategy.ofStatic, Decoder.decode_enc,
        Nat.mod_eq_of_lt (is ⟨k, hk⟩).isLt, Fin.eta, List.headD_cons])
    Q le_rfl st hst).2 j

/-- Concrete negative privacy witness: `indexLeakingOfflineOnline` has `multiQueryAdvantage = 1`
between constant strategies `0` and `1` at `Q = 1`. -/
private theorem indexLeakingOfflineOnline_multiQueryAdvantage_eq_one (κ : ℕ) (D : Fin 2 → Bool) :
    indexLeakingOfflineOnline.multiQueryAdvantage κ D 1
        (.ofStatic fun _ => 0) (.ofStatic fun _ => 1)
        (fun v => pure (decide (v.queryWires 0 = encNat 1))) = 1 := by
  have hEval (i : Fin 2) : (ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
      (.ofStatic fun _ => i))).bind
        (fun v => ProbComp.eval (pure (decide (v.queryWires 0 = encNat 1)))) =
      PMF.pure (decide (i = 1)) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [indexLeakingOfflineOnline, OfflineOnlineCPIR.runQueryLoop,
      AdaptiveQueryStrategy.ofStatic, pmf_norm, show (0 : Fin 1) = Fin.last 0 from rfl,
      Fin.snoc_last]
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.eq_zero j]
      simp
  rw [OfflineOnlineCPIR.multiQueryAdvantage, hEval 0, hEval 1]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-- Asymptotic negative privacy witness: `indexLeakingOfflineOnline` is NOT
`IsMultiQueryCompPrivate` (a uniform strict-PPT word-level distinguisher achieves constant
advantage `1`). -/
private theorem not_isMultiQueryCompPrivate_indexLeaking (D : Fin 2 → Bool) :
    ¬ indexLeakingOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encFin2 D 1 := by
  intro hPriv
  let dec := Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  let Adv : Crypto.Distinguisher := fun _ w =>
    pure (decide ((dec.decode w).2.2.2.headD [] = encNat 1))
  have hdec := dec.computableInPolyTime
  have hAdv : IsPPT encBool Adv := by
    dsimp only [Adv]
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide ((dec.decode p.2).2.2.2.headD [] = encNat 1))
        (encProd encUnary encBits) encBool := by
      realize_ppt
    exact hf.isPPTOn
  have hneg := hPriv (fun _ => .ofStatic fun _ => 0) (fun _ => .ofStatic fun _ => 1)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _) Adv hAdv
  have hEval (i : Fin 2) (κ : ℕ) : distinguishingGame
      ((ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
        (.ofStatic fun _ => i))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) =
      PMF.pure (decide (i = 1)) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv, dec, indexLeakingOfflineOnline,
      OfflineOnlineCPIR.runQueryLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      OfflineOnlineCPIR.encServerViewWords, AdaptiveQueryStrategy.ofStatic, pmf_norm,
      List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_zero, List.nil_append,
      Decoder.decode_enc, List.headD_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.eq_zero j]
      simp
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
  refine hneg.congr fun κ => ?_
  dsimp only
  rw [hEval 0 κ, hEval 1 κ]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-- Insecure scheme whose query bit `xor r (i = 1)` is marginally uniform in isolation, while
`clientSetup` sends `r` in `setupUploadWire` and `serverPreprocess` copies it into `hintWire`.
Demonstrates that `ServerView` / `IsMultiQueryCompPrivate` catches setup/hint mask smuggling. -/
private noncomputable def hintPadLeakingOfflineOnline : OfflineOnlineCPIR (Fin 2) Bool where
  CRS _ := Unit
  ClientSetupState _ := Bool
  ServerState _ := Unit
  ClientState _ := Bool
  QueryState _ := Unit
  sampleCRS _ := pure ()
  clientSetup _ _ := do
    let r ← ProbComp.uniform Bool
    return (r, [r])
  serverPreprocess _ _ _ setupWire := ((), setupWire)
  clientInit _ cst0 _ _ := cst0
  query _ r i := pure (r, (), [xor r (decide (i = 1))])
  answer _ D _ _ := ((), [D 0, D 1])
  reconstruct _ i _ _ aWord := aWord.getD i.val false

/-- Negative privacy witness: `hintPadLeakingOfflineOnline` has uniform single-query wire marginal
yet fails `IsMultiQueryCompPrivate` (`advantage = 1`) because `ServerView` includes `hintWire` and
`setupUploadWire`. -/
private theorem not_isMultiQueryCompPrivate_hintPadLeaking (D : Fin 2 → Bool) :
    ¬ hintPadLeakingOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encFin2 D 1 := by
  intro hPriv
  let dec := Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  let Adv : Crypto.Distinguisher := fun _ w =>
    let v := dec.decode w
    pure (xor (v.2.2.1.headD false) ((v.2.2.2.headD []).headD false))
  have hdec := dec.computableInPolyTime
  have hAdv : IsPPT encBool Adv := by
    dsimp only [Adv]
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          let v := dec.decode p.2
          xor (v.2.2.1.headD false) ((v.2.2.2.headD []).headD false))
        (encProd encUnary encBits) encBool := by
      realize_ppt
    exact hf.isPPTOn
  have hneg := hPriv (fun _ => .ofStatic fun _ => 0) (fun _ => .ofStatic fun _ => 1)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _) Adv hAdv
  have hEval (i : Fin 2) (κ : ℕ) : distinguishingGame
      ((ProbComp.eval (hintPadLeakingOfflineOnline.multiQueryServerView κ D 1
        (.ofStatic fun _ => i))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) =
      PMF.pure (decide (i = 1)) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv, dec, hintPadLeakingOfflineOnline,
      OfflineOnlineCPIR.runQueryLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      OfflineOnlineCPIR.encServerViewWords, AdaptiveQueryStrategy.ofStatic, pmf_norm,
      ProbComp.eval_uniform, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_zero, List.nil_append, Decoder.decode_enc, List.headD_cons]
    have hxor (r : Bool) : xor r (xor r (decide (i = 1))) = decide (i = 1) := by
      cases r <;> cases decide (i = 1) <;> rfl
    simp [hxor]
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
  refine hneg.congr fun κ => ?_
  dsimp only
  rw [hEval 0 κ, hEval 1 κ]
  apply NNReal.coe_injective
  simp [Game.succProbability]

end CslibFrontierTests.Crypto.PIROfflineOnline
