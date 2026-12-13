/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnlyPolyTime
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for strict-PPT compressed ML-DSA key-only reductions

Direct strict-PPT instantiations on a growing exponential-modulus parameter family with
input-reading hash and forger witnesses, satisfiability of the asymptotic theorems on a constant
toy family, and nonvacuity (`not_fixedHashSelfTargetMSIS_constZero`) for
`CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnlyPolyTime`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLDSACompressedKeyOnlyPolyTime

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Constant toy setup for asymptotic satisfiability -/

private abbrev toyParams : Params where
  n := 2
  q := 17
  k := 1
  ℓ := 1
  η := 1
  γ₁ := 6
  γ₂ := 2
  τ := 1
  β := 1

private instance : NeZero toyParams.q := ⟨by decide⟩

private theorem toyParams_valid : toyParams.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private def toySig : CompressedSignature toyParams where
  z := fun _ => ![1, 0]
  h := fun _ => ![true, false]
  c := ![1, 0]

private abbrev constToyParams (_ : ℕ) : Params := toyParams

private instance (κ : ℕ) : NeZero (constToyParams κ).q := ⟨Nat.succ_ne_zero 16⟩

private def constZeroHash (κ : ℕ) : Hash (constToyParams κ) := fun _ => 0

private theorem constZeroHash_isPolyTime : HashFamily.IsPolyTime constToyParams constZeroHash :=
  ComputableInPolyTime.const (polyResidues (0 : Fin toyParams.n → ZMod toyParams.q))

private def toyForger : CompressedForger constToyParams := fun _ _ => pure ([], toySig)

private theorem toyForger_isPPT : toyForger.IsPPT :=
  (ComputableInPolyTime.const (CompressedForgeryResidues.ofTyped ([], toySig))).isPPTOn.congr
    fun _ => rfl

/-! ### 2. Input-reading witnesses across a growing exponential-modulus parameter family -/

private def growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 4 * 2 ^ (κ + 1) + 1
  k := κ + 1
  ℓ := κ + 1
  η := 1
  γ₁ := 2 * 2 ^ (κ + 1)
  γ₂ := 2
  τ := 1
  β := 1

private instance (κ : ℕ) : NeZero (growingParams κ).q := ⟨Nat.succ_ne_zero _⟩

/-- `growingParams` yields valid parameters with exponential modulus `4 · 2^(κ + 1) + 1` and
`4 γ₂ < q` at every security parameter `κ`. -/
theorem growingParams_valid (κ : ℕ) :
    (growingParams κ).Valid ∧ 4 * (growingParams κ).γ₂ < (growingParams κ).q := by
  have hpow : 2 ≤ 2 ^ (κ + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (κ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨⟨by simp [growingParams], by simp [growingParams],
    ⟨2 ^ (κ + 1), by simp [growingParams]⟩,
    by simp [growingParams], by simp [growingParams]; omega⟩,
    by simp [growingParams]; omega⟩

/-- `growingParams` is polynomial-time computable in `encParams` (unary dimensions,
binary exponential modulus and masking bound). -/
theorem growingParams_polyTime :
    ComputableInPolyTime growingParams encUnary encParams := by
  have hsuccU : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary := by polytime
  have hpow : ComputableInPolyTime (fun κ => 2 ^ (κ + 1)) encUnary encNat := by polytime
  have hq : ComputableInPolyTime (fun κ => 4 * 2 ^ (κ + 1) + 1) encUnary encNat := by polytime
  have hγ₁ : ComputableInPolyTime (fun κ => 2 * 2 ^ (κ + 1)) encUnary encNat := by polytime
  exact encParams_mk_polyTime hsuccU hq hsuccU hsuccU
    (ComputableInPolyTime.const 1) hγ₁ (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)

/-- Non-trivial hash family on `growingParams` reading every diagonal entry of `w₁` and the first
`κ + 1` bits of `msg`. -/
private def growingHash (κ : ℕ) : Hash (growingParams κ) := fun ⟨w₁, msg⟩ j =>
  ((w₁ j j + if msg.getD j.val false then 1 else 0 : ℤ) : ZMod (growingParams κ).q)

private theorem growingParams_one_ne_zero (κ : ℕ) : (1 : ZMod (growingParams κ).q) ≠ 0 := by
  have hq1 : 1 < (growingParams κ).q := (growingParams_valid κ).1.one_lt_q
  intro h
  have hv := congrArg ZMod.val h
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq1, ZMod.val_zero] at hv
  exact Nat.one_ne_zero hv

/-- `growingHash` genuinely depends on both `w₁` and `msg` at every security parameter `κ`. -/
theorem growingHash_reads_inputs (κ : ℕ) :
    growingHash κ (fun _ _ => 1, []) ⟨0, Nat.succ_pos κ⟩ ≠
        growingHash κ (fun _ _ => 0, []) ⟨0, Nat.succ_pos κ⟩ ∧
      growingHash κ (fun _ _ => 0, [true]) ⟨0, Nat.succ_pos κ⟩ ≠
        growingHash κ (fun _ _ => 0, [false]) ⟨0, Nat.succ_pos κ⟩ := by
  simp [growingHash, growingParams_one_ne_zero κ]

private def hashInputDecoder : Decoder encHashInputWords :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.intBin)) Decoder.bits

/-- `growingHash` is a uniform deterministic polynomial-time commitment hash family on
`growingParams`. -/
theorem growingHash_isPolyTime : HashFamily.IsPolyTime growingParams growingHash := by
  have hP := growingParams_polyTime
  have hwords : ComputableInPolyTime (HashInput.words (P := growingParams))
      (encHashInput growingParams) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x : HashInput growingParams => x.secParam)
      (encHashInput growingParams) encUnary := hwords.fst'
  have _ : ComputableInPolyTime
      (fun x : HashInput growingParams => hashInputDecoder.decode x.words.2)
      (encHashInput growingParams) encHashInputWords :=
    hashInputDecoder.computableInPolyTime.comp hwords.snd'
  have hnat : ComputableInPolyTime
      (fun x : HashInput growingParams =>
        let (rows, msg) := hashInputDecoder.decode x.words.2
        (List.range (growingParams x.secParam).n).map fun j =>
          ((((rows.getD j []).getD j 0) +
            if msg.getD j false then 1 else 0) % ((growingParams x.secParam).q : ℤ)).toNat)
      (encHashInput growingParams) (encList encNat) := by
    polytime
  refine hnat.of_enc_eq fun x => congrArg (encList encNat) ?_
  have hdec : hashInputDecoder.decode x.words.2 = (intVecLists x.highBits, x.msg) :=
    Decoder.decode_enc hashInputDecoder _
  simp only [hdec]
  refine List.ext_getElem (by simp [polyResidues]) fun j hj _ => ?_
  have hjn : j < (growingParams x.secParam).n := by simpa [polyResidues] using hj
  have hjk : j < (growingParams x.secParam).k := hjn
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn, growingHash,
    intVecLists, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjn, hjk, dite_true,
    Option.getD_some, ZMod.toNat_emod_eq_val]
  rfl

/-- Non-trivial compressed key-only forger on `growingParams` reading both the public matrix `pk.A`
(along its diagonal) and the public target `pk.t` (across every entry) at every `κ`. -/
private def growingForger : CompressedForger growingParams := fun κ pk =>
  pure (List.ofFn fun i : Fin (growingParams κ).k => decide ((pk.t i ⟨0, Nat.succ_pos κ⟩).val = 0),
    { z := fun i => pk.A i i
      h := fun i j => decide ((pk.t i j).val = 0)
      c := pk.t ⟨0, Nat.succ_pos κ⟩ })

/-- `growingForger` genuinely depends on both `pk.A` and `pk.t` at every security parameter `κ`. -/
theorem growingForger_reads_inputs (κ : ℕ) :
    (growingForger κ ⟨fun _ _ _ => 1, 0⟩).eval ≠ (growingForger κ ⟨0, 0⟩).eval ∧
      (growingForger κ ⟨0, fun _ _ => 1⟩).eval ≠ (growingForger κ ⟨0, 0⟩).eval := by
  have hne := growingParams_one_ne_zero κ
  let out0 : List Bool × CompressedSignature (growingParams κ) :=
    (List.ofFn fun i : Fin (growingParams κ).k => decide (((0 : Fin (growingParams κ).k →
      Fin (growingParams κ).n → ZMod (growingParams κ).q) i ⟨0, Nat.succ_pos κ⟩).val = 0),
      { z := fun i => (0 : Matrix (Fin (growingParams κ).k) (Fin (growingParams κ).ℓ)
          (Fin (growingParams κ).n → ZMod (growingParams κ).q)) i i
        h := fun i j => decide (((0 : Fin (growingParams κ).k →
          Fin (growingParams κ).n → ZMod (growingParams κ).q) i j).val = 0)
        c := (0 : Fin (growingParams κ).k →
          Fin (growingParams κ).n → ZMod (growingParams κ).q) ⟨0, Nat.succ_pos κ⟩ })
  constructor <;> intro h <;>
    have h1 := congrArg (fun p => p out0) h <;>
    simp only [growingForger, ProbComp.eval_pure] at h1
  · rw [PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ fun heq =>
      hne (congrArg (fun o => o.2.z ⟨0, Nat.succ_pos κ⟩ ⟨0, Nat.succ_pos κ⟩) heq).symm] at h1
    exact zero_ne_one h1
  · rw [PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ fun heq =>
      hne (congrArg (fun o => o.2.c ⟨0, Nat.succ_pos κ⟩) heq).symm] at h1
    exact zero_ne_one h1

/-- `growingForger` is a uniform classical strict-PPT compressed key-only forger on
`growingParams`. -/
theorem growingForger_isPPT : growingForger.IsPPT := by
  have hP := growingParams_polyTime
  let encIn := ModuleLWE.encInput
    (fun κ => (growingParams κ).k) (fun κ => (growingParams κ).ℓ)
    (fun κ => (growingParams κ).n) (fun κ => (growingParams κ).q)
  have _ := ModuleLWE.Input.computableInPolyTime_matrixResidues
    (ComputableInPolyTime.id' (encIn := encIn)) (by polytime) (by polytime) (by polytime)
  have hdet : ComputableInPolyTime
      (fun x : ModuleLWE.Input
          (fun κ => (growingParams κ).k) (fun κ => (growingParams κ).ℓ)
          (fun κ => (growingParams κ).n) (fun κ => (growingParams κ).q) =>
        let A := List.ofFn fun i => polyVecResidues (x.matrix i)
        let t := polyVecResidues x.target
        CompressedForgeryResidues.mk
          (t.map fun poly => decide (poly.getD 0 0 = 0))
          ((List.range (growingParams x.secParam).k).map fun i => (A.getD i []).getD i [])
          (t.map fun poly => poly.map fun r => decide (r = 0))
          (t.getD 0 []))
      encIn encCompressedForgeryResidues :=
    encCompressedForgeryResidues_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
  refine hdet.isPPTOn.congr fun x => ?_
  simp only [growingForger, Functor.map, ProbComp.eval_pure]
  congr 1
  apply CompressedForgeryResidues.ext <;> simp only [CompressedForgeryResidues.ofTyped]
  · simp [polyVecResidues, polyResidues, List.map_ofFn, Function.comp_def,
      List.getD_eq_getElem?_getD, growingParams]
  · refine List.ext_getElem (by simp [polyVecResidues, growingParams]) fun i hi _ => ?_
    have hik : i < (growingParams x.secParam).k := by simpa using hi
    have hil : i < (growingParams x.secParam).ℓ := hik
    simp only [polyVecResidues, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, List.getElem_ofFn, hik, hil, dite_true, Option.getD_some]
    rfl
  · simp [hintVecBits, polyVecResidues, polyResidues, List.map_ofFn, Function.comp_def]
  · simp [polyVecResidues, List.getD_eq_getElem?_getD, growingParams]

/-- Direct uniform strict-PPT instantiation of `compressedForgeryDistinguisher` on the growing
exponential-modulus parameter family with input-reading `growingHash` and `growingForger`. -/
theorem growing_distinguisher_isPPT :
    ModuleLWE.Distinguisher.IsPPT fun κ =>
      compressedForgeryDistinguisher (growingParams κ) (κ + 1)
        (growingHash κ) (growingForger κ) :=
  isPPT_compressedForgeryDistinguisher growingParams_polyTime (by polytime)
    growingHash_isPolyTime growingForger_isPPT

/-- Direct uniform strict-PPT instantiation of `compressedSelfTargetReduction` on the growing
exponential-modulus parameter family with input-reading `growingForger`. -/
theorem growing_selfTargetReduction_isPPT :
    SelfTargetSolver.IsPPT growingParams fun κ =>
      compressedSelfTargetReduction (growingParams κ) (κ + 1) (growingForger κ) :=
  isPPT_compressedSelfTargetReduction growingParams_polyTime (by polytime) growingForger_isPPT

/-! ### 3. Satisfiability of the asymptotic bounds and nonvacuity of `FixedHashSelfTargetMSIS` -/

private theorem uniform_decisionModuleLWEWith :
    DecisionModuleLWEWith
      (fun κ => (constToyParams κ).k) (fun κ => (constToyParams κ).ℓ)
      (fun κ => (constToyParams κ).n) (fun κ => (constToyParams κ).q)
      (fun κ => PMF.pi fun _ : Fin (constToyParams κ).ℓ =>
        PMF.pi fun _ : Fin (constToyParams κ).n => PMF.uniformOfFintype (ZMod (constToyParams κ).q))
      (fun κ => PMF.pi fun _ : Fin (constToyParams κ).k =>
        PMF.pi fun _ : Fin (constToyParams κ).n =>
          PMF.uniformOfFintype (ZMod (constToyParams κ).q)) := by
  intro D _
  have heq (κ : ℕ) :
      ModuleLWE.realGame
        (PMF.pi fun _ : Fin (constToyParams κ).ℓ =>
          PMF.pi fun _ : Fin (constToyParams κ).n =>
            PMF.uniformOfFintype (ZMod (constToyParams κ).q))
        (PMF.pi fun _ : Fin (constToyParams κ).k =>
          PMF.pi fun _ : Fin (constToyParams κ).n =>
            PMF.uniformOfFintype (ZMod (constToyParams κ).q)) (D κ) =
        ModuleLWE.randomGame (D κ) := by
    have hpi :
        (PMF.pi fun _ : Fin (constToyParams κ).k =>
          PMF.pi fun _ : Fin (constToyParams κ).n =>
            PMF.uniformOfFintype (ZMod (constToyParams κ).q)) =
          PMF.uniformOfFintype (Fin (constToyParams κ).k → Fin (constToyParams κ).n →
            ZMod (constToyParams κ).q) := by
      simp [PMF.pi_uniformOfFintype]
    rw [hpi, ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame,
      ModuleLWE.eval_randomExperiment]
    refine congrArg _ (funext fun A => ?_)
    have hshift (s : Fin 1 → Fin 2 → ZMod 17) :
        (PMF.uniformOfFintype (Fin 1 → Fin 2 → ZMod 17)).bind
          (fun e => ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
          (PMF.uniformOfFintype (Fin 1 → Fin 2 → ZMod 17)).bind
            (fun b => ProbComp.eval (D κ A b)) :=
      PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (moduleSISMap A s))
        fun b => ProbComp.eval (D κ A b)
    simp only [hshift, PMF.bind_const]
  simp only [heq, Game.advantage_self]
  exact negligible_zero

/-- With `τ = 1` and the constant-zero hash, no candidate has `InBall 1 0`, so
`FixedHashSelfTargetMSIS` is satisfiable. -/
theorem fixedHashSelfTargetMSIS_constZero_tauOne :
    FixedHashSelfTargetMSIS constToyParams constZeroHash
      (fun κ => compressedSelfTargetRadius (constToyParams κ) 2) := by
  intro B _
  have hzero (κ : ℕ) :
      (selfTargetGame (constToyParams κ) (uniformKeyLaw (constToyParams κ))
        (selfTargetHash (constToyParams κ) (constZeroHash κ))
        (compressedSelfTargetRadius (constToyParams κ) 2) (B κ)).succProbability = 0 := by
    have hno (pk : PublicKey toyParams) (s : SelfTargetCandidate toyParams) :
        ¬ IsSelfTargetSolution toyParams (selfTargetHash toyParams (constZeroHash κ))
            (compressedSelfTargetRadius toyParams 2) pk s := by
      rintro ⟨_, _, hc, hH⟩
      have hs0 : s.c = 0 := hH.symm
      have hcard := hc.2
      simp [hs0, toyParams] at hcard
    simp only [selfTargetGame, selfTargetExperiment, constToyParams, ProbComp.eval_bind,
      ProbComp.eval_pure, hno, decide_false, PMF.bind_const, Game.succProbability,
      PMF.pure_apply_of_ne false true (by decide), ENNReal.toNNReal_zero]
  simpa only [hzero] using negligible_zero

/-- End-to-end instantiation of the asymptotic Module-LWE key-switch bound. -/
theorem toy_negligible_compressedKoaGame_advantage :
    Negligible fun κ =>
      Game.advantage
        (compressedKoaGame (constToyParams κ) 2
          (keyLaw (constToyParams κ) (PMF.uniformOfFintype (ZMod (constToyParams κ).q)))
          (constZeroHash κ) (toyForger κ))
        (compressedKoaGame (constToyParams κ) 2
          (uniformKeyLaw (constToyParams κ)) (constZeroHash κ) (toyForger κ)) :=
  negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith
    (ComputableInPolyTime.const toyParams) (ComputableInPolyTime.const 2)
    constZeroHash_isPolyTime toyForger_isPPT uniform_decisionModuleLWEWith

/-- End-to-end instantiation of the combined asymptotic compressed key-only security step. -/
theorem toy_negligible_compressedKoaGame :
    Negligible fun κ =>
      (compressedKoaGame (constToyParams κ) 2
        (keyLaw (constToyParams κ) (PMF.uniformOfFintype (ZMod (constToyParams κ).q)))
        (constZeroHash κ) (toyForger κ)).succProbability :=
  negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS
    (fun _ => toyParams_valid) (fun _ => by decide) (fun _ => by decide)
    (ComputableInPolyTime.const toyParams) (ComputableInPolyTime.const 2)
    constZeroHash_isPolyTime toyForger_isPPT
    uniform_decisionModuleLWEWith fixedHashSelfTargetMSIS_constZero_tauOne

private abbrev zeroTauParams : Params where
  n := 1
  q := 5
  k := 1
  ℓ := 1
  η := 0
  γ₁ := 2
  γ₂ := 1
  τ := 0
  β := 0

private abbrev constZeroTauParams (_ : ℕ) : Params := zeroTauParams

private instance (κ : ℕ) : NeZero (constZeroTauParams κ).q := ⟨Nat.succ_ne_zero 4⟩

private def zeroCandidate : SelfTargetCandidate zeroTauParams := ⟨[], 0, 0, 0⟩

private def zeroSolver : SelfTargetSolver constZeroTauParams :=
  fun _ _ => pure zeroCandidate

/-- **`FixedHashSelfTargetMSIS` is not vacuous:** at `τ = 0` with the constant-zero hash, the
constant PPT solver returning `(msg = [], u = 0, z = 0, c = 0)` succeeds with probability `1`. -/
theorem not_fixedHashSelfTargetMSIS_constZero :
    ¬ FixedHashSelfTargetMSIS constZeroTauParams (fun _ _ => 0)
      (fun κ => compressedSelfTargetRadius (constZeroTauParams κ) 1) := by
  intro h
  have hsol (pk : PublicKey zeroTauParams) :
      IsSelfTargetSolution zeroTauParams (selfTargetHash zeroTauParams (fun _ => 0))
        (compressedSelfTargetRadius zeroTauParams 1) pk zeroCandidate :=
    ⟨by decide, by decide, by decide, rfl⟩
  have hwin (κ : ℕ) :
      (selfTargetGame (constZeroTauParams κ) (uniformKeyLaw (constZeroTauParams κ))
        (selfTargetHash (constZeroTauParams κ) (fun _ => 0))
        (compressedSelfTargetRadius (constZeroTauParams κ) 1)
        (zeroSolver κ)).succProbability = 1 := by
    simp only [selfTargetGame, selfTargetExperiment, constZeroTauParams, zeroSolver,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  have hB : SelfTargetSolver.IsPPT constZeroTauParams zeroSolver :=
    (ComputableInPolyTime.const
      (encodeSelfTargetCandidate zeroTauParams zeroCandidate)).isPPTOn.congr fun _ => rfl
  exact not_negligible_const one_ne_zero ((h zeroSolver hB).congr hwin)

end CslibFrontierTests.Crypto.MLDSACompressedKeyOnlyPolyTime
