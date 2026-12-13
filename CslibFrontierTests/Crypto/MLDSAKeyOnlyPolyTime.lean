/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.KeyOnlyPolyTime
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Regression and non-vacuity tests for `MLDSA.KeyOnlyPolyTime`

Checks word-layout agreement between `encPublicKeyInput` and `ModuleLWE.encInput`, and exhibits
non-trivial input-reading witnesses on a growing valid parameter family `growingParams` for
`HashFamily.IsPolyTime`, `Forger.IsPPT`, `SelfTargetSolver.IsPPT`, `isPPT_forgeryDistinguisher`,
`isPPT_selfTargetReduction`, `negligible_advantage_koaGame_keyLaw_uniformKeyLaw`, and
`negligible_sub_selfTarget_koaGame_of_decisionModuleLWEWith` (including full hypothesis
satisfiability under uniform secret/error noise).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM

namespace MLDSAKeyOnlyPolyTimeTests

/-! ### `encPublicKeyInput` agrees definitionally with `ModuleLWE.encInput` -/

example (P : ℕ → Params) [∀ κ, NeZero (P κ).q] (κ : ℕ) (pk : PublicKey (P κ)) :
    encPublicKeyInput P ⟨κ, pk⟩ =
      ModuleLWE.encInput (fun i => (P i).k) (fun i => (P i).ℓ)
        (fun i => (P i).n) (fun i => (P i).q) ⟨κ, pk.A, pk.t⟩ :=
  rfl

/-! ### Growing valid parameter family with non-trivial input-reading witnesses -/

private def growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 17
  k := κ + 1
  ℓ := 1
  η := 1
  γ₁ := 6
  γ₂ := 2
  τ := 1
  β := 1

private instance (κ : ℕ) : NeZero (growingParams κ).q := ⟨by dsimp [growingParams]; decide⟩

private theorem growingParams_valid (κ : ℕ) : (growingParams κ).Valid :=
  ⟨by dsimp [growingParams]; decide, by dsimp [growingParams]; decide,
    by dsimp [growingParams]; decide, by dsimp [growingParams]; decide,
    by dsimp [growingParams]; decide⟩

private theorem growingParams_polyTime :
    ComputableInPolyTime growingParams encUnary encParams := by
  unfold growingParams
  fun_prop

/-- Input-reading commitment hash family on `growingParams`: reads every coefficient of the last
high-bits row `κ` and shifts by `1` when the message begins with `true`. -/
private def growingHash (κ : ℕ) : Hash (growingParams κ) := fun (w₁, msg) j =>
  ((w₁ ⟨κ, Nat.lt_succ_self κ⟩ j + if msg.take 1 == [true] then 1 else 0 : ℤ) : ZMod 17)

/-- Input-reading randomized key-only forger family on `growingParams`: draws a random bit, records
whether `pk.t κ 0 = 0`, and outputs the last matrix row `pk.A κ 0` and target polynomial `pk.t κ`.
-/
private noncomputable def growingForger : Forger growingParams := fun κ pk => do
  let b ← BitString.sampleList 1
  return (b ++ [decide ((pk.t ⟨κ, Nat.lt_succ_self κ⟩ ⟨0, Nat.succ_pos κ⟩).val = 0)],
    ⟨fun _ => pk.A ⟨κ, Nat.lt_succ_self κ⟩ ⟨0, by dsimp [growingParams]; decide⟩,
      pk.t ⟨κ, Nat.lt_succ_self κ⟩⟩)

-- Non-constancy checks: `growingHash` genuinely depends on both `w₁` and `msg`, and `growingForger`
-- genuinely depends on both `pk.A` and `pk.t`.
example :
    growingHash 1 (fun _ _ => 0, [false]) ⟨0, by decide⟩ ≠
      growingHash 1 (fun _ _ => 0, [true]) ⟨0, by decide⟩ ∧
    growingHash 1 (fun _ _ => 0, []) ⟨0, by decide⟩ ≠
      growingHash 1 (fun _ _ => 1, []) ⟨0, by decide⟩ := by
  decide +kernel

example :
    (growingForger 1 ⟨0, 0⟩).eval ≠ (growingForger 1 ⟨0, fun _ _ => 1⟩).eval ∧
    (growingForger 1 ⟨0, 0⟩).eval ≠ (growingForger 1 ⟨Matrix.of fun _ _ _ => 1, 0⟩).eval := by
  have hmap (pk : PublicKey (growingParams 1)) :
      ((growingForger 1 pk).eval).map Prod.snd =
        PMF.pure ⟨fun _ => pk.A ⟨1, by decide⟩ ⟨0, by dsimp [growingParams]; decide⟩,
          pk.t ⟨1, by decide⟩⟩ := by
    simp [growingForger, pmf_norm, PMF.map, PMF.bind_const]
  have hpure {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
    have ha := congrArg (· a) h
    by_contra hne
    simp [PMF.pure_apply, hne] at ha
  constructor <;> intro h
  · have hp := hpure (by simpa only [hmap] using congrArg (PMF.map Prod.snd) h)
    have h0 := congrFun (congrArg Signature.c hp) ⟨0, by decide⟩
    exact (by decide : (0 : ZMod 17) ≠ 1) h0
  · have hp := hpure (by simpa only [hmap] using congrArg (PMF.map Prod.snd) h)
    have h0 := congrFun (congrFun (congrArg Signature.z hp)
      ⟨0, by dsimp [growingParams]; decide⟩) ⟨0, by decide⟩
    exact (by decide : (0 : ZMod 17) ≠ 1) h0

private def growingHashDecoder : Decoder encHashInputWords :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.intBin)) Decoder.bits

private def growingHashWord (κ : ℕ) (w : List Bool) : List ℕ :=
  let (w₁, msg) := growingHashDecoder.decode w
  (w₁.getD κ []).map fun z => ((z + if msg.take 1 == [true] then 1 else 0) % (17 : ℤ)).toNat

private theorem growingHash_polyTime : HashFamily.IsPolyTime growingParams growingHash := by
  have hword : ComputableInPolyTime (fun p : ℕ × List Bool => growingHashWord p.1 p.2)
      (encProd encUnary encBits) (encList encNat) := by
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool => growingHashDecoder.decode p.2)
        (encProd encUnary encBits) encHashInputWords :=
      growingHashDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)
    realize_ppt [growingHashWord]
  have hwords : ComputableInPolyTime (HashInput.words (P := growingParams))
      (encHashInput growingParams) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hword.comp hwords).of_enc_eq fun x => congrArg (encList encNat) ?_
  have hdecEq : growingHashDecoder.decode
      (encodeHashInput (growingParams x.secParam) x.highBits x.msg) =
      (intVecLists x.highBits, x.msg) :=
    Decoder.decode_enc growingHashDecoder _
  simp only [Function.comp_def, HashInput.words, growingHashWord, hdecEq]
  have hrow : (intVecLists x.highBits).getD x.secParam [] =
      List.ofFn fun j => x.highBits ⟨x.secParam, Nat.lt_succ_self x.secParam⟩ j := by
    simp only [intVecLists, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show x.secParam < (growingParams x.secParam).k from Nat.lt_succ_self _, ↓reduceDIte,
      Option.getD_some]
  rw [hrow]
  simp only [List.map_ofFn, Function.comp_def, polyResidues, growingHash]
  refine congrArg List.ofFn (funext fun j => ?_)
  change (↑(_ : ℤ) : ZMod 17).val = (_ % ((17 : ℕ) : ℤ)).toNat
  rw [← ZMod.val_intCast, Int.toNat_natCast]

private def growingForgerWord (P : Params) (κ : ℕ) (pkWord b : List Bool) : List Bool :=
  let (matWord, vecFlat) := ModuleLWE.sampleDecoder.decode pkWord
  let A := ModuleLWE.entryResidues P.k P.ℓ P.n
    ((Decoder.list (Decoder.list Decoder.nat)).decode matWord)
  let t := ModuleLWE.chunkResidues P.k P.n vecFlat
  let aLast := (A.getD κ []).getD 0 []
  let tLast := t.getD κ []
  encForgeryWords (b ++ [tLast.getD 0 0 == 0], ([aLast], tLast))

private theorem growingForger_isPPT : Forger.IsPPT growingParams growingForger := by
  have _ := growingParams_polyTime
  have hprogWord : IsPPTOn (encProd encUnary encBits) encBits fun p : ℕ × List Bool => do
      let b ← BitString.sampleList 1
      return growingForgerWord (growingParams p.1) p.1 p.2 b := by
    realize_ppt [growingForgerWord]
  have hwords : ComputableInPolyTime (PublicKeyInput.words (P := growingParams))
      (encPublicKeyInput growingParams) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hprog := hprogWord.preprocess hwords
  refine hprog.congr fun x => ?_
  simp only [PublicKeyInput.words, growingForger, pmf_norm]
  refine congrArg (PMF.map · _) (funext fun b => ?_)
  simp only [growingForgerWord, encodePublicKey, ModuleLWE.encodeSample, Decoder.decode_enc,
    ModuleLWE.entryResidues_encodeMatrix, ModuleLWE.chunkResidues_flattenPolyVec, encodeForgery]
  have hA : ((List.ofFn fun i : Fin (growingParams x.secParam).k =>
      polyVecResidues (x.pk.A i)).getD x.secParam []).getD 0 [] =
      polyResidues (x.pk.A ⟨x.secParam, Nat.lt_succ_self _⟩
        ⟨0, by dsimp [growingParams]; decide⟩) := by
    simp only [polyVecResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show x.secParam < (growingParams x.secParam).k from Nat.lt_succ_self _,
      show 0 < (growingParams x.secParam).ℓ from Nat.zero_lt_one, ↓reduceDIte, Option.getD_some]
  have ht : (polyVecResidues x.pk.t).getD x.secParam [] =
      polyResidues (x.pk.t ⟨x.secParam, Nat.lt_succ_self _⟩) := by
    simp only [polyVecResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show x.secParam < (growingParams x.secParam).k from Nat.lt_succ_self _, ↓reduceDIte,
      Option.getD_some]
  have ht0 : (polyResidues (x.pk.t ⟨x.secParam, Nat.lt_succ_self _⟩)).getD 0 0 =
      (x.pk.t ⟨x.secParam, Nat.lt_succ_self _⟩ ⟨0, Nat.succ_pos _⟩).val := by
    simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 0 < (growingParams x.secParam).n from Nat.succ_pos _, ↓reduceDIte, Option.getD_some]
  rw [hA, ht, ht0]
  refine congrArg encForgeryWords (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact congrArg (fun v => b ++ [v]) (Bool.eq_iff_iff.mpr (by simp [ZMod.val_eq_zero]))
  · refine List.ext_getElem (by simp [polyVecResidues, growingParams]) fun i hi _ => ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [polyVecResidues, List.getElem_ofFn, List.getElem_cons_zero]

theorem growing_isPPT_forgeryDistinguisher :
    ModuleLWE.Distinguisher.IsPPT
      (fun κ => forgeryDistinguisher (growingParams κ) (growingHash κ) (growingForger κ)) :=
  isPPT_forgeryDistinguisher growingParams_polyTime growingHash_polyTime growingForger_isPPT

theorem growing_isPPT_selfTargetReduction :
    SelfTargetSolver.IsPPT growingParams
      (fun κ => selfTargetReduction (growingParams κ) (growingForger κ)) :=
  isPPT_selfTargetReduction growingParams_polyTime growingForger_isPPT

/-! ### Joint satisfiability of all asymptotic hypotheses under uniform noise -/

private theorem uniform_decisionModuleLWEWith :
    DecisionModuleLWEWith (fun κ => (growingParams κ).k) (fun κ => (growingParams κ).ℓ)
      (fun κ => (growingParams κ).n) (fun κ => (growingParams κ).q)
      (fun κ => PMF.pi fun _ : Fin (growingParams κ).ℓ =>
        PMF.pi fun _ : Fin (growingParams κ).n =>
          PMF.uniformOfFintype (ZMod (growingParams κ).q))
      (fun κ => PMF.pi fun _ : Fin (growingParams κ).k =>
        PMF.pi fun _ : Fin (growingParams κ).n =>
          PMF.uniformOfFintype (ZMod (growingParams κ).q)) := by
  intro D _
  have hreal (κ : ℕ) : ModuleLWE.realGame
      (PMF.pi fun _ : Fin (growingParams κ).ℓ =>
        PMF.pi fun _ : Fin (growingParams κ).n =>
          PMF.uniformOfFintype (ZMod (growingParams κ).q))
      (PMF.pi fun _ : Fin (growingParams κ).k =>
        PMF.pi fun _ : Fin (growingParams κ).n =>
          PMF.uniformOfFintype (ZMod (growingParams κ).q))
      (D κ) = ModuleLWE.randomGame (D κ) := by
    rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    congr 1 with A
    have herr : (PMF.pi fun _ : Fin (growingParams κ).k =>
        PMF.pi fun _ : Fin (growingParams κ).n =>
          PMF.uniformOfFintype (ZMod (growingParams κ).q)) =
        PMF.uniformOfFintype (Fin (growingParams κ).k → Fin (growingParams κ).n →
          ZMod (growingParams κ).q) := by
      simp [PMF.pi_uniformOfFintype]
    rw [herr]
    have hinner (s : Fin (growingParams κ).ℓ → Fin (growingParams κ).n →
        ZMod (growingParams κ).q) :
        (PMF.uniformOfFintype _).bind (fun e => ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
          (PMF.uniformOfFintype _).bind (fun b => ProbComp.eval (D κ A b)) := by
      let shift : (Fin (growingParams κ).k → Fin (growingParams κ).n → ZMod (growingParams κ).q) ≃
          (Fin (growingParams κ).k → Fin (growingParams κ).n → ZMod (growingParams κ).q) :=
        Equiv.addLeft (fun i => innerPoly (A i) s)
      have hmap := PMF.uniformOfFintype_map_equiv shift
      conv_rhs => rw [← hmap, PMF.bind_map]
      rfl
    simp_rw [hinner, PMF.bind_const]
  simpa only [hreal, Game.advantage_self] using negligible_zero

theorem growing_key_switch_bound :
    Negligible fun κ =>
      Game.advantage
        (koaGame (growingParams κ)
          (keyLaw (growingParams κ) (PMF.uniformOfFintype (ZMod (growingParams κ).q)))
          (growingHash κ) (growingForger κ))
        (koaGame (growingParams κ) (uniformKeyLaw (growingParams κ))
          (growingHash κ) (growingForger κ)) :=
  negligible_advantage_koaGame_keyLaw_uniformKeyLaw growingParams_polyTime
    uniform_decisionModuleLWEWith growingHash_polyTime growingForger_isPPT

theorem growing_excess_bound :
    Negligible fun κ =>
      (koaGame (growingParams κ)
          (keyLaw (growingParams κ) (PMF.uniformOfFintype (ZMod (growingParams κ).q)))
          (growingHash κ) (growingForger κ)).succProbability -
        (selfTargetGame (growingParams κ) (uniformKeyLaw (growingParams κ))
          (selfTargetHash (growingParams κ) (growingHash κ))
          (max (growingParams κ).γ₁ (growingParams κ).γ₂)
          (selfTargetReduction (growingParams κ) (growingForger κ))).succProbability :=
  negligible_sub_selfTarget_koaGame_of_decisionModuleLWEWith
    growingParams_polyTime growingParams_valid uniform_decisionModuleLWEWith
    growingHash_polyTime growingForger_isPPT

end MLDSAKeyOnlyPolyTimeTests
