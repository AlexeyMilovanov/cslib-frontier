/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Crypto.Computational.WordSignature.OneTime.Concrete

/-!
# Tests for digital signature schemes, Lamport's one-time signature scheme, and OWF reductions

Provides concrete instantiations of `SignatureScheme` (both a trivial scheme and `lamportScheme`
applied to the identity function), exercises `lamportVerify` acceptance and rejection of
wrong-length preimage blocks, instantiates `OneWayOn.oneTimeEUFCMA_lamport` on the `{0,1}ⁿ`
domain `fun n w => decide (w.length = n)`, and verifies that `OneTimeEUFCMA` and `EUFCMA` reject the
trivial scheme via an explicit zero-query PPT forger.
-/

namespace CslibFrontierTests.Crypto.Signature

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete trivial signature scheme where every signature is accepted. Used to witness that the
`SignatureScheme` fields are jointly satisfiable and to verify that `OneTimeEUFCMA` and `EUFCMA`
reject insecure schemes. -/
noncomputable def trivialSignatureScheme : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ _ _ _
    rfl

/-- Concrete instantiation of `lamportScheme` on the identity function. -/
noncomputable def idLamportScheme : SignatureScheme :=
  lamportScheme (fun x => x) .id'

-- Ordinary certificates construct the actual scheme and reduction, with no public raw premise.
example : idLamportScheme.verify = lamportVerify id := rfl

example :
    IsPPT encBits
      (lamportInverter id .id'
        (fun n _ => ProbOracleComp.sample (pure (List.replicate n false, [])))) := by
  refine isPPT_lamportInverter .id' ?_
  have hpair : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.replicate p.1 false, ([] : List Bool)))
      (encProd encUnary encBits) (encProd encBits encBits) := by polytime
  exact hpair.isPPTOn.isOraclePPTOn.isOraclePPT

-- Each message bit selects the corresponding secret from its pair.
example : lamportSign (encList encBits
      [[false, false], [false, true], [true, false], [true, true]]) [false, true] =
    pure (encList encBits [[false, false], [true, true]]) := by
  simp only [lamportSign, frames_encList]
  rfl

-- A valid signature is accepted, but reusing it for a different message is rejected.
example : lamportVerify id (encList encBits
      [[false, false], [false, true], [true, false], [true, true]]) [false, true]
      (encList encBits [[false, false], [true, true]]) = true := by
  simp only [lamportVerify, frames_encList]
  decide

example : lamportVerify id (encList encBits
      [[false, false], [false, true], [true, false], [true, true]]) [true, false]
      (encList encBits [[false, false], [true, true]]) = false := by
  simp only [lamportVerify, frames_encList]
  decide

-- Regression for the domain-length check (#5686): `lamportVerify` rejects signature blocks whose
-- length differs from `msg.length`, even when their `f`-image matches the public-key slot.
example :
    let f : List Bool → List Bool := fun w => [w.headD false]
    let pk := encList encBits ([[false], [true]].map f)
    f [false, true] = f [false] ∧
    f [] = f [false] ∧
    lamportVerify f pk [false] (encList encBits [[false]]) = true ∧
    lamportVerify f pk [false] (encList encBits [[false, true]]) = false ∧
    lamportVerify f pk [false] (encList encBits [[]]) = false := by
  simp only [lamportVerify, frames_encList]
  decide

-- Same check with `take 1` (`w` longer than `msg.length = 1` matches `f [false] = [false]`).
example :
    let f : List Bool → List Bool := fun w => w.take 1
    let pk := encList encBits ([[false], [true]].map f)
    f [false, true] = f [false] ∧
    lamportVerify f pk [false] (encList encBits [[false]]) = true ∧
    lamportVerify f pk [false] (encList encBits [[false, true]]) = false := by
  simp only [lamportVerify, frames_encList]
  decide

-- `OneWayOn.oneTimeEUFCMA_lamport` works strictly under Boneh–Shoup Definition 8.6 on `{0,1}ⁿ`
-- (`valid n w := decide (w.length = n)`), not only unrestricted `OneWay`.
example {f : List Bool → List Bool} (hf : OneWayOn f fun n w => decide (w.length = n)) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA :=
  hf.oneTimeEUFCMA_lamport fun _ _ => decide_eq_true

example {f : List Bool → List Bool} (hf : OneWayOn f fun n w => w.length == n) :
    ∃ S : SignatureScheme, S.OneTimeEUFCMA :=
  hf.exists_oneTimeSignature fun _ _ h => beq_iff_eq.mpr h

example {f : List Bool → List Bool} (hf : OneWay f) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA :=
  hf.oneWayOn.oneTimeEUFCMA_lamport fun _ _ _ => rfl

example {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (n : ℕ) (adversary : Forger) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary n)) ≤
      (dyadicSize (2 * n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (inversionGameOn f (fun k w => decide (w.length = k))
            (lamportInverter f hf adversary) n)) :=
  succProbability_eufOneTimeGame_lamport_le hf (fun _ => decide_eq_true) adversary

-- A wrong-length query is refused: it returns no Lamport secret and does not use up the one query.
example : idLamportScheme.oneTimeSigningOracle 1
      (encList encBits [[false], [true]]) ((), []) [] = pure ([], []) := by
  rfl

-- A second query is refused.
example : idLamportScheme.oneTimeSigningOracle 1
      (encList encBits [[false], [true]]) ((), [true]) [[false]] = pure ([], [[false]]) := by
  rfl

-- Even an always-accepting verifier cannot bypass the game's n-bit message check.
example (n : ℕ) : trivialSignatureScheme.eufOneTimeGame
      (fun _ _ => ProbOracleComp.sample (pure ([], []))) (n + 1) = pure false := by
  simp [SignatureScheme.eufOneTimeGame, trivialSignatureScheme]

/-- The trivial signature scheme is not one-time EUF-CMA secure: a zero-query PPT forger that
outputs `(0^n, [])` succeeds with probability `1`. -/
theorem not_oneTimeEUFCMA_trivialSignatureScheme :
    ¬ trivialSignatureScheme.OneTimeEUFCMA := by
  intro hsec
  let forger : Forger := fun n _ =>
    ProbOracleComp.sample (pure (List.replicate n false, []))
  have hforgerBody : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => (pure (List.replicate p.1 false, []) :
        ProbComp (List Bool × List Bool))) := by
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.replicate p.1 false, ([] : List Bool)))
        (encProd encUnary encBits) (encProd encBits encBits) := by polytime
    exact hpair.isPPTOn
  have hforger : IsOraclePPT (encProd encBits encBits) forger :=
    hforgerBody.isOraclePPTOn.isOraclePPT
  have hneg := hsec.negligible forger hforger
  have heval (n : ℕ) :
      Game.succProbability
        (ProbComp.eval (trivialSignatureScheme.eufOneTimeGame forger n)) = 1 := by
    simp [SignatureScheme.eufOneTimeGame, trivialSignatureScheme, forger, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- The trivial signature scheme is not EUF-CMA secure. -/
theorem not_eufCMA_trivialSignatureScheme :
    ¬ trivialSignatureScheme.EUFCMA :=
  fun h => not_oneTimeEUFCMA_trivialSignatureScheme h.oneTimeEUFCMA

/-- Trivial always-accepting `WordSignatureScheme` used to witness non-vacuity of
`WordSignatureScheme.OneTimeSUFCMA`. -/
def trivialOTS : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := fun _ _ _ _ _ _ _ => rfl

/-- Non-vacuity witness for `WordSignatureScheme.OneTimeSUFCMA`: the always-accepting word
signature scheme `trivialOTS` fails `OneTimeSUFCMA` against a zero-query PPT forger outputting
`([], [])` (forgery probability `1` at every security parameter). -/
theorem not_oneTimeSUFCMA_trivialOTS : ¬ trivialOTS.OneTimeSUFCMA := by
  intro h
  let f := WordSignatureScheme.constOneTimeForger (fun _ _ => []) (fun _ _ => [])
  have hforger : IsOraclePPT (encProd encBits encBits) f :=
    WordSignatureScheme.isOraclePPT_constOneTimeForger (by realize_ppt) (by realize_ppt)
  have hneg := h.negligible f hforger
  have hval : (fun n => Game.succProbability (ProbComp.eval (trivialOTS.sufOneTimeGame f n))) =
      fun _ => 1 := funext fun n => by
    rw [WordSignatureScheme.eval_sufOneTimeGame_constOneTimeForger_eq_pure_true trivialOTS _ _ n
      fun _ _ => rfl, Game.succProbability_eq_one_iff.mpr rfl]
  rw [hval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-! ### Concrete one-time SUF/EUF transfers, `1`-query malleability, and `0`-query breaks -/

private def malleableWordOTS : WordSignatureScheme where
  keyGen _ := pure ([true], [])
  sign _ _ := pure [false]
  verify pk _ _ := pk == [true]
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ h _ _ _ := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    simp [h.1]

/-! Non-vacuity and API-usability checks on the trivially insecure schemes `malleableWordOTS` and
`trivialOTS` (these demonstrate concrete bounds and break witnesses, not two-sided separations;
the `ε = 0 < 1` `Game.SuccWithin` check uses a singleton `1`-query replay class rather than
scheme security). -/
example :
    let replyBound : ℕ → ℕ := fun _ => 1
    let msg : ℕ → List Bool := fun _ => []
    let tweak : ℕ → List Bool → List Bool → List Bool := fun _ _ sig => [!sig.headD false]
    let f := WordSignatureScheme.tweakOneTimeForger replyBound msg tweak
    let replay := WordSignatureScheme.tweakOneTimeForger replyBound msg (fun _ _ sig => sig)
    Game.succProbability (ProbComp.eval (malleableWordOTS.eufCmaGame f 0)) ≤
      Game.succProbability (ProbComp.eval (malleableWordOTS.sufOneTimeGame f 0)) ∧
    Game.WithinAllQueries 0 1 replay ∧
    Game.SuccWithin
      (fun forger n => ProbComp.eval (malleableWordOTS.eufCmaGame forger n))
      (fun n (_ : Unit) forger => forger = replay ∧ Game.WithinAllQueries n 1 forger)
      (fun _ _ => (0 : ℝ≥0)) := by
  intro replyBound msg tweak f replay
  have h1 : Game.succProbability (ProbComp.eval (malleableWordOTS.eufCmaGame f 0)) ≤
      Game.succProbability (ProbComp.eval (malleableWordOTS.sufOneTimeGame f 0)) :=
    WordSignatureScheme.succProbability_eufCma_le_sufOneTime_of_oneQuery malleableWordOTS f 0
      (WordSignatureScheme.withinAllQueries_tweakOneTimeForger replyBound msg tweak 0)
  have hsuf : Game.SuccWithin
      (fun forger n => ProbComp.eval (malleableWordOTS.sufOneTimeGame forger n))
      (fun _ (_ : Unit) forger => forger = replay) (fun _ _ => (0 : ℝ≥0)) := by
    rintro n _ _ rfl
    have heval :
        ProbComp.eval (malleableWordOTS.sufOneTimeGame replay n) = PMF.pure false := by
      unfold WordSignatureScheme.sufOneTimeGame
      simp only [malleableWordOTS, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, replay,
        WordSignatureScheme.tweakOneTimeForger, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure]
      dsimp only [WordSignatureScheme.oneTimeSigningPairOracle, StateT.run]
      simp [replyBound, pmf_norm, List.contains_eq_mem]
    simp [heval, Game.succProbability]
  exact ⟨h1, WordSignatureScheme.withinAllQueries_tweakOneTimeForger replyBound msg _ 0,
    WordSignatureScheme.succWithin_eufCma_of_sufOneTime_oneQuery malleableWordOTS hsuf⟩

example :
    let replyBound : ℕ → ℕ := fun _ => 1
    let msg : ℕ → List Bool := fun _ => []
    let tweak : ℕ → List Bool → List Bool → List Bool := fun _ _ sig => [!sig.headD false]
    let f := WordSignatureScheme.tweakOneTimeForger replyBound msg tweak
    Game.WithinAllQueries 0 1 f ∧
      IsOraclePPT (encProd encBits encBits) f ∧
      ProbComp.eval (malleableWordOTS.eufCmaGame f 0) = PMF.pure false ∧
      ProbComp.eval (malleableWordOTS.sufOneTimeGame f 0) = PMF.pure true ∧
      ¬ Game.SuccWithin
          (fun forger n => ProbComp.eval (malleableWordOTS.sufOneTimeGame forger n))
          Game.WithinAllQueries (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ malleableWordOTS.OneTimeSUFCMA := by
  intro replyBound msg tweak f
  have htweakPoly :
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
        (Cslib.Crypto.encKeyedInput encBits) encBits := by realize_ppt
  have htweakLen : ∀ n, ∀ keys ∈ (ProbComp.eval (malleableWordOTS.keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval (malleableWordOTS.sign keys.2 (msg n))).support,
        sig.length ≤ replyBound n ∧ tweak n keys.1 sig ≠ sig ∧
          malleableWordOTS.verify keys.1 (msg n) (tweak n keys.1 sig) = true := by
    intro n keys hkeys sig hsig
    simp only [malleableWordOTS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsig
    subst hkeys hsig
    decide
  have hsuf1 : Game.succProbability (ProbComp.eval (malleableWordOTS.sufOneTimeGame f 0)) = 1 :=
    Game.succProbability_eq_one_iff.mpr
      (WordSignatureScheme.eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true malleableWordOTS
        replyBound msg tweak 0 (htweakLen 0))
  refine ⟨WordSignatureScheme.withinAllQueries_tweakOneTimeForger replyBound msg tweak 0,
    WordSignatureScheme.isOraclePPT_tweakOneTimeForger (by realize_ppt) (by realize_ppt)
      htweakPoly,
    WordSignatureScheme.eval_eufCmaGame_tweakOneTimeForger malleableWordOTS replyBound msg
      tweak 0,
    WordSignatureScheme.eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true malleableWordOTS
      replyBound msg tweak 0 (htweakLen 0),
    Game.SuccWithin.not_of_lt 0 1 f
      (WordSignatureScheme.withinAllQueries_tweakOneTimeForger replyBound msg tweak 0)
      (by rw [hsuf1]; norm_num),
    WordSignatureScheme.not_oneTimeSUFCMA_of_malleable (by realize_ppt) htweakPoly
      (Filter.Frequently.of_forall fun n keys hkeys sig hsig =>
        (htweakLen n keys hkeys sig hsig).2)⟩

example :
    let msg : ℕ → List Bool → List Bool := fun _ _ => []
    let sig : ℕ → List Bool → List Bool := fun _ _ => []
    let f := WordSignatureScheme.constOneTimeForger msg sig
    Game.WithinAllQueries 0 0 f ∧
      IsOraclePPT (encProd encBits encBits) f ∧
      ProbComp.eval (trivialOTS.sufOneTimeGame f 0) = PMF.pure true ∧
      ¬ Game.SuccWithin
          (fun forger n => ProbComp.eval (trivialOTS.sufOneTimeGame forger n))
          Game.WithinAllQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro msg sig f
  have hver : ∀ keys ∈ (ProbComp.eval (trivialOTS.keyGen 0)).support,
      trivialOTS.verify keys.1 (msg 0 keys.1) (sig 0 keys.1) = true := fun _ _ => rfl
  have hsuf1 : Game.succProbability (ProbComp.eval (trivialOTS.sufOneTimeGame f 0)) = 1 :=
    Game.succProbability_eq_one_iff.mpr
      (WordSignatureScheme.eval_sufOneTimeGame_constOneTimeForger_eq_pure_true trivialOTS
        msg sig 0 hver)
  refine ⟨WordSignatureScheme.withinAllQueries_constOneTimeForger msg sig 0,
    WordSignatureScheme.isOraclePPT_constOneTimeForger (by realize_ppt) (by realize_ppt),
    WordSignatureScheme.eval_sufOneTimeGame_constOneTimeForger_eq_pure_true trivialOTS
      msg sig 0 hver,
    Game.SuccWithin.not_of_lt 0 0 f
      (WordSignatureScheme.withinAllQueries_constOneTimeForger msg sig 0)
      (by rw [hsuf1]; norm_num)⟩

end CslibFrontierTests.Crypto.Signature
