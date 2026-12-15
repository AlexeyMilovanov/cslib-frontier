/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Random-to-random families against distinguishers with advice

Definition 4.1 of [GhoshalZhouShiPeng2025] calls a function `f` on `k`-bit words
δ-random-to-random when `f(U_k) ≈_δ U_k`, δ-computational indistinguishability (Definition 3.1)
against non-uniform PPT distinguishers, and a family `F` δ-random-to-random when every member is.
`FunctionFamily.NonuniformRandomToRandom` states this per-member condition with the library's
non-uniform distinguishers, as in `NonuniformlyIndistinguishable`: a uniform strict PPT test that
also reads an advice word of polynomially bounded length, chosen for each parameter.

`FunctionFamily.RandomToRandom` (in `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`)
is the chosen-member form, which the proof of Theorem 5.3 uses (its step from Hybrid 4 to Hybrid 5
applies Definition 4.1 to the member that the privacy adversary picked), stated against uniform
strict-PPT distinguishers as everywhere in the library: the distinguisher first chooses the member,
with a state, and then receives `f(u)` for a uniform `u` or a uniform word. The two names differ in
both respects: per member with advice here, chosen member without advice there.
`FunctionFamily.NonuniformRandomToRandom.randomToRandom` derives the chosen-member form from the
per-member form with the same `δ`, and asks nothing of the family's efficiency. For each
parameter, some member and state that the first stage can output bound the two-stage advantage by
the second stage's advantage at that member and state, plus `2⁻ⁿ`; that member is the member of
the sequence, the encoded state is the advice, and the second stage is the test. So wherever a
result asks a family to be `RandomToRandom`, as the families over which general functional
programming privacy (`ProgrammablePRF.GeneralFunctionalProgPrivate`) quantifies must be, every
family that satisfies Definition 4.1 in the reading below meets that requirement; the result's
other requirements on the family, such as being PPT and preserving length, remain. The converse,
from the chosen-member form against uniform distinguishers to the per-member form with advice, is
not claimed.

## Main definitions

* `Cslib.Crypto.FunctionFamily.NonuniformRandomToRandom`: δ-random-to-random families
  (Definition 4.1) against distinguishers with polynomially bounded advice.

## Main results

* `Cslib.Crypto.FunctionFamily.NonuniformRandomToRandom.randomToRandom`: the per-member form
  implies the chosen-member form `FunctionFamily.RandomToRandom` with the same `δ`.
* `Cslib.Crypto.FunctionFamily.nonuniformRandomToRandom_zero_iff`: at `δ = 0`, the per-member
  form is `NonuniformlyIndistinguishable` of `f(U)` and `U` for every sequence of members.

## Deviations from Definition 4.1

* **Sequences of members.** `f(U_k) ≈_δ U_k` is a condition on ensembles indexed by `λ`, so it
  is read here for sequences of members `member n`, one per parameter, with one negligible function
  for each sequence and each distinguisher. Only sequences whose indices have polynomially bounded
  encodings under `encIndex` are asked, which weakens the condition; under an encoding with very
  long codes, fewer sequences are asked.
* **Distinguishers.** The paper's non-uniform PPT distinguishers are uniform strict PPT tests
  reading the parameter, an advice word and the sample, for every polynomially bounded advice
  family, as in `NonuniformlyIndistinguishable`; the advice may depend on the sequence of members.
  The test's clock is polynomial in its whole input, sample included, as for
  `IndistinguishableWithAdvice`. For the paper's polynomial `ℓout` and members that map
  `ℓout`-bit words to `ℓout`-bit words, this is polynomial in `n`. On longer samples, outside the
  paper's range, the test gets more than `poly(n)` time, unlike a polynomial-size circuit, which
  makes the condition stronger there.
* **Absolute advantage.** Definition 3.1 bounds `Pr[A(D₁) = 1] − Pr[A(D₂) = 1]`; here the absolute
  difference is bounded, as in `RandomToRandom`. Negating a test's output keeps it strict PPT, so
  the two conditions coincide.
* **Every parameter.** The bound holds at every `n` with the negligible function chosen after the
  distinguisher, which is equivalent to the paper's bound for sufficiently large `λ` (the "Error
  terms" section of `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`).
* **Members, lengths and errors.** Members may be randomized, as the informal description in
  the paper allows ("efficiently computable, possibly randomized function", Section 2.3, printed
  p. 7 (PDF p. 10)). They need not map `outLen n`-bit words to `outLen n`-bit words
  (`FunctionFamily.PreservesLength` is separate), and `δ` is any function, where the paper's lies
  in `[0, 1)`; at a parameter where `δ n ≥ 1` the bound holds for every family. Definition 4.1
  itself asks nothing of the members' efficiency, and neither does this definition. The
  efficiency that Section 2.3 mentions is Definition 4.2's requirement that the members be PPT,
  which the library states as `FunctionFamily.IsPPT` (one strict-PPT machine for all members).

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], ePrint 2025/300, PDF of
  20 February 2025: Definition 3.1, printed pp. 8–9 (PDF pp. 11–12); Definition 4.1, printed p. 11
  (PDF p. 14).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace FunctionFamily

variable {Index : Type}

/-- **δ-random-to-random family against distinguishers with advice** ([GhoshalZhouShiPeng2025],
Definition 4.1, with δ-computational indistinguishability as in Definition 3.1): for every sequence
of members `member n` whose indices have polynomially bounded encodings, every polynomially bounded
advice family and every uniform strict PPT test reading `n`, the advice word and a sample, the
test distinguishes `f(u)`, for `f` the member `member n` and a uniform `u` of `outLen n` bits,
from a uniform `outLen n`-bit word with advantage at most `δ n` plus a negligible function. It
implies `RandomToRandom` with the same `δ` (`NonuniformRandomToRandom.randomToRandom`). At `δ = 0`
it is `NonuniformlyIndistinguishable` of `f(U)` and `U` for each sequence of members
(`nonuniformRandomToRandom_zero_iff`). Deviations from Definition 4.1, detailed in the module
docstring: only sequences of members with polynomially bounded encodings are asked; the test's
clock is polynomial in its whole input, sample included; the bound holds at every parameter, for
the absolute advantage; and members may be randomized and need not preserve length, and `δ` is any
function. -/
def NonuniformRandomToRandom (encIndex : Index ↪ List Bool) (F : FunctionFamily Index)
    (outLen : ℕ → ℕ) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ member : ℕ → Index, PolynomiallyBounded (fun n => (encIndex (member n)).length) →
    ∀ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) →
      ∀ test : (ℕ × List Bool) × List Bool → ProbComp Bool,
        IsPPTOn encAdvisedInput encBool test →
          ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
            Game.advantage
              (distinguishingGame
                (ProbComp.eval (BitString.sampleList (outLen n) >>= F.apply n (member n)))
                fun y => test ((n, advice n), y))
              (distinguishingGame (BitString.uniformList (outLen n))
                fun y => test ((n, advice n), y)) ≤ δ n + ν n

/-- At `δ = 0`, the per-member form is nonuniform computational indistinguishability of `f(U)`
from `U` (`NonuniformlyIndistinguishable`) for every sequence of members whose indices have
polynomially bounded encodings: Definition 4.1 at `δ = 0`, with Definition 3.1's `≈_c`. -/
theorem nonuniformRandomToRandom_zero_iff {encIndex : Index ↪ List Bool}
    {F : FunctionFamily Index} {outLen : ℕ → ℕ} :
    F.NonuniformRandomToRandom encIndex outLen 0 ↔
      ∀ member : ℕ → Index, PolynomiallyBounded (fun n => (encIndex (member n)).length) →
        NonuniformlyIndistinguishable
          (fun n => ProbComp.eval (BitString.sampleList (outLen n) >>= F.apply n (member n)))
          (fun n => BitString.uniformList (outLen n)) := by
  simp only [NonuniformRandomToRandom, NonuniformlyIndistinguishable, IndistinguishableWithAdvice,
    Game.Indistinguishable, Pi.zero_apply, zero_add]
  refine forall₂_congr fun _ _ => forall₂_congr fun _ _ => forall₂_congr fun _ _ => ?_
  exact ⟨fun ⟨_, hν, hle⟩ => negligible_of_le hν hle, fun h => ⟨_, h, fun _ => le_rfl⟩⟩

/-- For every `ε > 0`, some first-stage outcome bounds the advantage of two mixtures over the
first stage: it is at most the advantage of the two games at that outcome, plus `ε`. -/
private theorem exists_mem_support_advantage_bind_le {α : Type} (μ : PMF α)
    (game1 game2 : α → Game) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ a ∈ μ.support, Game.advantage (μ.bind game1) (μ.bind game2) ≤
      Game.advantage (game1 a) (game2 a) + ε := by
  by_contra! h
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have hpos := hε.trans_le (le_add_self.trans (h a ha).le)
  exact (tsub_lt_self hpos hε).not_ge (Game.advantage_bind_le_of_support μ game1 game2
    fun a ha => (lt_tsub_iff_right.mpr (h a ha)).le)

/-- For every `ε > 0`, some first-stage outcome `(idx, state)` in the support of `(A n).choose ()`
bounds the two-stage random-to-random advantage by the second stage's distinguishing advantage
between `F.apply n idx` on uniform inputs and uniform `outLen n`-bit words, plus `ε`. -/
theorem exists_mem_support_randomToRandom_advantage_le {σ : Type}
    (F : FunctionFamily Index) (outLen : ℕ → ℕ)
    (A : ℕ → TwoStage Unit Index (List Bool) Bool σ) (n : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ p ∈ (ProbComp.eval ((A n).choose ())).support,
      Game.advantage (ProbComp.eval (F.randomToRandomRealGame outLen A n))
        (ProbComp.eval (randomToRandomIdealGame outLen A n)) ≤
      Game.advantage
        (distinguishingGame
          (ProbComp.eval (BitString.sampleList (outLen n) >>= F.apply n p.1))
          fun y => (A n).guess p.2 y)
        (distinguishingGame (BitString.uniformList (outLen n))
          fun y => (A n).guess p.2 y) + ε := by
  rw [randomToRandomRealGame, randomToRandomIdealGame, ProbComp.eval_bind, ProbComp.eval_bind]
  simpa only [← eval_bind_eq_distinguishingGame, ← BitString.eval_sampleList, bind_assoc] using
    exists_mem_support_advantage_bind_le (ProbComp.eval ((A n).choose ())) _ _ hε

variable {σ : Type} {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
  {adversary : ℕ → TwoStage Unit Index (List Bool) Bool σ}

/-- The member and the state of outputs that a strict-PPT first stage can return, one for each
parameter, have polynomially bounded encodings. -/
private theorem polynomiallyBounded_of_mem_support_choose
    (hadversary : TwoStage.IsPPT encUnit encIndex encBits encBool encσ adversary)
    {point : ℕ → Index × σ}
    (hpoint : ∀ n, point n ∈ (ProbComp.eval ((adversary n).choose ())).support) :
    PolynomiallyBounded (fun n => (encIndex (point n).1).length) ∧
      PolynomiallyBounded (fun n => (encσ (point n).2).length) := by
  obtain ⟨c, d, hle⟩ := hadversary.choose.length_le
  have hbound : PolynomiallyBounded
      (fun n => c * ((encProd encUnary encUnit (n, ())).length + 1) ^ d) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    fun_prop
  have hpair (n : ℕ) := (length_encProd encIndex encσ (point n)).symm.trans_le
    (hle (n, ()) (point n) (hpoint n))
  exact ⟨hbound.mono_of_le fun n => by dsimp only; have := hpair n; omega,
    hbound.mono_of_le fun n => by dsimp only; have := hpair n; omega⟩

/-- The second stage reading its state as advice is a strict-PPT advised test on the encoded
state. -/
private theorem exists_advisedTest
    (hadversary : TwoStage.IsPPT encUnit encIndex encBits encBool encσ adversary) :
    ∃ test : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool test ∧
      ∀ n state y, (adversary n).guess state y = test ((n, encσ state), y) := by
  have htyped : IsPPTOn (encAdvisedInputWith encσ) encBool
      (fun x : (ℕ × σ) × List Bool => (adversary x.1.1).guess x.1.2 x.2) :=
    hadversary.guess.preprocess
      (prepare := fun x : (ℕ × σ) × List Bool => (x.1.1, x.1.2, x.2)) (by fun_prop)
  obtain ⟨test, htest, heq⟩ := htyped.exists_bool_factor (words := encAdvisedInput)
    (toWords := fun x => ((x.1.1, encσ x.1.2), x.2)) fun _ => rfl
  exact ⟨test, htest, fun n state y => heq ((n, state), y)⟩

/-- **The per-member form implies the chosen-member form**: a family that is δ-random-to-random
against distinguishers with advice is δ-random-to-random against uniform strict-PPT two-stage
distinguishers that choose the member (`RandomToRandom`), with the same `δ`. For each `n`, some
member `i` and state `s` that the first stage can output bound the two-stage advantage by the
second stage's advantage, on state `s`, in distinguishing `f_i(U)` from `U`, plus `2⁻ⁿ`. The
sequence of these members, which the first stage's strict-PPT bound keeps polynomially bounded,
and the advice `n ↦ encσ s` are chosen, not computed; the second stage reading the encoded state
is a strict PPT advised test. The family need not be efficient or preserve length. -/
theorem NonuniformRandomToRandom.randomToRandom {F : FunctionFamily Index} {outLen : ℕ → ℕ}
    {δ : ℕ → ℝ≥0} (h : F.NonuniformRandomToRandom encIndex outLen δ) :
    F.RandomToRandom encIndex outLen δ := by
  intro σ encσ adversary hadversary
  choose point hpoint hle using fun n =>
    F.exists_mem_support_randomToRandom_advantage_le outLen adversary n (ε := ((2 : ℝ≥0) ^ n)⁻¹)
      (by positivity)
  obtain ⟨hmember, hadvice⟩ := polynomiallyBounded_of_mem_support_choose hadversary hpoint
  obtain ⟨test, htest, hguess⟩ := exists_advisedTest hadversary
  obtain ⟨ν, hν, hνle⟩ :=
    h (fun n => (point n).1) hmember (fun n => encσ (point n).2) hadvice test htest
  refine ⟨fun n => ν n + ((2 : ℝ≥0) ^ n)⁻¹, hν.add negligible_inv_two_pow, fun n => ?_⟩
  calc _ ≤ _ := hle n
    _ ≤ δ n + ν n + ((2 : ℝ≥0) ^ n)⁻¹ := by
      gcongr
      simpa only [← hguess] using hνle n
    _ = _ := add_assoc _ _ _

end FunctionFamily

end Cslib.Crypto
