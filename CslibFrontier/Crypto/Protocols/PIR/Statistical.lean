/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Mathlib.Tactic.NormNum

/-!
# Statistical privacy and bounded-error recovery

`PIR.Basic` states privacy and correctness as exact equalities of laws. Lower bounds for private
information retrieval and locally decodable codes
[Goldreich, Karloff, Schulman and Trevisan, Section 7][GoldreichKarloffSchulmanTrevisan2006] also
use the relaxations of both notions:

* **`δ`-statistical privacy (`IndexedScheme.IsStatPrivate δ`).** For every server, the query laws
  for any two indices are within statistical distance `δ : ℝ≥0` (`Probability.CloseTo`). At `δ = 0`
  this is perfect privacy (`IndexedScheme.IsPrivate.isStatPrivate_zero`).
* **Closeness to a reference index (`IndexedScheme.IsStatPrivateAt i₀ δ`).** For every server, the
  query law for each index is within `δ : ℝ≥0` of the law for `i₀`. The GKST decoder only uses this
  weaker form, and `δ`-statistical privacy gives it at every reference index
  (`IndexedScheme.IsStatPrivate.isStatPrivateAt`).
* **Recovery with advantage `ε` (`IndexedScheme.Recovers ε`).** On every database and index, a
  scheme for bits outputs the right bit with probability at least `1 / 2 + ε`. A perfectly correct
  scheme recovers with advantage `1 / 2` (`IndexedScheme.IsCorrect.recovers`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsStatPrivate`: `δ`-statistical privacy.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsStatPrivateAt`: query laws `δ`-close to those at
  `i₀`.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.Recovers`: recovery with advantage `ε`.

## Main results

* `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsPrivate.isStatPrivate_zero`: perfect privacy is
  `0`-statistical privacy.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsStatPrivate.isStatPrivateAt`: pairwise closeness
  gives closeness to every reference index.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsCorrect.recovers`: perfect correctness is recovery
  with advantage `1 / 2`.

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, L. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*][GoldreichKarloffSchulmanTrevisan2006],
  Section 7.1
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PIR.IndexedScheme

open Probability
open scoped NNReal ENNReal

variable {ι S R β : Type} {Q A : S → Type}

/-- `δ`-statistical privacy: for every server, the query laws for any two indices are within
statistical distance `δ`. -/
def IsStatPrivate (P : IndexedScheme ι S R Q A β) (δ : ℝ≥0) : Prop :=
  ∀ s i i', CloseTo (ProbComp.eval (P.serverQuery s i)) (ProbComp.eval (P.serverQuery s i'))
    (δ : ℝ≥0∞)

/-- For every server, the query law for each index is within statistical distance `δ` of the law
for the reference index `i₀`. -/
def IsStatPrivateAt (P : IndexedScheme ι S R Q A β) (i₀ : ι) (δ : ℝ≥0) : Prop :=
  ∀ s i, CloseTo (ProbComp.eval (P.serverQuery s i)) (ProbComp.eval (P.serverQuery s i₀))
    (δ : ℝ≥0∞)

/-- Recovery with advantage `ε`: on every database and index, the user outputs the right bit with
probability at least `1 / 2 + ε`. -/
def Recovers (P : IndexedScheme ι S R Q A) (ε : ℝ) : Prop :=
  ∀ x i, 1 / 2 + ε ≤ (ProbComp.eval (P.run x i) (x i)).toReal

/-- `δ`-statistical privacy gives closeness to every reference index. -/
theorem IsStatPrivate.isStatPrivateAt {P : IndexedScheme ι S R Q A β} {δ : ℝ≥0}
    (h : P.IsStatPrivate δ) (i₀ : ι) : P.IsStatPrivateAt i₀ δ :=
  fun s i => h s i i₀

/-- Perfect privacy is `0`-statistical privacy. -/
theorem IsPrivate.isStatPrivate_zero {P : IndexedScheme ι S R Q A β} (h : P.IsPrivate) :
    P.IsStatPrivate 0 := fun s i i' => by
  rw [ENNReal.coe_zero, h.eval_serverQuery_eq s i i']
  exact CloseTo.refl _

/-- A perfectly correct scheme recovers with advantage `1 / 2`. -/
theorem IsCorrect.recovers {P : IndexedScheme ι S R Q A} (h : P.IsCorrect) : P.Recovers (1 / 2) :=
  fun x i => by
    rw [P.isCorrect_iff_eval_run.mp h x i, PMF.pure_apply_self, ENNReal.toReal_one]
    norm_num

end Cslib.Crypto.Protocols.PIR.IndexedScheme
