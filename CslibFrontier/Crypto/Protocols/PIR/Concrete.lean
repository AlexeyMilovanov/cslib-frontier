/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Statistical
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared Concrete Privacy and Correctness Games for PIR Schemes

Resource-indexed concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` security games for
general one-round private information retrieval schemes `Cslib.Crypto.Protocols.PIR.Scheme` (Part of
#4088):

* `serverPrivacyGame P s i adv n` models a single server `s`'s passive query marginal
  `P.serverQuery s i` fed to a parameter-dependent query distinguisher `adv n : Q → ProbComp Bool`.
  Pairs `(serverPrivacyGame P s i₀, serverPrivacyGame P s i₁)` formalize single-server query
  indistinguishability across two database indices `i₀, i₁ : ι`, providing the shared single-server
  query-game layer reused by PIR constructions and converse bounds (cf.
  `CslibFrontier/Crypto/Protocols/PIR/Basic.lean` and
  `CslibFrontier/Crypto/Protocols/PIR/Statistical.lean`).
* `correctnessFailureGame P adv n` captures worst-case correctness failure against an adversary
  `adv n : ProbComp ((ι → β) × ι)` choosing a database `x` and target index `i`.

## Scope

* **Information-theoretic guarantees:**
  `indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt`,
  `indistinguishableWithin_serverPrivacyGame_of_isStatPrivate`,
  `indistinguishableWithin_serverPrivacyGame_of_isPrivate`, and
  `succWithin_correctnessFailureGame_of_isCorrect` quantify uniformly over every adversary
  admissibility predicate `Within` without machine-cost certificates, matching the unconditional
  statistical-privacy and correctness properties of `PIR.Scheme`.
* **Sharpness refutations:** `advantage_queryPredicateDistinguisher_eq_one`,
  `advantage_serverPrivacyGame_predicate_eq_one`, and
  `not_indistinguishableWithin_serverPrivacyGame_of_sep` evaluate the deterministic distinguisher
  `queryPredicateDistinguisher p` separating the supports of `P.serverQuery s i₀` and
  `P.serverQuery s i₁`; callers refuting `Game.IndistinguishableWithin` must supply an
  admissibility witness `hw : Within n r (queryPredicateDistinguisher p)`, and no encoded
  Turing-machine or Word-RAM running-time bound is inferred for `p`.
* **Query-privacy converse recovery:** `closeTo_serverQuery_of_indistinguishableWithin`,
  `isStatPrivateAt_of_indistinguishableWithin`, and `isStatPrivate_of_indistinguishableWithin`
  recover `CloseTo`, `Scheme.IsStatPrivateAt`, and `Scheme.IsStatPrivate` from concrete
  `Game.IndistinguishableWithin` on `serverPrivacyGame` when all deterministic Boolean query
  predicates `queryPredicateDistinguisher p` are admitted at a common parameter `(n, r)`.
* **No communication or interactive-abort claims:** communication-complexity bounds
  (`PIR.communication`) and adversarial server-abort games (`SelectiveFailure`) are handled
  separately.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.serverPrivacyGame`: passive single-server query game for `PIR.Scheme`.
* `Cslib.Crypto.Protocols.PIR.correctnessFailureGame`: one-sided correctness-failure game for
  `PIR.Scheme`.
* `Cslib.Crypto.Protocols.PIR.queryPredicateDistinguisher`: deterministic query distinguisher
  evaluating `p : Q → Bool`.

## Main results

* `Cslib.Crypto.Protocols.PIR.advantage_serverPrivacyGame_le_of_closeTo`: statistical closeness of
  server query distributions bounds `serverPrivacyGame` distinguishing advantage.
* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt`:
  fixed-reference-index statistical concrete security `IsStatPrivateAt i₀ δ`.
* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverPrivacyGame_of_isStatPrivate`:
  `δ`-statistical privacy yields concrete `(Within, δ)`-indistinguishability for arbitrary `Within`.
* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverPrivacyGame_of_isPrivate`: perfect
  privacy yields concrete `0`-error indistinguishability for arbitrary `Within`.
* `Cslib.Crypto.Protocols.PIR.succWithin_correctnessFailureGame_of_isCorrect`: perfect correctness
  yields concrete `0`-error failure probability in `correctnessFailureGame` for arbitrary `Within`.
* `Cslib.Crypto.Protocols.PIR.advantage_queryPredicateDistinguisher_eq_one`,
  `Cslib.Crypto.Protocols.PIR.advantage_serverPrivacyGame_predicate_eq_one`,
  `Cslib.Crypto.Protocols.PIR.not_indistinguishableWithin_serverPrivacyGame_of_sep`: exact
  advantage-`1` query separation and `Game.IndistinguishableWithin` refutation from any
  support-separating predicate `p`.
* `Cslib.Crypto.Protocols.PIR.closeTo_serverQuery_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.PIR.isStatPrivateAt_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.PIR.isStatPrivate_of_indistinguishableWithin`: query-privacy converse
  bridges recovering statistical closeness (`CloseTo`, `Scheme.IsStatPrivateAt`, and
  `Scheme.IsStatPrivate`) from concrete `serverPrivacyGame` indistinguishability.
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto Probability
open scoped NNReal ENNReal

section ServerPrivacyGame

variable {ι S R Q A β : Type}

/-- Concrete single-server query-distinguishing experiment: draw query `q ← P.serverQuery s i`
for index `i` and run distinguisher `adv n q`. -/
@[expose] noncomputable def serverPrivacyGame (P : Scheme ι S R Q A β) (s : S) (i : ι)
    (adv : ℕ → Q → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.serverQuery s i)).bind fun q => ProbComp.eval (adv n q)

/-- Concrete correctness-failure game: adversary `adv n` chooses database `x : ι → β` and query
index `i : ι`, returning `true` when `P.run x i ≠ x i`. -/
@[expose] noncomputable def correctnessFailureGame [DecidableEq β] (P : Scheme ι S R Q A β)
    (adv : ℕ → ProbComp ((ι → β) × ι)) (n : ℕ) : Game :=
  ProbComp.eval (adv n >>= fun xi => P.run xi.1 xi.2 >>= fun y => pure (decide (y ≠ xi.1 xi.2)))

/-- Deterministic query distinguisher returning `p q` on server query `q`. -/
@[expose] def queryPredicateDistinguisher (p : Q → Bool) : ℕ → Q → ProbComp Bool :=
  fun _ q => pure (p q)

/-- Statistical closeness `CloseTo` between server query laws bounds `serverPrivacyGame`
advantage for every distinguisher `adv`. -/
theorem advantage_serverPrivacyGame_le_of_closeTo {P : Scheme ι S R Q A β} {s : S} {i₀ i₁ : ι}
    {δ : ℝ≥0}
    (hclose : CloseTo (ProbComp.eval (P.serverQuery s i₀))
      (ProbComp.eval (P.serverQuery s i₁)) δ)
    (adv : ℕ → Q → ProbComp Bool) (n : ℕ) :
    Game.advantage (serverPrivacyGame P s i₀ adv n) (serverPrivacyGame P s i₁ adv n) ≤ δ :=
  Game.advantage_bind_le_of_closeTo hclose fun q => ProbComp.eval (adv n q)

/-- **Fixed-index statistical single-server concrete security:** `IsStatPrivateAt i₀ δ` gives
`(Within, δ)`-indistinguishability between every `i` and `i₀` over arbitrary `Within`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {i₀ : ι} {δ : ℝ≥0} (hpriv : P.IsStatPrivateAt i₀ δ)
    (s : S) (i : ι) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i) (serverPrivacyGame P s i₀) Within
      (fun _ _ => δ) :=
  fun n _ adv _ => advantage_serverPrivacyGame_le_of_closeTo (hpriv s i) adv n

/-- Any `δ`-statistically private PIR scheme satisfies concrete `Game.IndistinguishableWithin`
with bound `δ` over arbitrary `Within`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_isStatPrivate {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {δ : ℝ≥0} (hpriv : P.IsStatPrivate δ)
    (s : S) (i₀ i₁ : ι) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i₀) (serverPrivacyGame P s i₁) Within
      (fun _ _ => δ) :=
  indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt (hpriv.isStatPrivateAt i₁) s i₀

/-- Every perfectly private PIR scheme achieves `0`-error concrete server-query
indistinguishability over arbitrary `Within`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_isPrivate {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} (hpriv : P.IsPrivate) (s : S) (i₀ i₁ : ι) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i₀) (serverPrivacyGame P s i₁) Within
      (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isStatPrivate hpriv.isStatPrivate_zero s i₀ i₁

/-- Every perfectly correct PIR scheme achieves `0`-error concrete correctness failure in
`correctnessFailureGame` over arbitrary `Within`. -/
theorem succWithin_correctnessFailureGame_of_isCorrect [DecidableEq β] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp ((ι → β) × ι)) → Prop}
    {P : Scheme ι S R Q A β} (hcorr : P.IsCorrect) :
    Game.SuccWithin (correctnessFailureGame P) Within (fun _ _ => 0) := by
  intro n _ adv _
  have hrun := (IndexedScheme.isCorrect_iff_eval_run (P := P)).mp hcorr
  simp only [correctnessFailureGame, ProbComp.eval_bind]
  exact (Game.succProbability_bind_eq_of_support _ fun xi _ =>
    Game.succProbability_eq_zero_iff.mpr (by simp [hrun xi.1 xi.2])).le

/-- Evaluating `queryPredicateDistinguisher p` on two distributions `μ, ν` whose supports make `p`
take values `false` and `true` respectively achieves distinguishing advantage `1`. -/
theorem advantage_queryPredicateDistinguisher_eq_one {α : Type} (μ ν : PMF α) (p : α → Bool)
    (h0 : ∀ q ∈ μ.support, p q = false) (h1 : ∀ q ∈ ν.support, p q = true) (n : ℕ) :
    Game.advantage (μ.bind fun q => ProbComp.eval (queryPredicateDistinguisher p n q))
      (ν.bind fun q => ProbComp.eval (queryPredicateDistinguisher p n q)) = 1 := by
  have hbind (ρ : PMF α) (b : Bool) (hb : ∀ q ∈ ρ.support, p q = b) :
      (ρ.bind fun q => ProbComp.eval (queryPredicateDistinguisher p n q)) = PMF.pure b :=
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) fun q hq => by
      simp only [queryPredicateDistinguisher, ProbComp.eval_pure, hb q hq]).trans
        (PMF.bind_const _ _)
  rw [hbind μ false h0, hbind ν true h1, Game.advantage_pure_of_ne Bool.false_ne_true]

/-- Concrete `queryPredicateDistinguisher p` achieves advantage `1` whenever `p` separates the
support of `P.serverQuery s i₀` (`false`) from the support of `P.serverQuery s i₁` (`true`). -/
theorem advantage_serverPrivacyGame_predicate_eq_one {P : Scheme ι S R Q A β} {s : S}
    {i₀ i₁ : ι} {p : Q → Bool}
    (h0 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₀)).support, p q = false)
    (h1 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₁)).support, p q = true) (n : ℕ) :
    Game.advantage (serverPrivacyGame P s i₀ (queryPredicateDistinguisher p) n)
      (serverPrivacyGame P s i₁ (queryPredicateDistinguisher p) n) = 1 :=
  advantage_queryPredicateDistinguisher_eq_one _ _ p h0 h1 n

/-- Concrete refutation of `Game.IndistinguishableWithin` over arbitrary `Within` from any
support-separating query predicate `p`. -/
theorem not_indistinguishableWithin_serverPrivacyGame_of_sep {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {s : S} {i₀ i₁ : ι} {p : Q → Bool} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (h0 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₀)).support, p q = false)
    (h1 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₁)).support, p q = true)
    (hw : Within n r (queryPredicateDistinguisher p)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (serverPrivacyGame P s i₀) (serverPrivacyGame P s i₁)
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (queryPredicateDistinguisher p) hw
    (lt_of_lt_of_eq hlt (advantage_serverPrivacyGame_predicate_eq_one h0 h1 n).symm)

/-- Concrete `Game.IndistinguishableWithin` for `serverPrivacyGame` at `(n, r)` recovers
`CloseTo (ProbComp.eval (P.serverQuery s i₀)) (ProbComp.eval (P.serverQuery s i₁)) (δ n r)`
whenever every deterministic Boolean query predicate `queryPredicateDistinguisher p` is admitted at
`(n, r)`. -/
theorem closeTo_serverQuery_of_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {s : S} {i₀ i₁ : ι} {δ : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (hadm : ∀ p : Q → Bool, Within n r (queryPredicateDistinguisher p))
    (hsec : Game.IndistinguishableWithin (serverPrivacyGame P s i₀)
      (serverPrivacyGame P s i₁) Within δ) :
    CloseTo (ProbComp.eval (P.serverQuery s i₀)) (ProbComp.eval (P.serverQuery s i₁))
      (δ n r : ℝ≥0∞) := by
  refine (Game.closeTo_iff_forall_advantage_map_le (ε := δ n r)).mpr fun p => ?_
  simpa only [serverPrivacyGame, queryPredicateDistinguisher, ProbComp.eval_pure, PMF.map,
    Function.comp_def] using hsec n r (queryPredicateDistinguisher p) (hadm p)

/-- Concrete `Game.IndistinguishableWithin` against reference index `i₀` at `(n, r)` implies
`P.IsStatPrivateAt i₀ (δ n r)` whenever every deterministic Boolean query predicate
`queryPredicateDistinguisher p` is admitted at `(n, r)`. -/
theorem isStatPrivateAt_of_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {i₀ : ι} {δ : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (hadm : ∀ p : Q → Bool, Within n r (queryPredicateDistinguisher p))
    (hsec : ∀ s i, Game.IndistinguishableWithin (serverPrivacyGame P s i)
      (serverPrivacyGame P s i₀) Within δ) :
    P.IsStatPrivateAt i₀ (δ n r) :=
  fun s i => closeTo_serverQuery_of_indistinguishableWithin hadm (hsec s i)

/-- Pairwise concrete `Game.IndistinguishableWithin` for `serverPrivacyGame` at `(n, r)` implies
`P.IsStatPrivate (δ n r)` whenever every deterministic Boolean query predicate
`queryPredicateDistinguisher p` is admitted at `(n, r)`. -/
theorem isStatPrivate_of_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {δ : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (hadm : ∀ p : Q → Bool, Within n r (queryPredicateDistinguisher p))
    (hsec : ∀ s i₀ i₁, Game.IndistinguishableWithin (serverPrivacyGame P s i₀)
      (serverPrivacyGame P s i₁) Within δ) :
    P.IsStatPrivate (δ n r) :=
  fun s i₀ i₁ => closeTo_serverQuery_of_indistinguishableWithin hadm (hsec s i₀ i₁)

end ServerPrivacyGame

end Cslib.Crypto.Protocols.PIR
