/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Expansion
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.HiddenRestriction

/-!
# Restriction of ranked oracle computations

Clocked paths give the signed term expansions for the restriction bound. Only live
addresses occur in these expansions, so only their enablement needs shallow trees.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset

/-- Under uniform hidden values and row retention at rate `m⁻⁶⁰`, ranked tests with
paths of clock at most `m` simultaneously reduce to depth `m`, except on a set of
probability less than `2⁻ᵐ` intersected with the good arrays `G`. -/
theorem sum_bernProb_ranked_no_tree_lt
    {A ι J : Type*} [Fintype A] [DecidableEq A] {V : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]
    (I : Finset J) (R : Finset ι) (G : (∀ a, V a) → Prop)
    (O : (∀ a, V a) → Finset ι → Set (List Bool))
    (enable : (∀ a, V a) → Finset ι → A → Bool) (live : A → Prop)
    (test : J → (∀ a, V a) → Finset ι → Bool)
    {u m : ℕ} (hm : 4 ≤ m) (hu : u ≤ m) (hR : #R ≤ 2 ^ m) (hI : #I ≤ 2 ^ (2 * m))
    (hsmall : ∑ a, (Fintype.card (V a) : ℝ)⁻¹ ≤ 2 * ((m : ℝ) ^ 10)⁻¹)
    (hrank : RankedQueries O enable live u) (hpath : ∀ i ∈ I, HasPath O (test i) u)
    (hfix : ∀ X Y, Y ⊆ R → ∀ a v, enable X Y a = false →
      enable (Function.update X a v) Y = enable X Y)
    (hG : ∀ X, G X → ∀ a, live a → ∃ q : DecisionTree ι Bool, q.depth ≤ m ∧
      q.Computes (fun x => enable X (R.filter fun j => x j) a)) :
    (∑ X, bernProb R ((m : ℝ) ^ 60)⁻¹ (fun S => G X ∧ ∃ i ∈ I,
      ¬ ∃ t : DecisionTree ι Bool, t.depth ≤ m ∧
        t.Computes (fun y => test i X (S.filter fun j => y j)))) <
      Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ m := by
  classical
  let expansion (i) (hi : i ∈ I) (T) := hrank.exists_expansion (hpath i hi) T
  let F (i) (T) := if hi : i ∈ I then (expansion i hi T).choose else ∅
  have spec (i) (hi : i ∈ I) (T) := by
    have he : F i T = (expansion i hi T).choose := dite_eq_left hi
    have hs := (expansion i hi T).choose_spec
    rw [← he] at hs
    exact hs
  refine sum_bernProb_no_tree_lt I R G enable test F hm hR hI hsmall
    ?_ ?_ ?_ ?_ hfix ?_
  · intro i hi T _ _ t ht
    exact ((spec i hi T).1 t ht).trans (Nat.pow_le_pow_left hu _)
  · intro i hi T _ _
    exact (spec i hi T).2.1
  · intro i hi T _ _ X Y hTY _
    exact (spec i hi T).2.2.2.1 X Y hTY
  · intro i hi T _ _
    exact (spec i hi T).2.2.2.2
  · intro X hX i hi T _ _ t ht a ha
    exact hG X hX a ((spec i hi T).2.2.1 t ht a ha)

end Cslib.Complexity.HiddenValues
