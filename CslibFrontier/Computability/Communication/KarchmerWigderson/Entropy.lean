/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith

/-!
# Karchmer–Wigderson Protocol-Leaf Coordinate-Restriction Entropy Bounds

For any `KWProtocol (Fin n)` solving `DiffersAt` on `A × B` and any subset `S : Finset (Fin n)`,
leaf-conditioned `(X + Y)_S` entropy drops by the probability that the protocol outputs an index
in `S` (`conditionalEntropy_kwLeaf_add_restrict_le`), giving a corresponding mutual-information
lower bound (`prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo`) [KarchmerRazWigderson1995].

## Main results

* `Cslib.Probability.PMF.conditionalEntropy_kwLeaf_add_restrict_le`:
  `H((X + Y)_S | L) ≤ |S| - Pr[prot.leafOutput L ∈ S]`.
* `Cslib.Probability.PMF.prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo`:
  `Pr[prot.leafOutput L ∈ S] ≤ |S| - H((X + Y)_S) + I((X + Y)_S; L)`.

## References

* [M. Karchmer, R. Raz, A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995].
-/

public section

open _root_.Finset Cslib Cslib.BitString Cslib.Communication
open scoped BigOperators ENNReal

namespace Cslib.Probability.PMF

private lemma kwLeaf_add_restrict_map_fst {n : ℕ}
    (prot : KWProtocol (Fin n)) (μ : PMF (BitString n × BitString n)) (S : Finset (Fin n)) :
    (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))).map Prod.fst =
      μ.map fun xy => prot.leaf xy.1 xy.2 := by
  rw [PMF.map_comp]
  rfl

private lemma kwLeaf_add_restrict_fiber_le {n : ℕ}
    (prot : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hsol : prot.Solves DiffersAt A B) (μ : PMF (BitString n × BitString n))
    (hsupp : ∀ xy ∈ μ.support, xy.1 ∈ A ∧ xy.2 ∈ B) (S : Finset (Fin n))
    {l : Fin prot.leafCount}
    (hl : l ∈ (μ.map fun xy => prot.leaf xy.1 xy.2).support) :
    entropy (conditionalSnd (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) l) ≤
      (S.card : ℝ) - (if prot.leafOutput l ∈ S then 1 else 0) := by
  classical
  let J := μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))
  have hfst := kwLeaf_add_restrict_map_fst prot μ S
  change entropy (conditionalSnd J l) ≤ _
  split_ifs with hmem
  · let i0 : ↥S := ⟨prot.leafOutput l, hmem⟩
    let T : Finset (∀ i : ↥S, Bool) := Finset.univ.filter fun z => z i0 = true
    have hTcard : T.card = 2 ^ (S.card - 1) := by
      have hcard := card_filter_parityOn_eq (ι := ↥S)
        ⟨i0, Finset.mem_singleton_self i0⟩ true
      have hEq : T = Finset.univ.filter fun z : ↥S → Bool => parityOn {i0} z = true := by
        ext z
        simp [T, parityOn_singleton]
      rw [hEq, hcard, Fintype.card_coe]
    have hsub : (conditionalSnd J l).support ⊆ (T : Set (∀ i : ↥S, Bool)) := by
      intro z hz
      have hl' : l ∈ (J.map Prod.fst).support := by rwa [hfst]
      have hpair := (mem_support_conditionalSnd_iff J l hl' z).mp hz
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hpair
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hl_eq, rfl⟩
      have hrect := Protocol.leaf_eq_iff.mp hl_eq
      have hxyAB := hsupp (x, y) hxy
      have hdiff := hsol.solves_leafOutput l x ⟨hxyAB.1, hrect.1⟩ y ⟨hxyAB.2, hrect.2⟩
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and, i0]
      dsimp only [Finset.restrict]
      simp only [Pi.add_apply]
      cases hx : x (prot.leafOutput l) <;> cases hy : y (prot.leafOutput l) <;>
        simp_all [Bool.add_eq_xor]
    have hbound := entropy_le_logb_card_of_support_subset (conditionalSnd J l) hsub
    rw [hTcard] at hbound
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨prot.leafOutput l, hmem⟩
    have hlog : Real.logb 2 ((2 ^ (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      push_cast
      rw [Real.logb_two_pow, Nat.cast_sub hSpos, Nat.cast_one]
    linarith
  · have hbound := entropy_le_log_card (conditionalSnd J l)
    have hcard : Fintype.card (∀ i : ↥S, Bool) = 2 ^ S.card := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard] at hbound
    have hlog : Real.logb 2 ((2 ^ S.card : ℕ) : ℝ) = (S.card : ℝ) := by
      push_cast
      exact Real.logb_two_pow S.card
    linarith

/-- **Karchmer–Wigderson coordinate-subset leaf entropy drop on `𝔽₂ⁿ`**
[KarchmerRazWigderson1995]: for any `prot : KWProtocol (Fin n)` solving `DiffersAt` on `A × B`,
any joint distribution `μ : PMF (BitString n × BitString n)` supported in `A × B`, and any subset
`S : Finset (Fin n)`, `H((X + Y)_S | L) ≤ |S| - Pr[prot.leafOutput L ∈ S]`. -/
theorem conditionalEntropy_kwLeaf_add_restrict_le {n : ℕ}
    (prot : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hsol : prot.Solves DiffersAt A B) (μ : PMF (BitString n × BitString n))
    (hsupp : ∀ xy ∈ μ.support, xy.1 ∈ A ∧ xy.2 ∈ B) (S : Finset (Fin n)) :
    conditionalEntropy (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) ≤
      (S.card : ℝ) -
        ∑ l : Fin prot.leafCount,
          ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
            (if prot.leafOutput l ∈ S then 1 else 0) := by
  classical
  have hfst := kwLeaf_add_restrict_map_fst prot μ S
  rw [conditionalEntropy_eq_sum, hfst]
  have hterm (l : Fin prot.leafCount) :
      ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          entropy (conditionalSnd (μ.map fun xy =>
            (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) l) ≤
        ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          ((S.card : ℝ) - (if prot.leafOutput l ∈ S then 1 else 0)) := by
    by_cases hl : (μ.map fun xy => prot.leaf xy.1 xy.2) l = 0
    · simp [hl]
    · exact mul_le_mul_of_nonneg_left
        (kwLeaf_add_restrict_fiber_le prot hsol μ hsupp S hl) ENNReal.toReal_nonneg
  calc ∑ l : Fin prot.leafCount,
        ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          entropy (conditionalSnd (μ.map fun xy =>
            (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) l)
      ≤ ∑ l : Fin prot.leafCount,
          ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
            ((S.card : ℝ) - (if prot.leafOutput l ∈ S then 1 else 0)) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = _ := by simp_rw [mul_sub, Finset.sum_sub_distrib, sum_toReal_mul_const]

/-- **KW protocol information lower bound on coordinate subsets `S`:**
`Pr[prot.leafOutput L ∈ S] ≤ |S| - H((X + Y)_S) + I((X + Y)_S; L)`. -/
theorem prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo {n : ℕ}
    (prot : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hsol : prot.Solves DiffersAt A B) (μ : PMF (BitString n × BitString n))
    (hsupp : ∀ xy ∈ μ.support, xy.1 ∈ A ∧ xy.2 ∈ B) (S : Finset (Fin n)) :
    ∑ l : Fin prot.leafCount,
        ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          (if prot.leafOutput l ∈ S then 1 else 0) ≤
      (S.card : ℝ) - entropy (μ.map fun xy => S.restrict (xy.1 + xy.2)) +
        mutualInfo (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) := by
  have hcond := conditionalEntropy_kwLeaf_add_restrict_le prot hsol μ hsupp S
  have hmi := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
    (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2)))
  have hsnd : (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))).map Prod.snd =
      μ.map fun xy => S.restrict (xy.1 + xy.2) := by
    rw [PMF.map_comp]
    rfl
  rw [hsnd] at hmi
  linarith

end Cslib.Probability.PMF
