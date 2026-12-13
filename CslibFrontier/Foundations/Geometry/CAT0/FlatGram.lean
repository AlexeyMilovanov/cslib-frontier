/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Squared lengths on a flat grid are quadratic in the transitions

This is the block identity step in [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2,
Equation (6.3)]. On a flat grid a squared distance depends only on the transitions of the
coordinates that change. Write a change as a family
`c : ι → Option T` (`none` for an unchanged coordinate, `some u` for a transition `u`), with a
reversal `rev` of transitions. Flatness of the square spanned by a block `S` of the change and its
complement is the *parallelogram identity*
`f(c) + f(c with S reversed) = 2 (f(c on S) + f(c off S))`
(`Cslib.CAT0.FlatGram.Parallelogram`). Then the squared length is the sum of the one-coordinate
squares plus one cross term per unordered pair,
`f(c) = ∑ᵢ f(cᵢ) + ∑_{i<j} (f(cᵢ, cⱼ) - f(cᵢ) - f(cⱼ))` (`Cslib.CAT0.FlatGram.eq_gram`).

Restriction commutes with reversal and with other restrictions. Thus every term in `gram` and
the error `E = f - gram` satisfy the same block identity. We prove that `E` vanishes on changes
restricted to `S` by induction on the finite set `S`. For at most two coordinates this follows
from the formula. Otherwise, following the paper, we reverse two coordinates together and then
compare with reversing them one at a time. Each proper nonempty block reversal negates `E` by
induction, so the two ways of reversing the pair give opposite signs and `E = 0`.

## Main definitions

* `Cslib.CAT0.FlatGram.Parallelogram`, `Cslib.CAT0.FlatGram.gram`.

## Main results

* `Cslib.CAT0.FlatGram.eq_gram`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0.FlatGram

variable {ι T : Type*} [Fintype ι] [DecidableEq ι]

/-- The change restricted to the coordinates in `S`. -/
@[expose] def restr (S : Finset ι) (c : ι → Option T) : ι → Option T :=
  fun i => if i ∈ S then c i else none

/-- The change with the transitions in `S` reversed. -/
@[expose] def revOn (rev : T → T) (S : Finset ι) (c : ι → Option T) : ι → Option T :=
  fun i => if i ∈ S then (c i).map rev else c i

variable (rev : T → T)

/-- The *parallelogram identity on block splits*: the square spanned by the block `S` of a change
and the rest is a parallelogram. -/
@[expose] def Parallelogram (f : (ι → Option T) → ℝ) : Prop :=
  ∀ c S, f c + f (revOn rev S c) = 2 * (f (restr S c) + f (restr Sᶜ c))

/-- The cross term of the coordinates `i` and `j`. -/
@[expose] def cross (f : (ι → Option T) → ℝ) (c : ι → Option T) (i j : ι) : ℝ :=
  f (restr {i, j} c) - f (restr {i} c) - f (restr {j} c)

/-- The quadratic form of the one- and two-coordinate values:
`∑ᵢ f(cᵢ) + ½ ∑_{i ≠ j} (f(cᵢ, cⱼ) - f(cᵢ) - f(cⱼ))`. -/
@[expose] noncomputable def gram (f : (ι → Option T) → ℝ) (c : ι → Option T) : ℝ :=
  ∑ i, f (restr {i} c) + (∑ i, ∑ j ∈ univ.erase i, cross f c i j) / 2

/-! ### Restriction and reversal -/

omit [Fintype ι] in
private theorem restr_restr (S S' : Finset ι) (c : ι → Option T) :
    restr S (restr S' c) = restr (S ∩ S') c := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [restr, h, h']

omit [Fintype ι] in
private theorem restr_revOn (S S' : Finset ι) (c : ι → Option T) :
    restr S (revOn rev S' c) = revOn rev S' (restr S c) := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [restr, revOn, h, h']

omit [Fintype ι] in
private theorem revOn_revOn (S S' : Finset ι) (c : ι → Option T) (hd : Disjoint S S') :
    revOn rev S (revOn rev S' c) = revOn rev (S ∪ S') c := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S'
  · exact absurd h' (Finset.disjoint_left.1 hd h)
  all_goals simp [revOn, h, h']

private theorem restr_univ (c : ι → Option T) : restr univ c = c := by
  funext i
  simp [restr]

/-! ### Consequences of the parallelogram identity -/

variable {rev} {f : (ι → Option T) → ℝ}

private theorem Parallelogram.empty (hf : Parallelogram rev f)
    (c : ι → Option T) : f (restr ∅ c) = 0 := by
  have h := hf c ∅
  have e : revOn rev ∅ c = c := by
    funext i
    simp [revOn]
  rw [e, Finset.compl_empty, restr_univ] at h
  linarith

/-- Restriction commutes with block reversal and with restriction to another block. -/
private theorem Parallelogram.restrict (hf : Parallelogram rev f) (U : Finset ι) :
    Parallelogram rev (fun c => f (restr U c)) := by
  intro c S
  simpa only [restr_revOn, restr_restr, inter_comm S, inter_comm Sᶜ] using hf (restr U c) S

private theorem Parallelogram.sub {g : (ι → Option T) → ℝ}
    (hf : Parallelogram rev f) (hg : Parallelogram rev g) :
    Parallelogram rev (fun c => f c - g c) := by
  intro c S
  linarith [hf c S, hg c S]

private theorem Parallelogram.sum (s : Finset ι) (g : ι → (ι → Option T) → ℝ)
    (hg : ∀ i, Parallelogram rev (g i)) :
    Parallelogram rev (fun c => ∑ i ∈ s, g i c) := by
  intro c S
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => hg i c S

/-- Each term of the quadratic form inherits the block identity from `f`. -/
private theorem Parallelogram.gram (hf : Parallelogram rev f) :
    Parallelogram rev (gram f) := by
  have hsingle := Parallelogram.sum univ (fun i c => f (restr {i} c)) (fun i => hf.restrict {i})
  have hcross (i j : ι) : Parallelogram rev (fun c => cross f c i j) :=
    ((hf.restrict {i, j}).sub (hf.restrict {i})).sub (hf.restrict {j})
  have hpairs := Parallelogram.sum univ (fun i c => ∑ j ∈ univ.erase i, cross f c i j)
    fun i => Parallelogram.sum (univ.erase i) (fun j c => cross f c i j) (hcross i)
  intro c S
  unfold FlatGram.gram
  linarith [hsingle c S, hpairs c S]

private theorem Parallelogram.single_restr (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T) (i : ι) :
    f (restr {i} (restr S c)) = if i ∈ S then f (restr {i} c) else 0 := by
  by_cases hi : i ∈ S <;> simp [restr_restr, hi, hf.empty]

private theorem Parallelogram.cross_restr (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T) (i j : ι) :
    cross f (restr S c) i j = if i ∈ S ∧ j ∈ S then cross f c i j else 0 := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [cross, restr_restr, hi, hj, hf.empty]

private theorem Parallelogram.gram_restr (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T) :
    FlatGram.gram f (restr S c) =
      ∑ i ∈ S, f (restr {i} c) + (∑ i ∈ S, ∑ j ∈ S.erase i, cross f c i j) / 2 := by
  have hin (i : ι) : ∑ j ∈ univ.erase i, cross f (restr S c) i j =
      if i ∈ S then ∑ j ∈ S.erase i, cross f c i j else 0 := by
    simp only [hf.cross_restr]
    by_cases hi : i ∈ S
    · simp only [hi, true_and, ↓reduceIte]
      rw [← sum_filter, filter_erase, filter_mem_eq_inter, univ_inter]
    · simp [hi]
  simp only [FlatGram.gram, hf.single_restr, hin, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- A change on at most two coordinates is given by its one- and two-coordinate values. -/
private theorem eq_gram_of_card_le_two (hf : Parallelogram rev f) (S : Finset ι)
    (hS : S.card ≤ 2) (c : ι → Option T) : f (restr S c) = FlatGram.gram f (restr S c) := by
  rw [hf.gram_restr]
  interval_cases h : S.card
  · rw [card_eq_zero.1 h]
    simp [hf.empty]
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    rw [ha]
    simp
  · obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 h
    rw [hs, sum_pair hxy, sum_pair hxy, erase_insert (by simpa using hxy),
      Finset.pair_comm, erase_insert (by simpa using hxy.symm)]
    simp only [sum_singleton, cross]
    rw [Finset.pair_comm y x]
    ring

/-- **Squared lengths on a flat grid are quadratic** [OpenAI2026HamiltonianPermanent,
Equation (6.3)]: under the parallelogram identity on block splits, `f(c)` is the sum of the
one-coordinate values plus the cross terms of the pairs. -/
theorem eq_gram (hf : Parallelogram rev f) (c : ι → Option T) : f c = FlatGram.gram f c := by
  let E := fun c => f c - FlatGram.gram f c
  have hE : Parallelogram rev E := hf.sub hf.gram
  suffices ∀ S : Finset ι, ∀ c, E (restr S c) = 0 by
    simpa only [restr_univ, E, sub_eq_zero] using this univ c
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c
    by_cases hS : S.card ≤ 2
    · exact sub_eq_zero.2 (eq_gram_of_card_le_two hf S hS c)
    -- Both parts of a proper split vanish by induction, so reversing either negates the error.
    have hpart (U : Finset ι) (hu : U ⊆ S) (hne : U.Nonempty) (hcard : U.card ≤ 2)
        (d : ι → Option T) : E (revOn rev U (restr S d)) = -E (restr S d) := by
      have hU : U ⊂ S := ⟨hu, fun h => hS ((card_le_card h).trans hcard)⟩
      have h := hE (restr S d) U
      rw [restr_restr, restr_restr, inter_eq_left.2 hu, inter_comm Uᶜ, ← sdiff_eq_inter_compl,
        ih U hU d, ih _ (sdiff_ssubset hu hne) d] at h
      linarith
    -- Reversing a pair together and one at a time gives opposite signs.
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (Nat.one_lt_two.trans (lt_of_not_ge hS))
    have hpair := hpart {i, j} (by simp [insert_subset_iff, hi, hj])
      (insert_nonempty _ _) card_le_two c
    have hone (x : ι) (hx : x ∈ S) := hpart {x} (singleton_subset_iff.2 hx)
      (singleton_nonempty _) (by simp)
    have hseq := hone i hi (revOn rev {j} c)
    rw [restr_revOn, revOn_revOn rev _ _ _ (disjoint_singleton.2 hij), singleton_union,
      hone j hj] at hseq
    linarith

end Cslib.CAT0.FlatGram
