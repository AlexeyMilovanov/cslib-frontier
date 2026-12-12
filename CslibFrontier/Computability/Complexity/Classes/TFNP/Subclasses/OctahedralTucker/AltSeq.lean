/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.KneserTucker
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Rank Characterization and `{0, 1, 2}` Alternating-Ridge Cardinality Law

This module develops the pure combinatorial theory of alternating sign-magnitude sequences
(`Cslib.Combinatorics.IsAltSeq`) used to prove that the octahedral Tucker flag graph has maximum
degree `≤ 2` and odd-degree vertices only at the canonical root and complementary simplices.

## Main definitions

* `Cslib.Complexity.OctahedralTucker.altSign`: expected sign bit at rank `r` in an alternating
  sequence starting with sign `startPos`.

## Main results

* `Cslib.Complexity.OctahedralTucker.isAltSeq_iff_rank`: characterization of `IsAltSeq` via pairwise
  distinct magnitudes and sign matching `altSign` at each element's magnitude rank (enabling
  polynomial-time decidability without searching over permutations).
* `Cslib.Complexity.OctahedralTucker.card_succAbove_IsAltSeq_le_two`: a sequence of length `m + 1`
  has at most `2` deletions (`r.succAbove`) yielding a positive-start alternating sequence.
* `Cslib.Complexity.OctahedralTucker.card_succAbove_IsAltSeq_mod_two`: mod-`2` parity law relating
  the number of alternating ridges of a complementary-free sequence to whether the full sequence is
  alternating.
* `Cslib.Complexity.OctahedralTucker.not_isAltSeq_both`: a nonempty sequence cannot be alternating
  with both positive and negative starting signs.
* `Cslib.Complexity.OctahedralTucker.isAltSeq_length_le_of_natAbs_le`: length upper bound for an
  alternating sequence with bounded magnitudes.

## Implementation notes

The rank characterization replaces the existential permutation in `IsAltSeq` with a direct count of
smaller magnitudes (`Finset.card` of `{j | |g j| < |g i|}`), which matches the bit-level rank check
in `OctahedralTucker.FlagGraph`. The `≤ 2` ridge bound sorts the magnitudes into a Boolean sign
pattern `b` and observes that any valid deletion index must lie in the pair `{m, m - 1}` around the
first mismatch `m` against `altSign true`.

## References

* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
-/

public section

namespace Cslib.Complexity.OctahedralTucker

open Cslib.Combinatorics

section AltSign

/-- Expected sign bit (`true` for positive, `false` for negative) at `0`-based magnitude rank `r`
in an alternating sequence starting with `startPos`. -/
@[expose] def altSign (startPos : Bool) (r : ℕ) : Bool :=
  if r % 2 = 0 then startPos else !startPos

private theorem altSign_succ (startPos : Bool) (r : ℕ) :
    altSign startPos (r + 1) = !(altSign startPos r) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [Nat.add_mod, h]

end AltSign

section RankAndCardinality

variable {k m : ℕ}

private lemma card_filter_lt_of_orderIso {f : Fin k → ℕ} (e : Fin k ≃ Fin k)
    (he : ∀ a b : Fin k, a < b → f (e a) < f (e b)) (a : Fin k) :
    (Finset.univ.filter fun j : Fin k => f j < f (e a)).card = a.val := by
  trans (Finset.Iio a).card
  · refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with h | h
      · have heq : e a = j := by rw [Fin.ext h, e.apply_symm_apply]
        rw [heq] at hj
        exact Nat.lt_irrefl _ hj
      · have hlt := he a (e.symm j) h
        rw [e.apply_symm_apply] at hlt
        exact Nat.lt_asymm hj hlt
    · intro j₁ _ j₂ _ h
      exact e.symm.injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hb ⊢
      exact ⟨e b, he b a hb, e.symm_apply_apply b⟩
  · exact Fin.card_Iio a

/-- Rank characterization of `IsAltSeq`: a zero-free sequence `g` is alternating iff its magnitudes
are pairwise distinct and each entry's sign matches `altSign startPos` at its magnitude rank. -/
theorem isAltSeq_iff_rank (startPos : Bool) {g : Fin k → ℤ} (hg : ∀ i, g i ≠ 0) :
    IsAltSeq startPos g ↔
      (∀ i j : Fin k, i ≠ j → (g i).natAbs ≠ (g j).natAbs) ∧
      ∀ i : Fin k, decide (0 < g i) =
        altSign startPos
          (Finset.univ.filter fun j : Fin k => (g j).natAbs < (g i).natAbs).card := by
  rw [isAltSeq_iff]
  constructor
  · rintro ⟨_, e, hmono, hsgn⟩
    have hinj_ne : ∀ i j : Fin k, i ≠ j → (g i).natAbs ≠ (g j).natAbs := by
      intro i j hij heq
      have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · have hlt := hmono _ _ h
        simp only [e.apply_symm_apply] at hlt
        exact Nat.ne_of_lt hlt heq
      · have hlt := hmono _ _ h
        simp only [e.apply_symm_apply] at hlt
        exact Nat.ne_of_lt hlt heq.symm
    refine ⟨hinj_ne, fun i => ?_⟩
    have hcard := card_filter_lt_of_orderIso (f := fun j => (g j).natAbs) e hmono (e.symm i)
    simp only [e.apply_symm_apply] at hcard
    rw [hcard]
    simpa [altSign] using hsgn (e.symm i)
  · rintro ⟨hinj_ne, hrank⟩
    have hinj : Function.Injective (fun j : Fin k => (g j).natAbs) := fun a b hab =>
      by_contra fun hne => hinj_ne a b hne hab
    let e : Fin k ≃ Fin k := Tuple.sort fun j => (g j).natAbs
    have he : ∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs :=
      (Tuple.monotone_sort fun j => (g j).natAbs).strictMono_of_injective (hinj.comp e.injective)
    refine ⟨hg, e, he, fun a => ?_⟩
    have hcard := card_filter_lt_of_orderIso (f := fun j => (g j).natAbs) e he a
    have hr := hrank (e a)
    rw [hcard] at hr
    simpa [altSign] using hr

private lemma exists_pair_superset_succAbove_altSign (b : Fin (k + 1) → Bool)
    (hne : (Finset.univ.filter fun t : Fin (k + 1) => b t ≠ altSign true t.val).Nonempty) :
    ∃ a c : Fin (k + 1),
      (Finset.univ.filter fun t : Fin (k + 1) =>
        ∀ j : Fin k, b (t.succAbove j) = altSign true j.val) ⊆ {a, c} := by
  let mism := Finset.univ.filter fun t : Fin (k + 1) => b t ≠ altSign true t.val
  let m₀ := mism.min' hne
  let mPred : Fin (k + 1) := ⟨m₀.val - 1, by omega⟩
  refine ⟨m₀, mPred, fun t ht => ?_⟩
  have hm_ne : b m₀ ≠ altSign true m₀.val := (Finset.mem_filter.1 (Finset.min'_mem mism hne)).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at ht ⊢
  by_contra hnot
  push Not at hnot
  rcases lt_or_gt_of_ne hnot.1 with htm | hmt
  · -- Deleting before `m₀ - 1` shifts the matching entry `t + 1 < m₀` onto parity `t`.
    have ht1 : t.val + 1 < m₀.val := by
      have hne2 : t.val ≠ mPred.val := fun heq => hnot.2 (Fin.ext heq)
      have hm_eq : mPred.val = m₀.val - 1 := rfl
      omega
    have hsucc : t.succAbove ⟨t.val, by omega⟩ = ⟨t.val + 1, by omega⟩ := by
      rw [Fin.succAbove]
      split_ifs with h
      · exact absurd h (Nat.lt_irrefl _)
      · rfl
    have heq1 := ht ⟨t.val, by omega⟩
    rw [hsucc] at heq1
    have hnot_mem : (⟨t.val + 1, by omega⟩ : Fin (k + 1)) ∉ mism := by
      intro h
      have hle := Finset.min'_le mism _ h
      change m₀.val ≤ t.val + 1 at hle
      omega
    have hb_succ : b ⟨t.val + 1, by omega⟩ = altSign true (t.val + 1) := by
      by_contra hne_b
      exact hnot_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne_b⟩)
    rw [hb_succ, altSign_succ] at heq1
    cases altSign true t.val <;> simp at heq1
  · -- Deleting after `m₀` preserves index `m₀` and its mismatch against `altSign true m₀`.
    have hmk : m₀.val < k := lt_of_lt_of_le hmt (Nat.le_of_lt_succ t.isLt)
    have hsucc : t.succAbove ⟨m₀.val, hmk⟩ = m₀ := by
      rw [Fin.succAbove]
      split_ifs with h
      · exact Fin.ext rfl
      · exact absurd hmt h
    have heq1 := ht ⟨m₀.val, hmk⟩
    rw [hsucc] at heq1
    exact hm_ne heq1

private lemma succAbove_altSign_eq_last_of_all (b : Fin (k + 1) → Bool)
    (hall : ∀ t : Fin (k + 1), b t = altSign true t.val) :
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val) = {Fin.last k} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro ht
    by_contra hne
    have hlt : t.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (Fin.val_ne_of_ne hne)
    have hsucc : t.succAbove ⟨t.val, hlt⟩ = ⟨t.val + 1, by omega⟩ := by
      rw [Fin.succAbove]
      split_ifs with h
      · exact absurd h (Nat.lt_irrefl _)
      · rfl
    have heq1 := ht ⟨t.val, hlt⟩
    rw [hsucc, hall ⟨t.val + 1, by omega⟩, altSign_succ] at heq1
    cases altSign true t.val <;> simp at heq1
  · rintro rfl j
    rw [Fin.succAbove_last, hall j.castSucc]
    rfl

private lemma card_succAbove_altBool_le_two (b : Fin (k + 1) → Bool) :
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val).card ≤ 2 := by
  classical
  let mism : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun t => b t ≠ altSign true t.val
  by_cases hemp : mism = ∅
  · have hall : ∀ t : Fin (k + 1), b t = altSign true t.val := by
      intro t
      by_contra hne
      have hmem : t ∈ mism := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    rw [succAbove_altSign_eq_last_of_all b hall, Finset.card_singleton]
    omega
  · obtain ⟨a, c, hsub⟩ :=
      exists_pair_superset_succAbove_altSign b (Finset.ne_empty_iff_nonempty.1 hemp)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma card_filter_natAbs_lt_succAbove {g : Fin (m + 1) → ℤ}
    {e : Fin (m + 1) ≃ Fin (m + 1)}
    (he : StrictMono fun a : Fin (m + 1) => (g (e a)).natAbs)
    (r : Fin (m + 1)) (q j : Fin m)
    (hq : r.succAbove q = e ((e.symm r).succAbove j)) :
    (Finset.univ.filter fun q' : Fin m =>
      (g (r.succAbove q')).natAbs < (g (r.succAbove q)).natAbs).card = j.val := by
  classical
  set t := e.symm r
  have hne_t (q' : Fin m) : e.symm (r.succAbove q') ≠ t :=
    fun heq => r.succAbove_ne q' (e.symm.injective heq)
  let f : Fin m → Fin m := fun q' => (Fin.exists_succAbove_eq (hne_t q')).choose
  have hf_spec (q' : Fin m) : t.succAbove (f q') = e.symm (r.succAbove q') :=
    (Fin.exists_succAbove_eq (hne_t q')).choose_spec
  rw [hq]
  trans (Finset.Iio j).card
  · refine Finset.card_bij (fun q' _ => f q') ?_ ?_ ?_
    · intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hq' ⊢
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hEq | hlt
      · have hspec := hf_spec q'
        rw [← Fin.ext hEq] at hspec
        have hreq : r.succAbove q' = e (t.succAbove j) := by rw [hspec, e.apply_symm_apply]
        rw [hreq] at hq'
        exact Nat.lt_irrefl _ hq'
      · have hmono := he (Fin.strictMono_succAbove t hlt)
        dsimp only at hmono
        rw [hf_spec q', e.apply_symm_apply] at hmono
        exact Nat.lt_asymm hq' hmono
    · intro q₁ _ q₂ _ heq
      have : t.succAbove (f q₁) = t.succAbove (f q₂) := congrArg t.succAbove heq
      rw [hf_spec q₁, hf_spec q₂] at this
      exact Fin.succAbove_right_injective (e.symm.injective this)
    · intro j' hj'
      simp only [Finset.mem_Iio] at hj'
      have hne_r : e (t.succAbove j') ≠ r := fun heq =>
        t.succAbove_ne j' (by rw [← e.symm_apply_apply (t.succAbove j'), heq])
      obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hne_r
      refine ⟨q', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq']
        exact he (Fin.strictMono_succAbove t hj')
      · have hj'_eq := hf_spec q'
        rw [hq', e.symm_apply_apply] at hj'_eq
        exact Fin.succAbove_right_injective hj'_eq
  · exact Fin.card_Iio j

private lemma strictMono_sort_natAbs {g : Fin k → ℤ}
    (hinj : Function.Injective (fun i : Fin k => (g i).natAbs)) :
    StrictMono fun a : Fin k => (g (Tuple.sort (fun i => (g i).natAbs) a)).natAbs :=
  (Tuple.monotone_sort fun i => (g i).natAbs).strictMono_of_injective
    (hinj.comp (Tuple.sort fun i => (g i).natAbs).injective)

/-- At most two single-entry deletions from `g : Fin (m + 1) → ℤ` can yield a positive-start
alternating sequence. -/
theorem card_succAbove_IsAltSeq_le_two (g : Fin (m + 1) → ℤ)
    [DecidablePred fun r : Fin (m + 1) => IsAltSeq true (g ∘ r.succAbove)] :
    (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (g ∘ r.succAbove)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (g ∘ r.succAbove)
  change S.card ≤ 2
  -- Phase 1: if `g` vanishes at some index `r₀`, only deleting `r₀` can leave a zero-free ridge.
  by_cases hg : ∀ r : Fin (m + 1), g r ≠ 0
  swap
  · push Not at hg
    obtain ⟨r₀, hr₀⟩ := hg
    have hsub : S ⊆ {r₀} := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_singleton]
      by_contra hne
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have hnz := ((isAltSeq_iff true _).1 hr).1 q
      simp only [Function.comp_apply, hq, hr₀] at hnz
      exact hnz rfl
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Phase 2: if `S` had `≥ 3` ridges, every pair `(i, j)` would avoid some ridge, forcing injective
  -- magnitudes.
  by_contra hgt
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.1 (Nat.lt_of_not_ge hgt)
  have hinj : Function.Injective (fun i : Fin (m + 1) => (g i).natAbs) := by
    intro i j hij
    by_contra hne
    obtain ⟨r, hrS, hri, hrj⟩ : ∃ r ∈ S, r ≠ i ∧ r ≠ j := by
      by_cases h1 : r₁ ≠ i ∧ r₁ ≠ j
      · exact ⟨r₁, hr₁, h1⟩
      · by_cases h2 : r₂ ≠ i ∧ r₂ ≠ j
        · exact ⟨r₂, hr₂, h2⟩
        · refine ⟨r₃, hr₃, ?_⟩
          by_contra h3'
          omega
    have halt := (Finset.mem_filter.1 hrS).2
    rcases Fin.exists_succAbove_eq hri.symm with ⟨i', hi'⟩
    rcases Fin.exists_succAbove_eq hrj.symm with ⟨j', hj'⟩
    have hne' : i' ≠ j' := fun heq => hne (by rw [← hi', ← hj', heq])
    have halt' := (isAltSeq_iff_rank true fun q => hg (r.succAbove q)).1 halt
    have := halt'.1 i' j' hne'
    simp only [hi', hj'] at this
    exact this hij
  -- Phase 3: transport `S` through the magnitude-sorting permutation to the Boolean bound.
  let e : Fin (m + 1) ≃ Fin (m + 1) := Tuple.sort fun j => (g j).natAbs
  have he := strictMono_sort_natAbs hinj
  let b : Fin (m + 1) → Bool := fun t => decide (0 < g (e t))
  let T := Finset.univ.filter fun t : Fin (m + 1) =>
    ∀ j : Fin m, b (t.succAbove j) = altSign true j.val
  have hS_le : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun r => e.symm r) ?_ fun _ _ _ _ h => e.symm.injective h
    intro r hr
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have halt := ((isAltSeq_iff_rank true fun q => hg (r.succAbove q)).1 hr).2
    intro j
    set t := e.symm r
    have hne_rt : e (t.succAbove j) ≠ r := fun heq =>
      t.succAbove_ne j (by rw [← e.symm_apply_apply (t.succAbove j), heq])
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne_rt
    have hrank := halt q
    rw [card_filter_natAbs_lt_succAbove he r q j hq] at hrank
    simpa [b, hq] using hrank
  exact hgt (hS_le.trans (card_succAbove_altBool_le_two b))

/-- Parity law for alternating ridges of a complementary-free sequence `f : Fin (m + 1) → ℤ`. -/
theorem card_succAbove_IsAltSeq_mod_two (f : Fin (m + 1) → ℤ)
    (hnocomp : ∀ i j, f i + f j ≠ 0)
    [DecidablePred fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)]
    [Decidable (IsAltSeq true f)] [Decidable (IsAltSeq false f)] :
    (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)).card % 2 =
      ((if IsAltSeq true f then 1 else 0) + (if IsAltSeq false f then 1 else 0)) % 2 := by
  classical
  rw [← ZMod.natCast_eq_natCast_iff', Finset.card_filter, Nat.cast_sum, Nat.cast_add]
  simp only [apply_ite (Nat.cast : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero]
  convert sum_succAbove_IsAltSeq f hnocomp

/-- A nonempty sequence cannot be alternating with both positive and negative starting signs. -/
theorem not_isAltSeq_both {g : Fin (m + 1) → ℤ}
    (hp : IsAltSeq true g) (hn : IsAltSeq false g) : False := by
  rw [isAltSeq_iff] at hp hn
  obtain ⟨_, e₁, he₁, hs₁⟩ := hp
  obtain ⟨_, e₂, he₂, hs₂⟩ := hn
  have hlt {p q : Equiv.Perm (Fin (m + 1))} (hp' : StrictMono fun i => (g (p i)).natAbs)
      (hne : p 0 ≠ q 0) : (g (p 0)).natAbs < (g (q 0)).natAbs := by
    have hpos : (0 : Fin (m + 1)) < p.symm (q 0) :=
      Fin.pos_of_ne_zero fun h => hne (by
        have he := congrArg p h
        rw [p.apply_symm_apply] at he
        exact he.symm)
    simpa using hp' hpos
  have he0 : e₁ 0 = e₂ 0 := by
    by_contra hne
    have h12 := hlt he₁ hne
    have h21 := hlt he₂ (Ne.symm hne)
    omega
  have h1 := hs₁ 0
  have h2 := hs₂ 0
  rw [← he0] at h2
  simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte] at h1 h2
  cases h1.symm.trans h2

/-- When a nonempty sequence is alternating in at least one orientation, exactly one of the two
orientations holds. -/
theorem altSeq_indicator_sum_eq_one {g : Fin (m + 1) → ℤ}
    [Decidable (IsAltSeq true g)] [Decidable (IsAltSeq false g)]
    (h : IsAltSeq true g ∨ IsAltSeq false g) :
    (if IsAltSeq true g then 1 else 0) + (if IsAltSeq false g then 1 else 0) = 1 := by
  rcases h with hp | hn
  · have hnf : ¬ IsAltSeq false g := fun hn => not_isAltSeq_both hp hn
    simp [hp, hnf]
  · have hnp : ¬ IsAltSeq true g := fun hp => not_isAltSeq_both hp hn
    simp [hnp, hn]

/-- An alternating sequence of length `m + 1` with magnitudes bounded by `B` satisfies
`m + 1 ≤ B`. -/
theorem isAltSeq_length_le_of_natAbs_le {sPos : Bool} {g : Fin (m + 1) → ℤ} {B : ℕ}
    (h : IsAltSeq sPos g) (hB : ∀ r : Fin (m + 1), (g r).natAbs ≤ B) : m + 1 ≤ B := by
  rw [isAltSeq_iff] at h
  obtain ⟨hg, e, he, _⟩ := h
  have hbound : ∀ i : Fin (m + 1), i.val + 1 ≤ (g (e i)).natAbs := by
    intro i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | ind r ih =>
      rcases r with _ | r'
      · exact Nat.succ_le_of_lt (Int.natAbs_pos.2 (hg (e i)))
      · have hr'_lt : r' < m + 1 := by omega
        have hprev := ih r' (by omega) ⟨r', hr'_lt⟩ rfl
        have hlt_i : (⟨r', hr'_lt⟩ : Fin (m + 1)) < i := by simp [Fin.lt_def, hi]
        have hinc := he ⟨r', hr'_lt⟩ i hlt_i
        omega
  exact (hbound (Fin.last m)).trans (hB (e (Fin.last m)))

end RankAndCardinality

end Cslib.Complexity.OctahedralTucker
