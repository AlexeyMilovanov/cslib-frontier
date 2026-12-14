/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.StarFree
public import Mathlib.Computability.MyhillNerode
import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Scattered subwords, shuffle, and scattered-subword residuals

Formalizes the scattered-subword and scattered-residual material of Mateescu and Salomaa,
*Handbook of Formal Languages*, Volume 1, Chapter 1, §§2.4–2.5 [MateescuSalomaa1997Intro], together
with the underlying theorems of Higman [Higman1952], Haines [Haines1969], and Mateescu
[Mateescu1994].

A word `u : List α` is a *scattered subword* (subsequence) of `v` when `u <+ v` (`List.Sublist`).
Two words `u` and `v` *shuffle* into `w` (`IsShuffle u v w`) when `w` interleaves the letters of
`u` and `v` while preserving their internal order; `v <+ w` holds exactly when some `u` shuffles
with `v` into `w`.

## Main definitions

* `Cslib.Language.IsShuffle`: ternary interleaving relation on words.
* `Cslib.Language.shuffle`: shuffle product of two languages.
* `Cslib.Language.subwordUp`, `Cslib.Language.subwordDown`: upward and downward closures of a
  language under the scattered-subword order `List.Sublist`. Words avoiding a language `L` as
  scattered subwords form `(subwordUp L)ᶜ`.
* `Cslib.Language.scatteredResidual`: scattered deletion `L →_s v = {w | ∃ u ∈ L, IsShuffle w v u}`
  of a word `v` from a language `L`.
* `Cslib.Language.scatteredQuotient`: language-level scattered deletion
  `L₁ →_s L₂ = {w | ∃ v ∈ L₂, ∃ u ∈ L₁, IsShuffle w v u}`.
* `Cslib.Language.IsCommutative`: closure of a language under letter permutations (`List.Perm`).

## Main results

* `Cslib.Language.IsRegular.shuffle`: regular languages are closed under shuffle over any alphabet.
* `Cslib.Language.finite_sublist_minimal`, `Cslib.Language.exists_minimal_sublist_of_mem`:
  Higman's finite minimal basis theorem for `List.Sublist` over a finite alphabet [Higman1952].
* `Cslib.Language.isStarFree_setOf_sublist`: for any word `u` over any alphabet, `{w | u <+ w}`
  is star-free (hence regular).
* `Cslib.Language.isStarFree_subwordUp`, `Cslib.Language.isStarFree_subwordDown`:
  **Higman–Haines theorem** [Haines1969; MateescuSalomaa1997Intro, §2.4] — over a finite alphabet,
  the upward closure, scattered-subword avoidance complement `(subwordUp L)ᶜ`, and downward closure
  of *every* language `L` are star-free (hence regular via `IsStarFree.isRegular`).
* `Cslib.Language.not_isRegular_subwordUp_dup`: finiteness of the alphabet is essential — over any
  infinite alphabet, `{w | ∃ a, [a, a] <+ w}` is not regular.
* `Cslib.Language.IsRegular.scatteredQuotient`, `Cslib.Language.IsRegular.scatteredResidual`:
  regular languages are closed under scattered quotient by regular languages and scattered
  residuals by words, over any alphabet.
* `Cslib.Language.IsCommutative.scatteredResidual_eq_leftQuotient`,
  `Cslib.Language.IsCommutative.isRegular_iff_finite_range_scatteredResidual`: **Mateescu's
  characterization** [Mateescu1994; MateescuSalomaa1997Intro, §2.5] — a commutative language is
  regular if and only if it has finitely many scattered residuals.
* `Cslib.Language.exists_isRegular_infinite_range_scatteredResidual`,
  `Cslib.Language.exists_not_isRegular_finite_range_scatteredResidual`: without commutativity,
  both directions fail (`(ab)*` is regular with infinitely many scattered residuals, while
  `{aⁿbⁿ | n ≥ 1}ᶜ` is non-regular with at most three scattered residuals).

## References

* [G. Higman, *Ordering by Divisibility in Abstract Algebras*][Higman1952]
* [L. H. Haines, *On Free Monoids Partially Ordered by Embedding*][Haines1969]
* [A. Mateescu, *Scattered Deletion and Commutativity*][Mateescu1994]
* [A. Mateescu and A. Salomaa, *Formal Languages: an Introduction and a
  Synopsis*][MateescuSalomaa1997Intro]
-/

public section

namespace Cslib.Language

open Automata Acceptor
open scoped Computability List

variable {α : Type*}

/-! ### Shuffle of words and languages -/

/-- `IsShuffle u v w` means `w` is an interleaving (shuffle) of `u` and `v`. -/
inductive IsShuffle : List α → List α → List α → Prop
  /-- The empty words shuffle to the empty word. -/
  | nil : IsShuffle [] [] []
  /-- Take the next letter from the left word. -/
  | cons_left (a : α) {u v w : List α} : IsShuffle u v w → IsShuffle (a :: u) v (a :: w)
  /-- Take the next letter from the right word. -/
  | cons_right (b : α) {u v w : List α} : IsShuffle u v w → IsShuffle u (b :: v) (b :: w)

namespace IsShuffle

/-- Shuffling is symmetric in its two inputs. -/
theorem symm {u v w : List α} (h : IsShuffle u v w) : IsShuffle v u w := by
  induction h with
  | nil => exact .nil
  | cons_left a _ ih => exact .cons_right a ih
  | cons_right b _ ih => exact .cons_left b ih

/-- Shuffling with `[]` on the left yields the right word unchanged. -/
theorem nil_left (v : List α) : IsShuffle [] v v := by
  induction v with
  | nil => exact .nil
  | cons b v ih => exact .cons_right b ih

/-- Shuffling with `[]` on the right yields the left word unchanged. -/
theorem nil_right (u : List α) : IsShuffle u [] u :=
  (nil_left u).symm

/-- Concatenation `u ++ v` is a shuffle of `u` and `v`. -/
theorem append_left (u v : List α) : IsShuffle u v (u ++ v) := by
  induction u with
  | nil => exact nil_left v
  | cons a u ih => exact .cons_left a ih

/-- Reversed concatenation `v ++ u` is a shuffle of `u` and `v`. -/
theorem append_right (u v : List α) : IsShuffle u v (v ++ u) :=
  (append_left v u).symm

/-- A shuffle has length equal to the sum of the input lengths. -/
theorem length_eq {u v w : List α} (h : IsShuffle u v w) : w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | cons_left _ _ ih => simp only [List.length_cons]; omega
  | cons_right _ _ ih => simp only [List.length_cons]; omega

/-- Every shuffle of `u` and `v` is a permutation of `u ++ v`. -/
theorem perm {u v w : List α} (h : IsShuffle u v w) : w.Perm (u ++ v) := by
  induction h with
  | nil => exact .nil
  | cons_left a _ ih => exact ih.cons a
  | cons_right b _ ih => exact (ih.cons b).trans List.perm_middle.symm

/-- The left input of a shuffle is a scattered subword of the output. -/
theorem sublist_left {u v w : List α} (h : IsShuffle u v w) : u <+ w := by
  induction h with
  | nil => exact .slnil
  | cons_left a _ ih => exact ih.cons_cons a
  | cons_right b _ ih => exact ih.cons b

/-- The right input of a shuffle is a scattered subword of the output. -/
theorem sublist_right {u v w : List α} (h : IsShuffle u v w) : v <+ w :=
  h.symm.sublist_left

end IsShuffle

/-- Symmetry equivalence for `IsShuffle`. -/
theorem isShuffle_comm {u v w : List α} : IsShuffle u v w ↔ IsShuffle v u w :=
  ⟨IsShuffle.symm, IsShuffle.symm⟩

/-- Shuffling `[]` with `v` produces only `v`. -/
@[simp] theorem isShuffle_nil_left {v w : List α} : IsShuffle [] v w ↔ v = w := by
  refine ⟨fun h => ?_, fun h => h ▸ IsShuffle.nil_left v⟩
  generalize hu : ([] : List α) = u at h
  induction h with
  | nil => rfl
  | cons_left _ _ _ => cases hu
  | cons_right b _ ih => rw [ih hu]

/-- Shuffling `u` with `[]` produces only `u`. -/
@[simp] theorem isShuffle_nil_right {u w : List α} : IsShuffle u [] w ↔ u = w :=
  isShuffle_comm.trans isShuffle_nil_left

/-- A word `v` is a scattered subword of `w` if and only if some residual word `u` shuffles with
`v` into `w`. -/
theorem sublist_iff_exists_isShuffle {v w : List α} : v <+ w ↔ ∃ u, IsShuffle u v w := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.sublist_right⟩
  induction h with
  | slnil => exact ⟨[], .nil⟩
  | cons a _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨a :: u, .cons_left a hu⟩
  | cons_cons a _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u, .cons_right a hu⟩

private theorem isShuffle_assoc_mp {u v w z : List α}
    (h : ∃ x, IsShuffle u v x ∧ IsShuffle x w z) :
    ∃ y, IsShuffle v w y ∧ IsShuffle u y z := by
  obtain ⟨x, huv, hxw⟩ := h
  induction hxw generalizing u v with
  | nil =>
    have hlen := huv.length_eq
    simp only [List.length_nil] at hlen
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], .nil, .nil⟩
  | cons_left a _ ih =>
    cases huv with
    | cons_left _ huv' =>
      obtain ⟨y, hvw, huy⟩ := ih huv'
      exact ⟨y, hvw, .cons_left a huy⟩
    | cons_right _ huv' =>
      obtain ⟨y, hvw, huy⟩ := ih huv'
      exact ⟨a :: y, .cons_left a hvw, .cons_right a huy⟩
  | cons_right b _ ih =>
    obtain ⟨y, hvw, huy⟩ := ih huv
    exact ⟨b :: y, .cons_right b hvw, .cons_right b huy⟩

/-- Associativity of word shuffling. -/
theorem isShuffle_assoc {u v w z : List α} :
    (∃ x, IsShuffle u v x ∧ IsShuffle x w z) ↔ ∃ y, IsShuffle v w y ∧ IsShuffle u y z := by
  refine ⟨isShuffle_assoc_mp, fun ⟨y, hvw, huy⟩ => ?_⟩
  obtain ⟨x, hvu, hxw⟩ := isShuffle_assoc_mp ⟨y, hvw.symm, huy.symm⟩
  exact ⟨x, hvu.symm, hxw.symm⟩

/-- The shuffle product of two languages: all interleavings of a word from `L₁` and a word from
`L₂`. -/
@[expose] def shuffle (L₁ L₂ : _root_.Language α) : _root_.Language α :=
  {w | ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle u v w}

@[simp] theorem mem_shuffle {L₁ L₂ : _root_.Language α} {w : List α} :
    w ∈ shuffle L₁ L₂ ↔ ∃ u ∈ L₁, ∃ v ∈ L₂, IsShuffle u v w := Iff.rfl

/-- Language shuffle is commutative. -/
theorem shuffle_comm (L₁ L₂ : _root_.Language α) : shuffle L₁ L₂ = shuffle L₂ L₁ := by
  ext w
  exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.symm⟩,
    fun ⟨v, hv, u, hu, h⟩ => ⟨u, hu, v, hv, h.symm⟩⟩

/-- Language shuffle is associative. -/
theorem shuffle_assoc (L₁ L₂ L₃ : _root_.Language α) :
    shuffle (shuffle L₁ L₂) L₃ = shuffle L₁ (shuffle L₂ L₃) := by
  ext z
  simp only [mem_shuffle]
  constructor
  · rintro ⟨x, ⟨u, hu, v, hv, huv⟩, w, hw, hxw⟩
    obtain ⟨y, hvw, huy⟩ := isShuffle_assoc.mp ⟨x, huv, hxw⟩
    exact ⟨u, hu, y, ⟨v, hv, w, hw, hvw⟩, huy⟩
  · rintro ⟨u, hu, y, ⟨v, hv, w, hw, hvw⟩, huy⟩
    obtain ⟨x, huv, hxw⟩ := isShuffle_assoc.mpr ⟨y, hvw, huy⟩
    exact ⟨x, ⟨u, hu, v, hv, huv⟩, w, hw, hxw⟩

@[simp] theorem shuffle_zero (L : _root_.Language α) : shuffle L 0 = 0 := by
  ext w; simp

@[simp] theorem zero_shuffle (L : _root_.Language α) : shuffle 0 L = 0 := by
  rw [shuffle_comm, shuffle_zero]

@[simp] theorem shuffle_one (L : _root_.Language α) : shuffle L 1 = L := by
  ext w
  simp only [mem_shuffle, _root_.Language.mem_one]
  exact ⟨fun ⟨u, hu, _, rfl, h⟩ => isShuffle_nil_right.mp h ▸ hu,
    fun hw => ⟨w, hw, [], rfl, IsShuffle.nil_right w⟩⟩

@[simp] theorem one_shuffle (L : _root_.Language α) : shuffle 1 L = L := by
  rw [shuffle_comm, shuffle_one]

private def shuffleNFA {S₁ S₂ : Type*} (M₁ : NA.FinAcc S₁ α) (M₂ : NA.FinAcc S₂ α) :
    NA.FinAcc (S₁ × S₂) α where
  Tr p a q := (M₁.Tr p.1 a q.1 ∧ q.2 = p.2) ∨ (M₂.Tr p.2 a q.2 ∧ q.1 = p.1)
  start := M₁.start ×ˢ M₂.start
  accept := M₁.accept ×ˢ M₂.accept

private theorem shuffleNFA_mTr {S₁ S₂ : Type*} (M₁ : NA.FinAcc S₁ α) (M₂ : NA.FinAcc S₂ α)
    {p q : S₁ × S₂} {w : List α} :
    (shuffleNFA M₁ M₂).MTr p w q ↔
      ∃ u v, IsShuffle u v w ∧ M₁.MTr p.1 u q.1 ∧ M₂.MTr p.2 v q.2 := by
  induction w generalizing p with
  | nil =>
    constructor
    · intro h
      obtain rfl := LTS.MTr.nil_eq _ h
      exact ⟨[], [], .nil, .refl, .refl⟩
    · rintro ⟨u, v, h, h₁, h₂⟩
      have hlen := h.length_eq
      simp only [List.length_nil] at hlen
      obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hpq : p = q := Prod.ext (LTS.MTr.nil_eq _ h₁) (LTS.MTr.nil_eq _ h₂)
      exact hpq ▸ .refl
  | cons a w ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨⟨r₁, r₂⟩, (⟨h1, rfl⟩ | ⟨h2, rfl⟩), hrest⟩
      · obtain ⟨u, v, huv, hu, hv⟩ := ih.mp hrest
        exact ⟨a :: u, v, .cons_left a huv, LTS.MTr.stepL h1 hu, hv⟩
      · obtain ⟨u, v, huv, hu, hv⟩ := ih.mp hrest
        exact ⟨u, a :: v, .cons_right a huv, hu, LTS.MTr.stepL h2 hv⟩
    · rintro ⟨u, v, huv, hu, hv⟩
      cases huv with
      | cons_left _ huv' =>
        obtain ⟨r₁, hr₁, hrest₁⟩ := LTS.MTr.cons_iff.mp hu
        exact ⟨(r₁, p.2), Or.inl ⟨hr₁, rfl⟩, ih.mpr ⟨_, _, huv', hrest₁, hv⟩⟩
      | cons_right _ huv' =>
        obtain ⟨r₂, hr₂, hrest₂⟩ := LTS.MTr.cons_iff.mp hv
        exact ⟨(p.1, r₂), Or.inr ⟨hr₂, rfl⟩, ih.mpr ⟨_, _, huv', hu, hrest₂⟩⟩

/-- Regular languages are closed under the shuffle product over any alphabet. -/
theorem IsRegular.shuffle {L₁ L₂ : _root_.Language α}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (shuffle L₁ L₂).IsRegular := by
  rw [IsRegular.iff_nfa] at h₁ h₂ ⊢
  obtain ⟨S₁, _, M₁, rfl⟩ := h₁
  obtain ⟨S₂, _, M₂, rfl⟩ := h₂
  refine ⟨S₁ × S₂, inferInstance, shuffleNFA M₁ M₂, ?_⟩
  ext w
  simp only [mem_language, Accepts, mem_shuffle]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, ⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hm⟩
    obtain ⟨u, v, huv, hu, hv⟩ := (shuffleNFA_mTr M₁ M₂).mp hm
    exact ⟨u, ⟨s₁, hs₁, t₁, ht₁, hu⟩, v, ⟨s₂, hs₂, t₂, ht₂, hv⟩, huv⟩
  · rintro ⟨u, ⟨s₁, hs₁, t₁, ht₁, hu⟩, v, ⟨s₂, hs₂, t₂, ht₂, hv⟩, huv⟩
    exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, (t₁, t₂), ⟨ht₁, ht₂⟩,
      (shuffleNFA_mTr M₁ M₂).mpr ⟨u, v, huv, hu, hv⟩⟩

/-! ### Scattered subword closures and the Higman–Haines theorem (§2.4) -/

/-- The upward closure of `L` under the scattered-subword order `List.Sublist`: all words
containing some word of `L` as a scattered subword. Its complement `(subwordUp L)ᶜ` consists of
all words avoiding `L` as scattered subwords. -/
@[expose] def subwordUp (L : _root_.Language α) : _root_.Language α :=
  {w | ∃ u ∈ L, u <+ w}

/-- The downward closure of `L` under the scattered-subword order `List.Sublist`: all scattered
subwords of words in `L`. -/
@[expose] def subwordDown (L : _root_.Language α) : _root_.Language α :=
  {u | ∃ w ∈ L, u <+ w}

@[simp] theorem mem_subwordUp {L : _root_.Language α} {w : List α} :
    w ∈ subwordUp L ↔ ∃ u ∈ L, u <+ w := Iff.rfl

@[simp] theorem mem_subwordDown {L : _root_.Language α} {u : List α} :
    u ∈ subwordDown L ↔ ∃ w ∈ L, u <+ w := Iff.rfl

/-- Upward closure under scattered subwords is shuffling with `⊤`. -/
theorem subwordUp_eq_shuffle_top (L : _root_.Language α) : subwordUp L = shuffle L ⊤ := by
  ext w
  simp only [mem_subwordUp, mem_shuffle]
  exact exists_congr fun u => and_congr_right fun _ =>
    sublist_iff_exists_isShuffle.trans (exists_congr fun v =>
      (and_iff_right (show v ∈ (⊤ : _root_.Language α) from trivial)).symm.trans
        (and_congr_right fun _ => isShuffle_comm))

private theorem wellQuasiOrdered_sublist [Finite α] : WellQuasiOrdered (List.Sublist (α := α)) := by
  have hsub := (Set.partiallyWellOrderedOn_univ_iff.mpr
    (Finite.wellQuasiOrdered (α := α) Eq)).partiallyWellOrderedOn_sublistForall₂ Eq
  have huniv : {l : List α | ∀ x ∈ l, x ∈ (Set.univ : Set α)} = Set.univ := by ext; simp
  rw [huniv, Set.partiallyWellOrderedOn_univ_iff] at hsub
  intro f
  obtain ⟨m, n, hlt, hmn⟩ := hsub f
  exact ⟨m, n, hlt, by simpa [List.sublistForall₂_iff] using hmn⟩

/-- Over a finite alphabet, the `List.Sublist`-minimal elements of any language form a finite
set [Higman1952]. -/
theorem finite_sublist_minimal [Finite α] (L : _root_.Language α) :
    {u ∈ L | ∀ v ∈ L, v <+ u → v = u}.Finite :=
  IsAntichain.finite_of_wellQuasiOrdered
    (fun u hu _ hv hne huv => hne (hv.2 u hu.1 huv)) wellQuasiOrdered_sublist

/-- Every word in `L` has a `List.Sublist`-minimal scattered subword in `L`. -/
theorem exists_minimal_sublist_of_mem {L : _root_.Language α} {w : List α} (hw : w ∈ L) :
    ∃ u ∈ L, (∀ v ∈ L, v <+ u → v = u) ∧ u <+ w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hmin : ∀ v ∈ L, v <+ w → v = w
    · exact ⟨w, hw, hmin, .refl w⟩
    · push Not at hmin
      obtain ⟨v, hv, hvw, hne⟩ := hmin
      have hlt : v.length < n :=
        hlen ▸ lt_of_le_of_ne hvw.length_le fun heq => hne (hvw.eq_of_length heq)
      obtain ⟨u, hu, humin, huv⟩ := ih v.length hlt hv rfl
      exact ⟨u, hu, humin, huv.trans hvw⟩

/-- Over any alphabet (finite or infinite), the words containing a fixed word `u` as a scattered
subword form a star-free language. -/
theorem isStarFree_setOf_sublist (u : List α) : IsStarFree {w : List α | u <+ w} := by
  induction u with
  | nil =>
    have h : ({w : List α | [] <+ w} : _root_.Language α) = ⊤ := by ext w; simp
    exact h ▸ IsStarFree.top
  | cons a u ih =>
    let A : _root_.Language α := {[a]}
    let U : _root_.Language α := {w | u <+ w}
    have h : (⊤ * A) * U = {w : List α | a :: u <+ w} := by
      ext w
      constructor
      · rintro ⟨_, ⟨p, _, _, rfl, rfl⟩, q, hq, rfl⟩
        change a :: u <+ p ++ [a] ++ q
        simpa only [List.append_assoc, List.singleton_append] using
          (hq.cons_cons a).trans (List.sublist_append_right p (a :: q))
      · intro hsub
        obtain ⟨p, q, rfl, ha, hq⟩ := List.cons_sublist_iff.mp hsub
        obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha
        exact ⟨p₁ ++ [a], ⟨p₁, trivial, [a], rfl, rfl⟩, p₂ ++ q,
          hq.trans (List.sublist_append_right p₂ q), by simp⟩
    exact h ▸ (IsStarFree.top.mul (IsStarFree.char a)).mul ih

/-- **Higman–Haines theorem (upward closure)** [Haines1969; MateescuSalomaa1997Intro, §2.4]: over a
finite alphabet, the upward closure of *every* language under scattered subwords is star-free.
Consequently, the language `(subwordUp L)ᶜ` of words avoiding `L` as scattered subwords is also
star-free and regular. -/
theorem isStarFree_subwordUp [Finite α] (L : _root_.Language α) : IsStarFree (subwordUp L) := by
  let M : Set (List α) := {u ∈ L | ∀ v ∈ L, v <+ u → v = u}
  have hfin : M.Finite := finite_sublist_minimal L
  have : Finite M := hfin.to_subtype
  let f : M → _root_.Language α := fun u => {w | u.val <+ w}
  have heq : (⨆ u : M, f u) = subwordUp L := by
    refine _root_.Language.ext fun w => ?_
    rw [_root_.Language.mem_iSup, mem_subwordUp]
    constructor
    · rintro ⟨⟨u, hu, _⟩, huw⟩
      exact ⟨u, hu, huw⟩
    · rintro ⟨v, hv, hvw⟩
      obtain ⟨u, hu, humin, huv⟩ := exists_minimal_sublist_of_mem hv
      exact ⟨⟨u, hu, humin⟩, huv.trans hvw⟩
  exact heq ▸ IsStarFree.iSup fun u => isStarFree_setOf_sublist u.val

/-- **Higman–Haines theorem (downward closure)** [Haines1969; MateescuSalomaa1997Intro, §2.4]: over
a finite alphabet, the set of all scattered subwords of *every* language is star-free. -/
theorem isStarFree_subwordDown [Finite α] (L : _root_.Language α) : IsStarFree (subwordDown L) := by
  have heq : (subwordUp (subwordDown L)ᶜ)ᶜ = subwordDown L := by
    ext u
    constructor
    · intro h
      by_contra hu
      exact h ⟨u, hu, .refl u⟩
    · rintro ⟨w, hw, huw⟩ ⟨v, hv, hvu⟩
      exact hv ⟨w, hw, hvu.trans huw⟩
  exact heq ▸ (isStarFree_subwordUp (subwordDown L)ᶜ).compl

/-- Alphabet finiteness is essential in the Higman–Haines theorem: over any infinite alphabet,
the upward closure of `{[a, a] | a : α}` (words with a repeated letter) is not regular. -/
theorem not_isRegular_subwordUp_dup [Infinite α] :
    ¬ (subwordUp {w : List α | ∃ a, w = [a, a]}).IsRegular := by
  let f := Infinite.natEmbedding α
  refine IsRegular.not_of_distinguishing (fun n => [f n]) (fun n => [f n])
    (fun k => ⟨[f k, f k], ⟨f k, rfl⟩, .refl _⟩) fun k j hkj ⟨_, ⟨c, rfl⟩, hsub⟩ => ?_
  have heq : [c, c] = [f j, f k] := hsub.eq_of_length rfl
  have h1 : c = f j := (List.cons.inj heq).1
  have h2 : c = f k := (List.cons.inj (List.cons.inj heq).2).1
  exact f.injective.ne hkj.ne' (h1.symm.trans h2)

/-! ### Scattered-subword residuals and commutative regularity (§2.5) -/

/-- The scattered residual `L →_s v` of a language `L` by a word `v`: all words `w` such that
some interleaving of `w` and `v` lies in `L` [Mateescu1994; MateescuSalomaa1997Intro, §2.5]. -/
@[expose] def scatteredResidual (L : _root_.Language α) (v : List α) : _root_.Language α :=
  {w | ∃ u ∈ L, IsShuffle w v u}

/-- The scattered quotient `L₁ →_s L₂` of a language `L₁` by a language `L₂`: all words remaining
after deleting some word of `L₂` from some word of `L₁` in a scattered manner
[Mateescu1994; MateescuSalomaa1997Intro, §2.5]. -/
@[expose] def scatteredQuotient (L₁ L₂ : _root_.Language α) : _root_.Language α :=
  {w | ∃ v ∈ L₂, ∃ u ∈ L₁, IsShuffle w v u}

@[simp] theorem mem_scatteredResidual {L : _root_.Language α} {v w : List α} :
    w ∈ scatteredResidual L v ↔ ∃ u ∈ L, IsShuffle w v u := Iff.rfl

@[simp] theorem mem_scatteredQuotient {L₁ L₂ : _root_.Language α} {w : List α} :
    w ∈ scatteredQuotient L₁ L₂ ↔ ∃ v ∈ L₂, ∃ u ∈ L₁, IsShuffle w v u := Iff.rfl

@[simp] theorem scatteredResidual_nil (L : _root_.Language α) :
    scatteredResidual L [] = L := by
  ext w
  simp only [mem_scatteredResidual, isShuffle_nil_right]
  exact ⟨fun ⟨_, hu, h⟩ => h ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩

@[simp] theorem scatteredResidual_zero (v : List α) :
    scatteredResidual (0 : _root_.Language α) v = 0 := by
  ext w; simp

theorem scatteredResidual_add (L₁ L₂ : _root_.Language α) (v : List α) :
    scatteredResidual (L₁ + L₂) v = scatteredResidual L₁ v + scatteredResidual L₂ v := by
  ext w
  simp only [mem_scatteredResidual, _root_.Language.mem_add]
  exact ⟨fun ⟨u, hu, h⟩ => hu.elim (fun h₁ => Or.inl ⟨u, h₁, h⟩) (fun h₂ => Or.inr ⟨u, h₂, h⟩),
    fun h => h.elim (fun ⟨u, hu, h'⟩ => ⟨u, Or.inl hu, h'⟩)
      (fun ⟨u, hu, h'⟩ => ⟨u, Or.inr hu, h'⟩)⟩

/-- Iterated scattered residuals compose via the shuffle of the deleted words. -/
theorem scatteredResidual_scatteredResidual (L : _root_.Language α) (x y : List α) :
    scatteredResidual (scatteredResidual L x) y = scatteredQuotient L {z | IsShuffle x y z} := by
  ext w
  simp only [mem_scatteredResidual]
  constructor
  · rintro ⟨w', ⟨u, hu, hw'x⟩, hwy⟩
    obtain ⟨z, hyx, hwz⟩ := isShuffle_assoc.mp ⟨w', hwy, hw'x⟩
    exact ⟨z, hyx.symm, u, hu, hwz⟩
  · rintro ⟨z, hxy, u, hu, hwz⟩
    obtain ⟨w', hwy, hw'x⟩ := isShuffle_assoc.mpr ⟨z, hxy.symm, hwz⟩
    exact ⟨w', ⟨u, hu, hw'x⟩, hwy⟩

/-- Iterated scattered residuals commute. -/
theorem scatteredResidual_comm (L : _root_.Language α) (x y : List α) :
    scatteredResidual (scatteredResidual L x) y =
      scatteredResidual (scatteredResidual L y) x := by
  rw [scatteredResidual_scatteredResidual, scatteredResidual_scatteredResidual]
  congr 1
  ext z
  exact isShuffle_comm

/-- Scattered quotient by a singleton word is the scattered residual by that word. -/
@[simp] theorem scatteredQuotient_singleton (L : _root_.Language α) (v : List α) :
    scatteredQuotient L {v} = scatteredResidual L v := by
  ext w; simp

/-- Scattered quotient by `⊤` is the downward scattered-subword closure. -/
theorem scatteredQuotient_top (L : _root_.Language α) :
    scatteredQuotient L ⊤ = subwordDown L := by
  ext w
  simp only [mem_scatteredQuotient, mem_subwordDown]
  exact ⟨fun ⟨_, _, u, hu, h⟩ => ⟨u, hu, h.sublist_left⟩, fun ⟨u, hu, hwu⟩ => by
    obtain ⟨v, hv⟩ := sublist_iff_exists_isShuffle.mp hwu
    exact ⟨v, trivial, u, hu, hv.symm⟩⟩

/-- Scattered quotient is the union of scattered residuals over the second language. -/
theorem scatteredQuotient_eq_iSup (L₁ L₂ : _root_.Language α) :
    scatteredQuotient L₁ L₂ = ⨆ v ∈ L₂, scatteredResidual L₁ v := by
  refine _root_.Language.ext fun w => ?_
  simp only [_root_.Language.mem_iSup, mem_scatteredQuotient, mem_scatteredResidual, exists_prop]

private def scatteredQuotientENFA {S₁ S₂ : Type*} (M₁ : NA.FinAcc S₁ α) (M₂ : NA.FinAcc S₂ α) :
    εNA.FinAcc (S₁ × S₂) α where
  Tr p o q :=
    match o with
    | some a => M₁.Tr p.1 a q.1 ∧ q.2 = p.2
    | none => ∃ b, M₁.Tr p.1 b q.1 ∧ M₂.Tr p.2 b q.2
  start := M₁.start ×ˢ M₂.start
  accept := M₁.accept ×ˢ M₂.accept

private theorem scatteredQuotientENFA_mTr_mp {S₁ S₂ : Type*}
    (M₁ : NA.FinAcc S₁ α) (M₂ : NA.FinAcc S₂ α)
    {p q : S₁ × S₂} {μs : List (Option α)} (h : (scatteredQuotientENFA M₁ M₂).MTr p μs q) :
    ∃ v u, IsShuffle μs.reduceOption v u ∧ M₁.MTr p.1 u q.1 ∧ M₂.MTr p.2 v q.2 := by
  induction μs generalizing p with
  | nil =>
    obtain rfl := LTS.MTr.nil_eq _ h
    exact ⟨[], [], .nil, .refl, .refl⟩
  | cons o μs ih =>
    obtain ⟨r, hr, hrest⟩ := LTS.MTr.cons_iff.mp h
    obtain ⟨v, u, hshuf, hu, hv⟩ := ih hrest
    cases o with
    | none =>
      obtain ⟨b, hb₁, hb₂⟩ := hr
      exact ⟨b :: v, b :: u, .cons_right b hshuf, LTS.MTr.stepL hb₁ hu, LTS.MTr.stepL hb₂ hv⟩
    | some a =>
      obtain ⟨ha₁, hr₂⟩ := hr
      exact ⟨v, a :: u, .cons_left a hshuf, LTS.MTr.stepL ha₁ hu, hr₂ ▸ hv⟩

private theorem scatteredQuotientENFA_mTr_mpr {S₁ S₂ : Type*}
    (M₁ : NA.FinAcc S₁ α) (M₂ : NA.FinAcc S₂ α)
    {p q : S₁ × S₂} {w v u : List α} (hshuf : IsShuffle w v u)
    (hu : M₁.MTr p.1 u q.1) (hv : M₂.MTr p.2 v q.2) :
    ∃ μs : List (Option α), μs.reduceOption = w ∧ (scatteredQuotientENFA M₁ M₂).MTr p μs q := by
  induction hshuf generalizing p with
  | nil =>
    have hpq : p = q := Prod.ext (LTS.MTr.nil_eq _ hu) (LTS.MTr.nil_eq _ hv)
    exact ⟨[], rfl, hpq ▸ .refl⟩
  | cons_left a _ ih =>
    obtain ⟨r₁, hr₁, hrest₁⟩ := LTS.MTr.cons_iff.mp hu
    obtain ⟨μs, hred, hm⟩ := ih (p := (r₁, p.2)) hrest₁ hv
    exact ⟨some a :: μs, by simp [hred],
      LTS.MTr.stepL (μ := some a) (show (scatteredQuotientENFA M₁ M₂).Tr p (some a) (r₁, p.2) from
        ⟨hr₁, rfl⟩) hm⟩
  | cons_right b _ ih =>
    obtain ⟨r₁, hr₁, hrest₁⟩ := LTS.MTr.cons_iff.mp hu
    obtain ⟨r₂, hr₂, hrest₂⟩ := LTS.MTr.cons_iff.mp hv
    obtain ⟨μs, hred, hm⟩ := ih (p := (r₁, r₂)) hrest₁ hrest₂
    exact ⟨none :: μs, by simp [hred],
      LTS.MTr.stepL (μ := none) (show (scatteredQuotientENFA M₁ M₂).Tr p none (r₁, r₂) from
        ⟨b, hr₁, hr₂⟩) hm⟩

/-- The scattered quotient of two regular languages is regular over any alphabet. -/
theorem IsRegular.scatteredQuotient {L₁ L₂ : _root_.Language α}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (scatteredQuotient L₁ L₂).IsRegular := by
  rw [IsRegular.iff_nfa] at h₁ h₂
  obtain ⟨S₁, _, M₁, rfl⟩ := h₁
  obtain ⟨S₂, _, M₂, rfl⟩ := h₂
  rw [IsRegular.iff_epsilon_nfa]
  refine ⟨S₁ × S₂, inferInstance, scatteredQuotientENFA M₁ M₂, ?_⟩
  ext w
  rw [εNA.FinAcc.mem_language_iff]
  simp only [scatteredQuotientENFA, mem_scatteredQuotient, Set.mem_prod, mem_language, Accepts]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, ⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, μs, rfl, hm⟩
    obtain ⟨v, u, hshuf, hu, hv⟩ := scatteredQuotientENFA_mTr_mp M₁ M₂ hm
    exact ⟨v, ⟨s₂, hs₂, t₂, ht₂, hv⟩, u, ⟨s₁, hs₁, t₁, ht₁, hu⟩, hshuf⟩
  · rintro ⟨v, ⟨s₂, hs₂, t₂, ht₂, hv⟩, u, ⟨s₁, hs₁, t₁, ht₁, hu⟩, hshuf⟩
    obtain ⟨μs, hred, hm⟩ :=
      scatteredQuotientENFA_mTr_mpr M₁ M₂ (p := (s₁, s₂)) (q := (t₁, t₂)) hshuf hu hv
    exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, (t₁, t₂), ⟨ht₁, ht₂⟩, μs, hred, hm⟩

/-- Every scattered residual of a regular language by a word is regular over any alphabet. -/
theorem IsRegular.scatteredResidual {L : _root_.Language α} (h : L.IsRegular) (v : List α) :
    (scatteredResidual L v).IsRegular :=
  scatteredQuotient_singleton L v ▸ IsRegular.scatteredQuotient h (IsRegular.singleton v)

/-- A language is *commutative* when membership is invariant under permuting letters. -/
@[expose] def IsCommutative (L : _root_.Language α) : Prop :=
  ∀ ⦃u v : List α⦄, u.Perm v → (u ∈ L ↔ v ∈ L)

/-- For a commutative language, every scattered residual coincides with the ordinary left
quotient. -/
theorem IsCommutative.scatteredResidual_eq_leftQuotient {L : _root_.Language α}
    (hL : IsCommutative L) (v : List α) :
    scatteredResidual L v = L.leftQuotient v := by
  ext w
  simp only [mem_scatteredResidual, _root_.Language.mem_leftQuotient]
  constructor
  · rintro ⟨u, hu, hshuf⟩
    exact (hL (hshuf.perm.trans List.perm_append_comm)).mp hu
  · intro hv
    exact ⟨v ++ w, hv, IsShuffle.append_right w v⟩

/-- **Mateescu's theorem** [Mateescu1994; MateescuSalomaa1997Intro, §2.5]: a commutative language is
regular if and only if it has finitely many scattered residuals. -/
theorem IsCommutative.isRegular_iff_finite_range_scatteredResidual {L : _root_.Language α}
    (hL : IsCommutative L) :
    L.IsRegular ↔ (Set.range (scatteredResidual L)).Finite := by
  have hfun : scatteredResidual L = L.leftQuotient :=
    funext hL.scatteredResidual_eq_leftQuotient
  rw [hfun, _root_.Language.isRegular_iff_finite_range_leftQuotient]

/-! ### Necessity of commutativity in both directions -/

private theorem count_false_eq_count_true_of_mem_altBool {w : List Bool}
    (hw : w ∈ ({[false, true]} : _root_.Language Bool)∗) :
    w.count false = w.count true := by
  obtain ⟨k, rfl⟩ := mem_kstar_singleton_iff.mp hw
  clear hw
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem isShuffle_replicate_altBool (k : ℕ) :
    IsShuffle (List.replicate k true) (List.replicate k false)
      (List.replicate k [false, true]).flatten := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    simpa only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] using
      IsShuffle.cons_right false (IsShuffle.cons_left true ih)

/-- Without commutativity, a regular language can have infinitely many scattered residuals:
`(false · true)∗` is regular, yet its scattered residuals by `false^k` are pairwise distinct. -/
theorem exists_isRegular_infinite_range_scatteredResidual :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ (Set.range (scatteredResidual L)).Infinite := by
  let L : _root_.Language Bool := ({[false, true]} : _root_.Language Bool)∗
  refine ⟨L, IsRegular.kstar (IsRegular.singleton [false, true]), ?_⟩
  have hinj : Function.Injective fun k : ℕ => scatteredResidual L (List.replicate k false) := by
    intro j k hjk
    dsimp only at hjk
    have hmem : List.replicate j true ∈ scatteredResidual L (List.replicate j false) :=
      ⟨(List.replicate j [false, true]).flatten,
        mem_kstar_singleton_iff.mpr ⟨j, rfl⟩,
        isShuffle_replicate_altBool j⟩
    rw [hjk] at hmem
    obtain ⟨u, hu, hshuf⟩ := hmem
    have hc := count_false_eq_count_true_of_mem_altBool hu
    have hpf := hshuf.perm.count_eq (a := false)
    have hpt := hshuf.perm.count_eq (a := true)
    simp [List.count_append, List.count_replicate] at hpf hpt
    omega
  exact Set.infinite_of_injective_forall_mem hinj fun k => Set.mem_range_self _

private def anbnPos : _root_.Language Bool :=
  {w | ∃ n, 1 ≤ n ∧ w = List.replicate n false ++ List.replicate n true}

private theorem not_isRegular_anbnPos : ¬ anbnPos.IsRegular := by
  refine IsRegular.not_of_distinguishing (fun n : ℕ => List.replicate (n + 1) false)
    (fun n => List.replicate (n + 1) true) (fun k => ⟨k + 1, Nat.succ_pos _, rfl⟩)
    fun k j hkj ⟨m, _, hm⟩ => ?_
  have hf := congrArg (List.count false) hm
  have ht := congrArg (List.count true) hm
  simp [List.count_append, List.count_replicate] at hf ht
  omega

private theorem head_eq_false_of_mem_anbnPos {u : List Bool} (hu : u ∈ anbnPos) (hne : u ≠ []) :
    u.head hne = false := by
  obtain ⟨n, hn, rfl⟩ := hu
  cases n with
  | zero => omega
  | succ n => simp [List.replicate_succ]

private theorem getLast_eq_true_of_mem_anbnPos {u : List Bool} (hu : u ∈ anbnPos) (hne : u ≠ []) :
    u.getLast hne = true := by
  obtain ⟨n, hn, rfl⟩ := hu
  cases n with
  | zero => omega
  | succ n =>
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    simp [List.getLast_replicate]

private theorem not_mem_anbnPos_of_true_before_false {u : List Bool} {i j : ℕ}
    (hi : i < u.length) (hj : j < u.length) (hij : i < j)
    (h1 : u[i] = true) (h2 : u[j] = false) : u ∉ anbnPos := by
  rintro ⟨n, _, rfl⟩
  by_cases hni : i < n
  · have : (List.replicate n false ++ List.replicate n true)[i]'(by simpa using hi) = false := by
      rw [List.getElem_append_left (by simpa using hni), List.getElem_replicate]
    exact Bool.false_ne_true (this.symm.trans h1)
  · have hnj : n ≤ j := by omega
    have : (List.replicate n false ++ List.replicate n true)[j]'(by simpa using hj) = true := by
      rw [List.getElem_append_right (by simpa using hnj), List.getElem_replicate]
    exact Bool.false_ne_true.symm (this.symm.trans h2)

private theorem mem_scatteredResidual_anbnPos_compl_of_ne_nil {v w : List Bool}
    (hv : v ≠ []) (hw : w ≠ []) :
    w ∈ scatteredResidual anbnPosᶜ v := by
  by_cases hlast : v.getLast hv = false
  · refine ⟨w ++ v, fun hmem => ?_, IsShuffle.append_left w v⟩
    have hne : w ++ v ≠ [] := List.append_ne_nil_of_right_ne_nil w hv
    have ht := getLast_eq_true_of_mem_anbnPos hmem hne
    rw [List.getLast_append_of_ne_nil _ hv, hlast] at ht
    exact Bool.false_ne_true ht
  · have hvtrue : v.getLast hv = true := by cases h : v.getLast hv <;> simp_all
    cases hw_eq : w with
    | nil => exact absurd hw_eq hw
    | cons c w' =>
      cases c with
      | true =>
        refine ⟨(true :: w') ++ v, fun hmem => ?_, IsShuffle.append_left (true :: w') v⟩
        have h := head_eq_false_of_mem_anbnPos hmem (List.cons_ne_nil _ _)
        simp at h
      | false =>
        refine ⟨v ++ (false :: w'), fun hmem => ?_, IsShuffle.append_right (false :: w') v⟩
        have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
        refine not_mem_anbnPos_of_true_before_false (i := v.length - 1) (j := v.length)
          (by simp; omega) (by simp) (by omega) ?_ ?_ hmem
        · rw [List.getElem_append_left (by omega)]
          simpa [List.getLast_eq_getElem] using hvtrue
        · rw [List.getElem_append_right (le_refl _)]
          simp

/-- Without commutativity, a non-regular language can have finitely many scattered residuals:
`{false^n true^n | n ≥ 1}ᶜ` is not regular, yet every scattered residual is one of at most three
languages (`L`, `⊤`, or `⊤ - 1`). -/
theorem exists_not_isRegular_finite_range_scatteredResidual :
    ∃ L : _root_.Language Bool, ¬ L.IsRegular ∧ (Set.range (scatteredResidual L)).Finite := by
  refine ⟨anbnPosᶜ, fun h => not_isRegular_anbnPos (compl_compl anbnPos ▸ h.compl), ?_⟩
  refine ((Set.finite_singleton (anbnPosᶜ : _root_.Language Bool)).union
    ((Set.finite_singleton (⊤ : _root_.Language Bool)).union
      (Set.finite_singleton ((⊤ : _root_.Language Bool) - 1)))).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v = []
  · subst hv
    exact Or.inl (scatteredResidual_nil anbnPosᶜ)
  · by_cases hmem : v ∈ anbnPos
    · right; right
      ext w
      simp only [_root_.Language.mem_sub_one]
      constructor
      · intro hw
        refine ⟨trivial, ?_⟩
        rintro rfl
        obtain ⟨u, hu, hshuf⟩ := hw
        exact hu (isShuffle_nil_left.mp hshuf ▸ hmem)
      · exact fun ⟨_, hw⟩ => mem_scatteredResidual_anbnPos_compl_of_ne_nil hv hw
    · right; left
      ext w
      refine iff_of_true ?_ trivial
      by_cases hw : w = []
      · subst hw
        exact ⟨v, hmem, IsShuffle.nil_left v⟩
      · exact mem_scatteredResidual_anbnPos_compl_of_ne_nil hv hw

/-! ### Checked boundary examples -/

private example : IsShuffle [false, true] [true] [false, true, true] :=
  .cons_left false (.cons_right true (.cons_left true .nil))

private example : ¬ IsShuffle [false, true] [true] [true, false] := by
  intro h
  have := h.length_eq
  simp at this

private example : [false] ∈ scatteredResidual ({[false, true]} : _root_.Language Bool) [true] :=
  ⟨[false, true], rfl, .cons_left false (.cons_right true .nil)⟩

private example : [true] ∉ scatteredResidual ({[false]} : _root_.Language Bool) [false] := by
  rintro ⟨u, hu, hshuf⟩
  have := hshuf.length_eq
  simp [show u = [false] from hu] at this

private example : [false, true] ∈ shuffle ({[false]} : _root_.Language Bool) {[true]} :=
  ⟨[false], rfl, [true], rfl, .cons_left false (.cons_right true .nil)⟩

private example : [false] ∉ shuffle ({[false]} : _root_.Language Bool) {[true]} := by
  rintro ⟨_, rfl, _, rfl, hshuf⟩
  have := hshuf.length_eq
  simp at this

private example : [false, true, false] ∈ subwordUp ({[false, false]} : _root_.Language Bool) :=
  ⟨[false, false], rfl, .cons_cons false (.cons true (.cons_cons false .slnil))⟩

private example : [false] ∉ subwordUp ({[false, false]} : _root_.Language Bool) := by
  rintro ⟨_, rfl, hsub⟩
  have := hsub.length_le
  simp at this

private example : [false] ∈ subwordDown ({[false, true]} : _root_.Language Bool) :=
  ⟨[false, true], rfl, .cons_cons false (.cons true .slnil)⟩

private example : [true, false] ∉ subwordDown ({[false, true]} : _root_.Language Bool) := by
  rintro ⟨_, rfl, hsub⟩
  have := hsub.eq_of_length rfl
  simp at this

private example :
    [false] ∈ scatteredQuotient ({[false, true]} : _root_.Language Bool) {[true]} :=
  ⟨[true], rfl, [false, true], rfl, .cons_left false (.cons_right true .nil)⟩

private example :
    [true] ∉ scatteredQuotient ({[false]} : _root_.Language Bool) {[false]} := by
  rintro ⟨_, rfl, _, rfl, hshuf⟩
  have := hshuf.length_eq
  simp at this

private example : IsCommutative (1 : _root_.Language Bool) := fun _ _ h => by
  simp only [_root_.Language.mem_one]
  exact ⟨fun hu => (hu ▸ h.symm).eq_nil, fun hv => (hv ▸ h).eq_nil⟩

private example : ¬ IsCommutative ({[false, true]} : _root_.Language Bool) := fun h => by
  have hmem : [true, false] ∈ ({[false, true]} : _root_.Language Bool) :=
    (h (List.Perm.swap true false [])).mp rfl
  simp at hmem

end Cslib.Language
