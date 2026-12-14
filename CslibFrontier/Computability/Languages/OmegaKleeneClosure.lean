/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Automata.NA.Pair
import Cslib.Computability.Languages.Language
import Cslib.Foundations.Data.OmegaSequence.Temporal
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Closure properties of ω-Kleene closures of language families

Given a family `F` of finite-word languages over finite alphabets, its *ω-Kleene closure*
`F.omegaKleene α` consists of all finite unions `⨆ i : Fin n, u i * (v i)^ω` with `u i, v i`
in `F` [Staiger, Section 4.1][Staiger1997]. For the family `AbstractFamily.regular` of regular
languages, CSLib's `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow` identifies this closure
directly with `Cslib.ωLanguage.IsRegular`.

This module formalizes [Staiger, Section 4.1, Theorem 4.1, p. 369][Staiger1997]: if `F` is an
abstract family of languages (AFL)—closed under union, concatenation, Kleene plus (`l * l∗`),
ε-free homomorphism, inverse homomorphism, and intersection with regular languages—then
`F.omegaKleene` is closed under:

1. union (`AbstractFamily.omegaKleene_sup`),
2. intersection with ω-regular languages (`AbstractFamily.omegaKleene_inf_regular`),
3. ε-free homomorphism (`AbstractFamily.omegaKleene_homImage_epsFree`),
4. inverse homomorphism (`AbstractFamily.omegaKleene_homPreimage`), and
5. left multiplication by finite-word languages in `F` (`AbstractFamily.omegaKleene_hmul`).

Under the theorem's additional hypothesis that `F` is closed under arbitrary (possibly erasing)
homomorphisms (`AbstractFamily.IsFull`), `F.omegaKleene` is also closed under arbitrary
homomorphisms (`AbstractFamily.omegaKleene_homImage`), where `Cslib.ωLanguage.homImage h p`
collects the infinite images `h(p) ∩ β^ω` of words in `p` that `h` does not erase to a finite
word.

## Main definitions

* `Cslib.Language.IsEpsFree`: ε-free (non-erasing) language homomorphisms.
* `Cslib.ωLanguage.HomMapsTo`, `Cslib.ωLanguage.homImage`, `Cslib.ωLanguage.homPreimage`:
  extension of `Language.Hom` to ω-sequences and ω-languages.
* `Cslib.Language.AbstractFamily`, `Cslib.Language.AbstractFamily.IsFull`: abstract families of
  languages (AFLs) and full AFLs over finite alphabets, with the instance
  `Cslib.Language.AbstractFamily.regular`.
* `Cslib.ωLanguage.omegaKleeneClosure`, `Cslib.Language.AbstractFamily.omegaKleene`: the
  ω-Kleene closure operator.

## Main results

* `Cslib.ωLanguage.homImage_hmul_omegaPow`: `homImage h (u * v^ω) = u.image h * (v.image h)^ω`
  for every language homomorphism `h`.
* `Cslib.Language.AbstractFamily.omegaKleene_sup`, `omegaKleene_inf_regular`,
  `omegaKleene_homImage_epsFree`, `omegaKleene_homPreimage`, `omegaKleene_hmul`,
  `omegaKleene_homImage`: [Staiger, Theorem 4.1][Staiger1997].

## References

* [L. Staiger, *ω-Languages*][Staiger1997]
-/

public section

universe u

open Set Filter Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Computability

namespace Cslib.Language

variable {α β : Type*}

/-- A language homomorphism is ε-free (non-erasing) if it maps every single letter to a nonempty
word. -/
@[expose] def IsEpsFree (h : _root_.Language.Hom α β) : Prop :=
  ∀ a : α, h [a] ≠ []

/-- A homomorphism is ε-free iff only the empty word maps to the empty word. -/
theorem isEpsFree_iff_eq_nil {h : _root_.Language.Hom α β} :
    IsEpsFree h ↔ ∀ w : List α, h w = [] → w = [] := by
  constructor
  · intro hh w hw
    cases w with
    | nil => rfl
    | cons a w =>
      rw [_root_.Language.Hom.map_cons, List.append_eq_nil_iff] at hw
      exact absurd hw.1 (hh a)
  · intro hw a ha
    have := hw [a] ha
    simp at this

theorem IsEpsFree.length_le {h : _root_.Language.Hom α β} (hh : IsEpsFree h) (w : List α) :
    w.length ≤ (h w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [_root_.Language.Hom.map_cons, List.length_append, List.length_cons]
    have hpos : 0 < (h [a]).length := List.length_pos_iff.mpr (hh a)
    omega

end Cslib.Language

namespace Cslib.ωLanguage

variable {α β : Type*}

/-- A language homomorphism `h` maps an ω-sequence `s` to `t` when every prefix `s.take n` maps
to a prefix of `t` and `(h (s.take n)).length` is unbounded, so `h` yields an infinite word
rather than erasing `s` to a finite word. -/
@[expose] def HomMapsTo (h : _root_.Language.Hom α β) (s : ωSequence α)
    (t : ωSequence β) : Prop :=
  (∀ n, h (s.take n) = t.take (h (s.take n)).length) ∧
    (∀ m, ∃ n, m ≤ (h (s.take n)).length)

/-- The ω-homomorphic image `h(p) ∩ β^ω` of an ω-language `p` under a language homomorphism `h`
[Staiger, Section 4.1][Staiger1997]. Any `s ∈ p` erased by `h` to a finite word produces no
ω-word. -/
@[expose] def homImage (h : _root_.Language.Hom α β) (p : ωLanguage α) : ωLanguage β :=
  ⟨{t | ∃ s ∈ p, HomMapsTo h s t}⟩

/-- The inverse ω-homomorphic image `h⁻¹(p)` of an ω-language `p` under a language homomorphism
`h` [Staiger, Section 4.1][Staiger1997]: all ω-sequences `s` whose image under `h` is an infinite
word in `p`. -/
@[expose] def homPreimage (h : _root_.Language.Hom α β) (p : ωLanguage β) : ωLanguage α :=
  ⟨{s | ∃ t ∈ p, HomMapsTo h s t}⟩

@[simp]
theorem mem_homImage {h : _root_.Language.Hom α β} {p : ωLanguage α} {t : ωSequence β} :
    t ∈ homImage h p ↔ ∃ s ∈ p, HomMapsTo h s t :=
  Iff.rfl

@[simp]
theorem mem_homPreimage {h : _root_.Language.Hom α β} {p : ωLanguage β} {s : ωSequence α} :
    s ∈ homPreimage h p ↔ ∃ t ∈ p, HomMapsTo h s t :=
  Iff.rfl

private theorem list_prefix_eq_take {xs : List β} {t : ωSequence β} {k : ℕ}
    (hp : xs <+: t.take k) : xs = t.take xs.length := by
  obtain ⟨r, hr⟩ := hp
  have hlen : xs.length ≤ k := by
    have := congrArg List.length hr
    simp at this
    omega
  calc
    xs = (xs ++ r).take xs.length := by simp
    _ = (t.take k).take xs.length := by rw [hr]
    _ = t.take xs.length := by simp [Nat.min_eq_right hlen]

private theorem hom_length_mono (h : _root_.Language.Hom α β) (s : ωSequence α) {m n : ℕ}
    (hmn : m ≤ n) : (h (s.take m)).length ≤ (h (s.take n)).length := by
  have hsplit : s.take n = s.take m ++ s.extract m n := by
    rw [← extract_eq_take, ← extract_eq_take, append_extract_extract (Nat.zero_le m) hmn]
  rw [hsplit, h.map_append, List.length_append]
  omega

private theorem hom_flatten_list (h : _root_.Language.Hom α β) (ls : List (List α)) :
    h ls.flatten = (ls.map h).flatten := by
  induction ls with
  | nil => simp
  | cons a ls ih => simp [h.map_append, ih]

private theorem extract_flatten_cumLen [Inhabited α] {xs : ωSequence (List α)}
    (hxpos : ∀ k, 0 < (xs k).length) {a b : ℕ} (hab : a ≤ b) :
    xs.flatten.extract (xs.cumLen a) (xs.cumLen b) = (xs.extract a b).flatten := by
  have hdrop : xs.flatten.drop (xs.cumLen a) = (xs.drop a).flatten :=
    (flatten_drop hxpos a).symm
  have hcum : ∀ k, xs.cumLen (a + k) = xs.cumLen a + (xs.drop a).cumLen k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, cumLen_succ, cumLen_succ, get_drop, ih, Nat.add_assoc]
  have hdiff : xs.cumLen b - xs.cumLen a = (xs.drop a).cumLen (b - a) := by
    have := hcum (b - a)
    rw [Nat.add_sub_of_le hab] at this
    omega
  rw [extract_eq_drop_take, hdrop, hdiff,
    ← flatten_take (fun k => by rw [get_drop]; exact hxpos (a + k)) (b - a), extract_eq_drop_take]

/-- The ω-image of `s` under `h`, when defined, is unique. -/
theorem HomMapsTo.unique {h : _root_.Language.Hom α β} {s : ωSequence α} {t₁ t₂ : ωSequence β}
    (h₁ : HomMapsTo h s t₁) (h₂ : HomMapsTo h s t₂) : t₁ = t₂ := by
  ext k
  obtain ⟨n, hn⟩ := h₁.2 (k + 1)
  have hlt : k < (h (s.take n)).length := by omega
  have heq : t₁.take (h (s.take n)).length = t₂.take (h (s.take n)).length :=
    (h₁.1 n).symm.trans (h₂.1 n)
  have hget := congrArg (fun l : List β => l[k]?) heq
  simpa [getElem?_take hlt] using hget

/-- An ε-free homomorphism maps every ω-sequence `s` to `(s.map fun a => h [a]).flatten`. -/
theorem HomMapsTo.flatten_of_isEpsFree [Inhabited β] {h : _root_.Language.Hom α β}
    (hh : Cslib.Language.IsEpsFree h) (s : ωSequence α) :
    HomMapsTo h s (s.map fun a => h [a]).flatten := by
  let ys : ωSequence (List β) := s.map fun a => h [a]
  have hpos : ∀ k, 0 < (ys k).length := fun k => List.length_pos_iff.mpr (hh (s k))
  have hpref : ∀ n, h (s.take n) = (ys.take n).flatten := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [take_succ', take_succ', h.map_append, ih, List.flatten_append, List.flatten_singleton]
      rfl
  have hlen : ∀ n, (h (s.take n)).length = ys.cumLen n := by
    intro n
    rw [hpref n, ← map_length_take_sum, List.length_flatten]
  refine ⟨fun n => ?_, fun m => ⟨m, ?_⟩⟩
  · nth_rw 1 [hpref n, flatten_take hpos n]
    rw [hlen n]
  · have := hh.length_le (s.take m)
    rwa [length_take] at this

/-- On a letter-to-letter homomorphism `a ↦ [f a]`, `homImage` agrees with `ωLanguage.map`. -/
theorem homImage_lift_singleton (f : α → β) (p : ωLanguage α) :
    homImage (_root_.Language.Hom.lift fun a => [f a]) p = p.map f := by
  let h := _root_.Language.Hom.lift fun a => [f a]
  have hmaps : ∀ s : ωSequence α, HomMapsTo h s (s.map f) := fun s =>
    ⟨fun n => by simp [h, _root_.Language.Hom.lift_eq_flatMap, ← List.map_eq_flatMap, map_take],
      fun m => ⟨m, by simp [h, _root_.Language.Hom.lift_eq_flatMap, ← List.map_eq_flatMap]⟩⟩
  apply mem_ext
  intro t
  simp only [ωLanguage.map_def, mem_def, Set.mem_image]
  exact ⟨fun ⟨s, hs, ht⟩ => ⟨s, hs, (ht.unique (hmaps s)).symm⟩,
    fun ⟨s, hs, hst⟩ => ⟨s, hs, hst ▸ hmaps s⟩⟩

@[simp]
theorem homImage_iSup {ι : Sort*} (h : _root_.Language.Hom α β) (p : ι → ωLanguage α) :
    homImage h (⨆ i, p i) = ⨆ i, homImage h (p i) := by
  apply mem_ext
  intro t
  simp only [mem_homImage, ωLanguage.mem_iSup]
  exact ⟨fun ⟨s, ⟨i, hi⟩, ht⟩ => ⟨i, s, hi, ht⟩, fun ⟨i, s, hi, ht⟩ => ⟨s, ⟨i, hi⟩, ht⟩⟩

@[simp]
theorem homPreimage_iSup {ι : Sort*} (h : _root_.Language.Hom α β) (p : ι → ωLanguage β) :
    homPreimage h (⨆ i, p i) = ⨆ i, homPreimage h (p i) := by
  apply mem_ext
  intro s
  simp only [mem_homPreimage, ωLanguage.mem_iSup]
  exact ⟨fun ⟨t, ⟨i, hi⟩, ht⟩ => ⟨i, t, hi, ht⟩, fun ⟨i, t, hi, ht⟩ => ⟨t, ⟨i, hi⟩, ht⟩⟩

private theorem homMapsTo_append_iff {h : _root_.Language.Hom α β} {u : List α}
    {s : ωSequence α} {t : ωSequence β} :
    HomMapsTo h (u ++ω s) (h u ++ω t) ↔ HomMapsTo h s t := by
  constructor
  · rintro ⟨hp, hunb⟩
    refine ⟨fun n => ?_, fun m => ?_⟩
    · have h1 := hp (u.length + n)
      rw [← append_take, h.map_append, List.length_append, ← append_take] at h1
      exact List.append_cancel_left h1
    · obtain ⟨n, hn⟩ := hunb ((h u).length + m)
      refine ⟨n - u.length, ?_⟩
      have hle := hom_length_mono h (u ++ω s) (show n ≤ u.length + (n - u.length) by omega)
      rw [← append_take, h.map_append, List.length_append] at hle
      omega
  · rintro ⟨hp, hunb⟩
    refine ⟨fun n => ?_, fun m => ?_⟩
    · rcases le_or_gt n u.length with hnu | hun
      · have hpre : (u ++ω s).take n <+: u := by
          rw [take_append_of_le_length n u s hnu]
          exact List.take_prefix n u
        obtain ⟨r, hr⟩ := hpre
        have hpref : h ((u ++ω s).take n) <+: (h u ++ω t).take (h u).length := by
          rw [take_append_of_le_length (h u).length (h u) t le_rfl, List.take_length]
          exact ⟨h r, by rw [← h.map_append, hr]⟩
        exact list_prefix_eq_take hpref
      · obtain ⟨k, rfl⟩ : ∃ k, n = u.length + k := ⟨n - u.length, by omega⟩
        rw [← append_take, h.map_append, List.length_append, ← append_take, hp k]
        simp
    · obtain ⟨k, hk⟩ := hunb m
      refine ⟨u.length + k, ?_⟩
      rw [← append_take, h.map_append, List.length_append]
      omega

private theorem homMapsTo_flatten_of_pos [Inhabited α] [Inhabited β]
    {h : _root_.Language.Hom α β} {xs : ωSequence (List α)}
    (hxpos : ∀ k, 0 < (xs k).length) (hypos : ∀ k, 0 < (h (xs k)).length) :
    HomMapsTo h xs.flatten (xs.map h).flatten := by
  let ys : ωSequence (List β) := xs.map h
  have hypos' : ∀ k, 0 < (ys k).length := hypos
  have htake : ∀ m, h (xs.flatten.take (xs.cumLen m)) = ys.flatten.take (ys.cumLen m) := by
    intro m
    rw [← flatten_take hxpos m, hom_flatten_list, ← flatten_take hypos' m]
    congr 1
    exact map_take m xs h
  have hmono_cum : ∀ m, m ≤ xs.cumLen m := fun m => (cumLen_strictMono hxpos).id_le m
  have hmono_ycum : ∀ m, m ≤ ys.cumLen m := fun m => (cumLen_strictMono hypos').id_le m
  refine ⟨fun n => ?_, fun m => ⟨xs.cumLen m, ?_⟩⟩
  · have hpre : xs.flatten.take n <+: xs.flatten.take (xs.cumLen n) :=
      (take_prefix n (xs.cumLen n) xs.flatten).mpr (hmono_cum n)
    obtain ⟨r, hr⟩ := hpre
    have hpref : h (xs.flatten.take n) <+: ys.flatten.take (ys.cumLen n) := by
      refine ⟨h r, ?_⟩
      rw [← h.map_append, hr, htake n]
    exact list_prefix_eq_take hpref
  · rw [htake m, length_take]
    exact hmono_ycum m

private theorem homImage_omegaPow_subset [Inhabited α] [Inhabited β]
    (h : _root_.Language.Hom α β) (v : _root_.Language α) :
    homImage h (v^ω) ≤ (v.image h)^ω := by
  apply omegaPow_coind
  rintro t ⟨_, ⟨xs, rfl, hxs⟩, hmaps⟩
  have hxpos : ∀ k, 0 < (xs k).length := fun k => List.length_pos_iff.mpr (hxs k).2
  have hnil : ∀ m, (∀ j < m, h (xs j) = []) → h ((xs.take m).flatten) = [] := fun m hm => by
    rw [hom_flatten_list, List.flatten_eq_nil_iff]
    intro _ hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    rw [take_get j m xs (by simpa using hj)]
    exact hm j (by simpa using hj)
  have hex : ∃ k, h (xs k) ≠ [] := by
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := hmaps.2 1
    have hle := hom_length_mono h xs.flatten
      (show n ≤ xs.cumLen n from (cumLen_strictMono hxpos).id_le n)
    rw [← flatten_take hxpos n, hnil n fun j _ => hno j, List.length_nil] at hle
    omega
  let k := Nat.find hex
  have hpre : h ((xs.take (k + 1)).flatten) = h (xs k) := by
    rw [take_succ', List.flatten_append, List.flatten_singleton, h.map_append,
      hnil k fun j hj => of_not_not (Nat.find_min hex hj), List.nil_append]
  have htx : h (xs k) = t.take (h (xs k)).length := by
    simpa [← flatten_take hxpos (k + 1), hpre] using hmaps.1 (xs.cumLen (k + 1))
  have htdrop : h (xs k) ++ω t.drop (h (xs k)).length = t := by
    nth_rw 1 [htx]
    exact append_take_drop _ t
  have htail : HomMapsTo h (xs.drop (k + 1)).flatten (t.drop (h (xs k)).length) :=
    homMapsTo_append_iff.mp (by rwa [append_flatten hxpos (k + 1), hpre, htdrop])
  exact ⟨h (xs k), ⟨⟨xs k, (hxs k).1, rfl⟩, Nat.find_spec hex⟩, t.drop (h (xs k)).length,
    ⟨(xs.drop (k + 1)).flatten, ⟨xs.drop (k + 1), rfl, fun j => by simpa using hxs (k + 1 + j)⟩,
      htail⟩, htdrop⟩

/-- Every language homomorphism distributes over `u * v^ω` under `homImage`, including erasing
homomorphisms. -/
theorem homImage_hmul_omegaPow [Inhabited α] [Inhabited β]
    (h : _root_.Language.Hom α β) (u v : _root_.Language α) :
    homImage h (u * v^ω) = u.image h * (v.image h)^ω := by
  apply le_antisymm
  · rintro t ⟨s, ⟨x, hx, s', hs', rfl⟩, hmaps⟩
    have htx : h x = t.take (h x).length := by
      have h1 := hmaps.1 x.length
      simpa [take_append_of_le_length x.length x s' le_rfl] using h1
    have htdrop : h x ++ω t.drop (h x).length = t := by
      nth_rw 1 [htx]
      exact append_take_drop (h x).length t
    rw [← htdrop] at hmaps
    have ht' : t.drop (h x).length ∈ (v.image h)^ω :=
      homImage_omegaPow_subset h v ⟨s', hs', homMapsTo_append_iff.mp hmaps⟩
    exact ⟨h x, ⟨x, hx, rfl⟩, t.drop (h x).length, ht', htdrop⟩
  · rintro t ⟨y, ⟨x, hx, rfl⟩, t', ⟨ys, rfl, hys⟩, rfl⟩
    choose xsFun hxs_mem hxs_eq using fun k => (hys k).1
    let xs : ωSequence (List α) := ωSequence.mk xsFun
    have hxpos : ∀ k, 0 < (xs k).length := by
      intro k
      apply List.length_pos_iff.mpr
      intro hnil
      have h1 := hxs_eq k
      change h (xs k) = ys k at h1
      rw [hnil, h.map_nil] at h1
      exact (hys k).2 h1.symm
    have hypos : ∀ k, 0 < (h (xs k)).length := by
      intro k
      change 0 < (h (xsFun k)).length
      rw [hxs_eq k]
      exact List.length_pos_iff.mpr (hys k).2
    have hmap_eq : xs.map h = ys := ωSequence.ext fun k => hxs_eq k
    refine ⟨x ++ω xs.flatten, ⟨x, hx, xs.flatten, ⟨xs, rfl, fun k =>
      ⟨hxs_mem k, List.length_pos_iff.mp (hxpos k)⟩⟩, rfl⟩, ?_⟩
    rw [← hmap_eq]
    exact homMapsTo_append_iff.mpr (homMapsTo_flatten_of_pos hxpos hypos)

/-- The ω-Kleene closure of a set `L` of finite-word languages over `α`: all finite unions
`⨆ i : Fin n, u i * (v i)^ω` with `u i, v i ∈ L` [Staiger, Section 4.1][Staiger1997]. -/
@[expose] def omegaKleeneClosure [Inhabited α] (L : Set (_root_.Language α)) :
    Set (ωLanguage α) :=
  {p | ∃ (n : ℕ) (u v : Fin n → _root_.Language α),
    (∀ i, u i ∈ L ∧ v i ∈ L) ∧ p = ⨆ i, u i * (v i)^ω}

private theorem omegaKleeneClosure_bot [Inhabited α] (L : Set (_root_.Language α)) :
    (⊥ : ωLanguage α) ∈ omegaKleeneClosure L :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

private theorem hmul_omegaPow_mem_omegaKleeneClosure [Inhabited α] {L : Set (_root_.Language α)}
    {u v : _root_.Language α} (hu : u ∈ L) (hv : v ∈ L) :
    u * v^ω ∈ omegaKleeneClosure L :=
  ⟨1, fun _ => u, fun _ => v, fun _ => ⟨hu, hv⟩, by simp⟩

private theorem omegaKleeneClosure_sup [Inhabited α] {L : Set (_root_.Language α)}
    {p q : ωLanguage α} (hp : p ∈ omegaKleeneClosure L) (hq : q ∈ omegaKleeneClosure L) :
    p ⊔ q ∈ omegaKleeneClosure L := by
  obtain ⟨n, u₁, v₁, h₁, rfl⟩ := hp
  obtain ⟨m, u₂, v₂, h₂, rfl⟩ := hq
  refine ⟨n + m, Fin.append u₁ u₂, Fin.append v₁ v₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using h₁ j
    · simpa [Fin.append_right] using h₂ j
  · apply mem_ext
    intro s
    simp only [mem_sup, ωLanguage.mem_iSup]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd m i, by simpa [Fin.append_left] using hi⟩
      · exact ⟨Fin.natAdd n j, by simpa [Fin.append_right] using hj⟩
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun j hj => Or.inl ⟨j, ?_⟩) (fun j hj => Or.inr ⟨j, ?_⟩) i hi
      · simpa [Fin.append_left] using hj
      · simpa [Fin.append_right] using hj

private theorem omegaKleeneClosure_iSup_fin_nat [Inhabited α] {L : Set (_root_.Language α)} :
    ∀ {n : ℕ} {p : Fin n → ωLanguage α},
      (∀ i, p i ∈ omegaKleeneClosure L) → (⨆ i, p i) ∈ omegaKleeneClosure L
  | 0, _, _ => by simpa using omegaKleeneClosure_bot L
  | n + 1, p, hp => by
    have hsplit : (⨆ j : Fin (n + 1), p j) =
        (⨆ j : Fin n, p j.castSucc) ⊔ p (Fin.last n) := by
      apply mem_ext
      intro s
      simp only [ωLanguage.mem_iSup, mem_sup, Fin.exists_fin_succ']
    rw [hsplit]
    exact omegaKleeneClosure_sup
      (omegaKleeneClosure_iSup_fin_nat fun j => hp j.castSucc) (hp (Fin.last n))

private theorem omegaKleeneClosure_iSup_fin [Inhabited α] {L : Set (_root_.Language α)}
    {I : Type*} [Finite I] {p : I → ωLanguage α}
    (hp : ∀ i, p i ∈ omegaKleeneClosure L) : (⨆ i, p i) ∈ omegaKleeneClosure L := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have heq : ⨆ i, p i = ⨆ j : Fin n, p (e.symm j) := by
    apply mem_ext
    intro s
    simp only [ωLanguage.mem_iSup]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩⟩
  rw [heq]
  exact omegaKleeneClosure_iSup_fin_nat fun j => hp (e.symm j)

private theorem flatten_take_mem_kplus {v : _root_.Language α} {xs : ωSequence (List α)}
    (hxs : ∀ k, xs k ∈ v) {m : ℕ} (hm : 0 < m) : (xs.take m).flatten ∈ v * v∗ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [take_succ, List.flatten_cons]
  refine ⟨xs.head, hxs 0, (xs.tail.take m).flatten, ?_, rfl⟩
  refine _root_.Language.join_mem_kstar fun w hw => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
  rw [take_get k m xs.tail hk]
  exact hxs (k + 1)

private theorem flatten_extract_mem_kplus {v : _root_.Language α} {xs : ωSequence (List α)}
    (hxs : ∀ k, xs k ∈ v) {k m : ℕ} (hkm : k < m) : (xs.extract k m).flatten ∈ v * v∗ := by
  rw [extract_eq_drop_take]
  exact flatten_take_mem_kplus (xs := xs.drop k)
    (fun j => by rw [get_drop]; exact hxs (k + j)) (by omega)

private theorem append_flatten_take_mem_add_mul_kplus {u v : _root_.Language α} {x : List α}
    (hx : x ∈ u) {xs : ωSequence (List α)} (hxs : ∀ k, xs k ∈ v) (m : ℕ) :
    x ++ (xs.take m).flatten ∈ u + u * (v * v∗) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · left
    rw [take_zero, List.flatten_nil, List.append_nil]
    exact hx
  · right
    exact ⟨x, hx, (xs.take m).flatten, flatten_take_mem_kplus hxs hpos, rfl⟩

private theorem append_flatten_mem_hmul_omegaPow [Inhabited α] {u v : _root_.Language α}
    {w₀ : List α} {ys : ωSequence (List α)}
    (hw₀ : w₀ ∈ u + u * (v * v∗)) (hys : ∀ k, ys k ∈ (v * v∗) - 1) :
    w₀ ++ω ys.flatten ∈ u * v^ω := by
  have heq : u + u * (v * v∗) = u * v∗ :=
    calc
      u + u * (v * v∗) = u * 1 + u * (v * v∗) := by rw [mul_one]
      _ = u * (1 + v * v∗) := (mul_add u 1 (v * v∗)).symm
      _ = u * v∗ := by rw [_root_.Language.one_add_self_mul_kstar_eq_kstar]
  have hw₀' : w₀ ∈ u * v∗ := heq ▸ hw₀
  have hys' : ys.flatten ∈ v^ω := by
    rw [← kstar_omegaPow_eq_omegaPow]
    exact ⟨ys, rfl, fun k => ⟨(mul_kstar_le_kstar : v * v∗ ≤ v∗) (hys k).1, (hys k).2⟩⟩
  have hmem : w₀ ++ω ys.flatten ∈ (u * v∗) * v^ω := append_mem_hmul hw₀' hys'
  rwa [mul_hmul, kstar_hmul_omegaPow_eq_omegaPow] at hmem

end Cslib.ωLanguage

namespace Cslib.Language

/-- An abstract family of languages (AFL) over finite alphabets in universe `v`: a family of
finite-word languages closed under union, concatenation, Kleene plus (`l * l∗`), ε-free
homomorphism, inverse homomorphism, and intersection with regular languages
[Staiger, Section 4.1][Staiger1997].

Ginsburg and Greibach's non-emptiness axiom (that the family contain at least one nonempty
language) is omitted because none of the closure properties in
[Staiger, Theorem 4.1][Staiger1997] require it; every AFL in that sense is an
`AbstractFamily`. -/
structure AbstractFamily.{v} where
  /-- Membership of a finite-word language over a finite alphabet in the family. -/
  mem : ∀ {α : Type v} [Finite α], _root_.Language α → Prop
  /-- Closure under binary union. -/
  add : ∀ {α : Type v} [Finite α] {l₁ l₂ : _root_.Language α},
    mem l₁ → mem l₂ → mem (l₁ + l₂)
  /-- Closure under concatenation. -/
  mul : ∀ {α : Type v} [Finite α] {l₁ l₂ : _root_.Language α},
    mem l₁ → mem l₂ → mem (l₁ * l₂)
  /-- Closure under Kleene plus (`l⁺ = l * l∗`). -/
  kplus : ∀ {α : Type v} [Finite α] {l : _root_.Language α},
    mem l → mem (l * l∗)
  /-- Closure under ε-free homomorphism. -/
  image_epsFree : ∀ {α β : Type v} [Finite α] [Finite β] (h : _root_.Language.Hom α β),
    IsEpsFree h → ∀ {l : _root_.Language α}, mem l → mem (l.image h)
  /-- Closure under inverse homomorphism. -/
  preimage : ∀ {α β : Type v} [Finite α] [Finite β] (h : _root_.Language.Hom α β),
    ∀ {l : _root_.Language β}, mem l → mem (l.preimage h)
  /-- Closure under intersection with regular languages. -/
  inf_regular : ∀ {α : Type v} [Finite α] {l r : _root_.Language α},
    mem l → r.IsRegular → mem (l ⊓ r)

namespace AbstractFamily

/-- An AFL is *full* if it is additionally closed under arbitrary (possibly erasing)
homomorphisms [Staiger, Section 4.1][Staiger1997]. -/
@[expose] def IsFull (F : AbstractFamily.{u}) : Prop :=
  ∀ {α β : Type u} [Finite α] [Finite β] (h : _root_.Language.Hom α β) {l : _root_.Language α},
    F.mem l → F.mem (l.image h)

/-- The ω-Kleene closure `ω-KC(F)` of an abstract family of languages `F` over a finite
inhabited alphabet `α` [Staiger, Section 4.1][Staiger1997]. -/
abbrev omegaKleene (F : AbstractFamily.{u}) (α : Type u) [Finite α] [Inhabited α] :
    Set (ωLanguage α) :=
  ωLanguage.omegaKleeneClosure {l : _root_.Language α | F.mem l}

/-- The family of regular languages over finite alphabets is an abstract family of languages. -/
def regular : AbstractFamily.{u} where
  mem := fun l => l.IsRegular
  add := fun h₁ h₂ => Cslib.Language.IsRegular.add h₁ h₂
  mul := fun h₁ h₂ => Cslib.Language.IsRegular.mul h₁ h₂
  kplus := fun h => Cslib.Language.IsRegular.mul h (Cslib.Language.IsRegular.kstar h)
  image_epsFree := fun h _ _ hl => Cslib.Language.IsRegular.image h hl
  preimage := fun h _ hl => Cslib.Language.IsRegular.preimage h hl
  inf_regular := fun hl hr => Cslib.Language.IsRegular.inf hl hr

@[simp]
theorem mem_regular {α : Type u} [Finite α] {l : _root_.Language α} :
    AbstractFamily.regular.mem l ↔ l.IsRegular :=
  Iff.rfl

/-- The regular languages form a full AFL. -/
theorem isFull_regular : AbstractFamily.regular.{u}.IsFull :=
  fun h _ hl => Cslib.Language.IsRegular.image h hl

/-- The ω-Kleene closure of the regular languages coincides with `Cslib.ωLanguage.IsRegular`,
directly from `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow`. -/
theorem mem_omegaKleene_regular_iff {α : Type u} [Finite α] [Inhabited α] {p : ωLanguage α} :
    p ∈ AbstractFamily.regular.omegaKleene α ↔ p.IsRegular :=
  (ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow p).symm

/-- [Staiger, Theorem 4.1][Staiger1997] (union): the ω-Kleene closure of an AFL is closed under
binary union. -/
theorem omegaKleene_sup (F : AbstractFamily.{u}) {α : Type u} [Finite α] [Inhabited α]
    {p q : ωLanguage α} (hp : p ∈ F.omegaKleene α) (hq : q ∈ F.omegaKleene α) :
    p ⊔ q ∈ F.omegaKleene α :=
  ωLanguage.omegaKleeneClosure_sup hp hq

/-- [Staiger, Theorem 4.1][Staiger1997] (left multiplication): the ω-Kleene closure of an AFL
is closed under left multiplication by finite-word languages in the family. -/
theorem omegaKleene_hmul (F : AbstractFamily.{u}) {α : Type u} [Finite α] [Inhabited α]
    {l : _root_.Language α} {p : ωLanguage α} (hl : F.mem l) (hp : p ∈ F.omegaKleene α) :
    l * p ∈ F.omegaKleene α := by
  obtain ⟨n, u, v, huv, rfl⟩ := hp
  refine ⟨n, fun i => l * u i, v, fun i => ⟨F.mul hl (huv i).1, (huv i).2⟩, ?_⟩
  simp [ωLanguage.hmul_iSup, ωLanguage.mul_hmul]

/-- [Staiger, Theorem 4.1][Staiger1997] (ε-free homomorphism): the ω-Kleene closure of an AFL
is closed under ε-free homomorphisms. -/
theorem omegaKleene_homImage_epsFree (F : AbstractFamily.{u}) {α β : Type u}
    [Finite α] [Inhabited α] [Finite β] [Inhabited β] (h : _root_.Language.Hom α β)
    (hh : IsEpsFree h) {p : ωLanguage α} (hp : p ∈ F.omegaKleene α) :
    homImage h p ∈ F.omegaKleene β := by
  obtain ⟨n, u, v, huv, rfl⟩ := hp
  refine ⟨n, fun i => (u i).image h, fun i => (v i).image h,
    fun i => ⟨F.image_epsFree h hh (huv i).1, F.image_epsFree h hh (huv i).2⟩, ?_⟩
  simp [ωLanguage.homImage_iSup, ωLanguage.homImage_hmul_omegaPow]

/-- [Staiger, Theorem 4.1][Staiger1997] (arbitrary homomorphism): if an AFL `F` is additionally
closed under arbitrary homomorphisms (`F.IsFull`), then its ω-Kleene closure is closed under
arbitrary homomorphisms. -/
theorem omegaKleene_homImage (F : AbstractFamily.{u}) (hfull : F.IsFull) {α β : Type u}
    [Finite α] [Inhabited α] [Finite β] [Inhabited β] (h : _root_.Language.Hom α β)
    {p : ωLanguage α} (hp : p ∈ F.omegaKleene α) :
    homImage h p ∈ F.omegaKleene β := by
  obtain ⟨n, u, v, huv, rfl⟩ := hp
  refine ⟨n, fun i => (u i).image h, fun i => (v i).image h,
    fun i => ⟨hfull h (huv i).1, hfull h (huv i).2⟩, ?_⟩
  simp [ωLanguage.homImage_iSup, ωLanguage.homImage_hmul_omegaPow]

private theorem exists_subseq_of_finite {γ : Type*} [Finite γ] (val : ℕ → γ)
    {R : ℕ → ℕ → Prop} (hR : ∀ k, ∃ B, ∀ k', B ≤ k' → R k k') :
    ∃ (c : γ) (f : ℕ → ℕ), StrictMono f ∧ (∀ j, val (f j) = c) ∧
      ∀ j, R (f j) (f (j + 1)) := by
  obtain ⟨c, -, hc⟩ := (frequently_in_finite_type (s := Set.univ) (xs := ωSequence.mk val)).mp
    (Filter.Frequently.of_forall fun _ => Set.mem_univ _)
  have hstep : ∀ k, ∃ k', k < k' ∧ val k' = c ∧ R k k' := fun k => by
    obtain ⟨B, hB⟩ := hR k
    obtain ⟨k', hk', hvc⟩ := Filter.frequently_atTop.mp hc (max (k + 1) B)
    exact ⟨k', by omega, hvc, hB k' (by omega)⟩
  obtain ⟨k₀, -, hc₀⟩ := Filter.frequently_atTop.mp hc 0
  choose nxt hlt hval hrel using hstep
  let f : ℕ → ℕ := fun j => Nat.rec k₀ (fun _ prev => nxt prev) j
  exact ⟨c, f, strictMono_nat_of_lt_succ fun j => hlt (f j),
    fun j => by cases j with | zero => exact hc₀ | succ j => exact hval (f j),
    fun j => hrel (f j)⟩

private theorem hmul_omegaPow_inf_buchi_le {State : Type} [Finite State] {α : Type u} [Inhabited α]
    (na : NA.Buchi State α) (u v : _root_.Language α) :
    (u * v^ω) ⊓ ωAcceptor.language na ≤
      ⨆ q : State,
        ((u + u * (v * v∗)) ⊓ (⨆ s ∈ na.start, na.pairLang s q)) *
          ((v * v∗) ⊓ na.pairViaLang na.accept q q)^ω := by
  rintro s ⟨⟨x, hx, s', ⟨xs, rfl, hxs⟩, rfl⟩, ⟨ρ, hrun, hinf⟩⟩
  change _ ∈ (⨆ q : State, _ : ωLanguage α)
  rw [ωLanguage.mem_iSup]
  have hxpos : ∀ k, 0 < (xs k).length := fun k => List.length_pos_iff.mpr (hxs k).2
  let pos : ℕ → ℕ := fun k => x.length + xs.cumLen k
  have hpos_mono : StrictMono pos := strictMono_nat_of_lt_succ fun k => by
    have := hxpos k
    simp only [pos, cumLen_succ]
    omega
  obtain ⟨q, f, hf_mono, hf_q, hf_acc⟩ := exists_subseq_of_finite (fun k => ρ (pos k))
    (R := fun k k' => ∃ t, pos k ≤ t ∧ t ≤ pos k' ∧ ρ t ∈ na.accept) fun k => by
      obtain ⟨t, htk, htacc⟩ := Filter.frequently_atTop.mp hinf (pos k)
      exact ⟨t, fun k' hk' => ⟨t, htk, hk'.trans (hpos_mono.id_le k'), htacc⟩⟩
  refine ⟨q, (x ++ω xs.flatten).take (pos (f 0)), ⟨?_, ?_⟩,
    (x ++ω xs.flatten).drop (pos (f 0)), ?_, append_take_drop _ _⟩
  · rw [← append_take, ← flatten_take hxpos (f 0)]
    exact ωLanguage.append_flatten_take_mem_add_mul_kplus hx (fun k => (hxs k).1) (f 0)
  · change _ ∈ (⨆ s ∈ na.start, na.pairLang s q : _root_.Language α)
    rw [_root_.Language.mem_biSup]
    refine ⟨ρ 0, hrun.start, ?_⟩
    rw [LTS.mem_pairLang, ← extract_eq_take, ← hf_q 0]
    exact LTS.OmegaExecution.extract_mTr hrun.trans (Nat.zero_le _)
  · rw [omegaPow_seq_prop]
    refine ⟨fun j => pos (f j) - pos (f 0), Nat.base_zero_strictMono (hpos_mono.comp hf_mono),
      Nat.sub_self _, fun j => ?_⟩
    have hle0 : pos (f 0) ≤ pos (f j) := (hpos_mono.comp hf_mono).monotone (Nat.zero_le j)
    have hle1 : pos (f 0) ≤ pos (f (j + 1)) :=
      (hpos_mono.comp hf_mono).monotone (Nat.zero_le (j + 1))
    dsimp only
    rw [extract_drop, Nat.add_sub_of_le hle0, Nat.add_sub_of_le hle1]
    refine ⟨?_, ?_⟩
    · rw [extract_append_right_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        ωLanguage.extract_flatten_cumLen hxpos (hf_mono (Nat.lt_succ_self j)).le]
      exact ωLanguage.flatten_extract_mem_kplus (fun k => (hxs k).1) (hf_mono (Nat.lt_succ_self j))
    · obtain ⟨t, ht1, ht2, htacc⟩ := hf_acc j
      exact LTS.mem_pairViaLang.mpr ⟨ρ t, htacc, (x ++ω xs.flatten).extract (pos (f j)) t,
        (x ++ω xs.flatten).extract t (pos (f (j + 1))),
        hf_q j ▸ LTS.OmegaExecution.extract_mTr hrun.trans ht1,
        hf_q (j + 1) ▸ LTS.OmegaExecution.extract_mTr hrun.trans ht2,
        append_extract_extract ht1 ht2⟩

private theorem hmul_omegaPow_inf_buchi_ge {State : Type} {α : Type u} [Inhabited α]
    (na : NA.Buchi State α) (u v : _root_.Language α) :
    (⨆ q : State,
        ((u + u * (v * v∗)) ⊓ (⨆ s ∈ na.start, na.pairLang s q)) *
          ((v * v∗) ⊓ na.pairViaLang na.accept q q)^ω) ≤
      (u * v^ω) ⊓ ωAcceptor.language na := by
  intro s hs
  change s ∈ (⨆ q : State, _ : ωLanguage α) at hs
  rw [ωLanguage.mem_iSup] at hs
  obtain ⟨q, w₀, ⟨hw₀_uv, hw₀_tr⟩, s', ⟨ys, rfl, hys⟩, rfl⟩ := hs
  have hypos : ∀ k, 0 < (ys k).length := fun k => List.length_pos_iff.mpr (hys k).2
  refine ⟨ωLanguage.append_flatten_mem_hmul_omegaPow hw₀_uv fun k => ⟨(hys k).1.1, (hys k).2⟩, ?_⟩
  change w₀ ∈ (⨆ s ∈ na.start, na.pairLang s q : _root_.Language α) at hw₀_tr
  rw [_root_.Language.mem_biSup] at hw₀_tr
  obtain ⟨q₀, hq₀_start, hq₀_mtr⟩ := hw₀_tr
  have hvia : ∀ k, ∃ r ∈ na.accept, ∃ a b sl,
      na.Execution q (ys k) q sl ∧ ∃ hlt : a.length < sl.length,
        sl[a.length]'hlt = r ∧ a ++ b = ys k := by
    intro k
    obtain ⟨r, hr, a, b, ha, hb, hab⟩ := LTS.mem_pairViaLang.mp (hys k).1.2
    obtain ⟨sl₁, hex₁⟩ := LTS.Execution.of_mTr ha
    obtain ⟨sl₂, hex₂⟩ := LTS.Execution.of_mTr hb
    have hcomp := hab ▸ hex₁.comp hex₂
    have hlt : a.length < (sl₁ ++ sl₂.tail).length := by
      rw [hcomp.length, ← hab, List.length_append]
      omega
    have hget : (sl₁ ++ sl₂.tail)[a.length]'hlt = r := by
      rw [List.getElem_append_left (hex₁.length.symm ▸ Nat.lt_succ_self _)]
      exact hex₁.last'
    exact ⟨r, hr, a, b, sl₁ ++ sl₂.tail, hcomp, hlt, hget, hab⟩
  choose rs hrs_acc as bs slsFun hsls ha_lt ha_get hab_eq using hvia
  let sls : ωSequence (List State) := ωSequence.mk slsFun
  obtain ⟨zss, hzss_exec, hzss_seg⟩ :=
    LTS.OmegaExecution.flatten_execution (ts := ωSequence.const q) (sls := sls) hsls hypos
  have hzss_get : ∀ k {j : ℕ} (hj : j < (ys k).length),
      zss (ys.cumLen k + j) = (slsFun k)[j]'((hsls k).length.symm ▸ Nat.lt_succ_of_lt hj) := by
    intro k j hj
    have hsub : j < ys.cumLen (k + 1) - ys.cumLen k := by simpa [cumLen_succ] using hj
    rw! [← zss.get_extract hsub, hzss_seg k, List.getElem_take]
    rfl
  have hzss_at_cumLen : ∀ k, zss (ys.cumLen k) = q := fun k => by
    simpa [(hsls k).start] using hzss_get k (hypos k)
  obtain ⟨xss, hxss_exec, hxss_0, -, hxss_drop⟩ :=
    LTS.OmegaExecution.append hq₀_mtr hzss_exec (hzss_at_cumLen 0)
  refine ⟨xss, ⟨by rwa [hxss_0], hxss_exec⟩, ?_⟩
  apply (drop_frequently_iff_frequently w₀.length).mp
  rw [hxss_drop, Filter.frequently_atTop]
  intro N
  rcases lt_or_ge (as N).length (ys N).length with hlt | hge
  · refine ⟨ys.cumLen N + (as N).length,
      ((cumLen_strictMono hypos).id_le N).trans (Nat.le_add_right _ _), ?_⟩
    rw [hzss_get N hlt, ha_get N]
    exact hrs_acc N
  · have heq_len : (as N).length = (ys N).length := by
      have := congrArg List.length (hab_eq N)
      rw [List.length_append] at this
      omega
    have hrq : rs N = q := by
      rw [← ha_get N]
      simpa [heq_len] using (hsls N).last'
    refine ⟨ys.cumLen (N + 1), (Nat.le_succ N).trans ((cumLen_strictMono hypos).id_le (N + 1)), ?_⟩
    rw [hzss_at_cumLen (N + 1), ← hrq]
    exact hrs_acc N

/-- [Staiger, Theorem 4.1][Staiger1997] (intersection with regular ω-languages): the ω-Kleene
closure of an AFL is closed under intersection with ω-regular languages. -/
theorem omegaKleene_inf_regular (F : AbstractFamily.{u}) {α : Type u} [Finite α] [Inhabited α]
    {p r : ωLanguage α} (hp : p ∈ F.omegaKleene α) (hr : r.IsRegular) :
    p ⊓ r ∈ F.omegaKleene α := by
  obtain ⟨State, _, na, rfl⟩ := hr
  obtain ⟨n, u, v, huv, rfl⟩ := hp
  rw [iSup_inf_eq]
  refine ωLanguage.omegaKleeneClosure_iSup_fin fun i => ?_
  rw [le_antisymm (hmul_omegaPow_inf_buchi_le na (u i) (v i))
    (hmul_omegaPow_inf_buchi_ge na (u i) (v i))]
  refine ωLanguage.omegaKleeneClosure_iSup_fin fun q =>
    ωLanguage.hmul_omegaPow_mem_omegaKleeneClosure
      (F.inf_regular (F.add (huv i).1 (F.mul (huv i).1 (F.kplus (huv i).2)))
        (IsRegular.iSup fun _ _ => LTS.pairLang_regular))
      (F.inf_regular (F.kplus (huv i).2) LTS.pairViaLang_regular)

private abbrev HomCut {α β : Type u} (h : _root_.Language.Hom α β) :=
  Σ a : α, Fin (h [a]).length

private def homCutPref {α β : Type u} {h : _root_.Language.Hom α β} (c : HomCut h) : List β :=
  (h [c.1]).take c.2

private def homCutSuff {α β : Type u} {h : _root_.Language.Hom α β} (c : HomCut h) : List β :=
  (h [c.1]).drop c.2

private theorem homCut_pref_append_suff {α β : Type u} {h : _root_.Language.Hom α β}
    (c : HomCut h) : homCutPref c ++ homCutSuff c = h [c.1] :=
  List.take_append_drop c.2 (h [c.1])

private theorem homCut_suff_ne_nil {α β : Type u} {h : _root_.Language.Hom α β}
    (c : HomCut h) : homCutSuff c ≠ [] := by
  intro hnil
  have := List.drop_eq_nil_iff.mp hnil
  omega

private theorem hom_eq_map_fst {α β : Type u} {γ : Type*} (h : _root_.Language.Hom α β)
    (g : _root_.Language.Hom (α × γ) β) (p : γ → Prop)
    (hg : ∀ x : α × γ, p x.2 → g [x] = h [x.1]) :
    ∀ ms : List (α × γ), (∀ x ∈ ms, p x.2) → g ms = h (ms.map Prod.fst) := by
  intro ms hms
  induction ms with
  | nil => simp
  | cons x ms ih =>
    rw [g.map_cons, List.map_cons, h.map_cons, hg x (hms x List.mem_cons_self),
      ih fun y hy => hms y (List.mem_cons_of_mem _ hy)]

private theorem mem_head_tail_lang_of_afl (F : AbstractFamily.{u}) {α β : Type u}
    [Finite α] [Finite β] (h : _root_.Language.Hom α β) (l : _root_.Language β) (hl : F.mem l)
    (P : α → Prop) (first : α → List β) (suf : List β) :
    F.mem ({w : List α | ∃ a z, P a ∧ w = a :: z ∧ first a ++ h z ++ suf ∈ l} :
      _root_.Language α) := by
  let g : _root_.Language.Hom (α × Bool × Bool) β :=
    _root_.Language.Hom.lift fun x =>
      match x.2 with
      | (false, false) => h [x.1]
      | (true, false) => first x.1
      | (false, true) => h [x.1] ++ suf
      | (true, true) => first x.1 ++ suf
  let π : _root_.Language.Hom (α × Bool × Bool) α := _root_.Language.Hom.lift fun x => [x.1]
  let R_mid : _root_.Language (α × Bool × Bool) := {w | ∀ x ∈ w, x.2 = (false, false)}
  let R : _root_.Language (α × Bool × Bool) :=
    (⨆ a ∈ {a | P a}, {[(a, true, true)]}) +
      ((⨆ a ∈ {a | P a}, {[(a, true, false)]}) * R_mid *
        (⨆ b ∈ (Set.univ : Set α), {[(b, false, true)]}))
  have hπ_eps : IsEpsFree π := fun x => by simp [π, _root_.Language.Hom.lift_eq_flatMap]
  have hR_reg : R.IsRegular :=
    Cslib.Language.IsRegular.add
      (Cslib.Language.IsRegular.iSup fun a _ => Cslib.Language.IsRegular.singleton _)
      (Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul
          (Cslib.Language.IsRegular.iSup fun a _ => Cslib.Language.IsRegular.singleton _)
          (Cslib.Language.IsRegular.setOf_forall_mem _))
        (Cslib.Language.IsRegular.iSup fun b _ => Cslib.Language.IsRegular.singleton _))
  have hg_mid := hom_eq_map_fst h g (· = (false, false)) fun x hx => by
    simp [g, _root_.Language.Hom.lift_eq_flatMap, hx]
  have heq : (l.preimage g ⊓ R).image π =
      {w : List α | ∃ a z, P a ∧ w = a :: z ∧ first a ++ h z ++ suf ∈ l} := by
    ext w
    simp only [_root_.Language.mem_image, _root_.Language.mem_inf, _root_.Language.mem_preimage]
    constructor
    · rintro ⟨ys, ⟨hgys, hRys⟩, rfl⟩
      rcases hRys with hR1 | hR2
      · change ys ∈ (⨆ a ∈ {a | P a}, {[(a, true, true)]} : _root_.Language _) at hR1
        rw [_root_.Language.mem_biSup] at hR1
        obtain ⟨a, ha, rfl⟩ := hR1
        exact ⟨a, [], ha, by simp [π, _root_.Language.Hom.lift_eq_flatMap],
          by simpa [g, _root_.Language.Hom.lift_eq_flatMap] using hgys⟩
      · obtain ⟨ps, hps, ts, hts, rfl⟩ := _root_.Language.mem_mul.mp hR2
        obtain ⟨hd, hhd, ms, hms, rfl⟩ := _root_.Language.mem_mul.mp hps
        rw [_root_.Language.mem_biSup] at hhd hts
        obtain ⟨a, ha, rfl⟩ := hhd
        obtain ⟨b, -, rfl⟩ := hts
        refine ⟨a, ms.map Prod.fst ++ [b], ha,
          by simp [π, _root_.Language.Hom.lift_eq_flatMap, ← List.map_eq_flatMap], ?_⟩
        rw [g.map_append, g.map_append, hg_mid ms hms] at hgys
        simpa [g, _root_.Language.Hom.lift_eq_flatMap, h.map_append, List.append_assoc] using hgys
    · rintro ⟨a, z, ha, rfl, hmem⟩
      rcases eq_or_ne z [] with rfl | hz_ne
      · refine ⟨[(a, true, true)], ⟨by simpa [g, _root_.Language.Hom.lift_eq_flatMap] using hmem,
          Or.inl ((_root_.Language.mem_biSup _ _ _).mpr ⟨a, ha, rfl⟩)⟩,
          by simp [π, _root_.Language.Hom.lift_eq_flatMap]⟩
      · let z' := z.dropLast
        let b := z.getLast hz_ne
        have hz_eq : z' ++ [b] = z := List.dropLast_append_getLast hz_ne
        let ms := z'.map fun x => (x, false, false)
        refine ⟨[(a, true, false)] ++ ms ++ [(b, false, true)], ⟨?_, ?_⟩, ?_⟩
        · rw [g.map_append, g.map_append, hg_mid ms (by simp [ms])]
          have hfst : ms.map Prod.fst = z' := by simp [ms, Function.comp_def]
          rw [hfst]
          have hg1 : g [(a, true, false)] = first a := by
            simp [g, _root_.Language.Hom.lift_eq_flatMap]
          have hg2 : g [(b, false, true)] = h [b] ++ suf := by
            simp [g, _root_.Language.Hom.lift_eq_flatMap]
          rw [hg1, hg2, ← List.append_assoc, List.append_assoc (first a), ← h.map_append, hz_eq]
          exact hmem
        · refine Or.inr (_root_.Language.mem_mul.mpr ⟨[(a, true, false)] ++ ms,
            _root_.Language.mem_mul.mpr ⟨[(a, true, false)],
              (_root_.Language.mem_biSup _ _ _).mpr ⟨a, ha, rfl⟩, ms, ?_, rfl⟩,
            [(b, false, true)],
            (_root_.Language.mem_biSup _ _ _).mpr ⟨b, Set.mem_univ b, rfl⟩, rfl⟩)
          change ∀ x ∈ ms, x.2 = (false, false)
          simp [ms]
        · simpa [π, _root_.Language.Hom.lift_eq_flatMap, ← List.map_eq_flatMap, ms,
            Function.comp_def] using hz_eq
  rw [← heq]
  exact F.image_epsFree π hπ_eps (F.inf_regular (F.preimage g hl) hR_reg)

private def homCutPrefixLang {α β : Type u} (h : _root_.Language.Hom α β)
    (u v : _root_.Language β) (c : HomCut h) : _root_.Language α :=
  {w : List α | h w ++ homCutPref c ∈ u + u * (v * v∗)}

private def homCutLoopLang {α β : Type u} (h : _root_.Language.Hom α β)
    (v : _root_.Language β) (c : HomCut h) : _root_.Language α :=
  {w : List α | ∃ z : List α, w = c.1 :: z ∧ homCutSuff c ++ h z ++ homCutPref c ∈ v * v∗}

private theorem homPreimage_hmul_omegaPow_le {α β : Type u} [Finite α] [Inhabited α] [Inhabited β]
    (h : _root_.Language.Hom α β) (u v : _root_.Language β) :
    homPreimage h (u * v^ω) ≤
      ⨆ c : HomCut h, homCutPrefixLang h u v c * (homCutLoopLang h v c)^ω := by
  rintro s ⟨t, ⟨x, hx, t', ⟨xs, rfl, hxs⟩, rfl⟩, hmaps⟩
  change s ∈ (⨆ c : HomCut h, _ : ωLanguage α)
  rw [ωLanguage.mem_iSup]
  have hxpos : ∀ k, 0 < (xs k).length := fun k => List.length_pos_iff.mpr (hxs k).2
  let pos : ℕ → ℕ := fun k => x.length + xs.cumLen k
  have hpos_mono : StrictMono pos := strictMono_nat_of_lt_succ fun k => by
    have := hxpos k
    simp only [pos, cumLen_succ]
    omega
  have hidx_ex : ∀ k, ∃ i, pos k < (h (s.take (i + 1))).length := fun k => by
    obtain ⟨n, hn⟩ := hmaps.2 (pos k + 1)
    exact ⟨n, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hn) (hom_length_mono h s (Nat.le_succ n))⟩
  let idx : ℕ → ℕ := fun k => Nat.find (hidx_ex k)
  have hidx_lt : ∀ k, pos k < (h (s.take (idx k + 1))).length := fun k => Nat.find_spec (hidx_ex k)
  have hidx_le : ∀ k, (h (s.take (idx k))).length ≤ pos k := fun k => by
    cases hi : idx k with
    | zero => simp
    | succ m =>
      have hmin := Nat.find_min (hidx_ex k) (show m < idx k by omega)
      omega
  let cut : ℕ → HomCut h := fun k =>
    ⟨s (idx k), ⟨pos k - (h (s.take (idx k))).length, by
      have h1 := hidx_le k
      have h2 := hidx_lt k
      rw [take_succ', h.map_append, List.length_append] at h2
      omega⟩⟩
  have hcut_eq : ∀ k, h (s.take (idx k)) ++ homCutPref (cut k) =
      (x ++ω xs.flatten).take (pos k) := by
    intro k
    have htake := congrArg (List.take (pos k)) (hmaps.1 (idx k + 1))
    rw [take_take, Nat.min_eq_right (hidx_lt k).le, take_succ', h.map_append, List.take_append,
      List.take_of_length_le (hidx_le k)] at htake
    exact htake
  obtain ⟨c, f, hf_mono, hf_c, hf_idx⟩ := exists_subseq_of_finite cut
    (R := fun k k' => idx k < idx k') fun k =>
      ⟨(h (s.take (idx k + 1))).length, fun k' hk' => by
        by_contra hle
        push Not at hle
        have h1 := hom_length_mono h s (show idx k' + 1 ≤ idx k + 1 by omega)
        have h2 := hidx_lt k'
        have h3 : k' ≤ pos k' := hpos_mono.id_le k'
        omega⟩
  have hf_idx_mono : StrictMono (fun j => idx (f j)) := strictMono_nat_of_lt_succ hf_idx
  refine ⟨c, s.take (idx (f 0)), ?_, s.drop (idx (f 0)), ?_, append_take_drop _ _⟩
  · change h (s.take (idx (f 0))) ++ homCutPref c ∈ u + u * (v * v∗)
    rw [← hf_c 0, hcut_eq (f 0), ← append_take, ← flatten_take hxpos (f 0)]
    exact ωLanguage.append_flatten_take_mem_add_mul_kplus hx (fun k => (hxs k).1) (f 0)
  · rw [omegaPow_seq_prop]
    refine ⟨fun j => idx (f j) - idx (f 0), Nat.base_zero_strictMono hf_idx_mono,
      Nat.sub_self _, fun j => ?_⟩
    have hle0 := hf_idx_mono.monotone (Nat.zero_le j)
    have hle1 := hf_idx_mono.monotone (Nat.zero_le (j + 1))
    rw [extract_drop, Nat.add_sub_of_le hle0, Nat.add_sub_of_le hle1]
    let z := s.extract (idx (f j) + 1) (idx (f (j + 1)))
    have hcons : s.extract (idx (f j)) (idx (f (j + 1))) = c.1 :: z := by
      rw [← congrArg Sigma.fst (hf_c j), ← List.singleton_append]
      have h1 : [s (idx (f j))] = s.extract (idx (f j)) (idx (f j) + 1) := by
        simp [extract_eq_drop_take, take_one]
      rw [h1, append_extract_extract (Nat.le_succ _) (hf_idx j)]
    refine ⟨z, hcons, ?_⟩
    have htake_j1 : s.take (idx (f (j + 1))) = s.take (idx (f j)) ++ (c.1 :: z) := by
      rw [← hcons, ← extract_eq_take, ← extract_eq_take,
        append_extract_extract (Nat.zero_le _) (hf_idx j).le]
    have hlhs : h (s.take (idx (f (j + 1)))) ++ homCutPref c =
        (x ++ω xs.flatten).take (pos (f j)) ++ (homCutSuff c ++ h z ++ homCutPref c) := by
      rw [htake_j1, h.map_append, h.map_cons, ← homCut_pref_append_suff c]
      have hc_j := hf_c j ▸ hcut_eq (f j)
      simp only [List.append_assoc]
      rw [← List.append_assoc (h (s.take (idx (f j)))), hc_j]
    have hrhs : h (s.take (idx (f (j + 1)))) ++ homCutPref c =
        (x ++ω xs.flatten).take (pos (f j)) ++
          (x ++ω xs.flatten).extract (pos (f j)) (pos (f (j + 1))) := by
      rw [← hf_c (j + 1), hcut_eq (f (j + 1)), ← extract_eq_take, ← extract_eq_take,
        append_extract_extract (Nat.zero_le _) (hpos_mono (hf_mono (Nat.lt_succ_self j))).le]
    rw [List.append_cancel_left (hlhs.symm.trans hrhs),
      extract_append_right_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      ωLanguage.extract_flatten_cumLen hxpos (hf_mono (Nat.lt_succ_self j)).le]
    exact ωLanguage.flatten_extract_mem_kplus (fun k => (hxs k).1) (hf_mono (Nat.lt_succ_self j))

private theorem homPreimage_hmul_omegaPow_ge {α β : Type u} [Inhabited α] [Inhabited β]
    (h : _root_.Language.Hom α β) (u v : _root_.Language β) :
    (⨆ c : HomCut h, homCutPrefixLang h u v c * (homCutLoopLang h v c)^ω) ≤
      homPreimage h (u * v^ω) := by
  intro s hs
  change s ∈ (⨆ c : HomCut h, _ : ωLanguage α) at hs
  rw [ωLanguage.mem_iSup] at hs
  obtain ⟨c, w₀, hw₀, s', ⟨zs, rfl, hzs⟩, rfl⟩ := hs
  choose tails hzs_eq htails_mem using fun k => (hzs k).1
  have hzpos : ∀ k, 0 < (zs k).length := fun k => List.length_pos_iff.mpr (hzs k).2
  let ys : ωSequence (List β) := ωSequence.mk fun k => homCutSuff c ++ h (tails k) ++ homCutPref c
  have hypos : ∀ k, 0 < (ys k).length := fun k => by
    have : 0 < (homCutSuff c).length := List.length_pos_iff.mpr (homCut_suff_ne_nil c)
    simp only [ys, get_fun, List.length_append]
    omega
  let t : ωSequence β := (h w₀ ++ homCutPref c) ++ω ys.flatten
  refine ⟨t, ωLanguage.append_flatten_mem_hmul_omegaPow hw₀ fun k =>
    ⟨htails_mem k, List.length_pos_iff.mp (hypos k)⟩, ?_⟩
  · have hind : ∀ m, h ((w₀ ++ω zs.flatten).take (w₀.length + zs.cumLen m)) ++ homCutPref c =
        t.take ((h w₀ ++ homCutPref c).length + ys.cumLen m) := by
      intro m
      induction m with
      | zero =>
        dsimp only [t]
        rw [cumLen_zero, cumLen_zero, Nat.add_zero, Nat.add_zero,
          take_append_of_le_length w₀.length w₀ zs.flatten le_rfl, List.take_length,
          take_append_of_le_length _ (h w₀ ++ homCutPref c) ys.flatten le_rfl, List.take_length]
      | succ m ih =>
        have htake_s : (w₀ ++ω zs.flatten).take (w₀.length + zs.cumLen (m + 1)) =
            (w₀ ++ω zs.flatten).take (w₀.length + zs.cumLen m) ++ zs m := by
          rw [← append_take, ← append_take, ← flatten_take hzpos (m + 1),
            ← flatten_take hzpos m, take_succ', List.flatten_append, List.flatten_singleton,
            List.append_assoc]
        have htake_t : t.take ((h w₀ ++ homCutPref c).length + ys.cumLen (m + 1)) =
            t.take ((h w₀ ++ homCutPref c).length + ys.cumLen m) ++ ys m := by
          simp only [t, ← append_take, ← flatten_take hypos (m + 1), ← flatten_take hypos m,
            take_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
        rw [htake_s, h.map_append, hzs_eq m, h.map_cons, ← homCut_pref_append_suff c, htake_t,
          ← ih]
        simp [ys, List.append_assoc]
    refine ⟨fun n => ?_, fun m => ⟨w₀.length + zs.cumLen m, ?_⟩⟩
    · have hle : n ≤ w₀.length + zs.cumLen n := by
        have hn : n ≤ zs.cumLen n := (cumLen_strictMono hzpos).id_le n
        omega
      obtain ⟨r, hr⟩ := (take_prefix n (w₀.length + zs.cumLen n) (w₀ ++ω zs.flatten)).mpr hle
      have hpref : h ((w₀ ++ω zs.flatten).take n) <+:
          t.take ((h w₀ ++ homCutPref c).length + ys.cumLen n) := by
        refine ⟨h r ++ homCutPref c, ?_⟩
        rw [← List.append_assoc, ← h.map_append, hr, hind n]
      exact ωLanguage.list_prefix_eq_take hpref
    · have hlen := congrArg List.length (hind m)
      rw [List.length_append, length_take, List.length_append] at hlen
      have hym : m ≤ ys.cumLen m := (cumLen_strictMono hypos).id_le m
      have hlen' : (h ((w₀ ++ω zs.flatten).take (w₀.length + zs.cumLen m))).length =
          (h w₀).length + ys.cumLen m := by omega
      change m ≤ (h ((w₀ ++ω zs.flatten).take (w₀.length + zs.cumLen m))).length
      omega

/-- [Staiger, Theorem 4.1][Staiger1997] (inverse homomorphism): the ω-Kleene closure of an AFL
is closed under inverse homomorphisms (including erasing homomorphisms). -/
theorem omegaKleene_homPreimage (F : AbstractFamily.{u}) {α β : Type u}
    [Finite α] [Inhabited α] [Finite β] [Inhabited β] (h : _root_.Language.Hom α β)
    {p : ωLanguage β} (hp : p ∈ F.omegaKleene β) :
    homPreimage h p ∈ F.omegaKleene α := by
  obtain ⟨n, u, v, huv, rfl⟩ := hp
  rw [ωLanguage.homPreimage_iSup]
  refine ωLanguage.omegaKleeneClosure_iSup_fin fun i => ?_
  rw [le_antisymm (homPreimage_hmul_omegaPow_le h (u i) (v i))
    (homPreimage_hmul_omegaPow_ge h (u i) (v i))]
  refine ωLanguage.omegaKleeneClosure_iSup_fin fun c => ?_
  let A_pos : _root_.Language α :=
    {w | ∃ a z, True ∧ w = a :: z ∧ h [a] ++ h z ++ homCutPref c ∈ u i + u i * (v i * (v i)∗)}
  let B : _root_.Language α := homCutLoopLang h (v i) c
  have hA_pos : F.mem A_pos := mem_head_tail_lang_of_afl F h _
    (F.add (huv i).1 (F.mul (huv i).1 (F.kplus (huv i).2))) (fun _ => True) (fun a => h [a])
    (homCutPref c)
  have hB : F.mem B := by
    have hmem := mem_head_tail_lang_of_afl F h _ (F.kplus (huv i).2)
      (· = c.1) (fun _ => homCutSuff c) (homCutPref c)
    have hBeq : B = {w | ∃ a z, a = c.1 ∧ w = a :: z ∧
        homCutSuff c ++ h z ++ homCutPref c ∈ v i * (v i)∗} := by
      ext w
      simp [B, homCutLoopLang]
    exact hBeq ▸ hmem
  by_cases hnil : homCutPref c ∈ u i + u i * (v i * (v i)∗)
  · have hA_eq : homCutPrefixLang h (u i) (v i) c = A_pos + 1 := by
      ext w
      change h w ++ homCutPref c ∈ u i + u i * (v i * (v i)∗) ↔
        (∃ a z, True ∧ w = a :: z ∧ h [a] ++ h z ++ homCutPref c ∈ u i + u i * (v i * (v i)∗)) ∨
          w = []
      cases w with
      | nil => exact ⟨fun _ => Or.inr rfl, fun _ => by simpa using hnil⟩
      | cons a z =>
        rw [h.map_cons]
        simp
    rw [hA_eq, add_hmul, one_hmul]
    nth_rw 2 [← hmul_omegaPow_eq_omegaPow B]
    rw [← add_hmul]
    exact ωLanguage.hmul_omegaPow_mem_omegaKleeneClosure (F.add hA_pos hB) hB
  · have hA_eq : homCutPrefixLang h (u i) (v i) c = A_pos := by
      ext w
      change h w ++ homCutPref c ∈ u i + u i * (v i * (v i)∗) ↔
        ∃ a z, True ∧ w = a :: z ∧ h [a] ++ h z ++ homCutPref c ∈ u i + u i * (v i * (v i)∗)
      cases w with
      | nil =>
        exact ⟨fun hm => absurd (by simpa using hm) hnil, fun ⟨_, _, _, h, _⟩ => nomatch h⟩
      | cons a z =>
        rw [h.map_cons]
        simp
    rw [hA_eq]
    exact ωLanguage.hmul_omegaPow_mem_omegaKleeneClosure hA_pos hB

end AbstractFamily

/-! ### Non-vacuity and boundary witnesses -/

/-- The family of ε-free regular languages is a non-full `AbstractFamily`, witnessing that the
fullness hypothesis of `AbstractFamily.omegaKleene_homImage` is strictly stronger than being an
AFL. -/
private example : ∃ F : AbstractFamily.{0}, ¬ F.IsFull := by
  let F : AbstractFamily.{0} :=
    { mem := fun l => l.IsRegular ∧ [] ∉ l
      add := fun h₁ h₂ => ⟨Cslib.Language.IsRegular.add h₁.1 h₂.1, fun h => h.elim h₁.2 h₂.2⟩
      mul := fun h₁ h₂ => ⟨Cslib.Language.IsRegular.mul h₁.1 h₂.1, by
        rintro ⟨x, hx, y, _, hxy⟩
        exact h₁.2 ((List.append_eq_nil_iff.mp hxy).1 ▸ hx)⟩
      kplus := fun h => ⟨Cslib.Language.IsRegular.mul h.1 (Cslib.Language.IsRegular.kstar h.1), by
        rintro ⟨x, hx, y, _, hxy⟩
        exact h.2 ((List.append_eq_nil_iff.mp hxy).1 ▸ hx)⟩
      image_epsFree := fun h hh _ hl => ⟨Cslib.Language.IsRegular.image h hl.1, by
        rintro ⟨w, hw, hnil⟩
        exact hl.2 (isEpsFree_iff_eq_nil.mp hh w hnil ▸ hw)⟩
      preimage := fun h _ hl =>
        ⟨Cslib.Language.IsRegular.preimage h hl.1, fun hnil => hl.2 (by simpa using hnil)⟩
      inf_regular := fun hl hr => ⟨Cslib.Language.IsRegular.inf hl.1 hr, fun h => hl.2 h.1⟩ }
  refine ⟨F, fun hfull => ?_⟩
  let h : _root_.Language.Hom Unit Unit := _root_.Language.Hom.lift fun _ => []
  have hmem : F.mem ({[()]} : _root_.Language Unit) := ⟨Cslib.Language.IsRegular.char (), by simp⟩
  exact (hfull h hmem).2 ⟨[()], rfl, by simp [h, _root_.Language.Hom.lift_eq_flatMap]⟩

/-- An erasing homomorphism drops ω-words erased to finite words under `homImage` while retaining
infinite images. -/
private example :
    let h : _root_.Language.Hom Bool Unit :=
      _root_.Language.Hom.lift fun b => if b then [()] else []
    homImage h (({[false]} : _root_.Language Bool)^ω ⊔ ({[true]} : _root_.Language Bool)^ω) =
      ({[()]} : _root_.Language Unit)^ω := by
  intro h
  have hsup : homImage h (({[false]} : _root_.Language Bool)^ω ⊔
      ({[true]} : _root_.Language Bool)^ω) =
      homImage h (({[false]} : _root_.Language Bool)^ω) ⊔
        homImage h (({[true]} : _root_.Language Bool)^ω) := by
    apply mem_ext
    intro t
    simp only [mem_homImage, ωLanguage.mem_sup]
    exact ⟨fun ⟨s, hs, ht⟩ => hs.elim (fun h1 => Or.inl ⟨s, h1, ht⟩) (fun h2 => Or.inr ⟨s, h2, ht⟩),
      fun ht => ht.elim (fun ⟨s, h1, ht⟩ => ⟨s, Or.inl h1, ht⟩)
        (fun ⟨s, h2, ht⟩ => ⟨s, Or.inr h2, ht⟩)⟩
  rw [hsup, ← one_hmul (p := ({[false]} : _root_.Language Bool)^ω),
    ← one_hmul (p := ({[true]} : _root_.Language Bool)^ω),
    homImage_hmul_omegaPow, homImage_hmul_omegaPow, _root_.Language.image_one,
    one_hmul, one_hmul, _root_.Language.image_singleton, _root_.Language.image_singleton]
  have hf : h [false] = [] := by simp [h, _root_.Language.Hom.lift_eq_flatMap]
  have ht : h [true] = [()] := by simp [h, _root_.Language.Hom.lift_eq_flatMap]
  rw [hf, ht]
  have h1 : ({[]} : _root_.Language Unit) = 1 := rfl
  rw [h1, one_omegaPow, bot_sup_eq]

end Cslib.Language
