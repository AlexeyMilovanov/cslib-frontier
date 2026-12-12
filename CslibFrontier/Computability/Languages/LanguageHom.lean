/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/LanguageHom.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Word morphisms, free-monoid homomorphisms, and language substitutions

This file extends `Cslib.Computability.Languages.LanguageHom` with composition, iteration,
equivalence with Mathlib's `FreeMonoid` homomorphisms, non-erasing (propagating) and coding
predicates, and general substitutions `τ : α → Language β` lifted via `FreeMonoid.lift` into the
`Language β` semiring [KariRozenbergSalomaa1997, §2.1].

## Main definitions

* `Language.Hom.id`, `Language.Hom.comp`, `Language.Hom.instMonoid`: identity, composition, and
  endomorphism monoid structure on `Language.Hom`.
* `Language.Hom.equivFreeMonoidHom`: equivalence between `Language.Hom α β` and
  `FreeMonoid α →* FreeMonoid β`.
* `Language.Hom.IsPropagating`, `Language.Hom.IsCoding`: non-erasing (`h [a] ≠ []`) and
  letter-to-letter (`(h [a]).length = 1`) word morphisms.
* `Language.substWord`: action of a substitution `τ : α → Language β` on words via
  `FreeMonoid.lift τ`.
* `Language.subst`: action of a substitution `τ : α → Language β` on languages as a semiring
  homomorphism `Language α →+* Language β`.

## Main results

* `Language.Hom.pow_apply`, `Language.Hom.iterate_nil`, `Language.Hom.iterate_append`,
  `Language.Hom.equivFreeMonoidHom_iterate`: iterates `h^[n]` agree with monoid powers `h ^ n`
  and with iterates of the corresponding `FreeMonoid` endomorphism.
* `Language.Hom.apply_eq_nil_iff`, `Language.Hom.IsPropagating.length_le`,
  `Language.Hom.IsPropagating.monotone_length_iterate`, `Language.Hom.length_iterate_le_mul_pow`:
  erasing and length-growth behavior of word morphisms and their iterates.
* `Language.map_eq_image_lift`: Mathlib's `Language.map` coincides with CSLib's `Language.image`
  along the lifted letter-to-singleton homomorphism.
* `Language.mem_substWord_iff`, `Language.nil_mem_substWord_iff`: parallel letter-by-letter
  characterization of `substWord`, including erasing rules.
* `Language.substWord_singleton_hom`, `Language.subst_singleton_hom`, `Language.subst_comp`,
  `Language.subst_kstar`, `Language.subst_finite`: deterministic specialization, composition,
  Kleene star, and finiteness preservation for substitutions.

## References

* [L. Kari, G. Rozenberg and A. Salomaa, *L Systems*][KariRozenbergSalomaa1997]
-/

public section

namespace Language

open scoped Computability

variable {α β γ : Type*}

namespace Hom

/-- The identity word morphism. -/
@[expose] def id : Hom α α where
  toFun := _root_.id
  map_nil' := rfl
  map_append' _ _ := rfl

/-- Composition of word morphisms. -/
@[expose] def comp (g : Hom β γ) (f : Hom α β) : Hom α γ where
  toFun := g ∘ f
  map_nil' := by simp
  map_append' as bs := by simp

@[simp] theorem id_apply (w : List α) : (Hom.id : Hom α α) w = w := rfl

@[simp] theorem comp_apply (g : Hom β γ) (f : Hom α β) (w : List α) :
    (g.comp f) w = g (f w) := rfl

@[simp] theorem comp_id (f : Hom α β) : f.comp Hom.id = f := by
  ext w; rfl

@[simp] theorem id_comp (f : Hom α β) : Hom.id.comp f = f := by
  ext w; rfl

theorem comp_assoc {δ : Type*} (h : Hom γ δ) (g : Hom β γ) (f : Hom α β) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext w; rfl

/-- Word endomorphisms form a monoid under composition. -/
instance instMonoid : Monoid (Hom α α) where
  one := Hom.id
  mul := Hom.comp
  one_mul := id_comp
  mul_one := comp_id
  mul_assoc := comp_assoc

@[simp] theorem one_apply (w : List α) : (1 : Hom α α) w = w := rfl

@[simp] theorem mul_apply (f g : Hom α α) (w : List α) : (f * g) w = f (g w) := rfl

/-- Every word morphism acts on a word by `List.flatMap` of its images on singletons. -/
theorem apply_eq_flatMap (h : Hom α β) (w : List α) : h w = w.flatMap (fun a => h [a]) :=
  congrArg (fun φ : Hom α β => φ w) (Hom.lift.apply_symm_apply h).symm

/-- Monoid powers of a word endomorphism coincide with `Function.iterate`. -/
theorem pow_apply (h : Hom α α) (n : ℕ) (w : List α) : (h ^ n) w = h^[n] w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, ih, Function.iterate_succ_apply']

@[simp] theorem iterate_nil (h : Hom α α) (n : ℕ) : h^[n] [] = [] := by
  rw [← pow_apply, map_nil]

theorem iterate_append (h : Hom α α) (n : ℕ) (u v : List α) :
    h^[n] (u ++ v) = h^[n] u ++ h^[n] v := by
  simp only [← pow_apply, map_append]

theorem iterate_cons (h : Hom α α) (n : ℕ) (a : α) (u : List α) :
    h^[n] (a :: u) = h^[n] [a] ++ h^[n] u := by
  rw [← List.singleton_append, iterate_append]

theorem iterate_eq_flatMap (h : Hom α α) (n : ℕ) (w : List α) :
    h^[n] w = w.flatMap (fun a => h^[n] [a]) := by
  simpa only [pow_apply] using (h ^ n).apply_eq_flatMap w

/-- Equivalence between `Language.Hom α β` and Mathlib's `FreeMonoid α →* FreeMonoid β`. -/
@[expose] def equivFreeMonoidHom : Hom α β ≃ (FreeMonoid α →* FreeMonoid β) where
  toFun h :=
    { toFun := fun w => FreeMonoid.ofList (h w.toList)
      map_one' := by simp [FreeMonoid.toList_one, map_nil]
      map_mul' := fun u v => by simp [FreeMonoid.toList_mul, map_append] }
  invFun φ :=
    { toFun := fun w => (φ (FreeMonoid.ofList w)).toList
      map_nil' := by simp [FreeMonoid.ofList_nil]
      map_append' := fun u v => by simp [FreeMonoid.ofList_append] }
  left_inv h := by ext w; rfl
  right_inv φ := FreeMonoid.hom_eq fun _ => rfl

@[simp] theorem equivFreeMonoidHom_apply (h : Hom α β) (w : FreeMonoid α) :
    h.equivFreeMonoidHom w = FreeMonoid.ofList (h w.toList) := rfl

@[simp] theorem equivFreeMonoidHom_symm_apply (φ : FreeMonoid α →* FreeMonoid β) (w : List α) :
    equivFreeMonoidHom.symm φ w = (φ (FreeMonoid.ofList w)).toList := rfl

@[simp] theorem equivFreeMonoidHom_id :
    (Hom.id : Hom α α).equivFreeMonoidHom = MonoidHom.id (FreeMonoid α) := by
  ext a; rfl

theorem equivFreeMonoidHom_comp (g : Hom β γ) (f : Hom α β) :
    (g.comp f).equivFreeMonoidHom = g.equivFreeMonoidHom.comp f.equivFreeMonoidHom := by
  ext a; rfl

/-- Iterating a word endomorphism matches iterating the corresponding `FreeMonoid` endomorphism. -/
theorem equivFreeMonoidHom_iterate (h : Hom α α) (n : ℕ) (w : List α) :
    (h.equivFreeMonoidHom)^[n] (FreeMonoid.ofList w) = FreeMonoid.ofList (h^[n] w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

/-- A word is erased by `h` if and only if every letter occurring in it is erased by `h`. -/
theorem apply_eq_nil_iff (h : Hom α β) (w : List α) : h w = [] ↔ ∀ a ∈ w, h [a] = [] := by
  rw [apply_eq_flatMap, List.flatMap_eq_nil_iff]

/-- A word morphism is propagating (non-erasing) when it maps no letter to the empty word. -/
@[expose] def IsPropagating (h : Hom α β) : Prop := ∀ a, h [a] ≠ []

/-- A word morphism is a coding (letter-to-letter) when every letter maps to a one-letter word. -/
@[expose] def IsCoding (h : Hom α β) : Prop := ∀ a, (h [a]).length = 1

theorem IsCoding.isPropagating {h : Hom α β} (hh : h.IsCoding) : h.IsPropagating := fun a hnil => by
  have := hh a
  simp [hnil] at this

theorem IsCoding.length_eq {h : Hom α β} (hh : h.IsCoding) (w : List α) :
    (h w).length = w.length := by
  induction w with
  | nil => simp
  | cons a u ih => rw [map_cons, List.length_append, hh a, ih, List.length_cons, Nat.add_comm]

theorem IsPropagating.length_le {h : Hom α β} (hh : h.IsPropagating) (w : List α) :
    w.length ≤ (h w).length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [map_cons, List.length_append, List.length_cons]
    have hpos : 1 ≤ (h [a]).length := List.length_pos_iff.mpr (hh a)
    omega

theorem IsPropagating.eq_nil_iff {h : Hom α β} (hh : h.IsPropagating) (w : List α) :
    h w = [] ↔ w = [] := by
  rw [apply_eq_nil_iff]
  exact ⟨fun h0 => List.eq_nil_iff_forall_not_mem.mpr fun a ha => hh a (h0 a ha),
    fun hw a ha => absurd (hw ▸ ha) List.not_mem_nil⟩

theorem IsPropagating.comp {g : Hom β γ} {f : Hom α β} (hg : g.IsPropagating)
    (hf : f.IsPropagating) : (g.comp f).IsPropagating := fun a => by
  rw [comp_apply, ne_eq, hg.eq_nil_iff]
  exact hf a

theorem IsPropagating.pow {h : Hom α α} (hh : h.IsPropagating) (n : ℕ) :
    (h ^ n).IsPropagating := by
  induction n with
  | zero => intro a; simp
  | succ n ih => rw [pow_succ']; exact hh.comp ih

/-- For a propagating word endomorphism, the lengths of iterates form a monotone sequence. -/
theorem IsPropagating.monotone_length_iterate {h : Hom α α} (hh : h.IsPropagating) (w : List α) :
    Monotone (fun n => (h^[n] w).length) :=
  monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact hh.length_le (h^[n] w)

/-- If every letter image has length at most `K`, then `(h w).length ≤ w.length * K`. -/
theorem length_apply_le_mul {h : Hom α β} {K : ℕ} (hK : ∀ a, (h [a]).length ≤ K) (w : List α) :
    (h w).length ≤ w.length * K := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [map_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hK a
    omega

/-- Exponential length upper bound for iterates of a word endomorphism with image lengths `≤ K`. -/
theorem length_iterate_le_mul_pow {h : Hom α α} {K : ℕ} (hK : ∀ a, (h [a]).length ≤ K)
    (w : List α) (n : ℕ) : (h^[n] w).length ≤ w.length * K ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← Nat.mul_assoc]
    exact (length_apply_le_mul hK (h^[n] w)).trans (Nat.mul_le_mul_right K ih)

end Hom

/-- Mathlib's `Language.map` along a letter map `f` coincides with CSLib's `Language.image` along
the induced singleton-word homomorphism. -/
theorem map_eq_image_lift (f : α → β) (L : Language α) :
    L.map f = L.image (Hom.lift fun a => [f a]) := by
  ext w
  rw [mem_image]
  exact exists_congr fun u => and_congr_right fun _ => by
    rw [Hom.lift_eq_flatMap, ← List.map_eq_flatMap]

/-! ### Substitutions on words and languages -/

/-- The action of a substitution `τ : α → Language β` on a word, obtained by lifting `τ` along
`FreeMonoid.lift` into the monoid `(Language β, *, 1)`. -/
@[expose] def substWord (τ : α → Language β) (w : List α) : Language β :=
  FreeMonoid.lift τ (FreeMonoid.ofList w)

@[simp] theorem substWord_nil (τ : α → Language β) : substWord τ [] = 1 := rfl

@[simp] theorem substWord_singleton (τ : α → Language β) (a : α) : substWord τ [a] = τ a := rfl

@[simp] theorem substWord_append (τ : α → Language β) (u v : List α) :
    substWord τ (u ++ v) = substWord τ u * substWord τ v := by
  simp only [substWord, FreeMonoid.ofList_append, map_mul]

theorem substWord_cons (τ : α → Language β) (a : α) (u : List α) :
    substWord τ (a :: u) = τ a * substWord τ u := by
  rw [← List.singleton_append, substWord_append, substWord_singleton]

/-- Parallel letter-by-letter characterization of `substWord`: `v ∈ substWord τ u` if and only if
each letter `a` of `u` can be replaced simultaneously by some `y ∈ τ a` whose concatenation is `v`.
-/
theorem mem_substWord_iff {τ : α → Language β} {u : List α} {v : List β} :
    v ∈ substWord τ u ↔
      ∃ vs : List (List β), List.Forall₂ (fun a y => y ∈ τ a) u vs ∧ vs.flatten = v := by
  induction u generalizing v with
  | nil =>
    simp only [substWord_nil, mem_one, List.forall₂_nil_left_iff]
    exact ⟨fun hv => ⟨[], rfl, hv.symm⟩, fun ⟨vs, hvs, hf⟩ => by rw [← hf, hvs]; rfl⟩
  | cons a u ih =>
    rw [substWord_cons, mem_mul]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨zs, hzs, rfl⟩ := ih.mp hz
      exact ⟨y :: zs, List.Forall₂.cons hy hzs, rfl⟩
    · rintro ⟨vs, hvs, rfl⟩
      cases hvs with
      | cons hy hzs => exact ⟨_, hy, _, ih.mpr ⟨_, hzs, rfl⟩, rfl⟩

/-- A word can be erased in one substitution step if and only if every letter in it has an erasing
rule `[] ∈ τ a`. -/
theorem nil_mem_substWord_iff {τ : α → Language β} {u : List α} :
    [] ∈ substWord τ u ↔ ∀ a ∈ u, [] ∈ τ a := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substWord_cons, mem_mul, List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxy
      exact ⟨hx, hy⟩
    · rintro ⟨ha, hu⟩
      exact ⟨[], ha, [], hu, rfl⟩

/-- A deterministic singleton substitution agrees with the word morphism `h`. -/
@[simp] theorem substWord_singleton_hom (h : Hom α β) (u : List α) :
    substWord (fun a => {h [a]}) u = {h u} := by
  induction u with
  | nil =>
    ext v
    change v ∈ (1 : Language β) ↔ v = h []
    rw [mem_one, h.map_nil]
  | cons a u ih =>
    ext v
    rw [substWord_cons, ih, mem_mul, h.map_cons a u]
    change (∃ x, x = h [a] ∧ ∃ y, y = h u ∧ x ++ y = v) ↔ v = h [a] ++ h u
    exact ⟨fun ⟨_, hx, _, hy, hxy⟩ => by rw [← hxy, hx, hy],
      fun hv => ⟨h [a], rfl, h u, rfl, hv.symm⟩⟩

/-- A complete substitution maps every word to a nonempty language. -/
theorem substWord_nonempty {τ : α → Language β} (hτ : ∀ a, (τ a).Nonempty) (u : List α) :
    (substWord τ u).Nonempty := by
  induction u with
  | nil => exact ⟨[], nil_mem_one⟩
  | cons a u ih =>
    obtain ⟨x, hx⟩ := hτ a
    obtain ⟨y, hy⟩ := ih
    exact ⟨x ++ y, by rw [substWord_cons]; exact append_mem_mul hx hy⟩

/-- A finite substitution maps every word to a finite language. -/
theorem substWord_finite {τ : α → Language β} (hτ : ∀ a, (τ a).Finite) (u : List α) :
    (substWord τ u).Finite := by
  induction u with
  | nil => exact Set.finite_singleton []
  | cons a u ih =>
    refine ((hτ a).biUnion fun x _ => ih.image (x ++ ·)).subset ?_
    rintro v hv
    change v ∈ substWord τ (a :: u) at hv
    rw [substWord_cons, mem_mul] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    exact Set.mem_biUnion hx ⟨y, hy, rfl⟩

/-- A non-erasing substitution never decreases word length. -/
theorem length_le_of_mem_substWord {τ : α → Language β} (hτ : ∀ a, [] ∉ τ a) {u : List α}
    {v : List β} (hv : v ∈ substWord τ u) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    rw [substWord_cons, mem_mul] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    have hxpos : 1 ≤ x.length := List.length_pos_iff.mpr fun hnil => hτ a (hnil ▸ hx)
    have hypos := ih hy
    rw [List.length_append, List.length_cons]
    omega

/-- The action of a substitution `τ : α → Language β` on languages, bundled as a semiring
homomorphism `Language α →+* Language β`. -/
@[expose] def subst (τ : α → Language β) : Language α →+* Language β where
  toFun L := ⨆ w ∈ L, substWord τ w
  map_zero' := by
    ext v
    simp only [mem_iSup, notMem_zero, exists_prop, false_and, exists_false]
  map_one' := by
    ext v
    simp only [mem_iSup, mem_one, exists_prop, exists_eq_left, substWord_nil]
  map_add' L M := by
    ext v
    simp only [mem_iSup, mem_add, exists_prop]
    exact ⟨fun ⟨w, hw, hv⟩ => hw.elim (fun h => Or.inl ⟨w, h, hv⟩) (fun h => Or.inr ⟨w, h, hv⟩),
      fun h => h.elim (fun ⟨w, hw, hv⟩ => ⟨w, Or.inl hw, hv⟩)
        (fun ⟨w, hw, hv⟩ => ⟨w, Or.inr hw, hv⟩)⟩
  map_mul' L M := by
    ext v
    simp only [mem_iSup, mem_mul, exists_prop]
    constructor
    · rintro ⟨w, ⟨u, hu, z, hz, rfl⟩, hv⟩
      rw [substWord_append, mem_mul] at hv
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact ⟨x, ⟨u, hu, hx⟩, y, ⟨z, hz, hy⟩, rfl⟩
    · rintro ⟨x, ⟨u, hu, hx⟩, y, ⟨z, hz, hy⟩, rfl⟩
      exact ⟨u ++ z, ⟨u, hu, z, hz, rfl⟩, by rw [substWord_append]; exact append_mem_mul hx hy⟩

@[simp] theorem mem_subst {τ : α → Language β} {L : Language α} {v : List β} :
    v ∈ subst τ L ↔ ∃ u ∈ L, v ∈ substWord τ u := by
  simp only [subst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mem_iSup, exists_prop]

@[simp] theorem subst_singleton (τ : α → Language β) (w : List α) :
    subst τ {w} = substWord τ w := by
  ext v
  rw [mem_subst]
  exact ⟨fun ⟨_, hu, hv⟩ => (show _ = w from hu) ▸ hv, fun hv => ⟨w, rfl, hv⟩⟩

theorem subst_iSup {ι : Sort*} (τ : α → Language β) (L : ι → Language α) :
    subst τ (⨆ i, L i) = ⨆ i, subst τ (L i) := by
  ext v
  simp only [mem_subst, mem_iSup]
  exact ⟨fun ⟨u, ⟨i, hu⟩, hv⟩ => ⟨i, u, hu, hv⟩, fun ⟨i, u, hu, hv⟩ => ⟨u, ⟨i, hu⟩, hv⟩⟩

theorem subst_kstar (τ : α → Language β) (L : Language α) :
    subst τ (L∗) = (subst τ L)∗ := by
  simp only [kstar_eq_iSup_pow, subst_iSup, map_pow]

/-- Applying a deterministic singleton substitution to a language agrees with `Language.image`. -/
@[simp] theorem subst_singleton_hom (h : Hom α β) (L : Language α) :
    subst (fun a => {h [a]}) L = L.image h := by
  ext v
  rw [mem_subst, mem_image]
  simp only [substWord_singleton_hom]
  exact ⟨fun ⟨u, hu, hv⟩ => ⟨u, hu, (show v = h u from hv).symm⟩,
    fun ⟨u, hu, hv⟩ => ⟨u, hu, hv.symm⟩⟩

theorem subst_mono (τ : α → Language β) : Monotone (subst τ) := fun _ _ hLM _ hv =>
  let ⟨u, hu, hvu⟩ := mem_subst.mp hv
  mem_subst.mpr ⟨u, hLM hu, hvu⟩

/-- Composition of substitutions. -/
theorem subst_comp (σ : β → Language γ) (τ : α → Language β) :
    (subst σ).comp (subst τ) = subst (fun a => subst σ (τ a)) := by
  ext L w
  have hword : ∀ u : List α, subst σ (substWord τ u) = substWord (fun a => subst σ (τ a)) u := by
    intro u
    induction u with
    | nil => simp
    | cons a u ih => rw [substWord_cons, map_mul, ih, substWord_cons]
  simp only [RingHom.comp_apply, mem_subst]
  constructor
  · rintro ⟨v, ⟨u, hu, hv⟩, hw⟩
    exact ⟨u, hu, (hword u ▸ mem_subst.mpr ⟨v, hv, hw⟩)⟩
  · rintro ⟨u, hu, hw⟩
    rw [← hword u, mem_subst] at hw
    obtain ⟨v, hv, hvw⟩ := hw
    exact ⟨v, ⟨u, hu, hv⟩, hvw⟩

/-- A finite substitution preserves finiteness of languages. -/
theorem subst_finite {τ : α → Language β} (hτ : ∀ a, (τ a).Finite) {L : Language α}
    (hL : L.Finite) : (subst τ L).Finite := by
  refine (hL.biUnion fun u _ => substWord_finite hτ u).subset ?_
  intro v hv
  obtain ⟨u, hu, hvu⟩ := mem_subst.mp hv
  exact Set.mem_biUnion hu hvu

end Language
