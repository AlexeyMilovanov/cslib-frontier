/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.LanguageHom
public import Cslib.Computability.Automata.DA.Transducer

import CslibFrontier.Computability.PostCorrespondence.Substitution
import CslibFrontier.Foundations.Data.List.Flatten
import Mathlib.Data.List.PeriodicityLemma

/-!
# Free-monoid morphisms and equality sets

Foundational morphism classes, bridges between `Language.Hom` (building on
`CslibFrontier.Computability.Languages.LanguageHom`) and `Cslib.Automata.SequentialTransducer`,
and combinatorial properties of equality sets following Harju and Karhumäki
[HarjuKarhumaki1997, Chapter 7, §§2.1, 3.1, 5.1, 5.4].

## Main definitions

* `Language.Hom.reverse`: reversal of a word morphism.
* `Language.Hom.toSequentialTransducer`: every morphism as a one-state CSLib
  `SequentialTransducer`.
* `Language.Hom.IsPeriodic`, `Language.Hom.HasBoundedDelay`: periodic and bounded-delay morphisms
  (alongside `Language.Hom.IsPropagating` from `CslibFrontier.Computability.Languages.LanguageHom`)
  [HarjuKarhumaki1997, §2.1, p. 442].
* `Cslib.Language.equalitySet`, `Cslib.Language.equalitySetZero`,
  `Cslib.Language.genEqualitySet`, `Cslib.Language.equalityBase`: the equality set
  `E(h, g) = {w ≠ [] | h w = g w}`, `E(h, g) ∪ {1}`, the generalized equality set
  `E(h, g, u₁, u₂, v₁, v₂)`, and the minimal-solution base `e(h, g) = E(h, g) \ E(h, g)²`
  [HarjuKarhumaki1997, §§3.1, 5.1, 5.4].

## Main results

* `Language.Hom.HasBoundedDelay.injective`,
  `Language.Hom.HasBoundedDelay.injective_of_isPropagating`,
  `Language.Hom.hasBoundedDelay_zero_iff`: every bounded-delay morphism (over a nontrivial
  alphabet, or when propagating/nonerasing) is injective, and bounded delay `0` characterizes
  prefix morphisms [HarjuKarhumaki1997, §2.1, p. 442].
* `Cslib.Language.exists_binary_equalitySet`,
  `Cslib.Language.exists_binary_equalitySet_of_encodable`: every equality set over a finite domain
  or encodable target alphabet is realized by morphisms into `Bool`
  [HarjuKarhumaki1997, Lemma 3.1, p. 448; Lemma 5.1, p. 468].
* `Cslib.Language.equalitySet_right_cancel`, `Cslib.Language.equalitySet_append_replicate`,
  `Cslib.Language.equalitySet_append_mul`: combinatorial closure laws of equality sets
  [HarjuKarhumaki1997, Lemma 5.2, p. 468].
* `Cslib.Language.isBiprefix_equalityBase`, `Cslib.Language.equalitySetZero_eq_kstar_base`,
  `Cslib.Language.equalityBase_unique_factorization`: the base `e(h, g)` is a biprefix code freely
  generating `E(h, g)` [HarjuKarhumaki1997, Corollary 5.1, p. 468].
* `Cslib.Language.preimage_equalitySet_of_isPropagating`, `Cslib.Language.reverse_equalitySet`,
  and the five non-closure witnesses (`not_equalitySet_union_bool`, `not_equalitySet_mul_bool`,
  `not_equalitySet_compl_nonempty_bool`, `not_equalitySet_image_isPropagating`,
  `not_equalitySet_inter_equalCounts`): closure and non-closure properties of equality sets
  [HarjuKarhumaki1997, Theorem 5.3, p. 470].

## References

* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  pp. 439–510][HarjuKarhumaki1997]
-/

public section

open scoped Computability

namespace Language.Hom

open scoped Computability

universe u v

variable {α β γ : Type*}

@[simp] theorem lift_apply_singleton (f : α → List β) (a : α) : lift f [a] = f a := by
  change List.flatMap f [a] = f a
  simp

theorem map_replicate (h : Hom α β) (n : ℕ) (a : α) :
    h (List.replicate n a) = (List.replicate n (h [a])).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, map_cons h a _, ih, List.replicate_succ, List.flatten_cons]

theorem mem_apply_iff (h : Hom α β) (w : List α) (b : β) :
    b ∈ h w ↔ ∃ a ∈ w, b ∈ h [a] := by
  rw [apply_eq_flatMap, List.mem_flatMap]

/-- Reversal of a language homomorphism: sends each letter `a` to `(h [a]).reverse`. -/
@[expose] def reverse (h : Hom α β) : Hom α β :=
  lift fun a => (h [a]).reverse

@[simp] theorem reverse_apply_singleton (h : Hom α β) (a : α) :
    h.reverse [a] = (h [a]).reverse :=
  lift_apply_singleton _ a

theorem reverse_apply_reverse (h : Hom α β) (w : List α) :
    h.reverse w.reverse = (h w).reverse := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.reverse_cons, map_append, reverse_apply_singleton, ih, map_cons h a w,
      List.reverse_append]

theorem apply_reverse (h : Hom α β) (w : List α) :
    h w.reverse = (h.reverse w).reverse := by
  simpa using congrArg List.reverse (h.reverse_apply_reverse w.reverse).symm

/-- Every language homomorphism is a one-state CSLib `SequentialTransducer`. -/
@[expose] def toSequentialTransducer (h : Hom α β) :
    Cslib.Automata.SequentialTransducer Unit α β where
  tr _ _ := ()
  start := ()
  emit _ a := h [a]

@[simp] theorem eval_toSequentialTransducer (h : Hom α β) (w : List α) :
    h.toSequentialTransducer.eval w = h w := by
  induction w with
  | nil => exact (map_nil h).symm
  | cons a w ih =>
    change h [a] ++ h.toSequentialTransducer.eval w = h (a :: w)
    rw [ih, map_cons h a w]

theorem translates_toSequentialTransducer_iff {α β : Type v} (h : Hom α β) (w : List α)
    (y : List β) :
    Cslib.Automata.Transducer.Translates h.toSequentialTransducer w y ↔ h w = y := by
  change h.toSequentialTransducer.eval w = y ↔ h w = y
  rw [eval_toSequentialTransducer]

/-! ### Morphism classes -/

/-- A morphism is *periodic* if there is a word `u` such that every letter image belongs to `u∗`
[HarjuKarhumaki1997, §2.1, p. 442]. -/
@[expose] def IsPeriodic (h : Hom α β) : Prop :=
  ∃ u : List β, ∀ a : α, h [a] ∈ ({u} : Language β)∗

theorem isPeriodic_iff_forall_words (h : Hom α β) :
    h.IsPeriodic ↔ ∃ u : List β, ∀ w : List α, h w ∈ ({u} : Language β)∗ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun w => ?_⟩
    induction w with
    | nil =>
      rw [map_nil]
      exact Language.nil_mem_kstar _
    | cons a w ih =>
      rw [map_cons h a w]
      exact (kstar_mul_kstar ({u} : Language β)).le (Language.append_mem_mul (hu a) ih)
  · rintro ⟨u, hu⟩
    exact ⟨u, fun a => hu [a]⟩

/-- A morphism has *bounded delay `p`* (from left to right) if `h (a :: u) <+: h (b :: v)` with
`p ≤ u.length` implies `a = b` [HarjuKarhumaki1997, §2.1, p. 442]. -/
@[expose] def HasBoundedDelay (h : Hom α β) (p : ℕ) : Prop :=
  ∀ (a b : α) (u v : List α), p ≤ u.length → h (a :: u) <+: h (b :: v) → a = b

theorem HasBoundedDelay.mono {h : Hom α β} {p q : ℕ} (hp : h.HasBoundedDelay p) (hpq : p ≤ q) :
    h.HasBoundedDelay q :=
  fun a b u v hlen hpre => hp a b u v (le_trans hpq hlen) hpre

/-- Bounded delay `0` characterizes prefix morphisms [HarjuKarhumaki1997, §2.1, p. 442]. -/
theorem hasBoundedDelay_zero_iff (h : Hom α β) :
    h.HasBoundedDelay 0 ↔ ∀ a b : α, h [a] <+: h [b] → a = b := by
  constructor
  · intro hp a b hab
    exact hp a b [] [] (Nat.zero_le _) hab
  · intro hpref a b u v _ hpre
    rw [map_cons h a u, map_cons h b v] at hpre
    have ha : h [a] <+: h [b] ++ h v := (List.prefix_append (h [a]) (h u)).trans hpre
    have hb : h [b] <+: h [b] ++ h v := List.prefix_append (h [b]) (h v)
    rcases List.prefix_or_prefix_of_prefix ha hb with h1 | h2
    · exact hpref a b h1
    · exact (hpref b a h2).symm

/-- Over a nontrivial alphabet, every bounded-delay morphism is propagating (nonerasing). -/
theorem HasBoundedDelay.isPropagating [Nontrivial α] {h : Hom α β} {p : ℕ}
    (hp : h.HasBoundedDelay p) : h.IsPropagating := by
  intro a ha
  obtain ⟨b, hab⟩ := exists_ne a
  have hnil : h (a :: List.replicate p a) = [] := by
    rw [map_cons h a _, map_replicate, ha]
    simp
  have hpre : h (a :: List.replicate p a) <+: h [b] := by
    rw [hnil]
    exact List.nil_prefix
  exact hab (hp a b (List.replicate p a) [] (by simp) hpre).symm

/-- Every propagating (nonerasing) bounded-delay morphism is injective
[HarjuKarhumaki1997, §2.1, p. 442]. -/
theorem HasBoundedDelay.injective_of_isPropagating {h : Hom α β} {p : ℕ}
    (hp : h.HasBoundedDelay p) (hne : h.IsPropagating) : Function.Injective h := by
  intro u
  induction u with
  | nil =>
    intro v hv
    rw [map_nil] at hv
    exact ((hne.eq_nil_iff v).mp hv.symm).symm
  | cons a u ih =>
    intro v hv
    cases v with
    | nil =>
      rw [map_nil] at hv
      exact absurd ((hne.eq_nil_iff (a :: u)).mp hv) (List.cons_ne_nil a u)
    | cons b v =>
      have hext : h (a :: (u ++ List.replicate p a)) = h (b :: (v ++ List.replicate p a)) := by
        rw [← List.cons_append, ← List.cons_append, map_append, map_append, hv]
      have hab : a = b :=
        hp a b (u ++ List.replicate p a) (v ++ List.replicate p a) (by simp) (by rw [hext])
      subst hab
      rw [map_cons h a u, map_cons h a v] at hv
      exact congrArg (a :: ·) (ih (List.append_cancel_left hv))

/-- Over a nontrivial alphabet, every bounded-delay morphism is injective
[HarjuKarhumaki1997, §2.1, p. 442]. -/
theorem HasBoundedDelay.injective [Nontrivial α] {h : Hom α β} {p : ℕ}
    (hp : h.HasBoundedDelay p) : Function.Injective h :=
  hp.injective_of_isPropagating hp.isPropagating

/-- Boundary witness: on a singleton alphabet, the erasing morphism has bounded delay `0` yet is
not injective, showing the `[Nontrivial α]` (or `IsPropagating`) guard is necessary. -/
private example :
    let h : Hom Unit Unit := lift fun _ => []
    h.HasBoundedDelay 0 ∧ ¬Function.Injective h := by
  refine ⟨fun a b _ _ _ _ => Subsingleton.elim a b, fun hinj => ?_⟩
  have : ([] : List Unit) = [()] := hinj rfl
  cases this

end Language.Hom

namespace Cslib.Language

open _root_.Language
open scoped Computability

variable {α β γ : Type*}

/-! ### Equality sets and bases -/

/-- The equality set `E(h, g) = {w ≠ [] | h w = g w}` of two morphisms
[HarjuKarhumaki1997, §3.1, p. 447; §5.1, p. 468]. -/
@[expose] def equalitySet (h g : Hom α β) : _root_.Language α :=
  {w | w ≠ [] ∧ h w = g w}

/-- The equality set together with the empty word: `E(h, g) ∪ {1} = {w | h w = g w}`
[HarjuKarhumaki1997, §5.3, p. 471]. -/
@[expose] def equalitySetZero (h g : Hom α β) : _root_.Language α :=
  {w | h w = g w}

/-- The generalized equality set `E(h, g, u₁, u₂, v₁, v₂) = {w | u₁ h(w) u₂ = v₁ g(w) v₂}`
[HarjuKarhumaki1997, §5.4, p. 477]. -/
@[expose] def genEqualitySet (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) : _root_.Language α :=
  {w | u₁ ++ h w ++ u₂ = v₁ ++ g w ++ v₂}

/-- The base `e(h, g) = E(h, g) \ E(h, g)²` of minimal nonempty solutions
[HarjuKarhumaki1997, §3.1, p. 447; §5.1, p. 468]. -/
@[expose] def equalityBase (h g : Hom α β) : _root_.Language α :=
  equalitySet h g \ (equalitySet h g * equalitySet h g)

@[simp] theorem mem_equalitySet {h g : Hom α β} {w : List α} :
    w ∈ equalitySet h g ↔ w ≠ [] ∧ h w = g w := Iff.rfl

@[simp] theorem mem_equalitySetZero {h g : Hom α β} {w : List α} :
    w ∈ equalitySetZero h g ↔ h w = g w := Iff.rfl

@[simp] theorem mem_genEqualitySet {h g : Hom α β} {u₁ u₂ v₁ v₂ : List β} {w : List α} :
    w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ ↔ u₁ ++ h w ++ u₂ = v₁ ++ g w ++ v₂ := Iff.rfl

@[simp] theorem mem_equalityBase {h g : Hom α β} {w : List α} :
    w ∈ equalityBase h g ↔ w ∈ equalitySet h g ∧ w ∉ equalitySet h g * equalitySet h g := Iff.rfl

theorem equalitySet_comm (h g : Hom α β) : equalitySet h g = equalitySet g h := by
  ext w; simp [eq_comm]

theorem equalitySetZero_eq_add_one (h g : Hom α β) :
    equalitySetZero h g = equalitySet h g + 1 := by
  ext w
  change h w = g w ↔ (w ≠ [] ∧ h w = g w) ∨ w = []
  cases w <;> simp

theorem equalitySet_eq_diff_one (h g : Hom α β) :
    equalitySet h g = equalitySetZero h g \ 1 := by
  ext w
  change (w ≠ [] ∧ h w = g w) ↔ h w = g w ∧ w ≠ []
  exact and_comm

theorem genEqualitySet_nil (h g : Hom α β) :
    genEqualitySet h g [] [] [] [] = equalitySetZero h g := by
  ext w; simp

theorem nil_mem_equalitySetZero (h g : Hom α β) : [] ∈ equalitySetZero h g := by
  simp

theorem equalitySetZero_append {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySetZero h g) (hv : v ∈ equalitySetZero h g) :
    u ++ v ∈ equalitySetZero h g := by
  simp only [mem_equalitySetZero, Hom.map_append] at hu hv ⊢
  rw [hu, hv]

theorem equalitySet_append {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySet h g) (hv : v ∈ equalitySet h g) :
    u ++ v ∈ equalitySet h g :=
  ⟨fun hnil => hu.1 (List.append_eq_nil_iff.mp hnil).1,
   equalitySetZero_append hu.2 hv.2⟩

/-! ### Binary target reduction (Lemma 3.1 / Lemma 5.1) -/

/-- Every equality set into an encodable target alphabet is realized by morphisms into `Bool`
[HarjuKarhumaki1997, Lemma 3.1, p. 448; Lemma 5.1, p. 468]. -/
theorem exists_binary_equalitySet_of_encodable [Encodable β] (h g : Hom α β) :
    ∃ h' g' : Hom α Bool, equalitySet h' g' = equalitySet h g := by
  let c : Hom β Bool := Hom.lift PostCorrespondence.boolCode
  refine ⟨c.comp h, c.comp g, ?_⟩
  ext w
  simp only [mem_equalitySet, Hom.comp_apply]
  exact and_congr_right fun _ =>
    (PostCorrespondence.flatMap_boolCode_injective (α := β)).eq_iff

/-- The set of target letters occurring in the singleton images of `h` and `g` is finite when the
domain alphabet is finite. -/
theorem finite_usedLetters [Finite α] (h g : Hom α β) :
    {b : β | ∃ a : α, b ∈ h [a] ∨ b ∈ g [a]}.Finite :=
  (Set.finite_iUnion fun a : α => (h [a]).finite_toSet.union (g [a]).finite_toSet).subset
    fun _ ⟨a, hb⟩ => Set.mem_iUnion.mpr ⟨a, hb⟩

/-- Every equality set over a finite domain alphabet is realized by morphisms into `Bool`, for an
arbitrary target alphabet `β` [HarjuKarhumaki1997, Lemma 5.1, p. 468]. -/
theorem exists_binary_equalitySet [Finite α] (h g : Hom α β) :
    ∃ h' g' : Hom α Bool, equalitySet h' g' = equalitySet h g := by
  let used : Set β := {b | ∃ a : α, b ∈ h [a] ∨ b ∈ g [a]}
  have : Finite used := (finite_usedLetters h g).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin used
  let : Encodable used := Encodable.ofEquiv (Fin n) e
  let h₀ : Hom α used :=
    Hom.lift fun a => (h [a]).attach.map fun b => ⟨b.val, a, Or.inl b.property⟩
  let g₀ : Hom α used :=
    Hom.lift fun a => (g [a]).attach.map fun b => ⟨b.val, a, Or.inr b.property⟩
  have hmap : ∀ w : List α, (h₀ w).map Subtype.val = h w := fun w => by
    rw [Hom.apply_eq_flatMap, Hom.apply_eq_flatMap, List.map_flatMap]
    congr 1; funext a; simp [h₀]
  have gmap : ∀ w : List α, (g₀ w).map Subtype.val = g w := fun w => by
    rw [Hom.apply_eq_flatMap, Hom.apply_eq_flatMap, List.map_flatMap]
    congr 1; funext a; simp [g₀]
  obtain ⟨h', g', heq⟩ := exists_binary_equalitySet_of_encodable h₀ g₀
  refine ⟨h', g', heq.trans ?_⟩
  ext w
  simp only [mem_equalitySet, ← hmap w, ← gmap w,
    (List.map_injective_iff.mpr Subtype.val_injective).eq_iff]

/-! ### Combinatorial properties and biprefix base (Lemma 5.2, Corollary 5.1) -/

/-- Right cancellation in `E₀(h, g)` [HarjuKarhumaki1997, Lemma 5.2(1), p. 468]. -/
theorem equalitySetZero_right_cancel {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySetZero h g) (huv : u ++ v ∈ equalitySetZero h g) :
    v ∈ equalitySetZero h g := by
  simp only [mem_equalitySetZero, Hom.map_append] at hu huv ⊢
  rw [hu] at huv
  exact List.append_cancel_left huv

/-- Left cancellation in `E₀(h, g)`. -/
theorem equalitySetZero_left_cancel {h g : Hom α β} {u v : List α}
    (hv : v ∈ equalitySetZero h g) (huv : u ++ v ∈ equalitySetZero h g) :
    u ∈ equalitySetZero h g := by
  simp only [mem_equalitySetZero, Hom.map_append] at hv huv ⊢
  rw [hv] at huv
  exact List.append_cancel_right huv

/-- Right cancellation in `E(h, g)`: if `u, u ++ v ∈ E(h, g)` and `v ≠ []`, then `v ∈ E(h, g)`
[HarjuKarhumaki1997, Lemma 5.2(1), p. 468]. The `v ≠ []` guard is required since `[] ∉ E(h, g)`. -/
theorem equalitySet_right_cancel {h g : Hom α β} {u v : List α}
    (hu : u ∈ equalitySet h g) (huv : u ++ v ∈ equalitySet h g) (hv : v ≠ []) :
    v ∈ equalitySet h g :=
  ⟨hv, equalitySetZero_right_cancel hu.2 huv.2⟩

/-- Left cancellation in `E(h, g)`: if `v, u ++ v ∈ E(h, g)` and `u ≠ []`, then `u ∈ E(h, g)`. -/
theorem equalitySet_left_cancel {h g : Hom α β} {u v : List α}
    (hv : v ∈ equalitySet h g) (huv : u ++ v ∈ equalitySet h g) (hu : u ≠ []) :
    u ∈ equalitySet h g :=
  ⟨hu, equalitySetZero_left_cancel hv.2 huv.2⟩

private theorem equalitySetZero_append_mul_of_prefix {h g : Hom α β} {u v w₁ w₂ : List α}
    {s : List β} (hu : h u = g u ++ s) (hv : g v = s ++ h v)
    (hw₁ : u ++ w₁ ++ v ∈ equalitySetZero h g) (hw₂ : u ++ w₂ ++ v ∈ equalitySetZero h g) :
    u ++ w₁ ++ w₂ ++ v ∈ equalitySetZero h g := by
  have hcomm : ∀ w : List α, u ++ w ++ v ∈ equalitySetZero h g → s ++ h w = g w ++ s := by
    intro w hw
    simp only [mem_equalitySetZero, Hom.map_append, hu, hv, List.append_assoc] at hw
    have hw' := List.append_cancel_left hw
    rw [← List.append_assoc, ← List.append_assoc] at hw'
    exact List.append_cancel_right hw'
  have h1 := hcomm w₁ hw₁
  have h2 := hcomm w₂ hw₂
  simp only [mem_equalitySetZero, Hom.map_append, hu, hv]
  calc
    g u ++ s ++ h w₁ ++ h w₂ ++ h v
        = g u ++ (s ++ h w₁) ++ h w₂ ++ h v := by simp [List.append_assoc]
    _ = g u ++ (g w₁ ++ s) ++ h w₂ ++ h v := by rw [h1]
    _ = g u ++ g w₁ ++ (s ++ h w₂) ++ h v := by simp [List.append_assoc]
    _ = g u ++ g w₁ ++ (g w₂ ++ s) ++ h v := by rw [h2]
    _ = g u ++ g w₁ ++ g w₂ ++ (s ++ h v) := by simp [List.append_assoc]

/-- Insertion composition in `E₀(h, g)` [HarjuKarhumaki1997, Lemma 5.2(3), p. 468]. -/
theorem equalitySetZero_append_mul {h g : Hom α β} {u v w₁ w₂ : List α}
    (huv : u ++ v ∈ equalitySetZero h g)
    (hw₁ : u ++ w₁ ++ v ∈ equalitySetZero h g) (hw₂ : u ++ w₂ ++ v ∈ equalitySetZero h g) :
    u ++ w₁ ++ w₂ ++ v ∈ equalitySetZero h g := by
  have hsplit : h u ++ h v = g u ++ g v := by
    simpa only [mem_equalitySetZero, Hom.map_append] using huv
  rcases List.append_eq_append_iff.mp hsplit with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · exact (equalitySetZero_append_mul_of_prefix (h := g) (g := h) hs1 hs2
      hw₁.symm hw₂.symm).symm
  · exact equalitySetZero_append_mul_of_prefix hs1 hs2 hw₁ hw₂

/-- Insertion composition in `E(h, g)` [HarjuKarhumaki1997, Lemma 5.2(3), p. 468]. -/
theorem equalitySet_append_mul {h g : Hom α β} {u v w₁ w₂ : List α}
    (huv : u ++ v ∈ equalitySet h g)
    (hw₁ : u ++ w₁ ++ v ∈ equalitySet h g) (hw₂ : u ++ w₂ ++ v ∈ equalitySet h g) :
    u ++ w₁ ++ w₂ ++ v ∈ equalitySet h g := by
  refine ⟨fun hnil => huv.1 ?_, equalitySetZero_append_mul huv.2 hw₁.2 hw₂.2⟩
  simp only [List.append_eq_nil_iff] at hnil ⊢
  exact ⟨hnil.1.1.1, hnil.2⟩

/-- Pumping insertions in `E₀(h, g)` [HarjuKarhumaki1997, Lemma 5.2(2), p. 468]. -/
theorem equalitySetZero_append_replicate {h g : Hom α β} {u v w : List α}
    (huv : u ++ v ∈ equalitySetZero h g) (huwv : u ++ w ++ v ∈ equalitySetZero h g) (n : ℕ) :
    u ++ (List.replicate n w).flatten ++ v ∈ equalitySetZero h g := by
  induction n with
  | zero => simpa using huv
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc]
    exact equalitySetZero_append_mul huv huwv (by simpa [List.append_assoc] using ih)

/-- Pumping insertions in `E(h, g)` [HarjuKarhumaki1997, Lemma 5.2(2), p. 468]. -/
theorem equalitySet_append_replicate {h g : Hom α β} {u v w : List α}
    (huv : u ++ v ∈ equalitySet h g) (huwv : u ++ w ++ v ∈ equalitySet h g) (n : ℕ) :
    u ++ (List.replicate n w).flatten ++ v ∈ equalitySet h g := by
  refine ⟨fun hnil => huv.1 ?_, equalitySetZero_append_replicate huv.2 huwv.2 n⟩
  simp only [List.append_eq_nil_iff] at hnil ⊢
  exact ⟨hnil.1.1, hnil.2⟩

private def equalitySubmonoid (h g : Hom α β) : Submonoid (FreeMonoid α) where
  carrier := {x | x.toList ∈ equalitySetZero h g}
  one_mem' := nil_mem_equalitySetZero h g
  mul_mem' := fun hu hv => equalitySetZero_append hu hv

private theorem wordBase_equalitySubmonoid (h g : Hom α β) :
    wordBase (equalitySubmonoid h g) = equalityBase h g := by
  ext w
  change (w ≠ [] ∧ h w = g w ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → u ++ v = w →
      h u = g u → ¬ h v = g v) ↔ w ∈ equalityBase h g
  simp only [mem_equalityBase, mem_equalitySet, Language.mem_mul, not_exists, not_and]
  exact ⟨fun ⟨hw0, hw, hmin⟩ => ⟨⟨hw0, hw⟩, fun u hu v hv huv =>
      hmin u v hu.1 hv.1 huv hu.2 hv.2⟩,
    fun ⟨⟨hw0, hw⟩, hmin⟩ => ⟨hw0, hw, fun u v hu0 hv0 huv huM hvM =>
      hmin u ⟨hu0, huM⟩ v ⟨hv0, hvM⟩ huv⟩⟩

/-- The base `e(h, g) = E(h, g) \ E(h, g)²` is a biprefix code
[HarjuKarhumaki1997, Corollary 5.1, p. 468]. -/
theorem isBiprefix_equalityBase (h g : Hom α β) : IsBiprefix (equalityBase h g) := by
  rw [← wordBase_equalitySubmonoid h g]
  exact (isBiunitarySubmonoid_iff_isBiprefix_wordBase _).mp
    ⟨fun _ _ hu huv => equalitySetZero_right_cancel hu huv,
     fun _ _ hv huv => equalitySetZero_left_cancel hv huv⟩

/-- `E₀(h, g) = e(h, g)∗` [HarjuKarhumaki1997, Corollary 5.1, p. 468]. -/
theorem equalitySetZero_eq_kstar_base (h g : Hom α β) :
    equalitySetZero h g = (equalityBase h g)∗ := by
  ext w
  have hsub := SetLike.ext_iff.mp (submonoidOfLanguage_wordBase (equalitySubmonoid h g))
    (FreeMonoid.ofList w)
  rw [wordBase_equalitySubmonoid h g,
    mem_submonoidOfLanguage_iff_mem_kstar (C := equalityBase h g)] at hsub
  exact hsub.symm

/-- Unique factorization of words in `E₀(h, g)` into words of the biprefix base `e(h, g)`
[HarjuKarhumaki1997, Corollary 5.1, p. 468]. -/
theorem equalityBase_unique_factorization {h g : Hom α β} {ls₁ ls₂ : List (List α)}
    (h₁ : ∀ u ∈ ls₁, u ∈ equalityBase h g) (h₂ : ∀ u ∈ ls₂, u ∈ equalityBase h g)
    (hflat : ls₁.flatten = ls₂.flatten) : ls₁ = ls₂ :=
  (isBiprefix_equalityBase h g).isUniquelyDecodable (fun hε => hε.1.1 rfl) ls₁ ls₂ h₁ h₂ hflat

/-! ### Closure and non-closure properties (Theorem 5.3) -/

/-- Inverse morphic image of `E₀(h, g)` [HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem preimage_equalitySetZero (h g : Hom α β) (f : Hom γ α) :
    (equalitySetZero h g).preimage f = equalitySetZero (h.comp f) (g.comp f) := rfl

/-- Inverse morphic image of `E(h, g)` under a propagating (nonerasing) morphism
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem preimage_equalitySet_of_isPropagating (h g : Hom α β) {f : Hom γ α}
    (hf : f.IsPropagating) :
    (equalitySet h g).preimage f = equalitySet (h.comp f) (g.comp f) := by
  ext w
  simp only [Language.mem_preimage, mem_equalitySet, Hom.comp_apply, ne_eq, hf.eq_nil_iff]

/-- Boundary witness: an erasing morphism `f` does not satisfy `f⁻¹(E(h, g)) = E(h ∘ f, g ∘ f)`. -/
private example :
    let h : Hom Unit Unit := Hom.lift fun _ => [()]
    let g : Hom Unit Unit := Hom.lift fun _ => [(), ()]
    let f : Hom Unit Unit := Hom.lift fun _ => []
    (equalitySet h g).preimage f ≠ equalitySet (h.comp f) (g.comp f) := by
  intro h g f heq
  have hmem : [()] ∈ equalitySet (h.comp f) (g.comp f) := ⟨List.cons_ne_nil _ _, rfl⟩
  rw [← heq] at hmem
  exact hmem.1 rfl

/-- Equality sets are closed under reversal (mirror image)
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem reverse_equalitySet (h g : Hom α β) :
    (equalitySet h g).reverse = equalitySet h.reverse g.reverse := by
  ext w
  simp only [Language.mem_reverse, mem_equalitySet, ne_eq, List.reverse_eq_nil_iff]
  refine and_congr_right fun _ => ?_
  rw [h.apply_reverse, g.apply_reverse, List.reverse_inj]

private def boolFilterHom (keep : Bool) : Hom Bool Bool :=
  Hom.lift fun b => if b = keep then [b] else []

private def eraseBoolHom : Hom Bool Bool :=
  Hom.lift fun _ => []

/-- Equality sets are not closed under union: `false⁺ ∪ true⁺` is a union of two equality sets
over `Bool` that is not an equality set [HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_union_bool :
    ∃ (h₁ g₁ h₂ g₂ : Hom Bool Bool),
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ equalitySet h₁ g₁ + equalitySet h₂ g₂ := by
  refine ⟨boolFilterHom true, eraseBoolHom, boolFilterHom false, eraseBoolHom, fun h g heq => ?_⟩
  have hf : [false] ∈ equalitySet h g := by
    rw [heq]; exact Or.inl ⟨List.cons_ne_nil _ _, rfl⟩
  have ht : [true] ∈ equalitySet h g := by
    rw [heq]; exact Or.inr ⟨List.cons_ne_nil _ _, rfl⟩
  have hft : [false, true] ∈ equalitySet h g := equalitySet_append hf ht
  rw [heq] at hft
  rcases hft with ⟨-, h1⟩ | ⟨-, h2⟩
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

/-- Equality sets are not closed under concatenation: `false⁺ · true⁺` is a concatenation of two
equality sets over `Bool` that is not an equality set
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_mul_bool :
    ∃ (h₁ g₁ h₂ g₂ : Hom Bool Bool),
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ equalitySet h₁ g₁ * equalitySet h₂ g₂ := by
  refine ⟨boolFilterHom true, eraseBoolHom, boolFilterHom false, eraseBoolHom, fun h g heq => ?_⟩
  have hft : [false, true] ∈ equalitySet h g := by
    rw [heq]
    have h1 : [false] ∈ equalitySet (boolFilterHom true) eraseBoolHom := ⟨List.cons_ne_nil _ _, rfl⟩
    have h2 : [true] ∈ equalitySet (boolFilterHom false) eraseBoolHom := ⟨List.cons_ne_nil _ _, rfl⟩
    exact Language.append_mem_mul h1 h2
  have h4 : [false, true, false, true] ∈ equalitySet h g := equalitySet_append hft hft
  rw [heq] at h4
  obtain ⟨u, ⟨-, hu⟩, v, ⟨-, hv⟩, huv⟩ := Language.mem_mul.mp h4
  have hu_all : ∀ b ∈ u, b = false := by
    intro b hb
    cases b with
    | false => rfl
    | true =>
      have hmem : true ∈ boolFilterHom true u := List.mem_flatMap.mpr ⟨true, hb, by simp⟩
      rw [hu] at hmem
      have hnil : eraseBoolHom u = [] := by
        change u.flatMap (fun _ => []) = []
        simp
      rw [hnil] at hmem
      cases hmem
  have hv_all : ∀ b ∈ v, b = true := by
    intro b hb
    cases b with
    | true => rfl
    | false =>
      have hmem : false ∈ boolFilterHom false v := List.mem_flatMap.mpr ⟨false, hb, by simp⟩
      rw [hv] at hmem
      have hnil : eraseBoolHom v = [] := by
        change v.flatMap (fun _ => []) = []
        simp
      rw [hnil] at hmem
      cases hmem
  cases u with
  | nil =>
    rw [List.nil_append] at huv
    exact absurd (hv_all false (by rw [huv]; simp)) (by decide)
  | cons a u =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
      exact absurd (hv_all false (by rw [huv.2]; simp)) (by decide)
    | cons a' u =>
      simp only [List.cons_append, List.cons.injEq] at huv
      exact absurd (hu_all a' (by simp)) (by rw [huv.2.1]; decide)

/-- Equality sets are not closed under complement in `Σ⁺`: `Bool⁺ \ false⁺` is not an equality set
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_compl_nonempty_bool :
    ∃ (h₁ g₁ : Hom Bool Bool),
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ {w : List Bool | w ≠ [] ∧ w ∉ equalitySet h₁ g₁} := by
  refine ⟨boolFilterHom true, eraseBoolHom, fun h g heq => ?_⟩
  have ht : [true] ∈ equalitySet h g := by
    rw [heq]
    exact ⟨List.cons_ne_nil _ _, fun hmem => absurd hmem.2 (by decide)⟩
  have htf : [true, false] ∈ equalitySet h g := by
    rw [heq]
    exact ⟨List.cons_ne_nil _ _, fun hmem => absurd hmem.2 (by decide)⟩
  have hf : [false] ∈ equalitySet h g :=
    equalitySet_right_cancel ht htf (List.cons_ne_nil _ _)
  rw [heq] at hf
  exact hf.2 ⟨List.cons_ne_nil _ _, rfl⟩

/-- Equality sets are not closed under propagating (nonerasing) morphic images: `(false, false)⁺`
is a propagating morphic image of the equality set `(false, true)⁺`, yet is not an equality set
[HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_image_isPropagating :
    ∃ (h₁ g₁ f : Hom Bool Bool), f.IsPropagating ∧
      ∀ {β : Type*} (h g : Hom Bool β),
        equalitySet h g ≠ (equalitySet h₁ g₁).image f := by
  let h₁ : Hom Bool Bool := Hom.lift fun b => if b then [false] else [false, true]
  let g₁ : Hom Bool Bool := Hom.lift fun b => if b then [true, false] else [false]
  let f : Hom Bool Bool := Hom.lift fun _ => [false]
  have hf_cod : f.IsCoding := fun _ => rfl
  refine ⟨h₁, g₁, f, hf_cod.isPropagating, fun h g heq => ?_⟩
  have h2 : [false, false] ∈ equalitySet h g := by
    rw [heq]
    exact ⟨[false, true], ⟨List.cons_ne_nil _ _, rfl⟩, rfl⟩
  have h2eq : h [false] ++ h [false] = g [false] ++ g [false] := by
    have h2' := h2.2
    rw [Hom.map_cons h false [false], Hom.map_cons g false [false]] at h2'
    exact h2'
  have hlen : (h [false]).length = (g [false]).length := by
    have h2' := congrArg List.length h2eq
    rw [List.length_append, List.length_append] at h2'
    omega
  have h1eq : h [false] = g [false] := (List.append_inj h2eq hlen).1
  have h1 : [false] ∈ equalitySet h g := ⟨List.cons_ne_nil _ _, h1eq⟩
  rw [heq] at h1
  obtain ⟨w, hw, hfw⟩ := h1
  have hwlen : w.length = 1 := by
    have := congrArg List.length hfw
    rw [hf_cod.length_eq] at this
    simpa using this
  rcases List.length_eq_one_iff.mp hwlen with ⟨b, rfl⟩
  cases b <;> exact absurd hw.2 (by decide)

/-! #### Non-closure under intersection (Theorem 5.3) -/

private theorem getElem_replicate_flatten {δ : Type*} (x : List δ) (hx : 0 < x.length)
    (k m : ℕ) (hm : m < (List.replicate k x).flatten.length) :
    (List.replicate k x).flatten[m] = x[m % x.length]'(Nat.mod_lt _ hx) := by
  apply Option.some.inj
  have hlt : m < k * x.length := by simpa using hm
  simp only [← List.getElem?_eq_getElem hm, List.getElem?_flatten_replicate, hlt, ↓reduceIte,
    List.getElem?_eq_getElem (Nat.mod_lt _ hx)]

private theorem hasPeriod_replicate_flatten {δ : Type*} (x : List δ) (k : ℕ) :
    (List.replicate k x).flatten.HasPeriod x.length := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at hi
  simp only [List.getElem?_flatten_replicate, show i < k * x.length by omega,
    show i + x.length < k * x.length by omega, ↓reduceIte, Nat.add_mod_right]

private theorem commute_of_forall_replicate_prefix {δ : Type*} {x y : List δ}
    (hpref : ∀ k : ℕ, (List.replicate k x).flatten <+: (List.replicate k y).flatten) :
    x ++ y = y ++ x := by
  by_cases hx : x = []
  · simp [hx]
  by_cases hy : y = []
  · simp [hy]
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
  have hypos : 0 < y.length := List.length_pos_iff.mpr hy
  let m := x.length + y.length
  let w := (List.replicate m x).flatten
  have hw_len : w.length = m * x.length := by simp [w]
  have hxy_le_w : x.length + y.length ≤ w.length :=
    hw_len ▸ Nat.le_mul_of_pos_right m hxpos
  have hw_pref : w <+: (List.replicate m y).flatten := hpref m
  have hp_x : w.HasPeriod x.length := hasPeriod_replicate_flatten x m
  have hp_y : w.HasPeriod y.length := (hasPeriod_replicate_flatten y m).infix hw_pref.isInfix
  set d := Nat.gcd x.length y.length
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hxpos
  have hd_le_w : d ≤ w.length := le_trans (Nat.gcd_le_left _ hxpos) (by omega)
  have hfw : w.HasPeriod d := hp_x.gcd hp_y (by omega)
  have hmod : ∀ i (hi : i < w.length),
      w[i] = w[i % d]'(by have := Nat.mod_lt i hd_pos; omega) := fun i hi => by
    have hlt : i % d < w.length := lt_of_lt_of_le (Nat.mod_lt i hd_pos) hd_le_w
    have h := (hfw.getElem?_mod d i w hi).symm
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  let u := w.take d
  have hu_len : u.length = d := by simp [u, min_eq_left hd_le_w]
  have hpow : ∀ z : List δ, z <+: w → d ∣ z.length →
      z = (List.replicate (z.length / d) u).flatten := by
    intro z hz hdvd
    refine List.ext_getElem (by simp [hu_len, Nat.div_mul_cancel hdvd]) fun i hi₁ hi₂ => ?_
    rw [hz.getElem hi₁, hmod i (lt_of_lt_of_le hi₁ hz.length_le),
      getElem_replicate_flatten u (hu_len ▸ hd_pos) _ i hi₂]
    simp [u, hu_len]
  have hm1 : 1 ≤ m := by omega
  have hx_pref : x <+: w := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm1
    exact ⟨(List.replicate m' x).flatten, by simp [w, hm', List.replicate_succ]⟩
  have hy_pref : y <+: w := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm1
    have hy1 : y <+: (List.replicate m y).flatten :=
      ⟨(List.replicate m' y).flatten, by simp [hm', List.replicate_succ]⟩
    exact List.prefix_of_prefix_length_le hy1 hw_pref (by omega)
  rw [hpow x hx_pref (Nat.gcd_dvd_left _ _), hpow y hy_pref (Nat.gcd_dvd_right _ _),
    ← List.flatten_append, ← List.replicate_add, Nat.add_comm, List.replicate_add,
    List.flatten_append]

private theorem replicate_commute {δ : Type*} {x y : List δ} (h : x ++ y = y ++ x) (k : ℕ) :
    x ++ (List.replicate k y).flatten = (List.replicate k y).flatten ++ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc, h, List.append_assoc, ih,
      List.append_assoc]

private theorem eq_of_commute_of_length_eq {δ : Type*} {u x y : List δ} (hu : u ≠ [])
    (hx : x ++ u = u ++ x) (hy : y ++ u = u ++ y) (hlen : x.length = y.length) : x = y := by
  have hupos : 0 < u.length := List.length_pos_iff.mpr hu
  have hpref : ∀ z : List δ, z ++ u = u ++ z → z <+: (List.replicate z.length u).flatten := by
    intro z hz
    have hpref2 : z <+: (List.replicate z.length u).flatten ++ z := by
      rw [← replicate_commute hz z.length]; exact List.prefix_append _ _
    exact List.prefix_of_prefix_length_le hpref2 (List.prefix_append _ _)
      (by simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
          exact Nat.le_mul_of_pos_right _ hupos)
  have hpx : x <+: (List.replicate x.length u).flatten := hpref x hx
  have hpy : y <+: (List.replicate x.length u).flatten := hlen ▸ hpref y hy
  rw [List.prefix_iff_eq_take.mp hpx, List.prefix_iff_eq_take.mp hpy, hlen]

private theorem commute_of_prefix_powers_diff {δ : Type*} {a b c : List δ}
    (ha_gt : b.length < a.length) (hab : a ++ b = b ++ a)
    (hpref : ∀ k : ℕ, (List.replicate k a).flatten <+:
      (List.replicate k b).flatten ++ (List.replicate k c).flatten) :
    a ++ c = c ++ a ∧ b ++ c = c ++ b := by
  obtain ⟨s, hs⟩ : ∃ s, a = b ++ s := by
    have h1 : a <+: b ++ c := by simpa using hpref 1
    rcases List.prefix_or_prefix_of_prefix h1 (List.prefix_append b c) with hba | ⟨s, hs⟩
    · exact absurd hba.length_le (by omega)
    · exact ⟨s, hs.symm⟩
  have hs_ne : s ≠ [] := fun hs0 => by
    rw [hs0, List.append_nil] at hs
    rw [hs] at ha_gt
    omega
  have hbs : b ++ s = s ++ b :=
    (List.append_cancel_left (by rwa [hs, List.append_assoc] at hab)).symm
  have hpow : ∀ k : ℕ, (List.replicate k a).flatten =
      (List.replicate k b).flatten ++ (List.replicate k s).flatten := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, hs, List.replicate_succ, List.flatten_cons,
        List.replicate_succ, List.flatten_cons]
      simp only [List.append_assoc]
      rw [← List.append_assoc s, replicate_commute hbs.symm k, List.append_assoc]
  have hsc : s ++ c = c ++ s := commute_of_forall_replicate_prefix fun k =>
    (List.prefix_append_right_inj _).mp (hpow k ▸ hpref k)
  have hbc : b ++ c = c ++ b := eq_of_commute_of_length_eq hs_ne
    (by rw [List.append_assoc, hsc.symm, ← List.append_assoc, hbs, List.append_assoc])
    (by rw [List.append_assoc, hbs, ← List.append_assoc, hsc.symm, List.append_assoc])
    (by simp only [List.length_append]; omega)
  exact ⟨by rw [hs, List.append_assoc, hsc, ← List.append_assoc, hbc, List.append_assoc], hbc⟩

private theorem not_equalCounts_equalitySet_ordered {β : Type*} (h' g' : Hom (Fin 3) β)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiff : ∀ w, w ≠ [] → (h' w = g' w ↔ w.count a = w.count b ∧ w.count b = w.count c))
    (ha_lt : (g' [a]).length < (h' [a]).length) (hb_lt : (g' [b]).length < (h' [b]).length)
    (hc_lt : (h' [c]).length < (g' [c]).length) : False := by
  have hbal : ∀ (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z → ∀ k : ℕ,
      h' (List.replicate k x ++ List.replicate k y ++ List.replicate k z) =
      g' (List.replicate k x ++ List.replicate k y ++ List.replicate k z) := by
    intro x y z hxy hxz hyz k
    cases k with
    | zero => simp
    | succ k =>
      refine (hiff _ (by simp)).mpr ?_
      have hone : ∀ t : Fin 3, (List.replicate (k + 1) x ++ List.replicate (k + 1) y ++
          List.replicate (k + 1) z).count t = k + 1 := fun t => by
        simp only [List.count_append, List.count_replicate, beq_iff_eq]
        fin_cases t <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      rw [hone a, hone b, hone c]
      exact ⟨rfl, rfl⟩
  have hsum_len : (h' [a]).length + (h' [b]).length + (h' [c]).length =
      (g' [a]).length + (g' [b]).length + (g' [c]).length := by
    have h1 := congrArg List.length (hbal a b c hab hac hbc 1)
    simp only [List.replicate_one, Hom.map_append, List.length_append] at h1
    exact h1
  have hcomm_of_bal : ∀ {f₁ f₂ : Hom (Fin 3) β} {x y z : Fin 3},
      (∀ k, f₁ (List.replicate k x ++ List.replicate k y ++ List.replicate k z) =
        f₂ (List.replicate k x ++ List.replicate k y ++ List.replicate k z)) →
      (f₁ [x]).length ≤ (f₂ [x]).length → f₁ [x] ++ f₂ [x] = f₂ [x] ++ f₁ [x] := by
    intro f₁ f₂ x y z hb hle
    refine commute_of_forall_replicate_prefix fun k =>
      List.prefix_of_prefix_length_le
        ⟨(List.replicate k (f₁ [y])).flatten ++ (List.replicate k (f₁ [z])).flatten, by
          simpa only [Hom.map_append, Hom.map_replicate, List.append_assoc] using hb k⟩
        (List.prefix_append _ _) ?_
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_left k hle
  have hcomm_a : h' [a] ++ g' [a] = g' [a] ++ h' [a] :=
    (hcomm_of_bal (fun k => (hbal a b c hab hac hbc k).symm) (Nat.le_of_lt ha_lt)).symm
  have hcomm_c : h' [c] ++ g' [c] = g' [c] ++ h' [c] :=
    hcomm_of_bal (hbal c a b hac.symm hbc.symm hab) (Nat.le_of_lt hc_lt)
  have ⟨hha_gc, hga_gc⟩ : h' [a] ++ g' [c] = g' [c] ++ h' [a] ∧
      g' [a] ++ g' [c] = g' [c] ++ g' [a] := by
    refine commute_of_prefix_powers_diff ha_lt hcomm_a fun k =>
      List.prefix_of_prefix_length_le
        ⟨(List.replicate k (h' [c])).flatten ++ (List.replicate k (h' [b])).flatten, by
          have hk := hbal a c b hac hab hbc.symm k
          simp only [Hom.map_append, Hom.map_replicate, List.append_assoc] at hk ⊢
          exact hk⟩
        (List.prefix_append _ _) ?_
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    nlinarith
  let p := (h' [a]).length - (g' [a]).length
  let q := (g' [c]).length - (h' [c]).length
  have hq_pos : 0 < q := by omega
  let wbad := List.replicate q a ++ List.replicate p c
  have hbad_hcomm : h' wbad ++ g' [c] = g' [c] ++ h' wbad := by
    simp only [wbad, Hom.map_append, Hom.map_replicate, List.append_assoc]
    rw [← replicate_commute hcomm_c.symm p, ← List.append_assoc, ← replicate_commute hha_gc.symm q,
      List.append_assoc]
  have hbad_gcomm : g' wbad ++ g' [c] = g' [c] ++ g' wbad := by
    simp only [wbad, Hom.map_append, Hom.map_replicate, List.append_assoc]
    rw [← replicate_commute rfl p, ← List.append_assoc, ← replicate_commute hga_gc.symm q,
      List.append_assoc]
  have hbad_len : (h' wbad).length = (g' wbad).length := by
    simp only [wbad, Hom.map_append, Hom.map_replicate, List.length_append, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    have : (h' [a]).length = (g' [a]).length + p := by omega
    have : (g' [c]).length = (h' [c]).length + q := by omega
    nlinarith
  have hbad_ne : wbad ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_length_pos (by simpa using hq_pos)) _
  have hbad_counts := (hiff wbad hbad_ne).mp
    (eq_of_commute_of_length_eq (List.ne_nil_of_length_pos (by omega))
      hbad_hcomm hbad_gcomm hbad_len)
  have hcb : wbad.count b = 0 := by simp [wbad, List.count_replicate, hab, hbc.symm]
  have hca : wbad.count a = q := by simp [wbad, List.count_replicate, hac.symm]
  omega

private theorem not_equalCounts_equalitySet {β : Type*} (h g : Hom (Fin 3) β) :
    equalitySet h g ≠
      {w : List (Fin 3) | w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2} := by
  intro heq
  let L : _root_.Language (Fin 3) :=
    {w | w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2}
  have hmem : ∀ w, w ∈ L → h w = g w := fun w hw => by
    have : w ∈ equalitySet h g := by rw [heq]; exact hw
    exact this.2
  have hmem_iff : ∀ w, w ≠ [] → (h w = g w ↔ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2) :=
    fun w hne => by
      have h1 := Set.ext_iff.mp heq w
      change (w ≠ [] ∧ h w = g w) ↔ (w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2) at h1
      simpa [hne] using h1
  let d : Fin 3 → ℤ := fun i => ((h [i]).length : ℤ) - ((g [i]).length : ℤ)
  have hd_sum : d 0 + d 1 + d 2 = 0 := by
    have h012 := congrArg List.length (hmem [0, 1, 2] ⟨List.cons_ne_nil _ _, rfl, rfl⟩)
    rw [Hom.map_cons h 0 [1, 2], Hom.map_cons h 1 [2], Hom.map_cons g 0 [1, 2],
      Hom.map_cons g 1 [2], List.length_append, List.length_append, List.length_append,
      List.length_append] at h012
    dsimp only [d]; omega
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := by
    intro i hdi
    have hi_len : (h [i]).length = (g [i]).length := by dsimp only [d] at hdi; omega
    have hperm : ∃ j k : Fin 3, [i, j, k] ∈ L := by
      fin_cases i
      · exact ⟨1, 2, ⟨List.cons_ne_nil _ _, rfl, rfl⟩⟩
      · exact ⟨0, 2, ⟨List.cons_ne_nil _ _, rfl, rfl⟩⟩
      · exact ⟨0, 1, ⟨List.cons_ne_nil _ _, rfl, rfl⟩⟩
    obtain ⟨j, k, hijk⟩ := hperm
    have hjk := hmem [i, j, k] hijk
    rw [Hom.map_cons h i [j, k], Hom.map_cons g i [j, k]] at hjk
    have hi_eq : h [i] = g [i] := (List.append_inj hjk hi_len).1
    have hbad := (hmem_iff [i] (List.cons_ne_nil _ _)).mp hi_eq
    fin_cases i <;> simp at hbad
  have hcount_perm : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      ∀ w : List (Fin 3),
        (w.count 0 = w.count 1 ∧ w.count 1 = w.count 2) ↔
        (w.count a = w.count b ∧ w.count b = w.count c) := by
    intro a b c hab hac hbc w
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> omega
  have hpos : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      0 < d a → 0 < d b → d c < 0 → False := fun a b c hab hac hbc ha hb hc =>
    not_equalCounts_equalitySet_ordered h g a b c hab hac hbc
      (fun w hne => (hmem_iff w hne).trans (hcount_perm a b c hab hac hbc w))
      (by dsimp [d] at ha; omega) (by dsimp [d] at hb; omega) (by dsimp [d] at hc; omega)
  have hneg : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      d a < 0 → d b < 0 → 0 < d c → False := fun a b c hab hac hbc ha hb hc =>
    not_equalCounts_equalitySet_ordered g h a b c hab hac hbc
      (fun w hne => by
        rw [eq_comm]
        exact (hmem_iff w hne).trans (hcount_perm a b c hab hac hbc w))
      (by dsimp [d] at ha; omega) (by dsimp [d] at hb; omega) (by dsimp [d] at hc; omega)
  have h0 := hd_ne 0
  have h1 := hd_ne 1
  have h2 := hd_ne 2
  by_cases h0p : 0 < d 0
  · by_cases h1p : 0 < d 1
    · exact hpos 0 1 2 (by decide) (by decide) (by decide) h0p h1p (by omega)
    · by_cases h2p : 0 < d 2
      · exact hpos 0 2 1 (by decide) (by decide) (by decide) h0p h2p (by omega)
      · exact hneg 1 2 0 (by decide) (by decide) (by decide) (by omega) (by omega) h0p
  · by_cases h1p : 0 < d 1
    · by_cases h2p : 0 < d 2
      · exact hpos 1 2 0 (by decide) (by decide) (by decide) h1p h2p (by omega)
      · exact hneg 0 2 1 (by decide) (by decide) (by decide) (by omega) (by omega) h1p
    · exact hneg 0 1 2 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality sets are not closed under intersection: over `Fin 3`,
`{w ≠ [] | #₀(w) = #₁(w) = #₂(w)}` is the intersection of two equality sets yet is not an
equality set [HarjuKarhumaki1997, Theorem 5.3, p. 470]. -/
theorem not_equalitySet_inter_equalCounts :
    ∃ (h₁ g₁ h₂ g₂ : Hom (Fin 3) Unit),
      ∀ {β : Type*} (h g : Hom (Fin 3) β),
        equalitySet h g ≠ equalitySet h₁ g₁ ⊓ equalitySet h₂ g₂ := by
  let ind (k : Fin 3) : Hom (Fin 3) Unit := Hom.lift fun i => if i = k then [()] else []
  have hlen_ind : ∀ (k : Fin 3) (w : List (Fin 3)), (ind k w).length = w.count k := by
    intro k w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Hom.map_cons (ind k) x w, List.length_append, ih, List.count_cons,
        Hom.lift_apply_singleton]
      by_cases hxk : x = k
      · subst hxk; simp; omega
      · simp [hxk]
  have heq_inter : equalitySet (ind 0) (ind 1) ⊓ equalitySet (ind 1) (ind 2) =
      {w : List (Fin 3) | w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2} := by
    ext w
    have hunit : ∀ u v : List Unit, u = v ↔ u.length = v.length := fun u v =>
      ⟨congrArg List.length, fun h => List.ext_getElem h fun _ _ _ => rfl⟩
    change (w ≠ [] ∧ ind 0 w = ind 1 w) ∧ (w ≠ [] ∧ ind 1 w = ind 2 w) ↔
      w ≠ [] ∧ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2
    rw [hunit, hunit, hlen_ind, hlen_ind, hlen_ind]
    tauto
  refine ⟨ind 0, ind 1, ind 1, ind 2, fun h g heq => ?_⟩
  rw [heq_inter] at heq
  exact not_equalCounts_equalitySet h g heq

end Cslib.Language
