/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.Morphism
public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Computability.MyhillNerode

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.List

/-!
# Regularity and effective construction of equality sets

Canonical overflow automata, regularity characterizations, bounded-delay regularity, and the
executable finite-automaton construction (relative to Boolean solvability oracles) for regular
equality sets and generalized equality sets from Harju and Karhumäki
[HarjuKarhumaki1997, Chapter 7, §§5.3–5.4, pp. 471–477].

## Main definitions

* `Cslib.Language.Overflow`, `Cslib.Language.Overflow.ofPair`, `Cslib.Language.Overflow.step`:
  canonical signed overflow words `β(w) = g(w)⁻¹ h(w)` and their partial transition action.
* `Cslib.Language.overflowDA`: the (possibly infinite-state) deterministic overflow automaton
  accepting a generalized equality set `E(h, g, u₁, u₂, v₁, v₂)` [HarjuKarhumaki1997, §5.3].
* `Cslib.Language.ActiveOverflow`: the reachable and co-accessible overflow states.
* `Cslib.Language.boundedEqualitySet`: the overflow-bounded equality set `E_k(h, g)`
  [HarjuKarhumaki1997, §5.3, p. 473].
* `Cslib.Language.SolvabilityCondition`, `Cslib.Language.StrongSolvabilityCondition`: Boolean
  oracle structures (`decideLeft`, `decideRight`, `decideGPCP : ... → Bool`, without a Mathlib
  `Computable` constraint) witnessing Harju and Karhumäki's solvability and strong solvability
  (GPCP) conditions [HarjuKarhumaki1997, §5.4, pp. 474–477].
* `Cslib.Language.effectiveGenEqualityDA`, `Cslib.Language.effectiveEqualityZeroDA`,
  `Cslib.Language.effectiveEqualityDA`, `Cslib.Language.effectiveEqualityDAOfStrong`: executable
  Lean finite deterministic automata constructed by breadth-first state discovery relative to the
  supplied Boolean oracle when the equality set is regular [HarjuKarhumaki1997, Theorems 5.8 and
  5.9, Corollary 5.2, pp. 476–477].

## Main results

* `Cslib.Language.language_overflowDA`: `overflowDA` accepts `genEqualitySet h g u₁ u₂ v₁ v₂`.
* `Cslib.Language.leftQuotient_genEqualitySet`,
  `Cslib.Language.leftQuotient_genEqualitySet_disjoint_or_eq`: left quotients of generalized
  equality sets are generalized equality sets and are pairwise disjoint or equal
  [HarjuKarhumaki1997, Lemmas 5.3 and 5.4, p. 475].
* `Cslib.Language.isRegular_genEqualitySet_iff_finite_activeOverflow`,
  `Cslib.Language.isRegular_equalitySet_iff_finite_activeOverflow`: regularity equals finiteness of
  the minimal overflow automaton [HarjuKarhumaki1997, Theorems 5.4 and 5.7, pp. 472, 475].
* `Cslib.Language.isRegular_equalitySet_iff_exists_boundedEqualitySet`: `E(h, g)` is regular iff
  `E(h, g) = E_k(h, g)` for some `k` [HarjuKarhumaki1997, Theorem 5.5, p. 473].
* `Cslib.Language.isRegular_equalitySet_of_hasBoundedDelay`: equality sets of bounded-delay
  morphisms are regular [HarjuKarhumaki1997, Theorem 5.6, p. 473].
* `Cslib.Language.effectiveEqualityDA_language`,
  `Cslib.Language.effectiveEqualityZeroDA_language`,
  `Cslib.Language.effectiveGenEqualityDA_language`,
  `Cslib.Language.effectiveEqualityDAOfStrong_language`: language correctness of the
  oracle-relative finite-automaton constructions [HarjuKarhumaki1997, Theorems 5.8 and 5.9,
  Corollary 5.2, pp. 476–477].

## References

* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  §§5.3–5.4, pp. 471–477][HarjuKarhumaki1997]
-/

public section

namespace Cslib.Language

open _root_.Language
open scoped Computability

variable {α β : Type*}

/-! ### Canonical overflow words -/

@[expose] public section OverflowDef

/-- A canonical reduced overflow word in the free group on `β`: either empty (`zero`), positive
nonempty (`left a t` representing `a :: t`), or negative nonempty (`right a t` representing
`(a :: t)⁻¹`) [HarjuKarhumaki1997, §5.3, p. 471]. -/
inductive Overflow (β : Type*) where
  /-- Empty overflow `1`. -/
  | zero : Overflow β
  /-- Positive nonempty overflow `head :: tail`, meaning the first word leads by `head :: tail`. -/
  | left (head : β) (tail : List β) : Overflow β
  /-- Negative nonempty overflow `(head :: tail)⁻¹`, meaning the second word leads by
  `head :: tail`. -/
  | right (head : β) (tail : List β) : Overflow β
  deriving DecidableEq

end OverflowDef

namespace Overflow

/-- The length of an overflow word. -/
@[expose] def length : Overflow β → ℕ
  | .zero => 0
  | .left _ t => t.length + 1
  | .right _ t => t.length + 1

/-- The underlying list of letters of an overflow word (forgetting its sign). -/
@[expose] def toWord : Overflow β → List β
  | .zero => []
  | .left a t => a :: t
  | .right a t => a :: t

@[simp] theorem length_toWord (s : Overflow β) : s.toWord.length = s.length := by
  cases s <;> rfl

/-- Compare two words by stripping their maximal common prefix; returns `none` when they diverge
at a letter. -/
@[expose] def ofPair [DecidableEq β] : List β → List β → Option (Overflow β)
  | [], [] => some .zero
  | a :: x, [] => some (.left a x)
  | [], b :: y => some (.right b y)
  | a :: x, b :: y => if a = b then ofPair x y else none

/-- Advance an overflow state by appending `x` to the first word and `y` to the second word. -/
@[expose] def step [DecidableEq β] : Overflow β → List β → List β → Option (Overflow β)
  | .zero, x, y => ofPair x y
  | .left a t, x, y => ofPair ((a :: t) ++ x) y
  | .right a t, x, y => ofPair x ((a :: t) ++ y)

@[simp] theorem ofPair_append_left [DecidableEq β] (p x y : List β) :
    ofPair (p ++ x) (p ++ y) = ofPair x y := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ofPair, ih]

@[simp] theorem ofPair_self [DecidableEq β] (x : List β) : ofPair x x = some .zero := by
  have h := ofPair_append_left x [] []
  simpa [ofPair] using h

theorem ofPair_eq_some_zero_iff [DecidableEq β] {x y : List β} :
    ofPair x y = some .zero ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [ofPair]
  | cons a x ih =>
    cases y with
    | nil => simp [ofPair]
    | cons b y =>
      by_cases hab : a = b
      · subst hab; simp [ofPair, ih]
      · simp [ofPair, hab]

theorem ofPair_eq_some_left_iff [DecidableEq β] {x y : List β} {a : β} {t : List β} :
    ofPair x y = some (.left a t) ↔ x = y ++ (a :: t) := by
  induction x generalizing y with
  | nil => cases y <;> simp [ofPair]
  | cons c x ih =>
    cases y with
    | nil => simp [ofPair]
    | cons b y =>
      by_cases hcb : c = b
      · subst hcb; simp [ofPair, ih]
      · simp [ofPair, hcb]

theorem ofPair_eq_some_right_iff [DecidableEq β] {x y : List β} {a : β} {t : List β} :
    ofPair x y = some (.right a t) ↔ y = x ++ (a :: t) := by
  induction x generalizing y with
  | nil => cases y <;> simp [ofPair]
  | cons c x ih =>
    cases y with
    | nil => simp [ofPair]
    | cons b y =>
      by_cases hcb : c = b
      · subst hcb; simp [ofPair, ih]
      · simp [ofPair, hcb, eq_comm]

theorem ofPair_eq_none_iff [DecidableEq β] {x y : List β} :
    ofPair x y = none ↔ ¬(x <+: y) ∧ ¬(y <+: x) := by
  induction x generalizing y with
  | nil => cases y <;> simp [ofPair]
  | cons a x ih =>
    cases y with
    | nil => simp [ofPair]
    | cons b y =>
      by_cases hab : a = b
      · subst hab; simp [ofPair, ih]
      · simp [ofPair, hab, Ne.symm hab]

theorem ofPair_append [DecidableEq β] (x₀ x₁ y₀ y₁ : List β) :
    ofPair (x₀ ++ x₁) (y₀ ++ y₁) = (ofPair x₀ y₀).bind fun s => step s x₁ y₁ := by
  rcases h : ofPair x₀ y₀ with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩)
  · simp only [Option.bind_none]
    rw [ofPair_eq_none_iff] at h ⊢
    constructor
    · rintro ⟨w, hw⟩
      rw [List.append_assoc] at hw
      rcases List.append_eq_append_iff.mp hw with ⟨z, hz, _⟩ | ⟨z, hz, _⟩
      · exact h.1 ⟨z, hz.symm⟩
      · exact h.2 ⟨z, hz.symm⟩
    · rintro ⟨w, hw⟩
      rw [List.append_assoc] at hw
      rcases List.append_eq_append_iff.mp hw with ⟨z, hz, _⟩ | ⟨z, hz, _⟩
      · exact h.2 ⟨z, hz.symm⟩
      · exact h.1 ⟨z, hz.symm⟩
  · rw [ofPair_eq_some_zero_iff] at h
    subst h
    simp [step]
  · rw [ofPair_eq_some_left_iff] at h
    subst h
    simp [step, List.append_assoc]
  · rw [ofPair_eq_some_right_iff] at h
    subst h
    simp [step, List.append_assoc]

@[simp] theorem step_nil [DecidableEq β] (s : Overflow β) : step s [] [] = some s := by
  cases s <;> simp [step, ofPair]

theorem step_append [DecidableEq β] (s : Overflow β) (x₀ x₁ y₀ y₁ : List β) :
    step s (x₀ ++ x₁) (y₀ ++ y₁) = (step s x₀ y₀).bind fun s' => step s' x₁ y₁ := by
  cases s with
  | zero => exact ofPair_append x₀ x₁ y₀ y₁
  | left a t =>
    simp only [step, ← List.append_assoc]
    exact ofPair_append ((a :: t) ++ x₀) x₁ y₀ y₁
  | right a t =>
    simp only [step, ← List.append_assoc]
    exact ofPair_append x₀ x₁ ((a :: t) ++ y₀) y₁

theorem step_eq_some_zero_iff [DecidableEq β] {s : Overflow β} {x y : List β} :
    step s x y = some .zero ↔
      match s with
      | .zero => x = y
      | .left a t => (a :: t) ++ x = y
      | .right a t => x = (a :: t) ++ y := by
  cases s <;> simp [step, ofPair_eq_some_zero_iff]

/-- If two overflow states reach `.zero` on the same suffix pair `(x, y)`, they are equal. -/
theorem eq_of_step_eq_some_zero [DecidableEq β] {s₁ s₂ : Overflow β} {x y : List β}
    (h₁ : step s₁ x y = some .zero) (h₂ : step s₂ x y = some .zero) : s₁ = s₂ := by
  rw [step_eq_some_zero_iff] at h₁ h₂
  cases s₁ <;> cases s₂ <;> simp only at h₁ h₂
  · rfl
  · have := congrArg List.length h₂; rw [h₁, List.length_append] at this; simp at this
  · have := congrArg List.length h₂; rw [h₁, List.length_append] at this; simp at this
  · have := congrArg List.length h₁; rw [h₂, List.length_append] at this; simp at this
  · have hcons := List.append_cancel_right (h₁.trans h₂.symm)
    cases hcons; rfl
  · have hlen1 := congrArg List.length h₁
    have hlen2 := congrArg List.length h₂
    simp only [List.length_append, List.length_cons] at hlen1 hlen2
    omega
  · have := congrArg List.length h₁; rw [h₂, List.length_append] at this; simp at this
  · have hlen1 := congrArg List.length h₁
    have hlen2 := congrArg List.length h₂
    simp only [List.length_append, List.length_cons] at hlen1 hlen2
    omega
  · have hcons := List.append_cancel_right (h₁.symm.trans h₂)
    cases hcons; rfl

end Overflow

/-! ### The infinite-state overflow automaton and left quotients (§5.3–§5.4) -/

/-- The (possibly infinite-state) deterministic overflow automaton `A'(h, g)` for a generalized
equality set `E(h, g, u₁, u₂, v₁, v₂)` [HarjuKarhumaki1997, §5.3, pp. 471–472]. -/
@[expose] def overflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Cslib.Automata.DA.FinAcc (Option (Overflow β)) α where
  tr os a := os.bind fun s => Overflow.step s (h [a]) (g [a])
  start := Overflow.ofPair u₁ v₁
  accept := {os | os.bind (fun s => Overflow.step s u₂ v₂) = some .zero}

theorem mtr_overflowDA_from [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (os : Option (Overflow β)) (w : List α) :
    (overflowDA h g u₁ u₂ v₁ v₂).mtr os w =
      os.bind fun s => Overflow.step s (h w) (g w) := by
  induction w generalizing os with
  | nil =>
    rw [Hom.map_nil, Hom.map_nil]
    change os = os.bind fun s => Overflow.step s [] []
    cases os <;> simp
  | cons a w ih =>
    change (overflowDA h g u₁ u₂ v₁ v₂).mtr
        (os.bind fun s => Overflow.step s (h [a]) (g [a])) w = _
    rw [ih, Option.bind_assoc]
    congr 1; funext s
    rw [Hom.map_cons h a w, Hom.map_cons g a w, Overflow.step_append]

theorem mtr_overflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) (w : List α) :
    (overflowDA h g u₁ u₂ v₁ v₂).mtr (overflowDA h g u₁ u₂ v₁ v₂).start w =
      Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) := by
  rw [mtr_overflowDA_from, overflowDA]
  exact (Overflow.ofPair_append u₁ (h w) v₁ (g w)).symm

/-- `overflowDA h g u₁ u₂ v₁ v₂` accepts `genEqualitySet h g u₁ u₂ v₁ v₂`
[HarjuKarhumaki1997, §5.3, p. 472]. -/
theorem language_overflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Cslib.Automata.Acceptor.language (overflowDA h g u₁ u₂ v₁ v₂) =
      genEqualitySet h g u₁ u₂ v₁ v₂ := by
  ext w
  change (overflowDA h g u₁ u₂ v₁ v₂).mtr (overflowDA h g u₁ u₂ v₁ v₂).start w ∈
      (overflowDA h g u₁ u₂ v₁ v₂).accept ↔ _
  rw [mtr_overflowDA]
  change (Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w)).bind
      (fun s => Overflow.step s u₂ v₂) = some .zero ↔ _
  rw [← Overflow.ofPair_append, Overflow.ofPair_eq_some_zero_iff]
  rfl

/-- Every left quotient of a generalized equality set is empty or a generalized equality set
determined by its overflow [HarjuKarhumaki1997, Lemma 5.3, p. 475]. -/
theorem leftQuotient_genEqualitySet [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (u : List α) :
    (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u =
      match Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with
      | none => 0
      | some .zero => genEqualitySet h g [] u₂ [] v₂
      | some (.left a t) => genEqualitySet h g (a :: t) u₂ [] v₂
      | some (.right a t) => genEqualitySet h g [] u₂ (a :: t) v₂ := by
  ext w
  have hiff : u ++ w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ ↔
      (Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u)).bind
        (fun s => Overflow.step s (h w ++ u₂) (g w ++ v₂)) = some .zero := by
    rw [mem_genEqualitySet, ← Overflow.ofPair_eq_some_zero_iff, Hom.map_append, Hom.map_append]
    have hL : u₁ ++ (h u ++ h w) ++ u₂ = (u₁ ++ h u) ++ (h w ++ u₂) := by
      simp [List.append_assoc]
    have hR : v₁ ++ (g u ++ g w) ++ v₂ = (v₁ ++ g u) ++ (g w ++ v₂) := by
      simp [List.append_assoc]
    rw [hL, hR, Overflow.ofPair_append]
  rw [Language.mem_leftQuotient, hiff]
  rcases Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | (_ | ⟨a, t⟩ | ⟨a, t⟩)
  · simp [Language.notMem_zero]
  · simp [Overflow.step_eq_some_zero_iff]
  · simp [Overflow.step_eq_some_zero_iff, List.append_assoc]
  · simp [Overflow.step_eq_some_zero_iff, List.append_assoc]

/-- Two left quotients of a generalized equality set are either disjoint or equal
[HarjuKarhumaki1997, Lemma 5.4, p. 475]. -/
theorem leftQuotient_genEqualitySet_disjoint_or_eq (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (u v : List α) :
    Disjoint ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u)
      ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient v) ∨
    (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u =
      (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient v := by
  classical
  by_cases hdisj : Disjoint ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u)
      ((genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient v)
  · exact Or.inl hdisj
  · right
    have ⟨w, hwu, hwv⟩ : ∃ w, w ∈ (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient u ∧
        w ∈ (genEqualitySet h g u₁ u₂ v₁ v₂).leftQuotient v := by
      by_contra hnone
      push Not at hnone
      apply hdisj
      rw [disjoint_iff_inf_le]
      intro w ⟨hwu, hwv⟩
      exact hnone w hwu hwv
    have hstep : ∀ x : List α, x ++ w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ →
        ∃ s, Overflow.ofPair (u₁ ++ h x) (v₁ ++ g x) = some s ∧
          Overflow.step s (h w ++ u₂) (g w ++ v₂) = some .zero := by
      intro x hx
      have hx' : Overflow.ofPair ((u₁ ++ h x) ++ (h w ++ u₂)) ((v₁ ++ g x) ++ (g w ++ v₂)) =
          some .zero := by
        rw [Overflow.ofPair_eq_some_zero_iff]
        simpa [Hom.map_append, List.append_assoc] using hx
      rw [Overflow.ofPair_append] at hx'
      rcases hox : Overflow.ofPair (u₁ ++ h x) (v₁ ++ g x) with _ | s
      · simp [hox] at hx'
      · rw [hox] at hx'
        exact ⟨s, rfl, hx'⟩
    obtain ⟨su, hsu, hsu_zero⟩ := hstep u hwu
    obtain ⟨sv, hsv, hsv_zero⟩ := hstep v hwv
    have heq : su = sv := Overflow.eq_of_step_eq_some_zero hsu_zero hsv_zero
    rw [leftQuotient_genEqualitySet, leftQuotient_genEqualitySet, hsu, hsv, heq]

/-! ### Reachable co-accessible overflows and regularity (Theorems 5.4, 5.5, 5.7) -/

/-- An overflow state is *reachable* from `(u₁, v₁)` if some prefix word `u` produces it. -/
@[expose] def ReachableOverflow [DecidableEq β] (h g : Hom α β) (u₁ v₁ : List β)
    (s : Overflow β) : Prop :=
  ∃ u : List α, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some s

/-- An overflow state is *co-accessible* for `(u₂, v₂)` if some suffix word `w` completes it to
`.zero`. -/
@[expose] def CoaccessibleOverflow [DecidableEq β] (h g : Hom α β) (u₂ v₂ : List β)
    (s : Overflow β) : Prop :=
  ∃ w : List α, Overflow.step s (h w ++ u₂) (g w ++ v₂) = some .zero

/-- The set of reachable and co-accessible overflow states — the states of the trimmed minimal
automaton `A(h, g)` [HarjuKarhumaki1997, §5.3, p. 472]. -/
@[expose] def ActiveOverflow [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    Set (Overflow β) :=
  {s | ReachableOverflow h g u₁ v₁ s ∧ CoaccessibleOverflow h g u₂ v₂ s}

private theorem coaccessibleOverflow_of_step [DecidableEq β] {h g : Hom α β}
    {u₂ v₂ : List β} {t₀ t : Overflow β} {a : α}
    (hstep : Overflow.step t₀ (h [a]) (g [a]) = some t)
    (hco : CoaccessibleOverflow h g u₂ v₂ t) :
    CoaccessibleOverflow h g u₂ v₂ t₀ := by
  obtain ⟨w, hw⟩ := hco
  refine ⟨a :: w, ?_⟩
  rw [Hom.map_cons h a w, Hom.map_cons g a w, List.append_assoc, List.append_assoc,
    Overflow.step_append, hstep, Option.bind_some]
  exact hw

/-- Every prefix of a word reaching a co-accessible overflow state passes through an active
overflow state. -/
theorem activeOverflow_of_prefix [DecidableEq β] {h g : Hom α β} {u₁ u₂ v₁ v₂ : List β}
    {w u : List α} {s : Overflow β} (hu : u <+: w)
    (hw : Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) = some s)
    (hco : CoaccessibleOverflow h g u₂ v₂ s) :
    ∃ t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t := by
  obtain ⟨v, rfl⟩ := hu
  rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
    Overflow.ofPair_append] at hw
  rcases hu' : Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | t
  · simp [hu'] at hw
  · rw [hu', Option.bind_some] at hw
    obtain ⟨z, hz⟩ := hco
    refine ⟨t, ⟨⟨u, hu'⟩, ⟨v ++ z, ?_⟩⟩, rfl⟩
    rw [Hom.map_append, Hom.map_append, List.append_assoc, List.append_assoc,
      Overflow.step_append, hw, Option.bind_some]
    exact hz

private theorem activeOverflow_of_prefix_mem_genEqualitySet [DecidableEq β] {h g : Hom α β}
    {u₁ u₂ v₁ v₂ : List β} {w u : List α}
    (hw : w ∈ genEqualitySet h g u₁ u₂ v₁ v₂) (hu : u <+: w) :
    ∃ t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t := by
  have hzero : Overflow.ofPair ((u₁ ++ h w) ++ u₂) ((v₁ ++ g w) ++ v₂) = some .zero :=
    Overflow.ofPair_eq_some_zero_iff.mpr hw
  rw [Overflow.ofPair_append] at hzero
  rcases hw' : Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) with _ | s
  · simp [hw'] at hzero
  · rw [hw', Option.bind_some] at hzero
    exact activeOverflow_of_prefix hu hw' ⟨[], by simpa using hzero⟩

theorem isRegular_equalitySet_iff_equalitySetZero (h g : Hom α β) :
    (equalitySet h g).IsRegular ↔ (equalitySetZero h g).IsRegular := by
  constructor
  · intro hreg
    rw [equalitySetZero_eq_add_one]
    exact hreg.add IsRegular.one
  · intro hreg
    have hEq : equalitySet h g = equalitySetZero h g ⊓ (1 : _root_.Language α)ᶜ := by
      ext w
      change (w ≠ [] ∧ h w = g w) ↔ h w = g w ∧ w ≠ []
      exact and_comm
    rw [hEq]
    exact hreg.inf IsRegular.one.compl

/-- The trimmed overflow automaton on a set `Q` of overflow states (sending transitions outside `Q`
to the dead state `none`). -/
@[expose] def trimmedOverflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)] :
    Cslib.Automata.DA.FinAcc (Option {s // s ∈ Q}) α where
  tr os a := os.bind fun s =>
    match Overflow.step s.val (h [a]) (g [a]) with
    | some s' => if hs' : s' ∈ Q then some ⟨s', hs'⟩ else none
    | none => none
  start :=
    match Overflow.ofPair u₁ v₁ with
    | some s₀ => if hs₀ : s₀ ∈ Q then some ⟨s₀, hs₀⟩ else none
    | none => none
  accept := {os | ∃ s, os = some s ∧ Overflow.step s.val u₂ v₂ = some .zero}

private theorem trimmedOverflowDA_mtr_eq_some_iff [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)] (w : List α)
    (s : Overflow β) :
    ((trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w).map
        Subtype.val = some s ↔
      Overflow.ofPair (u₁ ++ h w) (v₁ ++ g w) = some s ∧
        ∀ u, u <+: w → ∃ t ∈ Q, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    simp only [trimmedOverflowDA, Cslib.FLTS.mtr, List.foldl_nil, Hom.map_nil, List.append_nil]
    rcases h0 : Overflow.ofPair u₁ v₁ with _ | s₀
    · simp
    · by_cases hs₀ : s₀ ∈ Q
      · simp only [hs₀, ↓reduceDIte, Option.map_some, Option.some.injEq]
        refine ⟨fun heq => ⟨heq, fun u hu => ?_⟩, fun ⟨heq, _⟩ => heq⟩
        rw [List.prefix_nil.mp hu]
        exact ⟨s₀, hs₀, by simpa using h0⟩
      · simp only [hs₀, ↓reduceDIte, Option.map_none, reduceCtorEq, false_iff, not_and]
        intro _ hall
        obtain ⟨t, htQ, ht⟩ := hall [] List.nil_prefix
        simp only [Hom.map_nil, List.append_nil, h0, Option.some.injEq] at ht
        exact hs₀ (ht ▸ htQ)
  | append_singleton w a ih =>
    have hstep_mtr :
        (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start (w ++ [a]) =
        (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).tr
          ((trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
            (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w) a := by
      simp [Cslib.FLTS.mtr]
    rw [hstep_mtr]
    constructor
    · intro hmap
      rcases hmtr : (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w with _ | ⟨s₀, hs₀Q⟩
      · rw [hmtr] at hmap
        simp [trimmedOverflowDA] at hmap
      · have ih0 := (ih s₀).mp (by simp [hmtr])
        rw [hmtr] at hmap
        simp only [trimmedOverflowDA, Option.bind_some] at hmap
        rcases hst : Overflow.step s₀ (h [a]) (g [a]) with _ | s₁
        · simp [hst] at hmap
        · rw [hst] at hmap
          by_cases hs₁Q : s₁ ∈ Q
          · simp only [hs₁Q, ↓reduceDIte, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            have hwa : Overflow.ofPair (u₁ ++ h (w ++ [a])) (v₁ ++ g (w ++ [a])) = some s₁ := by
              rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
                Overflow.ofPair_append, ih0.1, Option.bind_some]
              exact hst
            refine ⟨hwa, fun u hu => ?_⟩
            obtain ⟨r, hr⟩ := hu
            cases r using List.reverseRecOn with
            | nil =>
              rw [List.append_nil] at hr
              subst hr
              exact ⟨s₁, hs₁Q, hwa⟩
            | append_singleton r b =>
              rw [← List.append_assoc] at hr
              have hup : u <+: w := ⟨r, (List.append_inj_left' hr rfl).symm ▸ rfl⟩
              exact ih0.2 u hup
          · simp [hs₁Q] at hmap
    · rintro ⟨hwa, hall⟩
      obtain ⟨s₀, hs₀Q, hs₀⟩ := hall w (List.prefix_append _ _)
      have hmtr_some : ((trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w).map Subtype.val = some s₀ :=
        (ih s₀).mpr ⟨hs₀, fun u hu => hall u (hu.trans (List.prefix_append _ _))⟩
      rcases hmtr : (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
          (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w with _ | ⟨s', hs'Q⟩
      · simp [hmtr] at hmtr_some
      · simp only [hmtr, Option.map_some, Option.some.injEq] at hmtr_some
        subst hmtr_some
        have hst : Overflow.step s' (h [a]) (g [a]) = some s := by
          rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
            Overflow.ofPair_append, hs₀, Option.bind_some] at hwa
          exact hwa
        obtain ⟨t, htQ, ht⟩ := hall (w ++ [a]) List.prefix_rfl
        rw [hwa, Option.some.injEq] at ht
        have hsQ : s ∈ Q := ht ▸ htQ
        simp [trimmedOverflowDA, hst, hsQ]

theorem language_trimmedOverflowDA_of_subset [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)] :
    Cslib.Automata.Acceptor.language (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q) =
      {w | w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ ∧
        ∀ u, u <+: w → ∃ t ∈ Q, Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t} := by
  ext w
  change (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
      (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w ∈
      (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).accept ↔ _
  constructor
  · rintro ⟨s, hs, hacc⟩
    have hm := (trimmedOverflowDA_mtr_eq_some_iff h g u₁ u₂ v₁ v₂ Q w s.val).mp (by simp [hs])
    refine ⟨?_, hm.2⟩
    rw [mem_genEqualitySet, ← Overflow.ofPair_eq_some_zero_iff, Overflow.ofPair_append, hm.1,
      Option.bind_some]
    exact hacc
  · rintro ⟨hw, hall⟩
    obtain ⟨s, -, hs⟩ := hall w List.prefix_rfl
    have hm := (trimmedOverflowDA_mtr_eq_some_iff h g u₁ u₂ v₁ v₂ Q w s).mpr ⟨hs, hall⟩
    rcases hmtr : (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).mtr
        (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q).start w with _ | s'
    · simp [hmtr] at hm
    · simp only [hmtr, Option.map_some, Option.some.injEq] at hm
      refine ⟨s', rfl, ?_⟩
      rw [hm]
      have hzero : Overflow.ofPair (u₁ ++ h w ++ u₂) (v₁ ++ g w ++ v₂) = some .zero :=
        Overflow.ofPair_eq_some_zero_iff.mpr hw
      rw [Overflow.ofPair_append, hs, Option.bind_some] at hzero
      exact hzero

theorem language_trimmedOverflowDA [DecidableEq β] (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β)
    (Q : Set (Overflow β)) [DecidablePred (· ∈ Q)]
    (hQ : ActiveOverflow h g u₁ u₂ v₁ v₂ ⊆ Q) :
    Cslib.Automata.Acceptor.language (trimmedOverflowDA h g u₁ u₂ v₁ v₂ Q) =
      genEqualitySet h g u₁ u₂ v₁ v₂ := by
  rw [language_trimmedOverflowDA_of_subset]
  ext w
  refine ⟨fun h => h.1, fun hw => ⟨hw, fun u hu => ?_⟩⟩
  obtain ⟨t, htAct, ht⟩ := activeOverflow_of_prefix_mem_genEqualitySet hw hu
  exact ⟨t, hQ htAct, ht⟩

private theorem isRegular_of_da_finite {S : Type*} [Finite S]
    (M : Cslib.Automata.DA.FinAcc S α) :
    (Cslib.Automata.Acceptor.language M).IsRegular := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  rw [IsRegular.iff_dfa]
  let M' : Cslib.Automata.DA.FinAcc (Fin n) α :=
    { tr := fun q a => e (M.tr (e.symm q) a)
      start := e M.start
      accept := e.symm ⁻¹' M.accept }
  refine ⟨Fin n, inferInstance, M', ?_⟩
  have hmtr : ∀ (w : List α) (s : S), M'.mtr (e s) w = e (M.mtr s w) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons a w ih =>
      intro s
      change M'.mtr (M'.tr (e s) a) w = e (M.mtr (M.tr s a) w)
      simp only [M', Equiv.symm_apply_apply]
      exact ih (M.tr s a)
  ext w
  change M'.mtr M'.start w ∈ M'.accept ↔ M.mtr M.start w ∈ M.accept
  simp only [M', Set.mem_preimage]
  rw [hmtr, Equiv.symm_apply_apply]

/-- Regularity of a generalized equality set is equivalent to finiteness of its active overflow
states [HarjuKarhumaki1997, Theorem 5.4, p. 472; Theorem 5.7, p. 475]. -/
theorem isRegular_genEqualitySet_iff_finite_activeOverflow [DecidableEq β]
    (h g : Hom α β) (u₁ u₂ v₁ v₂ : List β) :
    (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular ↔
      (ActiveOverflow h g u₁ u₂ v₁ v₂).Finite := by
  classical
  constructor
  · intro hreg
    obtain ⟨State, hfin, M, hM⟩ := IsRegular.iff_dfa.mp hreg
    let f : ActiveOverflow h g u₁ u₂ v₁ v₂ → State :=
      fun s => M.mtr M.start (Classical.choose s.property.1)
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ hfeq
      apply Subtype.ext
      obtain ⟨w, hw⟩ := s₁.property.2
      have hu₁ : Overflow.ofPair (u₁ ++ h (Classical.choose s₁.property.1))
          (v₁ ++ g (Classical.choose s₁.property.1)) = some s₁.val :=
        Classical.choose_spec s₁.property.1
      have hu₂ : Overflow.ofPair (u₁ ++ h (Classical.choose s₂.property.1))
          (v₁ ++ g (Classical.choose s₂.property.1)) = some s₂.val :=
        Classical.choose_spec s₂.property.1
      have hmem₁ : Classical.choose s₁.property.1 ++ w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ := by
        rw [mem_genEqualitySet, ← Overflow.ofPair_eq_some_zero_iff]
        have h' : Overflow.ofPair ((u₁ ++ h (Classical.choose s₁.property.1)) ++ (h w ++ u₂))
            ((v₁ ++ g (Classical.choose s₁.property.1)) ++ (g w ++ v₂)) = some .zero := by
          rw [Overflow.ofPair_append, hu₁, Option.bind_some]; exact hw
        simpa [Hom.map_append, List.append_assoc] using h'
      have hmem₂ : Classical.choose s₂.property.1 ++ w ∈ genEqualitySet h g u₁ u₂ v₁ v₂ := by
        rw [← hM] at hmem₁ ⊢
        change M.mtr M.start (Classical.choose s₂.property.1 ++ w) ∈ M.accept
        rw [Cslib.FLTS.mtr_append_eq]
        change M.mtr (f s₂) w ∈ M.accept
        rw [← hfeq]
        change M.mtr (M.mtr M.start (Classical.choose s₁.property.1)) w ∈ M.accept
        rw [← Cslib.FLTS.mtr_append_eq]
        exact hmem₁
      have h'₂ : Overflow.ofPair ((u₁ ++ h (Classical.choose s₂.property.1)) ++ (h w ++ u₂))
          ((v₁ ++ g (Classical.choose s₂.property.1)) ++ (g w ++ v₂)) = some .zero := by
        rw [Overflow.ofPair_eq_some_zero_iff]
        simpa [Hom.map_append, List.append_assoc] using hmem₂
      rw [Overflow.ofPair_append, hu₂, Option.bind_some] at h'₂
      exact Overflow.eq_of_step_eq_some_zero hw h'₂
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
  · intro hfin
    have : Finite (ActiveOverflow h g u₁ u₂ v₁ v₂) := hfin.to_subtype
    rw [← language_trimmedOverflowDA h g u₁ u₂ v₁ v₂ (ActiveOverflow h g u₁ u₂ v₁ v₂)
      Set.Subset.rfl]
    exact isRegular_of_da_finite _

/-- Regularity of `E(h, g)` is equivalent to finiteness of its active overflow states
[HarjuKarhumaki1997, Theorem 5.4, p. 472; Theorem 5.7, p. 475]. -/
theorem isRegular_equalitySet_iff_finite_activeOverflow [DecidableEq β] (h g : Hom α β) :
    (equalitySet h g).IsRegular ↔ (ActiveOverflow h g [] [] [] []).Finite := by
  rw [isRegular_equalitySet_iff_equalitySetZero, ← genEqualitySet_nil,
    isRegular_genEqualitySet_iff_finite_activeOverflow]

/-! ### Overflow-bounded equality sets (Theorem 5.5) -/

/-- The overflow-bounded equality set `E_k(h, g)` consisting of nonempty solutions whose prefix
overflows all have length at most `k` [HarjuKarhumaki1997, §5.3, p. 473]. -/
@[expose] def boundedEqualitySet [DecidableEq β] (h g : Hom α β) (k : ℕ) : _root_.Language α :=
  {w | w ∈ equalitySet h g ∧
    ∀ u, u <+: w → ∃ s, Overflow.ofPair (h u) (g u) = some s ∧ s.length ≤ k}

private theorem finite_overflows_on_finite_alphabet {S : Set β} (hS : S.Finite) (k : ℕ) :
    {s : Overflow β | s.length ≤ k ∧ ∀ b ∈ s.toWord, b ∈ S}.Finite := by
  have : Finite S := hS.to_subtype
  have hfinL : {l : List S | l.length ≤ k}.Finite := List.finite_length_le S k
  have : Finite {l : List S // l.length ≤ k} := hfinL.to_subtype
  let embed : {s : Overflow β // s.length ≤ k ∧ ∀ b ∈ s.toWord, b ∈ S} →
      Unit ⊕ {l : List S // l.length ≤ k} ⊕ {l : List S // l.length ≤ k} := fun ⟨s, hlen, hmem⟩ =>
    match s with
    | .zero => Sum.inl ()
    | .left a t => Sum.inr (Sum.inl ⟨(a :: t).attach.map fun x => ⟨x.val, hmem x.val x.property⟩,
        by simpa [Overflow.length] using hlen⟩)
    | .right a t => Sum.inr (Sum.inr ⟨(a :: t).attach.map fun x => ⟨x.val, hmem x.val x.property⟩,
        by simpa [Overflow.length] using hlen⟩)
  have hmap_val : ∀ (l : List β) (hl : ∀ b ∈ l, b ∈ S),
      (l.attach.map fun x => (⟨x.val, hl x.val x.property⟩ : S)).map Subtype.val = l :=
    fun l _ => by
      simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective embed := by
    rintro ⟨s₁, hl₁, hm₁⟩ ⟨s₂, hl₂, hm₂⟩ heq
    apply Subtype.ext
    cases s₁ with
    | zero =>
      cases s₂ with
      | zero => rfl
      | left _ _ => simp [embed] at heq
      | right _ _ => simp [embed] at heq
    | left a₁ t₁ =>
      cases s₂ with
      | zero => simp [embed] at heq
      | left a₂ t₂ =>
        simp only [embed, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at heq
        have hcons := congrArg (List.map Subtype.val) heq
        rw [hmap_val (a₁ :: t₁) hm₁, hmap_val (a₂ :: t₂) hm₂] at hcons
        cases hcons; rfl
      | right _ _ => simp [embed] at heq
    | right a₁ t₁ =>
      cases s₂ with
      | zero => simp [embed] at heq
      | left _ _ => simp [embed] at heq
      | right a₂ t₂ =>
        simp only [embed, Sum.inr.injEq, Subtype.mk.injEq] at heq
        have hcons := congrArg (List.map Subtype.val) heq
        rw [hmap_val (a₁ :: t₁) hm₁, hmap_val (a₂ :: t₂) hm₂] at hcons
        cases hcons; rfl
  exact Set.finite_coe_iff.mp (Finite.of_injective embed hinj)

private theorem mem_usedLetters_of_ofPair {h g : Hom α β} [DecidableEq β] {u : List α}
    {s : Overflow β} (hs : Overflow.ofPair (h u) (g u) = some s) :
    ∀ b ∈ s.toWord, ∃ a : α, b ∈ h [a] ∨ b ∈ g [a] := by
  intro b hb
  cases s with
  | zero => simp [Overflow.toWord] at hb
  | left c t =>
    rw [Overflow.ofPair_eq_some_left_iff] at hs
    obtain ⟨a, -, ha⟩ := (h.mem_apply_iff u b).mp (hs ▸ List.mem_append_right _ hb)
    exact ⟨a, Or.inl ha⟩
  | right c t =>
    rw [Overflow.ofPair_eq_some_right_iff] at hs
    obtain ⟨a, -, ha⟩ := (g.mem_apply_iff u b).mp (hs ▸ List.mem_append_right _ hb)
    exact ⟨a, Or.inr ha⟩

/-- For a finite domain alphabet, every overflow-bounded equality set `E_k(h, g)` is regular
[HarjuKarhumaki1997, §5.3, p. 473]. -/
theorem isRegular_boundedEqualitySet [Finite α] [DecidableEq β] (h g : Hom α β) (k : ℕ) :
    (boundedEqualitySet h g k).IsRegular := by
  classical
  let used : Set β := {b | ∃ a : α, b ∈ h [a] ∨ b ∈ g [a]}
  let Q : Set (Overflow β) := {s | s.length ≤ k ∧ ∀ b ∈ s.toWord, b ∈ used}
  have hQfin : Q.Finite := finite_overflows_on_finite_alphabet (finite_usedLetters h g) k
  have : Finite Q := hQfin.to_subtype
  have hreg0 : (Cslib.Automata.Acceptor.language (trimmedOverflowDA h g [] [] [] [] Q)).IsRegular :=
    isRegular_of_da_finite _
  have hEq : boundedEqualitySet h g k =
      Cslib.Automata.Acceptor.language (trimmedOverflowDA h g [] [] [] [] Q) ⊓
        (1 : _root_.Language α)ᶜ := by
    rw [language_trimmedOverflowDA_of_subset]
    ext w
    change (w ≠ [] ∧ h w = g w) ∧
        (∀ u, u <+: w → ∃ s, Overflow.ofPair (h u) (g u) = some s ∧ s.length ≤ k) ↔
      (([] ++ h w ++ [] = [] ++ g w ++ []) ∧
        ∀ u, u <+: w → ∃ t ∈ Q, Overflow.ofPair ([] ++ h u) ([] ++ g u) = some t) ∧ w ≠ []
    simp only [List.nil_append, List.append_nil]
    constructor
    · rintro ⟨⟨hne, heq⟩, hall⟩
      refine ⟨⟨heq, fun u hu => ?_⟩, hne⟩
      obtain ⟨s, hs, hlen⟩ := hall u hu
      exact ⟨s, ⟨hlen, mem_usedLetters_of_ofPair hs⟩, hs⟩
    · rintro ⟨⟨heq, hall⟩, hne⟩
      refine ⟨⟨hne, heq⟩, fun u hu => ?_⟩
      obtain ⟨s, ⟨hlen, -⟩, hs⟩ := hall u hu
      exact ⟨s, hs, hlen⟩
  rw [hEq]
  exact hreg0.inf IsRegular.one.compl

/-- `E(h, g)` is regular if and only if `E(h, g) = E_k(h, g)` for some `k`
[HarjuKarhumaki1997, Theorem 5.5, p. 473]. -/
theorem isRegular_equalitySet_iff_exists_boundedEqualitySet [Finite α] [DecidableEq β]
    (h g : Hom α β) :
    (equalitySet h g).IsRegular ↔ ∃ k : ℕ, equalitySet h g = boundedEqualitySet h g k := by
  constructor
  · intro hreg
    have hfin : (ActiveOverflow h g [] [] [] []).Finite :=
      (isRegular_equalitySet_iff_finite_activeOverflow h g).mp hreg
    let k : ℕ := hfin.toFinset.sup Overflow.length
    refine ⟨k, ?_⟩
    ext w
    refine ⟨fun hw => ⟨hw, fun u hu => ?_⟩, fun hw => hw.1⟩
    obtain ⟨s, hsAct, hs⟩ := activeOverflow_of_prefix_mem_genEqualitySet
      (u₁ := []) (u₂ := []) (v₁ := []) (v₂ := []) (by simpa using hw.2) hu
    exact ⟨s, by simpa using hs, Finset.le_sup (f := Overflow.length) (hfin.mem_toFinset.mpr hsAct)⟩
  · rintro ⟨k, hk⟩
    rw [hk]
    exact isRegular_boundedEqualitySet h g k

/-- Boundary witness: when both domain and target alphabets are infinite, `E(h, g) = E_1(h, g)`
need not be regular, showing `[Finite α]` in Theorem 5.5 is essential. -/
private example :
    ∃ (h g : Hom (ℕ × Bool) (ℕ ⊕ Bool)),
      equalitySet h g = boundedEqualitySet h g 1 ∧ ¬(equalitySet h g).IsRegular := by
  let h : Hom (ℕ × Bool) (ℕ ⊕ Bool) := Hom.lift fun p =>
    if p.snd then [Sum.inr true] else [Sum.inr false, Sum.inl p.fst]
  let g : Hom (ℕ × Bool) (ℕ ⊕ Bool) := Hom.lift fun p =>
    if p.snd then [Sum.inl p.fst, Sum.inr true] else [Sum.inr false]
  have hnotreg : ¬(equalitySet h g).IsRegular := fun hreg => by
    have hfin := (isRegular_equalitySet_iff_finite_activeOverflow h g).mp hreg
    have : Finite (ActiveOverflow h g [] [] [] []) := hfin.to_subtype
    let f : ℕ → ActiveOverflow h g [] [] [] [] := fun n =>
      ⟨.left (Sum.inl n) [],
        ⟨[(n, false)], by simp [h, g, Overflow.ofPair]⟩,
        ⟨[(n, true)], by simp [h, g, Overflow.step]⟩⟩
    have hinj : Function.Injective f := fun _ _ hmn => by
      simpa [f] using congrArg Subtype.val hmn
    have : Finite ℕ := Finite.of_injective f hinj
    exact not_finite ℕ
  have hh : ∀ p : ℕ × Bool, ∀ t, h (p :: t) =
      (if p.snd then [Sum.inr true] else [Sum.inr false, Sum.inl p.fst]) ++ h t := fun p t => by
    rw [Hom.map_cons, Hom.lift_apply_singleton]
  have hg : ∀ p : ℕ × Bool, ∀ t, g (p :: t) =
      (if p.snd then [Sum.inl p.fst, Sum.inr true] else [Sum.inr false]) ++ g t := fun p t => by
    rw [Hom.map_cons, Hom.lift_apply_singleton]
  have hbound : ∀ k (w : List (ℕ × Bool)), w.length ≤ k → h w = g w →
      ∀ u, u <+: w → ∃ s, Overflow.ofPair (h u) (g u) = some s ∧ s.length ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro w hlen _ u hu
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      rw [hw0, List.prefix_nil] at hu
      exact ⟨.zero, by simp [hu], Nat.zero_le 1⟩
    | succ k ih =>
      rintro (_ | ⟨⟨n, _ | _⟩, w⟩) hlen hw u hu
      · exact ⟨.zero, by simp [List.prefix_nil.mp hu], Nat.zero_le 1⟩
      · rcases w with _ | ⟨⟨m, _ | _⟩, w⟩
        · simp [hh, hg] at hw
        · simp [hh, hg] at hw
        · simp only [hh, hg, ↓reduceIte, Bool.false_eq_true, List.cons_append,
            List.nil_append, List.cons.injEq, Sum.inl.injEq, true_and] at hw
          rcases hw with ⟨rfl, hw'⟩
          rcases u with _ | ⟨p₁, _ | ⟨p₂, u₂⟩⟩
          · exact ⟨.zero, by simp, Nat.zero_le 1⟩
          · rcases List.cons_prefix_cons.mp hu with ⟨rfl, -⟩
            exact ⟨.left (Sum.inl n) [], by simp [hh, hg, Overflow.ofPair], le_rfl⟩
          · rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu₁⟩
            rcases List.cons_prefix_cons.mp hu₁ with ⟨rfl, hu₂⟩
            have hdrop : Overflow.ofPair (h ((n, false) :: (n, true) :: u₂))
                (g ((n, false) :: (n, true) :: u₂)) = Overflow.ofPair (h u₂) (g u₂) := by
              simp [hh, hg, Overflow.ofPair]
            rw [hdrop]
            exact ih w (by simp at hlen; omega) hw' u₂ hu₂
      · simp [hh, hg] at hw
  refine ⟨h, g, ?_, hnotreg⟩
  ext w
  exact ⟨fun hw => ⟨hw, hbound w.length w le_rfl hw.2⟩, fun hw => hw.1⟩

/-! ### Bounded-delay morphisms have regular equality sets (Theorem 5.6) -/

private def IsCritical [DecidableEq β] (h g : Hom α β) (s : Overflow β) : Prop :=
  s = .zero ∨
    ∃ a b : α, a ≠ b ∧
      (∃ s₁, Overflow.step s (h [a]) (g [a]) = some s₁ ∧ CoaccessibleOverflow h g [] [] s₁) ∧
      (∃ s₂, Overflow.step s (h [b]) (g [b]) = some s₂ ∧ CoaccessibleOverflow h g [] [] s₂)

private theorem critical_left_length_lt {h g : Hom α β} {p M : ℕ}
    (hg : g.HasBoundedDelay p) (hM : ∀ a : α, (g [a]).length ≤ M)
    {z : List β} (hz_ne : z ≠ [])
    {a b : α} (hab : a ≠ b) {w₁ w₂ : List α}
    (h₁ : z ++ h (a :: w₁) = g (a :: w₁)) (h₂ : z ++ h (b :: w₂) = g (b :: w₂)) :
    z.length < (p + 2) * M := by
  classical
  by_contra hge
  push Not at hge
  have hMpos : 0 < M := by
    by_contra hM0
    have hMzero : M = 0 := by omega
    have hg0 : (g (a :: w₁)).length = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hMzero] using Hom.length_apply_le_mul hM (a :: w₁))
    have hlen1 := congrArg List.length h₁
    rw [List.length_append, hg0] at hlen1
    have := List.length_pos_iff.mpr hz_ne
    omega
  have extractPrefix : ∀ (c : α) (w : List α), z ++ h (c :: w) = g (c :: w) →
      ∃ u : List α, g (c :: u) <+: z ∧ p ≤ u.length := by
    intro c w hcw
    have hpref_all : ∀ k ≤ w.length, g (c :: w.take k) <+: g (c :: w) := fun k _ =>
      ⟨g (w.drop k), by rw [← Hom.map_append, List.cons_append, List.take_append_drop]⟩
    have hz_pref : z <+: g (c :: w) := ⟨h (c :: w), hcw⟩
    have h0 : g (c :: w.take 0) <+: z := by
      rcases List.prefix_or_prefix_of_prefix (hpref_all 0 (Nat.zero_le _)) hz_pref with hok | hbig
      · exact hok
      · have hle := hbig.length_le
        have hcM := hM c
        simp only [List.take_zero] at hle
        nlinarith
    let S : Finset ℕ := (Finset.range (w.length + 1)).filter fun k => g (c :: w.take k) <+: z
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), h0⟩⟩
    let k := S.max' hSne
    have hk_mem : k ∈ S := Finset.max'_mem S hSne
    have hk_le : k ≤ w.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    have hk_pref : g (c :: w.take k) <+: z := (Finset.mem_filter.mp hk_mem).2
    have hglen : (p + 1) * M ≤ (g (c :: w.take k)).length := by
      by_cases hkend : k = w.length
      · rw [hkend, List.take_length] at hk_pref ⊢
        have hlen_ge : z.length ≤ (g (c :: w)).length := hz_pref.length_le
        nlinarith
      · have hk1_not : ¬(g (c :: w.take (k + 1)) <+: z) := fun hbad => by
          have := Finset.le_max' S (k + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩)
          omega
        have hz_lt : z.length < (g (c :: w.take (k + 1))).length := by
          rcases List.prefix_or_prefix_of_prefix (hpref_all (k + 1) (by omega)) hz_pref with h1 | h2
          · exact absurd h1 hk1_not
          · by_contra hle
            exact hk1_not (by
              rw [List.prefix_iff_eq_take.mp h2, le_antisymm h2.length_le (by omega),
                List.take_length])
        have hstep : (g (c :: w.take (k + 1))).length ≤ (g (c :: w.take k)).length + M := by
          rw [List.take_succ_eq_append_getElem (by omega), ← List.cons_append, Hom.map_append,
            List.length_append]
          exact Nat.add_le_add_left (hM _) _
        nlinarith
    have hbound : (g (c :: w.take k)).length ≤ ((w.take k).length + 1) * M := by
      simpa [List.length_cons] using Hom.length_apply_le_mul hM (c :: w.take k)
    refine ⟨w.take k, hk_pref, ?_⟩
    have : p + 1 ≤ (w.take k).length + 1 := Nat.le_of_mul_le_mul_right (le_trans hglen hbound) hMpos
    omega
  obtain ⟨u₁, hu₁_pref, hu₁_len⟩ := extractPrefix a w₁ h₁
  obtain ⟨u₂, hu₂_pref, hu₂_len⟩ := extractPrefix b w₂ h₂
  rcases List.prefix_or_prefix_of_prefix hu₁_pref hu₂_pref with h12 | h21
  · exact hab (hg a b u₁ u₂ hu₁_len h12)
  · exact hab (hg b a u₂ u₁ hu₂_len h21).symm

/-- For bounded-delay morphisms over a finite alphabet, only finitely many active overflow states
are critical (branching or `.zero`). -/
private theorem finite_critical_activeOverflow [Finite α] [DecidableEq β]
    {h g : Hom α β} {p q : ℕ} (hh : h.HasBoundedDelay p) (hg : g.HasBoundedDelay q) :
    {s | s ∈ ActiveOverflow h g [] [] [] [] ∧ IsCritical h g s}.Finite := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let M : ℕ := Finset.univ.sup fun a : α => max (h [a]).length (g [a]).length
  have hM : ∀ a : α, (h [a]).length ≤ M ∧ (g [a]).length ≤ M := fun a =>
    max_le_iff.mp (Finset.le_sup (f := fun a : α => max (h [a]).length (g [a]).length)
      (Finset.mem_univ a))
  refine (finite_overflows_on_finite_alphabet (finite_usedLetters h g)
    ((max p q + 2) * M)).subset fun s ⟨⟨⟨u, hu⟩, _⟩, hcrit⟩ =>
    ⟨?_, mem_usedLetters_of_ofPair (by simpa using hu)⟩
  rcases hcrit with rfl | ⟨a, b, hab, ⟨s₁, hs₁, ⟨w₁, hw₁⟩⟩, ⟨s₂, hs₂, ⟨w₂, hw₂⟩⟩⟩
  · exact Nat.zero_le _
  · have h1 : Overflow.step s (h (a :: w₁)) (g (a :: w₁)) = some .zero := by
      rw [Hom.map_cons h, Hom.map_cons g, Overflow.step_append, hs₁, Option.bind_some]
      simpa using hw₁
    have h2 : Overflow.step s (h (b :: w₂)) (g (b :: w₂)) = some .zero := by
      rw [Hom.map_cons h, Hom.map_cons g, Overflow.step_append, hs₂, Option.bind_some]
      simpa using hw₂
    cases s with
    | zero => exact Nat.zero_le _
    | left c t =>
      rw [Overflow.step_eq_some_zero_iff] at h1 h2
      exact Nat.le_of_lt (critical_left_length_lt (hg.mono (le_max_right p q))
        (fun x => (hM x).2) (List.cons_ne_nil c t) hab h1 h2)
    | right c t =>
      rw [Overflow.step_eq_some_zero_iff] at h1 h2
      exact Nat.le_of_lt (critical_left_length_lt (hh.mono (le_max_left p q))
        (fun x => (hM x).1) (List.cons_ne_nil c t) hab h1.symm h2.symm)

/-- Along a non-critical active path from `s₁`, every word `y` must be a strict prefix of any
completing suffix `w₀` of `s₁`. -/
private theorem prefix_of_noncritical_path [DecidableEq β] {h g : Hom α β} :
    ∀ {y w₀ : List α} {s₁ : Overflow β},
      Overflow.step s₁ (h w₀) (g w₀) = some .zero →
      (∀ u, u <+: y → ∃ t, Overflow.step s₁ (h u) (g u) = some t ∧
        CoaccessibleOverflow h g [] [] t ∧ ¬IsCritical h g t) →
      y.length < w₀.length ∧ y = w₀.take y.length
  | [], w₀, s₁, hw₀, hy => by
    obtain ⟨t, ht, -, hnc⟩ := hy [] List.nil_prefix
    rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at ht
    subst ht
    cases w₀ with
    | nil =>
      rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at hw₀
      exact absurd (Or.inl hw₀) hnc
    | cons _ _ => exact ⟨Nat.succ_pos _, rfl⟩
  | a :: y, w₀, s₁, hw₀, hy => by
    obtain ⟨t₀, ht₀, -, hnc₀⟩ := hy [] List.nil_prefix
    rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at ht₀
    subst ht₀
    cases w₀ with
    | nil =>
      rw [Hom.map_nil, Hom.map_nil, Overflow.step_nil, Option.some.injEq] at hw₀
      exact absurd (Or.inl hw₀) hnc₀
    | cons b w' =>
      obtain ⟨t₁, ht₁, ht₁_co, -⟩ := hy [a] ⟨y, rfl⟩
      rw [Hom.map_cons h b w', Hom.map_cons g b w', Overflow.step_append] at hw₀
      rcases hb : Overflow.step s₁ (h [b]) (g [b]) with _ | t₂
      · simp [hb] at hw₀
      · rw [hb, Option.bind_some] at hw₀
        have hab : a = b := by
          by_contra hne
          exact hnc₀ (Or.inr ⟨a, b, hne, ⟨t₁, ht₁, ht₁_co⟩, ⟨t₂, hb, w', by simpa using hw₀⟩⟩)
        subst hab
        have ht12 : t₁ = t₂ := Option.some.inj (ht₁.symm.trans hb)
        subst ht12
        obtain ⟨hlt, htake⟩ := prefix_of_noncritical_path hw₀ fun u hu => by
          obtain ⟨t, ht, hco, hnc⟩ := hy (a :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          rw [Hom.map_cons h a u, Hom.map_cons g a u, Overflow.step_append, ht₁,
            Option.bind_some] at ht
          exact ⟨t, ht, hco, hnc⟩
        exact ⟨Nat.succ_lt_succ hlt, by rw [List.length_cons, List.take_succ_cons, ← htake]⟩

/-- Equality sets of bounded-delay morphisms are regular
[HarjuKarhumaki1997, Theorem 5.6, p. 473]. -/
theorem isRegular_equalitySet_of_hasBoundedDelay [Finite α] {h g : Hom α β} {p q : ℕ}
    (hh : h.HasBoundedDelay p) (hg : g.HasBoundedDelay q) :
    (equalitySet h g).IsRegular := by
  classical
  rw [isRegular_equalitySet_iff_finite_activeOverflow]
  let Crit : Set (Overflow β) := {s | s ∈ ActiveOverflow h g [] [] [] [] ∧ IsCritical h g s}
  have hCrit_fin : Crit.Finite := finite_critical_activeOverflow hh hg
  let trace (p : Crit × α) : Set (Overflow β) :=
    match Overflow.step p.fst.val (h [p.snd]) (g [p.snd]) with
    | none => ∅
    | some s₁ =>
      if hco : CoaccessibleOverflow h g [] [] s₁ then
        {t | ∃ k ≤ (Classical.choose hco).length,
          Overflow.step s₁ (h ((Classical.choose hco).take k))
            (g ((Classical.choose hco).take k)) = some t}
      else ∅
  have htrace_fin : ∀ p : Crit × α, (trace p).Finite := fun ⟨u, a⟩ => by
    dsimp only [trace]
    cases Overflow.step u.val (h [a]) (g [a]) with
    | none => exact Set.finite_empty
    | some s₁ =>
      dsimp only
      split_ifs with hco
      · exact ((Set.finite_Iic (Classical.choose hco).length).image
          (fun k => Overflow.step s₁ (h ((Classical.choose hco).take k))
            (g ((Classical.choose hco).take k)))).preimage (Option.some_injective _).injOn
      · exact Set.finite_empty
  have : Finite Crit := hCrit_fin.to_subtype
  refine (hCrit_fin.union (Set.finite_iUnion htrace_fin)).subset fun s ⟨⟨x, hx⟩, hsco⟩ => ?_
  have hpref : ∀ i ≤ x.length, ∃ t ∈ ActiveOverflow h g [] [] [] [],
      Overflow.ofPair (h (x.take i)) (g (x.take i)) = some t := fun i _ => by
    simpa using activeOverflow_of_prefix (List.take_prefix i x) hx hsco
  let I : Finset ℕ := (Finset.range (x.length + 1)).filter fun i =>
    ∃ t, Overflow.ofPair (h (x.take i)) (g (x.take i)) = some t ∧ IsCritical h g t
  have hIne : I.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), .zero, by simp, Or.inl rfl⟩⟩
  set i := I.max' hIne
  have hi_mem := Finset.max'_mem I hIne
  have hi_le : i ≤ x.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  obtain ⟨u, hu_act, hu_ofPair⟩ := hpref i hi_le
  have hu_crit : IsCritical h g u := by
    obtain ⟨u', hu', hcr⟩ := (Finset.mem_filter.mp hi_mem).2
    exact Option.some.inj (hu'.symm.trans hu_ofPair) ▸ hcr
  by_cases hi_end : i = x.length
  · rw [hi_end, List.take_length] at hu_ofPair
    exact Or.inl (Option.some.inj (hu_ofPair.symm.trans (by simpa using hx)) ▸ ⟨hu_act, hu_crit⟩)
  · right
    have hi_lt : i < x.length := by omega
    let y : List α := x.drop (i + 1)
    obtain ⟨s₁, hs₁_act, hs₁_ofPair⟩ := hpref (i + 1) (by omega)
    have hs₁_step : Overflow.step u (h [x[i]'hi_lt]) (g [x[i]'hi_lt]) = some s₁ := by
      rwa [List.take_succ_eq_append_getElem hi_lt, Hom.map_append, Hom.map_append,
        Overflow.ofPair_append, hu_ofPair, Option.bind_some] at hs₁_ofPair
    have hs₁_y : Overflow.step s₁ (h y) (g y) = some s := by
      have hx' : Overflow.ofPair (h (x.take (i + 1)) ++ h y) (g (x.take (i + 1)) ++ g y) =
          some s := by
        rw [← Hom.map_append, ← Hom.map_append, List.take_append_drop]; simpa using hx
      rwa [Overflow.ofPair_append, hs₁_ofPair, Option.bind_some] at hx'
    refine Set.mem_iUnion.mpr ⟨(⟨u, hu_act, hu_crit⟩, x[i]'hi_lt), ?_⟩
    simp only [trace, hs₁_step, hs₁_act.2, ↓reduceDIte]
    have hw₀ : Overflow.step s₁ (h (Classical.choose hs₁_act.2))
        (g (Classical.choose hs₁_act.2)) = some .zero := by
      simpa using Classical.choose_spec hs₁_act.2
    obtain ⟨hy_lt, hy_take⟩ := prefix_of_noncritical_path (y := y) hw₀ fun v hv => by
      have hlen : i + 1 + v.length ≤ x.length := by
        have := hv.length_le; simp only [y, List.length_drop] at this; omega
      obtain ⟨t, ht_act, ht_ofPair⟩ := hpref (i + 1 + v.length) hlen
      have ht_step : Overflow.step s₁ (h v) (g v) = some t := by
        rwa [List.take_add, ← List.prefix_iff_eq_take.mp hv, Hom.map_append, Hom.map_append,
          Overflow.ofPair_append, hs₁_ofPair, Option.bind_some] at ht_ofPair
      refine ⟨t, ht_step, ht_act.2, fun hcr => ?_⟩
      have := Finset.le_max' I (i + 1 + v.length)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), t, ht_ofPair, hcr⟩)
      omega
    exact ⟨y.length, Nat.le_of_lt hy_lt, hy_take ▸ hs₁_y⟩

/-! ### Effective construction of regular equality sets (§5.4) -/

/-- A Boolean oracle structure witnessing Harju and Karhumäki's *solvability condition* for a pair
of morphisms `(h, g)` (in a symmetric family `ℱ`, so both `(h, g)` and `(g, h)` satisfy the
condition) [HarjuKarhumaki1997, §5.4, pp. 474–475]. The fields `decideLeft` and `decideRight` are
caller-supplied Boolean decision functions without a Mathlib `Computable` constraint; the
automaton constructions below are executable Lean terms relative to this oracle. -/
structure SolvabilityCondition (h g : Hom α β) where
  /-- Decides whether `∃ w ≠ [], u ++ h w = g w`. -/
  decideLeft : List β → Bool
  /-- Soundness and completeness of `decideLeft`. -/
  decideLeft_iff : ∀ u : List β, decideLeft u = true ↔ ∃ w : List α, w ≠ [] ∧ u ++ h w = g w
  /-- Decides whether `∃ w ≠ [], u ++ g w = h w`. -/
  decideRight : List β → Bool
  /-- Soundness and completeness of `decideRight`. -/
  decideRight_iff : ∀ u : List β, decideRight u = true ↔ ∃ w : List α, w ≠ [] ∧ u ++ g w = h w

/-- A Boolean oracle structure witnessing Harju and Karhumäki's *strong solvability condition* (GPCP
solvability for `(h, g)`) [HarjuKarhumaki1997, §5.4, p. 477]. The field `decideGPCP` is a
caller-supplied Boolean decision function without a Mathlib `Computable` constraint; the
automaton constructions below are executable Lean terms relative to this oracle. -/
structure StrongSolvabilityCondition (h g : Hom α β) where
  /-- Decides whether the generalized equality set `genEqualitySet h g u₁ u₂ v₁ v₂` is nonempty. -/
  decideGPCP : List β → List β → List β → List β → Bool
  /-- Soundness and completeness of `decideGPCP`. -/
  decideGPCP_iff : ∀ u₁ u₂ v₁ v₂ : List β,
    decideGPCP u₁ u₂ v₁ v₂ = true ↔ ∃ w : List α, w ∈ genEqualitySet h g u₁ u₂ v₁ v₂

/-- Strong solvability implies the solvability condition over a finite alphabet
[HarjuKarhumaki1997, Corollary 5.2, p. 476]. -/
@[expose] def StrongSolvabilityCondition.toSolvabilityCondition [Fintype α] {h g : Hom α β}
    (ssc : StrongSolvabilityCondition h g) : SolvabilityCondition h g where
  decideLeft u := decide (∃ a : α, ssc.decideGPCP (u ++ h [a]) [] (g [a]) [] = true)
  decideLeft_iff u := by
    simp only [decide_eq_true_eq, ssc.decideGPCP_iff, mem_genEqualitySet, List.append_nil]
    constructor
    · rintro ⟨a, w, hw⟩
      exact ⟨a :: w, List.cons_ne_nil _ _, by
        rw [Hom.map_cons h a w, Hom.map_cons g a w, ← List.append_assoc]; exact hw⟩
    · rintro ⟨w, hne, hw⟩
      rcases List.exists_cons_of_ne_nil hne with ⟨a, w', rfl⟩
      exact ⟨a, w', by
        rw [Hom.map_cons h a w', Hom.map_cons g a w', ← List.append_assoc] at hw; exact hw⟩
  decideRight u := decide (∃ a : α, ssc.decideGPCP (h [a]) [] (u ++ g [a]) [] = true)
  decideRight_iff u := by
    simp only [decide_eq_true_eq, ssc.decideGPCP_iff, mem_genEqualitySet, List.append_nil]
    constructor
    · rintro ⟨a, w, hw⟩
      exact ⟨a :: w, List.cons_ne_nil _ _, by
        rw [Hom.map_cons g a w, Hom.map_cons h a w, ← List.append_assoc]; exact hw.symm⟩
    · rintro ⟨w, hne, hw⟩
      rcases List.exists_cons_of_ne_nil hne with ⟨a, w', rfl⟩
      exact ⟨a, w', by
        rw [Hom.map_cons g a w', Hom.map_cons h a w', ← List.append_assoc] at hw; exact hw.symm⟩

/-- One breadth-first expansion step of active overflow states [HarjuKarhumaki1997, Theorem 5.8,
Step (2), p. 476]. -/
private def bfsStep [Fintype α] [DecidableEq β] (h g : Hom α β) (coacc : Overflow β → Bool)
    (Q : Finset (Overflow β)) : Finset (Overflow β) :=
  Q ∪ Q.biUnion fun s => Finset.univ.biUnion fun a : α =>
    match Overflow.step s (h [a]) (g [a]) with
    | some s' => if coacc s' then {s'} else ∅
    | none => ∅

private theorem subset_bfsStep [Fintype α] [DecidableEq β] (h g : Hom α β)
    (coacc : Overflow β → Bool) (Q : Finset (Overflow β)) :
    Q ⊆ bfsStep h g coacc Q := Finset.subset_union_left

private theorem bfsStep_subset_active [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    {Q : Finset (Overflow β)} (hQ : ∀ s ∈ Q, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂) :
    ∀ s ∈ bfsStep h g coacc Q, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
  intro s hs
  rw [bfsStep, Finset.mem_union] at hs
  rcases hs with hs | hs
  · exact hQ s hs
  · rw [Finset.mem_biUnion] at hs
    obtain ⟨t, htQ, hs⟩ := hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨a, -, hs⟩ := hs
    rcases hst : Overflow.step t (h [a]) (g [a]) with _ | s'
    · simp [hst] at hs
    · rw [hst] at hs
      by_cases hc : coacc s' = true
      · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hs
        subst hs
        obtain ⟨⟨u, hu⟩, -⟩ := hQ t htQ
        refine ⟨⟨u ++ [a], ?_⟩, (hcoacc s).mp hc⟩
        rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
          Overflow.ofPair_append, hu, Option.bind_some]
        exact hst
      · simp [hc] at hs

private theorem exists_bfs_fixpoint [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    (Q₀ : Finset (Overflow β)) (hQ₀ : ∀ s ∈ Q₀, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) :
    ∃ n : ℕ, ((bfsStep h g coacc)^[n + 1] Q₀).card = ((bfsStep h g coacc)^[n] Q₀).card := by
  have hfin : (ActiveOverflow h g u₁ u₂ v₁ v₂).Finite :=
    (isRegular_genEqualitySet_iff_finite_activeOverflow h g u₁ u₂ v₁ v₂).mp hreg
  have hsub : ∀ n : ℕ, (bfsStep h g coacc)^[n] Q₀ ⊆ hfin.toFinset := by
    intro n
    induction n with
    | zero => intro s hs; exact hfin.mem_toFinset.mpr (hQ₀ s hs)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro s hs
      exact hfin.mem_toFinset.mpr
        (bfsStep_subset_active h g u₁ u₂ v₁ v₂ coacc hcoacc
          (fun t ht => hfin.mem_toFinset.mp (ih ht)) s hs)
  have hmono : ∀ n : ℕ, ((bfsStep h g coacc)^[n] Q₀).card ≤
      ((bfsStep h g coacc)^[n + 1] Q₀).card := fun n => by
    rw [Function.iterate_succ_apply']
    exact Finset.card_le_card (subset_bfsStep h g coacc _)
  have hstrict : ∀ n : ℕ, (∀ m < n, ((bfsStep h g coacc)^[m + 1] Q₀).card ≠
      ((bfsStep h g coacc)^[m] Q₀).card) →
      n ≤ ((bfsStep h g coacc)^[n] Q₀).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hne
      have h1 := ih fun m hm => hne m (Nat.lt_succ_of_lt hm)
      have h2 := hmono n
      have h3 := hne n (Nat.lt_succ_self n)
      omega
  by_contra hall
  push Not at hall
  have hbig := hstrict (hfin.toFinset.card + 1) fun m _ => hall m
  have hle := Finset.card_le_card (hsub (hfin.toFinset.card + 1))
  omega

/-- Executable breadth-first enumeration of all active overflow states of a regular generalized
equality set relative to a Boolean co-accessibility oracle [HarjuKarhumaki1997, §5.4,
pp. 476–477]. -/
private def activeStatesBFS [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) : Finset (Overflow β) :=
  match h0 : Overflow.ofPair u₁ v₁ with
  | none => ∅
  | some s₀ =>
    if hc : coacc s₀ = true then
      let Q₀ : Finset (Overflow β) := {s₀}
      have hQ₀ : ∀ s ∈ Q₀, s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := fun s hs => by
        rw [Finset.mem_singleton] at hs
        subst hs
        exact ⟨⟨[], by simpa using h0⟩, (hcoacc s).mp hc⟩
      (bfsStep h g coacc)^[Nat.find (exists_bfs_fixpoint h g u₁ u₂ v₁ v₂ coacc hcoacc Q₀ hQ₀ hreg)]
        Q₀
    else ∅

private theorem mem_activeStatesBFS_iff [Fintype α] [DecidableEq β] (h g : Hom α β)
    (u₁ u₂ v₁ v₂ : List β) (coacc : Overflow β → Bool)
    (hcoacc : ∀ s, coacc s = true ↔ CoaccessibleOverflow h g u₂ v₂ s)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) (s : Overflow β) :
    s ∈ activeStatesBFS h g u₁ u₂ v₁ v₂ coacc hcoacc hreg ↔
      s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
  unfold activeStatesBFS
  split
  · rename_i h0
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨⟨u, hu⟩, -⟩
    rw [Overflow.ofPair_append, h0, Option.bind_none] at hu
    cases hu
  · rename_i s₀ h0
    split_ifs with hc
    · set Q₀ : Finset (Overflow β) := {s₀}
      have hQ₀ : ∀ t ∈ Q₀, t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := fun t ht => by
        rw [Finset.mem_singleton] at ht; subst ht
        exact ⟨⟨[], by simpa using h0⟩, (hcoacc t).mp hc⟩
      set n := Nat.find (exists_bfs_fixpoint h g u₁ u₂ v₁ v₂ coacc hcoacc Q₀ hQ₀ hreg)
      set Q := (bfsStep h g coacc)^[n] Q₀
      have hQ_sub : ∀ t ∈ Q, t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
        have hiter : ∀ k, ∀ t ∈ (bfsStep h g coacc)^[k] Q₀, t ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ := by
          intro k
          induction k with
          | zero => exact hQ₀
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact bfsStep_subset_active h g u₁ u₂ v₁ v₂ coacc hcoacc ih
        exact hiter n
      have hfix_card : (bfsStep h g coacc Q).card = Q.card := by
        simpa [Q, n, Function.iterate_succ_apply'] using
          Nat.find_spec (exists_bfs_fixpoint h g u₁ u₂ v₁ v₂ coacc hcoacc Q₀ hQ₀ hreg)
      have hfix : bfsStep h g coacc Q = Q :=
        (Finset.eq_of_subset_of_card_le (subset_bfsStep h g coacc Q) (le_of_eq hfix_card)).symm
      have hs₀Q : s₀ ∈ Q := by
        have hinc : ∀ k, Q₀ ⊆ (bfsStep h g coacc)^[k] Q₀ := fun k => by
          induction k with
          | zero => exact Finset.Subset.rfl
          | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_bfsStep _ _ _ _)
        exact hinc n (Finset.mem_singleton_self s₀)
      have hclosed : ∀ t ∈ Q, ∀ a : α, ∀ t', Overflow.step t (h [a]) (g [a]) = some t' →
          CoaccessibleOverflow h g u₂ v₂ t' → t' ∈ Q := by
        intro t htQ a t' hstep hco
        rw [← hfix, bfsStep, Finset.mem_union]
        right
        refine Finset.mem_biUnion.mpr ⟨t, htQ, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩⟩
        simp [hstep, (hcoacc t').mpr hco]
      refine ⟨hQ_sub s, fun ⟨⟨u, hu⟩, hco⟩ => ?_⟩
      suffices ∀ (u : List α) (t : Overflow β),
          Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) = some t →
          CoaccessibleOverflow h g u₂ v₂ t → t ∈ Q from this u s hu hco
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro t ht _
        simp only [Hom.map_nil, List.append_nil, h0, Option.some.injEq] at ht
        exact ht ▸ hs₀Q
      | append_singleton u a ih =>
        intro t ht htco
        rw [Hom.map_append, Hom.map_append, ← List.append_assoc, ← List.append_assoc,
          Overflow.ofPair_append] at ht
        rcases hu' : Overflow.ofPair (u₁ ++ h u) (v₁ ++ g u) with _ | t₀
        · simp [hu'] at ht
        · rw [hu', Option.bind_some] at ht
          exact hclosed t₀ (ih t₀ hu' (coaccessibleOverflow_of_step ht htco)) a t ht htco
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨⟨u, hu⟩, hco⟩
      obtain ⟨t, ⟨-, ht_co⟩, ht⟩ := activeOverflow_of_prefix (u := []) (List.nil_prefix) hu hco
      simp only [Hom.map_nil, List.append_nil, h0, Option.some.injEq] at ht
      exact hc ((hcoacc s₀).mpr (ht ▸ ht_co))

/-! #### Theorem 5.9: Effective construction for generalized equality sets -/

private def coaccOfStrong {h g : Hom α β} (ssc : StrongSolvabilityCondition h g)
    (u₂ v₂ : List β) : Overflow β → Bool
  | .zero => ssc.decideGPCP [] u₂ [] v₂
  | .left a t => ssc.decideGPCP (a :: t) u₂ [] v₂
  | .right a t => ssc.decideGPCP [] u₂ (a :: t) v₂

private theorem coaccOfStrong_iff [DecidableEq β] {h g : Hom α β}
    (ssc : StrongSolvabilityCondition h g) (u₂ v₂ : List β) (s : Overflow β) :
    coaccOfStrong ssc u₂ v₂ s = true ↔ CoaccessibleOverflow h g u₂ v₂ s := by
  cases s with
  | zero =>
    simp [coaccOfStrong, ssc.decideGPCP_iff, CoaccessibleOverflow, Overflow.step_eq_some_zero_iff]
  | left a t =>
    simp [coaccOfStrong, ssc.decideGPCP_iff, CoaccessibleOverflow, Overflow.step_eq_some_zero_iff,
      List.append_assoc]
  | right a t =>
    simp [coaccOfStrong, ssc.decideGPCP_iff, CoaccessibleOverflow, Overflow.step_eq_some_zero_iff,
      List.append_assoc]

/-- Finite set of active overflow states for a regular generalized equality set, constructed
executably relative to a `StrongSolvabilityCondition` Boolean oracle [HarjuKarhumaki1997,
Theorem 5.9, p. 477]. -/
def effectiveGenStates [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) : Finset (Overflow β) :=
  activeStatesBFS h g u₁ u₂ v₁ v₂ (coaccOfStrong ssc u₂ v₂) (coaccOfStrong_iff ssc u₂ v₂) hreg

theorem mem_effectiveGenStates_iff [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) (s : Overflow β) :
    s ∈ effectiveGenStates h g ssc u₁ u₂ v₁ v₂ hreg ↔
      s ∈ ActiveOverflow h g u₁ u₂ v₁ v₂ :=
  mem_activeStatesBFS_iff h g u₁ u₂ v₁ v₂ (coaccOfStrong ssc u₂ v₂)
    (coaccOfStrong_iff ssc u₂ v₂) hreg s

/-- Finite deterministic automaton accepting a regular generalized equality set
`E(h, g, u₁, u₂, v₁, v₂)`, constructed executably relative to a `StrongSolvabilityCondition`
Boolean oracle [HarjuKarhumaki1997, Theorem 5.9, p. 477]. -/
def effectiveGenEqualityDA [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) :
    Cslib.Automata.DA.FinAcc
      (Option {s // s ∈ (effectiveGenStates h g ssc u₁ u₂ v₁ v₂ hreg : Set (Overflow β))}) α :=
  trimmedOverflowDA h g u₁ u₂ v₁ v₂ (effectiveGenStates h g ssc u₁ u₂ v₁ v₂ hreg : Set (Overflow β))

/-- **Effective construction of regular generalized equality sets** (relative to a Boolean GPCP
oracle) [HarjuKarhumaki1997, Theorem 5.9, p. 477]. -/
theorem effectiveGenEqualityDA_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (u₁ u₂ v₁ v₂ : List β)
    (hreg : (genEqualitySet h g u₁ u₂ v₁ v₂).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveGenEqualityDA h g ssc u₁ u₂ v₁ v₂ hreg) =
      genEqualitySet h g u₁ u₂ v₁ v₂ := by
  refine language_trimmedOverflowDA h g u₁ u₂ v₁ v₂ _ fun s hs => ?_
  exact (mem_effectiveGenStates_iff h g ssc u₁ u₂ v₁ v₂ hreg s).mpr hs

/-! #### Theorem 5.8 and Corollary 5.2: Effective construction for equality sets -/

private def coaccOfSolvability {h g : Hom α β} (sc : SolvabilityCondition h g) : Overflow β → Bool
  | .zero => true
  | .left a t => sc.decideLeft (a :: t)
  | .right a t => sc.decideRight (a :: t)

private theorem coaccOfSolvability_iff [DecidableEq β] {h g : Hom α β}
    (sc : SolvabilityCondition h g) (s : Overflow β) :
    coaccOfSolvability sc s = true ↔ CoaccessibleOverflow h g [] [] s := by
  cases s with
  | zero =>
    simp only [coaccOfSolvability, true_iff, CoaccessibleOverflow, Overflow.step_eq_some_zero_iff,
      List.append_nil]
    exact ⟨[], by simp⟩
  | left a t =>
    simp only [coaccOfSolvability, sc.decideLeft_iff, CoaccessibleOverflow,
      Overflow.step_eq_some_zero_iff, List.append_nil]
    refine ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨w, ?_, hw⟩⟩
    rintro rfl
    simp at hw
  | right a t =>
    simp only [coaccOfSolvability, sc.decideRight_iff, CoaccessibleOverflow,
      Overflow.step_eq_some_zero_iff, List.append_nil]
    refine ⟨fun ⟨w, _, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, ?_, hw.symm⟩⟩
    rintro rfl
    simp at hw

/-- Finite set of active overflow states for a regular equality set, constructed executably
relative to a `SolvabilityCondition` Boolean oracle [HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
def effectiveEqualityStates [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) : Finset (Overflow β) :=
  activeStatesBFS h g [] [] [] [] (coaccOfSolvability sc) (coaccOfSolvability_iff sc)
    (by rw [genEqualitySet_nil]; exact (isRegular_equalitySet_iff_equalitySetZero h g).mp hreg)

theorem mem_effectiveEqualityStates_iff [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) (s : Overflow β) :
    s ∈ effectiveEqualityStates h g sc hreg ↔ s ∈ ActiveOverflow h g [] [] [] [] :=
  mem_activeStatesBFS_iff h g [] [] [] [] (coaccOfSolvability sc) (coaccOfSolvability_iff sc) _ s

/-- Finite deterministic automaton accepting `E(h, g) ∪ {1}`, constructed executably relative to a
`SolvabilityCondition` Boolean oracle [HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
def effectiveEqualityZeroDA [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.DA.FinAcc
      (Option {s // s ∈ (effectiveEqualityStates h g sc hreg : Set (Overflow β))}) α :=
  trimmedOverflowDA h g [] [] [] [] (effectiveEqualityStates h g sc hreg : Set (Overflow β))

/-- Correctness of `effectiveEqualityZeroDA`: accepts `E(h, g) ∪ {1}`
[HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
theorem effectiveEqualityZeroDA_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveEqualityZeroDA h g sc hreg) =
      equalitySetZero h g := by
  rw [← genEqualitySet_nil]
  refine language_trimmedOverflowDA h g [] [] [] [] _ fun s hs => ?_
  exact (mem_effectiveEqualityStates_iff h g sc hreg s).mpr hs

/-- Finite deterministic automaton accepting `E(h, g)` (excluding the empty word), constructed
executably relative to a `SolvabilityCondition` Boolean oracle
[HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
def effectiveEqualityDA [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.DA.FinAcc
      (Unit ⊕ Option {s // s ∈ (effectiveEqualityStates h g sc hreg : Set (Overflow β))}) α where
  tr q a :=
    match q with
    | Sum.inl () => Sum.inr ((effectiveEqualityZeroDA h g sc hreg).tr
        (effectiveEqualityZeroDA h g sc hreg).start a)
    | Sum.inr os => Sum.inr ((effectiveEqualityZeroDA h g sc hreg).tr os a)
  start := Sum.inl ()
  accept := {q | ∃ os, q = Sum.inr os ∧ os ∈ (effectiveEqualityZeroDA h g sc hreg).accept}

/-- **Effective construction of regular equality sets** (relative to a Boolean solvability oracle)
[HarjuKarhumaki1997, Theorem 5.8, p. 476]. -/
theorem effectiveEqualityDA_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (sc : SolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveEqualityDA h g sc hreg) = equalitySet h g := by
  have hmtr_inr :
      ∀ (os : Option {s // s ∈ (effectiveEqualityStates h g sc hreg : Set (Overflow β))})
        (w : List α),
      (effectiveEqualityDA h g sc hreg).mtr (Sum.inr os) w =
        Sum.inr ((effectiveEqualityZeroDA h g sc hreg).mtr os w) := by
    intro os w
    induction w generalizing os with
    | nil => rfl
    | cons a w ih => exact ih _
  ext w
  cases w with
  | nil =>
    simp only [Cslib.Automata.Acceptor.mem_language, mem_equalitySet, ne_eq, not_true_eq_false,
      false_and, iff_false]
    rintro ⟨os, hbad, -⟩
    cases hbad
  | cons a w =>
    have hstep : (effectiveEqualityDA h g sc hreg).mtr (Sum.inl ()) (a :: w) =
        Sum.inr ((effectiveEqualityZeroDA h g sc hreg).mtr
          (effectiveEqualityZeroDA h g sc hreg).start (a :: w)) := by
      change (effectiveEqualityDA h g sc hreg).mtr
          (Sum.inr ((effectiveEqualityZeroDA h g sc hreg).tr
            (effectiveEqualityZeroDA h g sc hreg).start a)) w = _
      exact hmtr_inr _ w
    change (effectiveEqualityDA h g sc hreg).mtr (Sum.inl ()) (a :: w) ∈
        (effectiveEqualityDA h g sc hreg).accept ↔ _
    rw [hstep]
    simp only [effectiveEqualityDA, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_left']
    change (a :: w) ∈ Cslib.Automata.Acceptor.language (effectiveEqualityZeroDA h g sc hreg) ↔ _
    rw [effectiveEqualityZeroDA_language]
    simp [mem_equalitySet, mem_equalitySetZero]

/-- **Corollary 5.2**: relative to a `StrongSolvabilityCondition` Boolean oracle, every regular
equality set `E(h, g)` is recognized by the finite deterministic automaton
`effectiveEqualityDA h g ssc.toSolvabilityCondition hreg`
[HarjuKarhumaki1997, Corollary 5.2, p. 476]. -/
abbrev effectiveEqualityDAOfStrong [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :=
  effectiveEqualityDA h g ssc.toSolvabilityCondition hreg

/-- The automaton produced by `effectiveEqualityDAOfStrong` accepts `equalitySet h g`. -/
theorem effectiveEqualityDAOfStrong_language [Fintype α] [DecidableEq β] (h g : Hom α β)
    (ssc : StrongSolvabilityCondition h g) (hreg : (equalitySet h g).IsRegular) :
    Cslib.Automata.Acceptor.language (effectiveEqualityDAOfStrong h g ssc hreg) =
      equalitySet h g :=
  effectiveEqualityDA_language h g ssc.toSolvabilityCondition hreg

/-! ### Checked witnesses -/

/-- Non-vacuity witness for `StrongSolvabilityCondition` and `effectiveEqualityDAOfStrong`:
for the pair of erasing morphisms sending every `Bool` letter to `[]`, generalized equality
nonemptiness reduces to `u₁ ++ u₂ = v₁ ++ v₂`, and the effective DFA accepts `Bool⁺`. -/
private example :
    let h : Hom Bool Bool := Hom.lift fun _ => []
    let ssc : StrongSolvabilityCondition h h :=
      { decideGPCP := fun u₁ u₂ v₁ v₂ => decide (u₁ ++ u₂ = v₁ ++ v₂)
        decideGPCP_iff := fun u₁ u₂ v₁ v₂ => by
          have hh : ∀ w : List Bool, h w = [] := fun w => by
            rw [Hom.apply_eq_flatMap]; simp [h]
          simp [hh] }
    ∃ hreg : (equalitySet h h).IsRegular,
      Cslib.Automata.Acceptor.language (effectiveEqualityDAOfStrong h h ssc hreg) =
        equalitySet h h := by
  intro h ssc
  have hh : ∀ w : List Bool, h w = [] := fun w => by
    rw [Hom.apply_eq_flatMap]; simp [h]
  have hreg : (equalitySet h h).IsRegular := by
    rw [isRegular_equalitySet_iff_finite_activeOverflow]
    refine (Set.finite_singleton Overflow.zero).subset ?_
    rintro s ⟨⟨w, hw⟩, -⟩
    simp only [List.nil_append, hh, Overflow.ofPair, Option.some.injEq] at hw
    exact hw.symm
  exact ⟨hreg, effectiveEqualityDAOfStrong_language h h ssc hreg⟩

/-- Checked instance of [HarjuKarhumaki1997, Example 5.3, p. 472]:
`h(a) = aba, g(a) = a; h(b) = ba, g(b) = bab; h(c) = b, g(c) = ab` has `E(h, g) = (abc ∪ bca)⁺`
with active overflow states `{1, ba, a, b⁻¹, (ab)⁻¹}`. -/
private example :
    let h : Hom (Fin 3) Bool := Hom.lift fun
      | 0 => [false, true, false]
      | 1 => [true, false]
      | 2 => [true]
    let g : Hom (Fin 3) Bool := Hom.lift fun
      | 0 => [false]
      | 1 => [true, false, true]
      | 2 => [false, true]
    ([0, 1, 2] : List (Fin 3)) ∈ equalitySet h g ∧
      ([1, 2, 0] : List (Fin 3)) ∈ equalitySet h g ∧
      ([0, 1] : List (Fin 3)) ∉ equalitySet h g ∧
      Overflow.ofPair (h [0]) (g [0]) = some (.left true [false]) ∧
      Overflow.ofPair (h [0, 1]) (g [0, 1]) = some (.left false []) ∧
      Overflow.ofPair (h [1]) (g [1]) = some (.right true []) ∧
      Overflow.ofPair (h [1, 2]) (g [1, 2]) = some (.right false [true]) := by
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, (fun h => by cases h.2), rfl, rfl, rfl, rfl⟩

end Cslib.Language
