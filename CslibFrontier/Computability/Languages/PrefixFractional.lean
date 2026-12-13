/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Closure of Regular Languages under `min`, `max` and Fractional Parts

Yu [Yu1997, §4.2] shows that the regular languages are closed under

* `min(L)`, the words of `L` with no proper prefix in `L`, and `max(L)`, the words of `L` that are
  no proper prefix of a word of `L` (Theorem 4.5 (3) and (4));
* the fractional part `(m/n)(L)`, the words `w₁ ⋯ wₘ` such that `w₁ ⋯ wₙ ∈ L` for some words
  `wₘ₊₁, …, wₙ`, where all `wᵢ` have the same length (Theorem 4.6). For `m = 1` and `n = 2`
  this is the language of first halves of words of `L`.

Yu proves these with automaton constructions. Here they follow from Mathlib's Myhill–Nerode
theorem by showing that the languages have finitely many left quotients:

* the left quotient of `max(L)` at `w` is `max` of the left quotient of `L` at `w`;
* the left quotient of `min(L)` at `w` is `min` of the left quotient of `L` at `w` when no
  proper prefix of `w` lies in `L`, and otherwise it is `∅`;
* for `(m/n)(L)` and a DFA `M` for `L`, the left quotient at `w` is determined by `M.eval w`,
  `|w| mod m`, and the set of states from which `M` accepts some word of length
  `(n - m)·⌊|w|/m⌋`. This replaces Yu's two-track automaton, which guesses the state reached
  after the first part.

## Main definitions

* `Language.prefixMinimal`, `Language.prefixMaximal`: Yu's `min(L)` and `max(L)`.
* `Language.fractionalPart m n L`: Yu's `(m/n)(L)`.

## Main results

* `Language.IsRegular.prefixMinimal`, `Language.IsRegular.prefixMaximal`
  [Yu1997, §4.2, Theorem 4.5 (3), (4)].
* `Language.IsRegular.fractionalPart`: `(m/n)(L)` is regular for regular `L`
  [Yu1997, §4.2, Theorem 4.6].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.2][Yu1997]
-/

public section

universe u

namespace Language

variable {α : Type u} {L : Language α}

/-! ### `min` and `max` -/

/-- Yu's `min(L)`: the words of `L` with no proper prefix in `L`. -/
def prefixMinimal (L : Language α) : Language α :=
  {w | w ∈ L ∧ ∀ u v, w = u ++ v → v ≠ [] → u ∉ L}

/-- Yu's `max(L)`: the words of `L` that are no proper prefix of a word of `L`. -/
def prefixMaximal (L : Language α) : Language α :=
  {w | w ∈ L ∧ ∀ v, v ≠ [] → w ++ v ∉ L}

theorem mem_prefixMinimal {w : List α} :
    w ∈ L.prefixMinimal ↔ w ∈ L ∧ ∀ u v, w = u ++ v → v ≠ [] → u ∉ L :=
  Iff.rfl

theorem mem_prefixMaximal {w : List α} :
    w ∈ L.prefixMaximal ↔ w ∈ L ∧ ∀ v, v ≠ [] → w ++ v ∉ L :=
  Iff.rfl

theorem leftQuotient_prefixMaximal (w : List α) :
    L.prefixMaximal.leftQuotient w = (L.leftQuotient w).prefixMaximal := by
  ext y
  simp only [mem_leftQuotient, mem_prefixMaximal, List.append_assoc]

/-- If no proper prefix of `w` lies in `L`, the left quotient of `min(L)` at `w` is `min` of the
left quotient of `L` at `w`. -/
theorem leftQuotient_prefixMinimal_of_forall {w : List α}
    (h : ∀ u v, w = u ++ v → v ≠ [] → u ∉ L) :
    L.prefixMinimal.leftQuotient w = (L.leftQuotient w).prefixMinimal := by
  ext y
  simp only [mem_leftQuotient, mem_prefixMinimal]
  refine and_congr_right fun _ => ⟨fun hy u v huv hv => ?_, fun hy u v huv hv => ?_⟩
  · exact hy (w ++ u) v (by rw [huv, List.append_assoc]) hv
  · rcases List.append_eq_append_iff.mp huv with ⟨a, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · exact hy a v rfl hv
    · rcases eq_or_ne c [] with rfl | hc
      · simpa using hy [] y (by simp) hv
      · exact h u c rfl hc

/-- If a proper prefix of `w` lies in `L`, the left quotient of `min(L)` at `w` is empty. -/
theorem leftQuotient_prefixMinimal_of_exists {w : List α}
    (h : ∃ u v, w = u ++ v ∧ v ≠ [] ∧ u ∈ L) : L.prefixMinimal.leftQuotient w = 0 := by
  obtain ⟨u, v, rfl, hv, hu⟩ := h
  ext y
  refine ⟨fun hy => hy.2 u (v ++ y) (by simp) (by simp [hv]) hu, fun h => h.elim⟩

/-- **`min` preserves regularity** [Yu1997, §4.2, Theorem 4.5 (3)]. -/
theorem IsRegular.prefixMinimal (h : L.IsRegular) : L.prefixMinimal.IsRegular := by
  refine isRegular_iff_finite_range_leftQuotient.mpr
    ((((isRegular_iff_finite_range_leftQuotient.mp h).image Language.prefixMinimal).insert 0).subset
      ?_)
  rintro _ ⟨w, rfl⟩
  by_cases hw : ∃ u v, w = u ++ v ∧ v ≠ [] ∧ u ∈ L
  · exact Or.inl (leftQuotient_prefixMinimal_of_exists hw)
  · push Not at hw
    exact Or.inr ⟨_, ⟨w, rfl⟩, (leftQuotient_prefixMinimal_of_forall hw).symm⟩

/-- **`max` preserves regularity** [Yu1997, §4.2, Theorem 4.5 (4)]. -/
theorem IsRegular.prefixMaximal (h : L.IsRegular) : L.prefixMaximal.IsRegular := by
  refine isRegular_iff_finite_range_leftQuotient.mpr
    (((isRegular_iff_finite_range_leftQuotient.mp h).image Language.prefixMaximal).subset ?_)
  rintro _ ⟨w, rfl⟩
  exact ⟨_, ⟨w, rfl⟩, (leftQuotient_prefixMaximal w).symm⟩

/-! ### Fractional parts -/

/-- Yu's fractional part `(m/n)(L)`: the words `w = w₁ ⋯ wₘ` such that `w x ∈ L` for some
`x = wₘ₊₁ ⋯ wₙ`, where all blocks `wᵢ` have a common length `ℓ`. Yu assumes `m < n`; for `n ≤ m`
the truncated subtraction `n - m = 0` forces `x = []`. -/
def fractionalPart (m n : ℕ) (L : Language α) : Language α :=
  {w | ∃ ℓ, w.length = m * ℓ ∧ ∃ x : List α, x.length = (n - m) * ℓ ∧ w ++ x ∈ L}

theorem mem_fractionalPart {m n : ℕ} {w : List α} :
    w ∈ L.fractionalPart m n ↔
      ∃ ℓ, w.length = m * ℓ ∧ ∃ x : List α, x.length = (n - m) * ℓ ∧ w ++ x ∈ L :=
  Iff.rfl

end Language

namespace DFA

variable {α : Type u} {σ : Type*} (M : DFA α σ)

/-- The states from which `M` reaches `S` by reading some word of length `d`. -/
def preLength (d : ℕ) (S : Set σ) : Set σ :=
  {p | ∃ y : List α, y.length = d ∧ M.evalFrom p y ∈ S}

theorem mem_preLength {d : ℕ} {S : Set σ} {p : σ} :
    p ∈ M.preLength d S ↔ ∃ y : List α, y.length = d ∧ M.evalFrom p y ∈ S :=
  Iff.rfl

theorem mem_iterate_preLength {d : ℕ} (ℓ : ℕ) (S : Set σ) (q : σ) :
    q ∈ (M.preLength d)^[ℓ] S ↔ ∃ x : List α, x.length = d * ℓ ∧ M.evalFrom q x ∈ S := by
  induction ℓ generalizing S with
  | zero => simp [List.length_eq_zero_iff]
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨x ++ y, by simp [hx, hy, Nat.mul_succ], ?_⟩
      rwa [evalFrom_of_append]
    · rintro ⟨z, hz, hzS⟩
      refine ⟨z.take (d * ℓ), by simp [hz, Nat.mul_succ], z.drop (d * ℓ),
        by simp [hz, Nat.mul_succ], ?_⟩
      rwa [← evalFrom_of_append, List.take_append_drop]

/-- Membership in `(m/n)(L(M))`: the length is a multiple `m·ℓ` and `M.eval w` lies in the
`ℓ`-th iterate of `preLength (n - m)` applied to the accepting states. -/
private theorem mem_fractionalPart_accepts_iff {m n : ℕ} (w : List α) :
    w ∈ M.accepts.fractionalPart m n ↔
      ∃ ℓ, w.length = m * ℓ ∧ M.eval w ∈ (M.preLength (n - m))^[ℓ] M.accept := by
  simp only [Language.mem_fractionalPart, mem_iterate_preLength, mem_accepts, eval,
    evalFrom_of_append]

/-- The left quotient of `(m/n)(L(M))` at `w`, in terms of `M.eval w`, `|w| mod m` and the
`⌊|w|/m⌋`-th iterate of `preLength (n - m)` on the accepting states. -/
theorem leftQuotient_fractionalPart_accepts {m n : ℕ} (hm : 0 < m) (w : List α) :
    (M.accepts.fractionalPart m n).leftQuotient w =
      {y | ∃ t, w.length % m + y.length = m * t ∧ M.evalFrom (M.eval w) y ∈
        (M.preLength (n - m))^[t] ((M.preLength (n - m))^[w.length / m] M.accept)} := by
  ext y
  rw [Language.mem_leftQuotient, mem_fractionalPart_accepts_iff]
  have hw := Nat.div_add_mod w.length m
  simp only [List.length_append, eval, evalFrom_of_append, ← Function.iterate_add_apply]
  constructor
  · rintro ⟨ℓ, hℓ, hq⟩
    have ha : w.length / m ≤ ℓ :=
      Nat.le_of_mul_le_mul_left (by rw [← hℓ]; omega) hm
    refine ⟨ℓ - w.length / m, ?_, by rwa [Nat.sub_add_cancel ha]⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨t, ht, hq⟩
    refine ⟨t + w.length / m, ?_, hq⟩
    rw [Nat.mul_add]
    omega

end DFA

namespace Language

variable {α : Type u} {L : Language α}

/-- **Fractional parts preserve regularity** [Yu1997, §4.2, Theorem 4.6]: for a regular
language `L`, the language `(m/n)(L)` is regular. For `m = 1`, `n = 2` this is the language of
first halves of words of `L`; for `m = 0` it is contained in `{ε}`. -/
theorem IsRegular.fractionalPart (h : L.IsRegular) (m n : ℕ) :
    (L.fractionalPart m n).IsRegular := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `(0/n)(L) ⊆ {ε}`: its left quotients are itself (at `ε`) and `∅`.
    refine isRegular_iff_finite_range_leftQuotient.mpr
      (((Set.finite_singleton (L.fractionalPart 0 n)).insert 0).subset ?_)
    rintro _ ⟨w, rfl⟩
    rcases eq_or_ne w [] with rfl | hw
    · exact Or.inr rfl
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun y ⟨ℓ, hℓ, _⟩ => hw ?_)
      simpa using congrArg (· - y.length) hℓ
  obtain ⟨σ, _, M, rfl⟩ := h
  let Φ : σ × Fin m × Set σ → Language α := fun ⟨q, r, S⟩ =>
    {y | ∃ t, r.val + y.length = m * t ∧ M.evalFrom q y ∈ (M.preLength (n - m))^[t] S}
  refine isRegular_iff_finite_range_leftQuotient.mpr ((Set.finite_range Φ).subset ?_)
  rintro _ ⟨w, rfl⟩
  exact ⟨(M.eval w, ⟨w.length % m, Nat.mod_lt _ hm⟩,
    (M.preLength (n - m))^[w.length / m] M.accept),
    (M.leftQuotient_fractionalPart_accepts hm w).symm⟩

end Language
