/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.DFA
public import CslibFrontier.Init

/-!
# Pumping in context

Yu's second pumping lemma [Yu1997, §4.1, Lemma 4.2] strengthens the classical one (Mathlib's
`DFA.pumping_lemma`): every long enough factor `w` of a word `u w v` contains a nonempty piece
`y` that can be repeated any number of times, or removed, without changing whether the word lies
in the language. Unlike the classical lemma it holds inside an arbitrary context `u, v` and
whether or not `u w v` lies in the language.

## Main definitions

* `Language.HasContextPumpingProperty`: the pumping condition of Yu's Lemma 4.2.

## Main results

* `Language.IsRegular.hasContextPumpingProperty` [Yu1997, §4.1, Lemma 4.2].

## Implementation notes

The chapter states Lemma 4.2 (p. 85) without proof. We use the standard state-repetition argument
of its proofs of Lemmas 4.1 and 4.3: for a DFA with `k` states the run on `w` from the state
reached after `u` repeats a state within its first `k` steps (Mathlib's `DFA.evalFrom_split`).
Pumping the loop does not change the state after `w`, hence not the state after `u w v`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.1][Yu1997]
-/

public section

namespace Language

variable {α : Type*}

/-- A language `L` has the **context pumping property** if there is a threshold `k` such that
for all words `u, v, w` with `|w| ≥ k`, there is a factorization `w = x y z` with `y` nonempty
such that `u x yᵗ z v ∈ L ↔ u w v ∈ L` for every `t ≥ 0`. -/
@[expose] def HasContextPumpingProperty (L : Language α) : Prop :=
  ∃ k : ℕ, ∀ u v w : List α, k ≤ w.length → ∃ x y z : List α, w = x ++ y ++ z ∧ y ≠ [] ∧
    ∀ t : ℕ, u ++ x ++ (List.replicate t y).flatten ++ z ++ v ∈ L ↔ u ++ w ++ v ∈ L

/-- **Pumping in context** [Yu1997, §4.1, Lemma 4.2, p. 85]: every regular language satisfies
the context pumping property, using the number of DFA states as the pumping threshold. -/
theorem IsRegular.hasContextPumpingProperty {L : Language α} (h : L.IsRegular) :
    L.HasContextPumpingProperty := by
  obtain ⟨σ, _, M, rfl⟩ := h
  refine ⟨Fintype.card σ, fun u v w hw => ?_⟩
  obtain ⟨q, x, y, z, rfl, -, hy, hx, hq, hz⟩ := M.evalFrom_split (s := M.eval u) hw rfl
  refine ⟨x, y, z, rfl, hy, fun t => ?_⟩
  have hpow : M.evalFrom q (List.replicate t y).flatten = q :=
    M.evalFrom_of_pow hq (join_mem_kstar fun b hb => List.eq_of_mem_replicate hb)
  simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hx hz ⊢
  rw [hx, hpow, hz, hq, hz]

end Language

end
