/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Mathlib.Computability.DFA
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Languages.ScatteredSubword

/-!
# Regular outfix codes and hypercodes are finite

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 6.2, p. 553] list conditions
under which a code must be finite. This module proves two of them:

* (a) over a finite alphabet, a regular outfix-free language is finite. If it contained a word
  at least as long as the number of states of a DFA accepting it, the pumping lemma would give
  words `a ++ c` and `a ++ b ++ c` of the language with `b` nonempty, and `a ++ c` is a proper
  outfix of `a ++ b ++ c`. Every word is therefore shorter than the number of states.
* (e) over a finite alphabet, every hypercode is finite. A hypercode is an antichain for the
  scattered-subword order, which is a well-quasi-order by Higman's lemma.

## Main results

* `Cslib.Language.IsOutfixFree.length_lt_of_mem_accepts`: every word of an outfix-free DFA
  language is shorter than the number of states.
* `Cslib.Language.IsOutfixFree.finite_of_isRegular`: Theorem 6.2(a).
* `Cslib.Language.IsHypercode.finite`: Theorem 6.2(e).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {α : Type*}

/-- Every word of an outfix-free language accepted by a DFA is shorter than the number of
states. -/
theorem IsOutfixFree.length_lt_of_mem_accepts {σ : Type*} [Fintype σ] {M : DFA α σ}
    (hC : IsOutfixFree (M.accepts : Set (List α))) {x : List α} (hx : x ∈ M.accepts) :
    x.length < Fintype.card σ := by
  by_contra hlen
  obtain ⟨a, b, c, rfl, -, hb, hsub⟩ := M.pumping_lemma hx (Nat.le_of_not_lt hlen)
  have hac : a ++ c ∈ M.accepts := hsub <| by
    refine _root_.Language.mem_mul.mpr ⟨a ++ [], ?_, c, rfl, by simp⟩
    exact _root_.Language.mem_mul.mpr ⟨a, rfl, [], _root_.Language.nil_mem_kstar _, rfl⟩
  have := congrArg List.length (hC _ hac _ hx ⟨a, b, c, rfl, rfl⟩)
  simp only [List.length_append] at this
  exact hb (List.length_eq_zero_iff.mp (by omega))

/-- Jürgensen–Konstantinidis, Theorem 6.2(a): over a finite alphabet, a regular outfix-free
language is finite. -/
theorem IsOutfixFree.finite_of_isRegular [Finite α] {L : _root_.Language α}
    (hC : IsOutfixFree (L : Set (List α))) (hL : L.IsRegular) : (L : Set (List α)).Finite := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  refine (List.finite_length_lt α (Fintype.card σ)).subset fun x hx => ?_
  exact hC.length_lt_of_mem_accepts hx

/-- Jürgensen–Konstantinidis, Theorem 6.2(e): over a finite alphabet, every hypercode is
finite, by Higman's lemma. -/
theorem IsHypercode.finite [Finite α] {C : Set (List α)} (hC : IsHypercode C) : C.Finite :=
  (finite_sublist_minimal (C : _root_.Language α)).subset fun u hu =>
    ⟨hu, fun v hv hvu => hC v hv u hu hvu⟩

end Cslib.Language
