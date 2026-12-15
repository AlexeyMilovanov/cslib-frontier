/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.FixedSignature
public import CslibFrontier.Foundations.TermRewriting.TermGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# The fixed unification signature in the term graph language

Use the prefix symbol numbers as graph names. Every solution over the larger
alphabet projects back to a solution over the fixed signature.

## Main definitions

* `Cslib.Complexity.TermGraphUnification.embed` translates terms, preserving argument order.

## Main results

* `Cslib.Complexity.TermGraphUnification.unifiable_embed_iff` shows that extra symbols
  in the graph language do not change solvability.
-/

public section

open Cslib.TermRewriting FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity.TermGraphUnification

open Unification (Symbol)

/-- Use the binary codes of the prefix symbols as names. The pair has code zero,
the constants have codes one and two, and variable `v` has code `v + 3`. -/
@[expose] def embed (t : Unification.Term) : TermGraph.Term (List Bool) :=
  let φ : Unification.language →ᴸ TermGraph.language (List Bool) :=
    ⟨fun {n} f => encNat (Unification.symbolCode (.inr ⟨n, f⟩)), fun {_} => Empty.elim⟩
  φ.onTerm (t.relabel fun v => encNat (Unification.symbolCode (.inl v)))

-- Keep the two constants and the binary constructor. Extra symbols may be
-- interpreted arbitrarily as expressions in the fixed signature.
private def projectSymbol : (n : ℕ) → List Bool → Unification.language.Term (Fin n)
  | 0, name => .func (if name = encNat 2 then Symbol.one else Symbol.zero) Language.Term.var
  | 2, _ => .func Symbol.pair Language.Term.var
  | _, _ => .func Symbol.zero Fin.elim0

-- Once the unifier is applied, identifying all remaining variables preserves equality.
private def project (t : TermGraph.Term (List Bool)) : Unification.Term :=
  (t.substFunc (fun {n} => projectSymbol n)).relabel fun _ => 0

/-- Translating both sides of a finite equation preserves and reflects unifiability,
even when a graph-language unifier uses names outside the translation. -/
theorem unifiable_embed_iff (s t : Unification.Term) :
    (⟨embed s, embed t⟩ ∈ Unifiable (TermGraph.language (List Bool)) (List Bool)) ↔
      (⟨s, t⟩ ∈ Unifiable Unification.language ℕ) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let τ := fun v : ℕ => project (σ (encNat (v + 3)))
    have comm (u : Unification.Term) : project ((embed u).subst σ) = u.subst τ := by
      induction u with
      | var => rfl
      | func f ts ih =>
        cases f <;> exact congrArg (Language.Term.func _) (funext ih)
    exact ⟨τ, (comm s).symm.trans ((congrArg project hσ).trans (comm t))⟩
  · rintro ⟨σ, hσ⟩
    let τ := fun w => embed (σ (ofBits w - 3))
    have comm (u : Unification.Term) : (embed u).subst τ = embed (u.subst σ) := by
      induction u with
      | var v =>
        change embed (σ (ofBits (encNat (v + 3)) - 3)) = embed (σ v)
        rw [ofBits_encNat, Nat.add_sub_cancel]
      | func f ts ih => exact congrArg (Language.Term.func _) (funext ih)
    exact ⟨τ, (comm s).trans ((congrArg embed hσ).trans (comm t).symm)⟩

end Cslib.Complexity.TermGraphUnification
