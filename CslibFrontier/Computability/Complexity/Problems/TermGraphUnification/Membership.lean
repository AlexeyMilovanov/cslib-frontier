/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Equations
import CslibFrontier.Computability.Complexity.Problems.Unification.Membership

/-!
# Finite unifiability on term DAGs is in P

A canonical query selects two vertices of a table. First check the indices, the
local row conditions and, for simple DAGs, that only leaves are shared. Reduce
every remaining input to one explicit equation. Its finite solutions rule out
cycles even in components disjoint from the two selected vertices.

## Main definitions

* `unifiable` and `simpleUnifiable` are languages of bit strings. Both require
  one substitution on both sides, with finite images for all variables.

## Main results

* `logSpaceReducible` reduces either language to explicit finite unifiability.
* `unifiable_mem_P` and `simpleUnifiable_mem_P` apply the polynomial-time solver.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984],
  §§2.1–2.3, pp. 37–40.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting FirstOrder

namespace Cslib.Complexity.TermGraphUnification

open TermGraphQuery

/-- Canonical words for valid term DAGs whose two selected terms unify. -/
@[expose] def unifiable : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ ∃ h : p.graph.Valid,
    ⟨h.term p.lhs, h.term p.rhs⟩ ∈ Unifiable (TermGraph.language (List Bool)) (List Bool)}

/-- Finite unifiability on DAGs in which only leaves may be shared. -/
@[expose] def simpleUnifiable : Set (List Bool) :=
  encInstance '' {p | p.InBounds ∧ p.graph.Simple ∧ ∃ h : p.graph.Valid,
    ⟨h.term p.lhs, h.term p.rhs⟩ ∈ Unifiable (TermGraph.language (List Bool)) (List Bool)}

-- Send malformed inputs to an equation between two distinct constants.
private def clash : UnificationInstance (TermGraph.language (List Bool)) (List Bool ⊕ ℕ) :=
  ⟨.func (l := 0) ([] : List Bool) Fin.elim0, .func (l := 0) [false] Fin.elim0⟩

private theorem clash_not_unifiable :
    clash ∉ Unifiable (TermGraph.language (List Bool)) (List Bool ⊕ ℕ) := by
  rintro ⟨σ, h⟩
  simp only [IsUnifier, clash, Language.Term.subst] at h
  have : ([] : List Bool) = [false] := eq_of_heq (Language.Term.func.inj h).2.1
  contradiction

/-- A logspace reduction on all words. The optional check for sharing needs no
reachability test. Finite solvability of the row equations enforces acyclicity. -/
theorem logSpaceReducible (onlySimple : Bool) :
    LogSpaceReducible encBits (encUnificationInstance _ _ symbolCode)
      (if onlySimple then simpleUnifiable else unifiable)
      (Unifiable (TermGraph.language (List Bool)) (List Bool ⊕ ℕ)) := by
  obtain ⟨gate, hgate, h⟩ := localWords_mem_L onlySimple
  refine ⟨_, hgate.ite (equations_logSpace.comp' decoder_logSpace) (.const clash), fun w => ?_⟩
  have spec : w ∈ (if onlySimple then simpleUnifiable else unifiable) ↔
      gate w ∧ equations (decoder.decode w).graph (decoder.decode w).lhs (decoder.decode w).rhs ∈
        Unifiable (TermGraph.language (List Bool)) (List Bool ⊕ ℕ) := by
    rw [← h w]
    have source : (if onlySimple then simpleUnifiable else unifiable) =
        encInstance '' {p | p.InBounds ∧ (onlySimple → p.graph.Simple) ∧ ∃ H : p.graph.Valid,
          ⟨H.term p.lhs, H.term p.rhs⟩ ∈
            Unifiable (TermGraph.language (List Bool)) (List Bool)} := by
      cases onlySimple <;> simp [unifiable, simpleUnifiable]
    have inv : Function.LeftInverse decoder.decode encInstance := decoder.decode_enc
    rw [source, inv.image_eq, inv.image_eq]
    constructor
    · rintro ⟨hw, b, s, H, eq⟩
      exact ⟨⟨hw, b, H.toWellFormed, s⟩,
        (equations_unifiable_iff H.toWellFormed b.1 b.2).mpr ⟨H, eq⟩⟩
    · rintro ⟨⟨hw, b, wf, s⟩, eq⟩
      exact ⟨hw, b, s, (equations_unifiable_iff wf b.1 b.2).mp eq⟩
  rw [spec]
  cases gate w <;> simp [clash_not_unifiable]

/-- Finite unifiability on arbitrary term DAGs is in P. -/
theorem unifiable_mem_P : unifiable ∈ P encBits :=
  (logSpaceReducible false).polyTimeReducible.mem_P
    (Unification.mem_P symbolTag_logSpace.computableInPolyTime)

/-- Finite unifiability on simple term DAGs is in P. -/
theorem simpleUnifiable_mem_P : simpleUnifiable ∈ P encBits :=
  (logSpaceReducible true).polyTimeReducible.mem_P
    (Unification.mem_P symbolTag_logSpace.computableInPolyTime)


/-! ### Boundary cases -/

attribute [local instance] Nat.decidableBallLT

-- The two selected rows are equal terms at distinct vertices. They both
-- point twice to row 2, which is itself a function with an argument.
private example :
    let G : TermGraph (List Bool) :=
      ⟨[⟨false, [], [2, 2]⟩, ⟨false, [], [2, 2]⟩, ⟨false, [false], [3]⟩, ⟨true, [], []⟩]⟩
    encInstance ⟨0, 1, G⟩ ∈ unifiable ∧ encInstance ⟨0, 1, G⟩ ∉ simpleUnifiable := by
  intro G
  have wf : G.WellFormed := by unfold G; constructor <;> decide
  have H := wf.valid_of_lt_child (by unfold G; decide)
  have a : 0 < G.rows.length := by decide
  have b : 1 < G.rows.length := by decide
  constructor
  · refine ⟨⟨0, 1, G⟩, ⟨⟨a, b⟩, H, Language.Term.var, ?_⟩, rfl⟩
    change IsUnifier _ (H.term 0) (H.term 1)
    rw [H.term_eq a, H.term_eq b]
    rfl
  · rintro ⟨p, ⟨_, s, _⟩, e⟩
    obtain rfl := encInstance.injective e
    exact Nat.zero_ne_one (s 0 a 0 (by decide) 0 a 1 (by decide) rfl (by decide)).2

-- A one-sided match of x against f(x,x) succeeds. A finite substitution on
-- both sides would make the image of x a proper subterm of itself.
private example :
    let G : TermGraph (List Bool) := ⟨[⟨false, [], [1, 1]⟩, ⟨true, [], []⟩]⟩
    encInstance ⟨1, 0, G⟩ ∉ unifiable := by
  intro G
  rintro ⟨p, ⟨_, H, σ, eq⟩, e⟩
  obtain rfl := encInstance.injective e
  change (H.term 1).subst σ = (H.term 0).subst σ at eq
  have sub : (H.term 1).subst σ ∈ children ((H.term 0).subst σ) := by
    rw [H.term_eq (show 0 < G.rows.length by decide)]
    change _ ∈ List.ofFn (fun _ : Fin 2 => (H.term 1).subst σ)
    exact List.mem_ofFn.mpr ⟨0, rfl⟩
  exact (termSize_lt_of_mem_children sub).ne (congrArg termSize eq)

end Cslib.Complexity.TermGraphUnification
