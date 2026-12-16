/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.UnrestrictedMembership
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Membership
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Inverse
import CslibFrontier.Computability.Complexity.Problems.Unification.Hardness
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness

/-!
# P-completeness of finite and unrestricted unification on term DAGs

Two vertices of one shared table denote finite first-order terms. Can a single
substitution make those terms equal? Both finite and possibly infinite images
give P-complete problems. We prove the decision parts of
Theorems 1 and 2 of [DworkKanellakisMitchell1984] under deterministic logspace
many-one reductions. The bounds are in bits on multitape machines.

## Reading alongside Dwork, Kanellakis and Mitchell

* §2.1, pp. 37–38. `TermGraphQuery` uses the same words as one-sided matching.
  `toDAG` translates two explicit prefix terms over the fixed signature into one
  simple DAG. `fromDAG` recovers the original bits and also works on other
  simple DAGs whose two terms use that signature.
  The two terms may share variable leaves. The selected vertices
  may coincide or have incoming edges.
* §§2.2–3, pp. 39–42. DKM cite polynomial bounds for finite
  unification on p. 40 and for both variants on p. 42.
  Our reduction `equations` assigns a fresh variable to each vertex and
  constrains its value by one row. We apply the explicit finite solver to
  the packed equations without expanding shared subterms. For unrestricted
  unification we compute the least correspondence equivalence on the table
  itself and only check for clashes.
* §§3–4, pp. 42–46. `toDAG` transfers hardness to both finite languages via
  `Unification.logSpaceHard`, which adapts the circuit construction of
  Theorem 2. In the unrestricted case we use the stronger property of the circuit
  construction on p. 45. A false output gives a finite witness, while a true one
  forces two distinct constants to agree even with infinite trees. The general
  case follows because every produced graph is simple.

## Main results

* `unifiable_logSpaceComplete` allows arbitrary sharing.
* `simpleUnifiable_logSpaceComplete` allows only leaves to be shared.
* `unrestrictedUnifiable_logSpaceComplete` and `simpleUnrestrictedUnifiable_logSpaceComplete`
  give the same bounds when a substitution can introduce infinite trees.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §§2–4.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting

namespace Cslib.Complexity.TermGraphUnification

open TermGraphQuery

/-- In either decision language the word written by `toDAG` has the same answer
as the original explicit equation. -/
theorem enc_toDAG_mem_iff (onlySimple : Bool) (p : UnificationInstance Unification.language ℕ) :
    encInstance (toDAG p) ∈ (if onlySimple then simpleUnifiable else unifiable) ↔
      p ∈ Unifiable Unification.language ℕ := by
  obtain ⟨b, s, H, l, r⟩ := toDAG_spec p
  cases onlySimple <;>
    simp only [Bool.false_eq_true, ↓reduceIte, unifiable, simpleUnifiable, Set.mem_image,
      encInstance.injective.eq_iff, exists_eq_right, Set.mem_ofPred_eq, b, s, true_and] <;>
    simp [H, l, r, unifiable_embed_iff]

-- One translation proves hardness for both languages.
private theorem logSpaceHard (onlySimple : Bool) :
    LogSpaceHard @P encBits (if onlySimple then simpleUnifiable else unifiable) :=
  Unification.logSpaceHard.trans
    ⟨_, toDAG_logSpace.encoding_comp, fun p => (enc_toDAG_mem_iff onlySimple p).symm⟩

/-- Finite unifiability on general term DAGs is P-complete. -/
theorem unifiable_logSpaceComplete : LogSpaceComplete @P encBits unifiable :=
  ⟨unifiable_mem_P, logSpaceHard false⟩

/-- Finite unifiability stays P-complete when only leaves can be shared. -/
theorem simpleUnifiable_logSpaceComplete : LogSpaceComplete @P encBits simpleUnifiable :=
  ⟨simpleUnifiable_mem_P, logSpaceHard true⟩

/-! ### The same circuit separates finite success from unrestricted failure -/

open Unification (mcvToUnification)
open scoped InfiniteTerm

private theorem mcv_iff (onlySimple : Bool) (x : MonotoneCircuitValueInstance) :
    encInstance (toDAG (mcvToUnification x)) ∈
      (if onlySimple then simpleUnrestrictedUnifiable else unrestrictedUnifiable) ↔
        x ∉ MonotoneCircuitValue := by
  obtain ⟨b, s, H, l, r⟩ := toDAG_spec (mcvToUnification x)
  suffices ⟨embed (mcvToUnification x).lhs, embed (mcvToUnification x).rhs⟩ ∈
      UnrestrictedUnifiable (TermGraph.language (List Bool)) (List Bool) ↔
        x ∉ MonotoneCircuitValue by
    cases onlySimple <;>
      simp only [Bool.false_eq_true, ↓reduceIte, unrestrictedUnifiable,
        simpleUnrestrictedUnifiable, Set.mem_image, encInstance.injective.eq_iff,
        exists_eq_right, Set.mem_ofPred_eq, b, s, true_and] <;> simp [H, l, r, this]
  constructor
  · rintro ⟨σ, eq⟩
    apply Unification.mcvToUnification_output_false_of_eval_eq x (fun t => (embed t).realize σ)
      _ _ eq
    · intro _ _ h
      obtain ⟨_, _, args⟩ := InfiniteTerm.func_inj h
      exact args
    · intro h
      exact encNat.injective.ne (by decide : 1 ≠ 2) (eq_of_heq (InfiniteTerm.func_inj h).1)
  · intro hx
    exact unifiable_subset_unrestrictedUnifiable ((unifiable_embed_iff _ _).mpr
      ((Unification.mcvToUnification_mem_unifiable_iff x).mpr hx))

private theorem unrestricted_logSpaceHard (onlySimple : Bool) :
    LogSpaceHard @P encBits
      (if onlySimple then simpleUnrestrictedUnifiable else unrestrictedUnifiable) :=
  LogSpaceHard.trans
    (HardUnder.compl (fun _ _ h => h.compl) (fun _ _ hA => compl_mem_P hA)
      MonotoneCircuitValue.logSpaceHard)
    ⟨_, (toDAG_logSpace.comp' Unification.computableInLogSpace_mcvToUnification).encoding_comp,
      fun x => (mcv_iff onlySimple x).symm⟩

/-- Unrestricted unifiability on general term DAGs is P-complete
([DworkKanellakisMitchell1984], Theorem 1, decision part). -/
theorem unrestrictedUnifiable_logSpaceComplete :
    LogSpaceComplete @P encBits unrestrictedUnifiable :=
  ⟨unrestrictedUnifiable_mem_P, unrestricted_logSpaceHard false⟩

/-- Unrestricted unifiability stays P-complete with sharing confined to leaves
([DworkKanellakisMitchell1984], Theorem 2, decision part). -/
theorem simpleUnrestrictedUnifiable_logSpaceComplete :
    LogSpaceComplete @P encBits simpleUnrestrictedUnifiable :=
  ⟨simpleUnrestrictedUnifiable_mem_P, unrestricted_logSpaceHard true⟩

end Cslib.Complexity.TermGraphUnification
