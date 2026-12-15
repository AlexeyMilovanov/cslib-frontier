/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Membership
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Translation
import CslibFrontier.Computability.Complexity.Problems.Unification.Hardness

/-!
# P-completeness of finite unifiability on term DAGs

Two vertices of one shared table denote finite first-order terms. Can a single
substitution make those terms equal? We prove the finite decision parts of
Theorems 1 and 2 of [DworkKanellakisMitchell1984] under deterministic logspace
many-one reductions. The bounds are in bits on multitape machines.

## Reading alongside Dwork, Kanellakis and Mitchell

* §2.1, pp. 37–38. `TermGraphQuery` uses the same words as one-sided matching.
  `toDAG` translates two explicit prefix terms over the fixed signature into one
  simple DAG. The two terms may share variable leaves. The selected vertices
  may coincide or have incoming edges.
* §§2.2–3, pp. 39–42. DKM cite the polynomial upper bound on p. 40.
  Our reduction `equations` assigns a fresh variable to each vertex and
  constrains its value by one row. We apply the explicit finite solver to
  the packed equations without expanding shared subterms.
* §§3–4, pp. 42–46. `toDAG` transfers hardness to both languages via
  `Unification.logSpaceHard`, which adapts the circuit construction of
  Theorem 2. The general case follows because every produced graph is simple.

## Main results

* `unifiable_logSpaceComplete` allows arbitrary sharing.
* `simpleUnifiable_logSpaceComplete` allows only leaves to be shared.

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

end Cslib.Complexity.TermGraphUnification
