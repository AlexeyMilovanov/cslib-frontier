/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.SearchProblem
public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Theorem58
import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Lemma64
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.OneWay

/-!
# Q′ does not imply Q relative to an oracle

Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026, Theorem 58] construct an oracle `O` relative to
which Q′ holds (the first bit of a solution of every total `NP` search problem is computable in
polynomial time) but Q fails (some total `NP` search problem has no polynomial-time solver): the
search problem `S′^O` is in `TFNP′` relative to `O` but not in `FP` relative to `O`. So no
relativizing proof shows that Q′ implies Q.

The oracle `limitOracle` is built, and its properties proved, from the paper's Lemma 64, stated as
`Lemma64`; `Cslib.Complexity.EgidyGlasserPleyer.Triple.Safe.exists_safe_update_delta` proves that
lemma. This module combines the two.

## Main results

* `Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_propositionQ'_not_propositionQ`: Theorem 58.
* `Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_propositionQ'_prefixSearchProblem`: its
  witness, `S′^O ∈ TFNP^O \ FP^O` relative to an oracle with Q′.

* `Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_prefix_separation`: Corollary 83 on the
  same oracle, with both constant-length prefix selection and a polylogarithmic obstruction.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open Turing.MultiTapeTM

/-- **Lemma 64** [EgidyGlasserPleyer2026] in the form used by the construction of Theorem 58: a safe
triple can be extended to diagonalize against `F_j` at a search length `d ∈ D`. -/
private theorem lemma64 : Lemma64 := fun _ ht j hj hjΔ => by
  obtain ⟨w', d, hext, hs⟩ := ht.exists_safe_update_delta hj hjΔ
  exact ⟨w', d, hext, (hs.toValid.delta_mem (i := j) (by simp)).2, hs⟩

/-- **Theorem 58** [EgidyGlasserPleyer2026]: there is an oracle relative to which Q′ holds and Q
fails, so no relativizing proof shows that Q′ implies Q. -/
theorem exists_oracle_propositionQ'_not_propositionQ :
    ∃ O : Set (List Bool), PropositionQ' O ∧ ¬ PropositionQ O :=
  ⟨limitOracle lemma64, propositionQ'_limitOracle lemma64, not_propositionQ_limitOracle lemma64⟩

/-- **The witness of Theorem 58** [EgidyGlasserPleyer2026]: relative to an oracle `O` with Q′, the
search problem `S′^O` is total and in `TFNP` relative to `O` but not solvable in polynomial time
relative to `O`; by `propositionQ_iff_TFNP_subset_FPSearch` this refutes Q. Its solutions have
length `l(|x|) = min(|x|, ⌈log₂ |x|⌉²)` for every oracle (`length_eq_of_prefixSearchProblem`), so
`S′^O` is in the source's `TFNP′`. -/
theorem exists_oracle_propositionQ'_prefixSearchProblem :
    ∃ O : Set (List Bool), PropositionQ' O ∧
      prefixSearchProblem O ∈ TFNPWithOracle O encBits ∧
      prefixSearchProblem O ∉ FPSearchWithOracle O encBits :=
  ⟨limitOracle lemma64, propositionQ'_limitOracle lemma64,
    prefixSearchProblem_mem_TFNPWithOracle (exists_mem_searchSpace_limitOracle lemma64),
    prefixSearchProblem_not_mem_FPSearchWithOracle lemma64⟩

/-- **Corollary 83** [EgidyGlasserPleyer2026, p. 24]. On the oracle from Theorem 58, Q fails and
Q′ holds, each fixed number of initial solution bits is selectable in polynomial time, and
the first `solutionLength |x|` bits of a solution of `S′^O` cannot be selected in polynomial time.
Here `solutionLength n = min(n, ⌈log₂ n⌉²)` is the prefix length used in the paper's construction.
On the same oracle, `P = NP ∩ coNP` and every honest polynomial-time bijection on words has a
polynomial-time inverse. All computational classes and algorithms are relative to that oracle. -/
theorem exists_oracle_prefix_separation :
    ∃ O : Set (List Bool), ¬ PropositionQ O ∧ PropositionQ' O ∧
      (∀ k (R : List Bool → List Bool → Prop), R ∈ TFNPWithOracle O encBits →
        PolyTimeSelectableWithOracle O encBits (fun x u => ∃ w, R x w ∧ w.take k = u)) ∧
      prefixSearchProblem O ∈ TFNPWithOracle O encBits ∧
      ¬ PolyTimeSelectableWithOracle O encBits (fun x u =>
        ∃ w, prefixSearchProblem O x w ∧ w.take (solutionLength x.length) = u) ∧
      PWithOracle O encBits = NPWithOracle O encBits ∩ coNPWithOracle O encBits ∧
      (∀ f : List Bool → List Bool, ComputableInPolyTimeWithOracle O f encBits encBits →
        (∃ q : Polynomial ℕ, ∀ x, x.length ≤ q.eval (f x).length) → Function.Bijective f →
        ∃ g : List Bool → List Bool, ComputableInPolyTimeWithOracle O g encBits encBits ∧
          ∀ y, f (g y) = y) := by
  have hQ := propositionQ'_limitOracle lemma64
  have hS := prefixSearchProblem_mem_TFNPWithOracle (exists_mem_searchSpace_limitOracle lemma64)
  refine ⟨limitOracle lemma64, not_propositionQ_limitOracle lemma64, hQ,
    fun k _ hR => hQ.polyTimeSelectable_take k hR, hS, ?_,
    PWithOracle_eq_NPWithOracle_inter_coNPWithOracle_of_propositionQ' hQ,
    fun _ hf hh hb => hQ.exists_inverse_of_bijective hf hh hb⟩
  rintro ⟨f, hf, hselect⟩
  apply prefixSearchProblem_not_mem_FPSearchWithOracle lemma64
  refine (mem_FPSearchWithOracle_iff_polyTimeSelectable hS.1 hS.2).2 ⟨f, hf, fun x => ?_⟩
  obtain ⟨w, hw, htake⟩ := hselect x
  rw [← htake, List.take_of_length_le (length_eq_of_prefixSearchProblem hw).le]
  exact hw

end Cslib.Complexity.EgidyGlasserPleyer
