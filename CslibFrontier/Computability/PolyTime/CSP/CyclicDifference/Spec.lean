/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.CyclicDifference.Native
public import CslibFrontier.Computability.PolyTime.CSP.CyclicDifference.Semantics
public import CslibFrontier.Logics.Propositional.CSP.Edge.Defects
import CslibFrontier.Logics.Propositional.CSP.Occurrence.Count
import Mathlib.Data.List.Sigma

/-!
# Checked native cyclic-difference compiler specification

For each fixed finite Boolean language, the actual total compiler takes the original CSP and
a supplied checked ordered numerical genus-zero rotation. In the self-complementary language
branch with nonempty difference relations even delta-matroids, it outputs an explicit-table
EDGE CSP over the existing infinite `CSP.Table` alphabet. Every output is well formed and every
constraint is a nonempty even delta-matroid, including rejected raw inputs. Source indices stay
binary; all construction loops traverse actual lists. Static language preprocessing may depend
exponentially on fixed arity, as in Schaefer's fixed-language convention.

This numerical supplied-certificate stage implements the forward difference construction of
[DvorakKupec2015], Section 3, Lemma 5/Corollary 4/Theorem 2, printed pp. 439–440, with the edge
convention of [KazdaKolmogorovRolinek2018], v6, Definition 3 (printed p. 0:3). The parity-chain
implementation is original. There is no geometric realization claim, bare rotation recognizer,
edge solver assumption or full planar dichotomy claim.

## Main results

* `Cslib.Complexity.CSP.CyclicCompiler.compile_correct`: full guarded semantic/edge/evenness result.
* `Cslib.Complexity.CSP.CyclicCompiler.compile_spec`: combined ordinary native endpoint.
-/

public section

namespace Cslib.Complexity.CSP.CyclicCompiler

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Table Cslib.BitString
open Graph.RotationCertificate Graph.RotationSystem Turing.MultiTapeTM

variable {Rel : Type} {F : CSP Rel ℕ}

private theorem mem_vars_blackConstraints (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) (v : ℕ) :
    v ∈ (blackConstraints arity sem F).vars ↔ v < F.occurrences.length := by
  simp only [CSP.vars, blackConstraints, List.mem_flatMap, List.mem_map]
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨_, ⟨entry, he, rfl⟩, hv⟩
    obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp he).1)
    exact (blackScope_bounds (F := F) ⟨entry.2, hi⟩).2 v (by simpa only [hr] using hv)
  · obtain ⟨o, ho⟩ := exists_incidenceEdgeIndex (F := F) v
      (by simpa only [incidenceGraph_edges, List.length_map] using hv)
    refine ⟨⟨differenceTable arity sem F[o.constraint.val].rel,
        blackScope F o.constraint F[o.constraint.val].scope⟩,
      ⟨(F[o.constraint.val], o.constraint.val), List.mem_filter.mpr
        ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem o.constraint.isLt),
          by simpa using List.ne_nil_of_length_pos (Nat.zero_lt_of_lt o.pos.isLt)⟩, rfl⟩, ?_⟩
    simpa only [blackScope_eq_ofFn, List.mem_ofFn] using ⟨o.pos, ho⟩

/-- Each actual black constraint has a duplicate-free scope. -/
theorem blackConstraints_scopes_nodup (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) (constraint : Constraint Table ℕ)
    (hc : constraint ∈ blackConstraints arity sem F) : constraint.scope.Nodup := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.mp
    (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp he).1)
  simpa only [hr] using (blackScope_bounds (F := F) ⟨entry.2, hi⟩).1

private theorem nodup_vars_blackConstraints (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) : (blackConstraints arity sem F).vars.Nodup := by
  let entries := F.zipIdx.filter fun entry => !entry.1.scope.isEmpty
  have hnd : entries.Nodup := ((List.nodup_zipIdx_map_snd F).of_map).filter _
  simp only [blackConstraints, CSP.vars, List.flatMap_map]
  change (entries.flatMap (fun entry => blackScope F entry.2 entry.1.scope)).Nodup
  refine List.nodup_flatMap.mpr ⟨fun entry he => ?_,
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => List.disjoint_left.mpr fun v hvi hvj => ?_⟩
  · obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp he).1)
    simpa only [hr] using (blackScope_bounds (F := F) ⟨entry.2, hi⟩).1
  · obtain ⟨hci, hri⟩ := List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.getElem_mem hi)).1)
    obtain ⟨hcj, hrj⟩ := List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.getElem_mem hj)).1)
    have hvi' : v ∈ blackScope F (entries[i]).2 F[(entries[i]).2].scope := by
      simpa only [hri] using hvi
    have hvj' : v ∈ blackScope F (entries[j]).2 F[(entries[j]).2].scope := by
      simpa only [hrj] using hvj
    rw [blackScope_eq_ofFn (⟨_, hci⟩ : Fin F.length)] at hvi'
    rw [blackScope_eq_ofFn (⟨_, hcj⟩ : Fin F.length)] at hvj'
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp hvi'
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp hvj'
    have he := incidenceEdgeIndex_injective (ha.trans hb.symm)
    have hindex : (entries[i]).2 = (entries[j]).2 := congrArg (fun o => o.constraint.val) he
    have := hnd.getElem_inj_iff.mp
      (Prod.ext (hri.symm.trans ((congrArg F.get (Fin.ext hindex)).trans hrj)) hindex)
    omega

/-- Each old edge position occurs exactly once on the black side, including malformed sources. -/
theorem count_vars_blackConstraints (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) (v : ℕ) :
    (blackConstraints arity sem F).vars.count v = if v < F.occurrences.length then 1 else 0 := by
  by_cases hv : v < F.occurrences.length
  · rw [ite_eq_left hv]
    exact List.count_eq_one_of_mem (nodup_vars_blackConstraints arity sem F)
      ((mem_vars_blackConstraints arity sem F v).mpr hv)
  · rw [ite_eq_right hv]
    exact List.count_eq_zero.mpr fun hm => hv ((mem_vars_blackConstraints arity sem F v).mp hm)

/-- Dense edge and auxiliary names have exactly two output occurrences. The auxiliary block
starts at the original occurrence count and has its actual prefix-sum length. -/
theorem count_vars_body (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (cert : Graph.RotationCertificate) (h : verifyRotation (incidenceGraph F) cert = true)
    (v : ℕ) :
    (body arity sem F cert).vars.count v =
      if v < F.occurrences.length +
        auxiliaryPrefix (whiteScopes F cert) (whiteScopes F cert).length then 2 else 0 := by
  have hcount : (body arity sem F cert).vars.count v =
      (if v < F.occurrences.length then 1 else 0) +
      ((if v < F.occurrences.length then 1 else 0) +
        if F.occurrences.length ≤ v ∧ v < F.occurrences.length +
          auxiliaryPrefix (whiteScopes F cert) (whiteScopes F cert).length then 2 else 0) := by
    unfold body
    simp only [CSP.vars, List.flatMap_append, List.count_append]
    change (blackConstraints arity sem F).vars.count v +
      (whiteConstraints F.occurrences.length (whiteScopes F cert)).vars.count v = _
    rw [count_vars_blackConstraints, count_vars_whiteConstraints, count_flatten_whiteScopes cert h]
  split_ifs at hcount ⊢ <;> omega

/-- Actual black and expanded-white scopes meet the positional edge convention. This uses
only the checked original rotation, with no positivity or semantic assumption. -/
theorem edgeInstance_body (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (cert : Graph.RotationCertificate) (h : verifyRotation (incidenceGraph F) cert = true) :
    EdgeInstance (body arity sem F cert) := by
  have hbound : ∀ scope ∈ whiteScopes F cert, ∀ v ∈ scope, v < F.occurrences.length :=
    fun _ hs =>
      let ⟨edge, _, h⟩ := List.mem_map.mp hs
      h ▸ (whiteScope_bounds F cert edge).2.2
  have hnd : ∀ scope ∈ whiteScopes F cert, scope.Nodup :=
    fun _ hs =>
      let ⟨edge, _, h⟩ := List.mem_map.mp hs
      h ▸ (whiteScope_bounds F cert edge).1
  apply edgeInstance_of_count_eq_two
  · intro constraint hc
    rcases List.mem_append.mp hc with hc | hc
    · exact blackConstraints_scopes_nodup arity sem F constraint hc
    · exact whiteConstraints_scopes_nodup _ _ hnd hbound constraint hc
  · intro v hv
    have hcount := count_vars_body arity sem cert h v
    have hpos := List.count_pos_iff.mpr hv
    split_ifs at hcount <;> omega

/-- All-raw edge guarantee of the total compiler, including rejection. -/
theorem edgeInstance_compile (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (input : CSP Rel ℕ × Graph.RotationCertificate) : EdgeInstance (compile arity sem input) := by
  unfold compile
  split_ifs with hg
  · simp only [Bool.and_eq_true, verifyRotationCertificate_eq_true_iff] at hg
    exact edgeInstance_body arity sem input.2 hg.1.2.1
  · exact edgeInstance_rejectEdge

/-- Widths and actual explicit-table relations of the guarded body. Empty symbols need not
satisfy the static delta-matroid condition; their occurring constraints are rejected first. -/
theorem body_tables (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hdelta : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r)))
    (cert : Graph.RotationCertificate) (hwell : WellFormed arity F)
    (hne : ∀ c ∈ F, nonemptySymbol arity sem c.rel = true)
    (constraint : Constraint Table ℕ) (hc : constraint ∈ body arity sem F cert) :
    constraint.rel.arity = constraint.scope.length ∧
      IsEvenDeltaMatroid (booleanRelation Table.arity Table.sem constraint.rel) := by
  rcases List.mem_append.mp hc with hb | hw
  · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hb
    have hsrc : entry.1 ∈ F := List.fst_mem_of_mem_zipIdx (List.mem_filter.mp he).1
    refine ⟨?_, isEvenDeltaMatroid_differenceTable arity sem entry.1.rel
      (hdelta _ ((nonemptySymbol_eq_true_iff arity sem _).mp (hne entry.1 hsrc)))⟩
    simp only [arity_differenceTable, blackScope, List.length_map, List.length_range]
    exact (hwell entry.1 hsrc).symm
  · obtain ⟨entry, _, hentry⟩ := List.mem_flatMap.mp hw
    exact ⟨(parityChain_tables _ _ constraint hentry).1,
      (parityChain_tables _ _ constraint hentry).2.2⟩

/-- Actual even delta-matroid constraints and matching table/scope widths on every raw input. -/
theorem compile_tables (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hdelta : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r)))
    (input : CSP Rel ℕ × Graph.RotationCertificate) :
    ∀ constraint ∈ compile arity sem input,
      constraint.rel.arity = constraint.scope.length ∧
        IsEvenDeltaMatroid (booleanRelation Table.arity Table.sem constraint.rel) := by
  unfold compile
  split_ifs with hg
  · simp only [Bool.and_eq_true, validArity_eq_true_iff, List.all_eq_true] at hg
    exact body_tables arity sem hdelta input.2 hg.1.1 hg.2
  · exact fun c hc => ⟨(wellFormed_rejectEdge c hc).symm, rejectEdge_tables c hc⟩

/-- Every emitted explicit row has the declared width. Together with `compile_tables`, this
also gives exact actual scope widths; no malformed table is used as a rejection shortcut. -/
theorem tableWellFormed_compile (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hdelta : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r)))
    (input : CSP Rel ℕ × Graph.RotationCertificate)
    (constraint : Constraint Table ℕ) (hc : constraint ∈ compile arity sem input) :
    constraint.rel.wellFormed = true := by
  obtain ⟨x, hx⟩ := (compile_tables arity sem hdelta input constraint hc).2.isDeltaMatroid.nonempty
  exact (Table.sem_eq_true.mp hx).1

/-- Full guarded correctness of the actual total compiler on the original CSP/certificate.
All translation, graph, lifting, nullary and expansion ingredients are proved internally. -/
theorem compile_correct (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hself : ∀ r, IsSelfComplementary (booleanRelation arity sem r))
    (hdelta : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r)))
    (input : CSP Rel ℕ × Graph.RotationCertificate) :
    EdgeInstance (compile arity sem input) ∧ WellFormed Table.arity (compile arity sem input) ∧
      EdgeInstance.EvenConstraints Table.sem (compile arity sem input) ∧
      ((WellFormed arity input.1 ∧ verifyRotationCertificate input.1 input.2 = true ∧
        input.1.Satisfiable sem) ↔ (compile arity sem input).Satisfiable Table.sem) := by
  have ht := compile_tables arity sem hdelta input
  refine ⟨edgeInstance_compile arity sem input, fun c hc => (ht c hc).1.symm, fun i => ?_,
    (satisfiable_compile_iff arity sem hself input).symm⟩
  obtain ⟨hw, hm⟩ := ht _ (List.getElem_mem i.isLt)
  change IsEvenDeltaMatroid {t : Fin (compile arity sem input)[i.val].rel.arity → Bool |
    Table.sem (compile arity sem input)[i.val].rel (List.ofFn t) = true} at hm
  exact hw ▸ hm

/-- Combined ordinary native fixed-language endpoint: no correct-translation certificate,
solver/recognizer, geometric realization, or input-validity premise is a runtime assumption. -/
theorem compile_spec [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hself : ∀ r, IsSelfComplementary (booleanRelation arity sem r))
    (hdelta : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r))) :
    ComputableInPolyTime (compile arity sem) (encCSPRotationCertificate encRel encNat)
      (encCSP encTable encNat) ∧
    ∀ input : CSP Rel ℕ × Graph.RotationCertificate,
      EdgeInstance (compile arity sem input) ∧ WellFormed Table.arity (compile arity sem input) ∧
      EdgeInstance.EvenConstraints Table.sem (compile arity sem input) ∧
      ((WellFormed arity input.1 ∧ verifyRotationCertificate input.1 input.2 = true ∧
        input.1.Satisfiable sem) ↔ (compile arity sem input).Satisfiable Table.sem) :=
  ⟨computableInPolyTime_compile encRel arity sem, compile_correct arity sem hself hdelta⟩

end Cslib.Complexity.CSP.CyclicCompiler
