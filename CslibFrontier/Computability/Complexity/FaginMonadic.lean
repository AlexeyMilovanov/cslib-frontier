/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder
public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.Reachability
public import CslibFrontier.Logics.SecondOrder.Monadic
import CslibFrontier.Computability.Complexity.Problems.UCONN
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.CycleSwap
import CslibFrontier.Logics.FirstOrder.Encoding.LogSpace
import CslibFrontier.Tactic.FirstOrder.Simp
import CslibFrontier.Tactic.LogSpace

/-!
# Fagin (1975) Monadic `NP` separations (`Connected ∉ MonadicESO`, `MonadicNP ≠ MonadicCoNP`)

This module derives the landmark descriptive-complexity and complexity-class separations of
Ronald Fagin [Fagin1975] from the colored cycle-swap Hanf locality theorem
(`Cslib.Logic.FO.Locality.exists_disconnected_realize_of_monadic_realize_cycleGraph`) together with
the positive `MonadicCoNP` and full `ESO` witnesses of `CslibFrontier.Logics.SecondOrder.Monadic`
and Reingold / Goldreich's deterministic log-space undirected connectivity theorem
(`Cslib.Complexity.UCONN_mem_L`):

1. **Fagin's Monadic Non-Definability Theorem (`not_monadicGraphDefinable_connected`,
   `not_monadicDefinable_connectedSimpleGraphs`):**
   Graph connectivity of finite simple graphs over pure `FirstOrder.Language.graph` (without
   built-in linear order) is **not** definable in monadic existential second-order logic
   (`MonadicNP`).
2. **Unconditional Monadic Hierarchy Separation (`MonadicNP ≠ MonadicCoNP`):**
   `exists_monadicDefinable_not_monadicCoDefinable_graph` shows that monadic `ESO` on classes of
   finite `Language.graph`-structures is not closed under complement.
3. **Strict Hierarchy inside `NP` (`MonadicESO ⊂ ESO`):**
   `exists_definable_not_monadicDefinable_graph` shows `ConnectedSimpleGraphs` is `ESO`-definable
   (using one binary relation) yet not monadic `ESO`-definable.
4. **Deterministic Logspace escapes Monadic `NP` (`L ⊄ MonadicNP`):**
   `queryLanguage_connectedSimpleGraphs_mem_L` proves that the canonical `graphVocabulary` query
   language of `ConnectedSimpleGraphs` belongs to deterministic logarithmic space
   `L encStructure` via a direct log-space reduction to `UCONN ∈ L encUGraph` (`UCONN_mem_L`),
   yielding `exists_queryLanguage_mem_L_not_monadicDefinable_graph`.

## Main results

* `Cslib.Logic.ESO.not_monadicGraphDefinable_connected`,
  `Cslib.Logic.ESO.not_monadicDefinable_connectedSimpleGraphs`: graph connectivity is not in
  monadic `ESO` [Fagin1975].
* `Cslib.Logic.ESO.exists_monadicDefinable_not_monadicCoDefinable_graph`: `MonadicNP ≠ MonadicCoNP`
  [Fagin1975].
* `Cslib.Logic.ESO.exists_definable_not_monadicDefinable_graph`: `MonadicESO ⊂ ESO` on finite
  simple graphs [Fagin1975].
* `Cslib.Logic.ESO.queryLanguage_connectedSimpleGraphs_mem_L`,
  `Cslib.Logic.ESO.exists_queryLanguage_mem_L_not_monadicDefinable_graph`: `L ⊄ MonadicNP` on
  finite simple graphs via `UCONN_mem_L` [Fagin1975], [Reingold2008].

## References

* [R. Fagin, *Monadic Generalized Spectra*][Fagin1975]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2007DraftR2],
  Theorem 5.6 (Section 5.2.4, p. 170)
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Proposition 7.14 (p. 120)
* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
-/

public section

open FirstOrder Language Structure CategoryTheory SimpleGraph
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Locality Cslib.Logic.FO.Ordered
open Cslib.Complexity Turing.MultiTapeTM

namespace Cslib.Logic.ESO

/-! ### Part 1: Fagin (1975) non-definability of connectivity in monadic `ESO` -/

/-- **Fagin (1975):** Graph connectivity of finite simple graphs is **not** definable in monadic
existential second-order logic over `FirstOrder.Language.graph` [Fagin1975]. -/
theorem not_monadicGraphDefinable_connected :
    ¬ MonadicGraphDefinable (fun _ G => G.Connected) := by
  rintro ⟨Φ, hmon, hΦ⟩
  obtain ⟨N, hN, hswap⟩ := exists_disconnected_realize_of_monadic_realize_cycleGraph Φ hmon
  have hconnN : (cycleGraph N).Connected := by
    have hEq : N = (N - 1) + 1 := by omega
    rw [hEq]
    exact connected_cycleGraph_add_one
  have hrealN : letI := (cycleGraph N).structure; Φ.Realize (Fin N) := (hΦ (Fin N) _).2 hconnN
  obtain ⟨a, b, ha, hb, hrealSum⟩ := hswap hrealN
  have hconnSum : (cycleGraph a ⊕g cycleGraph b).Connected := (hΦ (Fin a ⊕ Fin b) _).1 hrealSum
  have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  exact not_connected_sum hconnSum

/-- **Fagin (1975):** `ConnectedSimpleGraphs` is **not** monadic `ESO`-definable as a class of
finite `Language.graph`-structures [Fagin1975]. -/
theorem not_monadicDefinable_connectedSimpleGraphs :
    ¬ MonadicDefinable ConnectedSimpleGraphs := by
  rintro ⟨Φ, hmon, hΦ⟩
  refine not_monadicGraphDefinable_connected ⟨Φ, hmon, fun V _ G => ?_⟩
  have h := hΦ ⟨V, G.structure⟩
  rw [mem_connectedSimpleGraphs_of_structure] at h
  exact h.symm

/-! ### Part 2: `MonadicNP ≠ MonadicCoNP` and `MonadicESO ⊂ ESO` -/

/-- **Unconditional Monadic Hierarchy Separation (`MonadicNP ≠ MonadicCoNP`)** on classes of finite
`Language.graph`-structures [Fagin1975]. -/
theorem exists_monadicDefinable_not_monadicCoDefinable_graph :
    ∃ K : Set (Bundled.{0} Language.graph.Structure),
      MonadicDefinable K ∧ ¬ MonadicCoDefinable K := by
  refine ⟨ConnectedSimpleGraphsᶜ, monadicDefinable_compl_connectedSimpleGraphs, ?_⟩
  rw [MonadicCoDefinable, compl_compl]
  exact not_monadicDefinable_connectedSimpleGraphs

/-- **Strictness inside `NP` (`MonadicESO ⊂ ESO`)** on finite `Language.graph`-structures:
`ConnectedSimpleGraphs` is `ESO`-definable (via one binary relation) yet not monadic
`ESO`-definable [Fagin1975]. -/
theorem exists_definable_not_monadicDefinable_graph :
    ∃ K : Set (Bundled.{0} Language.graph.Structure),
      Definable K ∧ ¬ MonadicDefinable K :=
  ⟨ConnectedSimpleGraphs, definable_connectedSimpleGraphs,
    not_monadicDefinable_connectedSimpleGraphs⟩

/-! ### Part 3: Deterministic logspace escapes Monadic `NP` (`L ⊄ MonadicNP`) -/

private def emptyTwoUGraph : UGraphInstance where
  n := 2
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

private theorem emptyTwoUGraph_notMem_UCONN : emptyTwoUGraph ∉ UCONN := by
  intro hpre
  obtain ⟨w⟩ := hpre (0 : Fin 2) (1 : Fin 2)
  cases w with
  | cons hadj _ => cases hadj

/-- The class of finite nonempty simple graphs, which is first-order definable over
`Language.graph`. -/
private def NonemptySimpleGraphs : Set (Bundled.{0} Language.graph.Structure) :=
  {M | M ⊨ Theory.simpleGraph ∧ Nonempty M}

private theorem foDefinable_nonemptySimpleGraphs : FO.Definable NonemptySimpleGraphs := by
  refine ⟨(adj.irreflexive ⊓ adj.symmetric) ⊓
      (∃' ((&0 : Language.graph.Term _) =' &0)), fun M _ => ?_⟩
  simp only [NonemptySimpleGraphs, Set.mem_ofPred_eq, FirstOrder.Language.Sentence.realize_inf]
  have hex : (M ⊨ (∃' ((&0 : Language.graph.Term _) =' &0))) ↔ Nonempty M := by
    fo_simp [FirstOrder.Language.Sentence.Realize, BoundedFormula.realize_ex]
    exact ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, trivial⟩⟩
  rw [hex]
  constructor
  · rintro ⟨hs, hne⟩
    refine ⟨⟨hs.realize_of_mem adj.irreflexive (by simp [Theory.simpleGraph]),
      hs.realize_of_mem adj.symmetric (by simp [Theory.simpleGraph])⟩, hne⟩
  · rintro ⟨⟨h1, h2⟩, hne⟩
    refine ⟨⟨fun φ hφ => ?_⟩, hne⟩
    simp only [Theory.simpleGraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl
    · exact h1
    · exact h2

private theorem graphVocabulary_table_adj (a : EncodedStructure) :
    graphVocabulary.table a ⟨2, Language.adj⟩ = a.tables.headD [] := by
  change a.tables.getD 0 [] = a.tables.headD []
  cases a.tables <;> rfl

private theorem tupleIndex_pair {n : ℕ} (u v : Fin n) : tupleIndex ![u, v] = v.val * n + u.val := by
  simp [tupleIndex_apply, Fin.sum_univ_two, Nat.add_comm]

private def mkUGraphOfSimpleGraph (a : EncodedStructure)
    (hs : graphVocabulary.decoded a ⊨ Theory.simpleGraph) : UGraphInstance :=
  let tab := a.tables.headD []
  let adj : Fin a.card → Fin a.card → Bool := fun u v => tab.getD (u.val * a.card + v.val) false
  letI : Language.graph.Structure (Fin a.card) := graphVocabulary.decode a
  have : Fin a.card ⊨ Theory.simpleGraph := hs
  let Gs : SimpleGraph (Fin a.card) := Language.simpleGraphOfStructure (Fin a.card)
  have hrel (u v : Fin a.card) : Gs.Adj u v ↔ adj v u = true := by
    change (graphVocabulary.decode a).RelMap Language.adj ![u, v] ↔ adj v u = true
    rw [Vocabulary.relMap_decode, graphVocabulary_table_adj, tupleIndex_pair]
  have hsymm : ∀ u v : Fin a.card, adj u v = adj v u := fun u v => by
    have h1 : adj u v = true ↔ adj v u = true := by
      rw [← hrel v u, ← hrel u v, Gs.adj_comm]
    cases hu : adj u v <;> cases hv : adj v u
    · rfl
    · exact absurd (h1.mpr hv) (by simp [hu])
    · exact absurd (h1.mp hu) (by simp [hv])
    · rfl
  have hloop : ∀ u : Fin a.card, adj u u = false := fun u =>
    Bool.eq_false_iff.mpr fun huu => Gs.loopless.irrefl u ((hrel u u).mpr huu)
  ⟨a.card, adj, hsymm, hloop⟩

private theorem encUGraph_mkUGraphOfSimpleGraph {a : EncodedStructure}
    (hwf : graphVocabulary.WellFormed a) (hs : graphVocabulary.decoded a ⊨ Theory.simpleGraph)
    (hpos : 0 < a.card) :
    encUGraph (mkUGraphOfSimpleGraph a hs) =
      (List.replicate a.card true ++ [false]) ++ a.tables.headD [] := by
  simp only [mkUGraphOfSimpleGraph, encUGraph_apply, UGraphInstance.encode, DigraphInstance.encode,
    UGraphInstance.toDigraph]
  have htab_len : (a.tables.headD []).length = a.card * a.card := by
    have h0 := hwf.2 ⟨0, by simp [graphVocabulary]⟩
    have hget : a.tables.getD 0 [] = a.tables.headD [] := by cases a.tables <;> rfl
    rw [hget] at h0
    change (a.tables.headD []).length = a.card ^ 2 at h0
    rwa [sq] at h0
  have hmat :
      adjacencyMatrix
        (fun u v : Fin a.card => (a.tables.headD []).getD (u.val * a.card + v.val) false) =
        a.tables.headD [] := by
    refine List.ext_getElem (by rw [length_adjacencyMatrix, htab_len]) fun idx hi1 hi2 => ?_
    have hlt_sq : idx < a.card * a.card := by rwa [htab_len] at hi2
    let u : Fin a.card := ⟨idx / a.card, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let v : Fin a.card := ⟨idx % a.card, Nat.mod_lt _ hpos⟩
    have huv : u.val * a.card + v.val = idx := by
      dsimp only [u, v]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod idx a.card
    have h1 := getD_adjacencyMatrix
      (fun u v : Fin a.card => (a.tables.headD []).getD (u.val * a.card + v.val) false) u v
    rwa [huv, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h1
  rw [hmat, List.append_assoc, List.singleton_append]

private theorem decode_eq_mkUGraphOfSimpleGraph_structure {a : EncodedStructure}
    (hs : graphVocabulary.decoded a ⊨ Theory.simpleGraph) :
    graphVocabulary.decode a = (mkUGraphOfSimpleGraph a hs).graph.structure := by
  let _ : Language.graph.Structure (Fin a.card) := graphVocabulary.decode a
  have _ : Fin a.card ⊨ Theory.simpleGraph := hs
  have hstr : (Language.simpleGraphOfStructure (Fin a.card)).structure =
      graphVocabulary.decode a :=
    Language.structure_simpleGraphOfStructure
  rw [← hstr]
  congr 1
  ext u v
  change (graphVocabulary.decode a).RelMap Language.adj ![u, v] ↔
    (mkUGraphOfSimpleGraph a hs).adj u v = true
  rw [Vocabulary.relMap_decode, graphVocabulary_table_adj, tupleIndex_pair,
    (mkUGraphOfSimpleGraph a hs).symm u v]
  rfl

private theorem computableInLogSpace_toUGraph {dec : EncodedStructure → Bool}
    (hdec_log : ComputableInLogSpace dec encStructure encBool)
    {toUGraph : EncodedStructure → UGraphInstance}
    (henc : ∀ a, encUGraph (toUGraph a) =
      if dec a then (List.replicate a.card true ++ [false]) ++ a.tables.headD []
      else encUGraph emptyTwoUGraph) :
    ComputableInLogSpace toUGraph encStructure encUGraph :=
  ComputableInLogSpace.congr
    (by logspace : ComputableInLogSpace
      (fun a : EncodedStructure =>
        if dec a then (List.replicate a.card true ++ [false]) ++ a.tables.headD []
        else encUGraph emptyTwoUGraph) encStructure encBits) henc

/-- **The query language of `ConnectedSimpleGraphs` is in deterministic logarithmic space `L`**
under the canonical `graphVocabulary` structure encoding `encStructure`, via a direct log-space
reduction to `UCONN ∈ L encUGraph` (`UCONN_mem_L`, [Goldreich, Theorem 5.6, Section 5.2.4,
p. 170][Goldreich2007DraftR2], [Reingold2008]). -/
theorem queryLanguage_connectedSimpleGraphs_mem_L :
    graphVocabulary.queryLanguage ConnectedSimpleGraphs ∈ L encStructure := by
  obtain ⟨dec, hdec_log, hdec_iff⟩ :=
    foDefinable_nonemptySimpleGraphs.queryLanguage_mem_L graphVocabulary
  have hwf_of_dec {a : EncodedStructure} (hd : dec a = true) :
      graphVocabulary.WellFormed a ∧
        (graphVocabulary.decoded a ⊨ Theory.simpleGraph) ∧ 0 < a.card := by
    obtain ⟨hwf, hs, ⟨v0⟩⟩ := (hdec_iff a).2 hd
    exact ⟨hwf, hs, Fin.pos v0⟩
  let toUGraph : EncodedStructure → UGraphInstance := fun a =>
    if hd : dec a = true then mkUGraphOfSimpleGraph a (hwf_of_dec hd).2.1 else emptyTwoUGraph
  have hcomp : ComputableInLogSpace toUGraph encStructure encUGraph :=
    computableInLogSpace_toUGraph hdec_log fun a => by
      by_cases hd : dec a = true
      · simp only [toUGraph, dite_eq_left hd, ite_eq_left hd]
        exact encUGraph_mkUGraphOfSimpleGraph (hwf_of_dec hd).1 (hwf_of_dec hd).2.1
          (hwf_of_dec hd).2.2
      · simp only [toUGraph, dite_eq_right hd, ite_eq_right hd]
  have hred : LogSpaceReducible encStructure encUGraph
      (graphVocabulary.queryLanguage ConnectedSimpleGraphs) UCONN := by
    refine ⟨toUGraph, hcomp, fun a => ?_⟩
    by_cases hd : dec a = true
    · obtain ⟨hwf, hs, hpos⟩ := hwf_of_dec hd
      let G := mkUGraphOfSimpleGraph a hs
      have : Nonempty (Fin G.n) := ⟨⟨0, hpos⟩⟩
      have hG_str : graphVocabulary.decode a = G.graph.structure :=
        decode_eq_mkUGraphOfSimpleGraph_structure hs
      have hconn_iff :
          a ∈ graphVocabulary.queryLanguage ConnectedSimpleGraphs ↔ G.graph.Connected := by
        constructor
        · rintro ⟨-, G', hEq, hconn⟩
          have hGG' : G.graph = G' := by
            ext u v
            exact iff_of_eq (congrArg (fun (s : Language.graph.Structure (Fin a.card)) =>
              s.RelMap Language.adj ![u, v]) (hG_str.symm.trans hEq))
          rwa [hGG']
        · exact fun hconn => ⟨hwf, G.graph, hG_str, hconn⟩
      rw [show toUGraph a = G from dite_eq_left hd, hconn_iff, mem_UCONN]
      exact ⟨fun hc => hc.preconnected, fun hpre => ⟨hpre⟩⟩
    · have hnot : a ∉ graphVocabulary.queryLanguage ConnectedSimpleGraphs := by
        rintro ⟨hwf, G, hEq, hconn⟩
        have hmod : graphVocabulary.decoded a ⊨ Theory.simpleGraph := by
          change @Theory.Model Language.graph (Fin a.card)
            (graphVocabulary.decode a) Theory.simpleGraph
          rw [show graphVocabulary.decode a = G.structure from hEq]
          exact Language.simpleGraph_model G
        exact hd ((hdec_iff a).1 ⟨hwf, hmod, hconn.nonempty⟩)
      rw [show toUGraph a = emptyTwoUGraph from dite_eq_right hd]
      exact iff_of_false hnot emptyTwoUGraph_notMem_UCONN
  exact hred.mem_L UCONN_mem_L

/-- **Deterministic Logspace escapes Monadic `NP` (`L ⊄ MonadicNP`):** there exists an
isomorphism-closed class of finite `Language.graph`-structures (witnessed by
`ConnectedSimpleGraphs`) whose canonical query language belongs to deterministic logarithmic space
`L encStructure`, yet is not monadic `ESO`-definable [Fagin1975], [Reingold2008]. -/
theorem exists_queryLanguage_mem_L_not_monadicDefinable_graph :
    ∃ K : Set (Bundled.{0} Language.graph.Structure),
      IsoClosed K ∧ graphVocabulary.queryLanguage K ∈ L encStructure ∧ ¬ MonadicDefinable K :=
  ⟨ConnectedSimpleGraphs, definable_connectedSimpleGraphs.isoClosed,
    queryLanguage_connectedSimpleGraphs_mem_L,
    not_monadicDefinable_connectedSimpleGraphs⟩

end Cslib.Logic.ESO
