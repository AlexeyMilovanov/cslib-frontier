/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BondyChvatal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Lemma

/-!
# Chvátal–Erdős Hamiltonian Cycle and Path Theorems

Zero-`Real` formalization of the Chvátal–Erdős (1972) connectivity–independence criteria for
Hamiltonian cycles and Hamiltonian paths on `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`,
together with the bridge between list-based `HasHamiltonianPath` and Mathlib's
`SimpleGraph.Walk.IsHamiltonian`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.HasHamiltonianPath`: existence of a nonempty spanning
  simple path in a finite simple graph.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.hasHamiltonianPath_iff_exists_walk_isHamiltonian`:
  equivalence between `HasHamiltonianPath G` and existence of a `SimpleGraph.Walk.IsHamiltonian`.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_isHamiltonian`: every
  `k`-vertex-connected finite simple graph on at least `3` vertices with independence number at
  most `k` is Hamiltonian.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_hasHamiltonianPath`: every
  `k`-vertex-connected finite simple graph with independence number at most `k + 1` has a
  Hamiltonian path.

## Implementation notes

For `chvatal_erdos_isHamiltonian`, cycles are represented as `Nodup` vertex lists `C` with
wrap-around adjacency, rotated cleanly via `List.finRange` so splicing a path `Q` through an
external component `H` reduces to list concatenation (`List.isChain_append`) and reversal
(`List.isChain_reverse`). The Hamiltonian-path theorem follows by applying
`chvatal_erdos_isHamiltonian` to the apex-cone graph `coneGraph G` on `Option V` and deleting the
apex `none` from the resulting cyclic bijection.

## References

* V. Chvátal and P. Erdős, *A note on Hamiltonian circuits*, Discrete Math. **2** (1972), no. 2,
  111–113.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

universe u

/-! ### Hamiltonian paths and list-chain helpers -/

/-- Existence of a spanning simple path (Hamiltonian path) in a finite simple graph `G`
(requiring `l ≠ []` so empty graphs do not satisfy it vacuously). -/
@[expose] def HasHamiltonianPath {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain G.Adj

/-- Bridge between `HasHamiltonianPath G` and Mathlib's `SimpleGraph.Walk.IsHamiltonian`. -/
theorem hasHamiltonianPath_iff_exists_walk_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    HasHamiltonianPath G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · rintro ⟨l, hne, hnd, hlen, hch⟩
    refine ⟨l.head hne, l.getLast hne, SimpleGraph.Walk.ofSupport l hne hch, fun a => ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport hne hch]
    have htoF : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)
    have ha : a ∈ l := List.mem_toFinset.mp (htoF ▸ Finset.mem_univ a)
    exact List.count_eq_one_of_mem hnd ha
  · rintro ⟨u, v, p, hp⟩
    have hnd : p.support.Nodup := List.nodup_iff_count_le_one.mpr fun a => (hp a).le
    have htoF : p.support.toFinset = Finset.univ := by
      ext a
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      refine List.count_pos_iff.mp ?_
      rw [hp a]
      exact Nat.zero_lt_one
    have hlen : p.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd, htoF, Finset.card_univ]
    exact ⟨p.support, SimpleGraph.Walk.support_ne_nil p, hnd, hlen, p.isChain_adj_support⟩

private lemma isVertexConnected_iff_finset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    IsVertexConnected G k ↔
      k < Fintype.card V ∧
        ∀ S : Finset V, S.card < k →
          (G.induce ((Finset.univ \ S : Finset V) : Set V)).Connected := by
  constructor
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard,
      fun S hS => ?_⟩
    have hcoe : ((Finset.univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by
      ext x
      simp
    rw [hcoe]
    exact hsep (S : Set V) (by simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] using hS)
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard,
      fun X hX => ?_⟩
    let S : Finset V := (Set.toFinite X).toFinset
    have hSX : (S : Set V) = X := Set.Finite.coe_toFinset _
    have hScard : S.card < k := by
      have h1 : (S.card : ℕ∞) < k := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, hSX]
      exact Nat.cast_lt.mp h1
    have hcoe : Xᶜ = ((Finset.univ \ S : Finset V) : Set V) := by
      ext x
      simp [← hSX]
    rw [hcoe]
    exact hsep S hScard

private lemma exists_simple_path_in_induce {V : Type u}
    (G : SimpleGraph V) (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hreach : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ Q : List V, Q.Nodup ∧ 1 ≤ Q.length ∧ (∀ x ∈ Q, x ∈ S) ∧
      Q.IsChain G.Adj ∧
      (∀ hne : Q ≠ [], Q.head hne = u ∧ Q.getLast hne = v) := by
  classical
  obtain ⟨w⟩ := hreach
  set p := w.toPath
  set Q := p.val.support.map Subtype.val
  have hnodup : Q.Nodup := p.property.support_nodup.map Subtype.val_injective
  have hlen : 1 ≤ Q.length := by
    simp only [Q, List.length_map, SimpleGraph.Walk.length_support]
    omega
  have hmem : ∀ x ∈ Q, x ∈ S := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hchain : Q.IsChain G.Adj :=
    (List.isChain_map Subtype.val).mpr p.val.isChain_adj_support
  refine ⟨Q, hnodup, hlen, hmem, hchain, fun hne => ?_⟩
  refine ⟨?_, ?_⟩
  · simp only [Q, List.head_map, SimpleGraph.Walk.head_support]
  · simp only [Q, List.getLast_map, SimpleGraph.Walk.getLast_support]

private lemma exists_cycle_of_minDegree_ge_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ C : List V, C.Nodup ∧ 3 ≤ C.length ∧
      ∀ i : Fin C.length,
        G.Adj (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
  classical
  -- Take a maximum-length simple path `P` in `G`.
  have hexP : ∃ k : ℕ, (∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k) ∧
      ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ k := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
      ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k
    have hS : S.Nonempty := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        [v0], List.nodup_singleton v0, List.isChain_singleton v0, rfl⟩⟩
      have := Fintype.card_pos_iff.mpr ⟨v0⟩
      omega
    refine ⟨S.max' hS, ?_, fun l hnd hc => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).right
    · have hlen : l.length ≤ Fintype.card V :=
        (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
      exact Finset.le_max' S l.length
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), l, hnd, hc, rfl⟩)
  obtain ⟨k, ⟨P, hPnd, hPch, hPlen⟩, hPmax⟩ := hexP
  have hPpos : 0 < P.length := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 := hPmax [v0] (List.nodup_singleton v0) (List.isChain_singleton v0)
    simp only [List.length_singleton] at h1
    omega
  -- Every neighbor of the endpoint `v0 = P[0]` must lie on `P`; a second neighbor closes a cycle.
  let v0 := P[0]'hPpos
  have hnb_mem : ∀ w : V, G.Adj v0 w → w ∈ P := by
    intro w hadj
    by_contra hw
    have hnd' : (w :: P).Nodup := List.nodup_cons.mpr ⟨hw, hPnd⟩
    have hch' : (w :: P).IsChain G.Adj := by
      cases hP : P with
      | nil => simp [hP] at hPpos
      | cons a tl =>
        have ha : a = v0 := by simp [v0, hP]
        rw [hP] at hPch
        exact List.IsChain.cons_cons (ha ▸ hadj.symm) hPch
    have h1 := hPmax (w :: P) hnd' hch'
    simp only [List.length_cons] at h1
    omega
  have hP2 : 2 ≤ P.length := by
    have hpos := hdeg v0
    have hne : (G.neighborFinset v0).Nonempty := by
      rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := hne
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwm := hnb_mem w hw
    have hwne : w ≠ v0 := (G.ne_of_adj hw).symm
    by_contra hlt
    have hlen1 : P.length = 1 := by omega
    cases hP : P with
    | nil => simp [hP] at hlen1
    | cons a tl =>
      cases tl with
      | nil =>
        rw [hP] at hwm
        have hwa : w = a := List.mem_singleton.mp hwm
        have hav : a = v0 := by simp [v0, hP]
        exact hwne (hwa.trans hav)
      | cons _ _ => simp [hP] at hlen1
  have hex_nb : ∃ w : V, G.Adj v0 w ∧ w ≠ P[1]'(by omega) := by
    have hpos : 0 < ((G.neighborFinset v0).erase (P[1]'(by omega))).card := by
      have h1 := Finset.pred_card_le_card_erase
        (s := G.neighborFinset v0) (a := P[1]'(by omega))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      have := hdeg v0
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.right, hw.left⟩
  obtain ⟨w, hvw, hw1⟩ := hex_nb
  obtain ⟨j, hjlt, hjw⟩ := List.mem_iff_getElem.mp (hnb_mem w hvw)
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · have hwv0 : w = v0 := hjw.symm
      exact G.loopless.irrefl v0 (hwv0 ▸ hvw)
    · exact hw1 hjw.symm
  let C := P.take (j + 1)
  have hClen : C.length = j + 1 := List.length_take_of_le (by omega)
  refine ⟨C, hPnd.take, by omega, fun i => ?_⟩
  have hilt := i.isLt
  by_cases hlast : i.val = j
  · have hmod : (i.val + 1) % C.length = 0 := by
      have hsum : i.val + 1 = C.length := by omega
      rw [hsum, Nat.mod_self]
    have h1 : C[i.val]'hilt = w := by
      simp only [C, List.getElem_take]
      have hget : P[i.val]'(by omega) = P[j]'hjlt := by congr 1
      exact hget.trans hjw
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v0 := by
      simp only [C, List.getElem_take, hmod, v0]
    rw [h1, h2]
    exact hvw.symm
  · have hmod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : C[i.val]'hilt = P[i.val]'(by omega) := List.getElem_take
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        P[i.val + 1]'(by omega) := by
      simp only [C, List.getElem_take, hmod]
    rw [h1, h2]
    exact hPch.getElem i.val (by omega)

private lemma cyc_of_isChain_and_wrap {V : Type u} {G : SimpleGraph V} {L : List V}
    (hpos : 0 < L.length) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (List.ne_nil_of_length_pos hpos))
      (L.head (List.ne_nil_of_length_pos hpos))) :
    ∀ j : Fin L.length,
      G.Adj (L[j.val]'j.isLt) (L[(j.val + 1) % L.length]'(Nat.mod_lt _ hpos)) := by
  intro j
  have hj := j.isLt
  by_cases hlast : j.val + 1 = L.length
  · have hmod : (j.val + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
    simp only [hmod]
    have hne := List.ne_nil_of_length_pos hpos
    rw [← List.head_eq_getElem_zero hne]
    have h1 : L[j.val]'hj = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      congr 1
      omega
    rw [h1]
    exact hwrap
  · have hmod : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    exact hch.getElem j.val (by omega)

/-! ### Chvátal–Erdős Hamiltonian cycle and path theorems -/

section ChvatalErdos

variable {V : Type u}

/-- A simple cycle of length at least `3` represented as a `Nodup` list with wrap-around edges. -/
private def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
  C.Nodup ∧ 3 ≤ C.length ∧
    ∀ i : Fin C.length,
      G.Adj (C[i.val]'i.isLt)
        (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

private lemma isSimpleCycle_rotate {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    (r : ℕ) : IsSimpleCycle G (C.rotate r) ∧ (C.rotate r).IsChain G.Adj := by
  have hlen : (C.rotate r).length = C.length := C.length_rotate r
  have hadj : ∀ i : Fin (C.rotate r).length,
      G.Adj ((C.rotate r)[i.val]'i.isLt)
        ((C.rotate r)[(i.val + 1) % (C.rotate r).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt i.isLt))) := fun i => by
    rw [List.getElem_rotate, List.getElem_rotate]
    have h := hC.2.2 ⟨(i.val + r) % C.length, Nat.mod_lt _ (by have := hC.2.1; omega)⟩
    convert h using 2
    simp only [hlen, Nat.mod_add_mod]
    exact congrArg (· % C.length) (by omega)
  refine ⟨⟨List.nodup_rotate.mpr hC.1, hlen.symm ▸ hC.2.1, hadj⟩,
    List.isChain_iff_getElem.mpr fun i hi => ?_⟩
  have h := hadj ⟨i, by omega⟩
  simpa only [Nat.mod_eq_of_lt hi] using h

/-- Every vertex of a `k`-vertex-connected finite simple graph has degree at least `k`. -/
private lemma minDegree_ge_of_isVertexConnected [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hconn : IsVertexConnected G k) (v : V) : k ≤ G.degree v := by
  classical
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  by_contra hlt
  push Not at hlt
  let S := G.neighborFinset v
  have hScard : S.card < k := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hUconn := hconnF.right S hScard
  have hvU : v ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [S]⟩
  have hpos : 0 < ((Finset.univ \ S).erase v).card := by
    rw [Finset.card_erase_of_mem hvU]
    have := hconnF.left
    finset_card [S]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase] at hw
  obtain ⟨walk⟩ := hUconn ⟨v, hvU⟩ ⟨w, hw.2⟩
  cases walk with
  | nil => exact hw.1 rfl
  | @cons _ z _ hadj _ =>
    exact (Finset.mem_sdiff.mp z.property).2 ((G.mem_neighborFinset v z.val).mpr hadj)

/-- Splicing a simple path `Q` disjoint from a cycle `C` between two consecutive vertices of `C`
produces a strictly longer simple cycle of length `C.length + Q.length`. -/
private lemma exists_longer_cycle_of_consec_attach {G : SimpleGraph V} {C Q : List V}
    (hC : IsSimpleCycle G C) (hQnd : Q.Nodup) (hQ1 : 1 ≤ Q.length)
    (hQdisj : ∀ x ∈ Q, x ∉ C) (hQch : Q.IsChain G.Adj)
    {i : Fin C.length} {h1 h2 : V}
    (hQne : Q ≠ []) (hQhead : Q.head hQne = h1) (hQlast : Q.getLast hQne = h2)
    (hadj1 : G.Adj (C[i.val]'i.isLt) h1)
    (hadj2 : G.Adj (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega))) h2) :
    ∃ C' : List V, IsSimpleCycle G C' ∧ C'.length = C.length + Q.length := by
  have h3 := hC.2.1
  let R := C.rotate (i.val + 1)
  have hRlen : R.length = C.length := C.length_rotate (i.val + 1)
  have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hRhead : R.head hRne = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.head_eq_getElem_zero hRne, List.getElem_rotate]
    simp only [Nat.zero_add]
  have hRlast : R.getLast hRne = C[i.val]'i.isLt := by
    rw [List.getLast_eq_getElem hRne, List.getElem_rotate]
    congr 1
    have hilt := i.isLt
    rw [show R.length - 1 + (i.val + 1) = i.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
  let C' := R ++ Q
  have hC'len : C'.length = C.length + Q.length := by simp [C', hRlen]
  have hC'nd : C'.Nodup := List.nodup_append.mpr ⟨(isSimpleCycle_rotate hC _).1.1, hQnd,
    fun a ha b hb hab => hQdisj b hb (hab ▸ List.mem_rotate.mp ha)⟩
  have hC'ch : C'.IsChain G.Adj := List.isChain_append.mpr ⟨(isSimpleCycle_rotate hC _).2, hQch, by
    simp only [List.getLast?_eq_some_getLast hRne, List.head?_eq_some_head hQne,
      Option.mem_some_iff]
    rintro _ rfl _ rfl
    rw [hRlast, hQhead]
    exact hadj1⟩
  have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    rw [List.getLast_append_of_ne_nil hC'ne hQne, List.head_append_of_ne_nil hRne, hQlast, hRhead]
    exact hadj2.symm
  exact ⟨C', ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩, hC'len⟩

/-- Splicing a simple path `Q` disjoint from a cycle `C` between two non-consecutive vertices
`C[i], C[j]` whose cycle successors are adjacent produces a strictly longer simple cycle. -/
private lemma exists_longer_cycle_of_succ_adj {G : SimpleGraph V} {C Q : List V}
    (hC : IsSimpleCycle G C) (hQnd : Q.Nodup) (hQ1 : 1 ≤ Q.length)
    (hQdisj : ∀ x ∈ Q, x ∉ C) (hQch : Q.IsChain G.Adj)
    {i j : Fin C.length} (hij : i ≠ j)
    (hne1 : j ≠ ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by have := hC.2.1; omega)⟩)
    (hne2 : i ≠ ⟨(j.val + 1) % C.length, Nat.mod_lt _ (by have := hC.2.1; omega)⟩)
    {h1 h2 : V} (hQne : Q ≠ []) (hQhead : Q.head hQne = h1) (hQlast : Q.getLast hQne = h2)
    (hadj1 : G.Adj (C[i.val]'i.isLt) h1) (hadj2 : G.Adj (C[j.val]'j.isLt) h2)
    (hchord : G.Adj (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)))
      (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)))) :
    ∃ C' : List V, IsSimpleCycle G C' ∧ C'.length = C.length + Q.length := by
  have h3 := hC.2.1
  have hilt := i.isLt
  have hjlt := j.isLt
  let R := C.rotate i.val
  have ⟨hRcyc, hRch⟩ := isSimpleCycle_rotate hC i.val
  have hRlen : R.length = C.length := C.length_rotate i.val
  set d := (j.val + C.length - i.val) % C.length with hd_def
  have hdlt : d < C.length := Nat.mod_lt _ (by omega)
  have hd_mod : (d + i.val) % C.length = j.val := by
    rw [hd_def, Nat.mod_add_mod, show j.val + C.length - i.val + i.val = j.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
  have hd_ne0 : d ≠ 0 := fun h0 => by
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hilt] at hd_mod
    exact hij (Fin.ext hd_mod)
  have hd_ne1 : d ≠ 1 := fun h1 => hne1 (Fin.ext (by rw [← hd_mod, h1, Nat.add_comm]))
  have hd_nelast : d ≠ C.length - 1 := fun hlast => hne2 (Fin.ext (by
    dsimp only
    rw [← hd_mod, Nat.mod_add_mod, hlast,
      show C.length - 1 + i.val + 1 = i.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hilt]))
  have hd2 : 2 ≤ d := by omega
  have hd_ub : d + 2 ≤ C.length := by omega
  let r0 := R[0]'(by omega)
  let P1 := (R.take (d + 1)).drop 1
  let P2 := R.drop (d + 1)
  have hP1len : P1.length = d := by simp [P1, hRlen]; omega
  have hP2len : P2.length = C.length - (d + 1) := by simp [P2, hRlen]
  have hRsplit : R = r0 :: (P1 ++ P2) := by
    have htake : R.take (d + 1) = r0 :: P1 := by
      have hne' : R.take (d + 1) ≠ [] := List.ne_nil_of_length_pos (by simp [hRlen]; omega)
      rw [← List.cons_head_tail hne', List.head_eq_getElem_zero hne', List.getElem_take,
        ← List.drop_one]
    rw [← List.take_append_drop (d + 1) R, htake, List.cons_append]
  have hP1ne : P1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP2ne : P2 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP1rev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1ne
  have hr0_eq : r0 = C[i.val]'i.isLt := by
    simp only [r0, R, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hilt]
  have hP1head : P1.head hP1ne = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.head_eq_getElem_zero hP1ne]
    simp only [P1, R, List.getElem_drop, List.getElem_take, List.getElem_rotate, Nat.add_zero,
      Nat.add_comm 1 i.val]
  have hP1last : P1.getLast hP1ne = C[j.val]'j.isLt := by
    rw [List.getLast_eq_getElem hP1ne]
    simp only [P1, R, List.getElem_drop, List.getElem_take, List.getElem_rotate]
    congr 1
    rwa [show 1 + (P1.length - 1) = d by omega]
  have hP2head : P2.head hP2ne = C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.head_eq_getElem_zero hP2ne]
    simp only [P2, R, List.getElem_drop, List.getElem_rotate, Nat.add_zero]
    congr 1
    rw [show d + 1 + i.val = (d + i.val) + 1 by omega, ← Nat.mod_add_mod, hd_mod]
  have hP2last : P2.getLast hP2ne = R[C.length - 1]'(by omega) := by
    rw [List.getLast_eq_getElem hP2ne]
    simp only [P2, List.getElem_drop, List.length_drop, hRlen]
    congr 1
    omega
  let C' := (r0 :: Q) ++ (P1.reverse ++ P2)
  have hC'len : C'.length = C.length + Q.length := by
    simp only [C', List.length_append, List.length_cons, List.length_reverse, hP1len, hP2len]
    omega
  have hRperm : (r0 :: (P1.reverse ++ P2)).Perm R :=
    hRsplit ▸ ((List.reverse_perm P1).append_right P2).cons r0
  have hRperm_nd : (r0 :: (P1.reverse ++ P2)).Nodup := hRperm.nodup_iff.mpr hRcyc.1
  have hC'nd : C'.Nodup := by
    have hdisjQ : ∀ x ∈ Q, x ∉ r0 :: (P1.reverse ++ P2) := fun x hxQ hxR =>
      hQdisj x hxQ (List.mem_rotate.mp (hRperm.subset hxR))
    refine List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨fun hr0Q => hdisjQ r0 hr0Q (List.mem_cons_self ..), hQnd⟩,
        (List.nodup_cons.mp hRperm_nd).2, fun a ha b hb hab => ?_⟩
    rcases List.mem_cons.mp ha with rfl | haQ
    · exact (List.nodup_cons.mp hRperm_nd).1 (hab ▸ hb)
    · exact hdisjQ a haQ (List.mem_cons_of_mem _ (hab ▸ hb))
  have hr0Q_ch : (r0 :: Q).IsChain G.Adj := by
    cases hQ : Q with
    | nil => exact False.elim (hQne hQ)
    | cons q0 qt =>
      have hq0 : q0 = h1 := by simpa [hQ] using hQhead
      rw [hQ] at hQch
      exact List.IsChain.cons_cons (hr0_eq ▸ hq0 ▸ hadj1) hQch
  have hP12_ch : (P1.reverse ++ P2).IsChain G.Adj :=
    List.isChain_append.mpr
      ⟨List.isChain_reverse.mpr (((hRch.take _).drop 1).imp fun _ _ h => h.symm), hRch.drop _, by
        simp only [List.getLast?_eq_some_getLast hP1rev_ne, List.head?_eq_some_head hP2ne,
          Option.mem_some_iff]
        rintro _ rfl _ rfl
        rw [List.getLast_reverse, hP1head, hP2head]
        exact hchord⟩
  have hC'ch : C'.IsChain G.Adj :=
    List.isChain_append.mpr ⟨hr0Q_ch, hP12_ch, by
      simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil r0 Q),
        List.head?_eq_some_head (List.append_ne_nil_of_right_ne_nil _ hP2ne), Option.mem_some_iff]
      rintro _ rfl _ rfl
      rw [List.getLast_cons hQne, List.head_append_of_ne_nil hP1rev_ne, List.head_reverse, hQlast,
        hP1last]
      exact hadj2.symm⟩
  have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    have hne12 : P1.reverse ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP2ne
    rw [List.getLast_append_of_ne_nil hC'ne hne12, List.getLast_append_of_ne_nil hne12 hP2ne,
      hP2last]
    have hwrap := hRcyc.2.2 ⟨C.length - 1, by rw [hRlen]; omega⟩
    have hmod0 : (C.length - 1 + 1) % R.length = 0 := by
      rw [hRlen, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    have hhead : C'.head hC'ne = r0 := by
      rw [List.head_append_of_ne_nil (List.cons_ne_nil r0 Q), List.head_cons]
    rw [hhead]
    simpa only [r0, R, hmod0] using hwrap
  exact ⟨C', ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩, hC'len⟩

/-- In a `k`-vertex-connected graph, any nonempty component `H` of `V \ C` whose attachments `X` on
a simple cycle `C` contain no consecutive pair must have at least `k` attachments (`k ≤ X.card`). -/
private lemma card_attachments_ge_of_isVertexConnected [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hconn : IsVertexConnected G k)
    {C : List V} (hC : IsSimpleCycle G C)
    {H : Finset V} {h0 : V} (hh0H : h0 ∈ H) (hHdisj : ∀ v ∈ H, v ∉ C)
    (hHclosed : ∀ u ∈ H, ∀ w : V, w ∉ C → G.Adj u w → w ∈ H)
    (X : Finset (Fin C.length))
    (hX_mem : ∀ i : Fin C.length, i ∈ X ↔ ∃ h ∈ H, G.Adj (C[i.val]'i.isLt) h)
    (hno_consec : ∀ i : Fin C.length,
      i ∈ X → ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by have := hC.2.1; omega)⟩ ∉ X) :
    k ≤ X.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h3 := hC.2.1
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  let S : Finset V := X.image fun i => C[i.val]'i.isLt
  have hScard : S.card = X.card :=
    Finset.card_image_of_injective X (List.nodup_iff_injective_getElem.mp hC.1)
  have hXlt : X.card < C.length := by
    let nextC : Fin C.length → Fin C.length :=
      fun i => ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩
    have hnext_inj : Function.Injective nextC := fun a b hab =>
      Fin.ext ((Nat.ModEq.add_right_cancel' 1 (congrArg Fin.val hab)).eq_of_lt_of_lt a.isLt b.isLt)
    have hsub : X.image nextC ⊆ Finset.univ \ X := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno_consec x hx⟩
    finset_card [X, X.image nextC]
  by_contra hlt
  push Not at hlt
  have hU'conn := hconnF.right S (by omega)
  have hexC' : ∃ i : Fin C.length, i ∉ X := by
    by_contra hall
    push Not at hall
    have hXuniv : X = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hXuniv, Finset.card_univ, Fintype.card_fin] at hXlt
    omega
  obtain ⟨ic, hic⟩ := hexC'
  have hcnotS : C[ic.val]'ic.isLt ∉ S := fun hcS => by
    obtain ⟨j, hjX, hjEq⟩ := Finset.mem_image.mp hcS
    exact hic ((List.nodup_iff_injective_getElem.mp hC.1 hjEq) ▸ hjX)
  have hh0notS : h0 ∉ S := fun hh0S => by
    obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hh0S
    exact hHdisj h0 hh0H (hjEq ▸ List.getElem_mem j.isLt)
  obtain ⟨w⟩ := hU'conn ⟨h0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh0notS⟩⟩
    ⟨C[ic.val]'ic.isLt, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotS⟩⟩
  have hExit : ∀ {a b : {v : V // v ∈ (Finset.univ \ S : Finset V)}}
      (p : (G.induce ((Finset.univ \ S : Finset V) : Set V)).Walk a b),
      a.val ∈ H → b.val ∉ H → ∃ u ∈ H, ∃ v ∈ Finset.univ \ S, v ∉ H ∧ G.Adj u v := by
    intro a b p
    induction p with
    | nil => exact fun ha hb => False.elim (hb ha)
    | @cons x y z hadj q ih =>
      intro hx hz
      exact if hy : y.val ∈ H then ih hy hz else ⟨x.val, hx, y.val, y.property, hy, hadj⟩
  obtain ⟨u, huH, v, hvS, hvnotH, huv⟩ :=
    hExit w hh0H (fun hcH => hHdisj _ hcH (List.getElem_mem _))
  by_cases hvC : v ∈ C
  · obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hvC
    have hjX : ⟨j, hjlt⟩ ∈ X := (hX_mem ⟨j, hjlt⟩).mpr ⟨u, huH, hjEq.symm ▸ huv.symm⟩
    exact (Finset.mem_sdiff.mp hvS).right (Finset.mem_image.mpr ⟨⟨j, hjlt⟩, hjX, hjEq⟩)
  · exact hvnotH (hHclosed u huH v hvC huv)

/-- **Chvátal–Erdős Hamiltonian cycle theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) on at
least `3` vertices and every independent set has size at most `k`, then `G` is Hamiltonian. -/
theorem chvatal_erdos_isHamiltonian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hconn : IsVertexConnected G k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k) :
    G.IsHamiltonian := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hk0 : k = 0
  · exfalso
    obtain ⟨v0⟩ := hneV
    have h1 := hind {v0} (by simp)
    rw [Finset.card_singleton, hk0] at h1
    omega
  by_cases hk1 : k = 1
  · have htop : G = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      refine ⟨fun h => G.ne_of_adj h, fun huv => by_contra fun hnot => ?_⟩
      have hI : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact hnot
        · exact fun h => hnot h.symm
        · exact False.elim (hxy rfl)
      have hle := hind {u, v} hI
      rw [Finset.card_pair huv, hk1] at hle
      omega
    exact htop ▸ SimpleGraph.isHamiltonian_top hcard
  -- Pick a longest simple cycle `C` using minimum degree `≥ k ≥ 2`.
  have hexC : ∃ ℓ : ℕ, (∃ C : List V, IsSimpleCycle G C ∧ C.length = ℓ) ∧
      ∀ C : List V, IsSimpleCycle G C → C.length ≤ ℓ := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun ℓ =>
      ∃ C : List V, IsSimpleCycle G C ∧ C.length = ℓ
    have hlen_le (C : List V) (hnd : C.Nodup) : C.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
    have hS : S.Nonempty := by
      obtain ⟨C0, hnd, h3, hadj⟩ := exists_cycle_of_minDegree_ge_two G
        (fun v => le_trans (by omega) (minDegree_ge_of_isVertexConnected G hconn v))
      exact ⟨C0.length, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hlen_le C0 hnd; omega), C0, ⟨hnd, h3, hadj⟩, rfl⟩⟩
    exact ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun C hC =>
      Finset.le_max' S C.length (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hlen_le C hC.1; omega), C, hC, rfl⟩)⟩
  obtain ⟨ℓ, ⟨C, hC, hClen⟩, hCmax⟩ := hexC
  have ⟨hCnd, hC3, hCadj⟩ := hC
  by_cases hfull : ℓ = Fintype.card V
  · rw [isHamiltonian_iff_exists_cycEquiv G hcard]
    have hlenV : C.length = Fintype.card V := hClen.trans hfull
    let fFun : Fin (Fintype.card V) → V := fun i => C[i.val]'(by omega)
    have hfinj : Function.Injective fFun := fun a b hab => Fin.ext (hCnd.getElem_inj_iff.mp hab)
    refine ⟨Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card fFun).mpr
      ⟨hfinj, Fintype.card_fin _⟩), fun i => ?_⟩
    simp only [Equiv.ofBijective_apply, fFun]
    convert hCadj ⟨i.val, by omega⟩ using 2
    exact congrArg (fun m => (i.val + 1) % m) hlenV.symm
  · -- Pick a component `H` of `V \ C`, get `|X| ≥ k`, and build an independent set of size
    -- `|X| + 1`.
    exfalso
    let U : Finset V := Finset.univ \ C.toFinset
    have hUne : U.Nonempty := by
      have hc : C.toFinset.card = ℓ := (List.toFinset_card_of_nodup hCnd).trans hClen
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.toFinset)
      rw [Finset.card_univ] at hs
      exact Finset.card_pos.mp (by change 0 < (Finset.univ \ C.toFinset).card; omega)
    obtain ⟨h0, hh0U⟩ := hUne
    let H : Finset V :=
      Finset.univ.filter fun v => ∃ hv : v ∈ U, (G.induce (U : Set V)).Reachable ⟨h0, hh0U⟩ ⟨v, hv⟩
    have hh0H : h0 ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0U, SimpleGraph.Reachable.refl _⟩
    have hHdisj (v : V) (hv : v ∈ H) : v ∉ C :=
      fun hvC => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2.1).2 (List.mem_toFinset.mpr hvC)
    have hHclosed (u : V) (hu : u ∈ H) (w : V) (hwC : w ∉ C) (hadj : G.Adj u w) : w ∈ H := by
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hu).2
      have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rwa [List.mem_toFinset]⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hwU, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    have hHpath (h1 : V) (hh1 : h1 ∈ H) (h2 : V) (hh2 : h2 ∈ H) :
        ∃ Q : List V, Q.Nodup ∧ 1 ≤ Q.length ∧ (∀ x ∈ Q, x ∉ C) ∧ Q.IsChain G.Adj ∧
          (∀ hne : Q ≠ [], Q.head hne = h1 ∧ Q.getLast hne = h2) := by
      obtain ⟨hh1U, hr1⟩ := (Finset.mem_filter.mp hh1).2
      obtain ⟨hh2U, hr2⟩ := (Finset.mem_filter.mp hh2).2
      obtain ⟨Q, hQnd, hQ1, hQU, hQch, hQend⟩ :=
        exists_simple_path_in_induce G U hh1U hh2U (hr1.symm.trans hr2)
      exact ⟨Q, hQnd, hQ1, fun x hx hxC =>
        (Finset.mem_sdiff.mp (hQU x hx)).2 (List.mem_toFinset.mpr hxC), hQch, hQend⟩
    let X : Finset (Fin C.length) :=
      Finset.univ.filter fun i => ∃ h ∈ H, G.Adj (C[i.val]'i.isLt) h
    have hno_consec (i : Fin C.length) (hi : i ∈ X) :
        ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ ∉ X := fun hi1 => by
      obtain ⟨h1, hh1, hadj1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨h2, hh2, hadj2⟩ := (Finset.mem_filter.mp hi1).2
      obtain ⟨Q, hQnd, hQ1, hQdisj, hQch, hQend⟩ := hHpath h1 hh1 h2 hh2
      have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨C', hC', hC'len⟩ := exists_longer_cycle_of_consec_attach hC hQnd hQ1 hQdisj hQch
        hQne (hQend hQne).1 (hQend hQne).2 hadj1 hadj2
      have := hCmax C' hC'
      omega
    have hX_le : k ≤ X.card := card_attachments_ge_of_isVertexConnected hconn hC hh0H hHdisj
      hHclosed X (fun i => by simp [X]) hno_consec
    let succC : Fin C.length → V :=
      fun i => C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hsuccC_inj : Function.Injective succC := fun a b hab =>
      Fin.ext ((Nat.ModEq.add_right_cancel' 1 (hCnd.getElem_inj_iff.mp hab)).eq_of_lt_of_lt
        a.isLt b.isLt)
    let I : Finset V := insert h0 (X.image succC)
    have hh0_not_img : h0 ∉ X.image succC := fun hmem => by
      obtain ⟨_, _, hjEq⟩ := Finset.mem_image.mp hmem
      exact hHdisj h0 hh0H (hjEq ▸ List.getElem_mem _)
    have hIcard : I.card = X.card + 1 := by
      rw [Finset.card_insert_of_notMem hh0_not_img, Finset.card_image_of_injective X hsuccC_inj]
    have hIindep : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
        at hx hy
      rcases hx with hx0 | ⟨i, hiX, rfl⟩ <;> rcases hy with hy0 | ⟨j, hjX, rfl⟩
      · exact hxy (hx0.trans hy0.symm)
      · exact hno_consec j hjX (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h0, hh0H, (hx0 ▸ hadj).symm⟩)
      · exact hno_consec i hiX (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h0, hh0H, hy0 ▸ hadj⟩)
      · have hij : i ≠ j := fun h => hxy (h ▸ rfl)
        obtain ⟨h1, hh1, hadj1⟩ := (Finset.mem_filter.mp hiX).2
        obtain ⟨h2, hh2, hadj2⟩ := (Finset.mem_filter.mp hjX).2
        obtain ⟨Q, hQnd, hQ1, hQdisj, hQch, hQend⟩ := hHpath h1 hh1 h2 hh2
        have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨C', hC', hC'len⟩ := exists_longer_cycle_of_succ_adj hC hQnd hQ1 hQdisj hQch hij
          (fun h => hno_consec i hiX (h ▸ hjX)) (fun h => hno_consec j hjX (h ▸ hiX))
          hQne (hQend hQne).1 (hQend hQne).2 hadj1 hadj2 hadj
        have := hCmax C' hC'
        omega
    have := hind I hIindep
    omega

/-- Apex-cone extension of `G` obtained by joining a universal vertex `none` to all of `V`. -/
private def coneGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some _ => trivial
    | some _ =>
      cases y with
      | none => trivial
      | some _ => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some v => exact G.loopless.irrefl v h⟩

/-- **Chvátal–Erdős Hamiltonian path theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) and
every independent set has size at most `k + 1`, then `G` has a Hamiltonian path. -/
theorem chvatal_erdos_hasHamiltonianPath [Fintype V]
    (G : SimpleGraph V) {k : ℕ}
    (hconn : IsVertexConnected G k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k + 1) :
    HasHamiltonianPath G := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨v0⟩ := hneV
    exact ⟨[v0], List.cons_ne_nil v0 [], List.nodup_singleton v0, by rw [List.length_singleton, h1],
      List.isChain_singleton v0⟩
  have h2 : 2 ≤ Fintype.card V := by
    have := Fintype.card_pos_iff.mpr hneV
    omega
  have hcardCone : 3 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]
    omega
  have hcard_some (S : Finset (Option V)) :
      (Finset.univ.filter fun v : V => some v ∈ S).card = (S.erase none).card := by
    rw [show S.erase none = (Finset.univ.filter fun v : V => some v ∈ S).image some by
        ext x
        cases x <;> simp,
      Finset.card_image_of_injective _ (Option.some_injective V)]
  have hconnCone : IsVertexConnected (coneGraph G) (k + 1) := by
    rw [isVertexConnected_iff_finset]
    refine ⟨by
      rw [Fintype.card_option]
      have := hconnF.left
      omega, fun S hS => ?_⟩
    by_cases hnone : (none : Option V) ∈ S
    · let S' : Finset V := Finset.univ.filter fun v : V => some v ∈ S
      have hS'card : S'.card + 1 = S.card := by
        rw [hcard_some S, Finset.card_erase_add_one hnone]
      have hGconn := hconnF.right S' (by omega)
      let fHom : G.induce ((Finset.univ \ S' : Finset V) : Set V) →g
          (coneGraph G).induce ((Finset.univ \ S : Finset (Option V)) : Set (Option V)) :=
        { toFun := fun x => ⟨some x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs =>
            (Finset.mem_sdiff.mp x.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩⟩
          map_rel' := id }
      refine { preconnected := fun a b => ?_, nonempty := ⟨fHom hGconn.nonempty.some⟩ }
      rcases ha' : a.val with _ | u
      · exact False.elim ((Finset.mem_sdiff.mp a.property).2 (ha' ▸ hnone))
      rcases hb' : b.val with _ | v
      · exact False.elim ((Finset.mem_sdiff.mp b.property).2 (hb' ▸ hnone))
      have hu : u ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_sdiff.mp a.property).2 (ha' ▸ (Finset.mem_filter.mp h).2)⟩
      have hv : v ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_sdiff.mp b.property).2 (hb' ▸ (Finset.mem_filter.mp h).2)⟩
      obtain ⟨w⟩ := hGconn ⟨u, hu⟩ ⟨v, hv⟩
      simpa only [show fHom ⟨u, hu⟩ = a from Subtype.ext ha'.symm,
        show fHom ⟨v, hv⟩ = b from Subtype.ext hb'.symm] using (w.map fHom).reachable
    · let root : {x : Option V // x ∈ (Finset.univ \ S : Finset (Option V))} :=
        ⟨none, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone⟩⟩
      have hreach_root (x : {x : Option V // x ∈ (Finset.univ \ S : Finset (Option V))}) :
          ((coneGraph G).induce ((Finset.univ \ S : Finset (Option V)) : Set (Option V))).Reachable
            root x := by
        rcases hx : x.val with _ | v
        · exact (Subtype.ext hx.symm : root = x) ▸ .refl _
        · exact SimpleGraph.Adj.reachable (show (coneGraph G).Adj none x.val by
            rw [hx]
            trivial)
      refine { preconnected := fun a b => (hreach_root a).symm.trans (hreach_root b),
               nonempty := ⟨root⟩ }
  have hindCone : ∀ I : Finset (Option V), (coneGraph G).IsIndepSet (I : Set (Option V)) →
      I.card ≤ k + 1 := by
    intro I hI
    by_cases hnone : (none : Option V) ∈ I
    · have hsub : I ⊆ {none} := fun x hx => Finset.mem_singleton.mpr (by_contra fun hne => by
        rcases hx' : x with _ | v
        · exact hne hx'
        · exact hI (Finset.mem_coe.mpr hnone) (Finset.mem_coe.mpr hx) (Ne.symm hne) (by
            rw [hx']
            trivial))
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    · let I' : Finset V := Finset.univ.filter fun v : V => some v ∈ I
      have hcardEq : I.card = I'.card := by
        rw [hcard_some I, Finset.erase_eq_of_notMem hnone]
      rw [hcardEq]
      refine hind I' fun u hu v hv huv hadj => ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact hI (Finset.mem_coe.mpr hu.2) (Finset.mem_coe.mpr hv.2)
        (fun h => huv (Option.some.inj h)) hadj
  -- Open the Hamiltonian cycle of `coneGraph G` at `none`.
  have hHam := chvatal_erdos_isHamiltonian (coneGraph G) hcardCone hconnCone hindCone
  rw [isHamiltonian_iff_exists_cycEquiv (coneGraph G) hcardCone] at hHam
  let N := Fintype.card (Option V)
  have hNeq : N = Fintype.card V + 1 := Fintype.card_option
  obtain ⟨f, hf⟩ := hHam
  let r := f.symm none
  have hne_none (j : Fin (Fintype.card V)) :
      f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩ ≠ none := fun heq => by
    have hv := congrArg Fin.val (f.injective (heq.trans (f.apply_symm_apply none).symm))
    dsimp only at hv
    have hmod : r.val + (j.val + 1) ≡ r.val + 0 [MOD N] := by
      rw [Nat.ModEq, show r.val + (j.val + 1) = r.val + 1 + j.val by omega, hv, Nat.add_zero,
        Nat.mod_eq_of_lt r.isLt]
    have h0 := (hmod.add_left_cancel' r.val).eq_of_lt_of_lt (by omega) (by omega)
    omega
  let pathElem (j : Fin (Fintype.card V)) : V :=
    Option.get (f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩)
      (Option.isSome_iff_ne_none.mpr (hne_none j))
  let l : List V := (List.finRange (Fintype.card V)).map pathElem
  refine ⟨l, List.ne_nil_of_length_pos (by
    simp only [l, List.length_map, List.length_finRange]
    omega), ?_, by simp [l], ?_⟩
  · refine (List.nodup_finRange _).map fun a b hab => ?_
    have hsome : f ⟨(r.val + 1 + a.val) % N, Nat.mod_lt _ (by omega)⟩ =
        f ⟨(r.val + 1 + b.val) % N, Nat.mod_lt _ (by omega)⟩ := by
      rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hne_none a)),
        ← Option.some_get (Option.isSome_iff_ne_none.mpr (hne_none b))]
      exact congrArg some hab
    have hidx := congrArg Fin.val (f.injective hsome)
    exact Fin.ext ((Nat.ModEq.add_left_cancel' (r.val + 1) hidx).eq_of_lt_of_lt
      (by omega) (by omega))
  · refine List.isChain_iff_getElem.mpr fun i hi => ?_
    simp only [l, List.length_map, List.length_finRange] at hi
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hadj := hf ⟨(r.val + 1 + i) % N, Nat.mod_lt _ (by omega)⟩
    have hstep : (⟨((r.val + 1 + i) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        ⟨(r.val + 1 + (i + 1)) % N, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, Nat.add_assoc])
    rw [hstep, ← Option.some_get (Option.isSome_iff_ne_none.mpr (hne_none ⟨i, by omega⟩)),
      ← Option.some_get (Option.isSome_iff_ne_none.mpr (hne_none ⟨i + 1, hi⟩))] at hadj
    exact hadj

end ChvatalErdos

end Cslib.Combinatorics.HamiltonianAndGallai
