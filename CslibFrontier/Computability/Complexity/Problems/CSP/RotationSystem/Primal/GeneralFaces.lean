/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.Recognition
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Points
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerContraction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceRestriction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ParallelFace
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.ContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus

/-!
# Scope faces in an arbitrary polygonal drawing

Each constraint is represented by its cyclic walk in the face permutation. Distinct
occurrences use distinct oriented darts, so the two sides of an edge can lie on separate
designated faces, or on one face that walks the edge twice. Auxiliary vertices and edges
are allowed. A nullary constraint contributes no dart and needs no face.

The normalization copies each designated dart onto a separate edge, then discards all
auxiliary edges and transports the resulting rotation to the occurrence-indexed scope
graph. The scope graph can also be connected on exactly the occurring variables by
adding bridges at undesignated corners. These are original polygonal constructions.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL
open Graph.RotationSystem

attribute [local irreducible] Graph.RotationSystem.NumericalGenusZero

variable {Rel V : Type} [DecidableEq V]

/-- An indexed facial representation of the nonempty scopes of a CSP.
Variable names may be relabeled injectively on the occurring variables. -/
structure ScopeFaceWalks (F : CSP Rel V) {G : Graph} (r : Graph.RotationSystem G) where
  /-- The forward boundary dart at each actual argument position. -/
  darts : F.Occurrence ↪ Graph.Dart G
  /-- Argument positions representing the same variable have the same boundary vertex. -/
  vertex_eq_iff : ∀ o p, (darts o).vertex = (darts p).vertex ↔ o.var = p.var
  /-- Each constraint's designated boundary follows its cyclic scope. -/
  successor : ∀ o, r.faceNext (darts o) = darts (argumentPermutation F o)

omit [DecidableEq V] in
/-- The designated scope walks assign distinct faces to distinct positive-arity rows.
The face is the orbit of the dart at the row's first argument. -/
def ScopeFaceWalks.faceEmbedding {F : CSP Rel V} {G : Graph} {r : Graph.RotationSystem G}
    (walks : ScopeFaceWalks F r) : PositiveConstraint F ↪ r.Face where
  toFun i := Quotient.mk _ (walks.darts ⟨i.val, ⟨0, i.property⟩⟩)
  inj' := by
    intro i j h
    let o : F.Occurrence := ⟨i.val, ⟨0, i.property⟩⟩
    let p : F.Occurrence := ⟨j.val, ⟨0, j.property⟩⟩
    have hface : r.faceNext.SameCycle (walks.darts o) (walks.darts p) := Quotient.exact h
    obtain ⟨n, hn⟩ := hface.exists_nat_pow_eq
    have hs : Function.Semiconj walks.darts (argumentPermutation F) r.faceNext :=
      fun a => (walks.successor a).symm
    have hp := (hs.iterate_right n) o
    rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, hn] at hp
    exact Subtype.ext ((sameCycle_argumentPermutation o p).mp
      ⟨(n : ℤ), by rw [zpow_natCast]; exact walks.darts.injective hp⟩)

omit [DecidableEq V] in
/-- Every argument occurrence represents the face assigned to its own constraint row. -/
theorem ScopeFaceWalks.faceEmbedding_eq_of_occurrence {F : CSP Rel V} {G : Graph}
    {r : G.RotationSystem} (walks : ScopeFaceWalks F r) (o : F.Occurrence) :
    walks.faceEmbedding ⟨o.constraint, Nat.zero_lt_of_lt o.pos.isLt⟩ =
      Quotient.mk _ (walks.darts o) := by
  let first : F.Occurrence := ⟨o.constraint, ⟨0, Nat.zero_lt_of_lt o.pos.isLt⟩⟩
  have same := (sameCycle_argumentPermutation first o).mpr rfl
  change (Quotient.mk _ (walks.darts first) : r.Face) = Quotient.mk _ (walks.darts o)
  exact Quotient.sound (same.map_of_semiconj fun a => (walks.successor a).symm)

/-- A genus-zero facial representation induces an ordered genus-zero incidence rotation.
This allows shared and auxiliary edges in the facial representation. -/
theorem ScopeFaceWalks.exists_ordered_incidence_rotation {F : CSP Rel V} {G : Graph}
    {r : Graph.RotationSystem G} (walks : ScopeFaceWalks F r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero) :
    ∃ q : Graph.RotationSystem (incidenceGraph F),
      q.NumericalGenusZero ∧ RespectsArgumentOrder q := by
  let index := polygonEdgeEquiv F
  obtain ⟨H, s, lift, _, hlen, hH, hs, hvert, hnext, hindex⟩ :=
    r.exists_copy_faceDarts hG hr (index.symm.toEmbedding.trans walks.darts)
  let chosen (i : Fin (polygonGraph F).edges.length) := lift (walks.darts (index.symm i))
  obtain ⟨t, ht, hstep⟩ := s.exists_restrict_to_oriented_suffix hH hs chosen hlen hindex
  let e : Graph.Dart (polygonGraph F) ≃ Graph.Dart (orientedEdgeGraph chosen) :=
    (finCongr (show (polygonGraph F).edges.length = (orientedEdgeGraph chosen).edges.length by
      simp [orientedEdgeGraph])).prodCongr (Equiv.refl Bool)
  have heDart (o : F.Occurrence) (b : Bool) :
      e (polygonDart o b) = orientedEdgeDart chosen (index o) b := rfl
  have hchosen (o : F.Occurrence) :
      s.faceNext (chosen (index o)) = chosen (index (argumentPermutation F o)) := by
    simpa only [chosen, Equiv.symm_apply_apply, walks.successor] using hnext (walks.darts o)
  have hVertex (o : F.Occurrence) : (chosen (index o)).vertex = (walks.darts o).vertex := by
    simpa only [chosen, Equiv.symm_apply_apply] using hvert (walks.darts o)
  have hReverse (o : F.Occurrence) :
      (chosen (index o)).reverse.vertex = (walks.darts (argumentPermutation F o)).vertex := by
    calc
      _ = (s.faceNext (chosen (index o))).vertex :=
        (s.mirror.vertex_rotate (chosen (index o)).reverse).symm
      _ = _ := (congrArg Graph.Dart.vertex (hchosen o)).trans (hVertex _)
  let endpoint (o : F.Occurrence) (b : Bool) := if b then argumentPermutation F o else o
  have hOrient (o : F.Occurrence) (b : Bool) :
      (e (polygonDart o b)).vertex = (walks.darts (endpoint o b)).vertex := by
    rw [heDart, vertex_orientedEdgeDart]
    cases b
    · exact hVertex o
    · exact hReverse o
  have hPolygon (o : F.Occurrence) (b : Bool) :
      (polygonDart o b).vertex = F.distinctVars.idxOf (endpoint o b).var := by
    cases b <;> exact vertex_polygonDart o _
  have hf (a b : Graph.Dart (polygonGraph F)) :
      (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    obtain ⟨⟨o, tag⟩, rfl⟩ := (polygonDartEquiv F).surjective a
    obtain ⟨⟨p, bit⟩, rfl⟩ := (polygonDartEquiv F).surjective b
    simp only [polygonDartEquiv_apply, hOrient, hPolygon, walks.vertex_eq_iff]
    exact (List.idxOf_inj (CSP.mem_distinctVars.mpr (endpoint o tag).var_mem)).symm
  have hInv (a b : Graph.Dart (orientedEdgeGraph chosen)) : (e.symm a).vertex = (e.symm b).vertex ↔
      a.vertex = b.vertex := by
    simpa only [Equiv.apply_symm_apply] using (hf (e.symm a) (e.symm b)).symm
  have hrev (a : Graph.Dart (orientedEdgeGraph chosen)) :
      e.symm a.reverse = (e.symm a).reverse := rfl
  have ht' := t.numericalGenusZero_transport e.symm hInv hrev
    (orientedEdgeGraph_endpoints_declared chosen hH) polygon_endpoints_declared ht
  have horder (o : F.Occurrence) : (t.transport e.symm hInv).faceNext (polygonDart o false) =
      polygonDart (argumentPermutation F o) false := by
    have h := t.faceNext_transport e.symm hInv hrev (e (polygonDart o false))
    rw [Equiv.symm_apply_apply] at h
    rw [← h, heDart, hstep _ _ (hchosen o), ← heDart, Equiv.symm_apply_apply]
  obtain ⟨q, hq, heq⟩ := (exists_ordered_rotation_polygon_iff (t.transport e.symm hInv)).mpr horder
  exact ⟨q, (numericalGenusZero_polygon_iff q hq).mp (heq.symm ▸ ht'), hq⟩

private def ScopeFaceWalks.ofPolygon {F : CSP Rel V} {r : Graph.RotationSystem (polygonGraph F)}
    (horder : ∀ o : F.Occurrence, r.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation F o) false) : ScopeFaceWalks F r :=
  have hinj : Function.Injective (fun o : F.Occurrence => polygonDart o false) := fun o p h =>
    congrArg Prod.fst (show (o, false) = (p, false) from polygonDart_injective h)
  ⟨⟨fun o => polygonDart o false, hinj⟩,
    fun o p => by
      simp only [Function.Embedding.coeFn_mk, vertex_polygonDart, Bool.false_eq_true, ite_false]
      exact List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem),
    horder⟩

open Graph.RotationCertificate in
omit [DecidableEq V] in
private theorem ScopeFaceWalks.exists_connected {F : CSP Rel V} (root n : ℕ) {G : Graph}
    (r : Graph.RotationSystem G) (walks : ScopeFaceWalks F r)
    (hroot : root ∈ G.vertices)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (hfree : ∀ v ∈ G.vertices, ∃ d : Graph.Dart G, d.vertex = v ∧ ∀ o, d ≠ walks.darts o)
    (hsize : G.vertices.toFinset.card - (G.componentVertexSet root).card = n) :
    ∃ (H : Graph) (s : Graph.RotationSystem H), H.vertices = G.vertices ∧ H.induced.Connected ∧
      (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧
      s.NumericalGenusZero ∧ Nonempty (ScopeFaceWalks F s) := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hall : ∀ v ∈ G.vertices, SameComponent G root v
  · exact ⟨G, r, rfl,
      { preconnected := fun a b => ((hall a.val a.property).symm.trans (hall b.val b.property)).2.2
        nonempty := ⟨⟨root, hroot⟩⟩ }, hG, hr, ⟨walks⟩⟩
  push Not at hall
  obtain ⟨v, hv, hunreachable⟩ := hall
  obtain ⟨h, hh, hnot⟩ := hfree root hroot
  obtain ⟨k, hk, knot⟩ := hfree v hv
  let K := cornerGraph h k
  have hvertices : K.vertices = G.vertices := rfl
  let lift : Graph.Dart G ↪ Graph.Dart K :=
    ⟨oldCornerDart h k, fun _ _ he =>
      Option.some.inj (Option.some.inj ((cornerDartEquiv h k).symm.injective he))⟩
  have hvert (d : Graph.Dart G) : (lift d).vertex = d.vertex := vertex_oldCornerDart h k d
  let s := r.insertEdge h k
  let next : ScopeFaceWalks F s :=
    { darts := walks.darts.trans lift
      vertex_eq_iff := fun x y => by
        change (lift (walks.darts x)).vertex = (lift (walks.darts y)).vertex ↔ x.var = y.var
        rw [hvert, hvert, walks.vertex_eq_iff]
      successor := fun o => by
        change s.faceNext (lift (walks.darts o)) = lift (walks.darts (argumentPermutation F o))
        have hsuccessor := walks.successor o
        exact (faceNext_insertEdge_old r h k (walks.darts o)
          (by rw [hsuccessor]; exact (hnot _).symm)
          (by rw [hsuccessor]; exact (knot _).symm)).trans (congrArg lift hsuccessor) }
  have hK := cornerGraph_endpoints_declared h k hG
  have hsep : ¬ SameComponent G k.vertex h.vertex := fun he =>
    hunreachable (by simpa only [hh, hk] using he.symm)
  have hne : h.vertex ≠ k.vertex := by
    intro he
    exact hsep (by rw [← he]; exact SameComponent.refl (vertex_mem hG h))
  have hgen : (r.insertEdge h k).NumericalGenusZero := by
    apply ((r.insertEdge h k).numericalGenusZero_contractLastEdge_iff hne hK).mp
    rw [contractLastEdge_insertEdge]
    exact r.numericalGenusZero_mergeVertices_of_not_sameComponent hG hr k h hne.symm hsep
  have hfree' (x : ℕ) (hx : x ∈ K.vertices) :
      ∃ d : Graph.Dart K, d.vertex = x ∧ ∀ o, d ≠ next.darts o := by
    obtain ⟨d, hd, hneq⟩ := hfree x (hvertices ▸ hx)
    exact ⟨lift d, (hvert d).trans hd, fun o he => hneq o (lift.injective he)⟩
  have hsubset : G.componentVertexSet root ⊆ K.componentVertexSet root := by
    intro x hx
    simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset] at hx ⊢
    exact ⟨hvertices.symm ▸ hx.1, sameComponent_cornerGraph_of_old h k hx.2⟩
  have hstrict : (G.componentVertexSet root).card < (K.componentVertexSet root).card := by
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsubset).mpr ⟨v, ?_, ?_⟩)
    · simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset]
      refine ⟨hvertices.symm ▸ hv, ?_⟩
      have hreach := sameComponent_reverse hK (newCornerDart h k false)
      change SameComponent K (newCornerDart h k false).vertex
        (newCornerDart h k true).vertex at hreach
      simpa only [vertex_newCornerDart, Bool.false_eq_true, ite_false, ↓reduceIte, hh, hk]
        using hreach
    · simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset,
        hv, true_and]
      exact hunreachable
  have hle : (K.componentVertexSet root).card ≤ G.vertices.toFinset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hsmaller : K.vertices.toFinset.card - (K.componentVertexSet root).card < n := by
    rw [hvertices]
    omega
  obtain ⟨H, t, hverts, hconn, hdecl, hz, hw⟩ :=
    ih _ hsmaller s next (hvertices.symm ▸ hroot) hK hgen hfree' rfl
  exact ⟨H, t, hverts.trans hvertices, hconn, hdecl, hz, hw⟩

open Graph.RotationCertificate in
omit [DecidableEq V] in
private theorem ScopeFaceWalks.exists_with_extra_vertices {F : CSP Rel V} {G : Graph}
    {r : Graph.RotationSystem G} (walks : ScopeFaceWalks F r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (hfree : ∀ v ∈ G.vertices, ∃ d : Graph.Dart G, d.vertex = v ∧ ∀ o, d ≠ walks.darts o)
    (a : Graph.Dart G) (ha : ∀ o, a ≠ walks.darts o) (m : ℕ) (hm : 0 < m) :
    ∃ (H : Graph) (s : Graph.RotationSystem H) (next : ScopeFaceWalks F s),
      H.vertices.toFinset.card = G.vertices.toFinset.card + m ∧
      s.NumericalGenusZero ∧ (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧
      (∀ v ∈ H.vertices, ∃ d : Graph.Dart H, d.vertex = v ∧ ∀ o, d ≠ next.darts o) := by
  classical
  let S := starGraph m
  let b := starDartEquiv m (⟨0, hm⟩, true)
  let e := Graph.disjointDartEquiv G S
  let h := e (.inl a)
  let k := e (.inr b)
  let u := r.disjointUnion (starRotation m)
  have hk : k.vertex = 2 * m + 1 :=
    (Graph.vertex_disjointDartEquiv_inr _ _ _).trans (by simp [b])
  have hh : h.vertex = 2 * a.vertex := Graph.vertex_disjointDartEquiv_inl _ _ _
  have hne : h.vertex ≠ k.vertex := by omega
  have hS := starGraph_endpoints_declared m
  have hUnion := Graph.endpoints_declared_disjointUnion G S hG hS
  have hsep : ¬SameComponent (G.disjointUnion S) h.vertex k.vertex :=
    (sameComponent_disjointUnion_iff hG hS (.inl a) (.inr b)).mp
  let H := mergeGraph h k
  let s := u.mergeVertices h k hne
  let f := mergeDartEquiv h k
  let left : Graph.Dart G ↪ Graph.Dart H := (Function.Embedding.inl.trans e.toEmbedding).trans
    f.toEmbedding
  have leftVertex (d : Graph.Dart G) : (left d).vertex = 2 * d.vertex := by
    change (f (e (.inl d))).vertex = _
    rw [vertex_mergeDartEquiv, hk, show (e (.inl d)).vertex = 2 * d.vertex from
      Graph.vertex_disjointDartEquiv_inl _ _ _, Function.update_of_ne (by omega), id_eq]
  have rightVertex (d : Graph.Dart S) :
      (f (e (.inr d))).vertex = Function.update id (2 * m + 1) h.vertex (2 * d.vertex + 1) := by
    rw [vertex_mergeDartEquiv, hk, Graph.vertex_disjointDartEquiv_inr]
  let next : ScopeFaceWalks F s :=
    { darts := walks.darts.trans left
      vertex_eq_iff := fun o p => by
        change (left (walks.darts o)).vertex = (left (walks.darts p)).vertex ↔ _
        rw [leftVertex, leftVertex, ← walks.vertex_eq_iff]
        omega
      successor := fun o => by
        change s.faceNext (f (e (.inl (walks.darts o)))) = _
        rw [faceNext_mergeVertices, Equiv.Perm.mul_apply, faceNext_disjointUnion]
        simp only [Sum.map_inl, walks.successor]
        change f (Equiv.swap h k (e (.inl (walks.darts (argumentPermutation F o))))) = _
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun he => ha _ (Sum.inl.inj (e.injective he)).symm)
          (fun he => by cases e.injective he)]
        rfl }
  have hz :=
    (r.disjointUnion (starRotation m)).numericalGenusZero_mergeVertices_of_not_sameComponent
      hUnion (r.numericalGenusZero_disjointUnion _ hG hS hr (numericalGenusZero_starRotation m))
      h k hne hsep
  let even : ℕ ↪ ℕ := ⟨fun v => 2 * v, mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)⟩
  let odd : ℕ ↪ ℕ := ⟨fun v => 2 * v + 1, fun _ _ he => even.injective (Nat.add_right_cancel he)⟩
  have memH (v : ℕ) : v ∈ H.vertices ↔
      (∃ x ∈ G.vertices, 2 * x = v) ∨ ∃ i < m, 2 * i + 1 = v := by
    change v ∈ (((G.vertices.map fun v => 2 * v) ++
      (List.range (m + 1)).map fun v => 2 * v + 1).map
        (Function.update id k.vertex h.vertex)) ↔ _
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp_apply, List.mem_range, hk]
    have old (x : ℕ) : Function.update id (2 * m + 1) h.vertex (2 * x) = 2 * x :=
      Function.update_of_ne (by omega) _ _
    simp only [old]
    constructor
    · rintro (hv | ⟨i, hi, rfl⟩)
      · exact .inl hv
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · rw [Function.update_self, hh]
          exact .inl ⟨a.vertex, vertex_mem hG a, rfl⟩
        · rw [Function.update_of_ne (by omega), id_eq]
          exact .inr ⟨i, hlt, rfl⟩
    · rintro (hv | ⟨i, hi, rfl⟩)
      · exact .inl hv
      · exact .inr ⟨i, Nat.lt_succ_of_lt hi, Function.update_of_ne (by omega) _ _⟩
  have hcard : H.vertices.toFinset.card = G.vertices.toFinset.card + m := by
    have hset : H.vertices.toFinset =
        G.vertices.toFinset.map even ∪ (Finset.range m).map odd := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_map, Finset.mem_range, memH]
      rfl
    rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_range]
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map]
    rintro v ⟨x, _, rfl⟩ ⟨i, _, hi⟩
    change 2 * i + 1 = 2 * x at hi
    omega
  refine ⟨H, s, next, hcard, hz, mergeGraph_endpoints_declared h k hUnion, ?_⟩
  intro v hv
  rcases (memH v).mp hv with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨d, hd, hn⟩ := hfree x hx
    exact ⟨left d, (leftVertex d).trans (congrArg (2 * ·) hd),
      fun o he => hn o (left.injective he)⟩
  · let d := starDartEquiv m (⟨i, hi⟩, false)
    refine ⟨f (e (.inr d)), ?_, fun o he => ?_⟩
    · rw [rightVertex, show d.vertex = i by simp [d], Function.update_of_ne (by omega), id_eq]
    · have he' : (Sum.inr d : Graph.Dart G ⊕ Graph.Dart S) = .inl (walks.darts o) :=
        e.injective (f.injective he)
      cases he'

/-- A polygonal drawing of a listed graph realizes the nonempty scopes as designated face
walks. The face permutation is read from the drawing itself. -/
@[expose] def AdmitsScopeFaceDrawing (F : CSP Rel V) : Prop :=
  ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation)

omit [DecidableEq V] in
/-- Keeping a sublist of constraint rows preserves their designated scope-face walks.
Every retained row keeps its complete cyclic argument order. This lets the
distinct-row reduction erase duplicate constraints after it checks input planarity. -/
theorem AdmitsScopeFaceDrawing.of_sublist {A F : CSP Rel V} (h : AdmitsScopeFaceDrawing F)
    (hsub : A.Sublist F) : AdmitsScopeFaceDrawing A := by
  obtain ⟨G, D, hD, hG, ⟨walks⟩⟩ := h
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have hscope (i : Fin A.length) : A[i.val].scope = F[(f i).val].scope :=
    congrArg Constraint.scope (hf i)
  let lift : A.Occurrence ↪ F.Occurrence :=
    ⟨fun o => ⟨f o.constraint, Fin.cast (congrArg List.length (hscope o.constraint)) o.pos⟩, by
      rintro ⟨i, a⟩ ⟨j, b⟩ he
      obtain rfl : i = j := f.injective (congrArg CSP.Occurrence.constraint he)
      exact congrArg (CSP.Occurrence.mk i)
        (Fin.ext (congrArg (fun o : F.Occurrence => o.pos.val) he))⟩
  have hvar (o : A.Occurrence) : (lift o).var = o.var := by
    have get_cast {xs ys : List V} (he : xs = ys) (i : Fin xs.length) :
        ys.get (Fin.cast (congrArg List.length he) i) = xs.get i := by
      subst ys
      rfl
    exact get_cast (hscope o.constraint) o.pos
  have hsucc (o : A.Occurrence) :
      argumentPermutation F (lift o) = lift (argumentPermutation A o) := by
    let e := congrArg List.length (hscope o.constraint)
    change (⟨f o.constraint, finRotate _ (Fin.cast e o.pos)⟩ : F.Occurrence) =
      ⟨f o.constraint, Fin.cast e (finRotate _ o.pos)⟩
    apply congrArg (CSP.Occurrence.mk (f o.constraint))
    apply Fin.ext
    simp only [val_finRotate, Fin.val_cast, e]
  refine ⟨G, D, hD, hG, ⟨⟨lift.trans walks.darts, ?_, ?_⟩⟩⟩
  · intro o p
    change (walks.darts (lift o)).vertex = (walks.darts (lift p)).vertex ↔ _
    rw [walks.vertex_eq_iff, hvar, hvar]
  · intro o
    change hD.rotation.faceNext (walks.darts (lift o)) =
      walks.darts (lift (argumentPermutation A o))
    rw [walks.successor, hsucc]

/-- The arbitrary polygonal facial representation and the ordered incidence rotation
represent the same inputs. -/
theorem admitsScopeFaceDrawing_iff_ordered_incidence (F : CSP Rel V) :
    AdmitsScopeFaceDrawing F ↔
    ∃ r : Graph.RotationSystem (incidenceGraph F),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  constructor
  · rintro ⟨G, D, hD, hG, ⟨walks⟩⟩
    exact walks.exists_ordered_incidence_rotation hG
      (hD.numericalGenusZero hG hD.realizes_rotation)
  · intro hr
    obtain ⟨D, hD, horder⟩ := (exists_polygonal_scope_faces_iff F).mpr hr
    exact ⟨polygonGraph F, D, hD, polygon_endpoints_declared, ⟨ScopeFaceWalks.ofPolygon horder⟩⟩

private theorem AdmitsScopeFaceDrawing.exists_polygon_with_free_corners {F : CSP Rel V}
    (h : AdmitsScopeFaceDrawing F) :
    ∃ (r : Graph.RotationSystem (polygonGraph F)) (walks : ScopeFaceWalks F r),
      r.NumericalGenusZero ∧ ∀ v ∈ (polygonGraph F).vertices,
        ∃ d : Graph.Dart (polygonGraph F), d.vertex = v ∧ ∀ o, d ≠ walks.darts o := by
  obtain ⟨D, hD, horder⟩ := (exists_polygonal_scope_faces_iff F).mpr
    ((admitsScopeFaceDrawing_iff_ordered_incidence F).mp h)
  have hz := hD.numericalGenusZero polygon_endpoints_declared hD.realizes_rotation
  let walks := ScopeFaceWalks.ofPolygon horder
  have hfree (v : ℕ) (hv : v ∈ (polygonGraph F).vertices) :
      ∃ d : Graph.Dart (polygonGraph F), d.vertex = v ∧ ∀ o, d ≠ walks.darts o := by
    obtain ⟨o, ho⟩ := exists_occurrence_dense (F := F) v (List.mem_range.mp hv)
    refine ⟨polygonDart ((argumentPermutation F).symm o) true, ?_, ?_⟩
    · simp only [vertex_polygonDart, ↓reduceIte]
      change F.distinctVars.idxOf ((argumentPermutation F) ((argumentPermutation F).symm o)).var = v
      simpa only [Equiv.apply_symm_apply] using ho
    · intro p he
      exact Bool.noConfusion (congrArg Prod.snd he : true = false)
  exact ⟨_, walks, hz, hfree⟩

open Graph.RotationCertificate in
omit [DecidableEq V] in
private theorem ScopeFaceWalks.exists_connected_drawing {F : CSP Rel V} {G : Graph}
    {r : Graph.RotationSystem G} (walks : ScopeFaceWalks F r) {root : ℕ}
    (hroot : root ∈ G.vertices) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hr : r.NumericalGenusZero)
    (hfree : ∀ v ∈ G.vertices, ∃ d : Graph.Dart G, d.vertex = v ∧ ∀ o, d ≠ walks.darts o) :
    ∃ (H : Graph) (D : Graph.PolygonalDrawing H) (hD : D.IsEmbedding),
      H.vertices = G.vertices ∧ H.induced.Connected ∧
      (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation) := by
  obtain ⟨H, s, hverts, hconn, hH, hs, ⟨hw⟩⟩ :=
    walks.exists_connected root _ r hroot hG hr hfree rfl
  obtain ⟨E, hE, hR⟩ := s.exists_polygonalDrawing hH hs
  have he : s = hE.rotation :=
    ext_rotate (Equiv.ext (hR.rotate_eq hE.realizes_rotation))
  exact ⟨H, E, hE, hverts, hconn, hH, ⟨he ▸ hw⟩⟩

/-- With at least one occurring variable, a scope-face drawing has a connected witness
whose vertices are exactly the dense occurring variables. The designated walks retain
each indexed constraint's scope, including repeated variables. -/
private theorem AdmitsScopeFaceDrawing.exists_connected_on_distinctVars {F : CSP Rel V}
    (h : AdmitsScopeFaceDrawing F) (hvars : 0 < F.numVars) :
    ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
      G.vertices = List.range F.numVars ∧ G.induced.Connected ∧
      (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation) := by
  obtain ⟨_, walks, hz, hfree⟩ := h.exists_polygon_with_free_corners
  exact walks.exists_connected_drawing (List.mem_range.mpr hvars) polygon_endpoints_declared
    hz hfree

private theorem noOccurrence_of_numVars_eq_zero {F : CSP Rel V} (h : F.numVars = 0)
    (o : F.Occurrence) : False := by
  have hpos : 0 < F.numVars :=
    Finset.card_pos.mpr ⟨o.var, List.mem_toFinset.mpr o.var_mem⟩
  omega

private def ScopeFaceWalks.of_no_occurrences {F : CSP Rel V} {G : Graph}
    (r : Graph.RotationSystem G) (he : ∀ _ : F.Occurrence, False) : ScopeFaceWalks F r :=
  ⟨⟨fun o => (he o).elim, fun o => (he o).elim⟩, fun o => (he o).elim, fun o => (he o).elim⟩

/-- With no occurring variables, every scope is nullary and the empty drawing suffices.
This is a statement about the drawing alone. Satisfiability still checks every row. -/
private theorem admitsScopeFaceDrawing_of_numVars_eq_zero {F : CSP Rel V} (h : F.numVars = 0) :
    AdmitsScopeFaceDrawing F := by
  refine ⟨⟨[], []⟩, Graph.PolygonalDrawing.points [],
    Graph.PolygonalDrawing.points_isEmbedding [], ?_, ⟨ScopeFaceWalks.of_no_occurrences _
      (noOccurrence_of_numVars_eq_zero h)⟩⟩
  simp [Graph.incidenceVertices]

/-- A nonempty declared variable set can be larger than the set of occurring variables.
A connected scope-face drawing exists with precisely the declared number of vertices,
including when all declared variables are unused. The scope walks identify occurring
variables up to injective relabeling. -/
private theorem AdmitsScopeFaceDrawing.exists_connected_with_vertexCount {F : CSP Rel V}
    (h : AdmitsScopeFaceDrawing F) {n : ℕ} (hn : 0 < n) (hcount : F.numVars ≤ n) :
    ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
      G.vertices.toFinset.card = n ∧ G.induced.Connected ∧
      (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation) := by
  obtain hzero | hpos := Nat.eq_zero_or_pos F.numVars
  · let m := n - 1
    have hG := starGraph_endpoints_declared m
    obtain ⟨D, hD, _⟩ := (starRotation m).exists_polygonalDrawing hG
      (numericalGenusZero_starRotation m)
    have hc : (starGraph m).induced.Connected :=
      { preconnected := fun a b => (starGraph_connected m a.val a.property b.val b.property).2.2
        nonempty := ⟨⟨0, List.mem_range.mpr (Nat.zero_lt_succ m)⟩⟩ }
    refine ⟨_, D, hD, ?_, hc, hG, ⟨ScopeFaceWalks.of_no_occurrences _
      (noOccurrence_of_numVars_eq_zero hzero)⟩⟩
    simp only [starGraph, List.toFinset_range, Finset.card_range, m]
    omega
  · by_cases he : F.numVars = n
    · obtain ⟨G, D, hD, hv, hc, hG, hw⟩ := h.exists_connected_on_distinctVars hpos
      exact ⟨G, D, hD, by rw [hv, List.toFinset_range, Finset.card_range, he], hc, hG, hw⟩
    · obtain ⟨_, walks, hz, hfree⟩ := h.exists_polygon_with_free_corners
      obtain ⟨a, _, ha⟩ := hfree 0 (List.mem_range.mpr hpos)
      obtain ⟨H, _, next, hcard, hz', hH, hfree'⟩ := walks.exists_with_extra_vertices
        polygon_endpoints_declared hz hfree a ha (n - F.numVars) (by omega)
      change H.vertices.toFinset.card = (List.range F.numVars).toFinset.card + _ at hcard
      rw [List.toFinset_range, Finset.card_range, Nat.add_sub_of_le hcount] at hcard
      obtain ⟨root, hroot⟩ := Finset.card_pos.mp (hcard.symm ▸ hn)
      obtain ⟨G, D, hD, hv, hc, hG, hw⟩ := next.exists_connected_drawing
        (List.mem_toFinset.mp hroot) hH hz' hfree'
      exact ⟨G, D, hD, by rw [hv, hcard], hc, hG, hw⟩

open Graph.RotationCertificate in
omit [DecidableEq V] in
/-- A polygonal scope-face drawing can use exactly any finite declaration containing
the occurring variables. Its graph is preconnected, and an empty declaration uses the
empty graph. The naming bijection agrees with every argument's boundary vertex. -/
theorem AdmitsScopeFaceDrawing.exists_on_declaredVars {F : CSP Rel V}
    (h : AdmitsScopeFaceDrawing F) {declared : Finset V}
    (cover : ∀ v ∈ F.vars, v ∈ declared) :
    ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
      G.induced.Preconnected ∧ (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
      ∃ (names : declared ≃ G.vertices.toFinset) (walks : ScopeFaceWalks F hD.rotation),
        ∀ o, (names ⟨o.var, cover _ o.var_mem⟩).val = (walks.darts o).vertex := by
  classical
  by_cases hne : declared.Nonempty
  · have hcount : F.numVars ≤ declared.card :=
      Finset.card_le_card fun _ hv => cover _ (List.mem_toFinset.mp hv)
    obtain ⟨G, D, hD, hcard, hc, hG, ⟨walks⟩⟩ :=
      h.exists_connected_with_vertexCount (Finset.card_pos.mpr hne) hcount
    let vertices (o : F.Occurrence) := (walks.darts o).vertex
    have he (o : F.Occurrence) : CSP.reconstruct vertices 0 o.var = vertices o :=
      CSP.reconstruct_variable (fun p q hp => (walks.vertex_eq_iff p q).mpr hp) 0 o
    let occurs : Set declared := {v | v.val ∈ F.vars}
    let f (v : declared) := CSP.reconstruct vertices 0 v.val
    have hmap : occurs.MapsTo f G.vertices.toFinset := by
      intro v hv
      obtain ⟨o, ho⟩ := (CSP.exists_occurrence_iff v.val).mpr hv
      exact List.mem_toFinset.mpr (by simpa only [f, ← ho, he] using vertex_mem hG (walks.darts o))
    have hinj : occurs.InjOn f := by
      intro v hv w hw heq
      obtain ⟨o, ho⟩ := (CSP.exists_occurrence_iff v.val).mpr hv
      obtain ⟨p, hp⟩ := (CSP.exists_occurrence_iff w.val).mpr hw
      have hab : vertices o = vertices p := by simpa only [f, ← ho, ← hp, he] using heq
      exact Subtype.ext (ho.symm.trans (((walks.vertex_eq_iff _ _).mp hab).trans hp))
    have hcard' : Fintype.card declared = G.vertices.toFinset.card := by
      rw [Fintype.card_coe, hcard]
    obtain ⟨names, hn⟩ := hmap.exists_equiv_extend_of_card_eq hcard' hinj
    exact ⟨G, D, hD, hc.preconnected, hG, names, walks, fun o => (hn _ o.var_mem).trans (he o)⟩
  · let G : Graph := ⟨[], []⟩
    have hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by simp [G, Graph.incidenceVertices]
    have noVertex (v : ℕ) (hv : v ∈ G.vertices) : False := by simp [G] at hv
    have noOccurrence (o : F.Occurrence) : False := hne ⟨o.var, cover _ o.var_mem⟩
    let _ : IsEmpty (↑declared) := ⟨fun v => hne ⟨v.val, v.property⟩⟩
    let _ : IsEmpty (↑G.vertices.toFinset) :=
      ⟨fun v => noVertex v.val (List.mem_toFinset.mp v.property)⟩
    exact ⟨G, Graph.PolygonalDrawing.points [], Graph.PolygonalDrawing.points_isEmbedding [],
      fun v _ => (noVertex _ v.property).elim, hG, Equiv.equivOfIsEmpty _ _,
      ScopeFaceWalks.of_no_occurrences _ noOccurrence, fun o => (noOccurrence o).elim⟩

/-- Scope-face planarity can use a connected drawing on exactly the occurring variables.
If every scope is nullary, the empty drawing suffices under the convention that nullary
rows require no designated face. -/
theorem admitsScopeFaceDrawing_iff_connected_or_noVars (F : CSP Rel V) :
    AdmitsScopeFaceDrawing F ↔ F.numVars = 0 ∨
      ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
        G.vertices = List.range F.numVars ∧ G.induced.Connected ∧
        (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ Nonempty (ScopeFaceWalks F hD.rotation) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos F.numVars with hzero | hpos
    · exact Or.inl hzero
    · exact Or.inr (h.exists_connected_on_distinctVars hpos)
  · rintro (hzero | ⟨G, D, hD, _, _, hG, hwalks⟩)
    · exact admitsScopeFaceDrawing_of_numVars_eq_zero hzero
    · exact ⟨G, D, hD, hG, hwalks⟩

end Cslib.Complexity.CSP
