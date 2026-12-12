/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Tour
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Decomposing a tour into internal gadget visits

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikBlocks.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {A V I : Type}

/-- List form of Tour.TourSteps, also used for the open internal segment
    between two consecutive host vertices. The final step is always taken. -/
@[expose] def Follow {V : Type} (D : V → V → Prop) (last : V) (u : V) : List V → Prop
  | [] => D u last
  | a :: xs => D u a ∧ Follow D last a xs

theorem tourSteps_iff {V : Type} {D : V → V → Prop} {last u : V} {xs : List V} :
    Tour.TourSteps D last u xs ↔ Follow D last u xs := by
  induction xs generalizing u with
  | nil => exact ⟨fun h => by cases h with | close e => exact e, Tour.TourSteps.close⟩
  | cons a xs ih =>
    constructor
    · intro h; cases h with | hop e r => exact ⟨e, ih.mp r⟩
    · rintro ⟨e, r⟩; exact .hop e (ih.mpr r)

private theorem follow_append {V : Type} (D : V → V → Prop) (last u v : V) (xs tail : List V) :
    Follow D last u (xs++v :: tail) ↔ Follow D v u xs ∧ Follow D last v tail := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, Follow, ih, and_assoc]

/-- A block starts at one host vertex and includes all following gadget
    vertices up to the next host vertex. Its destination belongs to the next
    block, or is the root at the end of a tour. -/
abbrev Block (V I : Type) := V × List I

/-- Expand each host vertex and its internal path into a single vertex list. -/
private def expandBlocks {V I} : List (Block V I) → List (Sum V I)
  | [] => []
  | (u, p) :: xs => .inl u :: (p.map Sum.inr ++ expandBlocks xs)

/-- Split at each host vertex, starting with the given host and accumulated internal path. -/
private def splitBlocks {V I} (u : V) (p : List I) : List (Sum V I) → List (Block V I)
  | [] => [(u, p)]
  | .inl v :: xs => (u, p) :: splitBlocks v [] xs
  | .inr i :: xs => splitBlocks u (p++[i]) xs

private theorem expand_split {V I} (u : V) (p : List I) (xs : List (Sum V I)) :
    expandBlocks (splitBlocks u p xs) = .inl u :: (p.map Sum.inr ++ xs) := by
  induction xs generalizing u p with
  | nil => simp [splitBlocks, expandBlocks]
  | cons a xs ih =>
    cases a with
    | inl v => simp [splitBlocks, expandBlocks, ih]
    | inr i => simp [splitBlocks, ih, List.append_assoc]

/-- Every block reaches the next host vertex, with the final block returning to the root. -/
@[expose] def links {V I} (legal : V → List I → V → Prop) (root : V) : List (Block V I) → Prop
  | [] => True
  | (u, p) :: xs => legal u p ((xs.head?.map Prod.fst).getD root) ∧ links legal root xs

/-- A path from `u` to `v` through exactly the listed internal vertices in order. -/
@[expose] def segment {V I} (D : Sum V I → Sum V I → Prop) (u : V) (p : List I) (v : V) :=
  Follow D (.inl v) (.inl u) (p.map Sum.inr)

private theorem links_expand {V I} (D : Sum V I → Sum V I → Prop) (root u : V)
    (p : List I) (xs : List (Block V I)) :
    Follow D (.inl root) (.inl u) (p.map Sum.inr ++ expandBlocks xs) ↔
      links (segment D) root ((u, p) :: xs) := by
  induction xs generalizing u p with
  | nil => simp [expandBlocks, links, segment]
  | cons b xs ih =>
    obtain ⟨v, q⟩ := b
    simp only [expandBlocks, follow_append, ih, links, List.head?_cons, Option.map_some,
      Option.getD_some]
    rfl

/-- The list of host vertices in block order. -/
@[expose] def hostVertices {V I} (bs : List (Block V I)) := bs.map Prod.fst
/-- The concatenation of the internal vertex lists in block order. -/
@[expose] def internalVertices {V I} (bs : List (Block V I)) := bs.flatMap Prod.snd

private theorem separate {V I} (bs : List (Block V I)) :
    (expandBlocks bs).Perm
      ((hostVertices bs).map Sum.inl ++ (internalVertices bs).map Sum.inr) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    obtain ⟨u, p⟩ := b
    simp only [expandBlocks, hostVertices, List.map_cons, internalVertices, List.flatMap_cons,
      List.map_append,
      List.cons_append]
    apply List.Perm.cons
    apply (ih.append_left _).trans
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem separate_nodup {V I} (bs : List (Block V I)) :
    (expandBlocks bs).Nodup ↔ (hostVertices bs).Nodup ∧ (internalVertices bs).Nodup := by
  exact (separate bs).nodup_iff.trans (List.nodup_map_inl_append_map_inr _ _)

private theorem separate_covers {V I} (bs : List (Block V I)) :
    (∀ z, z ∈ expandBlocks bs) ↔ (∀ v, v ∈ hostVertices bs) ∧ (∀ i, i ∈ internalVertices bs) := by
  simp only [(separate bs).mem_iff, List.mem_append, List.mem_map]
  constructor
  · intro h; exact ⟨fun v => by simpa using h (.inl v), fun i => by simpa using h (.inr i)⟩
  · rintro ⟨hv, hi⟩ (v|i) <;> simp_all

/-- Blocks forming a rooted tour that visits each host and internal vertex exactly once. -/
structure BlockTour {V I} (D : Sum V I → Sum V I → Prop) (root : V)
    (bs : List (Block V I)) : Prop where
  rootFirst : (bs.head?.map Prod.fst) = some root
  steps : links (segment D) root bs
  hostNodup : (hostVertices bs).Nodup
  hostCover : ∀ v, v ∈ hostVertices bs
  internalNodup : (internalVertices bs).Nodup
  internalCover : ∀ v, v ∈ internalVertices bs

/-- An arbitrary Hamiltonian tour, rooted at an outside vertex, can always
    be cut into the portions between consecutive outside vertices. Every local
    visit in the original graph is preserved with its order and multiplicity. -/
theorem block_tour_iff {V I} (D : Sum V I → Sum V I → Prop) (root : V) :
    Tour.HamiltonianCycle D (.inl root) ↔ ∃ bs, BlockTour D root bs := by
  constructor
  · rintro ⟨xs, t, nd, cov⟩
    let bs := splitBlocks root ([] : List I) xs
    have eq : expandBlocks bs = .inl root :: xs := by
      simpa [bs] using expand_split root ([] : List I) xs
    have unique := (separate_nodup bs).mp (eq ▸ nd)
    have full := (separate_covers bs).mp (eq ▸ cov)
    refine ⟨bs,?_,?_, unique.1, full.1, unique.2, full.2⟩
    all_goals cases shape : bs with
    | nil => simp [shape, expandBlocks] at eq
    | cons b more =>
      obtain ⟨u, p⟩ := b
      simp only [shape, expandBlocks, List.cons.injEq, Sum.inl.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      first | rfl | exact (links_expand D _ u p more).mp (tourSteps_iff.mp t)
  · rintro ⟨bs, h⟩
    have unique := (separate_nodup bs).mpr ⟨h.hostNodup, h.internalNodup⟩
    have full := (separate_covers bs).mpr ⟨h.hostCover, h.internalCover⟩
    cases bs with
    | nil => cases h.rootFirst
    | cons b more =>
      obtain ⟨u, p⟩ := b
      have eq : u = root := by simpa using h.rootFirst
      subst u
      exact ⟨_, tourSteps_iff.mpr ((links_expand D _ _ p more).mpr h.steps), unique, full⟩

end Cslib.Complexity.Plesnik
