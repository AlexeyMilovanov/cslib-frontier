/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Substitution

/-!
# Selected arcs in graphs with two labelled outgoing slots

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikSelections.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {A V I : Type}

private theorem links_congr {V I} {r s : V → List I → V → Prop} {root : V} {bs : List (Block V I)}
    (eq : ∀ b ∈ bs, ∀ v, r b.1 b.2 v ↔ s b.1 b.2 v) : links r root bs ↔ links s root bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    exact and_congr (eq b (by simp) _) (ih (fun q h => eq q (by simp [h])))

private theorem links_mono {V I} {r s : V → List I → V → Prop} {root : V} {bs : List (Block V I)}
    (imp : ∀ u p v, r u p v → s u p v) (h : links r root bs) : links s root bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih => exact ⟨imp _ _ _ h.1, ih h.2⟩

private theorem follow_mono {V} {D E : V → V → Prop} {r u : V} {xs : List V}
    (imp : ∀ a b, D a b → E a b) (h : Follow D r u xs) : Follow E r u xs := by
  induction xs generalizing u with
  | nil => exact imp u r h
  | cons a xs ih => exact ⟨imp u a h.1, ih h.2⟩

/-- A list following `D` and returning to `root` if nonempty. -/
@[expose] def round {V} (D : V → V → Prop) (root : V) : List V → Prop
  | [] => True
  | v :: vs => Follow D root v vs

private theorem links_project {V I} {r : V → V → Prop} {root : V} (bs : List (Block V I)) :
    links (fun u _ v => r u v) root bs ↔ round r root (hostVertices bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => simp [links, round, hostVertices, Follow]
    | cons c cs => exact and_congr Iff.rfl ih

private theorem links_local {V I} {D : V → V → Prop} {P : V → List I → Prop} {root : V}
    (bs : List (Block V I)) :
    links (fun u p v => D u v ∧ P u p) root bs ↔
    round D root (hostVertices bs) ∧ ∀ b ∈ bs, P b.1 b.2 := by
  rw [← links_project]
  induction bs with
  | nil => simp [links]
  | cons b bs ih =>
    simp only [links, ih, List.forall_mem_cons]
    exact ⟨fun ⟨⟨e, p⟩, ⟨r, t⟩⟩ => ⟨⟨e, r⟩, p, t⟩, fun ⟨⟨e, r⟩, p, t⟩ => ⟨⟨e, p⟩, r, t⟩⟩

namespace ExclusiveOr

/-- The outside vertex has already chosen its outgoing arc. Ordinary arcs
    retain their target, and the two marked arcs are distinguished by their
    names even when their endpoints coincide. -/
@[expose] def fixed {V} (pick : V → Sum V Bool) (src dst : Bool → V) :
    Sum V (Fin 8) → Sum V (Fin 8) → Prop
  | .inl u, .inl v => pick u = .inl v
  | .inl u, .inr i => (u = src true ∧ pick u = .inr true ∧ i = 0) ∨
    (u = src false ∧ pick u = .inr false ∧ i = 7)
  | .inr i, .inl v => (i = 3 ∧ v = dst true) ∨ (i = 4 ∧ v = dst false)
  | .inr i, .inr j => j ∈ next i

/-- A selection uses a marked side only at that side’s designated source. -/
@[expose] def admissible {V} (pick : V → Sum V Bool) (src : Bool → V) :=
  ∀ u s, pick u = .inr s → u = src s

/-- Resolve an ordinary successor directly or a marked side through its designated destination. -/
@[expose] def target {V} (pick : V → Sum V Bool) (dst : Bool → V) (u : V) := (pick u).elim id dst

private theorem forget_fixed {V} (pick : V → Sum V Bool) (src dst : Bool →
  V) (a b : Sum V (Fin 8)) :
    fixed pick src dst a b → insert (fun u v => pick u = .inl v) src dst a b := by
  cases a <;> cases b <;> try exact id
  rintro (⟨e, _, i⟩|⟨e, _, i⟩)
  · exact Or.inl ⟨e, i⟩
  · exact Or.inr ⟨e, i⟩

private theorem fixed_body {V} (pick : V → Sum V Bool) (src dst : Bool → V) (u v : V) (s : Bool)
    (ok : admissible pick src) : segment (fixed pick src dst) u (body s) v ↔
      target pick dst u = v ∧ pick u = .inr s := by
  cases s <;>
    simp +decide only [segment, body, ↓reduceIte, top, bottom, Fin.isValue, List.map_cons,
      List.map_nil, Follow, fixed, and_false, and_true, false_or, or_false, false_and, true_and]
  all_goals
    constructor
    · rintro ⟨⟨_, p⟩, rfl⟩
      exact ⟨by simp [target, p], p⟩
    · rintro ⟨t, p⟩
      exact ⟨⟨ok u _ p, p⟩, by simpa [target, p] using t.symm⟩

private theorem fixed_shape {V} (pick : V → Sum V Bool) (src dst : Bool → V) (root : V)
    (ok : admissible pick src) (pre : List V) (u : V) (s : Bool) (post : List V) :
    links (segment (fixed pick src dst)) root (withStep pre u (body s) post) ↔
      round (fun x y => target pick dst x = y) root (pre++u :: post) ∧
      pick u = .inr s ∧ ∀ v ∈ pre++post,∃ z, pick v = .inl z := by
  let outside := fun x => ∃ z, pick x = .inl z
  let allowed := fun (v : V) (p : List (Fin 8)) =>
    if p = [] then outside v else pick v = .inr s
  have nonempty : body s ≠ [] := by cases s <;> decide
  have norm (b : Block V (Fin 8)) (hb : b ∈ withStep pre u (body s) post) :
      ∀ v, segment (fixed pick src dst) b.1 b.2 v ↔ target pick dst b.1 = v ∧ allowed b.1 b.2 := by
    have cases' : b.2 = [] ∨ b = (u, body s) := by
      rcases List.mem_append.mp hb with left|right
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
        exact Or.inl rfl
      · rcases List.mem_cons.mp right with rfl|right
        · exact Or.inr rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
          exact Or.inl rfl
    intro v
    rcases cases' with empty|rfl
    · simp only [empty, allowed, ite_true]
      change pick b.1 = .inl v ↔ target pick dst b.1 = v ∧ ∃ z, pick b.1 = .inl z
      cases e : pick b.1 <;> simp [target, e]
    · simpa [allowed, nonempty] using fixed_body pick src dst u v s ok
  rw [links_congr (s := fun x p v => target pick dst x = v ∧ allowed x p) norm, links_local,
    step_hosts]
  apply and_congr_right
  intro _
  simp only [withStep, vacant, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, allowed, outside, ite_true, ite_eq_right nonempty, and_left_comm]

/-- Every outgoing choice at every old vertex is fixed independently.
    A successful expansion is possible exactly when the chosen host arcs form
    a Hamiltonian tour and exactly one of the two named arcs was chosen.
    Ordinary choices can therefore be tracked across successive substitutions. -/
theorem fixed_iff {V} (pick : V → Sum V Bool) (src dst : Bool → V) (root : V)
    (ok : admissible pick src) :
    Tour.HamiltonianCycle (fixed pick src dst) (.inl root) ↔
      Tour.HamiltonianCycle (fun u v => target pick dst u = v) root ∧
      ((pick (src true) = .inr true) ↔ ¬(pick (src false) = .inr false)) := by
  rw [block_tour_iff]
  constructor
  · rintro ⟨bs, h⟩
    have wide : BlockTour (insert (fun u v => pick u = .inl v) src dst) root bs :=
      { h with steps := links_mono (fun _ _ _ => follow_mono (forget_fixed pick src dst)) h.steps }
    obtain ⟨pre, u, s, post, rfl⟩ := only_block wide
    have first := (step_head _ _ _ _).symm.trans h.rootFirst
    have full : ∀ v, v ∈ pre++u :: post := step_hosts _ _ _ _ ▸ h.hostCover
    have nd : (pre++u :: post).Nodup := step_hosts _ _ _ _ ▸ h.hostNodup
    obtain ⟨walk, chosen, others⟩ := (fixed_shape pick src dst root ok _ _ _ _).mp h.steps
    constructor
    · generalize eq : pre++u :: post = names at *
      cases names with
      | nil => contradiction
      | cons v vs =>
        have vr : v = root := by simpa using first
        subst v
        exact ⟨vs, tourSteps_iff.mpr walk, nd, full⟩
    · have unchosen (t : Bool) (ne : t ≠ s) : pick (src t) ≠ .inr t := by
        intro bad
        have different : src t ≠ u := by
          intro same
          rw [same, chosen] at bad
          exact ne (Sum.inr.inj bad).symm
        have mem : src t ∈ pre ++ post := by
          simpa only [List.mem_append, List.mem_cons, different, false_or] using full (src t)
        obtain ⟨_, ordinary⟩ := others _ mem
        simp [bad] at ordinary
      have named : pick (src s) = .inr s := ok u s chosen ▸ chosen
      cases s <;> simp [named, unchosen]
  · rintro ⟨⟨vs, steps, nd, covers⟩, xor⟩
    classical
    obtain ⟨s, selected, unused⟩ : ∃ s, pick (src s) = .inr s ∧ pick (src (!s)) ≠ .inr (!s) := by
      by_cases yes : pick (src true) = .inr true
      · exact ⟨true, yes, xor.mp yes⟩
      · exact ⟨false, Classical.byContradiction (fun no => yes (xor.mpr no)), yes⟩
    obtain ⟨pre, post, split⟩ := List.append_of_mem (covers (src s))
    have order : (root :: vs).Perm (src s :: (pre++post)) := split ▸ List.perm_middle
    have ne := (List.nodup_cons.mp (order.nodup_iff.mp nd)).1
    have others (v : V) (hv : v ∈ pre++post) : ∃ z, pick v = .inl z := by
      cases e : pick v with
      | inl z => exact ⟨z, rfl⟩
      | inr t =>
        have loc := ok v t e
        rcases (by decide : ∀ a b:Bool, a = b ∨ a = (!b)) t s with rfl|rfl
        · exact (ne (loc ▸ hv)).elim
        · exact (unused (loc ▸ e)).elim
    refine ⟨withStep pre (src s) (body s) post, (step_head ..).trans (split ▸ rfl),
      (fixed_shape pick src dst root ok ..).mpr ⟨split ▸ tourSteps_iff.mp steps, selected, others⟩,
      ?_, ?_, ?_, ?_⟩
    · simpa only [step_hosts, ← split] using nd
    · simpa only [step_hosts, ← split] using covers
    · simpa only [step_inside] using body_nodup s
    · simpa only [step_inside] using body_all s

end ExclusiveOr
end Cslib.Complexity.Plesnik
