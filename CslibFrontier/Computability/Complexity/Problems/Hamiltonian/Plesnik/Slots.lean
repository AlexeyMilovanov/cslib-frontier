/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Selections

/-!
# Cycle traces after selecting slots or installing exclusive-or gadgets

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikSlots.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {A V I : Type}

/-- A finite-port directed graph. Slot identities distinguish parallel arcs.
    A disabled slot has no arc and its stored destination is immaterial. -/
@[ext] structure SlotGraph (V : Type) where
  /-- The vertex at which a tour starts and closes. -/
  root : V
  /-- The stored destination of each of a vertex’s two slots. -/
  dest : V → Bool → V
  /-- Whether a slot contributes its arc to the graph. -/
  enabled : V → Bool → Bool

/-- A vertex and the Boolean index of one of its outgoing slots. -/
abbrev Tag (V : Type) := V × Bool
namespace SlotGraph

/-- Every selected slot is enabled and their arcs form a Hamiltonian cycle. -/
@[expose] def Uses (g : SlotGraph V) (pick : V → Bool) : Prop :=
  (∀ u, g.enabled u (pick u) = true) ∧ Tour.HamiltonianCycle (fun u v => g.dest u (pick u) = v)
    g.root

/-- Directed adjacency induced by the enabled outgoing slots. -/
@[expose] def adj (g : SlotGraph V) (u v : V) : Prop := ∃ b, g.enabled u b = true ∧ g.dest u b = v

private theorem map_steps {D E : V → V → Prop} {root u : V} {xs : List V}
    (h : Tour.TourSteps D root u xs)
    (imp : ∀ w ∈ u :: xs, ∀ z, D w z → E w z) : Tour.TourSteps E root u xs := by
  induction h with
  | close e => exact .close (imp _ (by simp) _ e)
  | hop e _ ih => exact .hop (imp _ (by simp) _ e) (ih (fun w hw => imp w (List.mem_cons_of_mem _
    hw)))

private theorem pick_steps {R : V → Bool → V → Prop} {root u : V} {xs : List V}
    (h : Tour.TourSteps (fun w z => ∃ b, R w b z) root u xs) (nd : (u :: xs).Nodup) :
    ∃ pick : V → Bool, Tour.TourSteps (fun w z => R w (pick w) z) root u xs := by
  classical
  induction h with
  | close e =>
    obtain ⟨b, e⟩ := e; exact ⟨fun _ => b, .close e⟩
  | @hop a v tail e _ ih =>
    obtain ⟨b, e⟩ := e
    obtain ⟨fresh, nt⟩ := List.nodup_cons.mp nd
    obtain ⟨g, walk⟩ := ih nt
    let pick := fun w => if w = a then b else g w
    refine ⟨pick, .hop (by simpa [pick] using e) (map_steps walk (by
      intro w hw z step
      have ne : w ≠ a := fun eq => fresh (eq ▸ hw)
      simpa [pick, ne] using step))⟩

private theorem outgoing {R : V → V → Prop} {root u : V} {xs : List V}
    (h : Tour.TourSteps R root u xs) : ∀ w ∈ u :: xs,∃ v, R w v := by
  induction h with
  | close e => simpa using (Exists.intro _ e)
  | hop e _ ih =>
    intro w hw; rcases List.mem_cons.mp hw with rfl|more
    · exact ⟨_, e⟩
    · exact ih w more

theorem has_choice_iff (g : SlotGraph V) : Tour.HamiltonianCycle g.adj g.root ↔ ∃ p, g.Uses p := by
  constructor
  · rintro ⟨xs, h, nd, all⟩
    obtain ⟨p, picks⟩ := pick_steps (R := fun w b v => g.enabled w b = true ∧ g.dest w b = v) h nd
    exact ⟨p, (fun u => ((outgoing picks u (all u)).choose_spec).1),
      xs, map_steps picks (fun _ _ _ z => z.2), nd, all⟩
  · rintro ⟨p, enable, xs, h, nd, all⟩
    exact ⟨xs, map_steps h (fun u _ v e => ⟨p u, enable u, e⟩), nd, all⟩

/-- Map an old slot to the input track it now serves, or to its unchanged
    ordinary destination. The two named slots may share either endpoint. -/
@[expose]
def encode [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (u : V) (s : Bool) : Sum V Bool :=
  if (u, s) = a then .inr true else if (u, s) = b then .inr false else .inl (g.dest u s)

/-- Select one of the two slots served by the XOR. -/
@[expose] def port (a b : Tag V) (s : Bool) := if s then a else b

/-- The target of an internal XOR arc. -/
@[expose] def innerDest {V} (dst : Bool → V) (i : Fin 8) (s : Bool) : Sum V (Fin 8) := match i with
  | 0 => .inr 4 | 1 => if s then .inr 2 else .inr 0 | 2 => .inr 6
  | 3 => if s then .inl (dst true) else .inr 2
  | 4 => if s then .inl (dst false) else .inr 5
  | 5 => .inr 1 | 6 => if s then .inr 7 else .inr 5 | 7 => .inr 3

/-- The slots present at an internal XOR vertex. -/
@[expose] def innerEnabled (i : Fin 8) (s : Bool) := !s || (i == 1 || i == 3 || i == 4 || i == 6)

/-- Replace two tagged slots by the two sides of an eight-vertex XOR gadget. -/
@[expose] def xor [DecidableEq V] (g : SlotGraph V) (a b : Tag V) : SlotGraph (Sum V (Fin 8)) where
  root := .inl g.root
  dest
    | .inl u, s => match g.encode a b u s with
      | .inl v => .inl v | .inr side => .inr (if side then 0 else 7)
    | .inr i, s => innerDest (fun k => g.dest (port a b k).1 (port a b k).2) i s
  enabled
    | .inl u, s => g.enabled u s
    | .inr i, s => innerEnabled i s

/-- The selection chooses the slot identified by the tag. -/
@[expose] def selected (pick : V → Bool) (tag : Tag V) : Prop := pick tag.1 = tag.2

private def freeze (g : SlotGraph (Sum V I)) (p : V → Bool) : SlotGraph (Sum V I) :=
  {g with enabled := fun v s => g.enabled v s && match v with | .inl u => s == p u | .inr _ => true}

private theorem freeze_iff (g : SlotGraph (Sum V I)) (p : V → Bool) :
    Tour.HamiltonianCycle (freeze g p).adj g.root ↔ ∃ q : I → Bool, g.Uses (Sum.elim p q) := by
  rw [show g.root = (freeze g p).root by rfl, has_choice_iff]
  constructor
  · rintro ⟨sel, legal, tour⟩
    let q := fun i => sel (.inr i)
    have eq : sel = Sum.elim p q := by
      funext v
      cases v with
      | inl u =>
        have h := legal (.inl u)
        simp only [freeze, Bool.and_eq_true, beq_iff_eq] at h
        exact h.2
      | inr _ => rfl
    rw [eq] at tour legal
    refine ⟨q, fun z => ?_, tour⟩
    have h := legal z
    simp only [freeze, Bool.and_eq_true] at h
    exact h.1
  · rintro ⟨q, legal, tour⟩
    refine ⟨Sum.elim p q, (fun v => ?_), tour⟩
    cases v with
    | inl u => simpa [freeze, Sum.elim] using legal (.inl u)
    | inr i => simpa [freeze, Sum.elim] using legal (.inr i)

private theorem encode_admissible [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (p : V → Bool) :
    ExclusiveOr.admissible (fun u => g.encode a b u (p u)) (fun side => (port a b side).1) := by
  intro u s e
  dsimp only [encode] at e
  split at e <;> rename_i h
  · cases e
    exact congrArg Prod.fst h
  · split at e <;> rename_i h
    · cases e
      exact congrArg Prod.fst h
    · contradiction

private theorem encode_bit [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (ne : a ≠ b)
    (p : V → Bool) (s : Bool) :
    g.encode a b (port a b s).1 (p (port a b s).1) = .inr s ↔ selected p (port a b s) := by
  obtain ⟨ua, ba⟩ := a
  obtain ⟨ub, bb⟩ := b
  cases s <;>
    simp only [ne_eq, Prod.ext_iff, not_and, encode, port, Bool.false_eq_true, ↓reduceIte,
      true_and, ite_eq_left_iff, selected] at ne ⊢
  all_goals
    split <;> simp_all only [forall_const, Sum.inr.injEq, Bool.true_eq_false,
      Bool.false_eq_true, false_iff, not_and, ite_eq_left_iff, reduceCtorEq, imp_false,
      Decidable.not_not]
  rename_i other
  obtain ⟨rfl, same⟩ := other
  exact fun h => ne (same.symm.trans h)

private theorem encode_target [DecidableEq V] (g : SlotGraph V) (a b : Tag V)
    (p : V → Bool) (u : V) :
    ExclusiveOr.target (fun w => g.encode a b w (p w))
      (fun s => g.dest (port a b s).1 (port a b s).2) u = g.dest u (p u) := by
  dsimp only [ExclusiveOr.target, encode]
  split <;> rename_i h
  · cases h
    rfl
  · split <;> rename_i hh
    · cases hh
      rfl
    · rfl

private theorem frozen_edges [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (p : V → Bool)
    (enabled : ∀ u, g.enabled u (p u) = true) : (freeze (g.xor a b) p).adj =
      ExclusiveOr.fixed (fun u => g.encode a b u (p u)) (fun s => (port a b s).1)
        (fun s => g.dest (port a b s).1 (port a b s).2) := by
  funext u v
  apply propext
  cases u with
  | inl u =>
    have enc := encode_admissible g a b p u
    have reduce : (freeze (g.xor a b) p).adj (.inl u) v ↔ (g.xor a b).dest (.inl u) (p u) = v := by
      constructor
      · rintro ⟨bit, h, edge⟩
        simp only [freeze, xor, Bool.and_eq_true, beq_iff_eq] at h
        exact h.2 ▸ edge
      · exact fun h => ⟨p u, by simp [freeze, xor, enabled], h⟩
    rw [reduce]
    simp only [xor]
    cases v with
    | inl v =>
      simp only [ExclusiveOr.fixed]
      cases q : g.encode a b u (p u) with
      | inl t => simp
      | inr t => cases t <;> simp
    | inr i =>
      cases q : g.encode a b u (p u) with
      | inl t => simp [ExclusiveOr.fixed, q]
      | inr t =>
        have src := enc t q
        cases t <;>
          simp only [ExclusiveOr.fixed, q, Sum.inr.injEq, Bool.false_eq_true, Bool.true_eq_false,
            ite_eq_left, ite_false, and_false, false_and, true_and, or_false,
            false_or] <;>
          rw [src] <;> simp only [Fin.isValue, true_and] <;> exact eq_comm
  | inr i =>
    have split : ∀ k:Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      decide
    rcases split i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases v <;>
      simp +decide [adj, freeze, xor, ExclusiveOr.fixed, innerEnabled, innerDest,
        ExclusiveOr.next, Bool.exists_bool] <;> grind

/-- One-step elimination of an XOR constraint while all previous arc choices
    remain fixed. Only the eight new vertices receive newly chosen slots. -/
theorem xor_fixed_iff [DecidableEq V] (g : SlotGraph V) (a b : Tag V) (ne : a ≠ b) (p : V → Bool) :
    (∃ localPick : Fin 8 → Bool, (g.xor a b).Uses (Sum.elim p localPick)) ↔
      g.Uses p ∧ (selected p a ↔ ¬selected p b) := by
  by_cases enabled : ∀ u, g.enabled u (p u) = true
  · rw [←freeze_iff, frozen_edges g a b p enabled]
    change Tour.HamiltonianCycle _ (Sum.inl (β := Fin 8) g.root) ↔ _
    rw [ExclusiveOr.fixed_iff _ _ _ _ (encode_admissible g a b p)]
    have bit := encode_bit g a b ne p
    change (Tour.HamiltonianCycle _ _ ∧ (_ ↔ ¬_)) ↔ g.Uses p ∧ _
    apply and_congr
    · change Tour.HamiltonianCycle (fun u v => ExclusiveOr.target (fun w => g.encode a b w (p w))
          (fun s => g.dest (port a b s).1 (port a b s).2) u = v) _ ↔ _
      simp only [encode_target]
      exact ⟨fun t => ⟨enabled, t⟩, And.right⟩
    · exact iff_congr (bit true) (not_congr (bit false))
  · constructor
    · rintro ⟨q, h, _⟩
      exact (enabled (fun u => h (.inl u))).elim
    · rintro ⟨⟨h, _⟩, _⟩
      contradiction

end SlotGraph
end Cslib.Complexity.Plesnik
