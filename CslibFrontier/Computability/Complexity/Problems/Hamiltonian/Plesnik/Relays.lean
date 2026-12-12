/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Slots

/-!
# Inserting relay stations on selected arcs

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikRelays.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.SlotGraph

variable {V I : Type}

/-- Insert a doubled directed arc on each marked source vertex's unique
    outgoing corridor. The two ends of the doubled arc are distinct. -/
structure RelaySites (V I : Type) where
  /-- The original source vertex at which a relay pair is attached. -/
  home : I → V
  /-- The relay index of a marked source vertex, if present. -/
  site : V → Option I
  identifies : ∀ u i, site u = some i ↔ home i = u

/-- An original vertex or one of the two vertices of an indexed relay pair. -/
abbrev RelayVertex (V I : Type) := Sum V (I × Bool)

/-- Route the slots of each marked source through a new relay pair to its `false` destination. -/
@[expose] def addRelays (g : SlotGraph V) (s : RelaySites V I) : SlotGraph (RelayVertex V I) where
  root := .inl g.root
  dest
    | .inl u, b => match s.site u with
      | none => .inl (g.dest u b)
      | some i => .inr (i, false)
    | .inr (i, false), _ => .inr (i, true)
    | .inr (i, true), _ => .inl (g.dest (s.home i) false)
  enabled
    | .inl u, b => g.enabled u b
    | .inr (_, false), _ => true
    | .inr (_, true), b => !b

private def cells (s : RelaySites V I) (u : V) : List (I × Bool) :=
  match s.site u with | none => [] | some i => [(i, false), (i, true)]

private def dyn (s : RelaySites V I) (succ : V → V) : RelayVertex V I → RelayVertex V I
  | .inl u => match s.site u with
    | none => .inl (succ u)
    | some i => .inr (i, false)
  | .inr (i, false) => .inr (i, true)
  | .inr (i, true) => .inl (succ (s.home i))

private theorem segment_rule (s : RelaySites V I) (succ : V → V) (u : V) (p : List (I × Bool)) (v
  : V) :
    segment (fun x y => dyn s succ x = y) u p v ↔ succ u = v ∧ p = cells s u := by
  cases site : s.site u with
  | none =>
    cases p <;> simp [segment, dyn, site, cells, Follow]
  | some i =>
    have home := (s.identifies u i).mp site
    cases p with
    | nil => simp [segment, dyn, site, cells, Follow]
    | cons h tail =>
      cases tail with
      | nil =>
        obtain ⟨i', b⟩ := h
        cases b <;> simp [segment, dyn, site, cells, Follow]
      | cons k rest =>
        by_cases hsame : h = (i, false)
        · subst h
          by_cases ksame : k = (i, true)
          · subst k
            cases rest <;> simp [segment, dyn, site, cells, Follow, home]
          · simp [segment, dyn, site, cells, Follow, ksame, Ne.symm ksame]
        · simp [segment, dyn, site, cells, Follow, hsame, Ne.symm hsame]

private theorem links_rule (s : RelaySites V I) (succ : V → V) (root : V) (bs : List (Block V (I
  × Bool))) :
    links (segment (fun x y => dyn s succ x = y)) root bs ↔
      round (fun x y => succ x = y) root (hostVertices bs) ∧ ∀ b ∈ bs, b.2 = cells s b.1 := by
  induction bs with
  | nil => simp [links, round, hostVertices]
  | cons b bs ih =>
    simp only [links, segment_rule, ih, List.forall_mem_cons, hostVertices, List.map_cons]
    cases bs <;> simp [round, Follow, and_assoc, and_comm, and_left_comm]

private theorem cells_mem (s : RelaySites V I) (u : V) (z : I × Bool) :
    z ∈ cells s u ↔ s.home z.1 = u := by
  rcases z with ⟨i, b⟩
  cases h : s.site u with
  | none =>
    have ne : s.home i ≠ u := by
      intro eq
      simpa [h] using (s.identifies u i).mpr eq
    simp [cells, h, ne]
  | some j =>
    have unique : s.home i = u ↔ i = j := by
      simp [← s.identifies, h, eq_comm]
    cases b <;> simp [cells, h, unique]

private def filled (s : RelaySites V I) (vs : List V) : List (Block V (I × Bool)) :=
  vs.map fun v => (v, cells s v)

private theorem relay_tour (s : RelaySites V I) (succ : V → V) (root : V) :
    Tour.HamiltonianCycle (fun x y => dyn s succ x = y) (.inl root) ↔
    Tour.HamiltonianCycle (fun u v => succ u = v) root := by
  rw [block_tour_iff]
  constructor
  · rintro ⟨bs, tour⟩
    have walk := ((links_rule ..).mp tour.steps).1
    have full := tour.hostCover
    have nd := tour.hostNodup
    have head : (hostVertices bs).head? = some root := by simpa [hostVertices] using tour.rootFirst
    cases eq : hostVertices bs with
    | nil => simp [eq] at head
    | cons u us =>
      have same : u = root := by simpa [eq] using head
      subst u
      rw [eq] at walk nd full
      exact ⟨_, tourSteps_iff.mpr walk, nd, full⟩
  · rintro ⟨us, walk, nd, full⟩
    let vs := root :: us
    have hosts : hostVertices (filled s vs) = vs := by simp [hostVertices, filled, List.map_map,
      Function.comp_def]
    have internal : internalVertices (filled s vs) = vs.flatMap (cells s) := by
      simp [internalVertices, filled, List.flatMap_map]
    refine ⟨filled s vs, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · refine (links_rule ..).mpr ⟨?_, ?_⟩
      · simpa only [hosts, vs, round] using tourSteps_iff.mp walk
      · intro b hb
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        rfl
    · simpa only [hosts] using nd
    · simpa only [hosts] using full
    · rw [internal]
      apply List.pairwise_flatMap.mpr
      refine ⟨fun v _ => ?_, nd.imp ?_⟩
      · unfold cells
        split <;> simp
      · intro u v ne a ha b hb eq
        subst b
        exact ne ((cells_mem ..).mp ha |>.symm.trans ((cells_mem ..).mp hb))
    · intro z
      rw [internal]
      exact List.mem_flatMap.mpr ⟨s.home z.1, full _, (cells_mem ..).mpr rfl⟩

/-- Internal choices on all parallel relay arcs are independently free.
    Original outgoing choices at every host vertex are preserved. -/
theorem relays_fixed_iff (g : SlotGraph V) (s : RelaySites V I)
    (uniform : ∀ i b, g.dest (s.home i) b = g.dest (s.home i) false)
    (p : V → Bool) (choose : I → Bool) :
    (addRelays g s).Uses (Sum.elim p (fun (i, b) => if b then false else choose i)) ↔ g.Uses p := by
  let pick : RelayVertex V I → Bool := Sum.elim p (fun (i, b) => if b then false else choose i)
  have eq : (fun v => (addRelays g s).dest v (pick v)) = dyn s (fun u => g.dest u (p u)) := by
    funext v
    rcases v with u|⟨i, b⟩
    · rfl
    · cases b <;> first | rfl | exact congrArg Sum.inl (uniform i _).symm
  change ((∀ u, (addRelays g s).enabled u (pick u) = true) ∧
    Tour.HamiltonianCycle (fun u v => (addRelays g s).dest u (pick u) = v) (.inl g.root)) ↔ _
  rw [show (fun u v => (addRelays g s).dest u (pick u) = v) =
      (fun u v => dyn s (fun z => g.dest z (p z)) u = v) from by rw [← eq], relay_tour]
  apply and_congr_left
  intro _
  constructor
  · intro all u
    exact all (.inl u)
  · rintro all (u|⟨i, b⟩)
    · exact all u
    · cases b <;> rfl

end Cslib.Complexity.Plesnik.SlotGraph
