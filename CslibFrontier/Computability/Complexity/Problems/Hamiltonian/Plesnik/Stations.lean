/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Slots
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Joining stations along a common tour

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikStations.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {A V W : Type}

/-- A station is a directed two-terminal region. The exit's destination is
    supplied by the next station, or by the root when closing a cycle. -/
structure Station (V : Type) where
  /-- The start of the spanning path through the station. -/
  entry : V
  /-- The end of the spanning path through the station. -/
  exit : V
  /-- The stored destination of each slot. The exit’s destinations are replaced on assembly. -/
  dest : V → Bool → V
  /-- Whether each slot is available for selection, including at the exit. -/
  enabled : V → Bool → Bool

namespace Station

/-- The internal arc from a non-exit vertex to the destination of its selected slot. -/
@[expose]
def step (g : Station V) (p : V → Bool) (u v : V) : Prop := u ≠ g.exit ∧ g.dest u (p u) = v

/-- Enabled slot choices whose internal arcs form a spanning path from entry to exit. -/
@[expose] def Uses (g : Station V) (p : V → Bool) : Prop :=
  (∀ u, g.enabled u (p u) = true) ∧ Tour.SpanningRoute (g.step p) g.entry g.exit

/-- Close a station into a slot graph by redirecting its exit slots to its entry. -/
@[expose] def close [DecidableEq V] (g : Station V) : SlotGraph V where
  root := g.entry
  dest := fun u s => if u = g.exit then g.entry else g.dest u s
  enabled := g.enabled

private theorem finish {V} [DecidableEq V] {g : Station V} {p : V → Bool} {u : V} {xs : List V}
    (r : Tour.Route (g.step p) g.exit u xs) :
    Tour.TourSteps (fun a b => g.close.dest a (p a) = b) g.entry u xs := by
  induction r with
  | done => exact .close (by simp [close])
  | move e _ ih => exact .hop (by simpa [close, e.1] using e.2) ih

private theorem cut {V} [DecidableEq V] {g : Station V} {p : V → Bool} {u : V} {xs : List V}
    (r : Tour.TourSteps (fun a b => g.close.dest a (p a) = b) g.entry u xs)
    (fresh : g.entry ∉ xs) (endpoint : g.exit ∈ u :: xs) : Tour.Route (g.step p) g.exit u xs := by
  induction r with
  | close _ =>
    have eq : g.exit = _ := List.mem_singleton.mp endpoint
    exact eq ▸ Tour.Route.done
  | @hop u v xs e _ ih =>
    have ne : u ≠ g.exit := by
      rintro rfl
      have eq : g.entry = v := by simpa [close] using e
      exact fresh (List.mem_cons.mpr (Or.inl eq))
    have more := (List.mem_cons.mp endpoint).resolve_left (Ne.symm ne)
    exact .move ⟨ne, by simpa [close, ne] using e⟩ (ih (fun h => fresh (List.mem_cons_of_mem _
      h)) more)

theorem close_iff [DecidableEq V] (g : Station V) (p : V → Bool) : g.close.Uses p ↔ g.Uses p := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨vs, r, nd, cov⟩
    exact ⟨vs, cut r (List.nodup_cons.mp nd).1 (cov _), nd, cov⟩
  · rintro ⟨vs, r, nd, cov⟩
    exact ⟨vs, finish r, nd, cov⟩

/-- Connect two stations by redirecting the first exit slots to the second entry. -/
@[expose] def append [DecidableEq V] (g : Station V) (h : Station W) : Station (Sum V W) where
  entry := .inl g.entry
  exit := .inr h.exit
  dest
    | .inl v, s => if v = g.exit then .inr h.entry else .inl (g.dest v s)
    | .inr w, s => .inr (h.dest w s)
  enabled := Sum.elim g.enabled h.enabled

private theorem second {V W} [DecidableEq V] {g : Station V} {h : Station W} {p : V →
  Bool} {q : W → Bool}
    {u : W} {ys : List (Sum V W)}
    (r : Tour.Route ((g.append h).step (Sum.elim p q)) (.inr h.exit) (.inr u) ys) :
    ∃ xs, ys = xs.map Sum.inr ∧ Tour.Route (h.step q) h.exit u xs := by
  match ys with
  | [] =>
    cases r; exact ⟨[], rfl, .done⟩
  | v :: ys =>
    cases r with
    | move e rest =>
      obtain ⟨ne, eq⟩ := e
      change Sum.inr (h.dest u (q u)) = v at eq
      subst v
      obtain ⟨xs, rfl, hr⟩ := second rest
      exact ⟨_ :: xs, rfl, .move ⟨fun f => ne (congrArg Sum.inr f), rfl⟩ hr⟩

private theorem split_route {V W} [DecidableEq V] {g : Station V} {h : Station W} {p : V →
  Bool} {q : W → Bool}
    {u : V} {ys : List (Sum V W)}
    (r : Tour.Route ((g.append h).step (Sum.elim p q)) (.inr h.exit) (.inl u) ys) :
    ∃ before after, ys = before.map Sum.inl ++ .inr h.entry :: after.map Sum.inr ∧
      Tour.Route (g.step p) g.exit u before ∧ Tour.Route (h.step q) h.exit h.entry after := by
  match ys with
  | [] => cases r
  | v :: ys =>
    cases r with
    | move e rest =>
      obtain ⟨_, eq⟩ := e
      change (if u = g.exit then Sum.inr h.entry else .inl (g.dest u (p u))) = v at eq
      split at eq <;> rename_i cond
      · subst u;subst v
        obtain ⟨after, rfl, hr⟩ := second rest
        exact ⟨[], after, rfl, .done, hr⟩
      · subst v
        obtain ⟨before, after, rfl, ra, rb⟩ := split_route rest
        exact ⟨_ :: before, after, rfl, .move ⟨cond, rfl⟩ ra, rb⟩

private theorem link_route {V W} [DecidableEq V] {g : Station V} {h : Station W} {p : V →
  Bool} {q : W → Bool}
    {u : V} {xs : List V} {ys : List W}
    (a : Tour.Route (g.step p) g.exit u xs) (b : Tour.Route (h.step q) h.exit h.entry ys) :
    Tour.Route ((g.append h).step (Sum.elim p q)) (.inr h.exit) (.inl u)
      (xs.map Sum.inl ++ .inr h.entry :: ys.map Sum.inr) := by
  have lift {v : W} {zs : List W} (r : Tour.Route (h.step q) h.exit v zs) :
      Tour.Route ((g.append h).step (Sum.elim p q)) (.inr h.exit) (.inr v) (zs.map Sum.inr) := by
    induction r with
    | done => exact .done
    | move e _ ih => exact .move ⟨fun f => e.1 (Sum.inr.inj f), congrArg Sum.inr e.2⟩ ih
  induction a with
  | done => exact .move ⟨(fun h => nomatch h), by simp [append]⟩ (lift b)
  | move e _ ih => exact .move ⟨(fun h => nomatch h), by simp [append, e.1, e.2]⟩ ih

theorem append_iff [DecidableEq V] (g : Station V) (h : Station W) (p : V → Bool) (q : W → Bool) :
    (g.append h).Uses (Sum.elim p q) ↔ g.Uses p ∧ h.Uses q := by
  constructor
  · rintro ⟨enabled, xs, r, nd, cover⟩
    obtain ⟨before, after, rfl, ra, rb⟩ := split_route r
    obtain ⟨nda, ndb⟩ :=
      (List.nodup_map_inl_append_map_inr (g.entry :: before) (h.entry :: after)).mp nd
    refine ⟨⟨fun u => enabled (.inl u), before, ra, nda,?_⟩, ⟨fun v => enabled (.inr v), after,
      rb, ndb,?_⟩⟩
    · intro u
      simpa [append] using cover (.inl u)
    · intro v
      simpa [append] using cover (.inr v)
  · rintro ⟨⟨ea, before, ra, nda, ca⟩, ⟨eb, after, rb, ndb, cb⟩⟩
    refine ⟨fun z => by cases z <;> first | apply ea | apply eb, _, link_route ra rb,
      (List.nodup_map_inl_append_map_inr _ _).mpr ⟨nda, ndb⟩,?_⟩
    rintro (u|v)
    · simpa [append] using ca u
    · simpa [append] using cb v

end Station
end Cslib.Complexity.Plesnik
