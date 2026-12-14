/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Relays
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Couplings

/-!
# Installing a crossing of two exclusive-or couplings

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikCrossedPair.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.SlotGraph

variable {V : Type}

/-- Vertices of the vertical XOR and its four relay pairs, together with the host vertices. -/
abbrev Core (V : Type) := RelayVertex (Sum V (Fin 8)) (Fin 4)

/-- Origins of the four directed rungs of the Figure 4 XOR, from left to right. -/
@[expose] def rung : Fin 4 → Fin 8 := fun i => [0, 5, 2, 7][i.val]
/-- Identify a vertex as the source of a rung, when it is one of the four rung sources. -/
@[expose] def rung? : Fin 8 → Option (Fin 4) := fun i =>
  [some 0, none, some 2, none, none, some 1, none, some 3][i.val]

/-- The positions of the four relay pairs on the vertical XOR's rungs. -/
@[expose] def rungSites (V : Type) : RelaySites (Sum V (Fin 8)) (Fin 4) where
  home i := .inr (rung i)
  site | .inl _ => none | .inr j => rung? j
  identifies := by
    rintro (u|j) i
    · simp
    · change rung? j = some i ↔ Sum.inr (α := V) (rung i) = .inr j
      simp only [Sum.inr.injEq]
      have check : ∀ j i, rung? j = some i ↔ rung i = j := by decide
      exact check j i

/-- Five non-crossing horizontal XOR attachments in a one-row ladder. -/
@[expose] def mini (across : Coupling V) : Fin 5 → Coupling (Core V) :=
  let inside (i : Fin 4) (side : Bool) : Tag (Core V) := (.inr (i, false), side)
  let outside (a : Tag V) : Tag (Core V) := (.inl (.inl a.1), a.2)
  fun j => [(outside across.1, inside 0 true), (inside 0 false, inside 1 true),
    (inside 1 false, inside 2 true), (inside 2 false, inside 3 true),
    (inside 3 false, outside across.2)][j.val]

/-- The vertical XOR with a relay pair inserted on each rung. -/
@[expose] def crossCore [DecidableEq V] (g : SlotGraph V) (vertical : Coupling V) :=
  addRelays (g.xor vertical.1 vertical.2) (rungSites V)

/-- Install the vertical XOR and the five attachments that route the crossing coupling. -/
@[expose] def crossed [DecidableEq V] (g : SlotGraph V) (vertical across : Coupling V) :
    SlotGraph (expanded 5 (Core V)) := wireAll (crossCore g vertical) 5 (mini across)

/-- The inclusion of each host vertex into the completed crossing gadget. -/
@[expose] def crossedOld (v : V) : expanded 5 (Core V) := oldVertex 5 (.inl (.inl v) : Core V)

private theorem five_cases (p : Fin 5 → Prop) :
    (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _, h _⟩
  · rintro ⟨a, b, c, d, e⟩ ⟨i, hi⟩
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | _ + 5 => omega

/-- Each horizontal attachment in the crossing uses distinct slots. -/
theorem mini_diff (across : Coupling V) : ∀ j, (mini across j).1 ≠ (mini across j).2 := by
  rw [five_cases]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro eq <;> cases eq

private theorem mini_modes (p : V → Bool) (vertical : Fin 8 → Bool) (across : Coupling V)
    (side : Fin 4 → Bool) :
    (∀ j, agrees (Sum.elim (Sum.elim p vertical) (fun (i, b) => if b then false else side i))
      (mini across j)) ↔
    (selected p across.1 ↔ ¬(side 0 = true)) ∧ ((side 0 = false) ↔ ¬(side 1 = true)) ∧
    ((side 1 = false) ↔ ¬(side 2 = true)) ∧ ((side 2 = false) ↔ ¬(side 3 = true)) ∧
    ((side 3 = false) ↔ ¬selected p across.2) := by
  rw [five_cases]; rfl

private theorem propagated (p : V → Bool) (q : Fin 8 → Bool) (across : Coupling V) :
    (∃ side : Fin 4 → Bool, ∀ j, agrees (Sum.elim (Sum.elim p q)
      (fun (i, b) => if b then false else side i)) (mini across j)) ↔ agrees p across := by
  constructor
  · rintro ⟨s, ok⟩
    obtain ⟨head, a, b, c, last⟩ := (mini_modes p q across s).mp ok
    unfold agrees
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> simp_all
  · intro opposite
    by_cases yes : selected p across.1
    · exact ⟨fun _ => false, (mini_modes p q across (fun _ => false)).mpr (by simp_all [agrees])⟩
    · exact ⟨fun _ => true, (mini_modes p q across (fun _ => true)).mpr (by simp_all [agrees])⟩

private theorem rung_uniform [DecidableEq V] (g : SlotGraph V) (u v : Tag V) :
    ∀ i b, (g.xor u v).dest ((rungSites V).home i) b = (g.xor u v).dest ((rungSites V).home i)
      false := by
  rintro ⟨i, h⟩ b
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => omega

theorem crossed_fixed_iff [DecidableEq V] (g : SlotGraph V) (vertical across : Coupling V)
    (diff : vertical.1 ≠ vertical.2) (p : V → Bool) :
    (∃ out, (crossed g vertical across).Uses out ∧ ∀ u, out (crossedOld u) = p u) ↔
      g.Uses p ∧ agrees p vertical ∧ agrees p across := by
  let core := crossCore g vertical
  have expand (f : Core V → Bool) := wireAll_fixed_iff core 5 (mini across) (mini_diff across) f
  have strip (q : Fin 8 → Bool) (side : Fin 4 → Bool) := relays_fixed_iff _ (rungSites V)
    (rung_uniform g vertical.1 vertical.2) (Sum.elim p q) side
  have vert := xor_fixed_iff g vertical.1 vertical.2 diff p
  constructor
  · rintro ⟨out, used, keep⟩
    let f := fun x : Core V => out (oldVertex 5 x)
    obtain ⟨hc, links⟩ := (expand f).mp ⟨out, used, fun _ => rfl⟩
    let q := fun i : Fin 8 => f (.inl (.inr i))
    let side := fun i : Fin 4 => f (.inr (i, false))
    have eq : f = Sum.elim (Sum.elim p q) (fun (i, b) => if b then false else side i) := by
      funext z
      rcases z with (u|i)|⟨i, b⟩
      · exact keep u
      · rfl
      · cases b with
        | false => rfl
        | true =>
          have en := hc.1 (.inr (i, true))
          change (!(f (.inr (i, true)))) = true at en
          simpa using en
    rw [eq] at hc links
    obtain ⟨orig, hv⟩ := vert.mp ⟨q, (strip q side).mp hc⟩
    exact ⟨orig, hv, (propagated p q across).mp ⟨side, links⟩⟩
  · rintro ⟨orig, hv, ha⟩
    obtain ⟨q, hq⟩ := vert.mpr ⟨orig, hv⟩
    obtain ⟨side, links⟩ := (propagated p q across).mpr ha
    obtain ⟨out, used, keep⟩ := (expand _).mpr ⟨(strip q side).mpr hq, links⟩
    exact ⟨out, used, fun u => keep (.inl (.inl u))⟩

end Cslib.Complexity.Plesnik.SlotGraph
