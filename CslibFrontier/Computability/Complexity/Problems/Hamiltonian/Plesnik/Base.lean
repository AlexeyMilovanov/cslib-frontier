/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.StationLine
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.StagePatterns
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchProgram

/-!
# The clause, relay and variable stations of the host tour

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikBase.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.Base

variable {V W : Type} {m n r k : ℕ}
open Station SlotGraph

/-- The vertices of the two double stations for a variable's two signs. -/
abbrev Pair := Sum (Fin 2) (Fin 2)
/-- A variable station formed by joining its positive and negative branches in that order. -/
@[expose] def varPair : Station Pair := doubleStation.append doubleStation

/-- The entry vertex of the branch for the requested sign. -/
@[expose] def pairSite (s : Bool) : Pair := if s then .inl 0 else .inr 0
private def pairPick (f : Bool → Bool) : Pair → Bool :=
  Sum.elim (fun i => (i == 0) && f true) (fun i => (i == 0) && f false)

private theorem pair_uses (f : Bool → Bool) : varPair.Uses (pairPick f) := by
  apply (append_iff doubleStation doubleStation _ _).mpr
  exact ⟨(double_iff _).mpr rfl, (double_iff _).mpr rfl⟩

private theorem pair_bits (f : Bool → Bool) (s : Bool) : pairPick f (pairSite s) = f s := by
  cases s <;> rfl

/-- Vertices of the variable stations followed by the spare pair. -/
abbrev Tail (n : Nat) := Line Pair Pair n
/-- Vertices of the relay stations followed by the variable stations and spare pair. -/
abbrev Middle (r n : Nat) := Line (Fin 2) (Tail n) r
/-- Vertices of the clause stations, relay stations, variable stations and spare pair. -/
abbrev Vertex (m r n : Nat) := Line (Fin 24) (Middle r n) m

/-- The two terminal double stations are a fresh unused variable. This leaves
    a nonempty cyclic skeleton even when the formula has no clauses or variables. -/
@[expose] def base (m r n : Nat) : SlotGraph (Vertex m r n) :=
  (line ThreeOr.clauseStation (line doubleStation (line varPair varPair n) r) m).close

/-- Labels for the selectable branches of the clause, relay, variable and spare stations. -/
inductive Branch (m r n : Nat)
  | literal (clause : Fin m) (place : Fin 3)
  | relay (station : Fin r)
  | variable (name : Fin n) (positive : Bool)
  | spare (positive : Bool)
deriving DecidableEq, Repr

/-- The signed branch in a variable pair, with the last pair reserved for the spare. -/
@[expose] def signedVariable (i : Fin (n + 1)) (positive : Bool) : Branch m r n :=
  Fin.lastCases (.spare positive) (fun v => .variable v positive) i

/-- Signed branches of two different pairs are distinct. -/
theorem signedVariable_pair_eq {i j : Fin (n + 1)} {p q : Bool}
    (h : (signedVariable i p : Branch m r n) = signedVariable j q) : i = j := by
  revert h
  refine Fin.lastCases ?_ (fun x => ?_) i <;>
    refine Fin.lastCases ?_ (fun y => ?_) j
  all_goals simp [signedVariable, Fin.castSucc_inj]
  tauto

/-- The source vertex of each named branch in the base graph. -/
@[expose] def vertex : Branch m r n → Vertex m r n
  | .literal j i => atCell m j (ThreeOr.site i)
  | .relay i => atTail m (atCell r i 0)
  | .variable x s => atTail m (atTail r (atCell n x (pairSite s)))
  | .spare s => atTail m (atTail r (atTail n (pairSite s)))

/-- Every clause has at least one selected literal branch. -/
@[expose] def ClausesHold (bits : Branch m r n → Bool) : Prop :=
  ∀ j,∃ i, bits (.literal j i) = true

private theorem clause_pick (f : Fin 3 → Bool) (nonzero : ∃ i, f i = true) :
    ∃ p, ThreeOr.clauseStation.Uses p ∧ ∀ i, p (ThreeOr.site i) = f i := by
  have tab : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  obtain ⟨i, yes⟩ := nonzero
  have someBit : f 0 = true ∨ f 1 = true ∨ f 2 = true := by
    rcases tab i with rfl|rfl|rfl <;> simp [yes]
  obtain ⟨w, ok, e⟩ := (ThreeOr.exact_patterns _ _ _).mpr someBit
  obtain ⟨p, h, bits⟩ := ThreeOr.pick_of_path ok
  refine ⟨p, h, fun i => ?_⟩
  rw [bits, e]
  rcases tab i with rfl|rfl|rfl <;> rfl

private theorem clause_bits {p} (h : ThreeOr.clauseStation.Uses p) :
    ∃ i, p (ThreeOr.site i) = true := by
  obtain ⟨w, ok, bits⟩ := ThreeOr.path_of_pick h
  generalize eq : ThreeOr.entry w = s at bits
  obtain ⟨a, b, c⟩ := s
  rcases (ThreeOr.exact_patterns a b c).mp ⟨w, ok, eq⟩ with ha|hb|hc
  · exact ⟨0, (bits 0).symm.trans ha⟩
  · exact ⟨1, (bits 1).symm.trans hb⟩
  · exact ⟨2, (bits 2).symm.trans hc⟩

/-- At the observable slots the base graph realizes precisely arbitrary
    Boolean choices with at least one true literal position in each clause. -/
theorem base_modes (bits : Branch m r n → Bool) :
    (∃ p, (base m r n).Uses p ∧ ∀ s, p (vertex s) = bits s) ↔ ClausesHold bits := by
  constructor
  · rintro ⟨p, run, read⟩ j
    obtain ⟨cs, _⟩ := (line_iff _ _ _ _).mp ((close_iff _ _).mp run)
    obtain ⟨i, yes⟩ := clause_bits (cs j)
    exact ⟨i, (read (.literal j i)).symm.trans yes⟩
  · intro nonzero
    have cs (j : Fin m) := clause_pick (bits ∘ Branch.literal j) (nonzero j)
    let clauses := fun j => Classical.choose (cs j)
    have rows (j) := Classical.choose_spec (cs j)
    let relays := fun (i : Fin r) (v : Fin 2) => (v == 0) && bits (.relay i)
    let vars := fun x => pairPick (bits ∘ Branch.variable x)
    let spare := pairPick (bits ∘ Branch.spare)
    let tail := assign n vars spare
    let mid := assign r relays tail
    let p := assign m clauses mid
    have varOK := line_assign varPair varPair n vars spare (fun _ => pair_uses _) (pair_uses _)
    have midOK := line_assign doubleStation _ r relays tail (fun _ => (double_iff _).mpr rfl) varOK
    have all := line_assign ThreeOr.clauseStation _ m clauses mid (fun j => (rows j).1) midOK
    refine ⟨p, (close_iff _ _).mpr all,?_⟩
    intro s
    cases s with
    | literal j i => simpa [p, vertex] using (rows j).2 i
    | relay j => simp [p, vertex, mid, relays]
    | «variable» x s => simp [p, vertex, mid, tail, vars, pair_bits]
    | spare s => simp [p, vertex, mid, tail, spare, pair_bits]

/-- Both slots at each named branch of the host cycle are enabled. -/
theorem branch_enabled (v : Branch m r n) (s : Bool) :
    (base m r n).enabled (vertex v) s = true := by
  cases v with
  | literal j i =>
    simp only [base, close, vertex, enabled_atCell]
    exact (by decide : ∀ (i : Fin 3) (s : Bool),
      ThreeOr.clauseStation.enabled (ThreeOr.site i) s = true) i s
  | relay i =>
    simp only [base, close, vertex, enabled_atTail, enabled_atCell]
    rfl
  | «variable» x b =>
    simp only [base, close, vertex, enabled_atTail, enabled_atCell]
    cases b <;> rfl
  | spare b =>
    simp only [base, close, vertex, enabled_atTail]
    cases b <;> rfl

private theorem tail_inj {V W} (k : Nat) {x y : W}
    (e : atTail (V := V) k x = atTail k y) : x = y := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih (Sum.inr.inj e)

private theorem cell_inj {V W} (k : Nat) (i j : Fin k) {x y : V}
    (e : atCell (W := W) k i x = atCell k j y) : i = j ∧ x = y := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases (motive := fun i => ∀ j : Fin (k + 1),
      atCell (W := W) _ i x = atCell _ j y → i = j ∧ x = y)
      ?_ ?_ i j e
    · refine Fin.cases (fun h => ⟨rfl, Sum.inl.inj h⟩) (fun j h => nomatch h)
    · intro i
      refine Fin.cases (fun h => nomatch h) (fun j h => ?_ )
      obtain ⟨rfl, r⟩ := ih i j (Sum.inr.inj h)
      exact ⟨rfl, r⟩

private theorem cell_ne_tail {V W} (k : Nat) (i : Fin k) (x : V) (y : W) :
    atCell k i x ≠ atTail k y := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    exact Fin.cases (fun h => nomatch h) (fun i h => ih i (Sum.inr.inj h)) i

theorem vertex_inj {u v : Branch m r n} (eq : vertex u = vertex v) : u = v := by
  have places : ∀ i j : Fin 3, ThreeOr.site i = ThreeOr.site j → i = j := by decide
  have signs : ∀ a b : Bool, pairSite a = pairSite b → a = b := by decide
  cases u <;> cases v <;> dsimp only [vertex] at eq
  all_goals repeat replace eq := tail_inj _ eq
  all_goals first
    | exact (cell_ne_tail _ _ _ _ eq).elim
    | exact (cell_ne_tail _ _ _ _ eq.symm).elim
    | obtain ⟨rfl, e⟩ := cell_inj _ _ _ eq
      first | rfl | cases places _ _ e; rfl | cases signs _ _ e; rfl
    | cases signs _ _ eq; rfl

/-- A branch sourced at a clause vertex is the literal at that clause and local position. -/
theorem vertex_eq_clause {v : Branch m r n} {c : Fin m} {u : Fin 24}
    (h : vertex v = atCell m c u) : ∃ i, v = .literal c i ∧ u = ThreeOr.site i := by
  cases v with
  | literal j i =>
    obtain ⟨rfl, hu⟩ := cell_inj m j c h
    exact ⟨i, rfl, hu.symm⟩
  | relay _ | «variable» _ _ | spare _ =>
    exact (cell_ne_tail m c u _ h.symm).elim

/-- Entire graph including all XORs and crossing replacements, for any named
    program of constraints on the clause positions, relays and variable slots. -/
theorem graph_iff_modes (ops : List (Patch (Branch m r n))) (valid : ∀ op ∈ ops, op.Valid) :
    let out := patchProgram (base m r n) vertex ops
    Tour.HamiltonianCycle out.graph.adj out.graph.root ↔
      ∃ bits, ClausesHold bits ∧ ∀ op ∈ ops, op.Satisfied bits := by
  dsimp only
  rw [SlotGraph.has_choice_iff]
  constructor
  · rintro ⟨q, run⟩
    let p := q ∘ (patchProgram (base m r n) vertex ops).original
    obtain ⟨orig, checks⟩ := (patchProgram_fixed _ vertex (@vertex_inj _ _ _) ops valid p).mp
      ⟨q, run, fun _ => rfl⟩
    exact ⟨p ∘ vertex, (base_modes _).mp ⟨p, orig, fun _ => rfl⟩, checks⟩
  · rintro ⟨bits, nonzero, all⟩
    obtain ⟨p, orig, read⟩ := (base_modes bits).mpr nonzero
    have eq : p ∘ vertex = bits := funext read
    obtain ⟨q, run, _⟩ := (patchProgram_fixed _ vertex (@vertex_inj _ _ _) ops valid p).mpr
      ⟨orig, eq ▸ all⟩
    exact ⟨q, run⟩

end Cslib.Complexity.Plesnik.Base
