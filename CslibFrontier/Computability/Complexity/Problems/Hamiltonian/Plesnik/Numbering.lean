/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routed
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# Numbering the vertices of the routed graph

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikNumbering.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {V W : Type} {m n r k : ℕ}
open SlotGraph

/-- Executable dense vertex names with inverse functions verified at both ends. -/
structure Numbering (V : Type) where
  /-- The number of vertex labels. -/
  size : Nat
  /-- Assign an ordinal label to a vertex. -/
  encode : V → Fin size
  /-- Recover a vertex from its ordinal label. -/
  decode : Fin size → V
  left : ∀ v, decode (encode v) = v
  right : ∀ i, encode (decode i) = i

namespace Numbering

/-- Use the existing ordinal labels of `Fin n`. -/
@[expose] def fin (n : Nat) : Numbering (Fin n) := ⟨n, id, id, fun _ => rfl, fun _ => rfl⟩

/-- Number the left summand first, then the right summand. -/
@[expose] def sum (a : Numbering V) (b : Numbering W) : Numbering (Sum V W) where
  size := a.size + b.size
  encode := Sum.elim (fun v => (a.encode v).castAdd b.size)
    (fun w => Fin.natAdd a.size (b.encode w))
  decode := Fin.addCases (fun i => Sum.inl (a.decode i)) (fun j => Sum.inr (b.decode j))
  left := by rintro (v|w) <;> simp [a.left, b.left]
  right := Fin.addCases (fun i => by simp [a.right]) (fun j => by simp [b.right])

/-- Number the two ends of each of the four relay pairs consecutively. -/
@[expose] def fourPairs : Numbering (Fin 4 × Bool) where
  size := 8
  encode z := ⟨2 * z.1.val + (if z.2 then 1 else 0), by split <;> omega⟩
  decode i := (⟨i.val/2, by omega⟩, i.val % 2 == 1)
  left := by
    rintro ⟨i, b⟩
    exact (by decide : ∀ (k : Fin 4) (s : Bool),
      ((⟨(2 * k.val + (if s then 1 else 0))/2, by split <;> omega⟩ : Fin 4),
        (2 * k.val + (if s then 1 else 0)) % 2 == 1) = (k, s)) i b
  right := by decide

/-- Number the repeated stations in order, followed by the final station. -/
@[expose] def line (a : Numbering V) (b : Numbering W) : (k : Nat) → Numbering (Station.Line V W k)
  | 0 => b
  | k + 1 => a.sum (line a b k)

theorem line_size (a : Numbering V) (b : Numbering W) (k : Nat) :
    (line a b k).size = k * a.size + b.size := by
  induction k with
  | zero => simp [line]
  | succ k ih => change a.size + (line a b k).size = (_ + 1) * _ + _; rw [ih, Nat.succ_mul];omega

/-- Number vertices of the base graph in station order. -/
@[expose] def baseNumbering (m r n : Nat) : Numbering (Base.Vertex m r n) :=
  let pair := (fin 2).sum (fin 2)
  line (fin 24) (line (fin 2) (line pair pair n) r) m

theorem base_size (m r n : Nat) : (baseNumbering m r n).size = 24 * m + 2 * r + 4 * n + 4 := by
  simp only [baseNumbering, line_size, sum, fin];omega

private theorem encode_line_cell (a : Numbering V) (b : Numbering W) (count : ℕ)
    (i : Fin count) (v : V) :
    ((line a b count).encode (Station.atCell count i v)).val =
      i.val * a.size + (a.encode v).val := by
  induction count with
  | zero => exact Fin.elim0 i
  | succ count ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (a.encode v).val = 0 * a.size + (a.encode v).val
      simp
    · change a.size + ((line a b count).encode (Station.atCell count j v)).val = _
      rw [ih]
      simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm]

private theorem encode_line_tail (a : Numbering V) (b : Numbering W) (count : ℕ) (v : W) :
    ((line a b count).encode (Station.atTail count v)).val =
      count * a.size + (b.encode v).val := by
  induction count with
  | zero => simp [line, Station.atTail]
  | succ count ih =>
    change a.size + ((line a b count).encode (Station.atTail count v)).val = _
    rw [ih, Nat.succ_mul]
    omega

/-- The numeric slot source of a clause position, relay, or signed variable. -/
@[expose] def branchNumber : Base.Branch m r n → ℕ
  | .literal c i => 24 * c.val + (ThreeOr.site i).val
  | .relay j => 24 * m + 2 * j.val
  | .variable x positive => 24 * m + 2 * r + 4 * x.val + if positive then 0 else 2
  | .spare positive => 24 * m + 2 * r + 4 * n + if positive then 0 else 2

/-- The arithmetic slot labels agree with the typed base numbering. -/
theorem encode_baseVertex (v : Base.Branch m r n) :
    ((baseNumbering m r n).encode (Base.vertex v)).val = branchNumber v := by
  cases v with
  | literal c i =>
    simp [baseNumbering, Base.vertex, branchNumber, encode_line_cell, fin, Nat.mul_comm]
  | relay j =>
    simp [baseNumbering, Base.vertex, branchNumber, encode_line_tail, encode_line_cell,
      fin, Nat.mul_comm]
  | «variable» x positive =>
    cases positive <;>
      simp [baseNumbering, Base.vertex, branchNumber, encode_line_tail, encode_line_cell,
        Base.pairSite, sum, fin, Nat.mul_comm, Nat.add_assoc]
  | spare positive =>
    cases positive <;>
      simp [baseNumbering, Base.vertex, branchNumber, encode_line_tail, Base.pairSite, sum,
        fin, Nat.mul_comm, Nat.add_assoc]

/-- Both slots at a variable station's source originally lead to the next label,
the exit of that signed station. -/
theorem encode_baseVariable_dest (x : Fin n) (positive slot : Bool) :
    let v : Base.Branch m r n := .variable x positive
    let g := Base.base m r n
    ((baseNumbering m r n).encode (g.dest (Base.vertex v) slot)).val =
      branchNumber v + 1 := by
  let pair := Base.varPair
  let tail := Station.line pair pair n
  let mid := Station.line doubleStation tail r
  let w := Base.pairSite positive
  have h : w ≠ pair.exit := by cases positive <;> decide
  obtain ⟨target, nontail⟩ := Station.internal_atCell pair pair n x w slot h
  obtain ⟨targetMid, nonmid⟩ := Station.internal_atTail doubleStation tail r _ slot nontail
  obtain ⟨targetOuter, nonexit⟩ :=
    Station.internal_atTail ThreeOr.clauseStation mid m _ slot nonmid
  change mid.dest (Station.atTail r (Station.atCell n x w)) slot =
    Station.atTail r (tail.dest (Station.atCell n x w) slot) at targetMid
  change tail.dest (Station.atCell n x w) slot =
    Station.atCell n x (pair.dest w slot) at target
  let num := baseNumbering m r n
  change (num.encode
    ((Station.line ThreeOr.clauseStation mid m).close.dest
      (Station.atTail m (Station.atTail r (Station.atCell n x w))) slot)).val = _
  rw [show (Station.line ThreeOr.clauseStation mid m).close.dest
      (Station.atTail m (Station.atTail r (Station.atCell n x w))) slot =
        Station.atTail m (Station.atTail r (Station.atCell n x (pair.dest w slot))) by
    simp only [Station.close, nonexit, ite_false, targetOuter, targetMid, target]]
  have localLabel :
      (((fin 2).sum (fin 2)).encode (pair.dest w slot)).val =
        (if positive then 0 else 2) + 1 := by cases positive <;> rfl
  simp only [num, baseNumbering, encode_line_tail, encode_line_cell, branchNumber]
  rw [localLabel]
  change m * 24 + (r * 2 + (x.val * 4 + ((if positive then 0 else 2) + 1))) = _
  omega

/-- Extend a numbering by eight consecutive labels for each expansion. -/
@[expose] def expandedNumbering {V : Type} (a : Numbering V) : (n : Nat) → Numbering (expanded n V)
  | 0 => a
  | n + 1 => expandedNumbering (a.sum (fin 8)) n

theorem expanded_size {V : Type} (a : Numbering V) (n : Nat) :
    (expandedNumbering a n).size = a.size + 8 * n := by
  match n with
  | 0 => simp [expandedNumbering]
  | k + 1 =>
    have ih := expanded_size (a.sum (fin 8)) k
    change (expandedNumbering (a.sum (fin 8)) k).size = _
    rw [ih];change a.size + 8 + 8 * k = _;omega

/-- Extend the existing numbering to the new vertices of one gadget patch. -/
@[expose] def installNumbering [DecidableEq V] (g : SlotGraph V) (a : Numbering V) :
    (op : Patch V) → Numbering (install g op).Vertex
  | .single _ => a.sum (fin 8)
  | .crossing _ _ => expandedNumbering ((a.sum (fin 8)).sum fourPairs) 5

private theorem expandedNumbering_old_val {V : Type} (a : Numbering V) (k : ℕ) (v : V) :
    ((expandedNumbering a k).encode (oldVertex k v)).val = (a.encode v).val := by
  match k with
  | 0 => rfl
  | k + 1 => exact expandedNumbering_old_val (a.sum (fin 8)) k (.inl v)

/-- A vertex keeps its numerical label when a patch is installed. -/
theorem installNumbering_old_val [DecidableEq V] (g : SlotGraph V) (a : Numbering V)
    (op : Patch V) (v : V) :
    ((installNumbering g a op).encode ((install g op).original v)).val = (a.encode v).val := by
  cases op
  · rfl
  · exact expandedNumbering_old_val ((a.sum (fin 8)).sum fourPairs) 5 (.inl (.inl v))

/-- The number of fresh vertices introduced by a patch. -/
@[expose] def added : Patch V → Nat
  | .single _ => 8
  | .crossing _ _ => 56

theorem install_size [DecidableEq V] (g : SlotGraph V) (a : Numbering V) (op : Patch V) :
    (installNumbering g a op).size = a.size + added op := by
  cases op with
  | single _ => rfl
  | crossing _ _ => rw [installNumbering, expanded_size];rfl

/-- Extend a numbering through a patch program in installation order. -/
@[expose] def program {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W) (a : Numbering W) :
    (ops : List (Patch V)) → Numbering (patchProgram g loc ops).Vertex
  | [] => a
  | op :: ops =>
    let step := install g (op.map loc)
    letI := step.decEq
    program step.graph (step.original ∘ loc) (installNumbering g a (op.map loc)) ops

theorem program_size {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (a : Numbering W) (ops : List (Patch V)) :
    (program g loc a ops).size = a.size + (ops.map added).sum := by
  match ops with
  | [] => simp [program]
  | op :: ops =>
    let step := install g (op.map loc)
    let _ := step.decEq
    have ih := program_size step.graph (step.original ∘ loc) (installNumbering g a (op.map loc)) ops
    change (program step.graph _ _ ops).size = _
    rw [ih, install_size];cases op <;> simp [Patch.map, added, Nat.add_assoc]

/-- Installing a program appends vertex labels. Every original vertex keeps its number,
so a program's slots can be named by their initial numbers. -/
theorem program_old_val {W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (ops : List (Patch V)) (v : W) :
    ((program g loc a ops).encode ((patchProgram g loc ops).original v)).val =
      (a.encode v).val := by
  match ops with
  | [] => rfl
  | op :: ops =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact (program_old_val step.graph (step.original ∘ loc)
      (installNumbering g a (op.map loc)) ops (step.original v)).trans
      (installNumbering_old_val g a (op.map loc) v)

/-- Consecutive numbering keeps the label of every vertex already present after the prefix. -/
theorem program_prefix_val {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (before after : List (Patch V))
    (v : (patchProgram g loc before).Vertex) :
    ((program g loc a (before ++ after)).encode (patchProgramInclusion g loc before after v)).val =
      ((program g loc a before).encode v).val := by
  match before with
  | [] => exact program_old_val g loc a after v
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact program_prefix_val step.graph (step.original ∘ loc)
      (installNumbering g a (op.map loc)) rest after v

/-- A slot added in the prefix keeps its destination. Every suffix operation names only
original vertices, whose labels are below the initial numbering size. -/
theorem program_prefix_fresh_dest {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (before after : List (Patch V))
    (t : Tag (patchProgram g loc before).Vertex)
    (fresh : a.size ≤ ((program g loc a before).encode t.1).val) :
    let incl := patchProgramInclusion g loc before after
    (patchProgram g loc (before ++ after)).graph.dest (incl t.1) t.2 =
      incl ((patchProgram g loc before).graph.dest t.1 t.2) := by
  apply patchProgramInclusion_dest_of_not_replaced
  intro op _ hit
  rw [Patch.ports_map] at hit
  obtain ⟨u, _, eq⟩ := List.mem_map.mp hit
  have ht : (patchProgram g loc before).original (loc u.1) = t.1 := congrArg Prod.fst eq
  have old := program_old_val g loc a before (loc u.1)
  rw [ht] at old
  have h := (a.encode (loc u.1)).isLt
  omega

/-- Replace the vertices of a slot graph with their assigned ordinal labels. -/
@[expose] def renumber (num : Numbering V) (g : SlotGraph V) : SlotGraph (Fin num.size) where
  root := num.encode g.root
  dest i b := num.encode (g.dest (num.decode i) b)
  enabled i b := g.enabled (num.decode i) b

/-- In the numbered result of a patch program, an untouched original slot still
points to its destination's original label. -/
theorem program_old_dest_of_not_replaced {W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (ops : List (Patch V)) (t : Tag W)
    (unchanged : ∀ op ∈ ops, t ∉ (op.map loc).ports) :
    let out := patchProgram g loc ops
    let num := program g loc a ops
    ((num.renumber out.graph).dest (num.encode (out.original t.1)) t.2).val =
      (a.encode (g.dest t.1 t.2)).val := by
  simp only [renumber, (program g loc a ops).left]
  rw [patchProgram_dest_of_not_replaced g loc ops t unchanged]
  exact program_old_val g loc a ops (g.dest t.1 t.2)

/-- Renumbering before an XOR installation agrees with appending the eight names
to the original numbering after installation. -/
theorem renumber_xor [DecidableEq V] (num : Numbering V) (g : SlotGraph V) (a b : Tag V) :
    (num.sum (fin 8)).renumber (g.xor a b) =
      ((fin num.size).sum (fin 8)).renumber
        ((num.renumber g).xor (num.encode a.1, a.2) (num.encode b.1, b.2)) := by
  let tag (t : Tag V) : Tag (Fin num.size) := (num.encode t.1, t.2)
  have tag_eq (u : Fin num.size) (s : Bool) (t : Tag V) :
      (u, s) = tag t ↔ (num.decode u, s) = t := by
    rcases t with ⟨v, side⟩
    have h : u = num.encode v ↔ num.decode u = v :=
      ⟨fun eq => (congrArg num.decode eq).trans (num.left v),
        fun eq => (num.right u).symm.trans (congrArg num.encode eq)⟩
    simp [tag, h]
  have out_eq (i : Fin 8) (s : Bool) :
      ((num.sum (fin 8)).encode ((g.xor a b).dest (.inr i) s)).val =
        (((fin num.size).sum (fin 8)).encode
          (((num.renumber g).xor (tag a) (tag b)).dest (.inr i) s)).val := by
    have port_dest (q : Bool) :
        (num.renumber g).dest (port (tag a) (tag b) q).1 (port (tag a) (tag b) q).2 =
          num.encode (g.dest (port a b q).1 (port a b q).2) := by
      cases q <;> simp [port, tag, renumber, num.left]
    simp only [SlotGraph.xor, port_dest]
    fin_cases i <;> cases s <;> rfl
  have old_eq (u : Fin num.size) (s : Bool) :
      ((num.sum (fin 8)).encode ((g.xor a b).dest (.inl (num.decode u)) s)).val =
        (((fin num.size).sum (fin 8)).encode
          (((num.renumber g).xor (tag a) (tag b)).dest (.inl u) s)).val := by
    simp only [SlotGraph.xor, SlotGraph.encode, tag_eq, renumber]
    split_ifs <;> rfl
  let left : SlotGraph (Fin (num.size + 8)) := (num.sum (fin 8)).renumber (g.xor a b)
  let right : SlotGraph (Fin (num.size + 8)) :=
    ((fin num.size).sum (fin 8)).renumber ((num.renumber g).xor (tag a) (tag b))
  change left = right
  apply SlotGraph.ext
  · rfl
  · funext u s
    apply Fin.ext
    refine Fin.addCases (motive := fun i => (left.dest i s).val = (right.dest i s).val)
      (fun i => ?_) (fun i => ?_) u
    · simpa only [left, right, renumber, sum, fin, Fin.addCases_left, id_eq] using old_eq i s
    · simpa only [left, right, renumber, sum, fin, Fin.addCases_right, id_eq] using out_eq i s
  · funext u s
    refine Fin.addCases (motive := fun i => left.enabled i s = right.enabled i s)
      (fun i => ?_) (fun i => ?_) u
    · simp only [left, right, renumber, sum, fin, Fin.addCases_left, id_eq, SlotGraph.xor]
    · simp only [left, right, renumber, sum, fin, Fin.addCases_right, id_eq, SlotGraph.xor]

private theorem mapTour {V W} {D : V → V → Prop} {E : W → W → Prop} (f : V → W) (g : W → V)
    (left : ∀ u, g (f u) = u) (right : ∀ v, f (g v) = v) (lift : ∀ u v, D u v → E (f u) (f v))
    {root : V} (h : Tour.HamiltonianCycle D root) : Tour.HamiltonianCycle E (f root) := by
  obtain ⟨xs, r, nd, all⟩ := h
  have steps {u : V} {ys : List V} (w : Tour.TourSteps D root u ys) :
      Tour.TourSteps E (f root) (f u) (ys.map f) := by
    induction w with
    | close e => exact .close (lift _ _ e)
    | hop e _ ih => exact .hop (lift _ _ e) ih
  exact ⟨xs.map f, steps r, nd.map (fun {_ _} eq => by simpa [left] using congrArg g eq),
    fun v => List.mem_map.mpr ⟨g v, all _, right v⟩⟩

theorem renumber_cycle (num : Numbering V) (g : SlotGraph V) :
    Tour.HamiltonianCycle (renumber num g).adj (renumber num g).root ↔
      Tour.HamiltonianCycle g.adj g.root := by
  constructor
  · intro cert
    have e (u v) (ok : (renumber num g).adj u v) : g.adj (num.decode u) (num.decode v) := by
      obtain ⟨b, allowed, dest⟩ := ok
      exact ⟨b, allowed, by simpa [renumber, num.left] using congrArg num.decode dest⟩
    simpa [renumber, num.left] using mapTour num.decode num.encode num.right num.left e cert
  · exact mapTour num.encode num.decode num.left num.right (by
      rintro u v ⟨b, h, r⟩
      exact ⟨b, by simpa [renumber, num.left], by simp [renumber, num.left, r]⟩)

end Numbering
namespace Layout

/-- The ordinal numbering obtained by extending the base numbering through the routed patches. -/
@[expose] def numbering (F : Formula n) : Numbering (routedGraph F).Vertex :=
  Numbering.program (Base.base F.length (relayNames F).length n) Base.vertex
    (Numbering.baseNumbering F.length (relayNames F).length n) (routedProgram F)

/-- Every original branch retains its arithmetic source label through the entire patch program. -/
theorem numbered_branch (F : Formula n) (v : Name F) :
    ((numbering F).encode ((routedGraph F).original (Base.vertex v))).val =
      Numbering.branchNumber v :=
  (Numbering.program_old_val _ _ _ _ _).trans (Numbering.encode_baseVertex v)

/-- The routed slot graph expressed with its assigned ordinal labels. -/
@[expose] def numberedGraph (F : Formula n) := (numbering F).renumber (routedGraph F).graph

theorem numbered_hamiltonian (F : Formula n) :
    Tour.HamiltonianCycle (numberedGraph F).adj (numberedGraph F).root ↔ ∃ v, satisfies v F :=
  ((numbering F).renumber_cycle _).trans (routed_hamiltonian F)

theorem exact_size (F : Formula n) :
    (numbering F).size = 24 * F.length + 2 * (relayNames F).length + 4 * n + 4 +
      ((routedProgram F).map Numbering.added).sum :=
  (Numbering.program_size _ _ _ _).trans (by rw [Numbering.base_size])

end Layout
end Cslib.Complexity.Plesnik
