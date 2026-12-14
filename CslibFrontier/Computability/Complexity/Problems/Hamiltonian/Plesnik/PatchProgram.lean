/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.CrossedPair

/-!
# Applying a sequence of gadget replacements

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikPatchProgram.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.SlotGraph

variable {A V W : Type} {n : ℕ}

/-- A planar instruction adds either an isolated XOR or two crossing XOR
    constraints using the planar Figure 5 patch. All names refer to slots of
    the original skeleton, even after many other insertions. -/
inductive Patch (V : Type)
  | single (a : Coupling V)
  | crossing (vertical across : Coupling V)

/-- Number of original slots served by an instruction. -/
@[expose] def Patch.portCount : Patch V → ℕ
  | .single _ => 2
  | .crossing _ _ => 4

/-- Relabel the vertices of the patch's tagged slots, preserving their slot indices. -/
@[expose] def Patch.map (f : V → W) : Patch V → Patch W :=
  let tag := fun (t : Tag V) => (f t.1, t.2)
  let pair := fun (c : Coupling V) => (tag c.1, tag c.2)
  fun op => match op with
  | .single a => .single (pair a)
  | .crossing a b => .crossing (pair a) (pair b)

/-- The primary coupling of the patch names two distinct slot tags. -/
@[expose] def Patch.Valid : Patch V → Prop
  | .single a | .crossing a _ => a.1 ≠ a.2

/-- The slot selection satisfies every coupling specified by the patch. -/
@[expose] def Patch.Satisfied (p : V → Bool) : Patch V → Prop
  | .single a => agrees p a
  | .crossing a b => agrees p a ∧ agrees p b

/-- A patched slot graph together with the inclusion of the original vertices. -/
structure Expansion (V : Type) where
  /-- The vertex type after expansion. -/
  Vertex : Type
  /-- The expanded slot graph. -/
  graph : SlotGraph Vertex
  /-- Include a vertex of the original graph in the expansion. -/
  original : V → Vertex
  injective : ∀ {u v}, original u = original v → u = v
  /-- Decidable equality on the expanded vertices. -/
  decEq : DecidableEq Vertex

theorem old_injective {V : Type} (n : Nat) {u v : V} (h : oldVertex n u = oldVertex n v) : u = v
  := by
  match n with
  | 0 => exact h
  | n + 1 => exact Sum.inl.inj (old_injective n h)

/-- Install one patch, retaining an inclusion of the original vertices. -/
@[expose] def install [DecidableEq V] (g : SlotGraph V) : Patch V → Expansion V
  | .single a => ⟨_, g.xor a.1 a.2, Sum.inl, Sum.inl.inj, inferInstance⟩
  | .crossing a b => ⟨_, crossed g a b, crossedOld,
    fun eq => Sum.inl.inj (Sum.inl.inj (old_injective 5 eq)), inferInstance⟩

theorem install_fixed [DecidableEq V] (g : SlotGraph V) (op : Patch V) (valid : op.Valid) (p : V
  → Bool) :
    let out := install g op
    (∃ q, out.graph.Uses q ∧ ∀ u, q (out.original u) = p u) ↔ g.Uses p ∧ op.Satisfied p := by
  cases op with
  | single a =>
    change (∃ q, (g.xor a.1 a.2).Uses q ∧ ∀ u, q (.inl u) = p u) ↔
      g.Uses p ∧ agrees p a
    constructor
    · rintro ⟨q, run, keep⟩
      let tail := fun i : Fin 8 => q (.inr i)
      have eq : q = Sum.elim p tail := funext (fun z => by cases z <;> first | exact keep _ | rfl)
      exact (xor_fixed_iff g _ _ valid p).mp ⟨tail, eq ▸ run⟩
    · intro h
      obtain ⟨tail, used⟩ := (xor_fixed_iff g _ _ valid p).mpr h
      exact ⟨Sum.elim p tail, used, fun _ => rfl⟩
  | crossing a b => exact crossed_fixed_iff g a b valid p

/-- Injectively relabelling a patch preserves distinctness of its primary slots. -/
theorem map_valid (f : V → W) (inj : ∀ {a b}, f a = f b → a = b) (op : Patch V) (v :
  op.Valid) :
    (op.map f).Valid := by
  cases op <;> intro same <;> apply v
  all_goals exact Prod.ext (inj (congrArg Prod.fst same)) (congrArg (Prod.snd : Tag W → Bool) same)

private theorem map_sat (f : V → W) (p : W → Bool) (op : Patch V) :
    (op.map f).Satisfied p ↔ op.Satisfied (p ∘ f) := by cases op <;> rfl

/-- Install patches in order, resolving their tags through the current inclusion of the host. -/
@[expose]
def patchProgram {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W) : List (Patch V) →
  Expansion W
  | [] => ⟨_, g, id, fun e => e, inferInstance⟩
  | op :: rest =>
    let a := install g (op.map loc)
    letI := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) rest
    ⟨b.Vertex, b.graph, b.original ∘ a.original, fun eq => a.injective (b.injective eq), b.decEq⟩

theorem patchProgram_fixed {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (inj : ∀ {a b}, loc a = loc b → a = b) (ops : List (Patch V)) (valid : ∀ op ∈ ops,
      op.Valid) (p : W → Bool) :
    let out := patchProgram g loc ops
    (∃ q, out.graph.Uses q ∧ ∀ u, q (out.original u) = p u) ↔ g.Uses p ∧ ∀ op ∈ ops,
      op.Satisfied (p ∘ loc) := by
  match ops with
  | [] =>
    constructor
    · rintro ⟨q, h, keep⟩; have eq : q = p := funext keep;exact ⟨eq ▸ h, by simp⟩
    · rintro ⟨h, _⟩;exact ⟨p, h, fun _ => rfl⟩
  | op :: ops =>
    let a := install g (op.map loc)
    let _ := a.decEq
    let b := patchProgram a.graph (a.original ∘ loc) ops
    have first := install_fixed g (op.map loc) (map_valid loc inj _ (valid _ (by simp))) p
    have ihResult (q : a.Vertex → Bool) := patchProgram_fixed a.graph (a.original ∘ loc)
      (fun {_ _} eq => inj (a.injective eq)) ops (fun t ht => valid t (by simp [ht])) q
    constructor
    · rintro ⟨out, used, keep⟩
      let q := fun t => out (b.original t)
      obtain ⟨ua, rest⟩ := (ihResult q).mp ⟨out, used, fun _ => rfl⟩
      have fix : ∀ u, q (a.original u) = p u := keep
      obtain ⟨base, yes⟩ := first.mp ⟨q, ua, fix⟩
      have eq : q ∘ a.original ∘ loc = p ∘ loc := funext (fun u => fix (loc u))
      exact ⟨base, List.forall_mem_cons.mpr ⟨(map_sat loc p op).mp yes, eq ▸ rest⟩⟩
    · rintro ⟨base, all⟩
      obtain ⟨yes, more⟩ := List.forall_mem_cons.mp all
      obtain ⟨q, used, keep⟩ := first.mpr ⟨base, (map_sat loc p op).mpr yes⟩
      have eq : q ∘ a.original ∘ loc = p ∘ loc := funext (fun u => keep (loc u))
      obtain ⟨out, finish, stable⟩ := (ihResult q).mpr ⟨used, eq ▸ more⟩
      exact ⟨out, finish, fun u => (stable (a.original u)).trans (keep u)⟩

end Cslib.Complexity.Plesnik.SlotGraph
