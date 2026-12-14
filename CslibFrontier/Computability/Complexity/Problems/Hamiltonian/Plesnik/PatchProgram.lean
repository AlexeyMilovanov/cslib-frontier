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
`e66bec0db4b21567cfb6b5411a1b718ccc0cec54`, in the
[patch program](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikPatchProgram.lean),
[template map](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikTemplateMap.lean),
and
[program chains](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikProgramChains.lean).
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

/-- Slots in template port order. The two ports of the primary coupling come first. -/
@[expose] def Patch.ports : Patch V → List (Tag V)
  | .single a => [a.1, a.2]
  | .crossing a b => [a.1, a.2, b.1, b.2]

/-- Number of original slots served by an instruction. -/
@[expose] def Patch.portCount (op : Patch V) : ℕ := op.ports.length

/-- The slot at the corresponding terminal pair of the patch template. -/
@[expose] def Patch.port (op : Patch V) (i : Fin op.portCount) : Tag V :=
  op.ports[i.val]'i.isLt

/-- Relabel the vertices of the patch's tagged slots, preserving their slot indices. -/
@[expose] def Patch.map (f : V → W) : Patch V → Patch W :=
  let tag := fun (t : Tag V) => (f t.1, t.2)
  let pair := fun (c : Coupling V) => (tag c.1, tag c.2)
  fun op => match op with
  | .single a => .single (pair a)
  | .crossing a b => .crossing (pair a) (pair b)

/-- Two consecutive patch relabellings compose on their original slot names. -/
theorem Patch.map_map {U : Type} (op : Patch V) (f : V → W) (g : W → U) :
    (op.map f).map g = op.map (g ∘ f) := by
  cases op <;> rfl

/-- Relabelling a patch preserves the order of its ports and their slot bits. -/
theorem Patch.ports_map (op : Patch V) (f : V → W) :
    (op.map f).ports = op.ports.map (fun t => (f t.1, t.2)) := by
  cases op <;> rfl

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

private theorem xor_dest_of_away [DecidableEq V] (g : SlotGraph V) (a b t : Tag V)
    (ha : t ≠ a) (hb : t ≠ b) :
    (g.xor a b).dest (.inl t.1) t.2 = .inl (g.dest t.1 t.2) := by
  rcases t with ⟨u, bit⟩
  simp [xor, encode, ha, hb]

private theorem wireAll_dest_of_away {V : Type} [DecidableEq V] (g : SlotGraph V) (n : ℕ)
    (links : Fin n → Coupling V) (t : Tag V)
    (away : ∀ i, t ≠ (links i).1 ∧ t ≠ (links i).2) :
    (wireAll g n links).dest (oldVertex n t.1) t.2 = oldVertex n (g.dest t.1 t.2) := by
  match n with
  | 0 => rfl
  | k + 1 =>
    have liftAway (i : Fin k) :
        ((Sum.inl t.1 : Sum V (Fin 8)), t.2) ≠ (liftPair (links i.succ)).1 ∧
        ((Sum.inl t.1 : Sum V (Fin 8)), t.2) ≠ (liftPair (links i.succ)).2 := by
      have h := away i.succ
      rcases hh : links i.succ with ⟨⟨a, sa⟩, ⟨b, sb⟩⟩
      simpa only [hh, liftPair, ne_eq, Prod.ext_iff, Sum.inl.injEq] using h
    have tail := wireAll_dest_of_away (g.xor (links 0).1 (links 0).2) k
      (fun i => liftPair (links i.succ)) (.inl t.1, t.2) liftAway
    exact tail.trans (congrArg (oldVertex k)
      (xor_dest_of_away g (links 0).1 (links 0).2 t (away 0).1 (away 0).2))

/-- Slots outside a patch retain their destinations through installation. -/
theorem install_dest_of_not_replaced [DecidableEq V] (g : SlotGraph V) (op : Patch V) (t : Tag V)
    (away : t ∉ op.ports) :
    (install g op).graph.dest ((install g op).original t.1) t.2 =
      (install g op).original (g.dest t.1 t.2) := by
  cases op with
  | single a =>
    have h : t ≠ a.1 ∧ t ≠ a.2 := by simpa [Patch.ports] using away
    exact xor_dest_of_away g a.1 a.2 t h.1 h.2
  | crossing a b =>
    simp only [Patch.ports, List.mem_cons, List.not_mem_nil, or_false, not_or] at away
    let tag : Tag (Core V) := (.inl (.inl t.1), t.2)
    have hmini (i : Fin 5) : tag ≠ (mini b i).1 ∧ tag ≠ (mini b i).2 := by
      rcases (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i with
        rfl | rfl | rfl | rfl | rfl
      · simpa [tag, mini, Prod.ext_iff] using away.2.2.1
      · simp [tag, mini]
      · simp [tag, mini]
      · simp [tag, mini, show (3 : Fin 5).val = 3 from rfl]
      · simpa [tag, mini, Prod.ext_iff, show (4 : Fin 5).val = 4 from rfl] using away.2.2.2
    have core : (crossCore g a).dest tag.1 tag.2 = .inl (.inl (g.dest t.1 t.2)) := by
      change Sum.inl ((g.xor a.1 a.2).dest (.inl t.1) t.2) = _
      rw [xor_dest_of_away g a.1 a.2 t away.1 away.2.1]
    exact (wireAll_dest_of_away (crossCore g a) 5 (mini b) tag hmini).trans
      (congrArg (oldVertex 5) core)

/-- Installing one patch preserves every original slot's enabled flag. -/
theorem install_enabled [DecidableEq V] (g : SlotGraph V) (op : Patch V)
    (v : V) (b : Bool) :
    (install g op).graph.enabled ((install g op).original v) b = g.enabled v b := by
  cases op with
  | single _ => rfl
  | crossing c d => exact wireAll_enabled_old (crossCore g c) 5 (mini d) _ b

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

/-- Registering more patches preserves the enabled flags of every original slot. -/
theorem patchProgram_enabled {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (ops : List (Patch V)) (v : W) (b : Bool) :
    (patchProgram g loc ops).graph.enabled ((patchProgram g loc ops).original v) b =
      g.enabled v b := by
  match ops with
  | [] => rfl
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact (patchProgram_enabled step.graph (step.original ∘ loc) rest (step.original v) b).trans
      (install_enabled g (op.map loc) v b)

/-- Injective relabelling preserves and reflects whether a patch uses a slot. -/
theorem Patch.mem_ports_map_iff {f : V → W} (hf : Function.Injective f)
    (op : Patch V) (t : Tag V) :
    (f t.1, t.2) ∈ (op.map f).ports ↔ t ∈ op.ports := by
  cases op <;> simp [Patch.ports, Patch.map, Prod.ext_iff, hf.eq_iff]

/-- A slot untouched by every instruction retains its destination through the program. -/
theorem patchProgram_dest_of_not_replaced {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (ops : List (Patch V)) (t : Tag W)
    (away : ∀ op ∈ ops, t ∉ (op.map loc).ports) :
    (patchProgram g loc ops).graph.dest ((patchProgram g loc ops).original t.1) t.2 =
      (patchProgram g loc ops).original (g.dest t.1 t.2) := by
  match ops with
  | [] => rfl
  | op :: rest =>
    let a := install g (op.map loc)
    let _ := a.decEq
    have step := install_dest_of_not_replaced g (op.map loc) t (away _ (by simp))
    have restAway (p : Patch V) (hp : p ∈ rest) :
        (a.original t.1, t.2) ∉ (p.map (a.original ∘ loc)).ports := by
      rw [← Patch.map_map, Patch.mem_ports_map_iff (fun _ _ => a.injective)]
      exact away _ (List.mem_cons_of_mem _ hp)
    have ih := patchProgram_dest_of_not_replaced a.graph (a.original ∘ loc) rest
      (a.original t.1, t.2) restAway
    exact ih.trans (congrArg (patchProgram a.graph (a.original ∘ loc) rest).original step)

/-- Include the vertices of a patch program in the program with more patches appended. -/
@[expose] def patchProgramInclusion {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (before after : List (Patch V)) :
    (patchProgram g loc before).Vertex → (patchProgram g loc (before ++ after)).Vertex :=
  match before with
  | [] => (patchProgram g loc after).original
  | op :: rest =>
    let step := install g (op.map loc)
    letI := step.decEq
    patchProgramInclusion step.graph (step.original ∘ loc) rest after

/-- Appending patches preserves distinct vertices of the prefix. -/
theorem patchProgramInclusion_injective {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (before after : List (Patch V)) :
    Function.Injective (patchProgramInclusion g loc before after) := by
  match before with
  | [] => exact fun _ _ => (patchProgram g loc after).injective
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact patchProgramInclusion_injective step.graph (step.original ∘ loc) rest after

/-- The prefix inclusion sends an original vertex to the same original vertex of the
complete program. -/
theorem patchProgramInclusion_original {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (before after : List (Patch V)) (v : W) :
    patchProgramInclusion g loc before after ((patchProgram g loc before).original v) =
      (patchProgram g loc (before ++ after)).original v := by
  match before with
  | [] => rfl
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact patchProgramInclusion_original step.graph (step.original ∘ loc) rest after
      (step.original v)

/-- The suffix preserves all slot flags of vertices already present after the prefix. -/
theorem patchProgramInclusion_enabled {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (before after : List (Patch V)) (v : (patchProgram g loc before).Vertex)
    (s : Bool) :
    let incl := patchProgramInclusion g loc before after
    (patchProgram g loc (before ++ after)).graph.enabled (incl v) s =
      (patchProgram g loc before).graph.enabled v s := by
  match before with
  | [] => exact patchProgram_enabled g loc after v s
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact patchProgramInclusion_enabled step.graph (step.original ∘ loc) rest after v s

/-- A slot at the prefix stage retains its destination if the suffix never replaces it. -/
theorem patchProgramInclusion_dest_of_not_replaced {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (before after : List (Patch V)) (t : Tag (patchProgram g loc before).Vertex)
    (untouched : ∀ op ∈ after, t ∉ (op.map ((patchProgram g loc before).original ∘ loc)).ports) :
    let incl := patchProgramInclusion g loc before after
    (patchProgram g loc (before ++ after)).graph.dest (incl t.1) t.2 =
      incl ((patchProgram g loc before).graph.dest t.1 t.2) := by
  match before with
  | [] => exact patchProgram_dest_of_not_replaced g loc after t untouched
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact patchProgramInclusion_dest_of_not_replaced step.graph (step.original ∘ loc)
      rest after t untouched

-- The alternate slot at a replaced source can still go straight to its old destination.
private example (g : SlotGraph (Fin 2)) :
    let op : Patch (Fin 2) := .single ((0, false), (1, false))
    let out := install g op
    out.graph.dest (out.original 0) true = out.original (g.dest 0 true) :=
  install_dest_of_not_replaced g _ (0, true) (by simp [Patch.ports])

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
