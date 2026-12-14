/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridVertices

/-!
# Port correspondence for the Plesník patch drawings

A tile's boundary uses independent arcs, but the arcs replaced by the same patch in the
host can share vertices. Match the ports by their slot tags and preserve both destinations
and enabled flags on the represented slots. Internal vertices keep their slots.

Adapted from [Uljaj2026RollingDie], revision
`e66bec0db4b21567cfb6b5411a1b718ccc0cec54`, in the
[port map](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikPortMorphism.lean)
and
[template correspondence](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikTemplateMap.lean).
The boundary indices follow this library's numbered tile templates.
The entry and exit proof adapts the
[template anatomy](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikProgramChains.lean#L137-L279).
-/

public section

namespace Cslib.Complexity.Plesnik.SlotGraph

variable {X Y V I : Type}

/-- A map identifying the represented outgoing slots of a template with distinct host slots.
Vertices and destinations can coincide, including when two represented slots share a source. -/
structure PortMap (X Y : Type) where
  /-- The host vertex of a template vertex. -/
  point : X → Y
  /-- The host slot bit of a template slot. -/
  bit : X → Bool → Bool
  /-- The template's represented outgoing slots. -/
  valid : Tag X → Prop
  /-- Distinct represented slots map to distinct host slots. -/
  inject : ∀ p q, valid p → valid q →
    (point p.1, bit p.1 p.2) = (point q.1, bit q.1 q.2) → p = q

/-- The host slot corresponding to a template slot. -/
@[expose] def PortMap.tag (M : PortMap X Y) (t : Tag X) : Tag Y :=
  (M.point t.1, M.bit t.1 t.2)

private def PortMap.pair (M : PortMap X Y) (p : Coupling X) : Coupling Y :=
  (M.tag p.1, M.tag p.2)

/-- On represented slots, the port map preserves the graph's enabled flags and destinations. -/
structure PortMap.Agrees (M : PortMap X Y) (g : SlotGraph X) (h : SlotGraph Y) : Prop where
  /-- Each represented slot has the mapped destination. -/
  dest : ∀ t, M.valid t → h.dest (M.tag t).1 (M.tag t).2 = M.point (g.dest t.1 t.2)
  /-- Each represented slot retains its enabled flag. -/
  enabled : ∀ t, M.valid t → h.enabled (M.tag t).1 (M.tag t).2 = g.enabled t.1 t.2

private def PortMap.extend (M : PortMap X Y) (A : Type) : PortMap (X ⊕ A) (Y ⊕ A) where
  point := Sum.elim (fun x => .inl (M.point x)) Sum.inr
  bit := Sum.elim M.bit (fun _ => id)
  valid t := match t.1 with
    | .inl x => M.valid (x, t.2)
    | .inr _ => True
  inject := by
    rintro ⟨x, b⟩ ⟨y, c⟩ hx hy eq
    have points := congrArg Prod.fst eq
    have bits := congrArg Prod.snd eq
    cases x <;> cases y
    · have h := M.inject _ _ hx hy (Prod.ext (Sum.inl.inj points) bits)
      exact Prod.ext (congrArg (Sum.inl ∘ Prod.fst) h) (congrArg (Prod.snd : Tag X → Bool) h)
    · cases points
    · cases points
    · exact Prod.ext (congrArg Sum.inr (Sum.inr.inj points)) bits

private theorem xor_agrees [DecidableEq X] [DecidableEq Y] (M : PortMap X Y)
    {g : SlotGraph X} {h : SlotGraph Y} (ok : M.Agrees g h) (a b : Tag X)
    (ha : M.valid a) (hb : M.valid b) :
    (M.extend (Fin 8)).Agrees (g.xor a b) (h.xor (M.tag a) (M.tag b)) := by
  constructor
  · rintro ⟨v, s⟩ good
    cases v with
    | inl u =>
      change M.valid (u, s) at good
      have hit (t : Tag X) (ht : M.valid t) : M.tag (u, s) = M.tag t ↔ (u, s) = t :=
        ⟨M.inject _ _ good ht, congrArg M.tag⟩
      have hA := hit a ha
      have hB := hit b hb
      simp only [PortMap.tag] at hA hB
      have hd := ok.dest (u, s) good
      simp only [PortMap.extend, PortMap.tag, xor, encode, Sum.elim_inl, hA, hB]
      by_cases ea : (u, s) = a
      · simp only [ite_eq_left ea, Sum.elim_inr]
      · by_cases eb : (u, s) = b
        · simp only [ite_eq_right ea, ite_eq_left eb, Sum.elim_inr]
        · simpa only [ite_eq_right ea, ite_eq_right eb, Sum.elim_inl, PortMap.tag] using
            congrArg (Sum.inl (β := Fin 8)) hd
    | inr i =>
      have da := ok.dest a ha
      have db := ok.dest b hb
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        cases s <;> first | rfl | exact congrArg Sum.inl da | exact congrArg Sum.inl db
  · rintro ⟨v, s⟩ good
    cases v with
    | inl u => exact ok.enabled (u, s) good
    | inr i => rfl

private theorem relay_agrees (M : PortMap X Y) {g : SlotGraph X} {h : SlotGraph Y}
    (ok : M.Agrees g h) (sx : RelaySites X I) (sy : RelaySites Y I)
    (same : ∀ x, sy.site (M.point x) = sx.site x)
    (homes : ∀ i, sy.home i = M.point (sx.home i))
    (clearBit : ∀ i, M.bit (sx.home i) false = false)
    (good : ∀ i, M.valid (sx.home i, false)) :
    (M.extend (I × Bool)).Agrees (addRelays g sx) (addRelays h sy) := by
  constructor
  · rintro ⟨x, b⟩ hv
    cases x with
    | inl x =>
      have hd := ok.dest (x, b) hv
      cases visit : sx.site x with
      | none =>
        simpa [PortMap.extend, PortMap.tag, addRelays, same, visit] using
          congrArg (Sum.inl (β := I × Bool)) hd
      | some i => simp [PortMap.extend, PortMap.tag, addRelays, same, visit]
    | inr z =>
      obtain ⟨i, side⟩ := z
      cases side with
      | false => rfl
      | true =>
        have hv := ok.dest (sx.home i, false) (good i)
        simpa [PortMap.extend, PortMap.tag, addRelays, homes, clearBit] using
          congrArg (Sum.inl (β := I × Bool)) hv
  · rintro ⟨x, b⟩ hv
    rcases x with x | ⟨i, s⟩
    · exact ok.enabled (x, b) hv
    · cases s <;> rfl

private def PortMap.extendWires {X Y : Type} (M : PortMap X Y) :
    (k : ℕ) → PortMap (expanded k X) (expanded k Y)
  | 0 => M
  | k + 1 => (M.extend (Fin 8)).extendWires k

private theorem wire_agrees {X Y : Type} [DecidableEq X] [DecidableEq Y] (M : PortMap X Y)
    {g : SlotGraph X} {h : SlotGraph Y} (ok : M.Agrees g h) (k : ℕ) (xs : Fin k → Coupling X)
    (valid : ∀ j, M.valid (xs j).1 ∧ M.valid (xs j).2) :
    (M.extendWires k).Agrees (wireAll g k xs) (wireAll h k (fun j => M.pair (xs j))) := by
  match k with
  | 0 => exact ok
  | k + 1 =>
    let m := M.extend (Fin 8)
    let rest := fun i : Fin k => liftPair (xs i.succ)
    have localOk := xor_agrees M ok (xs 0).1 (xs 0).2 (valid 0).1 (valid 0).2
    exact wire_agrees m localOk k rest (fun j => valid j.succ)

private theorem crossed_agrees [DecidableEq X] [DecidableEq Y] (M : PortMap X Y)
    {g : SlotGraph X} {h : SlotGraph Y} (ok : M.Agrees g h) (vertical across : Coupling X)
    (hv : M.valid vertical.1 ∧ M.valid vertical.2)
    (ha : M.valid across.1 ∧ M.valid across.2) :
    (((M.extend (Fin 8)).extend (Fin 4 × Bool)).extendWires 5).Agrees
      (crossed g vertical across) (crossed h (M.pair vertical) (M.pair across)) := by
  let m := M.extend (Fin 8)
  let m' := m.extend (Fin 4 × Bool)
  have step := xor_agrees M ok vertical.1 vertical.2 hv.1 hv.2
  have relay := relay_agrees m step (rungSites X) (rungSites Y)
    (by rintro (z | i) <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  have ext := wire_agrees m' relay 5 (mini across) (by
    intro i
    match i with
    | 0 => exact ⟨ha.1, trivial⟩
    | 1 | 2 | 3 => exact ⟨trivial, trivial⟩
    | 4 => exact ⟨trivial, ha.2⟩)
  have comm (i : Fin 5) : m'.pair (mini across i) = mini (M.pair across) i := by
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [show (fun i => m'.pair (mini across i)) = mini (M.pair across) from funext comm] at ext
  exact ext

/-! ### Templates for the single and crossing patches -/

private def Patch.templateHost : (op : Patch V) → SlotGraph (Fin (2 * op.portCount))
  | .single _ => terminalArcs 1
  | .crossing _ _ => terminalArcs 3

private def Patch.templateOp : (op : Patch V) → Patch (Fin (2 * op.portCount))
  | .single _ => .single (((0 : Fin 4), false), ((2 : Fin 4), false))
  | .crossing _ _ =>
    .crossing (((0 : Fin 8), false), ((2 : Fin 8), false))
      (((4 : Fin 8), false), ((6 : Fin 8), false))

/-- The graph obtained by installing the instruction on its independent terminal arcs. -/
def Patch.template (op : Patch V) : Expansion (Fin (2 * op.portCount)) :=
  install op.templateHost op.templateOp

/-- Number the boundary vertices first, then the internal vertices in installation order. -/
def Patch.templateNumbering (op : Patch V) : Numbering op.template.Vertex :=
  Numbering.installNumbering op.templateHost (Numbering.fin (2 * op.portCount)) op.templateOp

private def terminalPort {k : ℕ} (i : Fin (2 * k + 2)) : Fin (k + 1) :=
  ⟨i.val / 2, by have := i.isLt; omega⟩

-- Only the basic slots of the even terminals are represented.
private def PortMap.terminals {k : ℕ} (g : SlotGraph V) (slots : Fin (k + 1) → Tag V)
    (unique : Function.Injective slots) : PortMap (Fin (2 * k + 2)) V where
  point i :=
    let t := slots (terminalPort i)
    if i.val % 2 = 0 then t.1 else g.dest t.1 t.2
  bit i _ := (slots (terminalPort i)).2
  valid t := t.1.val % 2 = 0 ∧ t.2 = false
  inject := by
    rintro ⟨i, b⟩ ⟨j, c⟩ ⟨hi, rfl⟩ ⟨hj, rfl⟩ eq
    change i.val % 2 = 0 at hi
    change j.val % 2 = 0 at hj
    simp only [ite_eq_left hi, ite_eq_left hj] at eq
    have same := congrArg Fin.val (unique eq)
    change i.val / 2 = j.val / 2 at same
    have sameLabel : i.val = j.val := by omega
    exact Prod.ext (Fin.ext sameLabel) rfl

private theorem terminals_agree {k : ℕ} (g : SlotGraph V) (slots : Fin (k + 1) → Tag V)
    (unique : Function.Injective slots) (live : ∀ i, g.enabled (slots i).1 (slots i).2 = true) :
    (PortMap.terminals g slots unique).Agrees (terminalArcs k) g := by
  constructor
  · rintro ⟨i, b⟩ ⟨even, rfl⟩
    change i.val % 2 = 0 at even
    have bounded : i.val + 1 < 2 * k + 2 := by
      have := i.isLt
      omega
    have odd : (i.val + 1) % 2 ≠ 0 := by omega
    let j := (terminalArcs k).dest i false
    have next : j.val = i.val + 1 := Nat.mod_eq_of_lt bounded
    have port : terminalPort j = terminalPort i := Fin.ext (by
      change j.val / 2 = i.val / 2
      rw [next]
      omega)
    change g.dest (if i.val % 2 = 0 then _ else _) _ = (if j.val % 2 = 0 then _ else _)
    rw [ite_eq_left even, port, next, ite_eq_right odd]
    rfl
  · rintro ⟨i, b⟩ ⟨even, rfl⟩
    change i.val % 2 = 0 at even
    simpa [PortMap.terminals, PortMap.tag, terminalArcs, even] using live (terminalPort i)

/-- The correspondence from the boundary-augmented template to an installed instruction.
The original source and destination terminals map along the chosen host slots. -/
def installPortMap [DecidableEq V] (g : SlotGraph V) (op : Patch V)
    (unique : Function.Injective op.port) : PortMap op.template.Vertex (install g op).Vertex :=
  match op with
  | .single a => (PortMap.terminals g (Patch.single a).port unique).extend (Fin 8)
  | .crossing a b =>
    (((PortMap.terminals g (Patch.crossing a b).port unique).extend (Fin 8)).extend
      (Fin 4 × Bool)).extendWires 5

/-- Template slot destinations and enabled flags agree with the actual patch when
its boundary ports serve distinct enabled slots of the host. -/
theorem installPortMap_agrees [DecidableEq V] (g : SlotGraph V) (op : Patch V)
    (unique : Function.Injective op.port)
    (live : ∀ i, g.enabled (op.port i).1 (op.port i).2 = true) :
    (installPortMap g op unique).Agrees op.template.graph (install g op).graph := by
  cases op with
  | single a =>
    let M : PortMap (Fin 4) V := PortMap.terminals (k := 1) g (Patch.single a).port unique
    have ok : M.Agrees (terminalArcs 1) g := terminals_agree (k := 1) g _ _ live
    exact xor_agrees M ok (0, false) (2, false) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | crossing a b =>
    let M : PortMap (Fin 8) V := PortMap.terminals (k := 3) g (Patch.crossing a b).port unique
    have ok : M.Agrees (terminalArcs 3) g := terminals_agree (k := 3) g _ _ live
    exact crossed_agrees M ok ((0, false), (2, false)) ((4, false), (6, false))
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem extendWires_valid_iff {X Y : Type} (M : PortMap X Y) (k : ℕ)
    (v : expanded k X) (b : Bool) :
    (M.extendWires k).valid (v, b) ↔ ∀ x, v = oldVertex k x → M.valid (x, b) := by
  match k with
  | 0 =>
    change M.valid (v, b) ↔ ∀ x, v = x → M.valid (x, b)
    exact ⟨fun h _ eq => eq ▸ h, fun h => h _ rfl⟩
  | k + 1 =>
    have step := extendWires_valid_iff (M.extend (Fin 8)) k v b
    constructor
    · intro h x eq
      exact step.mp h (.inl x) eq
    · intro h
      apply step.mpr
      intro x eq
      cases x with
      | inl x => exact h x eq
      | inr _ => trivial

private theorem installPortMap_valid_iff [DecidableEq V] (g : SlotGraph V) (op : Patch V)
    (unique : Function.Injective op.port) (v : op.template.Vertex) (b : Bool) :
    (installPortMap g op unique).valid (v, b) ↔
      ∀ i, v = op.template.original i → i.val % 2 = 0 ∧ b = false := by
  cases op with
  | single a =>
    rcases v with v | v
    · constructor
      · intro h i eq
        exact (Sum.inl.inj eq) ▸ h
      · intro h
        exact h v rfl
    · constructor
      · intro _ i eq
        cases eq
      · intro _
        trivial
  | crossing a c =>
    let M := PortMap.terminals g (Patch.crossing a c).port unique
    have step := extendWires_valid_iff ((M.extend (Fin 8)).extend (Fin 4 × Bool)) 5 v b
    constructor
    · intro h i eq
      exact step.mp h (.inl (.inl i)) eq
    · intro h
      apply step.mpr
      intro x eq
      rcases x with (i | w) | r
      · exact h i eq
      · trivial
      · trivial

/-! ### Labels of the internal vertices -/

private theorem extend_fresh {Z A : Type} (M : PortMap X Y) (src : Numbering X)
    (dst : Numbering Y) (next : Numbering A) (original : Z → X) (b : Bool)
    (ih : ∀ x, (∀ z, x ≠ original z) → M.bit x b = b ∧
      (dst.encode (M.point x)).val + src.size = (src.encode x).val + dst.size)
    (x : X ⊕ A) (fresh : ∀ z, x ≠ .inl (original z)) :
    (M.extend A).bit x b = b ∧
      ((dst.sum next).encode ((M.extend A).point x)).val + (src.sum next).size =
        ((src.sum next).encode x).val + (dst.sum next).size := by
  rcases x with x | x
  · obtain ⟨hb, h⟩ := ih x (fun z eq => fresh z (congrArg Sum.inl eq))
    refine ⟨hb, ?_⟩
    simp only [PortMap.extend, Sum.elim_inl, Numbering.sum, Fin.val_castAdd]
    omega
  · refine ⟨rfl, ?_⟩
    simp only [PortMap.extend, Sum.elim_inr, Numbering.sum, Fin.val_natAdd]
    omega

private theorem extendWires_fresh {X Y Z : Type} (M : PortMap X Y) (src : Numbering X)
    (dst : Numbering Y) (k : ℕ) (original : Z → X) (b : Bool)
    (ih : ∀ x, (∀ z, x ≠ original z) → M.bit x b = b ∧
      (dst.encode (M.point x)).val + src.size = (src.encode x).val + dst.size)
    (x : expanded k X) (fresh : ∀ z, x ≠ oldVertex k (original z)) :
    (M.extendWires k).bit x b = b ∧
      ((dst.expandedNumbering k).encode ((M.extendWires k).point x)).val +
          (src.expandedNumbering k).size =
        ((src.expandedNumbering k).encode x).val + (dst.expandedNumbering k).size := by
  match k with
  | 0 => exact ih x fresh
  | k + 1 =>
    exact extendWires_fresh (M.extend (Fin 8)) (src.sum (Numbering.fin 8))
      (dst.sum (Numbering.fin 8)) k (Sum.inl ∘ original) b
      (extend_fresh M src dst (Numbering.fin 8) original b ih) x fresh

private theorem installPortMap_fresh_aux [DecidableEq V] (g : SlotGraph V) (num : Numbering V)
    (op : Patch V) (unique : Function.Injective op.port) (v : op.template.Vertex) (b : Bool)
    (fresh : ∀ u, v ≠ op.template.original u) :
    let M := installPortMap g op unique
    let localNum := op.templateNumbering
    let installedNum := Numbering.installNumbering g num op
    M.bit v b = b ∧
      (installedNum.encode (M.point v)).val + localNum.size =
        (localNum.encode v).val + installedNum.size := by
  cases op with
  | single a =>
    let M := PortMap.terminals g (Patch.single a).port unique
    exact extend_fresh M (Numbering.fin 4) num (Numbering.fin 8) id b
      (fun x off => (off x rfl).elim) v fresh
  | crossing a b' =>
    let M := PortMap.terminals g (Patch.crossing a b').port unique
    let src := Numbering.fin 8
    let next := Numbering.fin 8
    have base (x : Fin 8) (off : ∀ y : Fin 8, x ≠ id y) :
        M.bit x b = b ∧
          (num.encode (M.point x)).val + src.size = (src.encode x).val + num.size :=
      (off x rfl).elim
    have xor := extend_fresh M src num next id b base
    have relay := extend_fresh (M.extend (Fin 8)) (src.sum next) (num.sum next)
      Numbering.fourPairs (Sum.inl ∘ id) b xor
    exact extendWires_fresh ((M.extend (Fin 8)).extend (Fin 4 × Bool))
      ((src.sum next).sum Numbering.fourPairs) ((num.sum next).sum Numbering.fourPairs)
      5 (Sum.inl ∘ Sum.inl) b relay v fresh

/-- The template lists the boundary vertices followed by exactly one vertex per addition. -/
theorem Patch.templateNumbering_size (op : Patch V) :
    op.templateNumbering.size = Layout.patchTerminalCount op + Numbering.added op := by
  have added : Numbering.added op.templateOp = Numbering.added op := by cases op <;> rfl
  rw [Patch.templateNumbering, Numbering.install_size, added]
  rfl

/-- The original terminal vertices are numbered by their ordinal boundary labels. -/
theorem Patch.templateNumbering_original (op : Patch V) (i : Fin (2 * op.portCount)) :
    (op.templateNumbering.encode (op.template.original i)).val = i.val :=
  Numbering.installNumbering_old_val _ _ _ _

/-- Each internal template vertex preserves both slots. Its installed label is its
offset within the new vertices, added to the size of the host. -/
theorem installPortMap_fresh [DecidableEq V] (g : SlotGraph V) (num : Numbering V)
    (op : Patch V) (unique : Function.Injective op.port) (v : op.template.Vertex) (b : Bool)
    (hv : Layout.patchTerminalCount op ≤ (op.templateNumbering.encode v).val) :
    let M := installPortMap g op unique
    M.valid (v, b) ∧ M.bit v b = b ∧
      ((Numbering.installNumbering g num op).encode (M.point v)).val =
        num.size + ((op.templateNumbering.encode v).val - Layout.patchTerminalCount op) := by
  change 2 * op.portCount ≤ (op.templateNumbering.encode v).val at hv
  have fresh (i : Fin (2 * op.portCount)) : v ≠ op.template.original i := by
    intro eq
    rw [eq, op.templateNumbering_original] at hv
    have := i.isLt
    omega
  have localSize := op.templateNumbering_size
  have installedSize := Numbering.install_size g num op
  have valid := (installPortMap_valid_iff g op unique v b).mpr fun i h => (fresh i h).elim
  obtain ⟨bit, eq⟩ := installPortMap_fresh_aux g num op unique v b fresh
  exact ⟨valid, bit, by
    change ((Numbering.installNumbering g num op).encode
        ((installPortMap g op unique).point v)).val =
      num.size + ((op.templateNumbering.encode v).val - 2 * op.portCount)
    change op.templateNumbering.size = 2 * op.portCount + Numbering.added op at localSize
    omega⟩

/-- Boundary source terminals map to the tagged source, and destination terminals map to the
tagged slot's destination before installation. The represented boundary slots are the basic
slots of even labels. -/
theorem installPortMap_boundary [DecidableEq V] (g : SlotGraph V) (op : Patch V)
    (unique : Function.Injective op.port) (i : Fin (2 * op.portCount)) (b : Bool) :
    let t := op.port ⟨i.val / 2, by
      have := i.isLt
      omega⟩
    let M := installPortMap g op unique
    let v := op.template.original i
    M.point v = (install g op).original (if i.val % 2 = 0 then t.1 else g.dest t.1 t.2) ∧
      M.bit v b = t.2 ∧ (M.valid (v, b) ↔ i.val % 2 = 0 ∧ b = false) := by
  cases op <;> exact ⟨rfl, rfl, Iff.rfl⟩

/-- An internal template vertex is the only template vertex with its installed image. -/
theorem installPortMap_point_eq_internal {W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (p : Patch W) (unique : Function.Injective p.port)
    {x y : p.template.Vertex}
    (hy : Layout.patchTerminalCount p ≤ (p.templateNumbering.encode y).val)
    (eq : (installPortMap g p unique).point x = (installPortMap g p unique).point y) : x = y := by
  let M := installPortMap g p unique
  obtain ⟨vy, by', labelY⟩ := installPortMap_fresh g num p unique y false hy
  by_cases hx : Layout.patchTerminalCount p ≤ (p.templateNumbering.encode x).val
  · obtain ⟨vx, bx, _⟩ := installPortMap_fresh g num p unique x false hx
    exact congrArg Prod.fst (M.inject (x, false) (y, false) vx vy
      (Prod.ext eq (bx.trans by'.symm)))
  · let i : Fin (2 * p.portCount) :=
      ⟨(p.templateNumbering.encode x).val, Nat.lt_of_not_ge hx⟩
    have hencode : p.templateNumbering.encode (p.template.original i) =
        p.templateNumbering.encode x := Fin.ext (p.templateNumbering_original i)
    have same : p.template.original i = x := by
      simpa only [p.templateNumbering.left] using congrArg p.templateNumbering.decode hencode
    obtain ⟨point, _, _⟩ := installPortMap_boundary g p unique i false
    obtain ⟨z, hz⟩ : ∃ z, M.point x = (install g p).original z :=
      ⟨_, (congrArg M.point same).symm.trans point⟩
    have hlabel := Numbering.installNumbering_old_val g num p z
    have old := (num.encode z).isLt
    have e := congrArg (fun w => ((Numbering.installNumbering g num p).encode w).val)
      (hz.symm.trans eq)
    change ((Numbering.installNumbering g num p).encode ((install g p).original z)).val =
      ((Numbering.installNumbering g num p).encode (M.point y)).val at e
    rw [hlabel, labelY] at e
    omega

/-- The first internal vertex from each port, numbered within the patch's added block. -/
@[expose] def Patch.entryOffset : (op : Patch V) → Fin op.portCount → Fin (Numbering.added op)
  | .single _, i => ([0, 7] : List (Fin 8))[i.val]
  | .crossing _ _, i => ([0, 7, 16, 55] : List (Fin 56))[i.val]

/-- The last internal vertex leading to each destination terminal, numbered within
the patch's added block. Its alternate slot leads to that terminal. -/
@[expose] def Patch.exitOffset : (op : Patch V) → Fin op.portCount → Fin (Numbering.added op)
  | .single _, i => ([3, 4] : List (Fin 8))[i.val]
  | .crossing _ _, i => ([3, 4, 19, 52] : List (Fin 56))[i.val]

private def Patch.internalIndex (op : Patch V) (i : Fin (Numbering.added op)) :
    Fin op.templateNumbering.size :=
  ⟨Layout.patchTerminalCount op + i.val, by
    rw [op.templateNumbering_size]
    exact Nat.add_lt_add_left i.isLt _⟩

private def Patch.entryVertex (op : Patch V) (i : Fin op.portCount) :
    op.template.Vertex :=
  op.templateNumbering.decode (op.internalIndex (op.entryOffset i))

private def Patch.exitVertex (op : Patch V) (i : Fin op.portCount) :
    op.template.Vertex :=
  op.templateNumbering.decode (op.internalIndex (op.exitOffset i))

private theorem template_port_arcs (op : Patch V) (i : Fin op.portCount) :
    let source := op.template.original ⟨2 * i.val, by
      have := i.isLt
      omega⟩
    let target := op.template.original ⟨2 * i.val + 1, by
      have := i.isLt
      omega⟩
    op.template.graph.dest source false = op.entryVertex i ∧
      op.template.graph.enabled (op.exitVertex i) true = true ∧
      op.template.graph.dest (op.exitVertex i) true = target := by
  cases op with
  | single a =>
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> rfl
  | crossing a b =>
    -- The template depends only on the patch kind. Check the four ports on a
    -- closed representative so reduction does not repeatedly compare the nested types.
    let p : Patch Unit := .crossing (((), false), ((), true)) (((), false), ((), true))
    let n := p.templateNumbering
    have decodeEq {x y : p.template.Vertex} (h : (n.encode x).val = (n.encode y).val) :
        x = y :=
      (show Function.LeftInverse _ _ from n.left).injective (Fin.ext h)
    have checked : ∀ j : Fin 4,
        let source := p.template.original ⟨2 * j.val, by
          change 2 * j.val < 8
          have := j.isLt
          omega⟩
        let target := p.template.original ⟨2 * j.val + 1, by
          change 2 * j.val + 1 < 8
          have := j.isLt
          omega⟩
        (n.encode (p.template.graph.dest source false)).val =
          (n.encode (p.entryVertex j)).val ∧
          p.template.graph.enabled (p.exitVertex j) true = true ∧
          (n.encode (p.template.graph.dest (p.exitVertex j) true)).val =
            (n.encode target).val := by
      decide +kernel
    obtain ⟨entry, enabled, exit⟩ := checked i
    exact ⟨decodeEq entry, enabled, decodeEq exit⟩

private theorem templatePort_labels (op : Patch V) (i : Fin op.portCount) :
    (op.templateNumbering.encode (op.entryVertex i)).val =
      Layout.patchTerminalCount op + (op.entryOffset i).val ∧
    (op.templateNumbering.encode (op.exitVertex i)).val =
      Layout.patchTerminalCount op + (op.exitOffset i).val := by
  exact ⟨congrArg Fin.val (op.templateNumbering.right _),
    congrArg Fin.val (op.templateNumbering.right _)⟩

private theorem installPortMap_port_terminals [DecidableEq V] (g : SlotGraph V)
    (op : Patch V) (unique : Function.Injective op.port) (i : Fin op.portCount)
    (target : Bool) :
    let j : Fin (2 * op.portCount) := ⟨2 * i.val + target.toNat, by
      have hi := i.isLt
      have hb : target.toNat ≤ 1 := by cases target <;> decide
      omega⟩
    let v := op.template.original j
    let M := installPortMap g op unique
    let t := op.port i
    M.point v = (install g op).original (if target then g.dest t.1 t.2 else t.1) ∧
      M.bit v false = t.2 := by
  let j : Fin (2 * op.portCount) := ⟨2 * i.val + target.toNat, by
    have hi := i.isLt
    have hb : target.toNat ≤ 1 := by cases target <;> decide
    omega⟩
  have hp (hj : j.val / 2 < op.portCount) : (⟨j.val / 2, hj⟩ : Fin op.portCount) = i := by
    apply Fin.ext
    change (2 * i.val + target.toNat) / 2 = i.val
    have hb : target.toNat ≤ 1 := by cases target <;> decide
    omega
  have parity : (j.val % 2 = 0) ↔ target = false := by
    change (2 * i.val + target.toNat) % 2 = 0 ↔ _
    cases target <;> simp
  obtain ⟨point, bit, _⟩ := installPortMap_boundary g op unique j false
  have bit' : (installPortMap g op unique).bit (op.template.original j) false = (op.port i).2 :=
    bit.trans (congrArg (fun k => (op.port k).2) (hp _))
  change (installPortMap g op unique).point (op.template.original j) =
      (install g op).original
        (if target then g.dest (op.port i).1 (op.port i).2 else (op.port i).1) ∧ _
  refine ⟨?_, bit'⟩
  simp only [hp, parity] at point
  cases target <;> simpa using point

/-- In a numbered installation, a port's original slot leads to its new entry vertex.
The new exit vertex has an enabled alternate slot leading to the original slot's prior
destination. Both new labels use their offsets within the appended block. -/
theorem install_numbered_port_arcs [DecidableEq V] (g : SlotGraph V) (num : Numbering V)
    (op : Patch V) (unique : Function.Injective op.port)
    (live : ∀ j, g.enabled (op.port j).1 (op.port j).2 = true) (i : Fin op.portCount) :
    let step := install g op
    let installedNum := Numbering.installNumbering g num op
    let out := installedNum.renumber step.graph
    let port := op.port i
    let source := installedNum.encode (step.original port.1)
    let exit : Fin installedNum.size := ⟨num.size + (op.exitOffset i).val, by
      rw [Numbering.install_size]
      exact Nat.add_lt_add_left (op.exitOffset i).isLt _⟩
    (out.dest source port.2).val = num.size + (op.entryOffset i).val ∧
      out.enabled exit true = true ∧
      (out.dest exit true).val = (num.encode (g.dest port.1 port.2)).val := by
  dsimp only
  let M := installPortMap g op unique
  let a := Numbering.installNumbering g num op
  let source : Fin (2 * op.portCount) := ⟨2 * i.val, by
    have := i.isLt
    omega⟩
  let target : Fin (2 * op.portCount) := ⟨2 * i.val + 1, by
    have := i.isLt
    omega⟩
  let p := op.port i
  obtain ⟨hsource, hsourceBit⟩ := installPortMap_port_terminals g op unique i false
  obtain ⟨htarget, _⟩ := installPortMap_port_terminals g op unique i true
  obtain ⟨entryLabel, exitLabel⟩ := templatePort_labels op i
  obtain ⟨entryDest, exitEnabled, exitDest⟩ := template_port_arcs op i
  have entryFresh : Layout.patchTerminalCount op ≤ (op.templateNumbering.encode
      (op.entryVertex i)).val := entryLabel ▸ Nat.le_add_right _ _
  have exitFresh : Layout.patchTerminalCount op ≤ (op.templateNumbering.encode
      (op.exitVertex i)).val := exitLabel ▸ Nat.le_add_right _ _
  obtain ⟨_, _, he⟩ := installPortMap_fresh g num op unique (op.entryVertex i) false entryFresh
  obtain ⟨vExit, bit, hx⟩ := installPortMap_fresh g num op unique (op.exitVertex i) true exitFresh
  have hentry : (a.encode (M.point (op.entryVertex i))).val =
      num.size + (op.entryOffset i).val := by
    simpa only [entryLabel, Nat.add_sub_cancel_left] using he
  have hexit : (a.encode (M.point (op.exitVertex i))).val =
      num.size + (op.exitOffset i).val := by
    simpa only [exitLabel, Nat.add_sub_cancel_left] using hx
  have ok := installPortMap_agrees g op unique live
  have vs : M.valid (op.template.original source, false) := by
    apply (installPortMap_boundary g op unique source false).2.2.mpr
    refine ⟨?_, rfl⟩
    change 2 * i.val % 2 = 0
    omega
  have enter := ok.dest (op.template.original source, false) vs
  have exitEn := (ok.enabled (op.exitVertex i, true) vExit).trans exitEnabled
  have leave := ok.dest (op.exitVertex i, true) vExit
  change M.point (op.template.original source) = (install g op).original p.1 at hsource
  change M.bit (op.template.original source) false = p.2 at hsourceBit
  change M.point (op.template.original target) = (install g op).original (g.dest p.1 p.2)
    at htarget
  change op.template.graph.dest (op.template.original source) false = op.entryVertex i
    at entryDest
  change op.template.graph.dest (op.exitVertex i) true = op.template.original target at exitDest
  simp only [PortMap.tag] at enter leave exitEn
  rw [hsource, hsourceBit, entryDest] at enter
  rw [bit, exitDest, htarget] at leave
  rw [bit] at exitEn
  have hxe : a.encode (M.point (op.exitVertex i)) = ⟨num.size + (op.exitOffset i).val,
      by
        rw [Numbering.install_size]
        exact Nat.add_lt_add_left (op.exitOffset i).isLt _⟩ :=
    Fin.ext hexit
  rw [← hxe]
  simp only [Numbering.renumber, (Numbering.installNumbering g num op).left]
  have decoded : (Numbering.installNumbering g num op).decode
      (a.encode (M.point (op.exitVertex i))) = M.point (op.exitVertex i) := a.left _
  rw [decoded, enter, leave]
  exact ⟨hentry, exitEn, Numbering.installNumbering_old_val g num op _⟩

private theorem template_enabled_original (op : Patch V) (i : Fin (2 * op.portCount))
    (b : Bool) :
    op.template.graph.enabled (op.template.original i) b = (!b && i.val % 2 == 0) := by
  cases op <;> rfl

/-- Every enabled template slot is represented by the installed port map. -/
theorem installPortMap_valid_of_enabled [DecidableEq V] (g : SlotGraph V)
    (op : Patch V) (unique : Function.Injective op.port) (v : op.template.Vertex) (b : Bool)
    (enabled : op.template.graph.enabled v b = true) :
    (installPortMap g op unique).valid (v, b) := by
  apply (installPortMap_valid_iff g op unique v b).mpr
  intro i eq
  rw [eq, template_enabled_original] at enabled
  simpa [and_comm] using enabled

/-- Every slot at an added vertex and every original slot served by the patch
has a represented preimage in the template. -/
private theorem installPortMap_covers [DecidableEq V] (g : SlotGraph V) (num : Numbering V)
    (op : Patch V) (unique : Function.Injective op.port) (u : (install g op).Vertex) (b : Bool)
    (hu : num.size ≤ ((Numbering.installNumbering g num op).encode u).val ∨
      ∃ i, u = (install g op).original (op.port i).1 ∧ b = (op.port i).2) :
    let M := installPortMap g op unique
    ∃ t, M.valid t ∧ M.tag t = (u, b) := by
  let installed := Numbering.installNumbering g num op
  let M := installPortMap g op unique
  rcases hu with fresh | ⟨i, rfl, rfl⟩
  · let label : Fin op.templateNumbering.size :=
      ⟨Layout.patchTerminalCount op + ((installed.encode u).val - num.size), by
        have h := (installed.encode u).isLt
        have hs : installed.size = num.size + Numbering.added op :=
          Numbering.install_size g num op
        have ht := op.templateNumbering_size
        change num.size ≤ (installed.encode u).val at fresh
        omega⟩
    let v := op.templateNumbering.decode label
    have hlabel : (op.templateNumbering.encode v).val = label.val :=
      congrArg Fin.val (op.templateNumbering.right label)
    have hlocal : Layout.patchTerminalCount op ≤ (op.templateNumbering.encode v).val := by
      rw [hlabel]
      exact Nat.le_add_right _ _
    obtain ⟨valid, bit, offset⟩ := installPortMap_fresh g num op unique v b hlocal
    have eq : installed.encode (M.point v) = installed.encode u := Fin.ext (by
      change num.size ≤ (installed.encode u).val at fresh
      simp only [hlabel, label] at offset
      exact offset.trans (by omega))
    refine ⟨(v, b), valid, Prod.ext ?_ bit⟩
    change M.point v = u
    simpa only [installed.left] using congrArg installed.decode eq
  · let i' : Fin (2 * op.portCount) := ⟨2 * i.val, by have := i.isLt; omega⟩
    have even : i'.val % 2 = 0 := by
      change (2 * i.val) % 2 = 0
      omega
    have key (h : i'.val / 2 < op.portCount) : (⟨i'.val / 2, h⟩ : Fin op.portCount) = i :=
      Fin.ext (by
        change 2 * i.val / 2 = i.val
        omega)
    have hm := installPortMap_boundary g op unique i' false
    dsimp only at hm
    rw [key _, ite_eq_left even] at hm
    exact ⟨(op.template.original i', false), hm.2.2.mpr ⟨even, rfl⟩, Prod.ext hm.1 hm.2.1⟩

/-- An arc occurrence from a new vertex or a replaced slot is present after installation
exactly when it is the image of an enabled template slot. -/
theorem installPortMap_arc_iff [DecidableEq V] (g : SlotGraph V) (num : Numbering V)
    (op : Patch V) (unique : Function.Injective op.port)
    (live : ∀ i, g.enabled (op.port i).1 (op.port i).2 = true)
    (u v : (install g op).Vertex) (b : Bool)
    (hu : num.size ≤ ((Numbering.installNumbering g num op).encode u).val ∨
      ∃ i, u = (install g op).original (op.port i).1 ∧ b = (op.port i).2) :
    let M := installPortMap g op unique
    let out := (install g op).graph
    out.enabled u b = true ∧ out.dest u b = v ↔
      ∃ t, op.template.graph.enabled t.1 t.2 = true ∧
        M.tag t = (u, b) ∧ M.point (op.template.graph.dest t.1 t.2) = v := by
  dsimp only
  have ok := installPortMap_agrees g op unique live
  constructor
  · rintro ⟨enabled, dest⟩
    obtain ⟨t, represented, tag⟩ := installPortMap_covers g num op unique u b hu
    have he := ok.enabled t represented
    have hd := ok.dest t represented
    rw [tag] at he hd
    exact ⟨t, he.symm.trans enabled, tag, hd.symm.trans dest⟩
  · rintro ⟨t, enabled, tag, dest⟩
    have represented := installPortMap_valid_of_enabled g op unique t.1 t.2 enabled
    have he := ok.enabled t represented
    have hd := ok.dest t represented
    rw [tag] at he hd
    exact ⟨he.trans enabled, hd.trans dest⟩

-- The two ports may be different slots of the same relay vertex.
private example :
    let g := doubleStation.close
    let op : Patch (Fin 2) := .single ((0, false), (0, true))
    ∃ unique : Function.Injective op.port,
      (installPortMap g op unique).Agrees op.template.graph (install g op).graph := by
  dsimp only
  refine ⟨?_, ?_⟩
  · decide
  · exact installPortMap_agrees _ _ _ (by decide)

end Cslib.Complexity.Plesnik.SlotGraph

namespace Cslib.Complexity.Plesnik.Layout

open SlotGraph

/-- The graph drawn by a patch tile is the listed graph of its installed template,
with the same order of arc occurrences. -/
theorem patchTemplateGraph_eq_listed {V : Type} (op : Patch V) :
    patchTemplateGraph op = listed (op.templateNumbering.renumber op.template.graph) := by
  cases op with
  | single a => exact ExclusiveOr.slabGraph_eq_listed
  | crossing a b => exact Crossover.graph_eq_listed

/-- A tile's boundary source is joined to its entry, and its exit to its boundary target,
with the same internal labels as the installed patch. -/
theorem patchTemplate_port_edges {V : Type} (op : Patch V) (i : Fin op.portCount) :
    (2 * i.val, patchTerminalCount op + (op.entryOffset i).val) ∈
      (patchTemplateGraph op).edges ∧
    (patchTerminalCount op + (op.exitOffset i).val, 2 * i.val + 1) ∈
      (patchTemplateGraph op).edges := by
  let source : Fin (2 * op.portCount) := ⟨2 * i.val, by
    have := i.isLt
    omega⟩
  let target : Fin (2 * op.portCount) := ⟨2 * i.val + 1, by
    have := i.isLt
    omega⟩
  let g := op.template.graph
  let n := op.templateNumbering
  obtain ⟨entry, enabled, exit⟩ := SlotGraph.template_port_arcs op i
  obtain ⟨entryLabel, exitLabel⟩ := SlotGraph.templatePort_labels op i
  have live : g.enabled (op.template.original source) false = true := by
    rw [SlotGraph.template_enabled_original]
    have even : source.val % 2 = 0 := by simp only [source, Nat.mul_mod_right]
    simp [even]
  have a : ((n.encode (op.template.original source)).val, (n.encode (op.entryVertex i)).val) ∈
      (listed (n.renumber g)).edges := mem_listed_arc.mpr ⟨false, by
    simp only [Numbering.renumber, n.left]
    exact ⟨live, congrArg n.encode entry⟩⟩
  have b : ((n.encode (op.exitVertex i)).val, (n.encode (op.template.original target)).val) ∈
      (listed (n.renumber g)).edges := mem_listed_arc.mpr ⟨true, by
    simp only [Numbering.renumber, n.left]
    exact ⟨enabled, congrArg n.encode exit⟩⟩
  rw [patchTemplateGraph_eq_listed]
  exact ⟨by simpa only [n, op.templateNumbering_original, entryLabel, source] using a,
    by simpa only [n, op.templateNumbering_original, exitLabel, target] using b⟩

end Cslib.Complexity.Plesnik.Layout
