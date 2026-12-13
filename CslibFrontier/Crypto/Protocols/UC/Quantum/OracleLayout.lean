/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.PureState
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout

/-!
# Wire layout for compressed random oracles

A layout assigns disjoint wires to the database and the scratch register used by a read.
It determines the placements of query and read gates and transports them when a machine
is hosted in a larger register. Both routed and extractable oracles use these placements.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout

open Cslib.Quantum Cslib.Quantum.CompressedOracle Matrix Finset

/-- The embedding of `Fin (m + k)` that is `f` on the first `m` and `g` on the last `k`. -/
@[expose]
def appendEmb {β : Type} {m k : ℕ} (f : Fin m ↪ β) (g : Fin k ↪ β) (h : ∀ i j, f i ≠ g j) :
    Fin (m + k) ↪ β :=
  ⟨Fin.append ⇑f ⇑g, fun i j hij => by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at hij
        rw [f.injective hij]
      | right j =>
        rw [Fin.append_left, Fin.append_right] at hij
        exact absurd hij (h i j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_right, Fin.append_left] at hij
        exact absurd hij.symm (h j i)
      | right j =>
        rw [Fin.append_right, Fin.append_right] at hij
        rw [g.injective hij]⟩

@[simp] theorem appendEmb_castAdd {β : Type} {m k : ℕ} (f : Fin m ↪ β) (g : Fin k ↪ β)
    (h : ∀ i j, f i ≠ g j) (i : Fin m) : appendEmb f g h (Fin.castAdd k i) = f i :=
  Fin.append_left _ _ _

@[simp] theorem appendEmb_natAdd {β : Type} {m k : ℕ} (f : Fin m ↪ β) (g : Fin k ↪ β)
    (h : ∀ i j, f i ≠ g j) (i : Fin k) : appendEmb f g h (Fin.natAdd m i) = g i :=
  Fin.append_right _ _ _

/-- **The layout of the compressed database** on the wires `V` of a closed program: the `n + 1`
wires `db (x, ·)` of register `x` (`db (x, 0)` the flag, then the value), and the `n` wires `scr`
of the read scratch, disjoint from the database. -/
structure DBLayout (V : Type) [Wires V] (X : Type) (n : ℕ) where
  /-- The flag and value wires of the registers. -/
  db : X × Fin (n + 1) ↪ V
  /-- The wires of the read scratch. -/
  scr : Fin n ↪ V
  /-- The database and the scratch are disjoint. -/
  db_ne_scr : ∀ p i, db p ≠ scr i

/-- The gate `|s⟩ ↦ |s ⊕ v⟩` on `n` wires, XOR with the constant `v`: the reset of the scratch
after a read. -/
@[expose]
noncomputable def xorConstGate {n : ℕ} (v : Fin n → Bool) : Gate n :=
  ⟨xorMat v, xorMat_mem_unitaryGroup v⟩

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} {n : ℕ} (L : DBLayout V X n)

/-- The positions of the database wires in the register. -/
@[expose]
def dbPos : X × Fin (n + 1) ↪ Fin (Wires.card V) :=
  L.db.trans (Wires.equiv (W := V)).toEmbedding

/-- The positions of the scratch wires in the register. -/
@[expose]
def scrPos : Fin n ↪ Fin (Wires.card V) :=
  L.scr.trans (Wires.equiv (W := V)).toEmbedding

theorem dbPos_apply (p : X × Fin (n + 1)) : L.dbPos p = Wires.equiv (W := V) (L.db p) :=
  rfl

theorem scrPos_apply (i : Fin n) : L.scrPos i = Wires.equiv (W := V) (L.scr i) :=
  rfl

/-- **The database wires of a basis state**. -/
@[expose]
def dbWires (z : Fin (Wires.card V) → Bool) : DenseWires X n :=
  fun x i => z (L.dbPos (x, i))

/-- The scratch wires of a basis state. -/
@[expose]
def scrBits (z : Fin (Wires.card V) → Bool) : Fin n → Bool :=
  fun i => z (L.scrPos i)

/-- The wires `w` miss the database. -/
@[expose]
def MissesDB {k : ℕ} (w : Fin k ↪ V) : Prop :=
  ∀ i p, w i ≠ L.db p

/-- **The wires `w` are not the oracle's**: they miss the database and the scratch. -/
@[expose]
def OwnsNot {k : ℕ} (w : Fin k ↪ V) : Prop :=
  L.MissesDB w ∧ ∀ i j, w i ≠ L.scr j

/-- The address wires `aw` and the output wires `ow` of a query: not the oracle's, and disjoint. -/
@[expose]
def QueryWires {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) : Prop :=
  L.OwnsNot aw ∧ L.OwnsNot ow ∧ ∀ i j, aw i ≠ ow j

/-- The address and output wires of one coherent query are disjoint. -/
theorem QueryWires.disjoint {a : ℕ} {aw : Fin a ↪ V} {ow : Fin n ↪ V}
    (h : L.QueryWires aw ow) : ∀ i j, aw i ≠ ow j := h.2.2

theorem missesDB_scr : L.MissesDB L.scr :=
  fun i p h => L.db_ne_scr p i h.symm

/-- The `n + 1` wires of register `x`. -/
@[expose]
def regEmb (x : X) : Fin (n + 1) ↪ V :=
  ⟨fun i => L.db (x, i), fun _ _ h => (Prod.ext_iff.1 (L.db.injective h)).2⟩

/-- **The wires of the read gate** at `x`: the scratch, then register `x`, the order of
`readWiresEquiv`. -/
@[expose]
def readEmb (x : X) : Fin (n + (n + 1)) ↪ V :=
  appendEmb L.scr (L.regEmb x) fun i j h => L.db_ne_scr (x, j) i h.symm

variable [Fintype X]

/-- The database wires in the order of `dbWiresEquiv`: `X` enumerated by `Fintype.equivFin`, and
in each register its `n + 1` wires. -/
@[expose]
noncomputable def dbEnum : Fin (Fintype.card X * (n + 1)) ↪ V :=
  (finProdFinEquiv.symm.trans
    ((Fintype.equivFin X).symm.prodCongr (Equiv.refl _))).toEmbedding.trans L.db

theorem dbEnum_finProdFinEquiv (x : X) (i : Fin (n + 1)) :
    L.dbEnum (finProdFinEquiv (Fintype.equivFin X x, i)) = L.db (x, i) := by
  simp [dbEnum]

/-- **The wires of the query gate**: the address wires `aw`, the output wires `ow`, then the
database in the order of `dbWiresEquiv`, the order of `queryWiresEquiv`. -/
@[expose]
noncomputable def queryEmb {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (h : L.QueryWires aw ow) :
    Fin (a + n + Fintype.card X * (n + 1)) ↪ V :=
  appendEmb (appendEmb aw ow h.disjoint) L.dbEnum fun i j => by
    induction i using Fin.addCases with
    | left i =>
      rw [appendEmb_castAdd]
      exact h.1.1 i _
    | right i =>
      rw [appendEmb_natAdd]
      exact h.2.1.1 i _

/-- The query gate's wires carry the database wires where `queryWiresEquiv` expects them. -/
theorem queryWiresEquiv_comp_queryEmb {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V)
    (h : L.QueryWires aw ow) (z : Fin (Wires.card V) → Bool) :
    queryDatabase (queryWiresEquiv X a n
      (z ∘ ((L.queryEmb aw ow h).trans (Wires.equiv (W := V)).toEmbedding))) = L.dbWires z := by
  funext x i
  change z (Wires.equiv (W := V) (L.queryEmb aw ow h
      (Fin.natAdd (a + n) (finProdFinEquiv (Fintype.equivFin X x, i))))) =
    z (Wires.equiv (W := V) (L.db (x, i)))
  rw [queryEmb, appendEmb_natAdd, dbEnum_finProdFinEquiv]

omit [Fintype X] in
/-- The read gate's wires carry the scratch and register `x` where `readWiresEquiv` expects
them. -/
theorem readWiresEquiv_comp_readEmb (x : X) (z : Fin (Wires.card V) → Bool) :
    readWiresEquiv n (z ∘ ((L.readEmb x).trans (Wires.equiv (W := V)).toEmbedding)) =
      (L.scrBits z, L.dbWires z x) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change z (Wires.equiv (W := V) (L.readEmb x (Fin.castAdd (n + 1) i))) =
      z (Wires.equiv (W := V) (L.scr i))
    rw [readEmb, appendEmb_castAdd]
  · change z (Wires.equiv (W := V) (L.readEmb x (Fin.natAdd n i))) =
      z (Wires.equiv (W := V) (L.db (x, i)))
    rw [readEmb, appendEmb_natAdd]
    rfl

end DBLayout

namespace DBLayout

variable {V V' : Type} [Wires V] [Wires V'] {X : Type} {n : ℕ}

/-- **The layout moved along an embedding of the wires.** -/
@[expose]
def map (L : DBLayout V X n) (f : V ↪ V') : DBLayout V' X n where
  db := L.db.trans f
  scr := L.scr.trans f
  db_ne_scr p i h := L.db_ne_scr p i (f.injective h)

/-- Appending two embeddings, then embedding, is appending the embedded ones. -/
theorem appendEmb_trans {β γ : Type} {m k : ℕ} (f : Fin m ↪ β) (g : Fin k ↪ β)
    (h : ∀ i j, f i ≠ g j) (e : β ↪ γ) :
    (appendEmb f g h).trans e =
      appendEmb (f.trans e) (g.trans e) fun i j hij => h i j (e.injective hij) := by
  ext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

variable (L : DBLayout V X n) (f : V ↪ V')

theorem readEmb_map (x : X) : (L.map f).readEmb x = (L.readEmb x).trans f := by
  rw [readEmb, readEmb, appendEmb_trans]
  rfl

end DBLayout

variable {a n : ℕ} {WZ : Type}

/-- The resolved wires of the table oracle's query are the lent address and output wires. -/
theorem appendEmb_lent (l : Fin (a + n) ↪ WZ) (h : ∀ i j,
    ((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl) : Fin a ↪ WZ ⊕ Empty) i ≠
      ((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl) : Fin n ↪ WZ ⊕ Empty) j) :
    appendEmb ((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl))
        ((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)) h =
      (Function.Embedding.inr : Fin (a + n) ↪ Empty ⊕ Fin (a + n)).trans (resolve l) := by
  ext i
  induction i using Fin.addCases with
  | left i =>
    simp only [appendEmb_castAdd]
    rfl
  | right i =>
    simp only [appendEmb_natAdd]
    rfl

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout
