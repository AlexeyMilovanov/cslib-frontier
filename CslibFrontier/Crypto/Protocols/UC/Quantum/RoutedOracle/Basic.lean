/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout
public import CslibFrontier.Foundations.Quantum.TableRegister
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout

/-! # The routed random oracle with typed values, as a table and compressed

A random oracle whose value at the address `x` lies in a finite nonempty type `V x`, encoded into
`w` bits by an injective `enc x : V x ↪ (Fin w → Bool)`. Address strings of `a` bits are decoded by
`addr : (Fin a → Bool) → Option X`. Two machines implement it: `TableRO`, a uniform typed table,
and `CompressedRO`, the compressed database of [Zhandry2019] on wires.

* **The ports** (`Port`). `query S`, for a predicate `S : X → Bool` on the addresses, is the
  coherent XOR query on the `a + w` lent wires, `|c, z⟩ ↦ |c, z ⊕ f c⟩`, with `f c = enc x (T x)`
  when `addr c = some x` and `S x = false`, and `0` otherwise. The caller passes, at every call, the
  addresses it answers itself (its programmed cells, or a whole slice it sends to another instance
  of the oracle), and applies its own XOR for them: where `S` holds, the oracle is the identity. The
  excluded set can vary between queries. A classical read at `x` returns `T x`.
* **Routing.** The query of `S` is the query of the decoder `routedAddr addr S`, which sends the
  addresses where `S` holds to `none`. So every statement about one query holds for an arbitrary
  decoder, and is instantiated at each call.
* **`TableRO`**: the state is a table `T : (x : X) → V x`, drawn uniformly; no register. A query is
  the XOR oracle gate of `typedTableAnswer enc (routedAddr addr S) T` on the lent wires, and a read
  of `x` replies `T x`.
* **`CompressedRO`**: no classical state; the register `ROWires X w` holds the database, one block
  of `w + 1` wires per address (a flag, then the value), `Option (V x)` written by
  `typedRegEmbed (enc x)` (`⊥ ↦ |0…0⟩`, `some v ↦ |1, enc x v⟩`), and the `w` wires of the read
  scratch: `|X| (w + 1) + w` wires in all. The register is dense. On each reachable history,
  `RoutedOracle.support_link` bounds the occupied cells by the number of queries and reads.
  A query is the
  typed compressed query `typedQueryGate enc (routedAddr addr S)` on the lent wires and the
  database. A read of `x` is the typed read gate on the scratch and register `x`, a measurement of
  the scratch with the outcome `h`, the reset of the scratch, and the reply `typedDecode (enc x) h`
  (`readStep`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.Port`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.Port.Lend`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.Port.Reply`: the ports.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.routedAddr`: the decoder of a routed query.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.TableRO`: the table oracle.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.ROWires`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.roLayout`: the register of the compressed oracle.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.readStep`: a typed classical read.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.CompressedRO`: the compressed oracle.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleLayout

section Ports

variable (X : Type)

/-- **The ports of the routed oracle**: a coherent `query S`, the identity on the addresses where
`S` holds, and a classical `read x`. -/
inductive Port : Type
  /-- A coherent query on the lent address and output wires, routed around the addresses where `S`
  holds. -/
  | query (S : X → Bool)
  /-- A classical read of the value at `x`. -/
  | read (x : X)

variable {X}

/-- The wires a call lends: the `a` address wires and then the `w` output wires of a query, and
nothing for a read. -/
abbrev Port.Lend (a w : ℕ) : Port X → Type
  | .query _ => Fin (a + w)
  | .read _ => Empty

/-- The replies: nothing for a query, and the value for a read. -/
abbrev Port.Reply (V : X → Type) : Port X → Type
  | .query _ => Unit
  | .read x => V x

end Ports

section Routing

variable {X : Type} {a : ℕ}

/-- **The decoder of a query routed around `S`**: `addr`, with the addresses where `S` holds sent
to `none`. -/
@[expose]
def routedAddr (addr : (Fin a → Bool) → Option X) (S : X → Bool) : (Fin a → Bool) → Option X :=
  fun c => (addr c).filter fun x => !S x

theorem routedAddr_of_true {addr : (Fin a → Bool) → Option X} {S : X → Bool} {c : Fin a → Bool}
    {x : X} (hc : addr c = some x) (hx : S x = true) : routedAddr addr S c = none := by
  simp [routedAddr, hc, hx]

theorem routedAddr_of_false {addr : (Fin a → Bool) → Option X} {S : X → Bool}
    {c : Fin a → Bool} {x : X} (hc : addr c = some x) (hx : S x = false) :
    routedAddr addr S c = some x := by
  simp [routedAddr, hc, hx]

theorem routedAddr_of_none {addr : (Fin a → Bool) → Option X} (S : X → Bool) {c : Fin a → Bool}
    (hc : addr c = none) : routedAddr addr S c = none := by
  simp [routedAddr, hc]

/-- **The answers of a routed query**: the encoding of `T x` at an address `x` where `S` fails,
and `0` where `S` holds and off the addresses. -/
theorem typedTableAnswer_routedAddr {V : X → Type} {w : ℕ} (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) (S : X → Bool) (T : (x : X) → V x) (c : Fin a → Bool) :
    typedTableAnswer enc (routedAddr addr S) T c =
      match addr c with
      | some x => if S x then fun _ => false else enc x (T x)
      | none => fun _ => false := by
  cases h : addr c with
  | none => simp only [typedTableAnswer, routedAddr_of_none S h]
  | some x =>
    cases hx : S x
    · simp [typedTableAnswer, routedAddr_of_false h hx, hx]
    · simp [typedTableAnswer, routedAddr_of_true h hx, hx]

end Routing

section Register

variable (X : Type) (w : ℕ)

/-- **The register of the compressed oracle**: the database wires `X × Fin (w + 1)` (the flag of
register `x`, then its `w` value wires), then the `w` wires of the read scratch. That is
`|X| (w + 1) + w` wires: dense by design, one register per address. -/
@[expose]
def ROWires : Type :=
  (X × Fin (w + 1)) ⊕ Fin w

/-- The positions of the register's wires: the database in the order of `finProdFinEquiv`, with
`X` enumerated by `Fintype.equivFin`, then the scratch. -/
noncomputable instance instWiresROWires [Fintype X] : Wires (ROWires X w) where
  card := Fintype.card X * (w + 1) + w
  equiv := (Equiv.sumCongr (((Fintype.equivFin X).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

variable {X w}

/-- **The layout of the database** on the register: the database wires and the scratch. -/
@[expose]
def roLayout [Fintype X] : DBLayout (ROWires X w) X w where
  db := Function.Embedding.inl
  scr := Function.Embedding.inr
  db_ne_scr _ _ := Sum.inl_ne_inr

end Register

section ReadStep

variable {X : Type} {V : X → Type} [∀ x, Nonempty (V x)] [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {w : ℕ} (enc : (x : X) → V x ↪ (Fin w → Bool)) {U : Type} [Wires U]
  {α : Type}

/-- **A typed classical read** of `x` on the layout `L`: the typed read gate on the scratch and
register `x`, a measurement of the scratch with the outcome `h`, the reset `xorConstGate h` of the
scratch, then `cont` at the decoded value `typedDecode (enc x) h`. -/
@[expose]
noncomputable def readStep (L : DBLayout U X w) (x : X)
    (cont : V x → ProbOracleComp (ClosedPorts U) α) : ProbOracleComp (ClosedPorts U) α :=
  PFunctor.FreeM.liftBind
    (Sum.inr (Sum.inl ⟨w + (w + 1), L.readEmb x, .unitary (typedReadGate (enc x))⟩)) fun _ =>
    PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨w, L.scr, .measure⟩)) fun h =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨w, L.scr, .unitary (xorConstGate h)⟩))
        fun _ => cont (typedDecode (enc x) h)

end ReadStep

section Machines

variable {X : Type} [Fintype X] [DecidableEq X] (V : X → Type) [∀ x, Fintype (V x)]
  [∀ x, Nonempty (V x)] [∀ x, DecidableEq (V x)] {a w : ℕ}
  (addr : (Fin a → Bool) → Option X) (enc : (x : X) → V x ↪ (Fin w → Bool))

/-- **The table oracle**: a uniform typed table `T` and no register. A query routed around `S`
applies the XOR oracle gate of `typedTableAnswer enc (routedAddr addr S) T` to the lent wires, and
a read of `x` replies `T x`. -/
noncomputable abbrev TableRO : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
    (Port.Lend (X := X) a w) (Port.Reply V) where
  State := TableRegister.Table V
  init := ProbComp.uniform _
  handle
    | .query S => fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + w,
        Function.Embedding.inr, .unitary (xorGate (typedTableAnswer enc (routedAddr addr S) T))⟩))
        fun _ => pure ((), T)
    | .read x => fun T => pure (T x, T)

/-- The wires of the query gate in an activation: the lent address and output wires, then the
database in the order of `dbEnum`, the order of `queryWiresEquiv`. -/
@[expose]
noncomputable def queryActWires :
    Fin (a + w + Fintype.card X * (w + 1)) ↪ ROWires X w ⊕ Fin (a + w) :=
  appendEmb Function.Embedding.inr (roLayout.dbEnum.trans Function.Embedding.inl)
    fun _ _ => Sum.inr_ne_inl

/-- **The compressed oracle**: no classical state; the typed compressed database on the register
`ROWires X w`, `|X| (w + 1)` database wires and `w` scratch wires, starting in `|0⟩`, the empty
database. A query routed around `S` applies the typed compressed query
`typedQueryGate enc (routedAddr addr S)` to the lent wires and the database, and a read of `x` is
the typed read step on register `x`. -/
noncomputable abbrev CompressedRO : QMachine (ROWires X w) (fun _ : Empty => Empty)
    OracleSpec.empty (Port.Lend (X := X) a w) (Port.Reply V) where
  State := Unit
  init := pure ()
  handle
    | .query S => fun _ => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl
        ⟨a + w + Fintype.card X * (w + 1), queryActWires,
          .unitary (typedQueryGate enc (routedAddr addr S))⟩)) fun _ => pure ((), ())
    | .read x => fun _ =>
        readStep enc (roLayout.map Function.Embedding.inl) x fun v => pure (v, ())

end Machines

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
