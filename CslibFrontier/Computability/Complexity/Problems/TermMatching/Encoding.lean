/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.TermGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Encoding matching queries on shared term graphs

Use explicit rows with unary vertex indices and unrestricted bit strings for names.
Neither a bound on arities nor a topological order is part of the input.
A frame represents each bit `b` by `[true, b]` and ends in `false`.

## Main definitions

* `encGraph` encodes the table independently of any query.
* `Instance` selects a pattern and target in that table. `encInstance` puts their
  indices before the encoded graph.
* `decoder` reads a candidate input from any word. Checking that it encodes
  back to that word rejects incomplete frames and malformed unary indices.

## Main results

* `decoder_logSpace` bounds the space for parsing a query.
* `row_logSpace`, `arity_logSpace` and `child_logSpace` give random access
  to a row, its number of slots and the vertex in a given slot.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting
open Turing.MultiTapeTM.ComputableInLogSpace

namespace Cslib.Complexity.TermMatching

/-- Framed variable bit and binary name, then a list of framed unary child indices. -/
enc_structure encRow : TermGraph.Row (List Bool) logspace where
  isVar : encBool, name : encBits, args : (encList encUnary)

/-- A table encoded in vertex order. -/
enc_structure encGraph : TermGraph (List Bool) logspace where
  rows : (encList encRow)

/-- An instance of matching with arbitrary binary names. The selected vertices
need not be roots and may coincide. -/
structure Instance where
  /-- Pattern vertex. -/
  lhs : ℕ
  /-- Target vertex. -/
  rhs : ℕ
  /-- The shared table of terms. -/
  graph : TermGraph (List Bool)

/-- Both indices select actual vertices of the table. -/
@[expose] def Instance.InBounds (p : Instance) : Prop :=
  p.lhs < p.graph.rows.length ∧ p.rhs < p.graph.rows.length

/-- Two framed unary indices followed by the table. -/
enc_structure encInstance : Instance logspace where
  lhs : encUnary, rhs : encUnary, graph : encGraph

private def rowDecoder : Decoder encRow :=
  (Decoder.bool.pair (Decoder.bits.pair Decoder.unary.list)).map
    (fun (tag, name, args) => ⟨tag, name, args⟩) (fun r => (r.isVar, r.name, r.args))
    (fun _ => rfl) (fun _ => rfl)

/-- Decoding is total. The language checks for a canonical word separately. -/
def decoder : Decoder encInstance :=
  (Decoder.unary.pair (Decoder.unary.pair rowDecoder.list)).map
    (fun (lhs, rhs, rows) => ⟨lhs, rhs, ⟨rows⟩⟩) (fun p => (p.lhs, p.rhs, p.graph.rows))
    (fun _ => rfl) (fun _ => rfl)

/-- Decode without storing the graph. -/
theorem decoder_logSpace : ComputableInLogSpace decoder.decode encBits encInstance := by
  have hu : ComputableInLogSpace Decoder.unary.decode encBits encUnary := bitsLength
  have hb : ComputableInLogSpace Decoder.bool.decode encBits encBool := bitsHeadD false
  have hw : ComputableInLogSpace Decoder.bits.decode encBits encBits := .id
  have hr : ComputableInLogSpace rowDecoder.decode encBits encRow :=
    (Decoder.pair_logSpace hb (Decoder.pair_logSpace hw (Decoder.list_logSpace hu))).congr
      fun _ => rfl
  exact (Decoder.pair_logSpace hu
    (Decoder.pair_logSpace hu (Decoder.list_logSpace hr))).congr fun _ => rfl

variable {α : Type} {e : α ↪ List Bool} {g : α → TermGraph (List Bool)} {x i : α → ℕ}

/-- Look up a vertex in the input table. -/
@[scoped fun_prop]
theorem row_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) :
    ComputableInLogSpace (fun a => (g a).row (x a)) e encRow :=
  (optionGetD default).comp' (getElem?' (encGraph_rows_logSpace.comp' hg) hx)

/-- Count the argument slots of a vertex. -/
@[scoped fun_prop]
theorem arity_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) :
    ComputableInLogSpace (fun a => (g a).arity (x a)) e encUnary :=
  listLength.comp' (encRow_args_logSpace.comp' (row_logSpace hg hx))

/-- Follow an argument slot. -/
@[scoped fun_prop]
theorem child_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hi : ComputableInLogSpace i e encUnary) :
    ComputableInLogSpace (fun a => (g a).child (x a) (i a)) e encUnary :=
  (optionGetD 0).comp' (getElem?' (encRow_args_logSpace.comp' (row_logSpace hg hx)) hi)

end Cslib.Complexity.TermMatching
