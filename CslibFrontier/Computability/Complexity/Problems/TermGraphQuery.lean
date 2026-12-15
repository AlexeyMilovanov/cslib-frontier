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
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Encoding two-vertex queries on shared term graphs

Use explicit rows with unary vertex indices and unrestricted bit strings for names.
Neither a bound on arities nor a topological order is part of the input.
A frame represents each bit `b` by `[true, b]` and ends in `false`.

## Main definitions

* `encGraph` encodes the table independently of any query.
* `Instance` selects two vertices in that table. `encInstance` puts their
  indices before the encoded graph.
* `decoder` reads a candidate input from any word. Checking that it encodes
  back to that word rejects incomplete frames and malformed unary indices.

## Main results

* `decoder_logSpace` bounds the space for parsing a query.
* `localWords_mem_L` checks canonical inputs and all local conditions in L.
  Matching tests acyclicity by paths. Finite unification enforces it by equations.
* `row_logSpace`, `arity_logSpace` and `child_logSpace` give random access
  to a row, its number of slots and the vertex in a given slot.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting
open Turing.MultiTapeTM.ComputableInLogSpace

namespace Cslib.Complexity.TermGraphQuery

/-- Framed variable bit and binary name, then a list of framed unary child indices. -/
enc_structure encRow : TermGraph.Row (List Bool) logspace where
  isVar : encBool, name : encBits, args : (encList encUnary)

/-- A table encoded in vertex order. -/
enc_structure encGraph : TermGraph (List Bool) logspace where
  rows : (encList encRow)

/-- A query for matching or unification with arbitrary binary names. The vertices
need not be roots and may coincide. -/
structure Instance where
  /-- Left vertex. -/
  lhs : ℕ
  /-- Right vertex. -/
  rhs : ℕ
  /-- The shared table of terms. -/
  graph : TermGraph (List Bool)

/-- Both indices select actual vertices of the table. -/
@[expose] def Instance.InBounds (p : Instance) : Prop :=
  p.lhs < p.graph.rows.length ∧ p.rhs < p.graph.rows.length

/-- Two framed unary indices followed by the table. -/
enc_structure encInstance : Instance logspace where
  lhs : encUnary, rhs : encUnary, graph : encGraph

-- The word layout of the original matching queries, now shared with unification.
private example (r : TermGraph.Row (List Bool)) :
    encRow r = encProd encBool (encProd encBits (encList encUnary)) (r.isVar, r.name, r.args) :=
  rfl

private example (p : Instance) :
    encInstance p = encProd encUnary (encProd encUnary (encList encRow))
      (p.lhs, p.rhs, p.graph.rows) :=
  rfl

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

/-! ### Checking a table without following paths -/

/-- Count the rows of the table. -/
@[scoped fun_prop]
theorem size_logSpace (hg : ComputableInLogSpace g e encGraph) :
    ComputableInLogSpace (fun a => (g a).rows.length) e encUnary :=
  listLength.comp' (encGraph_rows_logSpace.comp' hg)

private theorem localChecks (onlySimple : Bool) :
    {p | p.InBounds ∧ p.graph.WellFormed ∧ (onlySimple → p.graph.Simple)} ∈ L encInstance := by
  simp only [Instance.InBounds, TermGraph.wellFormed_iff, TermGraph.Simple]
  -- Realize each bounded quantifier by a stream of bits. The choice of
  -- Decidable instance does not affect the machine built by the proof.
  classical
  refine ⟨_, ?_, fun _ => decide_eq_true_iff.symm⟩
  simp only [Set.mem_ofPred_eq, Bool.decide_and, decide_implies, dite_eq_ite]
  refine bool_and (by fun_prop) (bool_and (bool_and ?_ (bool_and ?_ ?_))
    (ite_decide (encC := encBool) (.const _) ?_ (.const true)))
  all_goals
    repeat refine forall_lt (by fun_prop) ?_
    try simp only [decide_implies, dite_eq_ite, Bool.decide_and]
    fun_prop

/-- Check exact framing, the two indices, the local row conditions and optionally
the restriction on sharing. This test deliberately allows cycles. -/
theorem localWords_mem_L (onlySimple : Bool) :
    encInstance '' {p | p.InBounds ∧ p.graph.WellFormed ∧ (onlySimple → p.graph.Simple)}
      ∈ L encBits := by
  obtain ⟨f, hf, h⟩ := localChecks onlySimple
  have inv : Function.LeftInverse decoder.decode encInstance := decoder.decode_enc
  rw [inv.image_eq]
  refine ⟨_, (decoder_logSpace.encoding_comp.equal .id).bool_and (hf.comp' decoder_logSpace),
    fun w => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Bool.and_eq_true, decide_eq_true_eq, h]
  exact and_congr_left' ⟨fun hw => inv.rightInvOn_range hw, fun eq => ⟨_, eq⟩⟩

end Cslib.Complexity.TermGraphQuery
