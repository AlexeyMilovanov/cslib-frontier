/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import Mathlib.Data.ZMod.Basic

/-!
# Evaluating public compressor tallies modulo a positive integer

A public path supplies one binary exponent for each fixed compressor scalar.
Binary modular powering keeps these exponent words short even when the number
of occurrences is large. The frame delimits the modulus and term list before
the raw guess bits. Evaluation works for any positive modulus, including the prime
specialization in Section 19.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  evaluating the tallied compressor monomial][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Turing.MultiTapeTM Cslib.Encoding ComputableInPolyTime

/-- A fixed scalar representative and its publicly tallied exponent in little-endian bits. -/
structure CompressorTallyTerm where
  /-- Natural representative of the compressor scalar. -/
  scalar : ℕ
  /-- Little-endian exponent word. -/
  exponent : List Bool

/-- The term encoding delimits the binary scalar and preserves the fixed-width exponent bits. -/
enc_structure encCompressorTallyTerm : CompressorTallyTerm where
  scalar : encNat,
  exponent : Turing.MultiTapeTM.encBits

/-- A modulus, the tallied scalar terms, and an independent comparison word. -/
structure CompressorTally where
  /-- Modulus used for the public tally. -/
  modulus : ℕ
  /-- One term per listed compressor scalar. -/
  terms : List CompressorTallyTerm
  /-- Little-endian threshold guess. -/
  guess : List Bool

/-- The public encoding preserves all exponent and comparison bits, including leading zeros. -/
enc_structure encCompressorTally : CompressorTally where
  modulus : encNat,
  terms : (encList encCompressorTallyTerm),
  guess : Turing.MultiTapeTM.encBits

/-- The caller's immutable frame contains the modulus and exponent tally before the fresh bits. -/
@[expose] def compressorTallySource (p : ℕ) (terms : List CompressorTallyTerm) : List Bool :=
  encCompressorTally ⟨p, terms, []⟩

/-- The last field is the raw comparison word, so it can be appended after the caller's data. -/
theorem encCompressorTally_eq_append (p : ℕ) (terms : List CompressorTallyTerm)
    (guess : List Bool) :
    encCompressorTally ⟨p, terms, guess⟩ = compressorTallySource p terms ++ guess := by
  simp [compressorTallySource, encCompressorTally_apply, encCompressorTallyFields,
    Cslib.Encoding.encProd_apply, Turing.MultiTapeTM.encBits, List.append_assoc]

/-- The frame length is determined by the scalar and exponent bit lengths and their separators. -/
theorem compressorTallySource_length (p : ℕ) (terms : List CompressorTallyTerm) :
    (compressorTallySource p terms).length =
      2 * (encNat p).length + 1 +
        (2 * (terms.map fun t => 2 * (2 * (encNat t.scalar).length + 1 + t.exponent.length) + 1).sum
          + 1) := by
  simp only [compressorTallySource, encCompressorTally_apply, encCompressorTallyFields,
    encCompressorTallyTerm_apply, encCompressorTallyTermFields, Cslib.Encoding.length_encProd,
    Turing.MultiTapeTM.length_encList, Turing.MultiTapeTM.encBits, Function.Embedding.refl_apply,
    List.length_nil, Nat.add_zero]

/-- Product of the powers of the compressor scalars in the residue ring. -/
@[expose] def compressorMonomial (p : ℕ) (terms : List CompressorTallyTerm) : ZMod p :=
  (terms.map fun t => (t.scalar : ZMod p) ^ ofBits t.exponent).prod

/-- Natural representative computed by modular powering and multiplication. -/
@[expose] def CompressorTally.residue (a : CompressorTally) : ℕ :=
  ((a.terms.map fun term => powMod (max a.modulus 1) term.scalar (ofBits term.exponent)).prod) %
    max a.modulus 1

/-- The comparison accepts precisely the guesses below the modular product. -/
@[expose] def CompressorTally.accepts (a : CompressorTally) : Bool :=
  decide (ofBits a.guess < a.residue)

/-- Binary powering and the product take polynomial bit time in the encoded tally. -/
theorem computableInPolyTime_compressorTally_residue :
    ComputableInPolyTime CompressorTally.residue encCompressorTally encNat := by
  have h := id' (encIn := encCompressorTally)
  have hm := binary_max' (encCompressorTally_modulus_polyTime h) (const 1)
  let f (q : ℕ × CompressorTallyTerm) := powMod q.1 q.2.scalar (ofBits q.2.exponent)
  have hf : ComputableInPolyTime f (encProd encNat encCompressorTallyTerm) encNat :=
    computableInPolyTime_powMod (fst _ _)
      (encCompressorTallyTerm_scalar_polyTime (snd _ _))
      (bitsToNat.comp (encCompressorTallyTerm_exponent_polyTime (snd _ _)))
  have hs := mapWith hf hm (encCompressorTally_terms_polyTime h)
  exact binary_mod' (binary_prod.comp hs) hm

/-- The final comparison also takes polynomial bit time. -/
theorem computableInPolyTime_compressorTally_accepts :
    ComputableInPolyTime CompressorTally.accepts encCompressorTally encBool :=
  binary_lt' (bitsToNat.comp (encCompressorTally_guess_polyTime id'))
    computableInPolyTime_compressorTally_residue

/-- The modular evaluator computes the representative of the actual compressor monomial. -/
theorem CompressorTally.residue_eq_val (a : CompressorTally) [NeZero a.modulus] :
    a.residue = (compressorMonomial a.modulus a.terms).val := by
  let p := a.modulus
  have hp : 0 < p := NeZero.pos _
  unfold CompressorTally.residue
  rw [max_eq_left hp]
  let values := a.terms.map fun t => powMod p t.scalar (ofBits t.exponent)
  change values.prod % p = ((a.terms.map fun t => (t.scalar : ZMod p) ^ ofBits t.exponent).prod).val
  have hlt := Nat.mod_lt values.prod hp
  rw [← ZMod.val_natCast_of_lt hlt, ZMod.natCast_mod, Nat.cast_list_prod]
  congr 2
  dsimp only [values]
  rw [List.map_map]
  exact List.map_congr_left (fun t _ => natCast_powMod hp.ne' t.scalar (ofBits t.exponent))

end Cslib.Circuits.Arithmetic.ParseTable

end
