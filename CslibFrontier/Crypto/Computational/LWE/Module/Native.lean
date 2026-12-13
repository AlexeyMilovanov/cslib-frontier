/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.RealizePPT

/-!
# Native decoding of Module-LWE sample words

A Module-LWE sample `(A, b)` is encoded by `ModuleLWE.encodeSample` as the rows of the expanded
matrix `expandModuleMatrix A` and the flattened residues of `b`. This module reads the residue lists
of the polynomials back from these words with total list functions that have plain
polynomial-time certificates in unary dimensions: `ModuleLWE.entryResidues` reads the entries of
`A` from column `0` of each rotation block (`entryResidues_encodeMatrix`), and
`ModuleLWE.chunkResidues` splits the residues of `b` into polynomials
(`chunkResidues_flattenPolyVec`). Reductions that receive a sample word and build words of their
own from it use them. This is original supporting representation algebra; it makes no security
claim.

## Main definitions

* `Cslib.Crypto.ModuleLWE.entryResidues`, `Cslib.Crypto.ModuleLWE.chunkResidues`: reading residue
  lists from expanded rows and from flattened residues.
* `Cslib.Crypto.ModuleLWE.sampleDecoder`: the decoder of sample words.

## Main results

* `Cslib.Crypto.ModuleLWE.entryResidues_encodeMatrix`,
  `Cslib.Crypto.ModuleLWE.chunkResidues_flattenPolyVec`: the list functions read the residues of
  the encoded polynomials.
* `Turing.MultiTapeTM.ComputableInPolyTime.entryResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.chunkResidues`: their certificates.
* `Cslib.Crypto.ModuleLWE.Input.computableInPolyTime_secParam`,
  `Cslib.Crypto.ModuleLWE.Input.computableInPolyTime_sampleDecoded`,
  `Cslib.Crypto.ModuleLWE.Input.computableInPolyTime_matrixResidues`,
  `Cslib.Crypto.ModuleLWE.Input.computableInPolyTime_targetResidues`: polynomial-time decoding of
  `ModuleLWE.Input` fields from `ModuleLWE.encInput`.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

namespace ModuleLWE

/-- The residue lists of the polynomial entries of a `d × k` module matrix, read from the rows of
its expansion `expandModuleMatrix`: coefficient `t` of entry `(i, j)` is the entry in row
`t + n * i` and column `n * j`. -/
def entryResidues (d k n : ℕ) (rows : List (List ℕ)) : List (List (List ℕ)) :=
  (List.range d).map fun i => (List.range k).map fun j => (List.range n).map fun t =>
    (rows.getD (t + n * i) []).getD (n * j) 0

/-- Split a flattened residue list into `k` residue lists of `n` coefficients: coefficient `t` of
polynomial `j` is entry `t + n * j`, the layout of `flattenPolyVec`. -/
def chunkResidues (k n : ℕ) (flat : List ℕ) : List (List ℕ) :=
  (List.range k).map fun j => (List.range n).map fun t => flat.getD (t + n * j) 0

/-- The decoder of sample words `encodeSample (A, b)`: the expanded rows of `A` and the flattened
residues of `b`. -/
def sampleDecoder : Decoder (encProd encBits (encList encNat)) :=
  Decoder.pair Decoder.bits (Decoder.list Decoder.nat)

/-- Reading the entries of the expanded rows of an encoded module matrix gives the residue lists of
its entries. -/
theorem entryResidues_encodeMatrix {d k n q : ℕ}
    (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) :
    entryResidues d k n ((Decoder.list (Decoder.list Decoder.nat)).decode
      (ModuleSIS.encodeMatrix A)) = List.ofFn fun i => polyVecResidues (A i) := by
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  refine List.ext_getElem (by simp [entryResidues]) fun i h₁ _ =>
    List.ext_getElem (by simp [entryResidues, polyVecResidues]) fun j h₃ _ =>
      List.ext_getElem (by simp [entryResidues, polyVecResidues, polyResidues]) fun t h₅ _ => ?_
  have hi : i < d := by simpa [entryResidues] using h₁
  have hj : j < k := by simpa [entryResidues] using h₃
  have ht : t < n := by simpa [entryResidues] using h₅
  have hrow : t + n * i < d * n := by nlinarith
  have hcol : n * j < k * n := by nlinarith
  have hr : (⟨t + n * i, hrow⟩ : Fin (d * n)) = finProdFinEquiv (⟨i, hi⟩, ⟨t, ht⟩) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hc : (⟨n * j, hcol⟩ : Fin (k * n)) = finProdFinEquiv (⟨j, hj⟩, ⟨0, by omega⟩) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp [entryResidues, polyVecResidues, polyResidues, List.getD_eq_getElem?_getD, hrow, hcol,
    hr, hc, expandModuleMatrix_apply, rotMatrix]

/-- Chunking the flattened residues of a polynomial vector recovers its residue lists. -/
theorem chunkResidues_flattenPolyVec {k n q : ℕ} (v : Fin k → Fin n → ZMod q) :
    chunkResidues k n (List.ofFn fun c => (flattenPolyVec v c).val) = polyVecResidues v := by
  refine List.ext_getElem (by simp [chunkResidues, polyVecResidues]) fun j h₁ _ =>
    List.ext_getElem (by simp [chunkResidues, polyVecResidues, polyResidues]) fun t h₃ _ => ?_
  have hj : j < k := by simpa [chunkResidues] using h₁
  have ht : t < n := by simpa [chunkResidues] using h₃
  have hidx : t + n * j < k * n := by nlinarith
  have hc : (⟨t + n * j, hidx⟩ : Fin (k * n)) = finProdFinEquiv (⟨j, hj⟩, ⟨t, ht⟩) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp only [chunkResidues, List.getElem_map, List.getElem_range, polyVecResidues, polyResidues,
    List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, dite_true,
    Option.getD_some, hc, flattenPolyVec, Function.comp_apply, Equiv.symm_apply_apply,
    Function.uncurry_apply_pair]

end ModuleLWE

end Cslib.Crypto

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Reading the entries of a module matrix from expanded rows, with computed unary dimensions. -/
@[fun_prop]
theorem entryResidues {d k n : α → ℕ} {rows : α → List (List ℕ)}
    (hd : ComputableInPolyTime d input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hrows : ComputableInPolyTime rows input Cslib.Crypto.encPolyVecResidues) :
    ComputableInPolyTime (fun x => Cslib.Crypto.ModuleLWE.entryResidues (d x) (k x) (n x) (rows x))
      input (encList Cslib.Crypto.encPolyVecResidues) := by
  realize_ppt [Cslib.Crypto.ModuleLWE.entryResidues]

/-- Chunking a flattened residue list, with computed unary dimensions. -/
@[fun_prop]
theorem chunkResidues {k n : α → ℕ} {flat : α → List ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hn : ComputableInPolyTime n input encUnary)
    (hflat : ComputableInPolyTime flat input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.ModuleLWE.chunkResidues (k x) (n x) (flat x))
      input Cslib.Crypto.encPolyVecResidues := by
  realize_ppt [Cslib.Crypto.ModuleLWE.chunkResidues]

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.Crypto.ModuleLWE

open Turing.MultiTapeTM

/-- Extracting the unary security parameter from a computed Module-LWE input. -/
@[fun_prop]
theorem Input.computableInPolyTime_secParam {α : Type} {input : α ↪ List Bool}
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {g : α → Input m d n q}
    (hg : ComputableInPolyTime g input (encInput m d n q)) :
    ComputableInPolyTime (fun x => (g x).secParam) input encUnary :=
  ((ComputableInPolyTime.of_eq (f := Input.words) fun _ => rfl).comp hg).fst'

/-- Decoding the sample word `(encodeMatrix (g x).matrix, flattened (g x).target)` of a computed
Module-LWE input. -/
@[fun_prop]
theorem Input.computableInPolyTime_sampleDecoded {α : Type} {input : α ↪ List Bool}
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {g : α → Input m d n q}
    (hg : ComputableInPolyTime g input (encInput m d n q)) :
    ComputableInPolyTime
      (fun x => sampleDecoder.decode (encodeSample ((g x).matrix, (g x).target)))
      input (encProd encBits (encList encNat)) := by
  have hwords : ComputableInPolyTime
      (fun x => ((g x).secParam, encodeSample ((g x).matrix, (g x).target)))
      input (encProd encUnary encBits) :=
    (ComputableInPolyTime.of_eq (f := Input.words) fun _ => rfl).comp hg
  have _ := hwords.snd'
  realize_ppt

/-- Reading the row-major residue lists of `(g x).matrix` from a computed Module-LWE input when the
unary dimensions `m`, `d`, `n` are polynomial-time computable. -/
@[fun_prop]
theorem Input.computableInPolyTime_matrixResidues {α : Type} {input : α ↪ List Bool}
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {g : α → Input m d n q}
    (hg : ComputableInPolyTime g input (encInput m d n q))
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime
      (fun x => List.ofFn fun i => polyVecResidues ((g x).matrix i))
      input (encList encPolyVecResidues) := by
  have _ := Input.computableInPolyTime_secParam hg
  have _ := Input.computableInPolyTime_sampleDecoded hg
  refine (by realize_ppt : ComputableInPolyTime
      (fun x => entryResidues (m (g x).secParam) (d (g x).secParam) (n (g x).secParam)
        ((Decoder.list (Decoder.list Decoder.nat)).decode
          (sampleDecoder.decode (encodeSample ((g x).matrix, (g x).target))).1))
      input (encList encPolyVecResidues)).of_enc_eq fun x =>
    congrArg (encList encPolyVecResidues) ?_
  simpa only [encodeSample, sampleDecoder.decode_enc] using
    (entryResidues_encodeMatrix (g x).matrix).symm

/-- Reading the polynomial residue lists of `(g x).target` from a computed Module-LWE input when the
unary dimensions `m`, `n` are polynomial-time computable. -/
@[fun_prop]
theorem Input.computableInPolyTime_targetResidues {α : Type} {input : α ↪ List Bool}
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {g : α → Input m d n q}
    (hg : ComputableInPolyTime g input (encInput m d n q))
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime (fun x => polyVecResidues (g x).target)
      input encPolyVecResidues := by
  have _ := Input.computableInPolyTime_secParam hg
  have _ := Input.computableInPolyTime_sampleDecoded hg
  refine (by realize_ppt : ComputableInPolyTime
      (fun x => chunkResidues (m (g x).secParam) (n (g x).secParam)
        (sampleDecoder.decode (encodeSample ((g x).matrix, (g x).target))).2)
      input encPolyVecResidues).of_enc_eq fun x => congrArg encPolyVecResidues ?_
  simpa only [encodeSample, sampleDecoder.decode_enc] using
    (chunkResidues_flattenPolyVec (g x).target).symm

end Cslib.Crypto.ModuleLWE
