/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Pure-Scalar 4-Transcript Step Extractor

Word-level realization of the pure-scalar 4-transcript single-step extractor `ipaExtractStepScalar`
from `CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPABasisDecompWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encIPABasisDecompWord`: word-level generator-basis
  decomposition `(a, b, z)` matching `Protocols.BulletproofIPA.IPABasisDecomp`.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPAExtractResultWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encIPAExtractResultWord`: sum-encoded step-extractor output
  returning either a folded-up witness `.witness w` or a discrete-log relation `.relation rel`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractStepWord`: uniform pure-scalar 3-of-4 Lagrange
  Vandermonde inversion and 4th-transcript consistency check.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaExtractStepWord`: uniform
  `ComputableInPolyTime` certificate for `ipaExtractStepWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractStepWord_witness_spec`: soundness of the
  `.witness` branch (produces an opening `w` for `P` folding to all four transcripts).
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractStepWord_relation_spec`: soundness of the
  `.relation` branch (produces a nontrivial `DLRelation gens`).
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractStepWord_of_foldWitness`: honest folded witnesses
  always take the `.witness` branch and recover `w.toWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractStepWord_wordToWitness`: invariance under
  reducing raw natural-number challenges and witness coordinates modulo `F.order d`.

## Implementation notes

* The extractor performs only field arithmetic modulo `q = F.order d` (no group operations),
  reconstructing `(L, P, R)` basis decompositions as an internal `IPATripleDecompWord` record
  mirroring `Protocols.BulletproofIPA.IPATripleDecomp` and checking discrepancy decompositions
  across all four challenges.
* `IPAExtractResultWord` is encoded via `encSum` over `encIPAWitnessWord` and
  `encIPABasisDecompWord`, giving direct `ComputableInPolyTime` certificates for the constructors
  and optional projections `witness?` / `relation?`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Cslib.Crypto.Protocols.BulletproofIPA

/-! ## Extractor types and encodings -/

/-- Word-level generator-basis decomposition `(a, b, z)` matching `IPABasisDecomp`. -/
@[ext] structure IPABasisDecompWord where
  /-- Scalar weights on generator vector `g`. -/
  a : List ℕ
  /-- Scalar weights on generator vector `h`. -/
  b : List ℕ
  /-- Scalar weight on generator `u`. -/
  z : ℕ
  deriving DecidableEq, Repr

/-- Word encoding `enc_structure encIPABasisDecompWord` for `IPABasisDecompWord`. -/
enc_structure encIPABasisDecompWord : IPABasisDecompWord where
  a : (encList encNat),
  b : (encList encNat),
  z : encNat

/-- Encode a field-valued generator-basis decomposition into an `IPABasisDecompWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPABasisDecomp.toWord {q n : ℕ}
    (dec : IPABasisDecomp (ZMod q) n) : IPABasisDecompWord where
  a := List.ofFn fun i => (dec.a i).val
  b := List.ofFn fun i => (dec.b i).val
  z := dec.z.val

/-- Coordinate length and modulus bounds for a word-level generator-basis decomposition: both
vectors have length at most `n` and every entry is strictly below `q`. -/
structure IPABasisDecompWord.IsBounded (q n : ℕ) (dec : IPABasisDecompWord) : Prop where
  /-- Left vector has length at most `n`. -/
  a_length : dec.a.length ≤ n
  /-- Right vector has length at most `n`. -/
  b_length : dec.b.length ≤ n
  /-- Every left scalar is strictly below `q`. -/
  a_lt : ∀ v ∈ dec.a, v < q
  /-- Every right scalar is strictly below `q`. -/
  b_lt : ∀ v ∈ dec.b, v < q
  /-- The `u`-scalar is strictly below `q`. -/
  z_lt : dec.z < q

/-- Output of the word-level single-step extractor: either a folded-up witness `IPAWitnessWord` or
a nontrivial generator-basis relation `IPABasisDecompWord`. -/
inductive IPAExtractResultWord where
  | witness (w : IPAWitnessWord)
  | relation (rel : IPABasisDecompWord)
  deriving DecidableEq

/-- Coordinate length and modulus bounds for an `IPAExtractResultWord`. -/
@[expose] def IPAExtractResultWord.IsBounded (q n : ℕ) : IPAExtractResultWord → Prop
  | .witness w => w.IsBounded q n
  | .relation rel => rel.IsBounded q n

private def IPAExtractResultWord.toSum :
    IPAExtractResultWord → IPAWitnessWord ⊕ IPABasisDecompWord
  | .witness w => .inl w
  | .relation rel => .inr rel

/-- Extract `some w` when the step extractor returned `.witness w`, else `none`. -/
@[expose] def IPAExtractResultWord.witness? : IPAExtractResultWord → Option IPAWitnessWord
  | .witness w => some w
  | .relation _ => none

/-- Extract `some rel` when the step extractor returned `.relation rel`, else `none`. -/
@[expose] def IPAExtractResultWord.relation? : IPAExtractResultWord → Option IPABasisDecompWord
  | .witness _ => none
  | .relation rel => some rel

/-- Word encoding for `IPAExtractResultWord` backed by `encSum`. -/
def encIPAExtractResultWord : IPAExtractResultWord ↪ List Bool where
  toFun r := encSum encIPAWitnessWord encIPABasisDecompWord r.toSum
  inj' a b h := by
    have hab := (encSum encIPAWitnessWord encIPABasisDecompWord).injective h
    cases a <;> cases b <;> simp_all [IPAExtractResultWord.toSum]

/-- `IPAExtractResultWord.witness` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipaExtractWitness :
    ComputableInPolyTime IPAExtractResultWord.witness encIPAWitnessWord encIPAExtractResultWord :=
  (ComputableInPolyTime.sumInl encIPAWitnessWord encIPABasisDecompWord).of_enc_eq fun _ => rfl

/-- `IPAExtractResultWord.relation` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipaExtractRelation :
    ComputableInPolyTime IPAExtractResultWord.relation
      encIPABasisDecompWord encIPAExtractResultWord :=
  (ComputableInPolyTime.sumInr encIPAWitnessWord encIPABasisDecompWord).of_enc_eq fun _ => rfl

/-- `IPAExtractResultWord.witness?` preserves polynomial-time computability. -/
@[fun_prop] theorem computableInPolyTime_ipaExtractWitness? {α : Type} {enc : α ↪ List Bool}
    {r : α → IPAExtractResultWord}
    (hr : ComputableInPolyTime r enc encIPAExtractResultWord) :
    ComputableInPolyTime (fun a => (r a).witness?) enc (encSilentOption encIPAWitnessWord) :=
  let hsum : ComputableInPolyTime (fun a => (r a).toSum) enc
      (encSum encIPAWitnessWord encIPABasisDecompWord) := hr.of_enc_eq fun _ => rfl
  (ComputableInPolyTime.sumGetLeft? hsum).of_enc_eq fun a => by cases r a <;> rfl

/-- `IPAExtractResultWord.relation?` preserves polynomial-time computability. -/
@[fun_prop] theorem computableInPolyTime_ipaExtractRelation? {α : Type} {enc : α ↪ List Bool}
    {r : α → IPAExtractResultWord}
    (hr : ComputableInPolyTime r enc encIPAExtractResultWord) :
    ComputableInPolyTime (fun a => (r a).relation?) enc
      (encSilentOption encIPABasisDecompWord) :=
  let hsum : ComputableInPolyTime (fun a => (r a).toSum) enc
      (encSum encIPAWitnessWord encIPABasisDecompWord) := hr.of_enc_eq fun _ => rfl
  (ComputableInPolyTime.sumGetRight? hsum).of_enc_eq fun a => by cases r a <;> rfl

/-- Encoding length of a bounded `IPAExtractResultWord` is linear in `n * (encNat q).length`. -/
theorem length_encIPAExtractResultWord_le {q n : ℕ} {r : IPAExtractResultWord}
    (hr : r.IsBounded q n) :
    (encIPAExtractResultWord r).length ≤
      9 * (n * (2 * (encNat q).length + 1)) + 3 * (encNat q).length + 12 := by
  cases r with
  | witness w =>
    have ha := length_encList_le_mul encNat hr.a_length fun v hv =>
      length_encNat_mono (hr.a_lt v hv).le
    have hb := length_encList_le_mul encNat hr.b_length fun v hv =>
      length_encNat_mono (hr.b_lt v hv).le
    simp only [encIPAExtractResultWord, IPAExtractResultWord.toSum, Function.Embedding.coeFn_mk]
    enc_len [encIPAWitnessWord_apply]
  | relation rel =>
    have ha := length_encList_le_mul encNat hr.a_length fun v hv =>
      length_encNat_mono (hr.a_lt v hv).le
    have hb := length_encList_le_mul encNat hr.b_length fun v hv =>
      length_encNat_mono (hr.b_lt v hv).le
    have hz := length_encNat_mono hr.z_lt.le
    simp only [encIPAExtractResultWord, IPAExtractResultWord.toSum, Function.Embedding.coeFn_mk]
    enc_len [encIPABasisDecompWord_apply]

/-- Word-level triple of reconstructed `(L, P, R)` generator-basis decompositions matching
`IPATripleDecomp`. -/
@[ext] private structure IPATripleDecompWord where
  L : IPABasisDecompWord
  P : IPABasisDecompWord
  R : IPABasisDecompWord
  deriving DecidableEq

/-- Bit-string encoding of `IPATripleDecompWord`. -/
private enc_structure encIPATripleDecompWord : IPATripleDecompWord where
  L : encIPABasisDecompWord,
  P : encIPABasisDecompWord,
  R : encIPABasisDecompWord

/-! ## Extractor definitions -/

variable (F : PrimeOrderGroupFamily)

/-- Modular subtraction on natural numbers reduced modulo `q`. -/
private def subModNat (q a b : ℕ) : ℕ :=
  (a % q + q - b % q) % q

/-- Componentwise sum modulo `q` of two generator-basis decompositions. -/
private def basisAddWord (q : ℕ) (d₁ d₂ : IPABasisDecompWord) : IPABasisDecompWord where
  a := (d₁.a.zip d₂.a).map fun p => (p.1 + p.2) % q
  b := (d₁.b.zip d₂.b).map fun p => (p.1 + p.2) % q
  z := (d₁.z + d₂.z) % q

/-- Componentwise difference modulo `q` of two generator-basis decompositions. -/
private def basisSubWord (q : ℕ) (d₁ d₂ : IPABasisDecompWord) : IPABasisDecompWord where
  a := (d₁.a.zip d₂.a).map fun p => subModNat q p.1 p.2
  b := (d₁.b.zip d₂.b).map fun p => subModNat q p.1 p.2
  z := subModNat q d₁.z d₂.z

/-- Componentwise scalar multiplication modulo `q` of a generator-basis decomposition. -/
private def basisSMulWord (q c : ℕ) (d : IPABasisDecompWord) : IPABasisDecompWord where
  a := d.a.map fun v => (c * v) % q
  b := d.b.map fun v => (c * v) % q
  z := (c * d.z) % q

/-- Expand half-length vectors `(a, b)` at challenge `x` with scalar `z` into un-folded
generator-basis coordinates modulo `F.order d`. -/
def foldDecompVecWord (d : F.Desc) (x : ℕ) (a b : List ℕ) (z : ℕ) : IPABasisDecompWord :=
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  { a := (a.map fun v => (xi * v) % q) ++ (a.map fun v => (xm * v) % q)
    b := (b.map fun v => (xm * v) % q) ++ (b.map fun v => (xi * v) % q)
    z := z % q }

/-- Expand a folded witness `w'` at challenge `x` into its un-folded generator-basis coordinates. -/
private def foldDecompWord (d : F.Desc) (x : ℕ) (w' : IPAWitnessWord) : IPABasisDecompWord :=
  F.foldDecompVecWord d x w'.a w'.b (dotProductNat (F.order d) w'.a w'.b)

/-- Lagrange denominator `(a - b) * (a - c) mod q`. -/
private def lagrangeDenomWord (q a b c : ℕ) : ℕ :=
  (subModNat q a b * subModNat q a c) % q

/-- Three-term weighted linear combination of `IPABasisDecompWord`s modulo `q`. -/
private def weightedDecomp3Word (q c0 c1 c2 : ℕ)
    (d0 d1 d2 : IPABasisDecompWord) : IPABasisDecompWord :=
  basisAddWord q (basisSMulWord q c0 d0)
    (basisAddWord q (basisSMulWord q c1 d1) (basisSMulWord q c2 d2))

/-- Word-level 3-of-4 Lagrange Vandermonde reconstruction of `(L, P, R)` decompositions. -/
private def ipaExtract3Word (d : F.Desc) (x0 x1 x2 : ℕ)
    (w0 w1 w2 : IPAWitnessWord) : IPATripleDecompWord :=
  let q := F.order d
  let x0m := x0 % q
  let x1m := x1 % q
  let x2m := x2 % q
  let y0 := (x0m * x0m) % q
  let y1 := (x1m * x1m) % q
  let y2 := (x2m * x2m) % q
  let inv0 := invModNat q (lagrangeDenomWord q y0 y1 y2)
  let inv1 := invModNat q (lagrangeDenomWord q y1 y0 y2)
  let inv2 := invModNat q (lagrangeDenomWord q y2 y0 y1)
  let f0 := F.foldDecompWord d x0 w0
  let f1 := F.foldDecompWord d x1 w1
  let f2 := F.foldDecompWord d x2 w2
  let decL := weightedDecomp3Word q ((inv0 * y0) % q) ((inv1 * y1) % q) ((inv2 * y2) % q)
    f0 f1 f2
  let p0 := (negModNat q ((y1 + y2) % q) * inv0) % q
  let p1 := (negModNat q ((y0 + y2) % q) * inv1) % q
  let p2 := (negModNat q ((y0 + y1) % q) * inv2) % q
  let decP := weightedDecomp3Word q ((p0 * y0) % q) ((p1 * y1) % q) ((p2 * y2) % q) f0 f1 f2
  let r0 := (((y1 * y2) % q) * inv0) % q
  let r1 := (((y0 * y2) % q) * inv1) % q
  let r2 := (((y0 * y1) % q) * inv2) % q
  let decR := weightedDecomp3Word q ((r0 * y0) % q) ((r1 * y1) % q) ((r2 * y2) % q) f0 f1 f2
  ⟨decL, decP, decR⟩

/-- Discrepancy decomposition `x^2 • decL + decP + x^{-2} • decR - foldDecomp x w'` modulo `q`. -/
private def stepDiscrepancyWord (d : F.Desc) (decL decP decR : IPABasisDecompWord)
    (x : ℕ) (w' : IPAWitnessWord) : IPABasisDecompWord :=
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  let x2 := (xm * xm) % q
  let xi2 := (xi * xi) % q
  let lhs := basisAddWord q (basisSMulWord q x2 decL)
    (basisAddWord q decP (basisSMulWord q xi2 decR))
  basisSubWord q lhs (F.foldDecompWord d x w')

/-- Boolean check whether `dec` has at least one nonzero entry modulo `q`. -/
private def decompIsNonzeroWord (q : ℕ) (dec : IPABasisDecompWord) : Bool :=
  decide ((dec.a.all fun v => decide (v % q = 0)) = false) ||
  decide ((dec.b.all fun v => decide (v % q = 0)) = false) ||
  decide (dec.z % q ≠ 0)

/-- Word-level pure-scalar 4-transcript single-step IPA extractor matching `ipaExtractStep`. -/
def ipaExtractStepWord (d : F.Desc) (x0 x1 x2 x3 : ℕ)
    (w0 w1 w2 w3 : IPAWitnessWord) : IPAExtractResultWord :=
  let q := F.order d
  let dec := F.ipaExtract3Word d x0 x1 x2 w0 w1 w2
  let δ0 := F.stepDiscrepancyWord d dec.L dec.P dec.R x0 w0
  let δ1 := F.stepDiscrepancyWord d dec.L dec.P dec.R x1 w1
  let δ2 := F.stepDiscrepancyWord d dec.L dec.P dec.R x2 w2
  let δ3 := F.stepDiscrepancyWord d dec.L dec.P dec.R x3 w3
  if decompIsNonzeroWord q δ0 then .relation δ0
  else if decompIsNonzeroWord q δ1 then .relation δ1
  else if decompIsNonzeroWord q δ2 then .relation δ2
  else if decompIsNonzeroWord q δ3 then .relation δ3
  else .witness ⟨dec.P.a, dec.P.b⟩

/-! ## Extractor polynomial-time certification -/

@[fun_prop]
private theorem computableInPolyTime_subModNat {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => subModNat (q x) (a x) (b x)) enc encNat := by
  realize_ppt [subModNat]

@[fun_prop]
private theorem computableInPolyTime_basisAddWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {d₁ d₂ : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (h1 : ComputableInPolyTime d₁ enc encIPABasisDecompWord)
    (h2 : ComputableInPolyTime d₂ enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => basisAddWord (q a) (d₁ a) (d₂ a))
      enc encIPABasisDecompWord := by
  realize_ppt [basisAddWord]

@[fun_prop]
private theorem computableInPolyTime_basisSubWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {d₁ d₂ : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (h1 : ComputableInPolyTime d₁ enc encIPABasisDecompWord)
    (h2 : ComputableInPolyTime d₂ enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => basisSubWord (q a) (d₁ a) (d₂ a))
      enc encIPABasisDecompWord := by
  realize_ppt [basisSubWord, subModNat]

@[fun_prop]
private theorem computableInPolyTime_basisSMulWord {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {d : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat) (hc : ComputableInPolyTime c enc encNat)
    (hd : ComputableInPolyTime d enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => basisSMulWord (q a) (c a) (d a))
      enc encIPABasisDecompWord := by
  realize_ppt [basisSMulWord]

private theorem computableInPolyTime_weightedDecomp3Word {α : Type} {enc : α ↪ List Bool}
    {q c0 c1 c2 : α → ℕ} {d0 d1 d2 : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat) (hc0 : ComputableInPolyTime c0 enc encNat)
    (hc1 : ComputableInPolyTime c1 enc encNat) (hc2 : ComputableInPolyTime c2 enc encNat)
    (hd0 : ComputableInPolyTime d0 enc encIPABasisDecompWord)
    (hd1 : ComputableInPolyTime d1 enc encIPABasisDecompWord)
    (hd2 : ComputableInPolyTime d2 enc encIPABasisDecompWord) :
    ComputableInPolyTime
      (fun a => weightedDecomp3Word (q a) (c0 a) (c1 a) (c2 a) (d0 a) (d1 a) (d2 a))
      enc encIPABasisDecompWord :=
  computableInPolyTime_basisAddWord hq (computableInPolyTime_basisSMulWord hq hc0 hd0)
    (computableInPolyTime_basisAddWord hq (computableInPolyTime_basisSMulWord hq hc1 hd1)
      (computableInPolyTime_basisSMulWord hq hc2 hd2))

/-- `foldDecompVecWord` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_foldDecompVecWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x : α → ℕ} {a b : α → List ℕ} {z : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat))
    (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun p => F.foldDecompVecWord (d p) (x p) (a p) (b p) (z p))
      enc encIPABasisDecompWord :=
  encIPABasisDecompWord_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem computableInPolyTime_foldDecompWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x : α → ℕ} {w' : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat)
    (hw : ComputableInPolyTime w' enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.foldDecompWord (d a) (x a) (w' a))
      enc encIPABasisDecompWord :=
  F.computableInPolyTime_foldDecompVecWord hd hx (by realize_ppt) (by realize_ppt)
    (F.computableInPolyTime_dotProductNat hd (by realize_ppt) (by realize_ppt))

private theorem computableInPolyTime_ipaExtract3Word {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x0 x1 x2 : α → ℕ} {w0 w1 w2 : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx0 : ComputableInPolyTime x0 enc encNat) (hx1 : ComputableInPolyTime x1 enc encNat)
    (hx2 : ComputableInPolyTime x2 enc encNat)
    (hw0 : ComputableInPolyTime w0 enc encIPAWitnessWord)
    (hw1 : ComputableInPolyTime w1 enc encIPAWitnessWord)
    (hw2 : ComputableInPolyTime w2 enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.ipaExtract3Word (d a) (x0 a) (x1 a) (x2 a)
        (w0 a) (w1 a) (w2 a))
      enc encIPATripleDecompWord := by
  -- Certify squared challenges, Lagrange denominator inverses, and folded decompositions.
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hy (x : α → ℕ) (hx : ComputableInPolyTime x enc encNat) : ComputableInPolyTime
      (fun a => ((x a % F.order (d a)) * (x a % F.order (d a))) % F.order (d a)) enc encNat := by
    realize_ppt
  have hinv {u v w : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (hv : ComputableInPolyTime v enc encNat) (hw' : ComputableInPolyTime w enc encNat) :
      ComputableInPolyTime
        (fun a => invModNat (F.order (d a)) (lagrangeDenomWord (F.order (d a)) (u a) (v a) (w a)))
        enc encNat := by realize_ppt [lagrangeDenomWord]
  have hy0 := hy x0 hx0
  have hy1 := hy x1 hx1
  have hy2 := hy x2 hx2
  have hi0 := hinv hy0 hy1 hy2
  have hi1 := hinv hy1 hy0 hy2
  have hi2 := hinv hy2 hy0 hy1
  have hf0 := F.computableInPolyTime_foldDecompWord hd hx0 hw0
  have hf1 := F.computableInPolyTime_foldDecompWord hd hx1 hw1
  have hf2 := F.computableInPolyTime_foldDecompWord hd hx2 hw2
  -- Combine the three weighted basis decompositions into `IPATripleDecompWord`.
  have hmulq {u v : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (hv : ComputableInPolyTime v enc encNat) :
      ComputableInPolyTime (fun a => (u a * v a) % F.order (d a)) enc encNat := by realize_ppt
  have hp {u v inv : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (hv : ComputableInPolyTime v enc encNat) (hi : ComputableInPolyTime inv enc encNat) :
      ComputableInPolyTime (fun a => (negModNat (F.order (d a)) ((u a + v a) % F.order (d a)) *
        inv a) % F.order (d a)) enc encNat := by realize_ppt
  have hL := computableInPolyTime_weightedDecomp3Word hq
    (hmulq hi0 hy0) (hmulq hi1 hy1) (hmulq hi2 hy2) hf0 hf1 hf2
  have hP := computableInPolyTime_weightedDecomp3Word hq
    (hmulq (hp hy1 hy2 hi0) hy0) (hmulq (hp hy0 hy2 hi1) hy1) (hmulq (hp hy0 hy1 hi2) hy2)
    hf0 hf1 hf2
  have hR := computableInPolyTime_weightedDecomp3Word hq
    (hmulq (hmulq (hmulq hy1 hy2) hi0) hy0) (hmulq (hmulq (hmulq hy0 hy2) hi1) hy1)
    (hmulq (hmulq (hmulq hy0 hy1) hi2) hy2) hf0 hf1 hf2
  exact encIPATripleDecompWord_mk_polyTime hL hP hR

private theorem computableInPolyTime_stepDiscrepancyWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {decL decP decR : α → IPABasisDecompWord} {x : α → ℕ}
    {w' : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hL : ComputableInPolyTime decL enc encIPABasisDecompWord)
    (hP : ComputableInPolyTime decP enc encIPABasisDecompWord)
    (hR : ComputableInPolyTime decR enc encIPABasisDecompWord)
    (hx : ComputableInPolyTime x enc encNat)
    (hw : ComputableInPolyTime w' enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.stepDiscrepancyWord (d a) (decL a) (decP a) (decR a)
        (x a) (w' a))
      enc encIPABasisDecompWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  exact computableInPolyTime_basisSubWord hq
    (computableInPolyTime_basisAddWord hq
      (computableInPolyTime_basisSMulWord hq (by realize_ppt) hL)
      (computableInPolyTime_basisAddWord hq hP
        (computableInPolyTime_basisSMulWord hq (by realize_ppt) hR)))
    (F.computableInPolyTime_foldDecompWord hd hx hw)

@[fun_prop]
private theorem computableInPolyTime_decompIsNonzeroWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {dec : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (hdec : ComputableInPolyTime dec enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => decompIsNonzeroWord (q a) (dec a)) enc encBool := by
  realize_ppt [decompIsNonzeroWord]

/-- `ipaExtractStepWord` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_ipaExtractStepWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x0 x1 x2 x3 : α → ℕ} {w0 w1 w2 w3 : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx0 : ComputableInPolyTime x0 enc encNat) (hx1 : ComputableInPolyTime x1 enc encNat)
    (hx2 : ComputableInPolyTime x2 enc encNat) (hx3 : ComputableInPolyTime x3 enc encNat)
    (hw0 : ComputableInPolyTime w0 enc encIPAWitnessWord)
    (hw1 : ComputableInPolyTime w1 enc encIPAWitnessWord)
    (hw2 : ComputableInPolyTime w2 enc encIPAWitnessWord)
    (hw3 : ComputableInPolyTime w3 enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.ipaExtractStepWord (d a) (x0 a) (x1 a) (x2 a) (x3 a)
        (w0 a) (w1 a) (w2 a) (w3 a))
      enc encIPAExtractResultWord := by
  have h3 := F.computableInPolyTime_ipaExtract3Word hd hx0 hx1 hx2 hw0 hw1 hw2
  have hL := encIPATripleDecompWord_L_polyTime h3
  have hP := encIPATripleDecompWord_P_polyTime h3
  have hR := encIPATripleDecompWord_R_polyTime h3
  have _ := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx0 hw0
  have _ := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx1 hw1
  have _ := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx2 hw2
  have _ := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx3 hw3
  realize_ppt [ipaExtractStepWord]

/-! ## Extractor soundness and invariance -/

private theorem subModNat_cast {q : ℕ} [NeZero q] (a b : ZMod q) :
    subModNat q a.val b.val = (a - b).val := by
  have hcast : ((subModNat q a.val b.val : ℕ) : ZMod q) = a - b := by
    rw [subModNat, ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  exact (ZMod.val_natCast_of_lt
    (show subModNat q a.val b.val < q from Nat.mod_lt _ (NeZero.pos q))).symm.trans hv

private theorem basisAddWord_toWord {q n : ℕ} [NeZero q] (d₁ d₂ : IPABasisDecomp (ZMod q) n) :
    basisAddWord q d₁.toWord d₂.toWord =
      (IPABasisDecomp.mk (fun i => d₁.a i + d₂.a i) (fun i => d₁.b i + d₂.b i)
        (d₁.z + d₂.z)).toWord := by
  apply IPABasisDecompWord.ext <;>
    first
    | (refine List.ext_getElem (by simp [basisAddWord, IPABasisDecomp.toWord]) fun i _ hi₂ => ?_
       simp only [basisAddWord, IPABasisDecomp.toWord, List.length_ofFn] at hi₂ ⊢
       simp [ZMod.val_add])
    | simp [basisAddWord, IPABasisDecomp.toWord, ZMod.val_add]

private theorem basisSubWord_toWord {q n : ℕ} [NeZero q] (d₁ d₂ : IPABasisDecomp (ZMod q) n) :
    basisSubWord q d₁.toWord d₂.toWord =
      (IPABasisDecomp.mk (fun i => d₁.a i - d₂.a i) (fun i => d₁.b i - d₂.b i)
        (d₁.z - d₂.z)).toWord := by
  apply IPABasisDecompWord.ext <;>
    first
    | (refine List.ext_getElem (by simp [basisSubWord, IPABasisDecomp.toWord]) fun i _ hi₂ => ?_
       simp only [basisSubWord, IPABasisDecomp.toWord, List.length_ofFn] at hi₂ ⊢
       simp [subModNat_cast])
    | simp [basisSubWord, IPABasisDecomp.toWord, subModNat_cast]

private theorem basisSMulWord_toWord {q n : ℕ} (c : ZMod q)
    (d : IPABasisDecomp (ZMod q) n) :
    basisSMulWord q c.val d.toWord =
      (IPABasisDecomp.mk (fun i => c * d.a i) (fun i => c * d.b i) (c * d.z)).toWord := by
  apply IPABasisDecompWord.ext <;>
    first
    | (refine List.ext_getElem (by simp [basisSMulWord, IPABasisDecomp.toWord]) fun i _ hi₂ => ?_
       simp only [basisSMulWord, IPABasisDecomp.toWord, List.length_ofFn] at hi₂ ⊢
       simp [ZMod.val_mul])
    | simp [basisSMulWord, IPABasisDecomp.toWord, ZMod.val_mul]

/-- `foldDecompVecWord` matches the un-folded generator-basis coordinates `ipaFoldDecomp x ⟨u, v⟩`
with scalar `z`. -/
theorem foldDecompVecWord_toWord (d : F.Desc) {k : ℕ} (x : (ZMod (F.order d))ˣ)
    (u v : Fin (2 ^ k) → ZMod (F.order d)) (z : ZMod (F.order d)) :
    F.foldDecompVecWord d x.val.val (List.ofFn fun i => (u i).val)
        (List.ofFn fun i => (v i).val) z.val =
      (⟨(ipaFoldDecomp x ⟨u, v⟩).a, (ipaFoldDecomp x ⟨u, v⟩).b, z⟩ :
        IPABasisDecomp (ZMod (F.order d)) (2 ^ (k + 1))).toWord := by
  have hxi := invModNat_unit_val (F.prime_order d) x
  have hcat (p q : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (p i).val) ++ (List.ofFn fun i => (q i).val) =
        List.ofFn fun j => (combineHalves p q j).val := by
    rw [← List.take_append_drop (2 ^ k) (List.ofFn fun j => (combineHalves p q j).val),
      PrimeOrderGroupFamily.take_ofFn_leftIdx, PrimeOrderGroupFamily.drop_ofFn_rightIdx]
    simp [combineHalves_leftIdx, combineHalves_rightIdx]
  have hmap (c : ZMod (F.order d)) (f : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (f i).val).map (fun t => (c.val * t) % F.order d) =
        List.ofFn fun i => (c * f i).val := by
    refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  refine IPABasisDecompWord.ext ?_ ?_ ?_
  · dsimp only [foldDecompVecWord, IPABasisDecomp.toWord, ipaFoldDecomp]
    rw [hxi, Nat.mod_eq_of_lt (ZMod.val_lt _), hmap, hmap, hcat]
  · dsimp only [foldDecompVecWord, IPABasisDecomp.toWord, ipaFoldDecomp]
    rw [hxi, Nat.mod_eq_of_lt (ZMod.val_lt _), hmap, hmap, hcat]
  · simp only [foldDecompVecWord, IPABasisDecomp.toWord, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private theorem foldDecompWord_toWord (d : F.Desc) {k : ℕ} (x : (ZMod (F.order d))ˣ)
    (w' : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.foldDecompWord d x.val.val w'.toWord = (ipaFoldDecomp x w').toWord := by
  have hd : dotProductNat (F.order d) (List.ofFn fun i => (w'.a i).val)
      (List.ofFn fun i => (w'.b i).val) = (w'.a ⬝ᵥ w'.b).val := by
    have hc := congrArg ZMod.val
      (@dotProductNat_ofFn (F.order d) (2 ^ k) ⟨(F.prime_order d).ne_zero⟩ w'.a w'.b)
    rwa [ZMod.val_natCast_of_lt (dotProductNat_lt (F.prime_order d).pos _ _)] at hc
  simpa only [foldDecompWord, IPAWitness.toWord, ipaFoldDecomp, hd] using
    F.foldDecompVecWord_toWord d x w'.a w'.b (w'.a ⬝ᵥ w'.b)

private lemma lagrangeDenom_invModNat {q : ℕ} (hq : q.Prime) (a b c : ZMod q)
    (hab : a ≠ b) (hac : a ≠ c) :
    invModNat q (lagrangeDenomWord q a.val b.val c.val) = ((a - b) * (a - c))⁻¹.val := by
  suffices h : ∀ [Fact q.Prime],
      invModNat q (lagrangeDenomWord q a.val b.val c.val) = ((a - b) * (a - c))⁻¹.val from
    @h ⟨hq⟩
  intro _
  have hcast : ((lagrangeDenomWord q a.val b.val c.val : ℕ) : ZMod q) = (a - b) * (a - c) := by
    simp [lagrangeDenomWord, subModNat_cast]
  have hne : ((lagrangeDenomWord q a.val b.val c.val : ℕ) : ZMod q) ≠ 0 :=
    hcast.symm ▸ mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  have hc := invModNat_cast (q := q) hne
  rw [hcast] at hc
  have hv := congrArg ZMod.val hc
  have hlt : invModNat q (lagrangeDenomWord q a.val b.val c.val) < q := Nat.mod_lt _ hq.pos
  rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem ipaExtract3Word_toWord (d : F.Desc) {k : ℕ}
    (x : Fin 3 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.ipaExtract3Word d (x 0).val.val (x 1).val.val (x 2).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord =
      ⟨(ipaExtract3 x w').L.toWord, (ipaExtract3 x w').P.toWord,
        (ipaExtract3 x w').R.toWord⟩ := by
  -- Evaluate the three Lagrange denominator inverses and squared challenges in `ZMod (F.order d)`.
  let y : Fin 3 → ZMod (F.order d) := fun j => (x j).val ^ 2
  have hi0 := lagrangeDenom_invModNat (F.prime_order d) (y 0) (y 1) (y 2)
    (hx (by decide)) (hx (by decide))
  have hi1 := lagrangeDenom_invModNat (F.prime_order d) (y 1) (y 0) (y 2)
    (hx (by decide)) (hx (by decide))
  have hi2 := lagrangeDenom_invModNat (F.prime_order d) (y 2) (y 0) (y 1)
    (hx (by decide)) (hx (by decide))
  have hyv (j : Fin 3) : ((x j).val.val % F.order d * ((x j).val.val % F.order d)) %
      F.order d = (y j).val := by
    simp [y, sq, ZMod.val_mul]
  let f (j : Fin 3) := ipaFoldDecomp (x j) (w' j)
  have hm (c0 c1 c2 : ZMod (F.order d)) :
      weightedDecomp3Word (F.order d) c0.val c1.val c2.val
        (F.foldDecompWord d (x 0).val.val (w' 0).toWord)
        (F.foldDecompWord d (x 1).val.val (w' 1).toWord)
        (F.foldDecompWord d (x 2).val.val (w' 2).toWord) =
        (IPABasisDecomp.mk
          (fun i => c0 * (f 0).a i + (c1 * (f 1).a i + c2 * (f 2).a i))
          (fun i => c0 * (f 0).b i + (c1 * (f 1).b i + c2 * (f 2).b i))
          (c0 * (f 0).z + (c1 * (f 1).z + c2 * (f 2).z))).toWord := by
    rw [foldDecompWord_toWord, foldDecompWord_toWord, foldDecompWord_toWord]
    simp only [weightedDecomp3Word, basisSMulWord_toWord, basisAddWord_toWord]
    rfl
  -- Match the modular coefficients for `L`, `P`, and `R` with `ipaExtract3_coords`.
  have hcL (a b c d0 : ZMod (F.order d)) :
      ((a - b) * (a - c))⁻¹.val * d0.val % F.order d = (1 / ((a - b) * (a - c)) * d0).val := by
    simp only [one_div, ZMod.val_mul]
  have hcP (u v a b c d0 : ZMod (F.order d)) :
      negModNat (F.order d) ((u.val + v.val) % F.order d) *
          ((a - b) * (a - c))⁻¹.val % F.order d * d0.val % F.order d =
        (-(u + v) / ((a - b) * (a - c)) * d0).val := by
    simp only [div_eq_mul_inv, ZMod.val_mul, negModNat_cast, ← ZMod.val_add]
  have hcR (u v a b c d0 : ZMod (F.order d)) :
      u.val * v.val % F.order d * ((a - b) * (a - c))⁻¹.val % F.order d * d0.val % F.order d =
        ((u * v) / ((a - b) * (a - c)) * d0).val := by
    simp only [div_eq_mul_inv, ZMod.val_mul]
  obtain ⟨hL, hP, hR⟩ := ipaExtract3_coords x w'
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hL hP hR
  dsimp only [ipaExtract3Word]
  simp only [hyv, hi0, hi1, hi2, hcL, hcP, hcR]
  refine IPATripleDecompWord.ext ?_ ?_ ?_
  · dsimp only
    rw [hm, ← hL]
  · dsimp only
    rw [hm, ← hP]
  · dsimp only
    rw [hm, ← hR]

private theorem stepDiscrepancyWord_toWord (d : F.Desc) {k : ℕ}
    (dec : IPATripleDecomp (ZMod (F.order d)) (2 ^ (k + 1)))
    (x : (ZMod (F.order d))ˣ) (w' : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.stepDiscrepancyWord d dec.L.toWord dec.P.toWord dec.R.toWord x.val.val w'.toWord =
      (ipaStepDiscrepancy dec x w').toWord := by
  have hxi := invModNat_unit_val (F.prime_order d) x
  have hx2 : (x.val.val % F.order d * (x.val.val % F.order d)) % F.order d =
      (x.val ^ 2).val := by
    simp [sq, ZMod.val_mul]
  have hxi2 : (invModNat (F.order d) x.val.val * invModNat (F.order d) x.val.val) % F.order d =
      ((x⁻¹ : _).val ^ 2).val := by
    rw [hxi, sq, ZMod.val_mul]
  dsimp only [stepDiscrepancyWord]
  rw [hx2, hxi2, foldDecompWord_toWord, basisSMulWord_toWord, basisSMulWord_toWord,
    basisAddWord_toWord, basisAddWord_toWord, basisSubWord_toWord]
  rfl

private theorem decompIsNonzeroWord_toWord {q n : ℕ} [NeZero q] (dec : IPABasisDecomp (ZMod q) n) :
    decompIsNonzeroWord q dec.toWord = decide (dec.a ≠ 0 ∨ dec.b ≠ 0 ∨ dec.z ≠ 0) := by
  have hall {m : ℕ} (f : Fin m → ZMod q) :
      ((List.ofFn fun i => (f i).val).all fun v => decide (v % q = 0)) = false ↔ f ≠ 0 := by
    simp only [List.all_eq_false, List.mem_ofFn, ne_eq, Function.ne_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, fun h => hi (by simp [h])⟩
    · rintro ⟨i, hi⟩
      simp only [Pi.zero_apply] at hi
      exact ⟨(f i).val, ⟨i, rfl⟩, fun h => hi (by
        have hv : (f i).val = 0 := by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using h
        rw [← ZMod.natCast_zmod_val (f i), hv, Nat.cast_zero])⟩
  have hz : dec.z.val % q ≠ 0 ↔ dec.z ≠ 0 :=
    (Nat.mod_eq_of_lt (ZMod.val_lt dec.z)).symm ▸
      not_iff_not.mpr ⟨fun h => by rw [← ZMod.natCast_zmod_val dec.z, h, Nat.cast_zero],
        fun h => by simp [h]⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decompIsNonzeroWord, IPABasisDecomp.toWord, Bool.or_eq_true, decide_eq_true_eq,
    hall, hz, or_assoc]

private theorem ipaExtractStepWord_eq_scalar (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord =
      (ipaExtractStepScalar x w').elim (fun w => .witness w.toWord)
        (fun r => .relation r.toWord) := by
  have hx3 : Pairwise (fun i j : Fin 3 =>
      (x i.castSucc).val ^ 2 ≠ (x j.castSucc).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have h3 := F.ipaExtract3Word_toWord d (fun j : Fin 3 => x j.castSucc) hx3
    (fun j => w' j.castSucc)
  change F.ipaExtract3Word d (x 0).val.val (x 1).val.val (x 2).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord = _ at h3
  rw [ipaExtractStepScalar_eq_ite]
  dsimp only [ipaExtractStepWord]
  rw [h3]
  dsimp only
  simp only [stepDiscrepancyWord_toWord, decompIsNonzeroWord_toWord, decide_eq_true_eq]
  split_ifs <;> rfl

/-- When `ipaExtractStepWord` returns `.witness wWord`, `wWord` encodes a valid witness `w` for
`P` that folds to each `w' j`. -/
theorem ipaExtractStepWord_witness_spec (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1))) (P : F.Carrier d)
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hw : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j)) (w' j) = ipaFoldTarget P round (x j))
    {wWord : IPAWitnessWord}
    (hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord = .witness wWord) :
    ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)),
      w.toWord = wWord ∧ ipaCommit gens w = P ∧ ∀ j : Fin 4, w' j = ipaFoldWitness w (x j) := by
  rw [F.ipaExtractStepWord_eq_scalar d x hx w'] at hext
  cases hsc : ipaExtractStepScalar x w' with
  | inr δ =>
    rw [hsc] at hext
    cases hext
  | inl w =>
    rw [hsc] at hext
    cases hext
    have hspec := ipaExtractStepScalar_witness_spec gens P round x hx w' hw hsc
    exact ⟨w, rfl, hspec.1, hspec.2⟩

/-- When `ipaExtractStepWord` returns `.relation relWord`, `relWord` encodes a non-trivial
discrete-log relation among `gens`. -/
theorem ipaExtractStepWord_relation_spec (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1))) (P : F.Carrier d)
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hw : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j)) (w' j) = ipaFoldTarget P round (x j))
    {relWord : IPABasisDecompWord}
    (hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord = .relation relWord) :
    ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord := by
  rw [F.ipaExtractStepWord_eq_scalar d x hx w'] at hext
  cases hsc : ipaExtractStepScalar x w' with
  | inl w =>
    rw [hsc] at hext
    cases hext
  | inr δ =>
    rw [hsc] at hext
    cases hext
    have hspec := ipaExtractStepScalar_relation_spec gens P round x hx w' hw hsc
    exact ⟨⟨δ, hspec.1, hspec.2⟩, rfl⟩

/-- When every `w' j` is honestly formed as `ipaFoldWitness w (x j)`, `ipaExtractStepWord` returns
`.witness w.toWord`. -/
theorem ipaExtractStepWord_of_foldWitness (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hw' : ∀ j : Fin 4, w' j = ipaFoldWitness w (x j)) :
    F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord = .witness w.toWord := by
  rw [F.ipaExtractStepWord_eq_scalar d x hx w', ipaExtractStepScalar_of_foldWitness x hx w w' hw']
  rfl

private theorem foldDecompWord_wordToWitness (d : F.Desc) {k : ℕ}
    (x : (ZMod (F.order d))ˣ) (xv : ℕ) (hx : (xv : ZMod (F.order d)) = x.val)
    (w : IPAWitnessWord) (ha : w.a.length = 2 ^ k) (hb : w.b.length = 2 ^ k) :
    F.foldDecompWord d xv w =
      F.foldDecompWord d x.val.val (wordToWitness (F.order d) (2 ^ k) w).toWord := by
  -- Reduce the challenge and witness coordinates modulo `F.order d`.
  have hxm : xv % F.order d = x.val.val := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hx
  have hxi : invModNat (F.order d) xv = invModNat (F.order d) x.val.val := by
    simp only [invModNat, hxm, Nat.mod_eq_of_lt (ZMod.val_lt x.val)]
  have hmod (l : List ℕ) (hl : l.length = 2 ^ k) :
      (List.ofFn fun i : Fin (2 ^ k) => ((l.getD i.val 0 : ZMod (F.order d)).val)) =
        l.map (· % F.order d) := by
    refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
    have hi' : i < l.length := by simpa [hl] using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', ZMod.val_natCast]
  have hmap (s : ℕ) (l : List ℕ) :
      ((l.map (· % F.order d)).map fun v => (s * v) % F.order d) =
        l.map fun v => (s * v) % F.order d := by
    simp [List.map_map, Function.comp_def, Nat.mul_mod_mod]
  have hdot : dotProductNat (F.order d) w.a w.b =
      dotProductNat (F.order d) (w.a.map (· % F.order d)) (w.b.map (· % F.order d)) := by
    have hc : (dotProductNat (F.order d) w.a w.b : ZMod (F.order d)) =
        (dotProductNat (F.order d) (w.a.map (· % F.order d))
          (w.b.map (· % F.order d)) : ZMod (F.order d)) := by
      simp [dotProductNat_cast, List.zip_map, List.map_map, Function.comp_def]
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt (dotProductNat_lt (F.prime_order d).pos _ _),
      ZMod.val_natCast_of_lt (dotProductNat_lt (F.prime_order d).pos _ _)] at hv
  dsimp only [foldDecompWord, foldDecompVecWord, IPAWitness.toWord, wordToWitness]
  rw [hmod w.a ha, hmod w.b hb]
  simp [hxm, hxi, hmap, hdot, Nat.mod_eq_of_lt (ZMod.val_lt x.val)]

/-- Word-to-witness invariant for `ipaExtractStepWord`. -/
theorem ipaExtractStepWord_wordToWitness (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ) (xs : Fin 4 → ℕ)
    (hx : ∀ j : Fin 4, (xs j : ZMod (F.order d)) = (x j).val)
    (ws : Fin 4 → IPAWitnessWord)
    (hws : ∀ j : Fin 4, (ws j).a.length = 2 ^ k ∧ (ws j).b.length = 2 ^ k) :
    F.ipaExtractStepWord d (xs 0) (xs 1) (xs 2) (xs 3) (ws 0) (ws 1) (ws 2) (ws 3) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (wordToWitness (F.order d) (2 ^ k) (ws 0)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 1)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 2)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 3)).toWord := by
  have hxm (j : Fin 4) : xs j % F.order d = (x j).val.val := by
    have := congrArg ZMod.val (hx j)
    simpa [ZMod.val_natCast] using this
  have hxi (j : Fin 4) : invModNat (F.order d) (xs j) = invModNat (F.order d) (x j).val.val := by
    simp only [invModNat, hxm j, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hf (j : Fin 4) := F.foldDecompWord_wordToWitness d (x j) (xs j) (hx j) (ws j)
    (hws j).1 (hws j).2
  unfold ipaExtractStepWord ipaExtract3Word stepDiscrepancyWord
  simp only [hxm 0, hxm 1, hxm 2, hxm 3, hxi 0, hxi 1, hxi 2, hxi 3, hf 0, hf 1, hf 2, hf 3]
  have hxmv (j : Fin 4) : (x j).val.val % F.order d = (x j).val.val :=
    Nat.mod_eq_of_lt (ZMod.val_lt _)
  simp only [hxmv 0, hxmv 1, hxmv 2, hxmv 3]

private theorem mem_map_mod_lt {α : Type} {q : ℕ} (hq : 0 < q) (f : α → ℕ) (l : List α) :
    ∀ v ∈ l.map (fun x => f x % q), v < q := by
  intro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact Nat.mod_lt _ hq

private theorem basisSMulWord_isBounded {q n : ℕ} (hq : 0 < q) (c : ℕ)
    {dec : IPABasisDecompWord} (h : dec.a.length ≤ n ∧ dec.b.length ≤ n) :
    (basisSMulWord q c dec).IsBounded q n :=
  ⟨by simpa [basisSMulWord] using h.1, by simpa [basisSMulWord] using h.2,
    mem_map_mod_lt hq _ _, mem_map_mod_lt hq _ _, Nat.mod_lt _ hq⟩

private theorem basisAddWord_isBounded {q n : ℕ} (hq : 0 < q)
    {d₁ d₂ : IPABasisDecompWord} (h₁ : d₁.a.length ≤ n ∧ d₁.b.length ≤ n) :
    (basisAddWord q d₁ d₂).IsBounded q n :=
  ⟨(List.length_map _).trans_le ((List.length_zip.trans_le (Nat.min_le_left _ _)).trans h₁.1),
    (List.length_map _).trans_le ((List.length_zip.trans_le (Nat.min_le_left _ _)).trans h₁.2),
    mem_map_mod_lt hq _ _, mem_map_mod_lt hq _ _, Nat.mod_lt _ hq⟩

private theorem basisSubWord_isBounded {q n : ℕ} (hq : 0 < q)
    {d₁ d₂ : IPABasisDecompWord} (h₁ : d₁.a.length ≤ n ∧ d₁.b.length ≤ n) :
    (basisSubWord q d₁ d₂).IsBounded q n :=
  ⟨(List.length_map _).trans_le ((List.length_zip.trans_le (Nat.min_le_left _ _)).trans h₁.1),
    (List.length_map _).trans_le ((List.length_zip.trans_le (Nat.min_le_left _ _)).trans h₁.2),
    mem_map_mod_lt hq _ _, mem_map_mod_lt hq _ _, Nat.mod_lt _ hq⟩

/-- `foldDecompVecWord` doubles the vector-length bound and reduces every coordinate below
`F.order d`. -/
theorem foldDecompVecWord_isBounded (d : F.Desc) {n : ℕ} (x : ℕ)
    {a b : List ℕ} {z : ℕ} (h : a.length ≤ n ∧ b.length ≤ n) :
    (F.foldDecompVecWord d x a b z).IsBounded (F.order d) (2 * n) := by
  have hq : 0 < F.order d := (F.prime_order d).pos
  refine ⟨?_, ?_, ?_, ?_, Nat.mod_lt _ hq⟩
  · simp only [foldDecompVecWord, List.length_append, List.length_map]
    omega
  · simp only [foldDecompVecWord, List.length_append, List.length_map]
    omega
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv <;> exact mem_map_mod_lt hq _ _ v hv
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv <;> exact mem_map_mod_lt hq _ _ v hv

/-- `ipaExtractStepWord` doubles the vector-length bound and reduces every coordinate below
`F.order d`. -/
theorem ipaExtractStepWord_isBounded (d : F.Desc) {n : ℕ} (x0 x1 x2 x3 : ℕ)
    {w0 w1 w2 w3 : IPAWitnessWord}
    (h0 : w0.a.length ≤ n ∧ w0.b.length ≤ n) :
    (F.ipaExtractStepWord d x0 x1 x2 x3 w0 w1 w2 w3).IsBounded (F.order d) (2 * n) := by
  have hq : 0 < F.order d := (F.prime_order d).pos
  have hf0 := F.foldDecompVecWord_isBounded d x0 (z := dotProductNat (F.order d) w0.a w0.b) h0
  have hwt (c0 c1 c2 : ℕ) (d1 d2 : IPABasisDecompWord) :
      (weightedDecomp3Word (F.order d) c0 c1 c2 (F.foldDecompWord d x0 w0) d1 d2).IsBounded
        (F.order d) (2 * n) :=
    have hsm := basisSMulWord_isBounded hq c0 ⟨hf0.a_length, hf0.b_length⟩
    basisAddWord_isBounded hq ⟨hsm.a_length, hsm.b_length⟩
  have hL : (F.ipaExtract3Word d x0 x1 x2 w0 w1 w2).L.IsBounded (F.order d) (2 * n) :=
    hwt _ _ _ _ _
  have hP : (F.ipaExtract3Word d x0 x1 x2 w0 w1 w2).P.IsBounded (F.order d) (2 * n) :=
    hwt _ _ _ _ _
  have hdisc (x : ℕ) (w' : IPAWitnessWord) :
      (F.stepDiscrepancyWord d (F.ipaExtract3Word d x0 x1 x2 w0 w1 w2).L
        (F.ipaExtract3Word d x0 x1 x2 w0 w1 w2).P
        (F.ipaExtract3Word d x0 x1 x2 w0 w1 w2).R x w').IsBounded (F.order d) (2 * n) := by
    refine basisSubWord_isBounded hq ?_
    have hsm := basisSMulWord_isBounded hq (((x % F.order d) * (x % F.order d)) % F.order d)
      ⟨hL.a_length, hL.b_length⟩
    have hadd (d₂) := basisAddWord_isBounded hq (d₂ := d₂) ⟨hsm.a_length, hsm.b_length⟩
    exact ⟨(hadd _).a_length, (hadd _).b_length⟩
  dsimp only [ipaExtractStepWord]
  split_ifs
  · exact hdisc x0 w0
  · exact hdisc x1 w1
  · exact hdisc x2 w2
  · exact hdisc x3 w3
  · exact ⟨hP.a_length, hP.b_length, hP.a_lt, hP.b_lt⟩

end Cslib.Crypto.PrimeOrderGroupFamily
