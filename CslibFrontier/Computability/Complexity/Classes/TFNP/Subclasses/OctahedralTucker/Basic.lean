/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.KneserTucker
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Octahedral Tucker Search Problem and Totality

This module defines the zero-promise circuit search problem `Cslib.Complexity.OctahedralTucker` for
the octahedral Tucker lemma ([FreundTodd1981]; [Matousek2004, Lemma 1]), together with its
sign-vector bit encoding, unconditional antipodal circuit wrapper, and totality proof.

## Main definitions

* `Cslib.Complexity.OctahedralTuckerInstance`: zero-promise instance carrying dimension offset `dim`
  (ambient dimension `dim + 2`, label bound `dim + 1`) and a Boolean circuit `circuit`.
* `Cslib.Complexity.encOctahedralTucker`: canonical bit-string encoding (`dim` in unary, followed by
  `circuit`).
* `Cslib.Complexity.encodeSignVec`, `Cslib.Complexity.decodeSignVec`: `2 * n`-bit encoding and
  decoding of sign vectors `Fin n → Option Bool`.
* `Cslib.Complexity.OctahedralTuckerInstance.label`: unconditional antipodal, zero-free,
  `(dim + 1)`-bounded labeling derived from `inst.circuit`.
* `Cslib.Complexity.OctahedralTucker`: `Prop`-valued structure specifying a valid
  `4 * (dim + 2)`-bit complementary face-pair witness.

## Main results

* `Cslib.Complexity.decodeSignVec_encodeSignVec`: exact round-trip for
  `encodeSignVec`/`decodeSignVec`.
* `Cslib.Complexity.OctahedralTuckerInstance.label_antipodal`,
  `Cslib.Complexity.OctahedralTuckerInstance.label_ne_zero`,
  `Cslib.Complexity.OctahedralTuckerInstance.label_natAbs_le`: unconditional wrapper invariants.
* `Cslib.Complexity.OctahedralTucker_isTotalSearch`: totality of `OctahedralTucker`, deduced from
  `Cslib.Combinatorics.octahedral_tucker`.

## Implementation notes

To obtain a zero-promise problem (requiring no circuit-validity promise on `inst.circuit`),
`OctahedralTuckerInstance.label` normalizes each encoded sign vector to its canonical positive
representative (whose first nonzero coordinate has sign `true`), evaluates `inst.circuit` on that
representative, reads the magnitude modulo `dim + 1` in `{1, …, dim + 1}`, and flips the output sign
when the input's leading sign is `false`. The bit-level wrapper primitives live in the
`OctahedralTucker` namespace and are exposed so downstream reduction modules and `decide` tests can
unfold them directly without `import all`.

## References

* [J. Aisenberg, M. L. Bonet, and S. Buss, *2-D Tucker is PPA complete*][AisenbergBonetBuss2020].
* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs
  of existence*][Papadimitriou1994PPAD].
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Combinatorics Turing.MultiTapeTM

/-! ### Instances and canonical bit encodings -/

/-- A zero-promise instance of the octahedral Tucker search problem: ambient dimension `dim + 2`,
label bound `dim + 1`, and a Boolean circuit evaluating the canonical positive representative. -/
structure OctahedralTuckerInstance where
  /-- Dimension offset; ambient sign-vector dimension is `dim + 2` and label bound is `dim + 1`. -/
  dim : ℕ
  /-- Boolean circuit code evaluated on canonical sign-vector encodings. -/
  circuit : CircuitCode

/-- Canonical bit-string encoding of `OctahedralTuckerInstance`: `dim` in unary (framed),
followed by `circuit`. -/
enc_structure encOctahedralTucker : OctahedralTuckerInstance where
  dim : encUnary,
  circuit : encCode

/-! ### Sign-vector bit encoding -/

section SignVec

variable (n : ℕ)

/-- Encode a sign vector `x : Fin n → Option Bool` into `2 * n` bits (`none ↦ [false, false]`,
`some b ↦ [true, b]`). -/
def encodeSignVec (x : Fin n → Option Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    if hi : i < n then
      match x ⟨i, hi⟩ with
      | none => [false, false]
      | some b => [true, b]
    else []

/-- Decode `2 * n` bits into a sign vector `Fin n → Option Bool`. -/
def decodeSignVec (u : List Bool) (i : Fin n) : Option Bool :=
  if u.getD (2 * i.val) false then some (u.getD (2 * i.val + 1) false) else none

/-- Definitional specification of `encodeSignVec`. -/
theorem encodeSignVec_eq (x : Fin n → Option Bool) :
    encodeSignVec n x =
      (List.range n).flatMap fun i =>
        if hi : i < n then
          match x ⟨i, hi⟩ with
          | none => [false, false]
          | some b => [true, b]
        else [] := by
  unfold encodeSignVec
  rfl

/-- Definitional specification of `decodeSignVec`. -/
theorem decodeSignVec_eq (u : List Bool) (i : Fin n) :
    decodeSignVec n u i =
      if u.getD (2 * i.val) false then some (u.getD (2 * i.val + 1) false) else none := by
  unfold decodeSignVec
  rfl

theorem length_encodeSignVec (x : Fin n → Option Bool) :
    (encodeSignVec n x).length = 2 * n := by
  have hlen : ∀ i ∈ List.range n,
      (if hi : i < n then
        match x ⟨i, hi⟩ with
        | none => [false, false]
        | some b => [true, b]
      else ([] : List Bool)).length = 2 := by
    intro i hi
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    cases x ⟨i, hi⟩ <;> rfl
  rw [encodeSignVec, List.length_flatMap_of_forall_length_eq hlen, List.length_range, Nat.mul_comm]

private lemma getD_flatMap_two (m : ℕ) (f : ℕ → List Bool)
    (hf : ∀ j < m, (f j).length = 2) (i : ℕ) (hi : i < m) :
    ((List.range m).flatMap f).getD (2 * i) false = (f i).getD 0 false ∧
      ((List.range m).flatMap f).getD (2 * i + 1) false = (f i).getD 1 false := by
  induction m generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    have hpre_len : ((List.range m).flatMap f).length = 2 * m := by
      rw [List.length_flatMap_of_forall_length_eq fun j hj =>
          hf j (Nat.lt_succ_of_lt (List.mem_range.1 hj)),
        List.length_range, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
    · have h0 : 2 * i < ((List.range m).flatMap f).length := by omega
      have h1 : 2 * i + 1 < ((List.range m).flatMap f).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h0,
        List.getElem?_append_left h1]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i him
    · have hge0 : ((List.range i).flatMap f).length ≤ 2 * i := by omega
      have hge1 : ((List.range i).flatMap f).length ≤ 2 * i + 1 := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge0,
        List.getElem?_append_right hge1, hpre_len]
      have h20 : 2 * i - 2 * i = 0 := by omega
      have h21 : 2 * i + 1 - 2 * i = 1 := by omega
      rw [h20, h21]
      exact ⟨rfl, rfl⟩

private lemma getD_encodeSignVec (x : Fin n → Option Bool) (i : ℕ) (hi : i < n) :
    (encodeSignVec n x).getD (2 * i) false = (x ⟨i, hi⟩).isSome ∧
      (encodeSignVec n x).getD (2 * i + 1) false = (x ⟨i, hi⟩).getD false := by
  let f : ℕ → List Bool := fun j =>
    if hj : j < n then
      match x ⟨j, hj⟩ with
      | none => [false, false]
      | some b => [true, b]
    else []
  have hlen : ∀ j < n, (f j).length = 2 := fun j hj => by
    simp only [f, hj, ↓reduceDIte]
    cases x ⟨j, hj⟩ <;> rfl
  obtain ⟨h0, h1⟩ := getD_flatMap_two n f hlen i hi
  change (encodeSignVec n x).getD (2 * i) false = (f i).getD 0 false at h0
  change (encodeSignVec n x).getD (2 * i + 1) false = (f i).getD 1 false at h1
  simp only [f, hi, ↓reduceDIte] at h0 h1
  cases hxi : x ⟨i, hi⟩ <;> simp only [hxi] at h0 h1 <;> exact ⟨h0, h1⟩

@[simp]
theorem decodeSignVec_encodeSignVec (x : Fin n → Option Bool) :
    decodeSignVec n (encodeSignVec n x) = x := by
  funext i
  obtain ⟨h0, h1⟩ := getD_encodeSignVec n x i.val i.isLt
  simp only [decodeSignVec, h0, h1]
  cases hxi : x i <;> rfl

end SignVec

/-! ### Zero-promise antipodal bit wrapper -/

namespace OctahedralTucker

section BitWrapper

variable (n : ℕ)

/-- Normalize a `2 * n`-bit sign-vector word so every zero coordinate is `[false, false]`. -/
@[expose] def normSignBits (u : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    if u.getD (2 * i) false then [true, u.getD (2 * i + 1) false] else [false, false]

/-- Negate every nonzero coordinate of a `2 * n`-bit sign-vector word. -/
@[expose] def flipSignBits (u : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    if u.getD (2 * i) false then [true, !(u.getD (2 * i + 1) false)] else [false, false]

/-- Coordinates in `{0, …, n - 1}` whose presence bit is `true` in `u`. -/
@[expose] def nonzeroIndices (u : List Bool) : List ℕ :=
  (List.range n).filter fun i => u.getD (2 * i) false

/-- Sign bit of the first nonzero coordinate of `u` (defaulting to `true` on the zero vector). -/
@[expose] def leadSignBits (u : List Bool) : Bool :=
  let idxs := nonzeroIndices n u
  if decide (idxs.length = 0) then true else u.getD (2 * idxs.headD 0 + 1) false

/-- Canonical positive representative bit-string of `u`. -/
@[expose] def posRepBits (u : List Bool) : List Bool :=
  if leadSignBits n u then normSignBits n u else flipSignBits n u

theorem normSignBits_eq_encode (u : List Bool) :
    normSignBits n u = encodeSignVec n (decodeSignVec n u) := by
  rw [normSignBits, encodeSignVec]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [hi, ↓reduceDIte, decodeSignVec]
  split_ifs <;> rfl

private lemma normSignBits_encodeSignVec (x : Fin n → Option Bool) :
    normSignBits n (encodeSignVec n x) = encodeSignVec n x := by
  rw [normSignBits_eq_encode, decodeSignVec_encodeSignVec]

private lemma flipSignBits_encodeSignVec (x : Fin n → Option Bool) :
    flipSignBits n (encodeSignVec n x) = encodeSignVec n (fun i => (x i).map (!·)) := by
  conv_lhs => rw [flipSignBits]
  conv_rhs => rw [encodeSignVec]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  obtain ⟨h0, h1⟩ := getD_encodeSignVec n x i hi
  simp only [hi, ↓reduceDIte]
  rw [h0, h1]
  cases x ⟨i, hi⟩ <;> rfl

private lemma nonzeroIndices_normSignBits (u : List Bool) :
    nonzeroIndices n (normSignBits n u) = nonzeroIndices n u := by
  rw [normSignBits_eq_encode]
  refine List.filter_congr fun i hi => ?_
  rw [List.mem_range] at hi
  obtain ⟨h0, _⟩ := getD_encodeSignVec n (decodeSignVec n u) i hi
  simp only [h0, decodeSignVec]
  cases u.getD (2 * i) false <;> rfl

private lemma leadSignBits_normSignBits (u : List Bool) :
    leadSignBits n (normSignBits n u) = leadSignBits n u := by
  simp only [leadSignBits, nonzeroIndices_normSignBits]
  cases h : decide ((nonzeroIndices n u).length = 0) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : nonzeroIndices n u ≠ [] := by
      intro hemp
      simp [hemp] at h
    have hmem : (nonzeroIndices n u).headD 0 ∈ nonzeroIndices n u := by
      cases hl : nonzeroIndices n u with
      | nil => contradiction
      | cons a t => simp
    simp only [nonzeroIndices, List.mem_filter, List.mem_range] at hmem
    rw [normSignBits_eq_encode]
    obtain ⟨_, h1⟩ := getD_encodeSignVec n (decodeSignVec n u) _ hmem.1
    dsimp only [nonzeroIndices] at h1 ⊢
    rw [h1]
    simp only [decodeSignVec, hmem.2, ↓reduceIte, Option.getD_some]

theorem posRepBits_normSignBits (u : List Bool) :
    posRepBits n (normSignBits n u) = posRepBits n u := by
  have hnorm : normSignBits n (normSignBits n u) = normSignBits n u := by
    rw [normSignBits_eq_encode, normSignBits_eq_encode, decodeSignVec_encodeSignVec]
  have hflip : flipSignBits n (normSignBits n u) = flipSignBits n u := by
    rw [normSignBits_eq_encode, flipSignBits_encodeSignVec, flipSignBits, encodeSignVec]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte, decodeSignVec]
    cases u.getD (2 * i) false <;> rfl
  simp only [posRepBits, leadSignBits_normSignBits, hnorm, hflip]

private lemma posRepBits_neg_encodeSignVec {n : ℕ} {x : Fin n → Option Bool}
    (hx : x ≠ fun _ => none) :
    posRepBits n (encodeSignVec n (fun i => (x i).map (!·))) =
      posRepBits n (encodeSignVec n x) ∧
      leadSignBits n (encodeSignVec n (fun i => (x i).map (!·))) =
        !(leadSignBits n (encodeSignVec n x)) := by
  let nx : Fin n → Option Bool := fun i => (x i).map (!·)
  -- Phase 1: negation preserves the list of nonzero coordinates, which is nonempty.
  have hfilt : nonzeroIndices n (encodeSignVec n nx) = nonzeroIndices n (encodeSignVec n x) := by
    refine List.filter_congr fun i hi => ?_
    rw [List.mem_range] at hi
    obtain ⟨h0, _⟩ := getD_encodeSignVec n x i hi
    obtain ⟨h0n, _⟩ := getD_encodeSignVec n nx i hi
    simp only [h0, h0n, nx, Option.isSome_map]
  have hne_idx : nonzeroIndices n (encodeSignVec n x) ≠ [] := by
    have hex : ∃ i : Fin n, x i ≠ none := by
      by_contra hnone
      push Not at hnone
      exact hx (funext hnone)
    obtain ⟨i, hi⟩ := hex
    have hmem : i.val ∈ nonzeroIndices n (encodeSignVec n x) := by
      simp only [nonzeroIndices, List.mem_filter, List.mem_range, i.isLt, true_and]
      obtain ⟨h0, _⟩ := getD_encodeSignVec n x i.val i.isLt
      rw [h0]
      cases hxi : x i with
      | none => exact absurd hxi hi
      | some _ => rfl
    exact List.ne_nil_of_mem hmem
  -- Phase 2: the leading sign bit flips at the first nonzero coordinate `i0`.
  have hhead_mem : (nonzeroIndices n (encodeSignVec n x)).headD 0 ∈
      nonzeroIndices n (encodeSignVec n x) := by
    cases hl : nonzeroIndices n (encodeSignVec n x) with
    | nil => contradiction
    | cons a t => simp
  have hmem' := hhead_mem
  simp only [nonzeroIndices, List.mem_filter, List.mem_range] at hmem'
  set i0 := (nonzeroIndices n (encodeSignVec n x)).headD 0
  obtain ⟨h0x, h1x⟩ := getD_encodeSignVec n x i0 hmem'.1
  obtain ⟨h0nx, h1nx⟩ := getD_encodeSignVec n nx i0 hmem'.1
  have his : (x ⟨i0, hmem'.1⟩).isSome = true := by
    rw [← h0x]
    exact hmem'.2
  have hlen0 : decide ((nonzeroIndices n (encodeSignVec n x)).length = 0) = false := by
    simp [List.length_eq_zero_iff, hne_idx]
  have hlead : leadSignBits n (encodeSignVec n nx) = !(leadSignBits n (encodeSignVec n x)) := by
    simp only [leadSignBits, hfilt, hlen0, Bool.false_eq_true, ↓reduceIte]
    change (encodeSignVec n nx).getD (2 * i0 + 1) false =
      !((encodeSignVec n x).getD (2 * i0 + 1) false)
    rw [h1x, h1nx]
    cases hx0 : x ⟨i0, hmem'.1⟩ with
    | none => simp [hx0] at his
    | some b => simp [nx, hx0]
  -- Phase 3: positive representatives agree because the opposite branch is selected.
  refine ⟨?_, hlead⟩
  rw [posRepBits, hlead]
  have hnn : (fun i => (nx i).map (!·)) = x := by
    funext i
    dsimp only [nx]
    cases x i <;> simp
  cases hls : leadSignBits n (encodeSignVec n x)
  · simp [posRepBits, hls, normSignBits_encodeSignVec, flipSignBits_encodeSignVec]
  · change flipSignBits n (encodeSignVec n nx) = posRepBits n (encodeSignVec n x)
    rw [flipSignBits_encodeSignVec, hnn]
    simp [posRepBits, hls, normSignBits_encodeSignVec]

end BitWrapper

section LabelBits

variable (inst : OctahedralTuckerInstance)

/-- Unclamped label magnitude `1 + binaryValue out.tail % (inst.dim + 1)` in
`{1, …, inst.dim + 1}`. -/
@[expose] def labelMagRaw (u : List Bool) : ℕ :=
  1 + binaryValue (evalCircuitOutputs inst.circuit (posRepBits (inst.dim + 2) u)).tail %
    (inst.dim + 1)

/-- Bounded natural-number label magnitude in `{1, …, inst.dim + 1}` computable in `encUnary`. -/
@[expose] def labelMagUnary (u : List Bool) : ℕ :=
  min (inst.dim + 1) (labelMagRaw inst u)

private lemma labelMagRaw_le (u : List Bool) : labelMagRaw inst u ≤ inst.dim + 1 := by
  have hmod :
      binaryValue (evalCircuitOutputs inst.circuit (posRepBits (inst.dim + 2) u)).tail %
        (inst.dim + 1) < inst.dim + 1 :=
    Nat.mod_lt _ (Nat.succ_pos _)
  unfold labelMagRaw
  omega

private lemma labelMagUnary_eq (u : List Bool) : labelMagUnary inst u = labelMagRaw inst u :=
  Nat.min_eq_right (labelMagRaw_le inst u)

theorem labelMagUnary_pos (u : List Bool) : 0 < labelMagUnary inst u := by
  rw [labelMagUnary_eq]
  unfold labelMagRaw
  omega

private lemma labelMagUnary_le (u : List Bool) : labelMagUnary inst u ≤ inst.dim + 1 := by
  rw [labelMagUnary_eq]
  exact labelMagRaw_le inst u

/-- Sign bit of the antipodal label induced by `inst.circuit` on a `2 * (inst.dim + 2)`-bit word. -/
@[expose] def labelSignBits (u : List Bool) : Bool :=
  leadSignBits (inst.dim + 2) u ==
    (evalCircuitOutputs inst.circuit (posRepBits (inst.dim + 2) u)).headD true

theorem labelSignBits_normSignBits (u : List Bool) :
    labelSignBits inst (normSignBits (inst.dim + 2) u) = labelSignBits inst u := by
  simp only [labelSignBits, leadSignBits_normSignBits, posRepBits_normSignBits]

end LabelBits

end OctahedralTucker

/-! ### Antipodal labeling and `OctahedralTucker` search problem -/

section Problem

variable (inst : OctahedralTuckerInstance)

/-- Canonical unconditional antipodal, zero-free, `(dim + 1)`-bounded labeling induced by
`inst.circuit`: bit `0` of `evalCircuitOutputs` (defaulting to `true` when empty) controls the sign
on positive representatives while the remaining bits `.tail` control the magnitude in
`{1, …, inst.dim + 1}`. -/
def OctahedralTuckerInstance.label (x : Fin (inst.dim + 2) → Option Bool) : ℤ :=
  let u := encodeSignVec (inst.dim + 2) x
  let m : ℤ := OctahedralTucker.labelMagUnary inst u
  if OctahedralTucker.labelSignBits inst u then m else -m

/-- Explicit evaluation formula for `OctahedralTuckerInstance.label` in terms of the bit-level sign
and magnitude wrappers. -/
theorem OctahedralTuckerInstance.label_eq (x : Fin (inst.dim + 2) → Option Bool) :
    inst.label x =
      if OctahedralTucker.labelSignBits inst (encodeSignVec (inst.dim + 2) x) then
        (OctahedralTucker.labelMagUnary inst (encodeSignVec (inst.dim + 2) x) : ℤ)
      else
        -(OctahedralTucker.labelMagUnary inst (encodeSignVec (inst.dim + 2) x) : ℤ) := by
  unfold OctahedralTuckerInstance.label
  rfl

/-- `OctahedralTuckerInstance.label` is unconditionally antipodal on all nonzero sign vectors. -/
theorem OctahedralTuckerInstance.label_antipodal {x : Fin (inst.dim + 2) → Option Bool}
    (hx : x ≠ fun _ => none) :
    inst.label (fun i => (x i).map (!·)) = -inst.label x := by
  obtain ⟨hpos, hlead⟩ := OctahedralTucker.posRepBits_neg_encodeSignVec hx
  have hmag :
      OctahedralTucker.labelMagUnary inst
          (encodeSignVec (inst.dim + 2) (fun i => (x i).map (!·))) =
        OctahedralTucker.labelMagUnary inst (encodeSignVec (inst.dim + 2) x) := by
    simp only [OctahedralTucker.labelMagUnary, OctahedralTucker.labelMagRaw, hpos]
  have hsgn :
      OctahedralTucker.labelSignBits inst
          (encodeSignVec (inst.dim + 2) (fun i => (x i).map (!·))) =
        !(OctahedralTucker.labelSignBits inst (encodeSignVec (inst.dim + 2) x)) := by
    simp only [OctahedralTucker.labelSignBits, hpos, hlead]
    cases OctahedralTucker.leadSignBits (inst.dim + 2) (encodeSignVec (inst.dim + 2) x) <;>
      cases (evalCircuitOutputs inst.circuit
        (OctahedralTucker.posRepBits (inst.dim + 2)
          (encodeSignVec (inst.dim + 2) x))).headD true <;>
      rfl
  simp only [OctahedralTuckerInstance.label_eq, hmag, hsgn]
  cases OctahedralTucker.labelSignBits inst (encodeSignVec (inst.dim + 2) x) <;> simp

/-- `OctahedralTuckerInstance.label` never takes the value `0`. -/
theorem OctahedralTuckerInstance.label_ne_zero (x : Fin (inst.dim + 2) → Option Bool) :
    inst.label x ≠ 0 := by
  have hm := OctahedralTucker.labelMagUnary_pos inst (encodeSignVec (inst.dim + 2) x)
  simp only [OctahedralTuckerInstance.label_eq]
  split_ifs <;> omega

/-- `OctahedralTuckerInstance.label` has magnitude at most `inst.dim + 1`. -/
theorem OctahedralTuckerInstance.label_natAbs_le (x : Fin (inst.dim + 2) → Option Bool) :
    (inst.label x).natAbs ≤ inst.dim + 1 := by
  have hm := OctahedralTucker.labelMagUnary_le inst (encodeSignVec (inst.dim + 2) x)
  simp only [OctahedralTuckerInstance.label_eq]
  split_ifs <;> simp [hm]

/-- The **octahedral Tucker search problem**: given `inst`, find `4 * (inst.dim + 2)` bits
encoding nonzero `x, y : Fin (inst.dim + 2) → Option Bool` with `x ≼ y` and
`inst.label x + inst.label y = 0`. -/
structure OctahedralTucker (inst : OctahedralTuckerInstance) (w : List Bool) : Prop where
  /-- The witness bit string has length `4 * (inst.dim + 2)`. -/
  length_eq : w.length = 4 * (inst.dim + 2)
  /-- The first half decodes to a nonzero sign vector. -/
  fst_ne_zero : decodeSignVec (inst.dim + 2) (w.take (2 * (inst.dim + 2))) ≠ fun _ => none
  /-- The second half decodes to a nonzero sign vector. -/
  snd_ne_zero : decodeSignVec (inst.dim + 2) (w.drop (2 * (inst.dim + 2))) ≠ fun _ => none
  /-- The first sign vector is a face of the second (`x ≼ y`). -/
  fst_le_snd :
    ∀ i, decodeSignVec (inst.dim + 2) (w.take (2 * (inst.dim + 2))) i ≠ none →
      decodeSignVec (inst.dim + 2) (w.take (2 * (inst.dim + 2))) i =
        decodeSignVec (inst.dim + 2) (w.drop (2 * (inst.dim + 2))) i
  /-- The two sign vectors carry opposite labels. -/
  label_add_eq_zero :
    inst.label (decodeSignVec (inst.dim + 2) (w.take (2 * (inst.dim + 2)))) +
      inst.label (decodeSignVec (inst.dim + 2) (w.drop (2 * (inst.dim + 2)))) = 0

/-- Construct an `OctahedralTucker` witness by concatenating the bit encodings of a complementary
face pair `x ≼ y`. -/
theorem OctahedralTucker.of_encodeSignVec_append {inst : OctahedralTuckerInstance}
    {x y : Fin (inst.dim + 2) → Option Bool}
    (hx : x ≠ fun _ => none) (hy : y ≠ fun _ => none)
    (hsub : ∀ i, x i ≠ none → x i = y i) (hsum : inst.label x + inst.label y = 0) :
    OctahedralTucker inst
      (encodeSignVec (inst.dim + 2) x ++ encodeSignVec (inst.dim + 2) y) := by
  have hlen1 : (encodeSignVec (inst.dim + 2) x).length = 2 * (inst.dim + 2) :=
    length_encodeSignVec _ x
  have hlen2 : (encodeSignVec (inst.dim + 2) y).length = 2 * (inst.dim + 2) :=
    length_encodeSignVec _ y
  refine
    { length_eq := by
        rw [List.length_append, hlen1, hlen2]
        omega
      fst_ne_zero := by
        rwa [List.take_left' hlen1, decodeSignVec_encodeSignVec]
      snd_ne_zero := by
        rwa [List.drop_left' hlen1, decodeSignVec_encodeSignVec]
      fst_le_snd := by
        simpa only [List.take_left' hlen1, List.drop_left' hlen1,
          decodeSignVec_encodeSignVec] using hsub
      label_add_eq_zero := by
        rwa [List.take_left' hlen1, List.drop_left' hlen1, decodeSignVec_encodeSignVec,
          decodeSignVec_encodeSignVec] }

/-- **`OctahedralTucker` is total** ([FreundTodd1981]; [Matousek2004, Lemma 1]), directly from
`Cslib.Combinatorics.octahedral_tucker`. -/
theorem OctahedralTucker_isTotalSearch : IsTotalSearch OctahedralTucker := by
  intro inst
  obtain ⟨x, y, hx, hy, hsub, hsum⟩ :=
    Cslib.Combinatorics.octahedral_tucker (Nat.lt_succ_self (inst.dim + 1)) inst.label
      (fun _ hx => inst.label_antipodal hx) (fun x _ => inst.label_natAbs_le x)
  exact ⟨encodeSignVec (inst.dim + 2) x ++ encodeSignVec (inst.dim + 2) y,
    OctahedralTucker.of_encodeSignVec_append hx hy hsub hsum⟩

end Problem

end Cslib.Complexity
