/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Basic
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.AltSeq
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.FlagGraph
public import Mathlib.GroupTheory.Perm.Fin
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Flag Vertex Encoding, `PreservesWidth`, and Semantic Bridge

This module establishes the bijection between syntactically valid flag bit-strings
(`isValidFlagBits`) and structured simplex flags (`TuckerVertex`), proves that the graph neighbor
maps preserve vertex bit width (`length_tuckerN₁`, `length_tuckerN₂`), and bridges the bit-level
label magnitudes, signs, and alternating-sequence predicates to `Cslib.Combinatorics.IsAltSeq`.

## Main definitions

* `Cslib.Complexity.OctahedralTucker.TuckerVertex`: structured representation of a dimension-`m`
  canonical flag `(m, perm, sgn)` with `sgn (Fin.last m) = true`.
* `Cslib.Complexity.OctahedralTucker.encodeTuckerVertex`, `rootTuckerVertex`: canonical bit
  encoding of `TuckerVertex` and the dimension-`0` root vertex.
* `Cslib.Complexity.OctahedralTucker.embedVec`, `vertexFlagLam`: embedding of
  sub-dimensional flag sign vectors into `Fin (inst.dim + 2) → Option Bool` and their labels.

## Main results

* `Cslib.Complexity.OctahedralTucker.length_tuckerN₁`, `length_tuckerN₂`: width preservation of
  the flag-graph neighbor functions.
* `Cslib.Complexity.OctahedralTucker.isValidFlagBits_encodeTuckerVertex`,
  `exists_tuckerVertex_of_isValidFlagBits`: round-trip correspondence between valid bit strings and
  `TuckerVertex`.
* `Cslib.Complexity.OctahedralTucker.isAltSkipping_iff_succAbove`, `isAltSkipping_iff_full`:
  semantic equivalence between the bit-level `isAltSkipping` check and `IsAltSeq`.

## Implementation notes

Unpacking `isValidFlagBits` into the `ValidFlagBits` structure avoids nested `.1.1.1.1.2`
projections when extracting decoded invariants. Similarly, characterizing `isAltSkipping` once in
`isAltSkipping_eq_true_iff` factors the shared Boolean unpacking out of both
`isAltSkipping_iff_succAbove` and `isAltSkipping_iff_full`.

## References

* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
-/

public section

namespace Cslib.Complexity.OctahedralTucker

open Cslib Cslib.BitString Cslib.Combinatorics

/-! ### Bit-encoding roundtrip, `ValidFlagBits`, and `PreservesWidth` -/

private lemma take_drop_flatMap_const {α : Type*} (m b : ℕ) (f : ℕ → List α)
    (hf : ∀ j < m, (f j).length = b) (i : ℕ) (hi : i < m) :
    (((List.range m).flatMap f).drop (i * b)).take b = f i := by
  induction m generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    have hpre_len : ((List.range m).flatMap f).length = m * b := by
      rw [List.length_flatMap_of_forall_length_eq fun j hj =>
          hf j (Nat.lt_succ_of_lt (List.mem_range.1 hj)),
        List.length_range]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
    · have hle : i * b ≤ ((List.range m).flatMap f).length :=
        hpre_len.symm ▸ Nat.mul_le_mul_right b him.le
      rw [List.drop_append_of_le_length hle]
      have hblen : b ≤ (((List.range m).flatMap f).drop (i * b)).length := by
        have hmb : i * b + b ≤ m * b := Nat.add_one_mul i b ▸ Nat.mul_le_mul_right b him
        rw [List.length_drop, hpre_len]
        omega
      rw [List.take_append_of_le_length hblen]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i him
    · rw [List.drop_left' hpre_len, List.take_of_length_le (Nat.le_of_eq (hf i hi))]

private lemma length_encodeFlagLists (n k : ℕ) (ps : List ℕ) (sgs : List Bool)
    (hk : k < 2 ^ chunkBits n) (hps : ∀ i < n, ps.getD i 0 < 2 ^ chunkBits n) :
    (encodeFlagLists n k ps sgs).length = 1 + chunkBits n + n * chunkBits n + n := by
  unfold encodeFlagLists
  dsimp only
  split_ifs
  · simp
  · have hchunks : ((List.range n).flatMap fun i => binaryWord (chunkBits n) (ps.getD i 0)).length =
        n * chunkBits n := by
      rw [List.length_flatMap_of_forall_length_eq fun j hj =>
          length_binaryWord (hps j (List.mem_range.1 hj)),
        List.length_range]
    simp only [List.length_append, List.length_cons, List.length_nil, length_binaryWord hk,
      hchunks, List.length_map, List.length_range]

private lemma flagPerm_getD_lt_two_pow (n : ℕ) (w : List Bool) (i : ℕ) :
    (flagPerm n w).getD i 0 < 2 ^ chunkBits n := by
  unfold flagPerm
  dsimp only
  split_ifs
  · by_cases hi : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      exact lt_of_lt_of_le (binaryValue_lt_two_pow _)
        (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
    · have hle : ((List.range n).map fun j =>
          binaryValue
            ((w.drop (1 + chunkBits n + j * chunkBits n)).take (chunkBits n))).length ≤ i := by
        simp only [List.length_map, List.length_range]
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
      exact Nat.two_pow_pos _
  · by_cases hi : i < n
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte,
        Option.getD_some]
      exact Nat.two_pow_pos _
    · have hle : (List.replicate n 0).length ≤ i := by
        rw [List.length_replicate]
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
      exact Nat.two_pow_pos _

private lemma swapInList_getD_lt (ps : List ℕ) (r B : ℕ)
    (hps : ∀ j, ps.getD j 0 < B) (hB : 0 < B) (i : ℕ) :
    (swapInList ps r).getD i 0 < B := by
  unfold swapInList
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs <;> exact hps _
  · have hle : ((List.range ps.length).map fun j =>
        if j == r then ps.getD (r + 1) 0
        else if j == r + 1 then ps.getD r 0 else ps.getD j 0).length ≤ i := by
      simp only [List.length_map, List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
    exact hB

private lemma downPermList_getD_lt (n k : ℕ) (ps : List ℕ) (B : ℕ)
    (hps : ∀ j, ps.getD j 0 < B) (hB : 0 < B) (i : ℕ) :
    (downPermList n k ps).getD i 0 < B := by
  unfold downPermList
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs
    · exact hps i
    · exact hB
  · have hle : ((List.range n).map fun j =>
        if decide (j < k - 1) then ps.getD j 0 else 0).length ≤ i := by
      simp only [List.length_map, List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
    exact hB

private lemma upPermList_getD_lt (n k : ℕ) (ps : List ℕ) (B : ℕ)
    (hps : ∀ j, ps.getD j 0 < B) (hk : k < B) (hB : 0 < B) (i : ℕ) :
    (upPermList n k ps).getD i 0 < B := by
  unfold upPermList
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs
    · exact hps i
    · exact hk
    · exact hB
  · have hle : ((List.range n).map fun j =>
        if decide (j < k) then ps.getD j 0 else if j == k then k else 0).length ≤ i := by
      simp only [List.length_map, List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
    exact hB

/-- Decoded structural invariants of a valid encoded flag bit-string `w` in ambient dimension
`n`. -/
private structure ValidFlagBits (n : ℕ) (w : List Bool) : Prop where
  /-- The bit string has the canonical vertex width `1 + b + n * b + n`. -/
  length_eq : w.length = 1 + chunkBits n + n * chunkBits n + n
  /-- The decoded flag dimension is at least `1`. -/
  one_le_dim : 1 ≤ flagDim n w
  /-- The decoded flag dimension is at most `n`. -/
  dim_le : flagDim n w ≤ n
  /-- The first `flagDim n w` permutation entries are pairwise distinct and bounded by
  `flagDim n w`. -/
  perm_prefix : ∀ i < flagDim n w,
    min n ((flagPerm n w).getD i 0) + 1 ≤ flagDim n w ∧
      ∀ j < i, (flagPerm n w).getD j 0 ≠ (flagPerm n w).getD i 0
  /-- Coordinates at or beyond `flagDim n w` have zero permutation entry and `false` sign. -/
  tail_zero : ∀ i < n, ¬ i < flagDim n w →
    (flagPerm n w).getD i 0 = 0 ∧ (flagSigns n w).getD i false = false
  /-- The sign of the last active coordinate is normalized to `true`. -/
  last_sign : (flagSigns n w).getD (flagDim n w - 1) false = true
  /-- The bit string equals the canonical encoding of its decoded fields. -/
  canonical : w = encodeFlagLists n (flagDim n w) (flagPerm n w) (flagSigns n w)

private theorem isValidFlagBits_eq_true_iff {n : ℕ} {w : List Bool} :
    isValidFlagBits n w = true ↔ ValidFlagBits n w := by
  unfold isValidFlagBits
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hlen, hk1⟩, hkn⟩, hperm⟩, htail⟩, hlast⟩, hcan⟩
    refine
      { length_eq := hlen
        one_le_dim := hk1
        dim_le := hkn
        perm_prefix := hperm
        tail_zero := fun i hi hni => ?_
        last_sign := hlast
        canonical := hcan }
    have h0 := htail i hi
    simp only [hni, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
    exact h0
  · intro hv
    refine ⟨⟨⟨⟨⟨⟨hv.length_eq, hv.one_le_dim⟩, hv.dim_le⟩, hv.perm_prefix⟩, fun i hi => ?_⟩,
      hv.last_sign⟩, hv.canonical⟩
    by_cases hik : i < flagDim n w
    · simp [hik]
    · obtain ⟨hp, hs⟩ := hv.tail_zero i hi hik
      simp only [hik, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨hp, hs⟩

private lemma length_mem_tuckerFlagPortsBits (inst : OctahedralTuckerInstance)
    {w v : List Bool} (hv : v ∈ tuckerFlagPortsBits inst w) :
    v.length = tuckerVertexWidth inst := by
  unfold tuckerFlagPortsBits at hv
  dsimp only at hv
  split_ifs at hv with hval
  · simp at hv
  · have hvalid : ValidFlagBits (inst.dim + 2) w :=
      isValidFlagBits_eq_true_iff.1 (by simpa using hval)
    have hkn : flagDim (inst.dim + 2) w ≤ inst.dim + 2 := hvalid.dim_le
    have hpow := lt_two_pow_chunkBits (inst.dim + 2)
    have hB : 0 < 2 ^ chunkBits (inst.dim + 2) := Nat.two_pow_pos _
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · simp only [List.mem_flatMap, List.mem_range] at hv
      obtain ⟨r, _, hvr⟩ := hv
      split_ifs at hvr
      · unfold tuckerRidgePort at hvr
        split_ifs at hvr <;> simp only [List.mem_singleton, List.not_mem_nil] at hvr
        · subst hvr
          exact length_encodeFlagLists _ _ _ _ (lt_of_le_of_lt hkn hpow) fun i _ =>
            swapInList_getD_lt _ r _ (flagPerm_getD_lt_two_pow _ w) hB i
        · subst hvr
          exact length_encodeFlagLists _ _ _ _ (by omega) fun i _ =>
            downPermList_getD_lt _ _ _ _ (flagPerm_getD_lt_two_pow _ w) hB i
        · subst hvr
          exact length_encodeFlagLists _ _ _ _ (lt_of_le_of_lt hkn hpow) fun i _ =>
            flagPerm_getD_lt_two_pow _ w i
      · simp at hvr
    · unfold upPortList at hv
      dsimp only at hv
      split_ifs at hv with hup
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hup
        simp only [List.mem_singleton] at hv
        subst hv
        exact length_encodeFlagLists _ _ _ _ (by omega) fun i _ =>
          upPermList_getD_lt _ _ _ _ (flagPerm_getD_lt_two_pow _ w)
            (lt_of_le_of_lt hkn hpow) hB i
      · simp at hv

theorem length_tuckerN₁ : PreservesWidth tuckerVertexWidth tuckerN₁ := by
  intro inst w hw
  simp only [tuckerN₁]
  split_ifs with hz
  · exact hw
  · have hpos : 0 < (tuckerFlagPortsBits inst w).length :=
      Nat.pos_of_ne_zero fun h => by simp [h] at hz
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact length_mem_tuckerFlagPortsBits inst (List.getElem_mem hpos)

theorem length_tuckerN₂ : PreservesWidth tuckerVertexWidth tuckerN₂ := by
  intro inst w hw
  simp only [tuckerN₂]
  split_ifs with hle
  · exact hw
  · have hlt : 1 < (tuckerFlagPortsBits inst w).length := by
      simp only [decide_eq_true_eq] at hle
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact length_mem_tuckerFlagPortsBits inst (List.getElem_mem hlt)

/-! ### `TuckerVertex` equivalence -/

section VertexEncoding

variable {n : ℕ}

/-- Structured representation of a canonical dimension-`m` flag vertex in ambient dimension `n`. -/
structure TuckerVertex (n : ℕ) where
  /-- Simplex dimension (`m + 1` vertices in the flag). -/
  m : ℕ
  /-- The flag fits in ambient dimension `n`. -/
  hm : m + 1 ≤ n
  /-- Ordering permutation of active coordinates `{0, …, m}`. -/
  perm : Equiv.Perm (Fin (m + 1))
  /-- Sign assignment on active coordinates `{0, …, m}`. -/
  sgn : Fin (m + 1) → Bool
  /-- Canonical normalization fixing the sign of the last coordinate `m` to `true`. -/
  hsgn : sgn (Fin.last m) = true

theorem tuckerVertex_ext {v₁ v₂ : TuckerVertex n}
    (hm : v₁.m = v₂.m)
    (hperm : ∀ i : ℕ, (hi1 : i < v₁.m + 1) → (hi2 : i < v₂.m + 1) →
      (v₁.perm ⟨i, hi1⟩).val = (v₂.perm ⟨i, hi2⟩).val)
    (hsgn : ∀ i : ℕ, (hi1 : i < v₁.m + 1) → (hi2 : i < v₂.m + 1) →
      v₁.sgn ⟨i, hi1⟩ = v₂.sgn ⟨i, hi2⟩) : v₁ = v₂ := by
  rcases v₁ with ⟨m₁, hm₁, p₁, s₁, hs₁⟩
  rcases v₂ with ⟨m₂, hm₂, p₂, s₂, hs₂⟩
  dsimp only at hm
  subst hm
  have hp : p₁ = p₂ := Equiv.Perm.ext fun i => Fin.ext (hperm i.val i.isLt i.isLt)
  have hs : s₁ = s₂ := funext fun i => hsgn i.val i.isLt i.isLt
  subst hp hs
  rfl

/-- Pad a permutation `π : Equiv.Perm (Fin (m + 1))` with zeros to a length-`n` list. -/
@[expose] def psOfPerm (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : List ℕ :=
  (List.range n).map fun i => if h : i < m + 1 then (π ⟨i, h⟩).val else 0

/-- Pad a sign assignment `s : Fin (m + 1) → Bool` with `false` to a length-`n` list. -/
@[expose] def sgsOfSgn (n : ℕ) {m : ℕ} (s : Fin (m + 1) → Bool) : List Bool :=
  (List.range n).map fun i => if h : i < m + 1 then s ⟨i, h⟩ else false

theorem length_psOfPerm (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (psOfPerm n π).length = n := by
  simp [psOfPerm]

theorem length_sgsOfSgn (n : ℕ) {m : ℕ} (s : Fin (m + 1) → Bool) :
    (sgsOfSgn n s).length = n := by
  simp [sgsOfSgn]

theorem getD_psOfPerm (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (i : ℕ) :
    (psOfPerm n π).getD i 0 =
      if _ : i < n then if h : i < m + 1 then (π ⟨i, h⟩).val else 0 else 0 := by
  by_cases hi : i < n
  · simp only [psOfPerm, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, hi, ↓reduceDIte]
  · have hge : (psOfPerm n π).length ≤ i := by
      rw [length_psOfPerm]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    simp only [hi, ↓reduceDIte]

theorem getD_sgsOfSgn (n : ℕ) {m : ℕ} (s : Fin (m + 1) → Bool) (i : ℕ) :
    (sgsOfSgn n s).getD i false =
      if _ : i < n then if h : i < m + 1 then s ⟨i, h⟩ else false else false := by
  by_cases hi : i < n
  · simp only [sgsOfSgn, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, hi, ↓reduceDIte]
  · have hge : (sgsOfSgn n s).length ≤ i := by
      rw [length_sgsOfSgn]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    simp only [hi, ↓reduceDIte]

/-- Canonical bit-string encoding of a `TuckerVertex`. -/
@[expose] def encodeTuckerVertex (v : TuckerVertex n) : List Bool :=
  encodeFlagLists n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn)

private lemma encodeFlagLists_one (n : ℕ) (ps : List ℕ) (sgs : List Bool) :
    encodeFlagLists n 1 ps sgs =
      false :: List.replicate (chunkBits n + n * chunkBits n + n) false := by
  have hsum : 1 + chunkBits n + n * chunkBits n + n =
      (chunkBits n + n * chunkBits n + n) + 1 := by omega
  unfold encodeFlagLists
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte, hsum, List.replicate_succ]

private lemma flagK_encodeFlagLists {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (sgs : List Bool) :
    flagK n (encodeFlagLists n k ps sgs) = k := by
  by_cases hk : k = 1
  · subst hk
    unfold flagK
    rw [encodeFlagLists_one]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
  · unfold flagK encodeFlagLists
    dsimp only
    have hbeq : (k == 1) = false := beq_false_of_ne hk
    have hk_pow : k < 2 ^ chunkBits n := hkn.trans_lt (lt_two_pow_chunkBits n)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc, List.headD_cons, List.drop_one, List.tail_cons]
    rw [List.take_append_of_le_length (Nat.le_of_eq (length_binaryWord hk_pow).symm),
      List.take_of_length_le (Nat.le_of_eq (length_binaryWord hk_pow))]
    exact binaryValue_binaryWord _ _

private lemma flagDim_encodeFlagLists {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (sgs : List Bool) :
    flagDim n (encodeFlagLists n k ps sgs) = k := by
  simp only [flagDim, flagK_encodeFlagLists hk1 hkn]
  omega

private lemma length_encodeFlagLists_chunks {ps : List ℕ}
    (hps_lt : ∀ i < n, ps.getD i 0 ≤ n) :
    ((List.range n).flatMap fun j => binaryWord (chunkBits n) (ps.getD j 0)).length =
      n * chunkBits n := by
  rw [List.length_flatMap_of_forall_length_eq fun j hj =>
      length_binaryWord ((hps_lt j (List.mem_range.1 hj)).trans_lt (lt_two_pow_chunkBits n)),
    List.length_range]

private lemma flagPerm_encodeFlagLists {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (hps_len : ps.length = n) (hps_lt : ∀ i < n, ps.getD i 0 ≤ n)
    (hps1 : k = 1 → ps = List.replicate n 0) (sgs : List Bool) :
    flagPerm n (encodeFlagLists n k ps sgs) = ps := by
  by_cases hk : k = 1
  · subst hk
    unfold flagPerm
    dsimp only
    rw [encodeFlagLists_one]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
    exact (hps1 rfl).symm
  · unfold flagPerm encodeFlagLists
    dsimp only
    have hbeq : (k == 1) = false := beq_false_of_ne hk
    have hk_pow : k < 2 ^ chunkBits n := hkn.trans_lt (lt_two_pow_chunkBits n)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc, List.headD_cons]
    refine List.ext_getElem (by simp [hps_len]) fun i hi _ => ?_
    have hi_n : i < n := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range]
    set b := chunkBits n
    have hchunks_len :
        ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)).length = n * b :=
      length_encodeFlagLists_chunks hps_lt
    have hpre_len : (true :: binaryWord b k).length = 1 + b := by
      simp only [List.length_cons, length_binaryWord hk_pow]
      omega
    have hdrop1 : ((true :: (binaryWord b k ++
        ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)) ++
        ((List.range n).map fun j => sgs.getD j false))).drop (1 + b + i * b)).take b =
        binaryWord b (ps.getD i 0) := by
      have hdrop_pre :
          ((true :: binaryWord b k) ++
              (((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)) ++
                ((List.range n).map fun j => sgs.getD j false))).drop (1 + b + i * b) =
            (((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)) ++
              ((List.range n).map fun j => sgs.getD j false)).drop (i * b) := by
        rw [← hpre_len, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.nil_append]
      rw [List.append_assoc (binaryWord b k), ← List.cons_append, hdrop_pre]
      have hblen : b ≤ (((List.range n).flatMap fun j =>
          binaryWord b (ps.getD j 0)).drop (i * b)).length := by
        have hni : i * b + b ≤ n * b := Nat.add_one_mul i b ▸ Nat.mul_le_mul_right b hi_n
        rw [List.length_drop, hchunks_len]
        omega
      rw [List.drop_append_of_le_length (hchunks_len.symm ▸ Nat.mul_le_mul_right b hi_n.le),
        List.take_append_of_le_length hblen]
      exact take_drop_flatMap_const n b _
        (fun j hj => length_binaryWord ((hps_lt j hj).trans_lt (lt_two_pow_chunkBits n))) i hi_n
    rw [List.append_assoc] at hdrop1
    rw [hdrop1, binaryValue_binaryWord,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma flagSigns_encodeFlagLists {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (hps_lt : ∀ i < n, ps.getD i 0 ≤ n)
    (sgs : List Bool) (hsgs_len : sgs.length = n)
    (hsgs1 : k = 1 → sgs = [true] ++ List.replicate (n - 1) false) :
    flagSigns n (encodeFlagLists n k ps sgs) = sgs := by
  by_cases hk : k = 1
  · subst hk
    unfold flagSigns
    dsimp only
    rw [encodeFlagLists_one]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
    exact (hsgs1 rfl).symm
  · unfold flagSigns encodeFlagLists
    dsimp only
    have hbeq : (k == 1) = false := beq_false_of_ne hk
    have hk_pow : k < 2 ^ chunkBits n := hkn.trans_lt (lt_two_pow_chunkBits n)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc, List.headD_cons]
    set b := chunkBits n
    have hchunks_len :
        ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)).length = n * b :=
      length_encodeFlagLists_chunks hps_lt
    have hpre_len :
        ((true :: binaryWord b k) ++
          ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0))).length = 1 + b + n * b := by
      simp only [List.length_append, List.length_cons, length_binaryWord hk_pow, hchunks_len]
      omega
    have hdrop_sgs : (true :: (binaryWord b k ++
        (((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)) ++
          ((List.range n).map fun j => sgs.getD j false)))).drop (1 + b + n * b) =
        ((List.range n).map fun j => sgs.getD j false) := by
      rw [← List.cons_append, ← List.append_assoc, List.drop_left' hpre_len]
    rw [hdrop_sgs, List.take_of_length_le (by simp)]
    refine List.ext_getElem (by simp [hsgs_len]) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma psOfPerm_getD_le (v : TuckerVertex n) (i : ℕ) :
    (psOfPerm n v.perm).getD i 0 ≤ n := by
  rw [getD_psOfPerm]
  by_cases h1 : i < n
  · by_cases h2 : i < v.m + 1
    · simp only [h1, h2, ↓reduceDIte]
      exact le_trans (Nat.le_of_lt (v.perm ⟨i, h2⟩).isLt) v.hm
    · simp only [h1, h2, ↓reduceDIte]
      omega
  · simp only [h1, ↓reduceDIte]
    omega

theorem flagDim_encodeTuckerVertex (v : TuckerVertex n) :
    flagDim n (encodeTuckerVertex v) = v.m + 1 :=
  flagDim_encodeFlagLists (by omega) v.hm _ _

theorem flagPerm_encodeTuckerVertex (v : TuckerVertex n) :
    flagPerm n (encodeTuckerVertex v) = psOfPerm n v.perm := by
  refine flagPerm_encodeFlagLists (by omega) v.hm (psOfPerm n v.perm) (length_psOfPerm n v.perm)
    (fun i _ => psOfPerm_getD_le v i) (fun h => ?_) (sgsOfSgn n v.sgn)
  have hm0 : v.m = 0 := by omega
  refine List.ext_getElem (by simp [length_psOfPerm]) fun i hi _ => ?_
  rw [length_psOfPerm] at hi
  simp only [psOfPerm, List.getElem_map, List.getElem_range, List.getElem_replicate]
  split_ifs with h1
  · have := (v.perm ⟨i, h1⟩).isLt
    omega
  · rfl

theorem flagSigns_encodeTuckerVertex (v : TuckerVertex n) :
    flagSigns n (encodeTuckerVertex v) = sgsOfSgn n v.sgn := by
  refine flagSigns_encodeFlagLists (by omega) v.hm (psOfPerm n v.perm)
    (fun i _ => psOfPerm_getD_le v i) _ (length_sgsOfSgn n v.sgn) fun h => ?_
  have hm0 : v.m = 0 := by omega
  have hlen : (sgsOfSgn n v.sgn).length = ([true] ++ List.replicate (n - 1) false).length := by
    simp only [length_sgsOfSgn, List.length_append, List.length_singleton, List.length_replicate]
    have := v.hm
    omega
  refine List.ext_getElem hlen fun i hi _ => ?_
  rw [length_sgsOfSgn] at hi
  simp only [sgsOfSgn, List.getElem_map, List.getElem_range, List.singleton_append]
  cases i with
  | zero =>
    have hlt : 0 < v.m + 1 := by omega
    simp only [hlt, ↓reduceDIte, List.getElem_cons_zero]
    have heq : (⟨0, hlt⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by omega)
    rw [heq]
    exact v.hsgn
  | succ j =>
    have hnot : ¬ (j + 1 < v.m + 1) := by omega
    simp only [hnot, ↓reduceDIte, List.getElem_cons_succ, List.getElem_replicate]

theorem isValidFlagBits_encodeTuckerVertex (v : TuckerVertex n) :
    isValidFlagBits n (encodeTuckerVertex v) = true := by
  rw [isValidFlagBits_eq_true_iff]
  refine
    { length_eq := length_encodeFlagLists _ _ _ _
        (lt_of_le_of_lt v.hm (lt_two_pow_chunkBits n)) fun i _ =>
          (psOfPerm_getD_le v i).trans_lt (lt_two_pow_chunkBits n)
      one_le_dim := by
        rw [flagDim_encodeTuckerVertex]
        omega
      dim_le := by
        rw [flagDim_encodeTuckerVertex]
        exact v.hm
      perm_prefix := fun i hi => ?_
      tail_zero := fun i hi hni => ?_
      last_sign := ?_
      canonical := by
        rw [flagDim_encodeTuckerVertex, flagPerm_encodeTuckerVertex, flagSigns_encodeTuckerVertex]
        rfl }
  · rw [flagDim_encodeTuckerVertex] at hi ⊢
    rw [flagPerm_encodeTuckerVertex]
    have hi_n : i < n := lt_of_lt_of_le hi v.hm
    rw [getD_psOfPerm]
    simp only [hi_n, hi, ↓reduceDIte]
    refine ⟨?_, fun j hj => ?_⟩
    · have := (v.perm ⟨i, hi⟩).isLt
      omega
    · have hj' : j < v.m + 1 := hj.trans hi
      rw [getD_psOfPerm]
      simp only [lt_of_lt_of_le hj' v.hm, hj', ↓reduceDIte]
      intro heq
      have : j = i := congrArg Fin.val (v.perm.injective (Fin.ext heq))
      omega
  · rw [flagDim_encodeTuckerVertex] at hni
    rw [flagPerm_encodeTuckerVertex, flagSigns_encodeTuckerVertex, getD_psOfPerm, getD_sgsOfSgn]
    simp [hi, hni]
  · rw [flagDim_encodeTuckerVertex, flagSigns_encodeTuckerVertex]
    have hm_n : v.m + 1 - 1 < n := by
      have := v.hm
      omega
    have hm_m : v.m + 1 - 1 < v.m + 1 := by omega
    rw [getD_sgsOfSgn]
    simp only [hm_n, hm_m, ↓reduceDIte]
    simpa [Fin.last] using v.hsgn

private lemma list_map_range_eq_of_getD {α : Type} (n : ℕ) (l : List α) (d : α) (hl : l.length = n)
    (f : ℕ → α) (hf : ∀ i < n, f i = l.getD i d) :
    (List.range n).map f = l := by
  refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, hf i hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem exists_tuckerVertex_of_isValidFlagBits {w : List Bool}
    (hw : isValidFlagBits n w = true) :
    ∃ v : TuckerVertex n, encodeTuckerVertex v = w := by
  have hv := isValidFlagBits_eq_true_iff.1 hw
  set k := flagDim n w
  set ps := flagPerm n w
  set sgs := flagSigns n w
  have hk1 : 1 ≤ k := hv.one_le_dim
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm_le : m + 1 ≤ n := by
    have := hv.dim_le
    omega
  -- Phase 1: assemble the permutation and sign assignment on `Fin (m + 1)`.
  have hps_lt : ∀ i : Fin (m + 1), ps.getD i.val 0 < m + 1 := fun i => by
    have hmem : min n (ps.getD i.val 0) + 1 ≤ k := (hv.perm_prefix i.val (by omega)).1
    omega
  have hp_inj : Function.Injective (fun i : Fin (m + 1) =>
      (⟨ps.getD i.val 0, hps_lt i⟩ : Fin (m + 1))) := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
    · exact (hv.perm_prefix j.val (by omega)).2 i.val hij (congrArg Fin.val heq)
    · exact (hv.perm_prefix i.val (by omega)).2 j.val hji (congrArg Fin.val heq).symm
  let perm : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective (fun i => ⟨ps.getD i.val 0, hps_lt i⟩)
      (Finite.injective_iff_bijective.mp hp_inj)
  let sgn : Fin (m + 1) → Bool := fun i => sgs.getD i.val false
  have hsgn : sgn (Fin.last m) = true := by
    dsimp only [sgn, Fin.last]
    have hkm : k - 1 = m := by omega
    rw [← hkm]
    exact hv.last_sign
  let v : TuckerVertex n := ⟨m, hm_le, perm, sgn, hsgn⟩
  -- Phase 2: show `encodeTuckerVertex v` reproduces `w` via `hv.canonical`.
  refine ⟨v, ?_⟩
  have hps_len : ps.length = n := by
    dsimp only [ps, flagPerm]
    split_ifs <;> simp
  have hsgs_len : sgs.length = n := by
    dsimp only [sgs, flagSigns]
    split_ifs
    · rw [List.length_take, List.length_drop, hv.length_eq]
      omega
    · simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hps_eq : psOfPerm n v.perm = ps :=
    list_map_range_eq_of_getD n ps 0 hps_len _ fun i hi => by
      split_ifs with him
      · rfl
      · have hik : ¬ (i < k) := by
          rw [hm]
          exact him
        exact (hv.tail_zero i hi hik).1.symm
  have hsgs_eq : sgsOfSgn n v.sgn = sgs :=
    list_map_range_eq_of_getD n sgs false hsgs_len _ fun i hi => by
      split_ifs with him
      · rfl
      · have hik : ¬ (i < k) := by
          rw [hm]
          exact him
        exact (hv.tail_zero i hi hik).2.symm
  dsimp only [encodeTuckerVertex, v]
  rw [hps_eq, hsgs_eq, ← hm]
  exact hv.canonical.symm

/-- Canonical dimension-`0` root vertex of the octahedral Tucker flag graph. -/
@[expose] def rootTuckerVertex (n : ℕ) (hn : 1 ≤ n) : TuckerVertex n where
  m := 0
  hm := hn
  perm := Equiv.refl _
  sgn := fun _ => true
  hsgn := rfl

/-- The dimension-`0` root is the unique `TuckerVertex` with `v.m = 0`. -/
theorem eq_rootTuckerVertex_of_m_eq_zero (hn : 1 ≤ n) (v : TuckerVertex n) (hm : v.m = 0) :
    v = rootTuckerVertex n hn := by
  refine tuckerVertex_ext hm (fun i hi1 hi2 => ?_) (fun i hi1 _ => ?_)
  · have h1 : (v.perm ⟨i, hi1⟩).val < v.m + 1 := (v.perm _).isLt
    have h2 : ((rootTuckerVertex n hn).perm ⟨i, hi2⟩).val < (rootTuckerVertex n hn).m + 1 :=
      ((rootTuckerVertex n hn).perm _).isLt
    dsimp [rootTuckerVertex] at h2 ⊢
    omega
  · have hlast_eq : (⟨i, hi1⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by omega)
    rw [hlast_eq, v.hsgn]
    rfl

theorem zeroVertex_eq_encodeTuckerVertex (inst : OctahedralTuckerInstance) :
    zeroVertex (tuckerVertexWidth inst) =
      encodeTuckerVertex (rootTuckerVertex (inst.dim + 2) (by omega)) := by
  simp only [zeroVertex, encodeTuckerVertex, encodeFlagLists, rootTuckerVertex, tuckerVertexWidth,
    chunkBits]
  rfl

end VertexEncoding

/-! ### Semantic bridge from `TuckerVertex` flags to `OctahedralTucker` -/

/-- Embed a `k`-dimensional sign vector into ambient dimension `n` by zero-padding coordinates
`≥ k`. -/
@[expose] def embedVec (n k : ℕ) (x : Fin k → Option Bool) : Fin n → Option Bool :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else none

theorem embedVec_ne_zero {n k : ℕ} (hk : k ≤ n) {x : Fin k → Option Bool}
    (hx : x ≠ fun _ => none) : embedVec n k x ≠ fun _ => none := by
  intro h
  apply hx
  funext i
  have hi := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  simpa [embedVec, i.isLt] using hi

theorem embedVec_mono {n k : ℕ} {x y : Fin k → Option Bool}
    (hxy : ∀ i, x i ≠ none → x i = y i) :
    ∀ c : Fin n, embedVec n k x c ≠ none → embedVec n k x c = embedVec n k y c := by
  intro c hc
  by_cases hck : c.val < k
  · simp only [embedVec, hck, ↓reduceDIte] at hc ⊢
    exact hxy ⟨c.val, hck⟩ hc
  · simp only [embedVec, hck, ↓reduceDIte] at hc
    exact absurd rfl hc

/-- Every flag vertex `flagVec π s r` is nonzero (its coordinate `π r` is nonzero). -/
theorem flagVec_ne_zero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (s : Fin (m + 1) → Bool)
    (r : Fin (m + 1)) : flagVec π s r ≠ fun _ => none := by
  intro h
  have h0 := congrFun h (π r)
  rw [flagVec_apply, Equiv.symm_apply_apply] at h0
  simp at h0

/-- Flag vertices are nested along the chain: `a ≤ b → flagVec π s a ≼ flagVec π s b`. -/
theorem flagVec_mono {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (s : Fin (m + 1) → Bool)
    {a b : Fin (m + 1)} (hab : a ≤ b) :
    ∀ i, flagVec π s a i ≠ none → flagVec π s a i = flagVec π s b i := by
  intro i hi
  simp only [flagVec_apply] at hi ⊢
  by_cases h1 : (π.symm i).val ≤ a.val
  · have h2 : (π.symm i).val ≤ b.val := le_trans h1 hab
    simp only [h1, h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte, ne_eq, not_true_eq_false] at hi

theorem flagVecBits_eq_encodeSignVec {n : ℕ} (v : TuckerVertex n) {r : ℕ} (hr : r < v.m + 1) :
    flagVecBits n (v.m + 1) r (psOfPerm n v.perm) (sgsOfSgn n v.sgn) =
      encodeSignVec n (embedVec n (v.m + 1) (flagVec v.perm v.sgn ⟨r, hr⟩)) := by
  rw [flagVecBits, encodeSignVec_eq]
  refine List.flatMap_congr fun c hc => ?_
  rw [List.mem_range] at hc
  simp only [hc, ↓reduceDIte, embedVec]
  by_cases hck : c < v.m + 1
  · simp only [hck, ↓reduceDIte, decide_true, Bool.true_and, flagVec_apply]
    have hany_iff : ((List.range (r + 1)).any fun q =>
        decide ((psOfPerm n v.perm).getD q 0 = c)) = true ↔
        (v.perm.symm ⟨c, hck⟩).val ≤ r := by
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨q, hqr, hq⟩
        have hqn : q < n := lt_of_lt_of_le (by omega) v.hm
        have hqk : q < v.m + 1 := by omega
        rw [getD_psOfPerm] at hq
        simp only [hqn, hqk, ↓reduceDIte] at hq
        have hpeq : v.perm ⟨q, hqk⟩ = ⟨c, hck⟩ := Fin.ext hq
        have hsymm : v.perm.symm ⟨c, hck⟩ = ⟨q, hqk⟩ :=
          v.perm.injective (by simp [hpeq])
        rw [hsymm]
        exact Nat.le_of_lt_succ hqr
      · intro hle
        refine ⟨(v.perm.symm ⟨c, hck⟩).val, Nat.lt_succ_of_le hle, ?_⟩
        have hqn : (v.perm.symm ⟨c, hck⟩).val < n :=
          lt_of_lt_of_le (v.perm.symm ⟨c, hck⟩).isLt v.hm
        rw [getD_psOfPerm]
        simp only [hqn, (v.perm.symm ⟨c, hck⟩).isLt, ↓reduceDIte, Fin.eta,
          Equiv.apply_symm_apply]
    by_cases hle : (v.perm.symm ⟨c, hck⟩).val ≤ r
    · have hany : ((List.range (r + 1)).any fun q =>
          decide ((psOfPerm n v.perm).getD q 0 = c)) = true := hany_iff.2 hle
      simp only [hany, ↓reduceIte, hle, getD_sgsOfSgn, hc, hck, ↓reduceDIte]
    · have hany : ((List.range (r + 1)).any fun q =>
          decide ((psOfPerm n v.perm).getD q 0 = c)) = false := by
        cases h : ((List.range (r + 1)).any fun q =>
          decide ((psOfPerm n v.perm).getD q 0 = c))
        · rfl
        · exact absurd (hany_iff.1 h) hle
      simp only [hany, Bool.false_eq_true, ↓reduceIte, hle]
  · simp [hck]

section SemanticBridge

variable (inst : OctahedralTuckerInstance)

/-- Label of the `r`-th flag vertex of a `TuckerVertex (inst.dim + 2)`. -/
@[expose] def vertexFlagLam (v : TuckerVertex (inst.dim + 2)) (r : Fin (v.m + 1)) : ℤ :=
  inst.label (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn r))

theorem vertexFlagLam_ne_zero (v : TuckerVertex (inst.dim + 2)) (r : Fin (v.m + 1)) :
    vertexFlagLam inst v r ≠ 0 :=
  inst.label_ne_zero _

theorem flagMags_getD (v : TuckerVertex (inst.dim + 2)) (r : ℕ) :
    (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn)).getD r 0 =
      if hr : r < v.m + 1 then (vertexFlagLam inst v ⟨r, hr⟩).natAbs else 0 := by
  by_cases hr : r < v.m + 1
  · simp only [flagMags, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr, Option.map_some, Option.getD_some, hr, ↓reduceDIte]
    rw [flagVecBits_eq_encodeSignVec v hr]
    simp only [vertexFlagLam, OctahedralTuckerInstance.label_eq]
    split_ifs <;> simp
  · have hlen : (flagMags inst (inst.dim + 2) (v.m + 1)
        (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)).length ≤ r := by
      simp only [flagMags, List.length_map, List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    simp only [hr, ↓reduceDIte]

theorem flagLabSigns_getD (v : TuckerVertex (inst.dim + 2)) (r : ℕ) :
    (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn)).getD r false =
      if hr : r < v.m + 1 then decide (0 < vertexFlagLam inst v ⟨r, hr⟩) else false := by
  by_cases hr : r < v.m + 1
  · simp only [flagLabSigns, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr, Option.map_some, Option.getD_some, hr, ↓reduceDIte]
    rw [flagVecBits_eq_encodeSignVec v hr]
    have hm := labelMagUnary_pos inst (encodeSignVec (inst.dim + 2)
      (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn ⟨r, hr⟩)))
    simp only [vertexFlagLam, OctahedralTuckerInstance.label_eq]
    by_cases hls : labelSignBits inst (encodeSignVec (inst.dim + 2)
        (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn ⟨r, hr⟩))) = true <;>
      simp [hls, hm]
  · have hlen : (flagLabSigns inst (inst.dim + 2) (v.m + 1)
        (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)).length ≤ r := by
      simp only [flagLabSigns, List.length_map, List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    simp only [hr, ↓reduceDIte]

theorem list_filter_range_length_eq_finset_card {n : ℕ} (p : ℕ → Bool)
    (q : Fin n → Prop) [DecidablePred q] (hpq : ∀ i : Fin n, p i.val = true ↔ q i) :
    ((List.range n).filter p).length = (Finset.univ.filter q).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  refine Finset.card_bij
    (fun j hj => ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact hj.1⟩)
    (fun j hj => by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpq ⟨j, hj.1⟩).1 hj.2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => ⟨i.val, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, i.isLt, true_and]
      exact (hpq i).2 (Finset.mem_filter.1 hi).2, rfl⟩)

private lemma altSkipRank_eq_card_succAbove
    (v : TuckerVertex (inst.dim + 2)) (skip : Fin (v.m + 1)) (q : Fin v.m) :
    altSkipRank (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        skip.val (skip.succAbove q).val =
      (Finset.univ.filter fun q' : Fin v.m =>
        (vertexFlagLam inst v (skip.succAbove q')).natAbs <
          (vertexFlagLam inst v (skip.succAbove q)).natAbs).card := by
  rw [altSkipRank, list_filter_range_length_eq_finset_card (q := fun j : Fin (v.m + 1) =>
      j ≠ skip ∧ (vertexFlagLam inst v j).natAbs <
        (vertexFlagLam inst v (skip.succAbove q)).natAbs)]
  · refine (Finset.card_bij (fun q' _ => skip.succAbove q') ?_ ?_ ?_).symm
    · intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      exact ⟨Fin.succAbove_ne skip q', hq'⟩
    · intro _ _ _ _ h
      exact Fin.succAbove_right_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hj.1
      exact ⟨q', Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
  · intro j
    simp only [Bool.and_eq_true, decide_eq_true_eq, flagMags_getD, j.isLt,
      (skip.succAbove q).isLt, ↓reduceDIte, Fin.eta, Fin.ne_iff_vne]

private lemma altSkipRank_eq_card_full (v : TuckerVertex (inst.dim + 2)) (i : Fin (v.m + 1)) :
    altSkipRank (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (v.m + 1) i.val =
      (Finset.univ.filter fun j : Fin (v.m + 1) =>
        (vertexFlagLam inst v j).natAbs < (vertexFlagLam inst v i).natAbs).card := by
  rw [altSkipRank]
  refine list_filter_range_length_eq_finset_card _ _ fun j => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, flagMags_getD, j.isLt, i.isLt,
    ↓reduceDIte, Fin.eta]
  exact and_iff_right (Nat.ne_of_lt j.isLt)

private lemma isAltSkipping_eq_true_iff {startPos : Bool} {k skip : ℕ}
    {mags : List ℕ} {sgns : List Bool} :
    isAltSkipping startPos k mags sgns skip = true ↔
      ∀ i < k, i ≠ skip →
        0 < mags.getD i 0 ∧
        (∀ j < k, j ≠ skip → j ≠ i → mags.getD i 0 ≠ mags.getD j 0) ∧
        sgns.getD i false = altSign startPos (altSkipRank k mags skip i) := by
  simp only [isAltSkipping, List.all_eq_true, List.mem_range]
  constructor
  · intro hall i hi hiskip
    have h1 := hall i hi
    have hbeq : (i == skip) = false := beq_false_of_ne hiskip
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h1
    obtain ⟨⟨hpos, hdist⟩, hsgn⟩ := h1
    refine ⟨hpos, fun j hj hjskip hji => ?_, hsgn⟩
    have h2 := List.all_eq_true.1 hdist j (List.mem_range.2 hj)
    have hor : (j == skip || j == i) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨hjskip, hji⟩
    simpa only [hor, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using h2
  · intro h i hi
    split_ifs with hiskip
    · rfl
    · have hne : i ≠ skip := fun heq => hiskip (beq_iff_eq.2 heq)
      obtain ⟨hpos, hdist, hsgn⟩ := h i hi hne
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨hpos, fun j hj => ?_⟩, hsgn⟩
      split_ifs with hji
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hji
        exact decide_eq_true (hdist j hj hji.1 hji.2)

theorem isAltSkipping_iff_succAbove
    (v : TuckerVertex (inst.dim + 2)) (skip : Fin (v.m + 1)) :
    isAltSkipping true (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        skip.val = true ↔
      IsAltSeq true (vertexFlagLam inst v ∘ skip.succAbove) := by
  have hzero : ∀ q : Fin v.m, vertexFlagLam inst v (skip.succAbove q) ≠ 0 :=
    fun _ => vertexFlagLam_ne_zero inst v _
  rw [isAltSkipping_eq_true_iff]
  change _ ↔ IsAltSeq true fun q => vertexFlagLam inst v (skip.succAbove q)
  rw [isAltSeq_iff_rank true hzero]
  constructor
  · intro hall
    refine ⟨fun q₁ q₂ hne => ?_, fun q => ?_⟩
    · obtain ⟨_, h1, _⟩ := hall (skip.succAbove q₁).val (skip.succAbove q₁).isLt
        (Fin.val_ne_of_ne (Fin.succAbove_ne skip q₁))
      have h2 := h1 (skip.succAbove q₂).val (skip.succAbove q₂).isLt
        (Fin.val_ne_of_ne (Fin.succAbove_ne skip q₂))
        (fun h => hne (Fin.succAbove_right_injective (Fin.ext h.symm)))
      simpa only [flagMags_getD, (skip.succAbove q₁).isLt, (skip.succAbove q₂).isLt,
        ↓reduceDIte] using h2
    · obtain ⟨_, _, hrank⟩ := hall (skip.succAbove q).val (skip.succAbove q).isLt
        (Fin.val_ne_of_ne (Fin.succAbove_ne skip q))
      rw [flagLabSigns_getD, altSkipRank_eq_card_succAbove] at hrank
      simpa only [(skip.succAbove q).isLt, ↓reduceDIte] using hrank
  · rintro ⟨hinj, hrank⟩ i hi hiskip
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq
      (show (⟨i, hi⟩ : Fin (v.m + 1)) ≠ skip from fun h => hiskip (congrArg Fin.val h))
    have hi_eq : i = (skip.succAbove q).val := (congrArg Fin.val hq).symm
    refine ⟨?_, fun j hj hjskip hji => ?_, ?_⟩
    · simp only [flagMags_getD, hi, ↓reduceDIte]
      exact Int.natAbs_pos.2 (vertexFlagLam_ne_zero _ _ _)
    · obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq
        (show (⟨j, hj⟩ : Fin (v.m + 1)) ≠ skip from fun h => hjskip (congrArg Fin.val h))
      have hqq : q ≠ q' := fun h => hji (by
        have h1 := congrArg Fin.val hq
        have h2 := congrArg Fin.val hq'
        rw [h] at h1
        exact h2.symm.trans h1)
      simp only [flagMags_getD, hi, hj, ↓reduceDIte]
      have hne := hinj q q' hqq
      rwa [hq, hq'] at hne
    · rw [hi_eq, flagLabSigns_getD, altSkipRank_eq_card_succAbove]
      simp only [(skip.succAbove q).isLt, ↓reduceDIte, Fin.eta]
      exact hrank q

theorem isAltSkipping_iff_full (v : TuckerVertex (inst.dim + 2)) (startPos : Bool) :
    isAltSkipping startPos (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (v.m + 1) = true ↔
      IsAltSeq startPos (vertexFlagLam inst v) := by
  rw [isAltSkipping_eq_true_iff, isAltSeq_iff_rank startPos (vertexFlagLam_ne_zero inst v)]
  constructor
  · intro hall
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · obtain ⟨_, h1, _⟩ := hall i.val i.isLt (Nat.ne_of_lt i.isLt)
      have h2 := h1 j.val j.isLt (Nat.ne_of_lt j.isLt) (fun h => hij (Fin.ext h.symm))
      simpa only [flagMags_getD, i.isLt, j.isLt, ↓reduceDIte] using h2
    · obtain ⟨_, _, hrank⟩ := hall i.val i.isLt (Nat.ne_of_lt i.isLt)
      rw [flagLabSigns_getD, altSkipRank_eq_card_full] at hrank
      simpa only [i.isLt, ↓reduceDIte] using hrank
  · rintro ⟨hinj, hrank⟩ i hi _
    refine ⟨?_, fun j hj _ hji => ?_, ?_⟩
    · simp only [flagMags_getD, hi, ↓reduceDIte]
      exact Int.natAbs_pos.2 (vertexFlagLam_ne_zero _ _ _)
    · simp only [flagMags_getD, hi, hj, ↓reduceDIte]
      exact hinj ⟨i, hi⟩ ⟨j, hj⟩ fun h => hji (congrArg Fin.val h).symm
    · simp only [flagLabSigns_getD, hi, ↓reduceDIte]
      have hrank_i := hrank ⟨i, hi⟩
      rwa [← altSkipRank_eq_card_full inst v ⟨i, hi⟩] at hrank_i

end SemanticBridge

end Cslib.Complexity.OctahedralTucker
