/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.Selection
public import CslibFrontier.Computability.Circuit.Boolean.Sorting
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Equality
import Mathlib.Tactic.Linarith

/-!
# Records, sorting, and collision-detection circuits

The fixed-power circuit sorts one array of records (`Record`). Stored records carry a checkpoint
state and a payload, queries carry a state of the orbit prefix and its time, and padding fills the
array. Records are sorted by a padding flag followed by their state, so that padding comes last.
Both a checkpoint hit and a repeated state appear as two different records with equal keys, and
sorting makes such a pair adjacent; a linear scan finds one (`Record.detect`). The detected pair
certifies one of the two situations exactly (`Record.detect_sorted_witness`), even when complete
records repeat.

A family of records is available when every bit of every encoded record is (`Record.wireSet`).
Sorting an available array inserts one native Batcher circuit (`bitonicSortCircuit`,
`Record.synthesis_sorted`), whose gate count is at most `18 * d ^ 2 * 2 ^ d * (width n w + 1)`
(`Record.size_sortCircuit_le`). Testing every adjacent pair for a collision and selecting one costs
linearly in the array (`Record.synthesis_detect`).

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.Record`,
  `Cslib.Circuits.Boolean.Iteration.Record.width`,
  `Cslib.Circuits.Boolean.Iteration.Record.key`,
  `Cslib.Circuits.Boolean.Iteration.Record.keyBits`,
  `Cslib.Circuits.Boolean.Iteration.Record.encode`,
  `Cslib.Circuits.Boolean.Iteration.Record.decode`: a complete record, its sort key, and its bit
  encoding.
* `Cslib.Circuits.Boolean.Iteration.Record.query`,
  `Cslib.Circuits.Boolean.Iteration.Record.stored`,
  `Cslib.Circuits.Boolean.Iteration.Record.pad`,
  `Cslib.Circuits.Boolean.Iteration.Record.collision`,
  `Cslib.Circuits.Boolean.Iteration.Record.initial`,
  `Cslib.Circuits.Boolean.Iteration.Record.Valid`,
  `Cslib.Circuits.Boolean.Iteration.Record.Witness`: query, checkpoint, and padding records,
  collision test, initial array, validity predicate, and collision witness.
* `Cslib.Circuits.Boolean.Iteration.Record.pack`,
  `Cslib.Circuits.Boolean.Iteration.Record.sorted`,
  `Cslib.Circuits.Boolean.Iteration.Record.adjacentPair`,
  `Cslib.Circuits.Boolean.Iteration.Record.detect`: array packing, sorting, and adjacent-collision
  scan.
* `Cslib.Circuits.Boolean.Iteration.wires`,
  `Cslib.Circuits.Boolean.Iteration.Record.wireSet`,
  `Cslib.Circuits.Boolean.Iteration.Record.pairEncode`,
  `Cslib.Circuits.Boolean.Iteration.Record.pairWires`,
  `Cslib.Circuits.Boolean.Iteration.Record.recordsWires`: wire families for bit strings, records,
  record pairs, and record arrays.

## Main results

* `Cslib.Circuits.Boolean.Iteration.Record.detect_sorted_witness`: if the orbit prefix reaches a
  checkpoint or repeats, the detected pair is a witness.
* `Cslib.Circuits.Boolean.Iteration.synthesis_bits_eq`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_bits_mux`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_ite`: bit-string equality and multiplexing gate
  bounds.
* `Cslib.Circuits.Boolean.Iteration.Record.size_sortCircuit_le`,
  `Cslib.Circuits.Boolean.Iteration.Record.synthesis_sorted`,
  `Cslib.Circuits.Boolean.Iteration.Record.synthesis_detect`: native sorting and collision-detection
  gate bounds.

## References

* Adapted from lean/Proofs/{Records,Detector,RecordCircuits,Construction}.lean in
  [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
-/

@[expose] public section

/-! ### Records, sorting, and collision witnesses -/

section

namespace Cslib.Circuits.Boolean.Iteration

variable {n w : ℕ}

/-- A complete record carried through the sorting network. -/
@[ext] structure Record (n w : ℕ) where
  /-- Padding records sort after all others and never collide. -/
  padding : Bool
  /-- The state compared by the sort. -/
  state : BitString n
  /-- Whether this is a stored checkpoint rather than a query. -/
  checkpoint : Bool
  /-- The time of a query in the orbit prefix. -/
  index : BitVec w
  /-- The shifted state stored with a checkpoint. -/
  payload : BitString n
  deriving DecidableEq

namespace Record

/-- The number of bits of a record: its key, then its remaining fields. -/
def width (n w : ℕ) : ℕ := (n + 1) + (w + n + 1)

/-- The sort key: the padding flag, then the state. -/
def key (r : Record n w) : Lex (Fin (n + 1) → Bool) := toLex (Fin.cons r.padding r.state)

/-- The key coordinates of an encoded record. -/
def keyBits : Fin (n + 1) → Fin (width n w) := Fin.castAdd (w + n + 1)

/-- The bits of a record: padding flag and state, then checkpoint flag, index and payload. -/
def encode (r : Record n w) : BitString (width n w) :=
  Fin.append (Fin.cons r.padding r.state)
    (Fin.cons r.checkpoint (Fin.append (fun i => r.index.getLsbD i.val) r.payload))

/-- The record with the given bits; inverse to `encode`. -/
def decode (bits : BitString (width n w)) : Record n w where
  padding := bits (Fin.castAdd (w + n + 1) 0)
  state i := bits (Fin.castAdd (w + n + 1) i.succ)
  checkpoint := bits (Fin.natAdd (n + 1) 0)
  index := BitString.equivBitVec fun i => bits (Fin.natAdd (n + 1) (Fin.castAdd n i).succ)
  payload i := bits (Fin.natAdd (n + 1) (Fin.natAdd w i).succ)

/-- Decoding the bit encoding of a record recovers the record. -/
@[simp] theorem decode_encode (r : Record n w) : decode (encode r) = r := by
  ext <;> simp [decode, encode, Fin.cons]

/-- Encoding the decoded record of a bit string recovers the bit string. -/
@[simp] theorem encode_decode (bits : BitString (width n w)) : encode (decode bits) = bits := by
  funext i
  induction i using Fin.addCases with
  | left i => induction i using Fin.cases <;> simp [encode, decode]
  | right i =>
    induction i using Fin.cases with
    | zero => simp [encode, decode]
    | succ i => induction i using Fin.addCases <;> simp [encode, decode]

/-- Record bit encoding `encode` is injective. -/
theorem encode_injective : Function.Injective (encode : Record n w → BitString (width n w)) :=
  Function.LeftInverse.injective decode_encode

/-- The sort key of a decoded record is read from its key coordinates. -/
private theorem key_decode (bits : BitString (width n w)) :
    (decode bits).key = toLex (bits ∘ keyBits) := by
  apply congrArg toLex
  funext i
  induction i using Fin.cases <;> rfl

/-- Two records have equal sort keys iff they have the same padding flag and state. -/
theorem key_eq_iff (a b : Record n w) :
    a.key = b.key ↔ a.padding = b.padding ∧ a.state = b.state :=
  ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩,
    fun ⟨hp, hs⟩ => by simp [key, hp, hs]⟩

/-- A query for the state at time `index` of the orbit prefix. -/
def query (state : BitString n) (index : ℕ) : Record n w :=
  ⟨false, state, false, BitVec.ofNat w index, fun _ => false⟩

/-- A stored checkpoint with its payload. -/
def stored (state payload : BitString n) : Record n w :=
  ⟨false, state, true, 0, payload⟩

/-- A padding record. -/
def pad : Record n w := ⟨true, fun _ => false, false, 0, fun _ => false⟩

/-- Two records collide when neither is padding, their states agree, and they differ. -/
def collision (a b : Record n w) : Bool :=
  !a.padding && !b.padding && decide (a.state = b.state) && decide (a ≠ b)

/-- `collision a b` holds iff neither record is padding, their states are equal, and the records
are distinct. -/
theorem collision_iff (a b : Record n w) :
    collision a b = true ↔ a.padding = false ∧ b.padding = false ∧
      a.state = b.state ∧ a ≠ b := by
  simp [collision, and_assoc]

variable {M R : ℕ}

/-- The initial array: stored checkpoints, then the orbit prefix up to time `K`, then padding.
Checkpoint `h` stores the state `T - K` steps later. -/
def initial (f : BitString n → BitString n) (T K : ℕ) (checkpoints : Fin M → BitString n)
    (x : BitString n) (j : Fin R) : Record n w :=
  if h : j.val < M then stored (checkpoints ⟨j.val, h⟩) (f^[T - K] (checkpoints ⟨j.val, h⟩))
  else if j.val - M ≤ K then query (f^[j.val - M] x) (j.val - M)
  else pad

private theorem initial_stored (f : BitString n → BitString n) (T K : ℕ)
    (checkpoints : Fin M → BitString n) (x : BitString n) (hR : M + (K + 1) ≤ R) (j : Fin M) :
    initial (R := R) (w := w) f T K checkpoints x ⟨j.val, by have := j.isLt; omega⟩ =
      stored (checkpoints j) (f^[T - K] (checkpoints j)) := by
  simp [initial, j.isLt]

private theorem initial_query (f : BitString n → BitString n) (T K : ℕ)
    (checkpoints : Fin M → BitString n) (x : BitString n) (hR : M + (K + 1) ≤ R)
    (j : Fin (K + 1)) :
    initial (R := R) (w := w) f T K checkpoints x ⟨M + j.val, by have := j.isLt; omega⟩ =
      query (f^[j.val] x) j.val := by
  simp [initial, Nat.le_of_lt_succ j.isLt]

/-- A record that is padding, a stored checkpoint, or a query of the orbit prefix. -/
def Valid (f : BitString n → BitString n) (T K : ℕ) (checkpoints : Fin M → BitString n)
    (x : BitString n) (r : Record n w) : Prop :=
  r = pad ∨ (∃ h : Fin M, r = stored (checkpoints h) (f^[T - K] (checkpoints h))) ∨
    ∃ d ≤ K, r = query (f^[d] x) d

private theorem valid_initial (f : BitString n → BitString n) (T K : ℕ)
    (checkpoints : Fin M → BitString n) (x : BitString n) (j : Fin R) :
    Valid f T K checkpoints x (initial (w := w) f T K checkpoints x j) := by
  unfold initial
  split_ifs with _ h2
  exacts [.inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨_, h2, rfl⟩), .inl rfl]

/-- What a collision certifies: the prefix reaches a checkpoint, or it repeats. -/
inductive Witness (f : BitString n → BitString n) (T K : ℕ) (checkpoints : Fin M → BitString n)
    (x : BitString n) : Record n w → Record n w → Prop
  /-- A stored checkpoint followed by the prefix state at time `d` that equals it. -/
  | hitLeft (h : Fin M) (d : ℕ) (hd : d ≤ K) (heq : f^[d] x = checkpoints h) :
      Witness f T K checkpoints x
        (stored (checkpoints h) (f^[T - K] (checkpoints h))) (query (f^[d] x) d)
  /-- The prefix state at time `d` followed by the checkpoint it equals. -/
  | hitRight (h : Fin M) (d : ℕ) (hd : d ≤ K) (heq : f^[d] x = checkpoints h) :
      Witness f T K checkpoints x (query (f^[d] x) d)
        (stored (checkpoints h) (f^[T - K] (checkpoints h)))
  /-- Two different times of the prefix with equal states. -/
  | repeated (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) (hne : i ≠ j) (heq : f^[i] x = f^[j] x) :
      Witness f T K checkpoints x (query (f^[i] x) i) (query (f^[j] x) j)

/-- A collision between valid records is a witness, without requiring unique records. -/
private theorem collision_witness (f : BitString n → BitString n) (T K : ℕ)
    (checkpoints : Fin M → BitString n) (x : BitString n) (a b : Record n w)
    (ha : Valid f T K checkpoints x a) (hb : Valid f T K checkpoints x b)
    (hc : collision a b = true) : Witness f T K checkpoints x a b := by
  obtain ⟨hpa, hpb, hstate, hne⟩ := (collision_iff a b).mp hc
  rcases ha with rfl | ⟨h, rfl⟩ | ⟨i, hi, rfl⟩
  · simp [pad] at hpa
  · rcases hb with rfl | ⟨h', rfl⟩ | ⟨j, hj, rfl⟩
    · simp [pad] at hpb
    · exact (hne ((show checkpoints h = checkpoints h' from hstate) ▸ rfl)).elim
    · exact .hitLeft h j hj hstate.symm
  · rcases hb with rfl | ⟨h', rfl⟩ | ⟨j, hj, rfl⟩
    · simp [pad] at hpb
    · exact .hitRight h' i hi hstate
    · exact .repeated i j hi hj (fun e => hne (e ▸ rfl)) hstate

/-! ### Sorting and detection -/

/-- Records stored in consecutive blocks of bits: the encodings joined by
`BitString.blocksEquiv.symm`. -/
def pack (records : Fin R → Record n w) : BitString (R * width n w) :=
  BitString.blocksEquiv.symm (encode ∘ records)

/-- Extracting the `j`-th block of `pack records` gives `encode (records j)`. -/
@[simp] theorem block_pack (records : Fin R → Record n w) (j : Fin R) :
    BitString.block (pack records) j = encode (records j) :=
  congrFun (BitString.block_blocksEquiv_symm _) j

/-- Sort records by padding flag and state with the native Batcher circuit. -/
def sorted (d : ℕ) (records : Fin (BitonicSort.arity d) → Record n w) :
    Fin (BitonicSort.arity d) → Record n w :=
  fun j => decode (BitString.block
    ((bitonicSortCircuit keyBits d true).eval interpretation (pack records)) j)

private theorem sorted_perm (d : ℕ) (records : Fin (BitonicSort.arity d) → Record n w) :
    (List.ofFn (sorted d records)).Perm (List.ofFn records) := by
  unfold sorted
  simpa only [List.map_ofFn, Function.comp_def, block_pack, decode_encode] using
    (bitonicSortCircuit_perm (keyBits (n := n) (w := w)) d true (pack records)).map decode

private theorem monotone_key_sorted (d : ℕ) (records : Fin (BitonicSort.arity d) → Record n w) :
    Monotone (key ∘ sorted d records) := by
  simpa only [Function.comp_def, sorted, key_decode] using
    monotone_bitonicSortCircuit (keyBits (n := n) (w := w)) d (pack records)

/-- Two adjacent records of an array. -/
def adjacentPair (records : Fin R → Record n w) (j : Fin (R - 1)) : Record n w × Record n w :=
  (records ⟨j.val, by have := j.isLt; omega⟩, records ⟨j.val + 1, by have := j.isLt; omega⟩)

/-- The last colliding adjacent pair, or two padding records if there is none. -/
def detect (records : Fin R → Record n w) : Record n w × Record n w :=
  chooseRecord (fun j => collision (adjacentPair records j).1 (adjacentPair records j).2)
    (adjacentPair records) (pad, pad) (R - 1)

/-- A checkpoint hit or a repeat of the prefix gives two different initial records with equal
keys, the first of which is not padding. -/
private theorem initial_collision (f : BitString n → BitString n) (T K : ℕ)
    (checkpoints : Fin M → BitString n) (x : BitString n) (hR : M + (K + 1) ≤ R) (hK : K < 2 ^ w)
    (hcover : (∃ d ≤ K, ∃ h : Fin M, f^[d] x = checkpoints h) ∨
      ∃ i j, i < j ∧ j ≤ K ∧ f^[i] x = f^[j] x) :
    ∃ a b : Fin R,
      initial (w := w) f T K checkpoints x a ≠ initial (w := w) f T K checkpoints x b ∧
      (initial (w := w) f T K checkpoints x a).key =
        (initial (w := w) f T K checkpoints x b).key ∧
      (initial (w := w) f T K checkpoints x a).padding = false := by
  rcases hcover with ⟨d, hd, h, heq⟩ | ⟨i, j, hij, hj, heq⟩
  · refine ⟨⟨h.val, by have := h.isLt; omega⟩, ⟨M + d, by omega⟩, ?_⟩
    rw [initial_stored f T K checkpoints x hR h,
      initial_query f T K checkpoints x hR ⟨d, by omega⟩]
    exact ⟨fun hb => by simpa [stored, query] using congrArg checkpoint hb,
      by simp [key, stored, query, heq], rfl⟩
  · refine ⟨⟨M + i, by omega⟩, ⟨M + j, by omega⟩, ?_⟩
    rw [initial_query f T K checkpoints x hR ⟨i, by omega⟩,
      initial_query f T K checkpoints x hR ⟨j, by omega⟩]
    refine ⟨fun hb => ?_, by simp [key, query, heq], rfl⟩
    have hidx := congrArg (·.index.toNat) hb
    simp only [query, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((hij.le.trans hj).trans_lt hK),
      Nat.mod_eq_of_lt (hj.trans_lt hK)] at hidx
    omega

/-- Sorting turns such a pair into a flagged adjacent pair. -/
private theorem sorted_has_collision (d : ℕ) (records : Fin (BitonicSort.arity d) → Record n w)
    (hex : ∃ a b, records a ≠ records b ∧ (records a).key = (records b).key ∧
      (records a).padding = false) :
    ∃ j : Fin (BitonicSort.arity d - 1),
      collision (adjacentPair (sorted d records) j).1 (adjacentPair (sorted d records) j).2 =
        true := by
  obtain ⟨a, b, hne, heq, hpad⟩ := hex
  obtain ⟨p, hp, hdiff, hkey, horig⟩ := adjacent_distinct_collision records (sorted d records)
    key (sorted_perm d records) (monotone_key_sorted d records) a b hne heq
  obtain ⟨hpad', hstate⟩ := (key_eq_iff _ _).mp hkey
  have hfirst := ((key_eq_iff _ _).mp horig).1.trans hpad
  exact ⟨⟨p, by omega⟩, (collision_iff _ _).mpr
    ⟨hfirst, hpad'.symm.trans hfirst, hstate, hdiff⟩⟩

/-- If the prefix up to time `K` reaches a checkpoint or repeats, the detected pair of the
sorted initial array is a witness. -/
theorem detect_sorted_witness (f : BitString n → BitString n) (T K d : ℕ)
    (checkpoints : Fin M → BitString n) (x : BitString n)
    (hR : M + (K + 1) ≤ BitonicSort.arity d) (hK : K < 2 ^ w)
    (hcover : (∃ t ≤ K, ∃ h : Fin M, f^[t] x = checkpoints h) ∨
      ∃ i j, i < j ∧ j ≤ K ∧ f^[i] x = f^[j] x) :
    let pair := detect (sorted d (initial (w := w) f T K checkpoints x))
    Witness f T K checkpoints x pair.1 pair.2 := by
  let records := initial (R := BitonicSort.arity d) (w := w) f T K checkpoints x
  obtain ⟨j, hj⟩ := sorted_has_collision d records
    (initial_collision f T K checkpoints x hR hK hcover)
  obtain ⟨j, _, hj, hchosen⟩ := chooseRecord_spec
    (fun j => (adjacentPair (sorted d records) j).1.collision (adjacentPair (sorted d records) j).2)
    (adjacentPair (sorted d records)) (pad, pad) (BitonicSort.arity d - 1) ⟨j, j.isLt, hj⟩
  have hvalid (i) : Valid f T K checkpoints x (sorted d records i) :=
    let ⟨s, hs⟩ := ((sorted_perm d records).exists_ofFn_iff (· = sorted d records i)).mp ⟨i, rfl⟩
    hs ▸ valid_initial f T K checkpoints x s
  change Witness f T K checkpoints x (detect (sorted d records)).1 (detect (sorted d records)).2
  change detect (sorted d records) = _ at hchosen
  rw [hchosen]
  exact collision_witness f T K checkpoints x _ _ (hvalid _) (hvalid _) hj

end Record

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Gate counts for sorting and detecting records -/

section

namespace Cslib.Circuits.Boolean.Iteration

variable {n w R : ℕ}

/-- The coordinate functions of a family of bit strings. -/
def wires {m : ℕ} (a : BitString n → BitString m) : Set (BooleanFunction n) :=
  Set.range fun i x => a x i

/-- Equality of two available bit strings, by the native equality formula. -/
theorem synthesis_bits_eq {m : ℕ} (s : Set (BooleanFunction n))
    (a b : BitString n → BitString m) (ha : wires a ⊆ s) (hb : wires b ⊆ s) :
    Synthesis interpretation s {fun x => decide (a x = b x)} (6 * m + 1) := by
  have h := Synthesis.circuit (I := interpretation) (s := s)
    (Formula.equalBits (Fin.castAdd m) (Fin.natAdd m)).toCircuit
    (Fin.append (fun i x => a x i) fun i x => b x i) fun i => by
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using ha ⟨i, rfl⟩
      | right i => simpa only [Fin.append_right] using hb ⟨i, rfl⟩
  refine h.mono Set.Subset.rfl ?_ (by simp)
  rintro _ rfl
  refine ⟨0, funext fun x => Bool.eq_iff_iff.mpr ?_⟩
  have hl : (fun i => Fin.append (fun i x => a x i) (fun i x => b x i) i x) ∘ Fin.castAdd m =
      a x := funext fun i => by simp only [Function.comp_apply, Fin.append_left]
  have hr : (fun i => Fin.append (fun i x => a x i) (fun i x => b x i) i x) ∘ Fin.natAdd m =
      b x := funext fun i => by simp only [Function.comp_apply, Fin.append_right]
  simp only [Formula.eval_toCircuit, Formula.eval_equalBits_iff, decide_eq_true_eq, hl, hr]

/-- Multiplexing two `m`-bit strings by an available Boolean flag costs `4 * m` gates. -/
theorem synthesis_bits_mux {m : ℕ} (s : Set (BooleanFunction n))
    (a b : BitString n → BitString m) (flag : BooleanFunction n)
    (ha : wires a ⊆ s) (hb : wires b ⊆ s) (hf : flag ∈ s) :
    Synthesis interpretation s (wires fun x => if flag x then a x else b x) (4 * m) := by
  have h := Synthesis.family (I := interpretation) (s := s)
    (fun i x => if flag x then a x i else b x i) (fun _ => 4)
    fun i => Synthesis.mux hf (ha ⟨i, rfl⟩) (hb ⟨i, rfl⟩)
  simpa only [wires, ite_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm] using h

/-- Choosing between two constructions by a third adds four gates per output bit. -/
theorem synthesis_ite {m A B F : ℕ} {s : Set (BooleanFunction n)}
    {a b : BitString n → BitString m} {flag : BooleanFunction n}
    (ha : Synthesis interpretation s (wires a) A) (hb : Synthesis interpretation s (wires b) B)
    (hf : Synthesis interpretation s {flag} F) :
    Synthesis interpretation s (wires fun x => if flag x then a x else b x)
      (A + B + F + 4 * m) :=
  ((ha.union hb).union hf).trans (synthesis_bits_mux _ a b flag
    (fun _ h => Or.inr (Or.inl (Or.inl h)))
    (fun _ h => Or.inr (Or.inl (Or.inr h))) (Or.inr (Or.inr rfl)))

namespace Record

/-- The bits of an available family of records. -/
def wireSet (a : BitString n → Record n w) : Set (BooleanFunction n) := wires fun x => encode (a x)

/-- The padding bit of an available record belongs to `s`. -/
theorem padding_mem {s : Set (BooleanFunction n)} {a : BitString n → Record n w}
    (ha : wireSet a ⊆ s) : (fun x => (a x).padding) ∈ s := by
  simpa [encode] using ha ⟨Fin.castAdd (w + n + 1) 0, rfl⟩

/-- Each state bit of an available record belongs to `s`. -/
theorem state_mem {s : Set (BooleanFunction n)} {a : BitString n → Record n w}
    (ha : wireSet a ⊆ s) (i : Fin n) : (fun x => (a x).state i) ∈ s := by
  simpa [encode] using ha ⟨Fin.castAdd (w + n + 1) i.succ, rfl⟩

/-- The checkpoint bit of an available record belongs to `s`. -/
theorem checkpoint_mem {s : Set (BooleanFunction n)} {a : BitString n → Record n w}
    (ha : wireSet a ⊆ s) : (fun x => (a x).checkpoint) ∈ s := by
  simpa [encode] using ha ⟨Fin.natAdd (n + 1) 0, rfl⟩

/-- Each index bit of an available record belongs to `s`. -/
theorem index_mem {s : Set (BooleanFunction n)} {a : BitString n → Record n w}
    (ha : wireSet a ⊆ s) (i : Fin w) : (fun x => (a x).index.getLsbD i.val) ∈ s := by
  simpa [encode] using ha ⟨Fin.natAdd (n + 1) (Fin.castAdd n i).succ, rfl⟩

/-- Each payload bit of an available record belongs to `s`. -/
theorem payload_mem {s : Set (BooleanFunction n)} {a : BitString n → Record n w}
    (ha : wireSet a ⊆ s) (i : Fin n) : (fun x => (a x).payload i) ∈ s := by
  simpa [encode] using ha ⟨Fin.natAdd (n + 1) (Fin.natAdd w i).succ, rfl⟩

private theorem synthesis_collision (s : Set (BooleanFunction n)) (a b : BitString n → Record n w)
    (ha : wireSet a ⊆ s) (hb : wireSet b ⊆ s) :
    Synthesis interpretation s {fun x => collision (a x) (b x)} (20 * (width n w + 1)) := by
  have hs := synthesis_bits_eq s (fun x => (a x).state) (fun x => (b x).state)
    (fun _ ⟨i, h⟩ => h ▸ state_mem ha i) (fun _ ⟨i, h⟩ => h ▸ state_mem hb i)
  have hne : Synthesis interpretation s {fun x => decide (a x ≠ b x)} (6 * width n w + 1 + 1) := by
    simpa only [encode_injective.eq_iff, decide_not] using
      (synthesis_bits_eq s (fun x => encode (a x)) (fun x => encode (b x)) ha hb).not
  exact ((((Synthesis.of_mem (padding_mem ha)).not.and
    (Synthesis.of_mem (padding_mem hb)).not).and hs).and hne).mono
    Set.Subset.rfl Set.Subset.rfl (by simp only [width]; omega)

/-- The bits of a pair of records, the first record first. -/
def pairEncode (pair : Record n w × Record n w) : BitString (width n w + width n w) :=
  Fin.append (encode pair.1) (encode pair.2)

/-- The bits of an available family of pairs of records. -/
def pairWires (p : BitString n → Record n w × Record n w) : Set (BooleanFunction n) :=
  wires fun x => pairEncode (p x)

/-- The wire set of the first record of a pair is contained in `pairWires p`. -/
theorem wireSet_fst_subset (p : BitString n → Record n w × Record n w) :
    wireSet (fun x => (p x).1) ⊆ pairWires p := by
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castAdd (width n w) i, by simp only [pairEncode, Fin.append_left]⟩

/-- The wire set of the second record of a pair is contained in `pairWires p`. -/
theorem wireSet_snd_subset (p : BitString n → Record n w × Record n w) :
    wireSet (fun x => (p x).2) ⊆ pairWires p := by
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.natAdd (width n w) i, by simp only [pairEncode, Fin.append_right]⟩

/-- Testing all adjacent pairs and selecting a colliding one. -/
theorem synthesis_detect (s : Set (BooleanFunction n)) (records : BitString n → Fin R → Record n w)
    (hr : ∀ j, wireSet (fun x => records x j) ⊆ s)
    (hconst : ∀ b : Bool, (fun _ : BitString n => b) ∈ s) :
    Synthesis interpretation s (pairWires fun x => detect (records x))
      (30 * R * (width n w + 1)) := by
  let flags := fun (j : Fin (R - 1)) x =>
    collision (adjacentPair (records x) j).1 (adjacentPair (records x) j).2
  have hf := Synthesis.family (I := interpretation) (s := s) flags
    (fun _ => 20 * (width n w + 1)) fun j => synthesis_collision s _ _ (hr _) (hr _)
  have hs := synthesis_chooseRecord (s ∪ Set.range flags)
    (fun x j => flags j x) (fun x j => pairEncode (adjacentPair (records x) j))
    (fun _ => pairEncode (pad, pad)) (fun j => Or.inr ⟨j, rfl⟩) (fun j bit => ?_)
    fun bit => Or.inl (hconst _)
  · have he : (pairWires fun x => detect (records x)) =
        Set.range fun bit x => chooseRecord (fun j => flags j x)
          (fun j => pairEncode (adjacentPair (records x) j)) (pairEncode (pad, pad))
          (R - 1) bit := by
      unfold pairWires wires detect
      congr 1 with bit x : 2
      exact congrFun (chooseRecord_map pairEncode (fun j => flags j x)
        (adjacentPair (records x)) (pad, pad) (R - 1)) bit
    rw [he]
    apply (hf.trans hs).mono Set.Subset.rfl Set.Subset.rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    nlinarith [Nat.sub_le R 1, Nat.mul_le_mul_right (width n w + 1) (Nat.sub_le R 1)]
  · refine Fin.addCases (fun bit => Or.inl ?_) (fun bit => Or.inl ?_) bit
    · simpa only [pairEncode, Fin.append_left, adjacentPair] using hr _ ⟨bit, rfl⟩
    · simpa only [pairEncode, Fin.append_right, adjacentPair] using hr _ ⟨bit, rfl⟩

/-- The bits of every record of an available array. -/
def recordsWires (records : BitString n → Fin R → Record n w) : Set (BooleanFunction n) :=
  ⋃ j, wireSet fun x => records x j

/-- The wire set of the `j`-th record in an array is contained in `recordsWires records`. -/
theorem wireSet_subset_recordsWires (records : BitString n → Fin R → Record n w) (j : Fin R) :
    wireSet (fun x => records x j) ⊆ recordsWires records :=
  Set.subset_iUnion_of_subset j Set.Subset.rfl

/-- The native sorter has at most `18 * d ^ 2 * 2 ^ d * (width + 1)` gates. -/
theorem size_sortCircuit_le (d : ℕ) :
    (bitonicSortCircuit (keyBits (n := n) (w := w)) d true).size ≤
      18 * d ^ 2 * 2 ^ d * (width n w + 1) := by
  have h := four_mul_size_bitonicSortCircuit (keyBits (n := n) (w := w)) d true
  have hite : (if width n w = 0 then 0 else 6 * (n + 1) + 6 * width n w + 2) ≤
      12 * (width n w + 1) := by
    split_ifs <;> unfold width <;> omega
  have hd : d * (d + 1) ≤ 2 * d ^ 2 := by nlinarith
  have := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ d) hd) hite
  nlinarith

/-- Sorting an available array inserts one native sorting circuit. -/
theorem synthesis_sorted (s : Set (BooleanFunction n)) (d : ℕ)
    (records : BitString n → Fin (BitonicSort.arity d) → Record n w)
    (hr : recordsWires records ⊆ s) :
    Synthesis interpretation s (recordsWires fun x => sorted d (records x))
      (18 * d ^ 2 * 2 ^ d * (width n w + 1)) := by
  refine (Synthesis.circuit (I := interpretation) (s := s)
    (bitonicSortCircuit (keyBits (n := n) (w := w)) d true) (fun bit x => pack (records x) bit)
    fun _ => hr (wireSet_subset_recordsWires records _ ⟨_, rfl⟩)).mono
    Set.Subset.rfl ?_ (size_sortCircuit_le d)
  rintro _ hfn
  obtain ⟨j, bit, rfl⟩ := Set.mem_iUnion.mp hfn
  exact ⟨finProdFinEquiv (j, bit), by simp [sorted, BitString.block]⟩

end Record

end Cslib.Circuits.Boolean.Iteration

end
