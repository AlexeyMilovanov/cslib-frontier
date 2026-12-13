/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Tactic.PMFSwap

/-!
# Finite random XOFs shared by the ML-DSA algorithms and quantum queries

A coherent address encodes the SHAKE variant, a delimiter and the input bits. A random
table supplies independent bytes on the encoded words and a fixed background supplies the
remaining inputs and suffixes. The byte-table factorization is used for both the SHAKE128
public matrix and the SHAKE256 signing masks.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability ExtendableOutput

namespace Xofs

/-- Encode a raw word of at most `a` bits in the coherent address register. The first bit
selects SHAKE256 when set and SHAKE128 otherwise. Leading zero padding and a one-bit delimiter
preserve the input length, including empty inputs and inputs starting with zero. -/
@[expose] def queryAddress (a : ℕ) (strength : Bool) (x : List Bool) (_ : x.length ≤ a) :
    BitString (a + 2) :=
  Fin.cons strength (BitString.ofList (a + 1) (List.replicate (a - x.length) false ++ true :: x))

/-- The leading bit of `queryAddress` selects SHAKE256 (`true`) or SHAKE128 (`false`). -/
@[simp] theorem queryAddress_zero (a : ℕ) (strength : Bool) (x : List Bool) (hx : x.length ≤ a) :
    queryAddress a strength x hx 0 = strength := rfl

/-- Strip leading padding zero bits up to the first `true` delimiter bit. -/
@[expose] def unpad : List Bool → Option (List Bool)
  | [] => none
  | true :: x => some x
  | false :: x => unpad x

/-- Unpadding the empty list fails because no delimiter bit is present. -/
@[simp] theorem unpad_nil : unpad [] = none := rfl

/-- Unpadding stops at the `true` delimiter and returns the trailing raw input bits. -/
@[simp] theorem unpad_cons_true (x : List Bool) : unpad (true :: x) = some x := rfl

/-- Unpadding skips leading `false` padding bits before the delimiter. -/
@[simp] theorem unpad_cons_false (x : List Bool) : unpad (false :: x) = unpad x := rfl

/-- Unpadding an all-`false` list returns `none`. -/
@[simp] theorem unpad_replicate_false : ∀ k : ℕ, unpad (List.replicate k false) = none
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, unpad_cons_false, unpad_replicate_false k]

/-- Decode a measured SHAKE256 address. A missing address, SHAKE128 tag or missing delimiter
has no SHAKE256 input. -/
@[expose] def shake256QueryInput {a : ℕ} (addr : Option (BitString (a + 2))) : Option (List Bool) :=
  addr.bind fun v => if v 0 then unpad (List.ofFn fun i : Fin (a + 1) => v i.succ) else none

/-- Unpadding zero-padded input preceded by a `true` delimiter recovers the raw payload. -/
@[simp] theorem unpad_word (k : ℕ) (x : List Bool) :
    unpad (List.replicate k false ++ true :: x) = some x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, List.cons_append, unpad] using ih

private theorem unpad_queryAddress (a : ℕ) (strength : Bool) (x : List Bool) (hx : x.length ≤ a) :
    unpad (List.ofFn fun i : Fin (a + 1) => queryAddress a strength x hx i.succ) = some x := by
  have len : (List.replicate (a - x.length) false ++ true :: x).length = a + 1 := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    lia
  simp only [queryAddress, Fin.cons_succ, BitString.ofFn_ofList len, unpad_word]

private theorem unpad_length {x : List Bool} : ∀ w : List Bool,
    unpad w = some x → x.length < w.length
  | [], h => by simp [unpad] at h
  | true :: _, h => Option.some.inj h ▸ Nat.lt_succ_self _
  | false :: w, h => (unpad_length w h).trans (Nat.lt_succ_self _)

private theorem unpad_ofFn_length_le {a : ℕ} {v : BitString (a + 2)} {x : List Bool}
    (h : unpad (List.ofFn fun i : Fin (a + 1) => v i.succ) = some x) : x.length ≤ a := by
  have hlt := unpad_length _ h
  rw [List.length_ofFn] at hlt
  exact Nat.lt_succ_iff.mp hlt

/-- Decoding a missing address yields `none`. -/
@[simp] theorem shake256QueryInput_none {a : ℕ} :
    shake256QueryInput (a := a) none = none := by
  rfl

/-- Decoding an address whose delimiter is missing yields `none`. -/
theorem shake256QueryInput_of_unpad_none {a : ℕ} (v : BitString (a + 2))
    (h : unpad (List.ofFn fun i : Fin (a + 1) => v i.succ) = none) :
    shake256QueryInput (some v) = none := by
  simp only [shake256QueryInput, Option.bind_some, h]
  cases v 0 <;> rfl

/-- Decoding the all-zero coherent address yields `none`. -/
@[simp] theorem shake256QueryInput_zero {a : ℕ} :
    shake256QueryInput (a := a) (some 0) = none :=
  rfl

/-- Decoding a well-formed coherent query address recovers its raw bit string for SHAKE256
and returns `none` for SHAKE128. -/
theorem shake256QueryInput_queryAddress (a : ℕ) (strength : Bool) (x : List Bool)
    (hx : x.length ≤ a) :
    shake256QueryInput (some (queryAddress a strength x hx)) =
      if strength then some x else none := by
  simp only [shake256QueryInput, Option.bind_some, unpad_queryAddress]
  simp only [queryAddress, Fin.cons_zero]

/-- The XOR oracle's output bits in FIPS 202 least-significant-bit-first order.
An address without a delimiter has the all-zero response. -/
@[expose] def queryTable (H : Xofs) (a bytes : ℕ)
    (address : BitString (a + 2)) : BitString (8 * bytes) :=
  match unpad (List.ofFn (fun i : Fin (a + 1) => address i.succ)) with
  | none => 0
  | some x => BitString.ofList (8 * bytes)
      (Keccak.bytesToBitsLE ((if address 0 then H.h256 else H.h128).read x bytes))

/-- A malformed coherent address with no delimiter yields the all-zero XOR response. -/
theorem queryTable_of_unpad_none (H : Xofs) (a bytes : ℕ) (address : BitString (a + 2))
    (h : unpad (List.ofFn fun i : Fin (a + 1) => address i.succ) = none) :
    H.queryTable a bytes address = 0 := by
  simp only [queryTable, h]

/-- Querying the all-zero coherent address yields the all-zero XOR response. -/
@[simp] theorem queryTable_zero (H : Xofs) (a bytes : ℕ) :
    H.queryTable a bytes 0 = 0 :=
  H.queryTable_of_unpad_none a bytes 0
    (by
      rw [show (List.ofFn fun i : Fin (a + 1) => (0 : BitString (a + 2)) i.succ) =
          List.replicate (a + 1) false from List.ofFn_const (a + 1) false, unpad_replicate_false])

/-- Two XOF pairs that agree on every raw input up to `a` bits for `bytes` output bytes
induce the same coherent XOR query table. -/
theorem queryTable_congr {H G : Xofs} {a bytes : ℕ}
    (h128 : ∀ x, x.length ≤ a → H.h128.read x bytes = G.h128.read x bytes)
    (h256 : ∀ x, x.length ≤ a → H.h256.read x bytes = G.h256.read x bytes) :
    H.queryTable a bytes = G.queryTable a bytes := by
  funext q
  unfold queryTable
  cases hx : unpad (List.ofFn (fun i : Fin (a + 1) => q i.succ)) with
  | none => rfl
  | some x =>
    have hlen := unpad_ofFn_length_le hx
    cases q 0 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, h128 x hlen]
    | true => simp only [↓reduceIte, h256 x hlen]

/-- When SHAKE128 streams agree up to `a` bits at output length `b`, unequal coherent responses
identify a decoded SHAKE256 address whose two raw byte reads differ. -/
theorem shake256QueryInput_of_queryTable_ne {a b : ℕ} {H G : Xofs}
    (h128 : ∀ x, x.length ≤ a → H.h128.read x b = G.h128.read x b)
    {addr : Option (BitString (a + 2))}
    (hit : addr.any (fun v => decide (H.queryTable a b v ≠ G.queryTable a b v)) = true) :
    ∃ raw, shake256QueryInput addr = some raw ∧ H.h256.read raw b ≠ G.h256.read raw b := by
  obtain _ | v := addr
  · contradiction
  change decide (_ ≠ _) = true at hit
  replace hit := of_decide_eq_true hit
  simp only [queryTable] at hit
  cases h : unpad (List.ofFn fun i : Fin (a + 1) => v i.succ) with
  | none => exact (hit (by rw [h])).elim
  | some raw =>
    have hlen := unpad_ofFn_length_le h
    rw [h] at hit
    cases tag : v 0 with
    | false => exact (hit (by simp only [tag, Bool.false_eq_true, ↓reduceIte, h128 raw hlen])).elim
    | true =>
      exact ⟨raw, by simp only [shake256QueryInput, Option.bind_some, tag, ↓reduceIte, h],
        fun eq => hit (by simp only [tag, ↓reduceIte, eq])⟩

/-- A coherent query at each encodable raw word reads the very stream used by FIPS, at
the full device response length. Shorter reads use its prefix. -/
theorem queryTable_queryAddress (H : Xofs) (a bytes : ℕ) (strength : Bool) (x : List Bool)
    (hx : x.length ≤ a) :
    List.ofFn (H.queryTable a bytes (queryAddress a strength x hx)) =
      Keccak.bytesToBitsLE ((if strength then H.h256 else H.h128).read x bytes) := by
  simp only [queryTable, unpad_queryAddress]
  simp only [queryAddress, Fin.cons_zero]
  apply BitString.ofFn_ofList
  let stream := if strength then H.h256 else H.h128
  change (Keccak.bytesToBitsLE (stream.read x bytes)).length = 8 * bytes
  rw [Keccak.length_bytesToBitsLE, stream.length_read]

/-- Sample one finite prefix table for both raw XOFs before the execution. Each raw input of
at most `a` bits receives `bytes` independent uniform bytes for each SHAKE variant. The
background supplies longer inputs and bytes beyond these prefixes. -/
@[expose] noncomputable def uniformPrefixes (background : Xofs) (a bytes : ℕ) : PMF Xofs :=
  (PMF.uniformOfFintype (BitString (a + 2) → FixedBytes bytes)).map fun T =>
    let row (strength : Bool) (x : List Bool) :=
      if h : x.length ≤ a then some ((T (queryAddress a strength x h)).toList) else none
    ⟨background.h128.withPrefixes (row false), background.h256.withPrefixes (row true)⟩

@[expose] section

/-- A raw bit-string input of length at most `a`, packaged with its exact length. -/
structure RawWord (a : ℕ) : Type where
  /-- The exact bit length, at most `a`. -/
  len : Fin (a + 1)
  /-- The bit string of length `len`. -/
  bits : BitString len.val

instance RawWord.instDecidableEq {a : ℕ} : DecidableEq (RawWord a)
  | ⟨n₁, x₁⟩, ⟨n₂, x₂⟩ =>
    match decEq n₁ n₂ with
    | isFalse hn => isFalse fun h => hn (congrArg RawWord.len h)
    | isTrue hn =>
      match n₂, hn, x₂ with
      | _, rfl, x₂ =>
        decidable_of_iff (x₁ = x₂)
          ⟨fun hx => hx ▸ rfl, fun h => eq_of_heq (RawWord.mk.inj h).2⟩

instance RawWord.instFintype {a : ℕ} : Fintype (RawWord a) :=
  Fintype.ofEquiv ((n : Fin (a + 1)) × BitString n.val)
    { toFun := fun ⟨n, x⟩ => { len := n, bits := x }
      invFun := fun w => ⟨w.len, w.bits⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

end

/-- Package a raw bit list of length at most `a` as a `RawWord a`. -/
@[expose] def rawWord {a : ℕ} (x : List Bool) (h : x.length ≤ a) : RawWord a :=
  { len := ⟨x.length, by lia⟩, bits := BitString.ofList x.length x }

/-- A finite prefix byte table assigning `b` bytes to every raw bit string of length at most `a`. -/
abbrev PrefixTable (a b : ℕ) := RawWord a × Fin b → Byte

/-- Install a finite prefix byte table on top of a background extendable-output stream. -/
@[expose] def installPrefixTable {a b : ℕ} (base : ExtendableOutput) (t : PrefixTable a b) :
    ExtendableOutput :=
  base.withPrefixes fun x => if h : x.length ≤ a then
    some (List.ofFn (fun i => t (rawWord x h, i))) else none

/-- Packaging raw bit lists as `RawWord a` values is injective. -/
theorem rawWord_inj {a : ℕ} {x y : List Bool} {hx : x.length ≤ a} {hy : y.length ≤ a}
    (h : rawWord x hx = rawWord y hy) : x = y := by
  simpa only [rawWord, BitString.ofFn_ofList rfl] using
    congrArg (fun w : RawWord a => List.ofFn w.bits) h

end Xofs

private def rows (a b : ℕ) :
    (Xofs.PrefixTable a b × Xofs.PrefixTable a b) ≃ (Bool × Xofs.RawWord a → FixedBytes b) where
  toFun t w i := if w.1 then t.1 (w.2, i) else t.2 (w.2, i)
  invFun f := (fun p => f (true, p.1) p.2, fun p => f (false, p.1) p.2)
  left_inv _ := rfl
  right_inv f := by funext ⟨tag, w⟩; cases tag <;> rfl

private def addressOf (a : ℕ) (w : Bool × Xofs.RawWord a) : BitString (a + 2) :=
  Xofs.queryAddress a w.1 (List.ofFn w.2.bits) (by
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ w.2.len.isLt)

private theorem addressOf_word {a : ℕ} (tag : Bool) (x : List Bool) (hx : x.length ≤ a) :
    addressOf a (tag, Xofs.rawWord x hx) = Xofs.queryAddress a tag x hx := by
  unfold addressOf Xofs.queryAddress Xofs.rawWord
  simp only [BitString.ofFn_ofList rfl]

private theorem addressOf_injective (a : ℕ) : Function.Injective (addressOf a) := by
  rintro ⟨t, ⟨⟨n, hn⟩, x⟩⟩ ⟨u, ⟨⟨m, hm⟩, y⟩⟩ h
  have ht : t = u := congrFun h 0
  subst u
  let decode (v : BitString (a + 2)) := Xofs.unpad (List.ofFn fun i : Fin (a + 1) => v i.succ)
  have dec (w : Xofs.RawWord a) : decode (addressOf a (t, w)) = some (List.ofFn w.bits) := by
    unfold addressOf decode
    exact Xofs.unpad_queryAddress a t (List.ofFn w.bits) (by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ w.len.isLt)
  have he := congrArg decode h
  rw [dec, dec] at he
  have words : List.ofFn x = List.ofFn y := Option.some.inj he
  have sizes : n = m := by simpa only [List.length_ofFn] using congrArg List.length words
  subst m
  obtain rfl := List.ofFn_inj.mp words
  rfl

/-- The literal table used by the coherent device restricts to independent byte tables on
the valid raw words for SHAKE128 and SHAKE256. Unused delimiter encodings disappear by
restriction along an injection. -/
theorem Xofs.uniformPrefixes_eq_independentTables (base : Xofs) (a b : ℕ) :
    base.uniformPrefixes a b = (PMF.uniformOfFintype (Xofs.PrefixTable a b)).bind fun t₂ =>
      (PMF.uniformOfFintype (Xofs.PrefixTable a b)).map fun t₁ =>
        ⟨Xofs.installPrefixTable base.h128 t₁, Xofs.installPrefixTable base.h256 t₂⟩ := by
  let E : Bool × Xofs.RawWord a ↪ BitString (a + 2) := ⟨addressOf a, addressOf_injective a⟩
  let fromRows (T : Bool × Xofs.RawWord a → FixedBytes b) : Xofs :=
    ⟨Xofs.installPrefixTable base.h128 (fun (w, i) => T (false, w) i),
      Xofs.installPrefixTable base.h256 (fun (w, i) => T (true, w) i)⟩
  have restricted := PMF.uniformOfFintype_pi_map_comp_embedding (α := FixedBytes b) E
  have eq := congrArg (PMF.map fromRows) restricted
  rw [← PMF.uniformOfFintype_map_equiv (rows a b)] at eq
  rw [PMF.map_comp, PMF.map_comp] at eq
  rw [PMF.uniformOfFintype_bind_map]
  refine Eq.trans ?_ eq
  unfold Xofs.uniformPrefixes
  congr 1
  funext T
  simp only [fromRows, Xofs.installPrefixTable, Function.comp_def, E, Function.Embedding.coeFn_mk,
    addressOf_word, FixedBytes.toList]

/-- Reading byte `i` of `x` from an installed finite prefix table returns the table entry when
`x.length ≤ a` and `i < b`, and falls back to `base` otherwise. -/
theorem Xofs.byteAt_installPrefixTable {a b : ℕ} (base : ExtendableOutput)
    (t : Xofs.PrefixTable a b) (x : List Bool) (i : ℕ) :
    byteAt (Xofs.installPrefixTable base t) x i =
      if h : x.length ≤ a ∧ i < b then t (Xofs.rawWord x h.1, ⟨i, h.2⟩) else byteAt base x i := by
  unfold Xofs.installPrefixTable
  rw [byteAt_withPrefixes]
  by_cases hx : x.length ≤ a <;> by_cases hi : i < b <;>
    simp [hx, hi]

/-- Replace the prefix bytes at every `n`-bit SHAKE256 input with the supplied byte list,
retaining longer suffixes, other input lengths and SHAKE128. -/
@[expose] def Xofs.withPrefixLists (H : Xofs) (n : ℕ)
    (R : BitString n → List Byte) : Xofs :=
  { H with h256 := H.h256.withPrefixes fun x =>
      if x.length = n then some (R (BitString.ofList _ x)) else none }

/-- Replace the first `k` bytes at every `n`-bit SHAKE256 input using little-endian register
words, retaining the other bytes and SHAKE128. -/
@[expose] def Xofs.withPrefixRegister (H : Xofs) (n k : ℕ)
    (D : BitString n → BitString (8 * k)) : Xofs :=
  H.withPrefixLists n fun x => ((Keccak.fixedBytesEquivBitsLE k).symm (D x)).toList

/-- Installing `k`-byte rows directly as lists agrees with installing their little-endian
bit-string encodings. -/
theorem Xofs.withPrefixLists_toList (H : Xofs) (n k : ℕ)
    (R : BitString n → FixedBytes k) :
    H.withPrefixLists n (fun x => (R x).toList) =
      H.withPrefixRegister n k (fun x => Keccak.fixedBytesEquivBitsLE k (R x)) := by
  simp only [Xofs.withPrefixRegister, Equiv.symm_apply_apply]

/-- Read the first `k` SHAKE256 bytes on every `n`-bit input as little-endian bit strings. -/
@[expose] def Xofs.readPrefixRegister (H : Xofs) (n k : ℕ) (x : BitString n) :
    BitString (8 * k) :=
  Keccak.fixedBytesEquivBitsLE _ (fun j => H.h256.byteAt (List.ofFn x) j)

/-- Reading all `k`-byte prefixes at `n`-bit inputs from the current streams and reinstalling
them preserves every raw query, including SHAKE256 output beyond the prefix. -/
theorem Xofs.withPrefixRegister_readPrefixRegister (H : Xofs) (n k : ℕ) :
    H.withPrefixRegister n k (H.readPrefixRegister n k) = H := by
  cases H with
  | mk h128 h256 =>
    unfold Xofs.withPrefixRegister Xofs.withPrefixLists
    congr 1
    apply ExtendableOutput.ext_byteAt
    intro x i
    by_cases len : x.length = n
    · by_cases small : i < k <;>
        simp [Xofs.readPrefixRegister, ExtendableOutput.byteAt_withPrefixes, len,
          FixedBytes.toList, small, BitString.ofFn_ofList len]
    · simp [ExtendableOutput.byteAt_withPrefixes, len]

private def prefixCells {a b : ℕ} (n k : ℕ) (ha : n ≤ a)
    (hb : k ≤ b) : BitString n × Fin k ↪
      Xofs.RawWord a × Fin b :=
  (show BitString n ↪ Xofs.RawWord a from
    ⟨fun x => Xofs.rawWord (List.ofFn x) (List.length_ofFn.le.trans ha), fun _ _ h =>
      List.ofFn_inj.mp (Xofs.rawWord_inj h)⟩).prodMap (Fin.castLEEmb hb)

private abbrev flatten (n k : ℕ) :=
  ((Equiv.refl (BitString n)).arrowCongr
    (Keccak.fixedBytesEquivBitsLE k).symm).trans (Equiv.curry _ _ Byte).symm

private theorem overwrite {a b : ℕ} (n k : ℕ) (ha : n ≤ a)
    (hb : k ≤ b) (H : ExtendableOutput) (t : Xofs.PrefixTable a b)
    (D : BitString n → BitString (8 * k)) :
    (Xofs.installPrefixTable H t).withPrefixes (fun x =>
      if x.length = n then
        some (((Keccak.fixedBytesEquivBitsLE _).symm (D (BitString.ofList _ x))).toList)
      else none) =
      Xofs.installPrefixTable H (Function.extend (prefixCells n k ha hb) (flatten n k D) t) := by
  apply ExtendableOutput.ext_byteAt
  intro x j
  rw [ExtendableOutput.byteAt_withPrefixes, Xofs.byteAt_installPrefixTable,
    Xofs.byteAt_installPrefixTable]
  by_cases hx : x.length = n ∧ j < k
  · obtain ⟨len, small⟩ := hx
    let v := BitString.ofList n x
    let p := (v, (⟨j, small⟩ : Fin k))
    have atCell : prefixCells n k ha hb p =
        (Xofs.rawWord x (len.le.trans ha), ⟨j, small.trans_le hb⟩) := by
      refine Prod.ext ?_ rfl
      change Xofs.rawWord (List.ofFn (BitString.ofList n x))
        (List.length_ofFn.le.trans ha) = Xofs.rawWord x (len.le.trans ha)
      simp only [BitString.ofFn_ofList len]
    simp only [len, small, ↓reduceIte, Option.bind_some, FixedBytes.toList, List.getElem?_ofFn,
      ↓reduceDIte, Option.getD_some, ha, small.trans_le hb, and_self]
    rw [← atCell, (prefixCells n k ha hb).injective.extend_apply]
    rfl
  · have miss {fit : x.length ≤ a} {idx : j < b} :
        ¬ ∃ p, prefixCells n k ha hb p = (Xofs.rawWord x fit, ⟨j, idx⟩) := by
      rintro ⟨⟨r, k⟩, h⟩
      have eq : List.ofFn r = x := Xofs.rawWord_inj
        (hx := List.length_ofFn.le.trans ha) (hy := fit) (congrArg Prod.fst h)
      have off : k.val = j := congrArg (fun z => z.2.val) h
      exact hx ⟨eq ▸ List.length_ofFn, off ▸ k.isLt⟩
    have off : ((if x.length = n then
        some (((Keccak.fixedBytesEquivBitsLE _).symm (D (BitString.ofList _ x))).toList)
      else none).bind (fun r => r[j]?)) = none := by
      split_ifs with len
      · have far : ¬ j < k := fun small => hx ⟨len, small⟩
        simp [FixedBytes.toList, far]
      · rfl
    rw [off, Option.getD_none]
    split
    · exact (Function.extend_apply' _ _ _ miss).symm
    · rfl

/-- Independently replacing the first `k` SHAKE256 bytes at every `n`-bit input preserves the
joint law of the replacement register and both full raw XOFs. The finite prefix limits must
cover these inputs and outputs. -/
theorem Xofs.uniformPrefixes_prefixRegister (base : Xofs) (n k : ℕ) {a b : ℕ}
    (ha : n ≤ a) (hb : k ≤ b) :
    ((base.uniformPrefixes a b).bind fun H =>
      (PMF.uniformOfFintype (BitString n → BitString (8 * k))).map
        fun D => (D, H.withPrefixRegister n k D)) =
      (base.uniformPrefixes a b).map fun H => (H.readPrefixRegister n k, H) := by
  let e := prefixCells n k ha hb
  let close (u t : Xofs.PrefixTable a b) :=
    ((fun x => Keccak.fixedBytesEquivBitsLE k (fun i => t (e (x, i)))),
      (⟨Xofs.installPrefixTable base.h128 u, Xofs.installPrefixTable base.h256 t⟩ : Xofs))
  have read (u t : Xofs.PrefixTable a b) :
      close u t = ((⟨Xofs.installPrefixTable base.h128 u,
        Xofs.installPrefixTable base.h256 t⟩ : Xofs).readPrefixRegister n k,
        ⟨Xofs.installPrefixTable base.h128 u, Xofs.installPrefixTable base.h256 t⟩) :=
    Prod.ext (funext fun x => congrArg (Keccak.fixedBytesEquivBitsLE _) (funext fun i => by
      simp only [Xofs.byteAt_installPrefixTable, List.length_ofFn, ha, i.isLt.trans_le hb,
        and_self, ↓reduceDIte]
      rfl)) rfl
  have restore (u t : Xofs.PrefixTable a b) (D : BitString n → _) :
      close u (Function.extend e (flatten n k D) t) =
        (D, (⟨Xofs.installPrefixTable base.h128 u,
          Xofs.installPrefixTable base.h256 t⟩ : Xofs).withPrefixRegister n k D) := by
    apply Prod.ext
    · funext x
      dsimp only [close]
      simp only [e.injective.extend_apply]
      exact (Keccak.fixedBytesEquivBitsLE _).apply_symm_apply (D x)
    · exact congrArg (Xofs.mk (Xofs.installPrefixTable base.h128 u) ·)
        (overwrite n k ha hb _ _ D).symm
  rw [Xofs.uniformPrefixes_eq_independentTables]
  simp only [pmf_norm]
  have law := PMF.uniformOfFintype_bind_bind_extend (κ := Byte) e
    fun t => (PMF.uniformOfFintype (Xofs.PrefixTable a b)).map fun u => close u t
  rw [← PMF.uniformOfFintype_map_equiv (flatten n k)] at law
  simp only [pmf_norm, restore] at law
  simp only [read] at law
  rw [← law]
  pmf_swap

/-- Decode the raw input wires for a fixed-length SHAKE256 prefix lookup. A malformed
address selects zero, and the native raw response ignores the selected word there. -/
@[expose] def Xofs.prefixLookup (n : ℕ) {a : ℕ} (x : BitString (a + 2)) : BitString n :=
  match Xofs.unpad (List.ofFn fun i : Fin (a + 1) => x i.succ) with
  | none => 0
  | some word => BitString.ofList _ word

/-- A malformed coherent address with no delimiter decodes to zero in `prefixLookup`. -/
theorem Xofs.prefixLookup_of_unpad_none (n : ℕ) {a : ℕ} (x : BitString (a + 2))
    (h : Xofs.unpad (List.ofFn fun i : Fin (a + 1) => x i.succ) = none) :
    Xofs.prefixLookup n x = 0 := by
  simp only [Xofs.prefixLookup, h]

/-- The all-zero coherent address decodes to zero in `prefixLookup`. -/
@[simp] theorem Xofs.prefixLookup_zero (n a : ℕ) :
    Xofs.prefixLookup n (0 : BitString (a + 2)) = 0 :=
  Xofs.prefixLookup_of_unpad_none n 0
    (by
      rw [show (List.ofFn fun i : Fin (a + 1) => (0 : BitString (a + 2)) i.succ) =
          List.replicate (a + 1) false from List.ofFn_const (a + 1) false,
        Xofs.unpad_replicate_false])

/-- Decoding a well-formed `n`-bit coherent query address recovers its `n`-bit payload. -/
@[simp] theorem Xofs.prefixLookup_queryAddress (n a : ℕ) (strength : Bool)
    (x : BitString n) (hx : (List.ofFn x).length ≤ a) :
    Xofs.prefixLookup n (Xofs.queryAddress a strength (List.ofFn x) hx) = x := by
  simp only [Xofs.prefixLookup, Xofs.unpad_queryAddress, BitString.ofList_ofFn]

/-- A native raw query to an installed byte-list prefix table reads at most one entry. The
equality also covers SHAKE128, malformed words and requests extending beyond the installed
prefix. -/
theorem Xofs.queryTable_withPrefixLists (H : Xofs) (n a b : ℕ)
    (R : BitString n → List Byte) :
    (H.withPrefixLists n R).queryTable a b = fun x =>
      (H.withPrefixLists n fun _ => R (Xofs.prefixLookup n x)).queryTable a b x := by
  funext x
  unfold Xofs.queryTable Xofs.prefixLookup
  split
  · rfl
  · rename_i word _
    cases tag : x 0 <;> by_cases h : word.length = n <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Xofs.withPrefixLists,
        ExtendableOutput.withPrefixes]

/-- A native raw query to the installed table reads at most one register value. The equality
also covers SHAKE128, malformed words and requests extending beyond the installed prefix. -/
theorem Xofs.queryTable_withPrefixRegister (H : Xofs) (n k a b : ℕ)
    (D : BitString n → BitString (8 * k)) :
    (H.withPrefixRegister n k D).queryTable a b = fun x =>
      (H.withPrefixRegister n k fun _ => D (Xofs.prefixLookup n x)).queryTable a b x :=
  H.queryTable_withPrefixLists n a b fun x => ((Keccak.fixedBytesEquivBitsLE k).symm (D x)).toList

end Cslib.Crypto.MLDSA.FIPS204
