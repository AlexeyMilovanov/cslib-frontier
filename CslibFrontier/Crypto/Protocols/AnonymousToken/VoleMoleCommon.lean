/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.SparseCarryAndRange
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Basic

/-!
# Shared Byte, Bit, and `KP800` Bridges for VOLE-ACT and VOLE-IHAT

This module provides shared little-endian byte-to-`ZMod 2` bit conversions, the `100`-byte
`Keccak-p[800, 12]` (`KP800`) lane-packing bijection and permutation wrapper, concrete `KP800`
primitive evaluators, and shared protocol constants used by the concrete `VOLE-ACT` and `VOLE-IHAT`
instantiations (building on [VOLEACT2026], [VOLEIHAT2026], and [VoleMole2026]).

## Scope

* **Exact finite encodings and permutation wrappers.** Builds on
  `Cslib.Crypto.natToFixedBytesLE` / `Cslib.Crypto.fixedBytesToNatLE` and
  `Cslib.BitString.zmodEquivFin` to connect `FixedBytes k` with `Fin (8 * k) → ZMod 2`, and gives
  the exact `FixedBytes 100 ≃ KState (ZMod 2)` lane-packing equivalence matching [NISTFIPS202],
  Section 3.1.2 (`w = 32`).
* **Extensions beyond pinned revisions.** Four-argument `kp800ActTag4OfInput`, `showIndex` in
  `kp800IhatDeriveBytes` / `kp800IhatDerive`, `ihatMaxShows = 65535`, `ihatMaxAnchors = 2 ^ 30`,
  and `proofFreeIssueSystem` are extensions aligned with `vole-mole-rs` beyond the pinned
  [VOLEACT2026] (`8869b725`), [VOLEIHAT2026] (`8869b725`), and [VoleMole2026] (`87af6871`)
  revisions. Concrete UOV signature instantiations, hash-and-sign adapters, and protocol-level
  security reductions are outside this module (tracked under `#7068`).

## Main definitions

* `fixedBytesToBits`: little-endian `ZMod 2` bit view of `FixedBytes k`.
* `fixedBytes100ToKState`, `kStateToFixedBytes100`, `fixedBytes100EquivKState`,
  `keccakP800Bytes`, `keccakP800Perm`: `FixedBytes 100 ≃ KState (ZMod 2)` bijection and
  `Keccak-p[800, 12]` permutation on `100`-byte buffers.
* `kp800ActTag4OfInput`, `kp800IhatComOfInput`, `kp800IhatDeriveBytes`, `kp800IhatDerive`:
  concrete `KP800` primitive evaluators parameterized by an arbitrary permutation `π`.
* `u64Max`, `ihatMaxShows`, `ihatMaxAnchors`, `proofFreeIssueSystem`: shared protocol constants and
  proof-free issuance `PresentationSystem`.

## Main results

* `bitsToNat_fixedBytesToBits`: `bitsToNat` on `fixedBytesToBits` agrees with `fixedBytesToNatLE`.
* `kStateToFixedBytes100_left_inv`, `kStateToFixedBytes100_right_inv`, `keccakP800Bytes_bijective`:
  exact invertibility of the `100`-byte-to-`KState` lane map and bijectivity of `keccakP800Bytes`.

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleMole

open Cslib Cslib.Crypto
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange

/-! ### Little-endian byte-to-bit bridge -/

/-- Read the `8 * k` little-endian bits of a `k`-byte array into `ZMod 2`. -/
@[expose] def fixedBytesToBits {k : ℕ} (b : FixedBytes k) : Fin (8 * k) → ZMod 2 :=
  fun i => BitString.bitVal (ZMod 2) ((b ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8))

/-- `bitsToNat` on `fixedBytesToBits` agrees with `fixedBytesToNatLE`. -/
theorem bitsToNat_fixedBytesToBits {k : ℕ} (b : FixedBytes k) :
    bitsToNat (8 * k) (fixedBytesToBits b) = fixedBytesToNatLE b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 8 * k
  · have hlhs : (bitsToNat (8 * k) (fixedBytesToBits b)).testBit j =
        (b ⟨j / 8, by omega⟩).val.testBit (j % 8) := by
      unfold fixedBytesToBits
      rw [bitsToNat_bitVal]
      exact BitString.testBit_equivFin
        (fun i : Fin (8 * k) => (b ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8)) ⟨j, hj⟩
    have hbyte : (b ⟨j / 8, by omega⟩).val =
        (fixedBytesToNatLE b / 2 ^ (8 * (j / 8))) % 2 ^ 8 := by
      simpa only [natToFixedBytesLE] using
        congrArg (fun x : FixedBytes k => (x ⟨j / 8, by omega⟩).val)
          (natToFixedBytesLE_fixedBytesToNatLE b).symm
    rw [hlhs, hbyte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      decide_eq_true (Nat.mod_lt j (by decide : 0 < 8)), Bool.true_and, Nat.mod_add_div]
  · have hpow : 2 ^ (8 * k) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bitsToNat_lt _ _).trans_le hpow),
      Nat.testBit_lt_two_pow ((fixedBytesToNatLE_lt b).trans_le hpow)]

/-- Decoding the little-endian bits of `natToFixedBytesLE k n` recovers `n` for
`n < 2 ^ (8 * k)`. -/
theorem bitsToNat_fixedBytesToBits_natToFixedBytesLE {k n : ℕ} (hn : n < 2 ^ (8 * k)) :
    bitsToNat (8 * k) (fixedBytesToBits (natToFixedBytesLE k n)) = n :=
  (bitsToNat_fixedBytesToBits _).trans (fixedBytesToNatLE_natToFixedBytesLE hn)

/-! ### `KP800` byte-buffer to `Keccak800Mitm.KState` bridge -/

/-- Map a `100`-byte `KP800` state to a `Keccak800Mitm.KState (ZMod 2)` using FIPS 202
([NISTFIPS202], Section 3.1.2) lane order: lane `(x, y)` is at index `5 * y + x`, and bit `z` is
`stateBit s (32 * (5 * y + x) + z)`. -/
@[expose] def fixedBytes100ToKState (s : FixedBytes 100) : KState (ZMod 2) :=
  fun x y z => BitString.bitVal (ZMod 2) (stateBit s (keccakIdx x y z))

/-- Pack a `KState (ZMod 2)` back into a `100`-byte little-endian `KP800` state. -/
@[expose] def kStateToFixedBytes100 (a : KState (ZMod 2)) : FixedBytes 100 :=
  fun byteIdx =>
    let lane := byteIdx.val / 4
    let sub := byteIdx.val % 4
    BitString.zmodEquivFin 8 fun b =>
      a ⟨lane % 5, by omega⟩ ⟨lane / 5, by omega⟩ ⟨8 * sub + b.val, by omega⟩

/-- `kStateToFixedBytes100` is a left inverse of `fixedBytes100ToKState`. -/
theorem kStateToFixedBytes100_left_inv :
    Function.LeftInverse kStateToFixedBytes100 fixedBytes100ToKState := by
  intro s
  funext byteIdx
  have hfun : (fun b : Fin 8 =>
      fixedBytes100ToKState s ⟨byteIdx.val / 4 % 5, by omega⟩
        ⟨byteIdx.val / 4 / 5, by omega⟩ ⟨8 * (byteIdx.val % 4) + b.val, by omega⟩) =
      (BitString.zmodEquivFin 8).symm (s byteIdx) := by
    funext b
    have hdiv : (⟨(32 * (5 * (byteIdx.val / 4 / 5) + byteIdx.val / 4 % 5) +
        (8 * (byteIdx.val % 4) + b.val)) / 8, by omega⟩ : Fin 100) = byteIdx :=
      Fin.ext (by dsimp only; omega)
    have hmod : (32 * (5 * (byteIdx.val / 4 / 5) + byteIdx.val / 4 % 5) +
        (8 * (byteIdx.val % 4) + b.val)) % 8 = b.val := by omega
    simp only [fixedBytes100ToKState, stateBit, keccakIdx, hdiv, hmod, BitString.zmodEquivFin,
      Equiv.symm_trans_apply, Equiv.piCongrRight_symm_apply, Pi.map_apply,
      BitString.equivFin_symm_apply]
    exact (BitString.bitEquiv_symm_apply _).symm
  exact (congrArg (BitString.zmodEquivFin 8) hfun).trans
    ((BitString.zmodEquivFin 8).apply_symm_apply (s byteIdx))

/-- `kStateToFixedBytes100` is a right inverse of `fixedBytes100ToKState`. -/
theorem kStateToFixedBytes100_right_inv :
    Function.RightInverse kStateToFixedBytes100 fixedBytes100ToKState := by
  intro a
  funext x y z
  dsimp only [fixedBytes100ToKState, stateBit, keccakIdx, kStateToFixedBytes100]
  let idx := 32 * (5 * y.val + x.val) + z.val
  let f : Fin 8 → ZMod 2 := fun b =>
    a ⟨idx / 8 / 4 % 5, by omega⟩ ⟨idx / 8 / 4 / 5, by omega⟩
      ⟨8 * (idx / 8 % 4) + b.val, by omega⟩
  have hbit : ((BitString.zmodEquivFin 8 f : Byte).val).testBit (idx % 8) =
      BitString.bitEquiv (f ⟨idx % 8, by omega⟩) :=
    BitString.testBit_equivFin (fun b => BitString.bitEquiv (f b)) ⟨idx % 8, by omega⟩
  have hx : (⟨idx / 8 / 4 % 5, by omega⟩ : Fin 5) = x := Fin.ext (by dsimp only; omega)
  have hy : (⟨idx / 8 / 4 / 5, by omega⟩ : Fin 5) = y := Fin.ext (by dsimp only; omega)
  have hz : (⟨8 * (idx / 8 % 4) + idx % 8, by omega⟩ : Fin 32) = z :=
    Fin.ext (by dsimp only; omega)
  change BitString.bitVal (ZMod 2) (((BitString.zmodEquivFin 8 f : Byte).val).testBit (idx % 8)) =
    a x y z
  rw [hbit, ← BitString.bitEquiv_symm_apply, RingEquiv.symm_apply_apply]
  simp only [f, hx, hy, hz]

/-- Exact bijection between `100`-byte `KP800` buffers and `Keccak800Mitm.KState (ZMod 2)`. -/
@[expose] def fixedBytes100EquivKState : FixedBytes 100 ≃ KState (ZMod 2) where
  toFun := fixedBytes100ToKState
  invFun := kStateToFixedBytes100
  left_inv := kStateToFixedBytes100_left_inv
  right_inv := kStateToFixedBytes100_right_inv

/-- `12`-round `Keccak-p[800, 12]` forward map on `FixedBytes 100` for round constants `rc`. -/
@[expose] def keccakP800Bytes (rc : Fin 12 → Fin 32 → Bool) (s : FixedBytes 100) : FixedBytes 100 :=
  kStateToFixedBytes100 (keccakP800 rc (fixedBytes100ToKState s))

/-- `keccakP800Bytes rc` is bijective on `100`-byte buffers. -/
theorem keccakP800Bytes_bijective (rc : Fin 12 → Fin 32 → Bool) :
    Function.Bijective (keccakP800Bytes rc) :=
  fixedBytes100EquivKState.symm.bijective.comp
    ((keccakP800_bijective rc).comp fixedBytes100EquivKState.bijective)

/-- `Keccak-p[800, 12]` packaged as an `Equiv.Perm (FixedBytes 100)`. -/
@[expose] noncomputable def keccakP800Perm (rc : Fin 12 → Fin 32 → Bool) :
    Equiv.Perm (FixedBytes 100) :=
  Equiv.ofBijective (keccakP800Bytes rc) (keccakP800Bytes_bijective rc)

/-- Three-segment (`4 + 3 + 5` round) unfolding of `keccakP800Perm`. -/
theorem keccakP800Perm_apply (rc : Fin 12 → Fin 32 → Bool) (s : FixedBytes 100) :
    keccakP800Perm rc s =
      kStateToFixedBytes100
        (forward5 rc (middle3 rc (forward4 rc (fixedBytes100ToKState s)))) :=
  congrArg kStateToFixedBytes100 (keccakP800_def rc (fixedBytes100ToKState s))

/-! ### Concrete `KP800` primitive evaluators -/

/-- Four-argument `VOLE-ACT` tag on `ActTagInput`: `π(actTagState inp)[..45]` (extension beyond the
pinned two-argument `Tag(c, x)` in [VOLEACT2026] and [VoleMole2026]). -/
@[expose] def kp800ActTag4OfInput (π : Equiv.Perm (FixedBytes 100)) (inp : ActTagInput) :
    FixedBytes 45 :=
  (uovTargetOutputEquiv (π (actTagState inp))).1

/-- `VOLE-IHAT` commitment on `IhatComInput`: `π(ihatComState inp)[..45]`. -/
@[expose] def kp800IhatComOfInput (π : Equiv.Perm (FixedBytes 100)) (inp : IhatComInput) :
    FixedBytes 45 :=
  (uovTargetOutputEquiv (π (ihatComState inp))).1

/-- `VOLE-IHAT` nullifier derivation `π(ihatDeriveState(nfKey, ctxRed, showIndex))[..24]` on a
`2`-byte little-endian show index (`showIndex` extends the pinned [VOLEIHAT2026] and [VoleMole2026]
revisions). -/
@[expose] def kp800IhatDeriveBytes (π : Equiv.Perm (FixedBytes 100))
    (nfKey ctxRed : FixedBytes 16) (showIndex : FixedBytes 2) : FixedBytes 24 :=
  (ihatDeriveOutputEquiv (π (ihatDeriveState ⟨nfKey, ctxRed, showIndex⟩))).1

/-- `VOLE-IHAT` nullifier derivation on `ℕ`, encoding `showIndex` as `u16` little-endian via
`natToFixedBytesLE 2`. Only that `2`-byte input encoding is injective on `showIndex ≤ 65535`, not
the `24`-byte-truncated permutation output. -/
@[expose] def kp800IhatDerive (π : Equiv.Perm (FixedBytes 100))
    (nfKey ctxRed : FixedBytes 16) (showIndex : ℕ) : FixedBytes 24 :=
  kp800IhatDeriveBytes π nfKey ctxRed (natToFixedBytesLE 2 showIndex)

/-! ### Shared protocol constants and proof-free issuance system -/

/-- Concrete `u64` maximum single-field credit (`2^64 - 1`). -/
abbrev u64Max : ℕ := 2 ^ 64 - 1

/-- Concrete `u16` maximum `max_shows` in `VOLE-IHAT` (`65535 = 2^16 - 1`), an extension aligned
with `vole-mole-rs` beyond the pinned [VOLEIHAT2026] (`8869b725`) and [VoleMole2026] (`87af6871`)
revisions. -/
abbrev ihatMaxShows : ℕ := 65535

/-- Concrete maximum Anchor-Set cardinality in `VOLE-IHAT` (`2^30`, so `Nat.clog 2 n ≤ 30` and
`Nat.clog 2 n + 2 ≤ 32` for pairing with degree-`≤ 2` polynomials via `muxSelect_totalDegree_le`).
This is an extension aligned with `vole-mole-rs` beyond the pinned [VoleMole2026] (`87af6871`)
revision (which caps the Anchor Set at `64`). -/
abbrev ihatMaxAnchors : ℕ := 2 ^ 30

/-- Trivial proof-free issuance `PresentationSystem` (`IssueProof := Unit`, `rel := True`,
`verify := true`), used by proof-free `VOLE-ACT` issuance (an extension aligned with `vole-mole-rs`
beyond the pinned [VOLEACT2026] (`8869b725`) and [VoleMole2026] (`87af6871`) revisions). -/
@[expose] def proofFreeIssueSystem (Stmt Wit : Type) : PresentationSystem Stmt Wit Unit where
  rel _ _ := True
  prove _ _ := pure ()
  verify _ _ := true
  simProve _ := pure ()

/-- `proofFreeIssueSystem` is unconditionally complete. -/
theorem proofFreeIssueSystem_complete (Stmt Wit : Type) :
    (proofFreeIssueSystem Stmt Wit).Complete :=
  fun _ _ _ _ _ => rfl

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    bitsToNat 16 (fixedBytesToBits (natToFixedBytesLE 2 0x1234)) = 0x1234 ∧
    ihatMaxShows = 2 ^ 16 - 1 ∧
    (proofFreeIssueSystem Unit Unit).Complete :=
  ⟨by decide, by decide, proofFreeIssueSystem_complete Unit Unit⟩

private example :
    let e0 : FixedBytes 100 := fun i => if i.val = 0 then 1 else 0
    let e4 : FixedBytes 100 := fun i => if i.val = 4 then 1 else 0
    let e20 : FixedBytes 100 := fun i => if i.val = 20 then 1 else 0
    fixedBytes100ToKState e0 0 0 0 = 1 ∧ fixedBytes100ToKState e0 0 0 1 = 0 ∧
    fixedBytes100ToKState e4 1 0 0 = 1 ∧ fixedBytes100ToKState e20 0 1 0 = 1 := by
  decide

end Cslib.Crypto.AnonymousToken.VoleMole
