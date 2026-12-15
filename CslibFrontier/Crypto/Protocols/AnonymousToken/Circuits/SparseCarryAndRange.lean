/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic circuit equivalences for ACT and IHAT witness constraints

Exact algebraic `↔` equivalences and `MvPolynomial` total-degree bounds (`≤ 32`) for boolean,
sparse-carry balance, 16-bit range-check, and logarithmic-depth binary multiplexer constraints.
These support the proof-free-issuance and degree-32 `VOLE-ACT` and `VOLE-IHAT` circuits aligned with
`vole-mole-rs`, extending the pinned [VOLEACT2026] (`8869b725`), [VOLEIHAT2026] (`8869b725`), and
[VoleMole2026] (`87af6871`) revisions (which do not include the `is_init` flag/zero-credit guard,
`u16` `show_index` range check, or binary-selector multiplexer).

## Main definitions

* `bitsToNat`, `bitConstraint`, `flagByteConstraints`, `initZeroConstraints`: `ℕ`-valued
  little-endian `ZMod 2` decoding (via `Cslib.BitString.zmodEquivFin`), quadratic booleanity, padded
  flag byte, and initial-token zero-credit constraints.
* `carryChain`, `sumChain`, `encodeCarries`, `sparseBalanceConstraints`: 16-bit checkpoint
  sparse-carry ripple-adder chains and 64-bit credit-conservation constraints.
* `CmpFlag`, `cmpPair`, `cmpLeaf`, `cmpTree`, `rangeCheck16`, `ltStep`, `ltChain`,
  `constrainIndexLt`, `muxLevel`, `muxSelect`: balanced degree-16 range-check residual,
  `Nat.clog 2 n`-bit index bound, and bottom-up binary multiplexer.

## Main results

* `initZeroConstraints_iff_imp`, `initZeroConstraints_iff_nat`: characterizations of the
  initial-token zero-credit constraint.
* `carry_sum_eq`, `sparseBalanceConstraints_iff`, `sparseBalance_exists_iff`,
  `carryChain_totalDegree_le`, `sumChain_totalDegree_le`: exact 65-bit non-wrapping sparse-carry
  balance equivalence and degree bounds.
* `rangeCheck16_eq_zero_iff`, `rangeCheck16_totalDegree_le_16`, `ltChain_spec`,
  `constrainIndexLt_iff`, `muxSelect_eq_getD`, `binarySelector_sound_iff`,
  `ltChain_totalDegree_le`, `muxSelect_totalDegree_le`: strict range-check, index-bound, and binary
  multiplexer equivalences and degree bounds.
* `map_carryChain`, `map_sumChain`, `map_rangeCheck16`, `map_ltChain`, `map_muxSelect`:
  ring-homomorphism functoriality for all polynomial circuit builders.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026], Spending (`#spending`).
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026], Redemption.
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange

open MvPolynomial Cslib Cslib.BitString
open scoped BigOperators

/-! ### Little-endian binary encoding over `ZMod 2` -/

private lemma toNat_bitEquiv (x : ZMod 2) : (bitEquiv x).toNat = x.val := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;> rfl

/-- Little-endian natural-number value of an `n`-bit `ZMod 2` vector, as the `ℕ`-valued
(non-wrapping) projection of `Cslib.BitString.zmodEquivFin`. -/
@[expose] def bitsToNat (n : ℕ) (b : Fin n → ZMod 2) : ℕ :=
  (BitString.zmodEquivFin n b : ℕ)

/-- Explicit positional-sum formula for `bitsToNat`. -/
theorem bitsToNat_eq_sum (n : ℕ) (b : Fin n → ZMod 2) :
    bitsToNat n b = ∑ i : Fin n, (b i).val * 2 ^ i.val := by
  change (BitString.equivFin n (fun i => bitEquiv (b i)) : ℕ) = _
  rw [BitString.val_equivFin_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [toNat_bitEquiv]

/-- The empty `ZMod 2` bit vector decodes to `0`. -/
@[simp, scoped grind =] theorem bitsToNat_zero (b : Fin 0 → ZMod 2) : bitsToNat 0 b = 0 :=
  Nat.lt_one_iff.mp (BitString.zmodEquivFin 0 b).isLt

/-- Embedding a `BitString n` via `Cslib.BitString.bitVal (ZMod 2)` preserves its unsigned
little-endian value `Cslib.BitString.equivFin`. -/
theorem bitsToNat_bitVal (n : ℕ) (b : BitString n) :
    bitsToNat n (fun i => bitVal (ZMod 2) (b i)) = (BitString.equivFin n b : ℕ) := by
  change (BitString.equivFin n (fun i => bitEquiv (bitVal (ZMod 2) (b i))) : ℕ) = _
  simp only [← bitEquiv_symm_apply, RingEquiv.apply_symm_apply]

private def limb (v : Fin 64 → ZMod 2) (k : Fin 4) : Fin 16 → ZMod 2 :=
  fun i => v ⟨i.val + 16 * k.val, by omega⟩

private lemma bitsToNat_succ (n : ℕ) (b : Fin (n + 1) → ZMod 2) :
    bitsToNat (n + 1) b = (b 0).val + 2 * bitsToNat n (fun i => b i.succ) := by
  have h := BitString.val_equivFin_cons (bitEquiv (b 0)) (fun i => bitEquiv (b i.succ))
  have hcons : Fin.cons (bitEquiv (b 0)) (fun i => bitEquiv (b i.succ)) =
      fun i => bitEquiv (b i) :=
    Fin.cons_self_tail (fun i => bitEquiv (b i))
  rw [hcons, toNat_bitEquiv] at h
  exact h

private lemma bitsToNat_snoc (n : ℕ) (b : Fin (n + 1) → ZMod 2) :
    bitsToNat (n + 1) b = bitsToNat n (fun i => b i.castSucc) + 2 ^ n * (b (Fin.last n)).val := by
  have h := BitString.val_equivFin_succ (fun i => bitEquiv (b i))
  rw [toNat_bitEquiv, mul_comm _ (2 ^ n)] at h
  exact h

private lemma bitsToNat_add (m n : ℕ) (b : Fin (m + n) → ZMod 2) :
    bitsToNat (m + n) b = bitsToNat m (fun i => b (Fin.castAdd n i)) +
      2 ^ m * bitsToNat n (fun i => b (Fin.natAdd m i)) := by
  simp only [bitsToNat_eq_sum, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring)

/-- Every `n`-bit `ZMod 2` vector decodes to a natural number strictly less than `2 ^ n`. -/
theorem bitsToNat_lt (n : ℕ) (b : Fin n → ZMod 2) : bitsToNat n b < 2 ^ n :=
  (BitString.zmodEquivFin n b).isLt

/-- `bitsToNat` is injective on `Fin n → ZMod 2`. -/
theorem bitsToNat_injective (n : ℕ) : Function.Injective (bitsToNat n) :=
  Fin.val_injective.comp (BitString.zmodEquivFin n).injective

/-- A `ZMod 2` bit vector decodes to `0` iff every bit is `0`. -/
theorem bitsToNat_eq_zero_iff (n : ℕ) (b : Fin n → ZMod 2) :
    bitsToNat n b = 0 ↔ ∀ i : Fin n, b i = 0 := by
  simp only [bitsToNat_eq_sum, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, mul_eq_zero,
    (Nat.two_pow_pos _).ne', or_false, ZMod.val_eq_zero]

private lemma bitsToNat_64_chunks (v : Fin 64 → ZMod 2) :
    bitsToNat 64 v = bitsToNat 16 (limb v 0) + 2 ^ 16 * (bitsToNat 16 (limb v 1) +
      2 ^ 16 * (bitsToNat 16 (limb v 2) + 2 ^ 16 * bitsToNat 16 (limb v 3))) := by
  have hl (k : Fin 4) (f : Fin 16 → Fin 64) (hf : ∀ i, (f i).val = i.val + 16 * k.val) :
      bitsToNat 16 (fun i => v (f i)) = bitsToNat 16 (limb v k) :=
    congrArg _ (funext fun i => congrArg v (Fin.ext (hf i)))
  rw [bitsToNat_add 16 48 v, bitsToNat_add 16 32, bitsToNat_add 16 16, hl 0 _ (by simp),
    hl 1 _ (by intro; simp; omega), hl 2 _ (by intro; simp; omega), hl 3 _ (by intro; simp; omega)]

/-! ### Boolean flags and initial-token zero-credit constraints -/

/-- Quadratic booleanity constraint `x * (x + 1) = 0`. -/
@[expose] def bitConstraint {F : Type*} [Ring F] (x : F) : Prop := x * (x + 1) = 0

/-- Padded flag-byte constraints: every bit satisfies `bitConstraint` and bits `1..7` vanish. -/
@[expose] def flagByteConstraints {F : Type*} [Ring F] (flags : Fin 8 → F) : Prop :=
  (∀ i : Fin 8, bitConstraint (flags i)) ∧ (∀ i : Fin 8, 1 ≤ i.val → flags i = 0)

/-- Quadratic initial-token zero-credit constraint `∀ j, bInit * t j = 0`. -/
@[expose] def initZeroConstraints {F : Type*} [Ring F] {w : ℕ} (bInit : F) (t : Fin w → F) : Prop :=
  ∀ j : Fin w, bInit * t j = 0

section CharTwoNoZeroDivisors
variable {F : Type*} [Ring F] [NoZeroDivisors F] [CharP F 2]

/-- Exact soundness and completeness of `bitConstraint` over any characteristic-2 ring `F` without
zero divisors. -/
theorem bitConstraint_iff (x : F) : bitConstraint x ↔ x = 0 ∨ x = 1 := by
  rw [bitConstraint, mul_eq_zero, CharTwo.add_eq_zero]

/-- Exact characterization of `flagByteConstraints` over any characteristic-2 ring `F` without zero
divisors. -/
theorem flagByteConstraints_iff (flags : Fin 8 → F) :
    flagByteConstraints flags ↔
      (flags 0 = 0 ∨ flags 0 = 1) ∧ (∀ i : Fin 8, i ≠ 0 → flags i = 0) :=
  ⟨fun ⟨hb, hp⟩ => ⟨(bitConstraint_iff _).mp (hb 0),
      fun i hi => hp i (Nat.one_le_iff_ne_zero.mpr fun hv => hi (Fin.ext hv))⟩,
   fun ⟨h0, hp⟩ => ⟨fun i => if hi : i = 0 then hi ▸ (bitConstraint_iff _).mpr h0
      else (hp i hi).symm ▸ (bitConstraint_iff 0).mpr (Or.inl rfl),
      fun i hi => hp i (fun h => by subst h; omega)⟩⟩

/-- Under `bitConstraint bInit`, `∀ j, bInit * t j = 0` holds iff `bInit = 1 → ∀ j, t j = 0` over
any characteristic-2 ring `F` without zero divisors. -/
theorem initZeroConstraints_iff_imp {w : ℕ} {bInit : F} (hb : bitConstraint bInit)
    (t : Fin w → F) : initZeroConstraints bInit t ↔ (bInit = 1 → ∀ j : Fin w, t j = 0) := by
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
  rcases (bitConstraint_iff bInit).mp hb with rfl | rfl <;> simp [initZeroConstraints]

end CharTwoNoZeroDivisors

/-- Unsigned-integer characterization of `initZeroConstraints` on any `BitString w` over any
nontrivial ring `F`. -/
theorem initZeroConstraints_iff_nat {F : Type*} [Ring F] [Nontrivial F] {w : ℕ}
    (b : Bool) (t : BitString w) :
    initZeroConstraints (bitVal F b) (fun j : Fin w => bitVal F (t j)) ↔
      (b = true → (BitString.equivFin w t : ℕ) = 0) := by
  cases b with
  | false => simp [initZeroConstraints, bitVal_false]
  | true =>
    simp only [initZeroConstraints, bitVal_true, one_mul, forall_const, ← bitsToNat_bitVal,
      bitsToNat_eq_zero_iff]
    exact forall_congr' fun j => by cases t j <;> simp [bitVal]

/-! ### 16-bit checkpoint sparse-carry 64-bit balance conservation -/

private def majGF2 {R : Type*} [CommRing R] (a b k : R) : R := a * b + (a + b) * k

/-- Ripple carry-out after `w` full-adder stages starting from carry-in `k`. -/
def carryChain {R : Type*} [CommRing R] : (w : ℕ) → (Fin w → R) → (Fin w → R) → R → R
  | 0, _, _, k => k
  | w + 1, a, b, k => carryChain w (fun i => a i.succ) (fun i => b i.succ) (majGF2 (a 0) (b 0) k)

/-- Vector of `w` sum bits produced alongside `carryChain`. -/
def sumChain {R : Type*} [CommRing R] : (w : ℕ) → (Fin w → R) → (Fin w → R) → R → Fin w → R
  | 0, _, _, _ => Fin.elim0
  | w + 1, a, b, k => Fin.cons (a 0 + b 0 + k)
      (sumChain w (fun i => a i.succ) (fun i => b i.succ) (majGF2 (a 0) (b 0) k))

/-- Zero-width `carryChain` returns the carry-in `k`. -/
@[simp, scoped grind =] theorem carryChain_zero {R : Type*} [CommRing R]
    (a b : Fin 0 → R) (k : R) : carryChain 0 a b k = k := by rfl

/-- Single-stage unfolding of `carryChain`. -/
theorem carryChain_succ {R : Type*} [CommRing R] (w : ℕ) (a b : Fin (w + 1) → R) (k : R) :
    carryChain (w + 1) a b k =
      carryChain w (fun i => a i.succ) (fun i => b i.succ)
        (a 0 * b 0 + (a 0 + b 0) * k) := by rfl

/-- Least-significant sum bit of `sumChain (w + 1)`. -/
@[simp, scoped grind =] theorem sumChain_succ_zero {R : Type*} [CommRing R]
    (w : ℕ) (a b : Fin (w + 1) → R) (k : R) :
    sumChain (w + 1) a b k 0 = a 0 + b 0 + k := by rfl

/-- Higher sum bits of `sumChain (w + 1)`. -/
theorem sumChain_succ_succ {R : Type*} [CommRing R]
    (w : ℕ) (a b : Fin (w + 1) → R) (k : R) (i : Fin w) :
    sumChain (w + 1) a b k i.succ =
      sumChain w (fun j => a j.succ) (fun j => b j.succ)
        (a 0 * b 0 + (a 0 + b 0) * k) i := by rfl

/-- Exact `ℕ` addition identity for a `w`-bit `carryChain` / `sumChain` chunk. -/
theorem carry_sum_eq (w : ℕ) (a b : Fin w → ZMod 2) (k : ZMod 2) :
    bitsToNat w a + bitsToNat w b + k.val =
      bitsToNat w (sumChain w a b k) + 2 ^ w * (carryChain w a b k).val := by
  induction w generalizing k with
  | zero => simp
  | succ w ih =>
    have hfa : (a 0).val + (b 0).val + k.val =
        (a 0 + b 0 + k).val + 2 * (majGF2 (a 0) (b 0) k).val := by
      rcases ZMod.eq_zero_or_one (a 0) with ha | ha <;>
        rcases ZMod.eq_zero_or_one (b 0) with hb | hb <;>
        rcases ZMod.eq_zero_or_one k with hk | hk <;> simp only [ha, hb, hk] <;> rfl
    rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_succ, Nat.pow_succ', mul_assoc]
    simp only [sumChain, carryChain, Fin.cons_zero, Fin.cons_succ]
    have := ih (fun i => a i.succ) (fun i => b i.succ) (majGF2 (a 0) (b 0) k)
    change _ = (a 0 + b 0 + k).val + 2 * bitsToNat w (sumChain w _ _ _) + _
    omega

private def chunkSumOk (w : ℕ) (t x tn d : Fin w → ZMod 2) (k1 k2 : ZMod 2) : Prop :=
  ∀ i : Fin w, sumChain w t x k1 i + sumChain w tn d k2 i = 0

private lemma chunkSumOk_iff (w : ℕ) (t x tn d : Fin w → ZMod 2) (k1 k2 : ZMod 2) :
    chunkSumOk w t x tn d k1 k2 ↔ sumChain w t x k1 = sumChain w tn d k2 :=
  ⟨fun h => funext fun i => CharTwo.add_eq_zero.mp (h i),
   fun h i => CharTwo.add_eq_zero.mpr (congrFun h i)⟩

/-- Packed 1-byte checkpoint carries at bit boundaries `16`, `32`, and `48` for both 64-bit sums
(bits `0..2` for `t + x`, bits `3..5` for `tn + d`, and zero padding in bits `6..7`). -/
def encodeCarries (t x tn d : Fin 64 → ZMod 2) : Fin 8 → ZMod 2 :=
  let c10 := carryChain 16 (limb t 0) (limb x 0) 0
  let c11 := carryChain 16 (limb t 1) (limb x 1) c10
  let c20 := carryChain 16 (limb tn 0) (limb d 0) 0
  let c21 := carryChain 16 (limb tn 1) (limb d 1) c20
  fun | 0 => c10 | 1 => c11 | 2 => carryChain 16 (limb t 2) (limb x 2) c11
      | 3 => c20 | 4 => c21 | 5 => carryChain 16 (limb tn 2) (limb d 2) c21 | _ => 0

/-- Pointwise specification of `encodeCarries` in terms of `carryChain` on the 16-bit limbs of each
64-bit operand (bits `0..2` for `t + x`, bits `3..5` for `tn + d`, and `0` in padding bits `6..7`),
allowing external `module` clients to evaluate `encodeCarries` on arbitrary inputs. -/
theorem encodeCarries_apply (t x tn d : Fin 64 → ZMod 2) (i : Fin 8) :
    encodeCarries t x tn d i =
      let s (v : Fin 64 → ZMod 2) (k : Fin 4) : Fin 16 → ZMod 2 :=
        fun j => v ⟨j.val + 16 * k.val, by omega⟩
      let c10 := carryChain 16 (s t 0) (s x 0) 0
      let c11 := carryChain 16 (s t 1) (s x 1) c10
      let c20 := carryChain 16 (s tn 0) (s d 0) 0
      let c21 := carryChain 16 (s tn 1) (s d 1) c20
      match i with
      | 0 => c10
      | 1 => c11
      | 2 => carryChain 16 (s t 2) (s x 2) c11
      | 3 => c20
      | 4 => c21
      | 5 => carryChain 16 (s tn 2) (s d 2) c21
      | 6 => 0
      | 7 => 0 := by
  fin_cases i <;> rfl

private def chunkBalance (t x tn d : Fin 16 → ZMod 2) (k1 k2 c1 c2 : ZMod 2) : Prop :=
  chunkSumOk 16 t x tn d k1 k2 ∧ carryChain 16 t x k1 + c1 = 0 ∧ carryChain 16 tn d k2 + c2 = 0

/-- 16-bit checkpoint sparse-carry 64-bit balance conservation constraints for `t + x = tn + d`. -/
def sparseBalanceConstraints (t x tn d : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2) : Prop :=
  cb 6 = 0 ∧ cb 7 = 0 ∧
  chunkBalance (limb t 0) (limb x 0) (limb tn 0) (limb d 0) 0 0 (cb 0) (cb 3) ∧
  chunkBalance (limb t 1) (limb x 1) (limb tn 1) (limb d 1) (cb 0) (cb 3) (cb 1) (cb 4) ∧
  chunkBalance (limb t 2) (limb x 2) (limb tn 2) (limb d 2) (cb 1) (cb 4) (cb 2) (cb 5) ∧
  chunkSumOk 16 (limb t 3) (limb x 3) (limb tn 3) (limb d 3) (cb 2) (cb 5) ∧
  carryChain 16 (limb t 3) (limb x 3) (cb 2) + carryChain 16 (limb tn 3) (limb d 3) (cb 5) = 0

/-- Public 16-bit-chunk characterization of `sparseBalanceConstraints` via `sumChain` and
`carryChain`, enabling external modules to introduce or unpack the constraint system without
unfolding internal definitions. -/
theorem sparseBalanceConstraints_iff_chunks (t x tn d : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2) :
    sparseBalanceConstraints t x tn d cb ↔
      let s (v : Fin 64 → ZMod 2) (k : Fin 4) : Fin 16 → ZMod 2 :=
        fun i => v ⟨i.val + 16 * k.val, by omega⟩
      let k1 : Fin 4 → ZMod 2 := fun | 0 => 0 | 1 => cb 0 | 2 => cb 1 | 3 => cb 2
      let k2 : Fin 4 → ZMod 2 := fun | 0 => 0 | 1 => cb 3 | 2 => cb 4 | 3 => cb 5
      cb 6 = 0 ∧ cb 7 = 0 ∧
      (∀ k : Fin 4, ∀ i : Fin 16,
        sumChain 16 (s t k) (s x k) (k1 k) i + sumChain 16 (s tn k) (s d k) (k2 k) i = 0) ∧
      (∀ k : Fin 3, carryChain 16 (s t k.castSucc) (s x k.castSucc) (k1 k.castSucc) +
          cb ⟨k.val, by omega⟩ = 0 ∧
        carryChain 16 (s tn k.castSucc) (s d k.castSucc) (k2 k.castSucc) +
          cb ⟨k.val + 3, by omega⟩ = 0) ∧
      carryChain 16 (s t 3) (s x 3) (cb 2) + carryChain 16 (s tn 3) (s d 3) (cb 5) = 0 := by
  dsimp only
  have hl (v : Fin 64 → ZMod 2) (k : Fin 4) :
      (fun i : Fin 16 => v ⟨i.val + 16 * k.val, by omega⟩) = limb v k := rfl
  simp only [sparseBalanceConstraints, chunkBalance, chunkSumOk, hl]
  constructor
  · rintro ⟨h6, h7, ⟨hs0, hc0, hd0⟩, ⟨hs1, hc1, hd1⟩, ⟨hs2, hc2, hd2⟩, hs3, htop⟩
    refine ⟨h6, h7, fun k => ?_, fun k => ?_, htop⟩
    · fin_cases k
      · exact hs0
      · exact hs1
      · exact hs2
      · exact hs3
    · fin_cases k
      · exact ⟨hc0, hd0⟩
      · exact ⟨hc1, hd1⟩
      · exact ⟨hc2, hd2⟩
  · rintro ⟨h6, h7, hs, hc, htop⟩
    exact ⟨h6, h7, ⟨hs 0, (hc 0).1, (hc 0).2⟩, ⟨hs 1, (hc 1).1, (hc 1).2⟩,
      ⟨hs 2, (hc 2).1, (hc 2).2⟩, hs 3, htop⟩

private lemma carry_sum_64 (a b : Fin 64 → ZMod 2) {c0 c1 c2 : ZMod 2}
    (h0 : carryChain 16 (limb a 0) (limb b 0) 0 = c0)
    (h1 : carryChain 16 (limb a 1) (limb b 1) c0 = c1)
    (h2 : carryChain 16 (limb a 2) (limb b 2) c1 = c2) :
    bitsToNat 64 a + bitsToNat 64 b = bitsToNat 16 (sumChain 16 (limb a 0) (limb b 0) 0) +
      2 ^ 16 * (bitsToNat 16 (sumChain 16 (limb a 1) (limb b 1) c0) +
      2 ^ 16 * (bitsToNat 16 (sumChain 16 (limb a 2) (limb b 2) c1) +
      2 ^ 16 * (bitsToNat 16 (sumChain 16 (limb a 3) (limb b 3) c2) +
        2 ^ 16 * (carryChain 16 (limb a 3) (limb b 3) c2).val))) := by
  have := bitsToNat_64_chunks a
  have := bitsToNat_64_chunks b
  have := h0 ▸ carry_sum_eq 16 (limb a 0) (limb b 0) 0
  have := h1 ▸ carry_sum_eq 16 (limb a 1) (limb b 1) c0
  have := h2 ▸ carry_sum_eq 16 (limb a 2) (limb b 2) c1
  have := carry_sum_eq 16 (limb a 3) (limb b 3) c2
  have : (0 : ZMod 2).val = 0 := rfl
  omega

private lemma radix16_inj {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (_ : a0 < 2 ^ 16 ∧ a1 < 2 ^ 16 ∧ a2 < 2 ^ 16 ∧ a3 < 2 ^ 16)
    (_ : b0 < 2 ^ 16 ∧ b1 < 2 ^ 16 ∧ b2 < 2 ^ 16 ∧ b3 < 2 ^ 16)
    (_ : a0 + 2 ^ 16 * (a1 + 2 ^ 16 * (a2 + 2 ^ 16 * (a3 + 2 ^ 16 * a4))) =
         b0 + 2 ^ 16 * (b1 + 2 ^ 16 * (b2 + 2 ^ 16 * (b3 + 2 ^ 16 * b4)))) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by omega

/-- Exact sparse-carry 64-bit balance equivalence: `sparseBalanceConstraints t x tn d cb` holds iff
`t + x = tn + d` as exact (65-bit, non-wrapping) natural numbers and `cb = encodeCarries`. -/
theorem sparseBalanceConstraints_iff (t x tn d : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2) :
    sparseBalanceConstraints t x tn d cb ↔
      bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tn + bitsToNat 64 d ∧
        cb = encodeCarries t x tn d := by
  simp only [sparseBalanceConstraints, chunkBalance, chunkSumOk_iff, CharTwo.add_eq_zero]
  constructor
  · rintro ⟨hp6, hp7, ⟨hs0, hc0, hc3⟩, ⟨hs1, hc1, hc4⟩, ⟨hs2, hc2, hc5⟩, hs3, htop⟩
    refine ⟨by rw [carry_sum_64 t x hc0 hc1 hc2, carry_sum_64 tn d hc3 hc4 hc5,
        hs0, hs1, hs2, hs3, htop], funext fun i => ?_⟩
    fin_cases i <;>
      first | exact hp6 | exact hp7 | (simp only [encodeCarries, hc0, hc1, hc2, hc3, hc4, hc5]; rfl)
  · rintro ⟨heq, rfl⟩
    dsimp only [encodeCarries]
    obtain ⟨h0, h1, h2, h3, h4⟩ := radix16_inj
      ⟨bitsToNat_lt 16 _, bitsToNat_lt 16 _, bitsToNat_lt 16 _, bitsToNat_lt 16 _⟩
      ⟨bitsToNat_lt 16 _, bitsToNat_lt 16 _, bitsToNat_lt 16 _, bitsToNat_lt 16 _⟩
      ((carry_sum_64 t x rfl rfl rfl).symm.trans (heq.trans (carry_sum_64 tn d rfl rfl rfl)))
    exact ⟨rfl, rfl, ⟨bitsToNat_injective 16 h0, rfl, rfl⟩, ⟨bitsToNat_injective 16 h1, rfl, rfl⟩,
      ⟨bitsToNat_injective 16 h2, rfl, rfl⟩, bitsToNat_injective 16 h3, ZMod.val_injective 2 h4⟩

/-- Existential corollary: a carry-byte witness exists iff `t + x = tn + d` in `ℕ`. -/
theorem sparseBalance_exists_iff (t x tn d : Fin 64 → ZMod 2) :
    (∃ cb : Fin 8 → ZMod 2, sparseBalanceConstraints t x tn d cb) ↔
      bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tn + bitsToNat 64 d :=
  ⟨fun ⟨cb, h⟩ => ((sparseBalanceConstraints_iff t x tn d cb).mp h).1,
   fun h => ⟨encodeCarries t x tn d, (sparseBalanceConstraints_iff _ _ _ _ _).mpr ⟨h, rfl⟩⟩⟩

private lemma majGF2_deg_le {σ R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    {a b k : MvPolynomial σ R} (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1)
    (hk : k.totalDegree ≤ d) : (majGF2 a b k).totalDegree ≤ d + 1 := by
  unfold majGF2
  total_degree

/-- Sparse-carry degree bound over any commutative ring `R`: `w` stages of `carryChain` from
carry-in degree `≤ d` (`1 ≤ d`) have `totalDegree ≤ d + w` (`≤ 17` at `w = 16, d = 1`). -/
theorem carryChain_totalDegree_le {σ R : Type*} [CommRing R] (w d : ℕ) (hd : 1 ≤ d)
    (a b : Fin w → MvPolynomial σ R) (k : MvPolynomial σ R)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1)
    (hk : k.totalDegree ≤ d) : (carryChain w a b k).totalDegree ≤ d + w := by
  induction w generalizing d k with
  | zero => simpa only [carryChain, Nat.add_zero] using hk
  | succ w ih =>
    simpa only [carryChain, Nat.add_assoc, Nat.add_comm 1 w] using
      ih (d + 1) (by omega) _ _ _ (fun i => ha i.succ) (fun i => hb i.succ)
        (majGF2_deg_le hd (ha 0) (hb 0) hk)

/-- Sum-bit degree bound over any commutative ring `R`: for `1 ≤ d`, every sum bit of
`sumChain w a b k` has `totalDegree ≤ d + w - 1` (`≤ 16` at `w = 16, d = 1`). -/
theorem sumChain_totalDegree_le {σ R : Type*} [CommRing R] (w d : ℕ) (hd : 1 ≤ d)
    (a b : Fin w → MvPolynomial σ R) (k : MvPolynomial σ R)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1)
    (hk : k.totalDegree ≤ d) (i : Fin w) :
    (sumChain w a b k i).totalDegree ≤ d + w - 1 := by
  induction w generalizing d k with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · unfold sumChain
      simp only [Fin.cons_zero]
      total_degree
    · exact (ih (d + 1) (by omega) (fun l => a l.succ) (fun l => b l.succ) _
        (fun l => ha l.succ) (fun l => hb l.succ) (majGF2_deg_le hd (ha 0) (hb 0) hk) j).trans
        (by omega)

/-! ### Balanced degree-16 strict 16-bit range check -/

/-- Pair of strict-less-than and equality indicator wires for a balanced comparator node. -/
structure CmpFlag (R : Type*) where
  /-- Strict less-than indicator wire. -/
  lt : R
  /-- Equality indicator wire. -/
  eq : R

/-- Combine high and low `CmpFlag` nodes in a balanced comparator tree. -/
def cmpPair {R : Type*} [CommRing R] (hi lo : CmpFlag R) : CmpFlag R :=
  ⟨hi.lt + hi.eq * lo.lt, hi.eq * lo.eq⟩

/-- Single-bit comparator leaf comparing witness wire `c` against public bit `b`. -/
def cmpLeaf {R : Type*} [CommRing R] (c : R) (b : Bool) : CmpFlag R :=
  if b then ⟨c + 1, c⟩ else ⟨0, c + 1⟩

/-- Balanced `2 ^ k`-bit comparator tree combining `cmpLeaf` nodes via `cmpPair`. -/
def cmpTree {R : Type*} [CommRing R] :
    (k : ℕ) → (Fin (2 ^ k) → R) → BitString (2 ^ k) → CmpFlag R
  | 0, c, m => cmpLeaf (c 0) (m 0)
  | k + 1, c, m => cmpPair
      (cmpTree k (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩))
      (cmpTree k (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩))

/-- Balanced degree-16 strict range-check residual: vanishes iff the 16-bit witness is strictly
less than the 16-bit public bound `m`. -/
def rangeCheck16 {R : Type*} [CommRing R] (c : Fin 16 → R) (m : BitString 16) : R :=
  (cmpTree 4 c m).lt + 1

/-- `lt` projection of `cmpPair`. -/
@[simp, scoped grind =] theorem cmpPair_lt {R : Type*} [CommRing R] (hi lo : CmpFlag R) :
    (cmpPair hi lo).lt = hi.lt + hi.eq * lo.lt := by rfl

/-- `eq` projection of `cmpPair`. -/
@[simp, scoped grind =] theorem cmpPair_eq {R : Type*} [CommRing R] (hi lo : CmpFlag R) :
    (cmpPair hi lo).eq = hi.eq * lo.eq := by rfl

/-- Unfolding equation for `cmpPair`. -/
theorem cmpPair_def {R : Type*} [CommRing R] (hi lo : CmpFlag R) :
    cmpPair hi lo = ⟨hi.lt + hi.eq * lo.lt, hi.eq * lo.eq⟩ := by rfl

/-- Unfolding equation for `cmpLeaf`. -/
theorem cmpLeaf_def {R : Type*} [CommRing R] (c : R) (b : Bool) :
    cmpLeaf c b = if b then ⟨c + 1, c⟩ else ⟨0, c + 1⟩ := by rfl

/-- `cmpLeaf` at public bit `true`. -/
@[simp, scoped grind =] theorem cmpLeaf_true {R : Type*} [CommRing R] (c : R) :
    cmpLeaf c true = ⟨c + 1, c⟩ := by rfl

/-- `cmpLeaf` at public bit `false`. -/
@[simp, scoped grind =] theorem cmpLeaf_false {R : Type*} [CommRing R] (c : R) :
    cmpLeaf c false = ⟨0, c + 1⟩ := by rfl

/-- Base case of `cmpTree`. -/
@[simp, scoped grind =] theorem cmpTree_zero {R : Type*} [CommRing R]
    (c : Fin (2 ^ 0) → R) (m : BitString (2 ^ 0)) :
    cmpTree 0 c m = cmpLeaf (c 0) (m 0) := by rfl

/-- Recursive step of `cmpTree`. -/
theorem cmpTree_succ {R : Type*} [CommRing R] (k : ℕ)
    (c : Fin (2 ^ (k + 1)) → R) (m : BitString (2 ^ (k + 1))) :
    cmpTree (k + 1) c m = cmpPair
      (cmpTree k (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩))
      (cmpTree k (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩)) := by rfl

/-- Unfolding equation for `rangeCheck16`. -/
theorem rangeCheck16_def {R : Type*} [CommRing R] (c : Fin 16 → R) (m : BitString 16) :
    rangeCheck16 c m = (cmpTree 4 c m).lt + 1 := by rfl

private lemma cmpPair_spec {hi lo : CmpFlag (ZMod 2)} {aHi bHi aLo bLo B : ℕ}
    (ha : aLo < B) (hb : bLo < B)
    (hhi : hi.lt = (if aHi < bHi then 1 else 0) ∧ hi.eq = (if aHi = bHi then 1 else 0))
    (hlo : lo.lt = (if aLo < bLo then 1 else 0) ∧ lo.eq = (if aLo = bLo then 1 else 0)) :
    (cmpPair hi lo).lt = (if aLo + B * aHi < bLo + B * bHi then 1 else 0) ∧
    (cmpPair hi lo).eq = (if aLo + B * aHi = bLo + B * bHi then 1 else 0) := by
  rcases lt_trichotomy aHi bHi with h1 | rfl | h1
  · have : B * aHi + B ≤ B * bHi := by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left B h1
    simp [cmpPair, hhi, h1, ne_of_lt h1, show aLo + B * aHi < bLo + B * bHi by omega,
      show aLo + B * aHi ≠ bLo + B * bHi by omega]
  · rcases lt_trichotomy aLo bLo with h2 | h2 | h2 <;>
      simp [cmpPair, hhi, hlo, h2, ne_of_lt, ne_of_gt, not_lt_of_gt]
  · have : B * bHi + B ≤ B * aHi := by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left B h1
    simp [cmpPair, hhi, not_lt_of_gt h1, ne_of_gt h1,
      show ¬ (aLo + B * aHi < bLo + B * bHi) by omega, show aLo + B * aHi ≠ bLo + B * bHi by omega]

private lemma cmpTree_spec (k : ℕ) (c : Fin (2 ^ k) → ZMod 2) (m : BitString (2 ^ k)) :
    (cmpTree k c m).lt =
      (if bitsToNat (2 ^ k) c < (BitString.equivFin (2 ^ k) m : ℕ) then 1 else 0) ∧
    (cmpTree k c m).eq =
      (if bitsToNat (2 ^ k) c = (BitString.equivFin (2 ^ k) m : ℕ) then 1 else 0) := by
  induction k with
  | zero =>
    rw [← bitsToNat_bitVal]
    revert c m
    decide
  | succ k ih =>
    have hsplit (v : Fin (2 ^ (k + 1)) → ZMod 2) : bitsToNat (2 ^ (k + 1)) v =
        bitsToNat (2 ^ k) (fun i => v ⟨i.val, by rw [pow_succ]; omega⟩) +
        2 ^ (2 ^ k) * bitsToNat (2 ^ k) (fun i => v ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩) := by
      rw [show bitsToNat (2 ^ (k + 1)) v =
            bitsToNat (2 ^ k + 2 ^ k) (fun i => v ⟨i.val, by rw [pow_succ]; omega⟩) by
          simp only [bitsToNat_eq_sum]
          exact Finset.sum_equiv (finCongr (by rw [pow_succ]; omega))
            (fun _ => by simp) (fun _ _ => rfl),
        bitsToNat_add]
      rfl
    rw [← bitsToNat_bitVal, hsplit c, hsplit (fun i => bitVal (ZMod 2) (m i)),
      bitsToNat_bitVal, bitsToNat_bitVal]
    exact cmpPair_spec (bitsToNat_lt _ _) (BitString.equivFin _ _).isLt (ih _ _) (ih _ _)

/-- Exact degree-16 range-check equivalence: for every 16-bit witness `c` and public bound `m`
(including `0`, `1`, and `65535`), `rangeCheck16 c m = 0 ↔ bitsToNat 16 c < equivFin 16 m`. -/
theorem rangeCheck16_eq_zero_iff (c : Fin 16 → ZMod 2) (m : BitString 16) :
    rangeCheck16 c m = 0 ↔ bitsToNat 16 c < (BitString.equivFin 16 m : ℕ) := by
  rw [rangeCheck16, (cmpTree_spec 4 c m).1, CharTwo.add_eq_zero]
  simp only [Nat.reducePow]
  split_ifs with hlt <;> simp [hlt]

private lemma cmpTree_deg_le {σ R : Type*} [CommRing R] (k : ℕ)
    (c : Fin (2 ^ k) → MvPolynomial σ R) (m : BitString (2 ^ k))
    (hc : ∀ i, (c i).totalDegree ≤ 1) :
    (cmpTree k c m).lt.totalDegree ≤ 2 ^ k ∧ (cmpTree k c m).eq.totalDegree ≤ 2 ^ k := by
  induction k with
  | zero =>
    unfold cmpTree cmpLeaf
    split_ifs <;> dsimp only <;> exact ⟨by total_degree, by total_degree⟩
  | succ k ih =>
    have hhi := ih (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩) (fun _ => hc _)
    have hlo := ih (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩) (fun _ => hc _)
    simp only [cmpTree, cmpPair, pow_succ]
    exact ⟨by total_degree, by total_degree⟩

/-- `rangeCheck16` has `totalDegree ≤ 16` on degree-`≤ 1` witness bits over any commutative ring. -/
theorem rangeCheck16_totalDegree_le_16 {σ R : Type*} [CommRing R]
    (c : Fin 16 → MvPolynomial σ R) (m : BitString 16)
    (hc : ∀ i, (c i).totalDegree ≤ 1) : (rangeCheck16 c m).totalDegree ≤ 16 := by
  have := (cmpTree_deg_le 4 c m hc).1
  unfold rangeCheck16
  total_degree

/-! ### Logarithmic-depth binary index selector and multiplexer -/

/-- Single little-endian strict less-than step combining accumulator `lt` with `idxBit` and
`boundBit`. -/
def ltStep {R : Type*} [CommRing R] (lt idxBit : R) (boundBit : Bool) : R :=
  if boundBit then (idxBit + 1) + idxBit * lt else (idxBit + 1) * lt

/-- Little-endian `k`-bit strict less-than indicator polynomial for `idx < bound % 2 ^ k`. -/
def ltChain {R : Type*} [CommRing R] : (k : ℕ) → (Fin k → R) → ℕ → R
  | 0, _, _ => 0
  | k + 1, bits, bound =>
    ltStep (ltChain k (fun i => bits i.castSucc) bound) (bits (Fin.last k)) (bound.testBit k)

/-- One bottom-up binary multiplexer layer folding adjacent pairs with selector wire `b`
(padding an unpaired trailing entry with `0`). -/
def muxLevel {R : Type*} [CommRing R] (b : R) : List R → List R
  | [] => []
  | [lo] => [(b + 1) * lo]
  | lo :: hi :: rest => (lo + b * (lo + hi)) :: muxLevel b rest

/-- Full `k`-level bottom-up binary multiplexer (little-endian selector bits). -/
def muxSelect {R : Type*} [CommRing R] : (k : ℕ) → List R → (Fin k → R) → R
  | 0, vals, _ => vals.getD 0 0
  | k + 1, vals, bits => muxSelect k (muxLevel (bits 0) vals) (fun i => bits i.succ)

/-- Unfolding equation for `ltStep`. -/
theorem ltStep_def {R : Type*} [CommRing R] (lt idxBit : R) (boundBit : Bool) :
    ltStep lt idxBit boundBit =
      if boundBit then (idxBit + 1) + idxBit * lt else (idxBit + 1) * lt := by rfl

/-- Base case of `ltChain`. -/
@[simp, scoped grind =] theorem ltChain_zero {R : Type*} [CommRing R]
    (bits : Fin 0 → R) (bound : ℕ) : ltChain 0 bits bound = 0 := by rfl

/-- Recursive step of `ltChain`. -/
theorem ltChain_succ {R : Type*} [CommRing R] (k : ℕ) (bits : Fin (k + 1) → R) (bound : ℕ) :
    ltChain (k + 1) bits bound =
      ltStep (ltChain k (fun i => bits i.castSucc) bound) (bits (Fin.last k))
        (bound.testBit k) := by rfl

/-- `muxLevel` on the empty list. -/
@[simp, scoped grind =] theorem muxLevel_nil {R : Type*} [CommRing R] (b : R) :
    muxLevel b [] = [] := by rfl

/-- `muxLevel` on a singleton list (unpaired element padded with `0`). -/
@[simp, scoped grind =] theorem muxLevel_singleton {R : Type*} [CommRing R] (b lo : R) :
    muxLevel b [lo] = [(b + 1) * lo] := by rfl

/-- `muxLevel` on a list of at least two elements. -/
@[simp, scoped grind =] theorem muxLevel_cons_cons {R : Type*} [CommRing R]
    (b lo hi : R) (rest : List R) :
    muxLevel b (lo :: hi :: rest) = (lo + b * (lo + hi)) :: muxLevel b rest := by rfl

/-- Output length of one `muxLevel` pass. -/
@[simp, scoped grind =] theorem length_muxLevel {R : Type*} [CommRing R] (b : R) (xs : List R) :
    (muxLevel b xs).length = (xs.length + 1) / 2 := by
  induction xs using muxLevel.induct with
  | case1 => simp
  | case2 _ => simp
  | case3 _ _ _ ih => simp only [muxLevel_cons_cons, List.length_cons, ih]; omega

/-- Base case of `muxSelect`. -/
@[simp, scoped grind =] theorem muxSelect_zero {R : Type*} [CommRing R]
    (vals : List R) (bits : Fin 0 → R) : muxSelect 0 vals bits = vals.getD 0 0 := by rfl

/-- Recursive step of `muxSelect`. -/
theorem muxSelect_succ {R : Type*} [CommRing R] (k : ℕ) (vals : List R) (bits : Fin (k + 1) → R) :
    muxSelect (k + 1) vals bits =
      muxSelect k (muxLevel (bits 0) vals) (fun i => bits i.succ) := by rfl

/-- Exact specification of `ltChain` over `ZMod 2`. -/
theorem ltChain_spec (k : ℕ) (bits : Fin k → ZMod 2) (bound : ℕ) :
    ltChain k bits bound = if bitsToNat k bits < bound % 2 ^ k then 1 else 0 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    simp only [ltChain, ih, bitsToNat_snoc, pow_succ, Nat.mod_mul]
    have := bitsToNat_lt k (fun i => bits i.castSucc)
    have := Nat.mod_lt bound (Nat.two_pow_pos k)
    rcases ZMod.eq_zero_or_one (bits (Fin.last k)) with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one (bound / 2 ^ k) with h | h <;>
      simp [ltStep, hb, Nat.testBit_eq_decide_div_mod_eq, h, ZMod.val_one,
        show (1 : ZMod 2) + 1 = 0 from rfl] <;> omega

/-- Strict index-bound constraint `idx < n` on `Nat.clog 2 n` selector bits (vacuously satisfied
when `n` is a power of two). -/
@[expose] def constrainIndexLt (n : ℕ) (bits : Fin (Nat.clog 2 n) → ZMod 2) : Prop :=
  if n = 2 ^ Nat.clog 2 n then True else ltChain (Nat.clog 2 n) bits n + 1 = 0

/-- Exact `idx < n` range-constraint equivalence for every `n : ℕ`. -/
theorem constrainIndexLt_iff (n : ℕ) (bits : Fin (Nat.clog 2 n) → ZMod 2) :
    constrainIndexLt n bits ↔ bitsToNat (Nat.clog 2 n) bits < n := by
  unfold constrainIndexLt
  split_ifs with hpow
  · exact ⟨fun _ => (bitsToNat_lt _ bits).trans_eq hpow.symm, fun _ => trivial⟩
  · rw [ltChain_spec, CharTwo.add_eq_zero,
      Nat.mod_eq_of_lt (lt_of_le_of_ne (Nat.le_pow_clog (by decide) n) hpow)]
    split_ifs with h <;> simp [h]

section CharTwoRing
variable {R : Type*} [CommRing R] [CharP R 2]

private lemma muxLevel_getD (b : ZMod 2) (vals : List R) (j : ℕ) :
    (muxLevel (ZMod.castHom (dvd_refl 2) R b) vals).getD j 0 = vals.getD (b.val + 2 * j) 0 := by
  induction vals using muxLevel.induct generalizing j with
  | case1 => simp [muxLevel]
  | case2 lo => cases j with
    | zero =>
      rcases ZMod.eq_zero_or_one b with rfl | rfl <;> simp [muxLevel, CharTwo.add_self_eq_zero]
    | succ j =>
      rw [show b.val + 2 * (j + 1) = (b.val + 2 * j + 1) + 1 by omega]
      simp [muxLevel]
  | case3 lo hi rest ih => cases j with
    | zero =>
      rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
        simp [muxLevel, ZMod.val_one, ← add_assoc, CharTwo.add_self_eq_zero]
    | succ j =>
      rw [show b.val + 2 * (j + 1) = (b.val + 2 * j) + 2 by omega]
      simp only [muxLevel, List.getD_cons_succ, ih j]

/-- Exact `muxSelect` indexing theorem over any characteristic-2 ring `R`. -/
theorem muxSelect_eq_getD (k : ℕ) (vals : List R) (bits : Fin k → ZMod 2) :
    muxSelect k vals (fun i => ZMod.castHom (dvd_refl 2) R (bits i)) =
      vals.getD (bitsToNat k bits) 0 := by
  induction k generalizing vals with
  | zero => simp
  | succ k ih =>
    rw [muxSelect, bitsToNat_succ, ih _ (fun i => bits i.succ)]
    exact muxLevel_getD (bits 0) vals _

/-- Combined binary index-selector and multiplexer soundness over any characteristic-2 ring `R`. -/
theorem binarySelector_sound_iff (vals : List R)
    (bits : Fin (Nat.clog 2 vals.length) → ZMod 2) (target : R) :
    (constrainIndexLt vals.length bits ∧
      muxSelect (Nat.clog 2 vals.length) vals
        (fun i => ZMod.castHom (dvd_refl 2) R (bits i)) = target) ↔
    ∃ h : bitsToNat (Nat.clog 2 vals.length) bits < vals.length,
      vals[bitsToNat (Nat.clog 2 vals.length) bits]'h = target := by
  rw [constrainIndexLt_iff, muxSelect_eq_getD]
  exact ⟨fun ⟨h, e⟩ => ⟨h, by simpa [List.getD_eq_getElem?_getD, h] using e⟩,
    fun ⟨h, e⟩ => ⟨h, by simpa [List.getD_eq_getElem?_getD, h] using e⟩⟩
end CharTwoRing

/-- Degree bound for `ltChain` over any commutative ring `R`: `totalDegree ≤ k`. -/
theorem ltChain_totalDegree_le {σ R : Type*} [CommRing R] (k : ℕ)
    (bits : Fin k → MvPolynomial σ R) (bound : ℕ)
    (hb : ∀ i, (bits i).totalDegree ≤ 1) : (ltChain k bits bound).totalDegree ≤ k := by
  induction k with
  | zero => simp [ltChain]
  | succ k ih =>
    have := ih (fun i => bits i.castSucc) (fun i => hb i.castSucc)
    unfold ltChain ltStep
    total_degree

private lemma muxLevel_totalDegree_le {σ R : Type*} [CommRing R] {d : ℕ}
    (b : MvPolynomial σ R) (hb : b.totalDegree ≤ 1)
    (vals : List (MvPolynomial σ R)) (hv : ∀ v ∈ vals, v.totalDegree ≤ d) :
    ∀ w ∈ muxLevel b vals, w.totalDegree ≤ d + 1 := by
  induction vals using muxLevel.induct with
  | case1 => exact fun _ hw => by simp [muxLevel] at hw
  | case2 lo =>
    intro _ hw
    rw [muxLevel, List.mem_singleton] at hw
    have := hv lo List.mem_cons_self
    rw [hw]
    total_degree
  | case3 lo hi rest ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · have := hv lo List.mem_cons_self
      have := hv hi (List.mem_cons_of_mem lo List.mem_cons_self)
      total_degree
    · exact ih (fun v hv' => hv v (List.mem_cons_of_mem lo (List.mem_cons_of_mem hi hv'))) w hmem

/-- Degree bound for `muxSelect` over any commutative ring `R`: `totalDegree ≤ d + k`
(`≤ 2 + k ≤ 32` for `d = 2` and `n ≤ 2 ^ 30`, where `Nat.clog 2 n ≤ 30`). -/
theorem muxSelect_totalDegree_le {σ R : Type*} [CommRing R] (k d : ℕ)
    (vals : List (MvPolynomial σ R)) (bits : Fin k → MvPolynomial σ R)
    (hv : ∀ v ∈ vals, v.totalDegree ≤ d) (hb : ∀ i, (bits i).totalDegree ≤ 1) :
    (muxSelect k vals bits).totalDegree ≤ d + k := by
  induction k generalizing d vals with
  | zero => cases vals with
    | nil => simp [muxSelect]
    | cons v _ => simpa [muxSelect] using hv v List.mem_cons_self
  | succ k ih =>
    simpa only [muxSelect, Nat.add_assoc, Nat.add_comm 1 k] using ih (d + 1) _ _
      (muxLevel_totalDegree_le (bits 0) (hb 0) vals hv) (fun i => hb i.succ)

/-! ### Ring-homomorphism functoriality for circuit builders -/

section RingHomMap
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Ring homomorphisms commute with `carryChain`. -/
theorem map_carryChain : ∀ (w : ℕ) (a b : Fin w → R) (k : R),
    f (carryChain w a b k) = carryChain w (f ∘ a) (f ∘ b) (f k)
  | 0, _, _, _ => rfl
  | w + 1, a, b, k => by
    simp only [carryChain, majGF2, map_carryChain w, map_add, map_mul, Function.comp_apply]
    rfl

/-- Ring homomorphisms commute with `sumChain`. -/
theorem map_sumChain : ∀ (w : ℕ) (a b : Fin w → R) (k : R) (i : Fin w),
    f (sumChain w a b k i) = sumChain w (f ∘ a) (f ∘ b) (f k) i
  | 0, _, _, _, i => i.elim0
  | w + 1, a, b, k, i => Fin.cases (by simp only [sumChain, Fin.cons_zero, map_add]; rfl)
    (fun j => by
      simp only [sumChain, Fin.cons_succ, majGF2, map_sumChain w, map_add, map_mul,
        Function.comp_apply]
      rfl) i

private lemma map_cmpTree : ∀ (k : ℕ) (c : Fin (2 ^ k) → R) (m : BitString (2 ^ k)),
    f (cmpTree k c m).lt = (cmpTree k (f ∘ c) m).lt ∧
    f (cmpTree k c m).eq = (cmpTree k (f ∘ c) m).eq
  | 0, c, m => by
    unfold cmpTree cmpLeaf
    cases m 0 <;> simp [map_add, map_one, map_zero]
  | k + 1, c, m => by
    have hhi := map_cmpTree k (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
    have hlo := map_cmpTree k (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩)
    simp only [cmpTree, cmpPair, map_add, map_mul]
    exact ⟨by rw [hhi.1, hhi.2, hlo.1]; rfl, by rw [hhi.2, hlo.2]; rfl⟩

/-- Ring homomorphisms commute with `rangeCheck16`. -/
theorem map_rangeCheck16 (c : Fin 16 → R) (m : BitString 16) :
    f (rangeCheck16 c m) = rangeCheck16 (f ∘ c) m := by
  simp only [rangeCheck16, map_add, map_one, (map_cmpTree f 4 c m).1]

/-- Ring homomorphisms commute with `ltChain`. -/
theorem map_ltChain : ∀ (k : ℕ) (bits : Fin k → R) (bound : ℕ),
    f (ltChain k bits bound) = ltChain k (f ∘ bits) bound
  | 0, _, _ => map_zero f
  | k + 1, bits, bound => by
    unfold ltChain ltStep
    cases bound.testBit k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, map_one, map_ltChain k,
        Function.comp_apply] <;> rfl

private lemma map_muxLevel (b : R) (vals : List R) :
    (muxLevel b vals).map f = muxLevel (f b) (vals.map f) := by
  induction vals using muxLevel.induct with
  | case1 => rfl
  | case2 lo => simp [muxLevel, map_mul, map_add, map_one]
  | case3 lo hi rest ih => simp [muxLevel, map_add, map_mul, ih]

/-- Ring homomorphisms commute with `muxSelect`. -/
theorem map_muxSelect : ∀ (k : ℕ) (vals : List R) (bits : Fin k → R),
    f (muxSelect k vals bits) = muxSelect k (vals.map f) (f ∘ bits)
  | 0, [], _ => map_zero f
  | 0, _ :: _, _ => rfl
  | k + 1, vals, bits => by
    simp only [muxSelect, map_muxSelect k, map_muxLevel, Function.comp_apply]
    rfl
end RingHomMap

/-! ### Checked boundary and non-vacuity witnesses -/

private example :
    let vals : List (ZMod 2) := [0, 0, 1]
    let b2 : Fin (Nat.clog 2 vals.length) → ZMod 2 := fun i => if i.val = 1 then 1 else 0
    let max64 : Fin 64 → ZMod 2 := fun _ => 1
    let one64 : Fin 64 → ZMod 2 := fun i => if i.val = 0 then 1 else 0
    (constrainIndexLt vals.length b2 ∧ muxSelect (Nat.clog 2 vals.length) vals
        (fun i => ZMod.castHom (dvd_refl 2) (ZMod 2) (b2 i)) = 1) ∧
    ¬ constrainIndexLt vals.length (fun _ => 1) ∧
    ¬ constrainIndexLt 0 (fun _ => 0) ∧
    (∀ c : Fin 16 → ZMod 2, rangeCheck16 c (fun _ => false) ≠ 0) ∧
    rangeCheck16 (fun _ : Fin 16 => (0 : ZMod 2)) (fun i => decide (i.val = 0)) = 0 ∧
    rangeCheck16 (fun i : Fin 16 => if i.val = 0 then (0 : ZMod 2) else 1) (fun _ => true) = 0 ∧
    rangeCheck16 (fun _ : Fin 16 => (1 : ZMod 2)) (fun _ => true) ≠ 0 ∧
    (rangeCheck16 (fun i => (X i : MvPolynomial (Fin 16) ℤ)) (fun _ => true)).totalDegree ≤ 16 ∧
    sparseBalanceConstraints max64 one64 max64 one64 (encodeCarries max64 one64 max64 one64) ∧
    (¬ ∃ cb, sparseBalanceConstraints max64 one64 (fun _ => 0) (fun _ => 0) cb) ∧
    flagByteConstraints (fun i : Fin 8 => if i = 0 then (1 : ZMod 2) else 0) ∧
    ¬ flagByteConstraints (fun i : Fin 8 => if i = 1 then (1 : ZMod 2) else 0) ∧
    initZeroConstraints (bitVal (ZMod 2) true) (fun _ : Fin 64 => bitVal (ZMod 2) false) ∧
    ¬ initZeroConstraints (bitVal (ZMod 2) true)
        (fun j : Fin 64 => bitVal (ZMod 2) (decide (j.val = 0))) ∧
    encodeCarries max64 one64 (fun _ => 0) (fun _ => 0) 6 = 0 := by
  intro vals b2 max64 one64
  refine ⟨(binarySelector_sound_iff vals b2 1).mpr ⟨by decide, by decide⟩,
    by rw [constrainIndexLt_iff]; decide, by rw [constrainIndexLt_iff]; decide,
    fun c h => Nat.not_lt_zero _
      (BitString.val_equivFin_false 16 ▸ (rangeCheck16_eq_zero_iff c (fun _ => false)).mp h),
    (rangeCheck16_eq_zero_iff _ _).mpr (by decide), (rangeCheck16_eq_zero_iff _ _).mpr (by decide),
    by rw [ne_eq, rangeCheck16_eq_zero_iff]; decide,
    rangeCheck16_totalDegree_le_16 _ _ fun _ => (totalDegree_X _).le,
    (sparseBalanceConstraints_iff max64 one64 max64 one64 _).mpr ⟨rfl, rfl⟩, fun h => ?_,
    (flagByteConstraints_iff _).mpr ⟨Or.inr rfl, fun i hi => ite_eq_right hi⟩,
    fun h => one_ne_zero (((flagByteConstraints_iff _).mp h).2 1 (by decide)),
    (initZeroConstraints_iff_nat _ _).mpr fun _ => BitString.val_equivFin_false 64, fun h => ?_,
    encodeCarries_apply _ _ _ _ 6⟩
  · have := (sparseBalance_exists_iff max64 one64 (fun _ => 0) (fun _ => 0)).mp h
    have hz : bitsToNat 64 (fun _ => 0) = 0 := (bitsToNat_eq_zero_iff 64 _).mpr fun _ => rfl
    exact one_ne_zero ((bitsToNat_eq_zero_iff 64 one64).mp (by omega) 0)
  · have hz := (initZeroConstraints_iff_nat _ _).mp h rfl
    exact one_ne_zero ((bitsToNat_eq_zero_iff 64 _).mp (by rwa [bitsToNat_bitVal]) 0)

end Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange
