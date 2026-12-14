/-
Copyright (c) 2026 Abdulrahman Diaa, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.ZModPow2

/-!
# Ripple-carry addition on bit strings

The Kolesnikov–Schneider adder [KolesnikovSchneider2008] uses XOR and one AND gate to compute
each carry. Read least significant bit first, its sum bits represent addition modulo `2 ^ k`.
-/

public section

namespace Cslib.BitString

/-- Full-adder sum bit `a ⊕ b ⊕ c`. -/
@[expose] def fullAdderSum (a b c : Bool) : Bool :=
  xor (xor a b) c

/-- Kolesnikov–Schneider 1-AND-gate full-adder carry bit `c ⊕ ((a ⊕ c) ∧ (b ⊕ c))`. -/
@[expose] def fullAdderCarry (a b c : Bool) : Bool :=
  xor c ((xor a c) && (xor b c))

/-- Carry into bit position `n` of the `k`-bit ripple-carry adder on `a, b : BitString k`. -/
@[expose] def rippleCarry {k : ℕ} (a b : BitString k) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    fullAdderCarry (if h : n < k then a ⟨n, h⟩ else false)
      (if h : n < k then b ⟨n, h⟩ else false) (rippleCarry a b n)

/-- `k`-bit ripple-carry adder circuit: bit `j` is `a j ⊕ b j ⊕ carry j`. -/
@[expose] def rippleAdd {k : ℕ} (a b : BitString k) : BitString k :=
  fun j => fullAdderSum (a j) (b j) (rippleCarry a b j.val)

private theorem rippleAdd_nat_aux {k : ℕ} (a b : BitString k) (n : ℕ) :
    (∑ i ∈ Finset.range n,
        if fullAdderSum (if h : i < k then a ⟨i, h⟩ else false)
          (if h : i < k then b ⟨i, h⟩ else false) (rippleCarry a b i) then 2 ^ i else 0) +
      (if rippleCarry a b n then 2 ^ n else 0) =
    (∑ i ∈ Finset.range n, if (if h : i < k then a ⟨i, h⟩ else false) then 2 ^ i else 0) +
      ∑ i ∈ Finset.range n, if (if h : i < k then b ⟨i, h⟩ else false) then 2 ^ i else 0 := by
  induction n with
  | zero => simp [rippleCarry]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    set an : Bool := if h : n < k then a ⟨n, h⟩ else false
    set bn : Bool := if h : n < k then b ⟨n, h⟩ else false
    have hstep :
        (if fullAdderSum an bn (rippleCarry a b n) then 2 ^ n else 0) +
          (if rippleCarry a b (n + 1) then 2 ^ (n + 1) else 0) =
        (if an then 2 ^ n else 0) + (if bn then 2 ^ n else 0) +
          (if rippleCarry a b n then 2 ^ n else 0) := by
      simp only [rippleCarry, pow_succ']
      change (if fullAdderSum an bn (rippleCarry a b n) then 2 ^ n else 0) +
          (if fullAdderCarry an bn (rippleCarry a b n) then 2 * 2 ^ n else 0) = _
      cases an <;> cases bn <;> cases rippleCarry a b n <;>
        simp [fullAdderSum, fullAdderCarry] <;> omega
    omega

private theorem sum_range_eq_val_equivFin {k : ℕ} (f : BitString k) (g : ℕ → Bool)
    (hfg : ∀ (i : ℕ) (h : i < k), g i = f ⟨i, h⟩) :
    (∑ i ∈ Finset.range k, if g i then 2 ^ i else 0) = (BitString.equivFin k f : ℕ) := by
  rw [BitString.val_equivFin_eq_sum]
  let term : ℕ → ℕ := fun i => if h : i < k then if f ⟨i, h⟩ then 2 ^ i else 0 else 0
  have hrew : (∑ j : Fin k, (f j).toNat * 2 ^ j.val) = ∑ j : Fin k, term j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, dite_eq_left j.isLt, Fin.eta]
    cases f j <;> simp
  rw [hrew, Fin.sum_univ_eq_sum_range term k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i < k := Finset.mem_range.mp hi
  simp only [term, dite_eq_left hik, hfg i hik]

/-- Correctness of the `k`-bit ripple-carry adder modulo `2 ^ k`. -/
theorem equivZModPow2_rippleAdd {k : ℕ} (a b : BitString k) :
    BitString.equivZModPow2 k (rippleAdd a b) =
      BitString.equivZModPow2 k a + BitString.equivZModPow2 k b := by
  have haux := congrArg (Nat.cast (R := ZMod (2 ^ k))) (rippleAdd_nat_aux a b k)
  have hs1 := sum_range_eq_val_equivFin (rippleAdd a b)
    (fun i => fullAdderSum (if h : i < k then a ⟨i, h⟩ else false)
      (if h : i < k then b ⟨i, h⟩ else false) (rippleCarry a b i)) fun i hik => by
        simp only [rippleAdd, dite_eq_left hik]
  have hs2 := sum_range_eq_val_equivFin a (fun i => if h : i < k then a ⟨i, h⟩ else false)
    fun i hik => by simp only [dite_eq_left hik]
  have hs3 := sum_range_eq_val_equivFin b (fun i => if h : i < k then b ⟨i, h⟩ else false)
    fun i hik => by simp only [dite_eq_left hik]
  rw [hs1, hs2, hs3] at haux
  simp only [Nat.cast_add] at haux
  have hcarry : ((if rippleCarry a b k then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k)) = 0 := by
    cases rippleCarry a b k <;> simp
  rw [hcarry, add_zero] at haux
  exact haux

/-- The `k`-bit ripple-carry adder on bit decompositions computes addition in `ZMod (2 ^ k)`. -/
theorem rippleAdd_equivZModPow2_symm {k : ℕ} (a b : ZMod (2 ^ k)) :
    rippleAdd ((BitString.equivZModPow2 k).symm a) ((BitString.equivZModPow2 k).symm b) =
      (BitString.equivZModPow2 k).symm (a + b) := by
  apply (BitString.equivZModPow2 k).injective
  rw [equivZModPow2_rippleAdd, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

end Cslib.BitString
