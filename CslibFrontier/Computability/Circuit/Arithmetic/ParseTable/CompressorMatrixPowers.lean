/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Binary power tables for compressor multiplicities

A public row stores one matrix per exponent bit. A private tally selects the
nonzero bits in each row. Summing the weights of paths through the selected
matrices evaluates the compressor monomial without enumerating the prime field.

## Main definitions

* `powers` builds one row of `table`. The function `select` reads the low bits
  of the exponent, and `paths` counts walks through the selected matrices.

## Main results

* `powers_length` and `powers_lt` bound the table size and its entries.
* `paths_cons` expands one step of the path count.
* `paths_eq` identifies that count modulo a nonzero modulus with an ordered matrix product.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

variable {p d s : ℕ}

/-- For each successive bit position store the least representatives of the
entries of the corresponding power. -/
def powers (A : Matrix (Fin d) (Fin d) (ZMod p)) : ℕ → List (Matrix (Fin d) (Fin d) ℕ)
  | 0 => []
  | b + 1 => A.map ZMod.val :: powers (A ^ 2) b

/-- Read an exponent from low bit to high bit. -/
def select {α : Type} : List α → ℕ → List α
  | [], _ => []
  | a :: l, n => if n % 2 = 1 then a :: select l (n / 2) else select l (n / 2)

/-- All scalar rows are fixed independently of the exponents. -/
def table (A : Fin s → Matrix (Fin d) (Fin d) (ZMod p)) (bits : ℕ) :
    Fin s → List (Matrix (Fin d) (Fin d) ℕ) :=
  fun i => powers (A i) bits

/-- All accepting paths from one matrix index to another, with natural multiplicities. -/
def paths (l : List (Matrix (Fin d) (Fin d) ℕ)) (i j : Fin d) : ℕ :=
  l.prod i j

theorem paths_cons (a : Matrix (Fin d) (Fin d) ℕ)
    (l : List (Matrix (Fin d) (Fin d) ℕ)) (i j : Fin d) :
    paths (a :: l) i j = ∑ k, a i k * paths l k j := by
  rw [paths, List.prod_cons, Matrix.mul_apply]
  rfl

theorem powers_length (A : Matrix (Fin d) (Fin d) (ZMod p)) (b : ℕ) :
    (powers A b).length = b := by
  induction b generalizing A with
  | zero => rfl
  | succ b ih => simp [powers, ih]

variable [NeZero p]

theorem powers_lt (A : Matrix (Fin d) (Fin d) (ZMod p)) (b : ℕ)
    {m} (hm : m ∈ powers A b) (i j : Fin d) : m i j < p := by
  induction b generalizing A with
  | zero => simp [powers] at hm
  | succ b ih =>
    rw [powers, List.mem_cons] at hm
    rcases hm with rfl | h
    · exact ZMod.val_lt _
    · exact ih _ h

private theorem select_prod (A : Matrix (Fin d) (Fin d) (ZMod p)) (b n : ℕ)
    (h : n < 2 ^ b) :
    (Nat.castRingHom (ZMod p)).mapMatrix (select (powers A b) n).prod = A ^ n := by
  induction b generalizing A n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [powers, select, this]
  | succ b ih =>
    rw [pow_succ] at h
    have hh : n / 2 < 2 ^ b := by omega
    rw [powers, select]
    split
    · rw [List.prod_cons, map_mul, ih _ _ hh, ← pow_mul]
      have ha : (Nat.castRingHom (ZMod p)).mapMatrix (A.map ZMod.val) = A := by
        ext i j
        exact ZMod.natCast_zmod_val _
      rw [ha, ← pow_succ', show 2 * (n / 2) + 1 = n by omega]
    · rw [ih _ _ hh, ← pow_mul, show 2 * (n / 2) = n by omega]

/-- Counting paths using only the precomputed powers gives the required entry
of the ordered product modulo the descent prime. -/
theorem paths_eq (A : Fin s → Matrix (Fin d) (Fin d) (ZMod p)) (b : ℕ)
    (t : Fin s → ℕ) (ht : ∀ i, t i < 2 ^ b) (i j : Fin d) :
    (paths (List.ofFn (fun k => select (table A b k) (t k))).flatten i j : ZMod p) =
      (List.ofFn fun k => A k ^ t k).prod i j := by
  unfold paths
  change (Nat.castRingHom (ZMod p)).mapMatrix
    (List.ofFn (fun k => select (table A b k) (t k))).flatten.prod i j = _
  rw [List.prod_flatten, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, table, select_prod _ _ _ (ht _)]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
