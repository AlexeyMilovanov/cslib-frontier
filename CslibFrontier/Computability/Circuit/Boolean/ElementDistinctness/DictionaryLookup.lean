/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CompareSwap
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.TaggedVolume
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.ColumnSort
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.SortForward
import CslibFrontier.Computability.Circuit.Frontier.Compiler.TablePowerSorting
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Batched reads from a fixed dictionary of tables

A query consists of a fixed code for a table and an input to that table. One sorting
construction realizes the product of the selected entries. A marker gives padding rows
weight one, so the existing batch interpolation handles any number of queries.

If single tagged verification fails the eventual power-of-logarithm lower bound, then
for each positive overhead exponent there are arbitrarily large sorter widths at which
the same construction works for every dictionary, code assignment and batch length.
Each query can read an arbitrary set of positions of a common tape, with repeats.

This is a dictionary-lookup step toward the many-list argument of
[OpenAI2026MatrixExponentNineFourths]. The released companion
(`openai/math` at revision `3344da59991ed94f9ba711217b29c1d760badfa6`,
`OAI.LinearAlgebra.MatrixExponent.BatchDescent.Compilation`, `batch_tape`)
also groups reads from a fixed dictionary. Here the exact output is the product
of the queried weights, and the budget counts all vertices and wires of the
trivalent lookup network.
-/

namespace Cslib.Circuits.Boolean

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.Compiler

/-- Evaluate several entries of a shared dictionary with sorting graphs.
Each query has a fixed table code and a varying entry index. Unused rows in the
last sorter block are filled with a query of weight one. -/
public theorem exists_dictionaryProduct_of_sorter {R : Type} [CommSemiring R] {a l b k s : ℕ}
    (hwidth : l + b < a)
    (hs : HasGraphNetwork R
      (@sortRecordBits (2 ^ (a + 1)) (a + (1 + (a + 1))) (lexOrder _)) s)
    (table : BitString l → BitString b → R) (code : Fin k → BitString l) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin k × Fin b) V E), N.Trivalent ∧
        N.volume ≤ (k ⌈/⌉ 2 ^ a) * (9 * s + 2200 * 2 ^ a * (a + 1)) ∧
        ∀ x, N.contraction x = ∏ i : Fin k, table (code i) (fun j => x (i, j)) := by
  classical
  let bit := Fin.castLEEmb hwidth.le
  let live : Fin a := ⟨l + b, hwidth⟩
  let ports :=
    (Function.Embedding.refl (Fin k)).prodMap ((Fin.natAddEmb l (m := b)).trans bit)
  let pad (p : Fin k × Fin a) : Bool :=
    if h : p.2.val < l then code p.1 ⟨p.2.val, h⟩ else decide (p.2 = live)
  let weight (z : BitString a) : R :=
    if z live then table (BitString.fstBits (z ∘ bit)) (BitString.sndBits (z ∘ bit)) else 1
  obtain ⟨V, E, _, _, _, A, hA, hsA, hxA⟩ := exists_tablePower_of_sorter hs weight
  let : Nonempty V := ⟨A.site (⟨0, Nat.two_pow_pos a⟩, live)⟩
  obtain ⟨W, F, _, _, _, D, hD, hDv, hDx⟩ := A.exists_batch_of_isUnit hA (Nat.two_pow_pos a) k
    weight (fun _ => false) (by simp [weight]) hxA
  obtain ⟨M, _, _, hM, hMv, hMx⟩ := D.exists_pin hD ports pad
  refine ⟨W, F, inferInstance, inferInstance, inferInstance, M, hM,
    hMv.trans (hDv.trans (Nat.mul_le_mul_left _ hsA)), fun x => ?_⟩
  rw [hMx, hDx]
  apply Finset.prod_congr rfl
  intro i _
  let z := Function.extend ports x pad
  have hm : z (i, live) = true := by
    have h : (i, live) ∉ Set.range ports := by
      rintro ⟨⟨r, j⟩, h⟩
      have h' : l + (j : ℕ) = l + b := congrArg (fun p : Fin k × Fin a => p.2.val) h
      omega
    change Function.extend ports x pad (i, live) = _
    rw [Function.extend_apply' _ _ _ h]
    have hn : ¬ (live : ℕ) < l := by
      dsimp [live]
      omega
    simp [pad, hn]
  change weight (fun j => z (i, j)) = _
  simp only [weight, hm, ite_true]
  congr 1
  · funext j
    rw [BitString.fstBits_apply]
    have hn : (i, bit (Fin.castAdd b j)) ∉ Set.range ports := by
      rintro ⟨⟨r, p⟩, h'⟩
      have h'' : l + p.val = j.val := congrArg (fun p : Fin k × Fin a => p.2.val) h'
      omega
    change Function.extend ports x pad (i, bit (Fin.castAdd b j)) = _
    rw [Function.extend_apply' _ _ _ hn]
    simp [pad, bit, j.isLt]
  · funext j
    rw [BitString.sndBits_apply]
    exact ports.injective.extend_apply x pad (i, j)

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Cslib Cslib.Circuits.Frontier Cslib.Circuits.Frontier.Compiler Filter

open scoped Classical in
/-- If single tagged verifiers fail the power-of-logarithm lower bound, then arbitrarily large
sorting widths support a common dictionary for every admitted payload width and batch size.
The tape read map may route any tape position to several query bits. The volume bound includes
the cost of this wiring. -/
public theorem frequently_dictionaryProduct_of_not_taggedPermutationHard {R : Type} [CommSemiring R]
    (h : ¬ TaggedPermutationHard R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ a : ℕ in atTop, ∀ l b k : ℕ, l + b < a →
      ∀ (table : BitString l → BitString b → R) (code : Fin k → BitString l)
        (I : Type) [Finite I] (read : Fin k × Fin b → I),
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
        (N : OpenBitNetwork R I V E), N.Trivalent ∧
          (N.volume : ℝ) ≤ 6 * Nat.card I + 11 * (k : ℝ) * b +
            126346 * (k + (2 : ℝ) ^ a) * (a + 1) * ((a : ℝ) + 1) ^ ε ∧
          ∀ x, N.contraction x = ∏ i : Fin k, table (code i) (fun j => x (read (i, j))) := by
  classical
  have bad : ∃ᶠ w : ℕ in atTop,
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
        (N : OpenBitNetwork R (RoutingBit w) V E), N.Trivalent ∧
        (∀ z, N.contraction z = if TaggedPermutation z then 1 else 0) ∧
        (N.volume : ℝ) < (2 ^ w * w : ℕ) * (w : ℝ) ^ ε := by
    by_contra hn
    apply h
    unfold TaggedPermutationHard
    refine ⟨ε, hε, ?_⟩
    filter_upwards [Filter.not_frequently.mp hn] with w hw V E _ _ _ N hN hNx
    by_contra! hlt
    exact hw ⟨V, E, inferInstance, inferInstance, inferInstance, N, hN, hNx, hlt⟩
  rw [Filter.frequently_atTop] at bad ⊢
  intro bound
  obtain ⟨w, hw, V, E, _, _, _, N, hN, hNx, hv⟩ := bad (bound + 1)
  cases w with
  | zero => omega
  | succ a =>
    refine ⟨a, by omega, fun l b k hwidth table code I _ read => ?_⟩
    have hrs := hasGraphNetwork_sort_of_single_tagged N hN hNx
    have he : (a + 1) + (a + 1) = a + (1 + (a + 1)) := by omega
    let s := 6897 * N.volume
    have hs : HasGraphNetwork R
        (@sortRecordBits (2 ^ (a + 1)) (a + (1 + (a + 1))) (lexOrder _)) s := by
      exact Eq.mp (congrArg (fun k => HasGraphNetwork R
        (@sortRecordBits (2 ^ (a + 1)) k (lexOrder k)) s) he) hrs
    obtain ⟨W, G, _, _, _, M, hM, hMv, hMx⟩ :=
      exists_dictionaryProduct_of_sorter hwidth hs table code
    obtain ⟨U, J, _, _, _, D, hD, hDv, hDx⟩ :=
      (HasGraphNetwork.wiring (R := R) read).exists_pullback M hM
    refine ⟨U, J, inferInstance, inferInstance, inferInstance, D, hD, ?_,
      fun x => (hDx x).trans (hMx (x ∘ read))⟩
    have hpow : 1 ≤ ((a : ℝ) + 1) ^ ε :=
      Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg a)) hε.le
    have hv' : (N.volume : ℝ) <
        2 * (2 : ℝ) ^ a * ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ ε := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, pow_succ',
        mul_assoc] using hv
    have hsort : 9 * (6897 * (N.volume : ℝ)) + 2200 * 2 ^ a * (a + 1 : ℝ) ≤
        126346 * (2 : ℝ) ^ a * ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ ε := by
      calc
        _ ≤ 9 * (6897 * (2 * 2 ^ a * ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ ε)) +
            (2200 * 2 ^ a * ((a : ℝ) + 1)) * ((a : ℝ) + 1) ^ ε :=
          add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hpow)
        _ = _ := by ring
    let blocks := k ⌈/⌉ 2 ^ a
    have hblocksNat : blocks * 2 ^ a ≤ k + 2 ^ a :=
      (Nat.ceilDiv_mul_lt (Nat.two_pow_pos a)).le
    have hblocks : (blocks : ℝ) * (2 : ℝ) ^ a ≤ k + (2 : ℝ) ^ a := by
      exact_mod_cast hblocksNat
    have lookupBound : (M.volume : ℝ) ≤
        126346 * (k + (2 : ℝ) ^ a) * (a + 1) * ((a : ℝ) + 1) ^ ε := by
      calc
        _ ≤ (blocks : ℝ) * (9 * (6897 * N.volume) + 2200 * 2 ^ a * (a + 1 : ℝ)) := by
          dsimp [blocks, s] at *
          exact_mod_cast hMv
        _ ≤ (blocks : ℝ) * (126346 * (2 : ℝ) ^ a * (a + 1) * ((a : ℝ) + 1) ^ ε) :=
          mul_le_mul_of_nonneg_left hsort (by positivity)
        _ = 126346 * ((blocks : ℝ) * (2 : ℝ) ^ a) * (a + 1) * ((a : ℝ) + 1) ^ ε := by ring
        _ ≤ _ := by gcongr
    have wireBound : (D.volume : ℝ) + (k : ℝ) * b ≤
        3 * (2 * (Nat.card I : ℝ) + 4 * ((k : ℝ) * b)) + M.volume := by
      simp only [Nat.card_prod, Nat.card_fin] at hDv
      exact_mod_cast hDv
    linarith

end Cslib.Circuits.Boolean.ElementDistinctness
