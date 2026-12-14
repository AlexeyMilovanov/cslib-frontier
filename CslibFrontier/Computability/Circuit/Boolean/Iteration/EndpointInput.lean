/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.InputTime
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.EndpointCheckpoints
import CslibFrontier.Computability.Circuit.Boolean.BinaryField
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Label
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Ranked
import CslibFrontier.Computability.Circuit.Boolean.Iteration.ResidueAdd
import CslibFrontier.Computability.Circuit.Boolean.Iteration.SparseLookup
import CslibFrontier.Computability.Circuit.Boolean.Minterms
import CslibFrontier.Computability.Circuit.Boolean.Word.Rewire
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.CycleBlocks
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.ForestIntervals
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.KWiseIndependent.Minwise
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Synthesis
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Endpoint-checkpoint circuits for fixed and binary-input powers

This module proves square-root circuit-size bounds for iterating an arbitrary `n`-bit Boolean
transition circuit `c` of size `s` on `N = 2 ^ n` states, both for fixed exponents and for live
`m`-bit binary input exponents, charging all NOT, AND, OR, and constant gates:

* **Tradeoff balancing:** optimizes integer window lengths `L` against the dense full-lookup cap
  `19 * 2 ^ n` for fixed powers (`exists_circuit_of_endpoint_tradeoff`) and live input times
  (`exists_inputTime_of_endpoint_tradeoff`).
* **Fixed powering by endpoint checkpoints:** a five-wise independent quartic ranking in a binary
  field yields a quadratic-size rank circuit with a sparse endpoint-checkpoint set across all
  orbits (`exists_endpointRank`), giving `O(min(N, √(N (s + (n + 1)²))))` fixed-power circuits
  (`fixed_power_endpoint_tradeoff`, `fixed_power_endpoint`).
* **Live-time branch circuits:** handles short times and short returns from a single `2 * K`-step
  prefix (`LiveShortReady`, `live_short_circuit`), cyclic targets via streaming remainder and
  power-of-two sampled cycle markers (`exists_checkpointCyclePower`), and transient targets via
  Reitwiessner's ancestry-and-depth selection rule [Reitwiessner2026InputTime] implemented with
  shared half-word decoders (`transient_window_circuit`).
* **Input-time endpoint powering:** combines the least-rank prefix scan with the short, transient,
  and cyclic branches to obtain one circuit of size
  `O(min(N, √(N (s + (n + 1)²))) + n * m)` for all `m`-bit input times
  (`input_time_endpoint_tradeoff`, `input_time_endpoint`). This size-dependent bound is an original
  result of this development; circuits are nonuniform in the transition.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.LiveShortReady`: predicate for input-time queries answered by
  the `2 * K`-step prefix directly or via a short return.

## Main results

* `Cslib.Circuits.Boolean.Iteration.exists_circuit_of_endpoint_tradeoff`,
  `Cslib.Circuits.Boolean.Iteration.exists_inputTime_of_endpoint_tradeoff`: balancing window
  length against the dense full-lookup cap.
* `Cslib.Circuits.Boolean.Iteration.exists_endpointRank`,
  `Cslib.Circuits.Boolean.Iteration.fixed_power_endpoint_tradeoff`,
  `Cslib.Circuits.Boolean.Iteration.fixed_power_endpoint`: fixed-power square-root circuit bounds
  by endpoint checkpoints.
* `Cslib.Circuits.Boolean.Iteration.injective_of_not_liveShortReady`,
  `Cslib.Circuits.Boolean.Iteration.live_short_circuit`: short-prefix and short-return branch.
* `Cslib.Circuits.Boolean.Iteration.exists_checkpointCyclePower`: cyclic-target branch from
  hardwired checkpoints.
* `Cslib.Circuits.Boolean.Iteration.transient_window_circuit`: transient-target branch from a
  checkpoint forest.
* `Cslib.Circuits.Boolean.Iteration.input_time_endpoint_tradeoff`,
  `Cslib.Circuits.Boolean.Iteration.input_time_endpoint`: square-root circuit bounds for live
  `m`-bit binary input exponents.
-/

public section

/-! ### Balancing a linear table against orbit length -/

section

namespace Cslib.Circuits.Boolean.Iteration

/-- The shared half-word decoder fits under twice the geometric mean whenever the step cost
is positive. -/
private theorem halfWord_le_sqrt {n a : ℕ} (ha : 0 < a) :
    (2 : ℝ) ^ ((n + 1) / 2) ≤ 2 * Real.sqrt ((2 : ℝ) ^ n * a) := by
  have hpow : (2 ^ ((n + 1) / 2) : ℕ) ^ 2 ≤ 2 * 2 ^ n := calc
    _ = 2 ^ (((n + 1) / 2) * 2) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by lia)
    _ = _ := by rw [pow_succ, Nat.mul_comm]
  have hpow' : ((2 : ℝ) ^ ((n + 1) / 2)) ^ 2 ≤ 2 * 2 ^ n := by exact_mod_cast hpow
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * a := by
    simpa using mul_le_mul_of_nonneg_left ha' (show 0 ≤ (2 : ℝ) ^ n by positivity)
  have hz := Real.sq_sqrt (show 0 ≤ (2 : ℝ) ^ n * a by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith

private theorem exists_endpointBudget_le {n a : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 2 ^ n ∧
      (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) : ℕ) ≤
        (5 : ℝ) * Real.sqrt ((2 : ℝ) ^ n * a) := by
  obtain ⟨L, hL, hLN, h⟩ := exists_le_add_add_two_mul_sqrt a 1 (2 ^ n) (2 ^ n)
    (by decide) ha le_rfl (by positivity)
  have haN' : (a : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast haN
  have haZ : (a : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n * a) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
  have hhalf := halfWord_le_sqrt (n := n) ha
  refine ⟨L, hL, hLN, ?_⟩
  push_cast at h ⊢
  simp only [one_mul] at h
  rw [mul_comm (L : ℝ)]
  linarith

/-- A full lookup has at most `19 * 2 ^ n` gates, including constants, at every width. -/
private theorem exists_denseLookup {n : ℕ} (f : BitString n → BitString n) :
    ∃ d : Circuit signature n n, d.Computes interpretation f ∧ d.size ≤ 19 * 2 ^ n := by
  obtain ⟨d, hd, hs⟩ := exists_sparseLookup Finset.univ f
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show (n + 1) / 2 ≤ n by lia)
  refine ⟨d, fun _ => hd (by simp), ?_⟩
  simp only [Finset.card_univ, BitString.card] at hs
  lia

/-- Optimize an endpoint tradeoff for an `n`-bit map with positive per-step cost `a`.
The direct full table gives the dense cap at every width. -/
theorem exists_circuit_of_endpoint_tradeoff {n a C : ℕ} (f : BitString n → BitString n)
    (ha : 0 < a) (tradeoff : ∀ L : ℕ, 0 < L → L ≤ 2 ^ n →
      ∃ d : Circuit signature n n, d.Computes interpretation f ∧
        d.size ≤ C * (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2))) :
    ∃ d : Circuit signature n n, d.Computes interpretation f ∧
      (d.size : ℝ) ≤ max 19 (5 * (C : ℝ)) *
        min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * a)) := by
  by_cases haN : a ≤ 2 ^ n
  · obtain ⟨L, hL, hLN, hopt⟩ := exists_endpointBudget_le ha haN
    obtain ⟨d, hd, hs⟩ := tradeoff L hL hLN
    refine ⟨d, hd, ?_⟩
    have haN' : (a : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast haN
    have hz : Real.sqrt ((2 : ℝ) ^ n * a) ≤ (2 : ℝ) ^ n :=
      (Real.sqrt_le_left (by positivity)).mpr (by rw [sq]; gcongr)
    rw [min_eq_right hz]
    calc
      _ ≤ (C : ℝ) * (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) : ℕ) := by exact_mod_cast hs
      _ ≤ C * (5 * Real.sqrt ((2 : ℝ) ^ n * a)) := by gcongr
      _ = (5 * C) * Real.sqrt ((2 : ℝ) ^ n * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  · obtain ⟨d, hd, hs⟩ := exists_denseLookup f
    refine ⟨d, hd, ?_⟩
    have hNa : (2 : ℝ) ^ n ≤ a := by exact_mod_cast (Nat.le_of_not_ge haN)
    have hz : (2 : ℝ) ^ n ≤ Real.sqrt ((2 : ℝ) ^ n * a) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
    rw [min_eq_left hz]
    calc
      _ ≤ 19 * (2 : ℝ) ^ n := by exact_mod_cast hs
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem succ_sq_le_three_mul_two_pow : ∀ n : ℕ, (n + 1) ^ 2 ≤ 3 * 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have h := succ_sq_le_three_mul_two_pow (n + 2)
    calc
      _ ≤ 2 * ((n + 2) + 1) ^ 2 := by ring_nf; lia
      _ ≤ 2 * (3 * 2 ^ (n + 2)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_succ 2 (n + 2)]; ring

/-- Balance the live-power tradeoff, retaining the additive cost of reading the time.
Above the dense threshold, replace the transition circuit by a full lookup before applying the
one-step tradeoff. -/
theorem exists_inputTime_of_endpoint_tradeoff {n : ℕ} (c : Circuit signature n n) (m C : ℕ)
    (tradeoff : ∀ (g : Circuit signature n n) (L : ℕ), 0 < L → L ≤ 2 ^ n →
      ∃ d : Circuit signature (n + m) n, d.Computes interpretation
        (inputTimeIterate (g.eval interpretation) m) ∧
        d.size ≤ C * (L * (g.size + (n + 1) ^ 2) + 2 ^ n / L + 2 ^ ((n + 1) / 2) +
          (n + 1) * (m + 1))) :
    ∃ d : Circuit signature (n + m) n,
      d.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      (d.size : ℝ) ≤ (32 * C) *
        (min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * (c.size + (n + 1) ^ 2 : ℕ))) + n * m) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨Circuit.wiring signature Fin.elim0, fun _ => funext fun i => i.elim0, ?_⟩
    rw [Circuit.size_wiring, Nat.cast_zero]
    positivity
  have hnpos := Nat.pos_of_ne_zero hn
  let a := c.size + (n + 1) ^ 2
  let z := Real.sqrt ((2 : ℝ) ^ n * a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hnoise : (n + 1) * (m + 1) ≤ 2 * (n * m) + (n + 1) := by
    have h := Nat.le_mul_of_pos_left m hnpos
    nlinarith
  by_cases hsmall : a ≤ 2 ^ n
  · have hsmall' : (a : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hsmall
    have haz : (a : ℝ) ≤ z := Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
    have hzN : z ≤ (2 : ℝ) ^ n :=
      (Real.sqrt_le_left (by positivity)).mpr (by rw [sq]; gcongr)
    obtain ⟨L, hL, hLN, hbudget⟩ := exists_endpointBudget_le ha hsmall
    obtain ⟨d, hd, hs⟩ := tradeoff c L hL hLN
    refine ⟨d, hd, ?_⟩
    change (d.size : ℝ) ≤ (32 * C) * (min ((2 : ℝ) ^ n) z + n * m)
    rw [min_eq_right hzN]
    have hbase : n + 1 ≤ a := by dsimp [a]; nlinarith
    have hnoise' : ((n + 1) * (m + 1) : ℕ) ≤ (2 : ℝ) * (n * m) + a := by
      exact_mod_cast hnoise.trans (Nat.add_le_add_left hbase _)
    have hsum : (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) + (n + 1) * (m + 1) : ℕ) ≤
        (32 : ℝ) * (z + n * m) := by
      rw [Nat.cast_add]
      change (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) : ℕ) ≤ (5 : ℝ) * z at hbudget
      have hz : 0 ≤ z := Real.sqrt_nonneg _
      nlinarith [show 0 ≤ (n : ℝ) * m by positivity]
    calc
      _ ≤ (C : ℝ) * (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) + (n + 1) * (m + 1) : ℕ) := by
        exact_mod_cast hs
      _ ≤ C * (32 * (z + n * m)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hNa : (2 : ℝ) ^ n ≤ a := by exact_mod_cast (Nat.le_of_not_ge hsmall)
    have hNz : (2 : ℝ) ^ n ≤ z := Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
    obtain ⟨g, hg, hsize⟩ := exists_denseLookup (c.eval interpretation)
    obtain ⟨d, hd, hs⟩ := tradeoff g 1 (by decide) Nat.one_le_two_pow
    have he : g.eval interpretation = c.eval interpretation := funext hg
    refine ⟨d, he ▸ hd, ?_⟩
    change (d.size : ℝ) ≤ (32 * C) * (min ((2 : ℝ) ^ n) z + n * m)
    rw [min_eq_left hNz]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show (n + 1) / 2 ≤ n by lia)
    have hsquare := succ_sq_le_three_mul_two_pow n
    have hsucc : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hbudget : 1 * (g.size + (n + 1) ^ 2) + 2 ^ n / 1 + 2 ^ ((n + 1) / 2) +
        (n + 1) * (m + 1) ≤ 32 * (2 ^ n + n * m) := by simp only [one_mul, Nat.div_one]; lia
    have h := hs.trans (Nat.mul_le_mul_left C hbudget)
    rw [← Nat.mul_assoc, Nat.mul_comm C 32] at h
    exact_mod_cast h

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Square-root fixed powering by endpoint checkpoints -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.FunctionalGraph Cslib.Probability

/-- One quadratic-size rank circuit simultaneously gives a sparse set of endpoint checkpoints
for *all* orbits of `f`. Bit strings are compared in the scan's lexicographic order. -/
theorem exists_endpointRank {n : ℕ} (hn : n ≠ 0) (f : BitString n → BitString n)
    {L : ℕ} (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ (q : Circuit signature n n) (H : Finset (BitString n)),
      q.size ≤ n + 5 * (13 * n ^ 2 + 8 * n) ∧ H.card * L ≤ 512 * 2 ^ n ∧
        ∀ x, x ∈ H ↔ IsEndpointCheckpoint f (fun z => toLex (q.eval interpretation z)) L x := by
  classical
  let B := BinaryField.equivBits hn
  let order := (Fintype.orderIsoFinOfCardEq (Lex (BitString n)) (k := 2 ^ n)
    (Fintype.card_congr (toLex : BitString n ≃ Lex (BitString n)).symm |>.trans
      (BitString.card (n := n)))).symm
  let e := B.toEquiv.trans (toLex.trans order.toEquiv)
  have hh := ((isKWiseIndependentHash_polynomialHash (F := BinaryField n) 5).comp
    B.symm.injective).map_equiv e
  let w (x : BitString n) (j : Fin (L + 1)) := f^[j.val] x
  obtain ⟨coeff, hcount⟩ := hh.exists_card_endpoint_min_le w hL hLN
  obtain ⟨q, hq, hs⟩ := exists_binaryFieldPolynomial_circuit hn coeff
  let rank (x : BitString n) := toLex (q.eval interpretation x)
  have hr (x : BitString n) : e (polynomialHash coeff (B.symm x)) = order (rank x) :=
    congrArg (fun y => order (toLex y)) (hq x).symm
  rw [BitString.card] at hcount
  refine ⟨q, _, hs, hcount, fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr, OrderIso.le_iff_le,
    w, Fin.val_zero, Function.iterate_zero_apply, Fin.val_last, IsEndpointCheckpoint, rank]

/-- At window length `L`, the local walk costs `O(L * (s + n²))` gates and its one lookup costs
`O(2^n / L + 2^⌈n/2⌉)` gates. -/
theorem fixed_power_endpoint_tradeoff {n : ℕ} (c : Circuit signature n n) (T L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature n n, out.Computes interpretation (c.eval interpretation)^[T] ∧
      out.size ≤ 1600 * (L * (c.size + (n + 1) ^ 2) + 2 ^ n / L + 2 ^ ((n + 1) / 2)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨out, hc, hs⟩ := exists_sparseLookup Finset.univ (c.eval interpretation)^[T]
    exact ⟨out, fun x => hc (Finset.mem_univ x), by simp at hs; lia⟩
  let f := c.eval interpretation
  obtain ⟨q, H, hq, hsize, hH⟩ := exists_endpointRank hn f hL hLN
  obtain ⟨p, hp, hpSize⟩ := exists_sparseLookup H f^[T - 2 * L]
  have hcover (x : BitString n) (_ : x ∈ (Set.univ : Set _))
      (hi : Function.Injective (fun i : Fin (2 * L) => f^[i.val] x)) (i : Fin (2 * L))
      (hm : ∀ j : Fin (2 * L), toLex (q.eval interpretation (f^[i.val] x)) ≤
        toLex (q.eval interpretation (f^[j.val] x))) :
      f^[if i.val < L then i.val else i.val - L] x ∈ (H : Set _) :=
    (hH _).mpr (isEndpointCheckpoint_of_min f _ hi i hm)
  obtain ⟨out, ho, hout⟩ := fixed_power_of_ranked_checkpoints c q p Set.univ H T L hL hcover hp
  refine ⟨out, (out.computesOn_univ_iff _ _).mp ho, hout.trans ?_⟩
  have hcard : H.card ≤ 512 * (2 ^ n / L + 1) := by
    apply Nat.le_of_lt
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    nlinarith [Nat.lt_mul_div_succ (2 ^ n) hL]
  have hlocal : 2 * (3 * c.size + q.size + 16 * n + 18 * n + 3) ≤
      160 * (c.size + (n + 1) ^ 2) := by nlinarith
  have hhalf : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
  nlinarith [Nat.mul_le_mul_left L hlocal]

/-- Every fixed power of an arbitrary `n`-bit transition circuit has size at most
`8000 * min (2^n) (√(2^n * (s + (n+1)^2)))`, independently of the exponent. -/
theorem fixed_power_endpoint {n : ℕ} (c : Circuit signature n n) (T : ℕ) :
    ∃ out : Circuit signature n n, out.Computes interpretation (c.eval interpretation)^[T] ∧
      (out.size : ℝ) ≤ 8000 * min ((2 : ℝ) ^ n)
        (Real.sqrt ((2 : ℝ) ^ n * (c.size + (n + 1) ^ 2 : ℕ))) := by
  convert exists_circuit_of_endpoint_tradeoff ((c.eval interpretation)^[T])
    (show 0 < c.size + (n + 1) ^ 2 by positivity) (fixed_power_endpoint_tradeoff c T) using 4
  norm_num

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Input-time queries with a short prefix or short return -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Function FunctionalGraph

variable {a n m w K : ℕ}

/-- The prefix answers this input-time query directly or contains a full return from time `K`. -/
@[expose]
def LiveShortReady (f : BitString n → BitString n) (K : ℕ) (x : BitString n) (t : ℕ) : Prop :=
  t < K ∨ ∃ j : Fin K, f^[j.val + 1] (f^[K] x) = f^[K] x

/-- If the short-query branch is unavailable, the orbit has a simple prefix of length `K`. -/
theorem injective_of_not_liveShortReady {f : BitString n → BitString n} {x : BitString n}
    {t : ℕ} (h : ¬ LiveShortReady f K x t) :
    Function.Injective (fun j : Fin K => f^[j.val] x) :=
  injective_of_no_return_period f x (fun e => h (.inr e))

private theorem shortLength_of_return (f : BitString n → BitString n) (z : BitString n)
    (hKw : K < 2 ^ w) (hr : ∃ j : Fin K, f^[j.val + 1] z = z) :
    let p := (shortLength (w := w) f K z).toNat
    0 < p ∧ p ≤ K ∧ f^[p] z = z := by
  obtain ⟨j, hj⟩ := hr
  have hp := mk_mem_periodicPts (Nat.succ_pos j.val) (show IsPeriodicPt f _ z from hj)
  have hm := cycleLength_eq_minimalPeriod_of_mem_periodicPts f hp
  have hK : cycleLength f z ≤ K := by
    rw [hm]
    exact (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j.val) hj).trans j.isLt
  simp only [shortLength_eq f K hp hK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hK.trans_lt hKw)]
  exact ⟨cycleLength_pos f z, hK, hm ▸ isPeriodicPt_minimalPeriod f z⟩

private theorem shortLength_of_no_return (f : BitString n → BitString n) (z : BitString n)
    (hr : ¬ ∃ j : Fin K, f^[j.val + 1] z = z) : shortLength (w := w) f K z = 0 := by
  have hz (i : Fin (K + 1)) : decide (0 < i.rev.val ∧ f^[i.rev.val] z = z) = false :=
    decide_eq_false fun ⟨hp, he⟩ =>
      let ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      hr ⟨⟨j, by omega⟩, hj ▸ he⟩
  unfold shortLength firstIndex chooseFirst
  have he : (fun _ : Fin w => false) = fun i => (0 : BitVec w).getLsbD i.val :=
    funext fun _ => BitVec.getLsbD_zero.symm
  rw [chooseRecord_of_forall_eq_false _ _ _ hz, he, BitString.equivBitVec_getLsbD]

private theorem synthesis_time_lt (s : Set (BooleanFunction a)) (bits : BitString a → BitString m)
    (hb : wires bits ⊆ s) (hc : ∀ b : Bool, (fun _ : BitString a => b) ∈ s) (K : ℕ) :
    Synthesis interpretation s {fun x => decide ((BitString.equivBitVec (bits x)).toNat < K)}
      (5 * m + 2) := by
  by_cases hk : K < 2 ^ m
  · have h := Synthesis.word_ult (s := s) (fun x => BitString.equivBitVec (bits x))
      (fun _ => BitVec.ofNat m K)
      (fun i => by simpa only [BitString.getLsbD_equivBitVec] using hb ⟨i, rfl⟩) (fun _ => hc _)
    simpa only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] using h
  · have h (x : BitString a) : (BitString.equivBitVec (bits x)).toNat < K :=
      (BitString.equivBitVec (bits x)).isLt.trans_le (le_of_not_gt hk)
    simpa only [h, decide_true] using
      (Synthesis.of_mem (I := interpretation) (hc true)).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le (5 * m + 2))

private theorem liveShortReady_iff (f : BitString n → BitString n) (x : BitString n) (t : ℕ)
    (hKw : K < 2 ^ w) :
    (decide (t < K) || !decide (shortLength (w := w) f K (f^[K] x) = 0)) = true ↔
      LiveShortReady f K x t := by
  simp only [LiveShortReady, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  by_cases hr : ∃ j : Fin K, f^[j.val + 1] (f^[K] x) = f^[K] x
  · exact ⟨fun _ => .inr hr, fun _ => .inr fun h => by
      simpa [h] using (shortLength_of_return f _ hKw hr).1⟩
  · simp only [shortLength_of_no_return f _ hr, not_true_eq_false, or_false, hr]

private theorem liveShortValue (f : BitString n → BitString n) (x : BitString n)
    (bits : BitString m) (hK : 0 < K) (hw : 2 * K ≤ 2 ^ w)
    (hready : LiveShortReady f K x (BitString.equivBitVec bits).toNat) :
    let d := shortLength (w := w) f K (f^[K] x)
    let index := periodicTimeIndex K d bits (decide ((BitString.equivBitVec bits).toNat < K))
    selectBits index (fun j : Fin (2 * K) => f^[j.val] x) =
      f^[(BitString.equivBitVec bits).toNat] x := by
  let t := (BitString.equivBitVec bits).toNat
  let d := shortLength (w := w) f K (f^[K] x)
  let index := periodicTimeIndex K d bits (decide (t < K))
  have hKw : K < 2 ^ w := by lia
  change selectBits index _ = f^[t] x
  by_cases ht : t < K
  · have he : index.toNat = t := by
      simp [index, periodicTimeIndex, ht, Nat.mod_eq_of_lt (ht.trans hKw), t]
    rw [selectBits_of_toNat_lt _ _ (by lia)]
    exact congrArg (f^[·] x) he
  · obtain ⟨hp, hpK, hret⟩ := shortLength_of_return f _ hKw (hready.resolve_left ht)
    have he : index.toNat = K + (t - K) % d.toNat := by
      simpa only [index, decide_eq_false ht] using
        toNat_periodicTimeIndex_long K d bits (le_of_not_gt ht) hp
          (by lia)
          (by lia)
    have hlt : index.toNat < 2 * K := by
      have := Nat.mod_lt (t - K) hp
      lia
    rw [selectBits_of_toNat_lt _ _ hlt]
    change f^[index.toNat] x = f^[t] x
    rw [he, Nat.add_comm K, iterate_add_apply, IsPeriodicPt.iterate_mod_apply hret,
      ← iterate_add_apply, Nat.sub_add_cancel (le_of_not_gt ht)]

/-- A joint circuit returns a ready bit followed by `n` state bits. Whenever the time is below
`K` or the orbit returns from its `K`-th state within `K` steps, the state bits give the input-time
iterate. The scan advances the circuit exactly `2 * K` times, and the cost of reading the
`m`-bit input time is additive. -/
theorem live_short_circuit (c : Circuit signature n n) (m K : ℕ) (hK : 0 < K)
    (hKn : K ≤ 2 * 2 ^ n) :
    ∃ out : Circuit signature (n + m) (1 + n),
      (∀ y : BitString (n + m),
        let x := fun i : Fin n => y (Fin.castAdd m i)
        let t := (BitString.equivBitVec (fun j : Fin m => y (Fin.natAdd n j))).toNat
        ((out.eval interpretation y (Fin.castAdd n 0) = true) ↔
          LiveShortReady (c.eval interpretation) K x t) ∧
        (LiveShortReady (c.eval interpretation) K x t →
          (fun i => out.eval interpretation y (Fin.natAdd 1 i)) =
            inputTimeIterate (c.eval interpretation) m y)) ∧
      out.size ≤ 2 * K * c.size + 1200 * (K + 1) * (n + 1) ^ 2 + 100 * (m + 1) * (n + 1) := by
  let w := n + 2
  let f := c.eval interpretation
  let x := fun y : BitString (n + m) => fun i : Fin n => y (Fin.castAdd m i)
  let bits := fun y : BitString (n + m) => fun i : Fin m => y (Fin.natAdd n i)
  let t := fun y => (BitString.equivBitVec (bits y)).toNat
  let last := fun y => f^[K] (x y)
  let period := fun y => shortLength (w := w) f K (last y)
  let short := fun y => decide (t y < K)
  let ready := fun y => short y || !decide (period y = 0)
  let index := fun y => periodicTimeIndex K (period y) (bits y) (short y)
  let rows := fun (j : Fin (2 * K)) y => f^[j.val] (x y)
  let answer := fun y => selectBits (index y) (fun j => rows j y)
  let packed := fun y => Fin.append (fun _ : Fin 1 => ready y) (answer y)
  let src : Set (BooleanFunction (n + m)) := inputs (n + m)
  have hx (i : Fin n) : (fun y => x y i) ∈ src := ⟨Fin.castAdd m i, rfl⟩
  have hb : wires bits ⊆ src := fun _ ⟨i, h⟩ => h ▸ ⟨Fin.natAdd n i, rfl⟩
  let b := ((Synthesis.Builder.start interpretation src).add
    (Synthesis.const false)).add (Synthesis.const true)
  have hc (v : Bool) : (fun _ : BitString (n + m) => v) ∈ b.wires := by
    cases v <;> synthesis_available
  let b := b.add (Synthesis.orbit c x (fun _ => by synthesis_available) (2 * K))
  have hs (j : ℕ) (hj : j ≤ 2 * K) (i : Fin n) : (fun y => f^[j] (x y) i) ∈ b.wires :=
    Or.inr (Synthesis.subset_stages _ hj ⟨i, rfl⟩)
  have hlast (j : Fin (K + 1)) (i : Fin n) : (fun y => f^[j.val] (last y) i) ∈ b.wires := by
    simpa only [last, ← iterate_add_apply] using hs (j.val + K) (by omega) i
  let b := b.add (synthesis_shortLength (w := w) b.wires f last K hlast
    (fun _ => by synthesis_available))
  let b := b.add (synthesis_time_lt b.wires bits (by synthesis_available)
    (fun _ => by synthesis_available) K)
  let b := b.add (Synthesis.word_eq_const period (fun _ => by synthesis_available) 0)
  let b := b.add ((Synthesis.of_mem (I := interpretation) (s := b.wires)
    (show (fun y => decide (period y = 0)) ∈ b.wires by synthesis_available)).not)
  let b := b.add ((Synthesis.of_mem (I := interpretation) (s := b.wires)
    (show short ∈ b.wires by synthesis_available)).or
    (Synthesis.of_mem (show (fun y => !decide (period y = 0)) ∈ b.wires by synthesis_available)))
  let b := b.add (synthesis_periodicTimeIndex b.wires K period bits short
    (by synthesis_available)
    (fun _ => by synthesis_available)
    (fun _ => by synthesis_available)
    (by synthesis_available))
  let b := b.add (Synthesis.selectBits index rows
    (fun _ => by synthesis_available)
    fun j i => by
      have h := hs j.val j.isLt.le i
      synthesis_available)
  have hpack : wires packed ⊆ b.wires := by
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases <;> simp only [packed, Fin.append_left, Fin.append_right] <;>
      synthesis_available
  have hw : 2 * K ≤ 2 ^ w := by
    change 2 * K ≤ 2 ^ (n + 2)
    rw [pow_add]
    omega
  obtain ⟨out, he, hsize⟩ := (b.finish hpack (k := 2 * K * c.size +
    1200 * (K + 1) * (n + 1) ^ 2 + 100 * (m + 1) * (n + 1)) (by
      dsimp +zetaDelta [Synthesis.Builder.start, Synthesis.Builder.add]
      ring_nf
      lia)).exists_circuit_outputs
  refine ⟨out, fun y => ?_, hsize⟩
  simp only [he y, packed, Fin.append_left, Fin.append_right]
  exact ⟨liveShortReady_iff (w := w) f (x y) (t y) (by lia),
    liveShortValue f (x y) (bits y) hK hw⟩

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Cyclic targets from hardwired checkpoints -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph Function

attribute [local instance] lexOrder

variable {a n : ℕ}

private theorem exists_markerPayload (f : BitString n → BitString n)
    (rows : Finset (BitString n × ℕ)) (hrows : ∀ row ∈ rows, row.2 < 2 ^ n)
    (B : ℕ) (s : Set (BooleanFunction a)) (rep : BitString a → BitString n)
    (address : BitString a → BitVec n) (hr : wires rep ⊆ s) (ha : wordWires address ⊆ s) :
    ∃ value : BitString a → BitString n,
      Synthesis interpretation s (wires value) (5 * rows.card + 24 * 2 ^ ((n + 1) / 2)) ∧
      ∀ x z j, (z, j) ∈ rows → rep x = z → (address x).toNat = j →
        value x = f^[j * B] z := by
  classical
  let e := Fintype.equivFin ↥rows
  let row (i : Fin (Fintype.card ↥rows)) := (e.symm i).val
  let repKey (i : Fin (Fintype.card ↥rows)) := (row i).1
  let blockKey (i : Fin (Fintype.card ↥rows)) :=
    BitString.equivBitVec.symm (BitVec.ofNat n (row i).2)
  let marked (i : Fin (Fintype.card ↥rows)) : BooleanFunction a :=
    fun x => decide (repKey i = rep x) &&
      decide (blockKey i = BitString.equivBitVec.symm (address x))
  let stored (i : Fin (Fintype.card ↥rows)) := f^[(row i).2 * B] (row i).1
  let value (x : BitString a) (bit : Fin n) :=
    decide (∃ i, marked i x = true ∧ stored i bit = true)
  have hr' := synthesis_tableMatches s rep hr repKey
  have hb' := synthesis_tableMatches s (fun x => BitString.equivBitVec.symm (address x)) ha blockKey
  let src := s ∪ (Set.range (fun j x => decide (repKey j = rep x)) ∪
    Set.range (fun j x => decide (blockKey j = BitString.equivBitVec.symm (address x))))
  have hm : Synthesis interpretation src (Set.range marked) (Fintype.card ↥rows) := by
    simpa using Synthesis.family (I := interpretation) (s := src) marked (fun _ => 1) fun j =>
      (Synthesis.of_mem (Or.inr (Or.inl ⟨j, rfl⟩))).and
        (Synthesis.of_mem (Or.inr (Or.inr ⟨j, rfl⟩)))
  have hv := synthesis_tablePayload (src ∪ Set.range marked) marked (fun j => Or.inr ⟨j, rfl⟩)
    stored
  refine ⟨value, ((hr'.union hb').trans (hm.trans hv)).mono
    Set.Subset.rfl Set.Subset.rfl ?_, ?_⟩
  · simp only [Fintype.card_coe]; omega
  · intro x z j hrow hrep haddr
    have match_iff (i) : marked i x = true ↔ row i = (z, j) := by
      have hbit : blockKey i = BitString.equivBitVec.symm (address x) ↔ (row i).2 = j := by
        rw [BitString.equivBitVec.symm.apply_eq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hrows _ (e.symm i).property), haddr]
      simp only [marked, Bool.and_eq_true, decide_eq_true_eq, hbit, hrep, repKey, Prod.ext_iff]
    funext bit
    have hi : row (e ⟨(z, j), hrow⟩) = (z, j) := congrArg Subtype.val (e.symm_apply_apply _)
    refine Bool.eq_iff_iff.mpr ?_
    simp only [value, decide_eq_true_eq, match_iff]
    exact ⟨fun ⟨i, hi, hb⟩ => by simpa [stored, hi] using hb,
      fun hb => ⟨_, hi, by simpa [stored, hi] using hb⟩⟩

/-- Select a cycle marker by its representative and the high bits of the phase, then advance
by the value of the low `b` bits. -/
private theorem exists_cycleBlockQuery (c : Circuit signature n n)
    (H : Finset (BitString n)) (b : ℕ) (s : Set (BooleanFunction a))
    (rep : BitString a → BitString n) (target : BitString a → BitVec (n + 3))
    (hr : wires rep ⊆ s) (ht : wordWires target ⊆ s) (hz : (fun _ => false) ∈ s) :
    ∃ value : BitString a → BitString n,
      Synthesis interpretation s (wires value)
        (5 * (H.card + 2 ^ n / 2 ^ b) + 24 * 2 ^ ((n + 1) / 2) +
          2 ^ b * c.size + n * (2 ^ b * (2 * b + 3) + 1)) ∧
      ∀ x, ∀ h ∈ H, rep x = canonicalCycle (c.eval interpretation) h →
        (target x).toNat < cycleLength (c.eval interpretation) h →
        value x = (c.eval interpretation)^[(target x).toNat] (rep x) := by
  classical
  let f := c.eval interpretation
  obtain ⟨rows, hcount, hbound, hcover⟩ := exists_cycleBlocks f H (2 ^ b) (Nat.two_pow_pos _)
  simp only [BitString.card] at hcount hbound
  let address := fun x => (target x >>> b).setWidth n
  let low := fun x => (target x).setWidth b
  have ha : wordWires address ⊆ s :=
    wordWires_setWidth_subset (wordWires_ushiftRight_subset ht hz) hz
  have hlo : wordWires low ⊆ s := wordWires_setWidth_subset ht hz
  obtain ⟨start, hs, hstart⟩ := exists_markerPayload f rows hbound (2 ^ b) s rep address hr ha
  let src := s ∪ wires start
  let trace := Synthesis.stages (fun j => wires fun x => f^[j] (start x)) (2 ^ b)
  have ho : Synthesis interpretation src trace (2 ^ b * c.size) :=
    Synthesis.orbit c start (fun i => Or.inr ⟨i, rfl⟩) (2 ^ b)
  have hsel := Synthesis.selectBits (s := src ∪ trace) low
    (fun j : Fin (2 ^ b) => fun x => f^[j.val] (start x))
    (fun i => Or.inl (Or.inl (hlo ⟨i, rfl⟩)))
    fun j i => Or.inr (Synthesis.subset_stages _ j.isLt.le ⟨i, rfl⟩)
  refine ⟨fun x => selectBits (low x) (fun j : Fin (2 ^ b) => f^[j.val] (start x)),
    (hs.trans (ho.trans hsel)).mono Set.Subset.rfl Set.Subset.rfl (by lia), ?_⟩
  intro x h hh hrep hp
  let p := (target x).toNat
  have hfit : p / 2 ^ b < 2 ^ n :=
    (Nat.div_le_self _ _).trans_lt (hp.trans_le (cycleLength_le_two_pow f h))
  have ha' : (address x).toNat = p / 2 ^ b := by
    simp only [address, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, p, Nat.mod_eq_of_lt hfit]
  have hlo' : (low x).toNat = p % 2 ^ b := BitVec.toNat_setWidth _ _
  simp only [selectBits_of_toNat_lt _ _ (low x).isLt,
    hstart x (canonicalCycle f h) (p / 2 ^ b) (hcover h hh p hp) hrep ha', ← hrep,
    ← iterate_add_apply, hlo', Nat.mul_comm (p / 2 ^ b), Nat.mod_add_div, f, p]

private theorem cycleQueryBudget_le (n w D g L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    let b := Nat.log 2 L
    let h := 2 ^ ((n + 1) / 2)
    let h' := 2 ^ ((n + 3 + 1) / 2)
    (3 * D + 8 * h + 8 * h) + (3 * D + 8 * h + 8 * h') + (3 * D + 8 * h + 8 * h') + 1 +
      (w * (22 * (n + 3) + 3) + (100 * (n + 3 + 1) +
        (5 * (D + 2 ^ n / 2 ^ b) + 24 * h + 2 ^ b * g + n * (2 ^ b * (2 * b + 3) + 1)))) ≤
      2000 * (D + 2 ^ n / L + h + L * (g + (n + 1) ^ 2) + (n + 1) * (w + 1)) := by
  intro b h h'
  have hB : 2 ^ b ≤ L := Nat.pow_log_le_self _ hL.ne'
  have hbn : b ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hB.trans hLN)
  have hBL : L ≤ 2 * 2 ^ b := by
    simpa only [b, pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hhalf : h' ≤ 4 * h := calc
    _ ≤ 2 ^ ((n + 1) / 2 + 2) := Nat.pow_le_pow_right (by decide) (by lia)
    _ = _ := by rw [pow_add]; ring
  have htable : 2 ^ n / 2 ^ b < 2 * (2 ^ n / L + 1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    calc
      _ < L * (2 ^ n / L + 1) := Nat.lt_mul_div_succ _ hL
      _ ≤ (2 * 2 ^ b) * (2 ^ n / L + 1) := Nat.mul_le_mul_right _ hBL
      _ = _ := by ring
  have hsel : n * (2 ^ b * (2 * b + 3) + 1) ≤ n * (L * (2 * n + 3) + 1) := by gcongr
  have hstep := Nat.mul_le_mul_right g hB
  grw [hhalf, htable.le, hsel, hstep]
  ring_nf
  lia

/-- A live exponent at a named checkpoint, once its trajectory is cyclic. Input coordinates
are the checkpoint followed by `w` low-bit-first time bits. Reading its canonical cycle label,
a streaming remainder, one sampled cycle marker, and the short final walk are all charged. -/
theorem exists_checkpointCyclePower {n : ℕ} (c : Circuit signature n n)
    (H : Finset (BitString n)) (w L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ d : Circuit signature (n + w) n,
      (∀ h ∈ H, ∀ u : BitVec w, transientDepth (c.eval interpretation) h ≤ u.toNat →
        d.eval interpretation (Fin.append h (BitString.equivBitVec.symm u)) =
          (c.eval interpretation)^[u.toNat] h) ∧
      d.size ≤ 2000 * (H.card + 2 ^ n / L + 2 ^ ((n + 1) / 2) +
        L * (c.size + (n + 1) ^ 2) + (n + 1) * (w + 1)) := by
  classical
  let f := c.eval interpretation
  let key (x : BitString (n + w)) := x ∘ Fin.castAdd w
  let time (x : BitString (n + w)) := x ∘ Fin.natAdd n
  let s₀ := inputs (n + w) (U := Bool)
  have hk : wires key ⊆ s₀ := by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd w i, rfl⟩
  obtain ⟨rep, hr, hr_spec⟩ := exists_synthesis_sparseLookup H (canonicalCycle f) s₀ key hk
  obtain ⟨phaseBits, hp, hp_spec⟩ := exists_synthesis_sparseLookup H
    (fun y => BitString.equivBitVec.symm (BitVec.ofNat (n + 3) (phase f y))) s₀ key hk
  obtain ⟨lengthBits, hl, hl_spec⟩ := exists_synthesis_sparseLookup H
    (fun y => BitString.equivBitVec.symm (BitVec.ofNat (n + 3) (cycleLength f y))) s₀ key hk
  let phi := fun x => BitString.equivBitVec (phaseBits x)
  let ell := fun x => BitString.equivBitVec (lengthBits x)
  let s₁ := s₀ ∪ ((wires rep ∪ wires phaseBits ∪ wires lengthBits) ∪ {fun _ => false})
  have hmeta := (((hr.union hp).union hl).union (Synthesis.const (s := s₀) false))
  have hword (field : BitString (n + w) → BitString (n + 3)) (hf : wires field ⊆ s₁) :
      wordWires (fun x => BitString.equivBitVec (field x)) ⊆ s₁ := by
    rintro _ ⟨i, rfl⟩
    simpa only [BitString.getLsbD_equivBitVec] using hf ⟨i, rfl⟩
  have hphi : wordWires phi ⊆ s₁ :=
    hword phaseBits fun _ hi => Or.inr (Or.inl (Or.inl (Or.inr hi)))
  have hell : wordWires ell ⊆ s₁ := hword lengthBits fun _ hi => Or.inr (Or.inl (Or.inr hi))
  have hrep : wires rep ⊆ s₁ := fun _ hi => Or.inr (Or.inl (Or.inl (Or.inl hi)))
  have hz : (fun _ => false) ∈ s₁ := Or.inr (Or.inr rfl)
  let rem := fun x => streamRemainder (ell x) (time x)
  let s₂ := s₁ ∪ wordWires rem
  have hrem := synthesis_streamRemainder s₁ ell time (fun i => hell ⟨i, rfl⟩)
    (fun i => Or.inl ⟨Fin.natAdd n i, rfl⟩) hz
  let target := fun x => addResidue (ell x) (phi x) (rem x)
  let s₃ := s₂ ∪ wordWires target
  have hadd := synthesis_addResidue s₂ ell phi rem
    (hell.trans Set.subset_union_left) (hphi.trans Set.subset_union_left) Set.subset_union_right
  obtain ⟨out, hout, hout_spec⟩ := exists_cycleBlockQuery c H (Nat.log 2 L) s₃ rep target
    ((hrep.trans Set.subset_union_left).trans Set.subset_union_left) Set.subset_union_right
    (Or.inl (Or.inl hz))
  obtain ⟨d, hd, hs⟩ := (hmeta.trans (hrem.trans (hadd.trans hout))).exists_circuit_outputs
  refine ⟨d, ?_, hs.trans (cycleQueryBudget_le n w H.card c.size L hL hLN)⟩
  intro h hh u hcyc
  let x := Fin.append h (BitString.equivBitVec.symm u)
  have hkey : key x = h := funext fun i => Fin.append_left _ _ i
  have htime : time x = BitString.equivBitVec.symm u := funext fun i => Fin.append_right _ _ i
  have hvalid : key x ∈ H := hkey ▸ hh
  have hl' : (ell x).toNat = cycleLength f h := by
    simp only [ell, hl_spec x hvalid, hkey, Equiv.apply_symm_apply, toNat_ofNat_cycleLength]
  have hp' : (phi x).toNat = phase f h := by
    simp only [phi, hp_spec x hvalid, hkey, Equiv.apply_symm_apply, toNat_ofNat_phase]
  have hr' := (hr_spec x hvalid).trans (congrArg (canonicalCycle f) hkey)
  have hroom : 2 * (ell x).toNat ≤ 2 ^ (n + 3) := by
    have := cycleLength_le_two_pow f h
    rw [hl', pow_add]; omega
  have hrem' : (rem x).toNat = u.toNat % cycleLength f h := by
    simpa only [rem, htime, Equiv.apply_symm_apply, hl'] using
      toNat_streamRemainder (ell x) (time x) (hl' ▸ cycleLength_pos f h) hroom
  have ht : (target x).toNat = (phase f h + u.toNat) % cycleLength f h := by
    rw [toNat_addResidue _ _ _ (by simpa only [hp', hl'] using phase_lt f h)
      (by simpa only [hrem', hl'] using Nat.mod_lt u.toNat (cycleLength_pos f h)),
      hp', hrem', hl', Nat.add_mod_mod]
  exact (hd x).trans <| by
    simpa only [hout_spec x h hh hr' (ht ▸ Nat.mod_lt _ (cycleLength_pos f h)), hr', ht] using
      (iterate_eq_iterate_phase f h hcyc).symm

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Transient targets from a checkpoint forest -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {a b k M : ℕ}

private theorem synthesis_prefixThresholds (s : Set (BooleanFunction a))
    (v : BitString a → Fin k) (hv : ∀ j, (fun x => decide (v x = j)) ∈ s)
    (hz : (fun _ : BitString a => false) ∈ s) :
    Synthesis interpretation s (Set.range fun j : Fin k => fun x => decide (v x ≤ j)) k := by
  let q (t : ℕ) : Set (BooleanFunction a) := {fun x => decide ((v x).val < t)}
  refine (Synthesis.steps (I := interpretation) (s := s) q 1 k (by simpa [q] using hz)
    fun t ht => ?_).mono Set.Subset.rfl ?_ (by simp)
  · refine ((Synthesis.of_mem (Or.inr (Synthesis.subset_stages q le_rfl rfl)) :
      Synthesis interpretation (s ∪ Synthesis.stages q t) {fun x => decide ((v x).val < t)} 0).or
      (Synthesis.of_mem (Or.inl (hv ⟨t, ht⟩)))).congr_iff fun _ => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    lia
  · rintro _ ⟨j, rfl⟩
    exact Synthesis.subset_stages q j.isLt
      (Set.mem_singleton_iff.mpr (funext fun _ => decide_eq_decide.mpr Nat.lt_succ_iff.symm))

private def thresholdWires (v : BitString a → Fin k) : Set (BooleanFunction a) :=
  (Set.range fun j x => decide (v x ≤ j)) ∪
  (Set.range fun j x => decide (j ≤ v x)) ∪
  (Set.range fun j x => decide (v x = j))

private theorem synthesis_thresholdWires (s : Set (BooleanFunction a))
    (v : BitString a → Fin (2 ^ k)) (hv : wires (fun x => (BitString.equivFin k).symm (v x)) ⊆ s) :
    Synthesis interpretation s (thresholdWires v) (6 * 2 ^ k + 1) := by
  let eqs := Set.range fun j x => decide (v x = j)
  have he : Synthesis interpretation s eqs (4 * 2 ^ k - 3) :=
    (synthesis_mintermCircuit s (fun x => (BitString.equivFin k).symm (v x))
      fun i => hv ⟨i, rfl⟩).mono Set.Subset.rfl (by
        rintro _ ⟨j, rfl⟩
        exact ⟨(BitString.equivFin k).symm j, funext fun _ => by simp⟩) le_rfl
  let src := s ∪ ({fun _ : BitString a => false} ∪ eqs)
  have hz : (fun _ : BitString a => false) ∈ src := Or.inr (Or.inl rfl)
  have he' (j : Fin (2 ^ k)) : (fun x => decide (v x = j)) ∈ src := Or.inr (Or.inr ⟨j, rfl⟩)
  have hlo := synthesis_prefixThresholds src v he' hz
  have hhi := synthesis_prefixThresholds src (fun x => (v x).rev)
    (fun j => by simpa only [Fin.rev_eq_iff] using he' j.rev) hz
  refine (((Synthesis.const false).union he).comp (hlo.union hhi)).mono Set.Subset.rfl ?_ (by lia)
  rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr ⟨j.rev, funext fun _ => by simp⟩)
  · exact Or.inl (Or.inr ⟨j, rfl⟩)

private def lowPart (k : ℕ) (x : Fin (2 ^ b)) : Fin (2 ^ k) :=
  ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private def highPart (k : ℕ) (hk : k ≤ b) (x : Fin (2 ^ b)) : Fin (2 ^ (b - k)) :=
  ⟨x.val / 2 ^ k, by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add, Nat.sub_add_cancel hk]
    exact x.isLt⟩

private theorem le_split (k : ℕ) (hk : k ≤ b) (x y : Fin (2 ^ b)) :
    x ≤ y ↔ highPart k hk x ≤ highPart k hk y ∧
      (highPart k hk x = highPart k hk y → lowPart k x ≤ lowPart k y) := by
  simp only [Fin.le_def, Fin.ext_iff, highPart, lowPart]
  have hx := Nat.mod_add_div x.val (2 ^ k)
  have hy := Nat.mod_add_div y.val (2 ^ k)
  refine ⟨fun h => ⟨Nat.div_le_div_right h, fun he => ?_⟩, fun ⟨h, he⟩ => ?_⟩
  · rw [he] at hx; omega
  · obtain hlt | hq := h.lt_or_eq
    · exact le_of_not_gt fun hn => hlt.not_ge (Nat.div_le_div_right hn.le)
    · rw [hq] at hx; omega

private theorem synthesis_splitTests (s : Set (BooleanFunction a)) (v : BitString a → Fin (2 ^ b))
    (hv : wires (fun x => (BitString.equivFin b).symm (v x)) ⊆ s)
    (c : Fin M → Fin (2 ^ b)) (reverse : Bool) :
    Synthesis interpretation s (Set.range fun j x => decide
      (if reverse then c j ≤ v x else v x ≤ c j))
      (6 * (2 ^ (b / 2) + 2 ^ (b - b / 2)) + 2 + 3 * M) := by
  let k := b / 2
  have hk : k ≤ b := Nat.div_le_self _ _
  let lo := fun x => lowPart k (v x)
  let hi := fun x => highPart k hk (v x)
  have hlo := synthesis_thresholdWires s lo (by
    rintro _ ⟨i, rfl⟩
    simpa only [lo, lowPart, BitString.equivFin_symm_apply, Nat.testBit_mod_two_pow,
      i.isLt, decide_true, Bool.true_and, Fin.val_castLE] using hv ⟨Fin.castLE hk i, rfl⟩)
  have hhi := synthesis_thresholdWires s hi (by
    rintro _ ⟨i, rfl⟩
    simpa only [hi, highPart, BitString.equivFin_symm_apply, Nat.testBit_div_two_pow]
      using hv ⟨⟨i.val + k, by have := i.isLt; lia⟩, rfl⟩)
  let src := s ∪ (thresholdWires lo ∪ thresholdWires hi)
  have row (j : Fin M) : Synthesis interpretation src
      {fun x => decide (if reverse then c j ≤ v x else v x ≤ c j)} 3 := by
    let C := highPart k hk (c j)
    let D := lowPart k (c j)
    let eqh := fun x => decide (hi x = C)
    let testHi := fun x => decide (if reverse then C ≤ hi x else hi x ≤ C)
    let testLo := fun x => decide (if reverse then D ≤ lo x else lo x ≤ D)
    have hEq : Synthesis interpretation src {eqh} 0 :=
      Synthesis.of_mem (Or.inr (Or.inr (Or.inr ⟨C, rfl⟩)))
    have htHi : Synthesis interpretation src {testHi} 0 := Synthesis.of_mem <| by
      cases reverse
      exacts [Or.inr (Or.inr (Or.inl (Or.inl ⟨C, rfl⟩))),
        Or.inr (Or.inr (Or.inl (Or.inr ⟨C, rfl⟩)))]
    have htLo : Synthesis interpretation src {testLo} 0 := Synthesis.of_mem <| by
      cases reverse
      exacts [Or.inr (Or.inl (Or.inl (Or.inl ⟨D, rfl⟩))),
        Or.inr (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)))]
    refine (htHi.and (hEq.not.or htLo)).congr_iff fun x => ?_
    cases reverse <;>
      simp only [testHi, testLo, eqh, le_split k hk, Bool.false_eq_true, ite_false, ite_true,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] <;>
      grind
  refine ((hlo.union hhi).trans (Synthesis.family (s := src) _ _ row)).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, k]; omega

private def beforeFlag (flags : Fin M → Bool) (t : ℕ) : Bool :=
  decide (∃ i : Fin M, i.val < t ∧ flags i = true)

private def firstFlag (flags : Fin M → Bool) (j : Fin M) : Bool :=
  flags j && !beforeFlag flags j.val

private theorem firstFlag_spec (flags : Fin M → Bool) (h : ∃ j, flags j = true) :
    ∃ j, flags j = true ∧ ∀ i, firstFlag flags i = true ↔ i = j := by
  classical
  let hits := Finset.univ.filter fun j => flags j = true
  have hh : hits.Nonempty := by simpa [hits, Finset.Nonempty] using h
  let j := hits.min' hh
  have hj : flags j = true := (Finset.mem_filter.mp (hits.min'_mem hh)).2
  have hm {i} (hi : flags i = true) : j ≤ i :=
    hits.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  refine ⟨j, hj, fun i => ?_⟩
  simp only [firstFlag, beforeFlag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun ⟨hi, hnone⟩ => le_antisymm (le_of_not_gt fun hlt => hnone ⟨j, hlt, hj⟩) (hm hi),
    fun h => h ▸ ⟨hj, fun ⟨i, hil, hi⟩ => (hm hi).not_gt hil⟩⟩

private theorem synthesis_firstFlag (s : Set (BooleanFunction a))
    (flags : BitString a → Fin M → Bool) (hf : ∀ j, (fun x => flags x j) ∈ s) :
    Synthesis interpretation s (Set.range fun j x => firstFlag (flags x) j) (1 + 3 * M) := by
  let q (t : ℕ) : Set (BooleanFunction a) := {fun x => beforeFlag (flags x) t}
  let src := s ∪ {fun _ : BitString a => false}
  have hsteps := Synthesis.steps (I := interpretation) (s := src) q 1 M
    (Set.singleton_subset_iff.mpr (Or.inr (by simp [beforeFlag]))) fun t ht => ?_
  · let seen := src ∪ Synthesis.stages q M
    have hflags := Synthesis.family (s := seen) (fun j x => firstFlag (flags x) j) (fun _ => 2)
      fun j => (Synthesis.of_mem (Or.inl (Or.inl (hf j))) :
        Synthesis interpretation seen {fun x => flags x j} 0).and
        (Synthesis.of_mem (Or.inr (Synthesis.subset_stages q j.isLt.le rfl))).not
    apply ((Synthesis.const false).trans (hsteps.trans hflags)).mono Set.Subset.rfl Set.Subset.rfl
    simp [Nat.mul_comm]; lia
  · let i : Fin M := ⟨t, ht⟩
    refine ((Synthesis.of_mem (Or.inr (Synthesis.subset_stages q le_rfl rfl)) :
      Synthesis interpretation (src ∪ Synthesis.stages q t) {fun x => beforeFlag (flags x) t} 0).or
      (Synthesis.of_mem (Or.inl (Or.inl (hf i))))).congr_iff fun x => ?_
    simp only [beforeFlag, Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff, le_iff_lt_or_eq]
    exact ⟨fun h => h.elim (fun ⟨j, hj, he⟩ => ⟨j, .inl hj, he⟩) (⟨i, .inr rfl, ·⟩),
      fun ⟨j, hj, he⟩ => hj.imp (⟨j, ·, he⟩) fun h => (Fin.ext (Eq.symm h) : i = j) ▸ he⟩

private def windowFlags (q target : Fin (2 ^ b)) (lo hi floor height : Fin M → Fin (2 ^ b))
    (j : Fin M) : Bool := decide (lo j ≤ q ∧ q ≤ hi j ∧ floor j ≤ target ∧ target ≤ height j)

private theorem synthesis_windowFlags (s : Set (BooleanFunction a))
    (v d : BitString a → Fin (2 ^ b)) (lo hi floor height : Fin M → Fin (2 ^ b))
    (hv : wires (fun x => (BitString.equivFin b).symm (v x)) ⊆ s)
    (hd : wires (fun x => (BitString.equivFin b).symm (d x)) ⊆ s) :
    Synthesis interpretation s (Set.range fun j x => windowFlags (v x) (d x) lo hi floor height j)
      (15 * M + 48 * 2 ^ ((b + 1) / 2) + 8) := by
  let rankTests := (synthesis_splitTests s v hv lo true).union
    (synthesis_splitTests s v hv hi false)
  let tests := rankTests.union
    ((synthesis_splitTests s d hd floor true).union (synthesis_splitTests s d hd height false))
  let src := s ∪ (((Set.range fun j x => decide (lo j ≤ v x)) ∪
    Set.range fun j x => decide (v x ≤ hi j)) ∪ ((Set.range fun j x => decide (floor j ≤ d x)) ∪
    Set.range fun j x => decide (d x ≤ height j)))
  have row (j : Fin M) : Synthesis interpretation src
      {fun x => windowFlags (v x) (d x) lo hi floor height j} 3 :=
    ((Synthesis.of_mem (Or.inr (Or.inl (Or.inl ⟨j, rfl⟩))) :
        Synthesis interpretation src {fun x => decide (lo j ≤ v x)} 0).and <|
      (Synthesis.of_mem (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))).and <|
      (Synthesis.of_mem (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))).and
      (Synthesis.of_mem (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))).congr_iff (by simp [windowFlags])
  apply (tests.trans (Synthesis.family (s := src) _ _ row)).mono Set.Subset.rfl Set.Subset.rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  nat_log

private def chosenWord (flags : Fin M → Bool) (rows : Fin M → BitString b) : BitString b :=
  fun bit => decide (∃ j, firstFlag flags j = true ∧ rows j bit = true)

private theorem chosenWord_eq (flags : Fin M → Bool) (j : Fin M)
    (huniq : ∀ i, firstFlag flags i = true ↔ i = j) (rows : Fin M → BitString b) :
    chosenWord flags rows = rows j :=
  funext fun bit => by simp [chosenWord, huniq]

attribute [local instance] lexOrder

private noncomputable def depthCode (f : BitString b → BitString b)
    (x : BitString b) : Fin (2 ^ b) :=
  ⟨transientDepth f x, by simpa using transientDepth_lt_card f x⟩

private noncomputable def rankCode (f : BitString b → BitString b)
    (x : BitString b) : Fin (2 ^ b) :=
  ⟨(forestRank f x).val, by simpa using (forestRank f x).isLt⟩

private noncomputable def upperCode (f : BitString b → BitString b)
    (x : BitString b) : Fin (2 ^ b) :=
  ⟨(forestUpper f x).val, by simpa using (forestUpper f x).isLt⟩

private def bitCode (i : Fin (2 ^ b)) : BitString b := (BitString.equivFin b).symm i

private theorem code_toNat (i : Fin (2 ^ b)) :
    (BitString.equivBitVec (bitCode i)).toNat = i.val := by
  rw [BitString.toNat_equivBitVec_eq_equivFin, bitCode, Equiv.apply_symm_apply]

private def shortWalk (f : BitString b → BitString b) (K : ℕ) (start : BitString b)
    (height target : BitString b) : BitString b :=
  selectBits (BitString.equivBitVec height - BitString.equivBitVec target)
    fun j : Fin (K + 1) => f^[j.val] start

private theorem shortWalk_spec (f : BitString b → BitString b) (K : ℕ) (start : BitString b)
    (height target : Fin (2 ^ b)) (h : target ≤ height) (hs : height.val - target.val ≤ K) :
    shortWalk f K start (bitCode height) (bitCode target) = f^[height.val - target.val] start := by
  have hd : (BitString.equivBitVec (bitCode height) - BitString.equivBitVec (bitCode target)).toNat
      = height.val - target.val := by
    rw [BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def, code_toNat] using Fin.le_def.mp h),
      code_toNat, code_toNat]
  rw [shortWalk, selectBits_of_toNat_lt _ _ (by rw [hd]; omega)]
  simp only [hd]

private theorem synthesis_shortWalk (s : Set (BooleanFunction a)) (c : Circuit signature b b)
    (K : ℕ) (start height target : BitString a → BitString b) (hx : wires start ⊆ s)
    (hh : wires height ⊆ s) (ht : wires target ⊆ s) :
    Synthesis interpretation s (wires fun x => shortWalk (c.eval interpretation) K (start x)
      (height x) (target x)) (K * c.size + (13 * b + 1) + b * ((K + 1) * (2 * b + 3) + 1)) := by
  let trace := Synthesis.stages (fun j => wires fun x => (c.eval interpretation)^[j] (start x)) K
  let steps := fun x => BitString.equivBitVec (height x) - BitString.equivBitVec (target x)
  have htrace : Synthesis interpretation s trace (K * c.size) :=
    Synthesis.orbit c start (fun i => hx ⟨i, rfl⟩) K
  have hsub := Synthesis.word_sub (s := s) (fun x => BitString.equivBitVec (height x))
    (fun x => BitString.equivBitVec (target x))
    (fun i => by simpa only [BitString.getLsbD_equivBitVec] using hh ⟨i, rfl⟩)
    (fun i => by simpa only [BitString.getLsbD_equivBitVec] using ht ⟨i, rfl⟩)
  have hsel := Synthesis.selectBits (s := s ∪ (trace ∪ wordWires steps)) steps
    (fun (j : Fin (K + 1)) x => (c.eval interpretation)^[j.val] (start x))
    (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
    (fun j bit => Or.inr (Or.inl (Synthesis.subset_stages _ (Nat.le_of_lt_succ j.isLt) ⟨bit, rfl⟩)))
  exact (htrace.union hsub).trans hsel

private theorem transient_from_labels (s : Set (BooleanFunction a)) (c : Circuit signature b b)
    (K : ℕ) (marks : Fin M → BitString b) (start : BitString a → BitString b)
    (v target : BitString a → Fin (2 ^ b)) (hv : wires (fun x => bitCode (v x)) ⊆ s)
    (ht : wires (fun x => bitCode (target x)) ⊆ s) :
    ∃ output : BitString a → BitString b, (Synthesis interpretation s (wires output)
      (22 * M + 64 * 2 ^ ((b + 1) / 2) + 9 +
        (K * c.size + (13 * b + 1) + b * ((K + 1) * (2 * b + 3) + 1)))) ∧
      ∀ x t, v x = rankCode (c.eval interpretation) (start x) →
      (target x).val = transientDepth (c.eval interpretation) (start x) - t →
      t < transientDepth (c.eval interpretation) (start x) →
      (∃ i, (∃ j ≤ transientDepth (c.eval interpretation) (start x),
        (c.eval interpretation)^[j] (start x) = marks i) ∧
        (target x).val ≤ transientDepth (c.eval interpretation) (marks i) ∧
        transientDepth (c.eval interpretation) (marks i) ≤ (target x).val + K) →
      output x = (c.eval interpretation)^[t] (start x) := by
  let f := c.eval interpretation
  let lo := fun i => rankCode f (marks i)
  let hi := fun i => upperCode f (marks i)
  let dep := fun i => depthCode f (marks i)
  let floor (i : Fin M) : Fin (2 ^ b) :=
    ⟨(dep i).val - K, lt_of_le_of_lt (Nat.sub_le _ _) (dep i).isLt⟩
  let flags := fun x => windowFlags (v x) (target x) lo hi floor dep
  let base := fun x => chosenWord (flags x) marks
  let levels := fun i => bitCode (dep i)
  let depth := fun x => chosenWord (flags x) levels
  have hf := synthesis_windowFlags s v target lo hi floor dep hv ht
  let src := s ∪ Set.range fun j x => flags x j
  have hfirst := synthesis_firstFlag src flags fun j => Or.inr ⟨j, rfl⟩
  let ready := src ∪ Set.range fun j x => firstFlag (flags x) j
  have hmark (j : Fin M) : (fun x => firstFlag (flags x) j) ∈ ready := Or.inr ⟨j, rfl⟩
  have hb := synthesis_tablePayload ready _ hmark marks
  have hd := synthesis_tablePayload ready _ hmark levels
  have hw := synthesis_shortWalk (ready ∪ (wires base ∪ wires depth)) c K base depth
    (fun x => bitCode (target x)) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
    (fun _ h => Or.inl (Or.inl (Or.inl (ht h))))
  refine ⟨fun x => shortWalk f K (base x) (depth x) (bitCode (target x)),
    (hf.trans (hfirst.trans ((hb.union hd).trans hw))).mono Set.Subset.rfl Set.Subset.rfl (by lia),
    fun x t hpre htarget ht' ⟨hit, hhit⟩ => ?_⟩
  have flag_iff (i : Fin M) : flags x i = true ↔
      (∃ j ≤ transientDepth f (start x), f^[j] (start x) = marks i) ∧
      (target x).val ≤ (dep i).val ∧ (dep i).val ≤ (target x).val + K := by
    simp only [flags, windowFlags, decide_eq_true_eq, hpre, Fin.le_def, lo, hi, dep, floor,
      rankCode, upperCode, depthCode]
    have hz : (forestRank f (marks i)).val ≤ (forestRank f (start x)).val ∧
        (forestRank f (start x)).val ≤ (forestUpper f (marks i)).val ↔
        ∃ j ≤ transientDepth f (start x), f^[j] (start x) = marks i :=
      forest_interval_spec f (start x) (marks i)
    rw [← and_assoc, hz]
    exact and_congr_right fun _ =>
      ⟨fun ⟨_, h₂⟩ => ⟨h₂, by lia⟩,
        fun ⟨h₁, _⟩ => ⟨by lia, h₁⟩⟩
  obtain ⟨i, hi, huniq⟩ := firstFlag_spec _ ⟨hit, (flag_iff hit).mpr hhit⟩
  obtain ⟨hanc, hlo, hhi⟩ := (flag_iff i).mp hi
  have hdepth : transientDepth f (f^[t] (start x)) = (target x).val :=
    (transientDepth_iterate f (start x) t).trans htarget.symm
  obtain ⟨hk, he⟩ := iterate_of_ancestor_depth_window f ht'.le hanc
    (by rwa [hdepth]) (by rwa [hdepth])
  rw [hdepth] at hk he
  change shortWalk f K (chosenWord _ _) (chosenWord _ _) _ = _
  rwa [chosenWord_eq _ i huniq, chosenWord_eq _ i huniq, shortWalk_spec _ _ _ (dep i) _ hlo hk]

private theorem bitCode_toFin (v : BitVec b) (i : Fin b) : bitCode v.toFin i = v.getLsbD i.val := by
  simp only [bitCode, BitString.equivFin_symm_apply, BitVec.getLsbD]; rfl

/-- A live transient target from a marked starting state. The first output bit decides whether
the live time precedes the cycle. In that case the remaining outputs are the target state.
Two sparse lookups recover the starting depth and forest rank. Each marked ancestor is tested
against the target-depth window using shared half-word decoders. For a short query the start
itself is eligible. Walk at most `K` steps from the first matching ancestor. -/
theorem transient_window_circuit {n : ℕ} (c : Circuit signature n n) (H : Finset (BitString n))
    (K m : ℕ) (hcover : ∀ h ∈ H, ∀ u, K < u → u < transientDepth (c.eval interpretation) h →
      ∃ y ∈ H, (∃ j ≤ transientDepth (c.eval interpretation) h, (c.eval interpretation)^[j] h = y) ∧
      transientDepth (c.eval interpretation) h - u ≤ transientDepth (c.eval interpretation) y ∧
      transientDepth (c.eval interpretation) y ≤ transientDepth (c.eval interpretation) h - u + K) :
    ∃ out : Circuit signature (n + m) (n + 1),
      (∀ h ∈ H, ∀ t : BitString m, out.eval interpretation (Fin.append h t) 0 =
        decide ((BitString.equivBitVec t).toNat < transientDepth (c.eval interpretation) h)) ∧
      (∀ h ∈ H, ∀ t : BitString m,
        (BitString.equivBitVec t).toNat < transientDepth (c.eval interpretation) h →
        Fin.tail (out.eval interpretation (Fin.append h t)) =
          (c.eval interpretation)^[(BitString.equivBitVec t).toNat] h) ∧
      out.size ≤ 28 * H.card + 96 * 2 ^ ((n + 1) / 2) + K * c.size +
        n * ((K + 1) * (2 * n + 3) + 1) + 39 * n + 5 * m + 14 := by
  classical
  let f := c.eval interpretation
  let start := fun z : BitString (n + m) => z ∘ Fin.castAdd m
  let time := fun z : BitString (n + m) => BitString.equivBitVec (z ∘ Fin.natAdd n)
  obtain ⟨pre, hpre, hpreSize⟩ := exists_sparseLookup H fun x => bitCode (rankCode f x)
  obtain ⟨dep, hdep, hdepSize⟩ := exists_sparseLookup H fun x => bitCode (depthCode f x)
  let v := fun z => BitString.equivFin n (pre.eval interpretation (start z))
  let htWord := fun z => BitString.equivBitVec (dep.eval interpretation (start z))
  let targetWord := fun z => htWord z - (time z).setWidth n
  let target := fun z => (targetWord z).toFin
  let flag := fun z => ((time z).setWidth (n + m)).ult ((htWord z).setWidth (n + m))
  let equiv := (Fintype.equivFin ↥H).trans (finCongr (Fintype.card_coe H))
  let marks := fun i => (equiv.symm i).val
  have hp := Synthesis.circuit (I := interpretation) (s := inputs (n + m)) pre
    (fun i z => start z i) (fun i => ⟨Fin.castAdd m i, rfl⟩)
  have hd := Synthesis.circuit (I := interpretation) (s := inputs (n + m)) dep
    (fun i z => start z i) (fun i => ⟨Fin.castAdd m i, rfl⟩)
  have hstart := (Synthesis.const false (s := inputs (n + m))).union (hp.union hd)
  let src := inputs (n + m) ∪ ({fun _ : BitString (n + m) => false} ∪
    (wires (fun z => pre.eval interpretation (start z)) ∪
      wires fun z => dep.eval interpretation (start z)))
  have hz : (fun _ : BitString (n + m) => false) ∈ src := Or.inr (Or.inl rfl)
  have htimes : wordWires time ⊆ src :=
    Set.range_subset_iff.mpr fun i => Or.inl ⟨Fin.natAdd n i, by simp [time]⟩
  have hheight : wordWires htWord ⊆ src :=
    Set.range_subset_iff.mpr fun i => Or.inr (Or.inr (Or.inr ⟨i, by simp [htWord]⟩))
  have hsub := Synthesis.word_sub (s := src) htWord (fun z => (time z).setWidth n)
    (fun i => hheight ⟨i, rfl⟩) (fun i => wordWires_setWidth_subset htimes hz ⟨i, rfl⟩)
  have hflag := Synthesis.word_ult (s := src)
    (fun z => (time z).setWidth (n + m)) (fun z => (htWord z).setWidth (n + m))
    (fun i => wordWires_setWidth_subset htimes hz ⟨i, rfl⟩)
    (fun i => wordWires_setWidth_subset hheight hz ⟨i, rfl⟩)
  let ready := src ∪ ({flag} ∪ wordWires targetWord)
  obtain ⟨result, hr, hresult⟩ := transient_from_labels ready c K marks start v target
    (Set.range_subset_iff.mpr fun i => Or.inl (Or.inr (Or.inr (Or.inl
      ⟨i, by simp only [v, bitCode, Equiv.symm_apply_apply]⟩))))
    (Set.range_subset_iff.mpr fun i => Or.inr (Or.inr ⟨i, by simp only [target, bitCode_toFin]⟩))
  let output : BitString (n + m) → BitString (n + 1) := fun z => Fin.cons (flag z) (result z)
  have hs : Synthesis interpretation (inputs (n + m)) (wires output)
      (28 * H.card + 96 * 2 ^ ((n + 1) / 2) + K * c.size +
        n * ((K + 1) * (2 * n + 3) + 1) + 39 * n + 5 * m + 14) := by
    refine (hstart.trans ((hflag.union hsub).comp hr)).mono Set.Subset.rfl ?_ (by lia)
    rintro _ ⟨i, rfl⟩
    exact Fin.cases (Or.inl (Or.inl rfl)) (fun i => Or.inr ⟨i, by simp [output]⟩) i
  obtain ⟨out, heval, hs⟩ := hs.exists_circuit_outputs
  have hStart (h : BitString n) (t : BitString m) : start (Fin.append h t) = h :=
    funext fun i => Fin.append_left _ _ i
  have hTime (h : BitString n) (t : BitString m) :
      time (Fin.append h t) = BitString.equivBitVec t :=
    congrArg BitString.equivBitVec (funext fun i => Fin.append_right _ _ i)
  have hDepth {h : BitString n} (hh : h ∈ H) (t : BitString m) :
      htWord (Fin.append h t) = BitString.equivBitVec (bitCode (depthCode f h)) := by
    simp only [htWord, hStart, hdep hh]
  have hmod {q : ℕ} (hq : q < 2 ^ n ∨ q < 2 ^ m) : q % 2 ^ (n + m) = q :=
    Nat.mod_eq_of_lt (hq.elim (fun _ => by nat_log) (fun _ => by nat_log))
  refine ⟨out, fun h hh t => ?_, fun h hh t htrans => ?_, hs⟩
  · rw [heval]
    change flag (Fin.append h t) = _
    simp only [flag, hTime, hDepth hh, BitVec.ult, BitVec.toNat_setWidth, code_toNat,
      hmod (Or.inr (BitString.equivBitVec t).isLt), hmod (Or.inl (depthCode f h).isLt)]
    rfl
  · rw [heval]
    change result (Fin.append h t) = _
    let u := (BitString.equivBitVec t).toNat
    have htrunc : (BitString.equivBitVec t).toNat % 2 ^ n = u :=
      Nat.mod_eq_of_lt (htrans.trans (depthCode f h).isLt)
    have htarget : (target (Fin.append h t)).val = transientDepth f h - u := by
      change (targetWord (Fin.append h t)).toNat = _
      simp only [targetWord, hTime, hDepth hh]
      rw [BitVec.toNat_sub_of_le (by
        simpa only [BitVec.le_def, code_toNat, BitVec.toNat_setWidth, htrunc, depthCode] using
          htrans.le)]
      simp only [code_toNat, BitVec.toNat_setWidth, htrunc, depthCode]
    conv_rhs => rw [← hStart h t]
    refine hresult (Fin.append h t) u
      (by simp only [v, hStart, hpre hh, bitCode, Equiv.apply_symm_apply]; rfl)
      (by rwa [hStart]) (by rwa [hStart]) ?_
    obtain ⟨y, hy, ha, hl, hb⟩ : ∃ y ∈ H, (∃ j ≤ transientDepth f h, f^[j] h = y) ∧
        transientDepth f h - u ≤ transientDepth f y ∧
        transientDepth f y ≤ transientDepth f h - u + K :=
      if short : u ≤ K then ⟨h, hh, ⟨0, Nat.zero_le _, rfl⟩, Nat.sub_le _ _, by lia⟩
      else hcover h hh u (Nat.lt_of_not_ge short) htrans
    exact ⟨equiv ⟨y, hy⟩, by simpa only [marks, Equiv.symm_apply_apply, hStart, htarget] using
      ⟨ha, hl, hb⟩⟩

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Powers of a Boolean circuit with a binary input exponent -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {n m L : ℕ}

private theorem exists_endpointPrefix (c q : Circuit signature n n) (hL : 0 < L) :
    ∃ (out : Circuit signature n (n + n)) (delay : BitString n → ℕ),
      out.Computes interpretation (fun x => Fin.append ((c.eval interpretation)^[delay x] x)
        (fun j : Fin n => (BitVec.ofNat n (delay x)).getLsbD j.val)) ∧
      (∀ x, delay x < L ∧
        (Function.Injective (fun j : Fin (2 * L) => (c.eval interpretation)^[j.val] x) →
          IsEndpointCheckpoint (c.eval interpretation) (fun z => toLex (q.eval interpretation z))
            L ((c.eval interpretation)^[delay x] x))) ∧
      out.size ≤ 2 * L * (c.size + q.size + 24 * n + 2) + 2 := by
  let K := 2 * L
  let f := c.eval interpretation
  let first : Fin K := ⟨0, by dsimp [K]; lia⟩
  let cut (i : Fin K) := if i.val < L then i.val else i.val - L
  have hcut (i : Fin K) : cut i < L := by
    have := i.isLt
    dsimp [cut, K] at *
    split <;> lia
  let states (x : BitString n) (i : Fin K) := f^[i.val] x
  let ranks (x : BitString n) (i : Fin K) := q.eval interpretation (states x i)
  let flags (x : BitString n) := leastRankFlag (ranks x) first
  let index (x : BitString n) := chooseRecord (flags x) id first K
  let row (x : BitString n) (i : Fin K) := Fin.append (f^[cut i] x)
    (fun j : Fin n => (BitVec.ofNat n (cut i)).getLsbD j.val)
  have ht : Synthesis interpretation (inputs n) (prefixWires f K) (K * c.size) :=
    Synthesis.orbit (s := inputs n) c id (fun j => ⟨j, rfl⟩) K
  let s := inputs n ∪ prefixWires f K
  have hf := synthesis_leastRankFlag s q states first fun i j =>
    Or.inr (prefix_mem f i.isLt.le j)
  let s' := s ∪ Set.range fun j x => flags x j
  have hconst := (Synthesis.const (s := s') false).union (Synthesis.const (s := s') true)
  let src := s' ∪ ({fun _ => false} ∪ {fun _ => true} : Set (BooleanFunction n))
  have hbit (b : Bool) : (fun _ : BitString n => b) ∈ src := by cases b <;> simp [src]
  have hrow (i : Fin K) (j : Fin (n + n)) : (fun x => row x i j) ∈ src := by
    cases j using Fin.addCases <;> simp only [row, Fin.append_left, Fin.append_right]
    exacts [Or.inl (Or.inl (Or.inr (prefix_mem f
      ((hcut i).le.trans (Nat.le_mul_of_pos_left L two_pos)) _))), hbit _]
  have hr := synthesis_chooseRecord src flags row (fun x => row x first)
    (fun j => Or.inl (Or.inr ⟨j, rfl⟩)) hrow (hrow first)
  obtain ⟨out, hout, hs⟩ := (ht.trans (hf.trans (hconst.trans hr))).exists_circuit_outputs
  refine ⟨out, fun x => cut (index x),
    fun x => (hout x).trans (chooseRecord_map (row x) (flags x) id first K).symm,
    fun x => ⟨hcut _, fun hi => ?_⟩, hs.trans (le_of_eq (by dsimp only [K]; ring))⟩
  obtain ⟨⟨j, hj⟩, hmin⟩ := leastRankFlag_spec (ranks x) first
  obtain ⟨i, _, hflag, he⟩ := chooseRecord_spec (flags x) id first K ⟨j, j.isLt, hj⟩
  dsimp only [index, id] at he ⊢
  exact he ▸ isEndpointCheckpoint_of_min f _ hi i (hmin i hflag)

/-- Feed the selected checkpoint and the unspent time to a circuit that answers queries
starting at a mark. Both operands of the subtraction are widened, so the time may have any
number of bits. -/
private theorem exists_shiftedQuery (c q : Circuit signature n n) (hL : 0 < L) (hLN : L ≤ 2 ^ n)
    (query : Circuit signature (n + (n + m)) n)
    (hq : ∀ h, IsEndpointCheckpoint (c.eval interpretation)
        (fun z => toLex (q.eval interpretation z)) L h → ∀ u : BitVec (n + m),
      query.eval interpretation (Fin.append h (BitString.equivBitVec.symm u)) =
        (c.eval interpretation)^[u.toNat] h) :
    ∃ out : Circuit signature (n + m) n,
      (∀ x (t : BitVec m), 2 * L ≤ t.toNat →
        Function.Injective (fun j : Fin (2 * L) => (c.eval interpretation)^[j.val] x) →
        out.eval interpretation (Fin.append x (BitString.equivBitVec.symm t)) =
          (c.eval interpretation)^[t.toNat] x) ∧
      out.size ≤ 2 * L * (c.size + q.size + 24 * n + 2) + query.size + 13 * (n + m) + 4 := by
  obtain ⟨scan, delay, hp, hd, hsize⟩ := exists_endpointPrefix c q hL
  let start (y : BitString (n + m)) : BitString n := fun j => y (Fin.castAdd m j)
  let time (y : BitString (n + m)) := BitString.equivBitVec fun j : Fin m => y (Fin.natAdd n j)
  let raw y := scan.eval interpretation (start y)
  let mark y : BitString n := fun j => raw y (Fin.castAdd n j)
  let offset y := BitString.equivBitVec fun j : Fin n => raw y (Fin.natAdd n j)
  let remTime y := (time y).setWidth (n + m) - (offset y).setWidth (n + m)
  have hpref : Synthesis interpretation (inputs (n + m)) (wires raw) scan.size :=
    Synthesis.circuit scan (fun j y => start y j) (fun j => ⟨_, rfl⟩)
  let s := inputs (n + m) ∪ wires raw
  let src := s ∪ {fun _ => false}
  have hz : (fun _ : BitString (n + m) => false) ∈ src := Or.inr rfl
  have ht : wordWires time ⊆ src := fun _ ⟨j, hj⟩ =>
    hj ▸ Or.inl (Or.inl ⟨Fin.natAdd n j, funext fun y => by simp [time]⟩)
  have hdw : wordWires offset ⊆ src := fun _ ⟨j, hj⟩ =>
    hj ▸ Or.inl (Or.inr ⟨Fin.natAdd n j, funext fun y => by simp [offset]⟩)
  have hr := Synthesis.word_sub (s := src) (fun y => (time y).setWidth (n + m))
    (fun y => (offset y).setWidth (n + m))
    (fun j => wordWires_setWidth_subset ht hz ⟨j, rfl⟩)
    (fun j => wordWires_setWidth_subset hdw hz ⟨j, rfl⟩)
  let arg y := Fin.append (mark y) (BitString.equivBitVec.symm (remTime y))
  have hc := Synthesis.circuit (I := interpretation) (s := src ∪ wordWires remTime) query
    (fun i y => arg y i) fun i => by
      cases i using Fin.addCases <;>
        simp only [arg, Fin.append_left, Fin.append_right, BitString.equivBitVec_symm_apply,
          ← BitVec.getLsbD_eq_getElem]
      exacts [Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)), Or.inr ⟨_, rfl⟩]
  obtain ⟨out, ho, hs⟩ :=
    (hpref.trans ((Synthesis.const false).trans (hr.trans hc))).exists_circuit_outputs
  refine ⟨out, fun x t ht0 hinj => ?_, by lia⟩
  let y := Fin.append x (BitString.equivBitVec.symm t)
  have hraw : raw y = Fin.append ((c.eval interpretation)^[delay x] x)
      (fun j : Fin n => (BitVec.ofNat n (delay x)).getLsbD j.val) :=
    (congrArg (scan.eval interpretation) (funext fun j => by simp [start, y])).trans (hp x)
  have hmark : mark y = (c.eval interpretation)^[delay x] x := funext fun j => by
    simp only [mark, hraw, Fin.append_left]
  have hdLt := (hd x).1
  have hsub : (remTime y).toNat = t.toNat - delay x := by
    have htw : (t.setWidth (n + m)).toNat = t.toNat := BitVec.toNat_setWidth_of_le (by lia)
    have hdw' : ((BitVec.ofNat n (delay x)).setWidth (n + m)).toNat = delay x := by
      rw [BitVec.toNat_setWidth_of_le (by lia), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (hdLt.trans_le hLN)]
    simp only [remTime, time, offset, y, hraw, Fin.append_right, Equiv.apply_symm_apply,
      BitString.equivBitVec_getLsbD]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htw, hdw']; omega), htw, hdw']
  rw [ho y]
  dsimp only [arg]
  rw [hmark, hq _ ((hd x).2 hinj), hsub, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega)]

/-- Select the state returned by a flagged branch or the value of the fallback circuit. -/
private theorem exists_branch {a b : ℕ} (branch : Circuit signature a b)
    (fallback : Circuit signature a n) (flag : Fin b) (state : Fin n → Fin b) :
    ∃ out : Circuit signature a n, out.Computes interpretation (fun x =>
      if branch.eval interpretation x flag then fun j => branch.eval interpretation x (state j)
      else fallback.eval interpretation x) ∧ out.size ≤ branch.size + fallback.size + 4 * n := by
  let s := (inputs a ∪ wires (branch.eval interpretation)) ∪ wires (fallback.eval interpretation)
  have hb := Synthesis.circuit (s := inputs a) (I := interpretation) branch (fun i x => x i)
    (fun i => ⟨i, rfl⟩)
  have hf := Synthesis.circuit (s := inputs a) (I := interpretation) fallback (fun i x => x i)
    (fun i => ⟨i, rfl⟩)
  have hm := synthesis_bits_mux s (fun x j => branch.eval interpretation x (state j))
    (fallback.eval interpretation) (fun x => branch.eval interpretation x flag)
    (fun _ ⟨j, hj⟩ => hj ▸ Or.inl (Or.inr ⟨state j, rfl⟩)) (fun _ h => Or.inr h)
    (Or.inl (Or.inr ⟨_, rfl⟩))
  obtain ⟨out, ho, hsize⟩ := (hb.trans
    ((hf.mono Set.subset_union_left Set.Subset.rfl le_rfl).trans hm)).exists_circuit_outputs
  exact ⟨out, ho, by lia⟩

/-- A single input-time query from a checkpoint can end either in its transient tree or on
its eventual cycle. The transient circuit also supplies the branch bit. -/
private theorem exists_markedPower {w : ℕ} (c q : Circuit signature n n)
    (H : Finset (BitString n)) (hL : 0 < L) (hLN : L ≤ 2 ^ n)
    (hH : ∀ x, x ∈ H ↔ IsEndpointCheckpoint (c.eval interpretation)
      (fun z => toLex (q.eval interpretation z)) L x) :
    ∃ out : Circuit signature (n + w) n, (∀ h ∈ H, ∀ u : BitVec w,
      out.eval interpretation (Fin.append h (BitString.equivBitVec.symm u)) =
        (c.eval interpretation)^[u.toNat] h) ∧
      out.size ≤ 2200 * (H.card + 2 ^ n / L + 2 ^ ((n + 1) / 2) +
        L * (c.size + (n + 1) ^ 2) + (n + 1) * (w + 1)) := by
  let f := c.eval interpretation
  let rank z := toLex (q.eval interpretation z)
  obtain ⟨tree, hflag, htree, htreeSize⟩ := transient_window_circuit c H (2 * L) w (by
    intro h _ u hfar ht
    obtain ⟨a, ha, hanc, hlo, hhi⟩ := exists_endpointCheckpoint_near_transient f rank
      hL h hfar.le ht.le
    exact ⟨a, (hH a).mpr ha, hanc, by simpa only [transientDepth_iterate] using hlo,
      by simpa only [transientDepth_iterate] using hhi⟩)
  obtain ⟨cycle, hcycle, hcycleSize⟩ := exists_checkpointCyclePower c H w L hL hLN
  obtain ⟨out, hval, hs⟩ := exists_branch tree cycle 0 Fin.succ
  refine ⟨out, fun h hh u => ?_, ?_⟩
  · simp only [hval _, hflag h hh, Equiv.apply_symm_apply]
    by_cases hu : u.toNat < transientDepth (c.eval interpretation) h
    · simpa only [hu, decide_true, ite_true, Equiv.apply_symm_apply, Fin.tail_def] using
        (htree h hh (BitString.equivBitVec.symm u) (by simpa using hu))
    · simpa only [hu, decide_false, Bool.false_eq_true, ite_false] using
        hcycle h hh u (Nat.le_of_not_gt hu)
  · have hc := Nat.mul_le_mul_right (n * n) hL
    have hd := Nat.mul_le_mul_right n hL
    ring_nf at htreeSize hcycleSize hs hc hd ⊢
    lia

/-- The input exponent adds a streaming arithmetic term to the same window-length tradeoff
as fixed powering. The circuit reads the state first, then the little-endian time bits. -/
theorem input_time_endpoint_tradeoff (c : Circuit signature n n) (m L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      out.size ≤ 2000000 * (L * (c.size + (n + 1) ^ 2) + 2 ^ n / L +
        2 ^ ((n + 1) / 2) + (n + 1) * (m + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨Circuit.wiring signature Fin.elim0, fun _ => funext fun i => i.elim0,
      (Circuit.size_wiring _).le.trans (Nat.zero_le _)⟩
  let f := c.eval interpretation
  obtain ⟨q, H, hq, hsize, hH⟩ := exists_endpointRank hn f hL hLN
  obtain ⟨query, hquery, querySize⟩ := exists_markedPower (w := n + m) c q H hL hLN hH
  obtain ⟨long, hlong, longSize⟩ := exists_shiftedQuery c q hL hLN query (fun h hcp =>
    hquery h ((hH h).mpr hcp))
  obtain ⟨short, hshort, shortSize⟩ := live_short_circuit c m (2 * L) (by lia)
    (Nat.mul_le_mul_left 2 hLN)
  obtain ⟨out, hout, outSize⟩ := exists_branch short long (Fin.castAdd n 0) (Fin.natAdd 1)
  refine ⟨out, fun y => ?_, ?_⟩
  · let x : BitString n := fun i => y (Fin.castAdd m i)
    let bits : BitString m := fun j => y (Fin.natAdd n j)
    let t := BitString.equivBitVec bits
    have hs := hshort y
    change (short.eval interpretation y (Fin.castAdd n 0) = true ↔
      LiveShortReady f (2 * L) x t.toNat) ∧ _ at hs
    rw [hout y]
    dsimp only
    by_cases ready : LiveShortReady f (2 * L) x t.toNat
    · exact (ite_eq_left (hs.1.mpr ready)).trans (hs.2 ready)
    · rw [ite_eq_right (fun he => ready (hs.1.mp he))]
      simpa only [inputTimeIterate, t, x, bits, Equiv.symm_apply_apply,
        Fin.append_castAdd_natAdd] using
        hlong x t (Nat.le_of_not_gt (fun ht => ready (.inl ht)))
          (injective_of_not_liveShortReady ready)
  · have hcard : H.card ≤ 512 * (2 ^ n / L + 1) := Nat.le_of_lt <|
      Nat.lt_of_mul_lt_mul_right (a := L) (by nlinarith [Nat.lt_mul_div_succ (2 ^ n) hL])
    have hRank := Nat.mul_le_mul_left L hq
    have hSquare := Nat.mul_le_mul_right (n * n) hL
    have hLinear := Nat.mul_le_mul_right n hL
    have hHalf : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
    ring_nf at querySize longSize shortSize outSize hcard hRank hSquare hLinear ⊢
    lia

/-- An `m`-bit input exponent costs an additive `n*m` term on top of the optimized fixed-power
bound. The circuit is nonuniform in the transition and computes every representable time. -/
theorem input_time_endpoint (c : Circuit signature n n) (m : ℕ) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      (out.size : ℝ) ≤ 64000000 *
        (min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * (c.size + (n + 1) ^ 2 : ℕ))) + n * m) := by
  convert exists_inputTime_of_endpoint_tradeoff c m 2000000
    (fun g L => input_time_endpoint_tradeoff g m L) using 4
  norm_num

end Cslib.Circuits.Boolean.Iteration

end
