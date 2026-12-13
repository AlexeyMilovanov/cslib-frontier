/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bertrand

/-!
# Linial One-Round Polynomial Cover-Free `LOCAL` Color Reduction

One-round deterministic `LOCAL` cover-free color reduction (`linialStepProtocol`) on finite simple
graphs `G : SimpleGraph V` of maximum degree `G.maxDegree ≤ Δ` from a proper `m`-coloring
(`#7505`, after [Linial][Linial1992]):

Using Bertrand's postulate (`linialPrimeOf`), each color `c < p ^ (d + 1)` encodes a degree-`≤ d`
polynomial over `ZMod p`. When `Δ * d < p`, every vertex finds an `a < p` whose evaluation
`(a, f_c(a))` avoids all `≤ Δ` neighbors' polynomials (`linialStepProtocol_run`), compressing `m`
colors in one broadcast round to `p ^ 2` colors (`≤ 64 * Δ²` once `m ≤ (4 * Δ + 1) ^ 5`, and
`≤ (2 * Δ * Nat.clog 2 m) ^ 2` above that threshold, `linialNextPalette_le`).

## Main definitions

* `Cslib.Distributed.LocalGraph.linialDeg`, `linialPrimeOf`, `linialNextPalette`, `linialEval`,
  `linialStepColor`, `linialStepProtocol`: one-round Bertrand-prime `ZMod p` polynomial cover-free
  color reduction protocol.

## Main results

* `Cslib.Distributed.LocalGraph.linialNextPalette_le`, `linialStepProtocol_run`: one-round palette
  shrinkage and properness of Linial's cover-free step.
-/

public section

namespace Cslib.Distributed.LocalGraph

open Polynomial

/-! ### `ZMod p` polynomial evaluation and digits -/

/-- Evaluate the base-`p` degree-`d` polynomial of color `c` at `a` modulo `p`. -/
@[expose] def linialEval (p d c a : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (d + 1), ((c / p ^ i) % p) * a ^ i) % p

private theorem linialEval_lt {p d c a : ℕ} (hp : 0 < p) : linialEval p d c a < p :=
  Nat.mod_lt _ hp

private theorem eq_of_div_pow_mod_eq {p : ℕ} (hp : 0 < p) :
    ∀ {d c₁ c₂ : ℕ}, c₁ < p ^ d → c₂ < p ^ d →
      (∀ i < d, (c₁ / p ^ i) % p = (c₂ / p ^ i) % p) → c₁ = c₂
  | 0, _, _, h1, h2, _ => by simp_all
  | d + 1, c₁, c₂, h1, h2, h => by
    have h0 := h 0 (Nat.zero_lt_succ d)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : c₁ / p = c₂ / p := by
      refine eq_of_div_pow_mod_eq hp (d := d) (Nat.div_lt_of_lt_mul ?_)
        (Nat.div_lt_of_lt_mul ?_) fun i hi => ?_
      · rwa [Nat.mul_comm, ← Nat.pow_succ]
      · rwa [Nat.mul_comm, ← Nat.pow_succ]
      · simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using h (i + 1) (Nat.succ_lt_succ hi)
    rw [← Nat.div_add_mod c₁ p, ← Nat.div_add_mod c₂ p, h0, hdiv]

private noncomputable def linialPoly (p d c : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range (d + 1), C (((c / p ^ i) % p : ℕ) : ZMod p) * X ^ i

private theorem linialEval_cast_eq_eval (p d c a : ℕ) :
    ((linialEval p d c a : ℕ) : ZMod p) = (linialPoly p d c).eval (a : ZMod p) := by
  rw [linialEval, ZMod.natCast_mod, linialPoly, ← coe_evalRingHom, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]

private theorem linialPoly_natDegree_le (p d c : ℕ) : (linialPoly p d c).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact (natDegree_C_mul_X_pow_le _ _).trans hi_le

private theorem linialPoly_ne_of_ne {p d c₁ c₂ : ℕ} (hp : 1 < p)
    (hc₁ : c₁ < p ^ (d + 1)) (hc₂ : c₂ < p ^ (d + 1)) (hne : c₁ ≠ c₂) :
    linialPoly p d c₁ ≠ linialPoly p d c₂ := by
  have : NeZero p := ⟨by omega⟩
  intro heq
  apply hne
  refine eq_of_div_pow_mod_eq (by omega) hc₁ hc₂ fun i hi => ?_
  have hcoeff := congrArg (fun f => f.coeff i) heq
  simp only [linialPoly, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range.2 hi, ↓reduceIte] at hcoeff
  have hval := congrArg ZMod.val hcoeff
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval

private theorem card_linialEval_eq_le {p d c₁ c₂ : ℕ} (hp : Nat.Prime p)
    (hc₁ : c₁ < p ^ (d + 1)) (hc₂ : c₂ < p ^ (d + 1)) (hne : c₁ ≠ c₂) :
    ((Finset.range p).filter fun a => linialEval p d c₁ a = linialEval p d c₂ a).card ≤ d := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := linialPoly p d c₁ - linialPoly p d c₂
  have hf_ne : f ≠ 0 := sub_ne_zero.2 (linialPoly_ne_of_ne hp.one_lt hc₁ hc₂ hne)
  have hf_deg : f.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (linialPoly_natDegree_le p d c₁)
      (linialPoly_natDegree_le p d c₂))
  refine le_trans ?_ ((Multiset.toFinset_card_le f.roots).trans ((card_roots' f).trans hf_deg))
  refine Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod p)) ?_ ?_
  · intro a ha
    obtain ⟨_, ha_eq⟩ := Finset.mem_filter.1 ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def, eval_sub,
      ← linialEval_cast_eq_eval, ← linialEval_cast_eq_eval, ha_eq, sub_self]
  · intro a ha b hb hab
    have hva := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 ha).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hb).1)] at hva

/-! ### One-round Linial polynomial cover-free step -/

/-- Polynomial degree used by one Linial step from `m` colors on a graph of max degree `≤ Δ`. -/
@[expose] def linialDeg (Δ m : ℕ) : ℕ :=
  if m ≤ (4 * Δ + 1) ^ 5 then 4 else Nat.clog 2 m

/-- Prime field size chosen by one Linial step from `m` colors on a graph of max degree `≤ Δ`,
using Bertrand's postulate (`p ∈ (n, 2 * n]` for `n = Δ * linialDeg Δ m`). -/
@[expose] def linialPrimeOf (Δ m : ℕ) : ℕ :=
  if Δ = 0 then 1
  else
    let n := Δ * linialDeg Δ m
    ((List.range (2 * n + 1)).find? fun p => decide (Nat.Prime p ∧ n < p)).getD (2 * n)

/-- Output palette bound `p ^ 2` of one Linial step from `m` colors (or `1` when `Δ = 0`). -/
@[expose] def linialNextPalette (Δ m : ℕ) : ℕ :=
  (linialPrimeOf Δ m) ^ 2

private theorem list_range_find?_getD_spec {n d₀ : ℕ} {P : ℕ → Bool}
    (hex : ∃ a < n, P a = true) :
    let k := ((List.range n).find? P).getD d₀
    k < n ∧ P k = true := by
  cases h : (List.range n).find? P with
  | none =>
    obtain ⟨a₀, ha₀_lt, ha₀_p⟩ := hex
    exact absurd ha₀_p (List.find?_eq_none.1 h a₀ (List.mem_range.2 ha₀_lt))
  | some a =>
    exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), List.find?_some h⟩

private theorem linialPrimeOf_spec {Δ m : ℕ} (hΔ : 1 ≤ Δ) :
    Nat.Prime (linialPrimeOf Δ m) ∧ Δ * linialDeg Δ m < linialPrimeOf Δ m ∧
      linialPrimeOf Δ m ≤ 2 * (Δ * linialDeg Δ m) ∧
      m ≤ (linialPrimeOf Δ m) ^ (linialDeg Δ m + 1) := by
  have hΔ0 : Δ ≠ 0 := by omega
  have hdeg_pos : 0 < linialDeg Δ m := by
    unfold linialDeg
    split_ifs with hm
    · exact Nat.succ_pos 3
    · have : 1 ≤ (4 * Δ + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      exact Nat.clog_pos one_lt_two (by omega)
  have hmul_ne : Δ * linialDeg Δ m ≠ 0 := Nat.mul_ne_zero hΔ0 (by omega)
  obtain ⟨p₀, hp₀_prime, hnp₀, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul _ hmul_ne
  have ⟨hp_lt, hp_true⟩ := list_range_find?_getD_spec
    (n := 2 * (Δ * linialDeg Δ m) + 1) (d₀ := 2 * (Δ * linialDeg Δ m))
    (P := fun p => decide (Nat.Prime p ∧ Δ * linialDeg Δ m < p))
    ⟨p₀, Nat.lt_succ_of_le hp₀_le, decide_eq_true ⟨hp₀_prime, hnp₀⟩⟩
  simp only [decide_eq_true_eq] at hp_true
  have hspec : Nat.Prime (linialPrimeOf Δ m) ∧ Δ * linialDeg Δ m < linialPrimeOf Δ m ∧
      linialPrimeOf Δ m ≤ 2 * (Δ * linialDeg Δ m) := by
    simpa only [linialPrimeOf, hΔ0, ↓reduceIte] using
      ⟨hp_true.1, hp_true.2, Nat.lt_succ_iff.1 hp_lt⟩
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  by_cases hm : m ≤ (4 * Δ + 1) ^ 5
  · have hd : linialDeg Δ m = 4 := by simp only [linialDeg, hm, ↓reduceIte]
    rw [hd] at hspec ⊢
    exact hm.trans (Nat.pow_le_pow_left (by omega) 5)
  · have hd : linialDeg Δ m = Nat.clog 2 m := by simp only [linialDeg, hm, ↓reduceIte]
    rw [hd] at hspec ⊢
    exact (Nat.le_pow_clog one_lt_two m).trans
      ((Nat.pow_le_pow_left hspec.1.two_le _).trans
        (Nat.pow_le_pow_right hspec.1.pos (Nat.le_succ _)))

/-- When `1 ≤ Δ`, `linialNextPalette Δ m` shrinks to `≤ 64 * Δ²` once `m ≤ (4 * Δ + 1) ^ 5`,
and satisfies `linialNextPalette Δ m ≤ (2 * Δ * Nat.clog 2 m) ^ 2` above that threshold. -/
theorem linialNextPalette_le {Δ m : ℕ} (hΔ : 1 ≤ Δ) :
    (m ≤ (4 * Δ + 1) ^ 5 → linialNextPalette Δ m ≤ 64 * Δ ^ 2) ∧
      ((4 * Δ + 1) ^ 5 < m → linialNextPalette Δ m ≤ (2 * Δ * Nat.clog 2 m) ^ 2) := by
  obtain ⟨_, _, hle, _⟩ := linialPrimeOf_spec (m := m) hΔ
  unfold linialDeg at hle
  unfold linialNextPalette
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · simp only [hm, ↓reduceIte] at hle
    exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)
  · simp only [not_le.2 hm, ↓reduceIte] at hle
    exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)

/-- One-round local color choice for Linial's cover-free step: picks the smallest `a < p` whose
polynomial evaluation `(a, linialEval p d own a)` avoids all neighbor evaluations. -/
@[expose] def linialStepColor (Δ m own : ℕ) (nbrs : Finset ℕ) : ℕ :=
  if Δ = 0 then 0
  else
    let d := linialDeg Δ m
    let p := linialPrimeOf Δ m
    let a := ((List.range p).find? fun a =>
      decide (∀ b ∈ nbrs, b < p ^ (d + 1) → b ≠ own →
        linialEval p d own a ≠ linialEval p d b a)).getD 0
    a * p + linialEval p d own a

/-- Linial's one-round polynomial cover-free compression protocol as a `BroadcastProtocol`. -/
@[expose] def linialStepProtocol (Δ m : ℕ) : BroadcastProtocol ℕ ℕ ℕ ℕ :=
  BroadcastProtocol.fullInfo id (fun _ own ms => linialStepColor Δ m own ms.toFinset) id

private theorem exists_good_linial_eval_point {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ m d p : ℕ}
    (hp_prime : Nat.Prime p) (hdp : Δ * d < p) (hmp : m ≤ p ^ (d + 1)) (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hm : ∀ u, x u < m) (u : V) :
    ∃ a < p, decide (∀ b ∈ (G.neighborFinset u).image x, b < p ^ (d + 1) → b ≠ x u →
      linialEval p d (x u) a ≠ linialEval p d b a) = true := by
  have hbad : (((G.neighborFinset u).image x).biUnion fun b =>
      (Finset.range p).filter fun a => linialEval p d (x u) a = linialEval p d b a).card <
        (Finset.range p).card := by
    rw [Finset.card_range]
    calc _ ≤ ∑ b ∈ (G.neighborFinset u).image x,
          ((Finset.range p).filter fun a =>
            linialEval p d (x u) a = linialEval p d b a).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ (G.neighborFinset u).image x, d := Finset.sum_le_sum fun b hb => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
        exact card_linialEval_eq_le hp_prime ((hm u).trans_le hmp) ((hm v).trans_le hmp)
          (hx u v ((G.mem_neighborFinset u v).1 hv))
      _ ≤ Δ * d := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right d
          (Finset.card_image_le.trans ((G.degree_le_maxDegree u).trans hΔ))
      _ < p := hdp
  obtain ⟨a, ha_r, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  exact ⟨a, Finset.mem_range.1 ha_r, decide_eq_true fun b hb _ _ heval =>
    ha_not (Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨ha_r, heval⟩⟩)⟩

private theorem linialStepColor_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ m : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hm : ∀ u, x u < m) :
    (∀ u v, G.Adj u v →
      linialStepColor Δ m (x u) ((G.neighborFinset u).image x) ≠
        linialStepColor Δ m (x v) ((G.neighborFinset v).image x)) ∧
      ∀ u, linialStepColor Δ m (x u) ((G.neighborFinset u).image x) < linialNextPalette Δ m := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    refine ⟨fun u v huv => ?_, fun u => by simp [linialStepColor, linialNextPalette, linialPrimeOf]⟩
    have := (G.degree_le_maxDegree u).trans hΔ
    have := (SimpleGraph.degree_pos_iff_exists_adj G u).2 ⟨v, huv⟩
    omega
  · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
    obtain ⟨hp_prime, hdp, _, hmp⟩ := linialPrimeOf_spec (m := m) hΔ1
    set d := linialDeg Δ m
    set p := linialPrimeOf Δ m
    have hp_pos : 0 < p := hp_prime.pos
    let aOf (w : V) : ℕ :=
      ((List.range p).find? fun a =>
        decide (∀ b ∈ (G.neighborFinset w).image x, b < p ^ (d + 1) → b ≠ x w →
          linialEval p d (x w) a ≠ linialEval p d b a)).getD 0
    have ha_spec (u : V) :
        aOf u < p ∧ ∀ b ∈ (G.neighborFinset u).image x, b < p ^ (d + 1) → b ≠ x u →
          linialEval p d (x u) (aOf u) ≠ linialEval p d b (aOf u) := by
      simpa only [decide_eq_true_eq] using list_range_find?_getD_spec (n := p) (d₀ := 0)
        (P := fun a => decide (∀ b ∈ (G.neighborFinset u).image x, b < p ^ (d + 1) → b ≠ x u →
          linialEval p d (x u) a ≠ linialEval p d b a))
        (exists_good_linial_eval_point G hp_prime hdp hmp hΔ hx hm u)
    refine ⟨fun u v huv heq => ?_, fun u => ?_⟩
    · simp only [linialStepColor, hΔ0, ↓reduceIte] at heq
      change aOf u * p + linialEval p d (x u) (aOf u) =
        aOf v * p + linialEval p d (x v) (aOf v) at heq
      have hevu := linialEval_lt (d := d) (c := x u) (a := aOf u) hp_pos
      have hevv := linialEval_lt (d := d) (c := x v) (a := aOf v) hp_pos
      have hauv : aOf u = aOf v := by
        simpa only [Nat.mul_comm _ p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hevu,
          Nat.div_eq_of_lt hevv, Nat.add_zero] using congrArg (· / p) heq
      have heval_eq : linialEval p d (x u) (aOf u) = linialEval p d (x v) (aOf u) :=
        Nat.add_left_cancel (by simpa only [hauv] using heq)
      exact (ha_spec u).2 (x v) (Finset.mem_image.2 ⟨v, (G.mem_neighborFinset u v).2 huv, rfl⟩)
        ((hm v).trans_le hmp) (hx u v huv).symm heval_eq
    · simp only [linialStepColor, hΔ0, ↓reduceIte, linialNextPalette]
      have hevu := linialEval_lt (d := d) (c := x u) (a := aOf u) hp_pos
      calc _ < _ * p + p := Nat.add_lt_add_left hevu _
        _ = (_ + 1) * p := by rw [Nat.add_one_mul]
        _ ≤ p * p := Nat.mul_le_mul_right p (ha_spec u).1
        _ = p ^ 2 := by rw [Nat.pow_two]

/-- Step towards `#7505` (not the cited endpoint, after [Linial][Linial1992]): one round of
`linialStepProtocol Δ m` on any finite simple graph `G` with `G.maxDegree ≤ Δ` turns a proper
`m`-coloring into a proper `(linialNextPalette Δ m)`-coloring (`≤ 64 * Δ²` when `1 ≤ Δ` and
`m ≤ (4 * Δ + 1) ^ 5`). -/
theorem linialStepProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ m : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hm : ∀ u, x u < m) :
    (∀ u v, G.Adj u v → (linialStepProtocol Δ m).run G x 1 u ≠
      (linialStepProtocol Δ m).run G x 1 v) ∧
      ∀ u, (linialStepProtocol Δ m).run G x 1 u < linialNextPalette Δ m := by
  have hrun (w) : (linialStepProtocol Δ m).run G x 1 w =
      linialStepColor Δ m (x w) ((G.neighborFinset w).image x) := rfl
  simp only [hrun]
  exact linialStepColor_spec G hΔ hx hm

end Cslib.Distributed.LocalGraph
