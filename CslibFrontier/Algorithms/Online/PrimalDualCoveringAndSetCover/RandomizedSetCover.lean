/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.FractionalCovering
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Randomized Integral Set Cover (`O(log d · log n)`)

This module formalizes the online randomized integral set cover rounding algorithm driven by
Buchbinder–Naor fractional covering (`[AlonAwerbuchAzarBuchbinderNaor2009]` +
`[BuchbinderNaor2009]`). Using `r` independent telescoping-coin streams plus a minimum-cost
backup fallback on uncovered arrivals, the solver guarantees support-wide monotone feasibility and
expected cost at most `(2 (e - 1) (log (d + 1) + 1) * r + |arrivals| * exp (-r)) * OPT`, yielding
`O(log d · log n) · OPT` at `r = ⌈log n⌉₊`.

Note: `[AlonAwerbuchAzarBuchbinderNaor2009]` further derandomizes threshold rounding to obtain a
deterministic `O(log m · log n)` algorithm; this module formalizes the online randomized rounding
step rather than the derandomization.

## Main definitions

* `Cslib.Algorithms.Online.PrimalDualCovering.integralCost`: total cost `∑ j ∈ C, c j` of an
  integral subfamily `C : Finset (Fin m)`.
* `Cslib.Algorithms.Online.PrimalDualCovering.onlineSetCoverRound`: online randomized integral
  set-cover solver running `r` independent telescoping `PMF.coin` streams coupled with `bnUpdate`
  and minimum-cost backup insertion.

## Main results

* `Cslib.Algorithms.Online.PrimalDualCovering.onlineSetCoverRound_spec`: support-wide monotone
  coverage and explicit expected-cost bound for arbitrary stream count `r`.
* `Cslib.Algorithms.Online.PrimalDualCovering.onlineSetCoverRound_log_mul_log`: explicit
  `O(log d · log n)` expected competitive ratio at `r = ⌈log n⌉₊` for `|arrivals| ≤ n`.

## Implementation notes

* The online distribution `onlineSetCoverRoundAux` is decoupled into a product measure
  `setCoverFlipsPMF` over a finite `Fin L → Fin r → Fin m → Bool` coin grid pushed forward by a
  deterministic `replaySetCover` map (`onlineSetCoverRoundAux_eq_map_replay`).
* The fractional trajectory `bnXSeq` is indexed by `Fin (arrivals.length + 1)` rather than a list,
  and identified with prefix calls to `bnSolve` via `bnSolve_append_singleton` so monotonicity,
  per-step coverage, and final-cost bounds come directly from the public `FractionalCovering` API.

## References

* [N. Alon, B. Awerbuch, Y. Azar, N. Buchbinder, and J. Naor, *The Online Set Cover
  Problem*][AlonAwerbuchAzarBuchbinderNaor2009]
* [N. Buchbinder and J. Naor, *Online Primal-Dual Algorithms for Covering and
  Packing*][BuchbinderNaor2009]
-/

public section

namespace Cslib.Algorithms.Online.PrimalDualCovering

open Finset Cslib.Probability
open scoped BigOperators ENNReal unitInterval

/-- Characteristic `{0, 1}` covering row of `S : Finset (Fin m)`. -/
private noncomputable def setCoverRow {m : ℕ} (S : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ S then 1 else 0

/-- Cost `∑ j ∈ C, c j` of an integral subfamily `C : Finset (Fin m)`. -/
@[expose] noncomputable def integralCost {m : ℕ} (c : Fin m → ℝ) (C : Finset (Fin m)) : ℝ :=
  ∑ j ∈ C, c j

open scoped Classical in
/-- Raw real formula for the conditional telescoping inclusion probability raising `p` to `q`. -/
private noncomputable def telescopeProbVal (p q : ℝ) : ℝ :=
  let p' := max 0 (min 1 p)
  let q' := max p' (min 1 q)
  if p' = 1 then 1 else (q' - p') / (1 - p')

private theorem telescopeProbVal_mem (p q : ℝ) : telescopeProbVal p q ∈ I := by
  classical
  unfold telescopeProbVal
  dsimp only
  set p' := max 0 (min 1 p)
  set q' := max p' (min 1 q)
  have hp1 : p' ≤ 1 := max_le zero_le_one (min_le_left 1 p)
  have hqp : p' ≤ q' := le_max_left p' _
  have hq1 : q' ≤ 1 := max_le hp1 (min_le_left 1 q)
  split_ifs with h
  · exact ⟨zero_le_one, le_refl 1⟩
  · have hpos : 0 < 1 - p' := sub_pos.mpr (lt_of_le_of_ne hp1 h)
    exact ⟨div_nonneg (sub_nonneg.mpr hqp) hpos.le, (div_le_one hpos).mpr (by linarith)⟩

/-- Conditional telescoping inclusion probability raising marginal `p` to `q` in `[0, 1]`. -/
private noncomputable def telescopeProb (p q : ℝ) : I :=
  ⟨telescopeProbVal p q, telescopeProbVal_mem p q⟩

open scoped Classical in
private noncomputable def roundStep {m r : ℕ} (c : Fin m → ℝ) (S : Finset (Fin m))
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (flips : Fin r → Fin m → Bool) : (Fin r → Finset (Fin m)) × Finset (Fin m) :=
  let streams' : Fin r → Finset (Fin m) := fun k =>
    streams k ∪ univ.filter fun j => flips k j = true
  let randCov := univ.biUnion streams'
  let backup' :=
    if (S ∩ (randCov ∪ backup)).Nonempty then backup
    else if hS : S.Nonempty then insert (S.exists_min_image c hS).choose backup else backup
  (streams', backup')

open scoped Classical in
/-- Online randomized set-cover rounding with `r` independent telescoping `PMF.coin` streams
driven by `bnUpdate d 1 c` plus minimum-cost backup on uncovered arrivals. -/
private noncomputable def onlineSetCoverRoundAux {m : ℕ} (d r : ℕ) (c x : Fin m → ℝ)
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)) :
    List (Finset (Fin m)) → PMF (List (Finset (Fin m)))
  | [] => PMF.pure []
  | S :: rest =>
      let x' := bnUpdate d 1 c (setCoverRow S) x
      (PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
        PMF.coin (telescopeProb (x j) (x' j))).bind fun flips =>
        let st := roundStep c S streams backup flips
        let cur := univ.biUnion st.1 ∪ st.2
        (onlineSetCoverRoundAux d r c x' st.1 st.2 rest).map (cur :: ·)

/-- Online randomized integral set-cover solver starting from `x = 0` and empty sets. -/
noncomputable def onlineSetCoverRound {m : ℕ} (d r : ℕ) (c : Fin m → ℝ)
    (arrivals : List (Finset (Fin m))) : PMF (List (Finset (Fin m))) :=
  onlineSetCoverRoundAux d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals

/-! ### 1. Telescoping Coin Grid Marginals -/

/-- Independent product distribution over a `(L, r, m)` grid of Boolean coin flips. -/
private noncomputable def coinGridPMF {L r m : ℕ} (p : Fin L → Fin m → I) :
    PMF (Fin L → Fin r → Fin m → Bool) :=
  PMF.pi fun t : Fin L =>
    PMF.pi fun _ : Fin r =>
      PMF.pi fun j : Fin m =>
        PMF.coin (p t j)

/-- Step-wise telescoping coin probabilities induced by a fractional trajectory `xs`. -/
private noncomputable def telescopeProbs {L m : ℕ} (xs : Fin (L + 1) → Fin m → ℝ)
    (t : Fin L) (j : Fin m) : I :=
  telescopeProb (xs t.castSucc j) (xs t.succ j)

private theorem telescopeProb_one_sub {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (1 - min 1 p) * (1 - (telescopeProb p q : ℝ)) = 1 - min 1 q := by
  have hp' : max 0 (min 1 p) = min 1 p := max_eq_right (le_min zero_le_one hp)
  have hmin : min 1 p ≤ min 1 q := min_le_min_left 1 hpq
  unfold telescopeProb telescopeProbVal
  dsimp only
  rw [hp', max_eq_right hmin]
  by_cases h1 : min 1 p = 1
  · have hq1 : min 1 q = 1 := le_antisymm (min_le_left 1 q) (by linarith)
    simp only [h1, hq1, ↓reduceIte, sub_self, mul_zero]
  · simp only [h1, ↓reduceIte]
    have hne : 1 - min 1 p ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring

section CoinGrid

variable {L r m : ℕ}

private theorem prob_all_false_factor (p : Fin L → Fin m → I)
    (T : Finset (Fin L)) (K : Finset (Fin r)) (S : Finset (Fin m))
    (flips : Fin L → Fin r → Fin m → Bool) :
    (coinGridPMF p flips).toReal *
      (if ∀ t ∈ T, ∀ k ∈ K, ∀ j ∈ S, flips t k j = false then (1 : ℝ) else 0) =
    ∏ t : Fin L, ∏ k : Fin r, ∏ j : Fin m,
      ((PMF.coin (p t j) (flips t k j)).toReal *
        if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if flips t k j = false then (1 : ℝ) else 0) else 1) := by
  classical
  unfold coinGridPMF
  simp only [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  congr 1
  by_cases hall : ∀ t ∈ T, ∀ k ∈ K, ∀ j ∈ S, flips t k j = false
  · rw [ite_eq_left hall]
    symm
    refine Finset.prod_eq_one fun t _ => Finset.prod_eq_one fun k _ =>
      Finset.prod_eq_one fun j _ => ?_
    split_ifs with h1 h2
    · rfl
    · obtain ⟨ht, hk, hj⟩ := h1
      exact absurd (hall t ht k hk j hj) h2
    · rfl
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨t, ht, k, hk, j, hj, hne⟩ := hall
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_left ⟨ht, hk, hj⟩, ite_eq_right hne]

private theorem prob_all_false_prefix (p : Fin L → Fin m → I)
    (T : Finset (Fin L)) (K : Finset (Fin r)) (S : Finset (Fin m)) :
    (∑ flips : Fin L → Fin r → Fin m → Bool,
      (coinGridPMF p flips).toReal *
      (if ∀ t ∈ T, ∀ k ∈ K, ∀ j ∈ S, flips t k j = false then (1 : ℝ) else 0)) =
      ∏ t ∈ T, ∏ _ ∈ K, ∏ j ∈ S, (1 - (p t j : ℝ)) := by
  classical
  simp_rw [prob_all_false_factor p T K S]
  -- Factor the sum over the 3D coin grid by `Fintype.prod_sum` along `t`, `k`, and `j`.
  rw [← Fintype.prod_sum (fun (t : Fin L) (f : Fin r → Fin m → Bool) =>
    ∏ k : Fin r, ∏ j : Fin m,
      ((PMF.coin (p t j) (f k j)).toReal *
        if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if f k j = false then (1 : ℝ) else 0) else 1))]
  have hinner : ∀ t : Fin L,
      (∑ f : Fin r → Fin m → Bool, ∏ k : Fin r, ∏ j : Fin m,
        ((PMF.coin (p t j) (f k j)).toReal *
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if f k j = false then (1 : ℝ) else 0) else 1)) =
      if t ∈ T then ∏ _ ∈ K, ∏ j ∈ S, (1 - (p t j : ℝ)) else 1 := by
    intro t
    rw [← Fintype.prod_sum (fun (k : Fin r) (g : Fin m → Bool) =>
      ∏ j : Fin m,
        ((PMF.coin (p t j) (g j)).toReal *
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if g j = false then (1 : ℝ) else 0) else 1))]
    have hinner2 : ∀ k : Fin r,
        (∑ g : Fin m → Bool, ∏ j : Fin m,
          ((PMF.coin (p t j) (g j)).toReal *
            if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if g j = false then (1 : ℝ) else 0) else 1)) =
        if t ∈ T ∧ k ∈ K then ∏ j ∈ S, (1 - (p t j : ℝ)) else 1 := by
      intro k
      rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) =>
        (PMF.coin (p t j) b).toReal *
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if b = false then (1 : ℝ) else 0) else 1)]
      have hbit : ∀ j : Fin m,
          (∑ b : Bool, (PMF.coin (p t j) b).toReal *
            if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if b = false then (1 : ℝ) else 0) else 1) =
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then 1 - (p t j : ℝ) else 1 := by
        intro j
        rw [Fintype.sum_bool]
        simp only [PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
        split_ifs <;> ring
      simp_rw [hbit]
      by_cases htk : t ∈ T ∧ k ∈ K
      · simp only [htk, true_and, ↓reduceIte, Finset.prod_ite_mem, Finset.univ_inter]
      · have hnot : ∀ j : Fin m, ¬(t ∈ T ∧ k ∈ K ∧ j ∈ S) := fun _ ⟨ht, hk, _⟩ => htk ⟨ht, hk⟩
        simp only [htk, hnot, ↓reduceIte, Finset.prod_const_one]
    simp_rw [hinner2]
    by_cases ht : t ∈ T
    · simp only [ht, true_and, ↓reduceIte, Finset.prod_ite_mem, Finset.univ_inter]
    · simp only [ht, false_and, ↓reduceIte, Finset.prod_const_one]
  simp_rw [hinner]
  simp only [Finset.prod_ite_mem, Finset.univ_inter]

private theorem prod_telescope_one_sub (xs : Fin (L + 1) → Fin m → ℝ)
    (hx0 : ∀ j, xs 0 j = 0) (hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j)
    (j : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ L),
      (∏ t ∈ Finset.univ.filter (fun t : Fin L => t.val < k),
        (1 - (telescopeProbs xs t j : ℝ))) =
      1 - min 1 (xs ⟨k, Nat.lt_succ_of_le hk⟩ j) := by
  have hx_nonneg : ∀ (k : ℕ) (hk : k ≤ L), 0 ≤ xs ⟨k, Nat.lt_succ_of_le hk⟩ j := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0, hx0]
    | succ k ih =>
      intro hk
      exact le_trans (ih (Nat.le_of_succ_le hk)) (hmono ⟨k, hk⟩ j)
  intro k
  induction k with
  | zero =>
    intro _
    have hempty : (Finset.univ.filter fun t : Fin L => t.val < 0) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
        Finset.notMem_empty]
    have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
    rw [hempty, Finset.prod_empty, h0, hx0]
    simp only [min_eq_right zero_le_one, sub_zero]
  | succ k ih =>
    intro hk
    set tLast : Fin L := ⟨k, hk⟩
    have hsplit : (Finset.univ.filter fun t : Fin L => t.val < k + 1) =
        insert tLast (Finset.univ.filter fun t : Fin L => t.val < k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, tLast,
        Fin.ext_iff]
      omega
    have hnotmem : tLast ∉ (Finset.univ.filter fun t : Fin L => t.val < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tLast, lt_self_iff_false,
        not_false_eq_true]
    rw [hsplit, Finset.prod_insert hnotmem, mul_comm, ih (Nat.le_of_succ_le hk)]
    exact telescopeProb_one_sub (hx_nonneg k (Nat.le_of_succ_le hk)) (hmono tLast j)

private theorem prob_stream_hit_eq (xs : Fin (L + 1) → Fin m → ℝ)
    (h0 : ∀ j, xs 0 j = 0) (hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j)
    (k : Fin r) (j : Fin m) :
    (∑ flips : Fin L → Fin r → Fin m → Bool,
      (coinGridPMF (telescopeProbs xs) flips).toReal *
        (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0)) =
      min 1 (xs (Fin.last L) j) := by
  classical
  have hcomp : ∀ flips : Fin L → Fin r → Fin m → Bool,
      (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0) =
      1 - (if ∀ t ∈ (Finset.univ : Finset (Fin L)), ∀ k' ∈ ({k} : Finset (Fin r)),
          ∀ j' ∈ ({j} : Finset (Fin m)), flips t k' j' = false then (1 : ℝ) else 0) := by
    intro flips
    have hiff : (∀ t ∈ (Finset.univ : Finset (Fin L)), ∀ k' ∈ ({k} : Finset (Fin r)),
          ∀ j' ∈ ({j} : Finset (Fin m)), flips t k' j' = false) ↔
        ¬(∃ t : Fin L, flips t k j = true) := by
      simp only [Finset.mem_univ, Finset.mem_singleton, forall_eq, true_implies, not_exists,
        Bool.not_eq_true]
    by_cases hex : ∃ t : Fin L, flips t k j = true
    · rw [ite_eq_left hex, ite_eq_right (fun h => (hiff.mp h) hex), sub_zero]
    · rw [ite_eq_right hex, ite_eq_left (hiff.mpr hex), sub_self]
  simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal]
  rw [prob_all_false_prefix (telescopeProbs xs) Finset.univ {k} {j}]
  simp only [Finset.prod_singleton]
  have hall : (Finset.univ : Finset (Fin L)) = Finset.univ.filter fun t : Fin L => t.val < L := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_filter, t.isLt, and_self]
  rw [hall, prod_telescope_one_sub xs h0 hmono j L (le_refl L)]
  change 1 - (1 - min 1 (xs (Fin.last L) j)) = _
  ring

private theorem prob_backup_round_le_exp (xs : Fin (L + 1) → Fin m → ℝ)
    (h0 : ∀ j, xs 0 j = 0) (hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j)
    {t : Fin L} {S : Finset (Fin m)} (hcov : 1 ≤ ∑ j ∈ S, xs t.succ j) :
    (∑ flips : Fin L → Fin r → Fin m → Bool,
      (coinGridPMF (telescopeProbs xs) flips).toReal *
      (if ∀ k : Fin r, ∀ j ∈ S, ∀ s : Fin L, s.val ≤ t.val → flips s k j = false
        then (1 : ℝ) else 0)) ≤ Real.exp (-(r : ℝ)) := by
  classical
  set T : Finset (Fin L) := Finset.univ.filter fun s : Fin L => s.val < t.val + 1
  -- Rewrite the miss event on rounds `0..t` as a product over `r` independent streams.
  have hcond : ∀ flips : Fin L → Fin r → Fin m → Bool,
      (∀ k : Fin r, ∀ j ∈ S, ∀ s : Fin L, s.val ≤ t.val → flips s k j = false) ↔
      (∀ s ∈ T, ∀ k ∈ (Finset.univ : Finset (Fin r)), ∀ j ∈ S, flips s k j = false) := by
    intro flips
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    exact ⟨fun h s hs k _ j hj => h k j hj s hs, fun h k j hj s hs => h s hs k trivial j hj⟩
  simp_rw [hcond]
  rw [prob_all_false_prefix (telescopeProbs xs) T Finset.univ S]
  have hswap : (∏ s ∈ T, ∏ _ ∈ (Finset.univ : Finset (Fin r)),
        ∏ j ∈ S, (1 - (telescopeProbs xs s j : ℝ))) =
      (∏ j ∈ S, ∏ s ∈ T, (1 - (telescopeProbs xs s j : ℝ))) ^ r := by
    rw [Finset.prod_comm]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_comm]
  rw [hswap]
  have htele : ∀ j ∈ S, ∏ s ∈ T, (1 - (telescopeProbs xs s j : ℝ)) = 1 - min 1 (xs t.succ j) :=
    fun j _ => prod_telescope_one_sub xs h0 hmono j (t.val + 1) t.isLt
  rw [Finset.prod_congr rfl htele]
  -- Bound the single-stream miss probability by `exp (-1)` via `1 - u ≤ exp (-u)`.
  have hbase_nonneg : 0 ≤ ∏ j ∈ S, (1 - min 1 (xs t.succ j)) :=
    Finset.prod_nonneg fun j _ => sub_nonneg.mpr (min_le_left 1 _)
  have hbase_le : ∏ j ∈ S, (1 - min 1 (xs t.succ j)) ≤ Real.exp (-1) := by
    by_cases hbig : ∃ j ∈ S, 1 ≤ xs t.succ j
    · obtain ⟨j, hj, hge1⟩ := hbig
      rw [Finset.prod_eq_zero hj (by rw [min_eq_left hge1, sub_self])]
      exact (Real.exp_pos _).le
    · push Not at hbig
      calc
        ∏ j ∈ S, (1 - min 1 (xs t.succ j)) = ∏ j ∈ S, (1 - xs t.succ j) :=
          Finset.prod_congr rfl fun j hj => by rw [min_eq_right (hbig j hj).le]
        _ ≤ ∏ j ∈ S, Real.exp (-xs t.succ j) :=
          Finset.prod_le_prod₀ (fun j hj => by linarith [hbig j hj])
            (fun j _ => by linarith [Real.add_one_le_exp (-xs t.succ j)])
        _ = Real.exp (-∑ j ∈ S, xs t.succ j) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg hcov)
  calc
    (∏ j ∈ S, (1 - min 1 (xs t.succ j))) ^ r ≤ (Real.exp (-1)) ^ r :=
      pow_le_pow_left₀ hbase_nonneg hbase_le r
    _ = Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

end CoinGrid

/-! ### 2. Replay Coupling, Support Feasibility, and Expected Cost -/

/-- Support invariant for trajectories emitted by `onlineSetCoverRoundAux`. -/
private structure RoundSupportInv {m r : ℕ} (streams : Fin r → Finset (Fin m))
    (backup : Finset (Fin m)) (arrivals traj : List (Finset (Fin m))) : Prop where
  length_eq : traj.length = arrivals.length
  chain : traj.IsChain (· ⊆ ·)
  head_superset : ∀ hne : traj ≠ [], univ.biUnion streams ∪ backup ⊆ traj.head hne
  covers : ∀ t : Fin arrivals.length,
    (arrivals[t.val] ∩ traj[t.val]'(t.isLt.trans_eq length_eq.symm)).Nonempty

/-- Fractional trajectory produced by running `bnUpdate d 1 c` along `arrivals` from `x`. -/
private noncomputable def bnXSeq {m : ℕ} (d : ℕ) (c : Fin m → ℝ) (x : Fin m → ℝ) :
    (arrivals : List (Finset (Fin m))) → Fin (arrivals.length + 1) → Fin m → ℝ
  | [] => fun _ => x
  | S :: rest => Fin.cons x (bnXSeq d c (bnUpdate d 1 c (setCoverRow S) x) rest)

/-- Coin-grid distribution driving the online rounding trajectory from initial state `x`. -/
private noncomputable def setCoverFlipsPMF {m : ℕ} (d r : ℕ) (c x : Fin m → ℝ)
    (arrivals : List (Finset (Fin m))) :
    PMF (Fin arrivals.length → Fin r → Fin m → Bool) :=
  coinGridPMF (telescopeProbs (bnXSeq d c x arrivals))

open scoped Classical in
/-- Deterministic trajectory replayed from a realized grid of stream coin flips. -/
private noncomputable def replaySetCover {m : ℕ} (d r : ℕ) (c x : Fin m → ℝ)
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)) :
    (arrivals : List (Finset (Fin m))) →
      (Fin arrivals.length → Fin r → Fin m → Bool) → List (Finset (Fin m))
  | [], _ => []
  | S :: rest, flips =>
      let x' := bnUpdate d 1 c (setCoverRow S) x
      let st := roundStep c S streams backup (flips 0)
      let cur := univ.biUnion st.1 ∪ st.2
      cur :: replaySetCover d r c x' st.1 st.2 rest (Fin.tail flips)

section ReplayAnalysis

variable {m d r : ℕ} {c : Fin m → ℝ}

private theorem onlineSetCoverRoundAux_support :
    ∀ (arrivals : List (Finset (Fin m))) (x : Fin m → ℝ)
      (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)),
      (∀ S ∈ arrivals, S.Nonempty) →
      ∀ traj ∈ (onlineSetCoverRoundAux d r c x streams backup arrivals).support,
        RoundSupportInv streams backup arrivals traj := by
  intro arrivals
  induction arrivals with
  | nil =>
    intro x streams backup _ traj htraj
    supp_cases htraj [onlineSetCoverRoundAux]
    exact ⟨rfl, List.IsChain.nil, fun h => absurd rfl h, fun t => t.elim0⟩
  | cons S rest ih =>
    intro x streams backup hne traj htraj
    supp_cases htraj [onlineSetCoverRoundAux] with ⟨flips, -, restTraj, hrest_supp, rfl⟩
    set st := roundStep c S streams backup flips
    set cur := univ.biUnion st.1 ∪ st.2
    have hrest := ih (bnUpdate d 1 c (setCoverRow S) x) st.1 st.2
      (fun T hT => hne T (List.mem_cons_of_mem S hT)) restTraj hrest_supp
    have hsub_prev : univ.biUnion streams ∪ backup ⊆ cur := by
      have hs1 : univ.biUnion streams ⊆ univ.biUnion st.1 := by
        intro j hj
        obtain ⟨k, _, hjk⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_union_left _ hjk⟩
      have hs2 : backup ⊆ st.2 := by
        simp only [st, roundStep]
        split_ifs
        · exact Finset.Subset.refl _
        · exact Finset.subset_insert _ _
        · exact Finset.Subset.refl _
      exact Finset.union_subset_union hs1 hs2
    have hcur_cov : (S ∩ cur).Nonempty := by
      by_cases hhit : (S ∩ (univ.biUnion st.1 ∪ backup)).Nonempty
      · simp only [cur, st, roundStep] at hhit ⊢
        simp only [hhit, ↓reduceIte]
      · have hS : S.Nonempty := hne S List.mem_cons_self
        have hmemS : (S.exists_min_image c hS).choose ∈ S := (S.exists_min_image c hS).choose_spec.1
        refine ⟨(S.exists_min_image c hS).choose, Finset.mem_inter.mpr ⟨hmemS, ?_⟩⟩
        simp only [cur, st, roundStep] at hhit ⊢
        simp only [hhit, hS, ↓reduceIte, ↓reduceDIte, Finset.mem_union, Finset.mem_insert,
          true_or, or_true]
    refine ⟨by simp only [List.length_cons, hrest.length_eq], ?_, fun _ => hsub_prev, ?_⟩
    · cases restTraj with
      | nil => exact List.isChain_singleton cur
      | cons c2 cs =>
        exact List.IsChain.cons_cons (hrest.head_superset (List.cons_ne_nil c2 cs)) hrest.chain
    · intro t
      cases t using Fin.cases with
      | zero => simpa only [Fin.val_zero, List.getElem_cons_zero, cur, st, roundStep] using hcur_cov
      | succ t' => simpa only [Fin.val_succ, List.getElem_cons_succ] using hrest.covers t'

private theorem bnXSeq_eq_bnSolve_append (pref : List (Fin m → ℝ))
    (arrivals : List (Finset (Fin m))) (t : Fin (arrivals.length + 1)) :
    bnXSeq d c (bnSolve d 1 c pref) arrivals t =
      bnSolve d 1 c (pref ++ (arrivals.take t.val).map setCoverRow) := by
  induction arrivals generalizing pref with
  | nil =>
    have ht0 : t = 0 := Fin.eq_zero t
    subst ht0
    simp only [bnXSeq, Fin.val_zero, List.take_zero, List.map_nil, List.append_nil]
  | cons S rest ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [bnXSeq, Fin.cons_zero, Fin.val_zero, List.take_zero, List.map_nil,
        List.append_nil]
    | succ t' =>
      simp only [bnXSeq, Fin.cons_succ, Fin.val_succ, List.take_succ_cons, List.map_cons]
      rw [← bnSolve_append_singleton d 1 c pref (setCoverRow S),
        ih (pref ++ [setCoverRow S]) t', List.append_assoc, List.singleton_append]

private theorem onlineSetCoverRoundAux_eq_map_replay :
    ∀ (arrivals : List (Finset (Fin m))) (x : Fin m → ℝ)
      (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)),
      onlineSetCoverRoundAux d r c x streams backup arrivals =
        (setCoverFlipsPMF d r c x arrivals).map
          (replaySetCover d r c x streams backup arrivals) := by
  intro arrivals
  induction arrivals with
  | nil =>
    intro x streams backup
    ext traj
    simp only [onlineSetCoverRoundAux, replaySetCover, PMF.map_apply, PMF.pure_apply]
    by_cases h : traj = []
    · subst h
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp only [h, ↓reduceIte, tsum_zero]
  | cons S rest ih =>
    intro x streams backup
    unfold onlineSetCoverRoundAux
    rw [setCoverFlipsPMF, coinGridPMF, PMF.pi_fin_succ_dep]
    simp only [PMF.map_bind, PMF.map_comp]
    have hfirst : ∀ j : Fin m,
        telescopeProbs (bnXSeq d c x (S :: rest)) 0 j =
          telescopeProb (x j) (bnUpdate d 1 c (setCoverRow S) x j) := by
      intro j
      unfold telescopeProbs
      have h1 : bnXSeq d c (bnUpdate d 1 c (setCoverRow S) x) rest 0 =
          bnUpdate d 1 c (setCoverRow S) x := by
        cases rest <;> rfl
      simp only [bnXSeq, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h1]
    simp_rw [hfirst]
    refine congrArg (PMF.bind _) (funext fun f0 => ?_)
    set st := roundStep c S streams backup f0
    have hrec := ih (bnUpdate d 1 c (setCoverRow S) x) st.1 st.2
    change (onlineSetCoverRoundAux d r c (bnUpdate d 1 c (setCoverRow S) x) st.1 st.2 rest).map
        ((univ.biUnion st.1 ∪ st.2) :: ·) = _
    rw [hrec, PMF.map_comp]
    rfl

private theorem roundStep_backup_cost_le {opt : Finset (Fin m)}
    (hc : ∀ j, 0 < c j) {S : Finset (Fin m)} (hS : S.Nonempty) (hSopt : (S ∩ opt).Nonempty)
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (f0 : Fin r → Fin m → Bool) :
    integralCost c (roundStep c S streams backup f0).2 ≤ integralCost c backup +
      if ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ f0 k j = false
      then integralCost c opt else 0 := by
  classical
  set st := roundStep c S streams backup f0
  have hopt_nonneg : 0 ≤ integralCost c opt := Finset.sum_nonneg fun j _ => (hc j).le
  by_cases hhit : (S ∩ (univ.biUnion st.1 ∪ backup)).Nonempty
  · have hst2 : st.2 = backup := by
      simp only [st, roundStep] at hhit ⊢
      simp only [hhit, ↓reduceIte]
    rw [hst2]
    split_ifs <;> linarith
  · have hall : ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ f0 k j = false := by
      intro k j hjS
      have hj_not : j ∉ univ.biUnion st.1 := fun h =>
        hhit ⟨j, Finset.mem_inter.mpr ⟨hjS, Finset.mem_union_left _ h⟩⟩
      have hj_notk : j ∉ st.1 k := fun h =>
        hj_not (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩)
      simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hj_notk
      exact ⟨hj_notk.1, Bool.eq_false_iff.mpr hj_notk.2⟩
    rw [ite_eq_left hall]
    have hb'_eq : st.2 = insert (S.exists_min_image c hS).choose backup := by
      simp only [st, roundStep] at hhit ⊢
      simp only [hhit, hS, ↓reduceIte, ↓reduceDIte]
    rw [hb'_eq]
    obtain ⟨jStar, hjStar⟩ := hSopt
    have hmin_le : c (S.exists_min_image c hS).choose ≤ c jStar :=
      (S.exists_min_image c hS).choose_spec.2 jStar (Finset.mem_inter.mp hjStar).1
    have hc_le_opt : c jStar ≤ integralCost c opt :=
      Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_inter.mp hjStar).2
    have hins : integralCost c (insert (S.exists_min_image c hS).choose backup) ≤
        c (S.exists_min_image c hS).choose + integralCost c backup := by
      unfold integralCost
      by_cases hm : (S.exists_min_image c hS).choose ∈ backup
      · rw [Finset.insert_eq_of_mem hm]
        linarith [hc (S.exists_min_image c hS).choose]
      · rw [Finset.sum_insert hm]
    linarith

private theorem replaySetCover_backup_sum_cons (opt : Finset (Fin m))
    (S S2 : Finset (Fin m)) (rest2 : List (Finset (Fin m)))
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (flips : Fin (S :: S2 :: rest2).length → Fin r → Fin m → Bool) :
    (∑ t : Fin (S :: S2 :: rest2).length,
      if ∀ k : Fin r, ∀ j ∈ (S :: S2 :: rest2)[t.val],
        j ∉ streams k ∧ ∀ s : Fin (S :: S2 :: rest2).length, s.val ≤ t.val → flips s k j = false
      then integralCost c opt else 0) =
    (if ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false
      then integralCost c opt else 0) +
    ∑ t : Fin (S2 :: rest2).length,
      if ∀ k : Fin r, ∀ j ∈ (S2 :: rest2)[t.val],
        j ∉ (roundStep c S streams backup (flips 0)).1 k ∧
          ∀ s : Fin (S2 :: rest2).length, s.val ≤ t.val → Fin.tail flips s k j = false
      then integralCost c opt else 0 := by
  classical
  set st := roundStep c S streams backup (flips 0)
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, List.getElem_cons_zero]
    have hiff : (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧
        ∀ s : Fin (rest2.length + 1 + 1), s.val ≤ 0 → flips s k j = false) ↔
      (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false) := by
      constructor <;> intro h k j hj
      · exact ⟨(h k j hj).1, (h k j hj).2 0 (le_refl 0)⟩
      · exact ⟨(h k j hj).1, fun s hs => by
          have hs0 : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
          subst hs0
          exact (h k j hj).2⟩
    simp only [hiff]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : (∀ k : Fin r, ∀ j ∈ (S2 :: rest2)[t.val],
          j ∉ streams k ∧ ∀ s : Fin (rest2.length + 1 + 1), s.val ≤ t.val + 1 →
            flips s k j = false) ↔
        (∀ k : Fin r, ∀ j ∈ (S2 :: rest2)[t.val],
          j ∉ st.1 k ∧ ∀ s : Fin (rest2.length + 1), s.val ≤ t.val →
            Fin.tail flips s k j = false) := by
      constructor <;> intro h k j hj
      · obtain ⟨hns, hall⟩ := h k j hj
        refine ⟨?_, fun s hs => hall s.succ (Nat.add_le_add_right hs 1)⟩
        simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or]
        have h0 := hall 0 (Nat.zero_le _)
        exact ⟨hns, h0.symm ▸ Bool.false_ne_true⟩
      · obtain ⟨hns', hall⟩ := h k j hj
        simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hns'
        refine ⟨hns'.1, fun s hs => ?_⟩
        cases s using Fin.cases with
        | zero => exact Bool.eq_false_iff.mpr hns'.2
        | succ s' => exact hall s' (Nat.le_of_succ_le_succ hs)
    simp only [Fin.val_succ, List.getElem_cons_succ, hiff]

private theorem replaySetCover_cost_le_singleton {opt : Finset (Fin m)}
    (hc : ∀ j, 0 < c j) (x : Fin m → ℝ) (S : Finset (Fin m))
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (flips : Fin ([S] : List (Finset (Fin m))).length → Fin r → Fin m → Bool)
    (hS : S.Nonempty) (hSopt : (S ∩ opt).Nonempty) :
    integralCost c ((replaySetCover d r c x streams backup [S] flips).getLastD ∅) ≤
      integralCost c backup +
      (∑ k : Fin r, ∑ j : Fin m,
        if j ∈ streams k ∨ ∃ t : Fin ([S] : List _).length, flips t k j = true then c j else 0) +
      (∑ t : Fin ([S] : List _).length,
        if ∀ k : Fin r, ∀ j ∈ ([S] : List _)[t.val],
          j ∉ streams k ∧ ∀ s : Fin ([S] : List _).length, s.val ≤ t.val → flips s k j = false
        then integralCost c opt else 0) := by
  classical
  set st := roundStep c S streams backup (flips 0)
  set cur := univ.biUnion st.1 ∪ st.2
  have hbackup_step := roundStep_backup_cost_le hc hS hSopt streams backup (flips 0)
  have hlast : (replaySetCover d r c x streams backup [S] flips).getLastD ∅ = cur := rfl
  rw [hlast]
  have hcov_le : integralCost c cur ≤ integralCost c st.2 +
      ∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0 := by
    have h1 : integralCost c cur ≤ integralCost c (univ.biUnion st.1) + integralCost c st.2 :=
      Finset.sum_union_le_of_nonneg fun j _ => (hc j).le
    have h2 : integralCost c (univ.biUnion st.1) ≤
        ∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0 := by
      calc
        ∑ j ∈ univ.biUnion st.1, c j ≤ ∑ k : Fin r, ∑ j ∈ st.1 k, c j :=
          Finset.sum_biUnion_le_of_nonneg Finset.univ st.1 fun j _ => (hc j).le
        _ = ∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  have hs_eq : (∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0) =
      ∑ k : Fin r, ∑ j : Fin m,
        if j ∈ streams k ∨ ∃ t : Fin ([S] : List _).length, flips t k j = true
        then c j else 0 := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : j ∈ st.1 k ↔
        j ∈ streams k ∨ ∃ t : Fin ([S] : List _).length, flips t k j = true := by
      simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.length_singleton, Fin.exists_fin_one]
    simp only [hiff]
  have hb_eq : (∑ t : Fin ([S] : List _).length,
        if ∀ k : Fin r, ∀ j ∈ ([S] : List _)[t.val],
          j ∉ streams k ∧ ∀ s : Fin ([S] : List _).length, s.val ≤ t.val → flips s k j = false
        then integralCost c opt else 0) =
      if ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false
      then integralCost c opt else 0 := by
    simp only [List.length_singleton]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, List.getElem_cons_zero]
    have hiff : (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧
          ∀ s : Fin 1, s.val ≤ 0 → flips s k j = false) ↔
        (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false) := by
      constructor <;> intro h k j hj
      · exact ⟨(h k j hj).1, (h k j hj).2 0 (le_refl 0)⟩
      · exact ⟨(h k j hj).1, fun s _ => by
          rw [Fin.eq_zero s]
          exact (h k j hj).2⟩
    simp only [hiff]
  rw [hb_eq, ← hs_eq]
  linarith

private theorem replaySetCover_cost_le {opt : Finset (Fin m)} (hc : ∀ j, 0 < c j) :
    ∀ (arrivals : List (Finset (Fin m))) (x : Fin m → ℝ)
      (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
      (flips : Fin arrivals.length → Fin r → Fin m → Bool),
      (∀ S ∈ arrivals, S.Nonempty ∧ (S ∩ opt).Nonempty) →
      integralCost c ((replaySetCover d r c x streams backup arrivals flips).getLastD ∅) ≤
        integralCost c backup +
        (∑ k : Fin r, ∑ j : Fin m,
          if j ∈ streams k ∨ ∃ t : Fin arrivals.length, flips t k j = true then c j else 0) +
        (∑ t : Fin arrivals.length,
          if ∀ k : Fin r, ∀ j ∈ arrivals[t.val],
            j ∉ streams k ∧ ∀ s : Fin arrivals.length, s.val ≤ t.val → flips s k j = false
          then integralCost c opt else 0) := by
  classical
  intro arrivals
  induction arrivals with
  | nil =>
    intro x streams backup flips _
    have h0 : integralCost c ((replaySetCover d r c x streams backup [] flips).getLastD ∅) = 0 := by
      simp only [replaySetCover, List.getLastD_nil, integralCost, Finset.sum_empty]
    have hb : 0 ≤ integralCost c backup := Finset.sum_nonneg fun j _ => (hc j).le
    have hs : 0 ≤ ∑ k : Fin r, ∑ j : Fin m, if j ∈ streams k ∨ ∃ t : Fin 0, flips t k j = true
        then c j else 0 := by
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact (hc j).le
      · exact le_refl 0
    rw [h0]
    simp only [List.length_nil, Fin.sum_univ_zero, add_zero]
    linarith
  | cons S rest ih =>
    intro x streams backup flips harr
    cases rest with
    | nil =>
      exact replaySetCover_cost_le_singleton hc x S streams backup flips
        (harr S List.mem_cons_self).1 (harr S List.mem_cons_self).2
    | cons S2 rest2 =>
      set x' := bnUpdate d 1 c (setCoverRow S) x
      set st := roundStep c S streams backup (flips 0)
      have hbackup_step := roundStep_backup_cost_le hc (harr S List.mem_cons_self).1
        (harr S List.mem_cons_self).2 streams backup (flips 0)
      have hlast : (replaySetCover d r c x streams backup (S :: S2 :: rest2) flips).getLastD ∅ =
          (replaySetCover d r c x' st.1 st.2 (S2 :: rest2) (Fin.tail flips)).getLastD ∅ := by
        simp only [replaySetCover, List.getLastD_cons]
        rfl
      rw [hlast]
      have hih := ih x' st.1 st.2 (Fin.tail flips)
        (fun T hT => harr T (List.mem_cons_of_mem S hT))
      have hs_eq : (∑ k : Fin r, ∑ j : Fin m,
            if j ∈ st.1 k ∨ ∃ t : Fin (S2 :: rest2).length, Fin.tail flips t k j = true
            then c j else 0) =
          ∑ k : Fin r, ∑ j : Fin m,
            if j ∈ streams k ∨ ∃ t : Fin (S :: S2 :: rest2).length, flips t k j = true
            then c j else 0 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : (j ∈ st.1 k ∨ ∃ t : Fin (S2 :: rest2).length, Fin.tail flips t k j = true) ↔
            (j ∈ streams k ∨ ∃ t : Fin (S :: S2 :: rest2).length, flips t k j = true) := by
          simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            List.length_cons, Fin.exists_fin_succ, Fin.tail, or_assoc]
        simp only [hiff]
      rw [replaySetCover_backup_sum_cons opt S S2 rest2 streams backup flips, ← hs_eq]
      linarith

private theorem onlineSetCoverRound_expect_split
    {arrivals : List (Finset (Fin m))} {opt : Finset (Fin m)} (hc : ∀ j, 0 < c j)
    (harr : ∀ S ∈ arrivals, S.Nonempty ∧ (S ∩ opt).Nonempty) :
    (∑ flips, (setCoverFlipsPMF d r c (fun _ => 0) arrivals flips).toReal * integralCost c
        ((replaySetCover d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals flips).getLastD ∅)) ≤
      (∑ k : Fin r, ∑ j : Fin m, c j *
        ∑ flips, (setCoverFlipsPMF d r c (fun _ => 0) arrivals flips).toReal *
          (if ∃ t : Fin arrivals.length, flips t k j = true then (1 : ℝ) else 0)) +
      (∑ t : Fin arrivals.length, integralCost c opt *
        ∑ flips, (setCoverFlipsPMF d r c (fun _ => 0) arrivals flips).toReal *
          (if ∀ k : Fin r, ∀ j ∈ arrivals[t.val], ∀ s : Fin arrivals.length, s.val ≤ t.val →
            flips s k j = false then (1 : ℝ) else 0)) := by
  classical
  have hpt : ∀ flips, integralCost c
      ((replaySetCover d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals flips).getLastD ∅) ≤
      (∑ k : Fin r, ∑ j : Fin m,
        if ∃ t : Fin arrivals.length, flips t k j = true then c j else 0) +
      (∑ t : Fin arrivals.length, if ∀ k : Fin r, ∀ j ∈ arrivals[t.val],
          ∀ s : Fin arrivals.length, s.val ≤ t.val → flips s k j = false
        then integralCost c opt else 0) := fun flips => by
    have h := replaySetCover_cost_le (d := d) (r := r) (opt := opt) hc arrivals (fun _ => 0)
      (fun _ => ∅) ∅ flips harr
    simpa only [integralCost, Finset.sum_empty, zero_add, Finset.notMem_empty, false_or,
      not_false_eq_true, true_and] using h
  refine (Finset.sum_le_sum fun flips _ =>
    mul_le_mul_of_nonneg_left (hpt flips) ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun flips _ => by split_ifs <;> ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun flips _ => by split_ifs <;> ring

private theorem setCoverRow_opt_feasible {arrivals : List (Finset (Fin m))}
    {opt : Finset (Fin m)} (harr : ∀ S ∈ arrivals, (S ∩ opt).Nonempty) :
    IsPrimalFeasible (arrivals.map setCoverRow) (setCoverRow opt) := by
  refine ⟨fun j => ?_, fun a ha => ?_⟩
  · simp only [setCoverRow]
    split_ifs <;> norm_num
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j0, hj0⟩ := harr S hS
    have hterm : 1 ≤ setCoverRow S j0 * setCoverRow opt j0 := by
      simp only [setCoverRow, (Finset.mem_inter.mp hj0).1, (Finset.mem_inter.mp hj0).2,
        ↓reduceIte, mul_one, le_refl]
    refine le_trans hterm (Finset.single_le_sum (f := fun j => setCoverRow S j * setCoverRow opt j)
      (fun j _ => ?_) (Finset.mem_univ j0))
    simp only [setCoverRow]
    split_ifs <;> norm_num

private theorem onlineSetCoverRound_stream_term_le
    {arrivals : List (Finset (Fin m))} (hc : ∀ j, 0 < c j)
    (h0 : ∀ j, bnXSeq d c (fun _ => 0) arrivals 0 j = 0)
    (hmono : ∀ t : Fin arrivals.length, ∀ j,
      bnXSeq d c (fun _ => 0) arrivals t.castSucc j ≤ bnXSeq d c (fun _ => 0) arrivals t.succ j) :
    (∑ k : Fin r, ∑ j : Fin m, c j *
      ∑ flips, (setCoverFlipsPMF d r c (fun _ => 0) arrivals flips).toReal *
        (if ∃ t : Fin arrivals.length, flips t k j = true then (1 : ℝ) else 0)) ≤
      (r : ℝ) * primalCost c (bnSolve d 1 c (arrivals.map setCoverRow)) := by
  classical
  set xs := bnXSeq d c (fun _ => 0) arrivals
  have hx_end : xs (Fin.last arrivals.length) = bnSolve d 1 c (arrivals.map setCoverRow) := by
    have h := bnXSeq_eq_bnSolve_append (d := d) (c := c) [] arrivals (Fin.last arrivals.length)
    simpa only [bnSolve_nil, List.nil_append, Fin.val_last, List.take_length] using h
  have hst : ∀ (k : Fin r) (j : Fin m),
      (∑ flips, (setCoverFlipsPMF d r c (fun _ => 0) arrivals flips).toReal *
        (if ∃ t : Fin arrivals.length, flips t k j = true then (1 : ℝ) else 0)) =
      min 1 (xs (Fin.last arrivals.length) j) := fun k j =>
    prob_stream_hit_eq xs h0 hmono k j
  simp_rw [hst, hx_end]
  exact (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_right 1 _) (hc j).le).trans_eq
    (by simp only [primalCost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- **Online randomized set cover (`[AlonAwerbuchAzarBuchbinderNaor2009]` +
`[BuchbinderNaor2009]`):** support feasibility and expected cost bound for `r` independent
telescoping-coin rounding streams driven by `bnSolve`. -/
theorem onlineSetCoverRound_spec {arrivals : List (Finset (Fin m))} {opt : Finset (Fin m)}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j)
    (harr : ∀ S ∈ arrivals, S.Nonempty ∧ #S ≤ d ∧ (S ∩ opt).Nonempty) :
    (∀ traj ∈ (onlineSetCoverRound d r c arrivals).support,
      ∃ hlen : traj.length = arrivals.length, traj.IsChain (· ⊆ ·) ∧
        ∀ t : Fin arrivals.length,
          (arrivals[t.val] ∩ traj[t.val]'(t.isLt.trans_eq hlen.symm)).Nonempty) ∧
    (∑' traj, ((onlineSetCoverRound d r c arrivals) traj).toReal *
        integralCost c (traj.getLastD ∅)) ≤
      (2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) + 1) + 1) * (r : ℝ) +
        (arrivals.length : ℝ) * Real.exp (-(r : ℝ))) * integralCost c opt := by
  classical
  constructor
  · intro traj htraj
    have hsup := onlineSetCoverRoundAux_support arrivals (fun _ => 0) (fun _ => ∅) ∅
      (fun S hS => (harr S hS).1) traj htraj
    exact ⟨hsup.length_eq, hsup.chain, hsup.covers⟩
  · -- Push the expectation forward along the deterministic coin-grid replay map.
    unfold onlineSetCoverRound
    rw [onlineSetCoverRoundAux_eq_map_replay]
    have hpush := PMF.tsum_map_mul (setCoverFlipsPMF d r c (fun _ => 0) arrivals)
      (replaySetCover d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals)
      (fun traj => ENNReal.ofReal (integralCost c (traj.getLastD ∅)))
    have hscore : ∀ traj : List (Finset (Fin m)), 0 ≤ integralCost c (traj.getLastD ∅) :=
      fun _ => Finset.sum_nonneg fun j _ => (hc j).le
    conv_rhs at hpush => rw [tsum_fintype]
    ennreal_to_real at hpush
    rw [hpush]
    -- Identify the fractional trajectory `xs` with prefix calls to `bnSolve`.
    set L := arrivals.length
    set xs := bnXSeq d c (fun _ => 0) arrivals
    have hxs_eq : ∀ t : Fin (L + 1),
        xs t = bnSolve d 1 c ((arrivals.take t.val).map setCoverRow) := fun t => by
      simpa only [bnSolve_nil, List.nil_append] using
        bnXSeq_eq_bnSolve_append (d := d) (c := c) [] arrivals t
    have hvalid_rows : ∀ a ∈ arrivals.map setCoverRow, ValidRow d 1 a := fun a ha => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hSne, hScard, _⟩ := harr S hS
      exact validRow_indicator S hSne hScard
    have h0 : ∀ j, xs 0 j = 0 := fun _ => by cases arrivals <;> rfl
    have hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j := fun t j => by
      rw [hxs_eq t.castSucc, hxs_eq t.succ, Fin.val_castSucc, Fin.val_succ, List.take_add_one,
        List.getElem?_eq_getElem t.isLt, Option.toList_some, List.map_append, List.map_singleton]
      exact bnSolve_mono_append hc hd _ [setCoverRow arrivals[t.val]] j
    have hcov : ∀ t : Fin L, 1 ≤ ∑ j ∈ arrivals[t.val], xs t.succ j := fun t => by
      have hvalid_take : ∀ a ∈ (arrivals.take (t.val + 1)).map setCoverRow, ValidRow d 1 a :=
        fun a ha => by
          obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ha
          exact hvalid_rows _ (List.mem_map_of_mem (List.mem_of_mem_take hS))
      have hmem : setCoverRow arrivals[t.val] ∈ (arrivals.take (t.val + 1)).map setCoverRow :=
        List.mem_map_of_mem (by
          rw [List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some]
          exact List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨⟨_, hcov_take⟩, _⟩ := bnSolve_feasible_and_dual_bound hd zero_lt_one hc hvalid_take
      rw [hxs_eq t.succ, Fin.val_succ]
      simpa only [setCoverRow, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter] using hcov_take _ hmem
    -- Combine the randomized stream cost bound and the exponential backup failure bound.
    have hsum_le := onlineSetCoverRound_expect_split (d := d) (r := r) (opt := opt) hc
      fun S hS => match harr S hS with | ⟨hSne, _, hSopt⟩ => ⟨hSne, hSopt⟩
    have hbn := bnSolve_primalCost_le hd zero_lt_one hc hvalid_rows
      (setCoverRow_opt_feasible fun S hS => match harr S hS with | ⟨_, _, hSopt⟩ => hSopt)
    have hopt_cost : primalCost c (setCoverRow opt) = integralCost c opt := by
      simp only [primalCost, integralCost, setCoverRow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hopt_cost, div_one] at hbn
    have hA_le := onlineSetCoverRound_stream_term_le (d := d) (r := r) hc h0 hmono
    have hB_le : (∑ t : Fin L, integralCost c opt *
          ∑ flips, (setCoverFlipsPMF d r c (fun _ => 0) arrivals flips).toReal *
            (if ∀ k : Fin r, ∀ j ∈ arrivals[t.val], ∀ s : Fin L, s.val ≤ t.val →
              flips s k j = false then (1 : ℝ) else 0)) ≤
        (L : ℝ) * Real.exp (-(r : ℝ)) * integralCost c opt := by
      have hopt_nonneg : 0 ≤ integralCost c opt := Finset.sum_nonneg fun j _ => (hc j).le
      refine (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (prob_backup_round_le_exp xs h0 hmono (hcov t)) hopt_nonneg).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA_final := mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg r)
    linarith

end ReplayAnalysis

/-- **Explicit `O(log d · log n)` competitive corollary** at `r = ⌈log n⌉₊` (`|arrivals| ≤ n`). -/
theorem onlineSetCoverRound_log_mul_log {m d n : ℕ} {c : Fin m → ℝ}
    {arrivals : List (Finset (Fin m))} {opt : Finset (Fin m)}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hlen : arrivals.length ≤ n) (hc : ∀ j, 0 < c j)
    (harr : ∀ S ∈ arrivals, S.Nonempty ∧ #S ≤ d ∧ (S ∩ opt).Nonempty) :
    (∑' traj, ((onlineSetCoverRound d ⌈Real.log n⌉₊ c arrivals) traj).toReal *
        integralCost c (traj.getLastD ∅)) ≤
      (2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) + 1) + 1) * (⌈Real.log n⌉₊ : ℝ) + 1) *
        integralCost c opt := by
  have hspec := (onlineSetCoverRound_spec (r := ⌈Real.log n⌉₊) hd hc harr).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_le : Real.exp (-(⌈Real.log n⌉₊ : ℝ)) ≤ (n : ℝ)⁻¹ := by
    calc
      Real.exp (-(⌈Real.log n⌉₊ : ℝ)) ≤ Real.exp (-Real.log n) :=
        Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))
      _ = (Real.exp (Real.log n))⁻¹ := Real.exp_neg _
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_log hn_pos]
  have hlen_mul : (arrivals.length : ℝ) * Real.exp (-(⌈Real.log n⌉₊ : ℝ)) ≤ 1 := by
    calc
      (arrivals.length : ℝ) * Real.exp (-(⌈Real.log n⌉₊ : ℝ))
          ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
        mul_le_mul (by exact_mod_cast hlen) hexp_le (Real.exp_pos _).le hn_pos.le
      _ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have hopt_nonneg : 0 ≤ integralCost c opt := Finset.sum_nonneg fun j _ => (hc j).le
  have hstep := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) + 1) + 1) *
      (⌈Real.log n⌉₊ : ℝ))) hlen_mul) hopt_nonneg
  exact le_trans hspec hstep

end Cslib.Algorithms.Online.PrimalDualCovering
