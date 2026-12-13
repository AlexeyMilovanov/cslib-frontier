/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis.ConstantGap
import CslibFrontier.Tactic.RealLog

/-!
# Lund–Yannakakis / Feige hardness of approximating Set Cover

The Lund–Yannakakis / Feige reduction from Label Cover (`GapLabelCover`) to weighted and unweighted
Set Cover (`GapWeightedSetCover`, `GapSetCover`) ([LundYannakakis1994]; [Feige1998]).

This module re-exports the combinatorial bipartite model (`Model`), weighted and unweighted
reductions (`Weighted`, `Unweighted`), polynomial-time certificates, and constant-factor
`NP`-hardness (`ConstantGap`), and proves the per-instance `c * Real.log n` gap theorems using
`exists_small_partitionGadget`: for any `0 < c < 1 / (4 * log 2)` and any
`t ≥ logGapThreshold c p g.edges.length |γ|` (an explicit threshold growing like
`O(p * log m + log log |γ|)`), a Label Cover instance with soundness `≤ 1 / t ^ 2` maps into the
`(c * Real.log n)`-gap promise problem.

Obtaining unconditional complexity-theoretic hardness from this conditional reduction requires
ingredients beyond the constant-round `exists_GapLabelCover_npHard` base: super-constant parallel
repetition uses a quasi-polynomial reduction and therefore yields hardness against polynomial-time
algorithms only under `NP ⊈ DTIME(n^{O(log log n)})` rather than `P ≠ NP` alone, whereas `P ≠ NP`
hardness requires a polynomial-time low-soundness Label Cover theorem (such as Dinur–Steurer for
`(1 - ε) ln n`).

## Main definitions

* `Cslib.Complexity.SetCoverReduction.toWeightedSetCoverOf`,
  `Cslib.Complexity.SetCoverReduction.toSetCoverOf`: computable weighted and unweighted reductions
  from Label Cover parameterized by explicit label lists and a `PartitionGadget`.
* `Cslib.Complexity.logGapThreshold`: explicit `O(p * log m + log log |γ|)` threshold above
  which the `c * ln n` gap arithmetic holds.

## Main results

* `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapWeightedSetCover`,
  `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapSetCover`: gap-preserving polynomial-time
  reductions from `GapLabelCover`.
* `Cslib.Complexity.GapSetCover_npHard`, `Cslib.Complexity.GapWeightedSetCover_npHard`,
  `Cslib.Complexity.P_eq_NP_of_setCover_approx_const`,
  `Cslib.Complexity.P_eq_NP_of_weightedSetCover_approx_const`: constant-factor NP-hardness for
  every constant.
* `Cslib.Complexity.exists_weightedSetCover_log_gap`,
  `Cslib.Complexity.exists_setCover_log_gap`: per-instance `c * ln n` gap for any `t` above
  `logGapThreshold`, conditional on `1 / t ^ 2` Label Cover soundness.

## References

Primary texts uninspected (bibliographic metadata checked via search records only; locators
unverified and no numbered paper theorems are claimed). The parameterized constructions
`toWeightedSetCoverOf` and `toSetCoverOf` (explicit label lists, `PartitionGadget`, and
`deg_L(u) * deg_R(v)` edge duplication) and the explicit constant threshold `c < 1 / (4 * log 2)`
in `exists_weightedSetCover_log_gap` / `exists_setCover_log_gap` are this library's formalization.

* [C. Lund, M. Yannakakis, *On the hardness of approximating minimization
  problems*][LundYannakakis1994]
* [U. Feige, *A threshold of ln n for approximating set cover*][Feige1998]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded

/-! ### Logarithmic (`c ln n`) gap endpoints -/

section LogGap

open SetCoverReduction

/-- Explicit lower threshold on the separation parameter `t` in terms of `c`, polynomial blowup
degree `p`, edge count `m`, and label cardinality `cardGamma` for the `c * Real.log n` gap
reductions. Asymptotically this threshold grows as `O(p * log m + log log cardGamma)` for fixed
`0 < c < 1 / (4 * log 2)`. -/
@[expose] noncomputable def logGapThreshold (c : ℝ) (p m cardGamma : ℕ) : ℕ :=
  let gap : ℝ := 1 - 4 * Real.log 2 * c
  let δ : ℝ := gap / (8 * c)
  let α : ℝ := δ / 2
  let A₀ : ℕ := Nat.clog 2 (2 * cardGamma + 1)
  let B : ℝ := (p : ℝ) * Real.log m + Real.log ((A₀ + 1 : ℕ) : ℝ)
  let T₀ : ℕ := Nat.ceil (max (α - 1 - Real.log α) 0 / α) + 1
  let T₁ : ℕ := Nat.ceil (1 / (c * Real.log 2)) + 1
  let T₂ : ℕ := Nat.ceil (max B 0 / δ) + 1
  max (max 4 T₀) (max T₁ T₂)

/-- `logGapThreshold` is always at least `4`. -/
theorem four_le_logGapThreshold (c : ℝ) (p m cardGamma : ℕ) :
    4 ≤ logGapThreshold c p m cardGamma :=
  le_trans (le_max_left 4 _) (le_max_left _ _)

private theorem le_mul_of_ceil_succ_le {x a : ℝ} {t : ℕ} (ha : 0 < a)
    (ht : Nat.ceil (max x 0 / a) + 1 ≤ t) : x ≤ a * t := by
  have hdiv : max x 0 / a ≤ t :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) ht)
  exact (le_max_left x 0).trans ((div_le_iff₀ ha).1 hdiv |>.trans_eq (mul_comm _ _))

private theorem logGapThreshold_spec {c : ℝ} {p m cardGamma t : ℕ}
    (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (ht : logGapThreshold c p m cardGamma ≤ t) :
    4 ≤ t ∧ 1 < c * (t * Real.log 2) ∧
      c * (((p : ℝ) * Real.log m +
        Real.log ((Nat.clog 2 (2 * cardGamma + 1) + 1 : ℕ) : ℝ)) +
        Real.log ((t : ℝ) + 1) + t * Real.log 2) ≤ (t : ℝ) / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 1 - 4 * Real.log 2 * c := by
    have := (lt_div_iff₀ (by positivity)).1 hc
    linarith
  let δ : ℝ := (1 - 4 * Real.log 2 * c) / (8 * c)
  have hδ : 0 < δ := by positivity
  have hα : 0 < δ / 2 := by positivity
  have htT0 : Nat.ceil (max (δ / 2 - 1 - Real.log (δ / 2)) 0 / (δ / 2)) + 1 ≤ t :=
    (le_max_right 4 _).trans ((le_max_left _ _).trans ht)
  have htT1 : Nat.ceil (1 / (c * Real.log 2)) + 1 ≤ t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htT2 : Nat.ceil (max ((p : ℝ) * Real.log m +
      Real.log ((Nat.clog 2 (2 * cardGamma + 1) + 1 : ℕ) : ℝ)) 0 / δ) + 1 ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  refine ⟨(four_le_logGapThreshold c p m cardGamma).trans ht, ?_, ?_⟩
  · have ht1 : 1 / (c * Real.log 2) < t :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le htT1)
    linarith [(div_lt_iff₀ (mul_pos hc0 hlog2)).1 ht1]
  · have h1 := Real.log_le_sub_one_of_pos (mul_pos hα (by positivity : (0 : ℝ) < t + 1))
    rw [Real.log_mul hα.ne' (by positivity)] at h1
    have hlogt : Real.log ((t : ℝ) + 1) ≤ δ * t := by
      have := le_mul_of_ceil_succ_le hα htT0
      linarith
    have hBt := le_mul_of_ceil_succ_le hδ htT2
    calc c * (_ + Real.log ((t : ℝ) + 1) + t * Real.log 2)
        ≤ c * (2 * δ * t + t * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
      _ = (t : ℝ) / 4 := by
        dsimp only [δ]
        field_simp [hc0.ne']
        ring

private theorem log_gap_ratio_bounds {c : ℝ} (hc0 : 0 < c) {t m len p A₀ : ℕ}
    (hm : 0 < m) (hlow_len : 2 ^ t ≤ len) (hup_len : len ≤ m ^ p * (2 ^ t * (t * A₀ + 1)))
    (hlog_low : 1 < c * (t * Real.log 2))
    (hlog_high : c * ((p : ℝ) * Real.log m + Real.log ((A₀ + 1 : ℕ) : ℝ) +
      Real.log ((t : ℝ) + 1) + t * Real.log 2) ≤ (t : ℝ) / 4) :
    1 < c * Real.log len ∧ c * Real.log len ≤ (t : ℝ) / 4 := by
  have hlow_real : (2 : ℝ) ^ t ≤ len := by exact_mod_cast hlow_len
  have hlen_pos : (0 : ℝ) < len := lt_of_lt_of_le (by positivity) hlow_real
  have hlog_ge : t * Real.log 2 ≤ Real.log len := by real_log [hlow_real]
  have hup_nat : len ≤ m ^ p * (2 ^ t * ((t + 1) * (A₀ + 1))) :=
    hup_len.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by
      rw [add_mul, mul_add, one_mul, mul_one]
      omega)))
  have hup_real : (len : ℝ) ≤ (m : ℝ) ^ p * ((2 : ℝ) ^ t * (((t : ℝ) + 1) * ((A₀ + 1 : ℕ) : ℝ))) :=
    by exact_mod_cast hup_nat
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hA_pos : (0 : ℝ) < ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos A₀
  have hlog_le : Real.log len ≤ ((p : ℝ) * Real.log m + Real.log ((A₀ + 1 : ℕ) : ℝ)) +
      Real.log ((t : ℝ) + 1) + t * Real.log 2 := by real_log [hup_real]
  exact ⟨hlog_low.trans_le (mul_le_mul_of_nonneg_left hlog_ge hc0.le),
    (mul_le_mul_of_nonneg_left hlog_le hc0.le).trans (by simpa only [add_assoc] using hlog_high)⟩

private theorem exists_log_gap_aux {β γ : Type}
    [Fintype γ] [DecidableEq γ]
    {Sys : Type} (groundLen optCost : Sys → ℕ)
    (Coverable : Sys → Prop) (memYes memNo : Sys → ℕ → (Sys → ℝ) → Prop)
    (hYes_iff : ∀ X k r, memYes X k r ↔ Coverable X ∧ optCost X ≤ k)
    (hNo_iff : ∀ X k r, memNo X k r ↔ Coverable X ∧ r X * k ≤ optCost X ∧ (k : ℝ) < r X * k)
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges) (p : ℕ)
    (sys : PartitionGadget γ → Sys)
    (hcov : ∀ G, Coverable (sys G))
    (hlow : ∀ G, G.size ≤ groundLen (sys G))
    (hup : ∀ G, groundLen (sys G) ≤ List.length g.edges ^ p * G.size)
    (hcomplete : ∀ G, 1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
      optCost (sys G) ≤ 2 * List.length g.edges)
    (hsound : ∀ (G : PartitionGadget γ) {t : ℕ}, 0 < t → G.Separates t →
      ∀ {ρ : ℝ}, (optCost (sys G) : ℝ) ≤ ρ * (2 * List.length g.edges) →
        (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤
          1 - ConstraintGraph.unsatVal (g.toGraph projectionEval))
    {t : ℕ} (ht : logGapThreshold c p g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      Coverable (sys G) ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        memYes (sys G) (2 * List.length g.edges) (fun Y => c * Real.log (groundLen Y))) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        memNo (sys G) (2 * List.length g.edges) (fun Y => c * Real.log (groundLen Y))) := by
  obtain ⟨ht4, hlog_low, hlog_high⟩ := logGapThreshold_spec hc0 hc ht
  obtain ⟨G, hsep, hGsize⟩ := exists_small_partitionGadget γ t
  refine ⟨ht4, G, hsep, hGsize, hcov G,
    fun hyes => (hYes_iff ..).2 ⟨hcov G, hcomplete G hyes⟩, fun hno => ?_⟩
  obtain ⟨hratio_gt, hratio_le⟩ := log_gap_ratio_bounds hc0 hm
    ((hGsize ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hlow G))
    (hGsize ▸ hup G) hlog_low (by simpa only [add_assoc] using hlog_high)
  refine (hNo_iff ..).2 ⟨hcov G, ?_,
    lt_mul_of_one_lt_left (by exact_mod_cast (by omega : 0 < 2 * g.edges.length)) hratio_gt⟩
  by_contra hlt
  push Not at hlt
  push_cast at hlt
  have hsound' := hsound G (by omega) hsep (ρ := c * Real.log (groundLen (sys G))) hlt.le
  exact absurd (hsound'.trans hno) (not_le_of_gt (one_div_sq_lt_gap (by omega) (by linarith)))

/-- **Per-instance logarithmic gap for weighted Set Cover (`c * ln n`)** for any `0 < c < 1 /
(4 * log 2)` and any separation parameter `t ≥ logGapThreshold c 1 g.edges.length |γ|` (using the
`O(t * 2 ^ t * log |γ|)` separating partition gadget `exists_small_partitionGadget`), conditional
on `1 - unsatVal ≤ 1 / t ^ 2`. Upgrading this conditional reduction to hardness requires either
super-constant parallel repetition via a quasi-polynomial reduction (assuming
`NP ⊈ DTIME(n^{O(log log n)})`, not `P ≠ NP` alone) or polynomial-time low-soundness Label Cover
such as Dinur–Steurer (for `P ≠ NP`). -/
theorem exists_weightedSetCover_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges)
    {t : ℕ} (ht : logGapThreshold c 1 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let W := weightedSetSystemOf bs gs (Classical.arbitrary γ) G g
      let k := 2 * List.length g.edges
      W.Coverable ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        (⟨W, k⟩ : WeightedSetCoverInstance) ∈
          (GapWeightedSetCoverFn fun X => c * Real.log (List.length X.ground)).yes) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        (⟨W, k⟩ : WeightedSetCoverInstance) ∈
          (GapWeightedSetCoverFn fun X => c * Real.log (List.length X.ground)).no) := by
  let bs : List β := Finset.univ.toList
  let gs : List γ := Finset.univ.toList
  have hbs (a : β) : a ∈ bs := Finset.mem_toList.2 (Finset.mem_univ a)
  have hgs (b : γ) : b ∈ gs := Finset.mem_toList.2 (Finset.mem_univ b)
  obtain ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩ := exists_log_gap_aux
    (fun X => X.ground.length) WeightedSetSystem.optCoverWeight
    WeightedSetSystem.Coverable
    (fun X k r => (⟨X, k⟩ : WeightedSetCoverInstance) ∈ (GapWeightedSetCoverFn r).yes)
    (fun X k r => (⟨X, k⟩ : WeightedSetCoverInstance) ∈ (GapWeightedSetCoverFn r).no)
    (fun _ _ _ => mem_yes_GapWeightedSetCoverFn) (fun _ _ _ => mem_no_GapWeightedSetCoverFn)
    hc0 hc g hm 1 (fun G => weightedSetSystemOf bs gs (Classical.arbitrary γ) G g)
    (fun G => weightedSetSystemOf_coverable hbs hgs G g)
    (fun G => by
      rw [weightedSetSystemOf_ground_length]
      exact Nat.le_mul_of_pos_left _ hm)
    (fun G => by rw [pow_one, weightedSetSystemOf_ground_length])
    (fun G h => weightedSetSystemOf_complete hbs hgs G g h)
    (fun G _ ht hs _ hwt => weightedSetSystemOf_sound hbs hgs ht hs hm hwt) ht
  exact ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩

/-- **Per-instance logarithmic gap for unweighted Set Cover (`c * ln n`)** for any `0 < c < 1 /
(4 * log 2)` and any separation parameter `t ≥ logGapThreshold c 3 g.edges.length |γ|`, conditional
on Label Cover soundness `≤ 1 / t ^ 2`. Upgrading this conditional reduction beyond the
constant-round `exists_GapLabelCover_npHard` base requires either super-constant parallel repetition
via a quasi-polynomial reduction (assuming `NP ⊈ DTIME(n^{O(log log n)})`, not `P ≠ NP` alone) or
polynomial-time low-soundness Label Cover such as Dinur–Steurer (for `P ≠ NP`). -/
theorem exists_setCover_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges)
    {t : ℕ} (ht : logGapThreshold c 3 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let S := setSystemOf bs gs (Classical.arbitrary γ) G g
      let k := 2 * List.length g.edges
      S.Coverable ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        (⟨S, k⟩ : SetCoverInstance) ∈
          (GapSetCoverFn fun X => c * Real.log (List.length X.ground)).yes) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        (⟨S, k⟩ : SetCoverInstance) ∈
          (GapSetCoverFn fun X => c * Real.log (List.length X.ground)).no) := by
  let bs : List β := Finset.univ.toList
  let gs : List γ := Finset.univ.toList
  have hbs (a : β) : a ∈ bs := Finset.mem_toList.2 (Finset.mem_univ a)
  have hgs (b : γ) : b ∈ gs := Finset.mem_toList.2 (Finset.mem_univ b)
  obtain ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩ := exists_log_gap_aux
    (fun X => X.ground.length) SetSystem.optCoverSize SetSystem.Coverable
    (fun X k r => (⟨X, k⟩ : SetCoverInstance) ∈ (GapSetCoverFn r).yes)
    (fun X k r => (⟨X, k⟩ : SetCoverInstance) ∈ (GapSetCoverFn r).no)
    (fun _ _ _ => mem_yes_GapSetCoverFn) (fun _ _ _ => mem_no_GapSetCoverFn)
    hc0 hc g hm 3 (fun G => setSystemOf bs gs (Classical.arbitrary γ) G g)
    (fun G => setSystemOf_coverable hbs hgs G g)
    (fun _ => setSystemOf_ground_length_ge hm) (fun _ => setSystemOf_ground_length_le)
    (fun G h => setSystemOf_complete hbs hgs G g h)
    (fun G _ ht hs _ hcard => setSystemOf_sound hbs hgs ht hs hm hcard) ht
  exact ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩

end LogGap

end Cslib.Complexity
