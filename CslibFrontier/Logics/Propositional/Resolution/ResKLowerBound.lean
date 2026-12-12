/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.ExpandingWCNF
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.SwitchingLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segerlind–Buss–Impagliazzo lower bounds for k-DNF resolution

This module formalizes Segerlind, Buss, and Impagliazzo's exponential lower bounds for general
(DAG-like) `Res(k)` refutations of constant-width CNFs [SegerlindBussImpagliazzo2004], building
on Krajíček's `Res(k)` system [Krajicek2001] and complementing the tree-like weak-PHP lower bound
of Esteban, Galesi, and Messner [EstebanGalesiMessner2004] in
`CslibFrontier.Logics.Propositional.Resolution.ResK`:

1. **Covering-number switching lemma for small restrictions**
   (`CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.SwitchingLemma`,
   `sbiSwitching_prob_le`):
   Over the finite product space `ω : V → Fin (2 * M)` representing independent partial assignments
   fixing each variable to `true` or `false` with probability `1 / (2 * M)` each and leaving it
   free with probability `1 - 1 / M`, every `k`-DNF `F` simplifies under `decodeRestrict M ω` to a
   function computed by a `DecisionTree` of depth at most `sbiHeight M k b` except on a fraction at
   most `(1 / 2 : ℝ) ^ b` of outcomes.
2. **Existence of unsatisfiable expanding `w`-CNFs surviving small restrictions**
   (`CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.ExpandingWCNF`,
   `exists_unsat_expanding_wcnf`, `restrictProb_clause_damaged_le`,
   `not_refutableInWidth_restrictBy_of_goodRestrict`):
   Finite counting over `Fin m → WClause n w` produces an unsatisfiable `w`-CNF on `Fin n` with
   `2 ^ w * n` clauses whose variable expansion survives random small restrictions
   `decodeRestrict M ω` with probability `> 1 / 2`, preserving linear resolution width via
   `CNF.width_lower_of_isBoundaryExpander` [BenSassonWigderson2001] from `BoundaryExpansion`.
3. **General (DAG-like) `Res(k)` exponential lower bound** (this module:
   `sbi_resK_size_lower_bound_of_expanding`, `exists_unsat_wcnf_resK_size_ge`,
   `exists_unsat_wcnf_resK_superpolynomial`):
   Combining (1)–(2) with the decision-tree-to-narrow-resolution bottleneck
   (`ResK.exists_refutableInWidth_restrictBy_of_decisionTree`) establishes the existential
   constant-`k` `w`-CNF consequence of [SegerlindBussImpagliazzo2004]: for every fixed `k ≥ 1`,
   there is a constant width `w = 16 * k * (k + 1)` such that for all sufficiently large `n`, there
   exists an unsatisfiable `w`-CNF on `Fin n` with `2 ^ w * n` clauses whose every general
   (DAG-like) `Res(k)` refutation has size at least `2 ^ (n ^ (1 / (4 * k * (k + 1))) / 2)`.
   (High-probability `1 - o(1)` random `w`-CNF lower bounds, weak `2-PHP^{2n}_n` bounds up to
   `k ≤ √(log n / log log n)`, and the `Res(k)` vs. `Res(k + 1)` depth hierarchy are outside the
   scope of this module.)

The primary texts of [SegerlindBussImpagliazzo2004] and [EstebanGalesiMessner2004] were not
directly consulted for theorem-level locators; the statements below are presented as self-contained
formalizations in this library's exact models.

## Main definitions

* `Cslib.Logic.PL.SBI.decodeCoord`, `Cslib.Logic.PL.SBI.decodeRestrict`: finite probability space
  for independent `1 / M` random restrictions (in `SwitchingLemma`).
* `Cslib.Logic.PL.SBI.sbiCover`, `Cslib.Logic.PL.SBI.sbiHeight`: cover thresholds and decision-tree
  depth bounds in the covering-number switching lemma (in `SwitchingLemma`).
* `Cslib.Logic.PL.SBI.WClause`, `Cslib.Logic.PL.SBI.toCNF`: `w`-clauses with distinct variables
  (in `ExpandingWCNF`).

## Main results

* `Cslib.Logic.PL.SBI.sbiSwitching_prob_le`: Segerlind–Buss–Impagliazzo covering-number switching
  lemma for small restrictions.
* `Cslib.Logic.PL.SBI.exists_unsat_expanding_wcnf`: existence of unsatisfiable expanding `w`-CNFs
  with `2 ^ w * n` clauses.
* `Cslib.Logic.PL.SBI.not_refutableInWidth_restrictBy_of_goodRestrict`: small restrictions leaving
  at least `3 * w / 4` literals per clause preserve linear resolution width.
* `Cslib.Logic.PL.SBI.sbi_resK_size_lower_bound_of_expanding`: parametric general `Res(k)` size
  lower bound on expanding `w`-CNFs.
* `Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_size_ge`: exponential
  `2 ^ (n ^ (1 / (4 * k * (k + 1))) / 2)` lower bound for general (DAG-like) `Res(k)`.
* `Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_superpolynomial`: superpolynomial lower bound for
  general `Res(k)` against arbitrary polynomial degree `d`.

## Implementation notes

* This module publicly re-exports `ResKLowerBound.SwitchingLemma` and
  `ResKLowerBound.ExpandingWCNF`, keeping the full `Cslib.Logic.PL.SBI` API accessible from a
  single import while isolating the probability-space / switching-lemma machinery and the finite
  `w`-CNF counting argument into separate modules.
* `exists_unsat_wcnf_resK_size_ge` chooses the restriction parameter `M = t ^ 2` and target
  exponent `b = t = ⌊n ^ (1 / E)⌋₊` with `E = 4 * k * (k + 1)` and `w = 4 * E`, balancing the
  clause-damage bound (`M ^ (w / 4) = t ^ (2E) ≫ n`) against the switching depth
  `sbiHeight (t ^ 2) k t = O_k(t ^ (E / 4 + 1)) ≪ n`.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [J. L. Esteban, N. Galesi, J. Messner, *On the complexity of resolution with bounded
  conjunctions*][EstebanGalesiMessner2004]
* [J. Krajíček, *On the weak pigeonhole principle*][Krajicek2001]
* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
-/

public section

namespace Cslib.Logic.PL

namespace SBI

open Cslib.BitString Finset
open CNF (clauseVars)

/-! ### Parametric general (DAG-like) `Res(k)` size lower bound -/

/-- **Parametric SBI (2004) general (DAG-like) `Res(k)` lower bound** on an expanding `w`-CNF:
whenever small `1 / M` random restrictions damage `Φ` with probability `< 1 / 2` and collapse
every `k`-DNF to decision-tree depth `sbiHeight M k b` with `max w (3 * sbiHeight M k b) ≤ r / 2`,
every `Res(k)` refutation of `toCNF Φ` has at least `2 ^ (b - 1)` lines. -/
theorem sbi_resK_size_lower_bound_of_expanding {k n w m r M b s : ℕ}
    (hw : 6 ≤ w) (hM : 1 ≤ M) (hb : 1 ≤ b)
    (Φ : Fin m → WClause n w)
    (hexp : ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ r →
      (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card)
    (hdmg : (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ (w / 4) < 1 / 2)
    (hdepth : max w (3 * sbiHeight M k b) ≤ r / 2)
    (href : ResK.RefutableInSize k (toCNF Φ) s) :
    2 ^ (b - 1) ≤ s := by
  have hr : 2 ≤ r := by
    have := (le_max_left w _).trans hdepth
    omega
  by_contra hlt_s
  push Not at hlt_s
  obtain ⟨ls, hpf, hbot, hlen⟩ := href
  -- Event 1: some clause of `Φ` loses more than `w / 4` variables under `decodeRestrict M ω`.
  let P₁ : (Fin n → Fin (2 * M)) → Prop := fun ω =>
    ∃ i : Fin m, w / 4 < ((clauseVars (Φ i).toClause).filter
      fun v => decodeCoord M (ω v) ≠ none).card
  have hP₁ : restrictProb M P₁ < 1 / 2 :=
    ((restrictProb_mono fun _ ⟨i, hi⟩ => ⟨i, hi.le⟩).trans
      (restrictProb_clause_damaged_le hM Φ)).trans_lt hdmg
  -- Event 2: some line of the `Res(k)` refutation fails to simplify to a shallow decision tree.
  let P₂ : (Fin n → Fin (2 * M)) → Prop := fun ω =>
    ∃ idx : Fin ls.length, ¬ HasShallowTree (ls[idx]) (decodeRestrict M ω) (sbiHeight M k b)
  have hP₂ : restrictProb M P₂ < 1 / 2 := by
    have h2 : ∑ idx : Fin ls.length,
        restrictProb M (fun ω =>
          ¬ HasShallowTree (ls[idx]) (decodeRestrict M ω) (sbiHeight M k b)) ≤
        ∑ _idx : Fin ls.length, (1 / 2 : ℝ) ^ b :=
      Finset.sum_le_sum fun idx _ =>
        sbiSwitching_prob_le hM k b ls[idx] (hpf.termWidth_le ls[idx] (List.getElem_mem idx.isLt))
    have h2s : 2 * ls.length < 2 ^ b := by
      have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
      omega
    calc restrictProb M P₂
        ≤ ∑ idx : Fin ls.length, restrictProb M (fun ω =>
            ¬ HasShallowTree (ls[idx]) (decodeRestrict M ω) (sbiHeight M k b)) :=
          restrictProb_exists_le _
      _ ≤ ∑ _idx : Fin ls.length, (1 / 2 : ℝ) ^ b := h2
      _ < 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
          cast_linarith [h2s]
  -- Pick a surviving restriction `ρ` avoiding both bad events and contradict the width lower bound.
  have hPor : restrictProb M (fun ω => P₁ ω ∨ P₂ ω) < 1 :=
    (restrictProb_or_le P₁ P₂).trans_lt (by linarith)
  obtain ⟨ω, hω⟩ := exists_not_of_restrictProb_lt_one hM hPor
  obtain ⟨hnot₁, hnot₂⟩ := not_or.mp hω
  let ρ := decodeRestrict M ω
  have hgood : ∀ i : Fin m,
      ((clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none).card ≤ w / 4 := fun i =>
    le_of_not_gt fun hgt => hnot₁ ⟨i, hgt⟩
  have hdt : ∀ F ∈ ls, ∃ T : DecisionTree (Fin n) Bool,
      T.depth ≤ sbiHeight M k b ∧ T.Computes (fun x => F.eval (ρ.fill x)) := by
    intro F hF
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hF
    exact Classical.byContradiction fun hbad => hnot₂ ⟨⟨idx, hidx⟩, hbad⟩
  have hcw : ∀ c ∈ (toCNF Φ).restrictBy ρ, c.width ≤ w := by
    intro c hc
    have hlen_c : c.length ≤ w := CNF.length_le_of_mem_restrictBy (fun d hd => by
      simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hd
      obtain ⟨i, rfl⟩ := hd
      exact (WClause.length_toClause _).le) c hc
    exact (List.toFinset_card_le c).trans hlen_c
  have hwidth_ref : ((toCNF Φ).restrictBy ρ).RefutableInWidth (max w (3 * sbiHeight M k b)) :=
    ResK.exists_refutableInWidth_restrictBy_of_decisionTree hpf hbot hcw hdt
  exact not_refutableInWidth_restrictBy_of_goodRestrict hw hr Φ hexp ρ hgood
    (hwidth_ref.mono hdepth)

/-! ### Parameter tuning and asymptotic `Res(k)` lower bounds -/

section RootFloor

private lemma rpow_inv_pow {n E : ℕ} (hE : 0 < E) :
    ((n : ℝ) ^ (1 / (E : ℝ))) ^ E = (n : ℝ) := by
  have hE_posR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hE_posR.ne',
    Real.rpow_one]

private lemma floor_rpow_pow_le {n E : ℕ} (hE : 0 < E) :
    (Nat.floor ((n : ℝ) ^ (1 / (E : ℝ)))) ^ E ≤ n := by
  have hR : (((Nat.floor ((n : ℝ) ^ (1 / (E : ℝ)))) ^ E : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)) E).trans_eq (rpow_inv_pow hE)
  exact_mod_cast hR

private lemma lt_floor_rpow_add_one_pow {n E : ℕ} (hE : 0 < E) :
    n < (Nat.floor ((n : ℝ) ^ (1 / (E : ℝ))) + 1) ^ E := by
  have hR : (n : ℝ) < (((Nat.floor ((n : ℝ) ^ (1 / (E : ℝ))) + 1) ^ E : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact (rpow_inv_pow hE).symm.trans_lt
      (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.rpow_nonneg (Nat.cast_nonneg n) _) hE.ne')
  exact_mod_cast hR

private lemma le_floor_rpow_of_pow_le {n E t₀ : ℕ} (hE : 0 < E) (h : t₀ ^ E ≤ n) :
    t₀ ≤ Nat.floor ((n : ℝ) ^ (1 / (E : ℝ))) := by
  by_contra hlt
  push Not at hlt
  have h1 : (Nat.floor ((n : ℝ) ^ (1 / (E : ℝ))) + 1) ^ E ≤ t₀ ^ E :=
    Nat.pow_le_pow_left (by omega) E
  have h2 := lt_floor_rpow_add_one_pow (n := n) hE
  omega

end RootFloor

private lemma sbi_damage_bound_lt_half {w E n t : ℕ} (hE : 1 ≤ E) (hw4 : w / 4 = E)
    (ht1 : 1 ≤ t) (ht_dmg : 2 * 4 ^ w * 2 ^ E + 1 ≤ t) (hn_lt : n < (t + 1) ^ E) :
    ((2 ^ w * n : ℕ) : ℝ) * (2 : ℝ) ^ w / ((t ^ 2 : ℕ) : ℝ) ^ (w / 4) < 1 / 2 := by
  rw [hw4]
  have ht_pos : 0 < t := by omega
  have hM_pos : (0 : ℝ) < ((t ^ 2 : ℕ) : ℝ) ^ E := by positivity
  rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
  have hnat : 2 * (2 ^ w * n) * 2 ^ w < (t ^ 2) ^ E := by
    have h2w : 2 * (2 ^ w * n) * 2 ^ w = (2 * 4 ^ w) * n := by
      have : 2 ^ w * 2 ^ w = 4 ^ w := by
        rw [← mul_pow]
        norm_num
      nlinarith
    have hME : (t ^ 2) ^ E = t ^ E * t ^ E := by
      rw [← pow_mul, two_mul, pow_add]
    rw [h2w, hME]
    have hn_ub : n < 2 ^ E * t ^ E := by
      calc n < (t + 1) ^ E := hn_lt
        _ ≤ (2 * t) ^ E := Nat.pow_le_pow_left (by omega) E
        _ = 2 ^ E * t ^ E := mul_pow 2 t E
    have hleft : (2 * 4 ^ w) * n < (2 * 4 ^ w * 2 ^ E) * t ^ E := by
      calc (2 * 4 ^ w) * n
          < (2 * 4 ^ w) * (2 ^ E * t ^ E) := Nat.mul_lt_mul_of_pos_left hn_ub (by positivity)
        _ = (2 * 4 ^ w * 2 ^ E) * t ^ E := by ring
    have hcoef : 2 * 4 ^ w * 2 ^ E ≤ t ^ E :=
      (by omega : 2 * 4 ^ w * 2 ^ E ≤ t).trans (Nat.le_self_pow (by omega : E ≠ 0) t)
    exact hleft.trans_le (Nat.mul_le_mul_right _ hcoef)
  cast_linarith [hnat]

private lemma sbi_depth_bound_le {k w E n t : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hE_eq : E = 4 * (k * (k + 1))) (ht3 : 3 ≤ t) (htE_le_n : t ^ E ≤ n)
    (ht_dep : 2 * expandDenom w * (w + 3 * ((k + 1) ^ k * 2 ^ (k * (k + 1) / 2)) + 2) ≤ t) :
    max w (3 * sbiHeight (t ^ 2) k t) ≤ (n / expandDenom w) / 2 := by
  let A := k * (k + 1)
  let D := expandDenom w
  let Ch := (k + 1) ^ k * 2 ^ (A / 2)
  have hD_pos : 1 ≤ D := by
    have hpos : 0 < D := by
      simp only [D, expandDenom]
      positivity
    omega
  have hA_ge : 2 ≤ A := by
    simp only [A]
    nlinarith
  -- Upper-bound `sbiHeight (t ^ 2) k t` by `Ch * t ^ (A + 1)`.
  have hheight : sbiHeight (t ^ 2) k t ≤ Ch * t ^ (A + 1) := by
    have h1 := sbiHeight_le (by nlinarith : 1 ≤ t ^ 2) k t
    have h2div : 2 * (A / 2) = A := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hMpow : (2 * t ^ 2) ^ (A / 2) = 2 ^ (A / 2) * t ^ A := by
      rw [mul_pow, ← pow_mul, h2div]
    rw [hMpow] at h1
    calc sbiHeight (t ^ 2) k t
        ≤ t * (k + 1) ^ k * (2 ^ (A / 2) * t ^ A) := h1
      _ = Ch * t ^ (A + 1) := by
          simp only [Ch, pow_succ']
          ring
  -- Show `2 * D * (max w (3 * sbiHeight (t ^ 2) k t) + 2) ≤ t ^ E ≤ n`.
  have hdep_nat : 2 * D * (max w (3 * sbiHeight (t ^ 2) k t) + 2) ≤ n := by
    have hA_pow_pos : 1 ≤ t ^ (A + 1) := Nat.one_le_pow _ _ (by omega)
    have hmax_le : max w (3 * sbiHeight (t ^ 2) k t) + 2 ≤ (w + 3 * Ch + 2) * t ^ (A + 1) := by
      have h1 : w ≤ w * t ^ (A + 1) := Nat.le_mul_of_pos_right w hA_pow_pos
      have h2 : 3 * sbiHeight (t ^ 2) k t ≤ (3 * Ch) * t ^ (A + 1) := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 3 hheight
      have h3 : 2 ≤ 2 * t ^ (A + 1) := Nat.le_mul_of_pos_right 2 hA_pow_pos
      have hmax : max w (3 * sbiHeight (t ^ 2) k t) ≤
          w * t ^ (A + 1) + (3 * Ch) * t ^ (A + 1) :=
        max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))
      calc max w (3 * sbiHeight (t ^ 2) k t) + 2
          ≤ w * t ^ (A + 1) + (3 * Ch) * t ^ (A + 1) + 2 * t ^ (A + 1) :=
            Nat.add_le_add hmax h3
        _ = (w + 3 * Ch + 2) * t ^ (A + 1) := by ring
    have hexp_split : E = (3 * A - 1) + (A + 1) := by omega
    have ht_le_t3A : t ≤ t ^ (3 * A - 1) := Nat.le_self_pow (by omega) t
    calc 2 * D * (max w (3 * sbiHeight (t ^ 2) k t) + 2)
        ≤ 2 * D * ((w + 3 * Ch + 2) * t ^ (A + 1)) := Nat.mul_le_mul_left _ hmax_le
      _ = (2 * D * (w + 3 * Ch + 2)) * t ^ (A + 1) := by ring
      _ ≤ t * t ^ (A + 1) := Nat.mul_le_mul_right _ ht_dep
      _ ≤ t ^ (3 * A - 1) * t ^ (A + 1) := Nat.mul_le_mul_right _ ht_le_t3A
      _ = t ^ E := by rw [← pow_add, ← hexp_split]
      _ ≤ n := htE_le_n
  -- Convert the product bound into the `Nat.div` inequality.
  have h1 : 2 * max w (3 * sbiHeight (t ^ 2) k t) ≤ n / D := by
    rw [Nat.le_div_iff_mul_le hD_pos]
    nlinarith
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)

section AsymptoticBounds

variable {k : ℕ}

/-- **Existential constant-`k` `w`-CNF exponential lower bound for general (DAG-like) `Res(k)`**
[SegerlindBussImpagliazzo2004]: for every fixed `k ≥ 1`, letting `w = 16 * k * (k + 1)` and
`E = 4 * k * (k + 1)`, for all sufficiently large `n` there exists an unsatisfiable `w`-CNF `φ` on
`Fin n` with `2 ^ w * n` clauses of width `≤ w` such that every `Res(k)` refutation of `φ` has at
least `2 ^ (n ^ (1 / E) / 2)` lines (derived here via the deterministic covering-number switching
height `sbiHeight` rather than the high-probability `1 - o(1)` random `w`-CNF distribution). -/
theorem exists_unsat_wcnf_resK_size_ge (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n),
        ¬ φ.Satisfiable ∧
        φ.length = 2 ^ (16 * k * (k + 1)) * n ∧
        (∀ c ∈ φ, c.width ≤ 16 * k * (k + 1)) ∧
        ∀ s : ℕ, ResK.RefutableInSize k φ s →
          (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((4 * k * (k + 1) : ℕ) : ℝ)) / 2) ≤ (s : ℝ) := by
  let w := 16 * k * (k + 1)
  let E := 4 * k * (k + 1)
  have hA_ge : 2 ≤ k * (k + 1) := by nlinarith
  have hE_eq : E = 4 * (k * (k + 1)) := by
    simp only [E]
    ring
  have hw_eq : w = 4 * E := by
    simp only [w, E]
    ring
  have hE_ge : 8 ≤ E := by omega
  have hw_ge : 32 ≤ w := by omega
  have hw4 : w / 4 = E := by rw [hw_eq, Nat.mul_div_cancel_left _ (by omega)]
  let D := expandDenom w
  have hD_pos : 1 ≤ D := by
    have hpos : 0 < D := by
      simp only [D, expandDenom]
      positivity
    omega
  -- Choose `t₀` large enough for both the clause-damage and switching-depth bounds (`n₀ = t₀ ^ E`).
  let Ch := (k + 1) ^ k * 2 ^ (k * (k + 1) / 2)
  let t₀ := max 3 (max (2 * 4 ^ w * 2 ^ E + 1) (2 * D * (w + 3 * Ch + 2)))
  refine ⟨t₀ ^ E, fun n hn => ?_⟩
  set x : ℝ := (n : ℝ) ^ (1 / (E : ℝ))
  set t : ℕ := Nat.floor x
  have hx_lt : x < (t + 1 : ℝ) := Nat.lt_floor_add_one x
  have htE_le_n : t ^ E ≤ n := floor_rpow_pow_le (by omega)
  have hn_lt_t1E : n < (t + 1) ^ E := lt_floor_rpow_add_one_pow (by omega)
  have ht0_le_t : t₀ ≤ t := le_floor_rpow_of_pow_le (by omega) hn
  have ht3 : 3 ≤ t := (le_max_left _ _).trans ht0_le_t
  have ht_dmg : 2 * 4 ^ w * 2 ^ E + 1 ≤ t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht0_le_t
  have ht_dep : 2 * D * (w + 3 * Ch + 2) ≤ t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ht0_le_t
  -- Construct an unsatisfiable expanding `w`-CNF on `Fin n` and apply the parametric lower bound.
  have hwn : w ≤ n := by
    have ht_le_tE : t ≤ t ^ E := Nat.le_self_pow (by omega : E ≠ 0) t
    have : w ≤ 2 * D * (w + 3 * Ch + 2) := by nlinarith
    omega
  obtain ⟨Φ, hunsat, hexp⟩ := exists_unsat_expanding_wcnf (by omega : 3 ≤ w) hwn
  refine ⟨toCNF Φ, hunsat, by simp [toCNF, w], fun c hc => ?_, fun s href => ?_⟩
  · simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨i, rfl⟩ := hc
    exact (List.toFinset_card_le _).trans (WClause.length_toClause _).le
  · have hdmg := sbi_damage_bound_lt_half (by omega) hw4 (by omega) ht_dmg hn_lt_t1E
    have hdepth := sbi_depth_bound_le hk (by omega) hE_eq ht3 htE_le_n ht_dep
    have hs_nat : 2 ^ (t - 1) ≤ s :=
      sbi_resK_size_lower_bound_of_expanding (by omega) (by nlinarith : 1 ≤ t ^ 2)
        (by omega) Φ hexp hdmg hdepth href
    have hexp_le : x / 2 ≤ ((t - 1 : ℕ) : ℝ) := by
      have hnat : t + 1 ≤ 2 * (t - 1) := by omega
      cast_linarith [hnat]
    calc (2 : ℝ) ^ (x / 2)
        ≤ (2 : ℝ) ^ ((t - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ (t - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (s : ℝ) := by exact_mod_cast hs_nat

/-- **Superpolynomial lower bound for general (DAG-like) `Res(k)`**: for every `k ≥ 1` and every
polynomial degree `d : ℕ`, for all sufficiently large `n` there is an unsatisfiable
`16 * k * (k + 1)`-CNF on `Fin n` with linear number of clauses that has no `Res(k)` refutation of
size `≤ n ^ d`. -/
theorem exists_unsat_wcnf_resK_superpolynomial (hk : 1 ≤ k) (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n),
        ¬ φ.Satisfiable ∧
        φ.length = 2 ^ (16 * k * (k + 1)) * n ∧
        (∀ c ∈ φ, c.width ≤ 16 * k * (k + 1)) ∧
        ¬ ResK.RefutableInSize k φ (n ^ d) := by
  let E := 4 * k * (k + 1)
  obtain ⟨n₁, hn₁⟩ := exists_unsat_wcnf_resK_size_ge hk
  have hE_pos : 0 < E := by positivity
  -- Choose `t₁` so `(t + 1) ^ (E * d) < 2 ^ (t / 2)` for all `t ≥ t₁`.
  have hbase : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow 1 (E * d) hbase)
  refine ⟨max n₁ (t₁ ^ E), fun n hn => ?_⟩
  obtain ⟨φ, hunsat, hlen, hcw, hlb⟩ := hn₁ n ((le_max_left _ _).trans hn)
  refine ⟨φ, hunsat, hlen, hcw, fun href => ?_⟩
  -- Compare `n ^ d ≤ (t + 1) ^ (E * d) < 2 ^ (t / 2) ≤ 2 ^ (x / 2) ≤ n ^ d` for a contradiction.
  have hbound := hlb (n ^ d) href
  set x : ℝ := (n : ℝ) ^ (1 / (E : ℝ))
  have hx_nn : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set t : ℕ := Nat.floor x
  have htx : (t : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (t + 1 : ℝ) := Nat.lt_floor_add_one x
  have hxE : x ^ E = (n : ℝ) := rpow_inv_pow hE_pos
  have ht1_le : t₁ ≤ t := le_floor_rpow_of_pow_le hE_pos ((le_max_right _ _).trans hn)
  have hlt1 : ((t : ℝ) + 1) ^ (E * d) < (2 : ℝ) ^ ((t : ℝ) / 2) := by
    have h := ht₁ t ht1_le
    rw [one_mul] at h
    have hrhs : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ t = (2 : ℝ) ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rwa [hrhs] at h
  have hnd_le : ((n ^ d : ℕ) : ℝ) ≤ (t + 1 : ℝ) ^ (E * d) := by
    rw [Nat.cast_pow, ← hxE, ← pow_mul]
    exact pow_le_pow_left₀ hx_nn hx_lt.le (E * d)
  have h2t_le : (2 : ℝ) ^ ((t : ℝ) / 2) ≤ (2 : ℝ) ^ (x / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

end AsymptoticBounds

end SBI

end Cslib.Logic.PL
