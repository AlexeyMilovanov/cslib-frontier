/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.SwitchingLemma
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
public import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Logics.Propositional.Resolution.BoundaryExpansion
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unsatisfiable expanding `w`-CNFs and restriction survival

This module constructs unsatisfiable expanding `w`-CNFs on `Fin n` with `2 ^ w * n` clauses and
proves that their linear resolution width survives random small restrictions `decodeRestrict M ω`
with high probability, supplying the formula-side ingredients for Segerlind, Buss, and
Impagliazzo's general `Res(k)` lower bound [SegerlindBussImpagliazzo2004]:

1. **Finite counting for unsatisfiability and variable expansion**
   (`exists_unsat_expanding_wcnf`): uniform counting over `Fin (2 ^ w * n) → WClause n w` shows
   that strictly fewer than half of all formulas are satisfiable (`card_sat_wcnf_lt_half`) and
   strictly fewer than half fail `((2 * w - 3) / 2)`-variable expansion up to size
   `n / expandDenom w` (`card_badExp_at_size_le`).
2. **Small-restriction damage bound** (`restrictProb_clause_damaged_le`): under independent
   `1 / M` random restrictions, the probability that some clause loses at least `q` variables is
   at most `m * 2 ^ w / M ^ q`.
3. **Width preservation under undamaged restrictions**
   (`not_refutableInWidth_restrictBy_of_goodRestrict`): any restriction fixing at most `w / 4`
   variables per clause leaves a `(r, 1)`-boundary expander, which requires resolution width
   strictly above `r / 2` by Ben-Sasson and Wigderson's boundary-expansion width theorem
   `CNF.width_lower_of_isBoundaryExpander` [BenSassonWigderson2001].

## Main definitions

* `Cslib.Logic.PL.SBI.WClause`, `Cslib.Logic.PL.SBI.WClause.toClause`,
  `Cslib.Logic.PL.SBI.toCNF`: `w`-clauses with distinct variables and indexed `w`-CNFs.
* `Cslib.Logic.PL.SBI.expandDenom`: explicit expansion denominator `c_inv w`.

## Main results

* `Cslib.Logic.PL.SBI.exists_unsat_expanding_wcnf`: existence of unsatisfiable expanding `w`-CNFs
  with `2 ^ w * n` clauses.
* `Cslib.Logic.PL.SBI.restrictProb_clause_damaged_le`: union bound for clauses damaged by a
  random `1 / M` restriction.
* `Cslib.Logic.PL.SBI.not_refutableInWidth_restrictBy_of_goodRestrict`: small restrictions leaving
  at least `3 * w / 4` literals per clause preserve linear resolution width.

## Implementation notes

* `WClause n w` stores an injection `Fin w ↪ Fin n` paired with signs `Fin w → Bool`, so exact
  clause counts factor cleanly via `Nat.descFactorial n w * 2 ^ w` without duplicate-variable
  corner cases.
* `card_sat_wcnf_lt_half` and `card_badExp_at_size_le` operate directly on `Finset.univ.filter`
  over `WCNF n w (2 ^ w * n)` and combine via a two-event union bound in
  `exists_unsat_expanding_wcnf`.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
-/

public section

namespace Cslib.Logic.PL

namespace SBI

open Cslib.BitString Finset
open CNF (clauseVars configVars uniqueBoundary)

/-! ### `w`-clauses and indexed `w`-CNFs -/

/-- A `w`-clause on `Fin n`, consisting of an injection `vars : Fin w ↪ Fin n` of `w` distinct
variables and a sign vector `signs : Fin w → Bool`. -/
@[ext]
structure WClause (n w : ℕ) where
  /-- The `w` distinct variables appearing in the clause. -/
  vars : Fin w ↪ Fin n
  /-- The polarity of each literal in the clause. -/
  signs : Fin w → Bool

private def wClauseEquiv (n w : ℕ) : WClause n w ≃ (Fin w ↪ Fin n) × (Fin w → Bool) where
  toFun c := (c.vars, c.signs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeWClause (n w : ℕ) : Fintype (WClause n w) :=
  Fintype.ofEquiv _ (wClauseEquiv n w).symm

/-- Convert a `WClause` to a `Clause (Fin n)`. -/
@[expose] def WClause.toClause {n w : ℕ} (c : WClause n w) : Clause (Fin n) :=
  (List.finRange w).map fun i => (c.vars i, c.signs i)

/-- Convert a family of `m` `w`-clauses to a `CNF (Fin n)`. -/
@[expose] def toCNF {n w m : ℕ} (Φ : Fin m → WClause n w) : CNF (Fin n) :=
  (List.finRange m).map fun i => (Φ i).toClause

/-- A `WClause n w` translates to a clause of exact length `w`. -/
theorem WClause.length_toClause {n w : ℕ} (c : WClause n w) :
    c.toClause.length = w := by
  simp [WClause.toClause]

private lemma WClause.clauseVars_eq_image {n w : ℕ} (c : WClause n w) :
    clauseVars c.toClause = Finset.univ.image c.vars := by
  ext v
  simp [clauseVars, WClause.toClause, Finset.mem_image]

private lemma WClause.card_clauseVars {n w : ℕ} (c : WClause n w) :
    (clauseVars c.toClause).card = w := by
  rw [WClause.clauseVars_eq_image, Finset.card_image_of_injective _ c.vars.injective,
    Finset.card_univ, Fintype.card_fin]

/-- Explicit expansion denominator `c_inv w`: ensures `r = n / c_inv w` gives `< 1/2` failure
probability for variable expansion of random `w`-CNFs with `2 ^ w * n` clauses. -/
@[expose] def expandDenom (w : ℕ) : ℕ :=
  w * (4 * 3 * 2 ^ w * 3 ^ w * w) ^ 2

/-! ### Finite counting for unsatisfiability and variable expansion -/

/-- Shorthand for an indexed family of `m` `w`-clauses on `Fin n`. -/
private abbrev WCNF (n w m : ℕ) := Fin m → WClause n w

/-- Maximum variable count for a clause subset of size `s` failing expansion. -/
private abbrev badExpVarCap (w s : ℕ) : ℕ := (2 * w - 3) * s / 2

private lemma badExpVarCap_le (w s : ℕ) : badExpVarCap w s ≤ w * s := by
  have hmul : (2 * w - 3) * s ≤ 2 * (w * s) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right s (Nat.sub_le _ _)
  have h2t : 2 * badExpVarCap w s ≤ (2 * w - 3) * s := Nat.mul_div_le _ 2
  omega

/-- Predicate that a `w`-CNF has a size-`s` clause subset violating variable expansion. -/
private def FailsExpansionAt {n w m : ℕ} (Φ : WCNF n w m) (s : ℕ) : Prop :=
  ∃ I : Finset (Fin m), I.card = s ∧
    2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card ≤ (2 * w - 3) * s

section Counting

variable {n w m : ℕ}

private lemma card_WClause (n w : ℕ) :
    Fintype.card (WClause n w) = Nat.descFactorial n w * 2 ^ w := by
  rw [Fintype.card_congr (wClauseEquiv n w), Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]

private lemma card_WClause_sat (n w : ℕ) (σ : Fin n → Bool) :
    (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true).card =
      Nat.descFactorial n w * (2 ^ w - 1) := by
  classical
  -- Each variable embedding `f` has a unique falsifying sign vector `badSign f`.
  let badSign : (Fin w ↪ Fin n) → (Fin w → Bool) := fun f i => !(σ (f i))
  have hiff : ∀ c : WClause n w, c.toClause.eval σ = true ↔ c.signs ≠ badSign c.vars := by
    intro ⟨f, s⟩
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hlv⟩ heq
      simp only [WClause.toClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      have hsi : s i = !(σ (f i)) := congrFun heq i
      rw [hsi] at hlv
      cases h : σ (f i) <;> simp [h] at hlv
    · intro hne
      have hex : ∃ i, s i ≠ !(σ (f i)) := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨(f i, s i), ?_, ?_⟩
      · simp only [WClause.toClause, List.mem_map, List.mem_finRange, true_and]
        exact ⟨i, rfl⟩
      · cases h1 : σ (f i) <;> cases h2 : s i <;> simp [h1, h2] at hi ⊢
  -- Count falsifying clauses via bijection with `Fin w ↪ Fin n` and subtract from total.
  have hsum : (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true).card +
      (Finset.univ.filter fun c : WClause n w => c.signs = badSign c.vars).card =
      Fintype.card (WClause n w) := by
    have hcomp : (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true) =
        Finset.univ.filter fun c : WClause n w => ¬ (c.signs = badSign c.vars) := by
      ext c
      simp [hiff]
    rw [hcomp, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hbad : (Finset.univ.filter fun c : WClause n w => c.signs = badSign c.vars).card =
      Nat.descFactorial n w := by
    have hcard_emb : Fintype.card (Fin w ↪ Fin n) = Nat.descFactorial n w := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [← hcard_emb, ← Finset.card_univ]
    refine Finset.card_bij (fun c _ => c.vars) (fun _ _ => mem_univ _) ?_ ?_
    · intro ⟨f₁, s₁⟩ h₁ ⟨f₂, s₂⟩ h₂ hfeq
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      cases hfeq
      simp [h₁, h₂]
    · intro f _
      exact ⟨⟨f, badSign f⟩, by simp, rfl⟩
  rw [hbad, card_WClause] at hsum
  have hmul : Nat.descFactorial n w * (2 ^ w - 1) + Nat.descFactorial n w =
      Nat.descFactorial n w * 2 ^ w := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  omega

private lemma card_WClause_subset (n w : ℕ) (U : Finset (Fin n)) :
    (Finset.univ.filter fun c : WClause n w => clauseVars c.toClause ⊆ U).card =
      Nat.descFactorial U.card w * 2 ^ w := by
  classical
  have hiff : ∀ c : WClause n w, clauseVars c.toClause ⊆ U ↔ ∀ i, c.vars i ∈ U := by
    intro c
    rw [WClause.clauseVars_eq_image, Finset.image_subset_iff]
    simp
  have hcard : Fintype.card ((Fin w ↪ U) × (Fin w → Bool)) =
      Nat.descFactorial U.card w * 2 ^ w := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_bij
    (fun c hc =>
      (⟨fun i => ⟨c.vars i, (hiff c).mp (Finset.mem_filter.mp hc).2 i⟩,
        fun i j hij => c.vars.injective (congrArg Subtype.val hij)⟩, c.signs))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro ⟨f₁, s₁⟩ _ ⟨f₂, s₂⟩ _ h
    have hs : s₁ = s₂ := congrArg Prod.snd h
    have hf : f₁ = f₂ := DFunLike.ext _ _ fun i =>
      congrArg Subtype.val (congrFun (congrArg (fun p => (p.1 : Fin w → U)) h) i)
    subst hs hf
    rfl
  · intro ⟨g, s⟩ _
    refine ⟨⟨⟨fun i => (g i).val, fun i j hij => g.injective (Subtype.ext hij)⟩, s⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, hiff]
      exact fun i => (g i).property
    · ext i <;> rfl

private lemma descFactorial_div_le_pow {t n : ℕ} (htn : t ≤ n) :
    ∀ w ≤ n, (Nat.descFactorial t w : ℝ) / (Nat.descFactorial n w : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) ^ w
  | 0, _ => by simp
  | w + 1, hw => by
    by_cases htw : t < w + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr htw, Nat.cast_zero, zero_div]
      positivity
    · push Not at htw
      have ih := descFactorial_div_le_pow htn w (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, pow_succ']
      have hfac : ((t - w : ℕ) : ℝ) / ((n - w : ℕ) : ℝ) ≤ (t : ℝ) / (n : ℝ) := by
        have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnw : (0 : ℝ) < ((n - w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - w)
        rw [div_le_div_iff₀ hnw hn]
        have hnat : (t - w) * n ≤ t * (n - w) := by
          have : w * t ≤ w * n := Nat.mul_le_mul_left w htn
          zify [show w ≤ t by omega, show w ≤ n by omega]
          nlinarith
        exact_mod_cast hnat
      exact mul_le_mul hfac ih (by positivity) (by positivity)

private lemma card_wcnf_eval_eq_true (n w m : ℕ) (σ : Fin n → Bool) :
    (Finset.univ.filter fun Φ : WCNF n w m => (toCNF Φ).eval σ = true).card =
      (Nat.descFactorial n w * (2 ^ w - 1)) ^ m := by
  classical
  have hiff : ∀ Φ : WCNF n w m,
      (toCNF Φ).eval σ = true ↔ ∀ i : Fin m, (Φ i).toClause.eval σ = true :=
    fun _ => by simp [toCNF, CNF.eval_eq_true_iff]
  have hEq : (Finset.univ.filter fun Φ : WCNF n w m => (toCNF Φ).eval σ = true).card =
      Fintype.card (Fin m → { c : WClause n w // c.toClause.eval σ = true }) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun Φ hΦ i => ⟨Φ i, (hiff Φ).mp (Finset.mem_filter.mp hΦ).2 i⟩)
      (fun _ _ => mem_univ _) ?_ ?_
    · intro Φ₁ _ Φ₂ _ h
      funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro g _
      refine ⟨fun i => (g i).val, ?_, funext fun _ => rfl⟩
      simp only [mem_filter, mem_univ, true_and, hiff]
      exact fun i => (g i).property
  rw [hEq, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, card_WClause_sat]

private lemma card_wcnf_pos_real (hwn : w ≤ n) (m : ℕ) :
    (0 : ℝ) < (Fintype.card (WCNF n w m) : ℝ) := by
  have hcardW_pos : 0 < Fintype.card (WClause n w) := by
    rw [card_WClause]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr hwn) (by positivity)
  rw [Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast pow_pos hcardW_pos m

private lemma card_sat_wcnf_lt_half (hw : 3 ≤ w) (hwn : w ≤ n)
    [DecidablePred fun Φ : WCNF n w (2 ^ w * n) => (toCNF Φ).Satisfiable] :
    ((Finset.univ.filter fun Φ : WCNF n w (2 ^ w * n) => (toCNF Φ).Satisfiable).card : ℝ) /
      (Fintype.card (WCNF n w (2 ^ w * n)) : ℝ) < 1 / 2 := by
  classical
  let m := 2 ^ w * n
  let Ω := WCNF n w m
  have htot_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_wcnf_pos_real hwn m
  have htot_eq : (Fintype.card Ω : ℝ) = ((Nat.descFactorial n w : ℝ) * (2 : ℝ) ^ w) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, card_WClause]
    push_cast
    rfl
  -- Union bound over all `2 ^ n` truth assignments `σ : Fin n → Bool`.
  have hsub : (Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable) ⊆
      Finset.univ.biUnion fun σ : Fin n → Bool =>
        Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true := by
    intro Φ hΦ
    obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hΦ).2
    exact Finset.mem_biUnion.mpr ⟨σ, mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
  have hle1 : ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable).card : ℝ) ≤
      (2 : ℝ) ^ n * (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) := by
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable).card : ℝ)
        ≤ ∑ σ : Fin n → Bool,
            ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true).card : ℝ) := by
          exact_mod_cast hcard_le
      _ = ∑ _σ : Fin n → Bool, (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun σ _ => by exact_mod_cast card_wcnf_eval_eq_true n w m σ
      _ = (2 : ℝ) ^ n * (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          norm_cast
  -- Simplify the per-assignment survival fraction to `(1 - 2 ^ (-w)) ^ m ≤ exp (-n)`.
  have hratio : (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) / (Fintype.card Ω : ℝ) =
      (1 - 1 / (2 : ℝ) ^ w) ^ m := by
    rw [htot_eq, Nat.cast_pow, ← div_pow]
    congr 1
    have hdf : (0 : ℝ) < (Nat.descFactorial n w : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hwn
    have h2w : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
    have hsub1 : ((2 ^ w - 1 : ℕ) : ℝ) = (2 : ℝ) ^ w - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
      norm_num
    rw [Nat.cast_mul, hsub1, mul_div_mul_left _ _ hdf.ne', sub_div, div_self h2w.ne']
  have hexp : (1 - 1 / (2 : ℝ) ^ w) ^ m ≤ Real.exp (-(n : ℝ)) := by
    have h1 : 1 - 1 / (2 : ℝ) ^ w ≤ Real.exp (-(1 / (2 : ℝ) ^ w)) := by
      linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ w))]
    have hnn : 0 ≤ 1 - 1 / (2 : ℝ) ^ w :=
      sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    refine (pow_le_pow_left₀ hnn h1 m).trans ?_
    dsimp only [m]
    real_log
  have h2e : (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) < 1 / 2 := by
    have hn3' : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr (by omega)
    have hq : (8 : ℝ) < 3 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    real_log [hq, show (27 : ℝ) * 2 < 64 by norm_num]
  calc ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable).card : ℝ) / (Fintype.card Ω : ℝ)
      ≤ ((2 : ℝ) ^ n * (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ)) /
          (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hle1 htot_pos.le
    _ = (2 : ℝ) ^ n * (1 - 1 / (2 : ℝ) ^ w) ^ m := by rw [mul_div_assoc, hratio]
    _ ≤ (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < 1 / 2 := h2e

private lemma card_wcnf_subset_eq (I : Finset (Fin m)) (U : Finset (Fin n)) :
    (Finset.univ.filter fun Φ : WCNF n w m =>
        ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card =
      (Nat.descFactorial U.card w * 2 ^ w) ^ I.card *
        (Fintype.card (WClause n w)) ^ (Iᶜ : Finset (Fin m)).card := by
  classical
  have h1 : Fintype.card ({i // i ∈ I} →
      {c : WClause n w // clauseVars c.toClause ⊆ U}) =
      (Nat.descFactorial U.card w * 2 ^ w) ^ I.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype, card_WClause_subset]
  have h2 : Fintype.card ({i // i ∉ I} → WClause n w) =
      (Fintype.card (WClause n w)) ^ (Iᶜ : Finset (Fin m)).card := by
    rw [Fintype.card_fun, Fintype.card_subtype]
    congr 2
    ext i
    simp
  rw [← h1, ← h2, ← Fintype.card_prod, ← Finset.card_univ]
  refine Finset.card_bij
    (fun Φ hΦ =>
      (fun i => ⟨Φ i.val, (Finset.mem_filter.mp hΦ).2 i.val i.property⟩, fun i => Φ i.val))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro Φ₁ _ Φ₂ _ h
    funext i
    by_cases hi : i ∈ I
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
  · intro ⟨g, h⟩ _
    refine ⟨fun i => if hi : i ∈ I then (g ⟨i, hi⟩).val else h ⟨i, hi⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro i hi
      simp [hi, (g ⟨i, hi⟩).property]
    · refine Prod.ext (funext fun i => Subtype.ext (by simp [i.property]))
        (funext fun i => by simp [i.property])

private lemma badExp_pair_prob_le (hwn : w ≤ n) {s t : ℕ} (htn : t ≤ n)
    {I : Finset (Fin m)} (hIs : I.card = s) {U : Finset (Fin n)} (hUt : U.card = t) :
    ((Finset.univ.filter fun Φ : WCNF n w m =>
        ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card : ℝ) /
      (Fintype.card (WCNF n w m) : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
  classical
  have hcardW_pos : 0 < Fintype.card (WClause n w) := by
    rw [card_WClause]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr hwn) (by positivity)
  have htot' : (Fintype.card (WCNF n w m) : ℝ) =
      (Fintype.card (WClause n w) : ℝ) ^ s *
        (Fintype.card (WClause n w) : ℝ) ^ (Iᶜ : Finset (Fin m)).card := by
    rw [← pow_add, ← hIs, Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  have hratio : ((Finset.univ.filter fun Φ : WCNF n w m =>
      ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card : ℝ) /
      (Fintype.card (WCNF n w m) : ℝ) =
      ((Nat.descFactorial t w : ℝ) / (Nat.descFactorial n w : ℝ)) ^ s := by
    rw [card_wcnf_subset_eq I U, hIs, hUt, htot', Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      mul_div_mul_right _ _ (by positivity), ← div_pow]
    congr 1
    rw [card_WClause, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  rw [hratio, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (descFactorial_div_le_pow htn w hwn) s

private lemma badExp_prod_eq {n w s t u : ℕ} (ht_pos : 1 ≤ t) (hs1 : 1 ≤ s) (hn_pos : 0 < n)
    (hu_add : t + s + (u - s) = w * s) :
    (3 * ((2 ^ w * n : ℕ) : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
      ((t : ℝ) / (n : ℝ)) ^ (w * s) =
    (3 * (2 : ℝ) ^ w) ^ s * (3 : ℝ) ^ t * ((t : ℝ) / (s : ℝ)) ^ s *
      ((t : ℝ) / (n : ℝ)) ^ (u - s) := by
  have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [← hu_add, pow_add, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hc1 : (3 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t = (3 : ℝ) ^ t := by
    rw [← mul_pow]
    congr 1
    field_simp [ht_posR.ne', hn_posR.ne']
  have hc2 : (3 * ((2 : ℝ) ^ w * (n : ℝ)) / (s : ℝ)) ^ s * ((t : ℝ) / (n : ℝ)) ^ s =
      (3 * (2 : ℝ) ^ w) ^ s * ((t : ℝ) / (s : ℝ)) ^ s := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hs_posR.ne', hn_posR.ne']
  calc (3 * ((2 : ℝ) ^ w * (n : ℝ)) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
        (((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ s * ((t : ℝ) / (n : ℝ)) ^ (u - s))
      = ((3 * ((2 : ℝ) ^ w * (n : ℝ)) / (s : ℝ)) ^ s * ((t : ℝ) / (n : ℝ)) ^ s) *
        ((3 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t) *
        ((t : ℝ) / (n : ℝ)) ^ (u - s) := by ring
    _ = (3 * (2 : ℝ) ^ w) ^ s * (3 : ℝ) ^ t * ((t : ℝ) / (s : ℝ)) ^ s *
        ((t : ℝ) / (n : ℝ)) ^ (u - s) := by
        rw [hc1, hc2]
        ring

private lemma badExp_term_bound_le {s : ℕ} (hw : 3 ≤ w) (hs1 : 1 ≤ s)
    (hsr : s ≤ n / expandDenom w) :
    ((2 ^ w * n).choose s : ℝ) * (n.choose (badExpVarCap w s) : ℝ) *
      ((badExpVarCap w s : ℝ) / (n : ℝ)) ^ (w * s) ≤ (1 / 4 : ℝ) ^ s := by
  let m := 2 ^ w * n
  let t := badExpVarCap w s
  let Cexp : ℕ := 4 * 3 * 2 ^ w * 3 ^ w * w
  -- Phase 1: natural-number parameter inequalities relating `t`, `u = w * s - t`, and `n`.
  have hCexp_pos : 0 < Cexp := by positivity
  have h2t_le : 2 * t ≤ (2 * w - 3) * s := Nat.mul_div_le _ 2
  have htws : t ≤ w * s := badExpVarCap_le w s
  have ht_pos : 1 ≤ t := by
    have : 2 ≤ 2 * w - 3 := by omega
    exact Nat.div_pos (by nlinarith) (by omega)
  have htn_nat : t * Cexp ^ 2 ≤ n := calc
    t * Cexp ^ 2 ≤ (w * (n / expandDenom w)) * Cexp ^ 2 :=
      Nat.mul_le_mul_right _ (htws.trans (Nat.mul_le_mul_left w hsr))
    _ = (n / expandDenom w) * (w * Cexp ^ 2) := by ring
    _ ≤ n := by simpa only [expandDenom, Cexp] using Nat.div_mul_le_self n (expandDenom w)
  let u := w * s - t
  have htu : t + u = w * s := Nat.add_sub_of_le htws
  have hu_ge : s ≤ 2 * (u - s) := by
    have hsub : (2 * w - 3) * s + 3 * s = 2 * (w * s) := by
      zify [show 3 ≤ 2 * w by omega]
      ring
    omega
  have hu_add : t + s + (u - s) = w * s := by omega
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos ht_pos (pow_pos hCexp_pos 2)) htn_nat
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  -- Phase 2: bound each factor in `badExp_prod_eq` to absorb `3 ^ t * (t / s) ^ s` into `Cexp`.
  have h3t : (3 : ℝ) ^ t ≤ ((3 : ℝ) ^ w) ^ s := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) htws
  have hts_le : ((t : ℝ) / (s : ℝ)) ^ s ≤ (w : ℝ) ^ s :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hs_posR).mpr (by exact_mod_cast htws)) s
  have htn_le : ((t : ℝ) / (n : ℝ)) ^ (u - s) ≤ (1 / (Cexp : ℝ)) ^ s := by
    have hwsn : (t : ℝ) / (n : ℝ) ≤ 1 / ((Cexp : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hn_posR (by positivity)]
      cast_linarith [htn_nat]
    have hle1 : (t : ℝ) / (n : ℝ) ≤ 1 := hwsn.trans <|
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.one_le_pow 2 Cexp hCexp_pos)
    have hsq : (((t : ℝ) / (n : ℝ)) ^ (u - s)) ^ 2 ≤ ((1 / (Cexp : ℝ)) ^ s) ^ 2 := calc
      (((t : ℝ) / (n : ℝ)) ^ (u - s)) ^ 2
        = ((t : ℝ) / (n : ℝ)) ^ (2 * (u - s)) := by rw [← pow_mul, mul_comm]
      _ ≤ ((t : ℝ) / (n : ℝ)) ^ s := pow_le_pow_of_le_one (by positivity) hle1 hu_ge
      _ ≤ (1 / ((Cexp : ℝ) ^ 2)) ^ s := pow_le_pow_left₀ (by positivity) hwsn s
      _ = ((1 / (Cexp : ℝ)) ^ s) ^ 2 := by simp only [one_div, inv_pow, ← pow_mul, mul_comm 2 s]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  -- Phase 3: apply `choose a b ≤ (3a/b)^b` and combine via `badExp_prod_eq`.
  have hch (a b : ℕ) : (a.choose b : ℝ) ≤ (3 * (a : ℝ) / (b : ℝ)) ^ b :=
    (Nat.choose_le_exp_mul_div_pow a b).trans <|
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Nat.cast_nonneg a))
        (Nat.cast_nonneg b)) b
  calc (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s)
      ≤ (3 * (m : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
          ((t : ℝ) / (n : ℝ)) ^ (w * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hch m s) (hch n t)
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (3 * (2 : ℝ) ^ w) ^ s * (3 : ℝ) ^ t * ((t : ℝ) / (s : ℝ)) ^ s *
          ((t : ℝ) / (n : ℝ)) ^ (u - s) := badExp_prod_eq ht_pos hs1 hn_pos hu_add
    _ ≤ (3 * (2 : ℝ) ^ w) ^ s * ((3 : ℝ) ^ w) ^ s * (w : ℝ) ^ s * (1 / (Cexp : ℝ)) ^ s := by
        gcongr
    _ = ((3 * (2 : ℝ) ^ w * (3 : ℝ) ^ w * (w : ℝ)) * (1 / (Cexp : ℝ))) ^ s := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
    _ = (1 / 4 : ℝ) ^ s := by
        congr 1
        simp only [Cexp]
        push_cast
        field_simp
        ring

private lemma card_badExp_at_size_le {s : ℕ} (hw : 3 ≤ w) (hwn : w ≤ n)
    (hs1 : 1 ≤ s) (hsr : s ≤ n / expandDenom w)
    [DecidablePred fun Φ : WCNF n w (2 ^ w * n) => FailsExpansionAt Φ s] :
    ((Finset.univ.filter fun Φ : WCNF n w (2 ^ w * n) => FailsExpansionAt Φ s).card : ℝ) /
      (Fintype.card (WCNF n w (2 ^ w * n)) : ℝ) ≤ (1 / 4 : ℝ) ^ s := by
  classical
  let m := 2 ^ w * n
  let Ω := WCNF n w m
  let t := badExpVarCap w s
  have htws : t ≤ w * s := badExpVarCap_le w s
  have htn : t ≤ n := by
    have h1 : w * s ≤ w * (n / expandDenom w) := Nat.mul_le_mul_left w hsr
    have hCpos : 0 < (4 * 3 * 2 ^ w * 3 ^ w * w) ^ 2 := by positivity
    have hdiv := Nat.div_mul_le_self n (expandDenom w)
    simp only [expandDenom] at hdiv h1
    nlinarith
  have htot_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_wcnf_pos_real hwn m
  -- Cover every non-expanding formula by a pair `(I, U)` with `|I| = s`, `|U| = t`, `vars(I) ⊆ U`.
  let Pairs := (Finset.powersetCard s (Finset.univ : Finset (Fin m))) ×ˢ
    (Finset.powersetCard t (Finset.univ : Finset (Fin n)))
  let BadAt : Finset Ω := Finset.univ.filter fun Φ => FailsExpansionAt Φ s
  have hsub_pairs : BadAt ⊆ Pairs.biUnion fun p =>
      Finset.univ.filter fun Φ : Ω => ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2 := by
    intro Φ hΦ
    obtain ⟨-, I, hIs, hUle⟩ := Finset.mem_filter.mp hΦ
    let Vset := I.biUnion fun i => clauseVars (Φ i).toClause
    have hVle : Vset.card ≤ t :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
    obtain ⟨U, hVsub, hUcard⟩ := Finset.exists_superset_card_eq hVle (by simpa using htn)
    refine Finset.mem_biUnion.mpr ⟨(I, U), ?_, ?_⟩
    · simp [Pairs, Finset.mem_powersetCard, hIs, hUcard]
    · simp only [mem_filter, mem_univ, true_and]
      exact fun i hi => (Finset.subset_biUnion_of_mem _ hi).trans hVsub
  -- Union-bound over `Pairs` and invoke `badExp_pair_prob_le` and `badExp_term_bound_le`.
  have h1 : (BadAt.card : ℝ) ≤ ∑ p ∈ Pairs,
      ((Finset.univ.filter fun Φ : Ω =>
        ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_pairs).trans Finset.card_biUnion_le
  calc (BadAt.card : ℝ) / (Fintype.card Ω : ℝ)
      ≤ (∑ p ∈ Pairs, ((Finset.univ.filter fun Φ : Ω =>
          ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ)) / (Fintype.card Ω : ℝ) :=
        div_le_div_of_nonneg_right h1 htot_pos.le
    _ = ∑ p ∈ Pairs, (((Finset.univ.filter fun Φ : Ω =>
          ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ) / (Fintype.card Ω : ℝ)) :=
        Finset.sum_div ..
    _ ≤ ∑ _p ∈ Pairs, ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
        refine Finset.sum_le_sum fun ⟨I, U⟩ hp => ?_
        simp only [Pairs, mem_product, Finset.mem_powersetCard] at hp
        obtain ⟨⟨-, hIs⟩, ⟨-, hUt⟩⟩ := hp
        exact badExp_pair_prob_le hwn htn hIs hUt
    _ = (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [Pairs, Finset.card_product, Finset.card_powersetCard]
    _ ≤ (1 / 4 : ℝ) ^ s := badExp_term_bound_le hw hs1 hsr

private lemma sum_one_fourth_pow_lt_half (r : ℕ) :
    ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s < 1 / 2 := by
  have hsum_eq : ∀ N : ℕ, ∑ s ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ s =
      (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih, pow_succ]
      ring
  rw [hsum_eq r]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ r := by positivity
  linarith

end Counting

/-- **Existence of an unsatisfiable expanding `w`-CNF** with `m = 2 ^ w * n` clauses:
for `w ≥ 3` and `w ≤ n`, there exists `Φ : Fin (2 ^ w * n) → WClause n w` that is unsatisfiable
and satisfies `2 * |vars(I)| > (2 * w - 3) * |I|` for all `1 ≤ |I| ≤ n / expandDenom w`. -/
theorem exists_unsat_expanding_wcnf {n w : ℕ} (hw : 3 ≤ w) (hwn : w ≤ n) :
    ∃ Φ : Fin (2 ^ w * n) → WClause n w,
      ¬ (toCNF Φ).Satisfiable ∧
      ∀ I : Finset (Fin (2 ^ w * n)), 1 ≤ I.card → I.card ≤ n / expandDenom w →
        (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card := by
  classical
  let m := 2 ^ w * n
  let r := n / expandDenom w
  let Ω := WCNF n w m
  have htot_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_wcnf_pos_real hwn m
  -- Event 1: satisfiable formulas form strictly less than half of `Ω`.
  let BadSat : Finset Ω := Finset.univ.filter fun Φ => (toCNF Φ).Satisfiable
  have hBadSat : (BadSat.card : ℝ) / (Fintype.card Ω : ℝ) < 1 / 2 := card_sat_wcnf_lt_half hw hwn
  -- Event 2: non-expanding formulas form strictly less than half of `Ω` via union bound over `s`.
  let BadExp : Finset Ω := Finset.univ.filter fun Φ => ∃ s ∈ Finset.Icc 1 r, FailsExpansionAt Φ s
  let BadAt : ℕ → Finset Ω := fun s => Finset.univ.filter fun Φ => FailsExpansionAt Φ s
  have hsub_exp : BadExp ⊆ (Finset.Icc 1 r).biUnion BadAt := by
    intro Φ hΦ
    simp only [BadExp, mem_filter, mem_univ, true_and] at hΦ
    obtain ⟨s, hs, hfail⟩ := hΦ
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨mem_univ _, hfail⟩⟩
  have hcard_exp_le : (BadExp.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 r, ((BadAt s).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_exp).trans Finset.card_biUnion_le
  have hBadExp : (BadExp.card : ℝ) / (Fintype.card Ω : ℝ) < 1 / 2 := by
    calc (BadExp.card : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (∑ s ∈ Finset.Icc 1 r, ((BadAt s).card : ℝ)) / (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right hcard_exp_le htot_pos.le
      _ = ∑ s ∈ Finset.Icc 1 r, (((BadAt s).card : ℝ) / (Fintype.card Ω : ℝ)) :=
          Finset.sum_div ..
      _ ≤ ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s :=
          Finset.sum_le_sum fun s hs =>
            card_badExp_at_size_le hw hwn (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
      _ < 1 / 2 := sum_one_fourth_pow_lt_half r
  -- Both bad sets together cover strictly fewer than `|Ω|` formulas, leaving a good `Φ`.
  have hlt : (BadSat ∪ BadExp).card < (Finset.univ : Finset Ω).card := by
    have hsum : (BadSat.card : ℝ) / (Fintype.card Ω : ℝ) +
        (BadExp.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := by linarith
    rw [← add_div, div_lt_one htot_pos] at hsum
    have hR : ((BadSat ∪ BadExp).card : ℝ) < (Fintype.card Ω : ℝ) := by
      cast_linarith [Finset.card_union_le BadSat BadExp]
    rw [Finset.card_univ]
    exact_mod_cast hR
  obtain ⟨Φ, -, hΦ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or, BadSat, BadExp, mem_filter, mem_univ, true_and] at hΦ
  refine ⟨Φ, hΦ.1, fun I hI1 hIr => ?_⟩
  by_contra hle
  push Not at hle
  exact hΦ.2 ⟨I.card, Finset.mem_Icc.mpr ⟨hI1, hIr⟩, I, rfl, hle⟩

/-! ### Restriction survival and resolution-width preservation -/

/-- Probability that a formula `Φ : Fin m → WClause n w` has some clause with at least `q`
variables fixed by `decodeRestrict M ω`. -/
theorem restrictProb_clause_damaged_le {n w m M q : ℕ} (hM : 1 ≤ M)
    (Φ : Fin m → WClause n w) :
    restrictProb M (fun ω =>
      ∃ i : Fin m, q ≤ ((clauseVars (Φ i).toClause).filter
        fun v => decodeCoord M (ω v) ≠ none).card) ≤
      (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ q := by
  classical
  -- Bound the probability that a single clause `Φ i` has at least `q` fixed variables.
  have hper : ∀ i : Fin m,
      restrictProb M (fun ω =>
        q ≤ ((clauseVars (Φ i).toClause).filter fun v => decodeCoord M (ω v) ≠ none).card) ≤
        (2 : ℝ) ^ w / (M : ℝ) ^ q := by
    intro i
    let Vc := clauseVars (Φ i).toClause
    have hsub : ∀ ω : Fin n → Fin (2 * M),
        q ≤ (Vc.filter fun v => decodeCoord M (ω v) ≠ none).card →
          ∃ S : { S // S ∈ Finset.powersetCard q Vc },
            ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none := by
      intro ω hq
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hq
      refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩⟩,
        fun v hv => (Finset.mem_filter.mp (hSsub hv)).2⟩
    have hch : (w.choose q : ℝ) ≤ (2 : ℝ) ^ w := by
      exact_mod_cast Nat.choose_le_two_pow w q
    calc restrictProb M (fun ω => q ≤ (Vc.filter fun v => decodeCoord M (ω v) ≠ none).card)
        ≤ restrictProb M (fun ω => ∃ S : { S // S ∈ Finset.powersetCard q Vc },
            ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none) := restrictProb_mono hsub
      _ ≤ ∑ S : { S // S ∈ Finset.powersetCard q Vc },
            restrictProb M (fun ω => ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none) :=
          restrictProb_exists_le _
      _ = ∑ _S : { S // S ∈ Finset.powersetCard q Vc }, (1 / (M : ℝ)) ^ q :=
          Finset.sum_congr rfl fun S _ => by
            rw [restrictProb_all_fixed hM S.val, (Finset.mem_powersetCard.mp S.property).2]
      _ = ((w.choose q : ℕ) : ℝ) * (1 / (M : ℝ)) ^ q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            Finset.card_powersetCard, WClause.card_clauseVars]
      _ ≤ (2 : ℝ) ^ w * (1 / (M : ℝ)) ^ q := mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (2 : ℝ) ^ w / (M : ℝ) ^ q := by rw [one_div, inv_pow, div_eq_mul_inv]
  -- Union bound over all `m` clauses of `Φ`.
  calc restrictProb M (fun ω =>
          ∃ i : Fin m, q ≤ ((clauseVars (Φ i).toClause).filter
            fun v => decodeCoord M (ω v) ≠ none).card)
      ≤ ∑ i : Fin m, restrictProb M (fun ω =>
          q ≤ ((clauseVars (Φ i).toClause).filter fun v => decodeCoord M (ω v) ≠ none).card) :=
        restrictProb_exists_le _
    _ ≤ ∑ _i : Fin m, (2 : ℝ) ^ w / (M : ℝ) ^ q := Finset.sum_le_sum fun i _ => hper i
    _ = (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- When an expanding `w`-CNF (`w ≥ 6`) is hit by a restriction `ρ` that fixes at most `w / 4`
variables in every clause, the restricted CNF still requires resolution width `> r / 2`. -/
theorem not_refutableInWidth_restrictBy_of_goodRestrict {n w m r : ℕ}
    (hw : 6 ≤ w) (hr : 2 ≤ r) (Φ : Fin m → WClause n w)
    (hexp : ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ r →
      (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card)
    (ρ : PartialAssignment (Fin n))
    (hgood : ∀ i : Fin m,
      ((clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none).card ≤ w / 4) :
    ¬ ((toCNF Φ).restrictBy ρ).RefutableInWidth (r / 2) := by
  classical
  let ψ := (toCNF Φ).restrictBy ρ
  -- Pick an injective preimage `pre` in `Fin m` for every clause `c ∈ ψ.toFinset`.
  have hpre_ex : ∀ c ∈ ψ.toFinset, ∃ i : Fin m,
      c = (Φ i).toClause.filter fun l => decide (ρ l.1 = none) := by
    intro c hc
    obtain ⟨d, hd, -, rfl⟩ := CNF.mem_restrictBy.mp (List.mem_toFinset.mp hc)
    simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨i, rfl⟩ := hd
    exact ⟨i, rfl⟩
  let pre (c : Clause (Fin n)) (hc : c ∈ ψ.toFinset) : Fin m := Classical.choose (hpre_ex c hc)
  have hpre_eq (c : Clause (Fin n)) (hc : c ∈ ψ.toFinset) :
      c = (Φ (pre c hc)).toClause.filter fun l => decide (ρ l.1 = none) :=
    Classical.choose_spec (hpre_ex c hc)
  -- Show `ψ` is an `(r, 1)`-boundary expander via variable expansion minus restriction loss.
  have hexp_ψ : ψ.IsBoundaryExpander r 1 1 := by
    intro I hIsub hIr
    by_cases hI0 : I.card = 0
    · simp [hI0]
    simp only [one_mul]
    let J : Finset (Fin m) := I.attach.image fun c => pre c.val (hIsub c.property)
    have hpre_inj : Function.Injective (fun c : {c // c ∈ I} => pre c.val (hIsub c.property)) := by
      intro c₁ c₂ heq
      dsimp only at heq
      exact Subtype.ext (by rw [hpre_eq c₁.val (hIsub c₁.property),
        hpre_eq c₂.val (hIsub c₂.property), heq])
    have hJcard : J.card = I.card := by
      rw [Finset.card_image_of_injective _ hpre_inj, Finset.card_attach]
    have hJexp := hexp J (by omega) (by omega)
    rw [hJcard] at hJexp
    -- Every variable in `J` not fixed by `ρ` survives into `configVars I`.
    let Fset := J.biUnion fun i => (clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none
    have hJsub : (J.biUnion fun i => clauseVars (Φ i).toClause) ⊆ configVars I ∪ Fset := by
      intro v hv
      simp only [mem_biUnion, mem_union, configVars, Fset] at hv ⊢
      obtain ⟨i, hiJ, hvi⟩ := hv
      by_cases hρv : ρ v = none
      · simp only [J, mem_image, mem_attach, true_and, Subtype.exists] at hiJ
        obtain ⟨c, hcI, rfl⟩ := hiJ
        refine Or.inl ⟨c, hcI, ?_⟩
        rw [hpre_eq c (hIsub hcI)]
        simp only [clauseVars, Finset.mem_image, List.mem_toFinset] at hvi ⊢
        obtain ⟨l, hl, rfl⟩ := hvi
        exact ⟨l, List.mem_filter.mpr ⟨hl, by simp [hρv]⟩, rfl⟩
      · exact Or.inr ⟨i, hiJ, Finset.mem_filter.mpr ⟨hvi, hρv⟩⟩
    have hFcard : Fset.card ≤ (w / 4) * I.card :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun i _ => hgood i).trans <| by
        rw [Finset.sum_const, hJcard, smul_eq_mul, mul_comm]
    have hvars_ge : (J.biUnion fun i => clauseVars (Φ i).toClause).card ≤
        (configVars I).card + (w / 4) * I.card :=
      (Finset.card_le_card hJsub).trans <|
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left hFcard _)
    have hcw : ∀ c ∈ I, (clauseVars c).card ≤ w := fun c hc => by
      rw [hpre_eq c (hIsub hc)]
      exact (CNF.card_clauseVars_le_width _).trans <| (List.toFinset_card_le _).trans <|
        (List.length_filter_le _ _).trans (WClause.length_toClause _).le
    -- Combine expansion, restriction loss, and incidence double-counting.
    have hinc := CNF.two_mul_card_configVars_le hcw
    have hw4 : (2 * (w / 4) + 4) * I.card ≤ w * I.card := Nat.mul_le_mul_right _ (by omega)
    zify [show 3 ≤ 2 * w by omega] at hJexp hvars_ge hinc hw4
    linarith
  intro hwidth
  have hlb := CNF.width_lower_of_isBoundaryExpander (by omega) Nat.one_pos hexp_ψ hwidth
  omega

end SBI

end Cslib.Logic.PL
