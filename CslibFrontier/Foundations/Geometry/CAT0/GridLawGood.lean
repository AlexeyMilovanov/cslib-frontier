/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawComparison
public import CslibFrontier.Foundations.Geometry.CAT0.GridExtract
import CslibFrontier.Foundations.Geometry.CAT0.GridLawSelect
import CslibFrontier.Foundations.Geometry.CAT0.GridLawIter
import CslibFrontier.Foundations.Geometry.CAT0.GridLawRestrict

/-!
# Good grids from random grids

A gap between variance and energy forces many bounded profiles violating the comparison.
To find these profiles together in a nearly flat grid, average while tracking variance at a
large dimension, then restrict to a smaller dimension. The gap pays for discarding outcomes
with large diameter or large total defect. Comparing opposite sides of nearly flat squares
transfers the profile bounds from one background word to every background.

## Main results

* `exists_goodGrid` supplies the finite witnesses for `GridExtract.exists_decomposition`
  in the proof of Lemma 6.3.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

universe u

variable {M : HadamardClass} {ι : Type u} {A : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem tableDefect_eq_sqDefect (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι)
    (u v x y : ι → A) :
    FlatTable.tableDefect (fun p q => dist (L.g ω p) (L.g ω q)) (J.piecewise u x)
      (J.piecewise u (S.piecewise y x)) (J.piecewise v (S.piecewise y x)) (J.piecewise v x) =
      sqDefect (L.g ω) J S u v x y := by
  simp only [FlatTable.tableDefect, sqDefect, quadDefect]

omit [Fintype ι] [Fintype A] [Nonempty A] in
/-- **A flat bounded grid with many good coordinates is a good grid.** -/
private theorem goodGrid_of_grid (L : GridLaw M ι A) (ω : L.Ω) (x : ι → A) {ε R' δ : ℝ}
    (hflat : L.IsFlat ε ω) (hbdd : ∀ x y, dist (L.g ω x) (L.g ω y) ≤ R') (hεδ : ε ≤ δ)
    (hone : 2 * ε + 6 * R' * √ε ≤ δ) (P : (A → A → ℝ) → Prop) [DecidablePred P] (N : ℕ)
    (hN : N ≤ ((L.act ω).filter fun i => P (prof (L.g ω) i x)).card) :
    Nonempty (GridExtract.GoodGrid.{u, _} M A {d | (∀ a b, 0 ≤ d a b) ∧ P d} δ N) := by
  set G := (L.act ω).filter fun i => P (prof (L.g ω) i x)
  have hGact : G ⊆ L.act ω := Finset.filter_subset _ _
  have hR' : 0 ≤ R' := dist_nonneg.trans (hbdd x x)
  refine ⟨{
    ι := ι
    Y := L.Y ω
    mem := L.mem ω
    g := L.g ω
    o := x
    G := G
    card_le := hN
    flat := fun J S hJ hS hJS u v x' y => ?_
    one := fun i hi x' a b => ?_
    prof := fun i hi => ⟨fun a b => dist_nonneg, (Finset.mem_filter.1 hi).2⟩ }⟩
  · rw [tableDefect_eq_sqDefect]
    refine (hflat J S (hJ.trans hGact) (Finset.subset_sdiff.2 ⟨hS.trans hGact, hJS.symm⟩)
      u v x' y).trans hεδ
  · have hi' : i ∈ L.act ω := hGact hi
    set S := L.act ω \ {i}
    have hq := hflat {i} S (by simpa using hi') (by simp [S])
      (Function.update x i a) (Function.update x i b) x x'
    have e1 (c : A) : ({i} : Finset ι).piecewise (Function.update x i c) x =
        Function.update x i c := by
      ext k; by_cases hk : k = i <;> simp [hk]
    have e2 : ∀ c : A, L.g ω (({i} : Finset ι).piecewise (Function.update x i c)
        (S.piecewise x' x)) = L.g ω (Function.update x' i c) := fun c => by
      refine L.dummy ω _ _ fun k hk => ?_
      by_cases hki : k = i
      · subst hki; simp
      · have hkS : k ∈ S := by simp [S, hk, hki]
        simp [hki, Finset.piecewise_eq_of_mem _ _ _ hkS]
    simp only [sqDefect, e1, e2] at hq
    have hsides := (abs_sides_sq_sub_le (hbdd (Function.update x i a) (Function.update x' i a))
      (hbdd (Function.update x' i a) (Function.update x' i b))
      (hbdd (Function.update x' i b) (Function.update x i b))
      (hbdd (Function.update x i b) (Function.update x i a))).2
    have hsq := Real.sqrt_le_sqrt hq
    rw [abs_le] at hsides
    rw [dist_comm (L.g ω (Function.update x i b))] at hsides
    nlinarith [mul_le_mul_of_nonneg_left hsq hR']

/-! ### Defects of grids with few active coordinates -/

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem sqDefect_empty_left {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (S : Finset ι)
    (u v x y : ι → A) : sqDefect g ∅ S u v x y = 0 := by
  simp only [sqDefect, Finset.piecewise_empty, quadDefect, dist_self]
  rw [dist_comm (g x)]
  ring

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem sqDefect_empty_right {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (J : Finset ι)
    (u v x y : ι → A) : sqDefect g J ∅ u v x y = 0 := by
  simp only [sqDefect, Finset.piecewise_empty, quadDefect, dist_self]
  rw [dist_comm (g (J.piecewise v x))]
  ring

omit [Nonempty A] in
private theorem defect_zero_left (L : GridLaw M ι A) (k : ℕ) : L.defect 0 k = 0 := by
  simp [defect, E, Finset.powersetCard_zero, sqDefect_empty_left]

omit [Nonempty A] in
private theorem defect_zero_right (L : GridLaw M ι A) (j : ℕ) : L.defect j 0 = 0 := by
  simp [defect, E, Finset.powersetCard_zero, sqDefect_empty_right]

omit [Nonempty A] in
private theorem defect_eq_zero_of_lt (L : GridLaw M ι A) {m : ℕ} (hm : ∀ ω, (L.act ω).card = m)
    {j k : ℕ} (hjk : m < j + k) : L.defect j k = 0 := by
  unfold defect E
  refine Finset.sum_eq_zero fun ω _ => ?_
  have h0 : ∀ J ∈ (L.act ω).powersetCard j, (𝔼 S ∈ (L.act ω \ J).powersetCard k,
      𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) = 0 := fun J hJ => by
    have hc := Finset.card_le_card (Finset.mem_powersetCard.1 hJ).1
    rw [(Finset.mem_powersetCard.1 hJ).2, hm ω] at hc
    rw [Finset.powersetCard_eq_empty.2 (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hJ).1,
        (Finset.mem_powersetCard.1 hJ).2, hm ω]; omega)]
    simp
  beta_reduce
  rw [Finset.expect_congr rfl h0]
  simp

omit [Nonempty A] in
/-- Tracking a large block in the iteration leaves at least a quarter of its initial
per-coordinate lower bound as single-coordinate variance. -/
private theorem variance_after_iteration {m l T : ℕ} {h C : ℝ} (hh : 0 < h)
    (hl : 1 ≤ l) (hlT : 4 * (T : ℝ) ^ 2 * (m * C) ≤ l * h) (L₀ L₁ : GridLaw M ι A)
    (hV₀ : l * h ≤ L₀.V l)
    (hsqrt : √(L₀.V l) ≤ √(L₁.V l) + T * √(m * C)) : h / 4 ≤ L₁.V 1 := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hs1 : √((l : ℝ) * h) ≤ √(L₀.V l) := Real.sqrt_le_sqrt hV₀
  have hs2 : (T : ℝ) * √(m * C) ≤ √((l : ℝ) * h) / 2 := by
    rw [show √((l : ℝ) * h) / 2 = √((l : ℝ) * h / 4) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    rw [show (T : ℝ) * √(m * C) = √((T : ℝ) ^ 2 * (m * C)) by
      rw [Real.sqrt_mul (sq_nonneg (T : ℝ)), Real.sqrt_sq (Nat.cast_nonneg T)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs3 : √((l : ℝ) * h) / 2 ≤ √(L₁.V l) := by linarith
  have hs4 : (l : ℝ) * h / 4 ≤ L₁.V l := by
    have h0 : 0 ≤ √((l : ℝ) * h) / 2 := by positivity
    have := pow_le_pow_left₀ h0 hs3 2
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (L₁.V_nonneg l)] at this
    linarith
  have hs5 := L₁.V_le_mul_V_one l
  by_contra hlt
  push Not at hlt
  have : (l : ℝ) * L₁.V 1 < l * (h / 4) := mul_lt_mul_of_pos_left hlt (by linarith)
  linarith

private theorem exists_flatness_tolerance {δ R' : ℝ} (hδ : 0 < δ) (hR'pos : 0 < R') :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ 2 * ε + 6 * R' * √ε ≤ δ := by
  set δ' := min δ 1
  have hδ'pos : 0 < δ' := lt_min hδ one_pos
  have hδ'δ : δ' ≤ δ := min_le_left δ 1
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  set ε := (δ' / (2 + 6 * R')) ^ 2
  have hεpos : 0 < ε := by positivity
  have hsε : √ε = δ' / (2 + 6 * R') := Real.sqrt_sq (by positivity)
  have hsε1 : √ε ≤ 1 := by
    rw [hsε, div_le_one (by positivity)]
    linarith
  have hεsε : ε ≤ √ε := by
    have h0 := Real.sq_sqrt hεpos.le
    nlinarith [Real.sqrt_nonneg ε]
  have hone : 2 * ε + 6 * R' * √ε ≤ δ := by
    have h2 : (2 + 6 * R') * √ε = δ' := by rw [hsε]; field_simp
    nlinarith
  have hεδ : ε ≤ δ := by nlinarith [Real.sqrt_nonneg ε]
  exact ⟨ε, hεpos, hεδ, hone⟩

/-! ### Good grids at every precision -/

/-- **Good grids from random grids** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3],
finitary form. Suppose that for all `l, n` there are random grids whose active sets have at least
`l + n` coordinates, with `V_l ≥ l h`, `V_1 ≤ C`, mean energy at most `E₀` and mean `q`-moment at
most `Mq` (`q > 2`). If `h / 4 > C₀ E₀ + κ + Mq / R^{q-2}`, then for every precision `δ > 0` and
every `N` there is a good grid at precision `δ` with `N` good coordinates whose profiles at the
origin are bounded by `R` and have variance at least `C₀` times their energy plus `κ`. -/
theorem exists_goodGrid (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ κ R q h C E₀ Mq : ℝ}
    (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ) (hR : 0 < R) (hq : 2 < q)
    (hp : C₀ * E₀ + κ + Mq / R ^ (q - 2) < h / 4)
    (init : ∀ l n : ℕ, ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (L : GridLaw M ι A),
      (∀ ω, l + n ≤ (L.act ω).card) ∧ l * h ≤ L.V l ∧ L.V 1 ≤ C ∧
        L.profE (profEnergy w) ≤ E₀ ∧ L.profE (profMoment q) ≤ Mq)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    Nonempty (GridExtract.GoodGrid.{u, _} M A {d | (∀ a b, 0 ≤ d a b) ∧
      BadProf w C₀ κ R d} δ N) := by
  classical
  obtain ⟨hC, hh⟩ : 0 ≤ C ∧ 0 < h := by
    obtain ⟨_, _, _, L, _, _, hV, hE, hM⟩ := init 1 0
    have hE' : 0 ≤ E₀ := le_trans (L.E_nonneg fun _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        sum_nonneg fun a _ => sum_nonneg fun b _ =>
          mul_nonneg (hw a b) (sq_nonneg _)) hE
    have hM' : 0 ≤ Mq := le_trans (L.E_nonneg fun _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          Real.rpow_nonneg dist_nonneg q) hM
    exact ⟨(L.V_nonneg 1).trans hV, by
      have : 0 < h / 4 := lt_of_le_of_lt (by positivity) hp
      linarith⟩
  set p₀ := (h / 4 - C₀ * E₀ - κ - Mq / R ^ (q - 2)) / R ^ 2 with hp₀
  have hp₀pos : 0 < p₀ := div_pos (by linarith) (by positivity)
  set cA := (Fintype.card A : ℝ)
  have hcA : 0 < cA := Nat.cast_pos.mpr Fintype.card_pos
  -- the number of coordinates of the subgrids
  obtain ⟨m, hm1, hmN⟩ : ∃ m : ℕ, 1 ≤ m ∧ (N : ℝ) ≤ m * p₀ / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * N / p₀ + 1)
    refine ⟨m, by exact_mod_cast (show (1 : ℝ) ≤ m by
      linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * N) hp₀pos.le]), ?_⟩
    have : 2 * (N : ℝ) / p₀ ≤ m := by linarith
    rw [div_le_iff₀ hp₀pos] at this
    linarith
  -- the diameter bound
  set R' := √(4 * cA ^ (2 * m) * (m * C) / p₀ + 1)
  have hR'pos : 0 < R' := Real.sqrt_pos.2 (by positivity)
  have hR'sq : R' ^ 2 = 4 * cA ^ (2 * m) * (m * C) / p₀ + 1 := Real.sq_sqrt (by positivity)
  have hdiam : cA ^ (2 * m) / R' ^ 2 * (m * C) < p₀ / 4 := by
    rw [hR'sq, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : 0 ≤ cA ^ (2 * m) * (m * C) := by positivity
    have e : p₀ / 4 * (4 * cA ^ (2 * m) * (m * C) / p₀ + 1) =
        cA ^ (2 * m) * (m * C) + p₀ / 4 := by field_simp
    rw [e]
    linarith
  obtain ⟨ε, hεpos, hεδ, hone⟩ := exists_flatness_tolerance hδ hR'pos
  -- the defect tolerance
  set c₄ := cA ^ (4 * m) * 4 ^ m
  have hc₄ : 0 < c₄ := by positivity
  set η := ε * p₀ / (4 * c₄ * ((m : ℝ) + 1) ^ 2)
  have hηpos : 0 < η := by positivity
  -- the number of averaging steps and the tracked dimension
  obtain ⟨T, hT⟩ := exists_nat_gt (4 * (m * (m * C)) / η)
  obtain ⟨l, hl⟩ := exists_nat_ge (4 * T ^ 2 * (m * C) / h + m)
  have hlm : (m : ℝ) ≤ l := by
    have : 0 ≤ 4 * T ^ 2 * (m * C) / h := by positivity
    linarith
  have hml : m ≤ l := by exact_mod_cast hlm
  have hlT : 4 * T ^ 2 * (m * C) ≤ l * h := by
    have : 4 * T ^ 2 * (m * C) / h ≤ l := by linarith
    rwa [div_le_iff₀ hh] at this
  obtain ⟨ι, _, _, L₀, hact₀, hV₀, hC₀', hE₀, hM₀⟩ := init l (m * T)
  -- the potential is small enough for `T` steps
  have hpot : ∑ k ∈ Icc 1 m, L₀.V k < T * η / 4 := by
    have hk : ∀ k ∈ Icc 1 m, L₀.V k ≤ m * C := fun k hk => by
      have hkm := (Finset.mem_Icc.1 hk).2
      exact (L₀.V_le_mul_V_one k).trans
        (mul_le_mul (by exact_mod_cast hkm) hC₀' (L₀.V_nonneg 1) (by positivity))
    calc ∑ k ∈ Icc 1 m, L₀.V k ≤ ∑ _k ∈ Icc 1 m, (m * C : ℝ) := Finset.sum_le_sum hk
      _ = m * (m * C) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ < T * η / 4 := by
        rw [div_lt_iff₀ hηpos] at hT
        linarith
  obtain ⟨L₁, hact₁, hdef₁, hprofE₁, hC₁, hsqrt⟩ := exists_flat hml T L₀ hact₀ hC₀' hpot
  have hV₁ := variance_after_iteration hh (hm1.trans hml) hlT L₀ L₁ hV₀ hsqrt
  -- restrict to random subgrids with `m` coordinates
  have hm₁ : ∀ ω, m ≤ (L₁.act ω).card := fun ω => hml.trans (hact₁ ω)
  set L₂ := L₁.restrictLaw m
  have hcard₂ : ∀ ω, (L₂.act ω).card = m := fun ω =>
    (card_act_restrictLaw L₁ m ω).trans (min_eq_left (hm₁ ω.1))
  have hprofE₂ : ∀ Φ, L₂.profE Φ = L₁.profE Φ := fun Φ => by
    rw [profE_restrictLaw L₁ hm1]
  have hV1₂ : L₂.V 1 = L₁.V 1 := by rw [V_one_eq_profE, V_one_eq_profE, hprofE₂]
  have hVm₂ : L₂.V m ≤ m * C := by
    have := L₂.V_le_mul_V_one m
    rw [hV1₂] at this
    exact this.trans (mul_le_mul_of_nonneg_left hC₁ (by positivity))
  have hdef₂ : ∀ j ∈ range (m + 1), ∀ k ∈ range (m + 1), L₂.defect j k ≤ η := by
    intro j hj k hk
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [defect_zero_left]; exact hηpos.le
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [defect_zero_right]; exact hηpos.le
    by_cases hjk : j + k ≤ m
    · rw [defect_restrictLaw L₁ hjk]
      exact (hdef₁ j (Finset.mem_Icc.2 ⟨hj0, by omega⟩) k (Finset.mem_Icc.2 ⟨hk0, by omega⟩)).le
    · rw [defect_eq_zero_of_lt L₂ hcard₂ (by omega)]; exact hηpos.le
  have hsumdef : ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L₂.defect j k ≤
      ((m : ℝ) + 1) ^ 2 * η := by
    calc ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L₂.defect j k
        ≤ ∑ _j ∈ range (m + 1), ∑ _k ∈ range (m + 1), η :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hdef₂ j hj k hk
      _ = ((m : ℝ) + 1) ^ 2 * η := by simp [Finset.sum_const, Finset.card_range]; ring
  -- bad profiles are frequent
  have hP : p₀ ≤ L₂.profE (fun d => if BadProf w C₀ κ R d then 1 else 0) := by
    have key := profE_badProf_ge L₂ w hw hC₀ hκ hR hq.le
    have hvar : h / 4 ≤ L₂.profE profVar := by
      rwa [show L₂.profE profVar = L₂.V 1 from (V_one_eq_profE _).symm, hV1₂]
    have hen : L₂.profE (profEnergy w) ≤ E₀ := by
      rw [hprofE₂]; exact (hprofE₁ _ (profConvex_energy w hw)).trans hE₀
    have hmo : L₂.profE (profMoment q) ≤ Mq := by
      rw [hprofE₂]; exact (hprofE₁ _ (profConvex_rpow (by linarith))).trans hM₀
    have hRq : 0 < R ^ (q - 2) := Real.rpow_pos_of_pos hR _
    have h1 : C₀ * L₂.profE (profEnergy w) ≤ C₀ * E₀ := mul_le_mul_of_nonneg_left hen hC₀
    have h2 : L₂.profE (profMoment q) / R ^ (q - 2) ≤ Mq / R ^ (q - 2) :=
      div_le_div_of_nonneg_right hmo hRq.le
    rw [hp₀, div_le_iff₀ (by positivity)]
    linarith
  -- select a good grid
  have hsmall : c₄ / ε * (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L₂.defect j k) +
      cA ^ (2 * m) / R' ^ 2 * L₂.V m <
        L₂.profE (fun d => if BadProf w C₀ κ R d then 1 else 0) / 2 := by
    have h1 : c₄ / ε * (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L₂.defect j k) ≤ p₀ / 4 := by
      calc c₄ / ε * (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L₂.defect j k)
          ≤ c₄ / ε * (((m : ℝ) + 1) ^ 2 * η) :=
            mul_le_mul_of_nonneg_left hsumdef (by positivity)
        _ = p₀ / 4 := by simp only [η]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hVm₂ (by positivity : 0 ≤ cA ^ (2 * m) / R' ^ 2)
    linarith
  obtain ⟨ω, -, x, hflat, hbdd, hcount⟩ :=
    exists_good_grid L₂ hm1 (fun ω _ => hcard₂ ω) (BadProf w C₀ κ R) hεpos hR'pos hsmall
  refine goodGrid_of_grid L₂ ω x hflat hbdd hεδ hone (BadProf w C₀ κ R) N ?_
  have : (N : ℝ) ≤ ((L₂.act ω).filter fun i => BadProf w C₀ κ R (prof (L₂.g ω) i x)).card := by
    have : (m : ℝ) * p₀ / 2 ≤ m * L₂.profE (fun d => if BadProf w C₀ κ R d then 1 else 0) / 2 := by
      have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ m)
      linarith
    linarith
  exact_mod_cast this

end Cslib.CAT0.GridLaw
