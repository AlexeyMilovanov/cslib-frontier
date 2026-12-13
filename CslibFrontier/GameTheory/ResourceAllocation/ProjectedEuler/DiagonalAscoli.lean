/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Diagonal Arzelà–Ascoli subsequence extraction on `[0, ∞)`

This module provides a domain-independent diagonal Arzelà–Ascoli theorem
(`exists_subseq_tendstoUniformly_on_Icc`) for sequences of uniformly Lipschitz curves
`u : ℕ → ℝ → L → ℝ` starting at a fixed initial value `p₀ : L → ℝ`.

## Main results

* `Cslib.GameTheory.exists_subseq_tendstoUniformly_on_Icc`: extracts a strictly monotone diagonal
  subsequence converging uniformly on every `[0, T]` to a `B`-Lipschitz curve with `p 0 = p₀`.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction Topology

namespace Cslib.GameTheory

/-- For nonnegative `B` and positive `ε`, `a ≤ ε / (B + 1)` implies `B * a < ε`. -/
private theorem mul_lt_of_le_div_add_one {B a ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (ha : a ≤ ε / (B + 1)) : B * a < ε := by
  have hB1 : 0 < B + 1 := by linarith
  exact (mul_le_mul_of_nonneg_left ha hB).trans_lt <|
    (mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε hB1)).trans_eq (mul_div_cancel₀ ε hB1.ne')

/-- Single-interval Arzelà–Ascoli extraction on `[0, T]` for uniformly Lipschitz functions. -/
private theorem exists_subseq_tendstoUniformly_Icc {L : Type*} [Finite L]
    {u : ℕ → ℝ → L → ℝ} {p₀ : L → ℝ} {B T : ℝ} (hB : 0 ≤ B)
    (hu0 : ∀ n, u n 0 = p₀)
    (hlip : ∀ n l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |u n t l - u n s l| ≤ B * |t - s|)
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (g : Icc (0 : ℝ) T → L → ℝ), StrictMono ψ ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) T, ∀ l, |u (φ (ψ n)) t.val l - g t l| < ε := by
  let : Fintype L := Fintype.ofFinite L
  have hdist_u : ∀ (n : ℕ) (x y : Icc (0 : ℝ) T),
      dist (u (φ n) x.val) (u (φ n) y.val) ≤ B * dist x y := fun n x y => by
    rw [dist_pi_le_iff (mul_nonneg hB dist_nonneg)]
    intro l
    simpa only [Real.dist_eq, Subtype.dist_eq] using hlip (φ n) l y.val y.prop.1 x.val x.prop.1
  let f : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) T) (L → ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => u (φ n) x.val, continuous_iff_continuousAt.mpr fun x =>
        Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / (B + 1), by positivity, fun y hy =>
          (hdist_u n y x).trans_lt (mul_lt_of_le_div_add_one hB hε hy.le)⟩⟩
  let s : Set (L → ℝ) := Set.pi Set.univ fun l => Icc (p₀ l - B * T) (p₀ l + B * T)
  have hs : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ (fn : BoundedContinuousFunction (Icc (0 : ℝ) T) (L → ℝ)) (x : Icc (0 : ℝ) T),
      fn ∈ Set.range f → fn x ∈ s := by
    rintro _ x ⟨n, rfl⟩ l _
    have h1 := hlip (φ n) l 0 le_rfl x.val x.prop.1
    rw [hu0 (φ n), sub_zero, abs_of_nonneg x.prop.1, abs_le] at h1
    have h2 : B * x.val ≤ B * T := mul_le_mul_of_nonneg_left x.prop.2 hB
    change u (φ n) x.val l ∈ Icc (p₀ l - B * T) (p₀ l + B * T)
    exact ⟨by linarith, by linarith⟩
  have hequi : Equicontinuous ((↑) : Set.range f → Icc (0 : ℝ) T → (L → ℝ)) := fun x => by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (B + 1), by positivity, fun y hy fn => ?_⟩
    obtain ⟨n, hn⟩ := fn.prop
    rw [← hn]
    exact (hdist_u n x y).trans_lt (mul_lt_of_le_div_add_one hB hε (dist_comm y x ▸ hy).le)
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli s hs (Set.range f) hmem hequi
  obtain ⟨g, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  refine ⟨ψ, g, hψ_mono, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  refine ⟨N, fun n hn t l => ?_⟩
  have hlt : dist (f (ψ n) t l) (g t l) < ε :=
    ((dist_le_pi_dist _ _ l).trans (BoundedContinuousFunction.dist_coe_le_dist t)).trans_lt
      (hN n hn)
  rwa [Real.dist_eq] at hlt

/-- Named record for one step of the diagonal Arzelà–Ascoli subsequence chain. -/
private structure DiagStep (L : Type*) (u : ℕ → ℝ → L → ℝ) (k : ℕ) (φ : ℕ → ℕ) where
  sub : ℕ → ℕ
  lim : Icc (0 : ℝ) ((k : ℝ) + 1) → L → ℝ
  strictMono : StrictMono sub
  conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) ((k : ℝ) + 1), ∀ l,
    |u (φ (sub n)) t.val l - lim t l| < ε

/-- Named record for the `k`-th cumulative strictly monotone subsequence index map. -/
private structure MonoSeq where
  fn : ℕ → ℕ
  strictMono : StrictMono fn

/-- Diagonal Arzelà–Ascoli extraction on `[0, ∞)` for a sequence of uniformly `B`-Lipschitz
trajectories starting at `p₀`. -/
theorem exists_subseq_tendstoUniformly_on_Icc {L : Type*} [Finite L]
    {u : ℕ → ℝ → L → ℝ} {p₀ : L → ℝ} {B : ℝ}
    (hu0 : ∀ n, u n 0 = p₀)
    (hlip : ∀ n l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |u n t l - u n s l| ≤ B * |t - s|) :
    ∃ (diag : ℕ → ℕ) (p : ℝ → L → ℝ), StrictMono diag ∧
      p 0 = p₀ ∧
      (∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s|) ∧
      ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
        |u (diag n) t l - p t l| < ε := by
  rcases isEmpty_or_nonempty L with _ | ⟨⟨l₀⟩⟩
  · exact ⟨id, fun _ => isEmptyElim, strictMono_id, funext isEmptyElim, fun l => isEmptyElim l,
      fun _ _ _ _ => ⟨0, fun _ _ _ _ l => isEmptyElim l⟩⟩
  have hB : 0 ≤ B := by
    have h := hlip 0 l₀ 0 le_rfl 1 zero_le_one
    simp only [sub_zero, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  let chooseStep : (k : ℕ) → (φ : ℕ → ℕ) → DiagStep L u k φ := fun k φ =>
    let hex := exists_subseq_tendstoUniformly_Icc (T := (k : ℝ) + 1) hB hu0 hlip φ
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex), hspec.1, hspec.2⟩
  let recData : ℕ → MonoSeq :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev =>
      let s := chooseStep k prev.fn
      ⟨prev.fn ∘ s.sub, prev.strictMono.comp s.strictMono⟩
  let chain : ℕ → ℕ → ℕ := fun k => (recData k).fn
  let limFn : (k : ℕ) → Icc (0 : ℝ) ((k : ℝ) + 1) → L → ℝ := fun k =>
    (chooseStep k (recData k).fn).lim
  have hchain_sub : ∀ (k m : ℕ), k ≤ m → ∀ n : ℕ, ∃ j ≥ n, chain m n = chain k j := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => intro n; exact ⟨n, le_rfl, rfl⟩
    | succ d ih =>
      intro n
      let s := chooseStep (k + d) (recData (k + d)).fn
      obtain ⟨j, hj, hjeq⟩ := ih (s.sub n)
      exact ⟨j, (s.strictMono.id_le n).trans hj, hjeq⟩
  let diag : ℕ → ℕ := fun n => chain n n
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun n =>
    (recData n).strictMono <|
      lt_of_lt_of_le (Nat.lt_succ_self n) ((chooseStep n (recData n).fn).strictMono.id_le (n + 1))
  have hdiag_conv : ∀ (k : ℕ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t : Icc (0 : ℝ) ((k : ℝ) + 1), ∀ l,
      |u (diag n) t.val l - limFn k t l| < ε := fun k ε hε => by
    obtain ⟨N, hN⟩ := (chooseStep k (recData k).fn).conv ε hε
    refine ⟨max N (k + 1), fun n hn t l => ?_⟩
    obtain ⟨j, hj, hjeq⟩ := hchain_sub (k + 1) n (le_trans (le_max_right _ _) hn) n
    change |u (chain n n) t.val l - limFn k t l| < ε
    rw [hjeq]
    exact hN j ((le_trans (le_max_left _ _) hn).trans hj) t l
  have hdiag_pt : ∀ (k : ℕ) (t : Icc (0 : ℝ) ((k : ℝ) + 1)) (l : L),
      Tendsto (fun n => u (diag n) t.val l) atTop (𝓝 (limFn k t l)) := fun k t l =>
    Metric.tendsto_atTop.mpr fun ε hε =>
      let ⟨N, hN⟩ := hdiag_conv k ε hε
      ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn t l⟩
  let p : ℝ → L → ℝ := fun t =>
    let t' : ℝ := max t 0
    limFn (Nat.floor t') ⟨t', le_max_right t 0, (Nat.lt_floor_add_one t').le⟩
  have hp_eq_lim : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ((k : ℝ) + 1)) l,
      p t l = limFn k ⟨t, ht⟩ l := fun k t ht l => by
    have hmem : t ∈ Icc (0 : ℝ) ((Nat.floor t : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    have hcongr : ∀ a (ha : 0 ≤ a), a = t →
        limFn (Nat.floor a) ⟨a, ha, (Nat.lt_floor_add_one a).le⟩ l =
          limFn (Nat.floor t) ⟨t, hmem⟩ l := by
      rintro _ _ rfl
      rfl
    exact (hcongr (max t 0) (le_max_right t 0) (max_eq_left ht.1)).trans
      (tendsto_nhds_unique (hdiag_pt (Nat.floor t) ⟨t, hmem⟩ l) (hdiag_pt k ⟨t, ht⟩ l))
  have hp_unif : ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
      |u (diag n) t l - p t l| < ε := fun T _ ε hε => by
    obtain ⟨N, hN⟩ := hdiag_conv (Nat.floor T) ε hε
    refine ⟨N, fun n hn t ht l => ?_⟩
    have htk : t ∈ Icc (0 : ℝ) ((Nat.floor T : ℝ) + 1) :=
      ⟨ht.1, ht.2.trans (Nat.lt_floor_add_one T).le⟩
    rw [hp_eq_lim (Nat.floor T) t htk l]
    exact hN n hn ⟨t, htk⟩ l
  have hp_pt : ∀ (t : ℝ) (ht : 0 ≤ t) (l : L),
      Tendsto (fun n => u (diag n) t l) atTop (𝓝 (p t l)) := fun t ht l => by
    have hmem : t ∈ Icc (0 : ℝ) ((Nat.floor t : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hp_eq_lim (Nat.floor t) t hmem l]
    exact hdiag_pt (Nat.floor t) ⟨t, hmem⟩ l
  have hp0 : p 0 = p₀ := funext fun l =>
    tendsto_nhds_unique (hp_pt 0 le_rfl l) (by simp only [hu0]; exact tendsto_const_nhds)
  have hp_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |p t l - p s l| ≤ B * |t - s| :=
    fun l s hs t ht =>
      le_of_tendsto ((hp_pt t ht l).sub (hp_pt s hs l)).abs
        (Eventually.of_forall fun n => hlip (diag n) l s hs t ht)
  exact ⟨diag, p, hdiag_mono, hp0, hp_lip, hp_unif⟩

end Cslib.GameTheory
