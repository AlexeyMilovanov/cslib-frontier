/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.LacunaryLittlewoodOfford
import Mathlib.Algebra.BigOperators.Intervals -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical index estimates for halfspaces

For weights `w₀, w₁, …` with tail masses `σ_i² = ∑_{i ≤ j < n} w_j²`, the `τ`-critical index
`critIdx τ w n` is the first `i` with `w_i² ≤ τ² σ_i²` (or `n`) [Servedio2007],
[DiakonikolasGopalanJaiswalServedioViola2010].

* Before the critical index the tail mass decays geometrically (`tail_le_geom`,
  `tail_small_of_le_critIdx`), and head weights `m` apart are `2`-lacunary
  (`two_mul_abs_le_of_heads`).
* If the weights are non-increasing in absolute value, all weights from the critical index on are
  small (`regular_of_critIdx_lt`).
* If the critical index is at least `K`, the sum of the first `K` weighted bits rarely hits a short
  window (`card_head_window_le`), by the lacunary Littlewood–Offord bound
  `card_filter_sum_bool_le_of_twoLacunary`.

These are steps towards the regularity lemma for halfspaces, not the lemma itself.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.tail`: the tail mass
  `σ_i² = ∑_{i ≤ j < n} w_j²`.
* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.critIdx`: the `τ`-critical index.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.tail_le_geom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.tail_small_of_le_critIdx`: geometric decay
  of the tail mass before the critical index.
* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.regular_of_critIdx_lt`: from the critical
  index on every weight is small against the tail mass.
* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.two_mul_abs_le_of_heads`,
  `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.card_head_window_le`: lacunarity of the
  head weights and the resulting window bound for the head sum.

## References

* [R. A. Servedio, *Every linear threshold function has a low-weight approximator*][Servedio2007]
* [I. Diakonikolas, P. Gopalan, R. Jaiswal, R. A. Servedio, E. Viola,
  *Bounded independence fools halfspaces*][DiakonikolasGopalanJaiswalServedioViola2010]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Regularity

open Finset

/-- Tail mass `σ_i² = ∑_{i ≤ j < n} w_j²`. -/
@[expose] noncomputable def tail (w : ℕ → ℝ) (n i : ℕ) : ℝ := ∑ j ∈ Ico i n, w j ^ 2

lemma tail_nonneg (w : ℕ → ℝ) (n i : ℕ) : 0 ≤ tail w n i :=
  by unfold tail; positivity

lemma tail_succ (w : ℕ → ℝ) {n i : ℕ} (h : i < n) :
    tail w n i = w i ^ 2 + tail w n (i + 1) := by
  unfold tail
  rw [sum_eq_sum_Ico_succ_bot h]

lemma sq_le_tail {w : ℕ → ℝ} {n j : ℕ} (hj : j < n) : w j ^ 2 ≤ tail w n j := by
  rw [tail_succ w hj]; linarith [tail_nonneg w n (j + 1)]

/-- **Geometric decay of the tail mass from index `i`.** If every index `l ∈ [i, i + d)` is a head
index (`τ² σ_l² ≤ w_l²`), then `σ_{i+d}² ≤ (1 - τ²)^d σ_i²`. For `τ² > 1` a head index has zero tail
mass, so both sides vanish once `d > 0`. -/
theorem tail_shift_geom {τ : ℝ} {w : ℕ → ℝ} {n : ℕ} (i : ℕ) :
    ∀ d, i + d ≤ n → (∀ l, i ≤ l → l < i + d → τ ^ 2 * tail w n l ≤ w l ^ 2) →
      tail w n (i + d) ≤ (1 - τ ^ 2) ^ d * tail w n i := by
  intro d
  induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro hd hhead
    have hd' : i + d < n := by omega
    have h1 := tail_succ w hd'
    have h2 := hhead (i + d) (by omega) (by omega)
    rcases le_or_gt (τ ^ 2) 1 with hτ | hτ
    · have ih' := ih (by omega) (fun l hl hl' => hhead l hl (by omega))
      calc tail w n (i + (d + 1)) = tail w n (i + d) - w (i + d) ^ 2 := by
            rw [show i + (d + 1) = i + d + 1 by omega]; linarith
        _ ≤ (1 - τ ^ 2) * tail w n (i + d) := by nlinarith
        _ ≤ (1 - τ ^ 2) * ((1 - τ ^ 2) ^ d * tail w n i) :=
            mul_le_mul_of_nonneg_left ih' (by linarith)
        _ = (1 - τ ^ 2) ^ (d + 1) * tail w n i := by ring
    · have hz : ∀ l < n, τ ^ 2 * tail w n l ≤ w l ^ 2 → tail w n l = 0 := fun l hl h => by
        nlinarith [sq_le_tail (w := w) hl, tail_nonneg w n l]
      rw [hz i (by omega) (hhead i le_rfl (by omega)), mul_zero, ← add_assoc]
      linarith [hz _ hd' h2, sq_nonneg (w (i + d))]

/-- **Geometric decay of the tail mass.** If every index `i < k` is a head index
(`τ² σ_i² ≤ w_i²`), then `σ_k² ≤ (1 - τ²)^k σ_0²`. -/
theorem tail_le_geom (τ : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    ∀ k, k ≤ n → (∀ i < k, τ ^ 2 * tail w n i ≤ w i ^ 2) →
      tail w n k ≤ (1 - τ ^ 2) ^ k * tail w n 0 := fun k hk hhead => by
  simpa using tail_shift_geom 0 k (by simpa using hk) fun l _ hl => hhead l (by simpa using hl)

/-- **The tail is regular.** If the weights from `k` on are non-increasing in absolute value and
`k` is not a head index (`w_k² ≤ τ² σ_k²`), then every later weight is small: `w_j² ≤ τ² σ_k²`. -/
theorem tail_regular (τ : ℝ) (w : ℕ → ℝ) {n k : ℕ}
    (hsorted : ∀ j, k ≤ j → j < n → |w j| ≤ |w k|)
    (hnot : w k ^ 2 ≤ τ ^ 2 * tail w n k) :
    ∀ j, k ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n k := by
  intro j hkj hjn
  have h := hsorted j hkj hjn
  have h' : |w j| * |w j| ≤ |w k| * |w k| := mul_self_le_mul_self (abs_nonneg _) h
  nlinarith [sq_abs (w j), sq_abs (w k)]

/-! ## The critical index -/

/-- The `τ`-critical index: the least `i` that is not a head index (`w_i² ≤ τ² σ_i²`), or `n`. -/
@[expose] noncomputable def critIdx (τ : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.find (⟨n, Or.inl le_rfl⟩ : ∃ i, n ≤ i ∨ w i ^ 2 ≤ τ ^ 2 * tail w n i)

variable {τ : ℝ} {w : ℕ → ℝ} {n : ℕ}

lemma critIdx_le : critIdx τ w n ≤ n :=
  Nat.find_min' _ (Or.inl le_rfl)

lemma head_of_lt_critIdx {i : ℕ} (hi : i < critIdx τ w n) :
    τ ^ 2 * tail w n i ≤ w i ^ 2 := by
  unfold critIdx at hi
  have h := Nat.find_min _ hi
  push Not at h
  exact le_of_lt h.2

lemma not_head_critIdx (h : critIdx τ w n < n) :
    w (critIdx τ w n) ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n) := by
  have hs := Nat.find_spec (⟨n, Or.inl le_rfl⟩ : ∃ i, n ≤ i ∨ w i ^ 2 ≤ τ ^ 2 * tail w n i)
  unfold critIdx at h ⊢
  rcases hs with hs | hs
  · omega
  · exact hs

/-- **Small critical index.** From `k*` on every weight is small against the tail mass. -/
theorem regular_of_critIdx_lt (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|) :
    ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n) :=
  fun j hj hjn => tail_regular τ w (fun j hj hjn => hsorted _ j hj hjn)
    (not_head_critIdx (lt_of_le_of_lt hj hjn)) j hj hjn

/-- For `τ² ≥ 1` no index is a strict head index, so the critical index is `0`. -/
private lemma critIdx_eq_zero (hτ : 1 ≤ τ ^ 2) : critIdx τ w n = 0 := by
  rw [critIdx, Nat.find_eq_zero]
  refine n.eq_zero_or_pos.imp (fun h => h.le) fun h => ?_
  nlinarith [sq_le_tail (w := w) h, tail_nonneg w n 0]

/-- **Large critical index.** If `K ≤ k*`, the tail mass from `K` on is at most `exp(-τ² K)` times
the total mass. -/
theorem tail_small_of_le_critIdx {K : ℕ} (hK : K ≤ critIdx τ w n) :
    tail w n K ≤ Real.exp (-(τ ^ 2 * K)) * tail w n 0 := by
  rcases le_total (τ ^ 2) 1 with hτ | hτ
  · have h := tail_le_geom τ w n K (le_trans hK critIdx_le)
      (fun i hi => head_of_lt_critIdx (lt_of_lt_of_le hi hK))
    exact le_trans h (mul_le_mul_of_nonneg_right (Real.one_sub_pow_le_exp hτ (mul_comm _ _).le)
      (tail_nonneg w n 0))
  · obtain rfl : K = 0 := by simpa [critIdx_eq_zero hτ] using hK
    simp

/-! ## Lacunarity of the head weights -/

/-- If all indices in `[i, j)` are head indices and
`(1 - τ²)^(j - i) ≤ τ²/4`, then `2|w_j| ≤ |w_i|`: head weights `m` apart are `2`-lacunary. -/
theorem two_mul_abs_le_of_heads {i j : ℕ} (hij : i < j) (hj : j < n)
    (hhead : ∀ l, i ≤ l → l < j → τ ^ 2 * tail w n l ≤ w l ^ 2)
    (hm : (1 - τ ^ 2) ^ (j - i) ≤ τ ^ 2 / 4) :
    2 * |w j| ≤ |w i| := by
  have hi := hhead i le_rfl hij
  have hgeom := tail_shift_geom i (j - i) (by omega) (fun l hl hl' => hhead l hl (by omega))
  rw [show i + (j - i) = j by omega] at hgeom
  have hsq := sq_le_tail (w := w) hj
  have ht := tail_nonneg w n i
  have hmul : (1 - τ ^ 2) ^ (j - i) * tail w n i ≤ τ ^ 2 / 4 * tail w n i :=
    mul_le_mul_of_nonneg_right hm ht
  have h4 : 4 * w j ^ 2 ≤ w i ^ 2 := by nlinarith
  have h5 : (2 * |w j|) ^ 2 ≤ |w i| ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]; linarith
  by_contra hc
  push Not at hc
  nlinarith [abs_nonneg (w i), abs_nonneg (w j)]

/-! ## Anti-concentration of the head sum (lacunary Littlewood–Offord) -/

open Cslib.Combinatorics.LittlewoodOfford in
/-- If the weights on `S` are `2`-lacunary and all at least `2r` in absolute value, the bit sum lies
in the open window `(θ - r, θ + r)` for at most `2^|ι| / 2^|S|` inputs. -/
private theorem card_window_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (S : Finset ι)
    (θ r : ℝ) (hr : ∀ i ∈ S, 2 * r ≤ |a i|)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|) :
    (#{x : ι → Bool | |∑ i : ι, a i * (x i).toNat - θ| < r} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ #S :=
  card_filter_sum_bool_le_of_twoLacunary a S (fun s => |s - θ| < r) hr hl
    (fun x y hx hy => by
      rw [abs_sub_lt_iff] at hx hy ⊢
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

/-! ## A lacunary subset below the critical index -/

private lemma add_le_of_mod {m i j : ℕ} (hi : i % m = 0) (hj : j % m = 0) (hij : i < j) :
    i + m ≤ j := by
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hj
  have hab : a < b := Nat.lt_of_mul_lt_mul_left hij
  have h := Nat.mul_le_mul_left m hab
  rw [Nat.mul_succ] at h
  exact h

/-- If `K ≤ k*`, the head sum `∑_{i<K} wᵢ xᵢ` (bits `xᵢ ∈ {0,1}`) hits a window `(θ - r, θ + r)`
with `r ≤ t σ_K` for at most `2^K / 2^|S|` heads, where `S = {i < K | m ∣ i, i + M ≤ K}`, provided
`(1 - τ²)^m ≤ τ²/4` and `4 t² (1 - τ²)^M ≤ τ²`. -/
theorem card_head_window_le {K m M : ℕ} (hK : K ≤ critIdx τ w n)
    (hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4) (t r θ : ℝ)
    (hr : r ^ 2 ≤ t ^ 2 * tail w n K) (hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2) :
    (#{x : Fin K → Bool | |∑ i : Fin K, w i * (x i).toNat - θ| < r} : ℝ) ≤
      (2 : ℝ) ^ K / (2 : ℝ) ^ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} := by
  rcases le_total 1 (τ ^ 2) with hτ | hτ
  · obtain rfl : K = 0 := by simpa [critIdx_eq_zero hτ] using hK
    simpa using Finset.card_le_univ {x : Fin 0 → Bool | |∑ i : Fin 0, w i * (x i).toNat - θ| < r}
  have h0 : 0 ≤ 1 - τ ^ 2 := by linarith
  have h1 : 1 - τ ^ 2 ≤ 1 := by nlinarith [sq_nonneg τ]
  have hKn : K ≤ n := le_trans hK critIdx_le
  have key := card_window_le (fun i : Fin K => w i)
    {i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} θ r ?_ ?_
  · simpa using key
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hiK : i.val < K := i.isLt
    have hg := tail_shift_geom (τ := τ) (w := w) (n := n) i.val (K - i.val) (by omega)
      (fun l hl hl' => head_of_lt_critIdx (i := l) (by omega))
    rw [show i.val + (K - i.val) = K by omega] at hg
    have hp : (1 - τ ^ 2) ^ (K - i.val) ≤ (1 - τ ^ 2) ^ M :=
      pow_le_pow_of_le_one h0 h1 (by omega)
    have hti := tail_nonneg w n i.val
    have hhi := head_of_lt_critIdx (τ := τ) (w := w) (n := n) (lt_of_lt_of_le hiK hK)
    have e1 : tail w n K ≤ (1 - τ ^ 2) ^ M * tail w n i.val :=
      le_trans hg (mul_le_mul_of_nonneg_right hp hti)
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have e1' := mul_le_mul_of_nonneg_left e1 ht2
    have e1'' := mul_le_mul_of_nonneg_right hM hti
    have e2 : 4 * r ^ 2 ≤ τ ^ 2 * tail w n i.val := by nlinarith
    have e3 : (2 * r) ^ 2 ≤ |w i.val| ^ 2 := by rw [sq_abs]; nlinarith
    change 2 * r ≤ |w i.val|
    by_contra hc
    push Not at hc
    nlinarith [abs_nonneg (w i.val)]
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    wlog hlt : i.val < j.val generalizing i j
    · exact (this j i hij.symm hj hi hne.symm (by omega)).symm
    have hjK := j.isLt
    have hgap := add_le_of_mod hi.1 hj.1 hlt
    exact Or.inr <| two_mul_abs_le_of_heads (w := w) (n := n) hlt (by omega)
      (fun l hl hl' => head_of_lt_critIdx (i := l) (by omega))
      (le_trans (pow_le_pow_of_le_one h0 h1 (by omega)) hm)

end Cslib.Circuits.Boolean.WeightedThreshold.Regularity

end
