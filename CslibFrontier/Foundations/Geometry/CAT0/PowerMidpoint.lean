/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.MidpointFlatness
import CslibFrontier.Foundations.Geometry.CAT0.GridExtract

/-!
# Power-realizable extension by a midpoint

In Lemma 6.4 of [OpenAI2026HamiltonianPermanent], the linked distances of flat grids impose
closed constraints on the one-coordinate profiles and on the diagonal cross terms. These
constraints survive Ramsey extraction and eliminate the Euclidean cross kernel.

## Main results

* `PowerRealizable.exists_midpoint_extension` extends the table by a midpoint.
* `PowerRealizable.exists_realized_midpoint` realizes the midpoint constraints.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 6.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0.HadamardClass

private theorem updated_linked {B : Type*} {a b : B} {s : ℕ} {w v : Fin s → Option B}
    (h : ∀ k, MidpointLinked a b (w k) (v k)) (i : Fin s) {x y : Option B}
    (hxy : MidpointLinked a b x y) :
    ∀ k, MidpointLinked a b (Function.update w i x k) (Function.update v i y k) := by
  intro k
  by_cases hk : k = i
  · simpa [hk] using hxy
  · simpa [Function.update_of_ne hk] using h k

/-- **Midpoint extension** (Lemma 6.4 of [OpenAI2026HamiltonianPermanent]). A finite
power-realizable table retains all old distances and gains a label with prescribed half lengths. -/
theorem PowerRealizable.exists_midpoint_extension {A : Type*} [Finite A] {M : HadamardClass}
    {d : A → A → ℝ} (h : M.PowerRealizable d) (a b : A) :
    ∃ d' : Option A → Option A → ℝ, M.PowerRealizable d' ∧
      ∀ x y, MidpointLinked a b x y → d' x y = midpointLinkLength d a b x y := by
  classical
  let := Fintype.ofFinite A
  let L := midpointLinkLength d a b
  obtain ⟨Z, _, f₀, _, hf₀⟩ := h.allowed
  have hself : L (some a) (some a) = 0 := (hf₀ a a).symm.trans (dist_self _)
  have hL0 (x y) : 0 ≤ L x y := by
    cases x <;> cases y <;> simp [L, midpointLinkLength, h.nonneg, div_nonneg]
  obtain ⟨R, hR⟩ := (Set.finite_range (Function.uncurry L)).bddAbove
  have hbound (x y) : L x y ≤ R := hR ⟨(x, y), rfl⟩
  let K : Set (Option A → Option A → ℝ) := {p | ∀ x y, (0 ≤ p x y ∧ p x y ≤ 2 * R) ∧
    (MidpointLinked a b x y → p x y = L x y)}
  let B : Set (Option A × Option A → Option A × Option A → ℝ) :=
    {k | ∀ x, k (x, some a) (x, some a) = 0}
  have hK : IsClosed K := by
    simp only [K, Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    have ev : Continuous (fun p : Option A → Option A → ℝ => p x y) :=
      (continuous_apply y).comp (continuous_apply x)
    exact ((isClosed_le continuous_const ev).inter (isClosed_le ev continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_eq ev continuous_const)
  have hKc : IsCompact K :=
    (isCompact_Icc (a := 0) (b := fun _ _ => 2 * R)).of_isClosed_subset hK fun _ hp =>
      ⟨fun x y => (hp x y).1.1, fun x y => (hp x y).1.2⟩
  have hB : IsClosed B := by
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (x, some a)).comp
        (continuous_apply (x, some a))) continuous_const
  have anchor (x : Option A) : MidpointLinked a b x (some a) := by
    cases x <;> simp [MidpointLinked]
  have supply (δ : ℝ) (hδ : 0 < δ) (N : ℕ) : ∃ Gd : GridExtract.GoodGrid.{0, _} M (Option A) K δ N,
      ∀ i ∈ Gd.G, ∀ j ∈ Gd.G, i ≠ j → Gd.bc i j ∈ B := by
    obtain ⟨Y, _, g, hY, hflat, hpow⟩ := h.exists_flat_linked_grid a b N
    let := M.cat0 Y hY
    let o : Fin N → Option A := fun _ => some a
    have hp (w v : Fin N → Option A) (hwv : ∀ k, MidpointLinked a b (w k) (v k)) :
        dist (g w) (g v) ^ 2 = ∑ k, L (w k) (v k) ^ 2 := by
      rw [hpow w v hwv, powTable, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have refl (k : Fin N) := MidpointLinked.refl (a := a) (b := b) (o k)
    have one (i : Fin N) (x y : Option A) (hxy : MidpointLinked a b x y) :
        dist (g (Function.update o i x)) (g (Function.update o i y)) = L x y := by
      apply (sq_eq_sq₀ dist_nonneg (hL0 x y)).mp
      rw [hp _ _ (updated_linked refl i hxy), sum_eq_single_of_mem i (mem_univ i)]
      · simp
      · intro k _ hki
        simp [Function.update_of_ne hki, o, hself]
    let Gd : GridExtract.GoodGrid.{0, _} M (Option A) K δ N := {
      ι := Fin N, Y := Y, mem := hY,
      g := g, o := o, G := univ, card_le := by simp
      flat := fun J S _ _ hJS u v w y => (hflat J S hJS u v w y).le.trans hδ.le
      one := by
        intro i _ w x y
        have same : dist (g (Function.update w i x)) (g (Function.update w i y)) =
            dist (g (Function.update o i x)) (g (Function.update o i y)) := by
          apply FlatTable.dist_eq_of_agree hflat <;> intro k hk <;>
            simp only [Function.update_apply] at hk ⊢ <;> grind
        exact (congrArg (· ^ 2) same).le.trans (le_add_of_nonneg_right hδ.le)
      prof := by
        intro i _ x y
        refine ⟨⟨dist_nonneg, ?_⟩, one i x y⟩
        have ht := dist_triangle (g (Function.update o i x)) (g (Function.update o i (some a)))
          (g (Function.update o i y))
        rw [one _ _ _ (anchor x), one _ _ _ (anchor y).symm] at ht
        linarith [hbound x (some a), hbound (some a) y] }
    refine ⟨Gd, fun i _ j _ hij x => ?_⟩
    simp only [GridExtract.GoodGrid.bc, GridExtract.GoodGrid.pr, Gd]
    rw [one i _ _ (anchor x), one j _ _ (anchor x),
      hp _ _ (updated_linked (updated_linked refl i (anchor x)) j (anchor x))]
    rw [← sum_subset (subset_univ {i, j})]
    · simp [hij, Function.update_of_ne]
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [Function.update_of_ne hk.1, Function.update_of_ne hk.2, o, hself]
  obtain ⟨p, hp, kernel, hk, hreal, hodd, -⟩ :=
    GridExtract.exists_realizedIn_with_kernel hKc hB supply
  refine exists_powerRealizable_midpoint_of_homogeneousGrid a b hreal hodd ?_
    (fun x => (hk x).le)
  intro x y hxy
  exact (Real.sqrt_sq (hp x y).1.1).trans ((hp x y).2 hxy)

/-- The extra label in the extension can be realized as the actual CAT(0) midpoint, while the
distance table of the enlarged tuple is still power-realizable. -/
theorem PowerRealizable.exists_realized_midpoint {A : Type*} [Finite A] {M : HadamardClass}
    {d : A → A → ℝ} (h : M.PowerRealizable d) (a b : A) :
    ∃ (Y : Type) (_ : MetricSpace Y) (f : Option A → Y) (hY : M.Mem Y),
      letI := M.cat0 Y hY
      (∀ x y, dist (f (some x)) (f (some y)) = d x y) ∧ f none = mid (f (some a)) (f (some b)) ∧
        M.PowerRealizable (fun x y => dist (f x) (f y)) := by
  obtain ⟨e, hpow, hl⟩ := h.exists_midpoint_extension a b
  obtain ⟨Y, _, f, hY, hf⟩ := hpow.allowed
  let := M.cat0 Y hY
  refine ⟨Y, _, f, hY, fun _ _ => (hf _ _).trans (hl _ _ trivial), eq_mid_of_dist ?_ ?_, ?_⟩
  · rw [hf, hf, hl (some a) none (Or.inl rfl), hl (some a) (some b) trivial]
    rfl
  · rw [hf, hf, hl none (some b) (Or.inr rfl), hl (some a) (some b) trivial]
    rfl
  · simpa only [hf] using hpow

end Cslib.CAT0.HadamardClass
