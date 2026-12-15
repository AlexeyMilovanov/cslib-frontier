/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.PortObstruction
import CslibFrontier.Probability.MarkovChain.LampPlacement
public import CslibFrontier.Probability.MarkovChain.PaddedWalk
public import CslibFrontier.Probability.MarkovChain.PairLaw
import CslibFrontier.Probability.MarkovChain.ObservableEntropy
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Placing lamps under an entropy-rate bound on labels

An entropy-rate bound on the observed labels suffices for the placement argument of
[OpenAI2026HamiltonianPermanent, Lemma 7.3]. This version applies to the lamp graph in
the proof of Lemma 7.2, where the code amortizes the cost of cheap moves over a path.

Independently chosen reference states have distinct labels whenever they differ. The
conditional entropy of the second label given the first state is therefore the full
reference entropy. Padding retains at least half of it. A hypothetical failure of
placement supplies a symmetric edge law whose padded walk has the same initial
distribution and controls the demand energy. The observable entropy bound applied
to these two walks contradicts the retained reference entropy.

## Main definitions

* `referencePairs` gives the law of two independently sampled reference states.

## Main results

* `exists_lampPlacement_of_rate` bounds the separation attained by placements that
  respect every edge cost.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real

namespace Cslib.Probability.MarkovChain.Lamp

open Cslib.Probability.PMF Cslib.Probability.MarkovChain.Padded

/-- The demand pair consists of two independent uniform reference states. -/
@[expose] noncomputable def referencePairs {G W : Type*} [Fintype G] [Nonempty G]
    (ref : G → W) : PMF (W × W) :=
  let ρ := (PMF.uniformOfFintype G).map ref
  ρ.bind fun x => ρ.map (x, ·)

private theorem reference_entropy {G W Lab : Type*} [Fintype G] [Nonempty G] [Finite W]
    [Finite Lab] (ref : G → W) (lab : W → Lab) (hlab : Function.Injective (lab ∘ ref)) :
    conditionalEntropy ((referencePairs ref).map (fun p => (p.1, lab p.2))) =
      logb 2 (Fintype.card G) := by
  let ρ := (PMF.uniformOfFintype G).map ref
  have he : (referencePairs ref).map (fun p => (p.1, lab p.2)) =
      ρ.bind fun x => (ρ.map lab).map (x, ·) := by
    simp only [referencePairs, ρ, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [he, conditionalEntropy, map_fst_bind_pair ρ (fun _ => ρ.map lab), entropy_prod,
    add_sub_cancel_left, show ρ.map lab = _ from PMF.map_comp _ _ _,
    entropy_map_of_injective _ hlab, entropy_uniform]

private theorem padded_label_bound {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCAT0Space (X i)] (hno : ¬RotationMap.HasPorts X)
    {W Lab : Type} [Fintype W] [Finite Lab] (α ν : PMF (W × W))
    (hα : ∀ x y, α (x, y) = α (y, x)) (hν : ∀ x y, ν (x, y) = ν (y, x))
    {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ i (z : W → X i), ∑ p, (ν p).toReal * dist (z p.1) (z p.2) ^ 2 ≤
      β * ∑ p, (α p).toReal * dist (z p.1) (z p.2) ^ 2)
    (lab : W → Lab) {a M₀ : ℝ}
    (hrate : ∀ m, blockEntropy ((pad α ν).map Prod.fst) (conditionalSnd (pad α ν)) lab m ≤
      a * m + M₀) :
    conditionalEntropy (ν.map (fun p => (p.1, lab p.2))) / 2 ≤ 3 * 10 ^ 13 * β * (1 + a) := by
  let ρ := (pad α ν).map Prod.fst
  have hm : (pad ν α).map Prod.fst = ρ := map_fst_pad_comm ν α
  have hstep : labelStep ρ (conditionalSnd (pad ν α)) lab =
      (pad ν α).map (fun p => (p.1, lab p.2)) := by
    rw [← hm, labelStep]
    conv_rhs => rw [← bind_conditionalSnd (pad ν α)]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have mass (μ : PMF (W × W)) (hμ : μ.map Prod.fst = ρ) (x y) :
      (ρ x).toReal * (conditionalSnd μ x y).toReal = (μ (x, y)).toReal := by
    rw [← hμ, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  refine (conditionalEntropy_map_pad_ge ν α (fun p => (p.1, lab p.2))).trans ?_
  rw [← hstep]
  refine conditionalEntropy_le_of_reversible_of_blockEntropy_le hno ρ _ _
    (bind_conditionalSnd_of_symm _ (pad_symm α ν hα)) ?_ hβ ?_ lab hrate
  · intro x y
    rw [mass _ hm, mass _ hm, pad_symm ν α hν]
  · intro i g
    simp only [mass _ hm, mass (pad α ν) rfl]
    have h := fun μ γ => sum_pad_mul μ γ (fun x y => dist (g x) (g y) ^ 2) (by simp)
    have key := div_le_div_of_nonneg_right (hcomp i g) (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_div_assoc, ← h α ν, ← h ν α] at key
    simpa only [Fintype.sum_prod_type] using key

/-- **Placing the lamps** [OpenAI2026HamiltonianPermanent, Lemma 7.3], with a label
entropy-rate bound. For more than one reference state a single edge suffices. The size
hypothesis uses the same factor as the separation bound. -/
theorem exists_lampPlacement_of_rate {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCAT0Space (X i)] [∀ i, Nonempty (X i)] (hno : ¬RotationMap.HasPorts X)
    (hscale : ∀ i (c : ℝ), 0 < c → ∃ j, ∃ e : X i → X j, ∀ a b, dist (e a) (e b) = c * dist a b)
    (hprod : ∀ i j, ∃ k, ∃ e : X i × X j → X k,
      ∀ p q, dist (e p) (e q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)
    {W Lab : Type} {G : Type*} [Fintype W] [Fintype G] [Nonempty G] [Finite Lab] (ref : G → W)
    (Adj : W → W → Prop) (c : W → W → ℝ)
    {S : ℝ} (hsymm : ∀ u v, Adj u v → Adj v u) (hcs : ∀ u v, Adj u v → c u v = c v u)
    (hedge : 1 < Fintype.card G → ∃ a b, Adj a b)
    (hc : ∀ u v, Adj u v → 1 ≤ c u v ∧ c u v ≤ S)
    (lab : W → Lab) (hlab : Function.Injective (lab ∘ ref)) {C₀ M₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrate : ∀ (α : PMF (W × W)), (∀ u v, α (u, v) = α (v, u)) →
      (∀ u v, α (u, v) ≠ 0 → Adj u v) → ∀ m : ℕ,
        blockEntropy ((pad α (referencePairs ref)).map Prod.fst)
          (conditionalSnd (pad α (referencePairs ref))) lab m ≤
          C₀ * (1 + ∑ p, (α p).toReal * c p.1 p.2) * m + M₀)
    (hN : 16 * 10 ^ 13 * (1 + 2 * C₀) * S ≤ logb 2 (Fintype.card G)) :
    ∃ (k : ι) (z : W → X k), (∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ c u v) ∧
      logb 2 (Fintype.card G) / (16 * 10 ^ 13 * (1 + 2 * C₀)) * (Fintype.card G : ℝ) ^ 2 ≤
        ∑ g, ∑ g', dist (z (ref g)) (z (ref g')) ^ 2 := by
  classical
  set L := logb 2 (Fintype.card G : ℝ)
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀⟩ := ‹∀ i, Nonempty (X i)› k₀
  -- Without information there is nothing to place.
  rcases le_or_gt L 0 with hL | hL
  · refine ⟨k₀, fun _ => x₀, fun u v h => by simp; linarith [(hc u v h).1], ?_⟩
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hL
      (mul_nonneg (by norm_num) (by linarith)))
      (sq_nonneg _)
  -- A nontrivial reference set supplies an edge.
  have hcard : 1 < Fintype.card G := by
    by_contra h
    have : Fintype.card G = 1 := by
      have := Fintype.card_pos (α := G)
      omega
    simp [L, this] at hL
  let B := L / (16 * 10 ^ 13 * (1 + 2 * C₀))
  have hB : S ≤ B := by
    unfold B L
    rwa [le_div_iff₀ (by positivity), mul_comm S]
  by_contra! h
  have hb (i) (z : W → X i) (hz : ∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ c u v) :
      ∑ p, (referencePairs ref p).toReal * dist (z p.1) (z p.2) ^ 2 ≤ B := by
    simp only [referencePairs, sum_bind_mul, sum_map_mul, sum_uniformOfFintype_toReal_mul_eq_div,
      ← sum_div, div_div, ← sq]
    exact (div_le_iff₀ (by positivity)).mpr (h i z hz).le
  obtain ⟨α, hα, hsupp, h1, h2, hcomp⟩ := exists_placement_edgeLaw hscale hprod
    (referencePairs ref) (hedge hcard) hsymm c hcs hc hb
  let E := ∑ p, (α p).toReal * c p.1 p.2
  have hE : 0 < E := zero_lt_one.trans_le h1
  have hβ : 1 ≤ B / E := (one_le_div hE).mpr (h2.trans hB)
  have hν (x y : W) : referencePairs ref (x, y) = referencePairs ref (y, x) := by
    let ρ := (PMF.uniformOfFintype G).map ref
    unfold referencePairs
    rw [bind_map_prodMk_apply ρ (fun _ => ρ), bind_map_prodMk_apply ρ (fun _ => ρ)]
    exact mul_comm _ _
  have hp := padded_label_bound hno α (referencePairs ref) hα hν hβ hcomp lab (hrate α hα hsupp)
  rw [reference_entropy ref lab hlab] at hp
  have hsmall : 1 + C₀ * (1 + E) ≤ (1 + 2 * C₀) * E := by
    change 1 ≤ E at h1
    nlinarith
  have hl : L / 2 ≤ 3 * 10 ^ 13 * L / (16 * 10 ^ 13) := calc
    _ ≤ 3 * 10 ^ 13 * (B / E) * (1 + C₀ * (1 + E)) := hp
    _ ≤ 3 * 10 ^ 13 * (B / E) * ((1 + 2 * C₀) * E) := by gcongr
    _ = _ := by unfold B; field_simp
  linarith

end Cslib.Probability.MarkovChain.Lamp
