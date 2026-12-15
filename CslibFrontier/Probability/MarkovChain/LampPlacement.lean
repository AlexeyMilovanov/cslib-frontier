/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.PortObstruction
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Geometry.EdgeMinimax
import CslibFrontier.Probability.MarkovChain.CodedEntropy
import CslibFrontier.Probability.MarkovChain.EdgeLaw
import CslibFrontier.Probability.MarkovChain.PaddedWalk
import CslibFrontier.Probability.MarkovChain.PairEntropyComparison
import CslibFrontier.Probability.MarkovChain.PairLaw
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Placing the lamps

If all placements respecting the edge costs have small demand, minimax supplies a
symmetric edge law controlling the demand of every placement. Applying the entropy
comparison to the padded pair laws gives a contradiction for many reference states.

## Main results

* `exists_placement_edgeLaw` turns a bound under edge constraints into a comparison
  valid for all placements. Both the labelled and unlabelled arguments use this step.
* `exists_lampPlacement` gives the placement under a per-state Kraft bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real

namespace Cslib.Probability.MarkovChain.Lamp

open Cslib.Probability.PMF Cslib.Probability.MarkovChain.Padded

/-- An upper bound on mean squared distance under edge constraints gives a symmetric
pair law on adjacent vertices. The same upper bound, divided by its mean cost, controls
the demand in terms of the edge energy of every placement, even unconstrained ones. -/
theorem exists_placement_edgeLaw {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (hscale : ∀ i (c : ℝ), 0 < c → ∃ j, ∃ e : X i → X j, ∀ a b, dist (e a) (e b) = c * dist a b)
    (hprod : ∀ i j, ∃ k, ∃ e : X i × X j → X k,
      ∀ p q, dist (e p) (e q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)
    {W : Type*} [Fintype W] (ν : PMF (W × W)) {Adj : W → W → Prop}
    (hne : ∃ u v, Adj u v) (hsymm : ∀ u v, Adj u v → Adj v u)
    (c : W → W → ℝ) (hcs : ∀ u v, Adj u v → c u v = c v u) {S B : ℝ}
    (hc : ∀ u v, Adj u v → 1 ≤ c u v ∧ c u v ≤ S)
    (hb : ∀ i (z : W → X i), (∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ c u v) →
      ∑ p, (ν p).toReal * dist (z p.1) (z p.2) ^ 2 ≤ B) :
    ∃ α : PMF (W × W), (∀ x y, α (x, y) = α (y, x)) ∧
      (∀ x y, α (x, y) ≠ 0 → Adj x y) ∧
      let E := ∑ p, (α p).toReal * c p.1 p.2
      1 ≤ E ∧ E ≤ S ∧ ∀ i (z : W → X i),
        ∑ p, (ν p).toReal * dist (z p.1) (z p.2) ^ 2 ≤
          B / E * ∑ p, (α p).toReal * dist (z p.1) (z p.2) ^ 2 := by
  classical
  let A := {p : W × W // Adj p.1 p.2}
  obtain ⟨u, v, huv⟩ := hne
  let : Nonempty A := ⟨⟨(u, v), huv⟩⟩
  let src (e : A) := e.val.1
  let dst (e : A) := e.val.2
  let D : (W → W → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun t => ∑ p, (ν p).toReal * t p.1 p.2
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum, mul_left_comm] }
  have hpos (e : A) : 0 < c (src e) (dst e) := zero_lt_one.trans_le (hc _ _ e.property).1
  obtain ⟨w, hw, hw1, hcomp⟩ := Geometry.exists_placement_weights hscale hprod src dst
    (fun e => c (src e) (dst e)) hpos D (B := B)
    (fun i z hz => hb i z fun x y h => hz ⟨(x, y), h⟩)
  obtain ⟨α, hsym, hsupp, _, hcost, hmean⟩ := exists_symmetric_edgeLaw src dst c hpos
    (fun e => (hcs _ _ e.property).symm) w hw hw1
  obtain ⟨h1, hS⟩ := hcost 1 S fun e => hc _ _ e.property
  refine ⟨α, hsym, ?_, h1, hS, ?_⟩
  · intro x y hxy
    obtain ⟨e, _, he | he⟩ := (hsupp (x, y)).mp hxy
    · exact (Prod.mk.inj he).1 ▸ (Prod.mk.inj he).2 ▸ (show Adj (src e) (dst e) from e.property)
    · exact (Prod.mk.inj he).1 ▸ (Prod.mk.inj he).2 ▸
        (show Adj (dst e) (src e) from hsymm _ _ e.property)
  · intro i z
    have h := hcomp i z
    rw [hmean (fun x y => dist (z x) (z y) ^ 2) (fun _ => by rw [dist_comm])] at h
    exact h.trans_eq (by ring)

private theorem padded_comparison {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCAT0Space (X i)] (hno : ¬RotationMap.HasPorts X)
    {W : Type} [Fintype W] (α ν : PMF (W × W))
    (hα : ∀ x y, α (x, y) = α (y, x)) (hν : ∀ x y, ν (x, y) = ν (y, x))
    {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ i (z : W → X i), ∑ p, (ν p).toReal * dist (z p.1) (z p.2) ^ 2 ≤
      β * ∑ p, (α p).toReal * dist (z p.1) (z p.2) ^ 2) :
    conditionalEntropy ν / 2 ≤ 3 * 10 ^ 13 * β * (1 + (conditionalEntropy α / 2 + 1)) := by
  have hstat : (pad α ν).map Prod.snd = (pad α ν).map Prod.fst := by
    rw [← bind_conditionalSnd_of_symm _ (pad_symm α ν hα), ← map_snd_bind_pair,
      bind_conditionalSnd]
  refine (conditionalEntropy_pad_ge ν α).trans
    ((conditionalEntropy_le_of_pair_comparison hno (pad α ν) (pad ν α) hstat
      (pad_symm ν α hν) (map_fst_pad_comm ν α) hβ ?_).trans ?_)
  · intro i z
    have he := fun μ => sum_pad_mul μ (ν) (fun u v => dist (z u) (z v) ^ 2) (by simp)
    rw [he, sum_pad_mul ν α (fun u v => dist (z u) (z v) ^ 2) (by simp), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcomp i z) (by norm_num)
  · gcongr
    exact conditionalEntropy_pad_le α ν

/-- Under the per-state Kraft bound an injective family of reference states can be
spread apart while respecting every squared edge cost. A single edge suffices, since a
hypothetical failure of the placement bound supplies the bound required by minimax. -/
theorem exists_lampPlacement {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCAT0Space (X i)] (hno : ¬RotationMap.HasPorts X)
    (hscale : ∀ i (c : ℝ), 0 < c → ∃ j, ∃ e : X i → X j, ∀ a b, dist (e a) (e b) = c * dist a b)
    (hprod : ∀ i j, ∃ k, ∃ e : X i × X j → X k,
      ∀ p q, dist (e p) (e q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)
    {W G : Type} [Fintype W] [Fintype G] (ref : G → W)
    (href : Function.Injective ref) (Adj : W → W → Prop) [DecidableRel Adj] (c : W → W → ℝ)
    {S : ℝ} (hsymm : ∀ u v, Adj u v → Adj v u) (hcs : ∀ u v, Adj u v → c u v = c v u)
    (hne : ∃ u v, Adj u v)
    (hc : ∀ u v, Adj u v → 1 ≤ c u v ∧ c u v ≤ S)
    (hkraft : ∀ u, ∑ v, (if Adj u v then (2 : ℝ) ^ (-c u v) else 0) ≤ 1)
    (hN : 72 * 10 ^ 13 * S ≤ logb 2 (Fintype.card G)) :
    ∃ (k : ι) (z : W → X k), (∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ c u v) ∧
      logb 2 (Fintype.card G) / (72 * 10 ^ 13) * (Fintype.card G : ℝ) ^ 2 ≤
        ∑ g, ∑ g', dist (z (ref g)) (z (ref g')) ^ 2 := by
  classical
  let L := logb 2 (Fintype.card G : ℝ)
  let B := L / (72 * 10 ^ 13)
  obtain ⟨a, b, hab⟩ := hne
  have hS := (hc a b hab).1.trans (hc a b hab).2
  have hB : S ≤ B := by unfold B L; rw [le_div_iff₀ (by norm_num)]; linarith
  have hG : Nonempty G := by
    by_contra! h
    simp [Fintype.card_eq_zero] at hN
    linarith
  let ρ := (PMF.uniformOfFintype G).map ref
  let ν := ρ.bind fun x => ρ.map (x, ·)
  have hν (x y : W) : ν (x, y) = ν (y, x) := by
    simp only [ν, bind_map_prodMk_apply ρ (fun _ => ρ), mul_comm]
  have hL : conditionalEntropy ν = L := by
    rw [conditionalEntropy, map_fst_bind_pair ρ (fun _ => ρ), entropy_prod, add_sub_cancel_left,
      entropy_map_of_injective _ href, entropy_uniform]
  by_contra! h
  have hb (i) (z : W → X i) (hz : ∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ c u v) :
      ∑ p, (ν p).toReal * dist (z p.1) (z p.2) ^ 2 ≤ B := by
    simp only [ν, ρ, sum_bind_mul, sum_map_mul, sum_uniformOfFintype_toReal_mul_eq_div,
      ← sum_div, div_div, ← sq]
    exact (div_le_iff₀ (by positivity)).mpr (h i z hz).le
  obtain ⟨α, hα, hsupp, h1, h2, hcomp⟩ := exists_placement_edgeLaw hscale hprod ν
    ⟨a, b, hab⟩ hsymm c hcs hc hb
  let E := ∑ p, (α p).toReal * c p.1 p.2
  have hE : 0 < E := zero_lt_one.trans_le h1
  have hβ : 1 ≤ B / E := (one_le_div hE).mpr (h2.trans hB)
  have hcost : conditionalEntropy α ≤ E := by
    apply conditionalEntropy_le_of_kraft
    intro u
    refine (sum_le_sum fun v _ => ?_).trans (hkraft u)
    by_cases hzero : α (u, v) = 0
    · simp only [hzero, ↓reduceIte]
      split <;> positivity
    · simp [hzero, hsupp _ _ hzero]
  have hp := padded_comparison hno α ν hα hν hβ hcomp
  rw [hL] at hp
  have hsmall : 1 + (conditionalEntropy α / 2 + 1) ≤ 3 * E := by
    change 1 ≤ E at h1
    linarith
  have hl : L / 2 ≤ 9 * 10 ^ 13 * B := calc
    _ ≤ 3 * 10 ^ 13 * (B / E) * (1 + (conditionalEntropy α / 2 + 1)) := hp
    _ ≤ 3 * 10 ^ 13 * (B / E) * (3 * E) := by gcongr
    _ = _ := by field_simp; ring
  unfold B at hl hB
  linarith

end Cslib.Probability.MarkovChain.Lamp
