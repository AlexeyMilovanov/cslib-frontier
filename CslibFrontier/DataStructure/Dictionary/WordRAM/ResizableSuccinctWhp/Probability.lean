/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.FeistelQuotient
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpParams
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
public import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Epoch Hash Windows and High-Probability Good-Seed Concentration

Oblivious epoch trajectory windows and high-probability concentration bounds for the resizable
succinct high-probability dynamic dictionary tracked by `#3167` and `#5356`. All definitions and
theorems in this module are **original** adaptations to explicit stored double-tabulation hash
families on oblivious epoch windows, motivated by [Bender, Farach-Colton, J. Kuszmaul, and
W. Kuszmaul, SOSA 2024, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024] and
[Thorup, FOCS 2013][Thorup2013].

Reusing `FeistelQuotient.feistelBucket` alongside `BktSeed`, `FpSeed`, `SeedWhp`, `seedLawWhp`,
`bktHash`, `fpReducedKey`, `fpHash`, and the two-stage concentration bounds from
`CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb`, this module defines the oblivious epoch
trajectory window `EpochWindowSpec` and the good-seed predicates `GoodBktSeed` and
`GoodEpochSeeds`, proving failure probability at most `((1 : ℝ≥0∞) / 2) * (N : ℝ≥0∞)⁻¹ ^ c` when
`whpThreshold c ≤ N` (`toOuterMeasure_not_goodEpochSeeds_le`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochWindowSpec`, `GoodBktSeed`,
  `GoodEpochSeeds`: oblivious epoch trajectory window specification and good-seed predicates on
  `SuccinctWhp.SeedWhp`.

## Main results

* `toOuterMeasure_not_goodEpochSeeds_le`: for every `whpThreshold c ≤ N` and every valid
  `EpochWindowSpec U N`, `seedLawWhp c U N` fails `GoodEpochSeeds` with probability at most
  `((1 : ℝ≥0∞) / 2) * (N : ℝ≥0∞)⁻¹ ^ c`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013]
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset

/-- Deterministic oblivious trajectory window of a large epoch `N`. -/
structure EpochWindowSpec (U N : ℕ) where
  /-- All keys present at epoch creation or touched during the epoch. -/
  allKeys : Finset (Fin U)
  /-- Number of live dictionary snapshots recorded across the epoch. -/
  numSnaps : ℕ
  /-- Live dictionary key sets across the snapshots of the epoch. -/
  snaps : Fin numSnaps → Finset (Fin U)
  /-- Number of sub-epochs in the epoch window. -/
  numSubs : ℕ
  /-- Union of keys ever live during each sub-epoch. -/
  subUnions : Fin numSubs → Finset (Fin U)
  /-- Batch of keys updated during each sub-epoch. -/
  subBatches : Fin numSubs → Finset (Fin U)
  /-- At most `8 * N` distinct keys appear across the epoch window. -/
  card_allKeys_le : #allKeys ≤ 8 * N
  /-- At most `4 * N + 1` snapshots are recorded across the epoch. -/
  numSnaps_le : numSnaps ≤ 4 * N + 1
  /-- Every snapshot key set is contained in `allKeys`. -/
  snap_sub : ∀ t, snaps t ⊆ allKeys
  /-- Every live snapshot contains at most `N` keys. -/
  card_snap_le : ∀ t, #(snaps t) ≤ N
  /-- At most `4 * N + 1` sub-epochs occur across the epoch. -/
  numSubs_le : numSubs ≤ 4 * N + 1
  /-- Every sub-epoch union key set is contained in `allKeys`. -/
  subUnion_sub : ∀ e, subUnions e ⊆ allKeys
  /-- Every sub-epoch union contains at most `2 * N` keys. -/
  card_subUnion_le : ∀ e, #(subUnions e) ≤ 2 * N
  /-- Every sub-epoch update batch is contained in its sub-epoch union. -/
  subBatch_sub : ∀ e, subBatches e ⊆ subUnions e
  /-- Every sub-epoch update batch has size at most `qEpochWhp N`. -/
  card_subBatch_le : ∀ e, #(subBatches e) ≤ qEpochWhp N

/-- Bucket-seed good event: every live snapshot bucket has at most `capMaxWhp N = 4 * L ^ 12` keys
and every sub-epoch union bucket has at most `2 * capMaxWhp N = 8 * L ^ 12` keys. -/
@[expose] def GoodBktSeed {c U N : ℕ} (win : EpochWindowSpec U N)
    (θ_bkt : BktSeed c U N) : Prop :=
  (∀ t : Fin win.numSnaps, ∀ b < numBucketsWhp N,
    #((win.snaps t).filter fun u =>
      feistelBucket (bWhp N) (bktHash c U N θ_bkt) u.val = b) ≤ capMaxWhp N) ∧
  (∀ e : Fin win.numSubs, ∀ b < numBucketsWhp N,
    #((win.subUnions e).filter fun u =>
      feistelBucket (bWhp N) (bktHash c U N θ_bkt) u.val = b) ≤ 2 * capMaxWhp N)

/-- Joint good-seed predicate `GoodEpochSeeds win seeds`: bucket load balance (`GoodBktSeed`),
Stage-1 injectivity of `fpReducedKey` on `win.allKeys`, collision-free salt existence in every
sub-epoch union bucket, and fewer than `2 * sMaxWhp c N` colliding keys in every sub-epoch update
batch. -/
@[expose] def GoodEpochSeeds {c U N : ℕ} (win : EpochWindowSpec U N)
    (seeds : SeedWhp c U N) : Prop :=
  GoodBktSeed win seeds.bkt ∧
  Set.InjOn (fpReducedKey c U N seeds.fp) (win.allKeys : Set (Fin U)) ∧
  (∀ e : Fin win.numSubs, ∀ b < numBucketsWhp N,
    ∃ s : Fin (sMaxWhp c N), ∀ u ∈ win.subUnions e, ∀ v ∈ win.subUnions e,
      feistelBucket (bWhp N) (bktHash c U N seeds.bkt) u.val = b →
      feistelBucket (bWhp N) (bktHash c U N seeds.bkt) v.val = b → u ≠ v →
        fpHash c U N seeds.fp s u ≠ fpHash c U N seeds.fp s v) ∧
  (∀ e : Fin win.numSubs,
    #((win.subBatches e).filter fun u =>
      ∃ v ∈ (win.subUnions e).filter (fun v' =>
        feistelBucket (bWhp N) (bktHash c U N seeds.bkt) v'.val =
          feistelBucket (bWhp N) (bktHash c U N seeds.bkt) u.val),
        u ≠ v ∧ ∃ s : Fin (sMaxWhp c N),
          fpHash c U N seeds.fp s u = fpHash c U N seeds.fp s v) < 2 * sMaxWhp c N)

attribute [local irreducible] bCharWhp bWhp fpBitsWhp slabScale

private theorem bot_family_bucket_bad_le {c U N m mult : ℕ} (hth : whpThreshold c ≤ N)
    (win : EpochWindowSpec U N) (W_quot : Finset (Fin U))
    (hq_all : ∀ u ∈ win.allKeys, ∃ q ∈ W_quot, q.val = keyQuotient (bWhp N) u.val)
    {α : Fin (2 ^ (w0Whp U - 1))}
    {T₁ : DoubleTabTopSeed (cTabWhp c + 1) (dTabWhp c) (bCharWhp N)}
    (hgood : BitPackedDoubleTabulation.GoodTop U (w0Whp U)
      (rRedWhp c N) (cTabWhp c) (dTabWhp c) (bCharWhp N) (kIndepWhp c N) W_quot α T₁)
    (sets : Fin m → Finset (Fin U)) (hm_le : m ≤ 5 * N) (hm1 : 1 ≤ mult)
    (hsub : ∀ i, sets i ⊆ win.allKeys) (hcard : ∀ i, #(sets i) ≤ mult * N) :
    (PMF.uniformOfFintype (DoubleTabBotSeed (dTabWhp c) (bCharWhp N) (bWhp N))).toOuterMeasure
      {T₂ | ∃ i : Fin m, ∃ b < numBucketsWhp N,
        mult * capMaxWhp N < #((sets i).filter fun u =>
          feistelBucket (bWhp N) (bktHash c U N ⟨α, T₁, T₂⟩) u.val = b)} ≤
      (16 : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹) ^ c := by
  let μ_b := (PMF.uniformOfFintype
    (DoubleTabBotSeed (dTabWhp c) (bCharWhp N) (bWhp N))).toOuterMeasure
  have hsingle : ∀ p : Fin m × Fin (numBucketsWhp N),
      μ_b {T₂ | mult * capMaxWhp N < #((sets p.1).filter fun u =>
        feistelBucket (bWhp N) (bktHash c U N ⟨α, T₁, T₂⟩) u.val = p.2.val)} ≤
      ((2 : ℝ≥0∞) ^ (3 * sMaxWhp c N))⁻¹ := by
    rintro ⟨i, b⟩
    set a := mult * (2 * slabScale N ^ 12)
    have ha_ge : mult * slabScale N ^ 10 ≤ a :=
      Nat.mul_le_mul_left mult ((Nat.pow_le_pow_right (slabScale_pos N) (by decide : 10 ≤ 12)).trans
        (Nat.le_mul_of_pos_left _ two_pos))
    refine (MeasureTheory.measure_mono fun T₂ hT₂ => ?_).trans
      (toOuterMeasure_feistelBucket_dev_bot_le hth W_quot hgood (sets i) hm1 (hcard i)
        (fun u hu => hq_all u (hsub i hu)) b ha_ge)
    simp only [Set.mem_ofPred_eq] at hT₂ ⊢
    have hmu_le : (#(sets i) : ℝ) / (numBucketsWhp N : ℝ) ≤ (a : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
      have hnat : #(sets i) ≤ a * numBucketsWhp N :=
        ((hcard i).trans
          (Nat.mul_le_mul_left mult (n_max_le_two_mul_numBuckets_scale_pow12 N))).trans_eq (by
            dsimp only [a]
            ring)
      exact_mod_cast hnat
    have hgt : ((mult * capMaxWhp N : ℕ) : ℝ) <
        (#((sets i).filter fun u =>
          feistelBucket (bWhp N) (bktHash c U N ⟨α, T₁, T₂⟩) u.val = b.val) : ℝ) := by
      exact_mod_cast hT₂
    have hcap : ((mult * capMaxWhp N : ℕ) : ℝ) = 2 * (a : ℝ) := by
      simp only [a, capMaxWhp]
      push_cast
      ring
    have habs := le_abs_self
      ((#((sets i).filter fun u =>
          feistelBucket (bWhp N) (bktHash c U N ⟨α, T₁, T₂⟩) u.val = b.val) : ℝ) -
        (#(sets i) : ℝ) / (numBucketsWhp N : ℝ))
    linarith only [hgt, hcap, hmu_le, habs]
  refine le_trans (MeasureTheory.measure_mono ?_)
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ _ fun p _ => hsingle p).trans ?_)
  · exact fun _ ⟨i, b, hb, hgt⟩ => Set.mem_iUnion.mpr ⟨(i, ⟨b, hb⟩), hgt⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hM := numBucketsWhp_le ((whpThreshold_pos c).trans_le hth)
    exact mul_inv_two_pow_sMaxWhp_le hth (by nlinarith)

/-- For every `whpThreshold c ≤ N` and every oblivious trajectory window
`win : EpochWindowSpec U N`, a uniform draw from `seedLawWhp c U N` fails `GoodEpochSeeds win`
with probability at most `((1 : ℝ≥0∞) / 2) * (N : ℝ≥0∞)⁻¹ ^ c`. -/
theorem toOuterMeasure_not_goodEpochSeeds_le {c U N : ℕ} (hth : whpThreshold c ≤ N)
    (win : EpochWindowSpec U N) :
    (seedLawWhp c U N).toOuterMeasure {seeds | ¬GoodEpochSeeds win seeds} ≤
      ((1 : ℝ≥0∞) / 2) * ((N : ℝ≥0∞)⁻¹ ^ c) := by
  classical
  have hN_pos : 0 < N := (whpThreshold_pos c).trans_le hth
  set ε := (16 : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹) ^ c with hε
  have hbkt_le : (PMF.uniformOfFintype (BktSeed c U N)).toOuterMeasure
      {θ_bkt | ¬GoodBktSeed win θ_bkt} ≤ (ε + ε) + (ε + ε) := by
    let W_quot : Finset (Fin U) := win.allKeys.image fun u =>
      ⟨keyQuotient (bWhp N) u.val, (Nat.div_le_self u.val _).trans_lt u.isLt⟩
    have hq_all : ∀ u ∈ win.allKeys, ∃ q ∈ W_quot, q.val = keyQuotient (bWhp N) u.val :=
      fun u hu => ⟨_, mem_image_of_mem _ hu, rfl⟩
    refine toOuterMeasure_seed_le_of_goodTop (M_out := bWhp N) (W := W_quot) hth
      (card_image_le.trans win.card_allKeys_le) (fun θ => ¬GoodBktSeed win θ) fun α T₁ hgood => ?_
    refine (MeasureTheory.measure_mono fun T₂ h => ?_).trans <|
      (MeasureTheory.measure_union_le _ _).trans <| add_le_add
        (by
          simpa only [one_mul] using
            bot_family_bucket_bad_le hth win W_quot hq_all hgood (mult := 1) win.snaps
              (by
                have := win.numSnaps_le
                omega)
              le_rfl win.snap_sub (fun t => by simpa only [one_mul] using win.card_snap_le t))
        (bot_family_bucket_bad_le hth win W_quot hq_all hgood (mult := 2) win.subUnions
          (by
            have := win.numSubs_le
            omega)
          (by decide) win.subUnion_sub win.card_subUnion_le)
    rw [Set.mem_ofPred_eq, GoodBktSeed, not_and_or] at h
    rcases h with h1 | h2
    · left
      push Not at h1
      exact h1
    · right
      push Not at h2
      exact h2
  have hfp_le : ∀ θ_bkt : BktSeed c U N, GoodBktSeed win θ_bkt →
      (PMF.uniformOfFintype (FpSeed c U N)).toOuterMeasure
        {θ_fp | ¬GoodEpochSeeds win ⟨θ_bkt, θ_fp⟩} ≤ (ε + ε) + (ε + ε) := by
    intro θ_bkt hbkt
    have hcap8 : ∀ e : Fin win.numSubs, ∀ b : Fin (numBucketsWhp N),
        #((win.subUnions e).filter fun u =>
          feistelBucket (bWhp N) (bktHash c U N θ_bkt) u.val = b.val) ≤
          8 * (slabScale N) ^ 12 := fun e b =>
      (hbkt.2 e b.val b.isLt).trans_eq (by
        unfold capMaxWhp
        ring)
    have hs_le : win.numSubs ≤ 5 * N := by
      have := win.numSubs_le
      omega
    have hM := numBucketsWhp_le hN_pos
    refine toOuterMeasure_seed_le_of_goodTop (M_out := fpBitsWhp N) hth win.card_allKeys_le
      (fun θ_fp => ¬GoodEpochSeeds win ⟨θ_bkt, θ_fp⟩) fun α T₁ hgood => ?_
    refine (MeasureTheory.measure_mono fun T₂ hT₂ => ?_).trans <|
      (MeasureTheory.measure_union_le _ _).trans <| add_le_add
        (by
          refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans <|
            (Finset.sum_le_card_nsmul _ _ _ fun p : Fin win.numSubs × Fin (numBucketsWhp N) =>
              fun _ => toOuterMeasure_not_salt_inj_bucket_bot_le hth (bktHash c U N θ_bkt)
                win.allKeys (win.subUnions p.1) (win.subUnion_sub p.1) p.2 (hcap8 p.1 p.2)
                hgood).trans ?_
          rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          exact mul_inv_two_pow_sMaxWhp_le hth (by nlinarith))
        (by
          refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans <|
            (Finset.sum_le_card_nsmul _ _ _ fun e : Fin win.numSubs => fun _ =>
              toOuterMeasure_salt_coll_count_single_bot_le hth (bktHash c U N θ_bkt)
                win.allKeys (win.subUnions e) (win.subBatches e) (win.subUnion_sub e)
                (win.subBatch_sub e) ((win.card_subBatch_le e).trans (Nat.le_mul_of_pos_left _
                  (by decide))) (hcap8 e) hgood).trans ?_
          rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_inv_two_pow_sMaxWhp_le hth (by nlinarith))
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h
    have hinj : Set.InjOn (fpReducedKey c U N ⟨α, T₁, T₂⟩) (win.allKeys : Set (Fin U)) :=
      fun _ hu₁ _ hu₂ heq => hgood.1 hu₁ hu₂ (Fin.ext heq)
    have hs_ok : ∀ e : Fin win.numSubs, ∀ b < numBucketsWhp N,
        ∃ s : Fin (sMaxWhp c N), ∀ u ∈ win.subUnions e, ∀ v ∈ win.subUnions e,
          feistelBucket (bWhp N) (bktHash c U N θ_bkt) u.val = b →
          feistelBucket (bWhp N) (bktHash c U N θ_bkt) v.val = b → u ≠ v →
            fpHash c U N ⟨α, T₁, T₂⟩ s u ≠ fpHash c U N ⟨α, T₁, T₂⟩ s v := by
      intro e b hb
      obtain ⟨s, hs⟩ := Classical.not_forall_not.mp (h.1 (e, ⟨b, hb⟩))
      exact ⟨s, fun u hu v hv hub hvb hne heq =>
        hne (hs (mem_filter.mpr ⟨hu, hub⟩) (mem_filter.mpr ⟨hv, hvb⟩) heq)⟩
    exact hT₂ ⟨hbkt, hinj, hs_ok, h.2⟩
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
    SeedWhp.equivProd (GoodBktSeed win) (fun s => ¬GoodEpochSeeds win s) hbkt_le hfp_le).trans_eq ?_
  rw [show ∀ x : ℝ≥0∞, x + x + (x + x) + (x + x + (x + x)) = 8 * x from fun x => by ring, hε,
    ← mul_assoc]
  congr 1
  rw [show (16 : ℝ≥0∞) = 8 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
