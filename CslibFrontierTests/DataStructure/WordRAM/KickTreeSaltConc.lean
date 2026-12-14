/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc

/-!
# Concrete Parameter and Tail Tests for `KickTree.SaltConc`

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0`:
1. Salt budget & mini-table sizing (`sMaxKick_lt_two_pow_bCharWhp`, `bktTableExp_cap_cond`,
   `two_mul_sMaxKick_le_kIndepKick`) and pure `SaltConc` definitions.
2. Small-universe (`U = 2 < n_max`) signature and hash-width checks
   (`toOuterMeasure_saltSearchFail_le`, `toOuterMeasure_saltSearchFail_of_inv_le`,
   `toOuterMeasure_saltBitLenSum_gt_le`, `toOuterMeasure_saltBitLenSum_of_inv_le`,
   `toOuterMeasure_supSaltLogSum_le`, `< 1`); on a singleton bucket family the bit-length sum is
   bounded below `8 * n_max`.
3. Non-vacuous large-universe (`U = 4 * n_max`) tail bounds for `toOuterMeasure_saltSearchFail_le`,
   `toOuterMeasure_saltBitLenSum_gt_le`, `toOuterMeasure_supSaltLogSum_le`,
   `toOuterMeasure_saltSearchFail_of_inv_le`, and `toOuterMeasure_saltBitLenSum_of_inv_le`,
   certifying each failure, bit-length sum, and subset-supremum tail event nonempty with strictly
   positive outer measure (`0 < toOuterMeasure _`) via `zeroTheta (4 * testN)`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltConc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete all-zero single-seed element at universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

private theorem two_le_z2CapKick : 2 ≤ z2CapKick 0 testN := by
  unfold z2CapKick
  exact (by decide : 2 ≤ 4 * 7 * 4).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))

/-- Salt budget and mini-table sizing bounds hold at `c = 0, n_max = kickThreshold 0`. -/
theorem test_saltConc_params_testN :
    sMaxKick 0 testN < 2 ^ SuccinctWhp.bCharWhp testN ∧
      (bktTableExp 2 ≤ SuccinctWhp.bCharWhp testN ∧ 4 * 2 ^ 2 ≤ 2 ^ bktTableExp 2) ∧
      2 * sMaxKick 0 testN ≤ kIndepKick testN :=
  ⟨sMaxKick_lt_two_pow_bCharWhp le_rfl, bktTableExp_cap_cond le_rfl two_le_z2CapKick,
    two_mul_sMaxKick_le_kIndepKick le_rfl⟩

/-- Salted primitive definitions typecheck and relate consistently on `Fin 2`. -/
theorem test_saltConc_primitives_tinyU :
    let θ := zeroTheta 2
    kickSaltCollisionFree 0 2 testN 25 θ Finset.univ (kickMinValidSalt 0 2 testN 25 θ Finset.univ) ∨
      kickMinValidSalt 0 2 testN 25 θ Finset.univ = sMaxKick 0 testN := by
  by_cases hlt : kickMinValidSalt 0 2 testN 25 (zeroTheta 2) Finset.univ < sMaxKick 0 testN
  · exact Or.inl (saltCollisionFree_minValidSalt _ _ hlt)
  · exact Or.inr (le_antisymm (minValidSalt_le _ _ _) (Nat.le_of_not_lt hlt))

private theorem two_le_testN : 2 ≤ testN :=
  (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))

private theorem inv64_testN_lt_one :
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2 := two_le_testN
  have h1 : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
    have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
    omega
  rw [one_div, ENNReal.inv_lt_one]
  exact_mod_cast h1

/-- Small-universe (`U = 2 < testN`) signature check for `SaltConc` failure, bit-length sum,
and subset-supremum tail bounds (here a single 2-key bucket cannot exceed `8 * testN`). -/
theorem test_saltConc_tail_bounds_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ∃ B ∈ ({Z} : Finset (Finset (Fin 2))),
        kickMinValidSalt 0 2 testN 25 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ ({Z} : Finset (Finset (Fin 2))),
        Nat.log 2 (kickMinValidSalt 0 2 testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 2 testN θ Z,
        Nat.log 2 (supMinValidSalt 0 2 testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2 := two_le_testN
  have h2_le : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hcap : #(Finset.univ : Finset (Fin 2)) ≤ z2CapKick 0 testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact two_le_z2CapKick
  have hcard1 : #({Finset.univ} : Finset (Finset (Fin 2))) ≤ 2 * testN := by
    rw [Finset.card_singleton]
    omega
  have hbi : #(({Finset.univ} : Finset (Finset (Fin 2))).biUnion id) ≤ 8 * testN := by
    rw [Finset.singleton_biUnion, id_eq]
    exact h2_le.trans (by omega)
  exact ⟨toOuterMeasure_saltSearchFail_le (c := 0) le_rfl 25 {Finset.univ} hcard1
      (fun B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi,
    toOuterMeasure_saltBitLenSum_gt_le (c := 0) le_rfl 25 {Finset.univ}
      (by simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton]) hcard1
      (fun B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi,
    toOuterMeasure_supSaltLogSum_le (c := 0) le_rfl Finset.univ h2_le,
    inv64_testN_lt_one⟩

/-- Small-universe (`U = 2 < testN`) signature check for invariant-family tail bounds
(`toOuterMeasure_saltSearchFail_of_inv_le`, `toOuterMeasure_saltBitLenSum_of_inv_le`) and hash
width sanity check. -/
theorem test_saltConc_inv_and_hash_tinyU :
    (kickSaltHash 0 2 testN 25 (zeroTheta 2) 2 (0, 0)).val < bktTableCells 2 ∧
    (kickFullSaltHash 0 2 testN 25 (zeroTheta 2) (0, 0)).val < 2 ^ SuccinctWhp.bCharWhp testN ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ∃ B ∈ ({Finset.univ} : Finset (Finset (Fin 2))),
        kickMinValidSalt 0 2 testN 26 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ ({Finset.univ} : Finset (Finset (Fin 2))),
        Nat.log 2 (kickMinValidSalt 0 2 testN 26 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) := by
  have h2 := two_le_testN
  have hcap : #(Finset.univ : Finset (Fin 2)) ≤ z2CapKick 0 testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact two_le_z2CapKick
  have hcard1 : ∀ _ : KickSeedPrefix 0 2 testN 32,
      #({Finset.univ} : Finset (Finset (Fin 2))) ≤ 2 * testN := fun _ => by
    rw [Finset.card_singleton]
    omega
  have hbi : ∀ _ : KickSeedPrefix 0 2 testN 32,
      #(({Finset.univ} : Finset (Finset (Fin 2))).biUnion id) ≤ 8 * testN := fun _ => by
    rw [Finset.singleton_biUnion, id_eq, Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨(kickSaltHash 0 2 testN 25 (zeroTheta 2) 2 (0, 0)).isLt,
    (kickFullSaltHash 0 2 testN 25 (zeroTheta 2) (0, 0)).isLt,
    toOuterMeasure_saltSearchFail_of_inv_le (c := 0) le_rfl 26 (fun _ => {Finset.univ})
      (fun _ _ => rfl) hcard1
      (fun _ B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi,
    toOuterMeasure_saltBitLenSum_of_inv_le (c := 0) le_rfl 26 (fun _ => {Finset.univ})
      (fun _ _ => rfl)
      (fun _ => by simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton])
      hcard1
      (fun _ B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi⟩

/-- Disjoint 2-element test bucket `{2 * k, 2 * k + 1}` inside `Fin (4 * testN)`. -/
@[expose] def pairBucket (k : Fin (2 * testN)) : Finset (Fin (4 * testN)) :=
  {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}

/-- Family of `2 * testN` pairwise disjoint 2-element buckets inside `Fin (4 * testN)`. -/
@[expose] def pairBuckets : Finset (Finset (Fin (4 * testN))) :=
  Finset.univ.image pairBucket

private theorem pairBucket_injective : Function.Injective pairBucket := by
  intro k₁ k₂ h
  have hmem : (⟨2 * k₁.val, by omega⟩ : Fin (4 * testN)) ∈ pairBucket k₂ := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  simp only [pairBucket, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
  exact Fin.ext (by omega)

private theorem pairBuckets_card : #pairBuckets = 2 * testN := by
  rw [pairBuckets, Finset.card_image_of_injective _ pairBucket_injective,
    Finset.card_univ, Fintype.card_fin]

private theorem pairBuckets_props :
    (pairBuckets : Set (Finset (Fin (4 * testN)))).PairwiseDisjoint id ∧
      #pairBuckets ≤ 2 * testN ∧
      (∀ B ∈ pairBuckets, #B ≤ z2CapKick 0 testN) ∧
      #(pairBuckets.biUnion id) ≤ 8 * testN := by
  refine ⟨?_, pairBuckets_card.le, ?_, ?_⟩
  · intro B₁ h1 B₂ h2 hne
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp h2
    have hk : k₁ ≠ k₂ := fun heq => hne (congrArg pairBucket heq)
    change Disjoint (pairBucket k₁) (pairBucket k₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [pairBucket, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu1 hu2
    exact hk (Fin.ext (by omega))
  · intro B hB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    rw [pairBucket, Finset.card_pair (Fin.ne_of_val_ne (by dsimp only; omega))]
    exact two_le_z2CapKick
  · exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)

private theorem kickMinValidSalt_zeroTheta_eq {U : ℕ} (j : Fin 32)
    {B : Finset (Fin U)} {u v : Fin U} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    kickMinValidSalt 0 U testN j (zeroTheta U) B = sMaxKick 0 testN := by
  classical
  have hconst : ∀ s : ℕ,
      kickSaltHash 0 U testN j (zeroTheta U) (#B) (s, u) =
        kickSaltHash 0 U testN j (zeroTheta U) (#B) (s, v) := fun _ => rfl
  unfold kickMinValidSalt minValidSalt
  split_ifs with hex
  · obtain ⟨s, _, hcf⟩ := hex
    exact absurd (hconst s) (hcf u hu v hv huv)
  · rfl

private theorem kickMinValidSalt_zeroTheta_pairBucket (j : Fin 32) {B : Finset (Fin (4 * testN))}
    (hB : B ∈ pairBuckets) :
    kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) B = sMaxKick 0 testN := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
  exact kickMinValidSalt_zeroTheta_eq j (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Fin.ne_of_val_ne (by dsimp only; omega))

private theorem sum_zeroTheta_pairBuckets_gt (j : Fin 32) :
    8 * testN < ∑ B ∈ pairBuckets,
      Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) B + 1) := by
  have h2 := two_le_testN
  have hlog_n : 1 ≤ Nat.log 2 testN := Nat.le_log_of_pow_le Nat.one_lt_two h2
  have hs_ge : 2 ^ 5 ≤ sMaxKick 0 testN + 1 := by
    unfold sMaxKick
    have : 4 * (SuccinctWhp.cEff 0 + 8) * 1 ≤ 4 * (SuccinctWhp.cEff 0 + 8) * Nat.log 2 testN :=
      Nat.mul_le_mul_left _ hlog_n
    omega
  have hlog_s : 5 ≤ Nat.log 2 (sMaxKick 0 testN + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hs_ge
  have hsum : ∑ B ∈ pairBuckets,
      Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) B + 1) =
      (2 * testN) * Nat.log 2 (sMaxKick 0 testN + 1) := by
    rw [Finset.sum_congr rfl fun B hB => by rw [kickMinValidSalt_zeroTheta_pairBucket j hB],
      Finset.sum_const, smul_eq_mul, pairBuckets_card]
  rw [hsum]
  nlinarith

private theorem toOuterMeasure_pos_of_mem {α : Type*} [Fintype α] [Nonempty α]
    {E : Set α} {x : α} (hx : x ∈ E) :
    0 < (PMF.uniformOfFintype α).toOuterMeasure E :=
  pos_iff_ne_zero.mpr <| mt (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp <|
    Set.not_disjoint_iff.mpr ⟨x, PMF.mem_support_uniformOfFintype x, hx⟩

private theorem testN_eq_fac_mul_cubby_sq :
    SuccinctWhp.numBucketsWhp testN * (cubbySize testN * cubbySize testN) = testN := by
  have hpow : 2 ^ Nat.log 2 testN = testN := by
    dsimp only [testN, kickThreshold]
    rw [Nat.log_pow Nat.one_lt_two]
  have h12 := numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl
  rw [hpow] at h12
  rw [cubbySize_eq_slabScale_pow, ← pow_add, show 6 + 6 = 12 by decide]
  exact h12

/-- Index `(fac, cLocal, sPref)` of a colliding pair bucket inside the `testN`-key witness set for
`toOuterMeasure_supSaltLogSum_le`. -/
@[ext]
structure SupBucketIdx where
  /-- Facility index in `Fin (SuccinctWhp.numBucketsWhp testN)`. -/
  fac : Fin (SuccinctWhp.numBucketsWhp testN)
  /-- Intra-facility cubby index in the lower half `Fin (cubbySize testN / 2)`. -/
  cLocal : Fin (cubbySize testN / 2)
  /-- Intra-cubby preferred primary slot in `Fin (cubbySize testN)`. -/
  sPref : Fin (cubbySize testN)
  deriving DecidableEq

/-- Equivalence between `SupBucketIdx` and the triple product of its named coordinate fields. -/
@[expose] def SupBucketIdx.equivProd :
    SupBucketIdx ≃
      Fin (SuccinctWhp.numBucketsWhp testN) × Fin (cubbySize testN / 2) ×
        Fin (cubbySize testN) where
  toFun idx := (idx.fac, idx.cLocal, idx.sPref)
  invFun | (fac, cLocal, sPref) => ⟨fac, cLocal, sPref⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype SupBucketIdx :=
  Fintype.ofEquiv _ SupBucketIdx.equivProd.symm

/-- Key in `Fin (4 * testN)` encoding `(fac, cLocal, sPref, q)` in disjoint bit fields so that
`supSaltKey idx 0` and `supSaltKey idx 1` land in the exact same Zone-1 `sPref`-bucket under
`zeroTheta (4 * testN)`. -/
@[expose] def supSaltKey (idx : SupBucketIdx) (q : Fin 2) : Fin (4 * testN) :=
  ⟨idx.fac.val + SuccinctWhp.numBucketsWhp testN *
      (idx.cLocal.val + cubbySize testN * (idx.sPref.val + cubbySize testN * q.val)),
    by
      have hFKK := testN_eq_fac_mul_cubby_sq
      have hf : idx.fac.val < SuccinctWhp.numBucketsWhp testN := idx.fac.isLt
      have hcl : idx.cLocal.val < cubbySize testN :=
        idx.cLocal.isLt.trans_le (Nat.div_le_self _ 2)
      have hsp : idx.sPref.val < cubbySize testN := idx.sPref.isLt
      have hq : q.val < 2 := q.isLt
      have h1 : idx.sPref.val + cubbySize testN * q.val < 2 * cubbySize testN := by nlinarith
      have h2 : idx.cLocal.val + cubbySize testN * (idx.sPref.val + cubbySize testN * q.val) <
          2 * (cubbySize testN * cubbySize testN) := by nlinarith
      have h3 : idx.fac.val + SuccinctWhp.numBucketsWhp testN *
          (idx.cLocal.val + cubbySize testN * (idx.sPref.val + cubbySize testN * q.val)) <
          2 * (SuccinctWhp.numBucketsWhp testN * (cubbySize testN * cubbySize testN)) := by
        nlinarith
      omega⟩

/-- `testN`-key candidate set partitioned into `testN / 2` colliding 2-element `sPref`-buckets
under `zeroTheta (4 * testN)`. -/
@[expose] def supSaltTestSet : Finset (Fin (4 * testN)) :=
  (Finset.univ : Finset (SupBucketIdx × Fin 2)).image fun p => supSaltKey p.1 p.2

private theorem two_mul_cubbyHalf_eq : 2 * (cubbySize testN / 2) = cubbySize testN := by
  have hell := sixtyFive_le_logLogFactor (c := 0) (n_max := testN) le_rfl
  have hpos : 1 ≤ cubbyExp testN := by
    unfold cubbyExp
    omega
  have hdvd : 2 ∣ cubbySize testN := by
    unfold cubbySize
    exact dvd_pow_self 2 (by omega)
  exact Nat.mul_div_cancel' hdvd

private theorem cubbyHalf_lt_cubbiesPerFac : cubbySize testN / 2 < cubbiesPerFac testN := by
  rw [cubbySize_eq_slabScale_pow]
  exact cubbiesPerFac_bounds (c := 0) (n_max := testN) le_rfl

private theorem supSaltKey_extract (idx : SupBucketIdx) (q : Fin 2) :
    let v := (supSaltKey idx q).val
    v % SuccinctWhp.numBucketsWhp testN = idx.fac.val ∧
    (v / SuccinctWhp.numBucketsWhp testN) % cubbySize testN = idx.cLocal.val ∧
    ((v / SuccinctWhp.numBucketsWhp testN) / cubbySize testN) % cubbySize testN = idx.sPref.val ∧
    ((v / SuccinctWhp.numBucketsWhp testN) / cubbySize testN) / cubbySize testN = q.val := by
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have hK_pos : 0 < cubbySize testN := Nat.two_pow_pos _
  have hf : idx.fac.val < SuccinctWhp.numBucketsWhp testN := idx.fac.isLt
  have hcl : idx.cLocal.val < cubbySize testN := idx.cLocal.isLt.trans_le (Nat.div_le_self _ 2)
  have hsp : idx.sPref.val < cubbySize testN := idx.sPref.isLt
  have hdiv1 : (supSaltKey idx q).val / SuccinctWhp.numBucketsWhp testN =
      idx.cLocal.val + cubbySize testN * (idx.sPref.val + cubbySize testN * q.val) := by
    dsimp only [supSaltKey]
    rw [Nat.add_mul_div_left _ _ hF_pos, Nat.div_eq_of_lt hf, zero_add]
  have hdiv2 : ((supSaltKey idx q).val / SuccinctWhp.numBucketsWhp testN) / cubbySize testN =
      idx.sPref.val + cubbySize testN * q.val := by
    rw [hdiv1, Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt hcl, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [supSaltKey]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  · rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcl]
  · rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsp]
  · rw [hdiv2, Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt hsp, zero_add]

private theorem supSaltKey_injective :
    Function.Injective (fun p : SupBucketIdx × Fin 2 => supSaltKey p.1 p.2) := by
  rintro ⟨idx₁, q₁⟩ ⟨idx₂, q₂⟩ h
  have hval : (supSaltKey idx₁ q₁).val = (supSaltKey idx₂ q₂).val := congrArg Fin.val h
  obtain ⟨hf1, hcl1, hsp1, hq1⟩ := supSaltKey_extract idx₁ q₁
  obtain ⟨hf2, hcl2, hsp2, hq2⟩ := supSaltKey_extract idx₂ q₂
  exact Prod.ext
    (SupBucketIdx.ext
      (Fin.ext (hf1.symm.trans ((congrArg (· % _) hval).trans hf2)))
      (Fin.ext (hcl1.symm.trans ((congrArg (fun x => (x / _) % _) hval).trans hcl2)))
      (Fin.ext (hsp1.symm.trans ((congrArg (fun x => ((x / _) / _) % _) hval).trans hsp2))))
    (Fin.ext (hq1.symm.trans ((congrArg (fun x => ((x / _) / _) / _) hval).trans hq2)))

private theorem card_supBucketIdx : 2 * Fintype.card SupBucketIdx = testN := by
  rw [Fintype.card_congr SupBucketIdx.equivProd]
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc 2 * (SuccinctWhp.numBucketsWhp testN * (cubbySize testN / 2 * cubbySize testN))
      = SuccinctWhp.numBucketsWhp testN * ((2 * (cubbySize testN / 2)) * cubbySize testN) := by
        ring
    _ = SuccinctWhp.numBucketsWhp testN * (cubbySize testN * cubbySize testN) := by
        rw [two_mul_cubbyHalf_eq]
    _ = testN := testN_eq_fac_mul_cubby_sq

private theorem card_supSaltTestSet : #supSaltTestSet = testN := by
  rw [supSaltTestSet, Finset.card_image_of_injective _ supSaltKey_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
  exact card_supBucketIdx

private theorem encodeKey_zeroTheta_supSaltKey (idx : SupBucketIdx) (q : Fin 2) :
    (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) (supSaltKey idx q)).fac = idx.fac.val ∧
    (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) (supSaltKey idx q)).cLocal =
      idx.cLocal.val ∧
    (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) (supSaltKey idx q)).sPref =
      idx.sPref.val := by
  obtain ⟨hf, hcl, hsp, _⟩ := supSaltKey_extract idx q
  have hcl_cf : idx.cLocal.val < max 1 (cubbiesPerFac testN) :=
    (idx.cLocal.isLt.trans cubbyHalf_lt_cubbiesPerFac).trans_le (le_max_right 1 _)
  unfold encodeKey
  dsimp only
  simp only [evalFacSeed_eq_zero_of_bot (θ := zeroTheta (4 * testN)) rfl,
    evalSingleSeed_eq_zero_of_bot (θ := zeroTheta (4 * testN)) rfl,
    intraNREquiv_eq_refl_of_bot (θ := zeroTheta (4 * testN)) (fun _ _ _ => rfl),
    Equiv.refl_apply, Nat.xor_zero, Nat.zero_mod, Nat.add_zero]
  dsimp only [cubbySize]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  change (supSaltKey idx q).val % SuccinctWhp.numBucketsWhp testN = idx.fac.val ∧
    (((supSaltKey idx q).val / SuccinctWhp.numBucketsWhp testN) % cubbySize testN) %
        max 1 (cubbiesPerFac testN) = idx.cLocal.val ∧
    ((((supSaltKey idx q).val / SuccinctWhp.numBucketsWhp testN) / cubbySize testN) %
        cubbySize testN) % cubbySize testN = idx.sPref.val
  rw [hf, hcl, hsp, Nat.mod_eq_of_lt hcl_cf, Nat.mod_eq_of_lt idx.sPref.isLt]
  exact ⟨rfl, rfl, rfl⟩

private def supPairBucket (idx : SupBucketIdx) : Finset (Fin (4 * testN)) :=
  {supSaltKey idx 0, supSaltKey idx 1}

private theorem supPairBucket_eq_sPrefBucket (idx : SupBucketIdx) :
    sPrefBucket 0 (4 * testN) testN (zeroTheta (4 * testN)) supSaltTestSet
      idx.fac ⟨idx.cLocal.val, idx.cLocal.isLt.trans cubbyHalf_lt_cubbiesPerFac⟩ idx.sPref =
      supPairBucket idx := by
  ext u
  simp only [sPrefBucket, supPairBucket, supSaltTestSet, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨idx', q'⟩, rfl⟩, h1, h2, h3⟩
    obtain ⟨hf', hcl', hsp'⟩ := encodeKey_zeroTheta_supSaltKey idx' q'
    have hidx : idx' = idx :=
      SupBucketIdx.ext (Fin.ext (hf'.symm.trans h1)) (Fin.ext (hcl'.symm.trans h2))
        (Fin.ext (hsp'.symm.trans h3))
    subst hidx
    fin_cases q'
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨(idx, 0), rfl⟩, encodeKey_zeroTheta_supSaltKey idx 0⟩
    · exact ⟨⟨(idx, 1), rfl⟩, encodeKey_zeroTheta_supSaltKey idx 1⟩

private theorem supPairBucket_injective : Function.Injective supPairBucket := by
  intro idx₁ idx₂ h
  have hmem : supSaltKey idx₁ 0 ∈ supPairBucket idx₂ := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  simp only [supPairBucket, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | h1
  · exact (Prod.mk.inj (supSaltKey_injective h0)).1
  · exact (Prod.mk.inj (supSaltKey_injective h1)).1

private theorem supSaltKey_zero_ne_one (idx : SupBucketIdx) :
    supSaltKey idx 0 ≠ supSaltKey idx 1 := fun h =>
  absurd (congrArg Fin.val (Prod.mk.inj (supSaltKey_injective h)).2) (by decide)

private theorem supMinValidSalt_zeroTheta_supPairBucket (idx : SupBucketIdx) :
    supMinValidSalt 0 (4 * testN) testN 25 (zeroTheta (4 * testN)) (supPairBucket idx) =
      sMaxKick 0 testN := by
  have hne := supSaltKey_zero_ne_one idx
  have hu : supSaltKey idx 0 ∈ supPairBucket idx := Finset.mem_insert_self _ _
  have hv : supSaltKey idx 1 ∈ supPairBucket idx :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  apply le_antisymm (supMinValidSaltMasked_le _ _ _ _)
  have hmem : supPairBucket idx ∈ (supPairBucket idx).powerset.filter fun Q' => 2 ≤ #Q' :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Subset.rfl, Finset.one_lt_card.mpr ⟨_, hu, _, hv, hne⟩⟩
  have hle := Finset.le_sup
    (f := fun Q' => minValidSalt (maskSaltHash (bktTableExp #Q')
      (kickFullSaltHash 0 (4 * testN) testN 25 (zeroTheta (4 * testN)))) Q' (sMaxKick 0 testN))
    hmem
  exact (kickMinValidSalt_zeroTheta_eq 25 hu hv hne).symm.le.trans hle

private theorem sum_zeroTheta_supSalt_gt :
    8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 (4 * testN) testN (zeroTheta (4 * testN))
        supSaltTestSet,
      Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 (zeroTheta (4 * testN)) B + 1) := by
  let sub : Finset (Finset (Fin (4 * testN))) := Finset.univ.image supPairBucket
  have hsub : sub ⊆ nonOverflowSPrefBuckets 0 (4 * testN) testN (zeroTheta (4 * testN))
      supSaltTestSet := by
    intro B hB
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hB
    have hcard : #(supPairBucket idx) = 2 := Finset.card_pair (supSaltKey_zero_ne_one idx)
    have hcap : 2 ≤ bktCapKick testN := by
      unfold bktCapKick
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(idx.fac, ⟨idx.cLocal.val, idx.cLocal.isLt.trans cubbyHalf_lt_cubbiesPerFac⟩, idx.sPref),
        Finset.mem_univ _, supPairBucket_eq_sPrefBucket idx⟩, ?_, ?_⟩ <;> omega
  have hlog_n : 26224640 ≤ Nat.log 2 testN :=
    log_ge_of_kickThreshold (c := 0) (n_max := testN) le_rfl
  have hs_ge : 2 ^ 25 ≤ sMaxKick 0 testN + 1 := by
    unfold sMaxKick
    have : 4 * 8 * 26224640 ≤ 4 * (SuccinctWhp.cEff 0 + 8) * Nat.log 2 testN :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hlog_n
    omega
  have hlog_s : 25 ≤ Nat.log 2 (sMaxKick 0 testN + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hs_ge
  have hsub_sum : ∑ B ∈ sub,
      Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 (zeroTheta (4 * testN)) B + 1) =
      Fintype.card SupBucketIdx * Nat.log 2 (sMaxKick 0 testN + 1) := by
    rw [Finset.sum_congr (g := fun _ => Nat.log 2 (sMaxKick 0 testN + 1)) rfl fun B hB => by
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hB
        rw [supMinValidSalt_zeroTheta_supPairBucket idx],
      Finset.sum_const, smul_eq_mul, Finset.card_image_of_injective _ supPairBucket_injective,
      Finset.card_univ]
  have h2 := two_le_testN
  have h2c := card_supBucketIdx
  calc 8 * testN
      < Fintype.card SupBucketIdx * Nat.log 2 (sMaxKick 0 testN + 1) := by nlinarith
    _ = ∑ B ∈ sub,
          Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 (zeroTheta (4 * testN)) B + 1) :=
        hsub_sum.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- Non-vacuous `SaltConc` failure, bit-length sum, and subset-supremum tail bounds at
`U = 4 * testN` (`j = 25`), certifying all three measured tail events nonempty with strictly
positive outer measure via `zeroTheta (4 * testN)`. -/
theorem test_saltConc_tail_bounds_largeU :
    (zeroTheta (4 * testN) ∈
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 25 θ B = sMaxKick 0 testN}) ∧
    (zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 25 θ B + 1)}) ∧
    (zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 (4 * testN) testN θ supSaltTestSet,
        Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 θ B + 1)}) ∧
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 25 θ B = sMaxKick 0 testN} ∧
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} ∧
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 (4 * testN) testN θ supSaltTestSet,
        Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 25 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 (4 * testN) testN θ supSaltTestSet,
        Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  obtain ⟨hdisj, hcard, hcap, hbi⟩ := pairBuckets_props
  have hB0 : pairBucket ⟨0, Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) two_le_testN)⟩ ∈
      pairBuckets :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmem_fail : zeroTheta (4 * testN) ∈
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 25 θ B = sMaxKick 0 testN} :=
    ⟨_, hB0, kickMinValidSalt_zeroTheta_pairBucket 25 hB0⟩
  have hmem_sum : zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} :=
    sum_zeroTheta_pairBuckets_gt 25
  have hmem_sup : zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 (4 * testN) testN θ supSaltTestSet,
        Nat.log 2 (supMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} :=
    sum_zeroTheta_supSalt_gt
  have hZ_le : #supSaltTestSet ≤ 2 * testN := by
    rw [card_supSaltTestSet]
    omega
  exact ⟨hmem_fail, hmem_sum, hmem_sup,
    toOuterMeasure_pos_of_mem hmem_fail,
    toOuterMeasure_pos_of_mem hmem_sum,
    toOuterMeasure_pos_of_mem hmem_sup,
    toOuterMeasure_saltSearchFail_le (c := 0) le_rfl 25 pairBuckets hcard hcap hbi,
    toOuterMeasure_saltBitLenSum_gt_le (c := 0) le_rfl 25 pairBuckets hdisj hcard hcap hbi,
    toOuterMeasure_supSaltLogSum_le (c := 0) le_rfl supSaltTestSet hZ_le,
    inv64_testN_lt_one⟩

/-- Non-vacuous invariant-family `SaltConc` failure and bit-length sum tail bounds at
`U = 4 * testN` (`j = 26`) over `2 * testN` disjoint 2-element buckets, certifying both measured
tail events nonempty with strictly positive outer measure via `zeroTheta (4 * testN)`. -/
theorem test_saltConc_inv_tail_bounds_largeU :
    (zeroTheta (4 * testN) ∈
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 26 θ B = sMaxKick 0 testN}) ∧
    (zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 26 θ B + 1)}) ∧
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 26 θ B = sMaxKick 0 testN} ∧
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 26 θ B + 1)} ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 26 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 26 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  obtain ⟨hdisj, hcard, hcap, hbi⟩ := pairBuckets_props
  have hB0 : pairBucket ⟨0, Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) two_le_testN)⟩ ∈
      pairBuckets :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmem_fail : zeroTheta (4 * testN) ∈
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 26 θ B = sMaxKick 0 testN} :=
    ⟨_, hB0, kickMinValidSalt_zeroTheta_pairBucket 26 hB0⟩
  have hmem_sum : zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 26 θ B + 1)} :=
    sum_zeroTheta_pairBuckets_gt 26
  exact ⟨hmem_fail, hmem_sum,
    toOuterMeasure_pos_of_mem hmem_fail,
    toOuterMeasure_pos_of_mem hmem_sum,
    toOuterMeasure_saltSearchFail_of_inv_le (c := 0) le_rfl 26 (fun _ => pairBuckets)
      (fun _ _ => rfl) (fun _ => hcard) (fun _ => hcap) (fun _ => hbi),
    toOuterMeasure_saltBitLenSum_of_inv_le (c := 0) le_rfl 26 (fun _ => pairBuckets)
      (fun _ _ => rfl) (fun _ => hdisj) (fun _ => hcard) (fun _ => hcap) (fun _ => hbi),
    inv64_testN_lt_one⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltConc
