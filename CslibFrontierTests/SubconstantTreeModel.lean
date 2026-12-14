/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel
public import CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreePathCheck
public meta import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.StorageNode

/-!
# Multi-Level Subconstant-Redundancy Dictionary Tree Tests

Exercises (reusing `sublinearRegime`, `sublinearConcentrationReady`, and `smallDepth3Sched` from
`CslibFrontierTests.SubconstantParams`, plus a depth-`≥ 3` canonical schedule `depth3Sched`):
1. `SubconstantRedundancy.StorageNode`:
   - executable `#eval` traces of `WaitingList`, `StorageTable` (`Section 5.6` metadata separation
     `locateSlot`), and `rootValPoolCap` conservation (`rootKeyCount_le_rootValPoolCap`);
2. `SubconstantRedundancy.TreeModel`:
   - `SeedAssignment` routing bijections and Section 5.6 `dfsSubtreeMeta` exact descendant coverage
     and node count on depth `3`;
   - end-to-end dictionary trace (`initTree`, `insert`, overwrite, `query`, `delete`, absent
     `delete`) preserving `WellFormed`;
   - concrete depth-`≥ 3` localized subtree-rehash splice boundaries (`localized_rehash_boundaries`)
     exercising `rehashSubtreeDelete` and `rehashSubtreeInsert` across all `ℓ₀ ≤ depth3Sched.depth`
     (both `2 ≤ ℓ₀` deletion branches: pop-and-promote and waiting-list deletion, non-zero
     reinsertion, and untouched locality across root, level-`2` inner, and leaf tiers);
   - concrete failing-seed witness (`failing_seed_localized_repair`) constructing an unconditional
     `LocalizedSubtreeRepair` instance via `rawInsertFresh`;
3. `SubconstantRedundancy.PathCheck`:
   - concrete deletion and insertion path-goodness checks (`pathCheck_equivalences_on_depth3Sched`)
     exercising `hasBadSeedOn_delete_zero_iff`, `hasBadSeedOn_delete_mid_iff`,
     `not_hasBadSeedOn_delete_depth`, `hasBadSeedOn_insert_zero_iff`, and
     `hasBadSeedOn_insert_pos_iff` on `depth3Sched` `WellFormedPadded` states.
-/

public section

namespace CslibFrontierTests.SubconstantTreeModel

open Cslib
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
open CslibFrontierTests.SubconstantParams
open scoped BigOperators Finset

/-! ## 1. Executable Node Storage & Section 5.6 Metadata Separation (`StorageNode`) -/

-- Concrete `#eval` trace of `WaitingList` (`empty`, `push`, `lookup`, `pop`, `remove`).
/-- info: (some 5, some 2, none, (3, 5), none, some 2) -/
#guard_msgs in
#eval!
  let w0 := WaitingList.empty 3 4 2
  let w1 := w0.push ⟨2, by decide⟩ ⟨2, by decide⟩
    (by rw [← w0.card_dom]; simp [w0]) (by simp [w0])
  let w2 := w1.push ⟨3, by decide⟩ ⟨5, by decide⟩
    (by rw [← w1.card_dom]; simp [w1, w0]) (by simp [w1, w0])
  let lk3 := (w2.lookup ⟨3, by decide⟩).map Fin.val
  let lk2 := (w2.lookup ⟨2, by decide⟩).map Fin.val
  let lk0 := (w2.lookup ⟨0, by decide⟩).map Fin.val
  let popped := w2.pop (⟨⟨3, by decide⟩, by simp [w2, w1]⟩)
  let headPair := (popped.1.1.val, popped.1.2.val)
  let afterPop3 := (popped.2.lookup ⟨3, by decide⟩).map Fin.val
  let afterPop2 := (popped.2.lookup ⟨2, by decide⟩).map Fin.val
  (lk3, lk2, lk0, headPair, afterPop3, afterPop2)

-- Concrete `#eval` trace of `StorageTable` separating `StorageTableMeta.locateSlot`
-- (`Section 5.6`) from `(quot, val)` payload slots across `insert`, `overwrite`, and `delete`.
/-- info: (some 0, some (3, 1), some 0, some (3, 2), none, some (1, 0)) -/
#guard_msgs in
#eval!
  let t0 := StorageTable.empty 3 2 (Q := 4) (V := 4) (by decide) (by decide)
  let t1 := t0.insert ⟨5, by decide⟩ (⟨3, by decide⟩, ⟨1, by decide⟩)
    (by simp [t0]) (by simp [t0])
  let t2 := t1.insert ⟨2, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)
    (by simp [t1, t0]) (by simp [t1, t0])
  let slotBefore := (t2.tableMeta.locateSlot ⟨5, by decide⟩).map Fin.val
  let qBefore := (t2.query ⟨5, by decide⟩).map fun p => (p.1.val, p.2.val)
  let t3 := t2.overwrite ⟨5, by decide⟩ (⟨3, by decide⟩, ⟨2, by decide⟩)
    (by simp [t2, t1])
  let slotAfter := (t3.tableMeta.locateSlot ⟨5, by decide⟩).map Fin.val
  let qAfter := (t3.query ⟨5, by decide⟩).map fun p => (p.1.val, p.2.val)
  let t4 := t3.delete ⟨5, by decide⟩
  let qDel := (t4.query ⟨5, by decide⟩).map fun p => (p.1.val, p.2.val)
  let qRem := (t4.query ⟨2, by decide⟩).map fun p => (p.1.val, p.2.val)
  (slotBefore, qBefore, slotAfter, qAfter, qDel, qRem)

-- Concrete `rootValPoolCap` conservation check on `smallDepth3Sched`:
-- `8` leaves (`1` key each) + `4` inner nodes (`1` key each) = `12` non-root keys, leaving
-- `rootValPoolCap = 16 - 4 * 3 = 4` root value slots for up to `16` active keys.
example : smallDepth3Sched.rootValPoolCap = 4 := by decide

example {rootKeys totalActive : ℕ}
    (hpart : smallDepth3Sched.numNodes 3 * smallDepth3Sched.nLow 3 +
      (∑ ℓ ∈ Finset.Ico 2 3, smallDepth3Sched.numNodes ℓ * smallDepth3Sched.tableCap ℓ) +
        rootKeys = totalActive)
    (hcap : totalActive ≤ 16) :
    rootKeys ≤ smallDepth3Sched.rootValPoolCap :=
  smallDepth3Sched.rootKeys_le_rootValPoolCap hpart hcap

example {scheme : DynamicMatching.Scheme
      (2 ^ smallDepth3Sched.idBits smallDepth3Sched.depth)
      (smallDepth3Sched.nLow smallDepth3Sched.depth)}
    {st : smallDepth3Sched.TreeState}
    {d : smallDepth3Sched.PaddedDict} {storeLvl : Fin smallDepth3Sched.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) :
    st.rootKeyCount ≤ smallDepth3Sched.rootValPoolCap :=
  st.rootKeyCount_le_rootValPoolCap hwf

/-! ## 2. Multi-Level Tree Operations, `Algorithm 3`, `Algorithm 4` & DFS Metadata -/

/-- Computable `DecidableEq` on `TreeSchedule.LevelCoord` across strict `module` boundaries:
distinguishes coordinates differing in `node`, `id`, or `quot`. -/
example :
    let c : smallDepth3Sched.LevelCoord 2 :=
      { node := ⟨1, by decide⟩, id := ⟨3, by decide⟩, quot := ⟨1, by decide⟩ }
    (c ≠ { c with node := ⟨2, by decide⟩ }) ∧
    (c ≠ { c with id := ⟨5, by decide⟩ }) ∧
    (c ≠ { c with quot := ⟨0, by decide⟩ }) := by
  decide

-- Level-coordinate bijection and Section 5.6 DFS pre-order subtree metadata count and descendant
-- coverage on `smallDepth3Sched` (`1` level-2 inner node + `2` level-3 leaf children = `3` items).
theorem smallDepth3_routing_and_dfs_meta (st : smallDepth3Sched.TreeState)
    (u₂ : Fin (smallDepth3Sched.numNodes 2)) (b : Fin (2 ^ smallDepth3Sched.branchBits 2)) :
    Function.Bijective (st.seeds.levelCoordEquiv 2 (by decide) (by decide)) ∧
    (st.dfsSubtreeMeta 2 (by decide) (by decide) u₂).length = 3 ∧
    st.nodeMeta 3 (by decide) (by decide) (smallDepth3Sched.childNodeEquiv 2 (u₂, b)) ∈
      st.dfsSubtreeMeta 2 (by decide) (by decide) u₂ := by
  refine ⟨(st.seeds.levelCoordEquiv 2 (by decide) (by decide)).bijective, ?_, ?_⟩
  · rw [st.length_dfsSubtreeMeta (by decide) (by decide) u₂]
    decide
  · rw [st.mem_dfsSubtreeMeta_iff]
    exact ⟨3, by decide, by decide, smallDepth3Sched.childNodeEquiv 2 (u₂, b),
      (smallDepth3Sched.inSubtree_step_iff u₂ _).mpr
        (Or.inr ⟨b, smallDepth3Sched.inSubtree_refl _⟩), rfl⟩

/-- End-to-end dictionary trace on `canonicalSchedule sublinearRegime` exercising `initTree`,
fresh `insert`s, in-place key overwrite, present-key `delete`, and absent-key `delete`, verifying
both `WellFormed` preservation and exact `query` outputs at every step. -/
theorem endToEnd_dictionary_trace
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule sublinearRegime).idBits (canonicalSchedule sublinearRegime).depth)
      ((canonicalSchedule sublinearRegime).nLow (canonicalSchedule sublinearRegime).depth)) :
    let P := canonicalSchedule sublinearRegime
    let hcr := sublinearConcentrationReady
    let hU : 4 ≤ P.univ := four_le_sublinear_univ
    let k₁ : Fin P.univ := ⟨0, by omega⟩
    let k₂ : Fin P.univ := ⟨1, by omega⟩
    let k₃ : Fin P.univ := ⟨2, by omega⟩
    let v₁ : Fin P.valBound := ⟨1, by
      rw [canonicalSchedule_valBound sublinearRegime]
      change 1 < 2 ^ 64; decide⟩
    let v₂ : Fin P.valBound := ⟨2, by
      rw [canonicalSchedule_valBound sublinearRegime]
      change 2 < 2 ^ 64; decide⟩
    let v₁' : Fin P.valBound := ⟨3, by
      rw [canonicalSchedule_valBound sublinearRegime]
      change 3 < 2 ^ 64; decide⟩
    let st0 := P.initTree hcr scheme
    let st1 := st0.insert hcr scheme k₁ v₁
    let st2 := st1.insert hcr scheme k₂ v₂
    let st3 := st2.insert hcr scheme k₁ v₁'
    let st4 := st3.delete hcr scheme k₂
    let st5 := st4.delete hcr scheme k₃
    st0.query scheme k₁ = none ∧
    st2.query scheme k₁ = some 1 ∧
    st2.query scheme k₂ = some 2 ∧
    st3.query scheme k₁ = some 3 ∧
    st3.query scheme k₂ = some 2 ∧
    st4.query scheme k₁ = some 3 ∧
    st4.query scheme k₂ = none ∧
    st5.query scheme k₁ = some 3 ∧
    st5.query scheme k₃ = none ∧
    ∃ dict5, st5.WellFormed scheme dict5 := by
  intro P hcr hU k₁ k₂ k₃ v₁ v₂ v₁' st0 st1 st2 st3 st4 st5
  have hk12 : k₁ ≠ k₂ := by decide
  have hk13 : k₁ ≠ k₃ := by decide
  have hcap2 : 2 < P.cap := two_lt_canonP_cap
  have hwf0 := P.wellFormed_initTree hcr scheme
  have hc0 : (Dictionary.dom (Dictionary.empty P.univ)).card < P.cap := by
    have hempty : Dictionary.dom (Dictionary.empty P.univ) = ∅ := by
      ext u; simp [Dictionary.dom, Dictionary.empty]
    rw [hempty]; exact Nat.zero_lt_of_lt hcap2
  have hwf1 := st0.wellFormed_insert hcr hwf0 k₁ v₁ (Or.inr hc0)
  have hdom1 : Dictionary.dom (Function.update (Dictionary.empty P.univ) k₁ (some v₁.val)) ⊆
      {k₁} := by
    intro u hu
    simp only [Dictionary.dom, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hu ⊢
    by_contra hne
    rw [Function.update_of_ne hne] at hu
    simp [Dictionary.empty] at hu
  have hc1 :
      (Dictionary.dom (Function.update (Dictionary.empty P.univ) k₁ (some v₁.val))).card <
        P.cap :=
    (Finset.card_le_card hdom1).trans_lt (by simpa using Nat.lt_trans Nat.one_lt_two hcap2)
  have hwf2 := st1.wellFormed_insert hcr hwf1 k₂ v₂ (Or.inr hc1)
  have hk1_mem2 : k₁ ∈ Dictionary.dom
      (Function.update (Function.update (Dictionary.empty P.univ) k₁ (some v₁.val))
        k₂ (some v₂.val)) := by
    simp [Dictionary.dom, Function.update_of_ne hk12]
  have hwf3 := st2.wellFormed_insert hcr hwf2 k₁ v₁' (Or.inl hk1_mem2)
  have hwf4 := st3.wellFormed_delete hcr hwf3 k₂
  have hwf5 := st4.wellFormed_delete hcr hwf4 k₃
  have hq0 : ∀ u, st0.query scheme u = none := P.query_initTree hcr scheme
  have hq1 : ∀ u, st1.query scheme u = Function.update (st0.query scheme) k₁ (some 1) u :=
    st0.query_insert hcr hwf0 k₁ v₁ (Or.inr hc0)
  have hq2 : ∀ u, st2.query scheme u = Function.update (st1.query scheme) k₂ (some 2) u :=
    st1.query_insert hcr hwf1 k₂ v₂ (Or.inr hc1)
  have hq3 : ∀ u, st3.query scheme u = Function.update (st2.query scheme) k₁ (some 3) u :=
    st2.query_insert hcr hwf2 k₁ v₁' (Or.inl hk1_mem2)
  have hq4 : ∀ u, st4.query scheme u = Function.update (st3.query scheme) k₂ none u :=
    st3.query_delete hcr hwf3 k₂
  have hq5 : ∀ u, st5.query scheme u = Function.update (st4.query scheme) k₃ none u :=
    st4.query_delete hcr hwf4 k₃
  refine ⟨hq0 k₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _, hwf5⟩
  · rw [hq2 k₁, Function.update_of_ne hk12, hq1 k₁, Function.update_self]
  · rw [hq2 k₂, Function.update_self]
  · rw [hq3 k₁, Function.update_self]
  · rw [hq3 k₂, Function.update_of_ne hk12.symm, hq2 k₂, Function.update_self]
  · rw [hq4 k₁, Function.update_of_ne hk12, hq3 k₁, Function.update_self]
  · rw [hq4 k₂, Function.update_self]
  · rw [hq5 k₁, Function.update_of_ne hk13, hq4 k₁, Function.update_of_ne hk12, hq3 k₁,
      Function.update_self]
  · rw [hq5 k₃, Function.update_self]

/-! ## 3. Depth-`≥ 3` Localized Subtree Splicing & Failing-Seed Repair -/

/-- Dictionary capacity `n = 2 ^ testN` yielding a canonical schedule with `3 ≤ depth`. -/
def depth3N : ℕ := 2 ^ testN

/-- Quadratic universe `U = depth3N ^ 2` for the depth-`≥ 3` canonical schedule. -/
def depth3U : ℕ := depth3N ^ 2

/-- Redundancy parameter `R = depth3N / 4 < depth3N` for the depth-`≥ 3` canonical schedule. -/
def depth3R : ℕ := 2 ^ (testN - 2)

private theorem depth3R_mul_four : depth3R * 4 = depth3N ∧ depth3R < depth3N := by
  have h4 : 4 ≤ testN := (by decide : 4 ≤ 2 ^ 4).trans
    ((Nat.pow_le_pow_right Nat.two_pos (ValidRegime.four_le_thresholdLogN 1 1)).trans
      ((thresholdN_eq 1 1).symm.le.trans sublinearRegime.n_ge_threshold))
  dsimp only [depth3R, depth3N]
  exact ⟨by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)],
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩

/-- Non-vacuous `ValidRegime` witness whose canonical schedule has `3 ≤ depth`. -/
theorem depth3Regime : ValidRegime depth3U testV depth3N depth3R 1 1 1 1 where
  p_min_pos := le_rfl
  q_min_pos := le_rfl
  q_max_pos := le_rfl
  val_pos := Nat.two_pow_pos 64
  n_ge_threshold := sublinearRegime.n_ge_threshold.trans Nat.lt_two_pow_self.le
  univ_lower := by rw [show depth3U = depth3N ^ 2 from rfl, pow_one]
  univ_upper := by rw [show depth3U = depth3N ^ 2 from rfl, pow_one]
  redundancy_pos := Nat.two_pow_pos _
  redundancy_le := depth3R_mul_four.2.le
  redundancy_lower := by
    have h := sublinearRegime.redundancy_lower
    rw [show testN ^ 10 = testR ^ 10 * 4 ^ 10 by rw [← testR_lt_testN.1, Nat.mul_pow]] at h
    have h410 : 4 ^ 10 ≤ testN :=
      (Nat.le_of_mul_le_mul_left h (Nat.pow_pos sublinearRegime.redundancy_pos)).trans
        (Nat.log_le_self 2 testN)
    calc depth3N ^ 10 = depth3R ^ 10 * 4 ^ 10 := by rw [← depth3R_mul_four.1, Nat.mul_pow]
      _ ≤ depth3R ^ 10 * Nat.log 2 depth3N :=
          Nat.mul_le_mul_left _ (Nat.log_pow Nat.one_lt_two testN ▸ h410)

/-- Canonical depth-`≥ 3` schedule used for multi-level splice and failing-seed tests. -/
abbrev depth3Sched : TreeSchedule := canonicalSchedule depth3Regime

/-- `depth3Sched` has depth at least `3`, so inner level `2 < depth3Sched.depth` is non-empty and
`ℓ₀ = 3` exercises recursive `2 ≤ m` prefix deletion in `rehashSubtreeDelete`. -/
theorem three_le_depth3Sched_depth : 3 ≤ depth3Sched.depth := by
  obtain ⟨hr256, hr_ls, hr10⟩ := sublinearRegime.redundancyRatio_bounds
  set r₀ := redundancyRatio testN testR
  set L := Nat.log 2 testN
  have h2ls : 2 ^ Nat.logStar depth3N ≤ 2 * r₀ := by
    rw [Nat.logStar_of_two_le depth3Regime.two_le_n, show depth3N = 2 ^ testN from rfl,
      Nat.clog_pow _ _ Nat.one_lt_two, Nat.pow_succ]; omega
  set M := max minRedundancyRatio (2 ^ Nat.logStar depth3N)
  have hM_lo : 256 ≤ M := le_max_left _ _
  have hM_hi : M ≤ 2 * r₀ := max_le (by change 256 ≤ 2 * r₀; omega) h2ls
  have h16r : 16 * r₀ < L :=
    (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega : 16 < r₀) (by omega) :
      16 * r₀ < r₀ ^ 2).trans_le ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 10)).trans hr10)
  have hM_le_n : M ≤ depth3N :=
    (hM_hi.trans (by omega : 2 * r₀ ≤ L)).trans
      ((Nat.log_le_self 2 testN).trans Nat.lt_two_pow_self.le)
  have hdiv_pos : 1 ≤ depth3N / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv_le_R : depth3N / M ≤ depth3R := by
    have := Nat.div_le_div_left (a := depth3N) (by omega : 4 ≤ M) (by decide : 0 < 4)
    have hR4 : depth3N / 4 = depth3R := by
      rw [← depth3R_mul_four.1, Nat.mul_div_cancel _ (by decide)]
    omega
  have hratio_le : redundancyRatio depth3N depth3R ≤ 2 * M := by
    dsimp only [redundancyRatio, effRedundancy]
    rw [max_eq_right hdiv_pos, min_eq_right hdiv_le_R, max_eq_left hdiv_pos]
    refine Nat.div_le_of_le_mul ((Nat.lt_mul_div_succ depth3N (b := M) (by omega)).le.trans ?_)
    calc M * (depth3N / M + 1) ≤ M * (2 * (depth3N / M)) := Nat.mul_le_mul_left M (by omega)
      _ = depth3N / M * (2 * M) := by
          rw [Nat.mul_left_comm M 2, ← Nat.mul_assoc, Nat.mul_comm (2 * M)]
  have hiter : Nat.iterLog 2 depth3U = L + 1 := by
    change Nat.log 2 (Nat.log 2 ((2 ^ testN) ^ 2)) = L + 1
    rw [← Nat.pow_mul, Nat.log_pow Nat.one_lt_two,
      Nat.log_mul_base Nat.one_lt_two (by have := sublinearRegime.two_le_n; omega)]
  rw [canonicalSchedule_depth]
  have h2 := two_le_treeDepth depth3U (redundancyRatio depth3N depth3R)
  have hle := iterLog_treeDepth_le (U := depth3U) depth3Regime.one_le_redundancyRatio
  by_contra hlt
  rw [show treeDepth depth3U (redundancyRatio depth3N depth3R) = 2 by omega, hiter] at hle; omega

private theorem depth3One_le_depth : 1 ≤ depth3Sched.depth :=
  Nat.one_le_of_lt depth3Sched.two_le_depth

private def testValNz : Fin depth3Sched.valBound :=
  ⟨1, by rw [canonicalSchedule_valBound depth3Regime]; change 1 < 2 ^ 64; decide⟩

private abbrev testDom0 : Finset (Fin depth3Sched.paddedUniv) :=
  depth3Sched.paddedDom depth3Sched.initPaddedDict

private theorem testCard0 : testDom0.card = depth3Sched.cap := by
  rw [testDom0, depth3Sched.paddedDom_initPaddedDict, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private theorem testSeeds0_exists :
    ∃ seeds : depth3Sched.SeedAssignment, seeds.AllGoodSeeds testDom0 :=
  depth3Sched.exists_allGoodSeeds (canonicalSchedule_concentrationReady depth3Regime) (by
    rw [testCard0, depth3Sched.nLow_zero_eq, depth3Sched.nHigh_zero_eq]
    exact ⟨Nat.sub_le _ _, le_rfl⟩)

private noncomputable def testSeeds0 : depth3Sched.SeedAssignment := testSeeds0_exists.choose
private theorem testSeeds0_good : testSeeds0.AllGoodSeeds testDom0 := testSeeds0_exists.choose_spec

private noncomputable abbrev testSL0 : Fin depth3Sched.paddedUniv → ℕ :=
  TreeSchedule.canonicalStoreLvl testSeeds0 testDom0 testSeeds0_good

private theorem testWaitKey_exists :
    ∃ z : Fin depth3Sched.paddedUniv,
      z ∈ testDom0 ∧ testSL0 z = 1 ∧
      depth3Sched.nLow 1 < #(testSeeds0.activeAt testDom0 1 depth3One_le_depth
        (testSeeds0.nodeAt 1 depth3One_le_depth z)) := by
  have hcr := canonicalSchedule_concentrationReady depth3Regime
  have hnlow_lt : ∀ {ℓ}, 1 ≤ ℓ → ℓ ≤ depth3Sched.depth →
      depth3Sched.nLow ℓ < depth3Sched.nFloor ℓ := fun {ℓ} h1 hℓ => by
    have hd_pos : 1 ≤ depth3Sched.delta ℓ := by
      rw [canonicalSchedule_delta_eq depth3Regime ℓ, delta, Nat.le_nthRoot_iff (by decide)]
      exact (by decide : 1 ^ 3 ≤ 6 ^ 2).trans
        (Nat.pow_le_pow_left
          (canonicalSchedule_nFloor_eq depth3Regime ℓ ▸ hcr.six_le_nFloor ℓ hℓ) 2)
    have := depth3Sched.delta_lt_nFloor ℓ h1 hℓ
    simp only [TreeSchedule.nLow, Nat.ne_of_gt h1, ↓reduceIte]; omega
  obtain ⟨u₁, hu₁⟩ :
      ∃ u₁, depth3Sched.nFloor 1 ≤ #(testSeeds0.activeAt testDom0 1 depth3One_le_depth u₁) := by
    by_contra! hlt
    have hsum := Finset.sum_lt_sum_of_nonempty
      (⟨⟨0, depth3Sched.numNodes_pos 1⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin (depth3Sched.numNodes 1))).Nonempty) fun u₁ _ => hlt u₁
    simp only [TreeSchedule.SeedAssignment.activeAt] at hsum
    rw [← Finset.card_eq_sum_card_fiberwise (f := testSeeds0.nodeAt 1 depth3One_le_depth)
      (s := testDom0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      testCard0, ← depth3Sched.nFloor_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, depth3Sched.numNodes_succ 0, depth3Sched.numNodes_zero, Nat.one_mul,
      TreeSchedule.branchFactor] at hsum
    have : 2 ^ depth3Sched.branchBits 0 * depth3Sched.nFloor 1 ≤ depth3Sched.nFloor 0 :=
      depth3Sched.nFloor_step_le 0 (by have := depth3Sched.two_le_depth; omega)
    omega
  have hpart : #((testSeeds0.activeAt testDom0 1 depth3One_le_depth u₁).filter
      fun x => testSL0 x = 1) + 2 ^ depth3Sched.branchBits 1 * depth3Sched.nLow 2 =
      #(testSeeds0.activeAt testDom0 1 depth3One_le_depth u₁) :=
    (TreeSchedule.validStoreLvl_canonicalStoreLvl testSeeds0 testDom0
      testSeeds0_good).card_filter_eq_one_add u₁
  have hmul_lt := (Nat.mul_lt_mul_of_pos_left (hnlow_lt (by decide) depth3Sched.two_le_depth)
    (Nat.two_pow_pos _)).trans_le (depth3Sched.nFloor_step_le 1 depth3Sched.two_le_depth)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp
    (by omega : 0 < #((testSeeds0.activeAt testDom0 1 depth3One_le_depth u₁).filter
      fun x => testSL0 x = 1))
  obtain ⟨⟨hzS, hnz⟩, hz1⟩ := (Finset.mem_filter.mp hz).imp
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mp id
  exact ⟨z, hzS, hz1, by rw [hnz]; exact (hnlow_lt le_rfl depth3One_le_depth).trans_le hu₁⟩

private noncomputable def testWaitKey : Fin depth3Sched.paddedUniv := testWaitKey_exists.choose
private theorem testWaitKey_spec : testWaitKey ∈ testDom0 ∧ testSL0 testWaitKey = 1 ∧
    depth3Sched.nLow 1 < #(testSeeds0.activeAt testDom0 1 depth3One_le_depth
      (testSeeds0.nodeAt 1 depth3One_le_depth testWaitKey)) := testWaitKey_exists.choose_spec

private theorem testLeafKey_exists :
    ∃ z : Fin depth3Sched.paddedUniv,
      z ∈ testSeeds0.activeAt testDom0 depth3Sched.depth le_rfl
        (testSeeds0.nodeAt depth3Sched.depth le_rfl testWaitKey) ∧
      testSL0 z = depth3Sched.depth := by
  have hvsl := TreeSchedule.validStoreLvl_canonicalStoreLvl testSeeds0 testDom0 testSeeds0_good
  obtain ⟨z, hz⟩ := Finset.card_pos.mp
    (by rw [hvsl.leaf_card (testSeeds0.nodeAt depth3Sched.depth le_rfl testWaitKey)]
        exact depth3Sched.nLow_pos le_rfl : 0 < _)
  exact ⟨z, Finset.mem_filter.mp hz⟩

private noncomputable def testLeafKey : Fin depth3Sched.paddedUniv := testLeafKey_exists.choose
private theorem testLeafKey_spec :
    testLeafKey ∈ testSeeds0.activeAt testDom0 depth3Sched.depth le_rfl
      (testSeeds0.nodeAt depth3Sched.depth le_rfl testWaitKey) ∧
    testSL0 testLeafKey = depth3Sched.depth := testLeafKey_exists.choose_spec

private theorem testLeafKey_nodeAt (j : ℕ) (hj : j ≤ depth3Sched.depth) :
    testSeeds0.nodeAt j hj testLeafKey = testSeeds0.nodeAt j hj testWaitKey := by
  rw [← testSeeds0.ancestorAt_nodeAt hj le_rfl testLeafKey,
    (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp testLeafKey_spec.1).2,
    testSeeds0.ancestorAt_nodeAt hj le_rfl testWaitKey]

private theorem testSeeds0_good_erase {z : Fin depth3Sched.paddedUniv} (hz : z ∈ testDom0)
    (hnode : ∀ j (hj : j ≤ depth3Sched.depth),
      testSeeds0.nodeAt j hj z = testSeeds0.nodeAt j hj testWaitKey) :
    testSeeds0.AllGoodSeeds (testDom0.erase z) := by
  refine (testSeeds0.allGoodSeeds_erase_iff testSeeds0_good hz).mpr ⟨?_, fun j hj1 hj => ?_⟩
  · rw [Finset.card_erase_of_mem hz, testCard0, depth3Sched.nLow_zero_eq]
  · rw [hnode j hj]
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact testWaitKey_spec.2.2
    · have hpart : #((testSeeds0.activeAt testDom0 j hj
          (testSeeds0.nodeAt j hj testWaitKey)).filter fun x => testSL0 x < j) +
          depth3Sched.nLow j =
          #(testSeeds0.activeAt testDom0 j hj (testSeeds0.nodeAt j hj testWaitKey)) :=
        (TreeSchedule.validStoreLvl_canonicalStoreLvl testSeeds0 testDom0
          testSeeds0_good).card_filter_lt_add_nLow hj2 hj (testSeeds0.nodeAt j hj testWaitKey)
      have hpos : 0 < #((testSeeds0.activeAt testDom0 j hj
          (testSeeds0.nodeAt j hj testWaitKey)).filter fun x => testSL0 x < j) :=
        Finset.card_pos.mpr ⟨testWaitKey, Finset.mem_filter.mpr
          ⟨TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨testWaitKey_spec.1, rfl⟩,
            by rw [testWaitKey_spec.2.1]; omega⟩⟩
      omega

private noncomputable def testOtherKey : Fin depth3Sched.paddedUniv :=
  have hnum1 : 2 ≤ depth3Sched.numNodes 1 := by
    rw [depth3Sched.numNodes_succ 0, depth3Sched.numNodes_zero, Nat.one_mul,
      TreeSchedule.branchFactor]
    exact Nat.pow_le_pow_right Nat.two_pos
      (depth3Sched.branchBits_pos 0 (by have := depth3Sched.two_le_depth; omega))
  (testSeeds0.levelCoordEquiv 1 le_rfl depth3One_le_depth).symm
    ⟨if (testSeeds0.nodeAt 1 depth3One_le_depth testWaitKey).val = 0 then ⟨1, by omega⟩
      else ⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, depth3Sched.quotUniv_pos 1⟩⟩

private theorem testOther_off_subtree {ℓ₀ : ℕ} (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ depth3Sched.depth)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ depth3Sched.depth) :
    ¬ depth3Sched.InSubtree ℓ₀ (testSeeds0.nodeAt ℓ₀ hℓ₀ testWaitKey) ℓ
        (testSeeds0.nodeAt ℓ hℓ testOtherKey) ∧
      ∀ hlt₀ : ℓ < ℓ₀, testSeeds0.nodeAt ℓ hℓ testOtherKey ≠
        depth3Sched.ancestorAt hlt₀.le (testSeeds0.nodeAt ℓ₀ hℓ₀ testWaitKey) := by
  have h1_other : testSeeds0.nodeAt 1 depth3One_le_depth testOtherKey ≠
      testSeeds0.nodeAt 1 depth3One_le_depth testWaitKey := fun h => by
    rw [← testSeeds0.levelCoordEquiv_node le_rfl depth3One_le_depth testOtherKey] at h
    dsimp only [testOtherKey] at h; rw [Equiv.apply_symm_apply] at h; dsimp only at h
    split_ifs at h with h0
    · have := congrArg Fin.val h; dsimp only at this; omega
    · exact h0 (congrArg Fin.val h).symm
  refine ⟨fun ⟨hℓ₀_le, hanc⟩ => h1_other ?_, fun hlt₀ heq => h1_other ?_⟩
  · have h1' := depth3Sched.ancestorAt_trans h1₀ hℓ₀_le (testSeeds0.nodeAt ℓ hℓ testOtherKey)
    rw [hanc, testSeeds0.ancestorAt_nodeAt h1₀ hℓ₀, testSeeds0.ancestorAt_nodeAt] at h1'
    exact h1'.symm
  · have h1' := depth3Sched.ancestorAt_trans h1 hlt₀.le (testSeeds0.nodeAt ℓ₀ hℓ₀ testWaitKey)
    rw [← heq, testSeeds0.ancestorAt_nodeAt, testSeeds0.ancestorAt_nodeAt] at h1'
    exact h1'

/-- Concrete non-vacuous boundary witness on `depth3Sched` exercising `rehashSubtreeDelete` and
`rehashSubtreeInsert` across every splice level `ℓ₀ ≤ depth3Sched.depth` (`ℓ₀ = 0, 1, 2, 3`),
covering both reachable `2 ≤ ℓ₀` deletion branches (pop-and-promote on `zLeaf` and waiting-list
deletion on `zWait`), non-zero reinsertion (`st_il ≠ st0`), and untouched locality across root,
level-`2` inner (`2 < depth3Sched.depth`), and leaf tiers. -/
theorem localized_rehash_boundaries
    (scheme : DynamicMatching.Scheme
      (2 ^ depth3Sched.idBits depth3Sched.depth) (depth3Sched.nLow depth3Sched.depth)) :
    3 ≤ depth3Sched.depth ∧
    ∃ (st0 : depth3Sched.TreeState)
      (zLeaf zWait otherKey : Fin depth3Sched.paddedUniv) (vNz : Fin depth3Sched.valBound),
      vNz.val ≠ 0 ∧
      ∀ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ depth3Sched.depth),
        let u₀ := st0.seeds.nodeAt ℓ₀ hℓ₀ zWait
        let rO := st0.seeds.nodeAt 1 (Nat.one_le_of_lt depth3Sched.two_le_depth) otherKey
        let iO := st0.seeds.nodeAt 2 depth3Sched.two_le_depth otherKey
        let lO := st0.seeds.nodeAt depth3Sched.depth le_rfl otherKey
        let untouched (st' : depth3Sched.TreeState) : Prop :=
          st'.roots rO = st0.roots rO ∧
          st'.inner 2 le_rfl three_le_depth3Sched_depth iO =
            st0.inner 2 le_rfl three_le_depth3Sched_depth iO ∧
          st'.leaves lO = st0.leaves lO
        ∃ (st_dl st_il st_dw : depth3Sched.TreeState),
          (∀ h2₀ : 2 ≤ ℓ₀,
            (st0.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st0.seeds.idAt ℓ₀ (by omega) hℓ₀ zLeaf) = none ∧
            (st0.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st0.seeds.idAt ℓ₀ (by omega) hℓ₀ zWait) =
              some (st0.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) zWait)) ∧
          st0.rawQuery scheme zLeaf = some ⟨0, depth3Sched.val_pos⟩ ∧
          st_dl.rawQuery scheme zLeaf = none ∧
          st_il.rawQuery scheme zLeaf = some vNz ∧
          st_il ≠ st0 ∧
          st_dw.rawQuery scheme zWait = none ∧
          (1 ≤ ℓ₀ → untouched st_dl ∧ untouched st_il ∧ untouched st_dw) := by
  let st0 := depth3Sched.buildTreeFromSeeds scheme depth3Sched.initPaddedDict depth3Sched.cap
    testSeeds0 testSeeds0_good
  have hwf0 := depth3Sched.wellFormedPadded_buildTreeFromSeeds scheme depth3Sched.initPaddedDict
    depth3Sched.cap testSeeds0 testSeeds0_good
  have hsd0 : st0.seeds = testSeeds0 := depth3Sched.seeds_buildTreeFromSeeds ..
  refine ⟨three_le_depth3Sched_depth, st0, testLeafKey, testWaitKey, testOtherKey, testValNz,
    by decide, fun ℓ₀ hℓ₀ => ?_⟩
  intro u₀ rO iO lO untouched
  have hu₀_eq : u₀ = testSeeds0.nodeAt ℓ₀ hℓ₀ testWaitKey := by dsimp only [u₀]; rw [hsd0]
  have hleaf_mem := (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp testLeafKey_spec.1).1
  have hloc : ∀ {z}, z ∈ testDom0 →
      (∀ j (hj : j ≤ depth3Sched.depth),
        testSeeds0.nodeAt j hj z = testSeeds0.nodeAt j hj testWaitKey) →
      ∃ seeds' : depth3Sched.SeedAssignment,
        (∀ j hj w, ¬ depth3Sched.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st0.seeds.seed j hj w) ∧
        seeds'.AllGoodSeeds (testDom0.erase z) := fun {z} hz hnode => by
    have hg := testSeeds0_good_erase hz hnode
    simpa only [hsd0, hu₀_eq] using TreeSchedule.exists_allGoodSeeds_localized
      (canonicalSchedule_concentrationReady depth3Regime) testSeeds0 testSeeds0_good hg.1 hℓ₀
      (testSeeds0.nodeAt ℓ₀ hℓ₀ testWaitKey)
      (fun x => (eq_or_ne x z).elim (fun h => Or.inr (by rw [h, hnode ℓ₀ hℓ₀]))
        fun h => Or.inl (by simp [h]))
      (fun j hj => hg.2 j (hj.le.trans hℓ₀) _)
  obtain ⟨s_dl, hout_dl, hgood_dl⟩ := hloc hleaf_mem testLeafKey_nodeAt
  obtain ⟨s_dw, hout_dw, hgood_dw⟩ := hloc testWaitKey_spec.1 fun _ _ => rfl
  let st_dl := st0.rehashSubtreeDelete hwf0 testLeafKey hleaf_mem hℓ₀ u₀
    (by rw [hu₀_eq, hsd0, testLeafKey_nodeAt]) s_dl hout_dl hgood_dl
  have hsp_dl := st0.rehashSubtreeDelete_spec hwf0 testLeafKey hleaf_mem hℓ₀ u₀
    (by rw [hu₀_eq, hsd0, testLeafKey_nodeAt]) s_dl hout_dl hgood_dl
  have hwf_dl := hsp_dl.wellFormedPadded.choose_spec
  have hnode_il : st_dl.seeds.nodeAt ℓ₀ hℓ₀ testLeafKey = u₀ := by
    rw [hsp_dl.seeds, hu₀_eq]
    exact (TreeSchedule.SeedAssignment.primCoordAt_congr_ancestors hℓ₀ _
      (fun j hj => hsd0 ▸ hout_dl j (hj.le.trans hℓ₀) _ fun ⟨hg, _⟩ => by omega)
      testLeafKey).1.mpr (testLeafKey_nodeAt ℓ₀ hℓ₀)
  have hgood_il : testSeeds0.AllGoodSeeds (Insert.insert testLeafKey
      (depth3Sched.paddedDom (Function.update depth3Sched.initPaddedDict testLeafKey none))) := by
    rw [depth3Sched.paddedDom_update_none, Finset.insert_erase hleaf_mem]; exact testSeeds0_good
  let st_il := st_dl.rehashSubtreeInsert hwf_dl testLeafKey
    (by rw [depth3Sched.paddedDom_update_none]; exact Finset.notMem_erase _ _) testValNz hℓ₀ u₀
    hnode_il testSeeds0 (fun j hj w h => by rw [hsp_dl.seeds, hout_dl j hj w h, hsd0]) hgood_il
  have hsp_il := st_dl.rehashSubtreeInsert_spec hwf_dl testLeafKey
    (by rw [depth3Sched.paddedDom_update_none]; exact Finset.notMem_erase _ _) testValNz hℓ₀ u₀
    hnode_il testSeeds0 (fun j hj w h => by rw [hsp_dl.seeds, hout_dl j hj w h, hsd0]) hgood_il
  let st_dw := st0.rehashSubtreeDelete hwf0 testWaitKey testWaitKey_spec.1 hℓ₀ u₀ rfl
    s_dw hout_dw hgood_dw
  have hsp_dw := st0.rehashSubtreeDelete_spec hwf0 testWaitKey testWaitKey_spec.1 hℓ₀ u₀ rfl
    s_dw hout_dw hgood_dw
  have hq0 : st0.rawQuery scheme testLeafKey = some ⟨0, depth3Sched.val_pos⟩ := by
    rw [st0.rawQuery_eq hwf0 testLeafKey]
    have hmem := (depth3Sched.mem_paddedDom_iff depth3Sched.initPaddedDict testLeafKey).mp hleaf_mem
    dsimp only [TreeSchedule.initPaddedDict] at hmem ⊢
    split_ifs with h
    · rfl
    · rw [ite_eq_right h] at hmem; exact absurd hmem (by simp)
  have hq_il : st_il.rawQuery scheme testLeafKey = some testValNz := by
    rw [st_il.rawQuery_eq hsp_il.wellFormedPadded.choose_spec testLeafKey, Function.update_self]
  refine ⟨st_dl, st_il, st_dw, fun h2₀ => ⟨?_, ?_⟩, hq0,
    by rw [st_dl.rawQuery_eq hwf_dl testLeafKey, Function.update_self],
    hq_il, fun heq => ?_,
    by rw [st_dw.rawQuery_eq hsp_dw.wellFormedPadded.choose_spec testWaitKey, Function.update_self],
    fun h1₀ => ?_⟩
  · by_contra hne
    obtain ⟨_, hlk⟩ := Option.ne_none_iff_exists'.mp hne
    have hsl := (hwf0.nodeWait_lookup_some h2₀ hℓ₀
      (by rw [hu₀_eq, hsd0]
          exact TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
            ⟨hleaf_mem, testLeafKey_nodeAt ℓ₀ hℓ₀⟩) hlk).1
    change testSL0 testLeafKey < ℓ₀ at hsl
    rw [testLeafKey_spec.2] at hsl; omega
  · refine hwf0.wait_lookup_eq ℓ₀ h2₀ hℓ₀ u₀ testWaitKey
      (by rw [hu₀_eq, hsd0]
          exact TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨testWaitKey_spec.1, rfl⟩) ?_
    change testSL0 testWaitKey < ℓ₀
    rw [testWaitKey_spec.2.1]; omega
  · have hv := congrArg Fin.val (Option.some.inj
      (hq_il.symm.trans ((congrArg (fun s => s.rawQuery scheme testLeafKey) heq).trans hq0)))
    dsimp only [testValNz] at hv; omega
  · obtain ⟨hns_r, hna_r⟩ := testOther_off_subtree h1₀ hℓ₀ le_rfl depth3One_le_depth
    obtain ⟨hns_i, hna_i⟩ := testOther_off_subtree h1₀ hℓ₀ (by decide) depth3Sched.two_le_depth
    have hns_l := (testOther_off_subtree h1₀ hℓ₀ depth3One_le_depth le_rfl).1
    rw [← hu₀_eq, ← hsd0] at hns_r hna_r hns_i hna_i hns_l
    have mkU : ∀ {a b d s}, TreeSchedule.TreeState.SplicePost scheme a b d ℓ₀ u₀ s →
        b.roots rO = a.roots rO ∧
        b.inner 2 le_rfl three_le_depth3Sched_depth iO =
          a.inner 2 le_rfl three_le_depth3Sched_depth iO ∧
        b.leaves lO = a.leaves lO :=
      fun hsp => ⟨hsp.untouched_roots _ hns_r hna_r,
        hsp.untouched_inner le_rfl three_le_depth3Sched_depth _ hns_i hna_i,
        hsp.untouched_leaves _ hns_l⟩
    have hdl := mkU hsp_dl
    have hil := mkU hsp_il
    exact ⟨hdl, ⟨hil.1.trans hdl.1, hil.2.1.trans hdl.2.1, hil.2.2.trans hdl.2.2⟩, mkU hsp_dw⟩

/-- Concrete failing-seed witness: inserting a level-`2` ID-colliding key into a `WellFormedPadded`
`depth3Sched` state breaks `AllGoodSeeds`, ruling out the normal-path seed-preservation branch of
`rawInsertFresh` and producing an unconditional `LocalizedSubtreeRepair` instance. -/
theorem failing_seed_localized_repair
    (scheme : DynamicMatching.Scheme
      (2 ^ depth3Sched.idBits depth3Sched.depth) (depth3Sched.nLow depth3Sched.depth)) :
    ∃ (st_base : depth3Sched.TreeState) (d_del : depth3Sched.PaddedDict)
      (collKey : Fin depth3Sched.paddedUniv) (vNz : Fin depth3Sched.valBound),
      (∃ sl, st_base.WellFormedPadded scheme d_del sl) ∧
      collKey ∉ depth3Sched.paddedDom d_del ∧
      ¬ st_base.seeds.AllGoodSeeds (Insert.insert collKey (depth3Sched.paddedDom d_del)) ∧
      let st_rep := st_base.rawInsertFresh (canonicalSchedule_concentrationReady depth3Regime)
        scheme collKey vNz
      st_rep.rawQuery scheme collKey = some vNz ∧
      st_rep.seeds ≠ st_base.seeds ∧
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ depth3Sched.depth),
        TreeSchedule.TreeState.LocalizedSubtreeRepair st_base st_rep
          (Insert.insert collKey (depth3Sched.paddedDom d_del)) collKey ℓ₀ hℓ₀ := by
  let d_del := Function.update depth3Sched.initPaddedDict testWaitKey none
  have hgood_del : testSeeds0.AllGoodSeeds (depth3Sched.paddedDom d_del) :=
    depth3Sched.paddedDom_update_none .. ▸ testSeeds0_good_erase testWaitKey_spec.1 (fun _ _ => rfl)
  let st_base := depth3Sched.buildTreeFromSeeds scheme d_del (depth3Sched.cap - 1)
    testSeeds0 hgood_del
  have hwf_base := depth3Sched.wellFormedPadded_buildTreeFromSeeds scheme d_del
    (depth3Sched.cap - 1) testSeeds0 hgood_del
  have hsd_base : st_base.seeds = testSeeds0 := depth3Sched.seeds_buildTreeFromSeeds ..
  have hq2 : 2 ≤ depth3Sched.quotUniv 2 := by
    have h4 := four_mul_branchBits_add_idBits_succ_le
      (Nat.le_of_add_right_le (canonical_cumBranchBits_add_seventeen_le depth3Regime
        (by rw [← canonicalSchedule_depth depth3Regime]; exact depth3Sched.two_le_depth)))
      (canonicalSchedule_nFloor_eq depth3Regime 2 ▸
        depth3Sched.nFloor_pos 2 depth3Sched.two_le_depth)
    have hrem1 : 1 ≤ depth3Sched.remBits 1 := by
      have hbp := depth3Sched.branchBits_pos 1 depth3Sched.two_le_depth
      rw [canonicalSchedule_branchBits] at hbp
      dsimp only [TreeSchedule.remBits]
      rw [canonicalSchedule_idBits_eq, canonicalSchedule_idBits_eq,
        canonicalSchedule_branchBits]; omega
    rw [depth3Sched.quotUniv_succ_of_pos le_rfl]
    exact (by decide : 2 ≤ 1 * 2 ^ 1).trans
      (Nat.mul_le_mul (depth3Sched.quotUniv_pos 1) (Nat.pow_le_pow_right Nat.two_pos hrem1))
  let e := testSeeds0.levelCoordEquiv 2 (by decide) depth3Sched.two_le_depth
  let q := testSeeds0.quotAt 2 (by decide) depth3Sched.two_le_depth testLeafKey
  let q' : Fin (depth3Sched.quotUniv 2) :=
    if q.val = 0 then ⟨1, hq2⟩ else ⟨0, depth3Sched.quotUniv_pos 2⟩
  let collKey := e.symm ⟨testSeeds0.nodeAt 2 depth3Sched.two_le_depth testLeafKey,
    testSeeds0.idAt 2 (by decide) depth3Sched.two_le_depth testLeafKey, q'⟩
  have heq := e.apply_symm_apply ⟨testSeeds0.nodeAt 2 depth3Sched.two_le_depth testLeafKey,
    testSeeds0.idAt 2 (by decide) depth3Sched.two_le_depth testLeafKey, q'⟩
  have hnode : testSeeds0.nodeAt 2 depth3Sched.two_le_depth collKey =
      testSeeds0.nodeAt 2 depth3Sched.two_le_depth testLeafKey := by
    rw [← testSeeds0.levelCoordEquiv_node (by decide) depth3Sched.two_le_depth collKey]
    exact congrArg TreeSchedule.LevelCoord.node heq
  have hid : testSeeds0.idAt 2 (by decide) depth3Sched.two_le_depth collKey =
      testSeeds0.idAt 2 (by decide) depth3Sched.two_le_depth testLeafKey := congrArg (·.id) heq
  have hne : collKey ≠ testLeafKey := fun h => by
    have hqq : q' = q :=
      (congrArg TreeSchedule.LevelCoord.quot heq).symm.trans (congrArg (fun x => (e x).quot) h)
    dsimp only [q'] at hqq; split_ifs at hqq with h0
    · have := congrArg Fin.val hqq; dsimp only at this; omega
    · exact h0 (congrArg Fin.val hqq).symm
  have hleaf_mem_del : testLeafKey ∈ depth3Sched.paddedDom d_del := by
    rw [depth3Sched.paddedDom_update_none, Finset.mem_erase]
    refine ⟨fun h => ?_, (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp testLeafKey_spec.1).1⟩
    have hsl := congrArg testSL0 h
    rw [testLeafKey_spec.2, testWaitKey_spec.2.1] at hsl
    have := depth3Sched.two_le_depth; omega
  have hfresh : collKey ∉ depth3Sched.paddedDom d_del := fun hmem =>
    hne (testSeeds0.injOn_idAt_activeAt hgood_del (by decide) depth3Sched.two_le_depth _
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hmem, hnode⟩)
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hleaf_mem_del, rfl⟩) hid)
  have hnot_good :
      ¬ testSeeds0.AllGoodSeeds (Insert.insert collKey (depth3Sched.paddedDom d_del)) :=
    fun hgood => hne (testSeeds0.injOn_idAt_activeAt hgood (by decide) depth3Sched.two_le_depth _
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨Finset.mem_insert_self .., hnode⟩)
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
        ⟨Finset.mem_insert_of_mem hleaf_mem_del, rfl⟩) hid)
  have hcard : depth3Sched.nLow 0 ≤ #(Insert.insert collKey (depth3Sched.paddedDom d_del)) ∧
      #(Insert.insert collKey (depth3Sched.paddedDom d_del)) ≤ depth3Sched.nHigh 0 := by
    rw [Finset.card_insert_of_notMem hfresh, depth3Sched.paddedDom_update_none,
      Finset.card_erase_of_mem testWaitKey_spec.1, testCard0,
      depth3Sched.nLow_zero_eq, depth3Sched.nHigh_zero_eq]
    have := depth3Sched.two_le_cap; omega
  obtain ⟨_, hbranch, _, hwf_rep⟩ := st_base.wellFormedPadded_rawInsertFresh
    (canonicalSchedule_concentrationReady depth3Regime) hwf_base hfresh testValNz hcard
  have hseeds_ne :
      (st_base.rawInsertFresh (canonicalSchedule_concentrationReady depth3Regime)
        scheme collKey testValNz).seeds ≠ st_base.seeds := fun heq => by
    have hg := hwf_rep.goodSeeds
    rw [heq, hsd_base, depth3Sched.paddedDom_update_some] at hg
    exact hnot_good hg
  exact ⟨st_base, d_del, collKey, testValNz, ⟨_, hwf_base⟩, hfresh, hsd_base ▸ hnot_good,
    by rw [TreeSchedule.TreeState.rawQuery_eq hwf_rep collKey, Function.update_self],
    hseeds_ne, hbranch.resolve_left hseeds_ne⟩

/-- Concrete non-vacuity check on `depth3Sched` exercising all five `PathCheck` characterizations
across deletion (`st0`, `testWaitKey ∈ paddedDom d0`) and insertion (`st1`,
`testWaitKey ∉ paddedDom d1`). -/
theorem pathCheck_equivalences_on_depth3Sched
    (scheme : DynamicMatching.Scheme
      (2 ^ depth3Sched.idBits depth3Sched.depth) (depth3Sched.nLow depth3Sched.depth)) :
    ∃ (st0 : depth3Sched.TreeState) (d0 : depth3Sched.PaddedDict)
      (sl0 : Fin depth3Sched.paddedUniv → ℕ) (z : Fin depth3Sched.paddedUniv),
      st0.WellFormedPadded scheme d0 sl0 ∧ z ∈ depth3Sched.paddedDom d0 ∧
      ¬ TreeSchedule.TreeState.hasBadSeedOn st0.seeds ((depth3Sched.paddedDom d0).erase z)
          depth3Sched.depth ∧
      ¬ TreeSchedule.TreeState.hasBadSeedOn st0.seeds ((depth3Sched.paddedDom d0).erase z) 1 ∧
      (st0.roots (st0.seeds.nodeAt 1 (Nat.one_le_of_lt depth3Sched.two_le_depth)
        z)).table.tableMeta.dom.card + depth3Sched.branchFactor 1 * depth3Sched.nLow 2 ≠
        depth3Sched.nLow 1 ∧
      ∃ (st1 : depth3Sched.TreeState) (d1 : depth3Sched.PaddedDict)
        (sl1 : Fin depth3Sched.paddedUniv → ℕ),
        st1.WellFormedPadded scheme d1 sl1 ∧ z ∉ depth3Sched.paddedDom d1 ∧
        (st1.roots (st1.seeds.nodeAt 1 (Nat.one_le_of_lt depth3Sched.two_le_depth)
          z)).table.tableMeta.dom.card ≠ depth3Sched.tableCap 1 ∧
        (¬ ∃ y ∈ st1.seeds.activeAt (depth3Sched.paddedDom d1) 2 depth3Sched.two_le_depth
              (st1.seeds.nodeAt 2 depth3Sched.two_le_depth z),
            st1.seeds.idAt 2 (by decide) depth3Sched.two_le_depth y =
              st1.seeds.idAt 2 (by decide) depth3Sched.two_le_depth z) ∧
        (st1.nodeWait 3 (by decide) three_le_depth3Sched_depth
          (st1.seeds.nodeAt 3 three_le_depth3Sched_depth z)).dom.card ≠ depth3Sched.waitCap 3 := by
  let d0 := depth3Sched.initPaddedDict
  let st0 := depth3Sched.buildTreeFromSeeds scheme d0 depth3Sched.cap testSeeds0 testSeeds0_good
  have hwf0 := depth3Sched.wellFormedPadded_buildTreeFromSeeds scheme d0
    depth3Sched.cap testSeeds0 testSeeds0_good
  have hgood_del : testSeeds0.AllGoodSeeds ((depth3Sched.paddedDom d0).erase testWaitKey) :=
    testSeeds0_good_erase testWaitKey_spec.1 (fun _ _ => rfl)
  have hnot_d0 : ¬ TreeSchedule.TreeState.hasBadSeedOn st0.seeds
      ((depth3Sched.paddedDom d0).erase testWaitKey) 0 := fun ⟨_, w, hbad⟩ =>
    hbad ((depth3Sched.seeds_buildTreeFromSeeds .. ▸ hgood_del.2 0 (Nat.zero_le _) w))
  have hroot_ne := mt (PathCheck.hasBadSeedOn_delete_zero_iff hwf0 testWaitKey_spec.1).mpr hnot_d0
  have hlt_depth1 : 1 < depth3Sched.depth :=
    Nat.lt_of_lt_of_le (by decide : 1 < 3) three_le_depth3Sched_depth
  have hsl_lt : testSL0 testWaitKey < 2 := by
    rw [testWaitKey_spec.2.1]
    decide
  have hlk := hwf0.wait_lookup_eq 2 le_rfl hlt_depth1
    (st0.seeds.nodeAt 2 hlt_depth1 testWaitKey) testWaitKey
    (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨testWaitKey_spec.1, rfl⟩) hsl_lt
  have hwait_mem : st0.seeds.idAt 2 (by omega) hlt_depth1 testWaitKey ∈
      (st0.nodeWait 2 le_rfl hlt_depth1 (st0.seeds.nodeAt 2 hlt_depth1 testWaitKey)).dom :=
    ((st0.nodeWait 2 le_rfl hlt_depth1
      (st0.seeds.nodeAt 2 hlt_depth1 testWaitKey)).isSome_lookup_iff
        (st0.seeds.idAt 2 (by omega) hlt_depth1 testWaitKey)).mp (by
      rw [hlk]
      rfl)
  have hnot_d1 : ¬ TreeSchedule.TreeState.hasBadSeedOn st0.seeds
      ((depth3Sched.paddedDom d0).erase testWaitKey) 1 :=
    mt (PathCheck.hasBadSeedOn_delete_mid_iff hwf0 testWaitKey_spec.1 le_rfl hlt_depth1).mp
      (Finset.card_ne_zero.mpr ⟨_, hwait_mem⟩)
  let d1 := Function.update d0 testWaitKey none
  have hdom1 : depth3Sched.paddedDom d1 = (depth3Sched.paddedDom d0).erase testWaitKey :=
    depth3Sched.paddedDom_update_none d0 testWaitKey
  have hgood1 : testSeeds0.AllGoodSeeds (depth3Sched.paddedDom d1) := hdom1 ▸ hgood_del
  let st1 := depth3Sched.buildTreeFromSeeds scheme d1 (depth3Sched.cap - 1) testSeeds0 hgood1
  have hwf1 := depth3Sched.wellFormedPadded_buildTreeFromSeeds scheme d1
    (depth3Sched.cap - 1) testSeeds0 hgood1
  have hsd1 : st1.seeds = testSeeds0 := depth3Sched.seeds_buildTreeFromSeeds ..
  have hz1 : testWaitKey ∉ depth3Sched.paddedDom d1 := hdom1 ▸ Finset.notMem_erase testWaitKey _
  have hgood_ins :
      st1.seeds.AllGoodSeeds (Insert.insert testWaitKey (depth3Sched.paddedDom d1)) := by
    rw [hsd1, hdom1, Finset.insert_erase testWaitKey_spec.1]
    exact testSeeds0_good
  have hnot_ins : ∀ j (hj : j ≤ depth3Sched.depth), ¬ TreeSchedule.TreeState.hasBadSeedOn
      st1.seeds (Insert.insert testWaitKey (depth3Sched.paddedDom d1)) j := fun j hj ⟨_, w, hb⟩ =>
    hb (hgood_ins.2 j hj w)
  have hins0 := mt (PathCheck.hasBadSeedOn_insert_zero_iff hwf1 hz1).mpr
    (hnot_ins 0 (Nat.zero_le _))
  have hins2 := mt (PathCheck.hasBadSeedOn_insert_pos_iff hwf1 hz1 (by decide)
    depth3Sched.two_le_depth fun j hj => hnot_ins j (hj.le.trans depth3Sched.two_le_depth)).mpr
    (hnot_ins 2 depth3Sched.two_le_depth)
  rw [not_or] at hins2
  exact ⟨st0, d0, _, testWaitKey, hwf0, testWaitKey_spec.1,
    PathCheck.not_hasBadSeedOn_delete_depth hwf0.goodSeeds testWaitKey, hnot_d1, hroot_ne,
    st1, d1, _, hwf1, hz1, hins0, hins2.1, fun heq => hins2.2 ⟨three_le_depth3Sched_depth, heq⟩⟩

end SubconstantTreeModel

end CslibFrontierTests
