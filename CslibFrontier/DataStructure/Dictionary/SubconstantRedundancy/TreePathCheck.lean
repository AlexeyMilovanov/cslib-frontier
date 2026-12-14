/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel

/-!
# Pure Path-Goodness Equivalences for Subconstant-Redundancy Path Checks

This module is an intermediate pure-model step toward `#5349` providing exact node-by-node
characterizations of `TreeSchedule.TreeState.hasBadSeedOn` under single-key padded deletions and
fresh insertions for Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou,
*Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Section 5]; [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)).

## Main results

* `PathCheck.hasBadSeedOn_delete_zero_iff`: root-level equivalence for `hasBadSeedOn` on
  `(paddedDom d).erase z`.
* `PathCheck.hasBadSeedOn_delete_mid_iff`: inner-level (`1 ≤ ℓ < depth`) equivalence for
  `hasBadSeedOn` on `(paddedDom d).erase z`.
* `PathCheck.not_hasBadSeedOn_delete_depth`: leaf-level `hasBadSeedOn` never holds under
  single-key deletion.
* `PathCheck.hasBadSeedOn_insert_zero_iff`: root-level equivalence for `hasBadSeedOn` on
  `insert x (paddedDom d)`.
* `PathCheck.hasBadSeedOn_insert_pos_iff`: positive-level (`1 ≤ ℓ ≤ depth`) equivalence for
  `hasBadSeedOn` on `insert x (paddedDom d)` via ID collision and waiting-list capacity checks.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy.PathCheck

open Cslib.DataStructure.Dictionary
open Finset

variable {P : TreeSchedule}

private theorem card_activeAt_erase_eq (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} {z : Fin P.paddedUniv} (hz : z ∈ S)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    #(seeds.activeAt (S.erase z) ℓ hℓ u) =
      if u = seeds.nodeAt ℓ hℓ z then #(seeds.activeAt S ℓ hℓ u) - 1
      else #(seeds.activeAt S ℓ hℓ u) := by
  rw [seeds.activeAt_erase S z hℓ u]
  by_cases hu : u = seeds.nodeAt ℓ hℓ z
  · subst hu
    rw [ite_eq_left rfl,
      card_erase_of_mem (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, rfl⟩)]
  · rw [ite_eq_right hu, erase_eq_of_notMem]
    intro hm
    exact hu (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hm).2.symm

private theorem card_activeAt_insert_eq (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} {x : Fin P.paddedUniv} (hx : x ∉ S)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    #(seeds.activeAt (insert x S) ℓ hℓ u) =
      if u = seeds.nodeAt ℓ hℓ x then #(seeds.activeAt S ℓ hℓ u) + 1
      else #(seeds.activeAt S ℓ hℓ u) := by
  rw [seeds.activeAt_insert S x hℓ u]
  split_ifs with hu
  · subst hu
    exact card_insert_of_notMem fun hm => hx (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hm).1
  · rfl

private theorem hasBadSeedOn_iff_of_changed {seeds : P.SeedAssignment}
    {S S' : Finset (Fin P.paddedUniv)} (hgood : seeds.AllGoodSeeds S) {k : Fin P.paddedUniv}
    (hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ y = k) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    TreeSchedule.TreeState.hasBadSeedOn seeds S' ℓ ↔
      ¬ P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ (seeds.nodeAt ℓ hℓ k))
          (seeds.primSetAt S' ℓ hℓ (seeds.nodeAt ℓ hℓ k)) :=
  ⟨fun ⟨hℓ', _, hw⟩ => TreeSchedule.TreeState.not_isGoodNodeSeed_at_changed hgood hdiff hℓ' hw,
   fun hbad => ⟨hℓ, seeds.nodeAt ℓ hℓ k, hbad⟩⟩

private theorem childNodeEquiv_nodeAt_childBranch (seeds : P.SeedAssignment) {m : ℕ}
    (hm : m + 1 ≤ P.depth) (z : Fin P.paddedUniv) :
    P.childNodeEquiv m (seeds.nodeAt m (Nat.le_of_succ_le hm) z,
      P.childBranch m (seeds.nodeAt (m + 1) hm z)) = seeds.nodeAt (m + 1) hm z := by
  rw [← seeds.parentNode_nodeAt hm z]
  exact P.childNodeEquiv_parent_branch m _

private theorem hasBadSeedOn_zero_iff_bounds (seeds : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) (u₀ : Fin (P.numNodes 0)) :
    TreeSchedule.TreeState.hasBadSeedOn seeds S' 0 ↔
      ¬ ∀ b : Fin (2 ^ P.branchBits 0),
          P.nLow 1 ≤ #(seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (P.childNodeEquiv 0 (u₀, b))) ∧
          #(seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (P.childNodeEquiv 0 (u₀, b))) ≤ P.nHigh 1 := by
  rcases hs0 : seeds.seed 0 (Nat.zero_le _) u₀ with ⟨r₀⟩
  have hbl (b : Fin (2 ^ P.branchBits 0)) :
      FeistelPerm.bucketLoad (P.routerRound 0 r₀) (seeds.primSetAt S' 0 (Nat.zero_le _) u₀) b =
        #(seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
          (P.childNodeEquiv 0 (u₀, b))) := by
    have h := (seeds.card_activeAt_one_eq_bucketLoad S' (P.childNodeEquiv 0 (u₀, b))
      (by rwa [P.parentNode_childNodeEquiv])).symm
    rwa [P.parentNode_childNodeEquiv, P.childBranch_childNodeEquiv] at h
  refine ⟨?_, fun hnot => ⟨Nat.zero_le _, u₀, ?_⟩⟩
  · rintro ⟨_, w, hbad⟩ hall
    rw [Subsingleton.elim w u₀, hs0] at hbad
    exact hbad fun b => hbl b ▸ hall b
  · rw [hs0]
    exact fun hall => hnot fun b => (hbl b).symm ▸ hall b

private theorem root_activeAt_one_eq
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (z : Fin P.paddedUniv)
    (h0lt : 0 < P.depth) (h1d : 1 ≤ P.depth) :
    (st.roots (st.seeds.nodeAt 1 h1d z)).table.tableMeta.dom.card +
        P.branchFactor 1 * P.nLow 2 =
      #(st.seeds.activeAt (P.paddedDom d) 1 h0lt (st.seeds.nodeAt 1 h0lt z)) ∧
      P.nLow 1 ≤ #(st.seeds.activeAt (P.paddedDom d) 1 h0lt (st.seeds.nodeAt 1 h0lt z)) ∧
      #(st.seeds.activeAt (P.paddedDom d) 1 h0lt (st.seeds.nodeAt 1 h0lt z)) ≤ P.nHigh 1 :=
  ⟨TreeSchedule.TreeState.card_root_dom_add_eq hwf (st.seeds.nodeAt 1 h1d z),
   st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := 1) h0lt _⟩

private theorem hasBadSeedOn_zero_iff_of_delta
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (z : Fin P.paddedUniv)
    (S' : Finset (Fin P.paddedUniv)) (f : ℕ → ℕ)
    (hcard : ∀ u₁ : Fin (P.numNodes 1),
      #(st.seeds.activeAt S' 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) u₁) =
        if u₁ = st.seeds.nodeAt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) z then
          f (#(st.seeds.activeAt (P.paddedDom d) 1
            (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) u₁))
        else #(st.seeds.activeAt (P.paddedDom d) 1
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) u₁)) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds S' 0 ↔
      ¬ (P.nLow 1 ≤ f (#(st.seeds.activeAt (P.paddedDom d) 1
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
          (st.seeds.nodeAt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) z))) ∧
        f (#(st.seeds.activeAt (P.paddedDom d) 1
          (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
          (st.seeds.nodeAt 1 (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) z))) ≤
          P.nHigh 1) := by
  have h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  set u₀ := st.seeds.nodeAt 0 (Nat.zero_le _) z
  rw [hasBadSeedOn_zero_iff_bounds st.seeds S' u₀]
  constructor
  · intro hnot ⟨hlo, hhi⟩
    apply hnot
    intro b
    rw [hcard]
    split_ifs with hb
    · rw [hb]
      exact ⟨hlo, hhi⟩
    · exact st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := 1) h0lt _
  · intro hbad hall
    apply hbad
    have hbd := hall (P.childBranch 0 (st.seeds.nodeAt 1 h0lt z))
    rwa [childNodeEquiv_nodeAt_childBranch st.seeds h0lt z, hcard, ite_eq_left rfl] at hbd

/-- Exact root-level characterization of `hasBadSeedOn` on a single-key deletion
`S' = (paddedDom d).erase z`: fails iff root table `u₁ = nodeAt 1 z` has minimum count
`nLow 1 - B_1 * nLow 2`. -/
theorem hasBadSeedOn_delete_zero_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds ((P.paddedDom d).erase z) 0 ↔
      (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) z)).table.tableMeta.dom.card
        + P.branchFactor 1 * P.nLow 2 = P.nLow 1 := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  obtain ⟨hcard_z, hlo_z, hhi_z⟩ := root_activeAt_one_eq hwf z h0lt h1d
  rw [hasBadSeedOn_zero_iff_of_delta hwf z ((P.paddedDom d).erase z) (· - 1)
    (fun u₁ => card_activeAt_erase_eq st.seeds hz (ℓ := 1) h0lt u₁)]
  have hpos := P.nLow_pos h1d
  omega

private theorem nodeWait_dom_card_and_bounds
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {k : ℕ} (hlt : k + 1 < P.depth)
    (z : Fin P.paddedUniv) :
    (st.nodeWait (k + 2) (by omega) hlt (st.seeds.nodeAt (k + 2) hlt z)).dom.card =
        #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z)) -
          P.nLow (k + 2) ∧
      P.nLow (k + 2) ≤
        #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z)) ∧
      #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt (st.seeds.nodeAt (k + 2) hlt z)) ≤
        P.nHigh (k + 2) :=
  ⟨TreeSchedule.TreeState.card_nodeWait_dom_eq hwf (by omega) hlt _,
   st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := k + 2) hlt _⟩

private theorem isGoodInner_iff_of_delta
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (z : Fin P.paddedUniv)
    (S' : Finset (Fin P.paddedUniv)) (f : ℕ → ℕ) {k : ℕ} (hlt : k + 1 < P.depth)
    {idS : FeistelPerm.IdCompressorSeed (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))}
    {r_m : P.RouterSeed (k + 1)}
    (hseed : st.seeds.seed (k + 1) hlt.le (st.seeds.nodeAt (k + 1) hlt.le z) =
      .inner hlt idS r_m)
    (hinj_sub : Set.InjOn (st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le)
      (st.seeds.activeAt S' (k + 1) hlt.le (st.seeds.nodeAt (k + 1) hlt.le z)))
    (hinj_head : Set.InjOn
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS)
      (st.seeds.primSetAt S' (k + 1) hlt.le (st.seeds.nodeAt (k + 1) hlt.le z) :
        Set (P.PrimId (k + 1))))
    (hcard : ∀ w : Fin (P.numNodes (k + 2)),
      #(st.seeds.activeAt S' (k + 2) hlt w) =
        if w = st.seeds.nodeAt (k + 2) hlt z then
          f (#(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt w))
        else #(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt w)) :
    P.IsGoodNodeSeed (k + 1) (.inner hlt idS r_m)
        (st.seeds.primSetAt S' (k + 1) hlt.le (st.seeds.nodeAt (k + 1) hlt.le z)) ↔
      P.nLow (k + 2) ≤ f (#(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt
          (st.seeds.nodeAt (k + 2) hlt z))) ∧
        f (#(st.seeds.activeAt (P.paddedDom d) (k + 2) hlt
          (st.seeds.nodeAt (k + 2) hlt z))) ≤ P.nHigh (k + 2) := by
  have hsL : P.branchBits (k + 1) ≤ P.idBits (k + 1) := by
    have := P.idBits_step_le (k + 1) (Nat.succ_pos k) hlt
    omega
  constructor
  · intro hok
    have hbd := hok.2 (P.childBranch (k + 1) (st.seeds.nodeAt (k + 2) hlt z))
    dsimp only at hbd
    rwa [← st.seeds.card_activeAt_succ_succ_eq_bucketLoad S' hlt _ _ hinj_sub hseed hsL,
      childNodeEquiv_nodeAt_childBranch st.seeds hlt z, hcard, ite_eq_left rfl] at hbd
  · intro ⟨hlo, hhi⟩
    refine ⟨hinj_head, fun b => ?_⟩
    dsimp only
    rw [← st.seeds.card_activeAt_succ_succ_eq_bucketLoad S' hlt _ b hinj_sub hseed hsL, hcard]
    split_ifs with hb
    · rw [hb]
      exact ⟨hlo, hhi⟩
    · exact st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds (ℓ := k + 2) hlt _

/-- For `1 ≤ ℓ < depth`, `hasBadSeedOn st.seeds ((paddedDom d).erase z) ℓ` holds iff the waiting
list at `(ℓ + 1, nodeAt (ℓ + 1) z)` is empty (`card = 0`). -/
theorem hasBadSeedOn_delete_mid_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hlt : ℓ < P.depth) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds ((P.paddedDom d).erase z) ℓ ↔
      (st.nodeWait (ℓ + 1) (by omega) hlt (st.seeds.nodeAt (ℓ + 1) hlt z)).dom.card = 0 := by
  set S := P.paddedDom d
  set S' := S.erase z
  have hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ y = z := fun y =>
    if hy : y = z then Or.inr hy else Or.inl (by rw [mem_erase, and_iff_right hy])
  rw [hasBadSeedOn_iff_of_changed hwf.goodSeeds hdiff hlt.le]
  set uℓ := st.seeds.nodeAt ℓ hlt.le z
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel h1).symm⟩
  have hgood_cur := hwf.goodSeeds.2 (k + 1) hlt.le uℓ
  have hact_sub : st.seeds.activeAt S' (k + 1) hlt.le uℓ ⊆
      st.seeds.activeAt S (k + 1) hlt.le uℓ :=
    st.seeds.activeAt_erase S z hlt.le uℓ ▸ erase_subset _ _
  have hsub_prim : st.seeds.primSetAt S' (k + 1) hlt.le uℓ ⊆
      st.seeds.primSetAt S (k + 1) hlt.le uℓ := Finset.image_subset_image hact_sub
  have hinj_sub : Set.InjOn (st.seeds.idAt (k + 1) h1 hlt.le)
      (st.seeds.activeAt S' (k + 1) hlt.le uℓ) :=
    (st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1 hlt.le uℓ).mono (Finset.coe_subset.mpr hact_sub)
  rcases hseed : st.seeds.seed (k + 1) hlt.le uℓ with _ | ⟨_, idS, r_m⟩ | ⟨hge, _⟩
  · have hgood_s : P.IsGoodNodeSeed (k + 1) (.inner hlt idS r_m)
        (st.seeds.primSetAt S (k + 1) hlt.le uℓ) := hseed ▸ hgood_cur
    have hinj_head := hgood_s.1.mono (Finset.coe_subset.mpr hsub_prim)
    obtain ⟨hwc, hlo_z, hhi_z⟩ := nodeWait_dom_card_and_bounds hwf hlt z
    rw [isGoodInner_iff_of_delta hwf z S' (· - 1) hlt hseed hinj_sub hinj_head
      (fun w => card_activeAt_erase_eq st.seeds hz (ℓ := k + 2) hlt w), hwc]
    have hpos : 1 ≤ P.nLow (k + 2) := P.nLow_pos hlt
    omega
  · exact False.elim (hge hlt)

/-- At the leaf level `ℓ = depth`, `hasBadSeedOn` never holds under single-key deletion. -/
theorem not_hasBadSeedOn_delete_depth {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} (hgood : seeds.AllGoodSeeds S) (z : Fin P.paddedUniv) :
    ¬ TreeSchedule.TreeState.hasBadSeedOn seeds (S.erase z) P.depth := by
  rintro ⟨hd, w, hbad⟩
  have hleaf : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (w' : Fin (P.numNodes ℓ)), ℓ = P.depth →
      P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ w') (seeds.primSetAt (S.erase z) ℓ hℓ w') := by
    intro ℓ hℓ w' hlen
    cases ℓ with
    | zero =>
      have := P.two_le_depth
      omega
    | succ m =>
      have hcur := hgood.2 (m + 1) hℓ w'
      have hsub : seeds.primSetAt (S.erase z) (m + 1) hℓ w' ⊆
          seeds.primSetAt S (m + 1) hℓ w' :=
        Finset.image_subset_image (seeds.activeAt_erase S z hℓ w' ▸ erase_subset _ _)
      rcases hsd : seeds.seed (m + 1) hℓ w' with _ | ⟨hlt', _, _⟩ | ⟨_, _⟩
      · omega
      · rw [hsd] at hcur
        exact hcur.mono (Finset.coe_subset.mpr hsub)
  exact hbad (hleaf P.depth hd w rfl)

/-- Exact `ℓ = 0` check for fresh insertion `S' = insert x (paddedDom d)`: `hasBadSeedOn 0` holds
iff the root table at `u₁ = nodeAt 1 x` is already at capacity `P.tableCap 1`. -/
theorem hasBadSeedOn_insert_zero_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds (insert x (P.paddedDom d)) 0 ↔
      (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)).table.tableMeta.dom.card
        = P.tableCap 1 := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have h0lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  obtain ⟨hcard_x, hlo_x, hhi_x⟩ := root_activeAt_one_eq hwf x h0lt h1d
  have htc_eq : P.tableCap 1 = P.nHigh 1 - P.branchFactor 1 * P.nLow 2 := rfl
  rw [hasBadSeedOn_zero_iff_of_delta hwf x (insert x (P.paddedDom d)) (· + 1)
    (fun u₁ => card_activeAt_insert_eq st.seeds hx (ℓ := 1) h0lt u₁)]
  omega

private theorem idInj_insert_iff {seeds : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)}
    (hgood : seeds.AllGoodSeeds S) {x : Fin P.paddedUniv} (hx : x ∉ S)
    {k : ℕ} (hk : k + 1 ≤ P.depth)
    (hinj_prim : Set.InjOn (fun y => (seeds.primCoordAt (k + 1) hk y).2)
      (seeds.activeAt (insert x S) (k + 1) hk (seeds.nodeAt (k + 1) hk x))) :
    let uℓ := seeds.nodeAt (k + 1) hk x
    let idS := P.idSeedOfNodeSeed (seeds.seed (k + 1) hk uℓ)
    Set.InjOn
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS)
      (seeds.primSetAt (insert x S) (k + 1) hk uℓ : Set (P.PrimId (k + 1))) ↔
      ¬ ∃ y ∈ seeds.activeAt S (k + 1) hk uℓ,
          seeds.idAt (k + 1) (Nat.succ_pos k) hk y =
            seeds.idAt (k + 1) (Nat.succ_pos k) hk x := by
  intro uℓ idS
  have hhead_eq : ∀ y : Fin P.paddedUniv, seeds.nodeAt (k + 1) hk y = uℓ →
      FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS
        (seeds.primCoordAt (k + 1) hk y).2 =
        seeds.idAt (k + 1) (Nat.succ_pos k) hk y := fun y hny => by
    rw [seeds.idAt_succ_eq_idCompressorHead hk y, hny]
  have hinj_old := seeds.injOn_idAt_activeAt hgood (Nat.succ_pos k) hk uℓ
  have hmem (z : Fin P.paddedUniv) (hz : z ∈ S) (hnz : seeds.nodeAt (k + 1) hk z = uℓ) :
      z ∈ seeds.activeAt S (k + 1) hk uℓ :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hnz⟩
  constructor
  · rintro hinj ⟨y, hy, hid⟩
    obtain ⟨hyS, hy_u⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy
    have hyS' : y ∈ seeds.activeAt (insert x S) (k + 1) hk uℓ :=
      TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨mem_insert_of_mem hyS, hy_u⟩
    have hxS' : x ∈ seeds.activeAt (insert x S) (k + 1) hk uℓ :=
      TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨mem_insert_self x S, rfl⟩
    exact hx (hinj_prim hyS' hxS'
      (hinj (mem_image_of_mem _ hyS') (mem_image_of_mem _ hxS')
        (by rw [hhead_eq y hy_u, hhead_eq x rfl, hid])) ▸ hyS)
  · intro hno p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨haS, hna⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha
    obtain ⟨hbS, hnb⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb
    rw [hhead_eq a hna, hhead_eq b hnb] at hpq
    rcases mem_insert.mp haS with rfl | haS'
    · exact (mem_insert.mp hbS).elim (fun hb_eq => hb_eq ▸ rfl)
        (fun hbS' => False.elim (hno ⟨b, hmem b hbS' hnb, hpq.symm⟩))
    · exact (mem_insert.mp hbS).elim
        (fun hb_eq => False.elim (hno ⟨a, hmem a haS' hna, by rw [← hb_eq, hpq]⟩))
        (fun hbS' => congrArg (fun z => (seeds.primCoordAt (k + 1) hk z).2)
          (hinj_old (hmem a haS' hna) (hmem b hbS' hnb) hpq))

private theorem hasBadSeedOn_insert_inner_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d) {k : ℕ} (hlt : k + 1 < P.depth)
    {idS : FeistelPerm.IdCompressorSeed (P.idBits (k + 1)) (P.idCompRightUniv (k + 1))}
    {r_m : P.RouterSeed (k + 1)}
    (hseed : st.seeds.seed (k + 1) hlt.le (st.seeds.nodeAt (k + 1) hlt.le x) =
      .inner hlt idS r_m)
    (hinj_prim : Set.InjOn (fun y => (st.seeds.primCoordAt (k + 1) hlt.le y).2)
      (st.seeds.activeAt (insert x (P.paddedDom d)) (k + 1) hlt.le
        (st.seeds.nodeAt (k + 1) hlt.le x)))
    (hid_iff : Set.InjOn
      (FeistelPerm.idCompressorHead (P.idBits (k + 1)) (P.idCompRightUniv (k + 1)) idS)
      (st.seeds.primSetAt (insert x (P.paddedDom d)) (k + 1) hlt.le
        (st.seeds.nodeAt (k + 1) hlt.le x) : Set (P.PrimId (k + 1))) ↔
      ¬ ∃ y ∈ st.seeds.activeAt (P.paddedDom d) (k + 1) hlt.le
          (st.seeds.nodeAt (k + 1) hlt.le x),
        st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le y =
          st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le x) :
    P.IsGoodNodeSeed (k + 1) (.inner hlt idS r_m)
        (st.seeds.primSetAt (insert x (P.paddedDom d)) (k + 1) hlt.le
          (st.seeds.nodeAt (k + 1) hlt.le x)) ↔
      (¬ ∃ y ∈ st.seeds.activeAt (P.paddedDom d) (k + 1) hlt.le
          (st.seeds.nodeAt (k + 1) hlt.le x),
        st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le y =
          st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le x) ∧
      (st.nodeWait (k + 2) (by omega) hlt
        (st.seeds.nodeAt (k + 2) hlt x)).dom.card ≠ P.waitCap (k + 2) := by
  set S := P.paddedDom d
  set S' := insert x S
  set uℓ := st.seeds.nodeAt (k + 1) hlt.le x
  have hdiff_cap : P.nHigh (k + 2) - P.nLow (k + 2) = P.waitCap (k + 2) :=
    P.nHigh_sub_nLow (by omega) hlt
  obtain ⟨hwc, hlo_x, hhi_x⟩ := nodeWait_dom_card_and_bounds hwf hlt x
  have hinj_of_head
      (hinj_h : Set.InjOn _ (st.seeds.primSetAt S' (k + 1) hlt.le uℓ : Set (P.PrimId (k + 1)))) :
      Set.InjOn (st.seeds.idAt (k + 1) (Nat.succ_pos k) hlt.le)
        (st.seeds.activeAt S' (k + 1) hlt.le uℓ) := fun a ha b hb hab => by
    rw [st.seeds.idAt_succ_eq_idCompressorHead hlt.le a,
      st.seeds.idAt_succ_eq_idCompressorHead hlt.le b,
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha).2,
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb).2, hseed] at hab
    exact hinj_prim ha hb (hinj_h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hab)
  have hcard : ∀ w : Fin (P.numNodes (k + 2)),
      #(st.seeds.activeAt S' (k + 2) hlt w) =
        if w = st.seeds.nodeAt (k + 2) hlt x then
          #(st.seeds.activeAt S (k + 2) hlt w) + 1
        else #(st.seeds.activeAt S (k + 2) hlt w) := fun w =>
    card_activeAt_insert_eq st.seeds hx (ℓ := k + 2) hlt w
  constructor
  · intro hok
    have hno := hid_iff.mp hok.1
    have hbd := (isGoodInner_iff_of_delta hwf x S' (· + 1) hlt hseed (hinj_of_head hok.1) hok.1
      hcard).mp hok
    exact ⟨hno, by omega⟩
  · rintro ⟨hno, hne⟩
    have hinj_h := hid_iff.mpr hno
    exact (isGoodInner_iff_of_delta hwf x S' (· + 1) hlt hseed (hinj_of_head hinj_h) hinj_h
      hcard).mpr ⟨by omega, by omega⟩

/-- Exact characterization of `hasBadSeedOn` at `1 ≤ ℓ ≤ depth` on fresh insertion
`insert x (paddedDom d)`, given that `seeds` is good at all lower levels `j < ℓ`. -/
theorem hasBadSeedOn_insert_pos_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (hprev : ∀ j < ℓ, ¬ TreeSchedule.TreeState.hasBadSeedOn st.seeds (insert x (P.paddedDom d)) j) :
    TreeSchedule.TreeState.hasBadSeedOn st.seeds (insert x (P.paddedDom d)) ℓ ↔
      (∃ y ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ (st.seeds.nodeAt ℓ hℓ x),
        st.seeds.idAt ℓ h1 hℓ y = st.seeds.idAt ℓ h1 hℓ x) ∨
      (∃ hlt : ℓ < P.depth,
        (st.nodeWait (ℓ + 1) (by omega) hlt (st.seeds.nodeAt (ℓ + 1) hlt x)).dom.card =
          P.waitCap (ℓ + 1)) := by
  set S := P.paddedDom d
  set S' := insert x S
  rw [hasBadSeedOn_iff_of_changed hwf.goodSeeds
    (fun y => if hy : y = x then Or.inr hy else Or.inl (by rw [mem_insert, or_iff_right hy])) hℓ]
  set uℓ := st.seeds.nodeAt ℓ hℓ x
  have hanc : ∀ j (hj : j < ℓ),
      P.IsGoodNodeSeed j (st.seeds.seed j (hj.le.trans hℓ) (P.ancestorAt hj.le uℓ))
        (st.seeds.primSetAt S' j (hj.le.trans hℓ) (P.ancestorAt hj.le uℓ)) := fun j hj =>
    Classical.byContradiction fun hbad => hprev j hj ⟨hj.le.trans hℓ, P.ancestorAt hj.le uℓ, hbad⟩
  have hinj_prim := st.seeds.injOn_primCoordAt_of_ancestorsGood S' ℓ hℓ uℓ hanc
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel h1).symm⟩
  have hid_iff := idInj_insert_iff hwf.goodSeeds hx hℓ hinj_prim
  dsimp only at hid_iff
  by_cases hlt : k + 1 < P.depth
  · rcases hseed : st.seeds.seed (k + 1) hℓ uℓ with _ | ⟨_, idS, r_m⟩ | ⟨hge, _⟩
    · rw [hseed] at hid_iff
      rw [hasBadSeedOn_insert_inner_iff hwf hx hlt hseed hinj_prim hid_iff,
        not_and_or, not_not, ne_eq, not_not]
      exact ⟨Or.imp_right fun h => ⟨hlt, h⟩, Or.imp_right fun ⟨_, h⟩ => h⟩
    · exact False.elim (hge hlt)
  · rcases hseed : st.seeds.seed (k + 1) hℓ uℓ with _ | ⟨hlt', _, _⟩ | ⟨hge, idS⟩
    · exact False.elim (hlt hlt')
    · rw [hseed] at hid_iff
      dsimp only [TreeSchedule.idSeedOfNodeSeed] at hid_iff
      rw [show P.IsGoodNodeSeed (k + 1) (.leaf hge idS) (st.seeds.primSetAt S' (k + 1) hℓ uℓ) ↔ _
        from hid_iff, not_not]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨hlt', _⟩ => False.elim (hlt hlt'))⟩

end Cslib.DataStructure.Dictionary.SubconstantRedundancy.PathCheck
