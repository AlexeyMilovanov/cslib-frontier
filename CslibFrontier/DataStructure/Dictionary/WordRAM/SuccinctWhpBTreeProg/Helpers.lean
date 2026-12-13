/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Internal SWAR B+-Tree Slice Parameter Bounds and Frame Helpers

Internal bit-width bounds (`validSubtree_root_bounds_gen`), split-child
preservation (`splitFullChild_next_valid`), leaf-hit helper (`checkLeafHitGenProg`), shared
value-update bound (`btreeUpdate_nd_vals_lt`), and tail-node preservation
(`btreeInsert_nodes_eq_of_ge_alloc`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp

/-- Packed bit-width and SWAR preconditions at the root of any `ValidSubtree` under scalar
layout parameters. -/
theorem validSubtree_root_bounds_gen {isRoot : Bool}
    {fpBits wValLane tMin wMeta alloc lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht1 : 1 ≤ tMin) (hmeta_cap : 4 * tMin ≤ 2 ^ wMeta) (hhi : hi < 2 ^ fpBits)
    (hv : ValidSubtree isRoot fpBits wValLane tMin alloc nodes lo hi mapFn T) :
    let nd := nodes T.rootIdx
    let cnt := metaCount nd.metaWord
    T.rootIdx < alloc ∧
    cnt ≤ 2 * tMin - 1 ∧
    nd.metaWord < 2 ^ wMeta ∧
    nd.keysWord < 2 ^ (cnt * (fpBits + 2)) ∧
    nd.keysWord < 2 ^ (2 * tMin * (fpBits + 2)) ∧
    nd.valsWord < 2 ^ (2 * tMin * wValLane) ∧
    (∀ j < cnt, laneGet (fpBits + 2) nd.keysWord j < 2 ^ fpBits) := by
  have hbits := hv.node_bits_lt ht1 hmeta_cap T.rootIdx T.rootIdx_mem_nodeSet
  cases T with
  | leaf idx c0 =>
    obtain ⟨hidx, hmeta, hc_le, hkw, _, hbounds, _, _⟩ := hv
    simp only [BTreeTree.rootIdx, hmeta, metaCount_mkNodeMeta] at hbits ⊢
    exact ⟨hidx, hc_le, hbits.1, hkw, hbits.2.1, hbits.2.2,
      fun j hj => ((hbounds j hj).2).trans_lt hhi⟩
  | branch idx c0 cs =>
    obtain ⟨hidx, hmeta, hdeg, hc_le, hkw, _, _, hhi_last, hmono, _, _, _, _⟩ := hv
    simp only [BTreeTree.rootIdx, hmeta, metaCount_mkNodeMeta] at hbits ⊢
    refine ⟨hidx, hc_le, hbits.1, hkw, hbits.2.1, hbits.2.2, fun j hj => ?_⟩
    rcases eq_or_lt_of_le (by omega : j ≤ c0 - 1) with rfl | hlt
    · exact hhi_last.trans hhi
    · exact ((hmono j (c0 - 1) hlt (by omega)).trans hhi_last).trans hhi

private theorem validSubtree_root_lt_full {isRoot : Bool} {fp wV t alloc lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mf : ℕ → Option ℕ} {T : BTreeTree}
    (hv : ValidSubtree isRoot fp wV t alloc nodes lo hi mf T)
    (hne : metaCount (nodes T.rootIdx).metaWord ≠ 2 * t - 1) :
    metaCount (nodes T.rootIdx).metaWord < 2 * t - 1 := by
  cases T with
  | leaf _ _ =>
    have h1 := hv.2.1
    have h2 := hv.2.2.1
    rw [BTreeTree.rootIdx, h1, metaCount_mkNodeMeta] at hne ⊢
    omega
  | branch _ _ _ =>
    have h1 := hv.2.1
    have h2 := hv.2.2.2.1
    rw [BTreeTree.rootIdx, h1, metaCount_mkNodeMeta] at hne ⊢
    omega

private def checkLeafHitBody : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((wKey, kw), (rk, cnt)), q) => do
    let z0 ← pure 0
    if rk < cnt then do
      let z1 ← pure 1
      let k_r ← laneGetGenProg ((wKey, kw), rk)
      if k_r = q then pure z1 else pure z0
    else pure z0

private theorem realizesBounded_checkLeafHitBody :
    RealizesBounded .exact checkLeafHitBody
      (encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ))
      (fun w (((wKey, _), (rk, cnt)), _) _ => rk < cnt → wKey < w ∧ Fits w (rk * wKey))
      (fun _ _ => 0) := by
  have hlg := realizesBounded_laneGetGen
  realize
  all_goals
    rcases d with ⟨⟨⟨wKey, kw⟩, rk, cnt⟩, q⟩
    first
    | exact Nat.one_lt_two_pow (by omega)
    | exact (h ‹_›).1
    | exact (h ‹_›).2

/-- Opaque helper checking `r < cnt ∧ laneGet wKey keysWord r = q`
(`d = (((wKey, keysWord), (r, cnt)), q)`), returning `1` on hit and `0` on miss without putting an
`if` on the LHS of `>>=`. -/
@[irreducible] def checkLeafHitGenProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  checkLeafHitBody d

/-- `checkLeafHitGenProg` is pure with result `1` on exact key hit and `0` on miss. -/
theorem checkLeafHitGenProg_eq_pure (W kw r cnt q : ℕ) :
    checkLeafHitGenProg (((W, kw), (r, cnt)), q) =
      pure (if r < cnt ∧ laneGet W kw r = q then 1 else 0) := by
  by_cases hrc : r < cnt <;> by_cases hk : laneGet W kw r = q <;>
    simp [checkLeafHitGenProg, checkLeafHitBody, hrc, hk, laneGetGenProg_eq_pure]

/-- `checkLeafHitGenProg` is confined to any read/write sets `R W` on any state. -/
theorem rwConfined_checkLeafHitGenProg (R W : Set ℕ) (s : Memory.State)
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    Memory.RWConfined R W s (checkLeafHitGenProg d) := by
  rcases d with ⟨⟨⟨W', kw⟩, r, cnt⟩, q⟩
  rw [checkLeafHitGenProg_eq_pure]
  exact Memory.RWConfined.pure _

/-- Bounded `.exact` Word-RAM realization certificate for `checkLeafHitGenProg`. -/
theorem realizesBounded_checkLeafHitGen :
    RealizesBounded .exact checkLeafHitGenProg
      (encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ))
      (fun w (((wKey, _), (rk, cnt)), _) _ => rk < cnt → wKey < w ∧ Fits w (rk * wKey))
      (fun _ _ => 0) := by
  unfold checkLeafHitGenProg
  exact realizesBounded_checkLeafHitBody

/-- Updated leaf value word fits in `r.wVals` when replacing an existing lane below `cnt`. -/
theorem btreeUpdate_nd_vals_lt {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w rank newVal cnt : ℕ} {nd : BTreeNode} (hv : r.Valid B w) (hrc : rank < cnt)
    (hcnt_le : cnt ≤ 2 * r.tMin - 1) (hval : newVal < 2 ^ r.wValLane)
    (hvw_cnt : nd.valsWord < 2 ^ (cnt * r.wValLane)) :
    wordUpdateAt r.wValLane rank newVal nd.valsWord < 2 ^ r.wVals := by
  rw [hv.hwVals]
  exact (wordUpdateAt_lt hrc hval hvw_cnt).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

/-- Validity of both child subtrees after splitting a full child of a valid branch. -/
theorem splitFullChild_next_valid {isRoot : Bool}
    {fp wV t idx c0 lo hi : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {r_fin : Fin (c0 + 1)}
    (ht2 : 2 ≤ t)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf (.branch idx c0 cs))
    (hfull : metaCount (sl.nodes (cs r_fin).rootIdx).metaWord = 2 * t - 1) :
    let sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
    let nodes3 := Function.update (Function.update (Function.update sl.nodes
      (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
        wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
    (∀ u, sl.alloc + 1 ≤ u → nodes3 u = sl.nodes u) ∧
    ∃ leftT rightT : BTreeTree,
      leftT.rootIdx = (cs r_fin).rootIdx ∧
      rightT.rootIdx = sl.alloc ∧
      metaCount (nodes3 (cs r_fin).rootIdx).metaWord < 2 * t - 1 ∧
      metaCount (nodes3 sl.alloc).metaWord < 2 * t - 1 ∧
      leftT.height = (cs r_fin).height ∧
      rightT.height = (cs r_fin).height ∧
      sp.sep < childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val ∧
      ValidSubtree false fp wV t (sl.alloc + 1) nodes3
        (childLo (fp + 2) lo (sl.nodes idx).keysWord r_fin.val) sp.sep mf leftT ∧
      ValidSubtree false fp wV t (sl.alloc + 1) nodes3 (sp.sep + 1)
        (childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val) mf rightT := by
  obtain ⟨hidx, _, _, _, _, _, _, _, _, hnot, _, _, hcs⟩ := hv
  have hne_ci : (cs r_fin).rootIdx ≠ idx := fun h => hnot r_fin (h ▸ (cs r_fin).rootIdx_mem_nodeSet)
  have hlt := (hcs r_fin).2.leafCount_le_card_nodeSet.1
  have hchild_lt : (cs r_fin).rootIdx < sl.alloc := hlt _ (cs r_fin).rootIdx_mem_nodeSet
  set sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
  set nodes3 := Function.update (Function.update (Function.update sl.nodes
    (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
    ⟨mkNodeMeta false (c0 + 1),
      wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
      wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
  obtain ⟨leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, _, _, _, _, hsep_chi, _, hvL, hvR⟩ :=
    splitFullNode_spec (alloc' := sl.alloc + 1) (nodes' := nodes3)
      (leftIdx := (cs r_fin).rootIdx) (rightIdx := sl.alloc) ht2 (hcs r_fin).2 hfull
      (Nat.le_succ _) (Nat.lt_succ_of_lt hchild_lt) (Nat.lt_succ_self _) hchild_lt.ne
      (by update_simp [nodes3, sp])
      (by update_simp [nodes3, sp])
      fun v hv_er => by
        obtain ⟨hne, hm⟩ := mem_erase.mp hv_er
        have hv_lt := hlt v hm
        have hv_idx : v ≠ idx := fun h => hnot r_fin (h ▸ hm)
        exact ⟨by update_simp [nodes3], hne, hv_lt.ne⟩
  dsimp only [nodes3] at hcntL hcntR
  refine ⟨fun u hu => ?_, leftT, rightT, hrtL, hrtR, by omega, by omega, hhtL, hhtR,
    hsep_chi, hvL, hvR⟩
  update_simp

private theorem descendSplitToLeaf_nodes_ge_branch {isRoot : Bool}
    {fp wV t lo hi q f idx c0 : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {cs : Fin (c0 + 1) → BTreeTree}
    (ht2 : 2 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (hlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fp)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf (.branch idx c0 cs))
    (hht : (BTreeTree.branch idx c0 cs).height ≤ f + 1)
    (ih : ∀ {isRoot' : Bool} {sl' : BTreeSlice} {lo' hi' : ℕ} {T' : BTreeTree},
      lo' ≤ q → q ≤ hi' → hi' < 2 ^ fp →
      ValidSubtree isRoot' fp wV t sl'.alloc sl'.nodes lo' hi' mf T' →
      metaCount (sl'.nodes T'.rootIdx).metaWord < 2 * t - 1 → T'.height ≤ f →
      let p := descendSplitToLeaf fp wV t f sl' T'.rootIdx q
      sl'.alloc ≤ p.1.alloc ∧ p.2 < p.1.alloc ∧ ∀ u, p.1.alloc ≤ u → p.1.nodes u = sl'.nodes u) :
    let p := descendSplitToLeaf fp wV t (f + 1) sl idx q
    sl.alloc ≤ p.1.alloc ∧ p.2 < p.1.alloc ∧ ∀ u, p.1.alloc ≤ u → p.1.nodes u = sl.nodes u := by
  have hv_orig := hv
  obtain ⟨hr_le, hclo_q, hq_chi, _⟩ := branch_child_routing ht2 hcap hv hhi hlo hqhi
  obtain ⟨_, hmeta, _, _, _, _, _, hhi_last, hmono, _, _, _, hcs⟩ := hv
  have hm_f := hmeta ▸ metaIsLeaf_mkNodeMeta false c0
  have hc_eq : metaCount (sl.nodes idx).metaWord = c0 := by rw [hmeta, metaCount_mkNodeMeta]
  let r_fin : Fin (c0 + 1) := ⟨swarRank fp (2 * t) c0 q (sl.nodes idx).keysWord,
    Nat.lt_succ_of_le hr_le⟩
  have hchi_le := childHi_le (r := r_fin.val) hhi_last.le hmono
  have hchild_ht : (cs r_fin).height ≤ f :=
    Nat.le_of_succ_le_succ ((Nat.succ_le_succ (Finset.le_sup (f := fun i => (cs i).height)
      (mem_univ r_fin))).trans (by simpa [BTreeTree.height, Nat.add_comm] using hht))
  by_cases hfull_c : metaCount (sl.nodes (cs r_fin).rootIdx).metaWord = 2 * t - 1
  · obtain ⟨hmid_eq, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR,
          hsep_chi, hvL, hvR⟩ := splitFullChild_next_valid (r_fin := r_fin) ht2 hv_orig hfull_c
    set sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
    let nodes3 := Function.update (Function.update (Function.update sl.nodes
      (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
        wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
    rw [show descendSplitToLeaf fp wV t (f + 1) sl idx q =
        descendSplitToLeaf fp wV t f ⟨sl.alloc + 1, sl.root, nodes3⟩
          (if sp.sep < q then sl.alloc else (cs r_fin).rootIdx) q by
      simp [descendSplitToLeaf, hm_f, hc_eq, (hcs r_fin).1, hfull_c, sp, nodes3, r_fin]]
    split_ifs with hsq
    · have hcntR' : metaCount (nodes3 rightT.rootIdx).metaWord < 2 * t - 1 := hrtR.symm ▸ hcntR
      obtain ⟨ha', hrt', hge'⟩ := ih (sl' := ⟨sl.alloc + 1, sl.root, nodes3⟩)
        (by omega) hq_chi (hchi_le.trans_lt hhi) hvR hcntR' (hhtR.trans_le hchild_ht)
      rw [hrtR] at ha' hrt' hge'
      dsimp only at ha'
      exact ⟨by omega, hrt', fun u hu => (hge' u hu).trans (hmid_eq u (by omega))⟩
    · have hcntL' : metaCount (nodes3 leftT.rootIdx).metaWord < 2 * t - 1 := hrtL.symm ▸ hcntL
      obtain ⟨ha', hrt', hge'⟩ := ih (sl' := ⟨sl.alloc + 1, sl.root, nodes3⟩)
        hclo_q (by omega) (Nat.lt_trans hsep_chi (hchi_le.trans_lt hhi)) hvL hcntL'
        (hhtL.trans_le hchild_ht)
      rw [hrtL] at ha' hrt' hge'
      dsimp only at ha'
      exact ⟨by omega, hrt', fun u hu => (hge' u hu).trans (hmid_eq u (by omega))⟩
  · have hcnt_c := validSubtree_root_lt_full (hcs r_fin).2 hfull_c
    rw [show descendSplitToLeaf fp wV t (f + 1) sl idx q =
        descendSplitToLeaf fp wV t f sl (cs r_fin).rootIdx q by
      simp [descendSplitToLeaf, hm_f, hc_eq, (hcs r_fin).1, hfull_c, r_fin]]
    exact ih hclo_q hq_chi (hchi_le.trans_lt hhi) (hcs r_fin).2 hcnt_c hchild_ht

private theorem descendSplitToLeaf_nodes_ge {isRoot : Bool}
    {fp wV t lo hi q fuel : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree}
    (ht2 : 2 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (hlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fp)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf T)
    (hnf : metaCount (sl.nodes T.rootIdx).metaWord < 2 * t - 1)
    (hht : T.height ≤ fuel) :
    let p := descendSplitToLeaf fp wV t fuel sl T.rootIdx q
    sl.alloc ≤ p.1.alloc ∧ p.2 < p.1.alloc ∧
    ∀ u, p.1.alloc ≤ u → p.1.nodes u = sl.nodes u := by
  induction fuel generalizing isRoot sl lo hi T with
  | zero =>
    cases T with
    | branch => simp [BTreeTree.height] at hht
    | leaf idx cnt => exact ⟨le_rfl, hv.1, fun _ _ => rfl⟩
  | succ f ih =>
    cases T with
    | leaf idx cnt =>
      dsimp only [BTreeTree.rootIdx]
      simp only [descendSplitToLeaf, hv.2.1, metaIsLeaf_mkNodeMeta, ↓reduceIte]
      exact ⟨le_rfl, hv.1, fun _ _ => trivial⟩
    | branch idx c0 cs =>
      exact descendSplitToLeaf_nodes_ge_branch ht2 hcap hlo hqhi hhi hv hht
        fun h1 h2 h3 h4 h5 h6 => ih h1 h2 h3 h4 h5 h6

private theorem btreeInsert_nodes_eq_nonempty {fp wV t : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {q val u : ℕ} (ht : 3 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (ha : 0 < sl.alloc) (halloc_val : sl.alloc + 1 < 2 ^ wV) (hq : q < 2 ^ fp)
    {T : BTreeTree} (hrt : T.rootIdx = sl.root) (hht : T.height < hMaxBTree)
    (hT : ValidSubtree true fp wV t sl.alloc sl.nodes 0 (2 ^ fp - 1) mf T)
    (hu : (btreeInsert fp wV t sl q val).alloc ≤ u) :
    (btreeInsert fp wV t sl q val).nodes u = sl.nodes u := by
  have hne : sl.alloc ≠ 0 := by omega
  have hens : ensureRootSlice sl = sl := by
    unfold ensureRootSlice
    simp [hne]
  obtain ⟨_, _, _, T1, hT1_rt, hT1_nf, hT1_ht, _, hv1⟩ :=
    splitRootIfFull_spec ht ha halloc_val hrt hT
  set sl1 := splitRootIfFull fp wV t sl
  have hroot_lt : sl.root < sl.alloc :=
    hrt ▸ hT.leafCount_le_card_nodeSet.1 T.rootIdx T.rootIdx_mem_nodeSet
  have hsl1_ge : ∀ v, sl1.alloc ≤ v → sl1.nodes v = sl.nodes v := fun v hv_ge => by
    dsimp only [sl1, splitRootIfFull]
    split_ifs with hfull_rt
    · simp only [sl1, splitRootIfFull, hfull_rt, ↓reduceIte] at hv_ge
      dsimp only
      update_simp
    · rfl
  have hhi : 2 ^ fp - 1 < 2 ^ fp := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨ha_desc, hleaf_lt, hdesc_ge⟩ := descendSplitToLeaf_nodes_ge (fuel := hMaxBTree)
    (by omega) hcap (Nat.zero_le q) (by omega) hhi hv1 (by rwa [hT1_rt]) (by omega)
  rw [hT1_rt] at ha_desc hleaf_lt hdesc_ge
  set p := descendSplitToLeaf fp wV t hMaxBTree sl1 sl1.root q
  have hfin_alloc : (finishLeafInsert fp wV t p.1 p.2 q val).alloc = p.1.alloc := by
    simp only [finishLeafInsert]
    split_ifs <;> rfl
  have hpu : p.1.alloc ≤ u := by
    dsimp only [btreeInsert] at hu
    rw [hens] at hu
    change (finishLeafInsert fp wV t p.1 p.2 q val).alloc ≤ u at hu
    rwa [hfin_alloc] at hu
  dsimp only [btreeInsert]
  rw [hens]
  change (finishLeafInsert fp wV t p.1 p.2 q val).nodes u = sl.nodes u
  unfold finishLeafInsert
  dsimp only
  split_ifs
  all_goals
    exact (Function.update_of_ne (by omega : u ≠ p.2) _ p.1.nodes).trans
      ((hdesc_ge u hpu).trans (hsl1_ge u (ha_desc.trans hpu)))

theorem btreeInsert_nodes_eq_of_ge_alloc {fp wV t : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {q val u : ℕ} (ht : 3 ≤ t) (hcap : 2 * t < 2 ^ (fp + 2))
    (halloc_val : sl.alloc + 1 < 2 ^ wV) (hq : q < 2 ^ fp)
    (hv : BTreeSliceValid fp wV t sl mf)
    (hu : (btreeInsert fp wV t sl q val).alloc ≤ u) :
    (btreeInsert fp wV t sl q val).nodes u = sl.nodes u := by
  rcases hv with ⟨h0, _⟩ | ⟨ha, T, hrt, hht, hT⟩
  · have hne0 : 0 ≠ 2 * t - 1 := by omega
    have hsl1 : splitRootIfFull fp wV t (ensureRootSlice sl) =
        { alloc := 1, root := 0, nodes := Function.update sl.nodes 0 ⟨1, 0, 0⟩ } := by
      simp [ensureRootSlice, splitRootIfFull, h0, mkNodeMeta, metaCount, hne0]
    have hfin_eq : (btreeInsert fp wV t sl q val).alloc = 1 := by
      simp only [btreeInsert, hsl1, hMaxBTree_eq, descendSplitToLeaf, metaIsLeaf,
        Function.update_self, Nat.one_mod, beq_self_eq_true, ↓reduceIte, finishLeafInsert]
      split_ifs <;> rfl
    have h1u : 1 ≤ u := hfin_eq ▸ hu
    simp only [btreeInsert, hsl1, hMaxBTree_eq, descendSplitToLeaf, metaIsLeaf,
      Function.update_self, Nat.one_mod, beq_self_eq_true, ↓reduceIte, finishLeafInsert]
    split_ifs <;> update_simp
  · exact btreeInsert_nodes_eq_nonempty ht hcap ha halloc_val hq hrt hht hT hu

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
