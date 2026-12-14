/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases

/-!
# Concrete and Native Word-RAM Tests for `IntrusiveDListPool` and `PagedSlabPool`

End-to-end 16-bit concrete tests with nonzero base `10` and external sentinels (`mem 0 = 777`,
`mem (base + totalWords) = 999`) for both `IntrusiveDListPool` and `PagedSlabPool`, together with
native `ExecWithin 16` (`¬Code.ReadsWidth`, `y ≠ x`) execution tests via `Realizes .exact`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem runNativeExplicit {k : ℕ} {δ α : Type} [WordEncoding α]
    {prog : δ → Memory.Prog α} (input : δ ↪ (Fin k → ℕ))
    {safe : ℕ → δ → Memory.State → Prop}
    (hreal : Realizes .exact prog input WordEncoding.encode safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin k → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s : Memory.State),
        (∀ i, Fits w (input d i)) → Memory.WellFormed w s → safe w d s →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestData frontier s.frontier (input d) s.mem ∧
          x.regs ∘ src = input d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth hreal
  refine ⟨r, C, frontier, src, res, c, hwidth, fun w d s hfit hwf hsafe hhistory => ?_⟩
  let x := mkTestData frontier s.frontier (input d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = input d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData]
    rw [dite_eq_left (show (src i).val < k from hsrcBank i ▸ i.isLt)]
    exact congrArg (input d) (Fin.ext (hsrcBank i))
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with hinput hfrontier
    · exact hfit ⟨reg.val, hinput⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhistory)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

private theorem sentinel_inv {fp : Set ℕ} {b total : ℕ}
    (hsub : fp ⊆ Set.Ico b (b + total)) (_hb : 0 < b) (s s' : Memory.State)
    (hs : s.mem 0 = 777 ∧ s.mem (b + total) = 999) (hmem : ∀ a, a ∉ fp → s'.mem a = s.mem a) :
    s'.mem 0 = 777 ∧ s'.mem (b + total) = 999 := by
  have hout {a : ℕ} (ha : a = 0 ∨ a = b + total) : a ∉ fp := fun h => by
    have := hsub h
    simp only [Set.mem_Ico] at this
    omega
  exact ⟨(hmem 0 (hout (Or.inl rfl))).trans hs.1,
    (hmem (b + total) (hout (Or.inr rfl))).trans hs.2⟩

private theorem mem_eq_of_state_eq {r : ℕ} {f : Fin r} {s₁ s₂ : Memory.State} {x y : Data r}
    (hx : memoryState f x = s₁) (hy : memoryState f y = s₂) (heq : y = x) : s₁.mem = s₂.mem :=
  congrArg Memory.State.mem (hx.symm.trans ((congrArg (memoryState f) heq).symm.trans hy))

private theorem zero_lt_mem_eq {fp : Set ℕ} {b total : ℕ}
    (hsub : fp ⊆ Set.Ico b (b + total)) (_hb : 0 < b) :
    ∀ a ∈ fp, (if a = 0 then 777 else if a = b + total then 999 else 0) = 0 := fun a ha => by
  have h := hsub ha
  simp only [Set.mem_Ico] at h
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ b + total := by omega
  rw [ite_eq_right ha0, ite_eq_right ha1]

private theorem wf_testMem0 (total : ℕ) (htot : 10 + total < 2 ^ 16) :
    Memory.WellFormed 16
      ⟨fun a => if a = 0 then 777 else if a = 10 + total then 999 else 0, 10 + total⟩ :=
  ⟨htot, fun _ => by
    dsimp [Fits]
    split_ifs <;> decide⟩

/-- Total packed word count of `testDListCfg`. -/
@[expose] def testDListTotal : ℕ := DListPoolConfig.packedWordsTotal 2 3 4 16
/-- Concrete 16-bit `IntrusiveDListPool` config at base `10`. -/
@[expose] def testDListCfg : DListPoolConfig := DListPoolConfig.packed 10 16 4 2 3
/-- Initial zero memory with external sentinels `mem 0 = 777` and `mem (10 + total) = 999`. -/
@[expose] def testDListMem0 : ℕ → ℕ :=
  fun a => if a = 0 then 777 else if a = 10 + testDListTotal then 999 else 0
/-- Initial `Memory.State` for 16-bit `IntrusiveDListPool` tests. -/
@[expose] def testDListState0 : Memory.State := ⟨testDListMem0, 10 + testDListTotal⟩

private theorem testDListEnv : DListPoolEnv 16 testDListCfg :=
  DListPoolConfig.packed_env (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem testDListWF0 : Memory.WellFormed 16 testDListState0 :=
  wf_testMem0 testDListTotal (by decide)

private theorem testDListAlloc0 : testDListCfg.Allocated testDListState0 := fun i => by
  fin_cases i <;>
    simp [testDListCfg, testDListState0, testDListTotal, DListPoolConfig.packed,
      DListPoolConfig.region, DListPoolConfig.packedWordsTotal] <;>
    omega

private theorem testDListRep0 : DListPoolRep testDListCfg (fun _ => []) testDListState0.mem :=
  DListPoolRep.of_zero (by decide)
    (zero_lt_mem_eq (DListPoolConfig.packed_footprint_subset 10 16 4 2 3) (by decide))

private theorem activeNodes_two (ls : ℕ → List ℕ) :
    activeNodes 2 ls = (ls 0).toFinset ∪ (ls 1).toFinset := by
  ext x
  simp only [activeNodes, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset,
    Finset.mem_union]
  constructor
  · rintro ⟨cl, hcl, hx⟩
    have : cl = 0 ∨ cl = 1 := by omega
    rcases this with rfl | rfl <;> simp [hx]
  · rintro (hx | hx)
    · exact ⟨0, by decide, hx⟩
    · exact ⟨1, by decide, hx⟩

private def DListOk (ls : ℕ → List ℕ) (s : Memory.State) : Prop :=
  DListPoolRep testDListCfg ls s.mem ∧ s.frontier = 10 + testDListTotal ∧
    Memory.WellFormed 16 s ∧ s.mem 0 = 777 ∧ s.mem (10 + testDListTotal) = 999

private theorem dlistOk0 : DListOk (fun _ => []) testDListState0 :=
  ⟨testDListRep0, rfl, testDListWF0, by decide, by decide⟩

private theorem dlist_run_push {ls : ℕ → List ℕ} {s : Memory.State} (hok : DListOk ls s)
    (l : ℕ) (hl : l < 2) (hlt : (activeNodes 2 ls).card < 3) :
    let prog := allocPushFrontProg ⟨testDListCfg, l⟩
    let s' := (Memory.spec 16).clientState s prog
    let z := (Memory.spec 16).clientResult s prog
    z < 3 ∧ z ∉ activeNodes 2 ls ∧ DListOk (Function.update ls l (z :: ls l)) s' ∧
      (Memory.spec 16).ValidHistory s ((Memory.spec 16).clientHistory s prog) := by
  obtain ⟨hrep, hfr, hwf, hs0, hs1⟩ := hok
  have htr := framedTriple_allocPushFrontProg (a := ⟨testDListCfg, l⟩) testDListEnv hwf
    (testDListAlloc0.mono (le_of_eq hfr.symm)) hrep hl hlt
  obtain ⟨hz, hnot, hrep', hfr', hwf'⟩ := htr.post
  have hs := sentinel_inv (DListPoolConfig.packed_footprint_subset 10 16 4 2 3) (by decide) s _
    ⟨hs0, hs1⟩ (htr.mem_eq_of_frontier_eq hfr')
  exact ⟨hz, hnot, ⟨hrep', hfr'.trans hfr, hwf', hs.1, hs.2⟩, htr.validHistory⟩

private theorem dlist_run_pop {ls : ℕ → List ℕ} {s : Memory.State} (hok : DListOk ls s)
    (l : ℕ) {z : ℕ} {rest : List ℕ} (hl : l < 2) (hls : ls l = z :: rest) :
    let prog := popFrontProg ⟨testDListCfg, l⟩
    (Memory.spec 16).clientResult s prog = z ∧
      DListOk (Function.update ls l rest) ((Memory.spec 16).clientState s prog) := by
  obtain ⟨hrep, hfr, hwf, hs0, hs1⟩ := hok
  have htr := framedTriple_popFrontProg (a := ⟨testDListCfg, l⟩) testDListEnv hwf
    (testDListAlloc0.mono (le_of_eq hfr.symm)) hrep hl hls
  obtain ⟨hr, hrep', hfr', hwf'⟩ := htr.post
  have hs := sentinel_inv (DListPoolConfig.packed_footprint_subset 10 16 4 2 3) (by decide) s _
    ⟨hs0, hs1⟩ (htr.mem_eq_of_frontier_eq hfr')
  exact ⟨hr, hrep', hfr'.trans hfr, hwf', hs.1, hs.2⟩

private theorem dlist_run_remove {ls : ℕ → List ℕ} {s : Memory.State} (hok : DListOk ls s)
    (l z : ℕ) (hl : l < 2) (hz : z ∈ ls l) :
    let prog := removeProg ⟨testDListCfg, z⟩
    (Memory.spec 16).clientResult s prog = l ∧
      DListOk (Function.update ls l ((ls l).erase z)) ((Memory.spec 16).clientState s prog) ∧
      (Memory.spec 16).ValidHistory s ((Memory.spec 16).clientHistory s prog) := by
  obtain ⟨hrep, hfr, hwf, hs0, hs1⟩ := hok
  have htr := framedTriple_removeProg (a := ⟨testDListCfg, z⟩) testDListEnv hwf
    (testDListAlloc0.mono (le_of_eq hfr.symm)) hrep hl hz
  obtain ⟨hr, hrep', hfr', hwf'⟩ := htr.post
  have hs := sentinel_inv (DListPoolConfig.packed_footprint_subset 10 16 4 2 3) (by decide) s _
    ⟨hs0, hs1⟩ (htr.mem_eq_of_frontier_eq hfr')
  exact ⟨hr, ⟨hrep', hfr'.trans hfr, hwf', hs.1, hs.2⟩, htr.validHistory⟩

private theorem dlist_step_trace :
    let s0 := testDListState0
    let z0 := (Memory.spec 16).clientResult s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s1 := (Memory.spec 16).clientState s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let z1 := (Memory.spec 16).clientResult s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s2 := (Memory.spec 16).clientState s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let z2 := (Memory.spec 16).clientResult s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s3 := (Memory.spec 16).clientState s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s4 := (Memory.spec 16).clientState s3 (removeProg ⟨testDListCfg, z1⟩)
    ∃ l1 l3 l4 : ℕ → List ℕ,
      DListOk l1 s1 ∧ l1 0 = [z0] ∧
      DListOk l3 s3 ∧ l3 0 = [z2, z1, z0] ∧ l3 1 = [] ∧ z1 ≠ z0 ∧ z2 ≠ z1 ∧ z2 ≠ z0 ∧
      (Memory.spec 16).clientResult s3 (removeProg ⟨testDListCfg, z1⟩) = 0 ∧
      DListOk l4 s4 ∧ l4 0 = [z2, z0] ∧ l4 1 = [] ∧
      (Memory.spec 16).ValidHistory s0
        ((Memory.spec 16).clientHistory s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)) ∧
      (Memory.spec 16).ValidHistory s3
        ((Memory.spec 16).clientHistory s3 (removeProg ⟨testDListCfg, z1⟩)) := by
  let s0 := testDListState0
  let z0 := (Memory.spec 16).clientResult s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let s1 := (Memory.spec 16).clientState s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let z1 := (Memory.spec 16).clientResult s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let s2 := (Memory.spec 16).clientState s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let z2 := (Memory.spec 16).clientResult s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  obtain ⟨_, _, hok1, hv0⟩ := dlist_run_push dlistOk0 0 (by decide) (by
    rw [activeNodes_two]
    simp)
  obtain ⟨_, hn1, hok2, _⟩ := dlist_run_push hok1 0 (by decide) (by
    rw [activeNodes_two]
    simp [Function.update_self, Function.update_of_ne])
  have h10 : z1 ≠ z0 := fun heq => by
    rw [activeNodes_two] at hn1
    simp [Function.update_self, s0, z0, s1, z1, heq] at hn1
  obtain ⟨_, hn2, hok3, _⟩ := dlist_run_push hok2 0 (by decide) (by
    rw [activeNodes_two]
    simp only [Function.update_self, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, Finset.empty_subset,
      sup_of_le_left]
    exact (Finset.card_insert_le _ _).trans_lt (by simp))
  have h21 : z2 ≠ z1 ∧ z2 ≠ z0 := by
    rw [activeNodes_two] at hn2
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_empty,
      Finset.mem_insert, Finset.mem_singleton] at hn2
    exact ⟨fun h => hn2 (Or.inl h), fun h => hn2 (Or.inr h)⟩
  obtain ⟨rMid, hok4, hv3⟩ := dlist_run_remove hok3 0 z1 (by decide)
    (by simp [Function.update_self, s0, s1, z1])
  refine ⟨_, _, _, hok1, by simp [Function.update_self], hok3,
    by simp [Function.update_self], by simp [Function.update_of_ne], h10, h21.1, h21.2, rMid,
    hok4, ?_, by simp [Function.update_of_ne], hv0, hv3⟩
  dsimp only [s0, s1, z1, s2, z2] at h21 ⊢
  simp [Function.update_self, h21.1]

private theorem dlist_quota_res {ls : ℕ → List ℕ} {s : Memory.State} (hok : DListOk ls s) :
    (Memory.spec 16).clientResult s (hasQuotaProg testDListCfg) =
      if (activeNodes 2 ls).card < 3 then 1 else 0 :=
  (framedTriple_hasQuotaProg testDListEnv (testDListAlloc0.mono (le_of_eq hok.2.1.symm))
    hok.1).post.1

private theorem dlist_empty_res {ls : ℕ → List ℕ} {s : Memory.State} (hok : DListOk ls s)
    (l : ℕ) (hl : l < 2) :
    (Memory.spec 16).clientResult s (isEmptyProg ⟨testDListCfg, l⟩) =
      if ls l = [] then 1 else 0 :=
  (framedTriple_isEmptyProg (a := ⟨testDListCfg, l⟩) testDListEnv
    (testDListAlloc0.mono (le_of_eq hok.2.1.symm)) hok.1 hl).post.1

/-- End-to-end 16-bit concrete test of `IntrusiveDListPool` (`packed 10 16 4 2 3`) covering
quota/empty queries, filling capacity across list 0, middle/tail/head/singleton `removeProg`,
`popFrontProg`, recycled `allocPushFrontProg`, and preservation of external sentinels. -/
theorem test_dlist_pool_16bit_ops :
    let s0 := testDListState0
    let z0 := (Memory.spec 16).clientResult s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s1 := (Memory.spec 16).clientState s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let z1 := (Memory.spec 16).clientResult s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s2 := (Memory.spec 16).clientState s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let z2 := (Memory.spec 16).clientResult s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s3 := (Memory.spec 16).clientState s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let rMid := (Memory.spec 16).clientResult s3 (removeProg ⟨testDListCfg, z1⟩)
    let s4 := (Memory.spec 16).clientState s3 (removeProg ⟨testDListCfg, z1⟩)
    let z3 := (Memory.spec 16).clientResult s4 (allocPushFrontProg ⟨testDListCfg, 1⟩)
    let s5 := (Memory.spec 16).clientState s4 (allocPushFrontProg ⟨testDListCfg, 1⟩)
    let rTail := (Memory.spec 16).clientResult s5 (removeProg ⟨testDListCfg, z0⟩)
    let s6 := (Memory.spec 16).clientState s5 (removeProg ⟨testDListCfg, z0⟩)
    let rHead := (Memory.spec 16).clientResult s6 (removeProg ⟨testDListCfg, z2⟩)
    let s7 := (Memory.spec 16).clientState s6 (removeProg ⟨testDListCfg, z2⟩)
    let rSing := (Memory.spec 16).clientResult s7 (removeProg ⟨testDListCfg, z3⟩)
    let s8 := (Memory.spec 16).clientState s7 (removeProg ⟨testDListCfg, z3⟩)
    let z4 := (Memory.spec 16).clientResult s8 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let s9 := (Memory.spec 16).clientState s8 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let p4 := (Memory.spec 16).clientResult s9 (popFrontProg ⟨testDListCfg, 0⟩)
    let s10 := (Memory.spec 16).clientState s9 (popFrontProg ⟨testDListCfg, 0⟩)
    (Memory.spec 16).clientResult s0 (hasQuotaProg testDListCfg) = 1 ∧
    (Memory.spec 16).clientResult s0 (isEmptyProg ⟨testDListCfg, 0⟩) = 1 ∧
    (Memory.spec 16).clientResult s0 (isEmptyProg ⟨testDListCfg, 1⟩) = 1 ∧
    (Memory.spec 16).clientResult s3 (hasQuotaProg testDListCfg) = 0 ∧
    (Memory.spec 16).clientResult s3 (isEmptyProg ⟨testDListCfg, 0⟩) = 0 ∧
    (Memory.spec 16).clientResult s4 (hasQuotaProg testDListCfg) = 1 ∧
    rMid = 0 ∧ rTail = 0 ∧ rHead = 0 ∧ rSing = 1 ∧ p4 = z4 ∧ z4 < 3 ∧
    (Memory.spec 16).clientResult s10 (isEmptyProg ⟨testDListCfg, 0⟩) = 1 ∧
    (Memory.spec 16).clientResult s10 (isEmptyProg ⟨testDListCfg, 1⟩) = 1 ∧
    s10.mem 0 = 777 ∧ s10.mem (10 + testDListTotal) = 999 := by
  let s0 := testDListState0
  let z0 := (Memory.spec 16).clientResult s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let s1 := (Memory.spec 16).clientState s0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let z1 := (Memory.spec 16).clientResult s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let s2 := (Memory.spec 16).clientState s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let z2 := (Memory.spec 16).clientResult s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let s3 := (Memory.spec 16).clientState s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
  let s4 := (Memory.spec 16).clientState s3 (removeProg ⟨testDListCfg, z1⟩)
  let z3 := (Memory.spec 16).clientResult s4 (allocPushFrontProg ⟨testDListCfg, 1⟩)
  obtain ⟨_, l3, l4, _, _, hok3, hl30, hl31, h10, h21, h20, hrMid, hok4, hl40, hl41, _, _⟩ :=
    dlist_step_trace
  have hact3 : (activeNodes 2 l3).card = 3 := by
    rw [activeNodes_two, hl30, hl31]
    simp [Finset.card_insert_of_notMem, h21, h20, h10]
  have hact4 : (activeNodes 2 l4).card < 3 := by
    rw [activeNodes_two, hl40, hl41]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.empty_subset,
      sup_of_le_left]
    exact (Finset.card_insert_le _ _).trans_lt (by simp)
  obtain ⟨hz3, _, hok5, _⟩ := dlist_run_push hok4 1 (by decide) hact4
  obtain ⟨hrTail, hok6, _⟩ := dlist_run_remove hok5 0 z0 (by decide)
    (by simp [Function.update_of_ne, hl40, s0, z0])
  obtain ⟨hrHead, hok7, _⟩ := dlist_run_remove hok6 0 z2 (by decide)
    (by simp [Function.update_self, Function.update_of_ne, hl40, h20, s0, z0, s1, s2, z2])
  obtain ⟨hrSing, hok8, _⟩ := dlist_run_remove hok7 1 z3 (by decide)
    (by simp [Function.update_of_ne, Function.update_self, hl41, s0, s1, z1, s2, s3, s4, z3])
  let l8 := Function.update (Function.update (Function.update (Function.update l4 1 (z3 :: l4 1))
    0 ((Function.update l4 1 (z3 :: l4 1) 0).erase z0)) 0
    (((Function.update l4 1 (z3 :: l4 1) 0).erase z0).erase z2)) 1
    (((Function.update l4 1 (z3 :: l4 1) 1).erase z3))
  change DListOk l8 _ at hok8
  have he8 : ∀ l < 2, l8 l = [] := fun l hl => by
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · simp [l8, Function.update_self, Function.update_of_ne, hl40, h20, s0, z0, s1, s2, z2]
    · simp [l8, Function.update_self, hl41, s0, s1, z1, s2, s3, s4, z3]
  have hact8 : (activeNodes 2 l8).card < 3 := by
    rw [activeNodes_two, he8 0 (by decide), he8 1 (by decide)]
    simp
  obtain ⟨hz4, _, hok9, _⟩ := dlist_run_push hok8 0 (by decide) hact8
  obtain ⟨hp4, hok10⟩ := dlist_run_pop hok9 0 (rest := []) (by decide)
    (by rw [Function.update_self, he8 0 (by decide)])
  have he10_0 := dlist_empty_res hok10 0 (by decide)
  have he10_1 := dlist_empty_res hok10 1 (by decide)
  simp only [Function.update_self, ite_true] at he10_0
  simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), he8 1 (by decide), ite_true]
    at he10_1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrMid, hrTail, hrHead, hrSing, hp4, hz4, he10_0, he10_1,
    hok10.2.2.2.1, hok10.2.2.2.2⟩
  · simp [dlist_quota_res dlistOk0, activeNodes_two]
  · simp [dlist_empty_res dlistOk0 0 (by decide)]
  · simp [dlist_empty_res dlistOk0 1 (by decide)]
  · simp [dlist_quota_res hok3, hact3]
  · simp [dlist_empty_res hok3 0 (by decide), hl30]
  · simp [dlist_quota_res hok4, hact4]

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) tests for `IntrusiveDListPool`
(`allocPushFrontProg` and `removeProg`) at nonzero base `10`. -/
theorem test_dlist_pool_16bit_native :
    (∃ (r C : ℕ) (f : Fin r) (src : Fin 12 → Fin r) (res : Fin 1 → Fin r)
        (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x.regs ∘ src = dListListArgsWords ⟨testDListCfg, 0⟩ ∧
        memoryState f x = testDListState0 ∧
        ExecWithin 16 c x y
          (C * (memoryCost (allocPushFrontProg ⟨testDListCfg, 0⟩) testDListState0 + 1)) ∧
        memoryState f y =
          (Memory.spec 16).clientState testDListState0 (allocPushFrontProg ⟨testDListCfg, 0⟩) ∧
        y.regs (res 0) =
          (Memory.spec 16).clientResult testDListState0 (allocPushFrontProg ⟨testDListCfg, 0⟩) ∧
        y ≠ x) ∧
    (∃ (r C : ℕ) (f : Fin r) (src : Fin 12 → Fin r) (res : Fin 1 → Fin r)
        (c : Code .exact r), ¬c.ReadsWidth ∧
      let s1 := (Memory.spec 16).clientState testDListState0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
      let s2 := (Memory.spec 16).clientState s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
      let z1 := (Memory.spec 16).clientResult s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
      let s3 := (Memory.spec 16).clientState s2 (allocPushFrontProg ⟨testDListCfg, 0⟩)
      ∃ x y : Data r,
        x.regs ∘ src = dListNodeArgsWords ⟨testDListCfg, z1⟩ ∧
        memoryState f x = s3 ∧
        ExecWithin 16 c x y (C * (memoryCost (removeProg ⟨testDListCfg, z1⟩) s3 + 1)) ∧
        memoryState f y = (Memory.spec 16).clientState s3 (removeProg ⟨testDListCfg, z1⟩) ∧
        y.regs (res 0) = (Memory.spec 16).clientResult s3 (removeProg ⟨testDListCfg, z1⟩) ∧
        y ≠ x) := by
  obtain ⟨l1, l3, l4, hok1, hl10, hok3, hl30, _, _, _, _, _, hok4, hl40, _, hv0, hv3⟩ :=
    dlist_step_trace
  constructor
  · obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
      runNativeExplicit dListListArgsWords realizes_allocPushFrontProg
    obtain ⟨x, y, _, hsrc, hx, hex, hy, hres⟩ := hrun 16 ⟨testDListCfg, 0⟩ testDListState0
      (fun i => by fin_cases i <;> decide) testDListWF0 testDListEnv hv0
    refine ⟨r, C, f, src, res, c, hnw, x, y, hsrc, hx, hex, hy, hres 0, fun heq => ?_⟩
    have hmem := mem_eq_of_state_eq hx hy heq
    have h0 := (testDListRep0.2.1 0 (by decide)).2.1
    have h1 := (hok1.1.2.1 0 (by decide)).2.1
    rw [hmem] at h0
    rw [hl10] at h1
    simp only [DListChain] at h0 h1
    omega
  · obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
      runNativeExplicit dListNodeArgsWords realizes_removeProg
    let s1 := (Memory.spec 16).clientState testDListState0 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    let z1 := (Memory.spec 16).clientResult s1 (allocPushFrontProg ⟨testDListCfg, 0⟩)
    have hfit : ∀ i, Fits 16 (dListNodeArgsWords ⟨testDListCfg, z1⟩ i) := by
      have hz1_lt : z1 < 3 := by
        have h := (hok3.1.2.1 0 (by decide)).2.2 z1
        dsimp only [s1, z1] at h ⊢
        rw [hl30] at h
        exact (h (by simp)).1
      exact Fin.lastCases (hz1_lt.trans (by decide)) (fun i => by fin_cases i <;> decide)
    obtain ⟨x, y, _, hsrc, hx, hex, hy, hres⟩ := hrun 16 ⟨testDListCfg, z1⟩ _ hfit hok3.2.2.1
      testDListEnv hv3
    refine ⟨r, C, f, src, res, c, hnw, x, y, hsrc, hx, hex, hy, hres 0, fun heq => ?_⟩
    have hmem := mem_eq_of_state_eq hx hy heq
    have h3 := (hok3.1.2.1 0 (by decide)).2.1
    have h4 := (hok4.1.2.1 0 (by decide)).2.1
    rw [hmem] at h3
    rw [hl30] at h3
    rw [hl40] at h4
    have h3n : _ = _ := h3.2.2.1
    have h4n : _ = _ := h4.2.2.1
    dsimp only [s1, z1] at h3n h4n
    omega

/-- Total packed word count of `testSlabCfg`. -/
@[expose] def testSlabTotal : ℕ := SlabPoolConfig.packedWordsTotal 2 2 4 2 4 4 8 16
/-- Concrete 16-bit `PagedSlabPool` config at base `10`. -/
@[expose] def testSlabCfg : SlabPoolConfig := SlabPoolConfig.packed 10 16 4 4 8 2 2 4 2
/-- Concrete per-class geometry `(spp, sc)` (`class 0 ↦ (2, 2)`, `class 1 ↦ (1, 3)`). -/
@[expose] def testSlabGeom : ℕ → ℕ × ℕ := fun cl => if cl = 0 then (2, 2) else (1, 3)
/-- Initial zero memory with external sentinels `mem 0 = 777` and `mem (10 + total) = 999`. -/
@[expose] def testSlabMem0 : ℕ → ℕ :=
  fun a => if a = 0 then 777 else if a = 10 + testSlabTotal then 999 else 0
/-- Initial `Memory.State` for 16-bit `PagedSlabPool` tests. -/
@[expose] def testSlabState0 : Memory.State := ⟨testSlabMem0, 10 + testSlabTotal⟩

private theorem testSlabEnv : SlabPoolEnv 16 testSlabCfg :=
  SlabPoolConfig.packed_env (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem testSlabGeomValid : GeomValid testSlabCfg testSlabGeom where
  spp_pos cl hcl := by
    dsimp [testSlabGeom, testSlabCfg, SlabPoolConfig.packed] at hcl ⊢
    split_ifs <;> decide
  spp_le cl hcl := by
    dsimp [testSlabGeom, testSlabCfg, SlabPoolConfig.packed] at hcl ⊢
    split_ifs <;> decide
  cells_le cl hcl := by
    dsimp [testSlabGeom, testSlabCfg, SlabPoolConfig.packed] at hcl ⊢
    split_ifs <;> decide

private theorem testSlabWF0 : Memory.WellFormed 16 testSlabState0 :=
  wf_testMem0 testSlabTotal (by decide)

private theorem testSlabAlloc0 : testSlabCfg.Allocated testSlabState0 := fun i => by
  fin_cases i <;>
    simp [testSlabCfg, testSlabState0, testSlabTotal, SlabPoolConfig.packed,
      SlabPoolConfig.region, SlabPoolConfig.packedWordsTotal] <;>
    omega

private theorem testSlabRep0 :
    SlabPoolRep testSlabCfg testSlabGeom (fun _ => []) testSlabState0.mem :=
  SlabPoolRep.of_zero (by decide)
    (zero_lt_mem_eq (SlabPoolConfig.packed_footprint_subset 10 16 4 4 8 2 2 4 2) (by decide))

private structure SlabOk (sl : ℕ → List SlabEntry) (s : Memory.State) : Prop where
  rep : SlabPoolRep testSlabCfg testSlabGeom sl s.mem
  frontier_eq : s.frontier = 10 + testSlabTotal
  wf : Memory.WellFormed 16 s
  sentinel_lo : s.mem 0 = 777
  sentinel_hi : s.mem (10 + testSlabTotal) = 999

private theorem slabOk0 : SlabOk (fun _ => []) testSlabState0 :=
  ⟨testSlabRep0, rfl, testSlabWF0, by decide, by decide⟩

private theorem slab_run_alloc {sl : ℕ → List SlabEntry} {s : Memory.State} (hok : SlabOk sl s)
    (cl own : ℕ) (hcl : cl < 2) (hown : own < 16)
    (hquota : (sl cl).length % (testSlabGeom cl).1 = 0 → totalPages 2 testSlabGeom sl < 2) :
    let prog := allocSlabProg ⟨testSlabCfg, cl, (testSlabGeom cl).1, own⟩
    (Memory.spec 16).clientResult s prog = (sl cl).length ∧
      ∃ cs : List ℕ, cs.length = (testSlabGeom cl).2 ∧ (∀ v ∈ cs, v < 256) ∧
      SlabOk (Function.update sl cl (sl cl ++ [⟨own, cs⟩])) ((Memory.spec 16).clientState s prog) ∧
      (Memory.spec 16).ValidHistory s ((Memory.spec 16).clientHistory s prog) := by
  obtain ⟨hrep, hfr, hwf, hs0, hs1⟩ := hok
  have htr := framedTriple_allocSlabProg (a := ⟨testSlabCfg, cl, (testSlabGeom cl).1, own⟩)
    testSlabEnv hwf (testSlabAlloc0.mono (le_of_eq hfr.symm)) hrep testSlabGeomValid hcl rfl hown
    hquota
  obtain ⟨hr, cs, hlen, hcs, hrep', hfr', hwf'⟩ := htr.post
  have hs := sentinel_inv (SlabPoolConfig.packed_footprint_subset 10 16 4 4 8 2 2 4 2) (by decide)
    s _ ⟨hs0, hs1⟩ (htr.mem_eq_of_frontier_eq hfr')
  exact ⟨hr, cs, hlen, hcs, ⟨hrep', hfr'.trans hfr, hwf', hs.1, hs.2⟩, htr.validHistory⟩

private theorem slab_run_write {sl : ℕ → List SlabEntry} {s : Memory.State} (hok : SlabOk sl s)
    (cl k j v : ℕ) (hcl : cl < 2) (hk : k < (sl cl).length) (hj : j < (sl cl)[k].cells.length)
    (hv : v < 256) :
    let prog := writeCellProg ⟨testSlabCfg, cl, (testSlabGeom cl).1, (testSlabGeom cl).2, k, j, v⟩
    SlabOk (Function.update sl cl ((sl cl).set k ((sl cl)[k].setCell j v)))
      ((Memory.spec 16).clientState s prog) := by
  obtain ⟨hrep, hfr, hwf, hs0, hs1⟩ := hok
  have htr := framedTriple_writeCellProg
    (a := ⟨testSlabCfg, cl, (testSlabGeom cl).1, (testSlabGeom cl).2, k, j, v⟩) testSlabEnv hwf
    (testSlabAlloc0.mono (le_of_eq hfr.symm)) hrep testSlabGeomValid hcl rfl rfl hk hj hv
  obtain ⟨hrep', hfr', hwf'⟩ := htr.post
  have hs := sentinel_inv (SlabPoolConfig.packed_footprint_subset 10 16 4 4 8 2 2 4 2) (by decide)
    s _ ⟨hs0, hs1⟩ (htr.mem_eq_of_frontier_eq hfr')
  exact ⟨hrep', hfr'.trans hfr, hwf', hs.1, hs.2⟩

private theorem slab_run_swapRemove {sl : ℕ → List SlabEntry} {s : Memory.State}
    (hok : SlabOk sl s) (cl k : ℕ) (hcl : cl < 2) (hk : k < (sl cl).length) :
    let prog := swapRemoveSlabProg ⟨testSlabCfg, cl, (testSlabGeom cl).1, (testSlabGeom cl).2, k⟩
    (if h : k + 1 < (sl cl).length then
        (Memory.spec 16).clientResult s prog =
          (1, ((sl cl)[(sl cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
            Nat.one_pos)).owner)
      else (Memory.spec 16).clientResult s prog = (0, 0)) ∧
      SlabOk (Function.update sl cl (swapRemove (sl cl) k)) ((Memory.spec 16).clientState s prog) ∧
      (Memory.spec 16).ValidHistory s ((Memory.spec 16).clientHistory s prog) := by
  obtain ⟨hrep, hfr, hwf, hs0, hs1⟩ := hok
  have htr := framedTriple_swapRemoveSlabProg
    (a := ⟨testSlabCfg, cl, (testSlabGeom cl).1, (testSlabGeom cl).2, k⟩) testSlabEnv hwf
    (testSlabAlloc0.mono (le_of_eq hfr.symm)) hrep testSlabGeomValid hcl rfl rfl hk
  obtain ⟨hres, hrep', hfr', hwf'⟩ := htr.post
  have hs := sentinel_inv (SlabPoolConfig.packed_footprint_subset 10 16 4 4 8 2 2 4 2) (by decide)
    s _ ⟨hs0, hs1⟩ (htr.mem_eq_of_frontier_eq hfr')
  exact ⟨hres, ⟨hrep', hfr'.trans hfr, hwf', hs.1, hs.2⟩, htr.validHistory⟩

private theorem slab_step_trace :
    let s0 := testSlabState0
    let s1 := (Memory.spec 16).clientState s0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩)
    let s2 := (Memory.spec 16).clientState s1 (allocSlabProg ⟨testSlabCfg, 0, 2, 7⟩)
    let s3 := (Memory.spec 16).clientState s2 (allocSlabProg ⟨testSlabCfg, 0, 2, 9⟩)
    let s4 := (Memory.spec 16).clientState s3
      (writeCellProg ⟨testSlabCfg, 0, 2, 2, 2, 0, 42⟩)
    let s5 := (Memory.spec 16).clientState s4
      (writeCellProg ⟨testSlabCfg, 0, 2, 2, 2, 1, 99⟩)
    let s6 := (Memory.spec 16).clientState s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩)
    ∃ sl1 sl5 sl6 : ℕ → List SlabEntry,
      SlabOk sl1 s1 ∧ (sl1 0).length = 1 ∧
      SlabOk sl5 s5 ∧ (sl5 0).length = 3 ∧ (sl5 1).length = 0 ∧
      (∃ e0 e1, sl5 0 = [e0, e1, ⟨9, [42, 99]⟩]) ∧
      (Memory.spec 16).clientResult s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩) = (1, 9) ∧
      SlabOk sl6 s6 ∧ (sl6 0).length = 2 ∧ (sl6 1).length = 0 ∧
      (∃ e1, sl6 0 = [⟨9, [42, 99]⟩, e1]) ∧
      (Memory.spec 16).clientResult s0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩) = 0 ∧
      (Memory.spec 16).clientResult s2 (allocSlabProg ⟨testSlabCfg, 0, 2, 9⟩) = 2 ∧
      (Memory.spec 16).ValidHistory s0
        ((Memory.spec 16).clientHistory s0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩)) ∧
      (Memory.spec 16).ValidHistory s5
        ((Memory.spec 16).clientHistory s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩)) := by
  obtain ⟨hk0, cs0, _, _, hok1, hv0⟩ := slab_run_alloc slabOk0 0 5 (by decide) (by decide)
    (fun _ => by simp [totalPages, classPages])
  obtain ⟨_, cs1, _, _, hok2, _⟩ := slab_run_alloc hok1 0 7 (by decide) (by decide)
    (fun h => by simp [Function.update_self, testSlabGeom] at h)
  obtain ⟨hk2, cs2, hlen2, _, hok3, _⟩ := slab_run_alloc hok2 0 9 (by decide) (by decide)
    (fun _ => by
      simp [totalPages, Finset.sum_range_succ, Function.update_self, Function.update_of_ne,
        classPages, testSlabGeom])
  have hcl2 : cs2.length = 2 := hlen2
  have hok4 := slab_run_write hok3 0 2 0 42 (by decide) (by simp [Function.update_self])
    (by simp [Function.update_self, hcl2]) (by decide)
  have hok5 := slab_run_write hok4 0 2 1 99 (by decide) (by simp [Function.update_self])
    (by simp [Function.update_self, SlabEntry.setCell, hcl2]) (by decide)
  obtain ⟨hres5, hok6, hv5⟩ := slab_run_swapRemove hok5 0 0 (by decide)
    (by simp [Function.update_self])
  simp only [Function.update_self, List.length_set, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, List.getElem_set_self, List.getElem_append_right,
    le_refl, tsub_self, List.getElem_cons_zero] at hres5
  simp only [List.length_nil] at hk0
  simp only [Function.update_self, List.length_append, List.length_cons, List.length_nil,
    Nat.reduceAdd] at hk2
  have hcs2_len : cs2.length = 2 := by
    simp only [testSlabGeom, ↓reduceIte] at hlen2
    exact hlen2
  rcases cs2 with _ | ⟨a0, _ | ⟨a1, _ | rest⟩⟩
  · simp at hcs2_len
  · simp at hcs2_len
  · exact ⟨_, _, _, hok1, by simp [Function.update_self], hok5, by simp [Function.update_self],
      by simp [Function.update_of_ne],
      ⟨⟨5, cs0⟩, ⟨7, cs1⟩, by simp [Function.update_self, SlabEntry.setCell]⟩,
      hres5, hok6, by simp [Function.update_self, swapRemove], by simp [Function.update_of_ne],
      ⟨⟨7, cs1⟩, by simp [Function.update_self, swapRemove, SlabEntry.setCell]⟩,
      hk0, hk2, hv0, hv5⟩
  · simp at hcs2_len

private theorem slab_quota_res {sl : ℕ → List SlabEntry} {s : Memory.State} (hok : SlabOk sl s) :
    (Memory.spec 16).clientResult s (hasPageQuotaProg testSlabCfg) =
      if totalPages 2 testSlabGeom sl < 2 then 1 else 0 :=
  (framedTriple_hasPageQuotaProg testSlabEnv (testSlabAlloc0.mono (le_of_eq hok.frontier_eq.symm))
    hok.rep).post.1

private theorem slab_owner_res {sl : ℕ → List SlabEntry} {s : Memory.State} (hok : SlabOk sl s)
    (cl k : ℕ) (hcl : cl < 2) (hk : k < (sl cl).length) :
    (Memory.spec 16).clientResult s (readOwnerProg ⟨testSlabCfg, cl, (testSlabGeom cl).1, k⟩) =
      (sl cl)[k].owner :=
  (framedTriple_readOwnerProg (a := ⟨testSlabCfg, cl, (testSlabGeom cl).1, k⟩) testSlabEnv
    (testSlabAlloc0.mono (le_of_eq hok.frontier_eq.symm)) hok.rep testSlabGeomValid hcl rfl
    hk).post.1

private theorem slab_cell_res {sl : ℕ → List SlabEntry} {s : Memory.State} (hok : SlabOk sl s)
    (cl k j : ℕ) (hcl : cl < 2) (hk : k < (sl cl).length) (hj : j < (sl cl)[k].cells.length) :
    (Memory.spec 16).clientResult s
      (readCellProg ⟨testSlabCfg, cl, (testSlabGeom cl).1, (testSlabGeom cl).2, k, j⟩) =
      (sl cl)[k].cells[j] :=
  (framedTriple_readCellProg
    (a := ⟨testSlabCfg, cl, (testSlabGeom cl).1, (testSlabGeom cl).2, k, j⟩) testSlabEnv
    (testSlabAlloc0.mono (le_of_eq hok.frontier_eq.symm)) hok.rep testSlabGeomValid hcl rfl rfl hk
    hj).post.1

/-- End-to-end 16-bit concrete test of `PagedSlabPool` (`packed 10 16 4 4 8 2 2 4 2`) covering
`of_zero`, page quota exhaustion on 3 class-0 slabs across 2 pages, cell/owner read/write,
`swapRemoveSlabProg` (`k = 0`) relocation and page-1 reclamation, class-1 allocation onto the
reclaimed page, and preservation of external sentinels. -/
theorem test_slab_pool_16bit_ops :
    let s0 := testSlabState0
    let k0 := (Memory.spec 16).clientResult s0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩)
    let s1 := (Memory.spec 16).clientState s0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩)
    let s2 := (Memory.spec 16).clientState s1 (allocSlabProg ⟨testSlabCfg, 0, 2, 7⟩)
    let k2 := (Memory.spec 16).clientResult s2 (allocSlabProg ⟨testSlabCfg, 0, 2, 9⟩)
    let s3 := (Memory.spec 16).clientState s2 (allocSlabProg ⟨testSlabCfg, 0, 2, 9⟩)
    let s4 := (Memory.spec 16).clientState s3
      (writeCellProg ⟨testSlabCfg, 0, 2, 2, 2, 0, 42⟩)
    let s5 := (Memory.spec 16).clientState s4
      (writeCellProg ⟨testSlabCfg, 0, 2, 2, 2, 1, 99⟩)
    let sr := (Memory.spec 16).clientResult s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩)
    let s6 := (Memory.spec 16).clientState s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩)
    let kC1 := (Memory.spec 16).clientResult s6 (allocSlabProg ⟨testSlabCfg, 1, 1, 11⟩)
    let s7 := (Memory.spec 16).clientState s6 (allocSlabProg ⟨testSlabCfg, 1, 1, 11⟩)
    (Memory.spec 16).clientResult s0 (hasPageQuotaProg testSlabCfg) = 1 ∧
    k0 = 0 ∧ k2 = 2 ∧
    (Memory.spec 16).clientResult s5 (hasPageQuotaProg testSlabCfg) = 0 ∧
    (Memory.spec 16).clientResult s5 (readOwnerProg ⟨testSlabCfg, 0, 2, 2⟩) = 9 ∧
    (Memory.spec 16).clientResult s5 (readCellProg ⟨testSlabCfg, 0, 2, 2, 2, 0⟩) = 42 ∧
    (Memory.spec 16).clientResult s5 (readCellProg ⟨testSlabCfg, 0, 2, 2, 2, 1⟩) = 99 ∧
    sr = (1, 9) ∧
    (Memory.spec 16).clientResult s6 (readOwnerProg ⟨testSlabCfg, 0, 2, 0⟩) = 9 ∧
    (Memory.spec 16).clientResult s6 (readCellProg ⟨testSlabCfg, 0, 2, 2, 0, 0⟩) = 42 ∧
    (Memory.spec 16).clientResult s6 (readCellProg ⟨testSlabCfg, 0, 2, 2, 0, 1⟩) = 99 ∧
    (Memory.spec 16).clientResult s6 (hasPageQuotaProg testSlabCfg) = 1 ∧
    kC1 = 0 ∧
    (Memory.spec 16).clientResult s7 (readOwnerProg ⟨testSlabCfg, 1, 1, 0⟩) = 11 ∧
    s7.mem 0 = 777 ∧ s7.mem (10 + testSlabTotal) = 999 := by
  obtain ⟨_, sl5, sl6, _, _, hok5, hlen50, hlen51, ⟨e0, e1, hsl5⟩, hsr,
    hok6, hlen60, hlen61, ⟨e61, hsl6⟩, hk0, hk2, _, _⟩ := slab_step_trace
  have htp5 : totalPages 2 testSlabGeom sl5 = 2 := by
    simp only [totalPages, Finset.sum_range_succ, Finset.sum_range_zero, hlen50, hlen51,
      classPages, testSlabGeom]
    decide
  have htp6 : totalPages 2 testSlabGeom sl6 = 1 := by
    simp only [totalPages, Finset.sum_range_succ, Finset.sum_range_zero, hlen60, hlen61,
      classPages, testSlabGeom]
    decide
  obtain ⟨hkC1, _, _, _, hok7, _⟩ := slab_run_alloc hok6 1 11 (by decide) (by decide)
    (fun _ => by omega)
  have hq0 := slab_quota_res slabOk0
  have hq5 := slab_quota_res hok5
  have hq6 := slab_quota_res hok6
  have ho5 := slab_owner_res hok5 0 2 (by decide) (by simp [hlen50])
  have hc50 := slab_cell_res hok5 0 2 0 (by decide) (by simp [hlen50]) (by simp [hsl5])
  have hc51 := slab_cell_res hok5 0 2 1 (by decide) (by simp [hlen50]) (by simp [hsl5])
  have ho6 := slab_owner_res hok6 0 0 (by decide) (by simp [hlen60])
  have hc60 := slab_cell_res hok6 0 0 0 (by decide) (by simp [hlen60]) (by simp [hsl6])
  have hc61 := slab_cell_res hok6 0 0 1 (by decide) (by simp [hlen60]) (by simp [hsl6])
  have ho7 := slab_owner_res hok7 1 0 (by decide) (by simp [Function.update_self, hlen61])
  simp only [totalPages, Finset.sum_range_succ, Finset.sum_range_zero, classPages,
    List.length_nil, zero_add, Nat.zero_lt_succ, ite_true] at hq0
  simp only [htp5, htp6, Nat.lt_irrefl, Nat.one_lt_two, ite_false, ite_true] at hq5 hq6
  simp only [hsl5, hsl6, List.getElem_cons_zero, List.getElem_cons_succ]
    at ho5 hc50 hc51 ho6 hc60 hc61
  simp only [Function.update_self, hlen61, List.getElem_append_right, le_refl, tsub_self,
    List.getElem_cons_zero] at hkC1 ho7
  exact ⟨hq0, hk0, hk2, hq5, ho5, hc50, hc51, hsr, ho6, hc60, hc61, hq6, hkC1, ho7,
    hok7.sentinel_lo, hok7.sentinel_hi⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) tests for `PagedSlabPool`
(`allocSlabProg` and `swapRemoveSlabProg`) at nonzero base `10`. -/
theorem test_slab_pool_16bit_native :
    (∃ (r C : ℕ) (f : Fin r) (src : Fin 19 → Fin r) (res : Fin 1 → Fin r)
        (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x.regs ∘ src = slabAllocArgsWords ⟨testSlabCfg, 0, 2, 5⟩ ∧
        memoryState f x = testSlabState0 ∧
        ExecWithin 16 c x y
          (C * (memoryCost (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩) testSlabState0 + 1)) ∧
        memoryState f y =
          (Memory.spec 16).clientState testSlabState0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩) ∧
        y.regs (res 0) =
          (Memory.spec 16).clientResult testSlabState0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩) ∧
        y ≠ x) ∧
    (∃ (r C : ℕ) (f : Fin r) (src : Fin 20 → Fin r) (res : Fin 2 → Fin r)
        (c : Code .exact r), ¬c.ReadsWidth ∧
      let s1 := (Memory.spec 16).clientState testSlabState0 (allocSlabProg ⟨testSlabCfg, 0, 2, 5⟩)
      let s2 := (Memory.spec 16).clientState s1 (allocSlabProg ⟨testSlabCfg, 0, 2, 7⟩)
      let s3 := (Memory.spec 16).clientState s2 (allocSlabProg ⟨testSlabCfg, 0, 2, 9⟩)
      let s4 := (Memory.spec 16).clientState s3
        (writeCellProg ⟨testSlabCfg, 0, 2, 2, 2, 0, 42⟩)
      let s5 := (Memory.spec 16).clientState s4
        (writeCellProg ⟨testSlabCfg, 0, 2, 2, 2, 1, 99⟩)
      ∃ x y : Data r,
        x.regs ∘ src = slabRemoveArgsWords ⟨testSlabCfg, 0, 2, 2, 0⟩ ∧
        memoryState f x = s5 ∧
        ExecWithin 16 c x y
          (C * (memoryCost (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩) s5 + 1)) ∧
        memoryState f y =
          (Memory.spec 16).clientState s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩) ∧
        (∀ i, y.regs (res i) = WordEncoding.encode
          ((Memory.spec 16).clientResult s5 (swapRemoveSlabProg ⟨testSlabCfg, 0, 2, 2, 0⟩)) i) ∧
        y ≠ x) := by
  obtain ⟨sl1, sl5, sl6, hok1, hsl1, hok5, hlen50, _, _, _, hok6, hlen60, _, _, _, _, hv0, hv5⟩ :=
    slab_step_trace
  constructor
  · obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
      runNativeExplicit slabAllocArgsWords realizes_allocSlabProg
    obtain ⟨x, y, _, hsrc, hx, hex, hy, hres⟩ := hrun 16 ⟨testSlabCfg, 0, 2, 5⟩ testSlabState0
      (fun i => by fin_cases i <;> decide) testSlabWF0 testSlabEnv hv0
    refine ⟨r, C, f, src, res, c, hnw, x, y, hsrc, hx, hex, hy, hres 0, fun heq => ?_⟩
    have hmem := mem_eq_of_state_eq hx hy heq
    have h0 := testSlabRep0.clsCount_eq 0 (by decide)
    have h1 := hok1.rep.clsCount_eq 0 (by decide)
    have heq' := congrArg (fun m => readPacked (testSlabCfg.base + testSlabCfg.clsCountOff)
      testSlabCfg.ptrBits testSlabCfg.w m 0) hmem
    have hcontra : ([] : List SlabEntry).length = (sl1 0).length :=
      h0.symm.trans (heq'.trans h1)
    simp only [List.length_nil, hsl1] at hcontra
    omega
  · obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
      runNativeExplicit slabRemoveArgsWords realizes_swapRemoveSlabProg
    obtain ⟨x, y, _, hsrc, hx, hex, hy, hres⟩ := hrun 16 ⟨testSlabCfg, 0, 2, 2, 0⟩ _
      (fun i => by fin_cases i <;> decide) hok5.wf testSlabEnv hv5
    refine ⟨r, C, f, src, res, c, hnw, x, y, hsrc, hx, hex, hy, hres, fun heq => ?_⟩
    have hmem := mem_eq_of_state_eq hx hy heq
    have h5 := hok5.rep.clsCount_eq 0 (by decide)
    have h6 := hok6.rep.clsCount_eq 0 (by decide)
    have heq' := congrArg (fun m => readPacked (testSlabCfg.base + testSlabCfg.clsCountOff)
      testSlabCfg.ptrBits testSlabCfg.w m 0) hmem
    have hcontra : (sl5 0).length = (sl6 0).length := h5.symm.trans (heq'.trans h6)
    omega

end CslibFrontierTests.DataStructure.WordRAM.PagedSlabPool
