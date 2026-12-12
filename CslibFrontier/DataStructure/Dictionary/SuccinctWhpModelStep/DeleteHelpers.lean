/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.Invariants
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.MapRel
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.UpdateSimp

/-!
# Shared Deletion, Relocation, and Pre-Tick Stage Helpers for `SuccinctWhpModelStep`

This internal helper module (imported privately by `DeleteLast` and `DeleteReloc`, so none of its
declarations enter the public export closure of `SuccinctWhpModelStep`) factors the shared
combinators for `fastDelete`:
* `SliceMapRel` and `BufMapRel` last-slot deletion, swap-with-last relocation, and conditional
  `ValidWhpSlice` deletion;
* slice-projection lemmas for `fastDeleteRemove` and `fastDeleteMoveLast` at live, Overmars,
  rebuild, and off-bucket slice indices;
* `deleteOrig`, the `FastDeleteFrame` transition bundle (with constructors `of_last` and `of_reloc`
  plus `stage2_unchanged`), and shared post-delete invariant assembly
  (`fastDelete_afterDel_of_slices`) covering `CoreFastInv`, off-bucket `OvermarsBucketInv`,
  `PreOvermarsBucketInv`, and `ValidEpochStagePreTick`.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.Tactic
open Finset
open scoped BigOperators

private theorem keyHashes_of_quotient_match {c U n_max loc : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {u : Fin U}
    (hq : fs.quotArr (fs.physSlot n_max
      (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) loc) =
        keyQuotient (bWhp n_max) u.val) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    fs.rKeyAt c U n_max θ b loc = fpReducedKey c U n_max θ.fp u ∧
      ∀ salt, fs.fpAt c U n_max θ salt b loc = fpOfSalt c U n_max θ.fp salt u := by
  intro b
  have hkey : fs.keyValAt c U n_max θ.bkt b loc = u.val := by
    dsimp only [FastState.keyValAt, b]
    rw [hq]
    exact feistelReconstruct_feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  refine ⟨?_, fun salt => ?_⟩
  · simp [FastState.rKeyAt, hkey, u.isLt]
  · simp [FastState.fpAt, fpOfSalt, hkey, u.isLt]

private theorem rebRole_props {r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3) (hne : r₁ ≠ r₂) :
    3 - r₁ - r₂ < 3 ∧ 3 - r₁ - r₂ ≠ r₁ ∧ 3 - r₁ - r₂ ≠ r₂ :=
  ⟨by omega, by omega, by omega⟩

private theorem lt_of_lt_update_le {cnt : ℕ → ℕ} {b k b' loc : ℕ} (hk : k ≤ cnt b)
    (h : loc < Function.update cnt b k b') : loc < cnt b' := by
  by_cases hbb : b' = b
  · subst hbb; rw [Function.update_self] at h; omega
  · rwa [Function.update_of_ne hbb] at h

/-- Coordinate in `fs` whose item occupies `(b', l)` after deleting `(b, loc_del)` and (when
`loc_del < loc_last`) relocating `(b, loc_last)` into `(b, loc_del)`. When `loc_del = loc_last`,
every active coordinate satisfies `l < loc_last` on bucket `b`, so this equals `l` identically. -/
abbrev deleteOrig (b loc_del loc_last b' l : ℕ) : ℕ :=
  if b' = b ∧ l = loc_del then loc_last else l

private theorem deleteOrig_lt {cnt : ℕ → ℕ} {b loc_del loc_last b' l : ℕ}
    (hcnt : cnt b = loc_last + 1)
    (hl : l < Function.update cnt b loc_last b') :
    deleteOrig b loc_del loc_last b' l < cnt b' := by
  by_cases hbd : b' = b ∧ l = loc_del
  · rw [hbd.1, hbd.2]; simp only [deleteOrig, and_self, ↓reduceIte]; omega
  · simp only [deleteOrig, hbd, ↓reduceIte]
    exact lt_of_lt_update_le (by omega) hl

private theorem deleteOrig_ne_del {b loc_del loc_last l : ℕ}
    (hl : l < loc_last) :
    deleteOrig b loc_del loc_last b l ≠ loc_del := by
  simp only [deleteOrig, true_and]; split_ifs <;> omega

private theorem deleteOrig_inj {cnt : ℕ → ℕ} {b loc_del loc_last b' l₁ l₂ : ℕ}
    (h₁ : l₁ < Function.update cnt b loc_last b')
    (h₂ : l₂ < Function.update cnt b loc_last b')
    (heq : deleteOrig b loc_del loc_last b' l₁ = deleteOrig b loc_del loc_last b' l₂) :
    l₁ = l₂ := by
  rcases eq_or_ne b' b with rfl | hbb
  · rw [Function.update_self] at h₁ h₂
    simp only [deleteOrig, true_and] at heq; split_ifs at heq <;> omega
  · simpa only [deleteOrig, hbb, false_and, ↓reduceIte] using heq

private theorem deleteOrig_bwd {cnt : ℕ → ℕ} {b loc_del loc_last b' loc : ℕ}
    (hcnt : cnt b = loc_last + 1) (hld_lt : loc_del < loc_last + 1)
    (hloc : loc < cnt b') (hne : ¬(b' = b ∧ loc = loc_del)) :
    ∃ loc' < Function.update cnt b loc_last b', deleteOrig b loc_del loc_last b' loc' = loc := by
  rcases eq_or_ne b' b with rfl | hbb
  · rw [Function.update_self]
    by_cases hll : loc = loc_last
    · exact ⟨loc_del, by omega, hll ▸ ite_eq_left ⟨rfl, rfl⟩⟩
    · exact ⟨loc, by omega, ite_eq_right fun ⟨_, h⟩ => hne ⟨rfl, h⟩⟩
  · update_simp using ⟨loc, hloc, ite_eq_right fun ⟨h, _⟩ => hbb h⟩

private theorem deleteOrig_eq_self {cnt : ℕ → ℕ} {b loc_del loc_last b' l : ℕ}
    (heq : loc_del = loc_last) (hl : l < Function.update cnt b loc_last b') :
    deleteOrig b loc_del loc_last b' l = l :=
  ite_eq_right fun ⟨h1, h2⟩ => by subst h1; rw [Function.update_self] at hl; omega

private theorem option_ite_update_none_eq_some {α β : Type*} [DecidableEq α]
    {P : Prop} [Decidable P] {m : α → Option β} {k₀ k : α} {v : β}
    (h : (if P then Function.update m k₀ none else m) k = some v) :
    m k = some v ∧ ¬(P ∧ k = k₀) := by
  by_cases hp : P ∧ k = k₀
  · obtain ⟨hp, rfl⟩ := hp
    rw [ite_eq_left hp, Function.update_self] at h; cases h
  · exact ⟨(UpdateSimp.ite_update_of_ne _ _ _ _ fun hp' hk => hp ⟨hp', hk⟩).symm.trans h, hp⟩

private theorem option_ite_update_some_eq_some {α β : Type*} [DecidableEq α]
    {P : Prop} [Decidable P] {m : α → Option β} {k₀ k : α} {v₀ v : β}
    (h : (if P then Function.update m k₀ (some v₀) else m) k = some v) :
    (P ∧ k = k₀ ∧ v = v₀) ∨ (m k = some v ∧ ¬(P ∧ k = k₀)) := by
  by_cases hp : P ∧ k = k₀
  · obtain ⟨hp, rfl⟩ := hp
    rw [ite_eq_left hp, Function.update_self, Option.some.injEq] at h
    exact .inl ⟨hp, rfl, h.symm⟩
  · exact .inr ⟨(UpdateSimp.ite_update_of_ne _ _ _ _ fun hp' hk => hp ⟨hp', hk⟩).symm.trans h, hp⟩

private theorem lt_update_of_succ_iff {cnt : ℕ → ℕ} {b₀ n b loc : ℕ} (hcnt : cnt b₀ = n + 1) :
    loc < Function.update cnt b₀ n b ↔ loc < cnt b ∧ ¬(b = b₀ ∧ loc = n) := by
  rcases eq_or_ne b b₀ with rfl | hb
  · rw [Function.update_self]; omega
  · rw [Function.update_of_ne hb]; exact ⟨fun h => ⟨h, fun h' => hb h'.1⟩, And.left⟩

private theorem sliceMapRel_of_some_iff {f : ℕ → ℕ} {P : ℕ → Prop} {X : ℕ} {m : ℕ → Option ℕ}
    (hsome : ∀ fp loc, m fp = some loc ↔ loc < X ∧ P loc ∧ f loc = fp) :
    SliceMapRel f P X m := by
  refine ⟨fun fp => ?_, hsome⟩
  rw [Option.eq_none_iff_forall_not_mem]
  refine ⟨fun hall loc hlt hp heq => hall loc ((hsome fp loc).mpr ⟨hlt, hp, heq⟩),
    fun hall loc hmem => ?_⟩
  obtain ⟨hlt, hp, heq⟩ := (hsome fp loc).mp hmem
  exact hall loc hlt hp heq

theorem sliceMapRel_delete_last {f : ℕ → ℕ} {P : ℕ → Prop} {X : ℕ} {m : ℕ → Option ℕ}
    (hrel : SliceMapRel f P (X + 1) m) (hp : P X) :
    SliceMapRel f P X (Function.update m (f X) none) := by
  refine sliceMapRel_of_some_iff fun fp loc => ?_
  by_cases hfp : fp = f X
  · subst hfp
    simp only [Function.update_self, reduceCtorEq, false_iff]
    rintro ⟨hlt, hpl, heq⟩
    exact Nat.ne_of_lt hlt (hrel.inj (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self X) hpl hp heq)
  · rw [Function.update_of_ne hfp, hrel.2 fp loc]
    exact ⟨fun ⟨hlt, hpl, heq⟩ =>
      ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (fun h => hfp (h ▸ heq.symm)), hpl, heq⟩,
      fun ⟨hlt, hpl, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, hpl, heq⟩⟩

theorem sliceMapRel_skip_last {f : ℕ → ℕ} {P : ℕ → Prop} {X : ℕ} {m : ℕ → Option ℕ}
    (hrel : SliceMapRel f P (X + 1) m) (hnp : ¬P X) :
    SliceMapRel f P X m :=
  sliceMapRel_of_some_iff fun fp loc => by
    rw [hrel.2 fp loc]
    exact ⟨fun ⟨hlt, hpl, heq⟩ =>
      ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (fun h => hnp (h ▸ hpl)), hpl, heq⟩,
      fun ⟨hlt, hpl, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, hpl, heq⟩⟩

/-- Relocating `loc_last` into `loc_del < cur ≤ loc_last` across a prefix `0 .. cur - 1`, assuming
no collision between `f loc_last` and any remaining active item `< cur \ {loc_del}`. -/
theorem sliceMapRel_relocate_prefix {f f' : ℕ → ℕ} {P P' : ℕ → Prop} [DecidablePred P]
    {loc_del cur loc_last : ℕ} {m0 : ℕ → Option ℕ}
    (hrel : SliceMapRel f P cur m0)
    (hlt_cur : loc_del < cur)
    (hno_coll : P loc_last → ∀ l < cur, l ≠ loc_del → P l → f l ≠ f loc_last)
    (hf_pres : ∀ loc < cur, loc ≠ loc_del → f' loc = f loc)
    (hf_del : f' loc_del = f loc_last)
    (hP_pres : ∀ loc < cur, loc ≠ loc_del → (P' loc ↔ P loc))
    (hP_del : P' loc_del ↔ P loc_last) :
    let m1 := if P loc_del then Function.update m0 (f loc_del) none else m0
    SliceMapRel f' P' cur
      (if P loc_last then Function.update m1 (f loc_last) (some loc_del) else m1) := by
  intro m1
  refine sliceMapRel_of_some_iff fun fp loc => ⟨fun hs => ?_, ?_⟩
  · rcases option_ite_update_some_eq_some hs with ⟨hpl, rfl, rfl⟩ | ⟨hs, -⟩
    · exact ⟨hlt_cur, hP_del.mpr hpl, hf_del⟩
    · obtain ⟨h0s, hnd⟩ := option_ite_update_none_eq_some hs
      obtain ⟨hlt_c, hpl_loc, hfl_eq⟩ := (hrel.2 fp loc).mp h0s
      have hne_del : loc ≠ loc_del := fun h => hnd ⟨h ▸ hpl_loc, h ▸ hfl_eq.symm⟩
      exact ⟨hlt_c, (hP_pres loc hlt_c hne_del).mpr hpl_loc,
        (hf_pres loc hlt_c hne_del).trans hfl_eq⟩
  · rintro ⟨hlt_c, hp', hf'_eq⟩
    by_cases hld : loc = loc_del
    · subst hld
      obtain rfl : fp = f loc_last := hf'_eq.symm.trans hf_del
      rw [ite_eq_left (hP_del.mp hp'), Function.update_self]
    · have hpl_loc : P loc := (hP_pres loc hlt_c hld).mp hp'
      have hfl_eq : f loc = fp := (hf_pres loc hlt_c hld).symm.trans hf'_eq
      rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun hpl heq =>
        hno_coll hpl loc hlt_c hld hpl_loc (hfl_eq.trans heq)]
      dsimp only [m1]
      rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun hpd heq =>
        hld (hrel.inj hlt_c hlt_cur hpl_loc hpd (hfl_eq.trans heq))]
      exact (hrel.2 fp loc).mpr ⟨hlt_c, hpl_loc, hfl_eq⟩

/-- Relocating `loc_last` into `loc_del < loc_last` across a full slice `0 .. loc_last`
(`loc_last + 1 → loc_last`). -/
theorem sliceMapRel_relocate_full {f f' : ℕ → ℕ} {P P' : ℕ → Prop} [DecidablePred P]
    {loc_del loc_last : ℕ} {m0 : ℕ → Option ℕ}
    (hrel : SliceMapRel f P (loc_last + 1) m0)
    (hlt_del : loc_del < loc_last)
    (hf_pres : ∀ loc < loc_last, loc ≠ loc_del → f' loc = f loc)
    (hf_del : f' loc_del = f loc_last)
    (hP_pres : ∀ loc < loc_last, loc ≠ loc_del → (P' loc ↔ P loc))
    (hP_del : P' loc_del ↔ P loc_last) :
    let m1 := if P loc_del then Function.update m0 (f loc_del) none else m0
    (P loc_last → (m1 (f loc_last)).isSome = true) ∧
    SliceMapRel f' P' loc_last
      (if P loc_last then Function.update m1 (f loc_last) (some loc_del) else m1) := by
  intro m1
  have hno_coll : P loc_last → ∀ l < loc_last, l ≠ loc_del → P l → f l ≠ f loc_last :=
    fun hpl l hl _ hpl_l heq =>
      Nat.ne_of_lt hl (hrel.inj (Nat.lt_succ_of_lt hl) (Nat.lt_succ_self _) hpl_l hpl heq)
  refine ⟨fun hpl => ?_, ?_⟩
  · have h : m1 (f loc_last) = some loc_last := by
      dsimp only [m1]
      rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun hpd heq => Nat.ne_of_gt hlt_del
        (hrel.inj (Nat.lt_succ_self _) (by omega) hpl hpd heq)]
      exact (hrel.2 (f loc_last) loc_last).mpr ⟨Nat.lt_succ_self _, hpl, rfl⟩
    rw [h]
    rfl
  · by_cases hpl : P loc_last
    · have h := sliceMapRel_relocate_prefix (sliceMapRel_delete_last hrel hpl) hlt_del hno_coll
        hf_pres hf_del hP_pres hP_del
      dsimp only at h
      rw [ite_eq_left hpl] at h ⊢
      have hm_eq : Function.update (if P loc_del then
            Function.update (Function.update m0 (f loc_last) none) (f loc_del) none
          else Function.update m0 (f loc_last) none) (f loc_last) (some loc_del) =
          Function.update m1 (f loc_last) (some loc_del) := by
        dsimp only [m1]
        split_ifs with hpd
        · have hne : f loc_last ≠ f loc_del := fun heq => Nat.ne_of_gt hlt_del
            (hrel.inj (Nat.lt_succ_self _) (by omega) hpl hpd heq)
          rw [Function.update_comm hne, Function.update_idem]
        · rw [Function.update_idem]
      rwa [hm_eq] at h
    · exact sliceMapRel_relocate_prefix (sliceMapRel_skip_last hrel hpl) hlt_del hno_coll
        hf_pres hf_del hP_pres hP_del

/-- Conditional deletion of a single fingerprint from a valid WHP B+-tree slice. -/
theorem validWhpSlice_delete_if {c n_max ins fp : ℕ} {sl : BTreeSlice} {m : ℕ → Option ℕ}
    {P : Prop} [Decidable P]
    (hv : ValidWhpSlice n_max ins sl m) (hth : whpThreshold c ≤ n_max)
    (hins : ins ≤ 8 * (slabScale n_max) ^ 12) (hfp : fp < 2 ^ fpBitsWhp n_max) :
    ValidWhpSlice n_max ins
      (if P then btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl fp
       else sl)
      (if P then Function.update m fp none else m) := by
  split_ifs
  · exact hv.delete_spec hth hins hfp
  · exact hv

/-- Deleting `loc_last` when `bktCnt b₀ = loc_last + 1` shrinks to `loc_last`. -/
private theorem bufMapRel_delete_last {M tag b₀ loc_last : ℕ} {bktCnt : ℕ → ℕ}
    {locSt locSt' rKeyOf rKeyOf' : ℕ → ℕ → ℕ} {m0 : ℕ → Option (ℕ × ℕ)}
    (hrel : BufMapRel M tag bktCnt locSt rKeyOf m0)
    (_hb₀ : b₀ < M) (hcnt₀ : bktCnt b₀ = loc_last + 1)
    (hinj : ∀ b < M, ∀ loc < bktCnt b, locSt b loc = tag → locSt b₀ loc_last = tag →
      rKeyOf b loc = rKeyOf b₀ loc_last → b = b₀ ∧ loc = loc_last)
    (hst_pres : ∀ b < M, ∀ loc < (Function.update bktCnt b₀ loc_last) b,
      locSt' b loc = locSt b loc)
    (hrk_pres : ∀ b < M, ∀ loc < (Function.update bktCnt b₀ loc_last) b,
      rKeyOf' b loc = rKeyOf b loc) :
    BufMapRel M tag (Function.update bktCnt b₀ loc_last) locSt' rKeyOf'
      (if locSt b₀ loc_last = tag then Function.update m0 (rKeyOf b₀ loc_last) none else m0) := by
  refine BufMapRel.of_some_iff fun rk b loc => ⟨fun hs => ?_, ?_⟩
  · obtain ⟨h0s, hne⟩ := option_ite_update_none_eq_some hs
    obtain ⟨hb, hloc, hst0, hrk0⟩ := (hrel.2 rk b loc).mp h0s
    have hloc' := (lt_update_of_succ_iff hcnt₀).mpr
      ⟨hloc, fun ⟨h1, h2⟩ => hne ⟨h1 ▸ h2 ▸ hst0, h1 ▸ h2 ▸ hrk0.symm⟩⟩
    exact ⟨hb, hloc', (hst_pres b hb loc hloc').trans hst0,
      (hrk_pres b hb loc hloc').trans hrk0⟩
  · rintro ⟨hb, hloc', hst', hrk'⟩
    obtain ⟨hloc, hne⟩ := (lt_update_of_succ_iff hcnt₀).mp hloc'
    have hst0 : locSt b loc = tag := (hst_pres b hb loc hloc').symm.trans hst'
    have hrk0 : rKeyOf b loc = rk := (hrk_pres b hb loc hloc').symm.trans hrk'
    rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun htl heq =>
      hne (hinj b hb loc hloc hst0 htl (hrk0.trans heq))]
    exact (hrel.2 rk b loc).mpr ⟨hb, hloc, hst0, hrk0⟩

/-- Relocating `(b₀, loc_last)` into `(b₀, loc_del)` (`loc_del < loc_last`) in `BufMapRel`. -/
private theorem bufMapRel_relocate_last {M tag b₀ loc_del loc_last : ℕ} {bktCnt : ℕ → ℕ}
    {locSt locSt' rKeyOf rKeyOf' : ℕ → ℕ → ℕ} {m0 : ℕ → Option (ℕ × ℕ)}
    (hrel : BufMapRel M tag bktCnt locSt rKeyOf m0)
    (hb₀ : b₀ < M) (hcnt₀ : bktCnt b₀ = loc_last + 1) (hlt_del : loc_del < loc_last)
    (hinj : ∀ b₁ < M, ∀ l₁ < bktCnt b₁, ∀ b₂ < M, ∀ l₂ < bktCnt b₂,
      locSt b₁ l₁ = tag → locSt b₂ l₂ = tag → rKeyOf b₁ l₁ = rKeyOf b₂ l₂ → b₁ = b₂ ∧ l₁ = l₂)
    (hst_pres : ∀ b < M, ∀ loc < (Function.update bktCnt b₀ loc_last) b,
      ¬(b = b₀ ∧ loc = loc_del) → locSt' b loc = locSt b loc)
    (hst_del : locSt' b₀ loc_del = locSt b₀ loc_last)
    (hrk_pres : ∀ b < M, ∀ loc < (Function.update bktCnt b₀ loc_last) b,
      ¬(b = b₀ ∧ loc = loc_del) → rKeyOf' b loc = rKeyOf b loc)
    (hrk_del : rKeyOf' b₀ loc_del = rKeyOf b₀ loc_last) :
    let m1 := if locSt b₀ loc_del = tag then Function.update m0 (rKeyOf b₀ loc_del) none else m0
    (locSt b₀ loc_last = tag → m1 (rKeyOf b₀ loc_last) = some (b₀, loc_last)) ∧
    BufMapRel M tag (Function.update bktCnt b₀ loc_last) locSt' rKeyOf'
      (if locSt b₀ loc_last = tag then
        Function.update m1 (rKeyOf b₀ loc_last) (some (b₀, loc_del))
      else m1) := by
  intro m1
  have hll_lt : loc_last < bktCnt b₀ := by omega
  have hld_lt : loc_del < bktCnt b₀ := by omega
  have hm1_last : locSt b₀ loc_last = tag → m1 (rKeyOf b₀ loc_last) = some (b₀, loc_last) := by
    intro htl
    dsimp only [m1]
    rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun htd heq => Nat.ne_of_gt hlt_del
      (hinj b₀ hb₀ loc_last hll_lt b₀ hb₀ loc_del hld_lt htl htd heq).2]
    exact (hrel.2 _ b₀ loc_last).mpr ⟨hb₀, hll_lt, htl, rfl⟩
  refine ⟨hm1_last, BufMapRel.of_some_iff fun rk b loc => ⟨fun hs => ?_, ?_⟩⟩
  · rcases option_ite_update_some_eq_some hs with ⟨htl, rfl, hbl⟩ | ⟨hs, hnl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbl
      refine ⟨hb₀, ?_, hst_del.trans htl, hrk_del⟩
      rw [Function.update_self]; exact hlt_del
    · obtain ⟨h0s, hnd⟩ := option_ite_update_none_eq_some hs
      obtain ⟨hb, hloc, hst0, hrk0⟩ := (hrel.2 rk b loc).mp h0s
      have hne_del : ¬(b = b₀ ∧ loc = loc_del) := fun ⟨h1, h2⟩ =>
        hnd ⟨h1 ▸ h2 ▸ hst0, h1 ▸ h2 ▸ hrk0.symm⟩
      have hloc' := (lt_update_of_succ_iff hcnt₀).mpr
        ⟨hloc, fun ⟨h1, h2⟩ => hnl ⟨h1 ▸ h2 ▸ hst0, h1 ▸ h2 ▸ hrk0.symm⟩⟩
      exact ⟨hb, hloc', (hst_pres b hb loc hloc' hne_del).trans hst0,
        (hrk_pres b hb loc hloc' hne_del).trans hrk0⟩
  · rintro ⟨hb, hloc', hst', hrk'⟩
    by_cases hbd : b = b₀ ∧ loc = loc_del
    · rcases hbd with ⟨rfl, rfl⟩
      obtain rfl : rk = rKeyOf b loc_last := hrk'.symm.trans hrk_del
      rw [ite_eq_left (hst_del.symm.trans hst'), Function.update_self]
    · obtain ⟨hloc, hne_last⟩ := (lt_update_of_succ_iff hcnt₀).mp hloc'
      have hst0 : locSt b loc = tag := (hst_pres b hb loc hloc' hbd).symm.trans hst'
      have hrk0 : rKeyOf b loc = rk := (hrk_pres b hb loc hloc' hbd).symm.trans hrk'
      rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun htl heq =>
        hne_last (hinj b hb loc hloc b₀ hb₀ loc_last hll_lt hst0 htl (hrk0.trans heq))]
      dsimp only [m1]
      rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun htd heq =>
        hbd (hinj b hb loc hloc b₀ hb₀ loc_del hld_lt hst0 htd (hrk0.trans heq))]
      exact (hrel.2 rk b loc).mpr ⟨hb, hloc, hst0, hrk0⟩

private theorem buf_del_at_ep {c n_max st rKey ep : ℕ} (buf : ℕ → BufTrie)
    (hep : ep = 0 ∨ ep = 1) :
    (if st = 2 then
        Function.update buf 0 (bufDelete (cTabWhp c) (bCharWhp n_max) (buf 0) rKey)
      else if st = 3 then
        Function.update buf 1 (bufDelete (cTabWhp c) (bCharWhp n_max) (buf 1) rKey)
      else buf) ep =
      if st = 2 + ep then bufDelete (cTabWhp c) (bCharWhp n_max) (buf ep) rKey else buf ep := by
  rcases hep with rfl | rfl <;> split_ifs <;> simp_all

private theorem buf_ins_at_ep {c n_max st rKey b loc ep : ℕ} (buf : ℕ → BufTrie)
    (hep : ep = 0 ∨ ep = 1) :
    (if st = 2 then
        Function.update buf 0 (bufInsert (cTabWhp c) (bCharWhp n_max) (buf 0) rKey b loc)
      else if st = 3 then
        Function.update buf 1 (bufInsert (cTabWhp c) (bCharWhp n_max) (buf 1) rKey b loc)
      else buf) ep =
      if st = 2 + ep then bufInsert (cTabWhp c) (bCharWhp n_max) (buf ep) rKey b loc
      else buf ep := by
  rcases hep with rfl | rfl <;> split_ifs <;> simp_all

/-! ### Slice-projection API for `fastDeleteRemove` and `fastDeleteMoveLast` -/

private theorem fastDeleteMoveSlices_fst_of_ne {n_max b loc_del loc_last fp idx : ℕ}
    {fs : FastState} (h : idx ≠ fs.overmarsSliceIdx b) :
    (fastDeleteMoveSlices n_max b loc_del loc_last fp fs).1 idx =
      fastDeleteMoveLiveSlice n_max b loc_del loc_last fp fs idx := by
  dsimp only [fastDeleteMoveSlices]
  split_ifs <;> first | rfl | exact Function.update_of_ne h _ _

private theorem fastDeleteMoveRebuild_slices_of_ne {n_max b loc_del loc_last tag fp idx : ℕ}
    {fs : FastState} {rebActive : Bool} {slices : ℕ → BTreeSlice} (h : idx ≠ fs.rebSliceIdx b) :
    (fastDeleteMoveRebuild n_max b loc_del loc_last tag fp fs rebActive slices).slices idx =
      slices idx := by
  dsimp only [fastDeleteMoveRebuild]
  split_ifs
  · exact Function.update_of_ne h _ _
  · cases btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (slices (fs.rebSliceIdx b)) fp <;> exact Function.update_of_ne h _ _
  · rfl
  · rfl

private theorem sliceIdx_disjoint_of_roles {fs : FastState} {b : ℕ}
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b) :
    fs.liveSliceIdx b ≠ fs.overmarsSliceIdx b ∧
    fs.liveSliceIdx b ≠ fs.rebSliceIdx b ∧
    fs.overmarsSliceIdx b ≠ fs.rebSliceIdx b := by
  have hrr := rebRole_props hroles.1 hroles.2.1 hroles.2.2
  exact ⟨sliceIdx_ne hroles.1 hroles.2.1 fun _ => hroles.2.2,
    sliceIdx_ne hroles.1 hrr.1 fun _ => hrr.2.1.symm,
    sliceIdx_ne hroles.2.1 hrr.1 fun _ => hrr.2.2.symm⟩

private theorem sliceIdx_ne_of_ne_bucket {fs : FastState} {b b' r : ℕ}
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (hbb : b' ≠ b) (hr : r < 3) :
    3 * b' + r ≠ fs.liveSliceIdx b ∧
    3 * b' + r ≠ fs.overmarsSliceIdx b ∧
    3 * b' + r ≠ fs.rebSliceIdx b := by
  have hrr := rebRole_props hroles.1 hroles.2.1 hroles.2.2
  exact ⟨sliceIdx_ne hr hroles.1 fun h => absurd h hbb,
    sliceIdx_ne hr hroles.2.1 fun h => absurd h hbb,
    sliceIdx_ne hr hrr.1 fun h => absurd h hbb⟩

/-- Live, Overmars, and Stage-2 rebuild slice projections of `fastDeleteRemove` on bucket `b`,
with `fpOfSalt` rewritten to `fs.fpAt` via `hq_del`. -/
theorem fastDeleteRemove_slices {c U n_max b loc_del : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {u : Fin U}
    (hb_eq : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b)
    (hq_del : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b) :
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    fs1.slices (fs.liveSliceIdx b) =
      (if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.liveSliceIdx b)) (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_del)
      else fs.slices (fs.liveSliceIdx b)) ∧
    fs1.slices (fs.overmarsSliceIdx b) =
      (if fs.overmarsActive b = 1 ∧ loc_del < fs.overmarsCursor b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.overmarsSliceIdx b)) (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_del)
      else fs.slices (fs.overmarsSliceIdx b)) ∧
    fs1.slices (fs.rebSliceIdx b) =
      (if decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
            fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
            fs.rebCollision = 0) &&
          decide (loc_del < fs.rebScanCursor ∧
            (fs.locState b loc_del = 1 ∨ fs.locState b loc_del = 2 + fs.oldEp)) then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.rebSliceIdx b)) (fs.fpAt c U n_max θ fs.rebCandSalt b loc_del)
      else fs.slices (fs.rebSliceIdx b)) := by
  intro fs1
  have hfp := (hb_eq ▸ keyHashes_of_quotient_match (θ := θ) (hb_eq.symm ▸ hq_del)).2
  obtain ⟨hl_om, hl_r, hom_r⟩ := sliceIdx_disjoint_of_roles hroles
  dsimp only [fs1, fastDeleteRemove, fastDeleteRebuildSlice, fastDeleteOvermarsSlice,
    fastDeleteLiveSlice]
  update_simp
  exact ⟨by rw [hfp], by rw [hfp], by rw [hfp]⟩

private theorem fastDeleteRemove_slices_other {c U n_max b loc_del b' r : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {u : Fin U}
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (hbb : b' ≠ b) (hr : r < 3) :
    (fastDeleteRemove c U n_max θ fs u b loc_del).slices (3 * b' + r) = fs.slices (3 * b' + r) := by
  obtain ⟨h1, h2, h3⟩ := sliceIdx_ne_of_ne_bucket hroles hbb hr
  dsimp only [fastDeleteRemove, fastDeleteRebuildSlice, fastDeleteOvermarsSlice,
    fastDeleteLiveSlice]
  update_simp

/-- `fastDeleteMoveLiveSlice` leaves bucket `b`'s Overmars slice unchanged. -/
theorem fastDeleteMoveLiveSlice_overmars {n_max b loc_del loc_last fp : ℕ} {fs1 : FastState}
    (hroles : fs1.liveRole b < 3 ∧ fs1.overmarsRole b < 3 ∧ fs1.liveRole b ≠ fs1.overmarsRole b) :
    fastDeleteMoveLiveSlice n_max b loc_del loc_last fp fs1 (fs1.overmarsSliceIdx b) =
      fs1.slices (fs1.overmarsSliceIdx b) :=
  UpdateSimp.ite_update_of_ne _ _ _ _ fun _ => (sliceIdx_disjoint_of_roles hroles).1.symm

/-- Live, Overmars, and Stage-2 rebuild slice projections of `fastDeleteMoveLast` on bucket `b`. -/
theorem fastDeleteMoveLast_slices {c U n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {rebActiveB : Bool}
    (hroles : fs1.liveRole b < 3 ∧ fs1.overmarsRole b < 3 ∧ fs1.liveRole b ≠ fs1.overmarsRole b) :
    let fs2 := fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
    let fp_live := fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last
    fs2.slices (fs1.liveSliceIdx b) =
      (if inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_last) = true
       then btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
         (fs1.slices (fs1.liveSliceIdx b)) fp_live loc_del
       else fs1.slices (fs1.liveSliceIdx b)) ∧
    fs2.slices (fs1.overmarsSliceIdx b) =
      (fastDeleteMoveSlices n_max b loc_del loc_last fp_live fs1).1 (fs1.overmarsSliceIdx b) ∧
    (fastDeleteMoveSlices n_max b loc_del loc_last fp_live fs1).1 (fs1.rebSliceIdx b) =
      fs1.slices (fs1.rebSliceIdx b) := by
  obtain ⟨hl_om, hl_r, hom_r⟩ := sliceIdx_disjoint_of_roles hroles
  refine ⟨?_, fastDeleteMoveRebuild_slices_of_ne hom_r, ?_⟩
  · dsimp only [fastDeleteMoveLast]
    rw [fastDeleteMoveRebuild_slices_of_ne hl_r, fastDeleteMoveSlices_fst_of_ne hl_om]
    exact UpdateSimp.ite_update_then_of_eq _ _ _ _ _ fun _ => rfl
  · rw [fastDeleteMoveSlices_fst_of_ne hom_r.symm]
    exact UpdateSimp.ite_update_of_ne _ _ _ _ fun _ => hl_r.symm

private theorem fastDeleteMoveLast_slices_other {c U n_max b loc_del loc_last b' r : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {rebActiveB : Bool}
    (hroles : fs1.liveRole b < 3 ∧ fs1.overmarsRole b < 3 ∧ fs1.liveRole b ≠ fs1.overmarsRole b)
    (hbb : b' ≠ b) (hr : r < 3) :
    (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1).slices (3 * b' + r) =
      fs1.slices (3 * b' + r) := by
  obtain ⟨h1, h2, h3⟩ := sliceIdx_ne_of_ne_bucket hroles hbb hr
  dsimp only [fastDeleteMoveLast]
  rw [fastDeleteMoveRebuild_slices_of_ne h3, fastDeleteMoveSlices_fst_of_ne h2]
  exact UpdateSimp.ite_update_of_ne _ _ _ _ fun _ => h1

private theorem fastDeleteMoveLast_overmarsInsCount_of_ne {c U n_max b loc_del loc_last b' : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {rebActiveB : Bool} (hbb : b' ≠ b) :
    (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1).overmarsInsCount b' =
      fs1.overmarsInsCount b' := by
  dsimp only [fastDeleteMoveLast, fastDeleteMoveSlices]
  split_ifs <;> first | rfl | exact Function.update_of_ne hbb _ _

/-! ### `FastDeleteFrame`: structural frame shared by terminal and swap-last deletion -/

/-- Structural transition frame shared by terminal deletion (`fastDeleteShrink ∘ fastDeleteRemove`)
and swap-last relocation (`fastDeleteShrink ∘ fastDeleteMoveLast ∘ fastDeleteRemove`), bundling
the preserved metadata fields, backyard-pool release, global `(quotArr, valArr)` bounds, inactive
`locState` zeros, `deleteOrig` item transport, off-bucket slice/Overmars preservation, and
epoch-buffer updates. -/
structure FastDeleteFrame (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs fs' : FastState) (u : Fin U) (b loc_del loc_last : ℕ) : Prop where
  curEp : fs'.curEp = fs.curEp := by rfl
  epochClock : fs'.epochClock = fs.epochClock := by rfl
  rebStage : fs'.rebStage = fs.rebStage := by rfl
  rebCollision : fs'.rebCollision = fs.rebCollision := by rfl
  bktCount : fs'.bktCount = Function.update fs.bktCount b loc_last := by rfl
  backPtr : fs'.backPtr = fs.backPtr := by rfl
  poolOwner : fs'.poolOwner = fs.poolOwner := by rfl
  poolFreeTop : fs'.poolFreeTop =
    if capFrontWhp n_max ≤ loc_last then fs.poolFreeTop + 1 else fs.poolFreeTop
  poolFreeStack : fs'.poolFreeStack =
    if capFrontWhp n_max ≤ loc_last then
      Function.update fs.poolFreeStack fs.poolFreeTop
        (fs.backPtr b (loc_last - capFrontWhp n_max))
    else fs.poolFreeStack
  liveRole : fs'.liveRole = fs.liveRole := by rfl
  overmarsRole : fs'.overmarsRole = fs.overmarsRole := by rfl
  bktSalt : fs'.bktSalt = fs.bktSalt := by rfl
  liveInsCount : fs'.liveInsCount = fs.liveInsCount := by rfl
  overmarsActive : fs'.overmarsActive = fs.overmarsActive := by rfl
  overmarsCursor : fs'.overmarsCursor = fs.overmarsCursor := by rfl
  stageCursor : fs'.stageCursor = fs.stageCursor := by rfl
  dirtyCount : fs'.dirtyCount = fs.dirtyCount := by rfl
  dirtyBuckets : fs'.dirtyBuckets = fs.dirtyBuckets := by rfl
  dirtyIdx : fs'.dirtyIdx = fs.dirtyIdx := by rfl
  rebQueued : fs'.rebQueued = fs.rebQueued := by rfl
  rebDoneFlag : fs'.rebDoneFlag = fs.rebDoneFlag := by rfl
  qv_global : ∀ p, fs'.quotArr p < 2 ^ quotBitsWhp U n_max ∧ fs'.valArr p < max V 1
  locState_inactive : ∀ b' loc, ¬(b' < numBucketsWhp n_max ∧ loc < fs'.bktCount b') →
    fs'.locState b' loc = 0
  orig : ∀ b' < numBucketsWhp n_max, ∀ l < fs'.bktCount b',
    let o := deleteOrig b loc_del loc_last b' l
    fs'.locState b' l = fs.locState b' o ∧
    fs'.quotArr (fs.physSlot n_max b' l) = fs.quotArr (fs.physSlot n_max b' o) ∧
    fs'.valArr (fs.physSlot n_max b' l) = fs.valArr (fs.physSlot n_max b' o)
  slices_other : ∀ b' < numBucketsWhp n_max, b' ≠ b → ∀ r < 3,
    fs'.slices (3 * b' + r) = fs.slices (3 * b' + r)
  overmarsInsCount_other : ∀ b' < numBucketsWhp n_max, b' ≠ b →
    fs'.overmarsInsCount b' = fs.overmarsInsCount b'
  buf_ep : ∀ {ep : ℕ}, ep = 0 ∨ ep = 1 →
    fs'.buf ep =
      let tr1 :=
        if fs.locState b loc_del = 2 + ep then
          bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf ep) (fpReducedKey c U n_max θ.fp u)
        else fs.buf ep
      if loc_del < loc_last then
        if fs.locState b loc_last = 2 + ep then
          bufInsert (cTabWhp c) (bCharWhp n_max) tr1
            (fs.rKeyAt c U n_max θ b loc_last) b loc_del
        else tr1
      else tr1

theorem FastDeleteFrame.bktCount_self {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    fs'.bktCount b = loc_last :=
  hf.bktCount ▸ Function.update_self _ _ _

private theorem FastDeleteFrame.keyValAt_orig {c U V n_max b loc_del loc_last b' l : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb' : b' < numBucketsWhp n_max) (hl : l < fs'.bktCount b') :
    fs'.keyValAt c U n_max θ.bkt b' l =
      fs.keyValAt c U n_max θ.bkt b' (deleteOrig b loc_del loc_last b' l) := by
  dsimp only [FastState.keyValAt, FastState.physSlot]
  rw [hf.backPtr]
  exact congrArg _ (hf.orig b' hb' l hl).2.1

/-- Unmoved coordinates retain their `locState` and salted fingerprints across a
`FastDeleteFrame`. -/
theorem FastDeleteFrame.orig_of_ne {c U V n_max b loc_del loc_last b' l : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb' : b' < numBucketsWhp n_max) (hl : l < fs'.bktCount b')
    (hne : ¬(b' = b ∧ l = loc_del)) :
    fs'.locState b' l = fs.locState b' l ∧
    ∀ salt, fs'.fpAt c U n_max θ salt b' l = fs.fpAt c U n_max θ salt b' l := by
  have ho : deleteOrig b loc_del loc_last b' l = l := ite_eq_right hne
  exact ⟨(hf.orig b' hb' l hl).1.trans (congrArg _ ho), fun salt => by
    dsimp only [FastState.fpAt]; rw [hf.keyValAt_orig hb' hl, ho]⟩

/-- Prefix fingerprint and predicate transport on bucket `b` for swap-last relocation. -/
theorem FastDeleteFrame.reloc_view {c U V n_max b loc_del loc_last stop : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb : b < numBucketsWhp n_max) (hlt : loc_del < loc_last)
    (P : ℕ → Prop) (salt : ℕ) (hstop : stop ≤ loc_last) :
    (∀ l < stop, l ≠ loc_del → fs'.fpAt c U n_max θ salt b l = fs.fpAt c U n_max θ salt b l) ∧
    fs'.fpAt c U n_max θ salt b loc_del = fs.fpAt c U n_max θ salt b loc_last ∧
    (∀ l < stop, l ≠ loc_del → (P (fs'.locState b l) ↔ P (fs.locState b l))) ∧
    (P (fs'.locState b loc_del) ↔ P (fs.locState b loc_last)) := by
  have hstay {l : ℕ} (hl : l < stop) (hne : l ≠ loc_del) :=
    hf.orig_of_ne hb (hf.bktCount_self.symm ▸ hl.trans_le hstop) fun ⟨_, he⟩ => hne he
  have hl_del : loc_del < fs'.bktCount b := hf.bktCount_self.symm ▸ hlt
  have ho_del : deleteOrig b loc_del loc_last b loc_del = loc_last := ite_eq_left ⟨rfl, rfl⟩
  exact ⟨fun l hl hne => (hstay hl hne).2 salt,
    by dsimp only [FastState.fpAt]; rw [hf.keyValAt_orig hb hl_del, ho_del],
    fun l hl hne => Eq.to_iff (congrArg P (hstay hl hne).1),
    Eq.to_iff (congrArg P ((hf.orig b hb loc_del hl_del).1.trans (congrArg _ ho_del)))⟩

/-- Off-bucket rebuild slice is preserved across a `FastDeleteFrame`. -/
theorem FastDeleteFrame.slices_reb_of_ne {c U V n_max b loc_del loc_last bc : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hroles_bc : fs.liveRole bc < 3 ∧ fs.overmarsRole bc < 3 ∧
      fs.liveRole bc ≠ fs.overmarsRole bc)
    (hbc : bc < numBucketsWhp n_max) (hbb : bc ≠ b) :
    fs'.slices (fs'.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc) := by
  dsimp only [FastState.rebSliceIdx, FastState.rebRole]
  rw [hf.liveRole, hf.overmarsRole]
  exact hf.slices_other bc hbc hbb _ (rebRole_props hroles_bc.1 hroles_bc.2.1 hroles_bc.2.2).1

/-- Shared Stage-2 rebuild preservation when the active rebuild bucket's candidate slice and
counters are unchanged (covering both all buckets in terminal deletion and `bc ≠ b` in swap-last
relocation). -/
theorem FastDeleteFrame.stage2_unchanged {c U V n_max b loc_del loc_last bc : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hcnt : fs.bktCount b = loc_last + 1) (hbc : bc < numBucketsWhp n_max)
    (hsalt : fs'.rebCandSalt = fs.rebCandSalt)
    (hcur : fs'.rebScanCursor = fs.rebScanCursor)
    (hins : fs'.rebInsCount = fs.rebInsCount)
    (hsl : fs'.slices (fs'.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc))
    (hskip : bc = b → ¬(loc_del < fs.rebScanCursor))
    (hreb : ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
      (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < fs.bktCount bc ∧
        16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor)) ∧
      ∃ rm0, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx bc)) rm0 ∧
        SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt bc)
          (fun loc => fs.locState bc loc = 1 ∨ fs.locState bc loc = 2 + fs.oldEp)
          (min (fs.bktCount bc) fs.rebScanCursor) rm0) :
    ((fs'.rebScanCursor = 0 ∧ fs'.rebInsCount = 0) ∨
     (16 ≤ fs'.rebScanCursor ∧ fs'.rebScanCursor ≤ fs'.bktCount bc ∧
      16 * fs'.rebInsCount ≤ 17 * fs'.rebScanCursor)) ∧
    ∃ rebMap,
      ValidWhpSlice n_max fs'.rebInsCount (fs'.slices (fs'.rebSliceIdx bc)) rebMap ∧
      SliceMapRel (fs'.fpAt c U n_max θ fs'.rebCandSalt bc)
        (fun loc => fs'.locState bc loc = 1 ∨ fs'.locState bc loc = 2 + fs.oldEp)
        (min (fs'.bktCount bc) fs'.rebScanCursor) rebMap := by
  obtain ⟨hcur_r, rm0, hvr0, hrr0⟩ := hreb
  have hcur_le : fs.rebScanCursor ≤ fs'.bktCount bc ∧ fs'.bktCount bc ≤ fs.bktCount bc := by
    rcases eq_or_ne bc b with rfl | hbb
    · rw [hf.bktCount_self]
      rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [hf.bktCount, Function.update_of_ne hbb]
      rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  rw [hsalt, hcur, hins, hsl, Nat.min_eq_right hcur_le.1]
  rw [Nat.min_eq_right (hcur_le.1.trans hcur_le.2)] at hrr0
  refine ⟨hcur_r.imp id fun ⟨h16, _, hle⟩ => ⟨h16, hcur_le.1, by omega⟩, rm0, hvr0,
    hrr0.congr ?_ ?_⟩
  · intro l hl
    exact (hf.orig_of_ne hbc (hl.trans_le hcur_le.1) fun ⟨h1, h2⟩ => hskip h1 (h2 ▸ hl)).2 _
  · intro l hl
    rw [(hf.orig_of_ne hbc (hl.trans_le hcur_le.1) fun ⟨h1, h2⟩ => hskip h1 (h2 ▸ hl)).1]

private theorem fastDeleteShrink_pool {n_max b loc_last : ℕ} {fs : FastState} :
    (fastDeleteShrink n_max b loc_last fs).poolFreeTop =
      (if capFrontWhp n_max ≤ loc_last then fs.poolFreeTop + 1 else fs.poolFreeTop) ∧
    (fastDeleteShrink n_max b loc_last fs).poolFreeStack =
      (if capFrontWhp n_max ≤ loc_last then
        Function.update fs.poolFreeStack fs.poolFreeTop
          (fs.backPtr b (loc_last - capFrontWhp n_max))
      else fs.poolFreeStack) := by
  dsimp only [fastDeleteShrink]
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem fastDeleteShrink_locState_props {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs_pre : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (hld_le : loc_del ≤ loc_last)
    (hbc : fs_pre.bktCount = fs.bktCount)
    (hloc_pre : ∀ b' l, ¬(b' = b ∧ l = loc_last) →
      fs_pre.locState b' l = fs.locState b' (deleteOrig b loc_del loc_last b' l)) :
    let fsA := fastDeleteShrink n_max b loc_last fs_pre
    (∀ b' loc, ¬(b' < numBucketsWhp n_max ∧ loc < fsA.bktCount b') → fsA.locState b' loc = 0) ∧
    (∀ b' < numBucketsWhp n_max, ∀ l < fsA.bktCount b',
      fsA.locState b' l = fs.locState b' (deleteOrig b loc_del loc_last b' l)) := by
  intro fsA
  have hcntA (b' : ℕ) : fsA.bktCount b' = Function.update fs.bktCount b loc_last b' := by
    dsimp only [fsA, fastDeleteShrink]
    rw [hbc]
  have hls_ne {b' l : ℕ} (hne : ¬(b' = b ∧ l = loc_last)) :
      fsA.locState b' l = fs.locState b' (deleteOrig b loc_del loc_last b' l) := by
    dsimp only [fsA, fastDeleteShrink]
    rcases eq_or_ne b' b with rfl | hbb
    · rw [Function.update_self, Function.update_of_ne fun h => hne ⟨rfl, h⟩]
      exact hloc_pre b' l hne
    · rw [Function.update_of_ne hbb]
      exact hloc_pre b' l hne
  refine ⟨fun b' loc hna => ?_,
    fun b' _ l hl => hls_ne ((lt_update_of_succ_iff hcnt).mp (hcntA b' ▸ hl)).2⟩
  by_cases hbl : b' = b ∧ loc = loc_last
  · rcases hbl with ⟨rfl, rfl⟩
    dsimp only [fsA, fastDeleteShrink]
    rw [Function.update_self, Function.update_self]
  · rw [hls_ne hbl]
    have hnd : ¬(b' = b ∧ loc = loc_del) := by
      rintro ⟨rfl, rfl⟩
      have hlt : loc < fsA.bktCount b' := by
        rw [hcntA, Function.update_self]
        exact Nat.lt_of_le_of_ne hld_le fun h => hbl ⟨rfl, h⟩
      exact hna ⟨hb, hlt⟩
    dsimp only [deleteOrig]
    rw [ite_eq_right hnd]
    exact hv.locState_inactive b' loc fun ⟨hb', hlt⟩ =>
      hna ⟨hb', hcntA b' ▸ (lt_update_of_succ_iff hcnt).mpr ⟨hlt, hbl⟩⟩

/-- `FastDeleteFrame` constructor for terminal deletion (`loc_del = loc_last`). -/
theorem FastDeleteFrame.of_last {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (heq_ll : loc_del = loc_last) :
    FastDeleteFrame c U V n_max θ fs
      (fastDeleteShrink n_max b loc_last (fastDeleteRemove c U n_max θ fs u b loc_del))
      u b loc_del loc_last := by
  let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
  obtain ⟨hinact, horig_ls⟩ := fastDeleteShrink_locState_props (fs_pre := fs1) hv hb hcnt
    (le_of_eq heq_ll) rfl fun _ _ h => congrArg _ (ite_eq_right (heq_ll ▸ h)).symm
  exact
    { poolFreeTop := fastDeleteShrink_pool (fs := fs1).1
      poolFreeStack := fastDeleteShrink_pool (fs := fs1).2
      qv_global := hv.qv_global
      locState_inactive := hinact
      orig := fun b' hb' l hl =>
        ⟨horig_ls b' hb' l hl, by rw [deleteOrig_eq_self heq_ll hl]; rfl,
          by rw [deleteOrig_eq_self heq_ll hl]; rfl⟩
      slices_other := fun _ _ hbb _ hr => fastDeleteRemove_slices_other (hv.roles_valid b hb) hbb hr
      overmarsInsCount_other := fun _ _ _ => rfl
      buf_ep := fun hep => by
        dsimp only [fastDeleteShrink, fastDeleteRemove]
        rw [ite_eq_right (by omega : ¬(loc_del < loc_last))]
        exact buf_del_at_ep fs.buf hep }

/-- `FastDeleteFrame` constructor for interior deletion with swap-last relocation
(`loc_del < loc_last`). -/
theorem FastDeleteFrame.of_reloc {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) (rebActiveB : Bool)
    (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (hlt_ll : loc_del < loc_last) :
    FastDeleteFrame c U V n_max θ fs
      (fastDeleteShrink n_max b loc_last
        (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB
          (fastDeleteRemove c U n_max θ fs u b loc_del)))
      u b loc_del loc_last := by
  let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
  let fs2 := fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
  obtain ⟨hinact, horig_ls⟩ := fastDeleteShrink_locState_props (fs_pre := fs2)
    hv hb hcnt hlt_ll.le rfl fun b' l _ => by
      change Function.update fs.locState b
        (Function.update (fs.locState b) loc_del (fs.locState b loc_last)) b' l = _
      dsimp only [deleteOrig]
      rcases eq_or_ne b' b with rfl | hbb
      · rw [Function.update_self]
        rcases eq_or_ne l loc_del with rfl | hld
        · rw [Function.update_self, ite_eq_left ⟨rfl, rfl⟩]
        · rw [Function.update_of_ne hld, ite_eq_right fun ⟨_, h⟩ => hld h]
      · rw [Function.update_of_ne hbb, ite_eq_right fun ⟨h, _⟩ => hbb h]
  exact
    { poolFreeTop := fastDeleteShrink_pool (fs := fs2).1
      poolFreeStack := fastDeleteShrink_pool (fs := fs2).2
      qv_global := fun p => by
        change Function.update fs.quotArr (fs.physSlot n_max b loc_del) _ p < _ ∧
          Function.update fs.valArr (fs.physSlot n_max b loc_del) _ p < _
        rcases eq_or_ne p (fs.physSlot n_max b loc_del) with rfl | hp
        · update_simp using hv.qv_global _
        · update_simp using hv.qv_global p
      locState_inactive := hinact
      orig := fun b' hb' l hl => by
        refine ⟨horig_ls b' hb' l hl, ?_⟩
        change Function.update fs.quotArr (fs.physSlot n_max b loc_del) _ _ = _ ∧
          Function.update fs.valArr (fs.physSlot n_max b loc_del) _ _ = _
        dsimp only [deleteOrig]
        by_cases hbd : b' = b ∧ l = loc_del
        · rw [hbd.1, hbd.2, ite_eq_left ⟨rfl, rfl⟩]
          exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
        · rw [ite_eq_right hbd]
          have hp_ne : fs.physSlot n_max b' l ≠ fs.physSlot n_max b loc_del := fun heq =>
            hbd (hv.physSlot_lt_and_inj.2 b' hb' l (lt_of_lt_update_le (by omega) hl)
              b hb loc_del (by omega) heq)
          exact ⟨Function.update_of_ne hp_ne _ _, Function.update_of_ne hp_ne _ _⟩
      slices_other := fun _ _ hbb _ hr =>
        (fastDeleteMoveLast_slices_other (fs1 := fs1) (rebActiveB := rebActiveB)
          (hv.roles_valid b hb) hbb hr).trans
          (fastDeleteRemove_slices_other (hv.roles_valid b hb) hbb hr)
      overmarsInsCount_other := fun _ _ hbb =>
        fastDeleteMoveLast_overmarsInsCount_of_ne (fs1 := fs1) (rebActiveB := rebActiveB) hbb
      buf_ep := fun {ep} hep => by
        have hrk1 : fs1.rKeyAt c U n_max θ b loc_last = fs.rKeyAt c U n_max θ b loc_last :=
          congrFun (congrFun (rKeyAt_eq_of_fields (fs₁ := fs1) (fs₂ := fs) rfl rfl) b) loc_last
        change fs2.buf ep = _
        rw [ite_eq_left hlt_ll, show fs2.buf ep = _ from buf_ins_at_ep fs1.buf hep,
          show fs1.buf ep = _ from buf_del_at_ep fs.buf hep, hrk1]
        rfl }

/-- Releasing `loc_last` (`fs.bktCount b = loc_last + 1`) preserves all backyard-pool invariants. -/
private theorem pool_release_last {c U V n_max b loc_del loc_last : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max) (hcnt : fs.bktCount b = loc_last + 1)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    fs'.poolFreeTop ≤ poolSizeWhp n_max ∧
    (∀ b' < numBucketsWhp n_max, ∀ k < fs'.bktCount b' - capFrontWhp n_max,
      fs'.backPtr b' k < poolSizeWhp n_max ∧
      fs'.poolOwner (fs'.backPtr b' k) = b' * capBackWhp n_max + k) ∧
    (∀ j < fs'.poolFreeTop, fs'.poolFreeStack j < poolSizeWhp n_max) ∧
    (∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs'.bktCount b₁ - capFrontWhp n_max,
     ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs'.bktCount b₂ - capFrontWhp n_max,
       fs'.backPtr b₁ k₁ = fs'.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂) ∧
    (∀ j₁ < fs'.poolFreeTop, ∀ j₂ < fs'.poolFreeTop,
      fs'.poolFreeStack j₁ = fs'.poolFreeStack j₂ → j₁ = j₂) ∧
    (∀ b' < numBucketsWhp n_max, ∀ k < fs'.bktCount b' - capFrontWhp n_max,
     ∀ j < fs'.poolFreeTop, fs'.backPtr b' k ≠ fs'.poolFreeStack j) ∧
    fs'.poolFreeTop +
      ∑ b' ∈ range (numBucketsWhp n_max), (fs'.bktCount b' - capFrontWhp n_max) =
      poolSizeWhp n_max := by
  have hsub_le {b' : ℕ} :
      fs'.bktCount b' - capFrontWhp n_max ≤ fs.bktCount b' - capFrontWhp n_max := by
    rcases eq_or_ne b' b with rfl | hbb
    · rw [hframe.bktCount_self]
      omega
    · rw [hframe.bktCount, Function.update_of_ne hbb]
  have hcons : fs'.poolFreeTop +
      ∑ b' ∈ range (numBucketsWhp n_max), (fs'.bktCount b' - capFrontWhp n_max) =
      poolSizeWhp n_max := by
    have hpc := hc.pool_conservation
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb), hcnt] at hpc
    rw [hframe.bktCount, Finset.sum_apply_update_of_mem (Finset.mem_range.mpr hb)
      (fun _ count => count - capFrontWhp n_max), hframe.poolFreeTop]
    split_ifs <;> omega
  have hbp_valid (b' : ℕ) (hb' : b' < numBucketsWhp n_max) (k : ℕ)
      (hk : k < fs'.bktCount b' - capFrontWhp n_max) :=
    hframe.backPtr.symm ▸ hframe.poolOwner.symm ▸ hc.backPtr_valid b' hb' k (hk.trans_le hsub_le)
  have hbp_inj (b₁ : ℕ) (hb₁ : b₁ < numBucketsWhp n_max) (k₁ : ℕ)
      (hk₁ : k₁ < fs'.bktCount b₁ - capFrontWhp n_max) (b₂ : ℕ) (hb₂ : b₂ < numBucketsWhp n_max)
      (k₂ : ℕ) (hk₂ : k₂ < fs'.bktCount b₂ - capFrontWhp n_max)
      (heq : fs'.backPtr b₁ k₁ = fs'.backPtr b₂ k₂) :=
    hc.backPtr_inj b₁ hb₁ k₁ (hk₁.trans_le hsub_le) b₂ hb₂ k₂ (hk₂.trans_le hsub_le)
      (hframe.backPtr ▸ heq)
  by_cases hcf : capFrontWhp n_max ≤ loc_last
  · have hpt : fs'.poolFreeTop = fs.poolFreeTop + 1 := hframe.poolFreeTop.trans (ite_eq_left hcf)
    have hfs : fs'.poolFreeStack = Function.update fs.poolFreeStack fs.poolFreeTop
        (fs.backPtr b (loc_last - capFrontWhp n_max)) :=
      hframe.poolFreeStack.trans (ite_eq_left hcf)
    have hk_lt : loc_last - capFrontWhp n_max < fs.bktCount b - capFrontWhp n_max := by omega
    refine ⟨by omega, hbp_valid, ?_, hbp_inj, ?_, ?_, hcons⟩
    · intro j hj
      rw [hpt] at hj
      rw [hfs]
      rcases eq_or_ne j fs.poolFreeTop with rfl | hne
      · update_simp using (hc.backPtr_valid b hb _ hk_lt).1
      · update_simp using hc.freeStack_lt j (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [hpt] at hj₁ hj₂
      rw [hfs] at heq
      rcases eq_or_ne j₁ fs.poolFreeTop with rfl | h1 <;>
        rcases eq_or_ne j₂ fs.poolFreeTop with rfl | h2
      · rfl
      · rw [Function.update_self, Function.update_of_ne h2] at heq
        exact absurd heq (hc.back_free_disj b hb _ hk_lt j₂ (by omega))
      · rw [Function.update_of_ne h1, Function.update_self] at heq
        exact absurd heq.symm (hc.back_free_disj b hb _ hk_lt j₁ (by omega))
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at heq
        exact hc.freeStack_inj j₁ (by omega) j₂ (by omega) heq
    · intro b' hb' k hk j hj
      rw [hpt] at hj
      rw [hframe.backPtr, hfs]
      rcases eq_or_ne j fs.poolFreeTop with rfl | hne
      · rw [Function.update_self]
        intro heq
        obtain ⟨rfl, _⟩ := hc.backPtr_inj b' hb' k (hk.trans_le hsub_le) b hb _ hk_lt heq
        rw [hframe.bktCount_self] at hk
        omega
      · update_simp using hc.back_free_disj b' hb' k (hk.trans_le hsub_le) j (by omega)
  · have hpt : fs'.poolFreeTop = fs.poolFreeTop := hframe.poolFreeTop.trans (ite_eq_right hcf)
    have hfs : fs'.poolFreeStack = fs.poolFreeStack :=
      hframe.poolFreeStack.trans (ite_eq_right hcf)
    refine ⟨by omega, hbp_valid, by rw [hpt, hfs]; exact hc.freeStack_lt, hbp_inj,
      by rw [hpt, hfs]; exact hc.freeStack_inj, fun b' hb' k hk => by
        rw [hframe.backPtr, hpt, hfs]
        exact hc.back_free_disj b' hb' k (hk.trans_le hsub_le), hcons⟩

/-- Dictionary-map and quotient-injectivity preservation under deleting `(b, loc_del)` and
relocating `(b, loc_last)` via `deleteOrig` (which is the identity when `loc_del = loc_last`). -/
private theorem dict_map_after_delete {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb_eq : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b)
    (hcnt : fs.bktCount b = loc_last + 1) (hld_lt : loc_del < loc_last + 1)
    (hq_del : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    (∀ b' < numBucketsWhp n_max, ∀ l₁ < fs'.bktCount b', ∀ l₂ < fs'.bktCount b',
      fs'.quotArr (fs'.physSlot n_max b' l₁) = fs'.quotArr (fs'.physSlot n_max b' l₂) →
      l₁ = l₂) ∧
    (∀ u' : Fin U,
      let b' := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u'.val
      let q' := keyQuotient (bWhp n_max) u'.val
      ((Function.update dict u none) u' = none ↔
        ∀ loc < fs'.bktCount b', fs'.quotArr (fs'.physSlot n_max b' loc) ≠ q') ∧
      (∀ v, (Function.update dict u none) u' = some v ↔
        ∃ loc < fs'.bktCount b',
          fs'.quotArr (fs'.physSlot n_max b' loc) = q' ∧
          fs'.valArr (fs'.physSlot n_max b' loc) = v)) := by
  have hb : b < numBucketsWhp n_max := hb_eq ▸ feistelBucket_lt _ _ _
  have hphys : fs'.physSlot n_max = fs.physSlot n_max := by
    funext b' loc; simp only [FastState.physSlot, hframe.backPtr]
  refine ⟨fun b' hb' l₁ hl₁ l₂ hl₂ heq => ?_, fun u' => ?_⟩
  · rw [hphys, (hframe.orig b' hb' l₁ hl₁).2.1, (hframe.orig b' hb' l₂ hl₂).2.1] at heq
    exact deleteOrig_inj (hframe.bktCount ▸ hl₁) (hframe.bktCount ▸ hl₂) <|
      hc.quot_inj b' hb' _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hl₁))
        _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hl₂)) heq
  · dsimp only
    set b' := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u'.val
    set q' := keyQuotient (bWhp n_max) u'.val
    have hb' : b' < numBucketsWhp n_max := feistelBucket_lt _ _ _
    have hsome : ∀ v, (Function.update dict u none) u' = some v ↔
        ∃ loc < fs'.bktCount b',
          fs'.quotArr (fs'.physSlot n_max b' loc) = q' ∧
          fs'.valArr (fs'.physSlot n_max b' loc) = v := fun v => by
      by_cases hu_eq : u' = u
      · subst hu_eq
        simp only [Function.update_self, hframe.bktCount, show b' = b from hb_eq, reduceCtorEq,
          false_iff, not_exists, not_and]
        intro loc' hloc' hq' _
        have hl' : loc' < fs'.bktCount b := hframe.bktCount_self.symm ▸ hloc'
        rw [hphys] at hq'
        exact deleteOrig_ne_del hloc'
          (hc.quot_inj b hb _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hl')) loc_del (hcnt ▸ hld_lt)
            ((hframe.orig b hb loc' hl').2.1.symm.trans (hq'.trans hq_del.symm)))
      · rw [Function.update_of_ne hu_eq, (hc.dict_map u').2 v]
        refine ⟨fun ⟨loc, hloc, hqe, hve⟩ => ?_, fun ⟨loc', hloc', hqe', hve'⟩ => ?_⟩
        · have hne : ¬(b' = b ∧ loc = loc_del) := fun ⟨hbb, hld⟩ => by
            change fs.quotArr (fs.physSlot n_max b' loc) = q' at hqe
            rw [hbb, hld] at hqe
            exact hu_eq (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
              (hbb.trans hb_eq.symm) (hqe.symm.trans hq_del)))
          obtain ⟨loc', hloc', ho⟩ := deleteOrig_bwd hcnt hld_lt hloc hne
          obtain ⟨_, hq1, hv1⟩ := hframe.orig b' hb' loc' (hframe.bktCount.symm ▸ hloc')
          rw [ho] at hq1 hv1
          exact ⟨loc', hframe.bktCount.symm ▸ hloc',
            hphys ▸ hq1.trans hqe, hphys ▸ hv1.trans hve⟩
        · obtain ⟨_, hq1, hv1⟩ := hframe.orig b' hb' loc' hloc'
          rw [hphys] at hqe' hve'
          exact ⟨_, deleteOrig_lt hcnt (hframe.bktCount ▸ hloc'),
            hq1.symm.trans hqe', hv1.symm.trans hve'⟩
    exact ⟨⟨fun hn loc hloc hq =>
        (by cases hn.symm.trans ((hsome _).mpr ⟨loc, hloc, hq, rfl⟩)),
      fun hall => Option.eq_none_iff_forall_ne_some.mpr fun v h =>
        let ⟨loc, hloc, hq, _⟩ := (hsome v).mp h; hall loc hloc hq⟩, hsome⟩

private theorem bufEnsurePath_allocations (bChar rKey : ℕ) :
    ∀ (rem off : ℕ) (tr : BufTrie) (cur : ℕ),
      (bufEnsurePath bChar rKey rem off tr cur).1.itemAlloc = tr.itemAlloc ∧
      tr.nodeAlloc ≤ (bufEnsurePath bChar rKey rem off tr cur).1.nodeAlloc ∧
      ((bufEnsurePath bChar rKey rem off tr cur).1.nodeAlloc = tr.nodeAlloc →
        (bufEnsurePath bChar rKey rem off tr cur).1 = tr ∧
        bufWalk bChar tr.trieChild rKey rem off cur =
          some (bufEnsurePath bChar rKey rem off tr cur).2)
  | 0, _, tr, cur => ⟨rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | rem + 1, off, tr, cur => by
    dsimp only [bufEnsurePath, bufWalk]
    set ch := laneGet bChar rKey off
    by_cases h0 : tr.trieChild cur ch = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨items, hle, _⟩ := bufEnsurePath_allocations bChar rKey rem (off + 1)
        { tr with
          nodeAlloc := tr.nodeAlloc + 1
          trieChild := Function.update tr.trieChild cur
            (Function.update (tr.trieChild cur) ch tr.nodeAlloc)
          nodeParent := Function.update tr.nodeParent tr.nodeAlloc cur
          nodeChar := Function.update tr.nodeChar tr.nodeAlloc ch
          nodeLeafItem := Function.update tr.nodeLeafItem tr.nodeAlloc 0 } tr.nodeAlloc
      dsimp only at items hle
      exact ⟨items, Nat.le_of_succ_le hle, fun heq => by
        rw [heq] at hle
        exact (Nat.lt_irrefl _ hle).elim⟩
    · simp only [h0, ↓reduceIte]
      exact bufEnsurePath_allocations bChar rKey rem (off + 1) tr (tr.trieChild cur ch)

private theorem bufDelete_checkSlot_some {cTab bChar rKey id b' loc' : ℕ} {tr : BufTrie}
    (h : bufCheckSlot (bufDelete cTab bChar tr rKey) id = some (b', loc')) :
    bufCheckSlot tr id = some (b', loc') := by
  dsimp only [bufDelete] at h
  cases hw : bufWalk bChar tr.trieChild rKey cTab 0 0 with
  | none => rw [hw] at h; exact h
  | some leaf =>
    rw [hw] at h; dsimp only at h
    split_ifs at h with hcond
    · exact h
    · dsimp only [bufCheckSlot] at h ⊢
      by_cases hid : id < tr.itemAlloc
      · simp only [hid, ↓reduceIte] at h ⊢
        by_cases hl : tr.itemLeaf id = leaf
        · rw [hl] at h
          simp only [Function.update_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
            reduceCtorEq] at h
        · update_simp using h
      · simp only [hid, ↓reduceIte, reduceCtorEq] at h

private theorem insert_same_bucket_checkSlot_some {cTab bChar rKey b loc_old loc_new
    id b' loc' : ℕ} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)}
    (hv : ValidBufTrie cTab bChar tr mapFn) (hk : rKey < 2 ^ (cTab * bChar))
    (hm : mapFn rKey = some (b, loc_old))
    (hchk : bufCheckSlot (bufInsert cTab bChar tr rKey b loc_new) id = some (b', loc')) :
    ∃ loc₁, bufCheckSlot tr id = some (b', loc₁) := by
  have hm_ne : mapFn rKey ≠ none := by rw [hm]; simp
  have hins := hv.insert_spec (b := b) (loc := loc_new) hk
  obtain ⟨hna_eq, hia_eq, hnone_pres⟩ := hins.2.2.2.2.2.2 hm_ne
  have hnot_none : bufCheckSlot tr id ≠ none := fun hn => by
    rw [hnone_pres id hn] at hchk; cases hchk
  obtain ⟨⟨b₁, loc₁⟩, hchk1⟩ := Option.ne_none_iff_exists'.mp hnot_none
  refine ⟨loc₁, ?_⟩
  have bucket_of_hit {t : BufTrie} {bucket loc : ℕ}
      (h : bufCheckSlot t id = some (bucket, loc)) : t.itemBucket id = bucket := by
    dsimp only [bufCheckSlot] at h
    split at h
    · split at h
      · exact congrArg Prod.fst (Option.some.inj h)
      · cases h
    · cases h
  obtain ⟨hp_ia, _, heq_fn⟩ := bufEnsurePath_allocations bChar rKey cTab 0 tr 0
  set p := bufEnsurePath bChar rKey cTab 0 tr 0 with hp
  have hid1_nz : p.1.nodeLeafItem p.2 ≠ 0 := by
    intro hz
    have hia_succ : (bufInsert cTab bChar tr rKey b loc_new).itemAlloc = p.1.itemAlloc + 1 := by
      dsimp only [bufInsert]; simp [p, hz]
    rw [hia_eq, hp_ia] at hia_succ
    exact Nat.ne_of_lt (Nat.lt_succ_self _) hia_succ
  have hp_na : p.1.nodeAlloc = tr.nodeAlloc := by
    have : (bufInsert cTab bChar tr rKey b loc_new).nodeAlloc = p.1.nodeAlloc := by
      dsimp only [bufInsert]; simp [p, hid1_nz]
    omega
  obtain ⟨htr_eq, hwalk⟩ := heq_fn hp_na
  have hlk := (hv.lookup_eq hk).trans hm
  dsimp only [bufLookup] at hlk
  rw [hwalk, ← htr_eq] at hlk
  dsimp only at hlk
  split_ifs at hlk with hcond
  have hb_old : tr.itemBucket (p.1.nodeLeafItem p.2 - 1) = b := by
    rw [← htr_eq]; injection hlk with hp; exact (Prod.mk.inj hp).1
  have buckets : (bufInsert cTab bChar tr rKey b loc_new).itemBucket = tr.itemBucket := by
    dsimp only [bufInsert]
    simp only [← hp, hid1_nz, ↓reduceIte]
    rw [← hb_old, htr_eq, Function.update_eq_self]
  have heq := (bucket_of_hit hchk1).symm.trans
    ((congrFun buckets id).symm.trans (bucket_of_hit hchk))
  simpa only [heq] using hchk1

/-- Parametric epoch-buffer preservation across `fastDelete` (applicable to both `curEp` and
`oldEp` when `rebStage ≤ 3`). -/
private theorem buf_valid_after_delete {c U V n_max b loc_del loc_last ep : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max) (hcnt : fs.bktCount b = loc_last + 1)
    (hld_lt : loc_del < loc_last + 1)
    (hrk_del : fs.rKeyAt c U n_max θ b loc_del = fpReducedKey c U n_max θ.fp u)
    (hep : ep = 0 ∨ ep = 1)
    (hbuf0 :
      (fs.buf ep).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs.buf ep).nodeAlloc ≤ 1 + cTabWhp c * (fs.buf ep).itemAlloc ∧
      ∃ m0,
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf ep) m0 ∧
        BufMapRel (numBucketsWhp n_max) (2 + ep) fs.bktCount fs.locState
          (fs.rKeyAt c U n_max θ) m0)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    (fs'.buf ep).itemAlloc = (fs.buf ep).itemAlloc ∧
    (fs'.buf ep).nodeAlloc = (fs.buf ep).nodeAlloc ∧
    (∃ m',
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs'.buf ep) m' ∧
      BufMapRel (numBucketsWhp n_max) (2 + ep) fs'.bktCount fs'.locState
        (fs'.rKeyAt c U n_max θ) m') ∧
    (∀ id, bufCheckSlot (fs.buf ep) id = none → bufCheckSlot (fs'.buf ep) id = none) ∧
    (∀ id b' loc', bufCheckSlot (fs'.buf ep) id = some (b', loc') →
      ∃ loc₀, bufCheckSlot (fs.buf ep) id = some (b', loc₀)) := by
  rw [hframe.buf_ep hep]
  dsimp only
  obtain ⟨_, _, m0, hv0, hrel0⟩ := hbuf0
  have hrk_u_lt : fpReducedKey c U n_max θ.fp u < 2 ^ (cTabWhp c * bCharWhp n_max) :=
    hrk_del ▸ rKeyAt_lt θ fs b loc_del
  have hrk_l_lt : fs.rKeyAt c U n_max θ b loc_last < 2 ^ (cTabWhp c * bCharWhp n_max) :=
    rKeyAt_lt θ fs b loc_last
  set tr1 := if fs.locState b loc_del = 2 + ep then
      bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf ep) (fpReducedKey c U n_max θ.fp u)
    else fs.buf ep
  let m1 := if fs.locState b loc_del = 2 + ep then
      Function.update m0 (fs.rKeyAt c U n_max θ b loc_del) none else m0
  have htr1 : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr1 m1 ∧
      tr1.nodeAlloc = (fs.buf ep).nodeAlloc ∧ tr1.itemAlloc = (fs.buf ep).itemAlloc ∧
      (∀ id, bufCheckSlot (fs.buf ep) id = none → bufCheckSlot tr1 id = none) ∧
      (∀ id b' loc', bufCheckSlot tr1 id = some (b', loc') →
        bufCheckSlot (fs.buf ep) id = some (b', loc')) := by
    dsimp only [tr1, m1]
    split_ifs with htd
    · rw [hrk_del]
      obtain ⟨hv1, hna1, hia1, _, hnone1⟩ := hv0.delete_spec hrk_u_lt
      exact ⟨hv1, hna1, hia1, hnone1, fun _ _ _ h => bufDelete_checkSlot_some h⟩
    · exact ⟨hv0, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  obtain ⟨hv1, hna1, hia1, hnone1, hsome1⟩ := htr1
  have hrk_orig {b' loc} (hb' : b' < numBucketsWhp n_max) (hl : loc < fs'.bktCount b') :
      fs'.rKeyAt c U n_max θ b' loc =
        fs.rKeyAt c U n_max θ b' (deleteOrig b loc_del loc_last b' loc) := by
    dsimp only [FastState.rKeyAt]; rw [hframe.keyValAt_orig hb' hl]
  have hinj_ep : ∀ b₁ < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b₁,
      ∀ b₂ < numBucketsWhp n_max, ∀ l₂ < fs.bktCount b₂,
        fs.locState b₁ l₁ = 2 + ep → fs.locState b₂ l₂ = 2 + ep →
        fs.rKeyAt c U n_max θ b₁ l₁ = fs.rKeyAt c U n_max θ b₂ l₂ → b₁ = b₂ ∧ l₁ = l₂ :=
    fun b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ h1 h2 =>
      hc.rKey_buf_inj b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ (by omega) (by omega)
  by_cases hlt : loc_del < loc_last
  · rw [ite_eq_left hlt]
    have hld_lt' : loc_del < fs'.bktCount b := hframe.bktCount_self.symm ▸ hlt
    obtain ⟨hm1_last, hrel2⟩ := bufMapRel_relocate_last hrel0 hb hcnt hlt hinj_ep
      (fun b' hb' loc hloc hne =>
        (hframe.orig b' hb' loc (hframe.bktCount ▸ hloc)).1.trans (congrArg _ (ite_eq_right hne)))
      ((hframe.orig b hb loc_del hld_lt').1.trans (congrArg _ (ite_eq_left ⟨rfl, rfl⟩)))
      (fun b' hb' loc hloc hne =>
        (hrk_orig hb' (hframe.bktCount ▸ hloc)).trans (congrArg _ (ite_eq_right hne)))
      ((hrk_orig hb hld_lt').trans (congrArg _ (ite_eq_left ⟨rfl, rfl⟩)))
    rw [← hframe.bktCount] at hrel2
    split_ifs with htl
    · rw [ite_eq_left htl] at hrel2
      have hm1_some : m1 (fs.rKeyAt c U n_max θ b loc_last) = some (b, loc_last) := hm1_last htl
      have hm1_ne : m1 (fs.rKeyAt c U n_max θ b loc_last) ≠ none := by rw [hm1_some]; simp
      obtain ⟨hv2, _, _, _, _, _, hupd2⟩ := hv1.insert_spec (b := b) (loc := loc_del) hrk_l_lt
      obtain ⟨hna2, hia2, hnone2⟩ := hupd2 hm1_ne
      refine ⟨hia2.trans hia1, hna2.trans hna1, ⟨_, hv2, hrel2⟩,
        fun id h => hnone2 id (hnone1 id h), fun id b' loc' hchk => ?_⟩
      obtain ⟨loc₁, hchk1⟩ := insert_same_bucket_checkSlot_some hv1 hrk_l_lt hm1_some hchk
      exact ⟨loc₁, hsome1 id b' loc₁ hchk1⟩
    · rw [ite_eq_right htl] at hrel2
      exact ⟨hia1, hna1, ⟨m1, hv1, hrel2⟩, hnone1, fun id b' loc' h => ⟨loc', hsome1 id b' loc' h⟩⟩
  · have heq_ll : loc_del = loc_last := by omega
    rw [ite_eq_right hlt]
    subst heq_ll
    have hrel2 := bufMapRel_delete_last
      (locSt' := fs'.locState) (rKeyOf' := fs'.rKeyAt c U n_max θ) hrel0 hb hcnt
      (fun b' hb' loc hloc h1 h2 =>
        hinj_ep b' hb' loc hloc b hb loc_del (by omega) h1 h2)
      (fun b' hb' loc hloc =>
        (hframe.orig b' hb' loc (hframe.bktCount ▸ hloc)).1.trans
          (congrArg _ (deleteOrig_eq_self rfl hloc)))
      (fun b' hb' loc hloc =>
        (hrk_orig hb' (hframe.bktCount ▸ hloc)).trans (congrArg _ (deleteOrig_eq_self rfl hloc)))
    rw [← hframe.bktCount] at hrel2
    exact ⟨hia1, hna1, ⟨m1, hv1, hrel2⟩, hnone1, fun id b' loc' h => ⟨loc', hsome1 id b' loc' h⟩⟩

/-- Unified preservation of `CoreFastInv.bufOld_valid` (together with `rebStage ≤ 3` slot-transport
facts) across both `loc_del = loc_last` and `loc_del < loc_last` deletion cases. -/
private theorem bufOld_valid_after_delete {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max) (hcnt : fs.bktCount b = loc_last + 1)
    (hld_lt : loc_del < loc_last + 1)
    (hrk_del : fs.rKeyAt c U n_max θ b loc_del = fpReducedKey c U n_max θ.fp u)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    (if fs'.rebStage ≤ 3 then
      (fs'.buf fs'.oldEp).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs'.buf fs'.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (fs'.buf fs'.oldEp).itemAlloc ∧
      ∃ oldMap,
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs'.buf fs'.oldEp) oldMap ∧
        BufMapRel (numBucketsWhp n_max) (2 + fs'.oldEp) fs'.bktCount fs'.locState
          (fs'.rKeyAt c U n_max θ) oldMap
    else if fs'.rebStage = 4 then
      (∀ b' < numBucketsWhp n_max, ∀ loc < fs'.bktCount b', fs'.locState b' loc ≠ 2 + fs'.oldEp) ∧
      ClearableBufTrie (fs'.buf fs'.oldEp) ∧
      (fs'.buf fs'.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (2 * sMaxWhp c n_max)
    else
      (∀ b' < numBucketsWhp n_max, ∀ loc < fs'.bktCount b', fs'.locState b' loc ≠ 2 + fs'.oldEp) ∧
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs'.buf fs'.oldEp) (fun _ => none) ∧
      (fs'.buf fs'.oldEp).nodeAlloc = 1 ∧
      (fs'.buf fs'.oldEp).itemAlloc = 0) ∧
    (fs.rebStage ≤ 3 →
      (fs'.buf fs.oldEp).itemAlloc = (fs.buf fs.oldEp).itemAlloc ∧
      (∀ id, bufCheckSlot (fs.buf fs.oldEp) id = none →
        bufCheckSlot (fs'.buf fs.oldEp) id = none) ∧
      (∀ id b' loc', bufCheckSlot (fs'.buf fs.oldEp) id = some (b', loc') →
        ∃ loc₀, bufCheckSlot (fs.buf fs.oldEp) id = some (b', loc₀))) := by
  have hbo := hc.bufOld_valid
  have hold_or := FastState.oldEp_or hc.curEp_or
  have hold_eq : fs'.oldEp = fs.oldEp := congrArg (1 - ·) hframe.curEp
  rw [hold_eq, hframe.rebStage]
  have hno_old_lift :
      (∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b', fs.locState b' loc ≠ 2 + fs.oldEp) →
      fs'.buf fs.oldEp = fs.buf fs.oldEp ∧
      ∀ b' < numBucketsWhp n_max, ∀ loc < fs'.bktCount b',
        fs'.locState b' loc ≠ 2 + fs.oldEp := by
    intro hno
    have hne_d : fs.locState b loc_del ≠ 2 + fs.oldEp := hno b hb loc_del (hcnt ▸ hld_lt)
    have hne_l : fs.locState b loc_last ≠ 2 + fs.oldEp := hno b hb loc_last (by omega)
    have hbe : fs'.buf fs.oldEp = fs.buf fs.oldEp := by
      rw [hframe.buf_ep hold_or]
      by_cases hlt : loc_del < loc_last
      · rw [ite_eq_left hlt, ite_eq_right hne_l, ite_eq_right hne_d]
      · rw [ite_eq_right hlt, ite_eq_right hne_d]
    refine ⟨hbe, fun b' hb' loc hloc => ?_⟩
    rw [(hframe.orig b' hb' loc hloc).1]
    exact hno b' hb' _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hloc))
  split_ifs at hbo with hs3 hs4
  · obtain ⟨hia_eq, hna_eq, hmap_old, hnone_old, hsome_old⟩ :=
      buf_valid_after_delete hc hb hcnt hld_lt hrk_del hold_or hbo hframe
    exact ⟨by rw [ite_eq_left hs3]; exact ⟨hia_eq ▸ hbo.1, hna_eq ▸ hia_eq ▸ hbo.2.1, hmap_old⟩,
      fun _ => ⟨hia_eq, hnone_old, hsome_old⟩⟩
  · obtain ⟨hbe, hno'⟩ := hno_old_lift hbo.1
    exact ⟨by rw [ite_eq_right hs3, ite_eq_left hs4, hbe]; exact ⟨hno', hbo.2.1, hbo.2.2⟩,
      fun h => absurd h hs3⟩
  · obtain ⟨hbe, hno'⟩ := hno_old_lift hbo.1
    exact ⟨by rw [ite_eq_right hs3, ite_eq_right hs4, hbe]
              exact ⟨hno', hbo.2.1, hbo.2.2.1, hbo.2.2.2⟩,
      fun h => absurd h hs3⟩

/-- Shared post-delete invariant assembly across both `fastDelete` branches (`loc_del = loc_last`
and `loc_del < loc_last`), unified via `FastDeleteFrame`: establishes `CoreFastInv`, off-bucket
`OvermarsBucketInv`, `PreOvermarsBucketInv` on `b` (given the `overmarsActive b = 1` branch), and
`ValidEpochStagePreTick` (given only the Stage-2 rebuild slice preservation). -/
theorem fastDelete_afterDel_of_slices {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hv : ValidFastState c U V n_max θ fs dict)
    (hb_eq : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b)
    (hcnt : fs.bktCount b = loc_last + 1) (hld_lt : loc_del < fs.bktCount b)
    (hq_del : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hlive_b : ∃ liveMap',
      ValidWhpSlice n_max (fs'.liveInsCount b) (fs'.slices (fs'.liveSliceIdx b)) liveMap' ∧
      SliceMapRel (fs'.fpAt c U n_max θ (fs'.bktSalt b) b)
        (fun loc => inLiveTree fs'.rebStage fs'.oldEp (fs'.rebDoneFlag b) (fs'.locState b loc) =
          true) (fs'.bktCount b) liveMap')
    (hom_b : fs.overmarsActive b = 1 →
      16 ≤ fs.overmarsCursor b → fs.overmarsCursor b < fs.bktCount b →
      16 * (fs.liveInsCount b - 5 * (slabScale n_max) ^ 12) ≤ fs.overmarsCursor b →
      16 * fs.overmarsInsCount b + 16 ≤ 17 * fs.overmarsCursor b →
      (∃ omM, ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omM ∧
        SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
          (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
          (fs.overmarsCursor b) omM) →
      16 * fs'.overmarsInsCount b ≤ 17 * fs.overmarsCursor b ∧
      ∃ omMap, ValidWhpSlice n_max (fs'.overmarsInsCount b)
          (fs'.slices (fs'.overmarsSliceIdx b)) omMap ∧
        SliceMapRel (fs'.fpAt c U n_max θ (fs.bktSalt b) b)
          (fun loc =>
            inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs'.locState b loc) = true)
          (fs.overmarsCursor b) omMap)
    (hstage2_reb : fs.rebStage = 2 →
      fs.dirtyIdx < fs.dirtyCount →
      (∀ j < fs.dirtyCount, fs.dirtyBuckets j < numBucketsWhp n_max) →
      (fs.rebCandSalt < sMaxWhp c n_max →
        let bc := fs.dirtyBuckets fs.dirtyIdx
        ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
         (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < fs.bktCount bc ∧
          16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor)) ∧
        ∃ rm0, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx bc)) rm0 ∧
          SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt bc)
            (fun loc => fs.locState bc loc = 1 ∨ fs.locState bc loc = 2 + fs.oldEp)
            (min (fs.bktCount bc) fs.rebScanCursor) rm0) →
      fs'.rebCandSalt < sMaxWhp c n_max →
      let bc := fs.dirtyBuckets fs.dirtyIdx
      ((fs'.rebScanCursor = 0 ∧ fs'.rebInsCount = 0) ∨
       (16 ≤ fs'.rebScanCursor ∧ fs'.rebScanCursor ≤ fs'.bktCount bc ∧
        16 * fs'.rebInsCount ≤ 17 * fs'.rebScanCursor)) ∧
      ∃ rebMap,
        ValidWhpSlice n_max fs'.rebInsCount (fs'.slices (fs'.rebSliceIdx bc)) rebMap ∧
        SliceMapRel (fs'.fpAt c U n_max θ fs'.rebCandSalt bc)
          (fun loc => fs'.locState bc loc = 1 ∨ fs'.locState bc loc = 2 + fs.oldEp)
          (min (fs'.bktCount bc) fs'.rebScanCursor) rebMap) :
    CoreFastInv c U V n_max θ fs' (Function.update dict u none) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fs' b') ∧
    PreOvermarsBucketInv c U n_max θ fs' b ∧
    ValidEpochStagePreTick c U n_max θ fs' := by
  have hb : b < numBucketsWhp n_max := hb_eq ▸ feistelBucket_lt _ _ _
  have hld_succ : loc_del < loc_last + 1 := hcnt ▸ hld_lt
  have hold : fs'.oldEp = fs.oldEp := congrArg (1 - ·) hframe.curEp
  have hphys : fs'.physSlot n_max = fs.physSlot n_max := by
    funext b' loc
    simp only [FastState.physSlot, hframe.backPtr]
  have hcnt'_other {b' : ℕ} (hbb : b' ≠ b) : fs'.bktCount b' = fs.bktCount b' :=
    hframe.bktCount ▸ Function.update_of_ne hbb _ _
  have hrk_del : fs.rKeyAt c U n_max θ b loc_del = fpReducedKey c U n_max θ.fp u :=
    (hb_eq ▸ keyHashes_of_quotient_match (θ := θ) (hb_eq.symm ▸ hq_del)).1
  have hother_loc {b' loc} (hb' : b' < numBucketsWhp n_max) (hbb : b' ≠ b)
      (hloc : loc < fs.bktCount b') :=
    hframe.orig_of_ne hb' (hcnt'_other hbb ▸ hloc) fun h => hbb h.1
  obtain ⟨hpt_le, hbp_v, hfs_lt, hbp_i, hfs_i, hbf_d, hpc⟩ :=
    pool_release_last hv.toCore hb hcnt hframe
  obtain ⟨hq_inj, hdict_map⟩ := dict_map_after_delete hv.toCore hb_eq hcnt hld_succ hq_del hframe
  obtain ⟨hbufOld', hold_props⟩ :=
    bufOld_valid_after_delete hv.toCore hb hcnt hld_succ hrk_del hframe
  have hlive' : ∀ b' < numBucketsWhp n_max, ∃ liveMap,
      ValidWhpSlice n_max (fs'.liveInsCount b') (fs'.slices (fs'.liveSliceIdx b')) liveMap ∧
      SliceMapRel (fs'.fpAt c U n_max θ (fs'.bktSalt b') b')
        (fun loc => inLiveTree fs'.rebStage fs'.oldEp (fs'.rebDoneFlag b') (fs'.locState b' loc) =
          true) (fs'.bktCount b') liveMap := fun b' hb' => by
    rcases eq_or_ne b' b with rfl | hbb
    · exact hlive_b
    · obtain ⟨lm, hvl, hrl⟩ := hv.live_valid b' hb'
      refine ⟨lm, ?_, ?_⟩
      · dsimp only [FastState.liveSliceIdx]
        rw [hframe.liveInsCount, hframe.liveRole,
          hframe.slices_other b' hb' hbb _ (hv.roles_valid b' hb').1]
        exact hvl
      · rw [hcnt'_other hbb, hframe.bktSalt, hframe.rebStage, hold, hframe.rebDoneFlag]
        exact hrl.congr (fun loc hloc => (hother_loc hb' hbb hloc).2 _)
          (fun loc hloc => by rw [(hother_loc hb' hbb hloc).1])
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      { hth := hv.hth
        curEp_or := hframe.curEp ▸ hv.curEp_or
        epochClock_lt := hframe.epochClock ▸ hv.epochClock_lt
        rebStage_le := hframe.rebStage ▸ hv.rebStage_le
        rebCollision_zero := hframe.rebCollision ▸ hv.rebCollision_zero
        qv_global := hframe.qv_global
        bktCount_le := fun b' hb' => by
          rcases eq_or_ne b' b with rfl | hbb
          · rw [hframe.bktCount_self]; have := hv.bktCount_le b' hb; omega
          · rw [hcnt'_other hbb]; exact hv.bktCount_le b' hb'
        bktCount_ge_zero := fun b' hge =>
          hcnt'_other (hb.trans_le hge).ne' ▸ hv.bktCount_ge_zero b' hge
        locState_active := fun b' hb' loc hloc =>
          (hframe.orig b' hb' loc hloc).1.symm ▸
            hv.locState_active b' hb' _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hloc))
        locState_inactive := hframe.locState_inactive
        active_item := fun b' hb' loc hloc => by
          obtain ⟨_, hq, hv'⟩ := hframe.orig b' hb' loc hloc
          dsimp only
          rw [hframe.keyValAt_orig hb' hloc, hphys, hq, hv']
          exact hv.active_item b' hb' _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hloc))
        quot_inj := hq_inj
        dict_map := hdict_map
        poolFreeTop_le := hpt_le
        backPtr_valid := hbp_v
        freeStack_lt := hfs_lt
        backPtr_inj := hbp_i
        freeStack_inj := hfs_i
        back_free_disj := hbf_d
        pool_conservation := hpc
        roles_valid := by rw [hframe.liveRole, hframe.overmarsRole]; exact hv.roles_valid
        bktSalt_lt := hframe.bktSalt ▸ hv.bktSalt_lt
        live_fp_inj := fun b' hb' _ hl₁ _ hl₂ hin₁ hin₂ hfeq =>
          let ⟨_, _, hrl⟩ := hlive' b' hb'; hrl.inj hl₁ hl₂ hin₁ hin₂ hfeq
        live_valid := hlive'
        rKey_buf_inj := fun b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ hst₁ hst₂ hrkeq => by
          rw [(hframe.orig b₁ hb₁ l₁ hl₁).1] at hst₁
          rw [(hframe.orig b₂ hb₂ l₂ hl₂).1] at hst₂
          simp only [FastState.rKeyAt, hframe.keyValAt_orig hb₁ hl₁,
            hframe.keyValAt_orig hb₂ hl₂] at hrkeq
          obtain ⟨rfl, heq_o⟩ := hv.rKey_buf_inj b₁ hb₁ _
            (deleteOrig_lt hcnt (hframe.bktCount ▸ hl₁))
            b₂ hb₂ _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hl₂)) hst₁ hst₂ hrkeq
          exact ⟨rfl, deleteOrig_inj (hframe.bktCount ▸ hl₁) (hframe.bktCount ▸ hl₂) heq_o⟩
        bufCur_valid := by
          obtain ⟨hia_eq, hna_eq, hmap_cur, _⟩ :=
            buf_valid_after_delete hv.toCore hb hcnt hld_succ hrk_del hv.curEp_or hv.bufCur_valid
              hframe
          rw [hframe.curEp]
          exact ⟨hia_eq ▸ hv.bufCur_valid.1, hna_eq ▸ hia_eq ▸ hv.bufCur_valid.2.1, hmap_cur⟩
        bufOld_valid := hbufOld' }
  · intro b' hb' hbb
    refine OvermarsBucketInv.of_eq_lt (hv.overmars_valid b' hb') (congrFun hframe.bktSalt b')
      (fun loc hloc => (hother_loc hb' hbb hloc).2 _)
      hframe.rebStage hframe.curEp (congrFun hframe.rebDoneFlag b')
      (fun loc hloc => (hother_loc hb' hbb hloc).1)
      (hcnt'_other hbb).ge (congrFun hframe.liveInsCount b')
      (congrFun hframe.overmarsActive b') (congrFun hframe.overmarsCursor b')
      (hframe.overmarsInsCount_other b' hb' hbb) ?_
    dsimp only [FastState.overmarsSliceIdx]
    rw [hframe.overmarsRole]
    exact hframe.slices_other b' hb' hbb _ (hv.roles_valid b' hb').2.1
  · dsimp only [PreOvermarsBucketInv]
    rw [hframe.overmarsActive, hframe.overmarsCursor, hframe.liveInsCount, hframe.bktCount_self,
      hframe.bktSalt, hframe.rebStage, hold, hframe.rebDoneFlag]
    rcases hv.overmars_valid b hb with
      ⟨ha0, hlic⟩ | ⟨ha1, h16, hcur_lt, hlin, hins, omM, hv_om, hr_om⟩
    · exact Or.inl ⟨ha0, hlic.le⟩
    · have hcur_le : fs.overmarsCursor b ≤ loc_last := by omega
      obtain ⟨hins', omMap, hv', hr'⟩ :=
        hom_b ha1 h16 hcur_lt hlin hins ⟨omM, hv_om, hr_om⟩
      rw [Nat.min_eq_right hcur_le]
      exact Or.inr ⟨ha1, h16, hcur_le, by omega, hins', omMap, hv', hr'⟩
  · have hstg0 := hv.stage_valid
    dsimp only [ValidEpochStage, ValidEpochStagePreTick] at hstg0 ⊢
    rw [hframe.rebStage]
    by_cases hs0 : fs.rebStage = 0
    · simp only [hs0, ↓reduceIte, hold, hframe.stageCursor, hframe.rebQueued,
        hframe.rebDoneFlag] at hstg0 ⊢
      obtain ⟨hia_eq, _, hsome_old⟩ := hold_props (by omega)
      exact ⟨hia_eq ▸ hstg0.1, fun id hid b' loc' hchk =>
        (hsome_old id b' loc' hchk).elim fun loc₀ => hstg0.2 id hid b' loc₀⟩
    · by_cases hs1 : fs.rebStage = 1
      · simp only [hs1, ↓reduceIte, hold, hframe.stageCursor, hframe.dirtyCount,
          hframe.dirtyBuckets, hframe.rebQueued, hframe.rebDoneFlag] at hstg0 ⊢
        obtain ⟨hia_eq, _, hsome_old⟩ := hold_props (by omega)
        rcases hstg0 with ⟨hs1_1, hs1_2, hs1_3, hs1_4, hs1_5, hs1_6⟩
        exact ⟨hia_eq ▸ hs1_1, hs1_2, hs1_3, hs1_4,
          fun id hid b' loc' hchk =>
            (hsome_old id b' loc' hchk).elim fun loc₀ => hs1_5 id (hia_eq ▸ hid) b' loc₀,
          fun id hid b' loc' hchk =>
            (hsome_old id b' loc' hchk).elim fun loc₀ => hs1_6 id hid b' loc₀⟩
      · by_cases hs2 : fs.rebStage = 2
        · simp only [hs2, ↓reduceIte, hold, hframe.dirtyCount, hframe.dirtyBuckets,
            hframe.dirtyIdx, hframe.rebDoneFlag] at hstg0 ⊢
          rcases hstg0 with ⟨hd1, hd2, hd3, hd4, hd5, hd6, hreb⟩
          refine ⟨hd1, hd2, hd3, hd4, hd5, fun b' hb' loc hloc hst' =>
            hd6 b' hb' _ (deleteOrig_lt hcnt (hframe.bktCount ▸ hloc))
              ((hframe.orig b' hb' loc hloc).1 ▸ hst'), fun hcs => ?_⟩
          obtain ⟨hcur', rm', hvr', hrr'⟩ :=
            hstage2_reb hs2 hd2 hd3 (fun h => have ⟨h1, _, h3⟩ := hreb h; ⟨h1, h3⟩) hcs
          exact ⟨hcur', fun _ hl₁ _ hl₂ hp₁ hp₂ => hrr'.inj hl₁ hl₂ hp₁ hp₂, rm', hvr', hrr'⟩
        · by_cases hs3 : fs.rebStage = 3
          · simp only [hs3, ↓reduceIte, hold, hframe.stageCursor] at hstg0 ⊢
            obtain ⟨hia_eq, hnone_old, _⟩ := hold_props (by omega)
            exact ⟨hia_eq ▸ hstg0.1, fun id hid => hnone_old id (hstg0.2 id hid)⟩
          · simp only [hs0, hs1, hs2, hs3, ↓reduceIte]

end Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

end
