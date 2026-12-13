/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Single
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Multi
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Core bidirectional Word-RAM word-size compiler

Runtime-dispatched bidirectional Word-RAM word-size compiler (`compileCodeWithRand`, `compileCode`)
together with re-exports of the limb conversion (`Compile.Limbs`), growing single-register
(`Compile.Single`), and multi-limb (`Compile.MultiBase`, `Compile.Multi`) submodules.

## Main definitions

* `Cslib.WordRAM.WordSize.bidirRegs`, `bidirSingleMap`, `multiEncodeRegs`, `unpackAllRegsCode`,
  `packAllRegsCode`, `compileCodeWithRand`, `compileCode`, `doubleWidthInit`.

## Main results

* `bidirSingleMap_injective`, `multiLimb_div_mod`, `multiEncodeRegs_fits`,
  `multiEncodeRegs_multiRel`, `unpackAllRegsCode_isRegOnlyCode`, `unpackAllRegsCode_exec`,
  `packAllRegsCode_isRegOnlyCode`, `packAllRegsCode_exec`, `compileCodeWithRand_def`,
  `compileCodeWithRand_execBounded`, `compileCode_execBounded`, `runWidthRule_execWithin`,
  `isRegOnlyCode_mapSimulates`, `runWidthRule_execBounded`, `doubleWidthInit_isRegOnlyCode`,
  `doubleWidthInit_exec`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_sq_le radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds nodup_registers)
open Cslib.WordRAM.Multiword.Exact

attribute [local wram_arith] multiScratchCount multiRegs multiStepFactor divModSteps

/-! ## Section 5: Runtime-dispatched bidirectional compiler -/

/-- Physical register count of the runtime-dispatched bidirectional compiler: the multi-limb file
plus `r` dedicated single-word lanes for the `w₁ ≤ w₂` fast path. -/
abbrev bidirRegs (r C : ℕ) : ℕ := multiRegs r (3 * C) + r

/-- Injective embedding of the single-register layout into `bidirRegs r C`, sharing `base`, `w₁`,
and the first `10` scratch slots while placing logical registers in the upper `r` lanes. -/
@[expose] def bidirSingleMap (r C : ℕ) (k : Fin (singleRegs r)) : Fin (bidirRegs r C) :=
  if h1 : k.val < r then Fin.natAdd (multiRegs r (3 * C)) ⟨k.val, h1⟩
  else if k.val = r then Fin.castAdd r (multiBaseReg r (3 * C))
  else if k.val = r + 1 then Fin.castAdd r (multiWidthReg r (3 * C))
  else Fin.castAdd r (multiScratch r (3 * C)
    ⟨k.val - (r + 2), by
      have := k.isLt
      dsimp only [singleRegs, multiScratchCount] at this ⊢
      omega⟩)

/-- `bidirSingleMap r C` is injective. -/
theorem bidirSingleMap_injective (r C : ℕ) : Function.Injective (bidirSingleMap r C) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold bidirSingleMap at hv
  have ha := a.isLt
  have hb := b.isLt
  dsimp only [singleRegs] at ha hb
  split_ifs at hv <;> simp only [Fin.val_natAdd, Fin.val_castAdd, multiBaseReg, multiWidthReg,
    multiScratch, multiRegs, multiScratchCount] at hv <;> exact Fin.ext (by omega)

private theorem copyEqW {r w : ℕ} {d s : Fin r} {x : Data r} {v : ℕ} (h : x.regs s = v) :
    ExecWithin (B := .exact) w (.op (.copy d s)) x (x.set d v) 1 := by
  subst h
  exact ExecWithin.copy

private def unpackOneReg (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq ((copyToScratch r d i 9 (by omega)).rename (Fin.castAdd r)) <|
  .seq ((assembleLimbsCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega))) <|
  .op (.copy (Fin.natAdd (multiRegs r d) i) (Fin.castAdd r (multiScratch r d ⟨5,
    by dsimp [multiScratchCount]; omega⟩)))

private def unpackPrefixRegs (r d : ℕ) : (k : ℕ) → k ≤ r → Code .exact (multiRegs r d + r)
  | 0, _ => .skip
  | k + 1, hk => .seq (unpackPrefixRegs r d k (by omega)) (unpackOneReg r d ⟨k, hk⟩)

/-- Assemble all `r` multi-limb logical registers (`multiLimbList r d i`) into the upper `r`
single-word lanes (`Fin.natAdd (multiRegs r d) i`). -/
def unpackAllRegsCode (r d : ℕ) : Code .exact (multiRegs r d + r) :=
  unpackPrefixRegs r d r le_rfl


/-- `unpackAllRegsCode` uses only register instructions. -/
theorem unpackAllRegsCode_isRegOnlyCode (r d : ℕ) : IsRegOnlyCode (unpackAllRegsCode r d) := by
  have go (k : ℕ) (hk : k ≤ r) : IsRegOnlyCode (unpackPrefixRegs r d k hk) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih _, isRegOnlyCode_rename _ _ (copyBank_isRegOnlyCode _ _ _),
        isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d), trivial⟩
  exact go r le_rfl

/-- When `w₁ ≤ w₂` and `2 ≤ w₂`, `unpackAllRegsCode r (3 * C)` populates a valid `SingleRel` view
along `bidirSingleMap r C` in `r * (10 * (3 * C) + 17)` instructions without touching memory. -/
theorem unpackAllRegsCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂)
    {src : Data r} {x : Data (bidirRegs r C)}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackAllRegsCode r (3 * C)) x y (r * (10 * (3 * C) + 17)) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      SingleRel r base S w₁ w₂ src (y.comap (bidirSingleMap r C)) := by
  let d := 3 * C
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ y, ExecWithin w₂ (unpackPrefixRegs r d k hk) x y (k * (10 * d + 17)) ∧
        y.mem = x.mem ∧
        MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
        ∀ j : Fin r, j.val < k → y.regs (Fin.natAdd (multiRegs r d) j) = src.regs j := by
    induction k with
    | zero =>
      exact ⟨x, (Cslib.Program.ExecWithin.skip (T := 0)).mono (by omega), rfl, hrel,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hum, hru, huj⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      obtain ⟨v₁, hv₁, hrv₁, hmv₁, hmap₁, _⟩ :=
        copyToScratch_rel_exec (L := 0) (by omega : 9 + d ≤ _) hru i
      let u₁ := v₁.extend (Fin.castAdd r) u
      have hu₁ := hv₁.toExecWithin.rename (Fin.castAdd_injective _ _)
      let hmA : d + 9 ≤ 7 * d + 14 := by omega
      have hma : (assembleIn d).map (v₁.comap (scratchEmbed r d _ hmA)).regs =
          (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs :=
        (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) v₁).trans hmap₁
      obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂
        (v₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hru.limbs_bounded i))
      have hzb : z.Bounded w₂ := hz.bounded (hrv₁.tgt_bounded.comap _)
      have hcomp : u₁.comap (Fin.castAdd r ∘ scratchEmbed r d _ hmA) =
          v₁.comap (scratchEmbed r d _ hmA) :=
        Data.ext (funext fun _ => (Fin.castAdd_injective _ r).extend_apply v₁.regs u.regs _) rfl
      let fA := Fin.castAdd r ∘ scratchEmbed r d _ hmA
      have hfA : Function.Injective fA :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      let u₂ := z.extend fA u₁
      have hu₂ := (hcomp ▸ hz).rename hfA
      have hsrc_fit : Fits w₂ (src.regs i) := (hrel.src_regs_lt i).mono hle
      have hsrc_le : src.regs i ≤ 2 ^ w₂ - 1 := Nat.le_sub_one_of_lt hsrc_fit
      have hu₂_5 : u₂.regs (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)) = src.regs i := by
        simpa [u₂, Data.extend, fA, scratchEmbed, multiScratch, hzout,
          (value_of_map_eq hma).trans (hru.reg_eq i), Nat.min_eq_left hsrc_le] using
          hfA.extend_apply z.regs u₁.regs (assembleOut d)
      let y := u₂.set (Fin.natAdd (multiRegs r d) i) (src.regs i)
      have hall : ExecWithin w₂ (unpackPrefixRegs r d (k + 1) hk) x y ((k + 1) * (10 * d + 17)) :=
        (hu.seq (hu₁.seq (hu₂.seq (copyEqW hu₂_5)))).mono (by
          rw [Nat.add_mul, Nat.one_mul]
          omega)
      have hycb : (y.comap (Fin.castAdd r)).Bounded w₂ := by
        refine ⟨fun l => ?_, hzb.2⟩
        have hne_li : Fin.castAdd r l ≠ Fin.natAdd (multiRegs r d) i := by fin_index
        change Fits w₂ (y.regs (Fin.castAdd r l))
        simp only [y, Data.set_regs, Function.update_of_ne hne_li, u₂]
        by_cases hm : ∃ m, fA m = Fin.castAdd r l
        · obtain ⟨m, hm⟩ := hm
          simpa [← hm, Data.extend, hfA.extend_apply] using hzb.1 m
        · rw [Data.extend_regs_of_forall_ne _ _ _ fun m h => hm ⟨m, h⟩]
          simpa [u₁, Data.extend, (Fin.castAdd_injective _ _).extend_apply] using
            hrv₁.tgt_bounded.1 l
      have hlow : ∀ l : Fin (multiRegs r d), l.val < r * d + 2 →
          y.regs (Fin.castAdd r l) = v₁.regs l := fun l hl => by
        have hne_li : Fin.castAdd r l ≠ Fin.natAdd (multiRegs r d) i := by fin_index
        simp only [y, u₂, u₁, Data.set_regs, Function.update_of_ne hne_li, Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => by fin_index [fA, Function.comp_apply]),
          (Fin.castAdd_injective _ _).extend_apply]
      refine ⟨y, hall, hzm.trans (hmv₁.trans hum),
        multiRel_frame_ge hrv₁ hycb hlow hzm, fun j hj => ?_⟩
      by_cases hjk : j = i
      · subst hjk
        simp [y]
      · have hne : Fin.natAdd (multiRegs r d) j ≠ Fin.natAdd (multiRegs r d) i := by fin_index
        simp only [y, u₂, u₁, Data.set_regs, Function.update_of_ne hne, Data.extend]
        rw [Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by
              fin_index [fA, Function.comp_apply, scratchEmbed, multiRegs, multiScratchCount]),
          Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by fin_index)]
        exact huj j (by fin_index [i])
  obtain ⟨y, hy, hym, hry, hyj⟩ := go r le_rfl
  have hyb : y.Bounded w₂ := ⟨fun q => by
    by_cases hq : q.val < multiRegs r d
    · exact hry.tgt_bounded.1 ⟨q.val, hq⟩
    · let j : Fin r := ⟨q.val - multiRegs r d, by omega⟩
      have hqj : q = Fin.natAdd (multiRegs r d) j := Fin.ext (by dsimp [j]; omega)
      exact hqj ▸ (hyj j j.isLt).symm ▸ (hrel.src_regs_lt j).mono hle,
    hry.tgt_bounded.2⟩
  exact ⟨y, hy, hyb, hym, ⟨⟨fun k => hyb.1 _, hyb.2⟩, hrel.src_regs_lt,
    by simpa [bidirSingleMap, singleBaseReg] using hry.base_eq,
    by simpa [bidirSingleMap, singleWidthReg] using hry.width_eq,
    fun i => by simpa [bidirSingleMap, singleReg, i.isLt] using hyj i i.isLt, hry.packed⟩⟩

private def packOneReg (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (.op (.copy (Fin.castAdd r (multiScratch r d ⟨4,
    by dsimp [multiScratchCount]; omega⟩)) (Fin.natAdd (multiRegs r d) i))) <|
  .seq ((splitWordCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 5) (by omega))) <|
  (copyFromScratch r d 5 (by omega) i).rename (Fin.castAdd r)

private def packPrefixRegs (r d : ℕ) : (k : ℕ) → k ≤ r → Code .exact (multiRegs r d + r)
  | 0, _ => .skip
  | k + 1, hk => .seq (packPrefixRegs r d k (by omega)) (packOneReg r d ⟨k, hk⟩)

/-- Split the upper `r` single-word lanes (`Fin.natAdd (multiRegs r d) i`) back into the `r`
multi-limb logical registers (`multiLimbList r d i`). -/
def packAllRegsCode (r d : ℕ) : Code .exact (multiRegs r d + r) :=
  packPrefixRegs r d r le_rfl

/-- `packAllRegsCode` uses only register instructions. -/
theorem packAllRegsCode_isRegOnlyCode (r d : ℕ) : IsRegOnlyCode (packAllRegsCode r d) := by
  have go (k : ℕ) (hk : k ≤ r) : IsRegOnlyCode (packPrefixRegs r d k hk) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih _, trivial, isRegOnlyCode_rename _ _ (splitWordCode_isRegOnlyCode d),
        isRegOnlyCode_rename _ _ (copyBank_isRegOnlyCode _ _ _)⟩
  exact go r le_rfl

/-- When `2 ≤ w₂` and `w₁ ≤ C * w₂`, `packAllRegsCode r (3 * C)` writes a valid `MultiRel` view
along `Fin.castAdd r` from a `SingleRel` view along `bidirSingleMap r C` in
`r * (3 * (3 * C) + 8)` instructions without touching memory. -/
theorem packAllRegsCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {src : Data r} {x : Data (bidirRegs r C)} (hxb : x.Bounded w₂)
    (hrel : SingleRel r base S w₁ w₂ src (x.comap (bidirSingleMap r C))) :
    ∃ y, ExecWithin w₂ (packAllRegsCode r (3 * C)) x y (r * (3 * (3 * C) + 8)) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      MultiRel r (3 * C) base S w₁ w₂ src (y.comap (Fin.castAdd r)) := by
  let d := 3 * C
  have hcap2 := two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ y, ExecWithin w₂ (packPrefixRegs r d k hk) x y (k * (3 * d + 8)) ∧
        y.Bounded w₂ ∧ y.mem = x.mem ∧
        y.regs (Fin.castAdd r (multiBaseReg r d)) = base ∧
        y.regs (Fin.castAdd r (multiWidthReg r d)) = w₁ ∧
        (∀ j : Fin r, y.regs (Fin.natAdd (multiRegs r d) j) = src.regs j) ∧
        (∀ j : Fin r, j.val < k →
          Bounded (radix w₂) (y.comap (Fin.castAdd r)) (multiLimbList r d j) ∧
          value (radix w₂) (y.comap (Fin.castAdd r)) (multiLimbList r d j) = src.regs j) := by
    induction k with
    | zero =>
      exact ⟨x, (Cslib.Program.ExecWithin.skip (T := 0)).mono (by omega), hxb, rfl,
        by simpa [bidirSingleMap, singleBaseReg] using hrel.base_eq,
        by simpa [bidirSingleMap, singleWidthReg] using hrel.width_eq,
        fun j => by simpa [bidirSingleMap, singleReg, j.isLt] using hrel.reg_eq j,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hub, hum, hubase, huw, hulane, hulimb⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      let u₁ := u.set (Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)) (src.regs i)
      let hmS : d + 5 ≤ 7 * d + 14 := by omega
      let fS := Fin.castAdd r ∘ scratchEmbed r d _ hmS
      have hfS : Function.Injective fS :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d (u₁.comap fS)
        (by simpa [fS, scratchEmbed, u₁, multiScratch] using hulane i ▸ hub.1 (Fin.natAdd _ i))
      let u₂ := z.extend fS u₁
      obtain ⟨v, hv, hvm, hvout, hvfr⟩ := copyBank_exec (scratchSlice r d 5 d (by omega))
        (multiLimb r d i) (multiScratch r d ⟨0, by wram_omega⟩) (multiLimb_injective r d i)
        (fun a b he => by
          have := multiLimb_lt r d i b
          fin_index)
        w₂ (u₂.comap (Fin.castAdd r))
      let y := v.extend (Fin.castAdd r) u₂
      have hall : ExecWithin w₂ (packPrefixRegs r d (k + 1) hk) x y ((k + 1) * (3 * d + 8)) :=
        (hu.seq ((copyEqW (hulane i)).seq ((hz.rename hfS).seq
          (hv.rename (Fin.castAdd_injective _ _))))).mono (by
            rw [Nat.add_mul, Nat.one_mul]
            omega)
      have hcast := (Fin.castAdd_injective (multiRegs r d) r).extend_apply v.regs u₂.regs
      have hpres (a : Fin (multiRegs r d)) (ha : a.val < r * d + 2)
          (hnd : ∀ l, multiLimb r d i l ≠ a) :
          y.regs (Fin.castAdd r a) = u.regs (Fin.castAdd r a) := by
        change Function.extend (Fin.castAdd r) v.regs u₂.regs (Fin.castAdd r a) = _
        rw [hcast, hvfr a hnd]
        change Function.extend fS z.regs u₁.regs (Fin.castAdd r a) = _
        rw [Function.extend_apply' _ _ _ (fun ⟨m, h⟩ => by fin_index [fS, Function.comp_apply])]
        exact Function.update_of_ne (by fin_index [multiScratch]) _ _
      have hmap_i : (multiLimbList r d i).map (y.comap (Fin.castAdd r)).regs =
          (splitWordOut d).map z.regs := by
        apply List.ext_getElem
        · simp only [List.length_map, multiLimbList, splitWordOut, registers, List.length_ofFn]
        · intro m hm₁ _
          have hm : m < d := by simpa [multiLimbList] using hm₁
          simp only [splitWordOut, multiLimbList, registers, List.getElem_map, List.getElem_ofFn,
            Data.comap_regs, y, Data.extend]
          rw [hcast, hvout]
          exact (congrArg (Function.extend fS z.regs u₁.regs) (Fin.ext (by
            dsimp only [fS, Function.comp_apply, Fin.val_castAdd]; omega))).trans
            (hfS.extend_apply z.regs u₁.regs ⟨4 + 1 + m, by omega⟩)
      have hmod := Nat.mod_eq_of_lt (lt_of_lt_of_le (hrel.src_regs_lt i) hcap2)
      refine ⟨y, hall, hall.bounded hxb, hvm.trans (hzm.trans hum),
        (hpres _ (by simp) fun l hl => by
          have := multiLimb_lt r d i l
          fin_index).trans hubase,
        (hpres _ (by simp) fun l hl => by
          have := multiLimb_lt r d i l
          fin_index).trans huw,
        fun j => by
          simp only [y, u₂, u₁, Data.extend]
          rw [Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by fin_index),
            Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by
              fin_index [fS, Function.comp_apply, scratchEmbed, multiRegs, multiScratchCount])]
          exact (Function.update_of_ne
            (by fin_index [multiRegs, multiScratch, multiScratchCount]) _ _).trans (hulane j),
        fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        have hv_i := (value_of_map_eq hmap_i).trans hzval
        simp only [fS, u₁, Data.comap_regs, Function.comp_apply, splitWordIn, Data.set_regs,
          Function.update_self] at hv_i
        exact ⟨bounded_of_map_eq hmap_i hzb, by rwa [hmod] at hv_i⟩
      · have hjeq : ∀ a ∈ multiLimbList r d j,
            (y.comap (Fin.castAdd r)).regs a = (u.comap (Fin.castAdd r)).regs a := fun a ha => by
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
          exact hpres _ (Nat.lt_trans (multiLimb_lt r d j l) (by omega))
            (fun m => multiLimb_ne_of_ne r d (Ne.symm hji) m l)
        obtain ⟨hbj, hvj⟩ := hulimb j (by fin_index [i])
        exact ⟨fun a ha => hjeq a ha ▸ hbj a ha, (value_congr hjeq).trans hvj⟩
  obtain ⟨y, hy, hyb, hym, hbase, hw, _, hlimbs⟩ := go r le_rfl
  exact ⟨y, hy, hyb, hym, ⟨⟨fun k => hyb.1 _, hyb.2⟩, hrel.src_regs_lt, hbase, hw,
    fun i => (hlimbs i i.isLt).1, fun i => (hlimbs i i.isLt).2, hym ▸ hrel.packed⟩⟩

/-- Runtime-dispatched bidirectional compiler accepting caller-supplied `Code.rand` handlers for
the growing (`randSingle`) and shrinking (`randMulti`) branches. -/
def compileCodeWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  .seq (.op (.exactWidth (Fin.castAdd r (multiScratch r (3 * C) ⟨0,
    by dsimp [multiScratchCount]; omega⟩)))) <|
  .branch (.lt (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩))
      (Fin.castAdd r (multiWidthReg r (3 * C))))
    ((compileCodeMultiWithRand isExact C randMulti c).rename (Fin.castAdd r))
    (.seq (unpackAllRegsCode r (3 * C)) <|
      .seq ((compileCodeSingleWithRand isExact randSingle c).rename (bidirSingleMap r C)) <|
      packAllRegsCode r (3 * C))

/-- Unfolding equation exposing the runtime dispatch body of `compileCodeWithRand` for plain-import
module clients. -/
theorem compileCodeWithRand_def (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (c : Code (wordBasis isExact) r) :
    compileCodeWithRand isExact C randSingle randMulti c =
      .seq (.op (.exactWidth (Fin.castAdd r (multiScratch r (3 * C) ⟨0,
        by dsimp [multiScratchCount]; omega⟩))))
        (.branch (.lt (Fin.castAdd r (multiScratch r (3 * C) ⟨0,
            by dsimp [multiScratchCount]; omega⟩))
          (Fin.castAdd r (multiWidthReg r (3 * C))))
        ((compileCodeMultiWithRand isExact C randMulti c).rename (Fin.castAdd r))
        (.seq (unpackAllRegsCode r (3 * C))
          (.seq ((compileCodeSingleWithRand isExact randSingle c).rename (bidirSingleMap r C))
            (packAllRegsCode r (3 * C))))) := by
  unfold compileCodeWithRand
  rfl

/-- Deterministic runtime-dispatched bidirectional compiler reading `w₂` via `Op.exactWidth` and
dispatching `w₁ ≤ w₂` to the single-register path and `w₂ < w₁` to the multi-limb path. -/
def compileCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  compileCodeWithRand isExact C
    (fun d s => .rand (singleReg r d) (singleReg r s))
    (fun _ _ =>
      .rand ⟨0, by dsimp [multiRegs, multiScratchCount]; omega⟩ ⟨0,
      by dsimp [multiRegs, multiScratchCount]; omega⟩) c

/-- Frontier-bounded simulation of `compileCodeWithRand` across both `w₁ ≤ w₂` (single-register
dilation `singleStepFactor = 57` plus one-time register conversion `r * (39 * C + 25) + 3`) and
`w₂ < w₁ ≤ C * w₂` (multi-limb dilation `multiStepFactor C (maxConstBits c)` plus `2`). -/
theorem compileCodeWithRand_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeWithRand isExact C randSingle randMulti c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  let wSlot := Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)
  let t₁ := tgt.set wSlot w₂
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
    ExecBounded.alu rfl (fits_self w₂)
  have ht₁b : t₁.Bounded w₂ := h1.bounded htb
  have hrel₁ : MultiRel r (3 * C) base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) :=
    multiRel_frame_ge hrel ⟨fun k => ht₁b.1 _, ht₁b.2⟩
      (fun k hk => Function.update_of_ne (fun h => by
        have : k.val = r * (3 * C) + 4 := congrArg Fin.val h
        omega) _ _) rfl
  have hw_eq : t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C))) = w₁ := hrel₁.width_eq
  have ht1_w : t₁.regs wSlot = w₂ := by simp [t₁]
  by_cases hle : w₁ ≤ w₂
  · obtain ⟨u, hu, hub, hum, hru⟩ := unpackAllRegsCode_exec hw₂ hle hrel₁
    obtain ⟨v, hv, hrv, hmv⟩ :=
      compileCodeSingleWithRand_execBounded randSingle (by omega) hle hfit hru h
    let u₁ := v.extend (bidirSingleMap r C) u
    have hu₁ := hv.rename (bidirSingleMap_injective r C)
    have hru₁ : SingleRel r base S w₁ w₂ src' (u₁.comap (bidirSingleMap r C)) := by
      simpa [u₁, Data.comap_extend (bidirSingleMap_injective r C)] using hrv
    obtain ⟨y, hy, hyb, hym, hry⟩ := packAllRegsCode_exec hw₂ hC (hu₁.bounded hub) hru₁
    have hcond : ¬Cond.Holds (.lt wSlot (Fin.castAdd r (multiWidthReg r (3 * C)))) t₁ := by
      change ¬(t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C))))
      rw [ht1_w, hw_eq]
      omega
    refine ⟨y, ?_, hyb, hry,
      fun addr ha => (congrFun hym addr).trans ((hmv addr ha).trans (congrFun hum addr))⟩
    rw [ite_eq_left hle]
    unfold compileCodeWithRand
    exact (h1.seq (ExecBounded.branch_neg hcond
      ((ExecBounded.of_execWithin_regOnly (unpackAllRegsCode_isRegOnlyCode _ _) hu).seq
        (hu₁.seq (ExecBounded.of_execWithin_regOnly (packAllRegsCode_isRegOnlyCode _ _) hy))))).mono
      (by
        dsimp only [singleStepFactor]
        ring_nf
        omega)
  · have hlt : w₂ < w₁ := by omega
    obtain ⟨v, hv, hrv, hmv⟩ := compileCodeMultiWithRand_execBounded randMulti hw₂ hC hfit hrel₁ h
    have hv' := hv.rename (Fin.castAdd_injective (multiRegs r (3 * C)) r)
    have hcond : Cond.Holds (.lt wSlot (Fin.castAdd r (multiWidthReg r (3 * C)))) t₁ := by
      change t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C)))
      rw [ht1_w, hw_eq]
      exact hlt
    refine ⟨v.extend (Fin.castAdd r) t₁, ?_, hv'.bounded ht₁b,
      by simpa [Data.comap_extend (Fin.castAdd_injective _ _)] using hrv, hmv⟩
    rw [ite_eq_right hle]
    unfold compileCodeWithRand
    exact (h1.seq (ExecBounded.branch_pos hcond hv')).mono (by omega)

/-- Frontier-bounded simulation of deterministic `compileCode` across both growing (`w₁ ≤ w₂`) and
shrinking (`w₂ < w₁ ≤ C * w₂`) regimes under the tight frontier `base + packedWords S w₁ w₂`. -/
theorem compileCode_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCode isExact C c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeWithRand_execBounded _ _ hw₂ hC hfit htb hrel h

/-- Basis simulation preserves register-only code (`IsRegOnlyCode`). -/
theorem isRegOnlyCode_mapSimulates {B B' : Basis} {r : ℕ} (φ : B.Simulates B')
    {c : Code B r} (h : IsRegOnlyCode c) : IsRegOnlyCode (c.mapSimulates φ) := by
  induction c with
  | op o => cases o <;> exact h
  | skip | rand _ _ => exact h
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

/-- Any register-only `ExecWithin` execution leaves memory unchanged. -/
theorem execWithin_mem_eq_of_isRegOnlyCode {B : Basis} {r w T : ℕ} {c : Code B r}
    (hreg : IsRegOnlyCode c) {x y : Data r} (h : ExecWithin w c x y T) : y.mem = x.mem :=
  let ⟨_, _, hex⟩ := ExecBounded.of_execWithin_regOnly (L := 0) hreg h
  funext fun a => hex.mem_eq_of_ge (Nat.zero_le a)

/-- Execute a write-free 2-register width rule `initW : Code B 2` renamed onto distinct registers
`(d, s)`, setting `v.regs d = v₀` while preserving memory and every register outside `{d, s}`. -/
theorem runWidthRule_execWithin {B : Basis} {n w v₀ T_w : ℕ} {d s : Fin n} (hne : d ≠ s)
    {initW : Code B 2}
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initW x y T_w ∧ y.mem = x.mem ∧ y.regs 0 = v₀)
    {u : Data n} (hu : u.Bounded w) :
    ∃ v, ExecWithin w (initW.rename (fun | 0 => d | 1 => s : Fin 2 → Fin n)) u v T_w ∧
      v.Bounded w ∧ v.mem = u.mem ∧ v.regs d = v₀ ∧
      ∀ q, q ≠ d → q ≠ s → v.regs q = u.regs q := by
  let emb : Fin 2 → Fin n | 0 => d | 1 => s
  have hinj : Function.Injective emb := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => exact absurd hab hne
    | 1, 0 => exact absurd hab.symm hne
  obtain ⟨z, hz, hzm, hz0⟩ := hinit (u.comap emb) (hu.comap _)
  have hren := hz.rename hinj
  refine ⟨z.extend emb u, hren, hren.bounded hu, hzm,
    (hinj.extend_apply z.regs u.regs 0).trans hz0, fun q hqd hqs =>
      Data.extend_regs_of_forall_ne z u q fun ⟨k, hk⟩ h => match k with
        | 0 => hqd h.symm
        | 1 => hqs h.symm⟩

/-- Execute a register-only 2-register width rule `initW : Code B 2` renamed onto distinct
registers `(d, s)` under an arbitrary address bound `L`, setting `v.regs d = v₀` while preserving
memory and every register outside `{d, s}`. -/
theorem runWidthRule_execBounded {B : Basis} {n w v₀ T_w L : ℕ} {d s : Fin n} (hne : d ≠ s)
    {initW : Code B 2} (hreg : IsRegOnlyCode initW)
    (hinit : ∀ x : Data 2, x.Bounded w → ∃ y, ExecWithin w initW x y T_w ∧ y.regs 0 = v₀)
    {u : Data n} (hu : u.Bounded w) :
    ∃ v, ExecBounded w L (initW.rename (fun | 0 => d | 1 => s : Fin 2 → Fin n)) u v T_w ∧
      v.Bounded w ∧ v.mem = u.mem ∧ v.regs d = v₀ ∧
      ∀ q, q ≠ d → q ≠ s → v.regs q = u.regs q := by
  obtain ⟨v, hv, hvb, hvm, hv0, hout⟩ := runWidthRule_execWithin hne
    (fun x hx => let ⟨y, hy, hy0⟩ := hinit x hx
      ⟨y, hy, execWithin_mem_eq_of_isRegOnlyCode hreg hy, hy0⟩) hu
  exact ⟨v, ExecBounded.of_execWithin_regOnly (isRegOnlyCode_rename _ _ hreg) hv, hvb, hvm, hv0,
    hout⟩

/-- Standard 2-instruction register-only width rule setting register `0` to `2 * w₂` on target width
`w₂` (`3 ≤ w₂`). -/
def doubleWidthInit : Code .exact 2 :=
  .seq (.op (.exactWidth 0)) (.op (.exactBin .add 0 0 0))

/-- `doubleWidthInit` executes only register instructions. -/
theorem doubleWidthInit_isRegOnlyCode : IsRegOnlyCode doubleWidthInit :=
  ⟨trivial, trivial⟩

/-- Execute `doubleWidthInit` in `2` steps on any width `3 ≤ w₂`, setting register `0` to `2 * w₂`
without modifying memory. -/
theorem doubleWidthInit_exec {w₂ : ℕ} (hw₂ : 3 ≤ w₂) (x : Data 2) :
    ∃ y, ExecWithin w₂ doubleWidthInit x y 2 ∧ y.mem = x.mem ∧ y.regs 0 = 2 * w₂ := by
  let x1 := x.set 0 w₂
  have h1 : ExecWithin (B := .exact) w₂ (.op (.exactWidth 0)) x x1 1 :=
    ExecWithin.alu rfl (fits_self w₂)
  have h2 : ExecWithin (B := .exact) w₂ (.op (.exactBin .add 0 0 0)) x1 (x1.set 0 (2 * w₂)) 1 :=
    ExecWithin.alu (by
      simp only [Basis.exact, StandardOp.evalExact, BinOp.evalExact, x1, Data.set_regs, Nat.two_mul]
      rfl) (Nat.two_mul_lt_two_pow hw₂)
  exact ⟨_, h1.seq h2, rfl, by simp⟩

/-- Recover the logical register index and limb offset encoded by `multiLimb r d i k`. -/
theorem multiLimb_div_mod (r d : ℕ) (i : Fin r) (k : Fin d) :
    (multiLimb r d i k).val / d = i.val ∧ (multiLimb r d i k).val % d = k.val := by
  have hd : 0 < d := Nat.zero_lt_of_lt k.isLt
  dsimp only [multiLimb]
  rw [Nat.mul_comm i.val d, Nat.mul_add_div hd, Nat.mul_add_mod,
    Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt, Nat.add_zero]
  exact ⟨rfl, rfl⟩

/-- Canonical multi-limb register value at index `q` encoding `srcRegs` (`d` radix-`w₂` digits per
register), target base `base` at `r * d`, logical width `w₁` at `r * d + 1`, and `0` elsewhere. -/
@[expose] def multiEncodeRegs (r d base w₁ w₂ : ℕ) (srcRegs : Fin r → ℕ) (q : ℕ) : ℕ :=
  if h : q < r * d then
    (srcRegs ⟨q / d, Nat.div_lt_of_lt_mul (Nat.mul_comm r d ▸ h)⟩ /
      radix w₂ ^ (q % d)) % radix w₂
  else if q = r * d then base
  else if q = r * d + 1 then w₁
  else 0

/-- Every entry of `multiEncodeRegs` fits in `w₂` bits once `base` and `w₁` do. -/
theorem multiEncodeRegs_fits {r d base w₁ w₂ : ℕ} (hbase : Fits w₂ base)
    (hw₁ : Fits w₂ w₁) (srcRegs : Fin r → ℕ) (q : ℕ) :
    Fits w₂ (multiEncodeRegs r d base w₁ w₂ srcRegs q) := by
  have hrad : 0 < radix w₂ := Nat.two_pow_pos _
  dsimp only [multiEncodeRegs]
  split_ifs
  · exact lt_of_lt_of_le (Nat.mod_lt _ hrad)
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w₂ 2))
  · exact hbase
  · exact hw₁
  · exact fits_zero w₂

/-- Any `w₂`-bounded `Data (multiRegs r d)` matching `multiEncodeRegs` below `r * d + 2` and
carrying a valid `PackedMem` image satisfies `MultiRel`. -/
theorem multiEncodeRegs_multiRel {r d base S w₁ w₂ : ℕ}
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) {src : Data r} {tgt : Data (multiRegs r d)}
    (htb : tgt.Bounded w₂) (hsrc : ∀ i, Fits w₁ (src.regs i))
    (hregs : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 →
      tgt.regs j = multiEncodeRegs r d base w₁ w₂ src.regs j.val)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem) :
    MultiRel r d base S w₁ w₂ src tgt := by
  have hrad : 0 < radix w₂ := Nat.two_pow_pos _
  have hdig (i : Fin r) (k : Fin d) :
      tgt.regs (multiLimb r d i k) = (src.regs i / radix w₂ ^ k.val) % radix w₂ := by
    have hlt := multiLimb_lt r d i k
    have ⟨hdiv, hmod⟩ := multiLimb_div_mod r d i k
    rw [hregs _ (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))]
    simp [multiEncodeRegs, hlt, hdiv, hmod]
  refine ⟨htb, hsrc,
    by simpa [multiBaseReg, multiEncodeRegs] using hregs (multiBaseReg r d) (by simp),
    by simpa [multiWidthReg, multiEncodeRegs] using hregs (multiWidthReg r d) (by simp),
    fun i j hj => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      simpa only [hdig i k] using Nat.mod_lt _ hrad,
    fun i => by
      obtain ⟨cs, hcs, hval⟩ := Nat.exists_ofDigits_ofFn (lt_of_lt_of_le (hsrc i) hcap)
      simp only [value, multiLimbList, List.map_ofFn, Function.comp_def, hdig]
      simpa only [funext fun k => hval ▸ Nat.ofDigits_ofFn_div_mod cs hcs k] using hval,
    hpack⟩

end Cslib.WordRAM.WordSize
