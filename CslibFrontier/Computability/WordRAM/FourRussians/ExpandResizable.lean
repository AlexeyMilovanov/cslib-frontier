/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized

/-!
# Resizable Macro-Expansion and Demonic-Growth Relocation

Lifts the memory-insertion and macro-expansion machinery of
`CslibFrontier/Computability/WordRAM/FourRussians/Expand.lean` to the Resizable Word RAM (`RData`,
`RCode`, `RDemonicExec`, and `ExecRCodeDist`), providing `DemonicGrow` lifting across `memInsert`,
basis-polymorphic `RCode` expansion (`expandRCodeWithGrow`, `expandRCode`), static code predicates
(`RCode.AllOps`, `RCode.IsShrinkFree`), and dilated demonic and distributional simulation theorems.

## Main definitions

* `Cslib.WordRAM.FourRussians.expandRCodeWithGrow`,
  `Cslib.WordRAM.FourRussians.expandRCode`: basis-polymorphic macro-expansion on `RCode`.
* `Cslib.WordRAM.FourRussians.RCode.AllOps`,
  `Cslib.WordRAM.FourRussians.RCode.IsShrinkFree`: static operation and shrink-freedom predicates on
  `RCode`.

## Main results

* `Cslib.WordRAM.FourRussians.demonicGrow_memInsert`: lifts single-word `DemonicGrow` across
  `memInsert` above the inserted region.
* `Cslib.WordRAM.FourRussians.expandRCodeWithGrow_not_readsWidth`: width-blindness preservation
  under `expandRCodeWithGrow`.
* `Cslib.WordRAM.FourRussians.expandRCodeWithGrow_demonicExec_if`,
  `Cslib.WordRAM.FourRussians.expandRCode_loop_geometric`,
  `Cslib.WordRAM.FourRussians.expandRCodeWithGrow_execRCodeDist_if`: dilated semantic lifting
  across demonic and distributional Resizable Word-RAM executions.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open Cslib.Probability
open scoped ENNReal

/-! ## §1. Demonic-Growth Relocation -/

theorem demonicGrow_memInsert {w base len fr : ℕ} {tabMem mem mem'' : ℕ → ℕ} (hbase : base ≤ fr)
    (h : DemonicGrow w (shiftAddr base len fr) 1 (memInsert base len tabMem mem) mem'') :
    ∃ mem', DemonicGrow w fr 1 mem mem' ∧ memInsert base len tabMem mem' = mem'' := by
  rw [shiftAddr_ge hbase] at h
  let mem' : ℕ → ℕ := fun a => if a < fr then mem a else if a = fr then mem'' (fr + len) else 0
  refine ⟨mem', ⟨fun a ha => by simp [mem', ha], fun a hlo hhi => ?_, fun a ha => ?_⟩, ?_⟩
  · have haf : a = fr := by omega
    rw [haf]
    simpa [mem', haf] using h.2.1 (fr + len) le_rfl (by omega)
  · simp [mem', show ¬a < fr by omega, show a ≠ fr by omega]
  · ext a
    by_cases ha1 : a < base
    · simpa [memInsert, ha1, mem', show a < fr by omega] using (h.1 a (by omega)).symm
    · by_cases ha2 : a < base + len
      · simpa [memInsert, ha1, ha2] using (h.1 a (by omega)).symm
      · by_cases ha3 : a < fr + len
        · simpa [memInsert, ha1, ha2, mem', show a - len < fr by omega] using (h.1 a ha3).symm
        · by_cases ha4 : a = fr + len
          · subst ha4
            simp [memInsert, ha1, ha2, mem']
          · simp [memInsert, ha1, ha2, mem', show ¬a - len < fr by omega,
              show a - len ≠ fr by omega, h.2.2 a (by omega)]

/-! ## §2. Generic Resizable Macro-Expansion (`expandRCodeWithGrow` / `expandRCode`) -/

/-- General resizable code expansion replacing `.op o` by `compileOp o` and `.grow dst` by
`compileGrow dst`, and renaming conditions and `rand` registers along `liftReg`. -/
@[expose] def expandRCodeWithGrow {B B' : Basis} {r r' : ℕ}
    (compileOp : Op B r → RCode B' r') (compileGrow : Fin r → RCode B' r')
    (liftReg : Fin r → Fin r') : RCode B r → RCode B' r'
  | .skip => .skip
  | .op o => compileOp o
  | .grow dst => compileGrow dst
  | .shrink => .shrink
  | .rand dst src => .rand (liftReg dst) (liftReg src)
  | .seq c₁ c₂ =>
    .seq (expandRCodeWithGrow compileOp compileGrow liftReg c₁)
      (expandRCodeWithGrow compileOp compileGrow liftReg c₂)
  | .branch t pos neg =>
    .branch (t.rename liftReg) (expandRCodeWithGrow compileOp compileGrow liftReg pos)
      (expandRCodeWithGrow compileOp compileGrow liftReg neg)
  | .loop t body =>
    .loop (t.rename liftReg) (expandRCodeWithGrow compileOp compileGrow liftReg body)
  | .loopUntil t body =>
    .loopUntil (t.rename liftReg) (expandRCodeWithGrow compileOp compileGrow liftReg body)

/-- Resizable counterpart to `expandCode`: replace `.op o` by `compileOp o` and rename
conditions, `rand`, and `grow` registers along `liftReg`. -/
abbrev expandRCode {B B' : Basis} {r r' : ℕ}
    (compileOp : Op B r → RCode B' r') (liftReg : Fin r → Fin r') : RCode B r → RCode B' r' :=
  expandRCodeWithGrow compileOp (fun dst => .grow (liftReg dst)) liftReg

/-- Predicate requiring every operation node inside `c` to satisfy `P`. -/
@[expose] def RCode.AllOps {B : Basis} {r : ℕ} (P : Op B r → Prop) : RCode B r → Prop
  | .skip | .grow _ | .shrink | .rand _ _ => True
  | .op o => P o
  | .seq c₁ c₂ | .branch _ c₁ c₂ => RCode.AllOps P c₁ ∧ RCode.AllOps P c₂
  | .loop _ body | .loopUntil _ body => RCode.AllOps P body

/-- Every `RCode` satisfies the trivial all-true `RCode.AllOps` predicate. -/
theorem RCode.allOps_true {B : Basis} {r : ℕ} (c : RCode B r) :
    RCode.AllOps (fun _ => True) c := by induction c <;> simp_all [RCode.AllOps]

/-- `expandRCodeWithGrow` preserves width-blindness (`¬ReadsWidth`) when `compileOp` and
`compileGrow` do. -/
theorem expandRCodeWithGrow_not_readsWidth {B B' : Basis} {r r' : ℕ}
    {compileOp : Op B r → RCode B' r'} {compileGrow : Fin r → RCode B' r'}
    {liftReg : Fin r → Fin r'} {c : RCode B r}
    (hOp : ∀ o, ¬o.ReadsWidth → ¬(compileOp o).ReadsWidth)
    (hGrow : ∀ dst, ¬(compileGrow dst).ReadsWidth) (hc : ¬c.ReadsWidth) :
    ¬(expandRCodeWithGrow compileOp compileGrow liftReg c).ReadsWidth := by
  induction c <;> simp_all [expandRCodeWithGrow, RCode.ReadsWidth]

/-- Predicate stating that `c` contains no `RCode.shrink` nodes. -/
@[expose] def RCode.IsShrinkFree {B : Basis} {r : ℕ} : RCode B r → Prop
  | .skip | .op _ | .grow _ | .rand _ _ => True
  | .shrink => False
  | .seq c₁ c₂ | .branch _ c₁ c₂ => RCode.IsShrinkFree c₁ ∧ RCode.IsShrinkFree c₂
  | .loop _ body | .loopUntil _ body => RCode.IsShrinkFree body

private theorem rreg_of_set_eq {r r' : ℕ} {liftReg : Fin r → Fin r'} {embR : RData r → RData r'}
    (hset : ∀ x (i : Fin r) v, embR (x.set i v) = (embR x).set (liftReg i) v)
    (x : RData r) (i : Fin r) : (embR x).regs (liftReg i) = x.regs i := by
  have h := congrArg (fun z => z.regs (liftReg i)) (hset x i (x.regs i))
  have hself : x.set i (x.regs i) = x := RData.ext (Function.update_eq_self i x.regs) rfl rfl
  simpa [hself] using h

private theorem rcond_of_reg_eq {r r' : ℕ} {liftReg : Fin r → Fin r'}
    {embR : RData r → RData r'} (hreg : ∀ x (i : Fin r), (embR x).regs (liftReg i) = x.regs i)
    (t : Cond r) (x : RData r) : (t.rename liftReg).Holds (embR x).toData ↔ t.Holds x.toData := by
  cases t <;> simp [Cond.rename, Cond.Holds, hreg]

theorem expandRCodeWithGrow_demonicExec_if {B B' : Basis} {r r' w L_peak L_peak' K : ℕ}
    {compileOp : Op B r → RCode B' r'} {compileGrow : Fin r → RCode B' r'}
    {liftReg : Fin r → Fin r'} (embR : RData r → RData r') (Inv : RData r → Prop)
    (OpOk : Op B r → Prop) (AllowShrink : Prop) (hK : 1 ≤ K)
    (hfr : ∀ x, x.frontier ≤ L_peak → (embR x).frontier ≤ L_peak')
    (hcond : ∀ (t : Cond r) x, (t.rename liftReg).Holds (embR x).toData ↔ t.Holds x.toData)
    (hOp : ∀ o x y, OpOk o → x.frontier ≤ L_peak → Inv x → evalResizable w o x = some y →
      Inv y ∧ RDemonicExec w L_peak' (compileOp o) (embR x) K (· = embR y))
    (hGrow : ∀ dst x, x.frontier + 1 ≤ L_peak → Fits w (x.frontier + 1) → Inv x →
      RDemonicExec w L_peak' (compileGrow dst) (embR x) K fun y' => ∃ mem₀,
        DemonicGrow w x.frontier 1 x.mem mem₀ ∧
        y' = embR ⟨Function.update x.regs dst x.frontier, mem₀, x.frontier + 1⟩ ∧
        Inv ⟨Function.update x.regs dst x.frontier, mem₀, x.frontier + 1⟩)
    (hShrink : AllowShrink → ∀ x, x.frontier ≤ L_peak → 1 ≤ x.frontier → Inv x →
      1 ≤ (embR x).frontier ∧ ⟨(embR x).regs, clear (embR x).mem ((embR x).frontier - 1) 1,
        (embR x).frontier - 1⟩ = embR ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩ ∧
      Inv ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩)
    {c : RCode B r} (hCode : RCode.AllOps OpOk c)
    (hShrinkOk : AllowShrink ∨ RCode.IsShrinkFree c) {x : RData r} {T : ℕ} {P : RData r → Prop}
    (h : RDemonicExec w L_peak c x T P) (hinv : Inv x) : RDemonicExec w L_peak'
      (expandRCodeWithGrow compileOp compileGrow liftReg c) (embR x) (K * T)
      (fun y' => ∃ y, y' = embR y ∧ P y ∧ Inv y) := by
  induction h with
  | skip hf hp => exact .skip (hfr _ hf) ⟨_, rfl, hp, hinv⟩
  | op hf ho hp =>
    obtain ⟨hy, hrun⟩ := hOp _ _ _ hCode hf hinv ho
    exact hrun.mono (by simp) fun _ heq => heq ▸ ⟨_, rfl, hp, hy⟩
  | @grow dst xg _ hf hfit hp =>
    exact (hGrow dst xg hf hfit hinv).mono (by simp) fun _ ⟨mem₀, hm₀, heq, hy⟩ =>
      heq ▸ ⟨_, rfl, hp mem₀ hm₀, hy⟩
  | shrink hf h1 hp =>
    obtain ⟨h1', heq, hy⟩ := hShrink (hShrinkOk.resolve_right id) _ hf h1 hinv
    exact .mono (.shrink (hfr _ hf) h1' (heq ▸ ⟨_, rfl, hp, hy⟩)) (by simpa using hK) fun _ => id
  | seq _ _ ih₁ ih₂ =>
    exact ((ih₁ hCode.1 (hShrinkOk.imp id And.left) hinv).seq fun _ ⟨y, hy_eq, hq, hy⟩ =>
      hy_eq ▸ ih₂ y hq hCode.2 (hShrinkOk.imp id And.right) hy).mono (Nat.mul_add K _ _).ge
      fun _ => id
  | branch_pos hc _ ih =>
    exact .mono (.branch_pos ((hcond _ _).mpr hc) (ih hCode.1 (hShrinkOk.imp id And.left) hinv))
      (by nlinarith) fun _ => id
  | branch_neg hc _ ih =>
    exact .mono (.branch_neg (mt (hcond _ _).mp hc)
      (ih hCode.2 (hShrinkOk.imp id And.right) hinv)) (by nlinarith) fun _ => id
  | loop_exit hf hc hp =>
    exact .mono (.loop_exit (hfr _ hf) (mt (hcond _ _).mp hc) ⟨_, rfl, hp, hinv⟩)
      (by nlinarith) fun _ => id
  | loop_iter hc _ _ ihb ihl =>
    exact .mono (.loop_iter ((hcond _ _).mpr hc) (ihb hCode hShrinkOk hinv)
      fun _ ⟨y, hy_eq, hq, hy⟩ => hy_eq ▸ ihl y hq hCode hShrinkOk hy) (by nlinarith) fun _ => id
  | loopUntil_exit hf hc hp =>
    exact .mono (.loopUntil_exit (hfr _ hf) ((hcond _ _).mpr hc) ⟨_, rfl, hp, hinv⟩)
      (by nlinarith) fun _ => id
  | loopUntil_iter hc _ _ ihb ihl =>
    exact .mono (.loopUntil_iter (mt (hcond _ _).mp hc) (ihb hCode hShrinkOk hinv)
      fun _ ⟨y, hy_eq, hq, hy⟩ => hy_eq ▸ ihl y hq hCode hShrinkOk hy) (by nlinarith) fun _ => id
  | mono _ hT hPQ ih =>
    exact .mono (ih hCode hShrinkOk hinv) (Nat.mul_le_mul_left K hT) fun _ ⟨y, heq, hp, hy⟩ =>
      ⟨y, heq, hPQ y hp, hy⟩

/-- Lift a geometric-exit resizable loop through an injective state embedding `embR`. -/
theorem expandRCode_loop_geometric {B' : Basis} {r r' w L_peak L_peak' K : ℕ}
    {cond : Cond r} {body' : RCode B' r'} {liftReg : Fin r → Fin r'}
    (embR : RData r → RData r') (embR_inj : Function.Injective embR) (Inv : RData r → Prop)
    (hK : 1 ≤ K) (hfr : ∀ z, z.frontier ≤ L_peak → (embR z).frontier ≤ L_peak')
    (hcond : ∀ (t : Cond r) z, (t.rename liftReg).Holds (embR z).toData ↔ t.Holds z.toData)
    {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {x : RData r} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (ih_body : ∀ z, I z → cond.Holds z.toData → Inv z → ExecRCodeDist w body' (embR z)
      ((μ_body z).map embR) ((K : ℝ≥0∞) * T_body z) L_peak' ∧ ∀ y ∈ (μ_body z).support, Inv y)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData})
    (hQ_fr : ∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak)
    (hx : PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x) (hinv_x : Inv x) : ExecRCodeDist w
      (.loop (cond.rename liftReg) body') (embR x)
      ((PMF.loopExit (fun u => cond.Holds u.toData) μ_body x).map embR)
      ((K : ℝ≥0∞) * ((B_body + 2) / p_exit + 2)) L_peak' ∧
      ∀ y ∈ (PMF.loopExit (fun u => cond.Holds u.toData) μ_body x).support, Inv y :=
  (ExecRCodeDist.loop_geometric_map embR Inv I Q embR_inj.injOn
    (fun z _ => hcond cond z) hp_pos hp_top
    (fun z hI hc hi => (ih_body z hI hc hi).1)
    (fun z hI hc _ => mul_le_mul_of_nonneg_left (hB z hI hc) zero_le)
    (fun z hI hc _ => hinv z hI hc)
    (fun z hI hc hi => (ih_body z hI hc hi).2)
    (fun z hI hc _ => hp_exit z hI hc)
    (fun z hc hQ _ => hfr z (hQ_fr z hc hQ)) hx hinv_x).imp_left
    (·.mono (mul_geom_bound_le hK B_body p_exit))

theorem expandRCodeWithGrow_execRCodeDist_if {B B' : Basis} {r r' w L_peak L_peak' K : ℕ}
    {compileOp : Op B r → RCode B' r'} {compileGrow : Fin r → RCode B' r'}
    {liftReg : Fin r → Fin r'} (embR : RData r → RData r') (embR_inj : Function.Injective embR)
    (Inv : RData r → Prop) (OpOk : Op B r → Prop) (AllowShrink : Prop) (hK : 1 ≤ K)
    (hfr : ∀ z, z.frontier ≤ L_peak → (embR z).frontier ≤ L_peak')
    (hset : ∀ z (i : Fin r) v, embR (z.set i v) = (embR z).set (liftReg i) v)
    (hInv_set : ∀ z (dst src : Fin r) v, Inv z → v ≤ z.regs src → Inv (z.set dst v))
    (hOp : ∀ o z y, OpOk o → z.frontier ≤ L_peak → Inv z → evalResizable w o z = some y →
      Inv y ∧ RDemonicExec w L_peak' (compileOp o) (embR z) K (· = embR y))
    (hGrow : ∀ dst z, z.frontier + 1 ≤ L_peak → Fits w (z.frontier + 1) → Inv z →
      RDemonicExec w L_peak' (compileGrow dst) (embR z) K fun y' => ∃ mem₀,
        DemonicGrow w z.frontier 1 z.mem mem₀ ∧
        y' = embR ⟨Function.update z.regs dst z.frontier, mem₀, z.frontier + 1⟩ ∧
        Inv ⟨Function.update z.regs dst z.frontier, mem₀, z.frontier + 1⟩)
    (hShrink : AllowShrink → ∀ z, z.frontier ≤ L_peak → 1 ≤ z.frontier → Inv z →
      1 ≤ (embR z).frontier ∧ ⟨(embR z).regs, clear (embR z).mem ((embR z).frontier - 1) 1,
        (embR z).frontier - 1⟩ = embR ⟨z.regs, clear z.mem (z.frontier - 1) 1, z.frontier - 1⟩ ∧
      Inv ⟨z.regs, clear z.mem (z.frontier - 1) 1, z.frontier - 1⟩)
    {c : RCode B r} (hCode : RCode.AllOps OpOk c)
    (hShrinkOk : AllowShrink ∨ RCode.IsShrinkFree c) {x : RData r} {μ : PMF (RData r)}
    {T : ℝ≥0∞} (h : ExecRCodeDist w c x μ T L_peak) (hinv : Inv x) : ExecRCodeDist w
      (expandRCodeWithGrow compileOp compileGrow liftReg c) (embR x) (μ.map embR)
      ((K : ℝ≥0∞) * T) L_peak' ∧ ∀ y ∈ μ.support, Inv y := by
  have hreg := rreg_of_set_eq hset
  have hcond := rcond_of_reg_eq hreg
  suffices gen : ∀ {L_p} (hL_bound : L_p ≤ L_peak) {x μ T},
      ExecRCodeDist w c x μ T L_p → Inv x → ExecRCodeDist w
        (expandRCodeWithGrow compileOp compileGrow liftReg c) (embR x) (μ.map embR)
        ((K : ℝ≥0∞) * T) L_peak' ∧ ∀ y ∈ μ.support, Inv y from gen le_rfl h hinv
  intro L_p hL_bound x₀ μ₀ T₀ h₀ hinv₀
  clear h hinv
  induction h₀ with
  | @of_demonicExec L_p n c₀ x₀ y₀ hd =>
    have hd' := expandRCodeWithGrow_demonicExec_if embR Inv OpOk AllowShrink hK hfr hcond
      hOp hGrow hShrink hCode hShrinkOk (hd.mono_peak hL_bound) hinv₀
    obtain ⟨_, ⟨z, _, hz_eq, hinvz⟩, _⟩ := hd'.exists_post_frontier_le
    refine ⟨(ExecRCodeDist.of_demonicExec (hd'.mono le_rfl fun _ ⟨_, hy1, hy2, _⟩ =>
      hy1.trans (congrArg embR hy2))).congr_dist (by simp [PMF.pure_map]) (by simp),
      fun u hu => (Set.mem_singleton_iff.mp (PMF.support_pure y₀ ▸ hu)) ▸ hz_eq ▸ hinvz⟩
  | @rand L_p dst src x₀ hf hfit =>
    refine ⟨(ExecRCodeDist.rand (hfr x₀ (hf.trans hL_bound)) (hreg x₀ src ▸ hfit)).congr_dist ?_
        (by simpa only [mul_one] using (Nat.one_le_cast (α := ℝ≥0∞)).mpr hK), fun y hy => ?_⟩
    · simpa only [PMF.map_comp, Function.comp_def, hset] using congrArg
        (fun n => PMF.map (fun k : Fin (n + 1) => (embR x₀).set (liftReg dst) k.val)
          (ProbComp.unifFin n).eval) (hreg x₀ src)
    · rcases (PMF.mem_support_map_iff _ _ _).1 hy with ⟨k, _, rfl⟩
      exact hInv_set x₀ dst src k.val hinv₀ (Nat.lt_succ_iff.mp k.isLt)
  | mono _ hT ih =>
    exact (ih hCode hShrinkOk hL_bound hinv₀).imp
      (fun hc => hc.mono (mul_le_mul_of_nonneg_left hT (by positivity))) id
  | mono_peak hL _ ih => exact ih hCode hShrinkOk (hL.trans hL_bound) hinv₀
  | @seq L_p c₁ c₂ x₀ μ₁ μ₂ T₁ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode.1 (hShrinkOk.imp id And.left) hL_bound hinv₀
    exact bind_dist_step (G := fun z' μ' T' => ExecRCodeDist w (expandRCodeWithGrow compileOp
        compileGrow liftReg c₂) z' μ' T' L_peak') embR embR_inj Inv K le_rfl
      (fun h1 h2 hc => ExecRCodeDist.congr_dist hc h1 h2) (fun _ _ hb => ExecRCodeDist.seq hc₁ hb)
      hInv₁ fun y hy => ih₂ y hy hCode.2 (hShrinkOk.imp id And.right) hL_bound
  | branch_pos hc _ ih =>
    obtain ⟨hc', hi'⟩ := ih hCode.1 (hShrinkOk.imp id And.left) hL_bound hinv₀
    exact ⟨(ExecRCodeDist.branch_pos ((hcond _ _).mpr hc) hc').mono
      (by simpa [mul_add] using add_le_add le_rfl (Nat.one_le_cast.mpr hK : (1 : ℝ≥0∞) ≤ K)), hi'⟩
  | branch_neg hc _ ih =>
    obtain ⟨hc', hi'⟩ := ih hCode.2 (hShrinkOk.imp id And.right) hL_bound hinv₀
    exact ⟨(ExecRCodeDist.branch_neg (mt (hcond _ _).mp hc) hc').mono (mul_add_two_le hK _), hi'⟩
  | @loop_iter L_p cond body x₀ μ₁ μ₂ T₁ T₂ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode hShrinkOk hL_bound hinv₀
    exact bind_dist_step (G := fun z' μ' T' => ExecRCodeDist w (expandRCodeWithGrow compileOp
        compileGrow liftReg (.loop cond body)) z' μ' T' L_peak') embR embR_inj Inv K
      (mul_add_two_le hK _) (fun h1 h2 hc' => ExecRCodeDist.congr_dist hc' h1 h2)
      (fun _ _ hb => ExecRCodeDist.loop_iter ((hcond _ _).mpr hc) hc₁ hb) hInv₁
      fun y hy => ih₂ y hy hCode hShrinkOk hL_bound
  | @loopUntil_iter L_p cond body x₀ μ₁ μ₂ T₁ T₂ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hCode hShrinkOk hL_bound hinv₀
    exact bind_dist_step (G := fun z' μ' T' => ExecRCodeDist w (expandRCodeWithGrow compileOp
        compileGrow liftReg (.loopUntil cond body)) z' μ' T' L_peak') embR embR_inj Inv K
      (mul_add_two_le hK _) (fun h1 h2 hc' => ExecRCodeDist.congr_dist hc' h1 h2) (fun _ _ hb =>
        ExecRCodeDist.loopUntil_iter (mt (hcond _ _).mp hc) hc₁ hb)
      hInv₁ fun y hy => ih₂ y hy hCode hShrinkOk hL_bound
  | @loop_geometric L_p _ _ _ _ _ _ _ _ _ hp_pos hp_top _ hB hinv_loop hp_exit hQ_fr hx ih_b =>
    exact expandRCode_loop_geometric embR embR_inj Inv hK (fun z hz => hfr z (hz.trans hL_bound))
      hcond hp_pos hp_top (fun z hI hc => ih_b z hI hc hCode hShrinkOk hL_bound) hB hinv_loop
      hp_exit hQ_fr hx hinv₀

end Cslib.WordRAM.FourRussians
