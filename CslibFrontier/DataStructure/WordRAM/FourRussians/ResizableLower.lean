/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.ExpandResizable
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.Resizable.Rename
public import CslibFrontier.DataStructure.WordRAM.FourRussians.Common
/-!
# Unshifted Resizable Four-Russians Lowering

Provides the mid-operation confinement predicates (`RDemonicExecAbove`, `ExecRCodeDistAbove`),
the unshifted embedding `embedRData` (whose projection is `RData.comap (Fin.castAdd _)`), the
unshifted compiler `compileMixedRCode`, its width-blindness lemma, and unshifted deterministic and
distributional simulation theorems on the Resizable Word RAM. Zero-base relocation,
table-initialization prefix assembly, and subroutine-level packaging live in downstream modules
alongside their behavioral theorems.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.capMixedR`: cap-tagging wrapper on resizable
  `MixedOpFamily` programs.
* `Cslib.DataStructure.WordRAM.FourRussians.opWritesAbove`,
  `Cslib.DataStructure.WordRAM.FourRussians.RDemonicExecAbove`,
  `Cslib.DataStructure.WordRAM.FourRussians.ExecRCodeDistAbove`: deterministic and distributional
  execution predicates confining stores and shrinks above a base address.
* `Cslib.DataStructure.WordRAM.FourRussians.embedRData`: unshifted resizable data embedding; the
  matching forgetful map is `Cslib.WordRAM.Resizable.RData.comap (Fin.castAdd nAux)`.
* `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCode`: unshifted lowered resizable program
  compiler.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCode_not_readsWidth`: width-blindness
  preservation for `compileMixedRCode`.
* `Cslib.DataStructure.WordRAM.FourRussians.rdemonicExecAbove_mem_agree`,
  `Cslib.DataStructure.WordRAM.FourRussians.ExecRCodeDistAbove.mem_agree`: memory preservation
  strictly below `base'` under `RDemonicExecAbove` and `ExecRCodeDistAbove`.
* `Cslib.DataStructure.WordRAM.FourRussians.subRStep_alu_inr`,
  `Cslib.DataStructure.WordRAM.FourRussians.alu_inl_eval_embed`: single-step ALU simulation lemmas.
* `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCode_demonicExecAbove`,
  `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCode_execRCodeDistAbove`: deterministic
  and distributional lowering from confined execution to standard `RDemonicExec` / `ExecRCodeDist`.

## Implementation notes

* `RDemonicExecAbove.mixed_bin_eq`, `RDemonicExecAbove.mixed_width`, and
  `RDemonicExecAbove.grow_store` expose shared confined standard-ALU and grow-plus-store stepping
  helpers for downstream mixed-basis constructions.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open scoped ENNReal

/-! ## §1. Resizable Basis Capping & Mid-Operation Confinement Predicates -/

section CapAndAbove

variable {F : MixedOpFamily} {B : Basis} {r : ℕ}

/-- Tag uncapped `MixedOpFamily` `RCode` over `B` with runtime caps `(Lc, Lf)`. -/
@[expose] def capMixedR (Lc Lf : ℕ) :
    RCode (F.toBasis B none none) r → RCode (F.toBasis B (some Lc) (some Lf)) r
  | .skip => .skip
  | .op o => .op (capMixedOp Lc Lf o)
  | .grow d => .grow d
  | .shrink => .shrink
  | .rand d s => .rand d s
  | .seq c₁ c₂ => .seq (capMixedR Lc Lf c₁) (capMixedR Lc Lf c₂)
  | .branch cond c₁ c₂ => .branch cond (capMixedR Lc Lf c₁) (capMixedR Lc Lf c₂)
  | .loop cond body => .loop cond (capMixedR Lc Lf body)
  | .loopUntil cond body => .loopUntil cond (capMixedR Lc Lf body)

/-- Predicate asserting an operation makes no `.store` below `base'`. -/
@[expose] def opWritesAbove (base' : ℕ) : Op B r → RData r → Prop
  | .store a _, x => base' ≤ x.regs a
  | _, _ => True

/-- Deterministic resizable execution whose every configuration stays `≥ base'`, every `.store`
writes at `≥ base'`, and every `.shrink` satisfies `base' < x.frontier`. -/
inductive RDemonicExecAbove (base' w L_peak : ℕ) :
    RCode B r → RData r → ℕ → (RData r → Prop) → Prop where
  | skip {x : RData r} {P : RData r → Prop} :
      x.frontier ≤ L_peak → base' ≤ x.frontier → P x → RDemonicExecAbove base' w L_peak .skip x 0 P
  | op {o : Op B r} {x y : RData r} {P : RData r → Prop} :
      x.frontier ≤ L_peak → base' ≤ x.frontier → opWritesAbove base' o x →
      evalResizable w o x = some y → P y → RDemonicExecAbove base' w L_peak (.op o) x 1 P
  | grow {dst : Fin r} {x : RData r} {P : RData r → Prop} :
      x.frontier + 1 ≤ L_peak → base' ≤ x.frontier → Fits w (x.frontier + 1) →
      (∀ mem', DemonicGrow w x.frontier 1 x.mem mem' →
        P ⟨Function.update x.regs dst x.frontier, mem', x.frontier + 1⟩) →
      RDemonicExecAbove base' w L_peak (.grow dst) x 1 P
  | shrink {x : RData r} {P : RData r → Prop} :
      x.frontier ≤ L_peak → base' < x.frontier →
      P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩ →
      RDemonicExecAbove base' w L_peak .shrink x 1 P
  | seq {c₁ c₂ : RCode B r} {x : RData r} {T₁ T₂ : ℕ} {Q P : RData r → Prop} :
      RDemonicExecAbove base' w L_peak c₁ x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove base' w L_peak c₂ y T₂ P) →
      RDemonicExecAbove base' w L_peak (.seq c₁ c₂) x (T₁ + T₂) P
  | branch_pos {cond : Cond r} {pos neg : RCode B r} {x : RData r} {T : ℕ} {P : RData r → Prop} :
      cond.Holds x.toData → RDemonicExecAbove base' w L_peak pos x T P →
      RDemonicExecAbove base' w L_peak (.branch cond pos neg) x (T + 1) P
  | branch_neg {cond : Cond r} {pos neg : RCode B r} {x : RData r} {T : ℕ} {P : RData r → Prop} :
      ¬cond.Holds x.toData → RDemonicExecAbove base' w L_peak neg x T P →
      RDemonicExecAbove base' w L_peak (.branch cond pos neg) x (T + 2) P
  | loop_exit {cond : Cond r} {body : RCode B r} {x : RData r} {P : RData r → Prop} :
      x.frontier ≤ L_peak → base' ≤ x.frontier → ¬cond.Holds x.toData → P x →
      RDemonicExecAbove base' w L_peak (.loop cond body) x 2 P
  | loop_iter {cond : Cond r} {body : RCode B r} {x : RData r} {T₁ T₂ : ℕ} {Q P : RData r → Prop} :
      cond.Holds x.toData → RDemonicExecAbove base' w L_peak body x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove base' w L_peak (.loop cond body) y T₂ P) →
      RDemonicExecAbove base' w L_peak (.loop cond body) x (T₁ + 2 + T₂) P
  | loopUntil_exit {cond : Cond r} {body : RCode B r} {x : RData r}
      {P : RData r → Prop} :
      x.frontier ≤ L_peak → base' ≤ x.frontier → cond.Holds x.toData → P x →
      RDemonicExecAbove base' w L_peak (.loopUntil cond body) x 1 P
  | loopUntil_iter {cond : Cond r} {body : RCode B r} {x : RData r} {T₁ T₂ : ℕ}
      {Q P : RData r → Prop} :
      ¬cond.Holds x.toData → RDemonicExecAbove base' w L_peak body x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove base' w L_peak (.loopUntil cond body) y T₂ P) →
      RDemonicExecAbove base' w L_peak (.loopUntil cond body) x (T₁ + 2 + T₂) P
  | mono {c : RCode B r} {x : RData r} {T T' : ℕ} {P Q : RData r → Prop} :
      RDemonicExecAbove base' w L_peak c x T P → T ≤ T' → (∀ y, P y → Q y) →
      RDemonicExecAbove base' w L_peak c x T' Q

/-- Forgetful conversion from `RDemonicExecAbove` to unrestricted `RDemonicExec`. -/
theorem RDemonicExecAbove.toRDemonicExec {base' w L_peak T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExecAbove base' w L_peak c x T P) :
    RDemonicExec w L_peak c x T P := by
  induction h with
  | skip hf _ hp => exact .skip hf hp
  | op hf _ _ ho hp => exact .op hf ho hp
  | grow hf _ hfit hp => exact .grow hf hfit hp
  | shrink hf hlt hp => exact .shrink hf ((Nat.zero_le _).trans_lt hlt) hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hf _ hc hp => exact .loop_exit hf hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hf _ hc hp => exact .loopUntil_exit hf hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

/-- `RDemonicExecAbove base'` preserves all memory cells strictly below `base'`. -/
theorem rdemonicExecAbove_mem_agree {B : Basis} {r base' w L_peak T : ℕ}
    {c : RCode B r} {x y : RData r} (h : RDemonicExecAbove base' w L_peak c x T (· = y)) :
    ∀ addr < base', y.mem addr = x.mem addr := by
  have hs {c : RCode B r} {x : RData r} {T : ℕ} {P : RData r → Prop}
      (h' : RDemonicExecAbove base' w L_peak c x T P) :
      RDemonicExecAbove base' w L_peak c x T (fun z => P z ∧ ∀ a < base', z.mem a = x.mem a) := by
    induction h' with
    | skip hpk hb hp => exact .skip hpk hb ⟨hp, fun _ _ => rfl⟩
    | @op o x z P hpk hb ho he hp =>
      refine .op hpk hb ho he ⟨hp, fun a ha => ?_⟩
      · cases o with
        | const _ _ | load _ _ =>
          simp only [evalResizable, RData.put] at he
          split_ifs at he
          rw [← Option.some.inj he]
          rfl
        | copy _ _ =>
          simp only [evalResizable] at he
          rw [← Option.some.inj he]
          rfl
        | alu _ _ _ =>
          rcases Option.bind_eq_some_iff.mp he with ⟨_, _, hr⟩
          simp only [RData.put] at hr
          split_ifs at hr
          rw [← Option.some.inj hr]
          rfl
        | store a' _ =>
          simp only [evalResizable] at he
          split_ifs at he
          rw [← Option.some.inj he]
          dsimp only [RData.write]
          exact Function.update_of_ne
            (fun (h : a = x.regs a') => Nat.not_lt_of_le (h ▸ ho) ha) _ _
    | grow hpk hb hf hp =>
      exact .grow hpk hb hf fun _ hm => ⟨hp _ hm, fun a ha => hm.1 a (ha.trans_le hb)⟩
    | shrink hpk hb hp =>
      exact .shrink hpk hb ⟨hp, fun a ha => ite_eq_right_iff.mpr fun h => by omega⟩
    | seq _ _ ih₁ ih₂ =>
      exact .seq ih₁ fun _ ⟨hq, hm₁⟩ => (ih₂ _ hq).mono le_rfl fun _ ⟨hp, hm₂⟩ =>
        ⟨hp, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩
    | branch_pos hc _ ih => exact .branch_pos hc ih
    | branch_neg hc _ ih => exact .branch_neg hc ih
    | loop_exit hpk hb hc hp => exact .loop_exit hpk hb hc ⟨hp, fun _ _ => rfl⟩
    | loop_iter hc _ _ ih₁ ih₂ =>
      exact .loop_iter hc ih₁ fun _ ⟨hq, hm₁⟩ => (ih₂ _ hq).mono le_rfl fun _ ⟨hp, hm₂⟩ =>
        ⟨hp, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩
    | loopUntil_exit hpk hb hc hp => exact .loopUntil_exit hpk hb hc ⟨hp, fun _ _ => rfl⟩
    | loopUntil_iter hc _ _ ih₁ ih₂ =>
      exact .loopUntil_iter hc ih₁ fun _ ⟨hq, hm₁⟩ => (ih₂ _ hq).mono le_rfl fun _ ⟨hp, hm₂⟩ =>
        ⟨hp, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩
    | mono _ hT hPQ ih => exact ih.mono hT fun _ ⟨hp, hm⟩ => ⟨hPQ _ hp, hm⟩
  obtain ⟨_, ⟨rfl, hm⟩, _⟩ := (hs h).toRDemonicExec.exists_post_frontier_le
  exact hm

/-- Sequential composition of `RDemonicExecAbove` with a singleton postcondition `(· = y)`. -/
theorem RDemonicExecAbove.seq_eq {base' w L_peak T₁ T₂ : ℕ} {c₁ c₂ : RCode B r}
    {x y : RData r} {P : RData r → Prop} (h₁ : RDemonicExecAbove base' w L_peak c₁ x T₁ (· = y))
    (h₂ : RDemonicExecAbove base' w L_peak c₂ y T₂ P) :
    RDemonicExecAbove base' w L_peak (.seq c₁ c₂) x (T₁ + T₂) P :=
  .seq h₁ fun _ hz => hz ▸ h₂

/-- Single `.const` step in `RDemonicExecAbove`. -/
theorem RDemonicExecAbove.const {base' w L_peak : ℕ} {x : RData r} (d : Fin r) (v : ℕ)
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) (hv : Fits w v) :
    RDemonicExecAbove (B := B) base' w L_peak (.op (.const d v)) x 1 (· = x.set d v) :=
  .op hpk hfr trivial (by simp only [evalResizable, RData.put, hv, ↓reduceIte]) rfl

/-- Single binary ALU step in `RDemonicExecAbove`. -/
theorem RDemonicExecAbove.bin {base' w L_peak : ℕ} {x : RData r} (f : BinOp)
    (d a b : Fin r) (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier)
    (hv : Fits w (f.eval (x.regs a) (x.regs b))) :
    RDemonicExecAbove (B := .standard) base' w L_peak (.op (.alu (.bin f) d ![a, b])) x 1
      (· = x.set d (f.eval (x.regs a) (x.regs b))) :=
  .op hpk hfr trivial (by
    change (some (f.eval (x.regs a) (x.regs b)) >>= RData.put w x d) = _
    simp only [Bind.bind, Option.bind, RData.put, hv, ↓reduceIte]) rfl

/-- Single `.width` step in `RDemonicExecAbove`. -/
theorem RDemonicExecAbove.width {base' w L_peak : ℕ} {x : RData r} (d : Fin r)
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) :
    RDemonicExecAbove (B := .standard) base' w L_peak (.op (.alu .width d Fin.elim0)) x 1
      (· = x.set d w) :=
  .op hpk hfr trivial (by
    change (some w >>= RData.put w x d) = _
    simp only [Bind.bind, Option.bind, RData.put, show Fits w w from Nat.lt_two_pow_self,
      ↓reduceIte]) rfl

/-- Single `.load` step in `RDemonicExecAbove`. -/
theorem RDemonicExecAbove.load {base' w L_peak : ℕ} {x : RData r} (d a : Fin r)
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) (ha : x.regs a < x.frontier) :
    RDemonicExecAbove (B := B) base' w L_peak (.op (.load d a)) x 1
      (· = x.set d (x.mem (x.regs a))) :=
  .op hpk hfr trivial (by simp only [evalResizable, ha, ↓reduceIte]) rfl

/-- Single `.store` step in `RDemonicExecAbove` writing at `base' ≤ x.regs a`. -/
theorem RDemonicExecAbove.store {base' w L_peak : ℕ} {x : RData r} (a s : Fin r)
    (hpk : x.frontier ≤ L_peak) (ha : x.regs a < x.frontier) (hab : base' ≤ x.regs a) :
    RDemonicExecAbove (B := B) base' w L_peak (.op (.store a s)) x 1
      (· = x.write (x.regs a) (x.regs s)) :=
  .op hpk (hab.trans ha.le) hab (by simp only [evalResizable, ha, ↓reduceIte]) rfl

/-- Single standard binary ALU step in `RDemonicExecAbove` over a mixed basis. -/
theorem RDemonicExecAbove.mixed_bin_eq {c f : Option ℕ} {base' w L_peak : ℕ} {x : RData r}
    (op : BinOp) (d a b : Fin r) {res : ℕ} (hres : op.eval (x.regs a) (x.regs b) = res)
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) (hv : Fits w res) :
    RDemonicExecAbove (B := F.toBasis .standard c f) base' w L_peak
      (.op (.alu (.inl (.bin op)) d ![a, b])) x 1 (· = x.set d res) :=
  .op hpk hfr trivial (by
    change (some (op.eval (x.regs a) (x.regs b)) >>= RData.put w x d) = some (x.set d res)
    rw [hres]
    exact RData.put_of_fits hv) rfl

/-- Single `.width` ALU step in `RDemonicExecAbove` over a mixed basis. -/
theorem RDemonicExecAbove.mixed_width {c f : Option ℕ} {base' w L_peak : ℕ} {x : RData r}
    (d : Fin r) (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) :
    RDemonicExecAbove (B := F.toBasis .standard c f) base' w L_peak
      (.op (.alu (.inl .width) d Fin.elim0)) x 1 (· = x.set d w) :=
  .op hpk hfr trivial (RData.put_of_fits Nat.lt_two_pow_self) rfl

/-- Grow frontier by 1 word (`fr → fr + 1`) storing `fr` in `dst` and `x₁.regs valReg` at
memory slot `fr`, followed by `c_rest`. -/
theorem RDemonicExecAbove.grow_store {base' w L_peak fr T_rest : ℕ} (dst valReg : Fin r)
    (hne : valReg ≠ dst) {x₁ : RData r} {c_rest : RCode B r} {P : RData r → Prop}
    (hz : ∀ a, x₁.frontier ≤ a → x₁.mem a = 0) (hfr : x₁.frontier = fr)
    (hlo : base' ≤ fr) (hpk : fr + 1 ≤ L_peak) (hfit : Fits w (fr + 1))
    (h_rest : RDemonicExecAbove base' w L_peak c_rest
      ⟨Function.update x₁.regs dst fr, Function.update x₁.mem fr (x₁.regs valReg), fr + 1⟩
      T_rest P) :
    RDemonicExecAbove (B := B) base' w L_peak (.seq (.grow dst) (.seq (.op (.store dst valReg))
      c_rest)) x₁ (2 + T_rest) P := by
  rw [show 2 + T_rest = 1 + (1 + T_rest) by omega]
  refine .seq (.grow (dst := dst) (hfr ▸ hpk) (hfr ▸ hlo) (hfr ▸ hfit)
    (P := fun z => ∃ mem', DemonicGrow w fr 1 x₁.mem mem' ∧
      z = ⟨Function.update x₁.regs dst fr, mem', fr + 1⟩) fun mem' hg =>
      ⟨mem', hfr ▸ hg, by simp only [hfr]⟩) fun _ ⟨mem', ⟨hg_lo, _, hg_hi⟩, hz'⟩ => ?_
  subst hz'
  have hm : Function.update mem' fr (x₁.regs valReg) =
      Function.update x₁.mem fr (x₁.regs valReg) := by
    ext a
    by_cases ha : a = fr
    · simp only [ha, Function.update_self]
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]
      exact if hlt : a < fr then hg_lo a hlt else (hg_hi a (by omega)).trans (hz a (hfr ▸ by
        omega)).symm
  refine RDemonicExecAbove.seq_eq ((RDemonicExecAbove.store dst valReg
    (x := ⟨Function.update x₁.regs dst fr, mem', fr + 1⟩) hpk (by
      simp only [Function.update_self, Nat.lt_succ_self]) (by
      simp only [Function.update_self, hlo])).mono le_rfl fun z hz' => ?_) h_rest
  simp only [hz', RData.write, Function.update_self, Function.update_of_ne hne, hm]

/-- Compositional distributional execution confining `.store` writes and `.shrink` above `base'`. -/
inductive ExecRCodeDistAbove (base' w : ℕ) :
    RCode B r → RData r → PMF (RData r) → ℝ≥0∞ → ℕ → Prop where
  | of_demonicExec {L_peak n : ℕ} {c : RCode B r} {x y : RData r} :
      RDemonicExecAbove base' w L_peak c x n (· = y) →
      ExecRCodeDistAbove base' w c x (PMF.pure y) n L_peak
  | rand {L_peak : ℕ} {dst src : Fin r} {x : RData r} :
      x.frontier ≤ L_peak → base' ≤ x.frontier → Fits w (x.regs src) →
      ExecRCodeDistAbove base' w (.rand dst src) x
        ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 L_peak
  | mono {L_peak : ℕ} {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T T' : ℝ≥0∞} :
      ExecRCodeDistAbove base' w c x μ T L_peak → T ≤ T' →
      ExecRCodeDistAbove base' w c x μ T' L_peak
  | mono_peak {L₁ L₂ : ℕ} {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} :
      L₁ ≤ L₂ → ExecRCodeDistAbove base' w c x μ T L₁ →
      ExecRCodeDistAbove base' w c x μ T L₂
  | seq {L_peak : ℕ} {c₁ c₂ : RCode B r} {x : RData r} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ExecRCodeDistAbove base' w c₁ x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove base' w c₂ y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove base' w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) L_peak
  | branch_pos {L_peak : ℕ} {cond : Cond r} {pos neg : RCode B r} {x : RData r}
      {μ : PMF (RData r)} {T : ℝ≥0∞} :
      cond.Holds x.toData → ExecRCodeDistAbove base' w pos x μ T L_peak →
      ExecRCodeDistAbove base' w (.branch cond pos neg) x μ (T + 1) L_peak
  | branch_neg {L_peak : ℕ} {cond : Cond r} {pos neg : RCode B r} {x : RData r}
      {μ : PMF (RData r)} {T : ℝ≥0∞} :
      ¬cond.Holds x.toData → ExecRCodeDistAbove base' w neg x μ T L_peak →
      ExecRCodeDistAbove base' w (.branch cond pos neg) x μ (T + 2) L_peak
  | loop_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r}
      {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      cond.Holds x.toData →
      ExecRCodeDistAbove base' w body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove base' w (.loop cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove base' w (.loop cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loopUntil_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r}
      {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ¬cond.Holds x.toData →
      ExecRCodeDistAbove base' w body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove base' w (.loopUntil cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove base' w (.loopUntil cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loop_geometric {L_peak : ℕ} {cond : Cond r} {body : RCode B r}
      (I Q : RData r → Prop) {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : RData r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z.toData →
        ExecRCodeDistAbove base' w body z (μ_body z) (T_body z) L_peak) →
      (∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y) →
      (∀ z, I z → cond.Holds z.toData →
        p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData}) →
      (∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak ∧ base' ≤ z.frontier) →
      Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x →
      ExecRCodeDistAbove base' w (.loop cond body) x
        (Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x)
        ((B_body + 2) / p_exit + 2) L_peak

/-- Forgetful conversion from `ExecRCodeDistAbove` to unrestricted `ExecRCodeDist`. -/
theorem ExecRCodeDistAbove.toExecRCodeDist {base' w L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDistAbove base' w c x μ T L_peak) :
    ExecRCodeDist w c x μ T L_peak := by
  induction h with
  | of_demonicExec hd => exact .of_demonicExec hd.toRDemonicExec
  | rand hf _ hfit => exact .rand hf hfit
  | mono _ hT ih => exact ih.mono hT
  | mono_peak hL _ ih => exact ih.mono_peak hL
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | loop_geometric I Q hp_pos hp_top _ hB hinv hp_exit hfr hx ih_body =>
    exact .loop_geometric I Q hp_pos hp_top ih_body hB hinv hp_exit
      (fun z hc hq => (hfr z hc hq).1) hx

/-- `ExecRCodeDistAbove base'` preserves memory at all addresses strictly below `base'` across
every state in `μ.support`. -/
theorem ExecRCodeDistAbove.mem_agree {base' w L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDistAbove base' w c x μ T L_peak) :
    ∀ y ∈ μ.support, ∀ a < base', y.mem a = x.mem a := by
  induction h with
  | of_demonicExec hd =>
    intro y hy a ha
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact rdemonicExecAbove_mem_agree hd a ha
  | rand =>
    intro y hy a _
    simp only [PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  | mono _ _ ih => exact ih
  | mono_peak _ _ ih => exact ih
  | seq _ _ ih₁ ih₂ =>
    intro y hy a ha
    simp only [PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hzm, hyz⟩ := hy
    exact (ih₂ z hzm y hyz a ha).trans (ih₁ z hzm a ha)
  | branch_pos _ _ ih => exact ih
  | branch_neg _ _ ih => exact ih
  | loop_iter _ _ _ ih₁ ih₂ =>
    intro y hy a ha
    simp only [PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hzm, hyz⟩ := hy
    exact (ih₂ z hzm y hyz a ha).trans (ih₁ z hzm a ha)
  | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro y hy a ha
    simp only [PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hzm, hyz⟩ := hy
    exact (ih₂ z hzm y hyz a ha).trans (ih₁ z hzm a ha)
  | @loop_geometric _ _ _ I Q _ _ _ _ x₀ hp_pos _ _ _ hinv hp_exit _ hx ih_body =>
    intro y hy a ha
    obtain ⟨_, K, hK⟩ := Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx hy
    exact Probability.PMF.loopIter_support_of_preserves
      (S := fun z : RData r => ∀ a' < base', z.mem a' = x₀.mem a') hinv
      (fun z hIz hcz hzx u hu a' ha' => (ih_body z hIz hcz u hu a' ha').trans (hzx a' ha'))
      K hx (fun _ _ => rfl) y hK a ha

end CapAndAbove

/-! ## §2. Embeddings & Unshifted `compileMixedRCode` Lowering -/

section Embeddings

/-- Lift `RData r` into `RData (r + nAux)` preserving memory and hardware frontier. -/
@[expose] def embedRData {r nAux : ℕ} (aux : Fin nAux → ℕ) (x : RData r) : RData (r + nAux) where
  regs := Fin.append x.regs aux
  mem := x.mem
  frontier := x.frontier

private theorem embedRData_injective {r nAux : ℕ} (aux : Fin nAux → ℕ) :
    Function.Injective (embedRData (r := r) aux) := fun x y h =>
  have hd := @embedData_injective r nAux aux x.toData y.toData (congrArg RData.toData h)
  RData.ext (congrArg Data.regs hd) (congrArg Data.mem hd)
    (congrArg (RData.frontier (r := r + nAux)) h)

/-- Reconstruct `d = embedRData aux (d.comap (Fin.castAdd nAux))` when auxiliary registers
match `aux`. -/
theorem embedRData_eq_of {r nAux : ℕ} (aux : Fin nAux → ℕ) {d : RData (r + nAux)}
    (h : ∀ j, d.regs (Fin.natAdd r j) = aux j) :
    d = embedRData aux (d.comap (Fin.castAdd nAux)) :=
  RData.ext (congrArg Data.regs (embedData_eq_of aux (d := d.toData) h)) rfl rfl

/-- Projecting an embedded `RData` along `Fin.castAdd` recovers the original `RData`. -/
theorem comap_embedRData {r nAux : ℕ} (aux : Fin nAux → ℕ) (x : RData r) :
    (embedRData aux x).comap (Fin.castAdd nAux) = x :=
  RData.ext (funext fun i => Fin.append_left x.regs aux i) rfl rfl

private theorem embedRData_toData {r nAux : ℕ} (aux : Fin nAux → ℕ) (x : RData r) :
    (embedRData aux x).toData = embedData aux x.toData := rfl

private theorem embedRData_set {r nAux : ℕ} (aux : Fin nAux → ℕ) (x : RData r)
    (i : Fin r) (v : ℕ) :
    embedRData aux (x.set i v) = (embedRData aux x).set (Fin.castAdd nAux i) v :=
  RData.ext (congrArg Data.regs (embedData_set aux x.toData i v)) rfl rfl

/-- Boundedness of `embedRData` under `subAuxRegs` parameters fitting in `w`. -/
theorem subAuxRegs_rBounded {r_ds qTab mScr w tabBase space' Lc Lf : ℕ} {B : BankSpec qTab}
    (hok : (B.bank tabBase w Lc Lf).Ok w) (hLc : Fits w Lc) (hLf : Fits w Lf)
    (hS : Fits w (tabBase + space'))
    {x : RData r_ds} (hx : x.Bounded w) :
    (embedRData (subAuxRegs B mScr tabBase space' w Lc Lf) x).Bounded w :=
  ⟨subAuxRegs_bounded (r_ds := r_ds) (mScr := mScr) hok hLc hLf hS hx.1,
    hx.frontier_fits, fun _ ha => hx.zero_above ha⟩

end Embeddings

section Wrappers

variable {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ}

/-- Compile uncapped `MixedOpFamily` `RCode` directly into unshifted standard `RCode`. -/
@[expose] def compileMixedRCode (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : RCode (F.toBasis .standard none none) r_ds) :
    RCode .standard (r_ds + subAuxCount qTab mScr) :=
  expandRCode (fun o => RCode.ofCode (compileMixedSubOp hm emitOp o)) (Fin.castAdd _) c

end Wrappers

section WidthBlindness

private theorem compileMixedSubOp_alu_not_readsWidth {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} (hm : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {f : (F.toBasis .standard none none).Op} {d : Fin r_ds}
    {args : Fin ((F.toBasis .standard none none).Arity f) → Fin r_ds}
    (hc : ¬(RCode.op (Op.alu f d args)).ReadsWidth) :
    ¬(RCode.ofCode (compileMixedSubOp hm emitOp (.alu f d args))).ReadsWidth := by
  cases f with
  | inl val =>
    exact fun h => hc (by
      change val = StandardOp.width at h
      exact h)
  | inr i =>
    rintro (h | h)
    · exact hnw _ i _ _ _ _ (by simpa only [RCode.readsWidth_ofCode] using h)
    · exact clearRangeCode_not_readsWidth _ _ _ (by simpa only [RCode.readsWidth_ofCode] using h)

/-- Width-blindness preservation for `compileMixedRCode`. -/
theorem compileMixedRCode_not_readsWidth {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ}
    (hm : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : RCode (F.toBasis .standard none none) r_ds} (hc : ¬c.ReadsWidth) :
    ¬(compileMixedRCode hm emitOp c).ReadsWidth :=
  expandRCodeWithGrow_not_readsWidth (fun o ho => by
    cases o with
    | const | copy | load | store => exact id
    | alu _ _ _ => exact compileMixedSubOp_alu_not_readsWidth hm hnw ho) (fun _ => id) hc

end WidthBlindness

section UnshiftedLowering

private theorem compileMixedRCode_cap_eq {F : MixedOpFamily} {r_ds qTab nScr mScr Lc Lf : ℕ}
    (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : RCode (F.toBasis .standard none none) r_ds) :
    expandRCode (fun o => RCode.ofCode
        (compileMixedSubOp (lc := some Lc) (lf := some Lf) hm emitOp o))
        (Fin.castAdd _) (capMixedR Lc Lf c) =
      compileMixedRCode hm emitOp c := by
  induction c with
  | skip | grow _ | shrink | rand _ _ => rfl
  | op o => cases o with | const | copy | load | store => rfl | alu f _ _ => cases f <;> rfl
  | seq _ _ ih₁ ih₂ => exact congrArg₂ RCode.seq ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact congrArg₂ (RCode.branch _) ih₁ ih₂
  | loop _ _ ih => exact congrArg (RCode.loop _) ih
  | loopUntil _ _ ih => exact congrArg (RCode.loopUntil _) ih

/-- Resizable demonic simulation of one `compileMixedSubOp` custom ALU step. -/
theorem subRStep_alu_inr {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w Lc Lf
    tabBase space' L_peak : ℕ} {L : MixedSubLower F qTab nScr K aMax w₀} {mScr : ℕ}
    (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w)
    (i : Fin (F.qCompat + F.qFriendly)) (d : Fin r_ds)
    (args : Fin ((F.toBasis .standard (some Lc) (some Lf)).Arity (.inr i)) → Fin r_ds)
    (x : RData r_ds) (d' : RData (r_ds + subAuxCount qTab mScr)) {v : ℕ}
    (hd'r : d'.regs = Fin.append x.regs (subAuxRegs L.B mScr tabBase space' w Lc Lf))
    (hrep : (L.B.bank tabBase w Lc Lf).Rep d'.mem) (hd'b : d'.toData.Bounded w)
    (hfr_ge : tabBase + L.B.tableWords Lc Lf ≤ d'.frontier) (hpk : d'.frontier ≤ L_peak)
    (hfv : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) (x.regs ∘ args) =
      some v) :
    RDemonicExec w L_peak (RCode.ofCode (compileMixedSubOp (lc := some Lc) (lf := some Lf) hm
      L.emitOp (.alu (.inr i) d args))) d' (max 1 (K + nScr))
      (· = ⟨Fin.append (x.set d v).regs (subAuxRegs L.B mScr tabBase space' w Lc Lf),
        d'.mem, d'.frontier⟩) := by
  let aux := subAuxRegs L.B mScr tabBase space' w Lc Lf
  let x₀ : Data r_ds := ⟨x.regs, d'.mem⟩
  have hd'd : d'.toData = embedData aux x₀ := Data.ext hd'r rfl
  let a0 := args ⟨0, Nat.zero_lt_two⟩
  let a1 := args ⟨1, Nat.one_lt_two⟩
  have harg : ![d'.regs (Fin.castAdd _ a0), d'.regs (Fin.castAdd _ a1)] = x.regs ∘ args := by
    ext j
    fin_cases j
    · exact (congrFun hd'r (Fin.castAdd _ a0)).trans (Fin.append_left _ _ _)
    · exact (congrFun hd'r (Fin.castAdd _ a1)).trans (Fin.append_left _ _ _)
  obtain ⟨y₁, hy₁, hy₁m, hy₁d, hy₁r⟩ := L.hstep (L.B.bank tabBase w Lc Lf)
    (subEnvReg r_ds qTab mScr) i (Fin.castAdd _ a0) (Fin.castAdd _ a1) (Fin.castAdd _ d)
    (subScrReg r_ds qTab mScr hm) d'.toData v rfl rfl hok hrep haw (subScrReg_inj hm)
    (fun j => ⟨subScr_ne_left hm j a0, subScr_ne_left hm j a1, subScr_ne_left hm j d,
      subScr_ne_env hm j⟩)
    hd'b
    (funext fun u => hd'd ▸ embedData_auxRegs_env L.B x₀ u) (harg ▸ hfv)
  obtain ⟨y₂, hy₂, hy₂m, hy₂p, hy₂z⟩ := clearRangeCode_execBounded (B := .standard) (w := w)
    (L := 0) (r_ds + 5 + (4 * qTab + 1)) nScr (by
      dsimp only [subAuxCount]
      omega) y₁
  have heq := subStep_alu_inr_eq hm x₀ d v (hy₁m.trans (congrArg Data.mem hd'd)) hy₁d
    (fun reg h1 h2 => (hy₁r reg h1 h2).trans (congrArg (fun s => s.regs reg) hd'd))
    hy₂m hy₂p hy₂z
  exact (RDemonicExec.of_execBounded hpk hfr_ge
    (heq ▸ hy₁.seq (hy₂.mono_bound (Nat.zero_le _)))).mono
    (Nat.le_max_right 1 _) fun _ h => h.trans (RData.ext rfl rfl rfl)

/-- `evalResizable` on a lifted standard ALU op agrees with `Fin.append`. -/
theorem alu_inl_eval_embed {r nAux w : ℕ} (aux : Fin nAux → ℕ)
    {f : StandardOp} {d : Fin r} {args : Fin (Basis.standard.Arity f) → Fin r}
    {x : RData r} {mem' : ℕ → ℕ} {fr' v : ℕ}
    (hfv : Basis.standard.interp w f (x.regs ∘ args) = some v) (hf : Fits w v) :
    evalResizable (B := .standard) w
        (.alu f (Fin.castAdd nAux d) (Fin.castAdd nAux ∘ args))
        ⟨Fin.append x.regs aux, mem', fr'⟩ =
      some ⟨Fin.append (x.set d v).regs aux, mem', fr'⟩ := by
  change (Basis.standard.interp w f ((Fin.append x.regs aux) ∘ (Fin.castAdd nAux ∘ args)) >>=
    RData.put w ⟨Fin.append x.regs aux, mem', fr'⟩ (Fin.castAdd nAux d)) = some _
  rw [show Fin.append x.regs aux ∘ (Fin.castAdd nAux ∘ args) = x.regs ∘ args from
    funext fun i => Fin.append_left x.regs aux (args i), hfv]
  simp only [Bind.bind, Option.bind, RData.put, hf, ↓reduceIte, Option.some.injEq]
  exact (embedRData_set aux ⟨x.regs, mem', fr'⟩ d v).symm

private theorem subRStep_demonic {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w Lc Lf
    tabBase space' L_peak : ℕ} {L : MixedSubLower F qTab nScr K aMax w₀} {mScr : ℕ}
    (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (tabBase + space'))
    {o : Op (F.toBasis .standard (some Lc) (some Lf)) r_ds} {x y : RData r_ds}
    (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (hfr_ge : tabBase + L.B.tableWords Lc Lf ≤ x.frontier) (hx_pk : x.frontier ≤ L_peak)
    (hwout : opWritesAbove (tabBase + L.B.tableWords Lc Lf) o x)
    (ho : evalResizable w o x = some y) :
    RDemonicExec w L_peak (RCode.ofCode (compileMixedSubOp hm L.emitOp o))
        (embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x) (max 1 (K + nScr))
        (· = embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) y) ∧
      (L.B.bank tabBase w Lc Lf).Rep y.mem ∧ y.Bounded w := by
  let aux := subAuxRegs L.B mScr tabBase space' w Lc Lf
  have hyb := hx.evalResizable ho
  have stepOp {c₀ : Op .standard _} {y' : RData r_ds} (hr' : (L.B.bank tabBase w Lc Lf).Rep y'.mem)
      (hb' : y'.Bounded w) (he : evalResizable (B := .standard) w c₀ (embedRData aux x) =
        some (embedRData aux y')) :
      RDemonicExec w L_peak (.op c₀) (embedRData aux x) (max 1 (K + nScr))
        (· = embedRData aux y') ∧ (L.B.bank tabBase w Lc Lf).Rep y'.mem ∧ y'.Bounded w :=
    ⟨(RDemonicExec.op (y := embedRData aux y') hx_pk he rfl).mono (Nat.le_max_left 1 _)
      fun _ h => h.symm, hr', hb'⟩
  cases o with
  | load d a =>
    rcases Option.ite_none_right_eq_some.mp ho with ⟨ha_lt, ⟨⟩⟩
    exact stepOp hrep hyb (by
      simp only [evalResizable, embedRData, Fin.append_left, ha_lt, ↓reduceIte]
      exact congrArg some (embedRData_set aux x d _).symm)
  | store a s =>
    rcases Option.ite_none_right_eq_some.mp ho with ⟨ha_lt, ⟨⟩⟩
    have hr' : (L.B.bank tabBase w Lc Lf).Rep (x.write (x.regs a) (x.regs s)).mem :=
      bank_rep_preserves_outside hrep fun addr _ ha2 =>
        Function.update_of_ne (Nat.ne_of_lt (ha2.trans_le hwout)) _ _
    exact stepOp hr' hyb (by
      simp only [evalResizable, embedRData, Fin.append_left, ha_lt, ↓reduceIte, RData.write])
  | const d v =>
    rcases Option.ite_none_right_eq_some.mp ho with ⟨hf, ⟨⟩⟩
    exact stepOp hrep hyb (by simp only [evalResizable, RData.put, hf, ↓reduceIte, embedRData_set])
  | copy d s =>
    obtain rfl := Option.some.inj ho
    exact stepOp hrep hyb (by
      rw [evalResizable, show (embedRData aux x).regs (Fin.castAdd _ s) = x.regs s from
        Fin.append_left _ _ _, embedRData_set])
  | alu f d args =>
    obtain ⟨v, hfv, hput⟩ := Option.bind_eq_some_iff.mp ho
    rcases Option.ite_none_right_eq_some.mp hput with ⟨hf, ⟨⟩⟩
    cases f with
    | inl f => exact stepOp hrep hyb (alu_inl_eval_embed aux hfv hf)
    | inr i =>
      exact ⟨subRStep_alu_inr hm haw hok i d args x (embedRData aux x)
        rfl hrep (subAuxRegs_bounded hok hflc hflf hfsp hx.1) hfr_ge hx_pk hfv, hrep, hyb⟩

private theorem compileMixedCapR_demonicExecAbove {F : MixedOpFamily} {qTab nScr K aMax w₀
    r_ds w Lc Lf tabBase space' L_peak : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀)
    {mScr : ℕ} (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (tabBase + space'))
    {c' : RCode (F.toBasis .standard (some Lc) (some Lf)) r_ds} {x : RData r_ds} {T : ℕ}
    {P : RData r_ds → Prop}
    (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (h : RDemonicExecAbove (tabBase + L.B.tableWords Lc Lf) w L_peak c' x T P) :
    RDemonicExec w L_peak (expandRCode (fun o => RCode.ofCode (compileMixedSubOp hm L.emitOp o))
        (Fin.castAdd _) c') (embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x)
        (max 1 (K + nScr) * T) (fun y' => ∃ y,
          y' = embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) y ∧ P y ∧
          (L.B.bank tabBase w Lc Lf).Rep y.mem ∧ y.Bounded w) := by
  let K' := max 1 (K + nScr)
  have hK1 : 1 ≤ K' := le_max_left 1 _
  have h2K : 2 ≤ K' * 2 := by omega
  have hmul {T₁ T₂ : ℕ} : K' * T₁ + 2 + K' * T₂ ≤ K' * (T₁ + 2 + T₂) :=
    (Nat.add_le_add (Nat.add_le_add le_rfl h2K) le_rfl).trans_eq (by rw [Nat.mul_add, Nat.mul_add])
  have hcond (t : Cond r_ds) (z : RData r_ds) : (t.rename (Fin.castAdd _)).Holds
      (embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) z).toData ↔ t.Holds z.toData := by
    simp only [Cond.holds_rename, embedRData_toData, comap_embedData]
  induction h with
  | skip hpk _ hp => exact .skip hpk ⟨_, rfl, hp, hrep, hx⟩
  | op hpk hfr hwout ho hp =>
    obtain ⟨hs, hr, hb⟩ := subRStep_demonic hm haw hok hflc hflf hfsp hrep hx hfr hpk hwout ho
    exact hs.mono (by omega) fun _ h => h ▸ ⟨_, rfl, hp, hr, hb⟩
  | @grow dst x₀ _ hpk hfr hfit hp =>
    exact RDemonicExec.mono (.grow (x := embedRData _ x₀) (dst := Fin.castAdd _ dst) hpk hfit
      fun mem' hgr => ⟨_, (embedRData_set _ ⟨x₀.regs, mem', x₀.frontier + 1⟩ dst
        x₀.frontier).symm, hp mem' hgr, bank_rep_preserves_outside hrep fun a _ ha2 =>
          hgr.1 a (ha2.trans_le hfr), hx.grow hfit hgr⟩) (by omega) fun _ => id
  | @shrink x₀ _ hpk hfr hp =>
    have hr' : (L.B.bank tabBase w Lc Lf).Rep (clear x₀.mem (x₀.frontier - 1) 1) :=
      bank_rep_preserves_outside hrep fun a _ ha2 => by
        dsimp only [clear]
        exact ite_eq_right_iff.mpr (by omega)
    exact RDemonicExec.mono (.shrink hpk ((Nat.zero_le _).trans_lt hfr) ⟨_, rfl, hp, hr',
      hx.shrink ((Nat.zero_le _).trans_lt hfr)⟩) (by omega) fun _ => id
  | seq _ _ ih₁ ih₂ =>
    exact (RDemonicExec.seq (ih₁ hrep hx) fun _ ⟨y, hy, hq, hr, hb⟩ => hy ▸ ih₂ y hq hr hb).mono
      (Nat.mul_add K' _ _).symm.le fun _ => id
  | @branch_pos cond _ _ x₀ _ _ hc _ ih =>
    exact (RDemonicExec.branch_pos ((hcond cond x₀).mpr hc) (ih hrep hx)).mono
      ((Nat.add_le_add_left hK1 _).trans_eq (Nat.mul_succ K' _).symm) fun _ => id
  | @branch_neg cond _ _ x₀ _ _ hc _ ih =>
    exact (RDemonicExec.branch_neg (mt (hcond cond x₀).mp hc) (ih hrep hx)).mono
      ((Nat.add_le_add_left h2K _).trans_eq (Nat.mul_add K' _ 2).symm) fun _ => id
  | @loop_exit cond _ x₀ _ hpk _ hc hp =>
    exact RDemonicExec.mono (.loop_exit hpk (mt (hcond cond x₀).mp hc) ⟨_, rfl, hp, hrep, hx⟩)
      h2K fun _ => id
  | @loop_iter cond _ x₀ _ _ _ _ hc _ _ ih₁ ih₂ =>
    exact (RDemonicExec.loop_iter ((hcond cond x₀).mpr hc) (ih₁ hrep hx)
      fun _ ⟨y, hy, hq, hr, hb⟩ => hy ▸ ih₂ y hq hr hb).mono hmul fun _ => id
  | @loopUntil_exit cond _ x₀ _ hpk _ hc hp =>
    exact RDemonicExec.mono (.loopUntil_exit hpk ((hcond cond x₀).mpr hc) ⟨_, rfl, hp, hrep, hx⟩)
      (by omega) fun _ => id
  | @loopUntil_iter cond _ x₀ _ _ _ _ hc _ _ ih₁ ih₂ =>
    exact (RDemonicExec.loopUntil_iter (mt (hcond cond x₀).mp hc) (ih₁ hrep hx)
      fun _ ⟨y, hy, hq, hr, hb⟩ => hy ▸ ih₂ y hq hr hb).mono hmul fun _ => id
  | mono _ hT hPQ ih =>
    exact (ih hrep hx).mono (Nat.mul_le_mul_left _ hT) fun _ ⟨y, hy, hp, hr, hb⟩ =>
      ⟨y, hy, hPQ y hp, hr, hb⟩

/-- Unshifted compilation lowers `RDemonicExecAbove` to standard `RDemonicExec`. -/
theorem compileMixedRCode_demonicExecAbove {F : MixedOpFamily} {qTab nScr K aMax w₀
    r_ds w Lc Lf tabBase space' L_peak : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀)
    {mScr : ℕ} (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (tabBase + space'))
    {c : RCode (F.toBasis .standard none none) r_ds} {x : RData r_ds} {T : ℕ}
    {P : RData r_ds → Prop}
    (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (h : RDemonicExecAbove (tabBase + L.B.tableWords Lc Lf) w L_peak (capMixedR Lc Lf c) x T P) :
    RDemonicExec w L_peak (compileMixedRCode hm L.emitOp c)
        (embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x) (max 1 (K + nScr) * T)
        (fun y' => ∃ y, y' = embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) y ∧ P y ∧
          (L.B.bank tabBase w Lc Lf).Rep y.mem ∧ y.Bounded w) :=
  compileMixedRCode_cap_eq hm L.emitOp c ▸
    compileMixedCapR_demonicExecAbove L hm haw hok hflc hflf hfsp hrep hx h

/-- Unshifted compilation lowers `ExecRCodeDistAbove` to standard `ExecRCodeDist`, enforcing memory
confinement dynamically at every step via `ExecRCodeDistAbove`. -/
theorem compileMixedRCode_execRCodeDistAbove {F : MixedOpFamily} {qTab nScr K aMax w₀
    r_ds w Lc Lf tabBase space' L_peak : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀)
    {mScr : ℕ} (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (tabBase + space'))
    {c : RCode (F.toBasis .standard none none) r_ds} {x : RData r_ds}
    {μ : PMF (RData r_ds)} {T : ℝ≥0∞}
    (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (h : ExecRCodeDistAbove (tabBase + L.B.tableWords Lc Lf) w (capMixedR Lc Lf c) x μ T L_peak) :
    ExecRCodeDist w (compileMixedRCode hm L.emitOp c)
        (embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x)
        (μ.map (embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf)))
        ((max 1 (K + nScr) : ℕ) * T) L_peak ∧
      ∀ y ∈ μ.support, (L.B.bank tabBase w Lc Lf).Rep y.mem ∧ y.Bounded w := by
  rw [← compileMixedRCode_cap_eq (Lc := Lc) (Lf := Lf) hm L.emitOp c]
  generalize capMixedR Lc Lf c = c' at h ⊢
  let emb : RData r_ds → RData (r_ds + subAuxCount qTab mScr) :=
    embedRData (subAuxRegs L.B mScr tabBase space' w Lc Lf)
  let Inv : RData r_ds → Prop := fun z => (L.B.bank tabBase w Lc Lf).Rep z.mem ∧ z.Bounded w
  let K' := max 1 (K + nScr)
  have hK1 : 1 ≤ K' := le_max_left 1 _
  have hcond (t : Cond r_ds) (z : RData r_ds) : (t.rename (Fin.castAdd _)).Holds (emb z).toData ↔
      t.Holds z.toData := by simp only [Cond.holds_rename, emb, embedRData_toData, comap_embedData]
  let G (c₀ : RCode (F.toBasis .standard (some Lc) (some Lf)) r_ds) L_p x₀ μ₀ T₀ :=
    ExecRCodeDist w (expandRCode (fun o => RCode.ofCode (compileMixedSubOp hm L.emitOp o))
      (Fin.castAdd _) c₀) x₀ μ₀ T₀ L_p
  induction h with
  | @of_demonicExec L_p n c₀ x₀ y₀ hd =>
    have hd' := compileMixedCapR_demonicExecAbove L hm haw hok hflc hflf hfsp hrep hx hd
    obtain ⟨_, ⟨z, _, rfl, hrz, hbz⟩, _⟩ := hd'.exists_post_frontier_le
    exact ⟨(ExecRCodeDist.of_demonicExec (hd'.mono le_rfl fun _ ⟨_, hy1, hy2, _⟩ =>
      hy1.trans (congrArg emb hy2))).congr_dist (PMF.pure_map emb z).symm (Nat.cast_mul K' n).le,
      fun _ hu => (PMF.mem_support_pure_iff _ _).mp hu ▸ ⟨hrz, hbz⟩⟩
  | @rand L_p dst src x₀ hpk _ hfit =>
    have hreg : (emb x₀).regs (Fin.castAdd _ src) = x₀.regs src := Fin.append_left _ _ _
    refine ⟨(ExecRCodeDist.rand (x := emb x₀) (dst := Fin.castAdd _ dst) (src := Fin.castAdd _ src)
        hpk (hreg ▸ hfit)).congr_dist
      (by
        simpa only [emb, PMF.map_comp, Function.comp_def, embedRData_set] using congrArg
          (fun n => PMF.map (fun k : Fin (n + 1) => (emb x₀).set (Fin.castAdd _ dst) k.val)
            (ProbComp.unifFin n).eval) hreg)
      (by exact_mod_cast (show 1 ≤ K' * 1 by omega) : (1 : ℝ≥0∞) ≤ (K' : ℝ≥0∞) * 1),
      fun _ hy => ?_⟩
    rcases (PMF.mem_support_map_iff _ _ _).1 hy with ⟨k, _, rfl⟩
    exact ⟨hrep, hx.set (Fits.of_le (hx.regs_fits src) (Nat.lt_succ_iff.mp k.isLt))⟩
  | mono _ hT ih => exact (ih hrep hx).imp (·.mono (mul_le_mul' le_rfl hT)) id
  | mono_peak hL _ ih => exact (ih hrep hx).imp (·.mono_peak hL) id
  | @seq L_p c₁ c₂ x₀ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hrep hx
    exact bind_dist_step (G := G c₂ L_p) (R := G (.seq c₁ c₂) L_p (emb x₀)) emb
      (embedRData_injective _) Inv K' le_rfl (fun h1 h2 hc => hc.congr_dist h1 h2)
      (fun _ _ hb => .seq hc₁ hb) hInv₁ fun y hy hi => ih₂ y hy hi.1 hi.2
  | @branch_pos L_p cond _ _ x₀ _ _ hc _ ih =>
    exact (ih hrep hx).imp (fun hb => (ExecRCodeDist.branch_pos ((hcond cond x₀).mpr hc) hb).mono
      ((add_le_add le_rfl (Nat.one_le_cast.mpr hK1)).trans_eq (by rw [mul_add, mul_one]))) id
  | branch_neg hc _ ih => exact (ih hrep hx).imp (fun hb =>
      (ExecRCodeDist.branch_neg (mt (hcond _ _).mp hc) hb).mono (mul_add_two_le hK1 _)) id
  | @loop_iter L_p cond body x₀ _ _ _ _ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hrep hx
    exact bind_dist_step (G := G (.loop cond body) L_p) (R := G (.loop cond body) L_p (emb x₀))
      emb (embedRData_injective _) Inv K' (mul_add_two_le hK1 _)
      (fun h1 h2 hc' => hc'.congr_dist h1 h2) (fun _ _ hb => .loop_iter ((hcond _ _).mpr hc)
        hc₁ hb) hInv₁ fun y hy hi => ih₂ y hy hi.1 hi.2
  | @loopUntil_iter L_p cond body x₀ _ _ _ _ hc _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hInv₁⟩ := ih₁ hrep hx
    exact bind_dist_step (G := G (.loopUntil cond body) L_p)
      (R := G (.loopUntil cond body) L_p (emb x₀)) emb (embedRData_injective _) Inv K'
      (mul_add_two_le hK1 _) (fun h1 h2 hc' => hc'.congr_dist h1 h2)
      (fun _ _ hb => .loopUntil_iter (mt (hcond _ _).mp hc) hc₁ hb) hInv₁
      fun y hy hi => ih₂ y hy hi.1 hi.2
  | @loop_geometric _ _ _ I _ _ _ _ _ x₀ hp_pos hp_top _ hB hinv_l hp_exit hQ_fr hx₀ ih_b =>
    exact expandRCode_loop_geometric emb (embedRData_injective _) Inv hK1 (fun _ h => h) hcond
      hp_pos hp_top (fun z hI hc ⟨hrz, hbz⟩ => ih_b z hI hc hrz hbz) hB hinv_l hp_exit
      (fun z hc hq => (hQ_fr z hc hq).1) hx₀ ⟨hrep, hx⟩

end UnshiftedLowering

/-! ## §3. Concrete Non-Vacuous Sanity Checks -/

private def rlTestProg : Program .standard 1 :=
  [.op (.const 0 3), .halt 0]

private theorem rlTestProg_not_readsWidth : ¬rlTestProg.ReadsWidth := by
  rintro ⟨_, hw, hr⟩
  simp only [rlTestProg, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact hr

private theorem rlTestProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      WordRAM.Executes (2 * (k + 1)) rlTestProg (.init [k, x.val]) 3 t := by
  have hfit : Fits (2 * (k + 1)) 3 :=
    lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  refine ⟨2, le_trans (by decide : 2 ≤ 3) (Nat.le_of_lt hfit),
    WordRAM.Executes.of_run (fuel := 2) ?_⟩
  simp only [run, step, State.init, Data.init, rlTestProg, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Op.eval, Data.put, hfit, ↓reduceIte, Data.set_regs,
    Function.update_self, Option.map_some]

private abbrev rlTestFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![fun _ _ => 3]
  friendly := Fin.elim0
  compat_ok := Fin.forall_fin_one.mpr ⟨2, le_rfl, 1, rlTestProg, rlTestProg_not_readsWidth,
    rlTestProg_eval⟩
  friendly_ok := fun j => j.elim0

private abbrev rlTestBank : BankSpec 1 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := le_rfl
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := Fin.forall_fin_one.mpr (by decide)
  subOps := fun _ _ _ => 3
  nRegs := fun _ => 1
  prog := fun _ => rlTestProg
  hnw _ := rlTestProg_not_readsWidth
  hrun _ := rlTestProg_eval

private abbrev rlTestLower : MixedSubLower rlTestFamily 1 0 1 0 2 where
  B := rlTestBank
  emitOp _ _ _ _ dst _ := .op (.const dst 3)
  hnw _ _ _ _ _ _ := id
  hstoreFree _ _ _ _ _ _ := trivial
  hstep _ _ i _ _ dst _ d v _ _ _ _ hw2 _ _ _ _ hv := by
    fin_cases i
    dsimp only [rlTestFamily, MixedOpFamily.toBasis, extendBitOps] at hv
    split_ifs at hv
    have hv3 : 3 = v := Option.some.inj hv
    subst hv3
    have hf3 : Fits _ 3 := lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos (le_trans (le_max_right _ _) hw2))
    exact ⟨d.set dst 3, .const hf3, rfl, by rw [Data.set_regs, Function.update_self],
      fun _ hne _ => by rw [Data.set_regs, Function.update_of_ne hne]⟩

private def rlTestMem (a : ℕ) : ℕ :=
  if a < 4 then 3 else if a = 4 then 77 else 0

private theorem rlTestBank_tw : rlTestBank.tableWords 1 0 = 4 := by
  dsimp only [rlTestBank]
  simp only [BankSpec.tableWords, BankSpec.cap, Fin.sum_univ_one]
  rfl

private theorem rlTestBank_ok : (rlTestBank.bank 0 8 1 0).Ok 8 :=
  rlTestBank.bank_ok 0 8 1 0 (by
    rw [rlTestBank_tw]
    decide) (Fin.forall_fin_one.mpr (by
      dsimp only [rlTestBank, BankSpec.cap]
      decide))

private theorem rlTestBank_rep : (rlTestBank.bank 0 8 1 0).Rep rlTestMem := by
  intro t k x hk
  fin_cases t
  have hk1 : k ≤ 1 := by
    dsimp only [BankSpec.bank, BankSpec.cap, rlTestBank] at hk
    exact hk
  have hlt : prefixIndex k x.val < 4 := by
    have hpow : 2 ^ k ≤ 2 := Nat.pow_le_pow_right Nat.two_pos hk1
    have hx := x.isLt
    dsimp only [prefixIndex]
    omega
  dsimp only [BankSpec.bank, rlTestBank]
  simp only [StorageBackend.wordAligned_read, BankSpec.tableOffset,
    Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceIte, Nat.zero_add, rlTestMem, hlt]

private theorem rlTest_x0_bd {r0 : ℕ} (hr0 : r0 ≤ 1) :
    (RData.mk ![r0, 1, 0] rlTestMem 5).Bounded 8 :=
  ⟨⟨fun i => by
    fin_cases i
    · exact Nat.lt_of_le_of_lt hr0 (by decide)
    · exact show Fits 8 1 by decide
    · exact show Fits 8 0 by decide, fun a => by
    dsimp only [RData.toData, rlTestMem]
    split_ifs <;> decide⟩, show Fits 8 5 by decide, fun a ha => by
    dsimp only at ha
    dsimp only [rlTestMem]
    split_ifs <;> omega⟩

private theorem rlTest_eval0 (k : ℕ) (hk : k ≤ 1) :
    evalResizable (B := rlTestFamily.toBasis .standard (some 1) (some 0)) 8
      (capMixedOp 1 0 (.alu (.inr (0 : Fin 1)) 2 ![0, 2]))
      ((RData.mk ![0, 1, 0] rlTestMem 5).set 0 k) =
      some (((RData.mk ![0, 1, 0] rlTestMem 5).set 0 k).set 2 3) := by
  have hc : (rlTestFamily.toBasis .standard (some 1) (some 0)).interp 8 (.inr (0 : Fin 1))
      (((RData.mk ![0, 1, 0] rlTestMem 5).set 0 k).regs ∘ ![0, 2]) = some 3 := by
    dsimp only [MixedOpFamily.toBasis, extendBitOps, RData.set, Function.comp_def]
    split_ifs with h
    · rfl
    · have h0 : Function.update (![0, 1, 0] : Fin 3 → ℕ) 0 k (![0, 2] (0 : Fin 2)) = k :=
        Function.update_self _ _ _
      have h1 : Function.update (![0, 1, 0] : Fin 3 → ℕ) 0 k (![0, 2] (1 : Fin 2)) = 0 :=
        Function.update_of_ne (by decide) _ _
      apply h
      simp only [h0, h1]
      exact ⟨decide_eq_true hk, Nat.two_pow_pos k⟩
  change (_ >>= RData.put 8 _ 2) = _
  rw [hc]
  simp only [Bind.bind, Option.bind, RData.put, show Fits 8 3 by decide, ↓reduceIte]

private example :
    let aux := subAuxRegs rlTestBank 17 0 4 8 1 0
    let c : RCode (rlTestFamily.toBasis .standard none none) 3 :=
      .seq (.op (.alu (.inr (0 : Fin 1)) 2 ![0, 2])) (.seq (.grow 1) (.op (.store 1 2)))
    let x0 : RData 3 := ⟨![1, 1, 0], rlTestMem, 5⟩
    RDemonicExec 8 6 (compileMixedRCode (Nat.zero_le 17) rlTestLower.emitOp c)
      (embedRData aux x0) 3 fun y' =>
        y'.regs (Fin.castAdd _ 2) = 3 ∧ y'.regs (Fin.castAdd _ 2) ≠ x0.regs 2 ∧
        y'.mem 5 = 3 ∧ y'.mem 5 ≠ x0.mem 5 ∧ y'.mem 4 = 77 ∧ y'.frontier = 6 := by
  intro aux c x0
  have h4 : 0 + rlTestBank.tableWords 1 0 ≤ 5 := by
    rw [rlTestBank_tw]
    decide
  have hx1 : x0 = (RData.mk ![0, 1, 0] rlTestMem 5).set 0 1 :=
    RData.ext (funext fun i => by fin_cases i <;> decide) rfl rfl
  have hab : RDemonicExecAbove (0 + rlTestBank.tableWords 1 0) 8 6 (capMixedR 1 0 c) x0 3
      fun y => y.regs 2 = 3 ∧ y.mem 5 = 3 ∧ y.mem 4 = 77 ∧ y.frontier = 6 := by
    dsimp only [c, capMixedR]
    refine .seq_eq (T₁ := 1) (T₂ := 2) (.op (L_peak := 6) (o := capMixedOp 1 0
      (Op.alu (B := rlTestFamily.toBasis .standard none none) (.inr (0 : Fin 1)) 2 ![0, 2]))
      (show x0.frontier ≤ 6 by decide) h4 trivial (hx1 ▸ rlTest_eval0 1 le_rfl) rfl) ?_
    refine .seq (T₁ := 1) (T₂ := 1) (.grow (by decide) h4 (by decide)
      (P := fun z => z.frontier = 6 ∧ z.regs 2 = 3 ∧ z.regs 1 = 5 ∧ z.mem 4 = 77)
      fun _ hgr => ⟨rfl, rfl, rfl, hgr.1 4 (by decide)⟩) ?_
    rintro z ⟨hf, hr2, hr1, hm4⟩
    exact .op (y := z.write (z.regs 1) (z.regs 2)) (by omega) (by omega) (by
      dsimp only [capMixedOp, opWritesAbove]
      omega) (by simp only [capMixedOp, evalResizable, hr1, hf, Nat.lt_succ_self, ↓reduceIte])
      ⟨hr2, by
        dsimp only [RData.write]
        rw [hr1, Function.update_self, hr2], by
        dsimp only [RData.write]
        rw [hr1, Function.update_of_ne (by decide), hm4], hf⟩
  have hc' := compileMixedRCode_demonicExecAbove rlTestLower (mScr := 17) (space' := 4)
    (Nat.zero_le 17) (by decide) rlTestBank_ok (by decide) (by decide) (by decide)
    rlTestBank_rep (rlTest_x0_bd le_rfl) hab
  refine hc'.mono le_rfl ?_
  rintro y' ⟨y, hy, ⟨hr2, hm5, hm4, hf6⟩, _, _⟩
  subst hy
  have hr2' : (embedRData aux y).regs (Fin.castAdd _ 2) = 3 :=
    (Fin.append_left y.regs aux 2).trans hr2
  exact ⟨hr2', fun heq => absurd (hr2'.symm.trans heq) (by decide),
    hm5, fun heq => absurd (hm5.symm.trans heq) (by decide), hm4, hf6⟩

private example :
    let aux := subAuxRegs rlTestBank 17 0 4 8 1 0
    let c : RCode (rlTestFamily.toBasis .standard none none) 3 :=
      .seq (.rand 0 1) (.op (.alu (.inr (0 : Fin 1)) 2 ![0, 2]))
    let x0 : RData 3 := ⟨![0, 1, 0], rlTestMem, 5⟩
    ∃ μ : PMF (RData 3),
      ExecRCodeDist 8 (compileMixedRCode (Nat.zero_le 17) rlTestLower.emitOp c)
        (embedRData aux x0) (μ.map (embedRData aux)) 2 5 ∧
      (∀ y ∈ μ.support, y.regs 2 = 3 ∧ y.regs 2 ≠ x0.regs 2 ∧ y.mem 4 = 77 ∧
        (rlTestBank.bank 0 8 1 0).Rep y.mem) := by
  intro aux c x0
  have h4 : 0 + rlTestBank.tableWords 1 0 ≤ 5 := by
    rw [rlTestBank_tw]
    decide
  let μ₁ := (ProbComp.unifFin (x0.regs 1)).eval.map fun k => x0.set 0 k.val
  have hstep : ∀ y ∈ μ₁.support, ExecRCodeDistAbove (0 + rlTestBank.tableWords 1 0) 8
      (capMixedR 1 0 (RCode.op (B := rlTestFamily.toBasis .standard none none)
        (.alu (.inr (0 : Fin 1)) 2 ![0, 2]))) y (PMF.pure (y.set 2 3)) 1 5 := by
    intro y hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨k, _, rfl⟩
    exact Nat.cast_one (R := ℝ≥0∞) ▸ ExecRCodeDistAbove.of_demonicExec
      (.op le_rfl h4 trivial (rlTest_eval0 k.val (Nat.lt_succ_iff.mp k.isLt)) rfl)
  have hab : ExecRCodeDistAbove (0 + rlTestBank.tableWords 1 0) 8 (capMixedR 1 0 c) x0
      (μ₁.bind fun y => PMF.pure (y.set 2 3)) 2 5 := by
    have hs := ExecRCodeDistAbove.seq (.rand (L_peak := 5) le_rfl h4 (by decide)) hstep
    have ht : (1 : ℝ≥0∞) + ∑' y, μ₁ y * 1 = 2 := by
      simp only [mul_one, PMF.tsum_coe, one_add_one_eq_two]
    exact ht ▸ hs
  obtain ⟨hd, hsup⟩ := compileMixedRCode_execRCodeDistAbove rlTestLower (mScr := 17) (space' := 4)
    (Nat.zero_le 17) (by decide) rlTestBank_ok (by decide) (by decide) (by decide)
    rlTestBank_rep (rlTest_x0_bd (Nat.zero_le 1)) hab
  refine ⟨_, hd.congr_dist rfl (by rw [show max 1 (1 + 0) = 1 from rfl, Nat.cast_one, one_mul]),
    fun y hy => ?_⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hy with ⟨z, hz, hyz⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hz with ⟨_, _, rfl⟩
  have hr := (hsup y hy).1
  rw [(PMF.mem_support_pure_iff _ _).mp hyz] at hr ⊢
  exact ⟨rfl, show (3 : ℕ) ≠ 0 by decide, rfl, hr⟩

private example :
    let aux := subAuxRegs rlTestBank 17 0 4 8 1 0
    let x0 : RData 3 := ⟨![0, 1, 0], rlTestMem, 5⟩
    let c : RCode (rlTestFamily.toBasis .standard none none) 3 := .op (.load 0 1)
    (embedRData aux x0).comap (Fin.castAdd _) = x0 ∧
      (embedRData aux x0).Bounded 8 ∧
      ¬(compileMixedRCode (Nat.zero_le 17) rlTestLower.emitOp c).ReadsWidth :=
  ⟨comap_embedRData _ _,
    subAuxRegs_rBounded rlTestBank_ok (by decide) (by decide) (by decide)
      (rlTest_x0_bd (Nat.zero_le 1)),
    compileMixedRCode_not_readsWidth _ rlTestLower.hnw id⟩

end Cslib.DataStructure.WordRAM.FourRussians
