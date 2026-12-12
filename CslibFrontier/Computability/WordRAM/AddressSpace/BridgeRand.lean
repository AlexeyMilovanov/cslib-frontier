/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Bridge
public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Randomized single-address-space bridge with `Cslib.WordRAM.Resizable`

Links `Cslib.WordRAM.Resizable.ExecRCodeDist` and `ExecRProgramDist` to
`Cslib.WordRAM.AddressSpace.CodeExecDist` and `ExecProgramDist` over `singleResizableSig`, reusing
`ofRData`, `toRData`, `ofRData_toRData`, `cond_holds_congr_mem`, `liftResizableOp`,
`liftResizableOp_eval_bounded`, `eval_shrink_ofRData`, `liftRCode`, `rDemonicExec_to_codeExecPeak`,
and `codeExecPeak_to_rDemonicExec` from `CslibFrontier.Computability.WordRAM.AddressSpace.Bridge`.

An unrestricted forward map into `CodeExecDist` is impossible without modifying either
`Resizable.ExecRCodeDist.of_demonicExec` or `CodeExecDist`: `Resizable.RDemonicExec` has both
`.grow` and `.rand`, while deterministic `CodeExecPeak` omits `.rand`. At `w = 1` from the zeroed
empty state, `.seq (.grow 0) (.seq (.rand 1 1) (.op (.store 0 1)))` satisfies `ExecRCodeDist` via
`of_demonicExec` but admits no `CodeExecDist` derivation (`of_codeExecPeak` cannot cross `.rand`,
and `CodeExecDist.seq` demands an adversary-independent intermediate PMF after `.grow 0`).

Accordingly, `rDemonicExec_to_codeExecDist` and `execRCodeDist_to_codeExecDist` guard their program
by `c.IsGrowFree ∨ c.IsRandFree`, lifting wholly `IsGrowFree` or wholly `IsRandFree` derivations
directly into `CodeExecDist`. Mixed programs (combining `grow`-bearing `IsRandFree` phases with
`IsGrowFree` randomized phases) lift each phase separately and compose directly in `CodeExecDist`.
Meanwhile, `execRProgramDist_to_execProgramDist`, `execRCodeDist_to_execProgramDist`, and
`codeExecDist_to_execRCodeDist` hold unconditionally (including for opaque single-leaf
`grow`-then-`rand` derivations).

This module supports migrating legacy `Cslib.WordRAM.Resizable` callers onto
`Cslib.WordRAM.AddressSpace` and retires with `Cslib.WordRAM.Resizable` under tracking issue
`#13293`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.liftRInstr`, `Cslib.WordRAM.AddressSpace.liftRProgram`: instruction
  and flat-program embeddings into `singleResizableSig`.

## Main results

* `Cslib.WordRAM.AddressSpace.liftRProgram_assemble`, `.liftRProgram_program`: assembly commutation.
* `Cslib.WordRAM.AddressSpace.rDemonicExec_to_codeExecDist`, `.execRCodeDist_to_codeExecDist`:
  forward structured bridges for wholly `IsGrowFree` or wholly `IsRandFree` programs preserving
  `(ofRData w ·).Bounded w` on the support.
* `Cslib.WordRAM.AddressSpace.codeExecDist_seq_of_extractSeed`: sequence a lifted randomized
  resizable step whose intermediate distribution projects onto `μ_θ` via `ext` with a deterministic
  continuation indexed by `ext y`.
* `Cslib.WordRAM.AddressSpace.execRProgramDist_to_execProgramDist`,
  `.execRCodeDist_to_execProgramDist`: unconditional forward flat and compiled bridges.
* `Cslib.WordRAM.AddressSpace.codeExecDist_to_execRCodeDist`: unconditional reverse bridge
  preserving cell width `w` and zeroed cells at or above the frontier on the support.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Probability.PMF (LoopStateInv bind_congr_on_support hasSum_loopExitDensity loopExit
  loopExit_apply_of_hasSum loopExit_map loopExit_of_not_holds loopIter loopIter_of_not_holds
  loopIter_succ loopIter_support_of_preserves loopIter_zero loopStep_of_holds map_congr_on_support
  mem_support_loopExit toOuterMeasure_le_one tsum_map_mul tsum_mul_congr_support tsum_mul_const)
open Cslib.WordRAM.Resizable (advGrowMem evalResizable stepRandResizable)

namespace Cslib.WordRAM.AddressSpace

variable {B : Basis} {r : ℕ}

/-! ## Flat program embedding and guard invariance -/

/-- Lift a flat `Resizable.RInstr` onto `singleResizableSig`, dropping the halt register index. -/
@[expose] def liftRInstr : Resizable.RInstr B r → Instr singleResizableSig B r
  | .op o => .op (liftResizableOp o)
  | .jump t => .jump t
  | .branch c t => .branch c t
  | .halt _ => .halt
  | .rand dst src => .rand dst src
  | .grow dst => .grow dst () rfl
  | .shrink => .op (.shrink () rfl)

/-- Lift a flat `Resizable.RProgram` instruction-by-instruction onto `singleResizableSig`. -/
@[expose] def liftRProgram (p : Resizable.RProgram B r) : Program singleResizableSig B r :=
  p.map liftRInstr

/-- Flat lifting commutes with assembling a structured resizable program at any base address. -/
@[simp] theorem liftRProgram_assemble (c : Resizable.RCode B r) (pc : ℕ) :
    liftRProgram (c.assemble pc) = (liftRCode c).assemble pc := by
  induction c generalizing pc with
  | skip | op | rand | grow | shrink => rfl
  | seq _ _ ih₁ ih₂ =>
    simpa [liftRProgram, Resizable.RCode.assemble, liftRCode, Code.assemble,
      Cslib.Program.Code.assemble, size_liftRCode] using congrArg₂ (· ++ ·) (ih₁ pc) (ih₂ _)
  | branch _ _ _ ihp ihn =>
    simp only [liftRProgram, Resizable.RCode.assemble, liftRCode, Code.assemble,
      Cslib.Program.Code.assemble, List.map_append, List.map_cons, liftRInstr, size_liftRCode] at *
    rw [ihn, ihp]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [liftRProgram, Resizable.RCode.assemble, liftRCode, Code.assemble,
      Cslib.Program.Code.assemble, List.map_append, List.map_cons, List.map_nil, liftRInstr,
      size_liftRCode] at *
    exact ih _ ▸ rfl

/-- Flat lifting turns `Resizable.RCode.program c out` into `(liftRCode c).program`. -/
@[simp] theorem liftRProgram_program (c : Resizable.RCode B r) (out : Fin r) :
    liftRProgram (c.program out) = (liftRCode c).program := by
  simp [Resizable.RCode.program, Code.program, ← liftRProgram_assemble, liftRProgram, liftRInstr]

/-- Guard evaluation is invariant under embedding `Resizable.RData` at width `w` via `ofRData`. -/
private theorem cond_holds_ofRData {w : ℕ} (c : Cond r) (x : Resizable.RData r) :
    c.Holds ⟨(ofRData w x).regs, fun _ => 0⟩ ↔ c.Holds x.toData :=
  cond_holds_congr_mem c x.regs x.mem

/-! ## Shared state and distribution helpers -/

private abbrev Wf (w : ℕ) (x : Data Unit r) : Prop :=
  (x.addressSpaces ()).width = w ∧
    ∀ a, (x.addressSpaces ()).frontier ≤ a → (x.addressSpaces ()).mem a = 0

private abbrev holds (c : Cond r) (x : Data Unit r) : Prop := c.Holds ⟨x.regs, fun _ => 0⟩

private theorem bind_map_step {α β : Type*} {P : β → ℝ≥0∞ → PMF β → Prop} {Q : ℝ≥0∞ → PMF β → Prop}
    {inv : α → Prop} (f : α → β) (g : β → α) (hinv : ∀ a, inv a → g (f a) = a)
    {base : ℝ≥0∞} {μ₁ : PMF α} {μ₂ : α → PMF α} {T₂ : α → ℝ≥0∞}
    (hs₁ : ∀ u ∈ μ₁.support, inv u)
    (h₂ : ∀ u ∈ μ₁.support, inv u → P (f u) (T₂ u) ((μ₂ u).map f) ∧ ∀ z ∈ (μ₂ u).support, inv z)
    (hcongr : ∀ {T T' μ μ'}, Q T μ → μ = μ' → T ≤ T' → Q T' μ')
    (hcomb : (∀ y ∈ (μ₁.map f).support, P y (T₂ (g y)) ((μ₂ (g y)).map f)) →
      Q (base + ∑' y, (μ₁.map f) y * T₂ (g y)) ((μ₁.map f).bind fun y => (μ₂ (g y)).map f)) :
    Q (base + ∑' u, μ₁ u * T₂ u) ((μ₁.bind μ₂).map f) ∧ ∀ z ∈ (μ₁.bind μ₂).support, inv z := by
  have hμ : ((μ₁.map f).bind fun y => (μ₂ (g y)).map f) = (μ₁.bind μ₂).map f := by
    rw [PMF.bind_map, PMF.map_bind]
    exact bind_congr_on_support μ₁ _ _ fun u hu =>
      congrArg (fun a => (μ₂ a).map f) (hinv u (hs₁ u hu))
  have hT : (∑' y, (μ₁.map f) y * T₂ (g y)) = ∑' u, μ₁ u * T₂ u :=
    (tsum_map_mul μ₁ f _).trans
      (tsum_mul_congr_support μ₁ fun u hu => by rw [hinv u (hs₁ u hu)])
  refine ⟨hcongr (hcomb fun y hy => ?_) hμ (add_le_add le_rfl hT.le), fun z hz => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    rw [hinv u (hs₁ u hu)]
    exact (h₂ u hu (hs₁ u hu)).1
  · obtain ⟨u, hu, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact (h₂ u hu (hs₁ u hu)).2 z hzu

private theorem map_comp_rfl {α β γ : Type*} {p : PMF α} {f : α → β} {g : β → γ} {h : α → γ}
    (hh : h = g ∘ f := by rfl) : p.map h = (p.map f).map g :=
  hh ▸ (PMF.map_comp f p g).symm

private theorem rand_dist_ofRData {w L_peak : ℕ} {dst src : Fin r} {x : Resizable.RData r}
    (hx : (ofRData w x).Bounded w) (hL : x.frontier ≤ L_peak) (hfit : Fits w (x.regs src)) :
    let μ := (ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val
    CodeExecDist (σ := singleResizableSig) (B := B) w (.rand dst src) (ofRData w x)
      (fun _ => L_peak) 1 (μ.map (ofRData w)) ∧ ∀ z ∈ μ.support, (ofRData w z).Bounded w :=
  ⟨(CodeExecDist.rand (fun () => hL) hfit).congr_dist map_comp_rfl le_rfl,
    fun _ hz => let ⟨k, _, hk⟩ := (PMF.mem_support_map_iff ..).mp hz
      hk ▸ Op.eval_bounded (σ := singleResizableSig) (o := .const (B := .exact) dst k.val) hx (by
        simp [Op.eval, Data.put, hfit.of_le (Nat.lt_succ_iff.mp k.isLt), Data.set, ofRData,
          Resizable.RData.set])⟩

/-! ## Forward structured randomized bridge -/

private theorem rDemonicExec_growFree_seq {w L_peak n₁ n₂ extra : ℕ}
    {c₂ c_out : Code singleResizableSig B r} {x : Resizable.RData r}
    {Q P : Resizable.RData r → Prop} {ν₁ : PMF (Resizable.RData r)}
    (hs₁ : ∀ z ∈ ν₁.support, Q z ∧ (ofRData w z).Bounded w)
    (h₂ : ∀ z, Q z → (ofRData w z).Bounded w → ∃ ν₂ : PMF (Resizable.RData r),
      CodeExecDist w c₂ (ofRData w z) (fun _ => L_peak) n₂ (ν₂.map (ofRData w)) ∧
        ∀ u ∈ ν₂.support, P u ∧ (ofRData w u).Bounded w)
    (hcomb : ∀ {μ₂ : Data Unit r → PMF (Data Unit r)} {T₂ : Data Unit r → ℝ≥0∞},
      (∀ y ∈ (ν₁.map (ofRData w)).support, CodeExecDist w c₂ y (fun _ => L_peak) (T₂ y) (μ₂ y)) →
      CodeExecDist w c_out (ofRData w x) (fun _ => L_peak)
        ((n₁ : ℝ≥0∞) + extra + ∑' y, (ν₁.map (ofRData w)) y * T₂ y)
        ((ν₁.map (ofRData w)).bind μ₂)) :
    ∃ ν : PMF (Resizable.RData r),
      CodeExecDist w c_out (ofRData w x) (fun _ => L_peak) ((n₁ + extra + n₂ : ℕ) : ℝ≥0∞)
        (ν.map (ofRData w)) ∧ ∀ u ∈ ν.support, P u ∧ (ofRData w u).Bounded w := by
  classical
  let pick (z : Resizable.RData r) :=
    if h : z ∈ ν₁.support then (h₂ z (hs₁ z h).1 (hs₁ z h).2).choose else PMF.pure z
  have hpick z (hz : z ∈ ν₁.support) := (h₂ z (hs₁ z hz).1 (hs₁ z hz).2).choose_spec
  have hstep := bind_map_step (ofRData w) toRData (fun _ _ => rfl)
    (P := fun y T μ => CodeExecDist w c₂ y (fun _ => L_peak) T μ)
    (Q := CodeExecDist w c_out (ofRData w x) (fun _ => L_peak)) (base := (n₁ : ℝ≥0∞) + extra)
    (μ₁ := ν₁) (μ₂ := pick) (T₂ := fun _ => (n₂ : ℝ≥0∞)) (fun z hz => (hs₁ z hz).2)
    (fun z hz _ => by
      simp only [pick, hz, ↓reduceDIte]
      exact ⟨(hpick z hz).1, fun u hu => ((hpick z hz).2 u hu).2⟩) CodeExecDist.congr_dist hcomb
  refine ⟨ν₁.bind pick, hstep.1.congr_dist rfl (by simp [tsum_mul_const, Nat.cast_add]),
    fun u hu => ?_⟩
  obtain ⟨z, hz, hzu⟩ := (PMF.mem_support_bind_iff ..).mp hu
  simp only [pick, hz, ↓reduceDIte] at hzu
  exact (hpick z hz).2 u hzu

private theorem rDemonicExec_growFree_to_codeExecDist {w L_peak n : ℕ} {c : Resizable.RCode B r}
    {x : Resizable.RData r} {P : Resizable.RData r → Prop}
    (hg : c.IsGrowFree) (hx : (ofRData w x).Bounded w)
    (h : Resizable.RDemonicExec w L_peak c x n P) :
    ∃ ν : PMF (Resizable.RData r),
      CodeExecDist w (liftRCode c) (ofRData w x) (fun _ => L_peak) n (ν.map (ofRData w)) ∧
        ∀ z ∈ ν.support, P z ∧ (ofRData w z).Bounded w := by
  have ofPure {c' : Code singleResizableSig B r} {x' y'} {P' : _ → Prop} {n' : ℕ}
      (hd : CodeExecDist w c' (ofRData w x') (fun _ => L_peak) n' (PMF.pure (ofRData w y')))
      (hp : P' y') (hb : (ofRData w y').Bounded w) : ∃ ν : PMF _, CodeExecDist w c' (ofRData w x')
      (fun _ => L_peak) n' (ν.map (ofRData w)) ∧ ∀ z ∈ ν.support, P' z ∧ (ofRData w z).Bounded w :=
    ⟨PMF.pure y', hd.congr_dist (PMF.pure_map ..).symm le_rfl,
      fun _ hz => (PMF.mem_support_pure_iff ..).mp hz ▸ ⟨hp, hb⟩⟩
  induction h with
  | skip hL hp => exact ofPure (.of_codeExecPeak (.skip ⟨rfl, fun () => hL⟩)) hp hx
  | op hL he hp =>
    have he' := (liftResizableOp_eval_bounded hx).trans (congrArg (Option.map (ofRData w)) he)
    exact ofPure (.of_codeExecPeak (.op he' ⟨rfl, fun () => hL⟩)) hp (Op.eval_bounded hx he')
  | grow => exact hg.elim
  | shrink hL hpos hp =>
    have he' := eval_shrink_ofRData (B := B) (w := w) hpos
    exact ofPure (.of_codeExecPeak (.op he' ⟨rfl, fun () => hL⟩)) hp (Op.eval_bounded hx he')
  | rand hL hfit hp =>
    obtain ⟨hd, hb⟩ := rand_dist_ofRData (B := B) hx hL hfit
    exact ⟨_, hd.congr_dist rfl (by simp), fun z hz =>
      let ⟨k, _, hk⟩ := (PMF.mem_support_map_iff ..).mp hz
      ⟨hk ▸ hp k.val (Nat.lt_succ_iff.mp k.isLt), hb z hz⟩⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_, hd₁, hs₁⟩ := ih₁ hg.1 hx
    exact rDemonicExec_growFree_seq (extra := 0) hs₁ (fun z hq => ih₂ z hq hg.2)
      fun h₂ => (hd₁.seq h₂).congr_dist rfl (by simp)
  | branch_pos hc _ ih =>
    let ⟨ν, hd, hs⟩ := ih hg.1 hx
    exact ⟨ν, (CodeExecDist.branch_pos ((cond_holds_ofRData ..).mpr hc) hd).congr_dist rfl
      (by simp), hs⟩
  | branch_neg hc _ ih =>
    let ⟨ν, hd, hs⟩ := ih hg.2 hx
    exact ⟨ν, (CodeExecDist.branch_neg (mt (cond_holds_ofRData ..).mp hc) hd).congr_dist rfl
      (by simp), hs⟩
  | loop_exit hL hc hp =>
    exact ofPure (.loop_exit (fun () => hL) (mt (cond_holds_ofRData ..).mp hc)) hp hx
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨_, hd₁, hs₁⟩ := ihb hg hx
    exact rDemonicExec_growFree_seq (extra := 2) hs₁ (fun z hq => ihl z hq hg)
      (CodeExecDist.loop_iter ((cond_holds_ofRData ..).mpr hc) hd₁)
  | loopUntil_exit hL hc hp =>
    exact ofPure ((CodeExecDist.loopUntil_exit (fun () => hL)
      ((cond_holds_ofRData ..).mpr hc)).congr_dist rfl (by simp)) hp hx
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨_, hd₁, hs₁⟩ := ihb hg hx
    exact rDemonicExec_growFree_seq (extra := 2) hs₁ (fun z hq => ihl z hq hg)
      (CodeExecDist.loopUntil_iter (mt (cond_holds_ofRData ..).mp hc) hd₁)
  | mono _ hT hPQ ih =>
    let ⟨ν, hd, hs⟩ := ih hg hx
    exact ⟨ν, hd.mono (Nat.cast_le.mpr hT), fun z hz => ⟨hPQ z (hs z hz).1, (hs z hz).2⟩⟩

/-- Transport a `Resizable.RDemonicExec` derivation whose postcondition pins a unique state `y`
into `CodeExecDist` whenever `c` is either `Resizable.RCode.IsGrowFree` or
`Resizable.RCode.IsRandFree` and `(ofRData w x).Bounded w`, preserving boundedness on
`ofRData w y`. -/
theorem rDemonicExec_to_codeExecDist {w L_peak n : ℕ} {c : Resizable.RCode B r}
    {x y : Resizable.RData r} {P : Resizable.RData r → Prop}
    (hg : c.IsGrowFree ∨ c.IsRandFree) (hx : (ofRData w x).Bounded w)
    (h : Resizable.RDemonicExec w L_peak c x n P) (hP : ∀ z, P z → z = y) :
    CodeExecDist w (liftRCode c) (ofRData w x) (fun _ => L_peak) n (PMF.pure (ofRData w y)) ∧
      (ofRData w y).Bounded w := by
  rcases hg with hgf | hrf
  · obtain ⟨ν, hd, hs⟩ := rDemonicExec_growFree_to_codeExecDist hgf hx h
    obtain ⟨z, hz⟩ := ν.support_nonempty
    have hμ : ν.map (ofRData w) = PMF.pure (ofRData w y) :=
      (map_congr_on_support ν (ofRData w) (fun _ => ofRData w y) fun u hu =>
        congrArg (ofRData w) (hP u (hs u hu).1)).trans (PMF.map_const ν _)
    exact ⟨hd.congr_dist hμ le_rfl, hP z (hs z hz).1 ▸ (hs z hz).2⟩
  · have hp := rDemonicExec_to_codeExecPeak hrf hx h
    obtain ⟨_, z, _, _, ⟨hz, hzw, -, hbz⟩, _, _⟩ :=
      hp.runRand_pure_of_adv (p := (liftRCode c).assemble 0) ⟨[], [], by simp, rfl⟩ (fun _ _ _ => 0)
    exact ⟨.of_codeExecPeak (hp.mono (fun _ _ ⟨hu, huw, hpk, _⟩ =>
      ⟨(ofRData_toRData huw).symm.trans (congrArg (ofRData w) (hP _ hu)), fun () => hpk⟩) le_rfl),
      ((ofRData_toRData hzw).symm.trans (congrArg (ofRData w) (hP _ hz))) ▸ hbz⟩

private theorem loop_geometric_ofRData {w L_peak : ℕ} {cond : Cond r} {body : Resizable.RCode B r}
    {I Q : Resizable.RData r → Prop} {μ_body : Resizable.RData r → PMF (Resizable.RData r)}
    {T_body : Resizable.RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x : Resizable.RData r}
    (hp_pos : 0 < p_exit)
    (ih_body : ∀ z, I z → cond.Holds z.toData → (ofRData w z).Bounded w →
      CodeExecDist w (liftRCode body) (ofRData w z) (fun _ => L_peak) (T_body z)
          ((μ_body z).map (ofRData w)) ∧ ∀ y ∈ (μ_body z).support, (ofRData w y).Bounded w)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support,
      LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hfr : ∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak)
    (hx_inv : LoopStateInv (fun u => cond.Holds u.toData) I Q x) (hx : (ofRData w x).Bounded w) :
    let exit := loopExit (fun u => cond.Holds u.toData) μ_body x
    CodeExecDist w (.loop cond (liftRCode body)) (ofRData w x) (fun _ => L_peak)
        ((B_body + 2) / p_exit + 2) (exit.map (ofRData w)) ∧
      ∀ y ∈ exit.support, (ofRData w y).Bounded w := by
  let g := holds cond
  let I' (z : Data Unit r) := z = ofRData w (toRData z) ∧ I (toRData z) ∧ z.Bounded w
  let μ' (z : Data Unit r) := (μ_body (toRData z)).map (ofRData w)
  have lift {u} (hu : LoopStateInv (fun v => cond.Holds v.toData) I Q u)
      (hb : (ofRData w u).Bounded w) : LoopStateInv g I' (fun _ => True) (ofRData w u) :=
    hu.imp (fun h => ⟨(cond_holds_ofRData cond u).mpr h.1, rfl, h.2, hb⟩)
      (fun h => ⟨mt (cond_holds_ofRData cond u).mp h.1, trivial⟩)
  have hinv' z (h : I' z) (hcz : g z) y (hy : y ∈ (μ' z).support) :=
    let ⟨u, hu, he⟩ := (PMF.mem_support_map_iff ..).mp hy
    let hc := (cond_holds_congr_mem ..).mp hcz
    he ▸ lift (hinv _ h.2.1 hc u hu) ((ih_body _ h.2.1 hc (h.1 ▸ h.2.2)).2 u hu)
  have hpe' z (h : I' z) (hcz : g z) : p_exit ≤ (μ' z).toOuterMeasure {y | ¬g y} := by
    simpa [μ', PMF.toOuterMeasure_map_apply, g, cond_holds_ofRData] using
      hp_exit (toRData z) h.2.1 ((cond_holds_congr_mem ..).mp hcz)
  have hmap := loopExit_map (g := ofRData w) (cond' := g) (μ_body := μ_body) (μ_body' := μ')
    (cond_holds_ofRData (w := w) cond) (fun _ _ => rfl) x
  exact ⟨(CodeExecDist.loop_geometric I' (fun _ => True) hp_pos
    (fun z ⟨hz, hIz, hbz⟩ hcz => hz.symm ▸
      (ih_body _ hIz ((cond_holds_congr_mem ..).mp hcz) (hz ▸ hbz)).1)
    (fun z h hcz => hB _ h.2.1 ((cond_holds_congr_mem ..).mp hcz)) hinv' hpe'
    (fun hnc () => hx_inv.elim (fun h => absurd ((cond_holds_ofRData cond x).mpr h.1) hnc)
      (fun h => hfr x h.1 h.2))
    (lift hx_inv hx)).congr_dist hmap le_rfl, fun y hy =>
    let ⟨_, K, hK⟩ := mem_support_loopExit hp_pos hinv hp_exit hx_inv hy
    loopIter_support_of_preserves hinv (fun z hIz hcz hbz => (ih_body z hIz hcz hbz).2)
      K hx_inv hx y hK⟩

/-- Transport a wholly `IsGrowFree` or wholly `IsRandFree` `Resizable.ExecRCodeDist` derivation into
`CodeExecDist` on `singleResizableSig` with identical peak frontier bound `L_peak` and expected step
bound `T`, assuming `(ofRData w x).Bounded w` (without `Fits w x.frontier`) and preserving
boundedness on `μ.support`. -/
theorem execRCodeDist_to_codeExecDist {w L_peak : ℕ} {c : Resizable.RCode B r}
    {x : Resizable.RData r} {μ : PMF (Resizable.RData r)} {T : ℝ≥0∞}
    (hx : (ofRData w x).Bounded w) (h : Resizable.ExecRCodeDist w c x μ T L_peak)
    (hg : c.IsGrowFree ∨ c.IsRandFree) :
    CodeExecDist w (liftRCode c) (ofRData w x) (fun _ => L_peak) T (μ.map (ofRData w)) ∧
      ∀ y ∈ μ.support, (ofRData w y).Bounded w := by
  induction h with
  | of_demonicExec hd =>
    simpa only [PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, forall_eq] using
      rDemonicExec_to_codeExecDist hg hx hd fun _ hz => hz
  | rand hL hfit => exact rand_dist_ofRData hx hL hfit
  | mono _ hT ih => exact ⟨(ih hx hg).1.mono hT, (ih hx hg).2⟩
  | mono_peak hL _ ih => exact ⟨(ih hx hg).1.mono_peak fun () => hL, (ih hx hg).2⟩
  | seq _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hx (hg.imp And.left And.left)
    exact bind_map_step (ofRData w) toRData (fun _ _ => rfl) h₁.2
      (fun u hu hb => ih₂ u hu hb (hg.imp And.right And.right))
      CodeExecDist.congr_dist h₁.1.seq
  | branch_pos hc _ ih =>
    have h' := ih hx (hg.imp And.left And.left)
    exact ⟨.branch_pos ((cond_holds_ofRData ..).mpr hc) h'.1, h'.2⟩
  | branch_neg hc _ ih =>
    have h' := ih hx (hg.imp And.right And.right)
    exact ⟨.branch_neg (mt (cond_holds_ofRData ..).mp hc) h'.1, h'.2⟩
  | loop_iter hc _ _ ihb ihl =>
    have hb := ihb hx hg
    exact bind_map_step (ofRData w) toRData (fun _ _ => rfl) hb.2
      (fun u hu hbu => ihl u hu hbu hg)
      CodeExecDist.congr_dist (CodeExecDist.loop_iter ((cond_holds_ofRData ..).mpr hc) hb.1)
  | loopUntil_iter hc _ _ ihb ihl =>
    have hb := ihb hx hg
    exact bind_map_step (ofRData w) toRData (fun _ _ => rfl) hb.2
      (fun u hu hbu => ihl u hu hbu hg)
      CodeExecDist.congr_dist
      (CodeExecDist.loopUntil_iter (mt (cond_holds_ofRData ..).mp hc) hb.1)
  | loop_geometric _ _ hp_pos _ _ hB hinv hp_exit hfr hx_inv ih_body =>
    exact loop_geometric_ofRData hp_pos (fun z hI hc hbz => ih_body z hI hc hbz hg)
      hB hinv hp_exit hfr hx_inv hx

/-- Sequence a lifted randomized resizable step whose intermediate distribution projects onto `μ_θ`
via `ext` with a deterministic continuation indexed solely by the extracted key `ext y`. -/
theorem codeExecDist_seq_of_extractSeed {α : Type*} {w peakF : ℕ}
    {c₁ c₂ : Resizable.RCode B r} {x : Resizable.RData r} {T₁ : ℝ≥0∞}
    {μ_mid : PMF (Resizable.RData r)} {μ_θ : PMF α}
    (ext : Resizable.RData r → α) (zOf : α → Resizable.RData r) (T₂ : α → ℝ≥0∞)
    (hex₁ : CodeExecDist w (liftRCode c₁) (ofRData w x) (fun _ => peakF) T₁
      (μ_mid.map (ofRData w)))
    (hmap : μ_mid.map ext = μ_θ)
    (hstep : ∀ y ∈ μ_mid.support,
      CodeExecDist w (liftRCode c₂) (ofRData w y) (fun _ => peakF) (T₂ (ext y))
        (PMF.pure (ofRData w (zOf (ext y))))) :
    CodeExecDist w (liftRCode (.seq c₁ c₂)) (ofRData w x) (fun _ => peakF)
      (T₁ + ∑' θ, μ_θ θ * T₂ θ) ((μ_θ.map zOf).map (ofRData w)) := by
  have hseq := hex₁.seq
    (μ₂ := fun u => PMF.pure (ofRData w (zOf (ext (toRData u)))))
    (T₂ := fun u => T₂ (ext (toRData u))) fun u hu => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
      exact hstep y hy
  refine hseq.congr_dist ?_ (le_of_eq ?_)
  · rw [PMF.bind_map, PMF.map_comp]
    change μ_mid.map ((ofRData w ∘ zOf) ∘ ext) = _
    rw [← PMF.map_comp, hmap]
  · rw [tsum_map_mul]
    exact congrArg (T₁ + ·) ((tsum_map_mul μ_mid ext T₂).symm.trans (by rw [hmap]))

/-! ## Unconditional forward flat-program bridge -/

private def ofRCfg (w : ℕ) : Resizable.RCfg r → Outcome Unit r
  | .running s => .next ⟨s.pc, ofRData w s.data⟩
  | .halted _ d => .halt (ofRData w d).addressSpaces
  | .faulted => .fault

private def toRAdv (w : ℕ) (adv : Adv Unit r) : Resizable.RAdv r :=
  fun t s _ => adv t ⟨s.pc, ofRData w s.data⟩ ()

private theorem stepRand_liftRProgram_grow {w : ℕ} (f : State Unit r → Unit → ℕ)
    (s : Resizable.RState r) (dst : Fin r) (hs : (ofRData w s.data).Bounded w) :
    let v := f ⟨s.pc, ofRData w s.data⟩ () % 2 ^ w
    let mem' := advGrowMem w (fun _ => f ⟨s.pc, ofRData w s.data⟩ ()) s.data.frontier 1 s.data.mem
    ((ofRData w s.data).setAddressSpace ()
        ⟨w, s.data.frontier + 1, Function.update s.data.mem s.data.frontier v⟩).set dst
        s.data.frontier =
      ofRData w ⟨Function.update s.data.regs dst s.data.frontier, mem', s.data.frontier + 1⟩ := by
  intro v mem'
  have hmem : Function.update s.data.mem s.data.frontier v = mem' := funext fun a => by
    rcases lt_trichotomy a s.data.frontier with hlt | rfl | hgt
    · simp [mem', advGrowMem, hlt, hlt.ne]
    · simp [mem', advGrowMem, v]
    · simpa [mem', advGrowMem, hgt.ne', Nat.not_le.2 hgt, ofRData] using (hs.2 ()).2 a
  exact Data.ext rfl (funext fun () => AddressSpace.ext rfl rfl hmem)

private theorem stepRand_liftRProgram {w : ℕ} (f : State Unit r → Unit → ℕ)
    (p : Resizable.RProgram B r) {cfg : Resizable.RCfg r} (hcfg : (ofRCfg w cfg).Bounded w) :
    (stepRand w f (liftRProgram p) (ofRCfg w cfg)).eval =
      (stepRandResizable w (fun s _ => f ⟨s.pc, ofRData w s.data⟩ ()) p cfg).eval.map
        (ofRCfg w) := by
  cases cfg with
  | halted | faulted => simp [ofRCfg, stepRand, stepRandResizable]
  | running s =>
    dsimp only [ofRCfg, Outcome.Bounded] at hcfg
    have hget : (liftRProgram p)[s.pc]? = p[s.pc]?.map liftRInstr := by simp [liftRProgram]
    cases hp : p[s.pc]? with
    | none => simp [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp]
    | some instr => cases instr with
      | op o =>
        have he := liftResizableOp_eval_bounded (o := o) hcfg
        cases hres : evalResizable w o s.data <;>
          simp [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp, liftRInstr, he, hres]
      | jump _ | halt _ =>
        simp [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp, liftRInstr]
      | branch c _ =>
        by_cases hc : c.Holds s.data.toData <;> simp [ofRCfg, stepRand, stepWith, stepRandResizable,
          hget, hp, liftRInstr, cond_holds_ofRData, hc]
      | rand dst src =>
        by_cases hfit : Fits w (s.data.regs src)
        · simp only [ofRCfg, stepRand, stepRandResizable, hget, hp, Option.map_some, liftRInstr,
            hfit, ↓reduceIte, ofRData]
          change ((ProbComp.unifFin (s.data.regs src)) >>= _).eval = _
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
          rfl
        · simp [ofRCfg, stepRand, stepRandResizable, hget, hp, liftRInstr, ofRData, hfit]
      | grow dst =>
        by_cases hfit : Fits w (s.data.frontier + 1)
        · simp only [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp, Option.map_some,
            liftRInstr, ofRData, hfit, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
          exact congrArg (fun d : Data Unit r => PMF.pure (Outcome.next ⟨s.pc + 1, d⟩))
            (stepRand_liftRProgram_grow f s dst hcfg)
        · simp [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp, liftRInstr, ofRData, hfit]
      | shrink =>
        by_cases hpos : 1 ≤ s.data.frontier
        · simp [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp, liftRInstr, hpos,
            eval_shrink_ofRData (B := B) (w := w) hpos]
        · simp [ofRCfg, stepRand, stepWith, stepRandResizable, hget, hp, liftRInstr, hpos, Op.eval,
            ofRData, AddressSpace.pop?]

private theorem runRand_liftRProgram {w : ℕ} (adv : Adv Unit r) (p : Resizable.RProgram B r)
    (t : ℕ) {cfg : Resizable.RCfg r} (hcfg : (ofRCfg w cfg).Bounded w) :
    (runRand w adv (liftRProgram p) t (ofRCfg w cfg)).eval =
      (Resizable.runRandResizable w (toRAdv w adv) p t cfg).eval.map (ofRCfg w) := by
  induction t generalizing adv cfg with
  | zero => simp [runRand, Resizable.runRandResizable, ProbComp.eval_pure]
  | succ t ih =>
    have hs := stepRand_liftRProgram (adv 0) p hcfg
    rw [runRand, Resizable.runRandResizable_succ, ProbComp.eval_bind, ProbComp.eval_bind, hs,
      PMF.bind_map, PMF.map_bind]
    refine bind_congr_on_support _ _ _ fun c' hc' => ih (adv.shift 1) ?_
    have hmem : ofRCfg w c' ∈ (stepRand w (adv 0) (liftRProgram p) (ofRCfg w cfg)).support := by
      rw [← ProbComp.support_eval, hs]
      exact (PMF.mem_support_map_iff ..).mpr ⟨c', hc', rfl⟩
    exact stepRand_bounded hcfg hmem

/-- Unconditionally transport a flat `Resizable.ExecRProgramDist` to `ExecProgramDist` on
`liftRProgram p`, projecting to `AddressSpaceStore` given `(ofRData w x).Bounded w`. -/
theorem execRProgramDist_to_execProgramDist {w L_peak : ℕ} {p : Resizable.RProgram B r}
    {out : Fin r} {x : Resizable.RData r} {μ : PMF (Resizable.RData r)} {T : ℝ≥0∞}
    (hx : (ofRData w x).Bounded w) (h : Resizable.ExecRProgramDist w p out x μ T L_peak) :
    ExecProgramDist w (liftRProgram p) ⟨0, ofRData w x⟩ (fun _ => L_peak) T
      (μ.map fun y => (ofRData w y).addressSpaces) := by
  have hev adv t : evalRand w adv (liftRProgram p) t ⟨0, ofRData w x⟩ =
      (Resizable.evalRandDemonic w (toRAdv w adv) p t ⟨0, x⟩).map (ofRCfg w) :=
    runRand_liftRProgram adv p t (cfg := .running ⟨0, x⟩) hx
  have hpeak : PeakFrontierLe w (liftRProgram p) ⟨0, ofRData w x⟩ (fun _ => L_peak) := by
    intro adv t _ hcfg
    obtain ⟨rcfg, hrcfg, rfl⟩ := (PMF.mem_support_map_iff ..).mp (hev adv t ▸ hcfg)
    cases rcfg with
    | running _ | halted _ _ => exact fun () => h.peakFrontierLe (toRAdv w adv) t _ hrcfg
    | faulted => exact absurd (h.faultFree (toRAdv w adv) t) ((PMF.mem_support_iff ..).mp hrcfg)
  refine ⟨hpeak, iSup_le fun adv => le_trans ?_ h.expectedTime_le, fun adv store => ?_⟩
  · refine (tsum_le_tsum fun t => ?_).trans
      (le_iSup (fun a => Resizable.expectedStepsFromAdv w a p (.running ⟨0, x⟩)) (toRAdv w adv))
    rw [hev adv t, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun rcfg => ?_
    cases rcfg with
    | running _ => exact le_of_eq (by simp [ofRCfg, Outcome.haltedSet, Resizable.RCfg.runningSet,
        Resizable.evalRandDemonic])
    | halted _ _ => simp [ofRCfg, Outcome.haltedSet, Resizable.RCfg.runningSet]
    | faulted => simp [ofRCfg, h.faultFree (toRAdv w adv) t]
  · rw [PMF.map_apply]
    let g (t : ℕ) (rcfg : Resizable.RCfg r) : ℝ≥0∞ := open Classical in
      if Outcome.halt store = ofRCfg w rcfg then
        Resizable.evalRandDemonic w (toRAdv w adv) p t ⟨0, x⟩ rcfg
      else 0
    let emb (y : Resizable.RData r) := Resizable.RCfg.halted (y.regs out) y
    have hmono y : Monotone (fun t => g t (emb y)) := fun _ _ ht => by
      dsimp only [g, emb]
      split_ifs
      · exact Resizable.evalRandDemonic_halted_mono w (toRAdv w adv) p ⟨0, x⟩ _ _ ht
      · exact le_rfl
    refine (tsum_le_tsum (g := fun y => ⨆ t, g t (emb y)) fun y => by
      dsimp only [g, emb, ofRCfg]
      split_ifs <;> simp_all [h.halted_le (toRAdv w adv) y]).trans
      ((ENNReal.tsum_iSup_of_monotone hmono).trans_le (iSup_le fun t => le_iSup_of_le t ?_))
    rw [hev adv t, PMF.map_apply]
    exact tsum_comp_le_tsum_of_injective (fun _ _ heq => by injection heq) (g t)

/-- Unconditionally compile any `Resizable.ExecRCodeDist` derivation into `ExecProgramDist` for
`(liftRCode c).program`, charging `1` extra step for the trailing `Instr.halt` and assuming only
`(ofRData w x).Bounded w`. -/
theorem execRCodeDist_to_execProgramDist {w L_peak : ℕ} {c : Resizable.RCode B r}
    {x : Resizable.RData r} {μ : PMF (Resizable.RData r)} {T : ℝ≥0∞}
    (hx : (ofRData w x).Bounded w) (h : Resizable.ExecRCodeDist w c x μ T L_peak) :
    ExecProgramDist w (liftRCode c).program ⟨0, ofRData w x⟩ (fun _ => L_peak) (T + 1)
      (μ.map fun y => (ofRData w y).addressSpaces) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hrf : c.IsRandFree := by
      clear h hx
      induction c with
      | rand d => exact d.elim0
      | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
      | loop _ _ ih | loopUntil _ _ ih => exact ih
      | skip | op | grow | shrink => trivial
    simpa only [PMF.map_comp, Function.comp_def] using
      (execRCodeDist_to_codeExecDist hx h (Or.inr hrf)).1.toExecProgramDist
  · simpa only [liftRProgram_program] using
      execRProgramDist_to_execProgramDist hx (h.toExecRProgramDist ⟨0, hr⟩)

/-! ## Unconditional reverse structured randomized bridge -/

private theorem loop_geometric_toRData {w : ℕ} {cond : Cond r} {body : Resizable.RCode B r}
    {peakBound : Unit → ℕ} {I Q : Data Unit r → Prop} {μ_body : Data Unit r → PMF (Data Unit r)}
    {T_body : Data Unit r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x : Data Unit r}
    (hp_pos : 0 < p_exit)
    (ih_body : ∀ z, I z → holds cond z → Wf w z →
      Resizable.ExecRCodeDist w body (toRData z) ((μ_body z).map toRData) (T_body z)
          (peakBound ()) ∧ ∀ y ∈ (μ_body z).support, Wf w y)
    (hB : ∀ z, I z → holds cond z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → holds cond z → ∀ y ∈ (μ_body z).support,
      LoopStateInv (holds cond) I Q y)
    (hp_exit : ∀ z, I z → holds cond z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬holds cond y})
    (hfr : ¬holds cond x → ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hx_inv : LoopStateInv (holds cond) I Q x) (hx : Wf w x) :
    Resizable.ExecRCodeDist w (.loop cond body) (toRData x)
        ((loopExit (holds cond) μ_body x).map toRData) ((B_body + 2) / p_exit + 2) (peakBound ()) ∧
      ∀ y ∈ (loopExit (holds cond) μ_body x).support, Wf w y := by
  by_cases hp_top : p_exit = ⊤
  · rcases hx_inv with ⟨hcx, hIx⟩ | ⟨hcx, _⟩
    · exact absurd (top_le_iff.mp (hp_top ▸ (hp_exit x hIx hcx).trans
        (toOuterMeasure_le_one _ _))) ENNReal.one_ne_top
    · rw [loopExit_of_not_holds hcx, PMF.pure_map, hp_top, ENNReal.div_top, zero_add]
      exact ⟨.loop_exit (hfr hcx ()) (mt (cond_holds_congr_mem ..).mpr hcx),
        fun _ hy => (PMF.mem_support_pure_iff ..).mp hy ▸ hx⟩
  let g := holds cond
  let gr (s : Resizable.RData r) := cond.Holds s.toData
  let Iw (z : Data Unit r) := I z ∧ Wf w z
  let Qw (z : Data Unit r) := (z.addressSpaces ()).frontier ≤ peakBound () ∧ Wf w z
  let Inv' := LoopStateInv gr (Iw ∘ ofRData w) (Qw ∘ ofRData w)
  let μ' (u : Resizable.RData r) := (μ_body (ofRData w u)).map toRData
  let μ_c (z : Data Unit r) := (μ_body (ofRData w (toRData z))).map fun v => ofRData w (toRData v)
  have hstep {z} (h : Iw z) (hc : g z) : μ_c z = μ_body z :=
    (congrArg (PMF.map _) (congrArg μ_body (ofRData_toRData h.2.1))).trans <|
      (map_congr_on_support _ _ id fun v hv =>
        ofRData_toRData ((ih_body z h.1 hc h.2).2 v hv).1).trans (PMF.map_id _)
  have hinv_w z (h : Iw z) (hc : g z) y (hy : y ∈ (μ_body z).support) : LoopStateInv g Iw Qw y :=
    let ⟨hb, hbw⟩ := ih_body z h.1 hc h.2
    (hinv z h.1 hc y hy).imp (fun a => ⟨a.1, a.2, hbw y hy⟩) fun a =>
      ⟨a.1, hb.post_frontier_le _ ((PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩), hbw y hy⟩
  have lift {z} (h : LoopStateInv g Iw Qw z) : Inv' (toRData z) :=
    h.imp (fun a => ⟨(cond_holds_congr_mem ..).mp a.1, by simp [ofRData_toRData a.2.2.1, a.2]⟩)
      (fun a => ⟨mt (cond_holds_congr_mem ..).mpr a.1, by simp [ofRData_toRData a.2.2.1, a.2]⟩)
  have hinv' u (h : Iw (ofRData w u)) (hc : gr u) v (hv : v ∈ (μ' u).support) : Inv' v :=
    let ⟨y, hy, he⟩ := (PMF.mem_support_map_iff ..).mp hv
    he ▸ lift (hinv_w _ h ((cond_holds_ofRData cond u).mpr hc) y hy)
  have hpe' u (h : Iw (ofRData w u)) (hc : gr u) : p_exit ≤ (μ' u).toOuterMeasure {v | ¬gr v} := by
    simpa [μ', gr, PMF.toOuterMeasure_map_apply, holds, toRData, Resizable.RData.toData,
      ← cond_holds_congr_mem] using hp_exit _ h.1 ((cond_holds_ofRData cond u).mpr hc)
  have hxw : LoopStateInv g Iw Qw x :=
    hx_inv.imp (fun h => ⟨h.1, h.2, hx⟩) (fun h => ⟨h.1, hfr h.1 (), hx⟩)
  have hiter (K : ℕ) : ∀ z, LoopStateInv g Iw Qw z → loopIter g μ_c K z = loopIter g μ_body K z :=
    Nat.rec (fun _ _ => by simp only [loopIter_zero]) (fun _ ihK => fun
      | _, .inl ⟨hc, hzw⟩ => by
        simp_rw [loopIter_succ, loopStep_of_holds hc, hstep hzw hc]
        exact bind_congr_on_support _ _ _ fun y hy => ihK y (hinv_w _ hzw hc y hy)
      | _, .inr ⟨hc, _⟩ => by simp_rw [loopIter_of_not_holds hc]) K
  have hmap : loopExit gr μ' (toRData x) = (loopExit g μ_body x).map toRData := by
    have hs₁ := hasSum_loopExitDensity hp_pos hinv_w (fun z h hc => hp_exit z h.1 hc) hxw
    have hsame : loopExit g μ_c x = loopExit g μ_body x := PMF.ext fun y => by
      have hk (K) := hiter K x hxw
      rw [loopExit_apply_of_hasSum (by simpa only [hk] using hs₁), loopExit_apply_of_hasSum hs₁]
      exact iSup_congr fun K => by rw [hk K]
    rw [← hsame, ← ofRData_toRData hx.1,
      loopExit_map (g := ofRData w) (cond_holds_ofRData cond) (fun _ _ => map_comp_rfl),
      ← map_comp_rfl]
    exact (PMF.map_id _).symm
  exact ⟨(Resizable.ExecRCodeDist.loop_geometric (Iw ∘ ofRData w) (Qw ∘ ofRData w) hp_pos hp_top
    (fun u h hc => (ih_body _ h.1 ((cond_holds_ofRData cond u).mpr hc) h.2).1)
    (fun u h hc => hB _ h.1 ((cond_holds_ofRData cond u).mpr hc)) hinv' hpe'
    (fun _ _ h => h.1) (lift hxw)).congr_dist hmap le_rfl, fun y hy =>
    (mem_support_loopExit hp_pos hinv_w (fun z h hc => hp_exit z h.1 hc) hxw hy).1.2.2⟩

/-- Reverse transport from `CodeExecDist` on `liftRCode c` back to `Resizable.ExecRCodeDist` with
identical expected step bound `T` and peak frontier bound `peakBound ()`, requiring only cell width
`w` and zeroed cells at or above the initial frontier, and preserving both invariants on
`μ.support`. -/
theorem codeExecDist_to_execRCodeDist {w : ℕ} {c : Resizable.RCode B r} {x : Data Unit r}
    {peakBound : Unit → ℕ} {T : ℝ≥0∞} {μ : PMF (Data Unit r)}
    (hw : (x.addressSpaces ()).width = w)
    (hz : ∀ a, (x.addressSpaces ()).frontier ≤ a → (x.addressSpaces ()).mem a = 0)
    (h : CodeExecDist w (liftRCode c) x peakBound T μ) :
    Resizable.ExecRCodeDist w c (toRData x) (μ.map toRData) T (peakBound ()) ∧
      ∀ y ∈ μ.support, (y.addressSpaces ()).width = w ∧
        ∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0 := by
  suffices ∀ {c₀ c x peakBound T μ}, c₀ = liftRCode c → Wf w x →
      CodeExecDist w c₀ x peakBound T μ →
      Resizable.ExecRCodeDist w c (toRData x) (μ.map toRData) T (peakBound ()) ∧
        ∀ y ∈ μ.support, Wf w y from this rfl ⟨hw, hz⟩ h
  intro c₀ c x peakBound T μ hc hx h
  induction h generalizing c with
  | of_codeExecPeak hd =>
    have hrd := codeExecPeak_to_rDemonicExec hx.1 hx.2 (hc ▸ hd) fun _ _ h _ _ => h.2 ()
    obtain ⟨z, ⟨⟨_, rfl, _⟩, hzz⟩, _⟩ := hrd.exists_post_frontier_le
    exact ⟨(PMF.pure_map toRData (ofRData w z)).symm ▸ Resizable.ExecRCodeDist.of_demonicExec
      (hrd.mono le_rfl fun _ ⟨⟨_, he, _⟩, _⟩ => congrArg toRData he),
      fun _ hy => (PMF.mem_support_pure_iff ..).mp hy ▸ ⟨rfl, hzz⟩⟩
  | rand hfr hfit =>
    cases c <;> cases hc
    exact ⟨(Resizable.ExecRCodeDist.rand (hfr ()) hfit).congr_dist map_comp_rfl le_rfl,
      fun _ hy => ((PMF.mem_support_map_iff ..).mp hy).elim fun _ ⟨_, he⟩ => he ▸ hx⟩
  | mono _ hT ih => exact ⟨(ih hc hx).1.mono hT, (ih hc hx).2⟩
  | seq _ _ ih₁ ih₂ =>
    cases c <;> cases hc
    exact bind_map_step (P := fun y T μ => Resizable.ExecRCodeDist w _ y μ T _) toRData (ofRData w)
      (fun _ hw => ofRData_toRData hw.1) (ih₁ rfl hx).2 (fun u hu => ih₂ u hu rfl)
      Resizable.ExecRCodeDist.congr_dist (ih₁ rfl hx).1.seq
  | branch_pos hcond _ ih =>
    cases c <;> cases hc
    exact ⟨.branch_pos ((cond_holds_congr_mem ..).mp hcond) (ih rfl hx).1, (ih rfl hx).2⟩
  | branch_neg hcond _ ih =>
    cases c <;> cases hc
    exact ⟨.branch_neg (mt (cond_holds_congr_mem ..).mpr hcond) (ih rfl hx).1, (ih rfl hx).2⟩
  | @loop_iter g _ _ _ _ _ _ _ hcond _ _ ihb ihl =>
    cases c <;> cases hc
    exact bind_map_step (P := fun y T μ => Resizable.ExecRCodeDist w (.loop g _) y μ T _)
      toRData (ofRData w) (fun _ hw => ofRData_toRData hw.1) (ihb rfl hx).2
      (fun u hu => ihl u hu rfl) Resizable.ExecRCodeDist.congr_dist
      (Resizable.ExecRCodeDist.loop_iter ((cond_holds_congr_mem ..).mp hcond) (ihb rfl hx).1)
  | @loopUntil_iter g _ _ _ _ _ _ _ hcond _ _ ihb ihl =>
    cases c <;> cases hc
    exact bind_map_step (P := fun y T μ => Resizable.ExecRCodeDist w (.loopUntil g _) y μ T _)
      toRData (ofRData w) (fun _ hw => ofRData_toRData hw.1) (ihb rfl hx).2
      (fun u hu => ihl u hu rfl) Resizable.ExecRCodeDist.congr_dist
      (Resizable.ExecRCodeDist.loopUntil_iter (mt (cond_holds_congr_mem ..).mpr hcond)
        (ihb rfl hx).1)
  | loop_geometric _ _ hp_pos _ hB hinv hp_exit hfr hx_inv ih_body =>
    cases c <;> cases hc
    exact loop_geometric_toRData hp_pos (fun z hIz hcz => ih_body z hIz hcz rfl)
      hB hinv hp_exit hfr hx_inv hx

end Cslib.WordRAM.AddressSpace

end
