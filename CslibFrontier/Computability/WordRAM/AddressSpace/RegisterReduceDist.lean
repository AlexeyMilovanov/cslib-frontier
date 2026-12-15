/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduce
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits

/-!
# Distributional 2-register reduction for address-space word RAMs

Lifts `Cslib.WordRAM.AddressSpace.CodeExecDist` along the `r`-to-`2` memory-parking compiler
`Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode`, preserving the fall-through distribution
under `PMF.map (emb t_park)`, scaling expected time by `dilation = 9`, and shifting pointwise peak
bounds with `shiftPeak r t_park`. Sequential composition and unrolled loops use
`CodeExecDist.lift_bind` with unconditional injectivity of `emb` and `embCond`; geometric `while`
loops use `CodeExecDist.loop_geometric_map` and require no finiteness guard on `p_exit`.

## Main results

* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode_execDist`: distributional simulation for
  `compileCode` with exact `μ.map (emb t_park)` output distribution and `dilation * T` expected
  steps.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClear_execDist`: variant appending
  `clearPrefix` to yield `μ.map (embCleared t_park)` in expected time `dilation * T + clearCost r`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Probability.PMF (LoopStateInv loopExit)

namespace Cslib.WordRAM.AddressSpace.RegisterReduce

open Cslib.WordRAM.RegisterReduce (exactAdditive condRegs)

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-! ## Lifting helpers -/

private def DistInv (w : ℕ) (t_park : ι) (peakBound : ι → ℕ) (x : Data ι r) : Prop :=
  OkState w t_park x ∧ ∀ t, (x.addressSpaces t).frontier ≤ peakBound t

private theorem of_eq_peak {w n : ℕ} {t_park : ι} {peakBound : ι → ℕ} {c : Code σ B 2}
    {x₀ y₀ : Data ι 2} {x : Data ι r} (hfr : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hp : CodeExecPeak w c x₀ (fun z pk => z = y₀ ∧
      pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) n) :
    CodeExecDist w c x₀ (shiftPeak r t_park peakBound) n (PMF.pure y₀) :=
  .of_codeExecPeak (hp.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun t => hpk ▸ shiftPeak_mono hfr t⟩) le_rfl)

private theorem of_lifted_peak {w n : ℕ} {t_park : ι} {peakBound : ι → ℕ} {c : Code σ B 2}
    {x₀ : Data ι 2} {y : Data ι r} {g : Data ι r → Data ι 2}
    (hp : CodeExecPeak w c x₀
      (LiftedPost w t_park (fun z pk => z = y ∧ ∀ t, pk t ≤ peakBound t) g) n) :
    CodeExecDist w c x₀ (shiftPeak r t_park peakBound) n ((PMF.pure y).map g) :=
  (CodeExecDist.of_codeExecPeak (y := g y) (hp.mono
    (fun _ _ ⟨_, _, ⟨hzy, hpkb⟩, _, _, hz, hpk⟩ =>
      ⟨hzy ▸ hz, fun t => hpk ▸ shiftPeak_mono hpkb t⟩) le_rfl)).congr_dist
    (PMF.pure_map g y).symm le_rfl

private theorem seq_det_suffix {α : Type*} {w n : ℕ} {peak' : ι → ℕ} {c₁ c₂ : Code σ B 2}
    {x₀ : Data ι 2} {T₁ : ℝ≥0∞} {μ : PMF α} {e₁ e₂ : α → Data ι 2}
    (he₁ : Function.Injective e₁)
    (h₁ : CodeExecDist w c₁ x₀ peak' T₁ (μ.map e₁))
    (h₂ : ∀ y ∈ μ.support, CodeExecDist w c₂ (e₁ y) peak' n (PMF.pure (e₂ y))) :
    CodeExecDist w (.seq c₁ c₂) x₀ peak' (T₁ + n) (μ.map e₂) := by
  obtain ⟨_, _, hstep, hdist, htime⟩ := CodeExecDist.lift_bind he₁.injOn e₂ (ν₂ := PMF.pure)
    (T₂' := fun _ => (n : ℝ≥0∞)) fun y hy => (h₂ y hy).congr_dist (PMF.pure_map e₂ y).symm le_rfl
  refine (h₁.seq hstep).congr_dist (by simpa only [PMF.bind_pure] using hdist) ?_
  rw [htime, Cslib.Probability.PMF.tsum_mul_const]

private theorem mul_geom_bound_le {B_body p_exit : ℝ≥0∞} :
    ((dilation : ℝ≥0∞) * B_body + 6 + 2) / p_exit + 2 + 6 ≤
      (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
  rw [add_assoc _ 2 6, mul_add, ← mul_div_assoc (dilation : ℝ≥0∞), mul_add]
  refine add_le_add (ENNReal.div_le_div_right ?_ p_exit) (by norm_num [dilation])
  rw [add_assoc]
  exact add_le_add le_rfl (by norm_num [dilation])

private theorem dist_wrapLoop {w : ℕ} {t_park : ι} {peakBound : ι → ℕ} {cond : Cond r}
    {loopC : Code σ B 2} {x : Data ι r} {μ : PMF (Data ι r)} {T' T₀ : ℝ≥0∞}
    (hr : Fits w r) (hx : DistInv w t_park peakBound x)
    (hT : T' + 6 ≤ (dilation : ℝ≥0∞) * T₀)
    (hsup : ∀ y ∈ μ.support, DistInv w t_park peakBound y)
    (hl : CodeExecDist w loopC (embCond t_park cond x) (shiftPeak r t_park peakBound) T'
      (μ.map (embCond t_park cond))) :
    CodeExecDist w (.seq (loadCond t_park cond) (.seq loopC clearScratch)) (emb t_park x)
      (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * T₀) (μ.map (emb t_park)) := by
  have hld := of_eq_peak (σ := σ) (B := B) (t_park := t_park) hx.2
    (loadCond_execPeak (c := cond) hr hx.1.1)
  have htail := seq_det_suffix (embCond_injective t_park cond) hl fun y hy =>
    of_eq_peak (hsup y hy).2 (clearScratch_execPeak (w := w) (t_park := t_park) (x := y))
  refine (hld.seq_pure htail).mono ?_
  rw [Nat.cast_ofNat, Nat.cast_ofNat]
  exact le_trans (le_of_eq (by ring)) hT

private theorem dist_branch_lift {w : ℕ} {t_park : ι} {peakBound : ι → ℕ} {cond : Cond r}
    {pos' neg' br' : Code σ B 2} {x : Data ι r} {μ : PMF (Data ι 2)} {T cost : ℝ≥0∞}
    (hr : Fits w r) (hx : DistInv w t_park peakBound x) (hc1 : 1 ≤ cost) (hc2 : cost ≤ 2)
    (hbr : CodeExecDist w br' (emb t_park x) (shiftPeak r t_park peakBound)
      ((dilation : ℝ≥0∞) * T) μ)
    (hctor : CodeExecDist w (.seq clearScratch br') (embCond t_park cond x)
      (shiftPeak r t_park peakBound) ((2 : ℕ) + (dilation : ℝ≥0∞) * T) μ →
      CodeExecDist w (.branch (condOp cond) pos' neg') (embCond t_park cond x)
        (shiftPeak r t_park peakBound) ((2 : ℕ) + (dilation : ℝ≥0∞) * T + cost) μ) :
    CodeExecDist w (.seq (loadCond t_park cond) (.branch (condOp cond) pos' neg')) (emb t_park x)
      (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * (T + cost)) μ := by
  have hld := of_eq_peak (σ := σ) (B := B) (t_park := t_park) hx.2
    (loadCond_execPeak (c := cond) hr hx.1.1)
  have hcs := of_eq_peak (σ := σ) (B := B) hx.2 (clearScratch_execPeak (w := w) (t_park := t_park)
    (x := x) (v0 := x.regs (condRegs cond).1) (v1 := x.regs (condRegs cond).2))
  refine (hld.seq_pure (hctor (hcs.seq_pure hbr))).mono ?_
  rw [mul_add, Nat.cast_ofNat, Nat.cast_ofNat]
  have hrew : (4 : ℝ≥0∞) + (2 + (dilation : ℝ≥0∞) * T + cost) =
      (dilation : ℝ≥0∞) * T + (6 + cost) := by ring
  rw [hrew]
  refine add_le_add le_rfl ?_
  calc (6 : ℝ≥0∞) + cost ≤ 6 + 2 := add_le_add le_rfl hc2
    _ ≤ (dilation : ℝ≥0∞) * 1 := by norm_num [dilation]
    _ ≤ (dilation : ℝ≥0∞) * cost := mul_le_mul_right hc1 _

private theorem dist_loopBody_lift {w : ℕ} {t_park : ι} {peakBound : ι → ℕ} {cond : Cond r}
    {body' : Code σ B 2} {x : Data ι r} {μ₁ : PMF (Data ι r)} {T₁ : ℝ≥0∞}
    (hr : Fits w r) (hx : DistInv w t_park peakBound x)
    (hcb : CodeExecDist w body' (emb t_park x) (shiftPeak r t_park peakBound)
      ((dilation : ℝ≥0∞) * T₁) (μ₁.map (emb t_park)))
    (hs₁ : ∀ y ∈ μ₁.support, DistInv w t_park peakBound y) :
    CodeExecDist w (compileLoopBody t_park cond body') (embCond t_park cond x)
      (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * T₁ + 6)
      (μ₁.map (embCond t_park cond)) := by
  have hcs := of_eq_peak (σ := σ) (B := B) hx.2 (clearScratch_execPeak (w := w) (t_park := t_park)
    (x := x) (v0 := x.regs (condRegs cond).1) (v1 := x.regs (condRegs cond).2))
  have htail := seq_det_suffix (emb_injective t_park) hcb fun y hy =>
    of_eq_peak (hs₁ y hy).2 (loadCond_execPeak (c := cond) hr (hs₁ y hy).1.1)
  refine (hcs.seq_pure htail).mono ?_
  rw [Nat.cast_ofNat, Nat.cast_ofNat]
  exact le_of_eq (by ring)

private theorem dist_loop_iter_lift {w : ℕ} {t_park : ι} {peakBound : ι → ℕ} {cond : Cond r}
    {body' loopC : Code σ B 2} {x : Data ι r}
    {μ₁ : PMF (Data ι r)} {μ₂ : Data ι r → PMF (Data ι r)} {T₁ : ℝ≥0∞} {T₂ : Data ι r → ℝ≥0∞}
    (hr : Fits w r) (hx : DistInv w t_park peakBound x)
    (hcb : CodeExecDist w body' (emb t_park x) (shiftPeak r t_park peakBound)
      ((dilation : ℝ≥0∞) * T₁) (μ₁.map (emb t_park)))
    (hs₁ : ∀ y ∈ μ₁.support, DistInv w t_park peakBound y)
    (ihl : ∀ y ∈ μ₁.support, ∃ T' : ℝ≥0∞, T' + 6 ≤ (dilation : ℝ≥0∞) * T₂ y ∧
      CodeExecDist w loopC (embCond t_park cond y) (shiftPeak r t_park peakBound) T'
        ((μ₂ y).map (embCond t_park cond)))
    (hs₂ : ∀ y ∈ μ₁.support, ∀ z ∈ (μ₂ y).support, DistInv w t_park peakBound z)
    (hctor : ∀ {μ₂' : Data ι 2 → PMF (Data ι 2)} {T₂' : Data ι 2 → ℝ≥0∞},
      CodeExecDist w (compileLoopBody t_park cond body') (embCond t_park cond x)
        (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * T₁ + 6)
        (μ₁.map (embCond t_park cond)) →
      (∀ z ∈ (μ₁.map (embCond t_park cond)).support,
        CodeExecDist w loopC z (shiftPeak r t_park peakBound) (T₂' z) (μ₂' z)) →
      CodeExecDist w loopC (embCond t_park cond x) (shiftPeak r t_park peakBound)
        (((dilation : ℝ≥0∞) * T₁ + 6) + 2 +
          ∑' z, (μ₁.map (embCond t_park cond)) z * T₂' z)
        ((μ₁.map (embCond t_park cond)).bind μ₂')) :
    (CodeExecDist w (.seq (loadCond t_park cond) (.seq loopC clearScratch)) (emb t_park x)
      (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y))
      ((μ₁.bind μ₂).map (emb t_park)) ∧
      ∀ z ∈ (μ₁.bind μ₂).support, DistInv w t_park peakBound z) ∧
    ∃ T' : ℝ≥0∞, T' + 6 ≤ (dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) ∧
      CodeExecDist w loopC (embCond t_park cond x) (shiftPeak r t_park peakBound) T'
        ((μ₁.bind μ₂).map (embCond t_park cond)) := by
  classical
  let eC := embCond (ι := ι) t_park cond
  let T2f (y : Data ι r) : ℝ≥0∞ := if hy : y ∈ μ₁.support then (ihl y hy).choose else 0
  have hbody := dist_loopBody_lift (cond := cond) hr hx hcb hs₁
  obtain ⟨_, _, hstep, hdist, htime⟩ := CodeExecDist.lift_bind (c := loopC) (ν₂ := μ₂) (T₂' := T2f)
    (embCond_injective (ι := ι) t_park cond).injOn eC fun y hy => by
      dsimp only [T2f]
      rw [dite_eq_left hy]
      exact (ihl y hy).choose_spec.2
  have hle : (∑' y, μ₁ y * T2f y) + 6 ≤ (dilation : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
    have ha1 := Cslib.Probability.PMF.tsum_mul_affine μ₁ T2f 1 6
    have ha2 := Cslib.Probability.PMF.tsum_mul_affine μ₁ T₂ (dilation : ℝ≥0∞) 0
    simp only [one_mul, add_zero] at ha1 ha2
    rw [← ha1, ← ha2]
    exact Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => by
      simp only [T2f, hy, ↓reduceDIte]
      exact (ihl y hy).choose_spec.1
  have hbd : ((dilation : ℝ≥0∞) * T₁ + 6 + 2 + ∑' y, μ₁ y * T2f y) + 6 ≤
      (dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := by
    rw [mul_add, mul_add]
    have hrew : ((dilation : ℝ≥0∞) * T₁ + 6 + 2 + ∑' y, μ₁ y * T2f y) + 6 =
        (dilation : ℝ≥0∞) * T₁ + 8 + ((∑' y, μ₁ y * T2f y) + 6) := by ring
    rw [hrew]
    exact add_le_add (add_le_add le_rfl (by norm_num [dilation])) hle
  have hin := (hctor hbody hstep).congr_dist hdist (by rw [htime])
  have hsup z hz := ((PMF.mem_support_bind_iff ..).mp hz).elim fun y ⟨hy, hyz⟩ => hs₂ y hy z hyz
  exact ⟨⟨dist_wrapLoop hr hx hbd hsup hin, hsup⟩, _, hbd, hin⟩

private abbrev DistFullSpec (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) (x : Data ι r) (peakBound : ι → ℕ)
    (T : ℝ≥0∞) (μ : PMF (Data ι r)) : Prop :=
  (CodeExecDist w (compileCode t_park hwp φ c) (emb t_park x) (shiftPeak r t_park peakBound)
    ((dilation : ℝ≥0∞) * T) (μ.map (emb t_park)) ∧
    ∀ y ∈ μ.support, DistInv w t_park peakBound y) ∧
  match c with
  | Cslib.Program.Code.loop cond body => ∃ T' : ℝ≥0∞, T' + 6 ≤ (dilation : ℝ≥0∞) * T ∧
    CodeExecDist w
      (.loop (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
      (embCond t_park cond x) (shiftPeak r t_park peakBound) T'
      (μ.map (embCond t_park cond))
  | Cslib.Program.Code.loopUntil cond body => ∃ T' : ℝ≥0∞, T' + 6 ≤ (dilation : ℝ≥0∞) * T ∧
    CodeExecDist w
      (.loopUntil (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
      (embCond t_park cond x) (shiftPeak r t_park peakBound) T'
      (μ.map (embCond t_park cond))
  | _ => True

private theorem dist_of_peak_case {w n : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {c : Code σ B r} {x y : Data ι r} {peakBound : ι → ℕ}
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (peakBound t_park + r))
    (hok : OkState w t_park x)
    (hd : CodeExecPeak w c x (fun z pk => z = y ∧ ∀ t, pk t ≤ peakBound t) n) :
    DistFullSpec w t_park hwp φ c x peakBound n (PMF.pure y) := by
  have hpL : ∀ (z : Data ι r) (pk : ι → ℕ),
      (z = y ∧ ∀ t, pk t ≤ peakBound t) → pk t_park ≤ peakBound t_park :=
    fun _ _ hp => hp.2 t_park
  have ho := compileCode_execPeak_lifted t_park hwp φ hArity hfit hok hd hpL
  obtain ⟨_, _, _, _, ⟨hzy, hpkb⟩, hfy, hoky, _, _⟩ := ho.exists_post
  have hydi : DistInv w t_park peakBound y :=
    hzy ▸ ⟨hoky, fun t => (hfy t).trans (hpkb t)⟩
  have hsub (hn : 1 ≤ n) : ((dilation * n - 6 : ℕ) : ℝ≥0∞) + 6 ≤ (dilation : ℝ≥0∞) * n := by
    have : dilation * n - 6 + 6 ≤ dilation * n := by
      dsimp only [dilation]
      omega
    exact_mod_cast this
  refine ⟨⟨(of_lifted_peak ho).congr_dist rfl (by rw [Nat.cast_mul]),
      fun _ hz => (PMF.mem_support_pure_iff ..).mp hz ▸ hydi⟩, ?_⟩
  cases c with
  | loop =>
    obtain ⟨hn, hlp⟩ := compileLoop_execPeak t_park hwp φ hArity hfit hok hd hpL
    exact ⟨_, hsub hn, of_lifted_peak hlp⟩
  | loopUntil =>
    obtain ⟨hn, hlp⟩ := compileLoopUntil_execPeak t_park hwp φ hArity hfit hok hd hpL
    exact ⟨_, hsub hn, of_lifted_peak hlp⟩
  | _ => trivial

private theorem dist_rand_case {w : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {dst src : Fin r} {x : Data ι r} {peakBound : ι → ℕ}
    (hr : Fits w r) (hok : OkState w t_park x)
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t) (hf : Fits w (x.regs src)) :
    DistFullSpec w t_park hwp φ (.rand dst src) x peakBound 1
      ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) := by
  have h1 := of_eq_peak (σ := σ) (B := B) (t_park := t_park) hfr
    (loadReg_r0_execPeak (j := src) hr hf)
  let step (v : ℕ) : Data ι 2 := embWith t_park v 0 x
  have hfr' : ∀ t, ((step (x.regs src)).addressSpaces t).frontier ≤
      shiftPeak r t_park peakBound t := fun t => by
    rw [embWith_frontier]
    exact shiftPeak_mono hfr t
  have h2 : CodeExecDist (σ := σ) (B := B) w (.rand r0 r0) (step (x.regs src))
      (shiftPeak r t_park peakBound) 1
      ((ProbComp.unifFin (x.regs src)).eval.map fun k => step k.val) :=
    (CodeExecDist.rand (dst := r0) (src := r0) hfr' hf).congr_dist
      (congrArg (PMF.map · _) (funext fun _ => set_embWith_r0)) le_rfl
  have h23 := seq_det_suffix (e₁ := fun k : Fin (x.regs src + 1) => step k.val)
    (e₂ := fun k => emb t_park (x.set dst k.val))
    (fun a b he => Fin.ext (by
      simpa [step, embWith, r0] using congrArg (fun d : Data ι 2 => d.regs r0) he)) h2
    fun k _ => of_eq_peak hfr
      (storeAndClear_execPeak (hwp := hwp) (d := dst) hr (by fits [k.isLt]) hok.2)
  refine ⟨⟨(h1.seq_pure h23).congr_dist (PMF.map_comp ..).symm (by norm_num [dilation]),
    fun _ hz => ?_⟩, trivial⟩
  obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  have hkv : Fits w k.val := by fits [k.isLt]
  refine ⟨⟨fun j => ?_, hok.2⟩, hfr⟩
  by_cases hj : j = dst <;> simp [Data.set, hj, hkv, hok.1 j]

private theorem dist_seq_case {w : ℕ} {t_park : ι} {peakBound : ι → ℕ} {c₁ c₂ : Code σ B 2}
    {x : Data ι r} {T₁ : ℝ≥0∞} {T₂ : Data ι r → ℝ≥0∞}
    {μ₁ : PMF (Data ι r)} {μ₂ : Data ι r → PMF (Data ι r)}
    (hc₁ : CodeExecDist w c₁ (emb t_park x) (shiftPeak r t_park peakBound)
      ((dilation : ℝ≥0∞) * T₁) (μ₁.map (emb t_park)))
    (hs₁ : ∀ y ∈ μ₁.support, DistInv w t_park peakBound y)
    (ih₂ : ∀ y ∈ μ₁.support, OkState w t_park y →
      CodeExecDist w c₂ (emb t_park y) (shiftPeak r t_park peakBound)
        ((dilation : ℝ≥0∞) * T₂ y) ((μ₂ y).map (emb t_park)) ∧
      ∀ z ∈ (μ₂ y).support, DistInv w t_park peakBound z) :
    CodeExecDist w (.seq c₁ c₂) (emb t_park x) (shiftPeak r t_park peakBound)
      ((dilation : ℝ≥0∞) * (T₁ + ∑' y, μ₁ y * T₂ y)) ((μ₁.bind μ₂).map (emb t_park)) ∧
    ∀ z ∈ (μ₁.bind μ₂).support, DistInv w t_park peakBound z := by
  obtain ⟨_, _, hstep, hdist, htime⟩ := CodeExecDist.lift_bind
    (emb_injective (ι := ι) (r := r) t_park).injOn (emb t_park)
    (T₂' := fun y => (dilation : ℝ≥0∞) * T₂ y) fun y hy => (ih₂ y hy (hs₁ y hy).1).1
  refine ⟨(hc₁.seq hstep).congr_dist hdist (le_of_eq ?_), fun z hz => ?_⟩
  · rw [htime, mul_add]
    simpa only [add_zero] using congrArg (_ + ·)
      (Cslib.Probability.PMF.tsum_mul_affine μ₁ T₂ (dilation : ℝ≥0∞) 0)
  · obtain ⟨y, hy, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih₂ y hy (hs₁ y hy).1).2 z hyz

private theorem dist_geom_case {w : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {cond : Cond r} {body : Code σ B r} {peakBound : ι → ℕ}
    {I Q : Data ι r → Prop} {μ_b : Data ι r → PMF (Data ι r)} {T_b : Data ι r → ℝ≥0∞}
    {B_b p_exit : ℝ≥0∞} {x : Data ι r} (hr : Fits w r) (hok : OkState w t_park x)
    (hp_pos : 0 < p_exit)
    (hb : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
      CodeExecDist w body z peakBound (T_b z) (μ_b z))
    (hB : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → T_b z ≤ B_b)
    (hinv : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → ∀ u ∈ (μ_b z).support,
      LoopStateInv (fun v : Data ι r => cond.Holds ⟨v.regs, fun _ => 0⟩) I Q u)
    (hp_ex : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
      p_exit ≤ (μ_b z).toOuterMeasure {u : Data ι r | ¬cond.Holds ⟨u.regs, fun _ => 0⟩})
    (hfr : ¬cond.Holds ⟨x.regs, fun _ => 0⟩ → ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hx : LoopStateInv (fun v : Data ι r => cond.Holds ⟨v.regs, fun _ => 0⟩) I Q x)
    (ih_b : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → OkState w t_park z →
      CodeExecDist w (compileCode t_park hwp φ body) (emb t_park z)
        (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * T_b z) ((μ_b z).map (emb t_park)) ∧
      ∀ u ∈ (μ_b z).support, DistInv w t_park peakBound u) :
    DistFullSpec w t_park hwp φ (.loop cond body) x peakBound ((B_b + 2) / p_exit + 2)
      (loopExit (fun v : Data ι r => cond.Holds ⟨v.regs, fun _ => 0⟩) μ_b x) := by
  have hxdi : DistInv w t_park peakBound x :=
    ⟨hok, hx.elim (fun h => (hb x h.2 h.1).frontier_le) (fun h => hfr h.1)⟩
  obtain ⟨hin, hsup⟩ := CodeExecDist.loop_geometric_map (cond := condOp cond)
    (body := compileLoopBody t_park cond (compileCode t_park hwp φ body))
    (peakBound := shiftPeak r t_park peakBound)
    (embCond t_park cond) (DistInv w t_park peakBound) I Q
    (embCond_injective (ι := ι) t_park cond).injOn
    (fun z _ => condOp_holds t_park cond z) hp_pos
    (T_b := fun z => (dilation : ℝ≥0∞) * T_b z + 6)
    (B_body := (dilation : ℝ≥0∞) * B_b + 6)
    (fun z hIz hcz hzdi =>
      let ⟨hcb, hsb⟩ := ih_b z hIz hcz hzdi.1
      dist_loopBody_lift hr hzdi hcb hsb)
    (fun z hIz hcz _ => add_le_add (mul_le_mul_right (hB z hIz hcz) _) le_rfl)
    (fun z hI hc _ => hinv z hI hc) (fun z hI hc hiz => (ih_b z hI hc hiz.1).2)
    (fun z hI hc _ => hp_ex z hI hc)
    (fun hcx t => by
      rw [embCond, embWith_frontier]
      exact shiftPeak_mono (hfr hcx) t) hx hxdi
  exact ⟨⟨dist_wrapLoop hr hxdi mul_geom_bound_le hsup hin, hsup⟩, _, mul_geom_bound_le, hin⟩

private theorem compileCode_execDist_full {w : ℕ} {t_park : ι}
    {hwp : (σ t_park).canWrite = true} {φ : exactAdditive.Simulates B}
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
    {T : ℝ≥0∞} {μ : PMF (Data ι r)} (h : CodeExecDist w c x peakBound T μ)
    (hfit : Fits w (peakBound t_park + r)) (hok : OkState w t_park x) :
    DistFullSpec w t_park hwp φ c x peakBound T μ := by
  have hr : Fits w r := by fits
  induction h with
  | of_codeExecPeak hd => exact dist_of_peak_case hArity hfit hok hd
  | rand hfr hf => exact dist_rand_case hr hok hfr hf
  | @mono c _ _ _ _ _ _ hT ih =>
    obtain ⟨⟨ho, hs⟩, hin⟩ := ih hfit hok
    have hm := mul_le_mul_right hT (dilation : ℝ≥0∞)
    refine ⟨⟨ho.mono hm, hs⟩, ?_⟩
    cases c with
    | loop | loopUntil => exact hin.imp fun _ ⟨hT', hd⟩ => ⟨hT'.trans hm, hd⟩
    | _ => trivial
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hs₁⟩ := (ih₁ hfit hok).1
    exact ⟨dist_seq_case hc₁ hs₁ fun y hy hoky => (ih₂ y hy hfit hoky).1, trivial⟩
  | branch_pos hcd hb ih =>
    obtain ⟨ho, hs⟩ := (ih hfit hok).1
    exact ⟨⟨dist_branch_lift hr ⟨hok, hb.frontier_le⟩ le_rfl (by norm_num) ho
      (·.branch_pos ((condOp_holds ..).mpr hcd)), hs⟩, trivial⟩
  | branch_neg hcd hb ih =>
    obtain ⟨ho, hs⟩ := (ih hfit hok).1
    exact ⟨⟨dist_branch_lift hr ⟨hok, hb.frontier_le⟩ (by norm_num) le_rfl ho
      (·.branch_neg (mt (condOp_holds ..).mp hcd)), hs⟩, trivial⟩
  | loop_iter hcd hb _ ihb ihl =>
    obtain ⟨hcb, hs₁⟩ := (ihb hfit hok).1
    exact dist_loop_iter_lift hr ⟨hok, hb.frontier_le⟩ hcb hs₁
      (fun y hy => (ihl y hy hfit (hs₁ y hy).1).2)
      (fun y hy => (ihl y hy hfit (hs₁ y hy).1).1.2)
      (·.loop_iter ((condOp_holds ..).mpr hcd) ·)
  | loopUntil_iter hcd hb _ ihb ihl =>
    obtain ⟨hcb, hs₁⟩ := (ihb hfit hok).1
    exact dist_loop_iter_lift hr ⟨hok, hb.frontier_le⟩ hcb hs₁
      (fun y hy => (ihl y hy hfit (hs₁ y hy).1).2)
      (fun y hy => (ihl y hy hfit (hs₁ y hy).1).1.2)
      (·.loopUntil_iter (mt (condOp_holds ..).mp hcd) ·)
  | loop_geometric _ _ hp_pos hb hB hinv hp_ex hfr hx ih_b =>
    exact dist_geom_case hr hok hp_pos hb hB hinv hp_ex hfr hx
      fun z hIz hcz hokz => (ih_b z hIz hcz hfit hokz).1

/-! ## Main distributional simulation theorems -/

/-- `CodeExecDist` simulation for `compileCode`: exact distribution preservation under
`emb t_park`, at most `dilation * T` expected steps, and `shiftPeak` peak bounds. -/
theorem compileCode_execDist {w : ℕ} (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ} {T : ℝ≥0∞} {μ : PMF (Data ι r)}
    (hfit : Fits w (peakBound t_park + r))
    (hregs : ∀ j, Fits w (x.regs j)) (hwid : w ≤ (x.addressSpaces t_park).width)
    (hc : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w (compileCode t_park hwp φ c) (emb t_park x) (shiftPeak r t_park peakBound)
      ((dilation : ℝ≥0∞) * T) (μ.map (emb t_park)) :=
  (compileCode_execDist_full hArity hc hfit ⟨hregs, hwid⟩).1.1

/-- `CodeExecDist` simulation for `compileWithClear`, zeroing parked slots `[0, r)` on exit. -/
theorem compileWithClear_execDist {w : ℕ} (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ} {T : ℝ≥0∞} {μ : PMF (Data ι r)}
    (hfit : Fits w (peakBound t_park + r))
    (hregs : ∀ j, Fits w (x.regs j)) (hwid : w ≤ (x.addressSpaces t_park).width)
    (hc : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w (compileWithClear t_park hwp φ c) (emb t_park x)
      (shiftPeak r t_park peakBound) ((dilation : ℝ≥0∞) * T + clearCost r)
      (μ.map (embCleared t_park)) := by
  have hr : Fits w r := by fits
  obtain ⟨hrun, hsup⟩ := (compileCode_execDist_full (hwp := hwp) (φ := φ) hArity hc hfit
    ⟨hregs, hwid⟩).1
  exact seq_det_suffix (emb_injective t_park) hrun fun y hy =>
    of_eq_peak (hsup y hy).2 (clearPrefix_execPeak t_park hwp hr y)

/-! ## Examples -/

section Examples

open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)

-- Non-vacuity witness: compiling `const; rand` with nontrivial sampling bound `5` at `r = 3, w = 4`
-- followed by `clearPrefix` yields a `μ` whose support has cleared scratch and `3`-cell frontier.
private example :
    let σ₀ : AddressSpaceSig Unit := fun _ => .readWrite .fixed
    let x₀ : Data Unit 3 := Data.init (fun _ => AddressSpace.empty 4)
    let c₀ : Code σ₀ .exact 3 := .seq (.op (.const 1 5)) (.rand (0 : Fin 3) 1)
    ∃ μ : PMF (Data Unit 2),
      CodeExecDist (σ := σ₀) (B := .exact) 4
        (compileWithClear () rfl exactAdditiveSimExact c₀)
        (emb () x₀) (fun _ => 3) ((dilation : ℝ≥0∞) * 2 + clearCost 3) μ ∧
      ∀ z ∈ μ.support, z.regs = ![0, 0] ∧ (z.addressSpaces ()).frontier = 3 := by
  intro σ₀ x₀ c₀
  have h5 : Fits 4 5 := by decide
  have hc1 : CodeExecDist (σ := σ₀) (B := .exact) 4 (.op (.const (1 : Fin 3) 5)) x₀ (fun _ => 0)
      (1 : ℕ) (PMF.pure (x₀.set 1 5)) :=
    .of_codeExecPeak (.op (Data.put_eq_some.mpr ⟨h5, rfl⟩) ⟨rfl, fun _ => by simp [x₀, Data.init,
      Data.set, AddressSpace.empty]⟩)
  have hc2 : CodeExecDist (σ := σ₀) (B := .exact) 4 (.rand (0 : Fin 3) 1) (x₀.set 1 5)
      (fun _ => 0) 1 _ :=
    .rand (fun _ => le_rfl) (by simpa [Data.set] using h5)
  have hsrc : CodeExecDist (σ := σ₀) (B := .exact) 4 c₀ x₀ (fun _ => 0) 2 _ :=
    (hc1.seq_pure hc2).mono (by norm_num)
  refine ⟨_, compileWithClear_execDist () rfl exactAdditiveSimExact arity_le_two_exact
    (by decide : Fits 4 (0 + 3)) (fun _ => fits_zero 4) le_rfl hsrc, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact ⟨rfl, rfl⟩

end Examples

end Cslib.WordRAM.AddressSpace.RegisterReduce

end
