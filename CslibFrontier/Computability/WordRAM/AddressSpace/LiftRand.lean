/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SuppCases

/-!
# Lifting bounded randomized word-RAM executions into address-space word RAMs

This module lifts frontier-bounded exact randomized executions (`ExecRandBounded`) and
compositional distributional executions (`ExecCodeDistBounded`, including `loopUntil_iter` and
unbounded `loop_geometric`) of flat-memory structured `Cslib.WordRAM.Code` into
`Cslib.WordRAM.AddressSpace.CodeExecDist` on `Code.ofCode t ht c` for any writable port `t` of
width at least `w` whose frontier bounds the accessed region, with `peakBound` dominating the entry
frontiers pointwise and output distribution mapped through `Data.embedWordRAM t x`. All theorems
are universe-polymorphic over `ι : Type*`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecDist.of_execRandBounded`: lifting of `ExecRandBounded` into
  `CodeExecDist`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.of_execCodeDistBounded`: lifting of
  `ExecCodeDistBounded` into `CodeExecDist` via `lift_bind` and `loop_geometric_map`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private abbrev FitsBelow (w L : ℕ) (u : WordRAM.Data r) : Prop :=
  (∀ i, Fits w (u.regs i)) ∧ ∀ a < L, Fits w (u.mem a)

private theorem execRandBounded_fits {w L : ℕ} {c : WordRAM.Code B r} {u : WordRAM.Data r}
    {m : ProbComp (WordRAM.Data r × ℕ)} (h : ExecRandBounded w L c u m)
    (hu : FitsBelow w L u) : ∀ z ∈ m.support, FitsBelow w L z.1 := by
  induction h with
  | skip | loop_exit _ | loopUntil_exit _ =>
    intro z hz
    supp_cases hz
    exact hu
  | op hb he =>
    intro z hz
    supp_cases hz
    exact eval_fits_of_boundedAccess hu.1 hu.2 hb he
  | @rand dst src _ hfit =>
    intro z hz
    supp_cases hz with ⟨k, rfl⟩
    refine ⟨fun i => ?_, hu.2⟩
    rcases eq_or_ne i dst with rfl | hid
    · simpa using hfit.of_le (Nat.le_of_lt_succ k.isLt)
    · simpa [Function.update_of_ne hid] using hu.1 i
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro z hz
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact ih₂ z₁ hz₁ (ih₁ hu z₁ hz₁) z₂ hz₂
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    intro z hz
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact ih hu z₀ hz₀

private theorem of_execRandBounded_bind [DecidableEq ι] {w L extra : ℕ}
    {t : ι} {c' : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
    {m₁ : ProbComp (WordRAM.Data r × ℕ)} {m₂ : WordRAM.Data r → ProbComp (WordRAM.Data r × ℕ)}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : w ≤ (x.addressSpaces t).width) (hL : L ≤ (x.addressSpaces t).frontier)
    (hfb : ∀ z₁ ∈ m₁.support, FitsBelow w L z₁.1)
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ {x' : Data ι r},
      (∀ i, (x'.addressSpaces i).frontier ≤ peakBound i) →
      w ≤ (x'.addressSpaces t).width → L ≤ (x'.addressSpaces t).frontier →
      (∀ i, Fits w (x'.regs i)) → (∀ a < L, Fits w ((x'.addressSpaces t).mem a)) →
      x'.toWordRAMData t = z₁.1 →
      CodeExecDist w c' x' peakBound (ProbComp.expect (m₂ z₁.1) fun z => (z.2 : ℝ≥0∞))
        ((m₂ z₁.1).eval.map fun z => x'.embedWordRAM t z.1)) :
    let lift (z : WordRAM.Data r × ℕ) : Data ι r := x.embedWordRAM t z.1
    let μ₂ (u : Data ι r) : PMF (Data ι r) := (m₂ (u.toWordRAMData t)).eval.map lift
    let T₂ (u : Data ι r) : ℝ≥0∞ :=
      ProbComp.expect (m₂ (u.toWordRAMData t)) fun z => (z.2 : ℝ≥0∞)
    (∀ u ∈ (m₁.eval.map lift).support, CodeExecDist w c' u peakBound (T₂ u) (μ₂ u)) ∧
      (m₁.eval.map lift).bind μ₂ =
        ((do
          let z₁ ← m₁
          let z₂ ← m₂ z₁.1
          pure (z₂.1, z₁.2 + z₂.2 + extra)).eval.map lift) ∧
      (ProbComp.expect m₁ fun z => (z.2 : ℝ≥0∞)) + extra +
          (∑' u, (m₁.eval.map lift) u * T₂ u) =
        ProbComp.expect (do
          let z₁ ← m₁
          let z₂ ← m₂ z₁.1
          pure (z₂.1, z₁.2 + z₂.2 + extra)) fun z => (z.2 : ℝ≥0∞) := by
  refine ⟨fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨z₁, hz₁', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
    have hz₁ : z₁ ∈ m₁.support := ProbComp.support_eval m₁ ▸ hz₁'
    have hr := ih₂ z₁ hz₁ (x' := x.embedWordRAM t z₁.1) (by simpa using hfr) (by simp [hw])
      (by simp [hL]) (hfb z₁ hz₁).1 (fun a ha => by simpa using (hfb z₁ hz₁).2 a ha)
      (Data.toWordRAMData_embedWordRAM t x z₁.1)
    simpa only [Data.toWordRAMData_embedWordRAM, Data.embedWordRAM_embedWordRAM] using hr
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
      Function.comp_def, Data.toWordRAMData_embedWordRAM]
    rfl
  · simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
      ProbComp.expect_const]
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp only [Data.toWordRAMData_embedWordRAM]
    change (ProbComp.expect m₁ fun z => (z.2 : ℝ≥0∞)) + extra +
        (ProbComp.expect m₁ fun a => ProbComp.expect (m₂ a.1) fun z => (z.2 : ℝ≥0∞)) = _
    ac_rfl

namespace CodeExecDist

/-- Lift a frontier-bounded randomized execution on `x.toWordRAMData t` into `CodeExecDist` on
`Code.ofCode t ht c` with unchanged per-port widths and frontiers. -/
theorem of_execRandBounded [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {peakBound : ι → ℕ} {m : ProbComp (WordRAM.Data r × ℕ)}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecRandBounded w L c (x.toWordRAMData t) m) :
    CodeExecDist w (Code.ofCode t ht c) x peakBound
      (ProbComp.expect m fun z => (z.2 : ℝ≥0∞))
      (m.eval.map fun z => x.embedWordRAM t z.1) := by
  generalize hx₀ : x.toWordRAMData t = u at h
  induction h generalizing x with subst hx₀
  | op hb he =>
    exact (of_codeExecPeak (.op (liftSingleOp_eval hw hL hregs hmem hb he) ⟨rfl, hfr⟩)).congr_dist
      (by simp [ProbComp.eval_pure]) (by simp [ProbComp.expect_pure])
  | @rand dst src _ hfit =>
    refine (CodeExecDist.rand (dst := dst) (src := src) hfr hfit).congr_dist ?_
      (by simp [ProbComp.expect_map])
    simp only [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map,
      Data.embedWordRAM_set, Data.embedWordRAM_toWordRAMData]
    rfl
  | seq h₁ _ ih₁ ih₂ =>
    obtain ⟨hcont, hμ, hT⟩ := of_execRandBounded_bind (extra := 0) hfr hw hL
      (execRandBounded_fits h₁ ⟨hregs, hmem⟩) @ih₂
    simp only [CharP.cast_eq_zero, add_zero] at hμ hT
    exact ((ih₁ hfr hw hL hregs hmem rfl).seq hcont).congr_dist hμ hT.le
  | branch_pos hc _ ih | branch_neg hc _ ih =>
    first
      | refine (branch_pos ((cond_holds_congr_mem _ _ _).mpr hc)
          (ih hfr hw hL hregs hmem rfl)).congr_dist ?_ ?_
      | refine (branch_neg (mt (cond_holds_congr_mem _ _ _).mp hc)
          (ih hfr hw hL hregs hmem rfl)).congr_dist ?_ ?_
    · simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    · simp [ProbComp.expect_map, ProbComp.expect_add]
  | skip | loop_exit hc | loopUntil_exit hc =>
    first
      | refine (of_codeExecPeak (.skip ⟨rfl, hfr⟩)).congr_dist ?_ ?_
      | refine (loop_exit hfr (mt (cond_holds_congr_mem _ _ _).mp hc)).congr_dist ?_ ?_
      | refine (loopUntil_exit hfr ((cond_holds_congr_mem _ _ _).mpr hc)).congr_dist ?_ ?_
    · simp [ProbComp.eval_pure]
    · simp [ProbComp.expect_pure]
  | loop_iter hc h₁ _ ih₁ ih₂ | loopUntil_iter hc h₁ _ ih₁ ih₂ =>
    obtain ⟨hcont, hμ, hT⟩ := of_execRandBounded_bind (extra := 2) hfr hw hL
      (execRandBounded_fits h₁ ⟨hregs, hmem⟩) @ih₂
    simp only [Nat.cast_ofNat] at hT
    first
      | exact ((ih₁ hfr hw hL hregs hmem rfl).loop_iter
          ((cond_holds_congr_mem _ _ _).mpr hc) hcont).congr_dist hμ hT.le
      | exact ((ih₁ hfr hw hL hregs hmem rfl).loopUntil_iter
          (mt (cond_holds_congr_mem _ _ _).mp hc) hcont).congr_dist hμ hT.le

private theorem of_execCodeDistBounded_aux [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {base : Data ι r} {u : WordRAM.Data r} {peakBound : ι → ℕ}
    {μ : PMF (WordRAM.Data r)} {T : ℝ≥0∞}
    (hfr : ∀ i, (base.addressSpaces i).frontier ≤ peakBound i)
    (hw : w ≤ (base.addressSpaces t).width)
    (hL : L ≤ (base.addressSpaces t).frontier)
    (hu : FitsBelow w L u)
    (h : ExecCodeDistBounded w L c u μ T) :
    CodeExecDist w (Code.ofCode t ht c) (base.embedWordRAM t u) peakBound T
      (μ.map (base.embedWordRAM t)) ∧ ∀ y ∈ μ.support, FitsBelow w L y := by
  have hemb := Data.embedWordRAM_injective t base
  have hcond (cd : Cond r) (v : WordRAM.Data r) :
      cd.Holds ⟨(base.embedWordRAM t v).regs, fun _ => 0⟩ ↔ cd.Holds v :=
    cond_holds_congr_mem cd v.regs v.mem
  have hbind {c' : Code σ B r} {μ₁ : PMF (WordRAM.Data r)}
      {μ₂ : WordRAM.Data r → PMF (WordRAM.Data r)} {T₂ : WordRAM.Data r → ℝ≥0∞}
      (hf₁ : ∀ y ∈ μ₁.support, FitsBelow w L y)
      (ih₂ : ∀ y ∈ μ₁.support, FitsBelow w L y →
        CodeExecDist w c' (base.embedWordRAM t y) peakBound (T₂ y)
          ((μ₂ y).map (base.embedWordRAM t)) ∧
        ∀ z ∈ (μ₂ y).support, FitsBelow w L z) :=
    And.intro
      (lift_bind hemb.injOn (base.embedWordRAM t) fun y hy => (ih₂ y hy (hf₁ y hy)).1)
      (fun z hz => let ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        (ih₂ y hy (hf₁ y hy)).2 z hzy)
  induction h with
  | @of_execRand _ u₀ m hm =>
    refine ⟨(of_execRandBounded (L := L) (x := base.embedWordRAM t u₀) ht (by simpa using hfr)
        (by simp [hw]) (by simp [hL]) hu.1 (fun a ha => by simpa using hu.2 a ha)
        (by simpa using hm)).congr_dist ?_ le_rfl, fun y hy => ?_⟩
    · simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, Data.embedWordRAM_embedWordRAM]
    · rw [ProbComp.support_eval] at hy
      supp_cases hy with ⟨z, hz, rfl⟩
      exact execRandBounded_fits hm hu z hz
  | mono _ hle ih => exact ⟨(ih hu).1.mono hle, (ih hu).2⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨⟨_, _, hcont, hμ, hT⟩, hf₂⟩ := hbind (ih₁ hu).2 ih₂
    exact ⟨((ih₁ hu).1.seq hcont).congr_dist hμ (by rw [hT]), hf₂⟩
  | branch_pos hc _ ih => exact ⟨.branch_pos ((hcond _ _).mpr hc) (ih hu).1, (ih hu).2⟩
  | branch_neg hc _ ih => exact ⟨.branch_neg (mt (hcond _ _).mp hc) (ih hu).1, (ih hu).2⟩
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨⟨_, _, hcont, hμ, hT⟩, hf₂⟩ := hbind (ihb hu).2 ihl
    exact ⟨((ihb hu).1.loop_iter ((hcond _ _).mpr hc) hcont).congr_dist hμ (by rw [hT]), hf₂⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨⟨_, _, hcont, hμ, hT⟩, hf₂⟩ := hbind (ihb hu).2 ihl
    exact ⟨((ihb hu).1.loopUntil_iter (mt (hcond _ _).mp hc) hcont).congr_dist hμ (by rw [hT]),
      hf₂⟩
  | loop_geometric I Q hp_pos _ _ hB hinv hp_exit hx_inv ihb =>
    exact loop_geometric_map (base.embedWordRAM t) (FitsBelow w L) I Q hemb.injOn
      (fun z _ => hcond _ z) hp_pos (fun z hI hc hz => (ihb z hI hc hz).1)
      (fun z hI hc _ => hB z hI hc) (fun z hI hc _ => hinv z hI hc)
      (fun z hI hc hz => (ihb z hI hc hz).2) (fun z hI hc _ => hp_exit z hI hc)
      (fun _ => by simpa using hfr) hx_inv hu

/-- Lift a frontier-bounded compositional distributional execution on `x.toWordRAMData t` into
`CodeExecDist` on `Code.ofCode t ht c` with post-distribution `μ.map (x.embedWordRAM t)`. -/
theorem of_execCodeDistBounded [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {peakBound : ι → ℕ} {μ : PMF (WordRAM.Data r)} {T : ℝ≥0∞}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecCodeDistBounded w L c (x.toWordRAMData t) μ T) :
    CodeExecDist w (Code.ofCode t ht c) x peakBound T (μ.map (x.embedWordRAM t)) := by
  simpa only [Data.embedWordRAM_toWordRAMData] using
    (of_execCodeDistBounded_aux (base := x) ht hfr hw hL ⟨hregs, hmem⟩ h).1

end CodeExecDist

end Cslib.WordRAM.AddressSpace

end
