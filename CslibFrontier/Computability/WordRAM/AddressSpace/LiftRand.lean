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

/-!
# Lifting bounded randomized word-RAM executions into address-space word RAMs

This module lifts frontier-bounded compositional distributional executions (`ExecCodeDistBounded`,
including `loopUntil_iter` and unbounded `loop_geometric`) and exact randomized executions
(`ExecRandBounded`) of flat-memory structured `Cslib.WordRAM.Code` into
`Cslib.WordRAM.AddressSpace.CodeExecDist` on `Code.ofCode t ht c` for any writable port `t` whose
frontier bounds the accessed region (with width at least `w` and fitting registers when `0 < L`),
`peakBound` dominating the entry frontiers pointwise, and output distribution mapped through
`Data.embedWordRAM t x`. All theorems are universe-polymorphic over `ι : Type*`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecDist.of_execCodeDistBounded`: lifting of
  `ExecCodeDistBounded` into `CodeExecDist` via `ExecCodeDistBy.elim_prim`, `lift_bind`, and
  `loop_geometric_map`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.of_execRandBounded`: corollary lifting
  `ExecRandBounded` into `CodeExecDist`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private abbrev FitsBelow (w L : ℕ) (u : WordRAM.Data r) : Prop :=
  0 < L → (∀ i, Fits w (u.regs i)) ∧ ∀ a < L, Fits w (u.mem a)

namespace CodeExecDist

/-- Lift a frontier-bounded compositional distributional execution on `x.toWordRAMData t` into
`CodeExecDist` on `Code.ofCode t ht c` with post-distribution `μ.map (x.embedWordRAM t)`. -/
theorem of_execCodeDistBounded [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {peakBound : ι → ℕ} {μ : PMF (WordRAM.Data r)} {T : ℝ≥0∞}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : 0 < L → w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : 0 < L → ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecCodeDistBounded w L c (x.toWordRAMData t) μ T) :
    CodeExecDist w (Code.ofCode t ht c) x peakBound T (μ.map (x.embedWordRAM t)) := by
  let P (c' : WordRAM.Code B r) (v : WordRAM.Data r) (ν : PMF (WordRAM.Data r)) (S : ℝ≥0∞) :
      Prop := FitsBelow w L v →
    CodeExecDist w (Code.ofCode t ht c') (x.embedWordRAM t v) peakBound S
      (ν.map (x.embedWordRAM t)) ∧ ∀ y ∈ ν.support, FitsBelow w L y
  have hemb {s} := (Data.embedWordRAM_injective t x).injOn (s := s)
  have hcond (cd : Cond r) (v : WordRAM.Data r) :
      cd.Holds ⟨(x.embedWordRAM t v).regs, fun _ => 0⟩ ↔ cd.Holds v :=
    cond_holds_congr_mem cd v.regs v.mem
  have hfr' (v : WordRAM.Data r) (i : ι) :
      ((x.embedWordRAM t v).addressSpaces i).frontier ≤ peakBound i := by simpa using hfr i
  have hpure {c' : Code σ B r} {v y : WordRAM.Data r} {S : ℝ≥0∞}
      (hd : CodeExecDist w c' (x.embedWordRAM t v) peakBound S (PMF.pure (x.embedWordRAM t y)))
      (hy : FitsBelow w L y) := And.intro (hd.congr_dist (PMF.pure_map _ _).symm le_rfl)
    fun z hz => (PMF.mem_support_pure_iff y z).mp hz ▸ hy
  have hbind {c' : WordRAM.Code B r} {μ₁ : PMF (WordRAM.Data r)}
      {μ₂ : WordRAM.Data r → PMF (WordRAM.Data r)} {T₂ : WordRAM.Data r → ℝ≥0∞}
      (hf₁ : ∀ y ∈ μ₁.support, FitsBelow w L y) (ih₂ : ∀ y ∈ μ₁.support, P c' y (μ₂ y) (T₂ y)) :=
    And.intro (lift_bind hemb (x.embedWordRAM t) fun y hy => (ih₂ y hy (hf₁ y hy)).1)
      fun z hz => let ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        (ih₂ y hy (hf₁ y hy)).2 z hzy
  suffices hP : P c (x.toWordRAMData t) μ T by
    simpa only [Data.embedWordRAM_toWordRAMData] using (hP fun hp => ⟨hregs hp, hmem⟩).1
  refine ExecCodeDistBy.elim_prim (P := P) (h := h)
    (fun ih hμ hT hv => hμ ▸ ⟨(ih hv).1.mono hT, (ih hv).2⟩)
    (fun hv => hpure ((of_codeExecPeak (.skip ⟨rfl, hfr' _⟩)).mono Nat.cast_zero.le) hv) ?_
    (fun ih₁ ih₂ hv => let ⟨⟨_, _, hc, hμ, hT⟩, hf₂⟩ := hbind (ih₁ hv).2 ih₂
      ⟨((ih₁ hv).1.seq hc).congr_dist hμ (by rw [hT]), hf₂⟩)
    (fun hc ih hv => ⟨.branch_pos ((hcond _ _).mpr hc) (ih hv).1, (ih hv).2⟩)
    (fun hc ih hv => ⟨.branch_neg (mt (hcond _ _).mp hc) (ih hv).1, (ih hv).2⟩)
    (fun hc hv => hpure (loop_exit (hfr' _) (mt (hcond _ _).mp hc)) hv)
    (fun hc hv => hpure (loopUntil_exit (hfr' _) ((hcond _ _).mpr hc)) hv)
    (fun hc ihb ihl hv => let ⟨⟨_, _, hc', hμ, hT⟩, hf₂⟩ := hbind (ihb hv).2 ihl
      ⟨((ihb hv).1.loop_iter ((hcond _ _).mpr hc) hc').congr_dist hμ (by rw [hT]), hf₂⟩)
    (fun hc ihb ihl hv => let ⟨⟨_, _, hc', hμ, hT⟩, hf₂⟩ := hbind (ihb hv).2 ihl
      ⟨((ihb hv).1.loopUntil_iter (mt (hcond _ _).mp hc) hc').congr_dist hμ (by rw [hT]), hf₂⟩)
    (fun {_ _} I Q {_ _ _ _ _} hp _ ihb hB hinv hpe hx hv =>
      loop_geometric_map (x.embedWordRAM t) (FitsBelow w L) I Q hemb (fun z _ => hcond _ z) hp
        (fun z hI hc hz => (ihb z hI hc hz).1) (fun z hI hc _ => hB z hI hc)
        (fun z hI hc _ => hinv z hI hc) (fun z hI hc hz => (ihb z hI hc hz).2)
        (fun z hI hc _ => hpe z hI hc) (fun _ => hfr' _) hx hv)
  rintro (o | ⟨dst, src⟩) v m ho hv
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp hy
    have hev := liftSingleOp_eval (x := x.embedWordRAM t v) (ht := ht) (fun hp => by simp [hw hp])
      (by simp [hL]) (fun hp => (hv hp).1)
      (fun a ha => by simpa using (hv (Nat.zero_lt_of_lt ha)).2 a ha)
      (by simpa using hb) (by simpa using he)
    rw [ProbComp.eval_pure]
    exact hpure ((of_codeExecPeak (.op hev
      ⟨Data.embedWordRAM_embedWordRAM .., fun i => by simpa using hfr i⟩)).mono
      Nat.cast_one.le) fun hp => eval_fits_of_boundedAccess (hv hp).1 (hv hp).2 hb he
  · by_cases hfit : Fits w (v.regs src)
    · simp only [evalBoundedRandOp, evalGenericOp, hfit, ↓reduceIte, Option.some.injEq] at ho
      subst ho
      rw [ProbComp.eval_map, PMF.map_comp]
      refine ⟨CodeExecDist.rand (dst := dst) (src := src) (hfr' v) hfit, fun z hz hp => ?_⟩
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact ⟨fun i => by by_cases hi : i = dst <;>
        simp [hi, hfit.of_le (Nat.le_of_lt_succ k.isLt), (hv hp).1 i], (hv hp).2⟩
    · simp [evalBoundedRandOp, evalGenericOp, hfit] at ho

/-- Lift a frontier-bounded randomized execution on `x.toWordRAMData t` into `CodeExecDist` on
`Code.ofCode t ht c` with unchanged per-port widths and frontiers. -/
theorem of_execRandBounded [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {peakBound : ι → ℕ} {m : ProbComp (WordRAM.Data r × ℕ)}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : 0 < L → w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : 0 < L → ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecRandBounded w L c (x.toWordRAMData t) m) :
    CodeExecDist w (Code.ofCode t ht c) x peakBound
      (ProbComp.expect m fun z => (z.2 : ℝ≥0∞))
      (m.eval.map fun z => x.embedWordRAM t z.1) :=
  (of_execCodeDistBounded ht hfr hw hL hregs hmem
    (ExecCodeDistBounded.of_execRandBounded h)).congr_dist
    (by simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]) le_rfl

end CodeExecDist

end Cslib.WordRAM.AddressSpace

end
