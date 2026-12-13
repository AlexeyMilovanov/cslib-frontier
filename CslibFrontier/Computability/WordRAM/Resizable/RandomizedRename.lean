/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.Resizable.Rename

/-!
# Register Renaming for Distributional Resizable Word RAM Execution (`ExecRCodeDist.rename`)

Lifts compositional distributional execution certificates `ExecRCodeDist` along injective register
embeddings `f : Fin r → Fin r'`, preserving unmapped registers outside `Set.range f`. Mirrors
`Cslib.WordRAM.Resizable.RDemonicExec.rename` in
`CslibFrontier.Computability.WordRAM.Resizable.Rename`.

## Main results

* `Cslib.WordRAM.Resizable.ExecRCodeDist.rename`: injective register renaming for `ExecRCodeDist`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.Resizable

open Cslib.WordRAM

/-- Lift `ExecRCodeDist` along any injective register embedding `f : Fin r → Fin r'`, preserving all
unmapped registers outside `Set.range f`. -/
theorem ExecRCodeDist.rename {B : Basis} {r r' w L_peak : ℕ} {f : Fin r → Fin r'}
    (hf : f.Injective) {c : RCode B r} {x : RData r'} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c (x.comap f) μ T L_peak) :
    ExecRCodeDist w (c.rename f) x (μ.map fun y => y.extend f x) T L_peak := by
  classical
  let emb (x₀ : RData r') (y : RData r) : RData r' := y.extend f x₀
  have hemb_inj (x₀ : RData r') : Function.Injective (emb x₀) := fun y₁ y₂ heq => by
    simpa only [emb, RData.comap_extend hf] using congrArg (RData.comap f) heq
  have hbind {c' : RCode B r'} {L_p : ℕ} {x₀ : RData r'} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₂ : RData r → ℝ≥0∞}
      (ih₂ : ∀ y ∈ μ₁.support, ∀ {x' : RData r'}, x'.comap f = y →
        ExecRCodeDist w c' x' ((μ₂ y).map (emb x')) (T₂ y) L_p) :=
    ExecRCodeDist.lift_bind (hemb_inj x₀).injOn (emb x₀) fun y hy => by
      simpa only [emb, RData.extend_extend hf] using ih₂ y hy (RData.comap_extend hf y x₀)
  generalize hx0 : x.comap f = xc at h
  induction h generalizing x with subst hx0
  | of_demonicExec hd =>
    simpa only [PMF.pure_map] using ExecRCodeDist.of_demonicExec (hd.rename_eq hf)
  | @rand L_p dst src _ hL hfit =>
    refine (ExecRCodeDist.rand (dst := f dst) (src := f src) hL hfit).congr_dist ?_ le_rfl
    simp only [PMF.map_comp, Function.comp_def, RData.extend_set hf, RData.extend_comap hf]
    rfl
  | mono _ hT ih => exact (ih rfl).mono hT
  | mono_peak hL _ ih => exact (ih rfl).mono_peak hL
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hstep, hdist, htime⟩ := hbind (x₀ := x) fun y hy {_} hx' => ih₂ y hy hx'
    exact ((ih₁ rfl).seq hstep).congr_dist hdist (by rw [htime])
  | branch_pos hc _ ih => exact (ih rfl).branch_pos ((Cond.holds_rename _ _).mpr hc)
  | branch_neg hc _ ih => exact (ih rfl).branch_neg (mt (Cond.holds_rename _ _).mp hc)
  | loop_iter hc _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hstep, hdist, htime⟩ := hbind (x₀ := x) fun y hy {_} hx' => ih₂ y hy hx'
    exact ((ih₁ rfl).loop_iter ((Cond.holds_rename _ _).mpr hc) hstep).congr_dist hdist
      (by rw [htime])
  | loopUntil_iter hc _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hstep, hdist, htime⟩ := hbind (x₀ := x) fun y hy {_} hx' => ih₂ y hy hx'
    exact ((ih₁ rfl).loopUntil_iter (mt (Cond.holds_rename _ _).mp hc) hstep).congr_dist hdist
      (by rw [htime])
  | @loop_geometric L_p cond _ I Q _ _ _ _ _ hp_pos hp_top
      _ hB hinv hp_exit hfr hx ih_body =>
    have hc_iff (z : RData r) : (cond.rename f).Holds (emb x z).toData ↔ cond.Holds z.toData := by
      have hcm : (emb x z).toData.comap f = z.toData :=
        congrArg RData.toData (RData.comap_extend hf z x)
      simpa only [hcm] using Cond.holds_rename (f := f) cond (emb x z).toData
    have hloop := (ExecRCodeDist.loop_geometric_map (emb x) (fun _ => True) I Q (hemb_inj x).injOn
      (fun z _ => hc_iff z) hp_pos hp_top
      (fun z hIz hcz _ => by
        simpa only [emb, RData.extend_extend hf] using
          ih_body z hIz hcz (RData.comap_extend hf z x))
      (fun z hI hc _ => hB z hI hc) (fun z hI hc _ => hinv z hI hc)
      (fun _ _ _ _ _ _ => trivial) (fun z hI hc _ => hp_exit z hI hc)
      (fun z hcz hQz _ => hfr z hcz hQz) hx trivial).1
    dsimp only [emb] at hloop
    rwa [RData.extend_comap hf] at hloop

end Cslib.WordRAM.Resizable
