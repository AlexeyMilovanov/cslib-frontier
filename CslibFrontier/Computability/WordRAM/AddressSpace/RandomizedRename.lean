/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.Rename

/-!
# Register renaming for distributional address-space word-RAM execution

Lifts compositional randomized execution certificates `Cslib.WordRAM.AddressSpace.CodeExecDist`
along injective register embeddings `f : Fin r₁ → Fin r₂`, preserving registers outside
`Set.range f`, per-address-space peak-frontier bounds, and expected running-time bounds over an
arbitrary universe-polymorphic port index type `ι : Type*`. This module stays independent of
`CslibFrontier.DataStructure`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecDist.rename`: injective register renaming for
  `CodeExecDist`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.AddressSpace

/-- Lift `CodeExecDist` along any injective register embedding `f : Fin r₁ → Fin r₂`, preserving
`peakBound`, the expected step bound `T`, and every register outside `Set.range f`. -/
theorem CodeExecDist.rename {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r₁ r₂ w : ℕ} {f : Fin r₁ → Fin r₂} (hf : f.Injective)
    {c : Code σ B r₁} {x : Data ι r₂} {peakBound : ι → ℕ} {T : ℝ≥0∞} {μ : PMF (Data ι r₁)}
    (h : CodeExecDist w c (x.comap f) peakBound T μ) :
    CodeExecDist w (c.rename f) x peakBound T (μ.map fun u => u.extend f x) := by
  let emb (x₀ : Data ι r₂) (u : Data ι r₁) : Data ι r₂ := u.extend f x₀
  have hemb_inj (x₀ : Data ι r₂) : Function.Injective (emb x₀) := fun u₁ u₂ heq => by
    simpa only [emb, Data.comap_extend hf] using congrArg (Data.comap f) heq
  have hcond (cd : Cond r₁) (x₀ : Data ι r₂) :
      (cd.rename f).Holds ⟨x₀.regs, fun _ => 0⟩ ↔ cd.Holds ⟨(x₀.comap f).regs, fun _ => 0⟩ :=
    Cond.holds_rename cd ⟨x₀.regs, fun _ => 0⟩
  have hbind {c' : Code σ B r₂} {pk : ι → ℕ} {x₀ : Data ι r₂} {μ₁ : PMF (Data ι r₁)}
      {μ₂ : Data ι r₁ → PMF (Data ι r₁)} {T₂ : Data ι r₁ → ℝ≥0∞}
      (ih₂ : ∀ u ∈ μ₁.support, ∀ {x' : Data ι r₂}, x'.comap f = u →
        CodeExecDist w c' x' pk (T₂ u) ((μ₂ u).map (emb x'))) :=
    CodeExecDist.lift_bind (hemb_inj x₀).injOn (emb x₀) fun u hu => by
      simpa only [emb, Data.extend_extend] using ih₂ u hu (Data.comap_extend hf u x₀)
  generalize hx₀ : x.comap f = xc at h
  induction h generalizing x with subst hx₀
  | of_codeExecPeak hd =>
    simpa only [PMF.pure_map] using CodeExecDist.of_codeExecPeak (hd.rename_eq hf)
  | @rand dst src _ pk hfr hfit =>
    refine (CodeExecDist.rand (dst := f dst) (src := f src) hfr hfit).congr_dist ?_ le_rfl
    simp only [PMF.map_comp, Function.comp_def, Data.extend_set hf, Data.extend_comap]
    rfl
  | mono _ hT ih => exact (ih rfl).mono hT
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hstep, hdist, htime⟩ := hbind (x₀ := x) fun u hu {_} hx' => ih₂ u hu hx'
    exact ((ih₁ rfl).seq hstep).congr_dist hdist (by rw [htime])
  | branch_pos hc _ ih => exact (ih rfl).branch_pos ((hcond _ _).mpr hc)
  | branch_neg hc _ ih => exact (ih rfl).branch_neg (mt (hcond _ _).mp hc)
  | loop_iter hc _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hstep, hdist, htime⟩ := hbind (x₀ := x) fun u hu {_} hx' => ih₂ u hu hx'
    exact ((ih₁ rfl).loop_iter ((hcond _ _).mpr hc) hstep).congr_dist hdist (by rw [htime])
  | loopUntil_iter hc _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hstep, hdist, htime⟩ := hbind (x₀ := x) fun u hu {_} hx' => ih₂ u hu hx'
    exact ((ih₁ rfl).loopUntil_iter (mt (hcond _ _).mp hc) hstep).congr_dist hdist (by rw [htime])
  | @loop_geometric cond _ _ I Q _ _ _ _ _ hp_pos _ hB hinv hp_exit hfr hx_inv ih_body =>
    have hloop := (CodeExecDist.loop_geometric_map (emb x) (fun _ => True) I Q (hemb_inj x).injOn
      (fun z _ => (hcond cond (emb x z)).trans (Iff.of_eq (congrArg
        (fun d : Data ι r₁ => cond.Holds ⟨d.regs, fun _ => 0⟩) (Data.comap_extend hf z x))))
      hp_pos (fun z hIz hcz _ => by
        simpa only [emb, Data.extend_extend] using
          ih_body z hIz hcz (Data.comap_extend hf z x))
      (fun z hI hc _ => hB z hI hc) (fun z hI hc _ => hinv z hI hc)
      (fun _ _ _ _ _ _ => trivial) (fun z hI hc _ => hp_exit z hI hc)
      (fun hc => hfr hc) hx_inv trivial).1
    dsimp only [emb] at hloop
    rwa [Data.extend_comap] at hloop

end Cslib.WordRAM.AddressSpace

end
