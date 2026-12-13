/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Languages.Electrical.FracNSpur

/-! # Clients of `Cslib.Electrical.FracNPlan` under the module system

An ordinary `module` client (no `import all`) of `CslibFrontier.Languages.Electrical.FracNSpur`
on a small synthetic plan: references `1000` and `980`, modulus bound `10`, VCO error `50`,
threshold `300`, divider `4` below `1000` and `1` from `1000` to `5000`, and the bad offsets
`(0, 300)`. The plan is made up for this test. The client unfolds `Cslib.distMul`,
`OffsetBand.Mem`, `IsBadOffset`, `FracNPlan.Outcome`, `FracNPlan.SpurFree` and
`FracNPlan.SpurForced`, and runs the checker on `good`, `bad` and `undecided` cells for the rule
after the output divider and at the VCO.
-/

public section

namespace FracNSpurModule

open Cslib Cslib.Electrical

/-- The synthetic plan, with the rule after the output divider. -/
def oplan : FracNPlan where
  bands := [⟨0, 1000, 4⟩, ⟨1000, 5000, 1⟩]
  ref := fun b => if b then 980 else 1000
  threshold := 300
  domain := .output
  maxDen := 10
  vcoErr := 50
  obsErr := 0

/-- The same plan with the rule at the VCO. -/
def vplan : FracNPlan := { oplan with domain := .vco }

/-- The bad offsets `(0, 300)`. -/
def bad : List OffsetBand := [⟨0, 300, false⟩]

/-! ### Unfolding the semantic definitions -/

example : distMul (2300 : ℚ) 1000 = 300 := by
  unfold distMul
  norm_num [round_eq]

example : distMul (2000 : ℚ) 1000 = 0 := by
  rw [distMul]
  norm_num

example : IsBadOffset bad 150 := by
  refine ⟨by norm_num, _, List.mem_singleton_self _, ?_⟩
  simp only [OffsetBand.Mem]
  norm_num

example : ¬ IsBadOffset bad 0 := fun h => h.1 rfl

/-- `δ = 0`: the request `2000` is realized exactly at `2 · 1000`, the rule reads `0`, and the
offset is `0`. -/
theorem outcome_2000 : oplan.Outcome false 2000 0 := by
  refine ⟨1, ⟨⟨1000, 5000, 1⟩, by simp [oplan], by norm_num, by norm_num, rfl⟩, 2000, 2000,
    ⟨⟨2, 0, 1, by norm_num, by norm_num [oplan], by norm_num [oplan]⟩, by norm_num [oplan]⟩,
    by norm_num [oplan, FracNPlan.obsDiv], Or.inl ⟨?_, ?_⟩⟩
  · simp only [FracNPlan.Flags, oplan, distMul]
    norm_num
  · simp only [oplan, distMul]
    norm_num

/-! ### The checker -/

/-- A partition of `[500, 560]` for the rule after the divider, from the reference `1000`:
`[500, 510]` is `good`, `[510, 520]` is `undecided` and the four cells of `[520, 560]` are
`bad`. -/
def ocells : List SpurCell :=
  [⟨510, .good⟩, ⟨520, .undecided⟩, ⟨530, .bad⟩, ⟨540, .bad⟩, ⟨550, .bad⟩, ⟨560, .bad⟩]

/-- A partition of `[500, 585]` for the rule at the VCO, from the reference `1000`: only
`[515, 520]` is certified `bad` (the rule after the divider has `[520, 560]`), and `[580, 585]`,
where the rule after the divider has no verdict, is `good`. -/
def vcells : List SpurCell := [⟨515, .undecided⟩, ⟨520, .bad⟩, ⟨580, .undecided⟩, ⟨585, .good⟩]

theorem vcells_check : vplan.checkCells bad false 500 vcells = true := by
  decide +kernel

/-- The two rules differ on `[550, 555]`, `[500, 505]` and `[580, 585]`. -/
theorem rules_differ :
    oplan.cellBad bad false 550 555 = true ∧ vplan.cellBad bad false 550 555 = false ∧
    oplan.cellGood bad false 500 505 = true ∧ vplan.cellGood bad false 500 505 = false ∧
    vplan.cellGood bad false 580 585 = true ∧ oplan.cellGood bad false 580 585 = false := by
  decide +kernel

theorem ocells_check : oplan.checkCells bad false 500 ocells = true := by
  decide +kernel

/-- A `good` cell gives `SpurFree` (existence of an admissible run and no bad offset). -/
example {f : ℚ} (hf : 500 ≤ f ∧ f ≤ 510) :
    (∃ δ, oplan.Outcome false f δ) ∧ ∀ δ, oplan.Outcome false f δ → ¬ IsBadOffset bad δ :=
  FracNPlan.spurFree_of_checkCells ocells_check (a := 500) (b := 510)
    (by simp [spurCells, ocells]) (by exact_mod_cast hf)

/-- A `bad` cell gives `SpurForced`, whose parts a client projects. -/
example {f : ℚ} (hf : 550 ≤ f ∧ f ≤ 560) :
    (∃ δ, oplan.Outcome false f δ) ∧ ∀ δ, oplan.Outcome false f δ → δ ≠ 0 := by
  have h := FracNPlan.spurForced_of_checkCells ocells_check (a := 550) (b := 560)
    (by simp [spurCells, ocells]) (by exact_mod_cast hf)
  exact ⟨h.1, fun δ ho => (h.2 δ ho).1⟩

/-- The rule at the VCO keeps `[580, 585]` spur-free. -/
example {f δ : ℚ} (hf : 580 ≤ f ∧ f ≤ 585) (ho : vplan.Outcome false f δ) :
    ¬ IsBadOffset bad δ :=
  (FracNPlan.spurFree_of_checkCells vcells_check (a := 580) (b := 585)
    (by simp [spurCells, vcells]) (by exact_mod_cast hf)).2 δ ho

/-- A plan with no divider bands fails `cellGood` and `checkCells` (no vacuous certificates). -/
theorem empty_bands_rejected :
    ({ oplan with bands := [] }).cellGood bad false 5000 6000 = false ∧
    ({ oplan with bands := [] }).checkCells bad false 5000 [⟨6000, .good⟩] = false := by
  decide +kernel

/-- Frequencies at the half-open right band endpoint `5000` are uncovered and fail `cellGood` and
`checkCells`. -/
theorem right_endpoint_rejected :
    oplan.cellGood bad false 5000 5000 = false ∧
    oplan.checkCells bad false 5000 [⟨5000, .good⟩] = false ∧
    oplan.cellGood bad false 4990 5000 = false := by
  decide +kernel

/-- A cell covered across two adjacent divider bands `[0, 505)` and `[505, 1000)` passes
`cellGood`. -/
theorem multi_band_cellGood :
    ({ oplan with bands := [⟨0, 505, 4⟩, ⟨505, 1000, 4⟩] }).cellGood bad false 500 510 = true := by
  decide +kernel

/-- An all-`good` partition of `[500, 510]` for `oplan`. -/
def ogoodCells : List SpurCell := [⟨505, .good⟩, ⟨510, .good⟩]

theorem ogoodCells_check : oplan.checkCells bad false 500 ogoodCells = true := by
  decide +kernel

/-- Whole-range soundness certifies both existence of an admissible run and absence of bad
spurs across `[500, 510]`. -/
example {f : ℚ} (h₁ : 500 ≤ f) (h₂ : f ≤ 510) : oplan.SpurFree bad false f :=
  FracNPlan.spurFree_Icc_of_checkCells ogoodCells_check (by simp [ogoodCells])
    (by decide +kernel) (by exact_mod_cast h₁) (by exact_mod_cast h₂)

end FracNSpurModule
