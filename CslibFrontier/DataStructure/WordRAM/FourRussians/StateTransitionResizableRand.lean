/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionResizable
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Resizable Four-Russians Elimination for `StateTransitionImpl`

Compiles randomized resizable data-structure implementations
(`Resizable.Randomized.StateTransitionImpl`) over `MixedOpFamily` into plain `Basis.standard`
implementations in two regimes, preserving `Seed`, state-indexed `seedLaw`, `seedSlack`, and
`singleState`:

1. **Arbitrary `base` (`elimMixed_resizableRandStateTransition`):** compiles directly above
   `[base, base + tabW Lc Lf)` assuming caller `initCode` and `code` satisfy mid-operation
   write/shrink confinement (`ResizableRandInitAbove`, `ResizableRandStepAbove` for
   `ExecRCodeDistAbove`). Deterministic `ResizableDetInitAbove` and `ResizableDetStepAbove` lift
   via `.toRandomized`.
2. **Zero-base relocated (`elimMixed_resizableRandStateTransition_reloc_zero`):** when `base = 0`,
   relocates every `.load`/`.store`/`.grow` above `[0, tabW Lc Lf)` via `compileMixedRCodeReloc`,
   eliminating all caller write/shrink confinement hypotheses.

In both regimes, tables are built once in `initCode` (reclaiming build scratch via `shrinkCode`),
`spaceBound' s = C.spaceBound s + extra Lc Lf`,
`peakSpaceBound' s o = tabW Lc Lf + C.peakSpaceBound s o`,
`C'.rep` bounds `x.frontier ≤ base + tabW Lc Lf + C.spaceBound s`, `(C_bd, extra, build)` bounds
hold independently of `Fits`, and `C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build Lc Lf +
K_init * extra Lc Lf` (`K_init = 9`).

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.ResizableRandInitAbove`: write/shrink-confined
  randomized initialization specification (`ExecRCodeDistAbove`).
* `Cslib.DataStructure.WordRAM.FourRussians.ResizableRandStepAbove`: write/shrink-confined
  randomized step specification (`ExecRCodeDistAbove`).

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.ResizableDetInitAbove.toRandomized`,
  `Cslib.DataStructure.WordRAM.FourRussians.ResizableDetStepAbove.toRandomized`: lift
  deterministic confinement across `Resizable.StateTransitionImpl.toRandomized`.
* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_resizableRandStateTransition`: unshifted
  randomized Four-Russians elimination under `ResizableRandInitAbove` / `ResizableRandStepAbove`.
* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_resizableRandStateTransition_reloc_zero`:
  zero-base relocated randomized Four-Russians elimination.

## Implementation notes

`liftedRandImpl`, `rand_step_bridge`, `unshiftedRand_step_exec`, and `relocZeroRand_step_exec` are
exported so downstream elimination modules (`StateTransitionFriendly`) share the exact same
randomized step lifting without duplicating step-compilation proofs.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open Cslib.DataStructure.SeedCoupled
open scoped ENNReal

universe u v z

/-! ## §0. Randomized Caller Confinement Predicates -/

section CallerConfinement

variable {B : Basis} {r_ds k_init w : ℕ}
  {P : Resizable.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Randomized `initCode` executes via `ExecRCodeDistAbove base'`. -/
@[expose] def ResizableRandInitAbove (base' : ℕ)
    (C : Resizable.Randomized.StateTransitionImpl P D w base' params s₀) : Prop :=
  ∀ {x₀ : RData r_ds},
    x₀.Bounded w → x₀.frontier = base' → (∀ j, x₀.regs (P.initParams j) = params j) →
    Fits w (base' + C.spaceBound s₀) →
    ∃ ν₀ : PMF (C.Seed × RData r_ds),
      ExecRCodeDistAbove base' w P.initCode x₀ (ν₀.map Prod.snd) C.initTime
        (base' + C.spaceBound s₀) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support, C.rep p.1 s₀ p.2 ∧ C.potential p.1 p.2 ≤ C.initPotential

/-- Randomized `code` steps execute via `ExecRCodeDistAbove base'`. -/
@[expose] def ResizableRandStepAbove (base' : ℕ)
    (C : Resizable.Randomized.StateTransitionImpl P D w base' params s₀) : Prop :=
  ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (RData r_ds))),
    (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ s, (∀ t ∈ ν.support, t.state = s) →
      ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ) →
    (∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧ C.argMatch o t.data.regs ∧
      Fits w (base' + C.peakSpaceBound t.state o)) →
    ∃ (μ_step : CoupledState C.Seed D.State (RData r_ds) →
        PMF (CoupledState C.Seed D.State (RData r_ds)))
      (T_step : CoupledState C.Seed D.State (RData r_ds) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecRCodeDistAbove base' w P.code t.data ((μ_step t).map CoupledState.data) (T_step t)
          (base' + C.peakSpaceBound t.state o) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
          C.rep q.seed q.state q.data) ∧
      (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞))

/-- Lift `ResizableDetInitAbove` across `Resizable.StateTransitionImpl.toRandomized`. -/
theorem ResizableDetInitAbove.toRandomized {base' : ℕ}
    {C : Resizable.StateTransitionImpl P D w base' params s₀} (h : ResizableDetInitAbove base' C) :
    ResizableRandInitAbove base' C.toRandomized := by
  dsimp only [ResizableRandInitAbove, Resizable.StateTransitionImpl.toRandomized]
  intro x₀ hx₀ hfr hpar hfit
  obtain ⟨y, he, hrep, hpot⟩ := h hx₀ hfr hpar hfit
  refine ⟨PMF.pure ((), y), ?_, fun θ => by
      cases θ
      simp only [PMF.pure_map, one_mul, le_rfl],
    fun p hp => by
      supp_cases hp
      exact ⟨hrep, hpot⟩⟩
  rw [PMF.pure_map]
  exact ExecRCodeDistAbove.of_demonicExec he

/-- Lift `ResizableDetStepAbove` across `Resizable.StateTransitionImpl.toRandomized`. -/
theorem ResizableDetStepAbove.toRandomized {base' : ℕ}
    {C : Resizable.StateTransitionImpl P D w base' params s₀} (h : ResizableDetStepAbove base' C) :
    ResizableRandStepAbove base' C.toRandomized := by
  dsimp only [ResizableRandStepAbove, Resizable.StateTransitionImpl.toRandomized]
  intro o ν _ _ hsupp
  obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ :=
    SeedCoupled.step_ofDet (.stateConditional (fun _ => PMF.pure ()) 1) le_rfl
      CoupledState.seed CoupledState.state CoupledState.data
      C.potential C.charge o (fun s' y _ => ⟨(), s', y⟩)
      (fun s x => D.valid s o ∧ C.rep s x ∧ C.argMatch o x.regs ∧
        Fits w (base' + C.peakSpaceBound s o))
      (fun s x y s' a n =>
        RDemonicExecAbove base' w (base' + C.peakSpaceBound s o) P.code x n (· = y) ∧
        D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y)
      ν hsupp fun ⟨hv, hrep, harg, hfit⟩ => by
        obtain ⟨y, s', a, n, hexec, hst, hdec, hrep', hamort⟩ := h o hrep hv harg hfit
        exact ⟨y, s', a, n, ⟨hexec, hst, hdec, hrep'⟩, hamort⟩
  refine ⟨μ_step, T_step, fun t ht => ?_, hseed, hsingle, hamort⟩
  obtain ⟨y, s', a, n, hμ, hT, hexec, hst, hdec, hrep'⟩ := hstep t ht
  refine ⟨?_, fun q hq => ?_⟩
  · rw [hμ, hT, PMF.pure_map]
    exact ExecRCodeDistAbove.of_demonicExec hexec
  · rw [hμ, PMF.mem_support_pure_iff] at hq
    exact hq ▸ ⟨a, hst, hdec, hrep'⟩

end CallerConfinement

/-! ## §1. Randomized Step Lifting & Elimination -/

section RandElim

private theorem rand_step_amort {Seed : Type} {State : Type u} {r_ds rAux K : ℕ}
    {projData : RData (r_ds + rAux) → RData r_ds}
    {embOf : RData (r_ds + rAux) → RData r_ds → RData (r_ds + rAux)}
    (hproj_emb : ∀ x d, projData (embOf x d) = d)
    (potentialC : Seed → RData r_ds → ℕ) (chargeC : State → ℕ)
    (ν : PMF (CoupledState Seed State (RData (r_ds + rAux))))
    (μ_step : CoupledState Seed State (RData r_ds) → PMF (CoupledState Seed State (RData r_ds)))
    (T_step : CoupledState Seed State (RData r_ds) → ℝ≥0∞)
    (hamort : (∑' t, (ν.map (fun t : CoupledState Seed State (RData (r_ds + rAux)) =>
          (⟨t.seed, t.state, projData t.data⟩ : CoupledState Seed State (RData r_ds)))) t *
        (T_step t + ∑' q, μ_step t q * (potentialC q.seed q.data : ℝ≥0∞))) ≤
      ∑' t, (ν.map (fun t : CoupledState Seed State (RData (r_ds + rAux)) =>
          (⟨t.seed, t.state, projData t.data⟩ : CoupledState Seed State (RData r_ds)))) t *
        ((chargeC t.state : ℝ≥0∞) + (potentialC t.seed t.data : ℝ≥0∞))) :
    let proj : CoupledState Seed State (RData (r_ds + rAux)) →
        CoupledState Seed State (RData r_ds) :=
      fun t => ⟨t.seed, t.state, projData t.data⟩
    let embState (t : CoupledState Seed State (RData (r_ds + rAux))) :
        CoupledState Seed State (RData r_ds) → CoupledState Seed State (RData (r_ds + rAux)) :=
      fun q => ⟨q.seed, q.state, embOf t.data q.data⟩
    (∑' t, ν t * ((K : ℝ≥0∞) * T_step (proj t) + ∑' q, ((μ_step (proj t)).map (embState t)) q *
        ((K * potentialC q.seed (projData q.data) : ℕ) : ℝ≥0∞))) ≤
      ∑' t, ν t * (((K * chargeC t.state : ℕ) : ℝ≥0∞) +
        ((K * potentialC t.seed (projData t.data) : ℕ) : ℝ≥0∞)) := by
  intro proj embState
  have h_sum (t) : ∑' q, ((μ_step (proj t)).map (embState t)) q *
        ((K * potentialC q.seed (projData q.data) : ℕ) : ℝ≥0∞) =
      (K : ℝ≥0∞) * ∑' q, μ_step (proj t) q * (potentialC q.seed q.data : ℝ≥0∞) := by
    rw [Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun q => by simp only [embState, hproj_emb, Nat.cast_mul, mul_left_comm]
  rw [tsum_congr (fun t => by rw [mul_add, h_sum t, ← mul_add (ν t), ← mul_add (K : ℝ≥0∞),
      mul_left_comm]),
    ENNReal.tsum_mul_left, ← Cslib.Probability.PMF.tsum_map_mul ν proj
      (fun t_ds => T_step t_ds + ∑' q, μ_step t_ds q * (potentialC q.seed q.data : ℝ≥0∞))]
  refine (mul_le_mul_of_nonneg_left hamort (by positivity)).trans_eq ?_
  rw [Cslib.Probability.PMF.tsum_map_mul ν proj
    (fun t_ds => (chargeC t_ds.state : ℝ≥0∞) + (potentialC t_ds.seed t_ds.data : ℝ≥0∞)),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun t => by simp only [proj, Nat.cast_mul, mul_add, mul_left_comm]

/-- Step-lifting bridge from projected data-structure steps (`RData r_ds`) to embedded
Four-Russians steps (`RData (r_ds + rAux)`), scaling expected time and amortized potential by `K`.
Exported solely as an implementation helper for `@[expose] noncomputable def liftedRandImpl`. -/
theorem rand_step_bridge {D : StateTransitionSpec.{u, v, z}} {Seed : Type}
    {r_ds rAux w : ℕ} {K : ℕ} {P'_code : RCode .standard (r_ds + rAux)}
    (singleState : Prop) (seedLaw : D.State → PMF Seed)
    (seedSlack : ℝ≥0∞) (rep' : Seed → D.State → RData (r_ds + rAux) → Prop)
    (repC : Seed → D.State → RData r_ds → Prop)
    (Inv : RData (r_ds + rAux) → Prop) (hinv_rep : ∀ {θ s x}, rep' θ s x → Inv x)
    (projData : RData (r_ds + rAux) → RData r_ds)
    (embOf : RData (r_ds + rAux) → RData r_ds → RData (r_ds + rAux))
    (hproj_emb : ∀ x d, projData (embOf x d) = d)
    (argMatch' : D.Op → (Fin (r_ds + rAux) → ℕ) → Prop)
    (argMatchC : D.Op → (Fin r_ds → ℕ) → Prop)
    (decode' : (o : D.Op) → (Fin (r_ds + rAux) → ℕ) → Option (D.Result o))
    (decodeC : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o))
    (hdec_emb : ∀ o x d, decode' o (embOf x d).regs = decodeC o d.regs)
    (potentialC : Seed → RData r_ds → ℕ) (chargeC : D.State → D.Op → ℕ)
    (peak' peakC : D.State → D.Op → ℕ) (base' tabW : ℕ)
    (hrep_proj : ∀ {θ s x}, rep' θ s x → repC θ s (projData x))
    (harg_proj : ∀ {o x}, argMatch' o x.regs → argMatchC o (projData x).regs)
    (hfit_shift : ∀ {s o}, Fits w (base' + peak' s o) → Fits w (base' + tabW + peakC s o))
    (hstep_w : ∀ (o : D.Op) (ν : PMF (CoupledState Seed D.State (RData r_ds))),
      (singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ s, (∀ t ∈ ν.support, t.state = s) →
        ∀ θ, (ν.map CoupledState.seed) θ ≤ seedSlack * seedLaw s θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧ repC t.seed t.state t.data ∧
        argMatchC o t.data.regs ∧ Fits w (base' + tabW + peakC t.state o)) →
      ∃ (μ_step : CoupledState Seed D.State (RData r_ds) →
          PMF (CoupledState Seed D.State (RData r_ds)))
        (T_step : CoupledState Seed D.State (RData r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          (∀ (x₀ : RData (r_ds + rAux)), Inv x₀ → projData x₀ = t.data →
            rep' t.seed t.state x₀ →
            ExecRCodeDist w P'_code x₀ (((μ_step t).map (fun q => ⟨q.seed, q.state,
              embOf x₀ q.data⟩)).map CoupledState.data)
              ((K : ℝ≥0∞) * T_step t) (base' + peak' t.state o) ∧
            ∀ q ∈ (μ_step t).support,
              rep' q.seed q.state (embOf x₀ q.data) ∧
              ∀ addr < base', (embOf x₀ q.data).mem addr = x₀.mem addr) ∧
          ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
            D.step t.state o q.state a ∧ decodeC o q.data.regs = some a) ∧
        (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
          ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ seedSlack * seedLaw s' θ') ∧
        (singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (potentialC q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((chargeC t.state o : ℝ≥0∞) + (potentialC t.seed t.data : ℝ≥0∞)))
    (o : D.Op) (ν : PMF (CoupledState Seed D.State (RData (r_ds + rAux))))
    (hss : singleState → ∃ s, ∀ t ∈ ν.support, t.state = s)
    (hseed : ∀ s, (∀ t ∈ ν.support, t.state = s) →
      ∀ θ, (ν.map CoupledState.seed) θ ≤ seedSlack * seedLaw s θ)
    (hsupp : ∀ t ∈ ν.support, D.valid t.state o ∧ rep' t.seed t.state t.data ∧
      argMatch' o t.data.regs ∧ Fits w (base' + peak' t.state o)) :
    ∃ (μ_step : CoupledState Seed D.State (RData (r_ds + rAux)) →
        PMF (CoupledState Seed D.State (RData (r_ds + rAux))))
      (T_step : CoupledState Seed D.State (RData (r_ds + rAux)) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecRCodeDist w P'_code t.data ((μ_step t).map CoupledState.data) (T_step t)
          (base' + peak' t.state o) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧ decode' o q.data.regs = some a ∧
          rep' q.seed q.state q.data ∧ ∀ addr < base', q.data.mem addr = t.data.mem addr) ∧
      (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ seedSlack * seedLaw s' θ') ∧
      (singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q *
          ((K * potentialC q.seed (projData q.data) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν t * (((K * chargeC t.state o : ℕ) : ℝ≥0∞) +
          ((K * potentialC t.seed (projData t.data) : ℕ) : ℝ≥0∞)) := by
  let proj : CoupledState Seed D.State (RData (r_ds + rAux)) →
      CoupledState Seed D.State (RData r_ds) :=
    fun t => ⟨t.seed, t.state, projData t.data⟩
  let ν_ds := ν.map proj
  have ht_mem {t} (ht : t ∈ ν_ds.support) : ∃ u ∈ ν.support, proj u = t :=
    (PMF.mem_support_map_iff _ _ _).mp ht
  obtain ⟨μ_step, T_step, hstep, hseed', hss', hamort⟩ := hstep_w o ν_ds
    (fun hs => (hss hs).imp fun s hs u ht => by
      obtain ⟨u', hu', he⟩ := ht_mem ht
      exact he ▸ hs u' hu')
    (fun s hs θ => by
      simpa only [ν_ds, PMF.map_comp, Function.comp_def] using
        hseed s (fun u hu => hs (proj u) ((PMF.mem_support_map_iff _ _ _).mpr ⟨u, hu, rfl⟩)) θ)
    (fun _ ht => by
      obtain ⟨u, hu, he⟩ := ht_mem ht
      obtain ⟨hv, hrep, harg, hf⟩ := hsupp u hu
      exact he ▸ ⟨hv, hrep_proj hrep, harg_proj harg, hfit_shift hf⟩)
  let embState (t : CoupledState Seed D.State (RData (r_ds + rAux))) :
      CoupledState Seed D.State (RData r_ds) → CoupledState Seed D.State (RData (r_ds + rAux)) :=
    fun q => ⟨q.seed, q.state, embOf t.data q.data⟩
  refine ⟨fun t => (μ_step (proj t)).map (embState t), fun t => (K : ℝ≥0∞) * T_step (proj t),
    fun t ht => ?_, fun s' hs' θ' => ?_,
    fun hs => (hss' hs).imp fun s' hs' q hq => by
      supp_cases hq with ⟨t, ht, hqt⟩
      rcases hqt with ⟨q0, hq0, rfl⟩
      exact hs' q0 ((PMF.mem_support_bind_iff _ _ _).mpr
        ⟨proj t, (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩, hq0⟩),
    rand_step_amort hproj_emb potentialC (fun s => chargeC s o) ν μ_step
      T_step hamort⟩
  · obtain ⟨hdist, hq⟩ := hstep (proj t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
    obtain ⟨_, hrept, _, _⟩ := hsupp t ht
    obtain ⟨hd, hrq⟩ := hdist t.data (hinv_rep hrept) rfl hrept
    refine ⟨hd, fun q hqm => ?_⟩
    supp_cases hqm with ⟨q0, hq0, h_eq⟩
    subst h_eq
    obtain ⟨a, ha, hdec⟩ := hq q0 hq0
    obtain ⟨hrepq, hmodq⟩ := hrq q0 hq0
    exact ⟨a, ha, (hdec_emb o t.data q0.data).trans hdec, hrepq, hmodq⟩
  · have hs'' : ∀ q ∈ (ν_ds.bind μ_step).support, q.state = s' := fun q hq => by
      supp_cases hq with ⟨t₀, ht₀, hqt⟩
      rcases ht_mem ht₀ with ⟨u, hu, rfl⟩
      exact hs' (embState u q) ((PMF.mem_support_bind_iff _ _ _).mpr
        ⟨u, hu, (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqt, rfl⟩⟩)
    have hmap : ((ν.bind fun t => (μ_step (proj t)).map (embState t)).map CoupledState.seed) =
        ((ν_ds.bind μ_step).map CoupledState.seed) := by
      ext θ
      simp only [ν_ds, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, embState]
    simpa only [hmap] using hseed' s' hs'' θ'

/-- Build a standard-basis randomized `Resizable.StateTransitionImpl` over `P'` from lifted
init and step executions, shared by resizable and full-word elimination theorems. -/
@[expose] noncomputable def liftedRandImpl {F : MixedOpFamily} {qTab mScr r_ds k_init k' : ℕ}
    (B : BankSpec qTab)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    {D : StateTransitionSpec.{u, v, z}} {w base' Lc Lf K : ℕ} {initTime' : ℝ≥0∞}
    {params' : Fin k' → ℕ} {s₀ : D.State}
    (Seed : Type) (seedLaw : D.State → PMF Seed) (seedSlack : ℝ≥0∞)
    (seedSlack_ne_top : seedSlack ≠ ⊤) (singleState : Prop)
    (C_space : D.State → ℕ) (C_peak : D.State → D.Op → ℕ)
    (C_initPot : ℕ) (C_charge : D.State → D.Op → ℕ)
    (C_rep : Seed → D.State → RData r_ds → Prop) (C_pot : Seed → RData r_ds → ℕ)
    (C_enc : D.Op → Fin r_ds → ℕ) (C_arg : D.Op → (Fin r_ds → ℕ) → Prop)
    (C_dec : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o))
    (proj : RData (r_ds + subAuxCount qTab mScr) → RData r_ds)
    (embOf : RData (r_ds + subAuxCount qTab mScr) → RData r_ds →
      RData (r_ds + subAuxCount qTab mScr))
    (hproj_emb : ∀ x d, proj (embOf x d) = d)
    (hdec_emb : ∀ o x d, C_dec o ((embOf x d).regs ∘ Fin.castAdd (subAuxCount qTab mScr)) =
      C_dec o d.regs)
    (htab : B.tableWords Lc Lf ≤ max 1 (B.extraWords Lc Lf))
    (hfl : ∀ {θ s x}, C_rep θ s (proj x) → x.frontier ≤ base' + B.tableWords Lc Lf + C_space s)
    (hrep_supp : ∀ {θ s x x'},
      (∀ i, P.input i = false → (proj x').regs i = (proj x).regs i) →
      x'.frontier = x.frontier → (∀ a, base' ≤ a → a < x.frontier → x'.mem a = x.mem a) →
      x'.Bounded w → C_rep θ s (proj x) → C_rep θ s (proj x'))
    (hpot_supp : ∀ {θ s x x'},
      (∀ i, P.input i = false → (proj x').regs i = (proj x).regs i) →
      x'.frontier = x.frontier → (∀ a, base' ≤ a → a < x.frontier → x'.mem a = x.mem a) →
      C_rep θ s (proj x) → C_pot θ (proj x') = C_pot θ (proj x))
    (harg_fit : ∀ {s} (o : D.Op), D.valid s o → ∀ i, P.input i = true → Fits w (C_enc o i))
    (henc_match : ∀ (o : D.Op) (regs : Fin r_ds → ℕ),
      C_arg o (fun i => if P.input i then C_enc o i else regs i))
    (hproj_comp : ∀ x : RData (r_ds + subAuxCount qTab mScr),
      (proj x).regs = x.regs ∘ Fin.castAdd (subAuxCount qTab mScr))
    (hfit_shift : ∀ {s o}, Fits w (base' + (B.tableWords Lc Lf + C_peak s o)) →
      Fits w (base' + B.tableWords Lc Lf + C_peak s o))
    (hinit : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)},
      x₀.Bounded w → x₀.frontier = base' → (∀ j, x₀.regs (P'.initParams j) = params' j) →
      Fits w (base' + (C_space s₀ + max 1 (B.extraWords Lc Lf))) →
      ∃ ν₀ : PMF (Seed × RData (r_ds + subAuxCount qTab mScr)),
        ExecRCodeDist w P'.initCode x₀ (ν₀.map Prod.snd) initTime'
          (base' + (C_space s₀ + max 1 (B.extraWords Lc Lf))) ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw s₀ θ) ∧
        ∀ p ∈ ν₀.support,
          (p.2.Bounded w ∧ base' + B.tableWords Lc Lf ≤ p.2.frontier ∧
            (B.bank base' w Lc Lf).Rep p.2.mem ∧
            (∀ j, p.2.regs (Fin.natAdd r_ds j) =
              subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) ∧
            C_rep p.1 s₀ (proj p.2)) ∧
          K * C_pot p.1 (proj p.2) ≤ K * C_initPot ∧ ∀ addr < base', p.2.mem addr = x₀.mem addr)
    (hstep_w : Fits w (base' + max 1 (B.extraWords Lc Lf)) →
      ∀ (o : D.Op) (ν_ds : PMF (CoupledState Seed D.State (RData r_ds))),
      (singleState → ∃ s, ∀ t ∈ ν_ds.support, t.state = s) →
      (∀ s, (∀ t ∈ ν_ds.support, t.state = s) →
        ∀ θ, (ν_ds.map CoupledState.seed) θ ≤ seedSlack * seedLaw s θ) →
      (∀ t ∈ ν_ds.support, D.valid t.state o ∧ C_rep t.seed t.state t.data ∧
        C_arg o t.data.regs ∧ Fits w (base' + B.tableWords Lc Lf + C_peak t.state o)) →
      ∃ (μ_step : CoupledState Seed D.State (RData r_ds) →
          PMF (CoupledState Seed D.State (RData r_ds)))
        (T_step : CoupledState Seed D.State (RData r_ds) → ℝ≥0∞),
        (∀ t ∈ ν_ds.support,
          (∀ (x₀ : RData (r_ds + subAuxCount qTab mScr)), (B.bank base' w Lc Lf).Rep x₀.mem →
            proj x₀ = t.data →
            (x₀.Bounded w ∧ base' + B.tableWords Lc Lf ≤ x₀.frontier ∧
              (B.bank base' w Lc Lf).Rep x₀.mem ∧
              (∀ j, x₀.regs (Fin.natAdd r_ds j) =
                subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) ∧
              C_rep t.seed t.state (proj x₀) ∧ Fits w (base' + max 1 (B.extraWords Lc Lf))) →
            ExecRCodeDist w P'.code x₀ (((μ_step t).map (fun q => ⟨q.seed, q.state,
              embOf x₀ q.data⟩)).map CoupledState.data)
              ((K : ℝ≥0∞) * T_step t) (base' + (B.tableWords Lc Lf + C_peak t.state o)) ∧
            ∀ q ∈ (μ_step t).support,
              ((embOf x₀ q.data).Bounded w ∧
                base' + B.tableWords Lc Lf ≤ (embOf x₀ q.data).frontier ∧
                (B.bank base' w Lc Lf).Rep (embOf x₀ q.data).mem ∧
                (∀ j, (embOf x₀ q.data).regs (Fin.natAdd r_ds j) =
                  subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) ∧
                C_rep q.seed q.state (proj (embOf x₀ q.data)) ∧
                Fits w (base' + max 1 (B.extraWords Lc Lf))) ∧
              ∀ addr < base', (embOf x₀ q.data).mem addr = x₀.mem addr) ∧
          ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
            D.step t.state o q.state a ∧ C_dec o q.data.regs = some a) ∧
        (∀ s', (∀ q ∈ (ν_ds.bind μ_step).support, q.state = s') →
          ∀ θ', ((ν_ds.bind μ_step).map CoupledState.seed) θ' ≤ seedSlack * seedLaw s' θ') ∧
        (singleState → ∃ s', ∀ q ∈ (ν_ds.bind μ_step).support, q.state = s') ∧
        (∑' t, ν_ds t * (T_step t + ∑' q, μ_step t q * (C_pot q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν_ds t * ((C_charge t.state o : ℝ≥0∞) + (C_pot t.seed t.data : ℝ≥0∞))) :
    Resizable.Randomized.StateTransitionImpl P' D w base' params' s₀ :=
  let rAux := subAuxCount qTab mScr
  let tabW := B.tableWords Lc Lf
  let extra := max 1 (B.extraWords Lc Lf)
  let aux := subAuxRegs B mScr base' tabW w Lc Lf
  let rep' : Seed → D.State → RData (r_ds + rAux) → Prop :=
    fun θ s x => x.Bounded w ∧ base' + tabW ≤ x.frontier ∧ (B.bank base' w Lc Lf).Rep x.mem ∧
      (∀ j, x.regs (Fin.natAdd r_ds j) = aux j) ∧ C_rep θ s (proj x) ∧ Fits w (base' + extra)
  { Seed := Seed, seedLaw := seedLaw, seedSlack := seedSlack
    seedSlack_ne_top := seedSlack_ne_top, spaceBound := fun s => C_space s + extra
    peakSpaceBound := fun s o => tabW + C_peak s o, initTime := initTime'
    initPotential := K * C_initPot, charge := fun s o => K * C_charge s o
    singleState := singleState, rep := rep'
    potential := fun θ x => K * C_pot θ (proj x)
    encode := fun o => Fin.addCases (C_enc o) (fun _ => 0)
    argMatch := fun o regs => C_arg o (regs ∘ Fin.castAdd rAux)
    decode := fun o regs => C_dec o (regs ∘ Fin.castAdd rAux)
    bounded := fun h => h.1
    frontier_le := fun ⟨_, hfr, _, haux, hrep, _⟩ =>
      lifted_frontier_le hb_eq htab haux (hfl hrep) (by omega)
    rep_supported := fun {_ _ _ _} hreg hfr hmem hx' ⟨_, hfrx, hrepx, haux, hrepC, hfe⟩ =>
      let ⟨hc1, hc2, hc3, hc4⟩ := lifted_rep_supported hin_eq hreg hfr hmem hx' hfrx hrepx haux
      ⟨hc1, hc2, hc3, hc4,
        hrep_supp (lifted_proj_noninput_eq hin_eq hproj_comp hreg) hfr hmem hx' hrepC, hfe⟩
    potential_supported := fun hreg hfr hmem ⟨_, _, _, _, hrepC, _⟩ =>
      congrArg (K * ·)
        (hpot_supp (lifted_proj_noninput_eq hin_eq hproj_comp hreg) hfr hmem hrepC)
    arguments_fit := fun o hv => lifted_arguments_fit hin_eq harg_fit o hv
    encode_matches := fun o regs => lifted_encode_matches hin_eq henc_match o regs
    init_exec := fun hx₀ hfr₀ hpar₀ hfit₀ =>
      let ⟨ν₀, hd, hs, hp⟩ := hinit hx₀ hfr₀ hpar₀ hfit₀
      ⟨ν₀, hd, hs, fun p hm =>
        let ⟨⟨h1, h2, h3, h4, h5⟩, hpo, hme⟩ := hp p hm
        ⟨⟨h1, h2, h3, h4, h5, by fits⟩, hpo, hme⟩⟩
    step_exec := fun o ν hss hseed hsupp =>
      let ⟨t₀, ht₀⟩ := ν.support_nonempty
      let ⟨_, ⟨_, _, _, _, _, hfe⟩, _, _⟩ := hsupp t₀ ht₀
      rand_step_bridge (P'_code := P'.code) singleState seedLaw seedSlack rep' C_rep
        (fun x => (B.bank base' w Lc Lf).Rep x.mem) (fun ⟨_, _, hrepB, _, _, _⟩ => hrepB)
        proj embOf hproj_emb (fun o regs => C_arg o (regs ∘ Fin.castAdd rAux)) C_arg
        (fun o regs => C_dec o (regs ∘ Fin.castAdd rAux)) C_dec hdec_emb
        C_pot C_charge (fun s o => tabW + C_peak s o) C_peak base' tabW
        (fun ⟨_, _, _, _, hrepC, _⟩ => hrepC)
        (fun {_ x} h => (hproj_comp x).symm ▸ h) hfit_shift (hstep_w hfe) o ν hss hseed hsupp }

private theorem unshiftedRand_init_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3)}
    (hi_eq : P'.initCode = .seq (wrapRInitPrefixBody r_ds L.B mScr hmB)
      (compileMixedRCode hmS L.emitOp P.initCode))
    (hp_eq : P'.initParams = wrapInitParams r_ds qTab mScr P.initParams)
    {D : StateTransitionSpec.{u, v, z}} {wMin w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine Lc Lf P) D w
      (base + L.B.tableWords Lc Lf) params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hinit : ResizableRandInitAbove (base + L.B.tableWords Lc Lf) C)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar₀ : ∀ j, x₀.regs (P'.initParams j) = Fin.append params ![Lc, Lf, w] j)
    (hfit₀ : Fits w (base + (C.spaceBound s₀ + max 1 (L.B.extraWords Lc Lf)))) :
    let aux := subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf
    let K := max 1 (K₀ + nScr)
    let extra := max 1 (L.B.extraWords Lc Lf)
    ∃ ν₀ : PMF (C.Seed × RData (r_ds + subAuxCount qTab mScr)),
      ExecRCodeDist w P'.initCode x₀ (ν₀.map Prod.snd)
        ((K : ℝ≥0∞) * C.initTime + (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) +
          9 * extra)
        (base + (C.spaceBound s₀ + extra)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support,
        (p.2.Bounded w ∧ base + L.B.tableWords Lc Lf ≤ p.2.frontier ∧
          (L.B.bank base w Lc Lf).Rep p.2.mem ∧
          (∀ j, p.2.regs (Fin.natAdd r_ds j) = aux j) ∧
          C.rep p.1 s₀ (p.2.comap (Fin.castAdd (subAuxCount qTab mScr)))) ∧
        K * C.potential p.1 (p.2.comap (Fin.castAdd (subAuxCount qTab mScr))) ≤
          K * C.initPotential ∧
        ∀ addr < base, p.2.mem addr = x₀.mem addr := by
  intro aux K extra
  have htab : L.B.tableWords Lc Lf ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  rw [hp_eq] at hpar₀
  have hflc : Fits w Lc := fits_lc_of_wrapInit hx₀ hpar₀
  obtain ⟨haw, hok, hflf, hfsp, hpref⟩ := mixed_resiz_init_pref (base := base) (Lc := Lc)
    (Lf := Lf) (sb := C.spaceBound s₀) L hmB P hpar haw' (by fits)
  obtain ⟨x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux, hxm_par⟩ :=
    hpref hx₀ hfr₀ hpar₀
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := hinit (hxm_bd.comap _) hxm_fr hxm_par (by fits)
  obtain ⟨hc_dist, hsupp⟩ := compileMixedRCode_execRCodeDistAbove
    (x := x_mid.comap (Fin.castAdd (subAuxCount qTab mScr))) L hmS
    haw hok hflc hflf hfsp hxm_rep (hxm_bd.comap _)
    (by simpa only [capRSubroutine, add_assoc] using hdist)
  have hc_mid : ExecRCodeDist w (compileMixedRCode hmS L.emitOp P.initCode) x_mid
      (PMF.map (embedRData aux) (PMF.map Prod.snd ν₀)) (↑K * C.initTime)
      (base + (C.spaceBound s₀ + extra)) := by
    rw [embedRData_eq_of aux hxm_aux]
    exact hc_dist.mono_peak (by simpa only [add_assoc] using (by omega :
      base + L.B.tableWords Lc Lf + C.spaceBound s₀ ≤ base + (C.spaceBound s₀ + extra)))
  refine ⟨ν₀.map (Prod.map id (embedRData aux)), hi_eq ▸
      (((ExecRCodeDist.of_demonicExec e_pref).mono_peak le_rfl).seq_pure hc_mid).congr_dist
      (by simp only [PMF.map_comp, Function.comp_def, Prod.map_snd]) (by
      rw [add_comm]
      push_cast
      dsimp only [K, extra]
      simp only [add_assoc, le_rfl]),
    by simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using hseed,
    fun p hp' => ?_⟩
  supp_cases hp' with ⟨⟨θ, y⟩, hmem, h_eq⟩
  subst h_eq
  obtain ⟨hrepC, hpotC⟩ := hp₀ (θ, y) hmem
  have hym : y ∈ (PMF.map Prod.snd ν₀).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(θ, y), hmem, rfl⟩
  have hinv := hsupp y hym
  exact ⟨unshifted_rep_of_embed hok hflc hflf hfsp hinv.2 (C.frontier_le hrepC).1 hinv.1 hrepC,
    by simpa only [Prod.map_fst, id_eq, Prod.map_snd, comap_embedRData] using
      Nat.mul_le_mul_left K hpotC,
    fun addr hlt => (hdist.mem_agree y hym addr (by omega)).trans (hxm_mem addr hlt)⟩

/-- Lift a randomized `ResizableRandStepAbove` specification across unshifted compilation. -/
theorem unshiftedRand_step_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k'}
    (hc_eq : P'.code = compileMixedRCode hmS L.emitOp P.code)
    {D : StateTransitionSpec.{u, v, z}} {wMin w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine Lc Lf P) D w
      (base + L.B.tableWords Lc Lf) params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hstep : ResizableRandStepAbove (base + L.B.tableWords Lc Lf) C)
    (hfe : Fits w (base + max 1 (L.B.extraWords Lc Lf)))
    (o : D.Op) (ν_ds : PMF (CoupledState C.Seed D.State (RData r_ds)))
    (hss : C.singleState → ∃ s, ∀ t ∈ ν_ds.support, t.state = s)
    (hseed : ∀ s, (∀ t ∈ ν_ds.support, t.state = s) →
      ∀ θ, (ν_ds.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ)
    (hsupp : ∀ t ∈ ν_ds.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧
      C.argMatch o t.data.regs ∧
      Fits w (base + L.B.tableWords Lc Lf + C.peakSpaceBound t.state o)) :
    let rAux := subAuxCount qTab mScr
    let tabW := L.B.tableWords Lc Lf
    let aux := subAuxRegs L.B mScr base tabW w Lc Lf
    let K := max 1 (K₀ + nScr)
    let rep' : C.Seed → D.State → RData (r_ds + rAux) → Prop :=
      fun θ s x => x.Bounded w ∧ base + tabW ≤ x.frontier ∧ (L.B.bank base w Lc Lf).Rep x.mem ∧
        (∀ j, x.regs (Fin.natAdd r_ds j) = aux j) ∧
        C.rep θ s (x.comap (Fin.castAdd rAux)) ∧ Fits w (base + max 1 (L.B.extraWords Lc Lf))
    ∃ (μ_step : CoupledState C.Seed D.State (RData r_ds) →
        PMF (CoupledState C.Seed D.State (RData r_ds)))
      (T_step : CoupledState C.Seed D.State (RData r_ds) → ℝ≥0∞),
      (∀ t ∈ ν_ds.support,
        (∀ (x₀ : RData (r_ds + rAux)), (L.B.bank base w Lc Lf).Rep x₀.mem →
          x₀.comap (Fin.castAdd rAux) = t.data → rep' t.seed t.state x₀ →
          ExecRCodeDist w P'.code x₀ (((μ_step t).map (fun q => ⟨q.seed, q.state,
            embedRData aux q.data⟩)).map CoupledState.data)
            ((K : ℝ≥0∞) * T_step t) (base + (tabW + C.peakSpaceBound t.state o)) ∧
          ∀ q ∈ (μ_step t).support, rep' q.seed q.state (embedRData aux q.data) ∧
            ∀ addr < base, (embedRData aux q.data).mem addr = x₀.mem addr) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧ C.decode o q.data.regs = some a) ∧
      (∀ s', (∀ q ∈ (ν_ds.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν_ds.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν_ds.bind μ_step).support, q.state = s') ∧
      (∑' t, ν_ds t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν_ds t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞)) := by
  intro rAux tabW aux K rep'
  obtain ⟨haw, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L hpar haw' hfe
  obtain ⟨μ_s, T_s, hst, hsd, hsg, ham⟩ := hstep o ν_ds hss hseed hsupp
  refine ⟨μ_s, T_s, fun t ht => ?_, hsd, hsg, ham⟩
  obtain ⟨hd, hq⟩ := hst t ht
  refine ⟨fun x₀ hrepB hproj ⟨hx₀_bd, _, _, haux₀, hrepC₀, _⟩ => ?_, fun q hqm => ?_⟩
  · have hflc : Fits w Lc := fits_lc_of_aux hx₀_bd haux₀
    have hx₀_eq : x₀ = embedRData aux t.data := hproj ▸ embedRData_eq_of aux haux₀
    have hd' := compileMixedRCode_execRCodeDistAbove L hmS haw hok hflc hflf hfsp
      (hproj ▸ hrepB) (C.bounded (hproj ▸ hrepC₀))
      (by simpa only [capRSubroutine, add_assoc] using hd)
    refine ⟨by simpa only [hc_eq, hx₀_eq, PMF.map_comp, Function.comp_def, add_assoc] using hd'.1,
      fun q hqm => ?_⟩
    obtain ⟨_, _, _, hrepq⟩ := hq q hqm
    have hq_m : q.data ∈ ((μ_s t).map CoupledState.data).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩
    have hq_inv := hd'.2 q.data hq_m
    obtain ⟨h1, h2, h3, h4, h5⟩ := unshifted_rep_of_embed (mScr := mScr) hok hflc hflf hfsp hq_inv.2
      (C.frontier_le hrepq).1 hq_inv.1 hrepq
    exact ⟨⟨h1, h2, h3, h4, h5, hfe⟩, fun addr hlt => by
      simpa only [hx₀_eq, embedRData] using hd.mem_agree q.data hq_m addr (by omega)⟩
  · obtain ⟨a, ha, hdec, _⟩ := hq q hqm
    exact ⟨a, ha, hdec⟩

/-- **Unshifted randomized Resizable Four-Russians elimination** preserving `Seed`, state-indexed
`seedLaw`, `seedSlack`, and `singleState` under mid-operation confinement (`ResizableRandInitAbove`,
`ResizableRandStepAbove` for `ExecRCodeDistAbove`). The `(C_bd, extra, build)` bounds hold
independently of `Fits`. -/
theorem elimMixed_resizableRandStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine Lc Lf P) D w
          (base + tabW Lc Lf) params s₀),
        max (aMax * Lf) wMin ≤ w →
        ResizableRandInitAbove (base + tabW Lc Lf) C →
        ResizableRandStepAbove (base + tabW Lc Lf) C →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w base
            (Fin.append params ![Lc, Lf, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra Lc Lf) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW Lc Lf + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ base + tabW Lc Lf + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build Lc Lf + K_init * extra Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbounds, hpar⟩ :=
    exists_mixed_resiz_ctx F hε
  let P' := wrapRSubroutine L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd, 9,
    L.B.tableWords, fun Lc Lf => max 1 (L.B.extraWords Lc Lf),
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16, P',
    wrapRSubroutine_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    wrapInitParams_castAdd r_ds qTab mScr P.initParams, rfl,
    wrapRSubroutine_init_not_readsWidth hmB hmS L.hnw,
    fun h => compileMixedRCode_not_readsWidth hmS L.hnw h, hbounds,
    fun {D w base Lc Lf params s₀} C haw' hinit hstep => ?_⟩
  let extra := max 1 (L.B.extraWords Lc Lf)
  let tabW := L.B.tableWords Lc Lf
  let K := max 1 (K₀ + nScr)
  let aux := subAuxRegs L.B mScr base tabW w Lc Lf
  let rAux := subAuxCount qTab mScr
  refine ⟨liftedRandImpl (base' := base) (K := K) (initTime' := (K : ℝ≥0∞) * C.initTime +
      (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) + 9 * extra) L.B P P' rfl rfl
      C.Seed C.seedLaw C.seedSlack C.seedSlack_ne_top C.singleState C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode
      (RData.comap (Fin.castAdd rAux)) (fun _ => embedRData aux) (fun _ d => comap_embedRData aux d)
      (fun o _ d => congrArg (C.decode o) (funext fun i => Fin.append_left _ _ i))
      ((Nat.le_add_right _ _).trans (le_max_right 1 _))
      (fun h => RData.comap_frontier _ _ ▸ And.left (And.right (C.frontier_le h)))
      (fun hr hf hm hb hc => C.rep_supported hr hf (fun a ha1 ha2 => hm a (by omega) ha2)
        (hb.comap _) hc)
      (fun hr hf hm hc => C.potential_supported hr hf (fun a ha1 ha2 => hm a (by omega) ha2) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl) (fun h => by simpa only [add_assoc] using h)
      (unshiftedRand_init_exec L mScr hmB hmS rfl rfl C hpar haw' hinit)
      (unshiftedRand_step_exec L mScr hmS rfl C hpar haw' hstep),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact RData.comap_frontier _ _ ▸ And.left (And.right (C.frontier_le hrep)),
    le_of_eq (by simp only [liftedRandImpl, Nat.cast_add, Nat.cast_ofNat, K, extra]),
    rfl, fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

private theorem relocZeroRand_init_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3)}
    (hi_eq : P'.initCode = .seq (wrapRInitPrefixBody r_ds L.B mScr hmB)
      (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode))
    (hp_eq : P'.initParams = wrapInitParams r_ds qTab mScr P.initParams)
    {D : StateTransitionSpec.{u, v, z}} {wMin w Lc Lf : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine Lc Lf P) D w
      0 params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = 0)
    (hpar₀ : ∀ j, x₀.regs (P'.initParams j) = Fin.append params ![Lc, Lf, w] j)
    (hfit₀ : Fits w (0 + (C.spaceBound s₀ + max 1 (L.B.extraWords Lc Lf)))) :
    let tabW := L.B.tableWords Lc Lf
    let extra := max 1 (L.B.extraWords Lc Lf)
    let K := max 3 (K₀ + nScr)
    ∃ ν₀ : PMF (C.Seed × RData (r_ds + subAuxCount qTab mScr)),
      ExecRCodeDist w P'.initCode x₀ (ν₀.map Prod.snd)
        ((K : ℝ≥0∞) * C.initTime + (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) +
          9 * extra)
        (0 + (C.spaceBound s₀ + extra)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support,
        (p.2.Bounded w ∧ 0 + tabW ≤ p.2.frontier ∧ (L.B.bank 0 w Lc Lf).Rep p.2.mem ∧
          (∀ j, p.2.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr 0 tabW w Lc Lf j) ∧
          C.rep p.1 s₀ (unrelocRData r_ds tabW p.2)) ∧
        K * C.potential p.1 (unrelocRData r_ds tabW p.2) ≤ K * C.initPotential ∧
        ∀ addr < 0, p.2.mem addr = x₀.mem addr := by
  let tabW := L.B.tableWords Lc Lf
  let extra := max 1 (L.B.extraWords Lc Lf)
  let K := max 3 (K₀ + nScr)
  have htab : tabW ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  rw [hp_eq] at hpar₀
  have hflc : Fits w Lc := fits_lc_of_wrapInit hx₀ hpar₀
  obtain ⟨haw, hok, hflf, _, hpref⟩ := mixed_resiz_init_pref (base := 0) (Lc := Lc) (Lf := Lf)
    (sb := C.spaceBound s₀) L hmB P hpar haw' (by fits)
  obtain ⟨x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, _, hxm_aux, hxm_par⟩ := hpref hx₀ hfr₀ hpar₀
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := C.init_exec (unrelocRData_bounded hxm_bd)
    (Nat.sub_eq_zero_of_le (by omega : x_mid.frontier ≤ tabW)) hxm_par (by fits)
  have htb : ∀ a < tabW, Fits w (x_mid.mem a) := fun a _ => hxm_bd.mem_fits a
  have hfit_pk : Fits w (C.spaceBound s₀ + tabW) := by fits
  obtain ⟨hc_dist, hsupp⟩ := compileMixedRCodeReloc_execRCodeDist (L_peak := C.spaceBound s₀)
    L hmS hm1 haw hok hflc hflf hxm_rep htb le_rfl hfit_pk (unrelocRData_bounded hxm_bd)
    (by simpa only [capRSubroutine, zero_add] using hdist)
  have hm := hc_dist.mono_peak (by omega : _ ≤ 0 + (C.spaceBound s₀ + extra))
  rw [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x_mid.frontier) hxm_aux] at hm
  refine ⟨ν₀.map (Prod.map id (relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x_mid.mem)),
    hi_eq ▸ ((ExecRCodeDist.of_demonicExec e_pref).seq_pure hm).congr_dist
      (by simp only [PMF.map_comp, Function.comp_def, Prod.map_snd])
      (le_of_eq (by simp only [add_comm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc])),
    by simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using hseed,
    fun p hp' => ?_⟩
  supp_cases hp' with ⟨⟨θ, y⟩, hmem, rfl⟩
  obtain ⟨hrepC, hpotC, _⟩ := hp₀ (θ, y) hmem
  exact ⟨reloc_rep_of_emb (mScr := mScr) (bd := C.spaceBound s₀) hok hflc hflf hxm_rep htb
      (hsupp y ((PMF.mem_support_map_iff _ _ _).mpr ⟨(θ, y), hmem, rfl⟩))
      (And.left (And.right (C.frontier_le hrepC))) hfit_pk hrepC,
    by simpa only [Prod.map_fst, id_eq, Prod.map_snd, tabW, unrelocRData_relocEmbRMixed] using
      Nat.mul_le_mul_left K hpotC,
    fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

/-- Lift a randomized `ResizableRandStepAbove` specification across zero-base relocation. -/
theorem relocZeroRand_step_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k'}
    (hc_eq : P'.code = compileMixedRCodeReloc hmS hm1 L.emitOp P.code)
    {D : StateTransitionSpec.{u, v, z}} {wMin w Lc Lf : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine Lc Lf P) D w
      0 params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hfe : Fits w (0 + max 1 (L.B.extraWords Lc Lf)))
    (o : D.Op) (ν_ds : PMF (CoupledState C.Seed D.State (RData r_ds)))
    (hss : C.singleState → ∃ s, ∀ t ∈ ν_ds.support, t.state = s)
    (hseed : ∀ s, (∀ t ∈ ν_ds.support, t.state = s) →
      ∀ θ, (ν_ds.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ)
    (hsupp : ∀ t ∈ ν_ds.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧
      C.argMatch o t.data.regs ∧ Fits w (0 + L.B.tableWords Lc Lf + C.peakSpaceBound t.state o)) :
    let rAux := subAuxCount qTab mScr
    let tabW := L.B.tableWords Lc Lf
    let aux := subAuxRegs L.B mScr 0 tabW w Lc Lf
    let K := max 3 (K₀ + nScr)
    let rep' : C.Seed → D.State → RData (r_ds + rAux) → Prop :=
      fun θ s x => x.Bounded w ∧ 0 + tabW ≤ x.frontier ∧ (L.B.bank 0 w Lc Lf).Rep x.mem ∧
        (∀ j, x.regs (Fin.natAdd r_ds j) = aux j) ∧
        C.rep θ s (unrelocRData r_ds tabW x) ∧ Fits w (0 + max 1 (L.B.extraWords Lc Lf))
    ∃ (μ_step : CoupledState C.Seed D.State (RData r_ds) →
        PMF (CoupledState C.Seed D.State (RData r_ds)))
      (T_step : CoupledState C.Seed D.State (RData r_ds) → ℝ≥0∞),
      (∀ t ∈ ν_ds.support,
        (∀ (x₀ : RData (r_ds + rAux)), (L.B.bank 0 w Lc Lf).Rep x₀.mem →
          unrelocRData r_ds tabW x₀ = t.data → rep' t.seed t.state x₀ →
          ExecRCodeDist w P'.code x₀ (((μ_step t).map (fun q => ⟨q.seed, q.state,
            relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x₀.mem q.data⟩)).map CoupledState.data)
            ((K : ℝ≥0∞) * T_step t) (0 + (tabW + C.peakSpaceBound t.state o)) ∧
          ∀ q ∈ (μ_step t).support,
            rep' q.seed q.state (relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x₀.mem q.data) ∧
            ∀ addr < 0, (relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x₀.mem q.data).mem addr =
              x₀.mem addr) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧ C.decode o q.data.regs = some a) ∧
      (∀ s', (∀ q ∈ (ν_ds.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν_ds.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν_ds.bind μ_step).support, q.state = s') ∧
      (∑' t, ν_ds t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν_ds t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞)) := by
  intro rAux tabW aux K rep'
  obtain ⟨haw, hok, hflf, _⟩ := mixed_resiz_bank_ok L hpar haw' hfe
  obtain ⟨μ_s, T_s, hst, hsd, hsg, ham⟩ := C.step_exec o ν_ds hss hseed fun t ht =>
    let ⟨hv, hrep, harg, _⟩ := hsupp t ht
    ⟨hv, hrep, harg, by fits⟩
  refine ⟨μ_s, T_s, fun t ht => ?_, hsd, hsg, ham⟩
  obtain ⟨hd, hq⟩ := hst t ht
  refine ⟨fun x₀ _ hproj ⟨hx₀_bd, hx₀_fr, hrepB, haux₀, hrepC₀, _⟩ => ?_, fun q hqm => ?_⟩
  · have hflc : Fits w Lc := fits_lc_of_aux hx₀_bd haux₀
    have hfit_pk : Fits w (C.peakSpaceBound t.state o + tabW) := by
      have := (hsupp t ht).2.2.2
      fits
    have hd' := compileMixedRCodeReloc_execRCodeDist L hmS hm1 haw hok hflc hflf
      hrepB (fun a _ => hx₀_bd.mem_fits a) le_rfl hfit_pk (C.bounded (hproj ▸ hrepC₀))
      (by simpa only [capRSubroutine, zero_add] using hd)
    have hm := hd'.1.mono_peak (Nat.le_trans (Nat.add_comm _ _).le (Nat.le_add_left _ 0))
    rw [← hc_eq, ← hproj, relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x₀.frontier) haux₀,
      PMF.map_comp] at hm
    refine ⟨by simpa only [PMF.map_comp, Function.comp_def, K] using hm, fun q hqm => ?_⟩
    obtain ⟨_, _, _, hrepq, _⟩ := hq q hqm
    obtain ⟨h1, h2, h3, h4, h5⟩ := reloc_rep_of_emb (mScr := mScr) hok hflc hflf hrepB
      (fun a _ => hx₀_bd.mem_fits a) (C.bounded hrepq)
      (hd.post_frontier_le q.data ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩))
      hfit_pk hrepq
    exact ⟨⟨h1, h2, h3, h4, h5, hfe⟩, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  · exact let ⟨a, ha, hdec, _, _⟩ := hq q hqm
      ⟨a, ha, hdec⟩

/-- **Zero-base relocated randomized Resizable Four-Russians elimination.** When `base = 0`,
relocates every `.load`/`.store`/`.grow` above `[0, tabW Lc Lf)` via `compileMixedRCodeReloc`,
eliminating all caller write/shrink confinement hypotheses while preserving `Seed`, state-indexed
`seedLaw`, `seedSlack`, and `singleState`. The `(C_bd, extra, build)` bounds hold independently of
`Fits`. -/
theorem elimMixed_resizableRandStateTransition_reloc_zero (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine Lc Lf P) D w
          0 params s₀),
        max (aMax * Lf) wMin ≤ w →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w 0
            (Fin.append params ![Lc, Lf, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra Lc Lf) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW Lc Lf + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ tabW Lc Lf + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build Lc Lf + K_init * extra Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW Lc Lf),
              z.frontier - tabW Lc Lf⟩) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbounds, hpar⟩ :=
    exists_mixed_resiz_ctx F hε
  have hm1 : 1 ≤ mScr := Nat.le_trans (by decide) ((Nat.le_add_left 16 _).trans hmB)
  let P' := wrapRSubroutineReloc L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 3 (K₀ + nScr), C_bd, 9,
    L.B.tableWords, fun Lc Lf => max 1 (L.B.extraWords Lc Lf),
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16, P',
    wrapRSubroutine_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    wrapInitParams_castAdd r_ds qTab mScr P.initParams, rfl,
    fun h => not_or.mpr ⟨wrapRInitPrefixBody_not_readsWidth L.B mScr hmB,
      compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h⟩,
    fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h, hbounds,
    fun {D w Lc Lf params s₀} C haw' => ?_⟩
  let extra := max 1 (L.B.extraWords Lc Lf)
  let tabW := L.B.tableWords Lc Lf
  let K := max 3 (K₀ + nScr)
  refine ⟨liftedRandImpl (base' := 0) (K := K) (initTime' := (K : ℝ≥0∞) * C.initTime +
      (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) + 9 * extra) L.B P P' rfl rfl
      C.Seed C.seedLaw C.seedSlack C.seedSlack_ne_top C.singleState C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode
      (unrelocRData r_ds tabW) (fun x₀ => relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x₀.mem)
      (fun x₀ d => unrelocRData_relocEmbRMixed L.B x₀.mem d)
      (fun o _ d => congrArg (C.decode o) (funext fun i => Fin.append_left _ _ i))
      ((Nat.le_add_right _ _).trans (le_max_right 1 _))
      (fun h => Nat.sub_le_iff_le_add'.mp (by
        simpa only [unrelocRData, zero_add] using And.left (And.right (C.frontier_le h))))
      (fun hr hf hm hb hc => C.rep_supported hr (congrArg (· - tabW) hf)
        (unreloc_mem_agree hm) (unrelocRData_bounded hb) hc)
      (fun hr hf hm hc => C.potential_supported hr (congrArg (· - tabW) hf)
        (unreloc_mem_agree hm) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl) (fun _ => by fits)
      (relocZeroRand_init_exec L mScr hmB hm1 hmS rfl rfl C hpar haw')
      (relocZeroRand_step_exec L mScr hm1 hmS rfl C hpar haw'),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact Nat.sub_le_iff_le_add'.mp (by
        simpa only [unrelocRData, zero_add] using And.left (And.right (C.frontier_le hrep))),
    le_of_eq (by simp only [liftedRandImpl, Nat.cast_add, Nat.cast_ofNat, K, extra]),
    rfl, fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

end RandElim

end Cslib.DataStructure.WordRAM.FourRussians
