/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursor
public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionResizable
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFriendly
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Resizable Four-Russians Elimination for `ObliviousSequenceImpl`

Compiles `MixedOpFamily` operations out of resizable oblivious randomized data structures
(`Resizable.Randomized.ObliviousSequenceImpl`) over `Basis.standard`:

1. **Unshifted (`base + tabW`) elimination:** assumes mid-operation write and shrink confinement
   above `base + tabW` (`OblivRInitAbove`, `OblivRStepsAbove` using `ExecRStepsAbove`) and
   compiles directly with `compileMixedRCode`.
2. **Zero-base relocated (`_reloc_zero`) elimination:** shifts caller memory above `[0, tabW)` via
   `compileMixedRCodeReloc` with zero caller write/shrink confinement.
3. **Friendly and full-word (`L = w`) specializations:** narrows `Lc = 0` for `O((max M 1) ^ δ)`
   table overhead under `L ≤ logWidth Cw M`, and preserves unchanged runtime `params` when every
   friendly operation satisfies `FullWordFriendly`.
4. **Dual-bank epoch swap (`dualBank_execRSteps_swap`):** copies `shadowEnv` to `activeEnv` via
   `copyBank` (`4 * qTab + 2` instructions) and hands off into `C.Steps`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.obliviousSpaceBound`: trajectory resting space bound
  after table elimination (`max (tabW + sb []) minInit` on `[]`, `tabW + sb (o :: rest)` on
  non-empty prefixes).
* `Cslib.DataStructure.WordRAM.FourRussians.ExecRStepsAbove`,
  `Cslib.DataStructure.WordRAM.FourRussians.OblivRInitAbove`,
  `Cslib.DataStructure.WordRAM.FourRussians.OblivRStepsAbove`: mid-operation lower-confinement
  predicates for `Resizable.Randomized.ObliviousSequenceImpl`.

## Main results

* `elimMixed_resizableObliviousSequence`, `elimMixed_resizableObliviousSequence_reloc_zero`:
  unshifted and zero-base relocated Four-Russians table elimination for
  `Resizable.Randomized.ObliviousSequenceImpl`.
* `elimFriendly_space_resizableObliviousSequence`,
  `elimFriendly_space_resizableObliviousSequence_reloc_zero`:
  `O((max M 1) ^ δ)` log-width friendly (`Lc = 0`) specializations.
* `elimFriendly_fullWord_resizableObliviousSequence`,
  `elimFriendly_fullWord_resizableObliviousSequence_reloc_zero`:
  full-word (`L = w`) specializations preserving unchanged initialization parameters.
* `dualBank_execRSteps_swap`: copies a completed shadow bank environment into `activeEnv` and
  composes with `C.Steps`.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.Probability
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open scoped ENNReal

universe u v z

/-! ## §1. Space Bounds, Confinement Predicates, and Shared Lowering Plumbing -/

/-- Trajectory resting space bound after table elimination: covers both `tabW + sb []` and the
initialization workspace `minInit` on `[]`, and adds `tabW` on every non-empty operation prefix. -/
@[expose] def obliviousSpaceBound {α : Type*} (tabW minInit : ℕ) (sb : List α → ℕ) : List α → ℕ
  | [] => max (tabW + sb []) minInit
  | o :: rest => tabW + sb (o :: rest)

private theorem obliviousSpaceBound_append_singleton {α : Type*} (tabW minInit : ℕ)
    (sb : List α → ℕ) (pref : List α) (o : α) :
    obliviousSpaceBound tabW minInit sb (pref ++ [o]) = tabW + sb (pref ++ [o]) := by
  cases pref <;> rfl

private theorem obliviousPeakFits_shift {S : ObliviousSequenceSpec.{u, v}} {w base tabW : ℕ}
    (pk : List S.Op → S.Op → ℕ) (pref rem : List S.Op) :
    Resizable.Randomized.ObliviousPeakFits w base (fun p o => tabW + pk p o) pref rem ↔
      Resizable.Randomized.ObliviousPeakFits w (base + tabW) pk pref rem := by
  induction rem generalizing pref with
  | nil => exact Iff.rfl
  | cons o os ih => simp only [Resizable.Randomized.obliviousPeakFits_cons, ih, add_assoc]

private theorem obliviousPeakFits_of_add_left {Op : Type u} {w tabW : ℕ}
    {pk : List Op → Op → ℕ} : ∀ {pref rem : List Op},
    Resizable.Randomized.ObliviousPeakFits w 0 (fun p o => tabW + pk p o) pref rem →
    Resizable.Randomized.ObliviousPeakFits w 0 pk pref rem
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2⟩ =>
    ⟨by
      dsimp only at h1
      fits, obliviousPeakFits_of_add_left h2⟩

private theorem fits_add_tabW {w tabW fr pk : ℕ} (h : Fits w (0 + (tabW + pk)))
    (hle : fr ≤ 0 + pk) : Fits w (fr + tabW) := by
  fits

private theorem fits_minInit_of_obliv {α : Type*} {w base tabW minInit : ℕ} {sb : List α → ℕ}
    (hfit₀ : Fits w (base + obliviousSpaceBound tabW minInit sb [])) :
    Fits w (base + minInit) := by
  dsimp only [obliviousSpaceBound] at hfit₀
  fits

/-- `Resizable.Randomized.ExecStepsBy` specialized to step-level `ExecRCodeDistAbove lo w`,
ensuring all `.store` writes stay `≥ lo` and all `.shrink` steps keep `frontier > lo`. -/
abbrev ExecRStepsAbove {B : Basis} {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode B r_ds k_init) (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (lo w base : ℕ) (spaceBound : List S.Op → ℕ)
    (peakSpaceBound : List S.Op → S.Op → ℕ) (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) : List S.Op → List S.Op →
    PMF (SeqOutcome Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop :=
  Resizable.Randomized.ExecStepsBy (ExecRCodeDistAbove lo w) P S Latent w base spaceBound
    peakSpaceBound encode decode

/-- Forgetful conversion from `ExecRStepsAbove` to unrestricted `Resizable.Randomized.ExecSteps`. -/
theorem ExecRStepsAbove.toExecSteps {B : Basis} {r_ds k_init : ℕ}
    {P : Resizable.SubroutineCode B r_ds k_init} {S : ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {lo w base : ℕ} {sb : List S.Op → ℕ} {pk : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op} {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
    {T_ops : ℝ≥0∞}
    (h : ExecRStepsAbove P S Latent lo w base sb pk encode decode prefOps remOps ν ν_final T_ops) :
    Resizable.Randomized.ExecSteps P S Latent w base sb pk encode decode prefOps remOps ν ν_final
      T_ops := h.mono_step fun hs => hs.toExecRCodeDist

/-- Mid-operation lower-confinement invariant for resizable initialization `P.initCode`.
(`ExecRCodeDistAbove.mem_agree` entails caller memory preservation below `base'`.) -/
@[expose] def OblivRInitAbove {B : Basis} {r_ds k_init w : ℕ}
    {P : Resizable.SubroutineCode B r_ds k_init} {S : ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ} (base' : ℕ)
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w base' params) : Prop :=
  ∀ {x₀ : RData r_ds}, x₀.Bounded w → x₀.frontier = base' →
    (∀ j, x₀.regs (P.initParams j) = params j) → Fits w (base' + C.spaceBound []) →
    ∃ ν₀ : PMF (LatentState C.Latent (RData r_ds)),
      ExecRCodeDistAbove base' w P.initCode x₀ (ν₀.map LatentState.data) C.initTime
        (base' + C.spaceBound []) ∧ C.initInv ν₀

/-- Mid-operation lower-confinement invariant for resizable operation sequences `P.code`. -/
@[expose] def OblivRStepsAbove {B : Basis} {r_ds k_init w : ℕ}
    {P : Resizable.SubroutineCode B r_ds k_init} {S : ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ} (base' : ℕ)
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w base' params) : Prop :=
  ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (RData r_ds))), S.ValidOpSeq ops →
    Resizable.Randomized.ObliviousPeakFits w base' C.peakSpaceBound [] ops → C.initInv ν₀ →
    ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r_ds))) (T_ops : ℝ≥0∞),
      ExecRStepsAbove P S C.Latent base' w base' C.spaceBound C.peakSpaceBound C.encode C.decode
        [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞)

private def mapRSeq {Latent : Type z} {Op : Type u} {Result : Op → Type v} {r r' : ℕ}
    (f : RData r → RData r') (t : SeqOutcome Latent Result (RData r)) :
    SeqOutcome Latent Result (RData r') := ⟨t.latent, f t.data, t.transcript⟩

private def mapRStep {Latent : Type z} {α : Type v} {r r' : ℕ} (f : RData r → RData r')
    (q : StepOutcome Latent α (RData r)) :
    StepOutcome Latent α (RData r') := ⟨q.latent, f q.data, q.result⟩

private theorem r_prepare_append {B B' : Basis} {r_ds k_init k' nAux : ℕ}
    {P : Resizable.SubroutineCode B r_ds k_init}
    {P' : Resizable.SubroutineCode B' (r_ds + nAux) k'}
    (hin : P'.input = Fin.addCases P.input (fun _ => false))
    {Op : Type u} (encode : Op → Fin r_ds → ℕ) (aux : Fin nAux → ℕ) (o : Op)
    (regs : Fin r_ds → ℕ) (mem : ℕ → ℕ) (fr : ℕ) :
    P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o ⟨Fin.append regs aux, mem, fr⟩ =
      ⟨Fin.append (P.prepare encode o ⟨regs, mem, fr⟩).regs aux, mem, fr⟩ :=
  RData.ext (funext (Fin.addCases
    (fun i => by simp only [Resizable.SubroutineCode.prepare, Resizable.SubroutineCode.prepareRegs,
      hin, Fin.addCases_left, Fin.append_left])
    (fun j => by simp only [Resizable.SubroutineCode.prepare, Resizable.SubroutineCode.prepareRegs,
      hin, Fin.addCases_right, Bool.false_eq_true, ↓reduceIte, Fin.append_right]))) rfl rfl

private theorem r_execSteps_cons_aux {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    {r r' K : ℕ} (emb : RData r → RData r') (inv : RData r' → RData r)
    (hie : ∀ x, inv (emb x) = x) {o : S.Op} (ν : PMF (SeqOutcome Latent S.Result (RData r)))
    (μ_step : SeqOutcome Latent S.Result (RData r) →
      PMF (StepOutcome Latent (S.Result o) (RData r)))
    (T_step : SeqOutcome Latent S.Result (RData r) → ℝ≥0∞) (T_rest : ℝ≥0∞) :
    ((ν.map (mapRSeq emb)).bind fun t' =>
      ((μ_step (mapRSeq inv t')).map (mapRStep emb)).map (t'.appendStep o)) =
      (ν.bind fun t => (μ_step t).map (t.appendStep o)).map (mapRSeq emb) ∧
    (∑' t', (ν.map (mapRSeq emb)) t' * ((K : ℝ≥0∞) * T_step (mapRSeq inv t'))) +
      (K : ℝ≥0∞) * T_rest = (K : ℝ≥0∞) * ((∑' t, ν t * T_step t) + T_rest) := by
  have hid : ∀ t : SeqOutcome Latent S.Result (RData r),
      mapRSeq inv (mapRSeq emb t) = t := fun t => by simp only [mapRSeq, hie]
  refine ⟨?_, ?_⟩
  · rw [PMF.bind_map, PMF.map_bind]
    exact congrArg (ν.bind ·) (funext fun t => by
      simp only [PMF.map_comp, Function.comp_def, mapRSeq, mapRStep, SeqOutcome.appendStep, hie])
  · rw [Cslib.Probability.PMF.tsum_map_mul, mul_add, ← ENNReal.tsum_mul_left]
    exact congrArg (· + _) (tsum_congr fun t => by rw [hid t, mul_left_comm])

private theorem scale_extra_build_bound {a b : ℕ} {rhs : ℝ} (C_bd : ℕ)
    (ha : (a : ℝ) ≤ (C_bd : ℝ) * rhs) (hb : (b : ℝ) ≤ (C_bd : ℝ) * rhs) :
    (a : ℝ) ≤ ((10 * C_bd : ℕ) : ℝ) * rhs ∧
      ((b + 9 * a : ℕ) : ℝ) ≤ ((10 * C_bd : ℕ) : ℝ) * rhs := by
  by_cases hc : C_bd = 0
  · subst hc
    simp only [Nat.cast_zero, zero_mul] at ha hb
    refine ⟨by simpa only [Nat.mul_zero, Nat.cast_zero, zero_mul] using ha, ?_⟩
    push_cast
    nlinarith
  · have hc10 : (C_bd : ℝ) ≤ ((10 * C_bd : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left C_bd (by decide)
    refine ⟨ha.trans (mul_le_mul_of_nonneg_right hc10 (nonneg_of_mul_nonneg_right
      ((Nat.cast_nonneg a).trans ha) (by exact_mod_cast Nat.pos_of_ne_zero hc))), ?_⟩
    push_cast
    nlinarith

/-! ## §2. Step and Sequence Lowering (Unshifted and Zero-Base Relocated) -/

private theorem append_subBaseReg {r_ds qTab mScr w base tabW Lc Lf : ℕ} (B : BankSpec qTab)
    (regs : Fin r_ds → ℕ) :
    Fin.append regs (subAuxRegs B mScr base tabW w Lc Lf) (subBaseReg r_ds qTab mScr) = base :=
  Fin.append_right _ _ ⟨2, by
    dsimp only [subAuxCount]
    omega⟩

private theorem input_fits_addCases {r_ds rAux w : ℕ} {P_in : Fin r_ds → Bool}
    {P'_in : Fin (r_ds + rAux) → Bool} (hin : P'_in = Fin.addCases P_in (fun _ => false))
    {enc : Fin r_ds → ℕ} (hfi : ∀ i, P_in i = true → Fits w (enc i)) (i : Fin (r_ds + rAux))
    (hi : P'_in i = true) : Fits w (Fin.addCases enc (fun _ => 0) i) :=
  Fin.addCases (fun i hi => by
    simpa only [Fin.addCases_left] using hfi i (by simpa only [hin, Fin.addCases_left] using hi))
    (fun _ hi => by simp only [hin, Fin.addCases_right, Bool.false_eq_true] at hi) i hi

private theorem r_unshifted_step_lower {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedRCode hmS L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z} {w base Lc Lf : ℕ}
    {sb : List S.Op → ℕ} {pk : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)} (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (base + L.B.tableWords Lc Lf)) {prefOps : List S.Op} {o : S.Op}
    {ν : PMF (SeqOutcome Latent S.Result (RData r_ds))}
    {μ_step : SeqOutcome Latent S.Result (RData r_ds) →
      PMF (StepOutcome Latent (S.Result o) (RData r_ds))}
    {T_step : SeqOutcome Latent S.Result (RData r_ds) → ℝ≥0∞}
    (hrep : ∀ t ∈ ν.support, (L.B.bank base w Lc Lf).Rep t.data.mem) (hstep : ∀ t ∈ ν.support,
      t.data.Bounded w ∧ (∀ i, P.input i = true → Fits w (encode o i)) ∧
      (P.prepare encode o t.data).Bounded w ∧
      ExecRCodeDistAbove (base + L.B.tableWords Lc Lf) w (capMixedR Lc Lf P.code)
        (P.prepare encode o t.data) ((μ_step t).map StepOutcome.data)
        (T_step t) ((base + L.B.tableWords Lc Lf) + pk prefOps o) ∧
      ∀ q ∈ (μ_step t).support, q.data.Bounded w ∧
        (base + L.B.tableWords Lc Lf ≤ q.data.frontier ∧
          q.data.frontier ≤ (base + L.B.tableWords Lc Lf) + sb (prefOps ++ [o]) ∧
          q.data.regs P.baseReg = base + L.B.tableWords Lc Lf) ∧
        decode o q.data.regs = some q.result ∧
        ∀ addr < base + L.B.tableWords Lc Lf, q.data.mem addr = t.data.mem addr) :
    let tabW := L.B.tableWords Lc Lf
    let aux := subAuxRegs L.B mScr base tabW w Lc Lf
    let minInit := max 1 (L.B.extraWords Lc Lf)
    (∀ t' ∈ (ν.map (mapRSeq (embedRData aux))).support, t'.data.Bounded w ∧
      (∀ i, P'.input i = true → Fits w (Fin.addCases (encode o) (fun _ => 0) i)) ∧
      (P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o t'.data).Bounded w ∧
      ExecRCodeDist w P'.code
        (P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o t'.data)
        (((μ_step (mapRSeq (RData.comap (Fin.castAdd _)) t')).map (mapRStep (embedRData aux))).map
          StepOutcome.data)
        ((max 1 (K₀ + nScr) : ℕ) * T_step (mapRSeq (RData.comap (Fin.castAdd _)) t'))
        (base + (tabW + pk prefOps o)) ∧
      ∀ q' ∈ ((μ_step (mapRSeq (RData.comap (Fin.castAdd _)) t')).map
          (mapRStep (embedRData aux))).support,
        q'.data.Bounded w ∧ (base ≤ q'.data.frontier ∧
          q'.data.frontier ≤ base + obliviousSpaceBound tabW minInit sb (prefOps ++ [o]) ∧
          q'.data.regs P'.baseReg = base) ∧
        decode o (q'.data.regs ∘ Fin.castAdd _) = some q'.result ∧
        ∀ addr < base, q'.data.mem addr = t'.data.mem addr) ∧
    ∀ t' ∈ (ν.bind fun t => (μ_step t).map (t.appendStep o)).support,
      (L.B.bank base w Lc Lf).Rep t'.data.mem := by
  intro tabW aux minInit
  refine ⟨fun t' ht' => ?_, fun t' ht' => ?_⟩
  · rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
    obtain ⟨hbd, hfi, hpbd, hdist, hq⟩ := hstep t ht
    obtain ⟨hcd, _⟩ := compileMixedRCode_execRCodeDistAbove L hmS haw hok hflc hflf
      hfsp (x := P.prepare encode o t.data) (hrep t ht) hpbd hdist
    have hpr := r_prepare_append hin_eq encode aux o t.data.regs t.data.mem t.data.frontier
    refine ⟨subAuxRegs_rBounded hok hflc hflf hfsp hbd, input_fits_addCases hin_eq hfi,
      hpr ▸ subAuxRegs_rBounded hok hflc hflf hfsp hpbd, ?_, fun q' hq' => ?_⟩
    · have hpr' : P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o
          (embedRData aux t.data) = embedRData aux (P.prepare encode o t.data) := hpr
      have hseq : mapRSeq (RData.comap (Fin.castAdd (subAuxCount qTab mScr)))
          (mapRSeq (embedRData aux) t) = t := by
        simp only [mapRSeq, comap_embedRData]
      rw [hseq]
      dsimp only [mapRSeq]
      rw [hc_eq, hpr']
      simpa only [PMF.map_comp, Function.comp_def, mapRStep, add_assoc, tabW, aux] using hcd
    · rcases (PMF.mem_support_map_iff _ _ _).mp hq' with ⟨q, hq0, rfl⟩
      obtain ⟨hqbd, ⟨hqlo, hqhi, _⟩, hqdec, hqmem⟩ := hq q
        (by simpa only [mapRSeq, comap_embedRData] using hq0)
      refine ⟨subAuxRegs_rBounded hok hflc hflf hfsp hqbd, ⟨Nat.le_trans (Nat.le_add_right _ _)
          hqlo, ?_, hb_eq ▸ append_subBaseReg L.B q.data.regs⟩,
        by simpa only [mapRStep, embedRData, Function.comp_def, Fin.append_left] using hqdec,
        fun addr hlt => hqmem addr (hlt.trans_le (Nat.le_add_right _ _))⟩
      rw [obliviousSpaceBound_append_singleton]
      exact (add_assoc base tabW _).symm ▸ hqhi
  · supp_cases ht' with ⟨t, ht, q, hq0, rfl⟩
    obtain ⟨_, _, hpbd, hdist, _⟩ := hstep t ht
    obtain ⟨_, hrepq⟩ := compileMixedRCode_execRCodeDistAbove L hmS haw hok hflc hflf hfsp
      (x := P.prepare encode o t.data) (hrep t ht) hpbd hdist
    exact (hrepq q.data ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq0, rfl⟩)).1

private theorem execRStepsAbove_lower {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedRCode hmS L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z} {w base Lc Lf : ℕ}
    {sb : List S.Op → ℕ} {pk : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)} (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (base + L.B.tableWords Lc Lf))
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (hsteps : ExecRStepsAbove (capRSubroutine Lc Lf P) S Latent (base + L.B.tableWords Lc Lf) w
      (base + L.B.tableWords Lc Lf) sb pk encode decode prefOps remOps ν ν_final T_ops)
    (hrep : ∀ t ∈ ν.support, (L.B.bank base w Lc Lf).Rep t.data.mem) :
    let aux := subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf
    Resizable.Randomized.ExecSteps P' S Latent w base
      (obliviousSpaceBound (L.B.tableWords Lc Lf) (max 1 (L.B.extraWords Lc Lf)) sb)
      (fun p o => L.B.tableWords Lc Lf + pk p o) (fun o => Fin.addCases (encode o) (fun _ => 0))
      (fun o regs => decode o (regs ∘ Fin.castAdd _)) prefOps remOps
      (ν.map fun t => ⟨t.latent, embedRData aux t.data, t.transcript⟩)
      (ν_final.map fun t => ⟨t.latent, embedRData aux t.data, t.transcript⟩)
      ((max 1 (K₀ + nScr) : ℕ) * T_ops) := by
  intro aux
  change Resizable.Randomized.ExecSteps P' S Latent w base _ _ _ _ prefOps remOps
    (ν.map (mapRSeq (embedRData aux))) (ν_final.map (mapRSeq (embedRData aux))) _
  induction hsteps with
  | nil pref ν => simpa only [mul_zero] using
      Resizable.Randomized.ExecSteps.nil (S := S) pref (ν.map (mapRSeq (embedRData aux)))
  | @cons pref o os ν ν_final μ_step T_step T_rest hstep _ ih =>
    obtain ⟨hst, hrep_next⟩ := r_unshifted_step_lower L mScr hmS P P' hb_eq hin_eq hc_eq haw
      hok hflc hflf hfsp hrep hstep
    obtain ⟨hbind, hts⟩ := r_execSteps_cons_aux (embedRData aux) (RData.comap (Fin.castAdd _))
      (fun x => comap_embedRData aux x) ν μ_step T_step T_rest (K := max 1 (K₀ + nScr))
    exact hts ▸ Resizable.Randomized.ExecSteps.cons hst (hbind ▸ ih hrep_next)

private theorem r_reloc_step_lower {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedRCodeReloc hmS hm1 L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z} {w Lc Lf : ℕ}
    {sb : List S.Op → ℕ} {pk : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)} (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    {tabMem : ℕ → ℕ} (hrep : (L.B.bank 0 w Lc Lf).Rep tabMem)
    (htb : ∀ a < L.B.tableWords Lc Lf, Fits w (tabMem a)) {prefOps : List S.Op} {o : S.Op}
    (hfit_pk : Fits w (0 + (L.B.tableWords Lc Lf + pk prefOps o)))
    {ν : PMF (SeqOutcome Latent S.Result (RData r_ds))}
    {μ_step : SeqOutcome Latent S.Result (RData r_ds) →
      PMF (StepOutcome Latent (S.Result o) (RData r_ds))}
    {T_step : SeqOutcome Latent S.Result (RData r_ds) → ℝ≥0∞}
    (hstep : ∀ t ∈ ν.support, t.data.Bounded w ∧ (∀ i, P.input i = true → Fits w (encode o i)) ∧
      (P.prepare encode o t.data).Bounded w ∧
      ExecRCodeDist w (capMixedR Lc Lf P.code) (P.prepare encode o t.data)
        ((μ_step t).map StepOutcome.data) (T_step t) (0 + pk prefOps o) ∧
      ∀ q ∈ (μ_step t).support, q.data.Bounded w ∧ (0 ≤ q.data.frontier ∧
          q.data.frontier ≤ 0 + sb (prefOps ++ [o]) ∧ q.data.regs P.baseReg = 0) ∧
        decode o q.data.regs = some q.result ∧ ∀ addr < 0, q.data.mem addr = t.data.mem addr) :
    let tabW := L.B.tableWords Lc Lf
    let minInit := max 1 (L.B.extraWords Lc Lf)
    let rel := relocEmbRMixed L.B r_ds mScr tabW w Lc Lf tabMem
    ∀ t' ∈ (ν.map (mapRSeq rel)).support, t'.data.Bounded w ∧
      (∀ i, P'.input i = true → Fits w (Fin.addCases (encode o) (fun _ => 0) i)) ∧
      (P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o t'.data).Bounded w ∧
      ExecRCodeDist w P'.code
        (P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o t'.data)
        (((μ_step (mapRSeq (unrelocRData r_ds tabW) t')).map (mapRStep rel)).map
          StepOutcome.data)
        ((max 3 (K₀ + nScr) : ℕ) * T_step (mapRSeq (unrelocRData r_ds tabW) t'))
        (0 + (tabW + pk prefOps o)) ∧
      ∀ q' ∈ ((μ_step (mapRSeq (unrelocRData r_ds tabW) t')).map (mapRStep rel)).support,
        q'.data.Bounded w ∧ (0 ≤ q'.data.frontier ∧
          q'.data.frontier ≤ 0 + obliviousSpaceBound tabW minInit sb (prefOps ++ [o]) ∧
          q'.data.regs P'.baseReg = 0) ∧
        decode o (q'.data.regs ∘ Fin.castAdd _) = some q'.result ∧
        ∀ addr < 0, q'.data.mem addr = t'.data.mem addr := by
  intro tabW minInit rel t' ht'
  rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
  obtain ⟨hbd, hfi, hpbd, hdist, hq⟩ := hstep t ht
  have hpk : Fits w (pk prefOps o + tabW) := by fits
  have hcd := compileMixedRCodeReloc_execRCodeDist L hmS hm1 haw hok hflc hflf hrep htb
    le_rfl hpk hpbd (by simpa only [zero_add] using hdist)
  have hpr := r_prepare_append hin_eq encode (subAuxRegs L.B mScr 0 tabW w Lc Lf) o
    t.data.regs (memInsert 0 tabW tabMem t.data.mem) (t.data.frontier + tabW)
  refine ⟨relocEmbRMixed_bounded L.B hok hflc hflf htb hbd
      (fits_add_tabW hfit_pk hdist.frontier_le),
    input_fits_addCases hin_eq hfi,
    hpr ▸ relocEmbRMixed_bounded L.B hok hflc hflf htb hpbd
      (fits_add_tabW hfit_pk hdist.frontier_le),
    ?_, fun q' hq' => ?_⟩
  · have hpk_le : pk prefOps o + tabW ≤ 0 + (tabW + pk prefOps o) := by omega
    have hpr' : P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o (rel t.data) =
        rel (P.prepare encode o t.data) := hpr
    have hseq : mapRSeq (unrelocRData r_ds tabW) (mapRSeq rel t) = t := by
      simp only [mapRSeq, rel, unrelocRData_relocEmbRMixed]
    rw [hseq]
    dsimp only [mapRSeq]
    rw [hc_eq, hpr']
    simpa only [PMF.map_comp, Function.comp_def, mapRStep, tabW] using hcd.1.mono_peak hpk_le
  · rcases (PMF.mem_support_map_iff _ _ _).mp hq' with ⟨q, hq0, rfl⟩
    have hq0' : q ∈ (μ_step t).support := by
      simpa only [mapRSeq, rel, unrelocRData_relocEmbRMixed] using hq0
    obtain ⟨hqbd, ⟨_, hqhi, _⟩, hqdec, _⟩ := hq q hq0'
    have hqfr_le :=
      hdist.post_frontier_le q.data ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq0', rfl⟩)
    refine ⟨relocEmbRMixed_bounded L.B hok hflc hflf htb hqbd (fits_add_tabW hfit_pk hqfr_le),
      ⟨Nat.zero_le _, ?_, hb_eq ▸ append_subBaseReg L.B q.data.regs⟩,
      by simpa only [mapRStep, rel, relocEmbRMixed, Function.comp_def, Fin.append_left] using hqdec,
      fun addr hlt => absurd hlt (Nat.not_lt_zero addr)⟩
    rw [obliviousSpaceBound_append_singleton]
    dsimp only [mapRStep, rel, relocEmbRMixed, tabW] at hqhi ⊢
    omega

private theorem execRSteps_lower_reloc_zero {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedRCodeReloc hmS hm1 L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z} {w Lc Lf : ℕ}
    {sb : List S.Op → ℕ} {pk : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)} (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    {tabMem : ℕ → ℕ} (hrep : (L.B.bank 0 w Lc Lf).Rep tabMem)
    (htb : ∀ a < L.B.tableWords Lc Lf, Fits w (tabMem a)) {prefOps remOps : List S.Op}
    (hfit_pk : Resizable.Randomized.ObliviousPeakFits w 0
      (fun p o => L.B.tableWords Lc Lf + pk p o) prefOps remOps)
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (hsteps : Resizable.Randomized.ExecSteps (capRSubroutine Lc Lf P) S Latent w 0 sb pk encode
      decode prefOps remOps ν ν_final T_ops) :
    let rel := relocEmbRMixed L.B r_ds mScr (L.B.tableWords Lc Lf) w Lc Lf tabMem
    Resizable.Randomized.ExecSteps P' S Latent w 0
      (obliviousSpaceBound (L.B.tableWords Lc Lf) (max 1 (L.B.extraWords Lc Lf)) sb)
      (fun p o => L.B.tableWords Lc Lf + pk p o) (fun o => Fin.addCases (encode o) (fun _ => 0))
      (fun o regs => decode o (regs ∘ Fin.castAdd _)) prefOps remOps
      (ν.map fun t => ⟨t.latent, rel t.data, t.transcript⟩)
      (ν_final.map fun t => ⟨t.latent, rel t.data, t.transcript⟩)
      ((max 3 (K₀ + nScr) : ℕ) * T_ops) := by
  intro rel
  change Resizable.Randomized.ExecSteps P' S Latent w 0 _ _ _ _ prefOps remOps
    (ν.map (mapRSeq rel)) (ν_final.map (mapRSeq rel)) _
  induction hsteps with
  | nil pref ν => simpa only [mul_zero] using
      Resizable.Randomized.ExecSteps.nil (S := S) pref (ν.map (mapRSeq rel))
  | @cons pref o os ν ν_final μ_step T_step T_rest hstep _ ih =>
    rw [Resizable.Randomized.obliviousPeakFits_cons] at hfit_pk
    have hst := r_reloc_step_lower L mScr hm1 hmS P P' hb_eq hin_eq hc_eq haw hok hflc hflf
      hrep htb hfit_pk.1 hstep
    have hax := r_execSteps_cons_aux rel (unrelocRData r_ds (L.B.tableWords Lc Lf))
      (unrelocRData_relocEmbRMixed L.B tabMem) ν μ_step T_step T_rest (K := max 3 (K₀ + nScr))
    exact hax.2 ▸ Resizable.Randomized.ExecSteps.cons hst (hax.1 ▸ ih hfit_pk.2)

/-! ## §3. Unshifted and Zero-Base Relocated `ObliviousSequenceImpl` Bridges -/

private def ResizInitPrefix {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (initPrefix : RCode .standard (r_ds + subAuxCount qTab mScr))
    (x₀ : RData (r_ds + subAuxCount qTab mScr)) (params : Fin k_init → ℕ)
    (w base Lc Lf L_peak prefTime : ℕ) : Prop :=
  ∃ x_mid : RData (r_ds + subAuxCount qTab mScr),
    RDemonicExec w L_peak initPrefix x₀ prefTime (· = x_mid) ∧
    x_mid.Bounded w ∧ x_mid.frontier = base + L.B.tableWords Lc Lf ∧
    (L.B.bank base w Lc Lf).Rep x_mid.mem ∧ (∀ addr < base, x_mid.mem addr = x₀.mem addr) ∧
    (∀ j, x_mid.regs (Fin.natAdd r_ds j) =
      subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf j) ∧
    ∀ j, x_mid.regs (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)) = params j

private theorem unshiftedRObliv_init_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (initPrefix : RCode .standard (r_ds + subAuxCount qTab mScr))
    (hinit_eq : P'.initCode = .seq initPrefix (compileMixedRCode hmS L.emitOp P.initCode))
    {S : ObliviousSequenceSpec.{u, v}} {w base Lc Lf prefTime : ℕ} {params : Fin k_init → ℕ}
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine Lc Lf P) S w
      (base + L.B.tableWords Lc Lf) params)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (base + L.B.tableWords Lc Lf))
    (hinit_av : OblivRInitAbove (base + L.B.tableWords Lc Lf) C)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hfit₀ : Fits w (base + obliviousSpaceBound (L.B.tableWords Lc Lf)
      (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []))
    (hpref : ResizInitPrefix L mScr P initPrefix x₀ params w base Lc Lf
      (base + obliviousSpaceBound (L.B.tableWords Lc Lf)
        (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) prefTime) :
    let tabW := L.B.tableWords Lc Lf
    let aux := subAuxRegs L.B mScr base tabW w Lc Lf
    let K := max 1 (K₀ + nScr)
    let sb' := obliviousSpaceBound tabW (max 1 (L.B.extraWords Lc Lf)) C.spaceBound
    ∃ ν₀' : PMF (LatentState C.Latent (RData (r_ds + subAuxCount qTab mScr))),
      ExecRCodeDist w P'.initCode x₀ (ν₀'.map LatentState.data)
        ((prefTime : ℝ≥0∞) + K * C.initTime) (base + sb' []) ∧
      (Fits w (base + sb' []) ∧ Fits w Lc ∧ ∃ ν_ds, C.initInv ν_ds ∧
        (∀ t ∈ ν_ds.support, (L.B.bank base w Lc Lf).Rep t.data.mem) ∧
        ν₀' = ν_ds.map fun t => ⟨t.latent, embedRData aux t.data⟩) ∧
      ∀ t ∈ ν₀'.support, ∀ addr < base, t.data.mem addr = x₀.mem addr := by
  intro tabW aux K sb'
  obtain ⟨x_mid, hd, hbd_m, hfr_m, hrep_m, hmem_m, haux_m, hpar_m⟩ := hpref
  have hle_sb : base + (tabW + C.spaceBound []) ≤ base + sb' [] := by
    dsimp only [sb', obliviousSpaceBound]
    omega
  obtain ⟨ν_ds, he_ds, hinv_ds⟩ := hinit_av (hbd_m.comap _) hfr_m hpar_m (by fits)
  obtain ⟨hcd_ds, _⟩ := compileMixedRCode_execRCodeDistAbove
    (x := x_mid.comap (Fin.castAdd (subAuxCount qTab mScr))) L hmS haw hok hflc hflf
    hfsp hrep_m (hbd_m.comap _) (by simpa only [capRSubroutine, add_assoc] using he_ds)
  have hcd_mid : ExecRCodeDist w (compileMixedRCode hmS L.emitOp P.initCode) x_mid
      ((ν_ds.map fun t => ⟨t.latent, embedRData aux t.data⟩).map LatentState.data)
      (K * C.initTime) (base + sb' []) := by
    rw [embedRData_eq_of aux haux_m]
    simpa only [PMF.map_comp, Function.comp_def, tabW, aux, K, add_assoc] using
      hcd_ds.mono_peak hle_sb
  refine ⟨ν_ds.map fun t => ⟨t.latent, embedRData aux t.data⟩,
    hinit_eq ▸ (ExecRCodeDist.of_demonicExec hd).seq_pure hcd_mid,
    ⟨hfit₀, hflc, ν_ds, hinv_ds, fun t ht => bank_rep_preserves_outside hrep_m fun a _ ha =>
      he_ds.mem_agree t.data ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩) a ha, rfl⟩,
    fun t' ht' => ?_⟩
  supp_cases ht' with ⟨t, ht, rfl⟩
  exact fun addr hlt => (he_ds.mem_agree t.data ((PMF.mem_support_map_iff _ _ _).mpr
    ⟨t, ht, rfl⟩) addr (hlt.trans_le (Nat.le_add_right _ _))).trans (hmem_m addr hlt)

private noncomputable def unshiftedROblivImpl {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedRCode hmS L.emitOp P.code)
    (initPrefix : RCode .standard (r_ds + subAuxCount qTab mScr))
    (hinit_eq : P'.initCode = .seq initPrefix (compileMixedRCode hmS L.emitOp P.initCode))
    {S : ObliviousSequenceSpec.{u, v}} {wMin w base Lc Lf prefTime : ℕ}
    {params : Fin k_init → ℕ} {params' : Fin k' → ℕ}
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine Lc Lf P) S w
      (base + L.B.tableWords Lc Lf) params)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w) (hinit_av : OblivRInitAbove (base + L.B.tableWords Lc Lf) C)
    (hsteps_av : OblivRStepsAbove (base + L.B.tableWords Lc Lf) C)
    (hflc_of : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)}, x₀.Bounded w →
      (∀ j, x₀.regs (P'.initParams j) = params' j) → Fits w Lc)
    (hpref : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)}, x₀.Bounded w → x₀.frontier = base →
      (∀ j, x₀.regs (P'.initParams j) = params' j) →
      Fits w (base + obliviousSpaceBound (L.B.tableWords Lc Lf)
        (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) →
      ResizInitPrefix L mScr P initPrefix x₀ params w base Lc Lf
        (base + obliviousSpaceBound (L.B.tableWords Lc Lf)
          (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) prefTime) :
    Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base params' :=
  let rAux := subAuxCount qTab mScr
  let tabW := L.B.tableWords Lc Lf
  let aux := subAuxRegs L.B mScr base tabW w Lc Lf
  let K := max 1 (K₀ + nScr)
  let sb' := obliviousSpaceBound tabW (max 1 (L.B.extraWords Lc Lf)) C.spaceBound
  { Latent := C.Latent, spaceBound := sb', peakSpaceBound := fun p o => tabW + C.peakSpaceBound p o
    initTime := (prefTime : ℝ≥0∞) + K * C.initTime, initPotential := K * C.initPotential
    charge := fun o => K * C.charge o, encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)
    initInv := fun ν₀' => Fits w (base + sb' []) ∧ Fits w Lc ∧ ∃ ν_ds, C.initInv ν_ds ∧
      (∀ t ∈ ν_ds.support, (L.B.bank base w Lc Lf).Rep t.data.mem) ∧
      ν₀' = ν_ds.map fun t => ⟨t.latent, embedRData aux t.data⟩
    bounded := fun ⟨hfit₀, hflc, ν_ds, hinv, _, hν⟩ t' ht' => by
      rcases (PMF.mem_support_map_iff _ _ _).mp (hν ▸ ht') with ⟨t, ht, rfl⟩
      obtain ⟨_, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L hpar haw' (fits_minInit_of_obliv hfit₀)
      exact subAuxRegs_rBounded hok hflc hflf hfsp (C.bounded hinv t ht)
    frontier_le := fun ⟨_, _, ν_ds, hinv, _, hν⟩ t' ht' => by
      rcases (PMF.mem_support_map_iff _ _ _).mp (hν ▸ ht') with ⟨t, ht, rfl⟩
      obtain ⟨hlo, hhi, _⟩ := C.frontier_le hinv t ht
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) hlo, hhi.trans (by
          dsimp only [sb', obliviousSpaceBound]
          omega), hb_eq ▸ append_subBaseReg L.B t.data.regs⟩,
    init_exec := fun hx₀ hfr₀ hpar₀ hfit₀ =>
      let ⟨haw, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L hpar haw' (fits_minInit_of_obliv hfit₀)
      unshiftedRObliv_init_exec L mScr hmS P P' initPrefix hinit_eq C haw hok
        (hflc_of hx₀ hpar₀) hflf hfsp hinit_av hfit₀ (hpref hx₀ hfr₀ hpar₀ hfit₀),
    steps_exec := fun ops ν₀' hval hpk' ⟨hfit₀, hflc, ν_ds, hinv, hrep, hν⟩ => by
      subst hν
      obtain ⟨haw, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L hpar haw' (fits_minInit_of_obliv hfit₀)
      obtain ⟨ν_fin, T_ops, hst, hcon, hbd⟩ :=
        hsteps_av ops ν_ds hval ((obliviousPeakFits_shift C.peakSpaceBound [] ops).mp hpk') hinv
      have hst' := execRStepsAbove_lower L mScr hmS P P' hb_eq hin_eq hc_eq haw hok hflc hflf
        hfsp hst fun t ht => by
          supp_cases ht with ⟨t₀, ht₀, rfl⟩
          exact hrep t₀ ht₀
      refine ⟨ν_fin.map fun t => ⟨t.latent, embedRData aux t.data, t.transcript⟩, K * T_ops, ?_,
        by simpa only [PMF.map_comp, Function.comp_def] using hcon,
        (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq
          (by simp only [mul_add, Nat.cast_mul, List.sum_map_mul_left, K])⟩
      simpa only [PMF.map_comp, Function.comp_def, rAux, sb', tabW, aux, K,
        SeqOutcome.ofLatentState] using hst' }

private theorem relocZero_init_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    {S : ObliviousSequenceSpec.{u, v}} {w Lc Lf prefTime : ℕ}
    {params : Fin k_init → ℕ}
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine Lc Lf P) S w 0
      params)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (initPrefix : RCode .standard (r_ds + subAuxCount qTab mScr))
    (hinit_eq : P'.initCode = .seq initPrefix (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode))
    {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hfit₀ : Fits w (0 + obliviousSpaceBound (L.B.tableWords Lc Lf)
      (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []))
    (hpref : ResizInitPrefix L mScr P initPrefix x₀ params w 0 Lc Lf
      (0 + obliviousSpaceBound (L.B.tableWords Lc Lf)
        (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) prefTime) :
    let tabW := L.B.tableWords Lc Lf
    let K := max 3 (K₀ + nScr)
    ∃ (ν₀ : PMF (LatentState C.Latent (RData r_ds))) (tabMem : ℕ → ℕ),
      ExecRCodeDist w P'.initCode x₀ ((ν₀.map fun t => ⟨t.latent, relocEmbRMixed L.B r_ds mScr
          tabW w Lc Lf tabMem t.data⟩).map LatentState.data)
        ((prefTime : ℝ≥0∞) + K * C.initTime)
        (0 + obliviousSpaceBound tabW (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) ∧
      (L.B.bank 0 w Lc Lf).Rep tabMem ∧ (∀ a < tabW, Fits w (tabMem a)) ∧ C.initInv ν₀ := by
  intro tabW K
  let L_pk := 0 + obliviousSpaceBound tabW (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []
  obtain ⟨x_mid, hd_pre, hbd_m, hfr_m, hrep_m, _, haux_m, hpar_m⟩ := hpref
  let x_un := unrelocRData r_ds tabW x_mid
  have hpk_le : C.spaceBound [] + tabW ≤ L_pk := by
    dsimp only [L_pk, obliviousSpaceBound, tabW]
    omega
  obtain ⟨ν₀, he_ds, hinv_ds, _⟩ := C.init_exec (unrelocRData_bounded hbd_m)
    (Nat.sub_eq_zero_of_le hfr_m.le) (fun j => hpar_m j) (by fits)
  have htb : ∀ a < tabW, Fits w (x_mid.mem a) := fun a _ => hbd_m.mem_fits a
  have hcd := compileMixedRCodeReloc_execRCodeDist (L_peak := C.spaceBound []) L hmS hm1 haw hok
    hflc hflf hrep_m htb le_rfl (by fits) (unrelocRData_bounded hbd_m)
    (by simpa only [capRSubroutine, zero_add] using he_ds)
  have hrel_eq : relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x_mid.mem x_un = x_mid :=
    relocEmbRMixed_unreloc L.B (hfr_m ▸ Nat.le_add_left tabW 0) haux_m
  have hcd1 := hcd.1.mono_peak hpk_le
  rw [hrel_eq] at hcd1
  exact ⟨ν₀, x_mid.mem, by simpa only [hinit_eq, PMF.map_comp, Function.comp_def, tabW, K] using
    (ExecRCodeDist.of_demonicExec hd_pre).seq_pure hcd1, hrep_m, htb, hinv_ds⟩

private noncomputable def relocZeroROblivImpl {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedRCodeReloc hmS hm1 L.emitOp P.code)
    (initPrefix : RCode .standard (r_ds + subAuxCount qTab mScr))
    (hinit_eq : P'.initCode = .seq initPrefix (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode))
    {S : ObliviousSequenceSpec.{u, v}} {wMin w Lc Lf prefTime : ℕ}
    {params : Fin k_init → ℕ} {params' : Fin k' → ℕ}
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine Lc Lf P) S w 0
      params) (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hflc_of : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)}, x₀.Bounded w →
      (∀ j, x₀.regs (P'.initParams j) = params' j) → Fits w Lc)
    (hpref : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)}, x₀.Bounded w → x₀.frontier = 0 →
      (∀ j, x₀.regs (P'.initParams j) = params' j) →
      Fits w (0 + obliviousSpaceBound (L.B.tableWords Lc Lf)
        (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) →
      ResizInitPrefix L mScr P initPrefix x₀ params w 0 Lc Lf
        (0 + obliviousSpaceBound (L.B.tableWords Lc Lf)
          (max 1 (L.B.extraWords Lc Lf)) C.spaceBound []) prefTime) :
    Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w 0 params' :=
  let rAux := subAuxCount qTab mScr
  let tabW := L.B.tableWords Lc Lf
  let K := max 3 (K₀ + nScr)
  let sb' := obliviousSpaceBound tabW (max 1 (L.B.extraWords Lc Lf)) C.spaceBound
  { Latent := C.Latent, spaceBound := sb', peakSpaceBound := fun p o => tabW + C.peakSpaceBound p o
    initTime := (prefTime : ℝ≥0∞) + K * C.initTime, initPotential := K * C.initPotential
    charge := fun o => K * C.charge o, encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)
    initInv := fun ν₀' => Fits w (0 + sb' []) ∧ Fits w Lc ∧ ∃ ν_ds tabMem,
      C.initInv ν_ds ∧ (L.B.bank 0 w Lc Lf).Rep tabMem ∧ (∀ a < tabW, Fits w (tabMem a)) ∧
      ν₀' = ν_ds.map fun t => ⟨t.latent, relocEmbRMixed L.B r_ds mScr tabW w Lc Lf tabMem t.data⟩
    bounded := fun ⟨hfit₀, hflc, ν_ds, tabMem, hinv, _, htb, hν⟩ t' ht' => by
      rcases (PMF.mem_support_map_iff _ _ _).mp (hν ▸ ht') with ⟨t, ht, rfl⟩
      obtain ⟨_, hok, hflf, _⟩ := mixed_resiz_bank_ok L hpar haw' (fits_minInit_of_obliv hfit₀)
      obtain ⟨_, hfl, _⟩ := C.frontier_le hinv t ht
      exact relocEmbRMixed_bounded L.B hok hflc hflf htb (C.bounded hinv t ht) (by
        dsimp only [sb', obliviousSpaceBound] at hfit₀
        fits)
    frontier_le := fun ⟨_, _, ν_ds, _, hinv, _, _, hν⟩ t' ht' => by
      rcases (PMF.mem_support_map_iff _ _ _).mp (hν ▸ ht') with ⟨t, ht, rfl⟩
      obtain ⟨_, hfl, _⟩ := C.frontier_le hinv t ht
      exact ⟨Nat.zero_le _, by
          dsimp only [relocEmbRMixed, sb', obliviousSpaceBound]
          omega, hb_eq ▸ append_subBaseReg L.B t.data.regs⟩,
    init_exec := fun {x₀} hx₀ hfr₀ hpar₀ hfit₀ => by
      obtain ⟨haw, hok, hflf, _⟩ := mixed_resiz_bank_ok L hpar haw' (fits_minInit_of_obliv hfit₀)
      have hflc := hflc_of hx₀ hpar₀
      obtain ⟨ν_ds, tabMem, hdist, hrepB, htb, hinv_ds⟩ :=
        relocZero_init_exec L mScr hm1 hmS P P' C haw hok hflc hflf initPrefix hinit_eq hfit₀
          (hpref hx₀ hfr₀ hpar₀ hfit₀)
      exact ⟨ν_ds.map fun t => ⟨t.latent, relocEmbRMixed L.B r_ds mScr tabW w Lc Lf tabMem t.data⟩,
        hdist, ⟨hfit₀, hflc, ν_ds, tabMem, hinv_ds, hrepB, htb, rfl⟩,
        fun _ _ addr hlt => absurd hlt (Nat.not_lt_zero addr)⟩,
    steps_exec := fun ops ν₀' hval hpk' ⟨hfit₀, hflc, ν_ds, tabMem, hinv, hrepB, htb, hν⟩ => by
      subst hν
      obtain ⟨haw, hok, hflf, _⟩ := mixed_resiz_bank_ok L hpar haw' (fits_minInit_of_obliv hfit₀)
      obtain ⟨ν_fin, T_ops, hst, hcon, hbd⟩ :=
        C.steps_exec ops ν_ds hval (obliviousPeakFits_of_add_left hpk') hinv
      have hst' := execRSteps_lower_reloc_zero L mScr hm1 hmS P P' hb_eq hin_eq hc_eq
        haw hok hflc hflf hrepB htb hpk' hst
      refine ⟨ν_fin.map fun t =>
          ⟨t.latent, relocEmbRMixed L.B r_ds mScr tabW w Lc Lf tabMem t.data, t.transcript⟩,
        K * T_ops, ?_, by simpa only [PMF.map_comp, Function.comp_def] using hcon,
        (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq
          (by simp only [mul_add, Nat.cast_mul, List.sum_map_mul_left, K])⟩
      simpa only [PMF.map_comp, Function.comp_def, rAux, sb', tabW, K,
        SeqOutcome.ofLatentState] using hst' }

/-! ## §4. Mixed, Space-Efficient, and Full-Word Elimination Theorems -/

/-- Eliminate `MixedOpFamily` operations from unshifted `Resizable.Randomized.ObliviousSequenceImpl`
under mid-operation lower confinement (`OblivRInitAbove` and `OblivRStepsAbove`), with zero outer
`Fits` or `cMax * (Lc + 1) < w` guards. -/
theorem elimMixed_resizableObliviousSequence (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) : ∃ (rAux aMax cMax wMin K C_bd : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine Lc Lf P) S w
          (base + tabW Lc Lf) params),
        max (aMax * Lf) wMin ≤ w →
        OblivRInitAbove (base + tabW Lc Lf) C → OblivRStepsAbove (base + tabW Lc Lf) C →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base
            (Fin.append params ![Lc, Lf, w]),
          C'.Latent = C.Latent ∧
          C'.spaceBound = obliviousSpaceBound (tabW Lc Lf) (extra Lc Lf) C.spaceBound ∧
          C'.peakSpaceBound = (fun p o => tabW Lc Lf + C.peakSpaceBound p o) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_resiz_ctx F hε
  let P' := wrapRSubroutine L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), 10 * C_bd,
    L.B.tableWords, fun Lc Lf => max 1 (L.B.extraWords Lc Lf),
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16 +
      9 * max 1 (L.B.extraWords Lc Lf), P',
    wrapRSubroutine_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    wrapInitParams_castAdd r_ds qTab mScr P.initParams, rfl,
    wrapRSubroutine_init_not_readsWidth hmB hmS L.hnw,
    fun h => compileMixedRCode_not_readsWidth hmS L.hnw h,
    (fun Lc Lf =>
      let ⟨h1, h2a, h2b⟩ := hbd Lc Lf
      ⟨h1, scale_extra_build_bound C_bd h2a h2b⟩),
    fun {S w base Lc Lf params} C haw' hinit hsteps =>
      ⟨unshiftedROblivImpl L mScr hmS P P' rfl rfl rfl (wrapRInitPrefixBody r_ds L.B mScr hmB) rfl
          C hpar haw' hinit hsteps (fun hx₀ hpar₀ => fits_lc_of_wrapInit hx₀ hpar₀)
          (fun {x₀} hx₀ hfr₀ hpar₀ hfit₀ => by
            obtain ⟨_, _, _, _, hpref⟩ := mixed_resiz_init_pref (base := base) (Lc := Lc)
              (Lf := Lf) (sb := 0) L hmB P hpar haw' (fits_minInit_of_obliv hfit₀)
            obtain ⟨x_mid, e, hbd, hfr, hrep, hmem, haux, hleft⟩ := hpref hx₀ hfr₀ hpar₀
            exact ⟨x_mid, e.mono_peak (Nat.add_le_add_left ((Nat.zero_add _).le.trans
                (le_max_right _ _)) base), hbd, hfr, hrep, hmem, haux, hleft⟩),
        rfl, rfl, rfl, (add_comm _ _).le, rfl, fun _ => rfl, rfl, rfl⟩⟩

/-- Eliminate `MixedOpFamily` operations from zero-base `Resizable.Randomized.ObliviousSequenceImpl`
via `wrapRSubroutineReloc`, requiring zero caller write/shrink confinement (`0` outer `Fits`
guards). -/
theorem elimMixed_resizableObliviousSequence_reloc_zero (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) : ∃ (rAux aMax cMax wMin K C_bd : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w Lc Lf : ℕ} {params : Fin k_init → ℕ}
        (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine Lc Lf P) S w 0
          params), max (aMax * Lf) wMin ≤ w →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w 0
            (Fin.append params ![Lc, Lf, w]),
          C'.Latent = C.Latent ∧
          C'.spaceBound = obliviousSpaceBound (tabW Lc Lf) (extra Lc Lf) C.spaceBound ∧
          C'.peakSpaceBound = (fun p o => tabW Lc Lf + C.peakSpaceBound p o) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_resiz_ctx F hε
  have hm1 : 1 ≤ mScr := Nat.le_trans (by decide) ((Nat.le_add_left 16 _).trans hmB)
  let P' := wrapRSubroutineReloc L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 3 (K₀ + nScr), 10 * C_bd,
    L.B.tableWords, fun Lc Lf => max 1 (L.B.extraWords Lc Lf),
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16 +
      9 * max 1 (L.B.extraWords Lc Lf), P',
    wrapRSubroutine_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    wrapInitParams_castAdd r_ds qTab mScr P.initParams, rfl,
    fun h => not_or.mpr ⟨wrapRInitPrefixBody_not_readsWidth L.B mScr hmB,
      compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h⟩,
    fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h,
      fun Lc Lf =>
      let ⟨h1, h2a, h2b⟩ := hbd Lc Lf
      ⟨h1, scale_extra_build_bound C_bd h2a h2b⟩,
    fun {S w Lc Lf params} C haw' =>
      ⟨relocZeroROblivImpl L mScr hm1 hmS P P' rfl rfl rfl (wrapRInitPrefixBody r_ds L.B mScr hmB)
          rfl C hpar haw' (fun hx₀ hpar₀ => fits_lc_of_wrapInit hx₀ hpar₀)
          (fun {x₀} hx₀ hfr₀ hpar₀ hfit₀ => by
            obtain ⟨_, _, _, _, hpref⟩ := mixed_resiz_init_pref (base := 0) (Lc := Lc) (Lf := Lf)
              (sb := 0) L hmB P hpar haw' (fits_minInit_of_obliv hfit₀)
            obtain ⟨x_mid, e, hbd, hfr, hrep, hmem, haux, hleft⟩ := hpref hx₀ hfr₀ hpar₀
            exact ⟨x_mid, e.mono_peak (Nat.add_le_add_left ((Nat.zero_add _).le.trans
                (le_max_right _ _)) 0), hbd, hfr, hrep, hmem, haux, hleft⟩),
        rfl, rfl, rfl, (add_comm _ _).le, rfl, fun _ => rfl, rfl, rfl⟩⟩

/-- Space-efficient `L = Lf` (`Lc = 0`) unshifted specialization, scoping `L ≤ logWidth Cw M` to
the `O((max M 1) ^ δ)` space and build-time bounds (`Cw = 0` gives `logWidth 0 M = 0`). -/
theorem elimFriendly_space_resizableObliviousSequence (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (rAux aMax wMin K C_bd : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧ (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w base L : ℕ} {params : Fin k_init → ℕ}
        (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine 0 L P) S w
          (base + tabW L) params), max (aMax * L) wMin ≤ w →
        OblivRInitAbove (base + tabW L) C → OblivRStepsAbove (base + tabW L) C →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base
            (Fin.append params ![0, L, w]),
          C'.Latent = C.Latent ∧
          C'.spaceBound = obliviousSpaceBound (tabW L) (extra L) C.spaceBound ∧
          C'.peakSpaceBound = (fun p o => tabW L + C.peakSpaceBound p o) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨rAux, aMax, _, wMin, K, C₀, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableObliviousSequence F P (ε := min δ 1 / (max Cw 1 : ℕ))
      (div_pos (lt_min hδ zero_lt_one) (by positivity))
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    (fun L => (hbd 0 L).1), space_logWidth_bounds hδ fun L => by
      obtain ⟨_, he, hb⟩ := hbd 0 L
      simpa only [Nat.mul_zero, pow_zero] using And.intro he hb,
    fun C haw hinit hsteps => helim C haw hinit hsteps⟩

/-- Space-efficient `L = Lf` (`Lc = 0`) zero-base relocated specialization under
`L ≤ logWidth Cw M` with zero caller write/shrink confinement. -/
theorem elimFriendly_space_resizableObliviousSequence_reloc_zero (F : MixedOpFamily)
    {r_ds k_init : ℕ} (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (rAux aMax wMin K C_bd : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧ (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w L : ℕ} {params : Fin k_init → ℕ}
        (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine 0 L P) S w 0
          params), max (aMax * L) wMin ≤ w →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w 0
            (Fin.append params ![0, L, w]),
          C'.Latent = C.Latent ∧
          C'.spaceBound = obliviousSpaceBound (tabW L) (extra L) C.spaceBound ∧
          C'.peakSpaceBound = (fun p o => tabW L + C.peakSpaceBound p o) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨rAux, aMax, _, wMin, K, C₀, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableObliviousSequence_reloc_zero F P (ε := min δ 1 / (max Cw 1 : ℕ))
      (div_pos (lt_min hδ zero_lt_one) (by positivity))
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    (fun L => (hbd 0 L).1), space_logWidth_bounds hδ fun L => by
      obtain ⟨_, he, hb⟩ := hbd 0 L
      simpa only [Nat.mul_zero, pow_zero] using And.intro he hb,
    fun C haw => helim C haw⟩

/-- Full-word `L = w` unshifted specialization under `FullWordFriendly`, preserving unchanged
initialization parameters `params : Fin k_init → ℕ`. -/
theorem elimFriendly_fullWord_resizableObliviousSequence (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (rAux wMin K C_bd : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧ (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w base : ℕ} {params : Fin k_init → ℕ}
        (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine 0 w P) S w
          (base + tabW w) params),
        wMin ≤ w → OblivRInitAbove (base + tabW w) C → OblivRStepsAbove (base + tabW w) C →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base params,
          C'.Latent = C.Latent ∧
          C'.spaceBound = obliviousSpaceBound (tabW w) (extra w) C.spaceBound ∧
          C'.peakSpaceBound = (fun p o => tabW w + C.peakSpaceBound p o) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), 10 * C_bd, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w),
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19 + 9 * max 1 (L.B.extraWords 0 w),
    P', wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P, fun _ => rfl,
    rfl, fun h => compileMixedRCode_not_readsWidth hmS L.hnw h, htab,
    fun {w M} hw_log => scale_extra_build_bound C_bd (hbd_log hw_log).1 (hbd_log hw_log).2,
    fun {S w base params} C hwm hinit hsteps => ?_⟩
  have haw' : max (1 * w) wMin ≤ w := max_le (one_mul w).le hwm
  exact ⟨unshiftedROblivImpl L mScr hmS P P' rfl rfl rfl (.seq (.ofCode (initFullWordParamsCode r_ds
      qTab mScr)) (wrapRInitPrefixBody r_ds L.B mScr hmB)) rfl C (fw_lift_par hpar) haw' hinit
      hsteps (fun _ _ => fits_zero w) (fun {x₀} hx₀ hfr₀ hpar₀ hfit₀ => by
        obtain ⟨_, _, _, _, x_mid, e, hbd, hfr, hrep, hmem, haux, hleft⟩ :=
          fw_initPrefix_demonicExec L hmB hpar haw' (L_peak := base + obliviousSpaceBound
            (L.B.tableWords 0 w) (max 1 (L.B.extraWords 0 w)) C.spaceBound [])
            (Nat.add_le_add_left (le_max_right _ _) base) (fits_minInit_of_obliv hfit₀) hx₀ hfr₀
        exact ⟨x_mid, e, hbd, hfr, hrep, hmem, haux,
          fun j => (hleft (P.initParams j)).trans (hpar₀ j)⟩),
    rfl, rfl, rfl, (add_comm _ _).le, rfl, fun _ => rfl, rfl, rfl⟩

/-- Full-word `L = w` zero-base relocated specialization under `FullWordFriendly`, preserving
unchanged `params : Fin k_init → ℕ` and requiring zero caller write/shrink confinement. -/
theorem elimFriendly_fullWord_resizableObliviousSequence_reloc_zero (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (rAux wMin K C_bd : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧ (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w : ℕ} {params : Fin k_init → ℕ}
        (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} (capRSubroutine 0 w P) S w 0
          params), wMin ≤ w →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P' S w 0 params,
          C'.Latent = C.Latent ∧
          C'.spaceBound = obliviousSpaceBound (tabW w) (extra w) C.spaceBound ∧
          C'.peakSpaceBound = (fun p o => tabW w + C.peakSpaceBound p o) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 3 (K₀ + nScr), 10 * C_bd, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w),
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19 + 9 * max 1 (L.B.extraWords 0 w),
    P', wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P, fun _ => rfl,
    rfl, fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h, htab,
    fun {w M} hw_log => scale_extra_build_bound C_bd (hbd_log hw_log).1 (hbd_log hw_log).2,
    fun {S w params} C hwm => ?_⟩
  have haw' : max (1 * w) wMin ≤ w := max_le (one_mul w).le hwm
  exact ⟨relocZeroROblivImpl L mScr hm1 hmS P P' rfl rfl rfl (.seq (.ofCode (initFullWordParamsCode
      r_ds qTab mScr)) (wrapRInitPrefixBody r_ds L.B mScr hmB)) rfl C (fw_lift_par hpar) haw'
      (fun _ _ => fits_zero w) (fun {x₀} hx₀ hfr₀ hpar₀ hfit₀ => by
        obtain ⟨_, _, _, _, x_mid, e, hbd, hfr, hrep, hmem, haux, hleft⟩ :=
          fw_initPrefix_demonicExec L hmB hpar haw' (base := 0) (L_peak := 0 + obliviousSpaceBound
            (L.B.tableWords 0 w) (max 1 (L.B.extraWords 0 w)) C.spaceBound [])
            (Nat.add_le_add_left (le_max_right _ _) 0) (fits_minInit_of_obliv hfit₀) hx₀ hfr₀
        exact ⟨x_mid, e, hbd, hfr, hrep, hmem, haux,
          fun j => (hleft (P.initParams j)).trans (hpar₀ j)⟩),
    rfl, rfl, rfl, (add_comm _ _).le, rfl, fun _ => rfl, rfl, rfl⟩

/-! ## §5. Dynamic `DualBankSlot` Epoch Swap -/

private noncomputable def swapBankRData {qTab r : ℕ}
    (activeEnv shadowEnv : Fin (4 * qTab + 1) → Fin r) (x : RData r) : RData r :=
  letI := Classical.propDecidable
  ⟨fun reg => if h : ∃ i, activeEnv i = reg then x.regs (shadowEnv h.choose) else x.regs reg,
    x.mem, x.frontier⟩

/-- **Dynamic `DualBankSlot` epoch swap (`dualBank_execRSteps_swap`):** copies a completed shadow
bank register environment (`shadowEnv`) into `activeEnv` (`4 * qTab + 1` registers) using
`copyBank shadowEnv activeEnv idle` (`4 * qTab + 2` instructions), preserves memory and `frontier`,
and composes directly with `C.Steps` for the new epoch. -/
theorem dualBank_execRSteps_swap {qTab r k_init : ℕ} (B : BankSpec qTab)
    (slot : DualBankSlot B) (activeEnv shadowEnv : Fin (4 * qTab + 1) → Fin r) (idle : Fin r)
    (hact_inj : Function.Injective activeEnv) (hdis : ∀ i j, activeEnv i ≠ shadowEnv j)
    {P : Resizable.SubroutineCode .standard r k_init} {S : ObliviousSequenceSpec.{u, v}}
    {base' L_peak : ℕ} {params : Fin k_init → ℕ}
    (C : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S slot.wordWidth base' params)
    (ops : List S.Op) (hv : S.ValidOpSeq ops)
    (hfit : Resizable.Randomized.ObliviousPeakFits slot.wordWidth base' C.peakSpaceBound [] ops)
    (ν_pre : PMF (LatentState C.Latent (RData r)))
    (hpre : ∀ t ∈ ν_pre.support, t.data.frontier ≤ L_peak ∧
      t.data.regs ∘ shadowEnv = slot.shadowBank.env ∧ slot.shadowBank.Rep t.data.mem)
    (hinv_post : ∀ swapData : RData r → RData r,
      (∀ t ∈ ν_pre.support, (swapData t.data).regs ∘ activeEnv = slot.shadowBank.env ∧
        slot.shadowBank.Rep (swapData t.data).mem ∧ (swapData t.data).mem = t.data.mem ∧
        (swapData t.data).frontier = t.data.frontier ∧
        ∀ reg, (∀ i, activeEnv i ≠ reg) → (swapData t.data).regs reg = t.data.regs reg) →
      C.initInv (ν_pre.map fun t => ⟨t.latent, swapData t.data⟩)) :
    ∃ (swapData : RData r → RData r) (ν_swap : PMF (LatentState C.Latent (RData r)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r))) (T_ops : ℝ≥0∞),
      ν_swap = (ν_pre.map fun t => ⟨t.latent, swapData t.data⟩) ∧
      (∀ t ∈ ν_pre.support,
        ExecRCodeDist slot.wordWidth (RCode.ofCode (B := .standard) (copyBank shadowEnv activeEnv
          idle)) t.data (PMF.pure (swapData t.data)) (4 * qTab + 2) L_peak ∧
        (swapData t.data).mem = t.data.mem ∧ (swapData t.data).frontier = t.data.frontier ∧
        (swapData t.data).regs ∘ activeEnv = slot.shadowBank.env ∧
        slot.shadowBank.Rep (swapData t.data).mem ∧
        ∀ reg, (∀ i, activeEnv i ≠ reg) → (swapData t.data).regs reg = t.data.regs reg) ∧
      C.Steps ops (ν_swap.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      ((4 * qTab + 2 : ℕ) : ℝ≥0∞) + T_ops ≤
        (4 * qTab + 2 : ℕ) + (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) := by
  let swapData : RData r → RData r := swapBankRData activeEnv shadowEnv
  let ν_swap : PMF (LatentState C.Latent (RData r)) :=
    ν_pre.map fun t => ⟨t.latent, swapData t.data⟩
  have hpre_swap : ∀ t ∈ ν_pre.support, (swapData t.data).regs ∘ activeEnv = slot.shadowBank.env ∧
      slot.shadowBank.Rep (swapData t.data).mem ∧ (swapData t.data).mem = t.data.mem ∧
      (swapData t.data).frontier = t.data.frontier ∧
      ∀ reg, (∀ i, activeEnv i ≠ reg) → (swapData t.data).regs reg = t.data.regs reg := by
    intro t ht
    obtain ⟨_, hx_env, hx_rep⟩ := hpre t ht
    refine ⟨funext fun i => ?_, hx_rep, rfl, rfl, fun reg hreg => ?_⟩
    · dsimp only [Function.comp_apply, swapData, swapBankRData]
      split_ifs with h
      · rw [hact_inj h.choose_spec]
        exact congrFun hx_env i
      · exact absurd ⟨i, rfl⟩ h
    · dsimp only [swapData, swapBankRData]
      split_ifs with h
      · exact absurd h fun ⟨i, hi⟩ => hreg i hi
      · rfl
  obtain ⟨ν_final, T_ops, hsteps, hcon, hbd⟩ :=
    C.steps_exec ops ν_swap hv hfit (hinv_post swapData hpre_swap)
  refine ⟨swapData, ν_swap, ν_final, T_ops, rfl, fun t ht => ?_, hsteps, hcon,
    by simpa only [add_assoc, Resizable.Randomized.ObliviousSequenceImpl.totalCharge] using
      add_le_add le_rfl hbd⟩
  obtain ⟨hx_fr, _, _⟩ := hpre t ht
  obtain ⟨y, hy, hym, hye, hyo⟩ := copyBank_execBounded shadowEnv activeEnv idle hact_inj
    (fun i j h => hdis j i h.symm) slot.wordWidth 0 t.data.toData
  have hy_eq : (⟨y.regs, y.mem, t.data.frontier⟩ : RData r) = swapData t.data := by
    refine RData.ext (funext fun reg => ?_) hym rfl
    dsimp only [swapData, swapBankRData]
    split_ifs with h
    · exact (congrArg y.regs h.choose_spec.symm).trans (hye h.choose)
    · exact hyo reg fun i hi => h ⟨i, hi⟩
  have hcast : ((4 * qTab + 1 + 1 : ℕ) : ℝ≥0∞) = 4 * (qTab : ℝ≥0∞) + 2 := by
    push_cast
    ring
  obtain ⟨henv, hx_rep, hmem, hfr, hoth⟩ := hpre_swap t ht
  exact ⟨hcast ▸ ExecRCodeDist.of_demonicExec
      (hy_eq ▸ RDemonicExec.of_execBounded hx_fr (Nat.zero_le _) hy),
    hmem, hfr, henv, hx_rep, hoth⟩

section NonVacuity

private def nvSubCode : Resizable.SubroutineCode (popcountFamily.toBasis .standard none none) 3 2 :=
  { baseReg := 0,
    initParams := ⟨![0, 1], fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩,
    input := ![false, false, true], input_baseReg_false := rfl, initCode := .skip,
    code := .op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 2 ![1, 2]) }

private abbrev nvSpec (w : ℕ) : ObliviousSequenceSpec.{0, 0} :=
  { Op := ℕ, Result := fun _ => ℕ, ValidOpSeq := fun ops => ∀ v ∈ ops, v < 2 ^ w,
    Contract := fun ops μ => ∀ out ∈ μ.support, out = ops.map fun v => ⟨v, v.bitIndices.length⟩ }

private theorem nv_init_ok {w base' : ℕ} {x₀ : RData 3} (hx₀ : x₀.Bounded w)
    (hfr₀ : x₀.frontier = base')
    (hpar₀ : ∀ j, x₀.regs ((capRSubroutine 0 w nvSubCode).initParams j) = ![base', w] j) :
    ∃ ν₀ : PMF (LatentState PUnit.{1} (RData 3)),
      ExecRCodeDistAbove base' w (capRSubroutine 0 w nvSubCode).initCode x₀
        (ν₀.map LatentState.data) 0 (base' + 0) ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧ t.data.frontier = base' ∧ t.data.regs 0 = base' ∧ t.data.regs 1 = w :=
  ⟨PMF.pure ⟨⟨⟩, x₀⟩, by
      simpa only [PMF.pure_map, Nat.cast_zero, Nat.add_zero, capRSubroutine, capMixedR,
        nvSubCode] using
        ExecRCodeDistAbove.of_demonicExec (RDemonicExecAbove.skip hfr₀.le hfr₀.ge rfl),
    fun _ ht => by
      rw [PMF.mem_support_pure_iff] at ht
      subst ht
      exact ⟨hx₀, hfr₀, hpar₀ 0, hpar₀ 1⟩⟩

private theorem nv_steps_avoid {w base' : ℕ} :
    ∀ (prefOps remOps : List (nvSpec w).Op) (ν : PMF (SeqOutcome PUnit.{1} (nvSpec w).Result
        (RData 3))),
      (∀ v ∈ remOps, v < 2 ^ w) →
      (∀ t ∈ ν.support, t.data.Bounded w ∧ t.data.frontier = base' ∧ t.data.regs 0 = base' ∧
        t.data.regs 1 = w ∧ t.transcript = prefOps.map fun v => ⟨v, v.bitIndices.length⟩) →
      ∃ ν_f, ExecRStepsAbove (capRSubroutine 0 w nvSubCode) (nvSpec w) PUnit.{1} base' w base'
          (fun _ => 0) (fun _ _ => 0) (fun v => ![0, 0, v]) (fun _ regs => some (regs 2))
          prefOps remOps ν ν_f (remOps.length : ℝ≥0∞) ∧
        ∀ u ∈ ν_f.support, u.transcript =
          (prefOps ++ remOps).map fun v => ⟨v, v.bitIndices.length⟩
  | prefOps, [], ν, _, hν =>
    ⟨ν, by simpa only [List.length_nil, Nat.cast_zero] using
        SeedCoupled.PrefixExecSteps.nil prefOps ν,
      fun u hu => by simpa only [List.append_nil] using (hν u hu).2.2.2.2⟩
  | prefOps, v :: rest, ν, hrem, hν => by
    have hv : v < 2 ^ w := hrem v List.mem_cons_self
    have hpc : Fits w v.bitIndices.length :=
      (popcountBitOp_le w ⟨v, hv⟩).trans_lt Nat.lt_two_pow_self
    obtain ⟨ν_f, hrest, htr⟩ := nv_steps_avoid (prefOps ++ [v]) rest
      (ν.bind fun t => (PMF.pure ⟨⟨⟩, t.data.set 2 v.bitIndices.length,
        v.bitIndices.length⟩).map fun q => t.appendStep v q)
      (fun u hu => hrem u (List.mem_cons_of_mem v hu)) fun u hu => by
      supp_cases hu with ⟨t, ht, hqt⟩
      subst hqt
      obtain ⟨hbd, hfr, hr0, hr1, htr0⟩ := hν t ht
      exact ⟨hbd.set hpc, hfr, hr0, hr1, by
        simp only [SeqOutcome.appendStep, htr0, List.map_append, List.map_cons, List.map_nil]⟩
    have hcost : (∑' t, ν t * (1 : ℝ≥0∞)) + (rest.length : ℝ≥0∞) = ((v :: rest).length : ℝ≥0∞) := by
      simp only [mul_one, PMF.tsum_coe, List.length_cons, Nat.cast_succ, add_comm]
    refine ⟨ν_f, hcost ▸ SeedCoupled.PrefixExecSteps.cons (T_step := fun _ => 1) (fun t ht => by
      obtain ⟨hbd, hfr, hr0, hr1, _⟩ := hν t ht
      let xp := (capRSubroutine 0 w nvSubCode).prepare (fun v => ![0, 0, v]) v t.data
      have hev : evalResizable w (capMixedOp 0 w (.alu (B := popcountFamily.toBasis .standard
          none none) (.inr ⟨0, Nat.zero_lt_one⟩) 2 ![1, 2])) xp =
          some (t.data.set 2 v.bitIndices.length) := by
        refine (evalResizable_of_boundedAccess (L := 0) ?_ (Nat.zero_le _)
          (popcountFamily_op_eval (d := xp.toData) 2 1 2 le_rfl hr1 rfl hv hpc)).trans
          (congrArg some (RData.ext (funext fun i => by fin_cases i <;> rfl) rfl rfl))
        trivial
      refine ⟨hbd, fun i hi => by fin_cases i <;> first | exact Bool.noConfusion hi | exact hv,
        ⟨⟨fun i => by fin_cases i <;> first | exact hbd.regs_fits _ | exact hv, hbd.mem_fits⟩,
          hbd.frontier_fits, fun _ ha => hbd.zero_above ha⟩, ?_, fun q hq => ?_⟩
      · simpa only [PMF.pure_map, Nat.cast_one, Nat.add_zero, capRSubroutine, capMixedR,
          nvSubCode, xp] using
          ExecRCodeDistAbove.of_demonicExec
            (RDemonicExecAbove.op (L_peak := base') (x := xp) hfr.le hfr.ge (by trivial) hev rfl)
      · rw [PMF.mem_support_pure_iff] at hq
        subst hq
        exact ⟨hbd.set hpc, ⟨hfr.ge, hfr.le.trans (Nat.le_add_right base' 0), hr0⟩, rfl,
          fun _ _ => rfl⟩) hrest, fun u hu => by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr u hu⟩

private theorem nv_steps_ok {w base' : ℕ} (ops : List ℕ)
    (hv : (nvSpec w).ValidOpSeq ops) (ν₀ : PMF (LatentState PUnit.{1} (RData 3)))
    (hinv : ∀ t ∈ ν₀.support,
      t.data.Bounded w ∧ t.data.frontier = base' ∧ t.data.regs 0 = base' ∧ t.data.regs 1 = w) :
    ∃ (ν_f : PMF (SeqOutcome PUnit.{1} (nvSpec w).Result (RData 3))) (T_ops : ℝ≥0∞),
      ExecRStepsAbove (capRSubroutine 0 w nvSubCode) (nvSpec w) PUnit.{1} base' w base'
        (fun _ => 0) (fun _ _ => 0) (fun v => ![0, 0, v]) (fun _ regs => some (regs 2))
        [] ops (ν₀.map SeqOutcome.ofLatentState) ν_f T_ops ∧
      (nvSpec w).Contract ops (ν_f.map SeqOutcome.transcript) ∧
      T_ops ≤ (0 : ℕ) + ((ops.map fun _ => 1).sum : ℕ) := by
  obtain ⟨ν_f, hst, htr⟩ := nv_steps_avoid [] ops (ν₀.map SeqOutcome.ofLatentState)
    hv fun t ht => by
    supp_cases ht with ⟨t₀, ht₀, rfl⟩
    exact ⟨(hinv t₀ ht₀).1, (hinv t₀ ht₀).2.1, (hinv t₀ ht₀).2.2.1, (hinv t₀ ht₀).2.2.2, rfl⟩
  exact ⟨ν_f, ops.length, hst, fun _ hu => by
    rcases (PMF.mem_support_map_iff _ _ _).mp hu with ⟨u, hu0, rfl⟩
    exact htr u hu0, by simp only [CharP.cast_eq_zero, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, zero_add, le_rfl]⟩

private def nvImpl (w base' : ℕ) :
    Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} (capRSubroutine 0 w nvSubCode) (nvSpec w)
      w base' ![base', w] :=
  { Latent := PUnit.{1}, spaceBound := fun _ => 0, peakSpaceBound := fun _ _ => 0, initTime := 0,
    initPotential := 0, charge := fun _ => 1, encode := fun v => ![0, 0, v],
    decode := fun _ regs => some (regs 2),
    initInv := fun ν => ∀ t ∈ ν.support, t.data.Bounded w ∧ t.data.frontier = base' ∧
      t.data.regs 0 = base' ∧ t.data.regs 1 = w,
    bounded := fun hinv _ ht => (hinv _ ht).1,
    frontier_le := fun hinv _ ht =>
      ⟨(hinv _ ht).2.1.ge, by simpa only [Nat.add_zero] using (hinv _ ht).2.1.le,
        (hinv _ ht).2.2.1⟩,
    init_exec := fun {_} hx₀ hfr₀ hpar₀ _ =>
      let ⟨ν₀, hed, hinv⟩ := nv_init_ok hx₀ hfr₀ hpar₀
      ⟨ν₀, hed.toExecRCodeDist, hinv, fun t ht a ha =>
        hed.mem_agree t.data ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩) a ha⟩,
    steps_exec := fun ops ν₀ hv _ hinv =>
      let ⟨ν_f, T_ops, hst, hcon, hbd⟩ := nv_steps_ok ops hv ν₀ hinv
      ⟨ν_f, T_ops, hst.toExecSteps, hcon, hbd⟩ }

private example :
    ∃ (rAux₁ rAux₂ wMin K₁ K₂ C_bd : ℕ) (extra₁ extra₂ build₁ build₂ : ℕ → ℕ)
      (P₁ : Resizable.SubroutineCode .standard (3 + rAux₁) 2)
      (P₂ : Resizable.SubroutineCode .standard (3 + rAux₂) 2)
      (tabW₁ : ℕ → ℕ),
      (∀ {w M : ℕ}, w ≤ logWidth 1 M →
        ((extra₁ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
        ((build₁ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
        ((extra₂ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
        ((build₂ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ)) ∧
      ∀ {w : ℕ}, wMin ≤ w →
        (∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} P₁ (nvSpec w) w 0
            ![0 + tabW₁ w, w],
          C'.initPotential = 0 ∧ ∀ o, C'.charge o = K₁) ∧
        (∃ C'' : Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} P₂ (nvSpec w) w 0 ![0, w],
          C''.initPotential = 0 ∧ ∀ o, C''.charge o = K₂) := by
  obtain ⟨rAux₁, wMin₁, K₁, C₁, tabW₁, extra₁, build₁, P₁, _, _, _, _, _, hlog₁, helim₁⟩ :=
    elimFriendly_fullWord_resizableObliviousSequence popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) nvSubCode 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨rAux₂, wMin₂, K₂, C₂, _, extra₂, build₂, P₂, _, _, _, _, _, hlog₂, helim₂⟩ :=
    elimFriendly_fullWord_resizableObliviousSequence_reloc_zero popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) nvSubCode 1 (δ := 1 / 2)
      (by norm_num)
  refine ⟨rAux₁, rAux₂, max 4 (max wMin₁ wMin₂), K₁, K₂, max C₁ C₂, extra₁, extra₂, build₁,
    build₂, P₁, P₂, tabW₁, fun hw => ?_, fun {w} hwm => ?_⟩
  · have hc₁ : (C₁ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hc₂ : (C₂ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    exact ⟨(hlog₁ hw).1.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity)),
      (hlog₁ hw).2.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity)),
      (hlog₂ hw).1.trans (mul_le_mul_of_nonneg_right hc₂ (by positivity)),
      (hlog₂ hw).2.trans (mul_le_mul_of_nonneg_right hc₂ (by positivity))⟩
  · obtain ⟨C', _, _, _, _, hip', hch', _, _⟩ := helim₁ (base := 0) (nvImpl w (0 + tabW₁ w))
      (((le_max_left _ _).trans (le_max_right _ _)).trans hwm) (fun {_} hx₀ hfr₀ hpar₀ _ =>
        nv_init_ok hx₀ hfr₀ hpar₀) (fun ops ν₀ hv _ hinv => nv_steps_ok ops hv ν₀ hinv)
    obtain ⟨C'', _, _, _, _, hip'', hch'', _, _⟩ := helim₂ (nvImpl w 0)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hwm)
    exact ⟨⟨C', hip'.trans (mul_zero K₁), fun o => by simp only [hch' o, nvImpl, mul_one]⟩,
      ⟨C'', hip''.trans (mul_zero K₂), fun o => by simp only [hch'' o, nvImpl, mul_one]⟩⟩

private abbrev nvSwapBank : BankSpec 1 :=
  { cMax := 2, hc2 := le_rfl, rSplit := 1, w₀ := 2, hr1 := le_rfl, hrw := by decide,
    isCompat := fun _ => true, slack := fun _ => 0, hsl := fun _ => by decide,
    subOps := fun _ _ _ => 0, nRegs := fun _ => 1, prog := fun _ => [.halt 0],
    hnw := fun _ ⟨_, hw, hr⟩ => by
      rcases List.mem_singleton.mp hw with rfl
      exact hr,
    hrun := fun _ _ _ => ⟨1, Nat.one_le_two_pow, WordRAM.Executes.of_run (fuel := 1) rfl⟩ }

private abbrev nvSwapCode : Resizable.SubroutineCode .standard 13 2 :=
  { baseReg := 11,
    initParams := ⟨![11, 0], fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩,
    input := fun _ => false, input_baseReg_false := rfl, initCode := .skip,
    code := .op (.copy 12 0) }

private abbrev nvSwapSlot : DualBankSlot nvSwapBank := ⟨0, 8, 0, 0, 10, 0, 0⟩

private theorem nvSwap_env_fits (u : Fin 5) : Fits 8 (nvSwapSlot.shadowBank.env u) :=
  TableBank.env_bounded (nvSwapBank.bank_ok 10 8 0 0 (by
    simp only [BankSpec.tableWords, BankSpec.cap, Fin.sum_univ_one, ↓reduceIte]
    decide) (Fin.forall_fin_one.mpr (by decide))) u

private abbrev nvSwapSpec : ObliviousSequenceSpec.{0, 0} :=
  { Op := Unit, Result := fun _ => ℕ, ValidOpSeq := fun _ => True,
    Contract := fun ops μ => ∀ out ∈ μ.support,
      out = ops.map fun o => ⟨o, nvSwapSlot.shadowBank.env 0⟩ }

private theorem nvSwap_steps :
    ∀ (prefOps remOps : List nvSwapSpec.Op)
      (ν : PMF (SeqOutcome PUnit.{1} nvSwapSpec.Result (RData 13))),
      (∀ t ∈ ν.support, t.data.Bounded 8 ∧ t.data.frontier = 12 ∧ t.data.regs 11 = 12 ∧
        t.data.regs 0 = nvSwapSlot.shadowBank.env 0 ∧
        t.transcript = prefOps.map fun o => ⟨o, nvSwapSlot.shadowBank.env 0⟩) →
      ∃ ν_f, Resizable.Randomized.ExecSteps nvSwapCode nvSwapSpec PUnit.{1} 8 12
          (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ regs => some (regs 12))
          prefOps remOps ν ν_f (remOps.length : ℝ≥0∞) ∧
        ∀ u ∈ ν_f.support,
          u.transcript = (prefOps ++ remOps).map fun o => ⟨o, nvSwapSlot.shadowBank.env 0⟩
  | prefOps, [], ν, hν =>
    ⟨ν, by simpa only [List.length_nil, Nat.cast_zero] using
        SeedCoupled.PrefixExecSteps.nil prefOps ν,
      fun u hu => by simpa only [List.append_nil] using (hν u hu).2.2.2.2⟩
  | prefOps, o :: rest, ν, hν => by
    let sh0 := nvSwapSlot.shadowBank.env 0
    obtain ⟨ν_f, hrest, htr⟩ := nvSwap_steps (prefOps ++ [o]) rest
      (ν.bind fun t => (PMF.pure ⟨⟨⟩, t.data.set 12 sh0, sh0⟩).map fun q => t.appendStep o q)
      fun u hu => by
      supp_cases hu with ⟨t, ht, hqt⟩
      subst hqt
      obtain ⟨hbd, hfr, hr11, hr0, htr0⟩ := hν t ht
      exact ⟨hbd.set (nvSwap_env_fits 0), hfr, hr11, hr0, by
        simp only [SeqOutcome.appendStep, htr0, List.map_append, List.map_cons, List.map_nil, sh0]⟩
    have hcost : (∑' t, ν t * (1 : ℝ≥0∞)) + (rest.length : ℝ≥0∞) = ((o :: rest).length : ℝ≥0∞) := by
      simp only [mul_one, PMF.tsum_coe, List.length_cons, Nat.cast_succ, add_comm]
    refine ⟨ν_f, hcost ▸ SeedCoupled.PrefixExecSteps.cons (T_step := fun _ => 1) (fun t ht => by
      obtain ⟨hbd, hfr, hr11, hr0, _⟩ := hν t ht
      refine ⟨hbd, fun i hi => Bool.noConfusion hi, hbd, ?_, fun q hq => ?_⟩
      · have hpr : nvSwapCode.prepare (fun _ _ => 0) o t.data = t.data := rfl
        simpa only [PMF.pure_map, hpr, nvSwapCode, hr0, Nat.cast_one, add_zero] using
          ExecRCodeDist.of_demonicExec
            (RDemonicExec.copy (w := 8) (L_peak := 12) (x := t.data) (d := 12) (s := 0) hfr.le)
      · rw [PMF.mem_support_pure_iff] at hq
        subst hq
        exact ⟨hbd.set (nvSwap_env_fits 0), ⟨hfr.ge, hfr.le, hr11⟩, rfl, fun _ _ => rfl⟩) hrest,
      fun u hu => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr u hu⟩

private noncomputable def nvSwapImpl :
    Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} nvSwapCode nvSwapSpec 8 12
      ![12, nvSwapSlot.shadowBank.env 0] :=
  { Latent := PUnit.{1}, spaceBound := fun _ => 0, peakSpaceBound := fun _ _ => 0, initTime := 0,
    initPotential := 0, charge := fun _ => 1, encode := fun _ _ => 0,
    decode := fun _ regs => some (regs 12),
    initInv := fun ν => ∀ t ∈ ν.support, t.data.Bounded 8 ∧ t.data.frontier = 12 ∧
      t.data.regs 11 = 12 ∧ t.data.regs 0 = nvSwapSlot.shadowBank.env 0,
    bounded := fun hinv _ ht => (hinv _ ht).1,
    frontier_le := fun hinv _ ht => ⟨(hinv _ ht).2.1.ge, (hinv _ ht).2.1.le, (hinv _ ht).2.2.1⟩,
    init_exec := fun {x₀} hx₀ hfr₀ hpar₀ _ =>
      ⟨PMF.pure ⟨⟨⟩, x₀⟩, by simpa only [PMF.pure_map, Nat.cast_zero, Nat.add_zero] using
          ExecRCodeDist.of_demonicExec (RDemonicExec.skip hfr₀.le rfl), fun _ ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨hx₀, hfr₀, hpar₀ 0, hpar₀ 1⟩, fun _ ht _ _ => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        rfl⟩,
    steps_exec := fun ops ν₀ _ _ hinv => by
      obtain ⟨ν_f, hst, htr⟩ := nvSwap_steps [] ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
        supp_cases ht with ⟨t₀, ht₀, rfl⟩
        exact ⟨(hinv t₀ ht₀).1, (hinv t₀ ht₀).2.1, (hinv t₀ ht₀).2.2.1, (hinv t₀ ht₀).2.2.2, rfl⟩
      exact ⟨ν_f, ops.length, hst, fun _ hu => by
        rcases (PMF.mem_support_map_iff _ _ _).mp hu with ⟨u, hu0, rfl⟩
        exact htr u hu0, by simp only [CharP.cast_eq_zero, List.map_const', List.sum_replicate,
          smul_eq_mul, mul_one, zero_add, le_rfl]⟩ }

private example :
    ∃ (ν_swap : PMF (LatentState PUnit.{1} (RData 13)))
      (ν_fin : PMF (SeqOutcome PUnit.{1} nvSwapSpec.Result (RData 13))) (T_ops : ℝ≥0∞),
      10 + nvSwapBank.tableWords 0 0 ≤ 12 ∧
      (∀ t' ∈ ν_swap.support, t'.data.regs 0 = nvSwapSlot.shadowBank.env 0 ∧
        t'.data.frontier = 12) ∧
      nvSwapImpl.Steps [()] (ν_swap.map SeqOutcome.ofLatentState) ν_fin T_ops ∧
      nvSwapSpec.Contract [()] (ν_fin.map SeqOutcome.transcript) ∧ (6 : ℝ≥0∞) + T_ops ≤ 7 := by
  let activeEnv : Fin 5 → Fin 13 := fun i => ⟨i.val, by omega⟩
  let shadowEnv : Fin 5 → Fin 13 := fun i => ⟨5 + i.val, by omega⟩
  let x₀ : RData 13 := ⟨fun i => if i.val < 5 then 99 else if h : i.val < 10 then
    nvSwapSlot.shadowBank.env ⟨i.val - 5, by omega⟩ else if i.val = 11 then 12 else 0,
    fun _ => 0, 12⟩
  have hx₀ : x₀.Bounded 8 := ⟨⟨fun i => by
    dsimp only [x₀, RData.toData]
    split_ifs <;> first | decide | exact nvSwap_env_fits _,
    fun _ => fits_zero 8⟩, by decide, fun _ _ => rfl⟩
  have htab_fit : 10 + nvSwapBank.tableWords 0 0 ≤ 12 := by
    simp only [BankSpec.tableWords, BankSpec.cap, Fin.sum_univ_one, ↓reduceIte]
    decide
  obtain ⟨swapData, ν_swap, ν_fin, T_ops, hnu, hsw, hst, hcon, hbd⟩ :=
    dualBank_execRSteps_swap nvSwapBank nvSwapSlot activeEnv shadowEnv 10
      (fun _ _ h => Fin.ext (Fin.mk.inj h)) (fun i j h => by
        have hv := congrArg Fin.val h
        dsimp only [activeEnv, shadowEnv] at hv
        omega)
      nvSwapImpl [()] trivial (by
        simp only [nvSwapImpl, Resizable.Randomized.ObliviousPeakFits, Nat.add_zero]
        decide) (PMF.pure ⟨⟨⟩, x₀⟩) (fun _ ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨le_rfl, funext fun i => by fin_cases i <;> rfl,
          fun _ _ _ _ => StorageBackend.wordAligned_read _ _ _⟩) (fun swapD hsw_prop t' ht' => by
        have hsw0 := hsw_prop ⟨⟨⟩, x₀⟩ ((PMF.mem_support_pure_iff _ _).mpr rfl)
        obtain ⟨henv, _, hmem, hfr, hoth⟩ := hsw0
        rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        refine ⟨⟨⟨fun reg => ?_, fun a => by
            dsimp only [RData.toData]
            rw [hmem]
            exact hx₀.mem_fits a⟩,
          hfr ▸ hx₀.frontier_fits, fun a ha => hmem ▸ hx₀.zero_above (hfr ▸ ha)⟩, hfr,
          hoth 11 fun i hi => by
            have hv := congrArg Fin.val hi
            dsimp only [activeEnv] at hv
            omega, show (swapD x₀).regs 0 = nvSwapSlot.shadowBank.env 0 from congrFun henv 0⟩
        by_cases hact : ∃ i, activeEnv i = reg
        · obtain ⟨i, rfl⟩ := hact
          dsimp only [RData.toData]
          rw [show (swapD x₀).regs (activeEnv i) = nvSwapSlot.shadowBank.env i from
            congrFun henv i]
          exact nvSwap_env_fits i
        · dsimp only [RData.toData]
          rw [hoth reg fun i hi => hact ⟨i, hi⟩]
          exact hx₀.regs_fits reg)
  have hbd' : (6 : ℝ≥0∞) + T_ops ≤ 7 := by
    simpa only [nvSwapImpl, Resizable.Randomized.ObliviousSequenceImpl.totalCharge,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      show ((4 * 1 + 2 : ℕ) : ℝ≥0∞) = 6 from by norm_num,
      show (6 : ℝ≥0∞) + (1 : ℕ) = 7 from by norm_num] using hbd
  refine ⟨ν_swap, ν_fin, T_ops, htab_fit, fun t' ht' => ?_, hst, hcon, hbd'⟩
  have hsw0 := hsw ⟨⟨⟩, x₀⟩ ((PMF.mem_support_pure_iff _ _).mpr rfl)
  rcases (PMF.mem_support_map_iff _ _ _).mp (hnu ▸ ht') with ⟨t, ht, rfl⟩
  rw [PMF.mem_support_pure_iff] at ht
  subst ht
  exact ⟨congrFun hsw0.2.2.2.1 0, hsw0.2.2.1⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
