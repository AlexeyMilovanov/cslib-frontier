/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.MultiRand
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable.RSim
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# Multi-limb adaptive-adversary resizable simulation (`rMulti_rSim_core`)

Shrinking-path (`w₂ < w₁`) adaptive-adversary simulation for compiled resizable `RCode` programs,
including multi-limb condition synchronization, `.grow`/`.shrink`, `.rand` via `rMultiRand`, and
unbounded `.loop_geometric`.

## Main definitions

* `Cslib.WordRAM.WordSize.rMultiRand`.

## Main results

* `Cslib.WordRAM.WordSize.rMulti_rSim_core`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-- Loop-header condition synchronization invariant for resizable multi-limb `RCode`. -/
@[expose] def RMultiLoopSynced (r d : ℕ) (cond : Cond r) (src : RData r)
    (u : RData (rMultiRegs r d)) :
    Prop :=
  MultiLoopSynced r d cond src.toData (u.toData.comap (Fin.castAdd 1))

private theorem rMulti_cond_rSim {r d base w₁ w₂ Lp n : ℕ} {f : Fin (rMultiRegs r d) → Fin n}
    (hf : f.Injective) (hw₂ : 2 ≤ w₂) (cond : Cond r) {src : RData r} {x : RData n}
    (htb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (hrel : RMultiRel r d base w₁ w₂ src (x.comap f)) :
    RSim w₂ Lp (fun y v => y = src ∧ v.Bounded w₂ ∧ RMultiRel r d base w₁ w₂ src (v.comap f) ∧
        RMultiLoopSynced r d cond src (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r d cond)).rename (Fin.castAdd 1)).rename f) x
      (PMF.pure src) (6 * d + 5 : ℕ) := by
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords src.frontier w₁ w₂) (by omega) cond
      hrel.data_rel
  let u0 : RData (multiRegs r d) := ⟨yc.regs, yc.mem, x.frontier⟩
  let u1 : RData (rMultiRegs r d) := u0.extend (Fin.castAdd 1) (x.comap f)
  have hd0 : RDemonicExec w₂ Lp (RCode.ofCode (compileCondMulti r d cond))
      ((x.comap f).comap (Fin.castAdd 1)) (6 * d + 5) (· = u0) :=
    .of_execBounded hfr hrel.frontier_eq.ge hyc
  have hrm1 : RMultiRel r d base w₁ w₂ src u1 := by
    have hb1 : u1.Bounded w₂ := ⟨⟨fun j => by
      by_cases hj : j.val < multiRegs r d
      · have : j = Fin.castAdd 1 ⟨j.val, hj⟩ := Fin.ext rfl
        change Fits w₂ (u1.regs j)
        rw [this, RData.extend_regs_apply (Fin.castAdd_injective _ _)]
        exact hryc.tgt_bounded.1 _
      · change Fits w₂ (u1.regs j)
        rw [RData.extend_regs_of_forall_ne _ _ _ fun k he => by
          have := congrArg Fin.val he
          simp at this
          omega]
        exact htb.1.1 _, fun a => by
          change Fits w₂ (yc.mem a)
          rw [hmyc]
          exact htb.1.2 a⟩,
      htb.2.1, fun a ha => by
        change yc.mem a = 0
        rw [hmyc]
        exact htb.2.2 a ha⟩
    refine ⟨hrel.src_bounded, hb1, ?_, hrel.frontier_eq, ?_⟩
    · have hcm : u1.toData.comap (Fin.castAdd 1) = yc :=
        Data.comap_extend (Fin.castAdd_injective _ _) _ _
      rwa [hcm]
    · rw [RData.extend_regs_of_forall_ne _ _ _ fun k he => by
        have := congrArg Fin.val he
        simp [rMultiSizeReg] at this
        omega]
      exact hrel.size_eq
  have hstep : RSim w₂ Lp (fun y v => y = src ∧ v.Bounded w₂ ∧
      RMultiRel r d base w₁ w₂ src (v.comap f) ∧ RMultiLoopSynced r d cond src (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r d cond)).rename (Fin.castAdd 1)).rename f) x
      (PMF.pure src) ((6 * d + 5 : ℕ) : ℝ≥0∞) :=
    rSim_of_demonic (((hd0.rename_eq (Fin.castAdd_injective _ _)).rename_eq hf).mono le_rfl <| by
      rintro v hv
      subst hv
      refine ⟨rfl, hrm1.tgt_bounded.extend hf htb, by rwa [RData.comap_extend hf], ?_,
        fun j _ => congrFun hmyc j⟩
      have hcm : (u1.extend f x).comap f = u1 := RData.comap_extend hf u1 x
      rw [RMultiLoopSynced, MultiLoopSynced, hcm]
      have hcm1 : u1.toData.comap (Fin.castAdd 1) = yc :=
        Data.comap_extend (Fin.castAdd_injective _ _) u0.toData (x.comap f).toData
      rw [hcm1]
      exact ⟨hone, hcond⟩)
  exact fun {p pc} hp => by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hstep hp

private theorem rMulti_rand_rSim {r C a base w₁ w₂ Lp n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : RData r} {x : RData n}
    (htb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src (x.comap f)) :
    let D := 3 * oversampleCap C a
    RSim w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)).rename f) x
      ((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val)
      (multiRandExpectedSteps C a) := by
  let D := 3 * oversampleCap C a
  have hf1 : (f ∘ Fin.castAdd 1).Injective := hf.comp (Fin.castAdd_injective _ _)
  obtain ⟨μm, hμm, hsm, hmm⟩ := multiRandCode_execRCodeDist (L_peak := Lp)
    (x := (x.comap f).comap (Fin.castAdd 1)) hw₂ hC d s hfr hrel.data_rel
  have heq_x : (x.comap f).comap (Fin.castAdd 1) = x.comap (f ∘ Fin.castAdd 1) := rfl
  have hsim : RSim w₂ Lp (fun y v => v = y.extend (f ∘ Fin.castAdd 1) x)
      ((RCode.ofCode (multiRandCode C a d s)).rename (f ∘ Fin.castAdd 1)) x μm
      (multiRandExpectedSteps C a) :=
    rSim_of_execRCodeDist_rename_exact hf1 (heq_x ▸ hμm)
  rw [RCode.rename_comp]
  dsimp only
  intro p pc hp
  obtain ⟨hs, he, hh⟩ := hsim hp
  have hrel_u (u : RData (multiRegs r D)) (hu : u ∈ μm.support) :
      let v := u.extend (f ∘ Fin.castAdd 1) x
      let k := (hsm u hu).2.2.choose
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ (src.set d k.val) (v.comap f) ∧
        (∀ j < base, v.mem j = x.mem j) ∧
        decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData = (src.set d k.val).toData :=
          by
    obtain ⟨huf, hum, hex⟩ := hsm u hu
    have hk := hex.choose_spec
    have hsb : (src.set d hex.choose.val).Bounded w₁ :=
      hrel.src_bounded.set (by
        have := hrel.src_bounded.1.1 s
        fits)
    have hub : u.Bounded w₂ := ⟨hk.tgt_bounded, huf ▸ htb.2.1, fun a ha =>
        hum ▸ htb.2.2 a (huf ▸ ha)⟩
    have hvb : (u.extend (f ∘ Fin.castAdd 1) x).Bounded w₂ := hub.extend hf1 htb
    have hdm : ((u.extend (f ∘ Fin.castAdd 1) x).comap f).toData.comap (Fin.castAdd 1) = u.toData :=
      Data.ext (funext fun i => RData.extend_regs_apply hf1 u x i) rfl
    have hsz : (u.extend (f ∘ Fin.castAdd 1) x).regs (f (rMultiSizeReg r D)) = src.frontier := by
      rw [RData.extend_regs_of_forall_ne _ _ _ fun j heq => by
        have h := congrArg Fin.val (hf heq)
        simp only [rMultiSizeReg, Fin.val_castAdd, Fin.val_last] at h
        exact absurd h (Nat.ne_of_lt j.isLt)]
      exact hrel.size_eq
    have hk' : MultiRel r D base src.frontier w₁ w₂ (src.set d hex.choose.val).toData
        (((u.extend (f ∘ Fin.castAdd 1) x).comap f).toData.comap (Fin.castAdd 1)) := by rwa [hdm]
    exact ⟨hvb, ⟨hsb, hvb.comap f, hk', huf.trans hrel.frontier_eq, hsz⟩,
      fun j _ => congrFun hum j, decodeMulti_eq hk fun _ _ => rfl⟩
  let toR (d' : Data r) : RData r := ⟨d'.regs, d'.mem, src.frontier⟩
  have hmapR : μm.map (fun u => toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData))
      =
      (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val := by
    have hcomp : μm.map (fun u => toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem
        u.toData)) =
        (μm.map (fun u => decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData)).map toR :=
          by
      simp only [PMF.map_comp, Function.comp_def]
    rw [hcomp]
    change (μm.map (fun z => decodeMultiData r (3 * oversampleCap C a) base src.frontier w₁ w₂
      src.toData.mem z.toData)).map toR = _
    rw [hmm, PMF.map_comp]
    rfl
  refine ⟨fun T_hor hct => hs T_hor fun u hu _ hxeq => by
      subst hxeq
      obtain ⟨hvb, hvr, hvm, -⟩ := hrel_u u hu
      have hmem : src.set d (hsm u hu).2.2.choose.val ∈
          ((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val).support := by
        rw [PMF.support_map, Set.mem_image]
        exact ⟨_, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ _, rfl⟩
      exact hct _ hmem _ ⟨hvb, hvr, hvm⟩,
    fun N => (he N).trans (add_le_add le_rfl <| by
      rw [← hmapR, Cslib.Probability.PMF.tsum_map_mul]
      exact Cslib.Probability.PMF.tsum_mul_mono_support μm fun u hu => iSup₂_le fun _ hxeq => by
        subst hxeq
        obtain ⟨hvb, hvr, hvm, hdeq⟩ := hrel_u u hu
        have hteq : toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData) =
            src.set d (hsm u hu).2.2.choose.val :=
          RData.ext (congrArg Data.regs hdeq) (congrArg Data.mem hdeq) rfl
        rw [hteq]
        exact le_iSup₂_of_le (u.extend (f ∘ Fin.castAdd 1) x) ⟨hvb, hvr, hvm⟩ le_rfl),
    fun E hE => (le_trans (le_of_eq (by rw [← hmapR, Cslib.Probability.PMF.tsum_map_mul])) <|
      Cslib.Probability.PMF.tsum_mul_mono_support μm fun u hu => le_iInf₂ fun _ hxeq => by
        subst hxeq
        obtain ⟨hvb, hvr, hvm, hdeq⟩ := hrel_u u hu
        have hteq : toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData) =
            src.set d (hsm u hu).2.2.choose.val :=
          RData.ext (congrArg Data.regs hdeq) (congrArg Data.mem hdeq) rfl
        rw [hteq]
        exact iInf₂_le_of_le (u.extend (f ∘ Fin.castAdd 1) x) ⟨hvb, hvr, hvm⟩ le_rfl).trans
            (hh E hE)⟩

/-- Resizable multi-limb oversampling gadget embedded in `rMultiRegs`. -/
@[expose] def rMultiRand {r : ℕ} (C a : ℕ) (d s : Fin r) : RCode .exact
    (rMultiRegs r (3 * oversampleCap C a)) :=
  (RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)

/-- Compiled resizable multi-limb loop body for `.loop` or `.loopUntil`. -/
@[expose] def rMultiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) : RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  let cap := oversampleCap C a
  let D := 3 * cap
  let guard : Cond (rMultiRegs r D) := .eq (Fin.castAdd 1 (multiCondReg r D))
      (Fin.castAdd 1 (multiOneReg r D))
  let step := RCode.seq (compileRCodeMultiWithRand isExact cap (rMultiRand C a) body)
    ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
  if isUntil then .loopUntil guard step else .loop guard step

private theorem rMulti_bodyCond {isExact : Bool} {C a r base S_out w₁ w₂ n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (cond : Cond r) (body : RCode (wordBasis isExact) r) {x : RData n}
    {μ₁ : PMF (RData r)} {T₁ : ℝ≥0∞} {mem₀ : ℕ → ℕ} (hmem : ∀ j < base, x.mem j = mem₀ j)
    (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hb : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f) x μ₁
        T₁) :
    let D := 3 * oversampleCap C a
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x μ₁ (T₁ + (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  have hst : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x (μ₁.bind PMF.pure) (T₁ + ∑' z, μ₁ z * (6 * D + 5 : ℕ)) :=
    rSim_seq hb fun y hy v ⟨hvb, hvr, hvm⟩ =>
      rSim_pure_mono (rMulti_cond_rSim hf hw₂ cond hvb
        (hvr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base)
        hvr) le_rfl fun w ⟨_, hwb, hwr, hws, hwm⟩ =>
          ⟨hwb, hwr, hws, fun j hj => (hwm j hj).trans ((hvm j hj).trans (hmem j hj))⟩
  rw [PMF.bind_pure, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul] at hst
  exact fun {p pc} hp => hst hp

private theorem rMulti_branch {isExact : Bool} {C a r base S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μb : PMF (RData r)} {Tb : ℝ≥0∞} (hx₀ : x₀.frontier ≤ S_out)
    (hc : if takePos then cond.Holds x₀.toData else ¬cond.Holds x₀.toData)
    (ih : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧
          RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
          (if takePos then pos else neg)).rename f) u μb
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * Tb))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    let D := 3 * oversampleCap C a
    let step : ℝ≥0∞ := if takePos then 1 else 2
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.branch cond pos neg)).rename f) x μb
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (Tb + step)) := fun {p pc} hp => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  let Rel (m : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = m j
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ F := by exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  rw [compileRCodeMultiWithRand_branch, RCode.rename, RCode.rename] at hp ⊢
  dsimp only [Cond.rename] at hp ⊢
  let step : ℝ≥0∞ := if takePos then 1 else 2
  have hseq : RSim w₂ (base + packedWords S_out w₁ w₂) (Rel x.mem)
      (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f |>.seq
        (.branch (.eq (f (Fin.castAdd 1 (multiCondReg r D))) (f (Fin.castAdd 1 (multiOneReg r D))))
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) pos).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) neg).rename f)))
      x ((PMF.pure x₀).bind fun _ => μb)
      ((sC : ℝ≥0∞) + ∑' _, (PMF.pure x₀) _ * ((F : ℝ≥0∞) * Tb + step)) :=
    rSim_seq (rMulti_cond_rSim hf hw₂ cond hxb
      (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hr)
      fun _ _ u ⟨hu_eq, hub, hur, ⟨hone, hcond⟩, hum⟩ {p' pc'} hp' => by
        subst hu_eq
        have hfr_u := hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
        cases takePos with
        | true =>
          dsimp only [↓reduceIte, step] at hc ⊢
          exact rSim_mono (rSim_branch_pos
            (neg := (compileRCodeMultiWithRand isExact (oversampleCap C a)
              (rMultiRand C a) neg).rename f) hfr_u
            (by
              change u.regs _ = u.regs _
              exact (hcond.mpr hc).trans hone.symm) (ih u hub hur))
            le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) hp'
        | false =>
          dsimp only [Bool.false_eq_true, ↓reduceIte, step] at hc ⊢
          exact rSim_mono (rSim_branch_neg
            (pos := (compileRCodeMultiWithRand isExact (oversampleCap C a)
              (rMultiRand C a) pos).rename f) hfr_u
            (by
              change u.regs _ ≠ u.regs _
              exact fun he => mt hcond.mp hc (he.trans hone))
            (ih u hub hur))
            le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) hp'
  rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul] at hseq
  refine rSim_mono hseq ?_ (fun _ _ _ h => h) hp
  rw [mul_add, ← add_assoc, add_comm (sC : ℝ≥0∞), add_assoc]
  refine add_le_add le_rfl ?_
  cases takePos with
  | true =>
    simp only [↓reduceIte, mul_one]
    exact (add_le_add le_rfl one_le_two).trans hFcond
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hFcond.trans (by
      rw [← one_add_one_eq_two, mul_add, mul_one]
      exact le_self_add)

private theorem rMulti_loopPre {isExact : Bool} {C a r base S' w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μ₀ : PMF (RData r)} {T₀ : ℝ≥0∞} (hx₀ : x₀.frontier ≤ S')
    (hge : ((6 * (3 * oversampleCap C a) + 5 : ℕ) : ℝ≥0∞) ≤
      (randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)
    (hin : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f) →
      RSim w₂ (base + packedWords S' w₁ w₂)
        (fun y v => v.Bounded w₂ ∧
          RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) x μ₀
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * (3 * oversampleCap C a) + 5 : ℕ))) :
    let D := 3 * oversampleCap C a
    let Lp := base + packedWords S' w₁ w₂
    let Rel (m : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = m j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) (if isU then .loopUntil cond body else .loop cond body)).rename f)
        x μ₀ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)) ∧
    (∀ isU' cond' body',
      (if isU then RCode.loopUntil cond body else .loop cond body) =
        (if isU' then .loopUntil cond' body' else .loop cond' body') →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
        RMultiLoopSynced r D cond' x₀ (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU' cond' body').rename f) x μ₀
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * D + 5 : ℕ))) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  let Rel (m : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = m j
  refine ⟨fun x hxb hr {p pc} hp => ?_, fun isU' cond' body' heq => by
    cases isU <;> cases isU' <;> cases heq
    · exact hin
    · exact hin⟩
  have hceq : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      RCode.seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body) := by
    cases isU
    · exact compileRCodeMultiWithRand_loop ..
    · exact compileRCodeMultiWithRand_loopUntil ..
  rw [hceq] at hp ⊢
  have hfr : x.frontier ≤ base + packedWords S' w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  have hs : RSim w₂ (base + packedWords S' w₁ w₂) (Rel x.mem)
      ((RCode.seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body)).rename f) x ((PMF.pure x₀).bind fun _ => μ₀)
      ((sC : ℕ) + ∑' y, (PMF.pure x₀) y * ((F : ℝ≥0∞) * T₀ - sC)) :=
    rSim_seq (rMulti_cond_rSim hf hw₂ cond hxb hfr hr)
      fun _ _ u ⟨hu_eq, hub, hur, hsy, hum⟩ => by
        subst hu_eq
        exact rSim_mono (hin u hub hur hsy) le_rfl fun _ _ _ ⟨h1, h2, h3⟩ =>
          ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩
  rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, add_tsub_cancel_of_le hge] at hs
  exact hs hp

private theorem rMulti_loopIter {isExact : Bool}
    {C a r base S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hx₀ : x₀.frontier ≤ S_out) (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    (ihb : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧
          RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        x μ₁ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₁))
    (ihl : ∀ y ∈ μ₁.support, ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (u.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond y (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun z v => v.Bounded w₂ ∧
          RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) u (μ₂ y)
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y - (6 * (3 * oversampleCap C a) + 5 : ℕ))) :
    let D := 3 * oversampleCap C a
    let Lp := base + packedWords S_out w₁ w₂
    let Rel (m : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = m j
    let T_tot := T₁ + 2 + ∑' z, μ₁ z * T₂ z
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) (if isU then .loopUntil cond body else .loop cond body)).rename f)
        x (μ₁.bind μ₂) ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_tot)) ∧
    (∀ isU' cond' body',
      (if isU then RCode.loopUntil cond body else .loop cond body) =
        (if isU' then .loopUntil cond' body' else .loop cond' body') →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
        RMultiLoopSynced r D cond' x₀ (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU' cond' body').rename f)
          x (μ₁.bind μ₂) ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_tot - (6 * D + 5 : ℕ))) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond := randMultiStepFactor_ge_cond C a maxBits
  have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (T₁ + 2 + ∑' z, μ₁ z * T₂ z) := by
    rw [mul_add, mul_add]
    exact (show (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * 2 by exact_mod_cast (by omega)).trans
      (le_add_self.trans le_self_add)
  refine rMulti_loopPre hf hw₂ isU cond body hx₀ hge fun x hxb hr hsy {p pc} hp => ?_
  have hent : ((rMultiLoopCode C a isU cond body).rename f).Enters x
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f)) := by
    cases isU with
    | false => exact .loop ((hsy.2.mpr hc).trans hsy.1.symm)
    | true => exact .loopUntil (fun he => mt hsy.2.mp hc (he.trans hsy.1))
  refine rSim_mono (rSim_loop_enter
    (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hent
    (fun y hy u ⟨_, hur, _, _⟩ => hur.frontier_eq ▸ Nat.add_le_add_left
      (packedWords_mono (hpost y hy) le_rfl) base)
    (rMulti_bodyCond hf hw₂ cond body (fun _ _ => rfl) hpost (ihb x hxb hr))
    fun y hy u ⟨hub, hur, hsy', hum⟩ => rSim_mono (ihl y hy u hub hur hsy')
      le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩))
    ?_ (fun _ _ _ h => h) hp
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  change (F : ℝ≥0∞) * T₁ + sC + 2 + _ + sC ≤ (F : ℝ≥0∞) * (T₁ + 2 + ∑' z, μ₁ z * T₂ z)
  rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
  have hsum : (∑' z, μ₁ z * ((F : ℝ≥0∞) * T₂ z - sC)) ≤ ∑' z, (F : ℝ≥0∞) * (μ₁ z * T₂ z) :=
    tsum_le_tsum fun z => (mul_le_mul_right tsub_le_self _).trans_eq (mul_left_comm _ _ _)
  calc (F : ℝ≥0∞) * T₁ + sC + 2 + (∑' z, μ₁ z * ((F : ℝ≥0∞) * T₂ z - sC)) + sC
      ≤ (F : ℝ≥0∞) * T₁ + ((sC + 2) + sC) + ∑' z, (F : ℝ≥0∞) * (μ₁ z * T₂ z) := by
        rw [add_right_comm _ _ (sC : ℝ≥0∞)]
        refine add_le_add ?_ hsum
        rw [add_assoc ((F : ℝ≥0∞) * T₁), add_assoc ((F : ℝ≥0∞) * T₁)]
    _ ≤ (F : ℝ≥0∞) * T₁ + (F : ℝ≥0∞) * 2 + ∑' z, (F : ℝ≥0∞) * (μ₁ z * T₂ z) :=
        add_le_add (add_le_add le_rfl (by exact_mod_cast (by omega : sC + 2 + sC ≤ F * 2))) le_rfl

private theorem rMulti_loopGeometric {isExact : Bool} {C a r base L_pk S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (cond : Cond r) (body : RCode (wordBasis isExact) r) {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    {x₀ : RData r} (hSo : L_pk ≤ S_out) (hp_pos : 0 < p_exit)
    (hpost : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, y.frontier ≤ L_pk)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hx : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x₀)
    (hfr0 : x₀.frontier ≤ L_pk)
    (ihb : ∀ z, I z → cond.Holds z.toData → ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        u (μ_body z) ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    let D := 3 * oversampleCap C a
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a false cond body).rename f) x
      (Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x₀)
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) -
        (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) := by
    exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (by
      rw [← one_add_one_eq_two, mul_add, mul_one]
      exact le_self_add)
  refine fun {p pc} hp => rSim_mono (rSim_loop_geometric hp_pos
    (cond' := (Cond.eq (Fin.castAdd 1 (multiCondReg r D))
      (Fin.castAdd 1 (multiOneReg r D))).rename f)
    (Rel := fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j)
    (RelS := fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      RMultiLoopSynced r D cond y (v.comap f) ∧ (∀ j < base, v.mem j = x.mem j) ∧
      y.frontier ≤ L_pk)
    (fun z u ⟨h1, h2, ⟨ho, hc⟩, h4, h5⟩ => ⟨⟨h1, h2, h4⟩,
      h2.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (h5.trans hSo) le_rfl) base, by
        change u.regs _ = u.regs _ ↔ _
        exact ⟨fun he => hc.mp (he.trans ho), fun h => (hc.mpr h).trans ho.symm⟩⟩)
    hinv hp_exit
    (fun z hi hc u ⟨hub, hur, _, hum, _⟩ => rSim_mono
      (rMulti_bodyCond hf hw₂ cond body hum
        (fun y hy => (hpost z hi hc y hy).trans hSo) (ihb z hi hc u hub hur))
      (add_le_add (mul_le_mul_right (hB z hi hc) _) le_rfl)
      fun y hy v ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, hpost z hi hc y hy⟩)
    hx ⟨hxb, hr, hsy, fun _ _ => rfl, hfr0⟩) ?_ (fun _ _ _ h => h) hp
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
  calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
      = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
    _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
        add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2

private theorem rMulti_of_demonic {isExact : Bool} {C a r base S_out w₁ w₂ maxBits k n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src y : RData r}
    (hd : RDemonicExec w₁ S_out c src k (· = y)) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let Lp' := base + packedWords S_out w₁ w₂
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let Rel (mem₀ : ℕ → ℕ) (z : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ z (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp' (Rel x.mem) ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
        x (PMF.pure y) ((F : ℝ≥0∞) * k)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RMultiLoopSynced r D cond src (x.comap f) →
        RSim w₂ Lp' (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
          x (PMF.pure y) ((F : ℝ≥0∞) * k - sC)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  let Rel (mem₀ : ℕ → ℕ) (z : RData r) (v : RData n) : Prop :=
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ z (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
  have hKF : multiStepFactor cap (rMaxConstBits c) ≤ F :=
    (show multiStepFactor cap (rMaxConstBits c) ≤ multiStepFactor cap maxBits by
      dsimp [multiStepFactor]
      nlinarith).trans (le_max_left _ _)
  refine ⟨fun x hxb hr => fun {p pc} hp => by
      simpa only [Nat.cast_mul] using rSim_of_demonic (Rel := Rel x.mem) (y := y)
        (((compileRCodeMultiWithRand_exec (rMultiRand C a) hw₂ (cap_mul_le hC) hfitO hr hd).rename
          hf).mono (Q := Rel x.mem y) (Nat.mul_le_mul_right _ hKF)
          fun _ ⟨_, ⟨_, rfl, hry, hmu⟩, hv⟩ =>
            hv ▸ ⟨hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩) hp,
    fun isU cond body heq x hxb hr hsy => by
      subst heq
      obtain ⟨m, hm, hd'⟩ := compileRCodeMultiWithRand_exec_loop (rMultiRand C a) hw₂
        (cap_mul_le hC) hfitO isU cond body hr hsy.1 hsy.2 hd
      have hKFb : multiStepFactor cap (rMaxConstBits body) ≤ F := by cases isU <;> exact hKF
      have hm' : (m : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (k : ℝ≥0∞) - sC :=
        ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
          exact_mod_cast hm.trans (Nat.mul_le_mul_right _ hKFb))
      dsimp only [rMultiLoopCode]
      exact fun {p pc} hp => rSim_mono (rSim_of_demonic (Rel := Rel x.mem) (y := y)
        ((hd'.rename hf).mono (Q := Rel x.mem y) le_rfl
          fun _ ⟨_, ⟨_, rfl, hry, hmu⟩, hv⟩ =>
            hv ▸ ⟨hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩))
        hm' (fun _ _ _ h => h) hp⟩

/-- Adaptive-adversary shrinking-path (`w₂ < w₁`) `RSim` lifting for `RCode`. -/
theorem rMulti_rSim_core {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let Lp := base + packedWords S_peak w₁ w₂
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
        x μ ((F : ℝ≥0∞) * T)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RMultiLoopSynced r D cond src (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
          x μ ((F : ℝ≥0∞) * T - sC)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) := by
    exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (le_mul_of_one_le_right zero_le one_le_two)
  have hframe (m₁ m₂ : ℕ → ℕ) (hm : ∀ j < base, m₁ j = m₂ j) (z : RData r) (v : RData n)
      (h : Rel m₁ z v) : Rel m₂ z v := ⟨h.1, h.2.1, fun j hj => (h.2.2 j hj).trans (hm j hj)⟩
  suffices hgen : ∀ (S_out : ℕ), S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      let Lp' := base + packedWords S_out w₁ w₂
      (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RSim w₂ Lp' (Rel x.mem)
          ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
          x μ ((F : ℝ≥0∞) * T)) ∧
      (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
          RMultiLoopSynced r D cond src (x.comap f) →
          RSim w₂ Lp' (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
            x μ ((F : ℝ≥0∞) * T - sC)) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | @of_demonicExec _ _ _ _ _ hd =>
    exact fun S_out hSo hfitO => rMulti_of_demonic hf hw₂ hC hfitO hbits (hd.mono_peak hSo)
  | rand hL _ =>
    intro S_out hSo _
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_rand, mul_one]
      have hfr' := hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hL.trans hSo) le_rfl) _
      have hFr : (multiRandExpectedSteps C a : ℝ≥0∞) ≤ (F : ℝ≥0∞) := by
        exact_mod_cast le_max_right _ _
      exact fun {p pc} hp => rSim_mono (rMulti_rand_rSim hf hw₂ hC _ _ hxb hfr' hr)
        hFr (fun _ _ _ h => h) hp, fun u _ _ hc => by cases u <;> cases hc⟩
  | mono _ hT ih =>
    intro S_out hSo hfitO
    have hih := ih hbits S_out hSo hfitO
    exact ⟨fun x hxb hr => rSim_mono (hih.1 x hxb hr) (mul_le_mul_right hT _) fun _ _ _ h => h,
      fun isU cond body heq x hxb hr hsy => rSim_mono (hih.2 isU cond body heq x hxb hr hsy)
        (tsub_le_tsub_right (mul_le_mul_right hT _) _) fun _ _ _ h => h⟩
  | mono_peak hL _ ih => exact fun S_out hSo => ih hbits S_out (hL.trans hSo)
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    refine fun S_out hSo hfitO => ⟨fun x hxb hr {p pc} hp => by
      rw [compileRCodeMultiWithRand_seq, RCode.rename] at hp ⊢
      exact rSim_mono (rSim_seq
        ((ih₁ (le_trans (le_max_left _ _) hbits) S_out hSo hfitO).1 x hxb hr)
        fun y hy u ⟨hub, hur, hum⟩ =>
          rSim_mono ((ih₂ y hy (le_trans (le_max_right _ _) hbits) S_out hSo hfitO).1 u hub hur)
            le_rfl fun z _ => hframe u.mem x.mem hum z)
        (le_of_eq (by rw [mul_add, ← ENNReal.tsum_mul_left]
                      exact congrArg _ (tsum_congr fun y => mul_left_comm _ _ _)))
        (fun _ _ _ h => h) hp, fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos _ cond pos neg _ _ _ hc hb ih =>
    exact fun S_out hSo hfitO => ⟨rMulti_branch hf hw₂ true cond pos neg
      (hb.frontier_le.trans hSo) hc (ih (le_trans (le_max_left _ _) hbits) S_out hSo hfitO).1,
      fun u _ _ h => by cases u <;> cases h⟩
  | @branch_neg _ cond pos neg _ _ _ hc hb ih =>
    exact fun S_out hSo hfitO => ⟨rMulti_branch hf hw₂ false cond pos neg
      (hb.frontier_le.trans hSo) hc (ih (le_trans (le_max_right _ _) hbits) S_out hSo hfitO).1,
      fun u _ _ h => by cases u <;> cases h⟩
  | @loop_iter _ cond body _ μ₁ _ T₁ T₂ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO => rMulti_loopIter hf hw₂ false cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc
      (ihb hbits S_out hSo hfitO).1
      fun y hy => (ihl y hy hbits S_out hSo hfitO).2 false cond body rfl
  | @loopUntil_iter _ cond body _ μ₁ _ T₁ T₂ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO => rMulti_loopIter hf hw₂ true cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc
      (ihb hbits S_out hSo hfitO).1
      fun y hy => (ihl y hy hbits S_out hSo hfitO).2 true cond body rfl
  | @loop_geometric _ cond body _ _ _ _ B_body p_exit _ hp_pos _ hb hB hinv hp_exit hfr
      hx ihb =>
    intro S_out hSo hfitO
    have hfr0 := hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le) (fun ⟨hc, hq⟩ => hfr _ hc hq)
    have hinner := rMulti_loopGeometric hf hw₂ cond body hSo hp_pos
      (fun z hi hc => (hb z hi hc).post_frontier_le) hB hinv hp_exit hx hfr0
      (fun z hi hc => (ihb z hi hc hbits S_out hSo hfitO).1)
    exact rMulti_loopPre hf hw₂ false cond body (hfr0.trans hSo)
      (by
        change (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2)
        rw [mul_add]
        exact (le_self_add.trans hF2).trans le_add_self) hinner


end Cslib.WordRAM.WordSize
