/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.Computability.WordRAM.Resizable.Clocked
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Compositional distributional execution (`ExecRCodeDist`) on the Resizable Word RAM

Structured distributional execution (`ExecRCodeDist`) and its compilation (`toExecRProgramDist`) to
flat clocked adaptive-adversary execution (`ExecRProgramDist`) for the word-granular
**Resizable Word RAM** (`Cslib.WordRAM.Resizable`).

`ExecRCodeDist w c x μ T L_peak` couples an adversary-independent fallthrough distribution
`μ : PMF (RData r)` with an expected instruction bound `T : ℝ≥0∞` and an every-step peak hardware
frontier bound `L_peak : ℕ`. Deterministic big-step `RDemonicExec` certificates (including
single-word `.shrink`, the derived `Θ(k + 1)` subroutines `growDirtyCode`, `growZeroCode`, and
`shrinkCode`, and `by realize` segments lifted via `RDemonicExec.of_execBounded`) lift
via `ExecRCodeDist.of_demonicExec`, compose with `.rand`, `.seq`, `.branch`, `.loop_bounded`, and
`.loop_geometric`, transfer along basis simulations (`mapSimulates`), and compile via
`ExecRCodeDist.toExecRProgramDist` to `ExecRProgramDist w (c.program out) out x μ (T + 1) L_peak`.

## Main definitions

* `Cslib.WordRAM.Resizable.ExecRCodeDist`: compositional structured execution certificate on
  `RCode B r` with expected step bound `T : ℝ≥0∞` and peak hardware frontier bound `L_peak : ℕ`
  (publicly re-exporting `Randomized.Bounded`, `Clocked`, and `Probability.PMF.LoopExit`).

## Main results

* `Cslib.WordRAM.Resizable.ExecRCodeDist.loop_bounded`: ranked `K`-iteration bounded `while` rule.
* `Cslib.WordRAM.Resizable.ExecRCodeDist.mapSimulates`: basis-simulation transport.
* `Cslib.WordRAM.Resizable.ExecRCodeDist.toExecRProgramDist`: compiles `c.program out` to
  `ExecRProgramDist` with fault-freedom, `PeakFrontierLe`, `expectedTimeDemonic ≤ T + 1`, and exact
  halting-state distribution `μ`.
* `Cslib.WordRAM.Resizable.ExecRCodeDist.of_execRandBounded`,
  `Cslib.WordRAM.Resizable.ExecRCodeDist.of_execRandBounded_rename`,
  `Cslib.WordRAM.Resizable.ExecRCodeDist.of_execRandBounded_rename_le`,
  `Cslib.WordRAM.Resizable.ExecRCodeDist.of_execCodeDistBounded`: lift frontier-bounded
  `WordRAM.Code` randomized and distributional executions (directly or along an injective register
  map) into `ExecRCodeDist`.

## References

* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF pp. 16–20 / printed pp. 15–19).
* [MitzenmacherUpfal2017] Michael Mitzenmacher and Eli Upfal, *Probability and Computing*, 2nd ed.,
  Cambridge University Press, 2017, Sections 2.1, 2.3, and 2.4.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.WordRAM.Resizable

variable {B B' : Basis} {r : ℕ}

/-! ## Compositional distributional execution (`ExecRCodeDist`) -/

/-- **Compositional Distributional Execution on the Resizable Word RAM (`ExecRCodeDist`).**
`ExecRCodeDist w c x μ T L_peak`: at word width `w` starting from `x : RData r`, running structured
program `c : RCode B r` executes without faulting across all adaptive adversaries `adv : RAdv r`,
keeps the hardware frontier `≤ L_peak` at every intermediate step, realizes adversary-independent
fallthrough distribution `μ : PMF (RData r)` at `pc + c.size`, and uses at most `T : ℝ≥0∞`
expected instructions. -/
inductive ExecRCodeDist {B : Basis} {r : ℕ} (w : ℕ) :
    RCode B r → RData r → PMF (RData r) → ℝ≥0∞ → ℕ → Prop where
  | of_demonicExec {L_peak n : ℕ} {c : RCode B r} {x y : RData r} :
      RDemonicExec w L_peak c x n (· = y) →
      ExecRCodeDist w c x (PMF.pure y) n L_peak
  | rand {L_peak : ℕ} {dst src : Fin r} {x : RData r} :
      x.frontier ≤ L_peak → Fits w (x.regs src) →
      ExecRCodeDist w (.rand dst src) x
        ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 L_peak
  | mono {L_peak : ℕ} {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T T' : ℝ≥0∞} :
      ExecRCodeDist w c x μ T L_peak → T ≤ T' → ExecRCodeDist w c x μ T' L_peak
  | mono_peak {L₁ L₂ : ℕ} {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} :
      L₁ ≤ L₂ → ExecRCodeDist w c x μ T L₁ → ExecRCodeDist w c x μ T L₂
  | seq {L_peak : ℕ} {c₁ c₂ : RCode B r} {x : RData r} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ExecRCodeDist w c₁ x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDist w c₂ y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDist w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) L_peak
  | branch_pos {L_peak : ℕ} {cond : Cond r} {pos neg : RCode B r} {x : RData r}
      {μ : PMF (RData r)} {T : ℝ≥0∞} :
      cond.Holds x.toData → ExecRCodeDist w pos x μ T L_peak →
      ExecRCodeDist w (.branch cond pos neg) x μ (T + 1) L_peak
  | branch_neg {L_peak : ℕ} {cond : Cond r} {pos neg : RCode B r} {x : RData r}
      {μ : PMF (RData r)} {T : ℝ≥0∞} :
      ¬cond.Holds x.toData → ExecRCodeDist w neg x μ T L_peak →
      ExecRCodeDist w (.branch cond pos neg) x μ (T + 2) L_peak
  | loop_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r}
      {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      cond.Holds x.toData →
      ExecRCodeDist w body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDist w (.loop cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDist w (.loop cond body) x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loopUntil_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r}
      {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ¬cond.Holds x.toData →
      ExecRCodeDist w body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDist w (.loopUntil cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDist w (.loopUntil cond body) x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loop_geometric {L_peak : ℕ} {cond : Cond r} {body : RCode B r}
      (I Q : RData r → Prop) {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : RData r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z.toData → ExecRCodeDist w body z (μ_body z) (T_body z) L_peak) →
      (∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y) →
      (∀ z, I z → cond.Holds z.toData →
        p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData}) →
      (∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak) →
      Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x →
      ExecRCodeDist w (.loop cond body) x
        (Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x)
        ((B_body + 2) / p_exit + 2) L_peak

namespace ExecRCodeDist

variable {w L_peak : ℕ} {c c₁ c₂ pos neg body : RCode B r} {cond : Cond r} {x y : RData r}
  {μ μ₁ μ' : PMF (RData r)} {T T' T₁ T₂ : ℝ≥0∞}

theorem congr_dist (h : ExecRCodeDist w c x μ T L_peak) (hμ : μ = μ') (hT : T ≤ T') :
    ExecRCodeDist w c x μ' T' L_peak := hμ ▸ h.mono hT

/-- Entry hardware frontier is bounded by `L_peak`. -/
theorem frontier_le (h : ExecRCodeDist w c x μ T L_peak) : x.frontier ≤ L_peak := by
  induction h with
  | of_demonicExec hd => exact hd.frontier_le
  | rand hL _ => exact hL
  | mono _ _ ih | seq _ _ ih _ | branch_pos _ _ ih | branch_neg _ _ ih
  | loop_iter _ _ _ ih _ | loopUntil_iter _ _ _ ih _ =>
    exact ih
  | mono_peak hL _ ih => exact ih.trans hL
  | loop_geometric _ _ _ _ _ _ _ _ hfr hx ih_body =>
    exact hx.elim (fun ⟨hc, hI⟩ => ih_body _ hI hc) (fun ⟨hc, hQ⟩ => hfr _ hc hQ)

/-- Every state in the support of `μ` satisfies `y.frontier ≤ L_peak`. -/
theorem post_frontier_le (h : ExecRCodeDist w c x μ T L_peak) :
    ∀ y ∈ μ.support, y.frontier ≤ L_peak := by
  induction h with
  | of_demonicExec hd =>
    exact fun _ hz => let ⟨_, hxy, hfr⟩ := hd.exists_post_frontier_le
      (Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ hz)).trans hxy.symm ▸ hfr
  | rand hL _ =>
    intro z hz; supp_cases hz; exact hL
  | mono _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih => exact ih
  | mono_peak hL _ ih => exact fun z hz => (ih z hz).trans hL
  | seq _ _ _ ih₂ | loop_iter _ _ _ _ ih₂ | loopUntil_iter _ _ _ _ ih₂ =>
    exact fun z hz =>
      let ⟨u, hu, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      ih₂ u hu z hzu
  | loop_geometric _ _ hp_pos _ _ _ hinv hp_exit hfr hx _ =>
    exact fun z hz =>
      let ⟨⟨hcz, hQz⟩, _⟩ :=
        Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx hz
      hfr z hcz hQz

/-- Every state in the support of `μ` inherits `w`-bit boundedness from the entry state `x`. -/
theorem post_bounded (hx : x.Bounded w) (h : ExecRCodeDist w c x μ T L_peak) :
    ∀ y ∈ μ.support, y.Bounded w := by
  induction h with
  | of_demonicExec hd =>
    obtain ⟨_, ⟨rfl, hb⟩, _⟩ := (hd.post_bounded hx).exists_post_frontier_le
    intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    exact hb
  | rand _ hfit =>
    intro y hy
    supp_cases hy with ⟨k, _, rfl⟩
    exact hx.set (hfit.of_le (Nat.le_of_lt_succ k.isLt))
  | mono _ _ ih | mono_peak _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih => exact ih hx
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro y hy
    obtain ⟨u, hu, huy⟩ := (PMF.mem_support_bind_iff ..).mp hy
    exact ih₂ u hu (ih₁ hx u hu) y huy
  | @loop_geometric _ cond _ I Q _ _ _ _ _ hp_pos _ _ _ hinv hp_exit _ hx_inv ih_body =>
    have hinv' : ∀ z, (I z ∧ z.Bounded w) → cond.Holds z.toData → ∀ y ∈ _,
        Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) (fun u => I u ∧ u.Bounded w)
          (fun u => Q u ∧ u.Bounded w) y := fun z ⟨hI, hbz⟩ hc y hy =>
      (hinv z hI hc y hy).elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, ih_body z hI hc hbz y hy⟩)
        (fun ⟨h1, h2⟩ => .inr ⟨h1, h2, ih_body z hI hc hbz y hy⟩)
    have hx' : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData)
        (fun u => I u ∧ u.Bounded w) (fun u => Q u ∧ u.Bounded w) _ :=
      hx_inv.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, hx⟩) (fun ⟨h1, h2⟩ => .inr ⟨h1, h2, hx⟩)
    exact fun y hy => (Probability.PMF.mem_support_loopExit hp_pos hinv'
      (fun z h => hp_exit z h.1) hx' hy).1.2.2

theorem loop_exit (hL : x.frontier ≤ L_peak) (hc : ¬cond.Holds x.toData) :
    ExecRCodeDist w (.loop cond body) x (PMF.pure x) 2 L_peak :=
  .of_demonicExec (RDemonicExec.loop_exit hL hc rfl)

theorem loopUntil_exit (hL : x.frontier ≤ L_peak) (hc : cond.Holds x.toData) :
    ExecRCodeDist w (.loopUntil cond body) x (PMF.pure x) 1 L_peak := by
  simpa only [Nat.cast_one] using of_demonicExec (w := w)
    (RDemonicExec.loopUntil_exit (body := body) hL hc rfl)

theorem branch (hpos : cond.Holds x.toData → ExecRCodeDist w pos x μ T L_peak)
    (hneg : ¬cond.Holds x.toData → ExecRCodeDist w neg x μ T L_peak) :
    ExecRCodeDist w (.branch cond pos neg) x μ (T + 2) L_peak := by
  by_cases hc : cond.Holds x.toData
  · exact (branch_pos hc (hpos hc)).mono (add_le_add le_rfl one_le_two)
  · exact branch_neg hc (hneg hc)

theorem seq_const {μ₂ : RData r → PMF (RData r)} {T₂ : RData r → ℝ≥0∞} {B₂ : ℝ≥0∞}
    (h₁ : ExecRCodeDist w c₁ x μ₁ T₁ L_peak)
    (h₂ : ∀ y ∈ μ₁.support, ExecRCodeDist w c₂ y (μ₂ y) (T₂ y) L_peak)
    (hB₂ : ∀ y ∈ μ₁.support, T₂ y ≤ B₂) :
    ExecRCodeDist w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + B₂) L_peak :=
  (h₁.seq h₂).mono (add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_le_of_support μ₁ hB₂))

theorem seq_pure (h₁ : ExecRCodeDist w c₁ x (PMF.pure y) T₁ L_peak)
    (h₂ : ExecRCodeDist w c₂ y μ T₂ L_peak) :
    ExecRCodeDist w (.seq c₁ c₂) x μ (T₁ + T₂) L_peak :=
  (h₁.seq (μ₂ := fun _ => μ) (T₂ := fun _ => T₂) fun _ hz =>
    Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ hz) ▸ h₂).congr_dist
    (PMF.pure_bind y _) (by simp only [Cslib.Probability.PMF.tsum_pure_mul, le_rfl])

/-- Ranked worst-case `K`-iteration `while` loop rule for `ExecRCodeDist`. -/
theorem loop_bounded (I Q : RData r → Prop) {μ_body : RData r → PMF (RData r)}
    {T_body : RData r → ℝ≥0∞} {B_body : ℝ≥0∞} (rank : RData r → ℕ) (K : ℕ)
    (hbody : ∀ z, I z → cond.Holds z.toData → ExecRCodeDist w body z (μ_body z) (T_body z) L_peak)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support,
      Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y ∧
        (cond.Holds y.toData → rank y < rank z))
    (hfr : ∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak)
    (hx_inv : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x)
    (hrank : cond.Holds x.toData → rank x < K) :
    ExecRCodeDist w (.loop cond body) x
      (Probability.PMF.loopIter (fun u => cond.Holds u.toData) μ_body K x)
      ((K : ℝ≥0∞) * (B_body + 2) + 2) L_peak := by
  induction K generalizing x with
  | zero =>
    rcases hx_inv with ⟨hcx, _⟩ | ⟨hcx, hQx⟩
    · exact absurd (hrank hcx) (Nat.not_lt_zero _)
    · simpa using loop_exit (hfr x hcx hQx) hcx
  | succ K ih =>
    rcases hx_inv with ⟨hcx, hIx⟩ | ⟨hcx, hQx⟩
    · refine (loop_iter hcx (hbody x hIx hcx) fun z hz =>
        ih (hinv x hIx hcx z hz).1 fun hcz =>
          Nat.lt_of_lt_of_le ((hinv x hIx hcx z hz).2 hcz)
            (Nat.lt_succ_iff.mp (hrank hcx))).congr_dist
        (by
          rw [Probability.PMF.loopIter_succ,
            Probability.PMF.loopStep_of_holds (cond := fun u : RData r => cond.Holds u.toData) hcx])
        ?_
      rw [ENNReal.tsum_mul_right, (μ_body x).tsum_coe, one_mul, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      exact (add_le_add (add_le_add (hB x hIx hcx) le_rfl) le_rfl).trans_eq (by ac_rfl)
    · exact (loop_exit (hfr x hcx hQx) hcx).congr_dist
        (Probability.PMF.loopIter_of_not_holds (cond := fun u : RData r => cond.Holds u.toData)
          hcx (K + 1)).symm le_add_self

/-- Transport `ExecRCodeDist` along any defined-evaluation basis simulation `φ : B.Simulates B'`. -/
theorem mapSimulates (φ : B.Simulates B') (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRCodeDist w (c.mapSimulates φ) x μ T L_peak := by
  induction h with
  | of_demonicExec hd => exact .of_demonicExec (hd.mapSimulates φ)
  | rand hL hfit => exact .rand hL hfit
  | mono _ hT ih => exact ih.mono hT
  | mono_peak hL _ ih => exact ih.mono_peak hL
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ihb ihr => exact .loop_iter hc ihb ihr
  | loopUntil_iter hc _ _ ihb ihr => exact .loopUntil_iter hc ihb ihr
  | loop_geometric I Q hp_pos hp_top _ hB hinv hp_exit hfr hx ih_body =>
    exact .loop_geometric I Q hp_pos hp_top ih_body hB hinv hp_exit hfr hx

end ExecRCodeDist


section HaltedReachRDemonic
attribute [local irreducible] haltedReachSet

private theorem haltedReachSet_jump_le {w pc₁ pc₂ : ℕ} {p : RProgram B r} {E : Set (RCfg r)}
    {y : RData r} (hj : p[pc₁]? = some (.jump pc₂)) :
    haltedReachSet w p E pc₂ y ≤ haltedReachSet w p E pc₁ y :=
  haltedReachSet_le_of_const (s := ⟨pc₁, y⟩) (E := E) fun _ =>
    stepRandResizable_jump (s := ⟨pc₁, y⟩) hj

/-- Set-valued halting-reachability propagation for `RDemonicExec`. -/
theorem RDemonicExec.le_haltedReachSet_assemble {w L_peak n pc : ℕ} {c : RCode B r}
    {x : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak c x n P) {p : RProgram B r}
    {E : Set (RCfg r)} (hp : p.Contains pc (c.assemble pc)) :
    (⨅ (y : RData r) (_ : P y), haltedReachSet w p E (pc + c.size) y) ≤
      haltedReachSet w p E pc x := by
  induction h generalizing pc with
  | @op o x y P _ he hp_y =>
    exact (iInf₂_le y hp_y).trans
      (haltedReachSet_le_of_const fun _ => stepRandResizable_op (s := ⟨pc, x⟩) hp.head he)
  | @grow dst x P _ hfit hp_y =>
    refine LE.le.trans (le_iInf fun (f : RState r → ℕ → ℕ) =>
      iInf₂_le _ (hp_y _ (demonicGrow_advGrowMem w (f ⟨pc, x⟩) _ _ _)))
      (haltedReachSet_le_of_pure fun f =>
        stepRandResizable_grow_of_fits (s := ⟨pc, x⟩) hp.head hfit)
  | @shrink x P _ hk hp_y =>
    exact (iInf₂_le _ hp_y).trans
      (haltedReachSet_le_of_const fun _ =>
        stepRandResizable_shrink_of_pos (s := ⟨pc, x⟩) hp.head hk)
  | @seq c₁ c₂ x _ _ Q P _ _ ih₁ ih₂ =>
    refine (le_iInf₂ fun y₁ hy₁ => ?_).trans (ih₁ hp.append_left)
    simpa only [RCode.size, Nat.add_assoc] using ih₂ y₁ hy₁ hp.seq_right
  | @branch_pos c pos neg x _ P hc _ ih =>
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    simpa only [RCode.size, hpc] using (ih hp.branch_pos).trans (haltedReachSet_le_of_const fun _ =>
      stepRandResizable_branch_pos (s := ⟨pc, x⟩) hp.branch_head hc)
  | @branch_neg c pos neg x _ P hc _ ih =>
    refine (le_iInf₂ fun y hy => (iInf₂_le y hy).trans ?_).trans
      ((ih hp.branch_neg).trans (haltedReachSet_le_of_const fun _ =>
        stepRandResizable_branch_neg (s := ⟨pc, x⟩) hp.branch_head hc))
    simpa only [RCode.size, Nat.add_assoc] using
      haltedReachSet_jump_le (E := E) (y := y) hp.branch_jump
  | @loop_exit c body x P _ hc hp_y =>
    refine (iInf₂_le x hp_y).trans <| LE.le.trans ?_
      (haltedReachSet_le_of_const fun _ => stepRandResizable_branch_neg (s := ⟨pc, x⟩) hp.head hc)
    simpa only [RCode.size, Nat.add_assoc] using
      haltedReachSet_jump_le (E := E) (y := x) hp.loop_exit
  | @skip x P _ hx => exact iInf₂_le x hx
  | @loopUntil_exit c body x P _ hc hx =>
    exact (iInf₂_le x hx).trans (haltedReachSet_le_of_const fun _ =>
      stepRandResizable_branch_pos (s := ⟨pc, x⟩) hp.head hc)
  | @loop_iter c body x _ _ Q P hc _ _ ihb ihl
  | @loopUntil_iter c body x _ _ Q P hc _ _ ihb ihl =>
    obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w) (body := body) (x := x)
      (by constructor; exact hc)
    exact (le_iInf₂ fun y hy => (ihl y hy hp).trans
      (haltedReachSet_jump_le (E := E) (y := y) hback)).trans
      ((ihb hbody).trans
        (haltedReachSet_le_of_const hstep))
  | mono _ _ hPQ ih =>
    exact (le_iInf₂ fun y hy => iInf₂_le y (hPQ y hy)).trans (ih hp)

theorem RDemonicExec.le_haltedReach_assemble {w L_peak n pc v : ℕ} {c : RCode B r}
    {x d : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak c x n P) {p : RProgram B r}
    (hp : p.Contains pc (c.assemble pc)) :
    (⨅ (y : RData r) (_ : P y), haltedReach w p v d (pc + c.size) y) ≤
      haltedReach w p v d pc x := by
  simp_rw [haltedReach_eq_haltedReachSet]
  exact h.le_haltedReachSet_assemble hp

end HaltedReachRDemonic

namespace ExecRCodeDist

variable {w L_peak : ℕ} {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}

/-- Deterministic one-step horizon shift for `supExpectedStepsWithin`. -/
theorem supExpectedStepsWithin_succ_le_of_const {w n : ℕ} {p : RProgram B r}
    {s t : RState r}
    (hstep : ∀ f : RState r → ℕ → ℕ, stepRandResizable w f p (.running s) = pure (.running t)) :
    supExpectedStepsWithin w p (n + 1) (.running s) ≤
      1 + supExpectedStepsWithin w p n (.running t) := by
  refine iSup_le fun adv => ?_
  rw [expectedStepsWithinAdv_running_succ, hstep, ProbComp.expect_pure]
  exact add_le_add le_rfl (le_iSup
    (fun adv' => expectedStepsWithinAdv w adv' p n (.running t)) (adv.shift 1))

private theorem tsum_supExpectedStepsWithin_jump {w N pc₁ pc₂ : ℕ} {p : RProgram B r}
    (hj : p[pc₁]? = some (.jump pc₂)) (μ : PMF (RData r)) :
    (∑' y, μ y * supExpectedStepsWithin w p N (.running ⟨pc₁, y⟩)) ≤
      1 + ∑' y, μ y * supExpectedStepsWithin w p N (.running ⟨pc₂, y⟩) := by
  calc ∑' y, μ y * supExpectedStepsWithin w p N (.running ⟨pc₁, y⟩)
      ≤ ∑' y, μ y * (1 + supExpectedStepsWithin w p N (.running ⟨pc₂, y⟩)) :=
        tsum_le_tsum fun y => mul_le_mul_right (supExpectedStepsWithin_le_of_const fun _ =>
          stepRandResizable_jump (s := ⟨pc₁, y⟩) hj) _
    _ = 1 + ∑' y, μ y * supExpectedStepsWithin w p N (.running ⟨pc₂, y⟩) := by
        simp_rw [mul_add, tsum_add, mul_one, μ.tsum_coe]

/-- Finite-horizon Bellman inequality for `ExecRCodeDist` inside any containing
`p : RProgram B r`. -/
theorem supExpectedStepsWithin_assemble (h : ExecRCodeDist w c x μ T L_peak) {p : RProgram B r}
    {pc : ℕ} (hp : p.Contains pc (c.assemble pc)) (N : ℕ) :
    supExpectedStepsWithin w p N (.running ⟨pc, x⟩) ≤
      T + ∑' y, μ y * supExpectedStepsWithin w p N (.running ⟨pc + c.size, y⟩) := by
  induction h generalizing pc N with
  | @of_demonicExec _ n c x y hd =>
    rw [Cslib.Probability.PMF.tsum_pure_mul]
    exact (hd.supExpectedStepsWithin_assemble hp).trans
      (add_le_add le_rfl (iSup₂_le fun z hz => hz ▸ le_rfl))
  | @rand _ dst src x _ hfit =>
    refine iSup_le fun adv => (expectedStepsWithinAdv_running_le w adv p N ⟨pc, x⟩).trans_eq ?_
    rw [stepRandResizable_rand_of_fits (s := ⟨pc, x⟩) hp.head hfit, ProbComp.expect_bind]
    simp only [ProbComp.expect_pure, RCode.size]
    exact congrArg (1 + ·) (Cslib.Probability.PMF.tsum_map_mul
      (ProbComp.unifFin (x.regs src)).eval (fun k => x.set dst k.val)
      (fun y => supExpectedStepsWithin w p N (.running ⟨pc + 1, y⟩))).symm
  | mono _ hT ih => exact (ih hp N).trans (add_le_add hT le_rfl)
  | mono_peak _ _ ih => exact ih hp N
  | @seq _ c₁ c₂ x μ₁ μ₂ T₁ T₂ _ _ ih₁ ih₂ =>
    refine (ih₁ hp.append_left N).trans <| (add_le_add le_rfl ?_).trans_eq (add_assoc _ _ _).symm
    refine (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy =>
      ih₂ y hy hp.seq_right N).trans_eq ?_
    simp_rw [mul_add, tsum_add, RCode.size, Nat.add_assoc, ← Probability.PMF.tsum_bind_mul]
  | @branch_pos _ cond pos neg x μ T hc _ ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    refine ((supExpectedStepsWithin_le_of_const fun _ =>
      stepRandResizable_branch_pos (s := ⟨pc, x⟩) hp.branch_head hc).trans
      (add_le_add le_rfl (ih hp.branch_pos N))).trans_eq ?_
    simp only [RCode.size, hpc]; ac_rfl
  | @branch_neg _ cond pos neg x μ T hc _ ih =>
    refine ((supExpectedStepsWithin_le_of_const fun _ =>
      stepRandResizable_branch_neg (s := ⟨pc, x⟩) hp.branch_head hc).trans
      (add_le_add le_rfl ((ih hp.branch_neg N).trans
        (add_le_add le_rfl (tsum_supExpectedStepsWithin_jump hp.branch_jump μ))))).trans_eq ?_
    simp only [RCode.size, Nat.add_assoc, ← one_add_one_eq_two]
    ac_rfl
  | @loop_iter _ cond body x μ₁ μ₂ T₁ T₂ hc _ _ ihb ihr
  | @loopUntil_iter _ cond body x μ₁ μ₂ T₁ T₂ hc _ _ ihb ihr =>
    obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w) (body := body) (x := x)
      (by constructor; exact hc)
    have hrest := Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => ihr y hy hp N
    simp_rw [mul_add, tsum_add, ← Probability.PMF.tsum_bind_mul] at hrest
    have htail := (tsum_supExpectedStepsWithin_jump hback μ₁).trans (add_le_add le_rfl hrest)
    refine ((supExpectedStepsWithin_le_of_const hstep).trans
      (add_le_add le_rfl ((ihb hbody N).trans (add_le_add le_rfl htail)))).trans_eq ?_
    rw [← one_add_one_eq_two]
    ac_rfl
  | @loop_geometric _ cond _ _ _ μ_body _ _ _ _ hp_pos _ _ hB hinv hp_exit _ hx_inv ih_body =>
    refine Probability.PMF.loopExit_bellman_le (cond := fun u => cond.Holds u.toData)
      (F := fun n z => supExpectedStepsWithin w p n (.running ⟨pc, z⟩)) hp_pos hinv hp_exit
      (fun _ => by simp) (fun n _ z hIz hcz => ?_) (fun n hn z hcz _ =>
        ((((supExpectedStepsWithin_le_of_const fun _ =>
          stepRandResizable_branch_neg (s := ⟨pc, z⟩) hp.head hcz).trans (add_le_add le_rfl
          (supExpectedStepsWithin_le_of_const fun _ =>
            stepRandResizable_jump (s := ⟨pc + 1, z⟩) hp.loop_exit))).trans_eq
          (by rw [← add_assoc, one_add_one_eq_two])).trans (add_le_add le_rfl (by
            simpa only [RCode.size, Nat.add_assoc] using supExpectedStepsWithin_mono w p _ hn))))
      hx_inv
    exact ((supExpectedStepsWithin_succ_le_of_const fun _ => stepRandResizable_branch_pos
      (s := ⟨pc, z⟩) hp.head hcz).trans (add_le_add le_rfl
        (((ih_body z hIz hcz hp.loop_body n).trans (add_le_add (hB z hIz hcz) le_rfl)).trans
          (add_le_add le_rfl (tsum_supExpectedStepsWithin_jump hp.loop_back (μ_body z)))))).trans_eq
      (by rw [add_left_comm, ← add_assoc (1 : ℝ≥0∞), one_add_one_eq_two, ← add_assoc])

/-- Full-horizon Bellman inequality for `ExecRCodeDist`. -/
theorem expectedStepsFromDemonic_assemble (h : ExecRCodeDist w c x μ T L_peak) {p : RProgram B r}
    {pc : ℕ} (hp : p.Contains pc (c.assemble pc)) :
    expectedStepsFromDemonic w p (.running ⟨pc, x⟩) ≤
      T + ∑' y, μ y * expectedStepsFromDemonic w p (.running ⟨pc + c.size, y⟩) :=
  (iSup_supExpectedStepsWithin w p (.running ⟨pc, x⟩)).symm.trans_le <|
    iSup_le fun N => (h.supExpectedStepsWithin_assemble hp N).trans <|
      add_le_add le_rfl (tsum_le_tsum fun y => mul_le_mul_right
        (supExpectedStepsWithin_le_expectedStepsFromDemonic w p N (.running ⟨pc + c.size, y⟩)) _)

/-- Horizon-bounded safety and peak-frontier propagation for `ExecRCodeDist`. -/
theorem demonicSafeWithin_assemble (h : ExecRCodeDist w c x μ T L_peak) {L_bound : ℕ}
    (hL_bound : L_peak ≤ L_bound) {p : RProgram B r} {pc T_hor : ℕ}
    (hp : p.Contains pc (c.assemble pc))
    (hcont : ∀ y ∈ μ.support, DemonicSafeWithin w L_bound T_hor p ⟨pc + c.size, y⟩) :
    DemonicSafeWithin w L_bound T_hor p ⟨pc, x⟩ := by
  induction h generalizing pc T_hor with
  | of_demonicExec hd =>
    exact (hd.mono_peak hL_bound).demonicSafeWithin_assemble hp fun z hz =>
      hz ▸ hcont z (by simp [hz])
  | @rand _ dst src x hL hfit =>
    refine demonicSafeWithin_of_rand (hL.trans hL_bound) hp.head hfit fun j k hk =>
      (hcont (x.set dst j.val) <| (PMF.mem_support_map_iff _ _ _).mpr
        ⟨j, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ j, rfl⟩).anti (by omega)
  | mono _ _ ih => exact ih hL_bound hp hcont
  | mono_peak hL _ ih => exact ih (hL.trans hL_bound) hp hcont
  | @seq _ c₁ c₂ x μ₁ μ₂ _ _ _ _ ih₁ ih₂ =>
    refine ih₁ hL_bound hp.append_left fun y₁ hy₁ =>
      ih₂ y₁ hy₁ hL_bound hp.seq_right fun y₂ hy₂ => ?_
    simpa [RCode.size, Nat.add_assoc] using
      hcont y₂ ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y₁, hy₁, hy₂⟩)
  | @branch_pos _ cond pos neg x μ _ hc hpos ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    refine demonicSafeWithin_of_pure (hpos.frontier_le.trans hL_bound)
      (fun _ => stepRandResizable_branch_pos (s := ⟨pc, x⟩) hp.branch_head hc)
      fun _ k hk => ih hL_bound hp.branch_pos fun y hy => by
        simpa [RCode.size, hpc] using (hcont y hy).anti (by omega)
  | @branch_neg _ cond pos neg x μ _ hc hneg ih =>
    refine demonicSafeWithin_of_pure (hneg.frontier_le.trans hL_bound)
      (fun _ => stepRandResizable_branch_neg (s := ⟨pc, x⟩) hp.branch_head hc)
      fun _ k hk => ih hL_bound hp.branch_neg fun y hy =>
        demonicSafeWithin_of_pure (hcont y hy).frontier_le
          (fun _ => stepRandResizable_jump (s := ⟨pc + 1 + neg.size, y⟩) hp.branch_jump)
          fun _ k' hk' => by simpa [RCode.size, Nat.add_assoc] using (hcont y hy).anti (by omega)
  | @loop_iter _ cond body x μ₁ μ₂ _ _ hc hbodyExec hrest ihb ihr
  | @loopUntil_iter _ cond body x μ₁ μ₂ _ _ hc hbodyExec hrest ihb ihr =>
    obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w) (body := body) (x := x)
      (by constructor; exact hc)
    refine demonicSafeWithin_of_pure (hbodyExec.frontier_le.trans hL_bound)
      hstep
      fun _ _ _ => ihb hL_bound hbody fun y hy =>
        demonicSafeWithin_of_pure ((hrest y hy).frontier_le.trans hL_bound)
          (fun _ => stepRandResizable_jump (s := ⟨k + body.size, y⟩) hback)
          fun _ k' hk' => ihr y hy hL_bound hp fun z hz =>
            (hcont z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩)).anti (by omega)
  | @loop_geometric _ cond body _ _ _ _ _ _ _ hp_pos _ hbody _ hinv hp_exit hfr hx_inv ih_body =>
    refine Probability.PMF.loopExit_safe_within (cond := fun u => cond.Holds u.toData)
      hp_pos hinv hp_exit (fun _ _ z hIz hcz ih =>
        demonicSafeWithin_of_pure ((hbody z hIz hcz).frontier_le.trans hL_bound)
          (fun _ => stepRandResizable_branch_pos (s := ⟨pc, z⟩) hp.head hcz)
          fun _ _ hk => ih_body z hIz hcz hL_bound hp.loop_body fun u hu =>
            demonicSafeWithin_of_pure
              (((hinv z hIz hcz u hu).elim (fun ⟨hc, hI⟩ => (hbody u hI hc).frontier_le)
                (fun ⟨hc, hQ⟩ => hfr u hc hQ)).trans hL_bound)
              (fun _ => stepRandResizable_jump (s := ⟨pc + 2 + body.size, u⟩) hp.loop_back)
              fun _ k' hk' => ih k' (by omega) u hu)
      (fun _ _ z hcz hQz hz =>
        demonicSafeWithin_of_pure ((hfr z hcz hQz).trans hL_bound)
          (fun _ => stepRandResizable_branch_neg (s := ⟨pc, z⟩) hp.head hcz)
          fun _ _ _ => demonicSafeWithin_of_pure ((hfr z hcz hQz).trans hL_bound)
            (fun _ => stepRandResizable_jump (s := ⟨pc + 1, z⟩) hp.loop_exit) fun _ _ _ => by
              simpa [RCode.size, Nat.add_assoc] using hz.anti (by omega))
      hx_inv hcont T_hor le_rfl

section HaltedReachExecRCodeDist
attribute [local irreducible] haltedReachSet

/-- Relational set-valued halting-reachability propagation for a geometric `while` loop. -/
theorem haltedReachSet_loop_geometric {n : ℕ} {Rel RelS : RData r → RData n → Prop}
    {cond : Cond r} {cond' : Cond n} {body' : RCode B n} {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {p_exit : ℝ≥0∞} {p : RProgram B n} {pc : ℕ}
    {E : Set (RCfg n)} {src : RData r} {u₀ : RData n}
    (hp : p.Contains pc ((RCode.loop cond' body').assemble pc))
    (hp_pos : 0 < p_exit)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData})
    (ih_body : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      (∑' y, μ_body z y * ⨅ (v : RData n) (_ : RelS y v),
        haltedReachSet w p E (pc + 2 + body'.size) v) ≤ haltedReachSet w p E (pc + 2) u)
    (hsrc : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q src)
    (hu₀ : RelS src u₀) :
    (∑' y, Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body src y *
      ⨅ (v : RData n) (_ : Rel y v),
        haltedReachSet w p E (pc + (RCode.loop cond' body').size) v) ≤
      haltedReachSet w p E pc u₀ := by
  let g : RData r → Prop := fun u => cond.Holds u.toData
  refine (Probability.PMF.tsum_loopExit_mul_le (cond := g) hp_pos hinv hp_exit
    (fun z hIz hcz => le_iInf₂ fun u hzu =>
      (tsum_le_tsum fun y => mul_le_mul_right (le_iInf₂ fun v hv => (iInf₂_le v hv).trans
        (haltedReachSet_jump_le (E := E) (y := v) hp.loop_back)) _).trans <|
      (ih_body z hIz hcz u hzu).trans <|
      haltedReachSet_le_of_const fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, u⟩) hp.head ((hsub z u hzu).2.mpr hcz))
    (fun z hcz _ => le_iInf₂ fun u hzu => (iInf₂_le u (hsub z u hzu).1).trans <|
      LE.le.trans (by simpa only [RCode.size, Nat.add_assoc] using
        haltedReachSet_jump_le (E := E) (y := u) hp.loop_exit)
      (haltedReachSet_le_of_const fun _ =>
        stepRandResizable_branch_neg (s := ⟨pc, u⟩) hp.head (mt (hsub z u hzu).2.mp hcz)))
    hsrc).trans (iInf₂_le u₀ hu₀)

/-- Set-valued halting-reachability propagation for `ExecRCodeDist`. -/
theorem le_haltedReachSet_assemble (h : ExecRCodeDist w c x μ T L_peak) {p : RProgram B r}
    {pc : ℕ} {E : Set (RCfg r)} (hp : p.Contains pc (c.assemble pc)) (hE : E ⊆ RCfg.haltedSet r) :
    (∑' y, μ y * haltedReachSet w p E (pc + c.size) y) ≤ haltedReachSet w p E pc x := by
  induction h generalizing pc with
  | of_demonicExec hd =>
    rw [Cslib.Probability.PMF.tsum_pure_mul]
    exact (le_iInf₂ fun z hz => hz ▸ le_rfl).trans (hd.le_haltedReachSet_assemble hp)
  | @rand _ dst src x _ hfit =>
    exact (Probability.PMF.tsum_map_mul _ _ _).trans_le (haltedReachSet_le_of_rand hE hp.head hfit)
  | mono _ _ ih | mono_peak _ _ ih => exact ih hp
  | @seq _ c₁ c₂ x μ₁ μ₂ _ _ _ _ ih₁ ih₂ =>
    simp only [RCode.size, ← Nat.add_assoc]
    rw [Cslib.Probability.PMF.tsum_bind_mul μ₁ μ₂ _]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y₁ hy₁ =>
      ih₂ y₁ hy₁ hp.seq_right).trans (ih₁ hp.append_left)
  | @branch_pos _ cond pos neg x μ _ hc _ ih =>
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    simpa only [RCode.size, hpc] using (ih hp.branch_pos).trans (haltedReachSet_le_of_const fun _ =>
      stepRandResizable_branch_pos (s := ⟨pc, x⟩) hp.branch_head hc)
  | @branch_neg _ cond pos neg x μ _ hc _ ih =>
    refine (tsum_le_tsum fun y => mul_le_mul_right ?_ (μ y)).trans
      ((ih hp.branch_neg).trans (haltedReachSet_le_of_const fun _ =>
        stepRandResizable_branch_neg (s := ⟨pc, x⟩) hp.branch_head hc))
    simpa only [RCode.size, Nat.add_assoc] using
      haltedReachSet_jump_le (E := E) (y := y) hp.branch_jump
  | @loop_iter _ cond body x μ₁ μ₂ _ _ hc _ _ ihb ihr
  | @loopUntil_iter _ cond body x μ₁ μ₂ _ _ hc _ _ ihb ihr =>
    obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w) (body := body) (x := x)
      (by constructor; exact hc)
    rw [Cslib.Probability.PMF.tsum_bind_mul μ₁ μ₂ _]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y₁ hy₁ =>
      (ihr y₁ hy₁ hp).trans (haltedReachSet_jump_le (E := E) (y := y₁) hback)).trans
      ((ihb hbody).trans (haltedReachSet_le_of_const hstep))
  | @loop_geometric _ cond body I Q μ_body _ _ p_exit x
      hp_pos _ _ _ hinv hp_exit _ hx_inv ih_body =>
    simpa only [iInf_iInf_eq_left] using haltedReachSet_loop_geometric (w := w) (E := E)
      (Rel := fun y v => v = y) (RelS := fun y v => v = y)
      hp hp_pos (fun _ _ h => h ▸ ⟨rfl, Iff.rfl⟩) hinv hp_exit
      (fun z hIz hcz u hzu => by
        simpa only [iInf_iInf_eq_left, hzu] using ih_body z hIz hcz hp.loop_body)
      hx_inv rfl

/-- Halting-reachability propagation for `ExecRCodeDist`. -/
theorem le_haltedReach_assemble (h : ExecRCodeDist w c x μ T L_peak) {p : RProgram B r}
    {pc v : ℕ} {d : RData r} (hp : p.Contains pc (c.assemble pc)) :
    (∑' y, μ y * haltedReach w p v d (pc + c.size) y) ≤ haltedReach w p v d pc x := by
  simp_rw [haltedReach_eq_haltedReachSet]
  exact h.le_haltedReachSet_assemble hp (Set.singleton_subset_iff.mpr ⟨v, d, rfl⟩)

end HaltedReachExecRCodeDist

/-- **Main Structured-to-Flat Resizable Word RAM Compilation (`toExecRProgramDist`).**
Every `ExecRCodeDist w c x μ T L_peak` certificate compiles via `c.program out` to
`ExecRProgramDist w (c.program out) out x μ (T + 1) L_peak`. -/
theorem toExecRProgramDist (h : ExecRCodeDist w c x μ T L_peak) (out : Fin r) :
    ExecRProgramDist w (c.program out) out x μ (T + 1) L_peak := by
  have hp : (c.program out).Contains 0 (c.assemble 0) :=
    (RProgram.Contains.self (c.program out)).append_left
  have hhalt : (c.program out)[0 + c.size]? = some (.halt out) := by simp [RCode.program]
  have hsafe : ∀ T_hor, DemonicSafeWithin w L_peak T_hor (c.program out) ⟨0, x⟩ := fun T_hor =>
    h.demonicSafeWithin_assemble le_rfl hp fun y hy adv t _ cfg hcfg => by
      cases t <;> simp only [evalRandDemonic, runRandResizable_zero, runRandResizable_succ,
          stepRandResizable_halt (s := ⟨0 + c.size, y⟩) hhalt, pure_bind, runRandResizable_halted,
          ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hcfg <;>
        exact hcfg ▸ h.post_frontier_le y hy
  refine ⟨fun adv t => (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
      (hsafe t adv t le_rfl .faulted hmem).ne_faulted rfl,
    fun adv t cfg hcfg => (hsafe t adv t le_rfl cfg hcfg).frontierLe, ?_, fun adv y => ?_⟩
  · refine (h.expectedStepsFromDemonic_assemble hp).trans <| add_le_add le_rfl <|
      Cslib.Probability.PMF.tsum_mul_le_of_support μ fun y _ => iSup_le fun adv => le_of_eq ?_
    rw [expectedStepsFromAdv_running, stepRandResizable_halt (s := ⟨0 + c.size, y⟩) hhalt,
      ProbComp.expect_pure, expectedStepsFromAdv_halted, add_zero]
  · have hμ : μ y ≤ μ y * haltedReach w (c.program out) (y.regs out) y (0 + c.size) y :=
      le_mul_of_one_le_right' <| le_iInf fun _ => le_iSup_of_le 1 <| by
        rw [evalRandDemonic, runRandResizable_succ,
          stepRandResizable_halt (s := ⟨0 + c.size, y⟩) hhalt, pure_bind,
          runRandResizable_zero, ProbComp.eval_pure, PMF.pure_apply_self]
    exact (hμ.trans (le_tsum (f := fun z => μ z *
        haltedReach w (c.program out) (y.regs out) y (0 + c.size) z) y)).trans
      ((h.le_haltedReach_assemble (v := y.regs out) (d := y) hp).trans (iInf_le _ adv))

end ExecRCodeDist

/-! ## Lifting frontier-bounded randomized `WordRAM.Code` executions (`ExecRandBounded`) -/

private theorem lift_bind_dist {extra : ℕ} (L_fr : ℕ)
    (m₁ : ProbComp (Data r × ℕ)) (m₂ : Data r → ProbComp (Data r × ℕ))
    {P : RData r → Prop}
    (ih₂ : ∀ z₁ ∈ m₁.support, P ⟨z₁.1.regs, z₁.1.mem, L_fr⟩) :
    let lift (z : Data r × ℕ) : RData r := ⟨z.1.regs, z.1.mem, L_fr⟩
    let μ₂ (u : RData r) : PMF (RData r) := (m₂ u.toData).eval.map lift
    let T₂ (u : RData r) : ℝ≥0∞ := ProbComp.expect (m₂ u.toData) fun z => (z.2 : ℝ≥0∞)
    (∀ u ∈ (m₁.eval.map lift).support, P u) ∧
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
  · supp_cases hu with ⟨z₁, hz₁, rfl⟩
    exact ih₂ z₁ (ProbComp.support_eval m₁ ▸ hz₁)
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]
    rfl
  · simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
      ProbComp.expect_const]
    rw [Cslib.Probability.PMF.tsum_map_mul]
    change (ProbComp.expect m₁ fun z => (z.2 : ℝ≥0∞)) + extra +
        (ProbComp.expect m₁ fun a => ProbComp.expect (m₂ a.1) fun z => (z.2 : ℝ≥0∞)) = _
    ac_rfl

/-- Lift a frontier-bounded randomized execution `ExecRandBounded w L c x.toData m` directly into
`ExecRCodeDist` on `RCode.ofCode c` with unchanged hardware frontier `x.frontier`. -/
theorem ExecRCodeDist.of_execRandBounded {w L_peak L : ℕ} {c : Code B r} {x : RData r}
    {m : ProbComp (Data r × ℕ)}
    (hL_peak : x.frontier ≤ L_peak) (hL : L ≤ x.frontier)
    (h : ExecRandBounded w L c x.toData m) :
    ExecRCodeDist w (RCode.ofCode c) x
      (m.eval.map fun z => ⟨z.1.regs, z.1.mem, x.frontier⟩)
      (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) L_peak := by
  generalize hx0 : x.toData = x₀ at h
  induction h generalizing x with
  | @op o _ y hb he =>
    subst hx0
    exact (ExecRCodeDist.of_demonicExec
      (.op hL_peak (evalResizable_of_boundedAccess hb hL he) rfl)).congr_dist
      (by simp [ProbComp.eval_pure]) (by simp [ProbComp.expect_pure])
  | @rand dst src _ hfit =>
    subst hx0
    cases x
    refine (ExecRCodeDist.rand hL_peak hfit).congr_dist ?_ (by simp [ProbComp.expect_map])
    simp only [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map]
    rfl
  | @seq c₁ c₂ _ m₁ m₂ _ _ ih₁ ih₂ =>
    subst hx0
    obtain ⟨hcont, hμ, hT⟩ := lift_bind_dist (extra := 0) x.frontier m₁ m₂
      (P := fun u => ExecRCodeDist w (RCode.ofCode c₂) u
        ((m₂ u.toData).eval.map fun z => ⟨z.1.regs, z.1.mem, x.frontier⟩)
        (ProbComp.expect (m₂ u.toData) fun z => (z.2 : ℝ≥0∞)) L_peak)
      fun z₁ hz₁ => ih₂ z₁ hz₁ (x := ⟨z₁.1.regs, z₁.1.mem, x.frontier⟩) hL_peak hL rfl
    simp only [CharP.cast_eq_zero, add_zero] at hμ hT
    exact (ExecRCodeDist.seq (ih₁ hL_peak hL rfl) hcont).congr_dist hμ hT.le
  | @branch_pos _ _ _ _ _ hc _ ih | @branch_neg _ _ _ _ _ hc _ ih =>
    subst hx0
    first
      | refine (ExecRCodeDist.branch_pos hc (ih hL_peak hL rfl)).congr_dist ?_ ?_
      | refine (ExecRCodeDist.branch_neg hc (ih hL_peak hL rfl)).congr_dist ?_ ?_
    · simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    · simp [ProbComp.expect_map, ProbComp.expect_add]
  | skip | @loop_exit _ _ _ hc | @loopUntil_exit _ _ _ hc =>
    subst hx0
    first
      | refine (ExecRCodeDist.of_demonicExec (.skip hL_peak rfl)).congr_dist ?_ ?_
      | refine (ExecRCodeDist.loop_exit hL_peak hc).congr_dist ?_ ?_
      | refine (ExecRCodeDist.loopUntil_exit hL_peak hc).congr_dist ?_ ?_
    · cases x; simp [ProbComp.eval_pure]
    · simp [ProbComp.expect_pure]
  | @loop_iter _ _ _ m₁ m₂ hc _ _ ih₁ ih₂ | @loopUntil_iter _ _ _ m₁ m₂ hc _ _ ih₁ ih₂ =>
    subst hx0
    obtain ⟨hcont, hμ, hT⟩ := lift_bind_dist (extra := 2) x.frontier m₁ m₂
      (P := fun u => ExecRCodeDist w (RCode.ofCode _) u
        ((m₂ u.toData).eval.map fun z => ⟨z.1.regs, z.1.mem, x.frontier⟩)
        (ProbComp.expect (m₂ u.toData) fun z => (z.2 : ℝ≥0∞)) L_peak)
      fun z₁ hz₁ => ih₂ z₁ hz₁ (x := ⟨z₁.1.regs, z₁.1.mem, x.frontier⟩) hL_peak hL rfl
    simp only [RCode.ofCode, Nat.cast_ofNat] at hcont hT ⊢
    first
      | exact (ExecRCodeDist.loop_iter hc (ih₁ hL_peak hL rfl) hcont).congr_dist hμ hT.le
      | exact (ExecRCodeDist.loopUntil_iter hc (ih₁ hL_peak hL rfl) hcont).congr_dist hμ hT.le

/-- Lift a frontier-bounded randomized execution `ExecRandBounded w L c (x.toData.comap f) m` along
any injective register renaming `f : Fin r → Fin r'` directly into `ExecRCodeDist` on
`RCode.ofCode (c.rename f)`, preserving `x.frontier`. -/
theorem ExecRCodeDist.of_execRandBounded_rename {r' w L_peak L : ℕ}
    {f : Fin r → Fin r'} (hf : f.Injective) {c : Code B r} {x : RData r'}
    {m : ProbComp (Data r × ℕ)}
    (hL_peak : x.frontier ≤ L_peak) (hL : L ≤ x.frontier)
    (h : ExecRandBounded w L c (x.toData.comap f) m) :
    ExecRCodeDist w (RCode.ofCode (c.rename f)) x
      (m.eval.map fun z => ⟨(z.1.extend f x.toData).regs, z.1.mem, x.frontier⟩)
      (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) L_peak :=
  (of_execRandBounded hL_peak hL (h.rename hf)).congr_dist
    (by rw [ProbComp.eval_map, PMF.map_comp]; rfl) (ProbComp.expect_map _ _ _).le

/-- Worst-case step-bound specialization of `ExecRCodeDist.of_execRandBounded_rename`. -/
theorem ExecRCodeDist.of_execRandBounded_rename_le {r' w L_peak L T : ℕ}
    {f : Fin r → Fin r'} (hf : f.Injective) {c : Code B r} {x : RData r'}
    {m : ProbComp (Data r × ℕ)}
    (hL_peak : x.frontier ≤ L_peak) (hL : L ≤ x.frontier)
    (h : ExecRandBounded w L c (x.toData.comap f) m)
    (hT : ∀ z ∈ m.support, z.2 ≤ T) :
    ExecRCodeDist w (RCode.ofCode (c.rename f)) x
      (m.eval.map fun z => ⟨(z.1.extend f x.toData).regs, z.1.mem, x.frontier⟩)
      (T : ℝ≥0∞) L_peak :=
  (of_execRandBounded_rename hf hL_peak hL h).mono <|
    (ProbComp.expect_mono_on_support fun z hz => Nat.cast_le.mpr (hT z hz)).trans_eq
      (ProbComp.expect_const m T)

/-- Extend a family of `ExecRCodeDist` continuations along a state embedding `e` injective on
`μ₁.support`, yielding post-distribution `(μ₁.bind μ₂).map e₂` and matching expected step sum. -/
theorem ExecRCodeDist.lift_bind {α β : Type*} {r' w L : ℕ}
    {e : α → RData r'} {μ₁ : PMF α} (he : Set.InjOn e μ₁.support) (e₂ : β → RData r')
    {c : RCode B r'} {μ₂ : α → PMF β} {T₂ : α → ℝ≥0∞}
    (hstep : ∀ y ∈ μ₁.support, ExecRCodeDist w c (e y) ((μ₂ y).map e₂) (T₂ y) L) :
    ∃ (μ₂' : RData r' → PMF (RData r')) (T₂' : RData r' → ℝ≥0∞),
      (∀ z ∈ (μ₁.map e).support, ExecRCodeDist w c z (μ₂' z) (T₂' z) L) ∧
      (μ₁.map e).bind μ₂' = (μ₁.bind μ₂).map e₂ ∧
      (∑' z, (μ₁.map e) z * T₂' z) = ∑' y, μ₁ y * T₂ y := by
  classical
  let eS (y : {a : α // a ∈ μ₁.support}) : RData r' := e y.val
  have heS : Function.Injective eS := fun a b hab => Subtype.ext (he a.property b.property hab)
  refine ⟨Function.extend eS (fun y => (μ₂ y.val).map e₂) PMF.pure,
    Function.extend eS (fun y => T₂ y.val) (fun _ => 0), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rw [show e y = eS ⟨y, hy⟩ from rfl, heS.extend_apply, heS.extend_apply]
    exact hstep y hy
  · rw [PMF.bind_map, PMF.map_bind]
    ext z
    simp only [PMF.bind_apply, Function.comp_apply]
    exact Cslib.Probability.PMF.tsum_mul_congr_support _ fun y hy =>
      congrArg (fun p : PMF (RData r') => p z) (heS.extend_apply _ _ ⟨y, hy⟩)
  · rw [Cslib.Probability.PMF.tsum_map_mul]
    exact Cslib.Probability.PMF.tsum_mul_congr_support _ fun y hy =>
      heS.extend_apply _ _ ⟨y, hy⟩

private theorem loop_geometric_embed {α : Type*} {r' w L_p : ℕ}
    {g₁ : α → Prop} {c₂ : Cond r'} {body' : RCode B r'}
    (e : α → RData r') (Inv I Q : α → Prop) (he : Set.InjOn e {z | Inv z})
    (hc : ∀ z, Inv z → (c₂.Holds (e z).toData ↔ g₁ z))
    {μ₁ : α → PMF α} {T_body' : α → ℝ≥0∞} {B_body' p_exit : ℝ≥0∞}
    {x : α} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hbody : ∀ z, I z → g₁ z → Inv z →
      ExecRCodeDist w body' (e z) ((μ₁ z).map e) (T_body' z) L_p)
    (hB : ∀ z, I z → g₁ z → Inv z → T_body' z ≤ B_body')
    (hinv : ∀ z, I z → g₁ z → Inv z →
      ∀ y ∈ (μ₁ z).support, Probability.PMF.LoopStateInv g₁ I Q y)
    (hInv : ∀ z, I z → g₁ z → Inv z → ∀ y ∈ (μ₁ z).support, Inv y)
    (hp : ∀ z, I z → g₁ z → Inv z → p_exit ≤ (μ₁ z).toOuterMeasure {y : α | ¬g₁ y})
    (hfr : ∀ z, ¬g₁ z → Q z → Inv z → (e z).frontier ≤ L_p)
    (hx : Probability.PMF.LoopStateInv g₁ I Q x) (hix : Inv x) :
    ExecRCodeDist w (.loop c₂ body') (e x)
      ((Probability.PMF.loopExit g₁ μ₁ x).map e) ((B_body' + 2) / p_exit + 2) L_p ∧
    ∀ y ∈ (Probability.PMF.loopExit g₁ μ₁ x).support, Inv y := by
  classical
  let g₂ (u : RData r') := c₂.Holds u.toData
  let I₁ (z : α) := I z ∧ Inv z
  let Q₁ (z : α) := Q z ∧ Inv z
  have hinv₁ : ∀ z, I₁ z → g₁ z →
      ∀ y ∈ (μ₁ z).support, Probability.PMF.LoopStateInv g₁ I₁ Q₁ y :=
    fun z ⟨hIz, hiz⟩ hcz y hy =>
      (hinv z hIz hcz hiz y hy).elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, hInv z hIz hcz hiz y hy⟩)
        (fun ⟨h1, h2⟩ => .inr ⟨h1, h2, hInv z hIz hcz hiz y hy⟩)
  let eS (u : {z : α // Inv z}) : RData r' := e u.val
  have heS : Function.Injective eS := fun a b h => Subtype.ext (he a.property b.property h)
  let μ' := Function.extend eS (fun u => (μ₁ u.val).map e) PMF.pure
  let T' := Function.extend eS (fun u => T_body' u.val) fun _ => 0
  let I' (z' : RData r') := ∃ z, z' = e z ∧ I₁ z
  let Q' (z' : RData r') := ∃ z, z' = e z ∧ Q₁ z
  let hx₁ : Probability.PMF.LoopStateInv g₁ I₁ Q₁ x :=
    hx.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, hix⟩) fun ⟨h1, h2⟩ => .inr ⟨h1, h2, hix⟩
  have hμ' {z} (hiz : Inv z) : μ' (e z) = (μ₁ z).map e := heS.extend_apply _ _ ⟨z, hiz⟩
  have hT' {z} (hiz : Inv z) : T' (e z) = T_body' z := heS.extend_apply _ _ ⟨z, hiz⟩
  have heq : Probability.PMF.loopExit g₂ μ' (e x) = (Probability.PMF.loopExit g₁ μ₁ x).map e :=
    Probability.PMF.loopExit_map_inv (g := e) (cond' := g₂) hinv₁
      (fun u hu => hc u (hu.elim (·.2.2) (·.2.2))) (fun u hI₁ _ => hμ' hI₁.2) hx₁
  have hinv' : ∀ z', I' z' → g₂ z' →
      ∀ y' ∈ (μ' z').support, Probability.PMF.LoopStateInv g₂ I' Q' y' := by
    rintro _ ⟨z, rfl, hI₁⟩ hcz y' hy'
    rw [hμ' hI₁.2] at hy'
    supp_cases hy' with ⟨y, hy, rfl⟩
    exact (hinv₁ z hI₁ ((hc z hI₁.2).mp hcz) y hy).elim
      (fun ⟨h1, h2⟩ => .inl ⟨(hc y h2.2).mpr h1, y, rfl, h2⟩)
      fun ⟨h1, h2⟩ => .inr ⟨mt (hc y h2.2).mp h1, y, rfl, h2⟩
  have hp' : ∀ z', I' z' → g₂ z' → p_exit ≤ (μ' z').toOuterMeasure {y' | ¬g₂ y'} := by
    rintro _ ⟨z, rfl, hI₁⟩ hcz
    have hg : g₁ z := (hc z hI₁.2).mp hcz
    rw [hμ' hI₁.2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine (hp z hI₁.1 hg hI₁.2).trans_eq (by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun y => ?_
      by_cases hy : y ∈ (μ₁ z).support
      · simp [Set.indicator, g₂, hc y (hInv z hI₁.1 hg hI₁.2 y hy)]
      · simp [Set.indicator, (PMF.apply_eq_zero_iff (μ₁ z) y).mpr hy])
  refine ⟨heq ▸ ExecRCodeDist.loop_geometric (μ_body := μ') (T_body := T') I' Q' hp_pos hp_top
    (fun _ ⟨z, hz, hI₁⟩ hcz => by
      subst hz
      rw [hμ' hI₁.2, hT' hI₁.2]
      exact hbody z hI₁.1 ((hc z hI₁.2).mp hcz) hI₁.2)
    (fun _ ⟨z, hz, hI₁⟩ hcz => by
      subst hz
      rw [hT' hI₁.2]
      exact hB z hI₁.1 ((hc z hI₁.2).mp hcz) hI₁.2)
    hinv' hp'
    (fun _ hcz ⟨z, hz, hQ₁⟩ => by
      subst hz
      exact hfr z (mt (hc z hQ₁.2).mpr hcz) hQ₁.1 hQ₁.2)
    (hx₁.elim (fun ⟨h1, h2⟩ => .inl ⟨(hc x hix).mpr h1, x, rfl, h2⟩)
      fun ⟨h1, h2⟩ => .inr ⟨mt (hc x hix).mp h1, x, rfl, h2⟩),
    fun y hy => (Probability.PMF.mem_support_loopExit hp_pos hinv₁
      (fun z h hcz => hp z h.1 hcz h.2) hx₁ hy).1.2.2⟩

/-- Lift a geometric `while` loop step in `ExecRCodeDist` along a guard-preserving embedding
`e : RData r → RData r'` injective on `{z | Inv z}`, propagating `Inv` to the exit support. -/
theorem ExecRCodeDist.loop_geometric_map {r' w L_p : ℕ}
    {c₁ : Cond r} {c₂ : Cond r'} {body' : RCode B r'}
    (e : RData r → RData r') (Inv I Q : RData r → Prop) (he : Set.InjOn e {z | Inv z})
    (hc : ∀ z, Inv z → (c₂.Holds (e z).toData ↔ c₁.Holds z.toData))
    {μ₁ : RData r → PMF (RData r)} {T_body' : RData r → ℝ≥0∞} {B_body' p_exit : ℝ≥0∞}
    {x : RData r} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hbody : ∀ z, I z → c₁.Holds z.toData → Inv z →
      ExecRCodeDist w body' (e z) ((μ₁ z).map e) (T_body' z) L_p)
    (hB : ∀ z, I z → c₁.Holds z.toData → Inv z → T_body' z ≤ B_body')
    (hinv : ∀ z, I z → c₁.Holds z.toData → Inv z →
      ∀ y ∈ (μ₁ z).support, Probability.PMF.LoopStateInv (fun u => c₁.Holds u.toData) I Q y)
    (hInv : ∀ z, I z → c₁.Holds z.toData → Inv z → ∀ y ∈ (μ₁ z).support, Inv y)
    (hp : ∀ z, I z → c₁.Holds z.toData → Inv z →
      p_exit ≤ (μ₁ z).toOuterMeasure {y : RData r | ¬c₁.Holds y.toData})
    (hfr : ∀ z, ¬c₁.Holds z.toData → Q z → Inv z → (e z).frontier ≤ L_p)
    (hx : Probability.PMF.LoopStateInv (fun u => c₁.Holds u.toData) I Q x) (hix : Inv x) :
    ExecRCodeDist w (.loop c₂ body') (e x)
      ((Probability.PMF.loopExit (fun u => c₁.Holds u.toData) μ₁ x).map e)
      ((B_body' + 2) / p_exit + 2) L_p ∧
    ∀ y ∈ (Probability.PMF.loopExit (fun u => c₁.Holds u.toData) μ₁ x).support, Inv y :=
  loop_geometric_embed e Inv I Q he hc hp_pos hp_top hbody hB hinv hInv hp hfr hx hix

/-- Lift a frontier-bounded distributional execution `ExecCodeDistBounded w L c x.toData μ T`
(including `loopUntil_iter` and unbounded `loop_geometric`) directly into `ExecRCodeDist` on
`RCode.ofCode c` with unchanged hardware frontier `x.frontier`. -/
theorem ExecRCodeDist.of_execCodeDistBounded {w L_peak L : ℕ} {c : Code B r} {x : RData r}
    {μ : PMF (Data r)} {T : ℝ≥0∞}
    (hL_peak : x.frontier ≤ L_peak) (hL : L ≤ x.frontier)
    (h : ExecCodeDistBounded w L c x.toData μ T) :
    ExecRCodeDist w (RCode.ofCode c) x
      (μ.map fun y => ⟨y.regs, y.mem, x.frontier⟩) T L_peak := by
  let emb (f : ℕ) (y : Data r) : RData r := ⟨y.regs, y.mem, f⟩
  have hemb (f : ℕ) : Function.Injective (emb f) := fun a b hab => by
    cases a
    cases b
    cases hab
    rfl
  generalize hx0 : x.toData = x₀ at h
  induction h generalizing x with
  | of_execRand hm =>
    subst hx0
    exact (of_execRandBounded hL_peak hL hm).congr_dist
      (by
        rw [ProbComp.eval_map, PMF.map_comp]
        rfl) le_rfl
  | mono _ hle ih => exact (ih hL_peak hL hx0).mono hle
  | @seq _ c₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    subst hx0
    obtain ⟨μ₂', T₂', hcont, hμ, hT⟩ :=
      lift_bind (hemb x.frontier).injOn (emb x.frontier) (c := RCode.ofCode c₂) fun y hy =>
        ih₂ y hy (x := emb x.frontier y) hL_peak hL rfl
    exact (ExecRCodeDist.seq (ih₁ hL_peak hL rfl) hcont).congr_dist hμ (by rw [hT])
  | branch_pos hc _ ih =>
    subst hx0
    exact .branch_pos hc (ih hL_peak hL rfl)
  | branch_neg hc _ ih =>
    subst hx0
    exact .branch_neg hc (ih hL_peak hL rfl)
  | @loop_iter cond body _ _ _ _ _ hc _ _ ihb ihl
  | @loopUntil_iter cond body _ _ _ _ _ hc _ _ ihb ihl =>
    subst hx0
    obtain ⟨μl', Tl', hcont, hμ, hT⟩ :=
      lift_bind (hemb x.frontier).injOn (emb x.frontier) fun y hy =>
        ihl y hy (x := emb x.frontier y) hL_peak hL rfl
    first
      | exact (ExecRCodeDist.loop_iter hc (ihb hL_peak hL rfl) hcont).congr_dist hμ (by rw [hT])
      | exact (ExecRCodeDist.loopUntil_iter hc (ihb hL_peak hL rfl) hcont).congr_dist hμ
          (by rw [hT])
  | @loop_geometric cond body I Q μ_body T_body B_body p_exit _ hp_pos hp_top _ hB hinv hp_exit
      hx ihb =>
    subst hx0
    have hxe : emb x.frontier x.toData = x := by
      cases x
      rfl
    rw [← hxe]
    exact (loop_geometric_embed (emb x.frontier) (fun _ => True) I Q (hemb x.frontier).injOn
      (fun _ _ => Iff.rfl) hp_pos hp_top (fun z hIz hcz _ => ihb z hIz hcz hL_peak hL rfl)
      (fun z hI hc _ => hB z hI hc) (fun z hI hc _ => hinv z hI hc)
      (fun _ _ _ _ _ _ => trivial) (fun z hI hc _ => hp_exit z hI hc)
      (fun _ _ _ _ => hL_peak) hx trivial).1

end Cslib.WordRAM.Resizable
