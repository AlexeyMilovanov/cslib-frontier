/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation.GateExec
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-end correctness of the VMW Word-RAM simulation (`BQTISP_RAM ⊆ PrTISP_RAM`)

This module proves end-to-end correctness of the compiled two-branch randomized Word-RAM simulator
`compileVMW` for measurement-oblivious quantum Word-RAM programs over `{H, NOT, CNOT, Toffoli}`
with mid-circuit measurements, resets, and local classical control, establishing the tight
constant-factor inclusions
`BQTISP_RAM .standard enc t s ⊆ FairPrTISP_RAM .standard enc t s ⊆ PrTISP_RAM .standard enc t s`
following [vanMelkebeekWatson2012], [FortnowRogers1999], and [Watrous2003].

## Main results

* `Cslib.Complexity.BQTISP_RAM_subset_FairPrTISP_RAM`: every language in
  `BQTISP_RAM .standard enc t s` is decided by a fair-coin unbounded-error randomized Word-RAM
  program in `FairPrTISP_RAM .standard enc t s` with constant-factor time and space overhead and
  zero ancilla blowup.
* `Cslib.Complexity.BQTISP_RAM_subset_PrTISP_RAM`: immediate corollary
  `BQTISP_RAM .standard enc t s ⊆ PrTISP_RAM .standard enc t s`.

## Implementation notes

* All compiler-level simulation lemmas (`exec_fin0`, `sim_branch0`, `exec_fin1`, `sim_branch1`,
  `exec_setupCode`, `sim_compileVMW`) remain `private` and import the internal `VMWSimulation`
  submodules privately, so this module exports only the two complexity-class inclusion theorems.
* Branch 0 and Branch 1 share the classical step dispatcher `sim_branch_step` and the bundled
  `RandSimSpec` target, reducing duplication across classical control-flow cases.

## References

* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
-/

public section

namespace Cslib.Complexity

open Cslib.WordRAM Cslib.Quantum Cslib.Probability Cslib.Complexity.VMW
open scoped ENNReal

section CompilerCorrectness

variable {r : ℕ}

/-! ### Shared branch-step and final-readout combinators -/

private theorem eval_rand_tmp2_fairCoin {d : Data (r + 12)} (h1 : d.regs (rOne r) = 1) :
    ((fun z : Data (r + 12) × ℕ => decide (z.1.regs (rTmp2 r) = 1)) <$>
      (ProbComp.unifFin (d.regs (rOne r)) >>= fun k => pure (d.set (rTmp2 r) k.val, 1))).eval =
    fairCoin := by
  rw [h1]
  have hmap := eval_unifFin_one_map (fun k => decide (k = 1))
  rw [← bind_pure_comp] at hmap
  simp only [map_bind, map_pure, Data.set_regs, Function.update_self]
  have hid : (fun b : Bool => decide (b.toNat = 1)) = id :=
    funext fun b => by cases b <;> rfl
  rw [hmap, hid, PMF.map_id]

private theorem exec_final_halt {w pc T : ℕ} {p : Program .standard (r + 12)} {W : Finset ℕ}
    {code : Code .standard (r + 12)} {d : Data (r + 12)} {m : ProbComp (Data (r + 12) × ℕ)}
    {target : PMF Bool}
    (hcode : p.Contains pc (code.assemble pc))
    (hhalt : p[pc + code.size]? = some (.halt (rTmp2 r)))
    (hm : ExecRandInW w W code d m)
    (hsteps : ∀ z ∈ m.support, z.2 + 1 ≤ T)
    (hlaw : ((fun z => decide (z.1.regs (rTmp2 r) = 1)) <$> m).eval = target) :
    RandSimSpec w p W T ⟨pc, d⟩ target := by
  have hrun_eq : runRand w p T (.running ⟨pc, d⟩) =
      (fun z => RandCfg.halted (z.1.regs (rTmp2 r)) z.1) <$> m := by
    rw [hm.execRand.runRand_assemble hcode fun z hz => Nat.le_of_succ_le (hsteps z hz),
      ← bind_pure_comp]
    refine OracleComp.bind_congr_on_support fun z hz => ?_
    have hbound := hsteps z hz
    have hrem : T - z.2 = (T - z.2 - 1) + 1 := by omega
    rw [hrem, runRand_succ, stepRand_halt hhalt, pure_bind, runRand_halted]
  refine ⟨fun cfg hcfg => ?_,
    hm.randRunsInWriteSet_assemble hcode fun z hz => ⟨Nat.le_of_succ_le (hsteps z hz), by
      have hbound := hsteps z hz
      have hrem : T - z.2 = (T - z.2 - 1) + 1 := by omega
      rw [hrem]
      exact randInWAndFair_halt hhalt⟩, ?_⟩
  · rw [hrun_eq] at hcfg
    supp_cases hcfg with ⟨z, _, rfl⟩
    exact ⟨_, _, rfl⟩
  · rw [evalRand, hrun_eq, ProbComp.eval_map, PMF.map_comp]
    have hfn : (RandCfg.isAccept ∘ fun z : Data (r + 12) × ℕ =>
        RandCfg.halted (z.1.regs (rTmp2 r)) z.1) = fun z => decide (z.1.regs (rTmp2 r) = 1) := by
      funext z
      dsimp only [Function.comp_apply, RandCfg.isAccept]
      cases z.1.regs (rTmp2 r) with
      | zero => rfl
      | succ k => cases k <;> rfl
    rw [hfn, ← ProbComp.eval_map]
    exact hlaw

private theorem sim_step_liftBranch {w T base stride pc targetPC : ℕ}
    {p : Program .standard (r + 12)} {W : Finset ℕ}
    {d_cl : Data r} {d : Data (r + 12)} {cond : Cond r} {target : PMF Bool}
    (hregs : ∀ i : Fin r, d.regs (regOrig i) = d_cl.regs i)
    (hbr : p[base + stride * pc]? = some (.branch (liftCond12 cond) (base + stride * targetPC)))
    (hjmp : p[base + stride * pc + 1]? = some (.jump (base + stride * (pc + 1))))
    (hT : 2 ≤ T)
    (hnext : ∀ k, T - 2 ≤ k → k ≤ T - 1 →
      RandSimSpec w p W k
        ⟨base + stride * (if cond.Holds d_cl then targetPC else pc + 1), d⟩ target) :
    RandSimSpec w p W T ⟨base + stride * pc, d⟩ target := by
  have hiff : (liftCond12 cond).Holds d ↔ cond.Holds d_cl := by
    cases cond <;> simp [liftCond12, Cond.Holds, hregs]
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have hbranch :
      RandSimSpec w p W k
        ⟨if (liftCond12 cond).Holds d then base + stride * targetPC else base + stride * pc + 1,
          d⟩ target := by
    split_ifs with hc
    · simpa only [hiff.mp hc, ↓reduceIte] using hnext k (by omega) (by omega)
    · exact sim_step_jump hjmp (by omega) (by
        simpa only [mt hiff.mpr hc, ↓reduceIte] using hnext (k - 1) (by omega) (by omega))
  refine ⟨fun cfg hcfg => ?_, randInWAndFair_branch hbr hbranch.inWAndFair, ?_⟩
  · rw [runRand_succ, stepRand_branch hbr, pure_bind] at hcfg
    exact hbranch.halts cfg hcfg
  · rw [evalRand, runRand_succ, stepRand_branch hbr, pure_bind]
    exact hbranch.acceptLaw

private theorem sim_branch_step {w q base stride T : ℕ}
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {Inv : Data r → Data (r + 12) → Prop}
    {s₀ u : State r} {opt : Option ChannelOp} {d : Data (r + 12)} {target : PMF Bool}
    (hstride : stride1 ≤ stride) (hT : stride + 2 ≤ T)
    (hregs : ∀ {dc d'}, Inv dc d' → ∀ i : Fin r, d'.regs (regOrig i) = dc.regs i)
    (hlift : ∀ {o dc dc' d'}, dc.Bounded (w - 2) → o.eval (w - 2) dc = some dc' →
      Probe.writes (o.probes dc) ⊆ W → Inv dc d' →
      ∃ d'' k, ExecRandInW w (vmwWriteSet w q W) (liftClassicalOp o) d' (pure (d'', k)) ∧
        Inv dc' d'')
    (hblk_op : ∀ {pc o}, Q[pc]? = some (.op o) →
      (compileVMW Q).Contains (base + stride * pc)
        (padTo stride ((liftClassicalOp o).assemble (base + stride * pc) ++
          [.jump (base + stride * (pc + 1))])))
    (hblk_jmp : ∀ {pc targetPC}, Q[pc]? = some (.jump targetPC) →
      (compileVMW Q)[base + stride * pc]? = some (.jump (base + stride * targetPC)))
    (hblk_br : ∀ {pc cond targetPC}, Q[pc]? = some (.branch cond targetPC) →
      (compileVMW Q)[base + stride * pc]? =
        some (.branch (liftCond12 cond) (base + stride * targetPC)) ∧
      (compileVMW Q)[base + stride * pc + 1]? = some (.jump (base + stride * (pc + 1))))
    (hb : s₀.data.Bounded (w - 2)) (hinv : Inv s₀.data d)
    (hstep : QuantumStep (w - 2) q Q W s₀ u opt)
    (hnext_none : opt = none → ∀ {d' T'}, Inv u.data d' → T - stride ≤ T' →
      RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T' ⟨base + stride * u.pc, d'⟩ target)
    (hqop : ∀ qo, Q[s₀.pc]? = some (.qop qo) → (qo.resolve s₀.data).WellFormed q →
      opt = some (qo.resolve s₀.data) → u = ⟨s₀.pc + 1, s₀.data⟩ →
      RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨base + stride * s₀.pc, d⟩ target) :
    RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨base + stride * s₀.pc, d⟩ target := by
  cases hstep with
  | @op o d_cl' hget ho hWo =>
    obtain ⟨hcode, hjmp⟩ := contains_padTo_code_jump (hblk_op hget)
    obtain ⟨d', k, hexec, hinv'⟩ := hlift hb ho hWo hinv
    have hk : k + 1 ≤ stride :=
      (Nat.add_le_add_right (hexec.steps_le_size (d', k) rfl) 1).trans
        ((liftClassicalOp_size_le o).trans hstride)
    exact sim_step_pure_jump hcode hjmp hexec (by omega) (hnext_none rfl hinv' (by omega))
  | @jump targetPC hget =>
    exact sim_step_jump (hblk_jmp hget) (by omega)
      (hnext_none rfl hinv (by
        simp only [stride1] at hstride
        omega))
  | @branch cond targetPC hget =>
    obtain ⟨hbr, hjmp⟩ := hblk_br hget
    exact sim_step_liftBranch (hregs hinv) hbr hjmp (by omega) fun k hk _ =>
      hnext_none rfl hinv (by
        simp only [stride1] at hstride
        omega)
  | @qop qo hget hwf => exact hqop qo hget hwf rfl rfl

/-! ### Branch-0 simulation (pair-of-paths trace and readout) -/

private theorem exec_fin0 {w q T : ℕ} (hw : 3 ≤ w) (hq : 0 < q)
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) (hT : 15 ≤ T) :
    RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨b0Final Q.length, d⟩
      (pairReadoutPMF q st) := by
  -- Extract the assembled `final0Code` epilogue and trailing halt.
  have hcont := compileVMW_contains_fin0 Q
  unfold vmwFin0 at hcont
  have hcode : (compileVMW Q).Contains (b0Final Q.length)
      ((final0Code r).assemble (b0Final Q.length)) := hcont.append_left
  have hhalt_at : (compileVMW Q)[b0Final Q.length + (final0Code r).size]? =
      some (.halt (rTmp2 r)) := by
    have h1 := hcont.append_right
    rw [Code.length_assemble] at h1
    exact h1.head
  -- Load qubit `0` into `rTmp0` and `0` into `rTmp1`, preserving `SimInv0`.
  let d1 := d.set (rTmp0 r) (d.mem (2 ^ (w - 1)))
  let d2 := d1.set (rTmp1 r) 0
  have hinv2 : SimInv0 w q d_cl st d2 :=
    (hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) _).set_tmp (t := rTmp1 r) (by simp [rTmp1]) _
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.load (rTmp0 r) (rBase1 r)))
      d (pure (d1, 1)) :=
    .op (by simp [Op.eval, hinv.reg_base1, d1]) (by simp [Op.probes, Probe.writes])
  have hs2 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rTmp1 r) d1
  have hd2_fit1 : Fits w (d2.regs (rOne r)) := by
    rw [hinv2.reg_one]
    exact fits_one (by omega)
  -- Case split on `st`, `x = x'`, and `x 0 = true` to match `pairReadoutPMF q st`.
  have hrun_code : ∃ m, ExecRandInW w (vmwWriteSet w q W) (final0Code r) d m ∧
      ((fun z => decide (z.1.regs (rTmp2 r) = 1)) <$> m).eval = pairReadoutPMF q st := by
    have hcoin_branch : ExecRandInW w (vmwWriteSet w q W) (.rand (rTmp2 r) (rOne r)) d2 _ :=
      .rand hd2_fit1 hinv2.reg_one
    have hcoin_eval := eval_rand_tmp2_fairCoin hinv2.reg_one
    have hattach {c_br : Code .standard (r + 12)} {mbr : ProbComp (Data (r + 12) × ℕ)}
        (hbr : ExecRandInW w (vmwWriteSet w q W) c_br d2 mbr) :
        ExecRandInW w (vmwWriteSet w q W)
          (seqCodes r [.op (.load (rTmp0 r) (rBase1 r)), .op (.const (rTmp1 r) 0), c_br]) d
          ((fun z => (z.1, 2 + z.2)) <$> mbr) := by
      have h := hs1.seq_pure (hs2.seq_pure hbr)
      simp only [Functor.map_map] at h
      have hfn : (fun z : Data (r + 12) × ℕ => (z.1, 1 + (1 + z.2))) = fun z => (z.1, 2 + z.2) :=
        funext fun z => by
          simp only [Prod.mk.injEq, true_and]
          omega
      simpa only [seqCodes, hfn] using h
    cases st with
    | dead =>
      have hal : ¬(Cond.eq (rAlive r) (rOne r)).Holds d2 := by
        simp [Cond.Holds, hinv2.pair_match, hinv2.reg_one]
      exact ⟨_, hattach (ExecRandInW.branch_neg hal hcoin_branch),
        by simpa only [Functor.map_map, pairReadoutPMF] using hcoin_eval⟩
    | alive x x' σ =>
      have hm := hinv.pair_match
      have hm2 := hinv2.pair_match
      have hal : (Cond.eq (rAlive r) (rOne r)).Holds d2 := by
        simp [Cond.Holds, hm2.reg_alive, hinv2.reg_one]
      have hd2_t0 : d2.regs (rTmp0 r) = (x ⟨0, hq⟩).toNat := by
        have hmem0 := hm.mem_x ⟨0, hq⟩ (Nat.two_pow_pos _)
        simp only [Nat.add_zero] at hmem0
        simp only [d2, set_regs_ne (rTmp0 r) (rTmp1 r), d1, Data.set_regs, Function.update_self,
          hmem0]
      by_cases hxx : x = x'
      · have hdiff0 : (Cond.eq (rDiff r) (rTmp1 r)).Holds d2 := by
          simp [Cond.Holds, hm2.reg_diff, hxx, d2, Data.set_regs]
        by_cases hx0 : x ⟨0, hq⟩ = true
        · have ht01 : (Cond.eq (rTmp0 r) (rOne r)).Holds d2 := by
            simp [Cond.Holds, hd2_t0, hx0, hinv2.reg_one]
          have hxor : ExecRandInW w (vmwWriteSet w q W)
              (.op (.bin .xor (rTmp2 r) (rSign r) (rOne r))) d2
              (pure (d2.set (rTmp2 r) (!σ).toNat, 1)) :=
            exec_bin
              (by
                simp only [BinOp.eval, hm2.reg_sign, hinv2.reg_one]
                cases σ <;> decide)
              ((fits_one (by omega)).of_le (Bool.toNat_le _))
          refine ⟨_, hattach (ExecRandInW.branch_pos hal (ExecRandInW.branch_pos hdiff0
            (ExecRandInW.branch_pos ht01 hxor))), ?_⟩
          rw [pairReadoutPMF, ite_eq_left ⟨hxx, hq, hx0⟩]
          simp only [map_pure, ProbComp.eval_pure, Data.set_regs, Function.update_self]
          cases σ <;> rfl
        · have ht01 : ¬(Cond.eq (rTmp0 r) (rOne r)).Holds d2 := by
            simp [Cond.Holds, hd2_t0, Bool.eq_false_iff.mpr hx0, hinv2.reg_one]
          refine ⟨_, hattach (ExecRandInW.branch_pos hal (ExecRandInW.branch_pos hdiff0
            (ExecRandInW.branch_neg ht01 hcoin_branch))), ?_⟩
          rw [pairReadoutPMF, ite_eq_right fun ⟨_, _, h⟩ => hx0 h]
          simpa only [Functor.map_map] using hcoin_eval
      · have hdiff0 : ¬(Cond.eq (rDiff r) (rTmp1 r)).Holds d2 := by
          simp only [Cond.Holds, hm2.reg_diff, d2, Data.set_regs, Function.update_self]
          obtain ⟨j, hj⟩ : ∃ j : Fin q, x j ≠ x' j :=
            Classical.not_forall.mp fun hall => hxx (funext hall)
          exact Nat.ne_of_gt
            (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
        refine ⟨_, hattach (ExecRandInW.branch_pos hal
          (ExecRandInW.branch_neg hdiff0 hcoin_branch)), ?_⟩
        rw [pairReadoutPMF, ite_eq_right fun h => hxx h.1]
        simpa only [Functor.map_map] using hcoin_eval
  obtain ⟨m, hm, hlaw⟩ := hrun_code
  refine exec_final_halt hcode hhalt_at hm (fun z hz => ?_) hlaw
  have hsz := hm.steps_le_size z hz
  rw [final0Code_size] at hsz
  omega

private theorem sim_branch0 {w q m : ℕ} (hw : 3 ≤ w) (hq : 0 < q)
    {Q : QuantumProgram .standard r} {W : Finset ℕ} :
    ∀ {s₀ t_end : State r} {ops : List ChannelOp} {st : PairState q} {d : Data (r + 12)} {T : ℕ},
      QuantumRunsInSpace (w - 2) q Q W s₀ t_end ops m →
      Q[t_end.pc]? = some .halt →
      s₀.data.Bounded (w - 2) →
      SimInv0 w q s₀.data st d →
      stride0 * m + 16 ≤ T →
      RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨b0Start + stride0 * s₀.pc, d⟩
        ((pairRunPMF q ops (PMF.pure st)).bind (pairReadoutPMF q)) := by
  induction m with
  | zero =>
    intro s₀ t_end ops st d T hrun hhalt _ hinv hT
    cases hrun
    have hjmp : (compileVMW Q)[b0Start + stride0 * s₀.pc]? = some (.jump (b0Final Q.length)) :=
      (compileVMW_contains_block0 Q hhalt).head
    exact sim_step_jump hjmp (by omega) (by
      simpa only [pairRunPMF_nil, PMF.pure_bind] using
        exec_fin0 hw hq (Q := Q) (W := W) hinv (T := T - 1) (by omega))
  | succ m ih =>
    intro s₀ t_end ops st d T hrun hhalt hb hinv hT
    obtain ⟨u, opt, ops', hstep, hrest, rfl⟩ := quantumRunsInSpace_head_elim hrun
    have hbu : u.data.Bounded (w - 2) := hstep.bounded hb
    -- Handle classical steps via `sim_branch_step`; handle `.qop` via `exec_qopBranch0Code`.
    have hT_step : stride0 + 2 ≤ T := by
      simp only [stride0] at hT ⊢
      omega
    refine sim_branch_step (base := b0Start) (stride := stride0)
      (Inv := fun dc d' => SimInv0 w q dc st d')
      (by simp [stride0, stride1]) hT_step
      (fun h => h.regs_orig) (fun hb' ho' hW' hinv' =>
        exec_liftClassicalOp_0 (by omega) hb' ho'
          (hW'.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hinv')
      (fun hget => by simpa only [compileBlock0] using compileVMW_contains_block0 Q hget)
      (fun hget => (compileVMW_contains_block0 Q hget).head)
      (fun hget => ⟨(compileVMW_contains_block0 Q hget).head,
        (compileVMW_contains_block0 Q hget).cons_tail.head⟩)
      hb hinv hstep
      (fun hopt {_ _} hinv' hT' => by
        subst hopt
        simpa only [Option.toList_none, List.nil_append] using
          ih hrest hhalt hbu hinv' (by
            simp only [stride0] at hT hT' ⊢
            omega))
      (fun qo hget hwf hopt hu => by
        subst hopt
        subst hu
        have hblk := compileVMW_contains_block0 Q hget
        unfold compileBlock0 at hblk
        obtain ⟨hcode, hjmp⟩ := contains_padTo_code_jump hblk
        obtain ⟨mStep, hqstep⟩ := exec_qopBranch0Code (by omega) (W := W) hb hinv qo hwf
        have hsz : ∀ z ∈ mStep.support, z.2 + 1 ≤ stride0 := fun z hz =>
          Nat.le_trans (Nat.add_le_add_right (hqstep.exec.steps_le_size z hz) 1)
            (qopBranch0Code_size_le qo)
        have hrun_eq := hqstep.exec.runRand_jump (T := T) hcode hjmp fun z hz =>
          (hsz z hz).trans (by omega)
        -- Apply the induction hypothesis to every post-gate simulator state in `mStep.support`.
        have hcont : ∀ z ∈ mStep.support,
            RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) (T - (z.2 + 1))
              ⟨b0Start + stride0 * (s₀.pc + 1), z.1⟩
              ((pairRunPMF q ops' (PMF.pure (extractPairState w q z.1))).bind
                (pairReadoutPMF q)) := by
          intro z hz
          obtain ⟨st', hinv'⟩ := hqstep.support_inv z hz
          have hbound := hsz z hz
          have h1 := ih hrest hhalt hbu hinv' (T := T - (z.2 + 1)) (by
            simp only [stride0] at hT hbound ⊢
            omega)
          rwa [extractPairState_of_simInv0 hinv']
        refine ⟨fun cfg hcfg => ?_,
          hqstep.exec.randRunsInWriteSet_jump hcode hjmp fun z hz =>
            ⟨(hsz z hz).trans (by omega), (hcont z hz).inWAndFair⟩,
          ?_⟩
        · rw [hrun_eq] at hcfg
          obtain ⟨z, hz, hrc⟩ := OracleComp.mem_supportWith_bind_iff.mp hcfg
          exact (hcont z hz).halts cfg hrc
        · -- Compose `pairStepPMF` with the inductive tail via `pairRunPMF_bind`.
          rw [evalRand, hrun_eq, ProbComp.eval_bind, PMF.map_bind]
          have heq_bind :
              mStep.eval.bind (fun z =>
                (runRand w (compileVMW Q) (T - (z.2 + 1))
                  (.running ⟨b0Start + stride0 * (s₀.pc + 1), z.1⟩)).eval.map RandCfg.isAccept) =
              mStep.eval.bind (fun z =>
                (pairRunPMF q ops' (PMF.pure (extractPairState w q z.1))).bind
                  (pairReadoutPMF q)) :=
            Probability.PMF.bind_congr_on_support _ _ _ fun z hz =>
              (hcont z (ProbComp.support_eval mStep ▸ hz)).acceptLaw
          rw [heq_bind]
          have hstep_bind :
              mStep.eval.bind (fun z =>
                (pairRunPMF q ops' (PMF.pure (extractPairState w q z.1))).bind
                  (pairReadoutPMF q)) =
              (((fun z => extractPairState w q z.1) <$> mStep).eval).bind (fun st' =>
                (pairRunPMF q ops' (PMF.pure st')).bind (pairReadoutPMF q)) := by
            rw [ProbComp.eval_map, PMF.bind_map]
            rfl
          rw [hstep_bind, hqstep.law]
          simp only [Option.toList_some, List.singleton_append, pairRunPMF_cons, PMF.pure_bind]
          rw [← PMF.bind_bind, pairRunPMF_bind])

/-! ### Branch-1 simulation (threshold-shift replay and readout) -/

private theorem exec_fin1 {w q T : ℕ} (hw : 3 ≤ w)
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) (hT : 11 ≤ T) :
    RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨b1Final Q.length, d⟩
      (if alive then shiftBranchPMF 0 else fairCoin) := by
  have hcont := compileVMW_contains_fin1 Q
  unfold vmwFin1 at hcont
  have hcode := hcont.append_left
  have hhalt_at : (compileVMW Q)[b1Final Q.length + (final1Code r).size]? =
      some (.halt (rTmp2 r)) := by
    have h1 := hcont.append_right
    rw [Code.length_assemble] at h1
    exact h1.head
  let d1 := d.set (rTmp1 r) 0
  have hinv1 : SimInv1 w d_cl alive d1 := hinv.set_tmp (t := rTmp1 r) (by simp [rTmp1]) 0
  have hs1 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rTmp1 r) d
  have hd1_fit1 : Fits w (d1.regs (rOne r)) := by
    rw [hinv1.reg_one]
    exact fits_one (by omega)
  -- Case split on `alive`: dead emits a fair coin, alive samples `shiftBranchPMF 0`.
  have hrun_code : ∃ m, ExecRandInW w (vmwWriteSet w q W) (final1Code r) d m ∧
      ((fun z => decide (z.1.regs (rTmp2 r) = 1)) <$> m).eval =
        if alive then shiftBranchPMF 0 else fairCoin := by
    cases alive with
    | false =>
      have hal : ¬(Cond.eq (rAlive r) (rOne r)).Holds d1 := by
        simp [Cond.Holds, hinv1.reg_alive, hinv1.reg_one]
      have hbr := ExecRandInW.branch_neg (pos := seqCodes r
          [ .rand (rTmp0 r) (rOne r),
            .branch (.eq (rTmp0 r) (rTmp1 r)) (.op (.const (rTmp2 r) 0))
              (.rand (rTmp2 r) (rOne r)) ]) hal
        (.rand (W := vmwWriteSet w q W) (dst := rTmp2 r) (src := rOne r) hd1_fit1 hinv1.reg_one)
      exact ⟨_, by simpa only [final1Code, seqCodes] using hs1.seq_pure hbr,
        by simpa only [Functor.map_map, Bool.false_eq_true, ↓reduceIte] using
          eval_rand_tmp2_fairCoin hinv1.reg_one⟩
    | true =>
      have hal : (Cond.eq (rAlive r) (rOne r)).Holds d1 := by
        simp [Cond.Holds, hinv1.reg_alive, hinv1.reg_one]
      let m2 (d2 : Data (r + 12)) : ProbComp (Data (r + 12) × ℕ) :=
        if d2.regs (rTmp0 r) = 0 then pure (d2.set (rTmp2 r) 0, 2)
        else ProbComp.unifFin 1 >>= fun k => pure (d2.set (rTmp2 r) k.val, 3)
      have hinner := ExecRandInW.seq (.rand (W := vmwWriteSet w q W) (dst := rTmp0 r)
          (src := rOne r) hd1_fit1 hinv1.reg_one) (m₂ := m2) fun z hz => by
        supp_cases hz with ⟨k, rfl⟩
        have h1' := (hinv1.set_tmp (t := rTmp0 r) (by simp [rTmp0]) k.val).reg_one
        have ht1' : (d1.set (rTmp0 r) k.val).regs (rTmp1 r) = 0 := by
          simp only [set_regs_ne (rTmp1 r) (rTmp0 r), d1, Data.set_regs, Function.update_self]
        by_cases hk0 : k.val = 0
        · have hcond : (Cond.eq (rTmp0 r) (rTmp1 r)).Holds (d1.set (rTmp0 r) k.val) := by
            rw [Cond.holds_eq, ht1']
            simp [Data.set_regs, hk0]
          simpa only [m2, Data.set_regs, Function.update_self, hk0, ↓reduceIte, map_pure] using
            ExecRandInW.branch_pos (neg := .rand (rTmp2 r) (rOne r)) hcond
              (exec_const_zero (rTmp2 r) (d1.set (rTmp0 r) k.val))
        · have hcond : ¬(Cond.eq (rTmp0 r) (rTmp1 r)).Holds (d1.set (rTmp0 r) k.val) := by
            simp [Cond.Holds, ht1', hk0]
          have hr2 := ExecRandInW.branch_neg (pos := .op (.const (rTmp2 r) 0)) hcond
            (.rand (W := vmwWriteSet w q W) (dst := rTmp2 r) (src := rOne r)
              (h1'.symm ▸ fits_one (w := w) (by omega)) h1')
          rw [h1'] at hr2
          simpa only [m2, Data.set_regs, Function.update_self, hk0, ↓reduceIte, map_bind,
            map_pure] using hr2
      refine ⟨_, by simpa only [final1Code, seqCodes] using
          hs1.seq_pure (ExecRandInW.branch_pos (neg := .rand (rTmp2 r) (rOne r)) hal hinner), ?_⟩
      have h0 : ProbComp.eval (m2 (d1.set (rTmp0 r) 0) >>= fun x =>
          pure (decide (x.1.regs (rTmp2 r) = 1))) = PMF.pure false := by
        simp [m2, Data.set, ProbComp.eval_pure]
      have h1 : ProbComp.eval (m2 (d1.set (rTmp0 r) 1) >>= fun x =>
          pure (decide (x.1.regs (rTmp2 r) = 1))) = fairCoin := by
        have h1' := (hinv1.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 1).reg_one
        have h := eval_rand_tmp2_fairCoin h1'
        rw [h1', ← bind_pure_comp] at h
        simpa only [m2, Data.set_regs, Function.update_self, one_ne_zero, ↓reduceIte,
          bind_assoc, pure_bind] using h
      simp only [↓reduceIte, shiftBranchPMF, map_bind, map_pure, bind_assoc, pure_bind]
      rw [hinv1.reg_one, ProbComp.eval_bind]
      exact unifFin_one_bind_pmf _ _ (by simpa using h0) (by simpa using h1)
  obtain ⟨m, hm, hlaw⟩ := hrun_code
  refine exec_final_halt hcode hhalt_at hm (fun z hz => ?_) hlaw
  have hsz := hm.steps_le_size z hz
  rw [final1Code_size] at hsz
  omega

private theorem sim_branch1_branching {w q T : ℕ} (hw : 3 ≤ w)
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {s₀ : State r} {ops' : List ChannelOp} {d : Data (r + 12)}
    (hinv : SimInv1 w s₀.data true d) (hT : stride1 + 2 ≤ T)
    (hcode : (compileVMW Q).Contains (b1Start Q.length + stride1 * s₀.pc)
      ((branch1FlipCode r).assemble (b1Start Q.length + stride1 * s₀.pc)))
    (hjmp : (compileVMW Q)[b1Start Q.length + stride1 * s₀.pc + (branch1FlipCode r).size]? =
      some (.jump (b1Start Q.length + stride1 * (s₀.pc + 1))))
    (hnext : ∀ (alive' : Bool) {d' T'}, SimInv1 w s₀.data alive' d' → T - stride1 ≤ T' →
      RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T'
        ⟨b1Start Q.length + stride1 * (s₀.pc + 1), d'⟩
        (if alive' then shiftBranchPMF (ChannelOp.branchCount ops') else fairCoin)) :
    RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨b1Start Q.length + stride1 * s₀.pc, d⟩
      (shiftBranchPMF (ChannelOp.branchCount ops' + 1)) := by
  have hal : (Cond.eq (rAlive r) (rOne r)).Holds d := by
    simp [Cond.Holds, hinv.reg_alive, hinv.reg_one]
  have hexec := ExecRandInW.branch_pos (neg := noopCode r) hal
    (exec_coinKill (w := w) (by omega) (W := vmwWriteSet w q W) hinv.reg_one)
  let nextPair (k : ℕ) : Data (r + 12) × ℕ :=
    if k = 1 then ((d.set (rTmp0 r) k).set (rAlive r) 0, 3) else (d.set (rTmp0 r) k, 4)
  have hsz : ∀ z ∈ ((fun z => (z.1, z.2 + 1)) <$>
      (ProbComp.unifFin 1 >>= fun k => pure (nextPair k.val))).support,
      z.2 + 1 ≤ stride1 :=
    fun z hz => Nat.le_trans (Nat.add_le_add_right (hexec.steps_le_size z hz) 1)
      branch1FlipCode_size_le
  have hrun_eq := hexec.runRand_jump (T := T) hcode hjmp fun z hz =>
    (hsz z hz).trans (by omega)
  have hinv_k : ∀ k : Fin 2, SimInv1 w s₀.data (decide (k.val = 0)) (nextPair k.val).1 := by
    rintro ⟨_ | _ | k, hk⟩
    · simpa only [nextPair, zero_ne_one, ↓reduceIte, decide_true] using
        hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 0
    · simpa only [nextPair, Nat.zero_add, ↓reduceIte, one_ne_zero, decide_false] using
        (hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 1).set_dead
    · omega
  have hcont (k : Fin 2) :=
    hnext (decide (k.val = 0)) (hinv_k k) (T' := T - ((nextPair k.val).2 + 1 + 1))
      (by
        rcases k with ⟨_ | _ | k, hk⟩ <;>
          simp only [nextPair, stride1, zero_ne_one, ↓reduceIte] at hT ⊢ <;> omega)
  refine ⟨fun cfg hcfg => ?_,
    hexec.randRunsInWriteSet_jump hcode hjmp fun z hz => by
      simp only [map_bind, map_pure] at hz
      supp_cases hz with ⟨k, rfl⟩
      refine ⟨?_, (hcont k).inWAndFair⟩
      rcases k with ⟨_ | _ | k, hk⟩ <;>
        simp only [stride1, zero_ne_one, ↓reduceIte] at hT ⊢ <;> omega, ?_⟩
  · rw [hrun_eq] at hcfg
    simp only [map_bind, map_pure, bind_assoc, pure_bind] at hcfg
    obtain ⟨k, _, hrc⟩ := OracleComp.mem_supportWith_bind_iff.mp hcfg
    exact (hcont k).halts cfg hrc
  · rw [evalRand, hrun_eq]
    simp only [map_bind, map_pure, bind_assoc, pure_bind]
    rw [ProbComp.eval_bind, PMF.map_bind]
    simp only [shiftBranchPMF]
    have h0 : ((runRand w (compileVMW Q) (T - ((nextPair 0).2 + 1 + 1))
        (.running ⟨b1Start Q.length + stride1 * (s₀.pc + 1), (nextPair 0).1⟩)).eval).map
          RandCfg.isAccept = shiftBranchPMF (ChannelOp.branchCount ops') := by
      simpa only [evalRand, Fin.val_zero, decide_true, ↓reduceIte] using (hcont 0).acceptLaw
    have h1 : ((runRand w (compileVMW Q) (T - ((nextPair 1).2 + 1 + 1))
        (.running ⟨b1Start Q.length + stride1 * (s₀.pc + 1), (nextPair 1).1⟩)).eval).map
          RandCfg.isAccept = fairCoin := by
      simpa only [evalRand, Fin.val_one, one_ne_zero, decide_false, Bool.false_eq_true,
        ↓reduceIte] using (hcont 1).acceptLaw
    exact unifFin_one_bind_pmf _ _
      (by simpa only [nextPair, Fin.val_zero, zero_ne_one, Bool.false_eq_true, ↓reduceIte] using h0)
      (by simpa only [nextPair, Fin.val_one, ↓reduceIte] using h1)

private theorem sim_branch1 {w q m : ℕ} (hw : 3 ≤ w)
    {Q : QuantumProgram .standard r} {W : Finset ℕ} :
    ∀ {s₀ t_end : State r} {ops : List ChannelOp} {alive : Bool} {d : Data (r + 12)} {T : ℕ},
      QuantumRunsInSpace (w - 2) q Q W s₀ t_end ops m →
      Q[t_end.pc]? = some .halt →
      s₀.data.Bounded (w - 2) →
      SimInv1 w s₀.data alive d →
      stride1 * m + 12 ≤ T →
      RandSimSpec w (compileVMW Q) (vmwWriteSet w q W) T ⟨b1Start Q.length + stride1 * s₀.pc, d⟩
        (if alive then shiftBranchPMF (ChannelOp.branchCount ops) else fairCoin) := by
  induction m with
  | zero =>
    intro s₀ t_end ops alive d T hrun hhalt _ hinv hT
    cases hrun
    have hjmp : (compileVMW Q)[b1Start Q.length + stride1 * s₀.pc]? =
        some (.jump (b1Final Q.length)) := (compileVMW_contains_block1 Q hhalt).head
    exact sim_step_jump hjmp (by omega) (by
      simpa only [ChannelOp.branchCount] using
        exec_fin1 hw (q := q) (Q := Q) (W := W) hinv (T := T - 1) (by omega))
  | succ m ih =>
    intro s₀ t_end ops alive d T hrun hhalt hb hinv hT
    obtain ⟨u, opt, ops', hstep, hrest, rfl⟩ := quantumRunsInSpace_head_elim hrun
    have hbu : u.data.Bounded (w - 2) := hstep.bounded hb
    have hT_step : stride1 + 2 ≤ T := by
      simp only [stride1] at hT ⊢
      omega
    have hblk1 := fun {pc} {i} (h : Q[pc]? = some i) => compileVMW_contains_block1 Q h
    refine sim_branch_step (base := b1Start Q.length) (stride := stride1)
      (Inv := fun dc d' => SimInv1 w dc alive d') le_rfl hT_step (fun h => h.regs_orig)
      (fun hb' ho' hW' hinv' =>
        exec_liftClassicalOp_1 (by omega) hb' ho'
          (hW'.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hinv')
      (fun hget => by simpa only [compileBlock1] using hblk1 hget)
      (fun hget => (hblk1 hget).head)
      (fun hget => ⟨(hblk1 hget).head, (hblk1 hget).cons_tail.head⟩)
      hb hinv hstep
      (fun hopt {_ _} hinv' hT' => by
        subst hopt
        simpa only [Option.toList_none, List.nil_append] using
          ih hrest hhalt hbu hinv' (by
            simp only [stride1] at hT hT' ⊢
            omega))
      (fun qo hget _ hopt hu => by
        subst hopt
        subst hu
        have hblk := hblk1 hget
        have hcase :
            (compileBlock1 (b1Start Q.length) (b1Final Q.length) s₀.pc (.qop qo) =
              padTo stride1 ((branch1FlipCode r).assemble (b1Start Q.length + stride1 * s₀.pc) ++
                [.jump (b1Start Q.length + stride1 * (s₀.pc + 1))]) ∧
             ChannelOp.branchCount ((qo.resolve s₀.data) :: ops') =
               ChannelOp.branchCount ops' + 1) ∨
            (compileBlock1 (b1Start Q.length) (b1Final Q.length) s₀.pc (.qop qo) =
              padTo stride1 [.jump (b1Start Q.length + stride1 * (s₀.pc + 1))] ∧
             ChannelOp.branchCount ((qo.resolve s₀.data) :: ops') =
               ChannelOp.branchCount ops') := by
          cases qo <;> simp [compileBlock1, QuantumRegOp.resolve, ChannelOp.branchCount]
        simp only [Option.toList_some, List.singleton_append]
        rcases hcase with ⟨hblk_eq, hbc⟩ | ⟨hblk_eq, hbc⟩
        · -- Branching quantum operation: flip a coin if alive, otherwise no-op.
          rw [hblk_eq] at hblk
          obtain ⟨hcode, hjmp⟩ := contains_padTo_code_jump hblk
          cases alive with
          | false =>
            have hal : ¬(Cond.eq (rAlive r) (rOne r)).Holds d := by
              simp [Cond.Holds, hinv.reg_alive, hinv.reg_one]
            have hexec : ExecRandInW w (vmwWriteSet w q W) (branch1FlipCode r) d (pure (d, 3)) := by
              simpa only [branch1FlipCode, map_pure] using ExecRandInW.branch_neg hal (exec_noop d)
            exact sim_step_pure_jump hcode hjmp hexec (by omega) (by
              simpa only [Bool.false_eq_true, ↓reduceIte] using
                ih hrest hhalt hbu hinv (T := T - 4) (by
                  simp only [stride1] at hT ⊢
                  omega))
          | true =>
            simpa only [↓reduceIte, hbc] using
              sim_branch1_branching hw hinv hT_step hcode hjmp fun alive' {_ _} hinv' hT' =>
                ih hrest hhalt hbu hinv' (by
                  simp only [stride1] at hT hT' ⊢
                  omega)
        · -- Non-branching quantum operation: skip directly to the next instruction block.
          rw [hblk_eq] at hblk
          exact sim_step_jump hblk.head (by omega) (by
            simpa only [hbc] using
              ih hrest hhalt hbu hinv (T := T - 1) (by
                simp only [stride1] at hT ⊢
                omega)))

/-! ### Prologue setup and full two-branch simulation -/

private theorem exec_setupCode {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ} {input : List ℕ}
    (hfit : InputFits (w - 2) input) :
    ∃ d10 : Data (r + 12),
      ExecRandInW w (vmwWriteSet w q W) (setupCode r) (Data.init input)
        (ProbComp.unifFin 1 >>= fun k => pure (d10.set (rTmp0 r) k.val, 11)) ∧
      SimInv0 w q (Data.init input) (.alive (inputState q []) (inputState q []) false) d10 ∧
      SimInv1 w (Data.init input) true d10 := by
  -- Step through the 10 deterministic setup instructions initializing the simulator bank.
  let d0 : Data (r + 12) := Data.init input
  let d1 := d0.set (rOne r) 1
  let d2 := d1.set (rTmp0 r) w
  let d3 := d2.set (rTmp1 r) (w - 1)
  let d4 := d3.set (rBase1 r) (2 ^ (w - 1))
  let d5 := d4.set (rTmp1 r) (w - 2)
  let d6 := d5.set (rTmp2 r) (2 ^ (w - 2))
  let d7 := d6.set (rBase2 r) (2 ^ (w - 1) + 2 ^ (w - 2))
  let d8 := d7.set (rSign r) 0
  let d9 := d8.set (rAlive r) 1
  let d10 := d9.set (rDiff r) 0
  have hd10_one : d10.regs (rOne r) = 1 := by
    simp only [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, set_regs_ne (rOne r) (rDiff r),
      set_regs_ne (rOne r) (rAlive r), set_regs_ne (rOne r) (rSign r),
      set_regs_ne (rOne r) (rBase2 r), set_regs_ne (rOne r) (rTmp2 r),
      set_regs_ne (rOne r) (rTmp1 r), set_regs_ne (rOne r) (rBase1 r),
      set_regs_ne (rOne r) (rTmp0 r), Data.set_regs, Function.update_self]
  have h1 : ExecRandInW w (vmwWriteSet w q W) (.op (.const (rOne r) 1)) d0 (pure (d1, 1)) :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_one (w := w) (by omega)), d1])
      (by simp [Op.probes, Probe.writes])
  have h2 : ExecRandInW w (vmwWriteSet w q W) (.op (.width (rTmp0 r))) d1 (pure (d2, 1)) :=
    .op (Op.eval_alu_eq_some.mpr ⟨w, rfl, Nat.lt_two_pow_self, rfl⟩)
      (by simp [Op.width, Op.probes, Probe.writes])
  have h3 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .sub (rTmp1 r) (rTmp0 r) (rOne r))) d2 (pure (d3, 1)) :=
    exec_bin (by simp [d2, set_regs_ne (rOne r) (rTmp0 r), d1, Data.set_regs])
      (Fits.of_le Nat.lt_two_pow_self (by omega))
  have h4 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .shiftLeft (rBase1 r) (rOne r) (rTmp1 r))) d3 (pure (d4, 1)) :=
    exec_bin (by simp [d3, d2, set_regs_ne (rOne r) (rTmp1 r), set_regs_ne (rOne r) (rTmp0 r),
      d1, Data.set_regs, Nat.shiftLeft_eq]) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h5 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .sub (rTmp1 r) (rTmp1 r) (rOne r))) d4 (pure (d5, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d4, d3, d2, set_regs_ne (rTmp1 r) (rBase1 r),
        set_regs_ne (rOne r) (rBase1 r), set_regs_ne (rOne r) (rTmp1 r),
        set_regs_ne (rOne r) (rTmp0 r), d1, Data.set_regs, Function.update_self]
      omega) (Fits.of_le Nat.lt_two_pow_self (by omega))
  have h6 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .shiftLeft (rTmp2 r) (rOne r) (rTmp1 r))) d5 (pure (d6, 1)) :=
    exec_bin (by simp [d5, d4, d3, d2, set_regs_ne (rOne r) (rTmp1 r),
      set_regs_ne (rOne r) (rBase1 r), set_regs_ne (rOne r) (rTmp0 r),
      d1, Data.set_regs, Nat.shiftLeft_eq]) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h7 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .add (rBase2 r) (rBase1 r) (rTmp2 r))) d6 (pure (d7, 1)) :=
    exec_bin (by simp [d6, d5, set_regs_ne (rBase1 r) (rTmp2 r),
      set_regs_ne (rBase1 r) (rTmp1 r), d4, Data.set_regs]) (two_pow_sub_two_add_lt (by omega))
  have h8 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rSign r) d7
  have h9 : ExecRandInW w (vmwWriteSet w q W) (.op (.const (rAlive r) 1)) d8 (pure (d9, 1)) :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_one (w := w) (by omega)), d9])
      (by simp [Op.probes, Probe.writes])
  have h10 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rDiff r) d9
  have h11 : ExecRandInW w (vmwWriteSet w q W) (.rand (rTmp0 r) (rOne r)) d10
      (ProbComp.unifFin 1 >>= fun k => pure (d10.set (rTmp0 r) k.val, 1)) := by
    have hr := ExecRandInW.rand (W := vmwWriteSet w q W) (dst := rTmp0 r) (src := rOne r)
      (hd10_one.symm ▸ fits_one (w := w) (by omega)) hd10_one
    rwa [hd10_one] at hr
  -- Verify that high memory is initially all-zero and establish both `SimInv0` and `SimInv1`.
  have hpow : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hmem_zero : ∀ a ≥ 2 ^ (w - 1), d0.mem a = 0 := fun a ha => by
    have hlen : input.length < 2 ^ (w - 2) := hfit.1
    cases a with
    | zero => exact absurd (Nat.two_pow_pos (w - 1)) (by omega)
    | succ j =>
      change input.getD j 0 = 0
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show input.length ≤ j by omega)]
  have hinv0 : SimInv0 w q (Data.init input)
      (.alive (inputState q []) (inputState q []) false) d10 :=
    ⟨fun i => by
        simp only [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0,
          set_regs_ne (regOrig i) (rDiff r), set_regs_ne (regOrig i) (rAlive r),
          set_regs_ne (regOrig i) (rSign r), set_regs_ne (regOrig i) (rBase2 r),
          set_regs_ne (regOrig i) (rTmp2 r), set_regs_ne (regOrig i) (rTmp1 r),
          set_regs_ne (regOrig i) (rBase1 r), set_regs_ne (regOrig i) (rTmp0 r),
          set_regs_ne (regOrig i) (rOne r), Data.init],
      fun _ _ => rfl, hd10_one,
      by simp only [d10, d9, d8, d7, d6, d5, d4, set_regs_ne (rBase1 r) (rDiff r),
          set_regs_ne (rBase1 r) (rAlive r), set_regs_ne (rBase1 r) (rSign r),
          set_regs_ne (rBase1 r) (rBase2 r), set_regs_ne (rBase1 r) (rTmp2 r),
          set_regs_ne (rBase1 r) (rTmp1 r), Data.set_regs, Function.update_self],
      by simp only [d10, d9, d8, d7, set_regs_ne (rBase2 r) (rDiff r),
          set_regs_ne (rBase2 r) (rAlive r), set_regs_ne (rBase2 r) (rSign r), Data.set_regs,
          Function.update_self],
      ⟨by simp only [d10, d9, set_regs_ne (rAlive r) (rDiff r), Data.set_regs,
            Function.update_self],
       by simp only [d10, d9, d8, set_regs_ne (rSign r) (rDiff r),
           set_regs_ne (rSign r) (rAlive r), Data.set_regs, Function.update_self, Bool.toNat_false],
       fun j _ => by
         simpa only [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, Data.set_mem,
           inputState, List.getD_nil, Bool.toNat_false] using
           hmem_zero (2 ^ (w - 1) + j.val) (by omega),
       fun j _ => by
         simpa only [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, Data.set_mem,
           inputState, List.getD_nil, Bool.toNat_false] using
           hmem_zero (2 ^ (w - 1) + 2 ^ (w - 2) + j.val) (by omega),
       fun _ _ => by simp only [inputState, List.getD_nil],
       fun _ _ => by simp only [inputState, List.getD_nil],
       by simp only [d10, Data.set_regs, Function.update_self, ne_eq, not_true_eq_false,
           Finset.filter_false, Finset.card_empty]⟩⟩
  exact ⟨d10, by simpa only [setupCode, seqCodes, Functor.map_map, map_bind, map_pure] using
      h1.seq_pure (h2.seq_pure (h3.seq_pure (h4.seq_pure (h5.seq_pure
        (h6.seq_pure (h7.seq_pure (h8.seq_pure (h9.seq_pure (h10.seq_pure h11))))))))),
    hinv0, ⟨hinv0.regs_orig, hinv0.mem_low, hinv0.reg_one, hinv0.pair_match.reg_alive⟩⟩

private theorem sim_compileVMW {w q n T : ℕ} (hw : 3 ≤ w) (hq : 0 < q)
    {Q : QuantumProgram .standard r} {W : Finset ℕ} {input : List ℕ} {ops : List ChannelOp}
    (hfit : InputFits (w - 2) input)
    (hex : QuantumExecInSpace (w - 2) q Q W (.init input) ops n)
    (hT : stride0 * n + 32 ≤ T) :
    RandHaltsWithin w (compileVMW Q) (.init input) T ∧
    RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T (.running (.init input)) ∧
    randAcceptProb w (compileVMW Q) T input = ((vmwAcceptPMF q ops) true).toReal := by
  obtain ⟨t_end, m, hrun, hhalt, rfl⟩ := hex
  -- Locate the setup code and branch-dispatch instructions at PC `0`, `11`, and `12`.
  have hcont := compileVMW_contains_setup Q
  unfold vmwSetup at hcont
  have hcode : (compileVMW Q).Contains 0 ((setupCode r).assemble 0) := hcont.append_left
  have hbr : (compileVMW Q)[11]? =
      some (.branch (.eq (rTmp0 r) (rOne r)) (b1Start Q.length)) := by
    have h1 := hcont.append_right
    rw [Code.length_assemble, setupCode_size] at h1
    exact h1.head
  have hjmp : (compileVMW Q)[12]? = some (.jump b0Start) := by
    have h1 := hcont.append_right.cons_tail
    rw [Code.length_assemble, setupCode_size] at h1
    exact h1.head
  -- Run the setup prologue and obtain simulation witnesses for both branches.
  obtain ⟨d10, hsetup_det, hinv10_0, hinv10_1⟩ := exec_setupCode hw (q := q) (W := W) hfit
  have hinv0 := hinv10_0.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 0
  have hinv1 := hinv10_1.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 1
  have hb_init : (State.init input : State r).data.Bounded (w - 2) := Data.Bounded.init hfit
  have hb0 := sim_branch0 hw hq hrun hhalt hb_init hinv0 (T := T - 13) (by
    simp only [stride0] at hT ⊢
    omega)
  have hb1 := sim_branch1 hw hrun hhalt hb_init hinv1 (T := T - 12) (by
    simp only [stride0, stride1] at hT ⊢
    omega)
  simp only [State.init, Nat.mul_zero, Nat.add_zero] at hb0 hb1
  have hnc : ¬(Cond.eq (rTmp0 r) (rOne r)).Holds (d10.set (rTmp0 r) 0) := by
    simp only [Cond.Holds, hinv0.reg_one, Data.set_regs, Function.update_self]
    decide
  have hc : (Cond.eq (rTmp0 r) (rOne r)).Holds (d10.set (rTmp0 r) 1) := by
    simp only [Cond.Holds, hinv1.reg_one, Data.set_regs, Function.update_self]
  have hrem0 : T - 11 = (T - 13 + 1) + 1 := by
    simp only [stride0] at hT
    omega
  have hrem1 : T - 11 = (T - 12) + 1 := by
    simp only [stride0] at hT
    omega
  -- Characterize the top-level run as a fair-coin dispatch between Branch 0 and Branch 1.
  have hrun_top : runRand w (compileVMW Q) T (.running (.init input)) =
      (ProbComp.unifFin 1 >>= fun k =>
        if k.val = 1 then
          runRand w (compileVMW Q) (T - 12) (.running ⟨b1Start Q.length, d10.set (rTmp0 r) 1⟩)
        else
          runRand w (compileVMW Q) (T - 13) (.running ⟨b0Start, d10.set (rTmp0 r) 0⟩)) := by
    have ha := hsetup_det.execRand.runRand_assemble (T := T) hcode fun z hz => by
      supp_cases hz with ⟨_, rfl⟩
      simp only [stride0] at hT
      omega
    change runRand w (compileVMW Q) T (.running ⟨0, Data.init input⟩) = _
    rw [ha, bind_assoc]
    refine OracleComp.bind_congr_on_support fun k _ => ?_
    simp only [pure_bind, Nat.zero_add, setupCode_size]
    rcases k with ⟨_ | _ | k, hk⟩
    · rw [hrem0, runRand_succ, stepRand_branch (s := ⟨11, _⟩) hbr, pure_bind, ite_eq_right hnc,
        runRand_succ, stepRand_jump (s := ⟨12, _⟩) hjmp, pure_bind]
      simp only [zero_ne_one, ↓reduceIte]
    · rw [hrem1, runRand_succ, stepRand_branch (s := ⟨11, _⟩) hbr, pure_bind, ite_eq_left hc]
      simp only [↓reduceIte]
    · omega
  -- Combine halting, write-set/fair-coin discipline, and the `vmwAcceptPMF` acceptance law.
  refine ⟨fun cfg hcfg => ?_,
    hsetup_det.randRunsInWriteSet_assemble hcode fun z hz => by
      supp_cases hz with ⟨k, rfl⟩
      refine ⟨by
          simp only [stride0] at hT
          omega, ?_⟩
      simp only [Nat.zero_add, setupCode_size]
      rcases k with ⟨_ | _ | k, hk⟩
      · rw [hrem0]
        exact randInWAndFair_branch hbr
          (by simpa only [hnc, ↓reduceIte] using
            randInWAndFair_jump (s := ⟨11 + 1, d10.set (rTmp0 r) 0⟩) hjmp hb0.inWAndFair)
      · rw [hrem1]
        exact randInWAndFair_branch hbr (by simpa only [hc, ↓reduceIte] using hb1.inWAndFair)
      · omega, ?_⟩
  · rw [hrun_top] at hcfg
    obtain ⟨⟨_ | _ | k, hk⟩, _, hrc⟩ := OracleComp.mem_supportWith_bind_iff.mp hcfg
    · simp only [zero_ne_one, ↓reduceIte] at hrc
      exact hb0.halts cfg hrc
    · simp only [↓reduceIte] at hrc
      exact hb1.halts cfg hrc
    · omega
  · unfold randAcceptProb
    have hlaw_all : (evalRand w (compileVMW Q) T (.init input)).map RandCfg.isAccept =
        vmwAcceptPMF q ops := by
      rw [evalRand, hrun_top, ProbComp.eval_bind, PMF.map_bind, vmwAcceptPMF]
      exact unifFin_one_bind_pmf _ _
        (by
          simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, Bool.false_eq_true, pairInit]
          exact hb0.acceptLaw)
        (by
          simp only [Fin.val_one, ↓reduceIte]
          exact hb1.acceptLaw)
    rw [hlaw_all]

end CompilerCorrectness

/-! ### Headline van Melkebeek–Watson inclusion theorems -/

section Headlines

variable {α : Type} {enc : α ↪ List Bool}

private theorem inputFits_bits_of_logWidth {k w : ℕ} (hk : 0 < k) (bs : List Bool)
    (hw : logWidth k bs.length ≤ w) :
    InputFits w (bs.map Bool.toNat) := by
  have h1 : bs.length < 2 ^ (Nat.log 2 bs.length + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two bs.length
  have h2 : Nat.log 2 bs.length + 1 ≤ w := by
    have hle : 1 * (Nat.log 2 bs.length + 1) ≤ k * (Nat.log 2 bs.length + 1) :=
      Nat.mul_le_mul_right _ hk
    have hlog : logWidth k bs.length = k * (Nat.log 2 bs.length + 1) := rfl
    omega
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [List.length_map]
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos h2)
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    have hb : b.toNat < 2 ^ 1 := by cases b <;> decide
    exact hb.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- **Tight fair-coin word-RAM van Melkebeek–Watson simulation over `{H, NOT, CNOT, Toffoli}` with
mid-circuit measurements, resets, and local classical control:** every language in
`BQTISP_RAM .standard enc t s` (measurement-oblivious deterministic word-RAM controller, real
dyadic gate basis, word-space `W.card + q`) is decided by a fair-coin unbounded-error randomized
word-RAM program in `FairPrTISP_RAM .standard enc t s` with constant-factor word-RAM time and space
overhead and zero ancilla blowup (word-RAM real-basis specialization following
[vanMelkebeekWatson2012]). -/
theorem BQTISP_RAM_subset_FairPrTISP_RAM {t s : ℕ → ℕ} :
    BQTISP_RAM .standard enc t s ⊆ FairPrTISP_RAM .standard enc t s := by
  rintro A ⟨c, k, hk, r, Q, hQ, _⟩
  refine ⟨40 * c + 32, k + 2, by omega, r + 12, compileVMW Q, fun a w hw _ => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  -- Derive width `w - 2 ≥ logWidth k |enc a|` and `3 ≤ w` for the simulated controller.
  have hw_sim : logWidth k (enc a).length ≤ w - 2 := by
    unfold logWidth at hw ⊢
    have hpos : 1 ≤ Nat.log 2 (enc a).length + 1 := Nat.succ_pos _
    have hmul : (k + 2) * (Nat.log 2 (enc a).length + 1) =
        k * (Nat.log 2 (enc a).length + 1) + 2 * (Nat.log 2 (enc a).length + 1) := by ring
    omega
  have hw3 : 3 ≤ w := by
    unfold logWidth at hw
    have hle := Nat.mul_le_mul_left (k + 2)
      (show 1 ≤ Nat.log 2 (enc a).length + 1 from Nat.succ_pos _)
    omega
  have hfit_sim : InputFits (w - 2) ((enc a).map Bool.toNat) :=
    inputFits_bits_of_logWidth hk (enc a) hw_sim
  obtain ⟨q, n, W, ops, hq, hex, hn, hcard, hyes, hno⟩ := hQ a (w - 2) hw_sim hfit_sim
  dsimp only at hn hcard ⊢
  have hT_le : stride0 * n + 32 ≤ (40 * c + 32) * t (enc a).length + (40 * c + 32) := by
    have h1 : 40 * n ≤ 40 * (c * t (enc a).length + c) := Nat.mul_le_mul_left 40 hn
    have h2 : (40 * c + 32) * t (enc a).length + (40 * c + 32) =
        40 * (c * t (enc a).length + c) + 32 * t (enc a).length + 32 := by ring
    simp only [stride0]
    omega
  -- Transfer the quantum execution to `compileVMW Q` and verify space and strict majority.
  obtain ⟨hhalt, hWfair, hprob⟩ := sim_compileVMW hw3 hq hfit_sim hex hT_le
  refine ⟨vmwWriteSet w q W, hhalt, hWfair.writeSet, hWfair.fairCoins, ?_, ?_⟩
  · have hWcard := card_vmwWriteSet_le w q W
    have h1 : W.card + 2 * q ≤ 2 * (W.card + q) := by omega
    have h2 : 2 * (W.card + q) ≤ 2 * (c * s (enc a).length + c) := Nat.mul_le_mul_left 2 hcard
    have h3 : (40 * c + 32) * s (enc a).length + (40 * c + 32) =
        2 * (c * s (enc a).length + c) + (38 * c + 32) * s (enc a).length + (38 * c + 32) := by
      ring
    omega
  · rw [hprob, half_lt_vmwAcceptProb_iff hq hex.wellFormed]
    refine ⟨fun ha => lt_of_lt_of_le (by norm_num) (hyes ha), fun hgt => ?_⟩
    by_contra ha
    exact not_lt_of_ge (hno ha) (lt_trans (by norm_num) hgt)

/-- **Tight word-RAM van Melkebeek–Watson simulation (`BQTISP_RAM ⊆ PrTISP_RAM`):** immediate
corollary of `BQTISP_RAM_subset_FairPrTISP_RAM` (following [vanMelkebeekWatson2012]). -/
theorem BQTISP_RAM_subset_PrTISP_RAM {t s : ℕ → ℕ} :
    BQTISP_RAM .standard enc t s ⊆ PrTISP_RAM .standard enc t s :=
  BQTISP_RAM_subset_FairPrTISP_RAM.trans FairPrTISP_RAM_subset_PrTISP_RAM

end Headlines

end Cslib.Complexity
