/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorCore
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 0 Stepping for `DualTableCursor` (`DualTableCursorPhase`)

Implements `CursorCtx` and the phase-0 bounded execution invariant on top of
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorCore`.

## Main definitions

* `CursorCtx`, `CursorCtx.inv`: bundled execution context, static invariants, and `CursorInv`
  shorthand for cursor stepping proofs.

## Main results

* `cursorPhase0Code_execBounded`: phase-0 scratchpad initialization and clearing preserves
  `CursorInv` and strictly decreases tick count within `B.buildScr + 12` instructions.

## Implementation notes

Context accessors and `CursorInv` helpers (`CursorCtx.hq`, `CursorCtx.hw1`, `CursorCtx.hcap`,
`cursorPrev_of_mem_tab`, `cursor_end_reg`, `cursorInv_active_mk`) support the deferred phase-1
and tick-assembly follow-up modules under `#12928` (`CursorCtx.hw1` holds even when `qTab = 0`).
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §5. Phase 0 Execution Proofs -/

/-- Bundled cursor execution context and static invariants for `cursorTickCode` proofs. -/
structure CursorCtx {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (w L shadowBase Lc Lf : ℕ) : Type where
  /-- Input register holding `shadowBase`. -/
  rShadowBase : Fin r
  /-- Input register holding `Lc`. -/
  rLc : Fin r
  /-- Input register holding `Lf`. -/
  rLf : Fin r
  /-- Input register holding `w`. -/
  rW : Fin r
  /-- Word width is at least `B.w₀`. -/
  hw0 : B.w₀ ≤ w
  /-- Shadow bank and scratch slice fit below memory limit `L`. -/
  hle : shadowBase + B.extraWords Lc Lf ≤ L
  /-- End of shadow bank and scratch fits in word width `w`. -/
  hfit : Fits w (shadowBase + B.extraWords Lc Lf)
  /-- Every sub-table program length is bounded by `2 ^ w`. -/
  hprog : ∀ s, (B.prog s).length ≤ 2 ^ w
  /-- Input registers are disjoint from all cursor registers. -/
  hdis : C.DisjointInputs rShadowBase rLc rLf rW

/-- Number of sub-tables fits in word width `w`. -/
theorem CursorCtx.hq {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) : Fits w qTab := by
  have hle : qTab ≤ B.tableWords Lc Lf := by
    calc qTab = ∑ _ : Fin qTab, 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ s : Fin qTab, 2 ^ (B.cap Lc Lf s + 1) :=
        Finset.sum_le_sum fun s _ => Nat.one_le_pow _ 2 two_pos
  have hfit := ctx.hfit
  dsimp only [BankSpec.extraWords] at hfit
  fits

/-- Word width in a `CursorCtx` is at least `1`. -/
theorem CursorCtx.hw1 {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) : 1 ≤ w := by
  have := B.hrw
  have := B.hr1
  have := ctx.hw0
  omega

/-- Every sub-table's maximum evaluation width fits strictly below `w`. -/
theorem CursorCtx.hcap {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (s : Fin qTab) :
    B.cMax * (B.cap Lc Lf s + 1) < w := by
  have h1 := (B.scrSlice_le_extraWords Lc Lf (t := s) le_rfl).2
  have h2 : shadowBase + B.extraWords Lc Lf < 2 ^ w := ctx.hfit
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp (by omega)

/-- Shorthand for `CursorInv` using the context's input registers and layout. -/
abbrev CursorCtx.inv {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (initMem : ℕ → ℕ)
    (ticksLeft : ℕ) (x : Data r) : Prop :=
  CursorInv B C ctx.rShadowBase ctx.rLc ctx.rLf ctx.rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft x

/-- Preserving the table region preserves all previously written table entries. -/
theorem cursorPrev_of_mem_tab {qTab : ℕ} (B : BankSpec qTab) (shadowBase Lc Lf : ℕ)
    {t : Fin qTab} {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ a < shadowBase + B.tableWords Lc Lf, m₂ a = m₁ a)
    (hprev1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      m₁ (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hprev2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      m₁ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hprev3 : ∀ x' (hx' : x' < xVal),
      m₁ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) :
    (∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      m₂ (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x') ∧
    (∀ k' (x' : Fin (2 ^ k')), k' < k →
      m₂ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x') ∧
    (∀ x' (hx' : x' < xVal),
      m₂ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) := by
  refine ⟨fun s hs k' x' hk' => ?_, fun k' x' hk' => ?_, fun x' hx' => ?_⟩
  · have := prefixIndex_lt hk' x'.isLt
    have := B.tableOffset_add_le Lc Lf s
    exact (hm _ (by omega)).trans (hprev1 s hs k' x' hk')
  · have := prefixIndex_lt (hk'.le.trans hk) x'.isLt
    have := B.tableOffset_add_le Lc Lf t
    exact (hm _ (by omega)).trans (hprev2 k' x' hk')
  · have := prefixIndex_lt hk (hx'.trans hx_lt)
    have := B.tableOffset_add_le Lc Lf t
    exact (hm _ (by omega)).trans (hprev3 x' hx')

private theorem cursorPres_inputs {qTab r w shadowBase Lc Lf : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (rShadowBase rLc rLf rW : Fin r)
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW) {x y : Data r}
    (hsb : x.regs rShadowBase = shadowBase) (hlc : x.regs rLc = Lc) (hlf : x.regs rLf = Lf)
    (hw : x.regs rW = w) (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hpres : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      y.regs reg = x.regs reg) :
    y.regs rShadowBase = shadowBase ∧ y.regs rLc = Lc ∧ y.regs rLf = Lf ∧ y.regs rW = w ∧
      y.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env :=
  have hsb_d : ∀ i, C.emb i ≠ rShadowBase := fun i => match hdis i with | ⟨h, _, _, _⟩ => h
  have hlc_d : ∀ i, C.emb i ≠ rLc := fun i => match hdis i with | ⟨_, h, _, _⟩ => h
  have hlf_d : ∀ i, C.emb i ≠ rLf := fun i => match hdis i with | ⟨_, _, h, _⟩ => h
  have hw_d : ∀ i, C.emb i ≠ rW := fun i => match hdis i with | ⟨_, _, _, h⟩ => h
  ⟨(hpres _ (fun _ => hsb_d _) (fun _ => hsb_d _)).trans hsb,
   (hpres _ (fun _ => hlc_d _) (fun _ => hlc_d _)).trans hlc,
   (hpres _ (fun _ => hlf_d _) (fun _ => hlf_d _)).trans hlf,
   (hpres _ (fun _ => hw_d _) (fun _ => hw_d _)).trans hw,
   funext fun u => (hpres _ (C.scalar_ne_env · u)
     fun j => (C.env_ne_scr u j).symm).trans (congrFun henv u)⟩

/-- Environment end register `C.env ⟨4 * qTab, _⟩` holds `shadowBase + B.tableWords Lc Lf`. -/
theorem cursor_end_reg {qTab r w shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} {x : Data r}
    (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env) :
    x.regs (C.env ⟨4 * qTab, by omega⟩) = shadowBase + B.tableWords Lc Lf := by
  have h : x.regs (C.env ⟨4 * qTab, by omega⟩) =
      (B.bank shadowBase w Lc Lf).env (Fin.natAdd (4 * qTab) 0) :=
    congrFun henv (Fin.natAdd (4 * qTab) 0)
  exact h.trans (B.bank shadowBase w Lc Lf).env_end

/-- Convenience constructor for active (`rDone = 0`) states of `CursorInv`. -/
theorem cursorInv_active_mk {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) {initMem : ℕ → ℕ}
    {x y : Data r} (hb : y.Bounded w)
    (hsb : x.regs ctx.rShadowBase = shadowBase) (hlc : x.regs ctx.rLc = Lc)
    (hlf : x.regs ctx.rLf = Lf) (hw : x.regs ctx.rW = w)
    (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hout : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → y.mem a = initMem a)
    (hpres : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      y.regs reg = x.regs reg)
    {t : Fin qTab} {k xVal phase remEval clearCur : ℕ}
    (hd0 : y.regs C.rDone = 0) (ht : y.regs C.rT = t.val) (hk_eq : y.regs C.rK = k)
    (hx_eq : y.regs C.rX = xVal) (hpk : y.regs C.rPowK = 2 ^ k)
    (hsl : y.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)))
    (hph : y.regs C.rPhase = phase) (hcc : y.regs C.rClearCur = clearCur)
    (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    (hp1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      y.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hbody : (phase = 0 ∧ ∀ a, shadowBase + B.tableWords Lc Lf ≤ a →
        a < shadowBase + B.extraWords Lc Lf → y.mem a = 0) ∨
      (phase = 1 ∧ ∃ (evalD : Data (B.nRegs t)) (pc : ℕ),
        let emb := C.scr ∘ bankEmb B t
        evalD.Bounded (B.cMax * (k + 1)) ∧ pc < (B.prog t).length ∧
        remEval ≤ 2 ^ (B.cMax * (k + 1)) ∧
        y.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc ∧
        y.regs (emb (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
        (∀ j : Fin (B.nRegs t), y.regs (emb (Fin.castAdd 16 j)) = evalD.regs j) ∧
        (∀ a < 2 ^ (B.cMax * (k + 1)),
          y.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) ∧
        (∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → y.mem a = 0) ∧
        ∃ finalS, Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remEval ∧
          step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩)) ∨
      (phase = 2 ∧ clearCur < 2 ^ (B.cMax * (k + 1)) ∧
        y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
          B.subOps t k ⟨xVal, hx_lt⟩ ∧
        (∀ a < clearCur, y.mem (shadowBase + B.tableWords Lc Lf + a) = 0) ∧
        ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → y.mem a = 0)) :
    ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal phase remEval clearCur) y :=
  let ⟨ysb, ylc, ylf, yw, yenv⟩ := cursorPres_inputs B C ctx.rShadowBase ctx.rLc ctx.rLf ctx.rW
    ctx.hdis hsb hlc hlf hw henv hpres
  ⟨hb, ysb, ylc, ylf, yw, yenv, hout, Or.inr ⟨hd0, t, k, xVal, phase, remEval, clearCur, ht,
    hk_eq, hx_eq, hpk, hsl, hph, hcc, hk, hx_lt, rfl, hp1, hp2, hp3, hbody⟩⟩

private theorem writePhase0Mem_execBounded {qTab r w L : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (scrBase k xVal : ℕ) (hbound : scrBase + 3 ≤ L) (hfit : Fits w (scrBase + 3))
    {x : Data r} (hx_end : x.regs (C.env ⟨4 * qTab, by omega⟩) = scrBase)
    (hx_k : x.regs C.rK = k) (hx_x : x.regs C.rX = xVal) :
    ∃ y, (∀ {tail : Code .standard r} {z : Data r} {mTail : ℕ}, ExecBounded w L tail y z mTail →
        ExecBounded w L (.seq (.op (.copy C.rTmp0 (C.env ⟨4 * qTab, by omega⟩)))
          (.seq (.op (.const C.rTmp2 2)) (.seq (.op (.store C.rTmp0 C.rTmp2))
            (.seq (.op (.const C.rTmp2 1)) (.seq (.op (.bin .add C.rTmp1 C.rTmp0 C.rTmp2))
              (.seq (.op (.store C.rTmp1 C.rK))
                (.seq (.op (.bin .add C.rTmp1 C.rTmp1 C.rTmp2))
                  (.seq (.op (.store C.rTmp1 C.rX)) (.seq (.op (.const C.rTmp1 0))
                    (.seq (.op (.const C.rTmp2 0)) (.seq (.op (.const C.rTmp0 0)) tail)))))))))))
          x z (mTail + 11)) ∧
      y.mem = Function.update (Function.update (Function.update x.mem scrBase 2)
        (scrBase + 1) k) (scrBase + 2) xVal ∧
      ∀ reg, reg ≠ C.rTmp0 → reg ≠ C.rTmp1 → reg ≠ C.rTmp2 → y.regs reg = x.regs reg := by
  have hd (a b : Fin 11) (h : a ≠ b := by decide) : C.scalar a ≠ C.scalar b := C.scalar_inj h
  have ⟨_, _, _, _, _, _, _, _⟩ : C.rTmp0 ≠ C.rTmp2 ∧ C.rTmp2 ≠ C.rTmp1 ∧ C.rK ≠ C.rTmp0 ∧
      C.rK ≠ C.rTmp1 ∧ C.rK ≠ C.rTmp2 ∧ C.rX ≠ C.rTmp0 ∧ C.rX ≠ C.rTmp1 ∧ C.rX ≠ C.rTmp2 :=
    ⟨hd 8 10, hd 10 9, hd 1 8, hd 1 9, hd 1 10, hd 2 8, hd 2 9, hd 2 10⟩
  have hst {a v : Fin r} {s : Data r} {pa pv : ℕ} (ha : s.regs a = pa) (hv : s.regs v = pv)
      (hlt : pa < L) : ExecBounded (B := .standard) w L (.op (.store a v)) s (s.write pa pv) 1 :=
    ha ▸ hv ▸ ExecBounded.store (ha.symm ▸ hlt)
  have hbin {d a b : Fin r} {s : Data r} {v : ℕ} (he : BinOp.add.eval (s.regs a) (s.regs b) = v)
      (hf : Fits w v) : ExecBounded (B := .standard) w L (.op (.bin .add d a b)) s (s.set d v) 1 :=
    he ▸ ExecBounded.bin (he ▸ hf)
  refine ⟨_, fun {tail z mTail} htail => ((hx_end ▸ ExecBounded.copy (B := .standard)).seq <|
      (ExecBounded.const (by fits)).seq <|
      (hst (by update_simp) (by update_simp) (by omega)).seq <|
      (ExecBounded.const (by fits)).seq <|
      (hbin (v := scrBase + 1) (by update_simp [BinOp.eval]) (by fits)).seq <|
      (hst (by update_simp) (by update_simp using hx_k) (by omega)).seq <|
      (hbin (v := scrBase + 2) (by update_simp [BinOp.eval]) (by fits)).seq <|
      (hst (by update_simp) (by update_simp using hx_x) (by omega)).seq <|
      (ExecBounded.const (fits_zero w)).seq <| (ExecBounded.const (fits_zero w)).seq <|
      (ExecBounded.const (fits_zero w)).seq htail).mono (by omega),
    by update_simp, fun reg h0 h1 h2 => by update_simp⟩

/-- Bounded execution and `CursorInv` step for `cursorPhase0Code`. -/
theorem cursorPhase0Code_execBounded {qTab r w L shadowBase Lc Lf ticksLeft : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem ticksLeft x)
    (hx_done : x.regs C.rDone = 0) (hx_ph : x.regs C.rPhase = 0) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase0Code B C) x y (B.buildScr + 12) ∧
      ticksLeft' + 1 ≤ ticksLeft ∧
      ctx.inv initMem ticksLeft' y := by
  dsimp only [CursorCtx.inv, CursorInv] at hx
  rcases hx with ⟨hb, hsb, hlc, hlf, hw_eq, henv, hout, ⟨hd1, _⟩ | ⟨hd0, t, k, xVal, ph', _,
    cc', hx_t, hx_k, hx_x, hpk, hsl, hph', hcc, hk, hx_lt, rfl, hp1, hp2, hp3, hbody⟩⟩
  · omega
  obtain rfl : ph' = 0 := hph'.symm.trans hx_ph
  rcases hbody with ⟨_, hx_zero⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · let scrBase := shadowBase + B.tableWords Lc Lf
    have hscr_hi := (B.scrSlice_le_extraWords Lc Lf hk).2
    have hscr_ge : 4 ≤ 2 ^ (B.cMax * (k + 1)) := (by decide : 4 ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right two_pos (B.hc2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))))
    have hle_ext := ctx.hle
    have hfit_scr : Fits w (scrBase + 3) := by fits [ctx.hfit]
    have hfit_one : Fits w 1 := by fits [ctx.hfit]
    obtain ⟨tTot, htTot_le, finalS, nRuns, hruns, hhalt, htTot_eq⟩ := B.hrun t k ⟨xVal, hx_lt⟩
    obtain ⟨z1, hz1_ex, hz1_mem, hz1_pres⟩ := writePhase0Mem_execBounded (w := w) (L := L) B C
      scrBase k xVal (by omega) hfit_scr (cursor_end_reg henv) hx_k hx_x
    obtain ⟨z2, hz2, hz2_mem, hz2_zero, hz2_pres⟩ :=
      clearScrRegs_execBounded (w := w) (L := L) B C z1
    let y := z2.set C.rPhase 1
    have hy_ex : ExecBounded w L (cursorPhase0Code B C) x y (B.buildScr + 12) := by
      dsimp only [cursorPhase0Code]
      exact hz1_ex (hz2.seq (.const hfit_one))
    obtain ⟨hinit_mem, hy_zero, hy_out⟩ := initPairMem_eq (r_p := B.nRegs t)
      (mem := y.mem) (baseMem := x.mem) (by rw [Data.set_mem, hz2_mem, hz1_mem]) hx_zero
      (by omega)
    obtain ⟨hp1', hp2', hp3'⟩ := cursorPrev_of_mem_tab B shadowBase Lc Lf hk hx_lt
      (fun a ha => hy_out a (Or.inl ha)) hp1 hp2 hp3
    have hy_pres : ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
        reg ≠ C.rTmp0 → reg ≠ C.rTmp1 → reg ≠ C.rTmp2 → reg ≠ C.rPhase →
        y.regs reg = x.regs reg := fun reg hrs h0 h1 h2 hp => by
      rw [Data.set_regs, Function.update_of_ne hp, hz2_pres reg hrs, hz1_pres reg h0 h1 h2]
    have hd_sc (j : Fin 11) (hj : j.val < 8 := by decide) (h5 : j.val ≠ 5 := by decide) :
        y.regs (C.scalar j) = x.regs (C.scalar j) :=
      let hne (m : Fin 11) (hm : j.val ≠ m.val := by omega) := C.scalar_inj (Fin.ne_of_val_ne hm)
      hy_pres _ (fun k' => (C.scalar_ne_scr _ k').symm) (hne 8) (hne 9) (hne 10) (hne 5)
    have hy_scr0 (j : Fin B.buildScr) : y.regs (C.scr j) = 0 := by
      have : C.scr j ≠ C.rPhase := (C.scalar_ne_scr _ _).symm
      update_simp [y] using hz2_zero j
    exact ⟨y, cursorTicksLeft B Lc Lf t.val k xVal 1 nRuns cc', hy_ex,
      by
        simp only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
          Nat.one_ne_zero]
        omega,
      cursorInv_active_mk ctx (hy_ex.bounded hb) hsb hlc hlf hw_eq henv
        (fun a ha => (hy_out a (ha.imp_left (by omega))).trans (hout a ha))
        (fun reg hs hr => hy_pres reg hr (hs 8).symm (hs 9).symm (hs 10).symm (hs 5).symm)
        ((hd_sc 7).trans hd0) ((hd_sc 0).trans hx_t) ((hd_sc 1).trans hx_k)
        ((hd_sc 2).trans hx_x) ((hd_sc 3).trans hpk) ((hd_sc 4).trans hsl)
        (by rw [Data.set_regs, Function.update_self]) ((hd_sc 6).trans hcc) hk hx_lt
        hp1' hp2' hp3' (Or.inr (Or.inl ⟨rfl, Data.init [k, xVal], 0,
          initPair_bounded B.hc2 hx_lt, pc_lt_of_exec hruns hhalt, by omega, hy_scr0 _,
          hy_scr0 _, fun _ => hy_scr0 _, fun a ha => hinit_mem a (by omega),
          fun a ha1 ha2 => hy_zero a (by omega) ha2, finalS, hruns, hhalt⟩))⟩
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

/-! ## Inline Non-Vacuous Sanity Checks -/

private def dcpProg : Program .standard 1 :=
  [.op (.const 0 3), .halt 0]

private theorem dcpBank_hnw (_ : Fin 1) : ¬dcpProg.ReadsWidth := fun ⟨_, hi, hrw⟩ => by
  rcases List.mem_cons.mp hi with rfl | hi'
  · exact hrw
  · rcases List.mem_singleton.mp hi' with rfl
    exact hrw

private theorem dcpBank_hrun (_ : Fin 1) (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ time ≤ 2 ^ (2 * (k + 1)),
      WordRAM.Executes (2 * (k + 1)) dcpProg (State.init [k, x.val]) 3 time := by
  have h4 : 4 ≤ 2 ^ (2 * (k + 1)) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hf3 : Fits (2 * (k + 1)) 3 := lt_of_lt_of_le (by decide) h4
  refine ⟨2, by omega, WordRAM.Executes.of_run (fuel := 2) ?_⟩
  simp only [run, step, State.init, dcpProg, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Op.eval, Data.put, hf3, ↓reduceIte, Data.set_regs,
    Function.update_self]
  rfl

private def dcpBank : BankSpec 1 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := by decide
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := by decide
  subOps := fun _ _ _ => 3
  nRegs := fun _ => 1
  prog := fun _ => dcpProg
  hnw := dcpBank_hnw
  hrun := dcpBank_hrun

private def dcpRegs : CursorRegs dcpBank 37 where
  emb := Fin.castLEEmb (by decide)

private theorem dcpCtx_hdis :
    dcpRegs.DisjointInputs ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩ :=
  fun i =>
    have hi : i.val < 33 := i.isLt
    ⟨Fin.ne_of_val_ne (show i.val ≠ 33 by omega), Fin.ne_of_val_ne (show i.val ≠ 34 by omega),
      Fin.ne_of_val_ne (show i.val ≠ 35 by omega), Fin.ne_of_val_ne (show i.val ≠ 36 by omega)⟩

private def dcpCtx : CursorCtx dcpBank dcpRegs 8 30 10 0 0 where
  rShadowBase := ⟨33, by decide⟩
  rLc := ⟨34, by decide⟩
  rLf := ⟨35, by decide⟩
  rW := ⟨36, by decide⟩
  hw0 := by decide
  hle := by decide
  hfit := by decide
  hprog := fun s => (Fin.eq_zero s).symm ▸ by decide
  hdis := dcpCtx_hdis

private def dcpInitData : Data 37 where
  regs r :=
    if r = dcpRegs.env 0 then 10
    else if r = dcpRegs.env 1 then 2
    else if r = dcpRegs.env 2 then 2
    else if r = dcpRegs.env 3 then 8
    else if r = dcpRegs.env 4 then 12
    else if r = ⟨33, by decide⟩ then 10
    else if r = ⟨36, by decide⟩ then 8
    else if r = dcpRegs.rPowK then 1
    else if r = dcpRegs.rScrLen then 4
    else 0
  mem a := if a = 25 then 7 else 0

private example :
    let initM : ℕ → ℕ := fun a => if a = 25 then 7 else 0
    ∃ z₁ tl₁, ExecBounded 8 30 (cursorPhase0Code dcpBank dcpRegs) dcpInitData z₁
        (dcpBank.buildScr + 12) ∧ tl₁ + 1 ≤ 10 ∧ z₁.mem 25 = 7 ∧ dcpCtx.inv initM tl₁ z₁ := by
  intro initM
  have hb : dcpInitData.Bounded 8 :=
    ⟨fun i => by fin_cases i <;> decide, fun a => by
      dsimp only [dcpInitData]
      split_ifs <;> decide⟩
  have hzero : ∀ a, 10 + dcpBank.tableWords 0 0 ≤ a → a < 10 + dcpBank.extraWords 0 0 →
      dcpInitData.mem a = 0 := fun a _ ha => by
    have : dcpBank.extraWords 0 0 = 6 := by decide
    dsimp only [dcpInitData]
    split_ifs <;> omega
  have hinv := cursorInv_active_mk (initMem := initM) (t := 0) (k := 0) (xVal := 0) (phase := 0)
    (remEval := 0) (clearCur := 0) dcpCtx hb rfl rfl rfl rfl
    (funext fun u => by fin_cases u <;> rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (Or.inl ⟨rfl, hzero⟩)
  obtain ⟨z₁, tl₁, hz₁, htl₁, hi₁⟩ := cursorPhase0Code_execBounded dcpCtx hinv rfl rfl
  have ⟨_, _, _, _, _, _, hout, _⟩ := hi₁
  exact ⟨z₁, tl₁, hz₁, htl₁, hout 25 (Or.inr (by decide)), hi₁⟩

end Cslib.DataStructure.WordRAM.FourRussians
