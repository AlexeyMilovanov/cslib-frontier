/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 1 Stepping for `DualTableCursor` (`DualTableCursorPhase1`)

Implements the phase-1 relocated evaluation and halting writeback proofs on top of
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase`, supporting follow-up
tick assembly under `#12928`.

## Main results

* `cursorPhase1Aux_execBounded`: one phase-1 evaluation tick preserves `CursorInv` and strictly
  decreases `ticksLeft` within `6 * (B.prog t).length + 3 * m + 31` instructions.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §5b. Phase 1 Execution Proofs -/

private theorem cursorPhase1_emb_init {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) (scrBase pc : ℕ) (evalD : Data (B.nRegs t)) (x : Data r)
    (hpc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hhalt : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hregs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j) :
    let emb := C.scr ∘ bankEmb B t
    let z := (x.set (emb (Fin.natAdd (B.nRegs t) 3)) scrBase).set
      (emb (Fin.natAdd (B.nRegs t) 4)) 0
    z.comap (emb ∘ Fin.castAdd 11) =
      { embedData ![scrBase, 0] (embedData ![pc, 0,
        x.regs (emb (Fin.natAdd (B.nRegs t) 2))] evalD) with mem := x.mem } := by
  intro emb z
  have hinj : Function.Injective emb := C.scr_inj.comp (bankEmb_injective B t)
  refine Data.ext (funext fun u => ?_) rfl
  refine Fin.addCases (m := B.nRegs t + 3) (n := 2) (fun i => ?_) (fun j => ?_) u
  · have hne (k : Fin 16) (hk : 3 ≤ k.val) :
        emb (Fin.castAdd 13 i) ≠ emb (Fin.natAdd (B.nRegs t) k) :=
      hinj.ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt
        (Nat.add_le_add_left hk _))))
    have := hne 4 (by decide)
    have := hne 3 (by decide)
    simp only [Data.comap_regs, Function.comp_apply, embedData_regs_castAdd, z]
    rw [show emb (Fin.castAdd 11 (Fin.castAdd 2 i)) = emb (Fin.castAdd 13 i) from rfl]
    update_simp
    refine Fin.addCases (m := B.nRegs t) (n := 3) (fun d => (embedData_regs_castAdd _ _ d).symm ▸
      hregs d) (fun c => ?_) i
    simp only [embedData_regs_natAdd]
    fin_cases c <;> first | exact hpc | exact hhalt | rfl
  · simp only [Data.comap_regs, Function.comp_apply, embedData_regs_natAdd, z, Data.set_regs]
    have := hinj.ne (by fin_index : Fin.natAdd (B.nRegs t) 3 ≠ Fin.natAdd (B.nRegs t) 4)
    fin_cases j
    · dsimp only
      rw [show emb (Fin.castAdd 11 (Fin.natAdd (B.nRegs t + 3) (⟨0, by decide⟩ : Fin 2))) =
          emb (Fin.natAdd (B.nRegs t) 3) from rfl]
      update_simp
    · dsimp only
      rw [show emb (Fin.castAdd 11 (Fin.natAdd (B.nRegs t + 3) (⟨1, by decide⟩ : Fin 2))) =
          emb (Fin.natAdd (B.nRegs t) 4) from congrArg emb (Fin.ext (by fin_index))]
      update_simp

private def cursorPhase1Tail {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) : Code .standard r :=
  let emb := C.scr ∘ bankEmb B t
  .branch (.eq (emb (Fin.natAdd (B.nRegs t) 1)) (emb (Fin.natAdd (B.nRegs t) 5)))
    (.seq (.op (.bin .add (emb (Fin.natAdd (B.nRegs t) 4)) (C.env ⟨4 * t.val + 0, by omega⟩)
        C.rPowK))
      (.seq (.op (.bin .add (emb (Fin.natAdd (B.nRegs t) 4)) (emb (Fin.natAdd (B.nRegs t) 4))
          C.rX))
        (.seq (.op (.store (emb (Fin.natAdd (B.nRegs t) 4)) (emb (Fin.natAdd (B.nRegs t) 2))))
          (.seq (.op (.const C.rClearCur 0)) (.op (.const C.rPhase 2))))))
    .skip

private theorem cursorPhase1Sub_lift {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (pc : ℕ) (evalD : Data (B.nRegs t)) (x : Data r)
    (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    {pc' haltFlag outVal : ℕ} {outD' : Data (B.nRegs t)} {outMem : ℕ → ℕ} {m : ℕ}
    (hstep_ex : ExecBounded w L
      (expandCode (relocateEvalOp (B.nRegs t)) (Fin.castAdd 2) (dispatchList 0 (B.prog t)))
      ({ embedData ![shadowBase + B.tableWords Lc Lf, 0]
          (embedData ![pc, 0, x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))] evalD)
        with mem := x.mem })
      ({ embedData ![shadowBase + B.tableWords Lc Lf, 0]
          (embedData ![pc', haltFlag, outVal] outD') with mem := outMem }) m) :
    let emb := C.scr ∘ bankEmb B t
    ∃ z3, (∀ {y : Data r} {mTail : ℕ}, ExecBounded w L (cursorPhase1Tail B C t) z3 y mTail →
        ExecBounded w L (cursorPhase1SubCode B C t) x y (m + 3 + mTail)) ∧
      z3.mem = outMem ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc' ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 1)) = haltFlag ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 2)) = outVal ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 5)) = 1 ∧
      (∀ j : Fin (B.nRegs t), z3.regs (emb (Fin.castAdd 16 j)) = outD'.regs j) ∧
      ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → z3.regs reg = x.regs reg := by
  intro emb
  let lift := emb ∘ Fin.castAdd 11
  have hlinj : Function.Injective lift :=
    C.scr_inj.comp ((bankEmb_injective B t).comp (Fin.castAdd_injective (B.nRegs t + 5) 11))
  let x₁ := (x.set (emb (Fin.natAdd (B.nRegs t) 3)) (shadowBase + B.tableWords Lc Lf)).set
    (emb (Fin.natAdd (B.nRegs t) 4)) 0
  let outFull : Data (B.nRegs t + 5) := { embedData ![shadowBase + B.tableWords Lc Lf, 0]
      (embedData ![pc', haltFlag, outVal] outD') with mem := outMem }
  have hz2_ex := (cursorPhase1_emb_init B C t (shadowBase + B.tableWords Lc Lf) pc evalD x hx_pc
    hx_h0 hx_regs ▸ hstep_ex).rename hlinj
  let z3 := (outFull.extend lift x₁).set (emb (Fin.natAdd (B.nRegs t) 5)) 1
  have hz3_cast (u : Fin (B.nRegs t + 5)) (v : Fin (B.nRegs t + 16)) (h : u.val = v.val) :
      z3.regs (emb v) = outFull.regs u := by
    have hne : lift u ≠ emb (Fin.natAdd (B.nRegs t) 5) := fun h => by
      have := bankEmb_injective B t (C.scr_inj h)
      fin_index
    rw [show emb v = lift u from congrArg emb (Fin.ext h.symm), show z3 = _ from rfl,
      Data.set_regs, Function.update_of_ne hne]
    exact congrArg (fun d => d.regs u) (Data.comap_extend hlinj outFull x₁)
  have hc (c : Fin 3) :
      z3.regs (emb (Fin.natAdd (B.nRegs t) (Fin.castAdd 13 c))) = ![pc', haltFlag, outVal] c :=
    (hz3_cast (Fin.castAdd 2 (Fin.natAdd (B.nRegs t) c)) _ rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_natAdd _ _ c))
  refine ⟨z3, fun {y mTail} hy_tail => ((cursor_end_reg hx_env ▸ ExecBounded.copy).seq <|
      (ExecBounded.const (B := .standard) (fits_zero w)).seq <| hz2_ex.seq <|
      (ExecBounded.const (B := .standard) (fits_one (Nat.one_le_iff_ne_zero.mp ctx.hw1))).seq
      hy_tail).mono (by omega), Data.extend_mem lift outFull x₁, hc 0, hc 1, hc 2,
    by update_simp [z3], fun j => (hz3_cast (Fin.castAdd 2 (Fin.castAdd 3 j)) _ rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_castAdd _ _ j)),
    fun reg hr => ?_⟩
  have h5 : reg ≠ emb (Fin.natAdd (B.nRegs t) 5) := (hr _).symm
  have h4 : reg ≠ emb (Fin.natAdd (B.nRegs t) 4) := (hr _).symm
  have h3 : reg ≠ emb (Fin.natAdd (B.nRegs t) 3) := (hr _).symm
  have hne_lift : ∀ u, lift u ≠ reg := fun u => hr _
  rw [show z3 = _ from rfl, Data.set_regs, Function.update_of_ne h5,
    Data.extend_regs_of_forall_ne outFull x₁ reg hne_lift]
  update_simp [x₁]

private theorem cursorPhase1_haltStore {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal : ℕ} (hx_lt : xVal < 2 ^ k)
    (hex : shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal <
      shadowBase + B.extraWords Lc Lf) {z3 : Data r}
    (hz3_tab : z3.regs (C.env ⟨4 * t.val + 0, by omega⟩) = shadowBase + B.tableOffset Lc Lf t)
    (hz3_pk : z3.regs C.rPowK = 2 ^ k) (hz3_x : z3.regs C.rX = xVal)
    (hz3_out : z3.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2)) =
      B.subOps t k ⟨xVal, hx_lt⟩) :
    ∃ y, ExecBounded w L
        (.seq (.op (.bin .add ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4))
            (C.env ⟨4 * t.val + 0, by omega⟩) C.rPowK))
          (.seq (.op (.bin .add ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4))
              ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4)) C.rX))
            (.seq (.op (.store ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4))
                ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))))
              (.seq (.op (.const C.rClearCur 0)) (.op (.const C.rPhase 2))))))
        z3 y 5 ∧
      y.regs C.rClearCur = 0 ∧ y.regs C.rPhase = 2 ∧
      y.mem = Function.update z3.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal)
        (B.subOps t k ⟨xVal, hx_lt⟩) ∧
      ∀ reg, reg ≠ (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4) →
        reg ≠ C.rClearCur → reg ≠ C.rPhase → y.regs reg = z3.regs reg := by
  have hro := (C.scr_inj.comp (bankEmb_injective B t)).ne
    (show Fin.natAdd (B.nRegs t) 2 ≠ Fin.natAdd (B.nRegs t) 4 by fin_index)
  have hx_ne : C.rX ≠ (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4) := C.scalar_ne_scr 2 _
  have hcc : C.rClearCur ≠ C.rPhase := C.scalar_inj (by decide : (6 : Fin 11) ≠ 5)
  have hf2 : Fits w 2 := (by decide : 2 < 2 ^ 2).trans (Nat.pow_lt_pow_right one_lt_two
    ((B.hc2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans_lt (ctx.hcap t)))
  have hfit_mem : Fits w (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) := by
    fits [ctx.hfit]
  have hbin {d a b : Fin r} {s : Data r} {v : ℕ} (he : BinOp.add.eval (s.regs a) (s.regs b) = v)
      (hf : Fits w v) : ExecBounded (B := .standard) w L (.op (.bin .add d a b)) s (s.set d v) 1 :=
    he ▸ ExecBounded.bin (he ▸ hf)
  refine ⟨_, (hbin (v := shadowBase + B.tableOffset Lc Lf t + 2 ^ k) (by rw [BinOp.eval, hz3_tab,
      hz3_pk]) ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans_lt hfit_mem)).seq <|
      (hbin (v := shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal)
        (by simp only [BinOp.eval, Data.set_regs, Function.update_self, Function.update_of_ne hx_ne,
          hz3_x, prefixIndex, Nat.add_assoc]) hfit_mem).seq <|
      (ExecBounded.store (by
        rw [Data.set_regs, Function.update_self]
        exact hex.trans_le ctx.hle)).seq <| (ExecBounded.const (fits_zero w)).seq (.const hf2),
    by update_simp, by update_simp, by simp only [Data.set_mem, Data.write_mem, Data.set_regs,
      Function.update_self, Function.update_of_ne hro, hz3_out], fun _ _ _ _ => by update_simp⟩

private theorem cursorPhase1_haltDisp {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (k xVal : ℕ) (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1)))
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS 0)
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    {x : Data r} (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_pk : x.regs C.rPowK = 2 ^ k) (hx_x : x.regs C.rX = xVal)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j) :
    ∃ y, ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      y.regs C.rClearCur = 0 ∧ y.regs C.rPhase = 2 ∧
      y.mem = Function.update x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal)
        (B.subOps t k ⟨xVal, hx_lt⟩) ∧
      (∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
        y.regs reg = x.regs reg) ∧
      (∀ (j : Fin 11), j.val < 5 ∨ j.val = 7 →
        y.regs (C.scalar j) = x.regs (C.scalar j)) ∧
      shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal <
        shadowBase + B.extraWords Lc Lf := by
  obtain ⟨hstep_ex, _⟩ := relocateDispatchStep_halt_execBounded
    (out := x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))) ctx.hw1
    ((Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)).trans (ctx.hcap t).le) (ctx.hprog t) hd0
    (by cases hruns with | refl => exact hhalt) x.mem
  obtain ⟨z3, hz3_ex, hz3_mem, _, hz3_halt, hz3_out, hz3_one, _, hz3_pres⟩ :=
    cursorPhase1Sub_lift ctx t pc evalD x hx_env hx_pc hx_h0 hx_regs hstep_ex
  have hex : shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal <
      shadowBase + B.extraWords Lc Lf := (Nat.add_lt_add_left (prefixIndex_lt hk hx_lt)
    (shadowBase + B.tableOffset Lc Lf t)).trans_le (((Nat.add_assoc shadowBase _ _).symm ▸
    Nat.add_le_add_left (B.tableOffset_add_le Lc Lf t) shadowBase).trans (Nat.add_assoc
      shadowBase (B.tableWords Lc Lf) (B.scrWords Lc Lf) ▸ Nat.le_add_right _ _))
  obtain ⟨y, hy_tail, hy_cc, hy_ph, hy_mem, hy_pres⟩ := cursorPhase1_haltStore ctx hx_lt hex
    ((hz3_pres _ fun j => (C.env_ne_scr _ j).symm).trans
      ((congrFun hx_env _).trans ((B.bank shadowBase w Lc Lf).env_layout t 0)))
    ((hz3_pres _ fun j => (C.scalar_ne_scr _ j).symm).trans hx_pk)
    ((hz3_pres _ fun j => (C.scalar_ne_scr _ j).symm).trans hx_x) hz3_out
  refine ⟨y, (hz3_ex (.branch_pos (hz3_halt.trans hz3_one.symm) hy_tail)).mono (by omega), hy_cc,
    hy_ph, hz3_mem ▸ hy_mem,
    fun _ hs hr => (hy_pres _ (hr _).symm (hs 6).symm (hs 5).symm).trans (hz3_pres _ hr),
    fun j hj => (hy_pres _ (C.scalar_ne_scr j _) (C.scalar_inj (Fin.ne_of_val_ne (by omega)))
      (C.scalar_inj (Fin.ne_of_val_ne (by omega)))).trans
      (hz3_pres _ fun k => (C.scalar_ne_scr j k).symm), hex⟩

private theorem cursorPhase1_nextDisp {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (k xVal rem' : ℕ) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1))) (hpc : pc < (B.prog t).length)
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS (rem' + 1))
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    (hbound : shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ L)
    (hfit_scr : Fits w (shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1))))
    {x : Data r} (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    (hx_scr : ∀ a < 2 ^ (B.cMax * (k + 1)),
      x.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) :
    ∃ (s' : State (B.nRegs t)) (y : Data r),
      ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      s'.data.Bounded (B.cMax * (k + 1)) ∧ s'.pc < (B.prog t).length ∧
      Runs (B.cMax * (k + 1)) (B.prog t) s' finalS rem' ∧
      (∀ a < 2 ^ (B.cMax * (k + 1)), y.mem (shadowBase + B.tableWords Lc Lf + a) = s'.data.mem a) ∧
      (∀ a, a < shadowBase + B.tableWords Lc Lf ∨
        shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a → y.mem a = x.mem a) ∧
      y.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = s'.pc ∧
      y.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
      (∀ j : Fin (B.nRegs t),
        y.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = s'.data.regs j) ∧
      ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → y.regs reg = x.regs reg := by
  have hp : (B.prog t)[pc]? = some (B.prog t)[pc] := List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩
  obtain ⟨s', hstep, hrest⟩ := hruns.succ'
  have hs'_pc := pc_lt_of_exec hrest hhalt
  obtain ⟨_, _, hstep_ex, hs'_bdd, hmem_scr, hmem_out⟩ := relocateDispatchStep_next_execBounded
    (out := x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))) (ctx.hprog t) hbound
    hfit_scr.le hd0 hp (fun hrw => B.hnw t ⟨_, List.mem_of_getElem? hp, hrw⟩) hstep
    (hs'_pc.trans_le (ctx.hprog t)) x.mem hx_scr
  obtain ⟨z3, hz3_ex, hy_mem, hy_pc, hy_h0, _, hy_one, hy_regs, hy_pres⟩ :=
    cursorPhase1Sub_lift ctx t pc evalD x hx_env hx_pc hx_h0 hx_regs hstep_ex
  refine ⟨s', z3, (hz3_ex (.branch_neg (fun h => Nat.zero_ne_one (hy_h0.symm.trans
      (h.trans hy_one))) ExecBoundedExact.skip.within)).mono (by omega), hs'_bdd, hs'_pc,
    hrest, fun a ha => hy_mem ▸ hmem_scr a ha, fun a ha => hy_mem ▸ hmem_out a ha,
    hy_pc, hy_h0, hy_regs, hy_pres⟩

private theorem cursorPhase1Aux_dispatch {qTab r w L : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) {t : Fin qTab} (hq : Fits w qTab) {x y : Data r} {Bnd : ℕ}
    (ht : x.regs C.rT = t.val)
    (hsub : ExecBounded w L (cursorPhase1SubCode B C t) (x.set C.rTmp0 t.val) y Bnd) :
    ∀ m (hm : m ≤ qTab), t.val < m →
      ExecBounded w L (cursorPhase1Aux B C m hm) x y (Bnd + 3 * m)
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | m + 1, hm, hlt => by
    have hc : ExecBounded (B := .standard) w L (.op (.const C.rTmp0 m)) x (x.set C.rTmp0 m) 1 :=
      .const (by fits [hq])
    have ht' : (x.set C.rTmp0 m).regs C.rT = t.val := by
      have : C.rT ≠ C.rTmp0 := C.scalar_inj (by decide : (0 : Fin 11) ≠ 8)
      update_simp using ht
    have hcond : (Cond.eq C.rT C.rTmp0).Holds (x.set C.rTmp0 m) ↔ m = t.val := by
      simp only [Cond.Holds, ht', Data.set_regs, Function.update_self, eq_comm]
    by_cases hmeq : m = t.val
    · subst hmeq
      exact (hc.seq (.branch_pos (hcond.mpr rfl) hsub)).mono (by omega)
    · exact (hc.seq (.branch_neg (mt hcond.mp hmeq) (cursorPhase1Aux_dispatch B C hq ht'
        (Data.set_set x C.rTmp0 m t.val ▸ hsub) m (by omega) (by omega)))).mono (by omega)

private theorem cursorPhase1_mkInv {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {initMem : ℕ → ℕ} {t : Fin qTab} {k xVal : ℕ} {x : Data r}
    (hsb : x.regs ctx.rShadowBase = shadowBase) (hlc : x.regs ctx.rLc = Lc)
    (hlf : x.regs ctx.rLf = Lf) (hw : x.regs ctx.rW = w)
    (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_out : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → x.mem a = initMem a)
    (hd0 : x.regs C.rDone = 0) (ht' : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k)
    (hx_sl : x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1))) (hk : k ≤ B.cap Lc Lf t)
    (hx_lt : xVal < 2 ^ k)
    (hprev1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      x.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hprev2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hprev3 : ∀ x' (hx' : x' < xVal),
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (y : Data r) (phase' remNew ccNew : ℕ) (hb : y.Bounded w)
    (hy_pres : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      y.regs reg = (x.set C.rTmp0 t.val).regs reg)
    (hy_sc : ∀ j : Fin 11, j.val < 5 ∨ j.val = 7 →
      y.regs (C.scalar j) = (x.set C.rTmp0 t.val).regs (C.scalar j))
    (hy_ph : y.regs C.rPhase = phase') (hy_cc : y.regs C.rClearCur = ccNew)
    (hy_tab : ∀ a < shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal, y.mem a = x.mem a)
    (hy_out : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → y.mem a = x.mem a)
    (hbody : (phase' = 0 ∧ ∀ a, shadowBase + B.tableWords Lc Lf ≤ a →
        a < shadowBase + B.extraWords Lc Lf → y.mem a = 0) ∨
      (phase' = 1 ∧ ∃ (evalD : Data (B.nRegs t)) (pc : ℕ),
        let emb := C.scr ∘ bankEmb B t
        evalD.Bounded (B.cMax * (k + 1)) ∧ pc < (B.prog t).length ∧
        remNew ≤ 2 ^ (B.cMax * (k + 1)) ∧
        y.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc ∧
        y.regs (emb (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
        (∀ j : Fin (B.nRegs t), y.regs (emb (Fin.castAdd 16 j)) = evalD.regs j) ∧
        (∀ a < 2 ^ (B.cMax * (k + 1)),
          y.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) ∧
        (∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → y.mem a = 0) ∧
        ∃ finalS, Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remNew ∧
          step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩)) ∨
      (phase' = 2 ∧ ccNew < 2 ^ (B.cMax * (k + 1)) ∧
        y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
          B.subOps t k ⟨xVal, hx_lt⟩ ∧
        (∀ a < ccNew, y.mem (shadowBase + B.tableWords Lc Lf + a) = 0) ∧
        ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → y.mem a = 0)) :
    ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal phase' remNew ccNew) y := by
  have ⟨hp1', hp2', hp3'⟩ :=
    cursorPrev_of_mem_tab B shadowBase Lc Lf hx_lt hy_tab hprev1 hprev2 hprev3
  have hs (j : Fin 11) (hj : j.val < 5 ∨ j.val = 7 := by decide) :
      y.regs (C.scalar j) = x.regs (C.scalar j) :=
    (hy_sc j hj).trans (Function.update_of_ne (C.scalar_inj (Fin.ne_of_val_ne (by omega))) _ _)
  exact cursorInv_active_mk ctx hb hsb hlc hlf hw henv
    (fun a ha => (hy_out a ha).trans (hx_out a ha))
    (fun reg h1 h2 => (hy_pres reg h1 h2).trans (Function.update_of_ne (h1 8).symm _ _))
    ((hs 7).trans hd0) ((hs 0).trans ht') ((hs 1).trans hx_k) ((hs 2).trans hx_x)
    ((hs 3).trans hx_pk) ((hs 4).trans hx_sl) hy_ph hy_cc hk hx_lt hp1' hp2' hp3' hbody

/-- Bounded execution and `CursorInv` step for `cursorPhase1Aux`. -/
theorem cursorPhase1Aux_execBounded {qTab r w L shadowBase Lc Lf ticksLeft : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {initMem : ℕ → ℕ}
    (m : ℕ) (hm : m ≤ qTab) (hlt : t.val < m) {x : Data r}
    (hx : ctx.inv initMem ticksLeft x)
    (hx_done : x.regs C.rDone = 0) (hx_ph : x.regs C.rPhase = 1) (hx_t : x.regs C.rT = t.val) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase1Aux B C m hm) x y (6 * (B.prog t).length + 3 * m + 31) ∧
      ticksLeft' + 1 ≤ ticksLeft ∧
      ctx.inv initMem ticksLeft' y := by
  dsimp only [CursorCtx.inv, CursorInv] at hx
  rcases hx with ⟨hb, hsb, hlc, hlf, hw, henv, hx_out, ⟨hd1, _⟩ | ⟨hd0, t', k, xVal, ph', rem',
    cc', ht', hx_k, hx_x, hx_pk, hx_sl, hph', hx_cc, hk, hx_lt, rfl, hprev1, hprev2, hprev3,
    hbody⟩⟩
  · omega
  obtain ⟨rfl, rfl⟩ : t = t' ∧ ph' = 1 := ⟨Fin.ext (hx_t.symm.trans ht'), hph'.symm.trans hx_ph⟩
  rcases hbody with ⟨h0, _⟩ | ⟨_, evalD, pc, hbd, hpc, hrem', hx_pc, hx_h0, hx_regs, hx_scr,
      hx_above, finalS, hruns, hhalt⟩ | ⟨h2, _⟩
  · exact absurd h0 (by decide)
  · let x₁ := x.set C.rTmp0 t.val
    have hx₁_sc (j : Fin 11) (hj : j.val ≠ 8 := by decide) :=
      Function.update_of_ne (C.scalar_inj (Fin.ne_of_val_ne (i := j) (j := 8) hj)) t.val x.regs
    have hx₁_env : x₁.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env := funext fun u =>
      (Function.update_of_ne (C.scalar_ne_env 8 u).symm _ _).trans (congrFun henv u)
    have hx₁_scr (k' : Fin B.buildScr) :=
      Function.update_of_ne (C.scalar_ne_scr 8 k').symm t.val x.regs
    have htab_le := B.tableOffset_add_le Lc Lf t
    have hpfx_lt := prefixIndex_lt hk hx_lt
    let mk := cursorPhase1_mkInv ctx hsb hlc hlf hw henv hx_out hd0 ht' hx_k hx_x hx_pk hx_sl hk
      hx_lt hprev1 hprev2 hprev3
    rcases rem' with _ | rem''
    · obtain ⟨y, hy_sub, hy_cc, hy_ph, hy_mem, hy_pres, hy_sc, hex⟩ := cursorPhase1_haltDisp ctx t k
        xVal hk hx_lt hbd hruns hhalt hx₁_env ((hx₁_sc 3).trans hx_pk) ((hx₁_sc 2).trans hx_x)
        ((hx₁_scr _).trans hx_pc) ((hx₁_scr _).trans hx_h0) fun j => (hx₁_scr _).trans (hx_regs j)
      have hy_ex := cursorPhase1Aux_dispatch B C ctx.hq hx_t hy_sub m hm hlt
      have hne_tab {a} (ha : a ≠ shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) :
          y.mem a = x.mem a := hy_mem ▸ Function.update_of_ne ha (B.subOps t k ⟨xVal, hx_lt⟩) x₁.mem
      exact ⟨y, _, Nat.add_right_comm _ 31 (3 * m) ▸ hy_ex, by
        simp only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
          Nat.one_ne_zero, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
        omega, mk y 2 0 0 (hy_ex.bounded hb) hy_pres hy_sc hy_ph hy_cc
          (fun _ ha => hne_tab (by omega)) (fun _ ha => hne_tab (by rcases ha with h | h <;> omega))
          (Or.inr (Or.inr ⟨rfl, Nat.two_pow_pos _, by rw [hy_mem, Function.update_self], fun _ ha =>
            absurd ha (Nat.not_lt_zero _), fun _ ha1 ha2 =>
              (hne_tab (by omega)).trans (hx_above _ ha1 ha2)⟩))⟩
    · have hscr := B.scrSlice_le_extraWords Lc Lf hk
      let hbScr := (Nat.add_assoc shadowBase (B.tableWords Lc Lf) _).symm ▸
        Nat.add_le_add_left hscr.2 shadowBase
      obtain ⟨s', y, hy_sub, hs'_bdd, hs'_pc, hs'_runs, hy_scr, hy_out, hy_pc, hy_h0, hy_regs,
          hy_pres⟩ := cursorPhase1_nextDisp ctx t k xVal rem'' hx_lt hbd hpc hruns hhalt
        (hbScr.trans ctx.hle) (hbScr.trans_lt ctx.hfit) hx₁_env ((hx₁_scr _).trans hx_pc)
        ((hx₁_scr _).trans hx_h0) (fun j => (hx₁_scr _).trans (hx_regs j)) hx_scr
      have hy_ex := cursorPhase1Aux_dispatch B C ctx.hq hx_t hy_sub m hm hlt
      let hs (j : Fin 11) := hy_pres _ fun k' => (C.scalar_ne_scr j k').symm
      exact ⟨y, _, Nat.add_right_comm _ 31 (3 * m) ▸ hy_ex, by
        simp only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
          Nat.one_ne_zero]
        omega, mk y 1 rem'' cc' (hy_ex.bounded hb) (fun _ _ => hy_pres _) (fun j _ => hs j)
          ((hs 5).trans ((hx₁_sc 5).trans hph')) ((hs 6).trans ((hx₁_sc 6).trans hx_cc))
          (fun a ha => hy_out a (Or.inl (by omega))) (fun _ ha => hy_out _ (ha.elim
            (fun h => Or.inl (by omega)) fun h => Or.inr (((Nat.add_assoc shadowBase
              (B.tableWords Lc Lf) _).symm ▸ Nat.add_le_add_left (Nat.add_le_add_left hscr.1 _)
              shadowBase).trans h))) (Or.inr (Or.inl ⟨rfl, s'.data, s'.pc, hs'_bdd, hs'_pc,
            by omega, hy_pc, hy_h0, hy_regs, hy_scr, fun a ha1 ha2 => (hy_out a (Or.inr ha1)).trans
            (hx_above a ha1 ha2), finalS, hs'_runs, hhalt⟩))⟩
  · exact absurd h2 (by decide)

end Cslib.DataStructure.WordRAM.FourRussians
