/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce.Code
public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Micro-Operation Specifications and Deterministic Structured Lifting

Proves bounded-access exact execution specifications for the `3`-register micro-operations
(`clearScratch_execBoundedExact`, `loadReg_r0_execBoundedExact`, `loadReg_r1_execBoundedExact`,
`storeReg_r0_execBoundedExact`, `storeAndClear_exec`, `translateAddr_execBoundedExact`,
`loadCond_execBoundedExact`, `initBase_execBoundedExact`, and `compileOp_execBoundedExact`) and
establishes deterministic structured lifting (`compileCode_execBoundedExact`,
`compileCode_execBounded`, `compileCode_execWithin_succ_width`, `reduceCode_execBounded`,
`reduceCode_executes`, `reduceCode_executes_of_bitSpace`, and `reduceCode_executes_succ_width`).

## Main results

* `Cslib.WordRAM.Op.BoundedAccess.of_bounded`: data operations satisfy `Op.BoundedAccess (2 ^ w)`
  when all register values fit in `w` bits.
* `Cslib.WordRAM.RegisterReduce.compileCode_execBoundedExact`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execWithin_succ_width`: deterministic structured
  simulation with explicit `targetBound` certificate.
* `Cslib.WordRAM.RegisterReduce.reduceCode_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_succ_width`: standalone deterministic theorems
  for structured `reduceCode` and both no-headroom corollaries.
-/

public section

namespace Cslib.WordRAM

/-- Data operations satisfy `Op.BoundedAccess (2 ^ w)` whenever all register values fit in `w`
bits. -/
theorem Op.BoundedAccess.of_bounded {B : Basis} {r w : ℕ} {o : Op B r}
    {x : Data r} (hx : x.Bounded w) : o.BoundedAccess (2 ^ w) x := by
  cases o with
  | const | copy | alu => trivial
  | load _ addr | store addr _ => exact hx.1 addr

end Cslib.WordRAM

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

section Compile

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-! ## §4. Micro-operation execution specifications -/

private theorem ebConst {w' L' : ℕ} (d : Fin 3) {v : ℕ} (x : Data 3) (h : Fits w' v) :
    ExecBoundedExact (B := B) w' L' (.op (.const d v)) x (x.set d v) 1 :=
  ExecBoundedExact.op (o := .const d v) trivial (Data.put_of_fits h)

private theorem slotAddr_seq {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) (dst : Fin 3)
    (hd : dst ≠ rBase) (op3 : Op B 3) (t : Data 3)
    (hb3 : op3.BoundedAccess (targetBound base slots L)
      ((embWith base off slots door v0 v1 x).set dst (base + off + j.val)))
    (he3 : op3.eval w'
      ((embWith base off slots door v0 v1 x).set dst (base + off + j.val)) = some t) :
    ExecBoundedExact w' (targetBound base slots L)
      (.seq (.op (.const dst (off + j.val))) (.seq (.op (addOp φ dst dst rBase)) (.op op3)))
      (embWith base off slots door v0 v1 x) t 3 := by
  let s := embWith base off slots door v0 v1 x
  have h1 := ebConst (B := B) (L' := targetBound base slots L) dst s (hlay.slot_off_fits j)
  have hadd : (addOp φ dst dst rBase).eval w' (s.set dst (off + j.val)) =
      some (s.set dst (base + off + j.val)) := by
    have h := eval_addOp φ dst dst rBase (s.set dst (off + j.val)) (by
      simp only [Data.set_regs, Function.update_self, Function.update_of_ne hd.symm]
      rw [Nat.add_comm]
      exact hlay.slot_addr_fits j)
    rw [show (s.set dst (off + j.val)).regs dst + (s.set dst (off + j.val)).regs rBase =
      base + off + j.val by
      simp only [Data.set_regs, Function.update_self, Function.update_of_ne hd.symm,
        show s.regs rBase = base from rfl]
      omega] at h
    simpa only [Data.set, Function.update_idem] using h
  exact h1.seq ((ExecBoundedExact.op (o := addOp φ dst dst rBase) trivial hadd).seq
    (ExecBoundedExact.op hb3 he3))

theorem clearScratch_execBoundedExact {w' L' base off slots door v0 v1 : ℕ} (x : Data r) :
    ExecBoundedExact (B := B) w' L' clearScratch (embWith base off slots door v0 v1 x)
      (emb base off slots door x) 2 := by
  have h1 := ebConst (B := B) (w' := w') (L' := L') r0
    (embWith base off slots door v0 v1 x) (fits_zero w')
  have h2 := ebConst (B := B) (w' := w') (L' := L') r1
    (embWith base off slots door 0 v1 x) (fits_zero w')
  rw [set_embWith_r0] at h1
  rw [set_embWith_r1] at h2
  exact h1.seq h2

theorem loadReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r0)
      (embWith base off slots door v0 v1 x) (embWith base off slots door (x.regs j) v1 x) 3 :=
  slotAddr_seq φ hlay x j r0 (by decide) (.load r0 r0) _
    (by
      rw [set_embWith_r0]
      exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r0, Op.eval_load]
      simp only [embWith, Matrix.cons_val_zero, embMem_slot hlay.off_add_le]
      exact congrArg some (set_embWith_r0 x))

theorem loadReg_r1_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r1)
      (embWith base off slots door v0 v1 x) (embWith base off slots door v0 (x.regs j) x) 3 :=
  slotAddr_seq φ hlay x j r1 (by decide) (.load r1 r1) _
    (by
      rw [set_embWith_r1]
      exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r1, Op.eval_load]
      simp only [embWith, Matrix.cons_val_one, Matrix.cons_val_zero, embMem_slot hlay.off_add_le]
      exact congrArg some (set_embWith_r1 x))

theorem storeReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (storeReg φ off j r0 r1)
      (embWith base off slots door v0 v1 x)
      (embWith base off slots door v0 (base + off + j.val) (x.set j v0)) 3 :=
  slotAddr_seq φ hlay x j r1 (by decide) (.store r1 r0) _
    (by
      rw [set_embWith_r1]
      exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r1]
      exact congrArg some (Data.ext rfl (embMem_update_slot hlay.off_add_le x j v0)))

/-- Store scratch `r0` into virtual register `d` and clear both scratch registers (`5` steps). -/
theorem storeAndClear_exec {w' base off slots door v v1' L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (d : Fin r) :
    ExecBoundedExact w' (targetBound base slots L)
      (.seq (storeReg φ off d r0 r1) clearScratch)
      (embWith base off slots door v v1' x) (emb base off slots door (x.set d v)) 5 :=
  (storeReg_r0_execBoundedExact φ hlay x d).seq (clearScratch_execBoundedExact _)

theorem translateAddr_execBoundedExact {w' base off slots door a v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (ha : a < L) :
    ∃ v1' n, n ≤ 4 ∧ ExecBoundedExact w' (targetBound base slots L) (translateAddr φ slots)
      (embWith base off slots door a v1 x)
      (embWith base off slots door (shiftAddr base slots a) v1' x) n := by
  by_cases hlt : a < base
  · refine ⟨v1, 1, by decide, ?_⟩
    rw [shiftAddr_lt hlt]
    exact ExecBoundedExact.branch_pos hlt .skip
  · have hge : base ≤ a := Nat.le_of_not_lt hlt
    refine ⟨slots, 4, le_rfl, ?_⟩
    rw [shiftAddr_ge hge]
    let x1 := embWith base off slots door a slots x
    have h1 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r1 slots))
        (embWith base off slots door a v1 x) x1 1 := by
      simpa only [set_embWith_r1] using ebConst r1 (embWith base off slots door a v1 x)
        hlay.slots_fits
    have hadd : (addOp φ r0 r0 r1).eval w' x1 =
        some (embWith base off slots door (a + slots) slots x) := by
      simpa only [x1, set_embWith_r0, show x1.regs r0 = a from rfl,
        show x1.regs r1 = slots from rfl] using eval_addOp φ r0 r0 r1 x1 (hlay.addr_fits a ha hge)
    exact ExecBoundedExact.branch_neg hlt
      (h1.seq (ExecBoundedExact.op (o := addOp φ r0 r0 r1) trivial hadd))

theorem loadCond_execBoundedExact {w' base off slots door L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (t : Cond r) (x : Data r) :
    ExecBoundedExact w' (targetBound base slots L) (loadCond φ off t)
      (emb base off slots door x) (embCond base off slots door t x) 6 :=
  (loadReg_r0_execBoundedExact φ hlay x (condRegs t).1).seq
    (loadReg_r1_execBoundedExact φ hlay x (condRegs t).2)

theorem initBase_execBoundedExact {w' L' : ℕ} (input : List ℕ) (r' : ℕ)
    (hfit : Fits w' (input.length + 1)) :
    ExecBoundedExact (B := B) w' (max 1 L') (initBase φ) (.init input)
      (emb (r := r') (input.length + 1) 0 r' 0 (.init input)) initBaseSteps := by
  let x0 : Data 3 := .init input
  have hx1 := ebConst (B := B) (L' := max 1 L') r0 x0 (fits_zero w')
  have hx2 : ExecBoundedExact (B := B) w' (max 1 L') (.op (.load rBase r0)) (x0.set r0 0)
      ((x0.set r0 0).set rBase input.length) 1 :=
    ExecBoundedExact.op (o := .load rBase r0) (by simp [Op.BoundedAccess]) (by simp [x0, Data.init])
  have hx3 := ebConst (B := B) (L' := max 1 L') r1 ((x0.set r0 0).set rBase input.length)
    (hfit.of_le (Nat.succ_le_succ (Nat.zero_le _)))
  rw [show ((x0.set r0 0).set rBase input.length).set r1 1 = ⟨![0, 1, input.length], x0.mem⟩ from
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl] at hx3
  have hadd : (addOp φ rBase rBase r1).eval w' ⟨![0, 1, input.length], x0.mem⟩ =
      some (embWith (r := r') (input.length + 1) 0 r' 0 0 1 (.init input)) := by
    have h := eval_addOp φ rBase rBase r1 ⟨![0, 1, input.length], x0.mem⟩ hfit
    exact h.trans (congrArg some (Data.ext (funext fun i => by fin_cases i <;> rfl)
      (embMem_init input).symm))
  exact hx1.seq (hx2.seq (hx3.seq ((ExecBoundedExact.op (o := addOp φ rBase rBase r1) trivial
    hadd).seq (clearScratch_execBoundedExact (.init input)))))

private theorem loadAluArgs_exec {w' base off slots door L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) :
    ∀ (k : ℕ), k ≤ 2 → ∀ (as : Fin k → Fin r),
      ∃ n0 u0 u1, n0 ≤ 6 ∧
        ExecBoundedExact w' (targetBound base slots L) (loadAluArgs φ off k as)
          (emb base off slots door x) (embWith base off slots door u0 u1 x) n0 ∧
        ∀ i : Fin k, (if i.val = 0 then u0 else u1) = x.regs (as i)
  | 0, _, _ => ⟨0, 0, 0, by decide, .skip, fun i => nomatch i⟩
  | 1, _, as => ⟨3, x.regs (as 0), 0, by decide,
      loadReg_r0_execBoundedExact φ hlay x (as 0), fun i => by
        fin_cases i
        rfl⟩
  | 2, _, as => ⟨6, x.regs (as 0), x.regs (as 1), le_rfl,
      (loadReg_r0_execBoundedExact φ hlay x (as 0)).seq
        (loadReg_r1_execBoundedExact φ hlay x (as 1)),
      fun i => by fin_cases i <;> rfl⟩

private theorem compileOp_alu_exec (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) {x : Data r} {v : ℕ}
    (hf : B.interp w f (x.regs ∘ args) = some v) (hv : Fits w v) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileAlu φ subWidth off f d args)
      (emb base off slots door x) (emb base off slots door (x.set d v)) n := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let argReg : Fin (B.Arity f) → Fin 3 := fun i => if i.val = 0 then r0 else r1
  obtain ⟨n0, u0, u1, hn0, hl, hu⟩ := loadAluArgs_exec φ hlay x (B.Arity f) (hArity f) args
    (door := door)
  have hcomp : ((embWith base off slots door u0 u1 x).regs ∘ argReg) = x.regs ∘ args := by
    funext i
    have hi := hu i
    dsimp only [argReg, Function.comp_apply]
    split_ifs at hi ⊢ <;> exact hi
  have hstep : ∃ n1 v1', n1 ≤ 3 ∧
      ExecBoundedExact w' L'
        (if subWidth && decide (B.ReadsWidth f) then
          .seq (.op (.alu f r0 argReg)) (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
        else .op (.alu f r0 argReg))
        (embWith base off slots door u0 u1 x) (embWith base off slots door v v1' x) n1 := by
    by_cases hsw : subWidth = true ∧ B.ReadsWidth f
    · rcases hsw with ⟨rfl, hr⟩
      obtain ⟨hv_eq, hf'⟩ := hw rfl f (x.regs ∘ args) v hr hf
      subst v
      have ha : ExecBoundedExact (w + 1) L' (.op (.alu f r0 argReg))
          (embWith base off slots door u0 u1 x) (embWith base off slots door (w + 1) u1 x) 1 :=
        ExecBoundedExact.op (o := .alu f r0 argReg) trivial (by
          rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_self _),
            set_embWith_r0])
      have hb := ebConst (B := B) (L' := L') r1 (embWith base off slots door (w + 1) u1 x)
        (fits_one (Nat.succ_ne_zero w))
      rw [set_embWith_r1] at hb
      have hs := eval_subOp φ r0 r0 r1 (embWith base off slots door (w + 1) 1 x)
        (by simp [embWith]) (by simpa [embWith] using hv.mono (Nat.le_succ w))
      rw [set_embWith_r0] at hs
      refine ⟨3, 1, le_rfl, ?_⟩
      simpa [w', targetWidth, hr] using ha.seq (hb.seq (ExecBoundedExact.op
        (o := subOp φ r0 r0 r1) trivial (by
          simpa only [embWith, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
            using hs)))
    · have hflag : (subWidth && decide (B.ReadsWidth f)) = false := by cases subWidth <;> simp_all
      have hf' : B.interp w' f (x.regs ∘ args) = some v := by
        cases subWidth
        · exact hf
        · exact B.interp_mono_of_not_readsWidth f (fun hr => hsw ⟨rfl, hr⟩) (Nat.le_succ w) hf hv
      refine ⟨1, u1, by decide, ?_⟩
      rw [hflag]
      exact ExecBoundedExact.op (o := .alu f r0 argReg) trivial (by
        rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_targetWidth hv),
          set_embWith_r0])
  obtain ⟨n1, v1', hn1, he1⟩ := hstep
  refine ⟨n0 + (n1 + 5), ?_, hl.seq (he1.seq (storeAndClear_exec φ hlay x d))⟩
  simp only [dilation]
  omega

theorem compileOp_execBoundedExact (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {o : Op B r} {x y : Data r} (hb : o.BoundedAccess L x) (ho : o.eval w x = some y) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileOp φ subWidth off slots o)
      (emb base off slots door x) (emb base off slots door y) n := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    have hc := ebConst (B := B) (w' := w') (L' := L') r0 (emb base off slots door x)
      (fits_targetWidth (subWidth := subWidth) hv)
    rw [emb, set_embWith_r0] at hc
    exact ⟨6, by decide, hc.seq (storeAndClear_exec φ hlay x d)⟩
  | copy d s =>
    cases ho
    exact ⟨8, by decide, (loadReg_r0_execBoundedExact φ hlay x s).seq
      (storeAndClear_exec φ hlay x d)⟩
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact compileOp_alu_exec φ hArity hw hlay f d args hf hv
  | load d a =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0) (door := door)
    have hld : ExecBoundedExact (B := B) w' L' (.op (.load r0 r0))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) v1' x)
        (embWith base off slots door (x.mem (x.regs a)) v1' x) 1 :=
      ExecBoundedExact.op (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb)
        (by
          rw [Op.eval_load]
          simp only [embWith, embMem_shiftAddr, Matrix.cons_val_zero]
          exact congrArg some (set_embWith_r0 x))
    refine ⟨3 + (nt + (1 + 5)), ?_,
      (loadReg_r0_execBoundedExact φ hlay x a).seq (ht.seq (hld.seq
        (storeAndClear_exec φ hlay x d)))⟩
    simp only [dilation]
    omega
  | store a s =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0) (door := door)
    have hst : ExecBoundedExact (B := B) w' L' (.op (.store r0 r1))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s)
          (x.write (x.regs a) (x.regs s))) 1 := by
      simpa [embWith, Data.write, embMem_update_shiftAddr] using
        ExecBoundedExact.op (B := B) (w := w') (L := L') (o := .store r0 r1)
          (x := embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
          (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb) rfl
    refine ⟨3 + (nt + (3 + (1 + 2))), ?_,
      (loadReg_r0_execBoundedExact φ hlay x a).seq
        (ht.seq ((loadReg_r1_execBoundedExact φ hlay x s).seq
          (hst.seq (clearScratch_execBoundedExact _))))⟩
    simp only [dilation] at hnt ⊢
    omega

/-! ## §5. Structured deterministic execution lifting -/

private def CompileCodeInv (subWidth : Bool) (w base off slots door L : ℕ)
    (c : Code B r) (x y : Data r) (n : ℕ) : Prop :=
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let lb (t : Cond r) (b : Code B r) :=
    compiledLoopBody φ off t (compileCode φ subWidth off slots b)
  (∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
    (emb base off slots door x) (emb base off slots door y) n') ∧
  (∀ t b, c = .loop t b → ∃ m', m' + 8 ≤ dilation * n ∧
    ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
      (embCond base off slots door t x) (embCond base off slots door t y) m') ∧
  (∀ t b, c = .loopUntil t b → ∃ m', m' + 8 ≤ dilation * n ∧
    ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
      (embCond base off slots door t x) (embCond base off slots door t y) m')

private theorem compileCodeInv_nonLoop {subWidth : Bool} {w base off slots door L : ℕ}
    {c : Code B r} {x y : Data r} {n : ℕ}
    (h1 : ∃ n' ≤ dilation * n,
      ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
        (compileCode φ subWidth off slots c) (emb base off slots door x)
        (emb base off slots door y) n')
    (hnl : ∀ t b, c ≠ .loop t b) (hnu : ∀ t b, c ≠ .loopUntil t b) :
    CompileCodeInv φ subWidth w base off slots door L c x y n :=
  ⟨h1, fun t b hc => absurd hc (hnl t b), fun t b hc => absurd hc (hnu t b)⟩

private theorem compileCodeInv_loop {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {t : Cond r} {b : Code B r} {x y : Data r} {n m' : ℕ} (hm : m' + 8 ≤ dilation * n)
    (he : ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (.loop (condOp t) (compiledLoopBody φ off t (compileCode φ subWidth off slots b)))
      (embCond base off slots door t x) (embCond base off slots door t y) m') :
    CompileCodeInv φ subWidth w base off slots door L (.loop t b) x y n := by
  refine ⟨⟨6 + (m' + 2), by omega,
    (loadCond_execBoundedExact φ hlay t x).seq (he.seq (clearScratch_execBoundedExact y))⟩,
    fun _ _ hc => ?_, by simp⟩
  cases hc
  exact ⟨m', hm, he⟩

private theorem compileCodeInv_loopUntil {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {t : Cond r} {b : Code B r} {x y : Data r} {n m' : ℕ} (hm : m' + 8 ≤ dilation * n)
    (he : ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (.loopUntil (condOp t) (compiledLoopBody φ off t (compileCode φ subWidth off slots b)))
      (embCond base off slots door t x) (embCond base off slots door t y) m') :
    CompileCodeInv φ subWidth w base off slots door L (.loopUntil t b) x y n := by
  refine ⟨⟨6 + (m' + 2), by omega,
    (loadCond_execBoundedExact φ hlay t x).seq (he.seq (clearScratch_execBoundedExact y))⟩,
    by simp, fun _ _ hc => ?_⟩
  cases hc
  exact ⟨m', hm, he⟩

/-- Lift a bounded exact structured execution to `Code B 3` with step dilation at most `14` and
explicit target address bound `targetBound base slots L`. -/
theorem compileCode_execBoundedExact (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ∃ n' ≤ dilation * n, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) n' := by
  suffices H : ∀ {c : Code B r} {x y : Data r} {n : ℕ}, ExecBoundedExact w L c x y n →
      CompileCodeInv φ subWidth w base off slots door L c x y n from (H h).1
  intro c x y n h
  induction h with
  | skip => exact compileCodeInv_nonLoop φ ⟨0, le_rfl, .skip⟩ (by simp) (by simp)
  | op hb ho =>
    obtain ⟨n', hn', he⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) hb ho
    exact compileCodeInv_nonLoop φ ⟨n', by simpa using hn', he⟩ (by simp) (by simp)
  | seq _ _ ih1 ih2 =>
    obtain ⟨n1, hn1, h1⟩ := ih1.1
    obtain ⟨n2, hn2, h2⟩ := ih2.1
    refine compileCodeInv_nonLoop φ ⟨n1 + n2, ?_, h1.seq h2⟩ (by simp) (by simp)
    simp only [dilation] at *
    omega
  | @branch_pos t _ _ a _ _ ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    refine compileCodeInv_nonLoop φ ⟨6 + (2 + n' + 1), ?_,
      (loadCond_execBoundedExact φ hlay t a).seq
        (.branch_pos ((condOp_holds base off slots door t a).mpr ht)
          ((clearScratch_execBoundedExact a).seq h'))⟩ (by simp) (by simp)
    simp only [dilation] at *
    omega
  | @branch_neg t _ _ a _ _ ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    refine compileCodeInv_nonLoop φ ⟨6 + (2 + n' + 2), ?_,
      (loadCond_execBoundedExact φ hlay t a).seq
        (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)
          ((clearScratch_execBoundedExact a).seq h'))⟩ (by simp) (by simp)
    simp only [dilation] at *
    omega
  | @loop_exit t b a ht =>
    exact compileCodeInv_loop φ hlay (by decide)
      (.loop_exit (mt (condOp_holds base off slots door t a).mp ht))
  | @loop_iter t b a _ _ n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.1 t b rfl
    exact compileCodeInv_loop φ hlay
      (by
        simp only [dilation] at *
        omega)
      (ExecBoundedExact.loop_iter ((condOp_holds base off slots door t a).mpr ht)
        ((clearScratch_execBoundedExact a).seq (hb.seq (loadCond_execBoundedExact φ hlay t _))) hl)
  | @loopUntil_exit t b a ht =>
    exact compileCodeInv_loopUntil φ hlay (by decide)
      (.loopUntil_exit ((condOp_holds base off slots door t a).mpr ht))
  | @loopUntil_iter t b a _ _ n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.2 t b rfl
    exact compileCodeInv_loopUntil φ hlay
      (by
        simp only [dilation] at *
        omega)
      (ExecBoundedExact.loopUntil_iter (mt (condOp_holds base off slots door t a).mp ht)
        ((clearScratch_execBoundedExact a).seq (hb.seq (loadCond_execBoundedExact φ hlay t _))) hl)

/-- Lift a bounded structured execution within budget `T` to `Code B 3` within `14 * T` and target
address frontier `targetBound base slots L`. -/
theorem compileCode_execBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L T : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} (h : ExecBounded w L c x y T) :
    ExecBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨n', hn', he'⟩ := compileCode_execBoundedExact φ hArity hw hlay he
  exact ⟨n', hn'.trans (Nat.mul_le_mul_left _ hn), he'⟩

/-- Unconditional deterministic structured lifting at word width `w + 1`, assuming
`WidthSuccSpec B w` and `x.Bounded w` (requiring no address bound on the source run). -/
theorem compileCode_execWithin_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w base off slots door T : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x y : Data r} (hx : x.Bounded w) (h : ExecWithin w c x y T) :
    ExecWithin (w + 1) (compileCode φ true off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  exact (compileCode_execBounded φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots)
    ⟨n, hn, ExecBoundedExact.of_exec_bounded hx he⟩).toExecWithin

/-! ### Standalone structured execution theorems -/

/-- End-to-end target-frontier-bounded structured execution of the body wrapped by `reduceCode`
(startup `initBase`, compiled `c`, and output reload into `r0`). All accesses stay strictly below
`targetBound (input.length + 1) r L` (which equals `L + r` when `input.length + 1 ≤ L`). -/
theorem reduceCode_execBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ExecBounded (targetWidth subWidth w) (targetBound (input.length + 1) r L)
      (.seq (initBase φ) (.seq (compileCode φ subWidth 0 r c) (loadReg φ 0 out r0)))
      (.init input) (embWith (input.length + 1) 0 r 0 (y.regs out) 0 y)
      (dilation * n + initBaseSteps + 3) := by
  let L' := targetBound (input.length + 1) r L
  have hmax : max 1 L' = L' := max_eq_right <| by
    dsimp only [L', targetBound]
    omega
  have hinit := hmax ▸ initBase_execBoundedExact φ input r (L' := L')
    (hlay.base_add_fits.of_le (Nat.le_add_right _ _))
  obtain ⟨n', hn', hbody⟩ := compileCode_execBoundedExact φ hArity hw hlay (door := 0) h
  have hout := loadReg_r0_execBoundedExact φ hlay y out (door := 0) (v0 := 0) (v1 := 0)
  exact ⟨initBaseSteps + (n' + 3), by omega, hinit.seq (hbody.seq hout)⟩

/-- Run compiled `reduceCode` from `State.init input` on an `L`-bounded source execution (see
`reduceCode_execBounded` for the accompanying `targetBound (input.length + 1) r L` access bound).
-/
theorem reduceCode_executes (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (targetWidth subWidth w) (reduceCode φ subWidth c out)
        (.init input) (y.regs out) n' := by
  obtain ⟨n', hn', he⟩ := reduceCode_execBounded φ hArity hw hlay out h
  exact ⟨n' + 1, by omega, he.toExec.executes r0⟩

/-- No-headroom standalone corollary for structured code under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`) and `2 * r < 2 ^ w` (`2 ≤ w` follows from `out : Fin r` and `hrw`; certifies
source headroom, time, and output; pair `FitsLayout.of_bitSpace` with `reduceCode_execBounded` for
target frontier `S + r`). -/
theorem reduceCode_executes_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S n : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hrw : 2 * r < 2 ^ w)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w S c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes w (reduceCode φ false c out) (.init input) (y.regs out) n' := by
  have hw2 : 2 ≤ w := by
    have := out.isLt
    match w, hrw with
    | 0, _ | 1, _ | _ + 2, _ => omega
  exact reduceCode_executes φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) out h

/-- No-headroom standalone corollary for structured code at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, and `r < 2 ^ w`. -/
theorem reduceCode_executes_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w n : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {c : Code B r} {y : Data r} (out : Fin r)
    (h : Exec w c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (w + 1) (reduceCode φ true c out) (.init input) (y.regs out) n' :=
  reduceCode_executes φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) out
    (ExecBoundedExact.of_exec_bounded (Data.Bounded.init hfit) h)

end Compile

end Cslib.WordRAM.RegisterReduce
