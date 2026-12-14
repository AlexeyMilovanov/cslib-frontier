/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.FourRussians.ExpandResizable
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Constant-Factor Register-Count Reduction for the Resizable Word RAM

Compiles any structured Resizable Word RAM program `c : RCode B r` over any basis `B : Basis` of
maximum arity at most `2` simulating `exactAdditive` (`add` and exact non-underflowing `sub`) down
to `3` physical registers (`Fin 3`), reusing the unified split-point layout (`embMem`, `r0`, `r1`,
`rBase`, `dilation = 14`) from `Cslib.WordRAM.RegisterReduce` and the memory-insertion resize lemmas
(`memInsert_clear_top`, `demonicGrow_memInsert`, `RCode.IsShrinkFree`) from
`Cslib.WordRAM.FourRussians` (`Expand` and `ExpandResizable`).

Every virtual state `x : RData r` with `base ≤ x.frontier` is represented at hardware frontier
`x.frontier + slots` with virtual registers parked in `[base + off, base + off + r)`, caller prefix
`[0, base)` untouched, and active addresses `a ≥ base` shifted to `a + slots`. Single-word `.grow`
expands to `8` instructions and `.shrink` remains `1` instruction, preserving `dilation = 14` on
both static code size and execution (demonic worst-case and randomized expected) instruction counts.

Because `RDemonicExec` / `ExecRCodeDist` do not record a lower bound `base` on intermediate
frontiers, `RDemonicExecAbove w base L_peak` and `ExecRCodeDistAbove w base` strengthen only the
`.shrink` precondition from `1 ≤ x.frontier` to `base < x.frontier`. Two automatic zero-overhead
bridges recover them from plain `RDemonicExec` / `ExecRCodeDist`:
* `of_base_zero` (unconditional whenever `base = 0`), and
* `of_isShrinkFree` (unconditional for any `RCode.IsShrinkFree c` starting at `base ≤ x.frontier`).

## Main definitions

* `Cslib.WordRAM.Resizable.RegisterReduce.embR`, `decodeR`: canonical split-point state embedding
  (with scratch registers `r0 = r1 = 0`) and left inverse shifting `frontier ↦ frontier + slots`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode`: `r → 3` structured Resizable Word RAM
  compiler (reusing `compileOp`, `loadReg`, `storeReg`, `loadCond`, `clearScratch`).
* `Cslib.WordRAM.Resizable.RegisterReduce.RDemonicExecAbove`, `ExecRCodeDistAbove`: demonic and
  distributional execution certificates guaranteeing intermediate frontiers stay `≥ base`.

## Main results

* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode_size_le`,
  `compileRCode_not_readsWidth`: static size bound (`≤ dilation * c.size`) and `¬ReadsWidth`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode_rDemonicExecAbove`,
  `compileRCode_rDemonicExec_base_zero`: deterministic demonic lifting shifting resting and peak
  frontiers by `+ slots` with step factor `dilation = 14`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode_execRCodeDistAbove`,
  `compileRCode_execRCodeDist_base_zero`: distributional lifting (including unbounded
  `loop_geometric`).
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.FourRussians

/-! ## §1. Split-point embedding on `RData` -/

private def embRWith {r : ℕ} (base off slots door v0 v1 : ℕ) (x : RData r) : RData 3 where
  regs := (embWith base off slots door v0 v1 x.toData).regs
  mem := embMem base off slots door x.toData
  frontier := x.frontier + slots

/-- Canonical boundary embedding with scratch registers `r0 = r1 = 0`. -/
@[expose] def embR {r : ℕ} (base off slots door : ℕ) (x : RData r) : RData 3 where
  regs := (emb base off slots door x.toData).regs
  mem := embMem base off slots door x.toData
  frontier := x.frontier + slots

private def embRCond {r : ℕ} (base off slots door : ℕ) (t : Cond r) (x : RData r) : RData 3 :=
  embRWith base off slots door (x.regs (condRegs t).1) (x.regs (condRegs t).2) x

/-- Left inverse decoding a virtual `RData r` from the split-point layout (`frontier - slots`). -/
@[expose] def decodeR {r : ℕ} (base off slots : ℕ) (z : RData 3) : RData r where
  regs := (decode (r := r) base off slots z.toData).regs
  mem := (decode (r := r) base off slots z.toData).mem
  frontier := z.frontier - slots

@[simp] private theorem embRWith_toData {r : ℕ} (base off slots door v0 v1 : ℕ) (x : RData r) :
    (embRWith base off slots door v0 v1 x).toData = embWith base off slots door v0 v1 x.toData :=
  rfl

@[simp] theorem embR_toData {r : ℕ} (base off slots door : ℕ) (x : RData r) :
    (embR base off slots door x).toData = emb base off slots door x.toData := rfl

@[simp] private theorem embRCond_toData {r : ℕ} (base off slots door : ℕ) (t : Cond r)
    (x : RData r) :
    (embRCond base off slots door t x).toData = embCond base off slots door t x.toData := rfl

@[simp] private theorem embRWith_frontier {r : ℕ} (base off slots door v0 v1 : ℕ) (x : RData r) :
    (embRWith base off slots door v0 v1 x).frontier = x.frontier + slots := rfl

@[simp] theorem embR_frontier {r : ℕ} (base off slots door : ℕ) (x : RData r) :
    (embR base off slots door x).frontier = x.frontier + slots := rfl

@[simp] private theorem embRCond_frontier {r : ℕ} (base off slots door : ℕ) (t : Cond r)
    (x : RData r) :
    (embRCond base off slots door t x).frontier = x.frontier + slots := rfl

private theorem decodeR_embRWith {r : ℕ} {base off slots door v0 v1 : ℕ} (hoff : off + r ≤ slots)
    (x : RData r) : decodeR base off slots (embRWith base off slots door v0 v1 x) = x := by
  have hd := decode_embWith (base := base) (off := off) (slots := slots) (door := door)
    (v0 := v0) (v1 := v1) hoff x.toData
  exact RData.ext (congrArg Data.regs hd) (congrArg Data.mem hd) (Nat.add_sub_cancel _ _)

theorem decodeR_embR {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) (x : RData r) :
    decodeR base off slots (embR base off slots door x) = x :=
  decodeR_embRWith hoff x

private theorem embRWith_injective {r : ℕ} {base off slots door v0 v1 : ℕ}
    (hoff : off + r ≤ slots) :
    Function.Injective (embRWith (r := r) base off slots door v0 v1) := fun x y h => by
  have := congrArg (decodeR (r := r) base off slots) h
  rwa [decodeR_embRWith hoff, decodeR_embRWith hoff] at this

theorem embR_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) :
    Function.Injective (embR (r := r) base off slots door) :=
  embRWith_injective hoff

private theorem embRCond_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (t : Cond r) : Function.Injective (embRCond (r := r) base off slots door t) := fun x y h => by
  have := congrArg (decodeR (r := r) base off slots) h
  dsimp only [embRCond] at this
  rwa [decodeR_embRWith hoff, decodeR_embRWith hoff] at this

private theorem condOp_holdsR {r : ℕ} (base off slots door : ℕ) (t : Cond r) (x : RData r) :
    (condOp t).Holds (embRCond base off slots door t x).toData ↔ t.Holds x.toData := by
  cases t <;> rfl

theorem embR_bounded {r w base off slots door : ℕ} {x : RData r}
    (hbase : base ≤ x.frontier) (hdoor : Fits w door) (hfr : Fits w (x.frontier + slots))
    (hx : x.Bounded w) : (embR base off slots door x).Bounded w := by
  refine ⟨emb_bounded (hfr.of_le (by omega)) hdoor hx.1, hfr, fun a ha => ?_⟩
  simp only [embR, embMem, memInsert] at ha ⊢
  have h1 : ¬a < base := by omega
  have h2 : ¬a < base + slots := by omega
  simp only [h1, h2, ↓reduceIte]
  exact hx.zero_above (by omega)

/-! ## §2. Structured `r → 3` compiler for `RCode` -/

private def compileGrow {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (off slots : ℕ)
    (dst : Fin r) : RCode B 3 :=
  .seq (.grow r0)
    (.seq (.op (.const r1 slots))
      (.seq (.op (subOp φ r0 r0 r1))
        (.seq (RCode.ofCode (storeReg φ off dst r0 r1))
          (RCode.ofCode clearScratch))))

private def compileLoopBody {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (off : ℕ)
    (t : Cond r) (body' : RCode B 3) : RCode B 3 :=
  .seq (RCode.ofCode clearScratch) (.seq body' (RCode.ofCode (loadCond φ off t)))

/-- Compile structured `RCode B r` into `RCode B 3` storing virtual registers in
`[base + off, base + off + r)` and shifting addresses `a ≥ base` and `frontier` by `slots`. -/
def compileRCode {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) : RCode B r → RCode B 3
  | .skip => .skip
  | .op o => RCode.ofCode (compileOp φ false off slots o)
  | .grow dst => compileGrow φ off slots dst
  | .shrink => .shrink
  | .rand dst src => RCode.ofCode (compileRand φ off dst src)
  | .seq c₁ c₂ => .seq (compileRCode φ off slots c₁) (compileRCode φ off slots c₂)
  | .branch t pos neg =>
    .seq (RCode.ofCode (loadCond φ off t))
      (.branch (condOp t)
        (.seq (RCode.ofCode clearScratch) (compileRCode φ off slots pos))
        (.seq (RCode.ofCode clearScratch) (compileRCode φ off slots neg)))
  | .loop t body =>
    .seq (RCode.ofCode (loadCond φ off t))
      (.seq (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (RCode.ofCode clearScratch))
  | .loopUntil t body =>
    .seq (RCode.ofCode (loadCond φ off t))
      (.seq (.loopUntil (condOp t)
        (compileLoopBody φ off t (compileRCode φ off slots body)))
        (RCode.ofCode clearScratch))

private theorem rsize_loadAluArgs {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (RCode.ofCode (loadAluArgs φ off k args)).size ≤ 6
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by
    simp [loadAluArgs, loadReg, addOp, RCode.ofCode, RCode.size]

private theorem rsize_compileOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) (o : Op B r) :
    (RCode.ofCode (compileOp φ false off slots o)).size ≤ dilation := by
  cases o with
  | alu f d args =>
    have hc := rsize_loadAluArgs φ off (B.Arity f) args
    simp only [compileOp, compileAlu, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      RCode.ofCode, RCode.size, storeReg, clearScratch, addOp, dilation]
    omega
  | const | copy | load | store =>
    simp [compileOp, loadReg, storeReg, translateAddr, clearScratch, addOp, RCode.ofCode,
      RCode.size, dilation]

/-- Static compiled size of `compileRCode` is at most `dilation = 14` times `c.size`. -/
theorem compileRCode_size_le {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) (c : RCode B r) :
    (compileRCode φ off slots c).size ≤ dilation * c.size := by
  induction c with
  | skip | shrink => simp [compileRCode, RCode.size]
  | op o => simpa [compileRCode, RCode.size] using rsize_compileOp φ off slots o
  | grow | rand =>
    simp [compileRCode, compileGrow, compileRand, loadReg, storeReg, clearScratch, addOp, subOp,
      RCode.ofCode, RCode.size, dilation]
  | seq _ _ ih₁ ih₂ => simp only [compileRCode, RCode.size, dilation] at ih₁ ih₂ ⊢; omega
  | branch _ _ _ ihp ihn =>
    simp only [compileRCode, loadCond, loadReg, clearScratch, addOp, RCode.ofCode, RCode.size,
      dilation] at ihp ihn ⊢
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileRCode, compileLoopBody, loadCond, loadReg, clearScratch, addOp, RCode.ofCode,
      RCode.size, dilation] at ih ⊢
    omega

/-- `compileRCode` introduces no width-reading instructions. -/
theorem compileRCode_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) {c : RCode B r} (h : ¬c.ReadsWidth) :
    ¬(compileRCode φ off slots c).ReadsWidth := by
  have hlc : ∀ t : Cond r, ¬(RCode.ofCode (loadCond φ off t)).ReadsWidth := fun t => by
    rw [RCode.readsWidth_ofCode]
    have hcp := compileCode_not_readsWidth φ (subWidth := false) off slots
      (c := .branch t .skip .skip) (by
      simp [Code.ReadsWidth])
    exact fun hl => hcp (Or.inl hl)
  have hcs : ¬(RCode.ofCode (clearScratch (B := B))).ReadsWidth := by
    simp [RCode.ofCode, RCode.ReadsWidth, clearScratch, Op.ReadsWidth]
  induction c with
  | skip | shrink => exact id
  | op o =>
    rw [compileRCode, RCode.readsWidth_ofCode]
    exact compileCode_not_readsWidth φ off slots (c := .op o) h
  | rand dst src =>
    rw [compileRCode, RCode.readsWidth_ofCode]
    exact compileCode_not_readsWidth φ (subWidth := false) off slots (c := .rand dst src) id
  | grow dst =>
    have hst : ¬(RCode.ofCode (storeReg φ off dst r0 r1)).ReadsWidth := by
      rw [RCode.readsWidth_ofCode]
      have hcp := compileCode_not_readsWidth φ (subWidth := false) off slots
        (c := .op (.const dst 0)) id
      exact fun hs => hcp (Or.inr (Or.inl hs))
    have hsub : ¬(Op.ReadsWidth (subOp φ r0 r0 r1)) := subOp_not_readsWidth φ r0 r0 r1
    rintro (h1 | h2 | h3 | h4 | h5)
    exacts [h1, h2, hsub h3, hst h4, hcs h5]
  | seq _ _ ih₁ ih₂ =>
    rintro (h1 | h2)
    · exact ih₁ (fun hc => h (Or.inl hc)) h1
    · exact ih₂ (fun hc => h (Or.inr hc)) h2
  | branch t _ _ ihp ihn =>
    rintro (h1 | (h2 | h3))
    · exact hlc t h1
    · exact h2.elim hcs (ihp fun hc => h (Or.inl hc))
    · exact h3.elim hcs (ihn fun hc => h (Or.inr hc))
  | loop t _ ih | loopUntil t _ ih =>
    rintro (h1 | (h2 | h3))
    · exact hlc t h1
    · rcases h2 with h2a | (h2b | h2c)
      · exact hcs h2a
      · exact ih h h2b
      · exact hlc t h2c
    · exact hcs h3

/-! ## §4. Lower-bounded execution judgments (`RDemonicExecAbove`, `ExecRCodeDistAbove`) -/

/-- Big-step demonic execution identical to `RDemonicExec w L_peak`, except `.shrink` requires
`base < x.frontier` so the active hardware frontier never drops into the caller prefix `[0, base)`.
Use `of_base_zero` when `base = 0` or `of_isShrinkFree` when `c` contains no `.shrink`. -/
inductive RDemonicExecAbove {B : Basis} {r : ℕ} (w base L_peak : ℕ) :
    RCode B r → RData r → ℕ → (RData r → Prop) → Prop where
  | skip {x P} : x.frontier ≤ L_peak → P x → RDemonicExecAbove w base L_peak .skip x 0 P
  | op {o x y P} : x.frontier ≤ L_peak → evalResizable w o x = some y → P y →
      RDemonicExecAbove w base L_peak (.op o) x 1 P
  | grow {dst x P} : x.frontier + 1 ≤ L_peak → Fits w (x.frontier + 1) →
      (∀ mem', DemonicGrow w x.frontier 1 x.mem mem' →
        P ⟨Function.update x.regs dst x.frontier, mem', x.frontier + 1⟩) →
      RDemonicExecAbove w base L_peak (.grow dst) x 1 P
  | shrink {x P} : x.frontier ≤ L_peak → base < x.frontier →
      P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩ →
      RDemonicExecAbove w base L_peak .shrink x 1 P
  | seq {c₁ c₂ x T₁ T₂ Q P} :
      RDemonicExecAbove w base L_peak c₁ x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove w base L_peak c₂ y T₂ P) →
      RDemonicExecAbove w base L_peak (.seq c₁ c₂) x (T₁ + T₂) P
  | branch_pos {c pos neg x T P} :
      c.Holds x.toData → RDemonicExecAbove w base L_peak pos x T P →
      RDemonicExecAbove w base L_peak (.branch c pos neg) x (T + 1) P
  | branch_neg {c pos neg x T P} :
      ¬c.Holds x.toData → RDemonicExecAbove w base L_peak neg x T P →
      RDemonicExecAbove w base L_peak (.branch c pos neg) x (T + 2) P
  | loop_exit {c body x P} :
      x.frontier ≤ L_peak → ¬c.Holds x.toData → P x →
      RDemonicExecAbove w base L_peak (.loop c body) x 2 P
  | loop_iter {c body x T₁ T₂ Q P} :
      c.Holds x.toData → RDemonicExecAbove w base L_peak body x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove w base L_peak (.loop c body) y T₂ P) →
      RDemonicExecAbove w base L_peak (.loop c body) x (T₁ + 2 + T₂) P
  | loopUntil_exit {c body x P} :
      x.frontier ≤ L_peak → c.Holds x.toData → P x →
      RDemonicExecAbove w base L_peak (.loopUntil c body) x 1 P
  | loopUntil_iter {c body x T₁ T₂ Q P} :
      ¬c.Holds x.toData → RDemonicExecAbove w base L_peak body x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove w base L_peak (.loopUntil c body) y T₂ P) →
      RDemonicExecAbove w base L_peak (.loopUntil c body) x (T₁ + 2 + T₂) P
  | mono {c x T₁ T₂ P Q} :
      RDemonicExecAbove w base L_peak c x T₁ P → T₁ ≤ T₂ → (∀ y, P y → Q y) →
      RDemonicExecAbove w base L_peak c x T₂ Q

namespace RDemonicExecAbove

/-- Forget the intermediate lower bound `base`. -/
theorem toRDemonicExec {B : Basis} {r w base L_peak T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExecAbove w base L_peak c x T P) :
    RDemonicExec w L_peak c x T P := by
  induction h with
  | skip hL hp => exact .skip hL hp
  | op hL he hp => exact .op hL he hp
  | grow hL hf hp => exact .grow hL hf hp
  | shrink hL hb hp => exact .shrink hL (by omega) hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hL hc hp => exact .loop_exit hL hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

/-- Every `RDemonicExec` automatically satisfies `RDemonicExecAbove` at `base = 0`. -/
theorem of_base_zero {B : Basis} {r w L_peak T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) :
    RDemonicExecAbove w 0 L_peak c x T P := by
  induction h with
  | skip hL hp => exact .skip hL hp
  | op hL he hp => exact .op hL he hp
  | grow hL hf hp => exact .grow hL hf hp
  | shrink hL hk hp => exact .shrink hL (by omega) hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hL hc hp => exact .loop_exit hL hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

/-- Any shrink-free execution automatically satisfies `RDemonicExecAbove` for every `base`. -/
theorem of_isShrinkFree {B : Basis} {r w base L_peak T : ℕ} {c : RCode B r}
    (hsf : RCode.IsShrinkFree c) {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec w L_peak c x T P) : RDemonicExecAbove w base L_peak c x T P := by
  induction h with
  | skip hL hp => exact .skip hL hp
  | op hL he hp => exact .op hL he hp
  | grow hL hf hp => exact .grow hL hf hp
  | shrink => cases hsf
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hsf.1) fun y hy => ih₂ y hy hsf.2
  | branch_pos hc _ ih => exact .branch_pos hc (ih hsf.1)
  | branch_neg hc _ ih => exact .branch_neg hc (ih hsf.2)
  | loop_exit hL hc hp => exact .loop_exit hL hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc (ih₁ hsf) fun y hy => ih₂ y hy hsf
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc (ih₁ hsf) fun y hy => ih₂ y hy hsf
  | mono _ hT hPQ ih => exact .mono (ih hsf) hT hPQ

/-- Enlarge the peak frontier bound `L₁ ≤ L₂`. -/
theorem mono_peak {B : Basis} {r w base L₁ L₂ T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (hL : L₁ ≤ L₂) (h : RDemonicExecAbove w base L₁ c x T P) :
    RDemonicExecAbove w base L₂ c x T P := by
  induction h with
  | skip hf hp => exact .skip (hf.trans hL) hp
  | op hf he hp => exact .op (hf.trans hL) he hp
  | grow hf hfit hp => exact .grow (hf.trans hL) hfit hp
  | shrink hf hb hp => exact .shrink (hf.trans hL) hb hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hf hc hp => exact .loop_exit (hf.trans hL) hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hf hc hp => exact .loopUntil_exit (hf.trans hL) hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

end RDemonicExecAbove

/-- Compositional distributional execution identical to `ExecRCodeDist`, with deterministic leaves
given by `RDemonicExecAbove w base L_peak`. -/
inductive ExecRCodeDistAbove {B : Basis} {r : ℕ} (w base : ℕ) :
    RCode B r → RData r → PMF (RData r) → ℝ≥0∞ → ℕ → Prop where
  | of_demonicExecAbove {L_peak n c x y} :
      RDemonicExecAbove w base L_peak c x n (· = y) →
      ExecRCodeDistAbove w base c x (PMF.pure y) n L_peak
  | rand {L_peak dst src x} : x.frontier ≤ L_peak → Fits w (x.regs src) →
      ExecRCodeDistAbove w base (.rand dst src) x
        ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 L_peak
  | mono {L_peak c x μ T T'} :
      ExecRCodeDistAbove w base c x μ T L_peak → T ≤ T' →
      ExecRCodeDistAbove w base c x μ T' L_peak
  | mono_peak {L₁ L₂ c x μ T} :
      L₁ ≤ L₂ → ExecRCodeDistAbove w base c x μ T L₁ → ExecRCodeDistAbove w base c x μ T L₂
  | seq {L_peak : ℕ} {c₁ c₂ : RCode B r} {x : RData r} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ExecRCodeDistAbove w base c₁ x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove w base c₂ y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove w base (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) L_peak
  | branch_pos {L_peak cond pos neg x μ T} :
      cond.Holds x.toData → ExecRCodeDistAbove w base pos x μ T L_peak →
      ExecRCodeDistAbove w base (.branch cond pos neg) x μ (T + 1) L_peak
  | branch_neg {L_peak cond pos neg x μ T} :
      ¬cond.Holds x.toData → ExecRCodeDistAbove w base neg x μ T L_peak →
      ExecRCodeDistAbove w base (.branch cond pos neg) x μ (T + 2) L_peak
  | loop_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      cond.Holds x.toData → ExecRCodeDistAbove w base body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove w base (.loop cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove w base (.loop cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loopUntil_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r}
      {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ¬cond.Holds x.toData → ExecRCodeDistAbove w base body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove w base (.loopUntil cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove w base (.loopUntil cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loop_geometric {L_peak : ℕ} {cond : Cond r} {body : RCode B r} (I Q : RData r → Prop)
      {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
      {x : RData r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z.toData →
        ExecRCodeDistAbove w base body z (μ_body z) (T_body z) L_peak) →
      (∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y) →
      (∀ z, I z → cond.Holds z.toData →
        p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData}) →
      (∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak) →
      Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x →
      ExecRCodeDistAbove w base (.loop cond body) x
        (Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x)
        ((B_body + 2) / p_exit + 2) L_peak

namespace ExecRCodeDistAbove

/-- Forget the intermediate lower bound `base`. -/
theorem toExecRCodeDist {B : Basis} {r w base L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDistAbove w base c x μ T L_peak) :
    ExecRCodeDist w c x μ T L_peak := by
  induction h with
  | of_demonicExecAbove hd => exact .of_demonicExec hd.toRDemonicExec
  | rand hL hf => exact .rand hL hf
  | mono _ hT ih => exact ih.mono hT
  | mono_peak hL _ ih => exact ih.mono_peak hL
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact ih.branch_pos hc
  | branch_neg hc _ ih => exact ih.branch_neg hc
  | loop_iter hc _ _ ih₁ ih₂ => exact ih₁.loop_iter hc ih₂
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact ih₁.loopUntil_iter hc ih₂
  | loop_geometric I Q hp hpt _ hB hinv hpx hfr hx ih =>
    exact .loop_geometric I Q hp hpt ih hB hinv hpx hfr hx

/-- Every `ExecRCodeDist` automatically satisfies `ExecRCodeDistAbove` at `base = 0`. -/
theorem of_base_zero {B : Basis} {r w L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRCodeDistAbove w 0 c x μ T L_peak := by
  induction h with
  | of_demonicExec hd => exact .of_demonicExecAbove (RDemonicExecAbove.of_base_zero hd)
  | rand hL hf => exact .rand hL hf
  | mono _ hT ih => exact ih.mono hT
  | mono_peak hL _ ih => exact ih.mono_peak hL
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact ih.branch_pos hc
  | branch_neg hc _ ih => exact ih.branch_neg hc
  | loop_iter hc _ _ ih₁ ih₂ => exact ih₁.loop_iter hc ih₂
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact ih₁.loopUntil_iter hc ih₂
  | loop_geometric I Q hp hpt _ hB hinv hpx hfr hx ih =>
    exact .loop_geometric I Q hp hpt ih hB hinv hpx hfr hx

/-- Any shrink-free `ExecRCodeDist` automatically satisfies `ExecRCodeDistAbove` for every `base`.
-/
theorem of_isShrinkFree {B : Basis} {r w base L_peak : ℕ} {c : RCode B r}
    (hsf : RCode.IsShrinkFree c) {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c x μ T L_peak) : ExecRCodeDistAbove w base c x μ T L_peak := by
  induction h with
  | of_demonicExec hd => exact .of_demonicExecAbove (RDemonicExecAbove.of_isShrinkFree hsf hd)
  | rand hL hf => exact .rand hL hf
  | mono _ hT ih => exact (ih hsf).mono hT
  | mono_peak hL _ ih => exact (ih hsf).mono_peak hL
  | seq _ _ ih₁ ih₂ => exact (ih₁ hsf.1).seq fun y hy => ih₂ y hy hsf.2
  | branch_pos hc _ ih => exact (ih hsf.1).branch_pos hc
  | branch_neg hc _ ih => exact (ih hsf.2).branch_neg hc
  | loop_iter hc _ _ ih₁ ih₂ => exact (ih₁ hsf).loop_iter hc fun y hy => ih₂ y hy hsf
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact (ih₁ hsf).loopUntil_iter hc fun y hy => ih₂ y hy hsf
  | loop_geometric I Q hp hpt _ hB hinv hpx hfr hx ih =>
    exact .loop_geometric I Q hp hpt (fun z hI hc => ih z hI hc hsf) hB hinv hpx hfr hx

end ExecRCodeDistAbove

/-! ## §5. Primitive lifting helpers -/

private theorem layout_at {r w base off slots L_peak fr : ℕ}
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    (hbase : base ≤ fr) (hfr : fr ≤ L_peak) :
    FitsLayout r w base off slots fr :=
  FitsLayout.of_bound hoff (hfit.of_le (by omega)) (Nat.le_of_lt (hfit.of_le (by omega)))

private theorem lift_eb {B : Basis} {r w L_peak base off slots door v0 v1 v0' v1' n : ℕ}
    {c : Code B 3} {x y : RData r} (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak)
    (hyf : y.frontier = x.frontier)
    (h : ExecBoundedExact w (targetBound base slots x.frontier) c
      (embWith base off slots door v0 v1 x.toData)
      (embWith base off slots door v0' v1' y.toData) n) :
    RDemonicExec w (L_peak + slots) (RCode.ofCode c)
      (embRWith base off slots door v0 v1 x) n (· = embRWith base off slots door v0' v1' y) := by
  have h1 := RDemonicExec.of_execBoundedExact (x := embRWith base off slots door v0 v1 x)
    (L_peak := L_peak + slots) (by simp only [embRWith_frontier]; omega)
    (by rw [embRWith_frontier, targetBound_eq_add_of_le hbase]) h
  exact h1.mono le_rfl fun _ hz => hz.trans (RData.ext rfl rfl (by simp only [embRWith_frontier,
    hyf]))

private theorem lift_storeAndClear {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    (dst : Fin r) {x : RData r} (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak)
    (v v1 : ℕ) :
    RDemonicExec w (L_peak + slots)
      (RCode.ofCode (.seq (storeReg φ off dst r0 r1) clearScratch))
      (embRWith base off slots door v v1 x) 5 (· = embR base off slots door (x.set dst v)) :=
  lift_eb (L_peak := L_peak) (y := x.set dst v) hbase hL rfl
    (storeAndClear_exec φ (layout_at hoff hfit hbase hL) x.toData dst (door := door) (v := v)
      (v1' := v1))

private theorem compileGrow_exec {B : Basis} {r w L_peak base off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    (dst : Fin r) {x : RData r} (hbase : base ≤ x.frontier) (hL : x.frontier + 1 ≤ L_peak)
    {P : RData r → Prop}
    (hp : ∀ mem', DemonicGrow w x.frontier 1 x.mem mem' →
      P ⟨Function.update x.regs dst x.frontier, mem', x.frontier + 1⟩) :
    RDemonicExec w (L_peak + slots) (compileGrow φ off slots dst)
      (embR base off slots door x) dilation
      (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) := by
  have hfg : Fits w (x.frontier + slots + 1) := hfit.of_le (by omega)
  refine (RDemonicExec.grow_seq (by simp only [embR_frontier]; omega) hfg
    fun mem'' hdem'' => ?_).mono (by decide : 1 + (1 + (1 + (3 + 2))) ≤ dilation) fun _ h => h
  have hdem_sh : DemonicGrow w (shiftAddr base slots x.frontier) 1
      (embMem base off slots door x.toData) mem'' := by
    rw [shiftAddr_ge hbase]
    exact hdem''
  obtain ⟨mem', hdem', hmem_eq⟩ := demonicGrow_memInsert hbase hdem_sh
  let xg : RData r := ⟨x.regs, mem', x.frontier + 1⟩
  have hz1 : (⟨Function.update (embR base off slots door x).regs r0 (x.frontier + slots),
      mem'', (embR base off slots door x).frontier + 1⟩ : RData 3) =
      embRWith base off slots door (x.frontier + slots) 0 xg := by
    refine RData.ext (funext fun i => ?_) hmem_eq.symm
      (by simp only [embR_frontier, embRWith_frontier, xg]; omega)
    fin_cases i <;> rfl
  change RDemonicExec _ _ _ ⟨Function.update (embR base off slots door x).regs r0
    (x.frontier + slots), mem'', (embR base off slots door x).frontier + 1⟩ _ _
  rw [hz1]
  let z2 := embRWith base off slots door (x.frontier + slots) slots xg
  let z3 := embRWith base off slots door x.frontier slots xg
  have h2 : RDemonicExec (B := B) w (L_peak + slots) (.op (.const r1 slots))
      (embRWith base off slots door (x.frontier + slots) 0 xg) 1 (· = z2) :=
    (RDemonicExec.const (by simp [xg]; omega) (hfit.of_le (by omega))).mono le_rfl
      fun _ h => h.trans (RData.ext (funext fun i => by fin_cases i <;> rfl) rfl rfl)
  have h3 : RDemonicExec (B := B) w (L_peak + slots) (.op (subOp φ r0 r0 r1)) z2 1 (· = z3) := by
    have hev := eval_subOp (w := w) φ r0 r0 r1 z2.toData (by simp [z2, embRWith, embWith])
      (by simpa [z2, embRWith, embWith, r0, r1] using hfit.of_le (by omega : x.frontier ≤ _))
    refine .op (by simp [z2, xg]; omega) ?_ rfl
    rw [evalResizable_of_boundedAccess (L := 0) (by simp [Op.BoundedAccess, subOp])
      (Nat.zero_le _) hev]
    congr 1
    refine RData.ext (funext fun i => ?_) rfl rfl
    fin_cases i <;> simp [z2, z3, embRWith, embWith, Data.set, r0]
  have h4 := lift_storeAndClear (L_peak := L_peak) φ hoff hfit dst (door := door)
    (by simp only [xg]; omega : base ≤ xg.frontier) (by simp only [xg]; omega) x.frontier slots
  exact (h2.seq_eq (h3.seq_eq h4)).mono le_rfl fun _ hz =>
    ⟨xg.set dst x.frontier, hp mem' hdem', by simp [xg]; omega, hL, hz⟩

private theorem compileShrink_exec {B : Basis} {r w L_peak base off slots door : ℕ}
    {x : RData r} (hL : x.frontier ≤ L_peak) (hgt : base < x.frontier) {P : RData r → Prop}
    (hp : P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩) :
    RDemonicExec (B := B) w (L_peak + slots) .shrink (embR base off slots door x) dilation
      (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) := by
  let ys : RData r := ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩
  refine (RDemonicExec.shrink (by simp only [embR_frontier]; omega)
    (by simp only [embR_frontier]; omega) ?_).mono (by decide) fun _ h => h
  refine ⟨ys, hp, by simp only [ys]; omega, by simp only [ys]; omega,
    RData.ext rfl ?_ (by simp only [ys, embR_frontier]; omega)⟩
  have hc := memInsert_clear_top (base := base) (len := slots) (fr := x.frontier)
    (slotMem base off door x.regs) x.mem hgt
  rw [shiftAddr_ge hgt.le] at hc
  exact hc

private theorem mul_geom_bound_le {B_body p_exit : ℝ≥0∞} :
    ((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2 + 8 ≤
      (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
  rw [add_assoc _ 2 8, mul_add, ← mul_div_assoc (dilation : ℝ≥0∞), mul_add]
  refine add_le_add (ENNReal.div_le_div_right ?_ p_exit) (by norm_num [dilation])
  rw [add_assoc]
  exact add_le_add le_rfl (by norm_num [dilation])

/-! ## §6. Demonic and distributional lifting theorems -/

private theorem lift_loadCond {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {x : RData r} (t : Cond r) (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak) :
    RDemonicExec w (L_peak + slots) (RCode.ofCode (loadCond φ off t))
      (embR base off slots door x) 6 (· = embRCond base off slots door t x) :=
  lift_eb (L_peak := L_peak) hbase hL rfl
    (loadCond_execBoundedExact φ (layout_at hoff hfit hbase hL) t x.toData (door := door))

private theorem lift_clearScratch {B : Basis} {r w base L_peak off slots door : ℕ}
    {x : RData r} (t : Cond r) (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak) :
    RDemonicExec (B := B) w (L_peak + slots) (RCode.ofCode clearScratch)
      (embRCond base off slots door t x) 2 (· = embR base off slots door x) :=
  lift_eb (L_peak := L_peak) hbase hL rfl
    (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
      x.toData (base := base) (off := off) (slots := slots) (door := door)
      (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2))

private theorem demonic_wrapLoop {B : Basis} {r w base L_peak off slots door T' T₀ : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {loopC : RCode B 3} {x₀ : RData r} {Q : RData r → Prop}
    (hb₀ : base ≤ x₀.frontier) (hL₀ : x₀.frontier ≤ L_peak) (hT : T' + 8 ≤ dilation * T₀)
    (hl : RDemonicExec w (L_peak + slots) loopC (embRCond base off slots door t x₀) T'
      (fun z => ∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embRCond base off slots door t y)) :
    RDemonicExec w (L_peak + slots)
      (.seq (RCode.ofCode (loadCond φ off t)) (.seq loopC (RCode.ofCode clearScratch)))
      (embR base off slots door x₀) (dilation * T₀)
      (fun z => ∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) :=
  ((lift_loadCond φ hoff hfit t hb₀ hL₀).seq_eq
    (hl.seq fun _ ⟨y, hyQ, hby, hLy, hz⟩ => by
      subst hz
      exact (lift_clearScratch t hby hLy).mono le_rfl fun _ hze =>
        ⟨y, hyQ, hby, hLy, hze⟩)).mono (by omega) fun _ h => h

private theorem of_loop_eq {B : Basis} {r : ℕ} {t₁ : Cond r} {b₁ : RCode B r}
    {P : Cond r → RCode B r → Prop} (h : P t₁ b₁) :
    ∀ t₂ b₂, RCode.loop t₁ b₁ = RCode.loop t₂ b₂ → P t₂ b₂ := by
  rintro _ _ ⟨⟩
  exact h

private theorem of_loopUntil_eq {B : Basis} {r : ℕ} {t₁ : Cond r} {b₁ : RCode B r}
    {P : Cond r → RCode B r → Prop} (h : P t₁ b₁) :
    ∀ t₂ b₂, RCode.loopUntil t₁ b₁ = RCode.loopUntil t₂ b₂ → P t₂ b₂ := by
  rintro _ _ ⟨⟩
  exact h

private theorem lift_rand_load {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    (src : Fin r) {x : RData r} (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak) :
    RDemonicExec w (L_peak + slots) (RCode.ofCode (loadReg φ off src r0))
      (embR base off slots door x) 3 (· = embRWith base off slots door (x.regs src) 0 x) :=
  lift_eb (L_peak := L_peak) hbase hL rfl
    (loadReg_r0_execBoundedExact φ (layout_at hoff hfit hbase hL) x.toData src (door := door)
      (v0 := 0) (v1 := 0))

private theorem demonic_branch_lift {B : Basis} {r w base L_peak off slots door T cost : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {pos' neg' br' : RCode B 3} {x : RData r} {post : RData 3 → Prop}
    (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak) (hcost1 : 1 ≤ cost) (hcost2 : cost ≤ 2)
    (hbr : RDemonicExec w (L_peak + slots) br' (embR base off slots door x) (dilation * T) post)
    (hctor : RDemonicExec w (L_peak + slots) (.seq (RCode.ofCode clearScratch) br')
      (embRCond base off slots door t x) (2 + dilation * T) post →
      RDemonicExec w (L_peak + slots) (.branch (condOp t) pos' neg')
        (embRCond base off slots door t x) (2 + dilation * T + cost) post) :
    RDemonicExec w (L_peak + slots)
      (.seq (RCode.ofCode (loadCond φ off t)) (.branch (condOp t) pos' neg'))
      (embR base off slots door x) (dilation * (T + cost)) post :=
  ((lift_loadCond φ hoff hfit t hbase hL).seq_eq
    (hctor ((lift_clearScratch t hbase hL).seq_eq hbr))).mono
    (by simp only [dilation]; omega) fun _ h => h

private theorem demonic_loop_iter_lift {B : Basis} {r w base L_peak off slots door T₁ T₂ : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {body' loopC : RCode B 3} {x : RData r} {Q P : RData r → Prop}
    (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak)
    (hb : RDemonicExec w (L_peak + slots) body' (embR base off slots door x) (dilation * T₁)
      (fun z => ∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y))
    (ihl : ∀ y, Q y → base ≤ y.frontier → ∃ T', T' + 8 ≤ dilation * T₂ ∧
      RDemonicExec w (L_peak + slots) loopC (embRCond base off slots door t y) T'
        (fun z => ∃ u, P u ∧ base ≤ u.frontier ∧ u.frontier ≤ L_peak ∧
          z = embRCond base off slots door t u))
    (hctor : ∀ {mid post},
      RDemonicExec w (L_peak + slots) (compileLoopBody φ off t body')
        (embRCond base off slots door t x) (2 + (dilation * T₁ + 6)) mid →
      (∀ z, mid z → RDemonicExec w (L_peak + slots) loopC z (dilation * T₂ - 8) post) →
      RDemonicExec w (L_peak + slots) loopC (embRCond base off slots door t x)
        ((2 + (dilation * T₁ + 6)) + 2 + (dilation * T₂ - 8)) post) :
    ∃ T', T' + 8 ≤ dilation * (T₁ + 2 + T₂) ∧
      RDemonicExec w (L_peak + slots) loopC (embRCond base off slots door t x) T'
        (fun z => ∃ u, P u ∧ base ≤ u.frontier ∧ u.frontier ≤ L_peak ∧
          z = embRCond base off slots door t u) := by
  let mid : RData 3 → Prop := fun z =>
    ∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = embRCond base off slots door t y
  have hbody : RDemonicExec w (L_peak + slots) (compileLoopBody φ off t body')
      (embRCond base off slots door t x) (2 + (dilation * T₁ + 6)) mid :=
    (lift_clearScratch t hbase hL).seq_eq
      (hb.seq fun _ ⟨y, hyQ, hby, hLy, hz⟩ => by
        subst hz
        exact (lift_loadCond φ hoff hfit t hby hLy).mono le_rfl fun _ hze =>
          ⟨y, hyQ, hby, hLy, hze⟩)
  refine ⟨_, by simp only [dilation]; omega, hctor hbody fun _ ⟨y, hyQ, hby, _, hz⟩ => ?_⟩
  subst hz
  obtain ⟨T', hT', hl'⟩ := ihl y hyQ hby
  exact hl'.mono (by omega) fun _ h => h

private theorem compileRCode_demonic_full {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {T : ℕ} {P : RData r → Prop}
    (h : RDemonicExecAbove w base L_peak c x T P) (hbase : base ≤ x.frontier) :
    let post : RData 3 → Prop := fun z =>
      ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = embR base off slots door y
    RDemonicExec w (L_peak + slots) (compileRCode φ off slots c)
      (embR base off slots door x) (dilation * T) post ∧
    (∀ t body, c = .loop t body → ∃ T', T' + 8 ≤ dilation * T ∧
      RDemonicExec w (L_peak + slots)
        (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) T'
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y)) ∧
    (∀ t body, c = .loopUntil t body → ∃ T', T' + 8 ≤ dilation * T ∧
      RDemonicExec w (L_peak + slots)
        (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) T'
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y)) := by
  induction h with
  | skip hL hp =>
    exact ⟨.skip (by simp only [embR_frontier]; omega) ⟨_, hp, hbase, hL, rfl⟩,
      fun _ _ => nofun, fun _ _ => nofun⟩
  | @op o x y P hL he hp =>
    obtain ⟨hb, hoe, hyf⟩ := evalResizable_eq_some he
    obtain ⟨_, hn, heb⟩ := compileOp_execBoundedExact φ (hArity := hArity) (subWidth := false)
      nofun (layout_at hoff hfit hbase hL) (door := door) hb hoe
    exact ⟨(lift_eb (L_peak := L_peak) hbase hL hyf heb).mono (by omega) fun _ hz =>
      ⟨y, hp, by omega, by omega, hz⟩, fun _ _ => nofun, fun _ _ => nofun⟩
  | grow hL _ hp =>
    exact ⟨compileGrow_exec φ hoff hfit _ hbase hL hp, fun _ _ => nofun, fun _ _ => nofun⟩
  | shrink hL hgt hp =>
    exact ⟨compileShrink_exec hL hgt hp, fun _ _ => nofun, fun _ _ => nofun⟩
  | seq _ _ ih₁ ih₂ =>
    exact ⟨((ih₁ hbase).1.seq fun _ ⟨y, hyQ, hby, _, hz⟩ => hz ▸ (ih₂ y hyQ hby).1).mono
      (by rw [Nat.mul_add]) fun _ h => h, fun _ _ => nofun, fun _ _ => nofun⟩
  | @branch_pos t _ _ x _ _ hc hb ih =>
    exact ⟨demonic_branch_lift φ hoff hfit hbase hb.toRDemonicExec.frontier_le le_rfl (by decide)
      (ih hbase).1 (RDemonicExec.branch_pos ((condOp_holdsR base off slots door t x).mpr hc)),
      fun _ _ => nofun, fun _ _ => nofun⟩
  | @branch_neg t _ _ x _ _ hc hb ih =>
    exact ⟨demonic_branch_lift φ hoff hfit hbase hb.toRDemonicExec.frontier_le (by decide) le_rfl
      (ih hbase).1 (RDemonicExec.branch_neg (mt (condOp_holdsR base off slots door t x).mp hc)),
      fun _ _ => nofun, fun _ _ => nofun⟩
  | @loop_exit t body x P hL hc hp =>
    have hin : RDemonicExec w (L_peak + slots)
        (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) 2
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y) :=
      .loop_exit (by simp only [embRCond_frontier]; omega)
        (mt (condOp_holdsR base off slots door t x).mp hc) ⟨x, hp, hbase, hL, rfl⟩
    exact ⟨demonic_wrapLoop φ hoff hfit hbase hL (by decide) hin,
      of_loop_eq ⟨2, by decide, hin⟩, fun _ _ => nofun⟩
  | @loop_iter t _ x _ _ _ _ hc hb _ ihb ihl =>
    have hL := hb.toRDemonicExec.frontier_le
    obtain ⟨_, hbd, hin⟩ := demonic_loop_iter_lift φ hoff hfit hbase hL (ihb hbase).1
      (fun y hy hby => (ihl y hy hby).2.1 _ _ rfl)
      (RDemonicExec.loop_iter ((condOp_holdsR base off slots door t x).mpr hc))
    exact ⟨demonic_wrapLoop φ hoff hfit hbase hL hbd hin,
      of_loop_eq ⟨_, hbd, hin⟩, fun _ _ => nofun⟩
  | @loopUntil_exit t body x P hL hc hp =>
    have hin : RDemonicExec w (L_peak + slots)
        (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) 1
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y) :=
      .loopUntil_exit (by simp only [embRCond_frontier]; omega)
        ((condOp_holdsR base off slots door t x).mpr hc) ⟨x, hp, hbase, hL, rfl⟩
    exact ⟨demonic_wrapLoop φ hoff hfit hbase hL (by decide) hin,
      fun _ _ => nofun, of_loopUntil_eq ⟨1, by decide, hin⟩⟩
  | @loopUntil_iter t _ x _ _ _ _ hc hb _ ihb ihl =>
    have hL := hb.toRDemonicExec.frontier_le
    obtain ⟨_, hbd, hin⟩ := demonic_loop_iter_lift φ hoff hfit hbase hL (ihb hbase).1
      (fun y hy hby => (ihl y hy hby).2.2 _ _ rfl)
      (RDemonicExec.loopUntil_iter (mt (condOp_holdsR base off slots door t x).mp hc))
    exact ⟨demonic_wrapLoop φ hoff hfit hbase hL hbd hin,
      fun _ _ => nofun, of_loopUntil_eq ⟨_, hbd, hin⟩⟩
  | @mono _ _ _ _ P Q _ hT hPQ ih =>
    obtain ⟨ho, hl, hlu⟩ := ih hbase
    have hlift {g : RData r → RData 3} {z} :
        (∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = g y) →
        (∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = g y) :=
      fun ⟨y, hp, hb, hL, he⟩ => ⟨y, hPQ y hp, hb, hL, he⟩
    exact ⟨ho.mono (Nat.mul_le_mul_left _ hT) fun _ => hlift,
      fun t b heq => let ⟨T', hT', hd⟩ := hl t b heq
        ⟨T', hT'.trans (Nat.mul_le_mul_left _ hT), hd.mono le_rfl fun _ => hlift⟩,
      fun t b heq => let ⟨T', hT', hd⟩ := hlu t b heq
        ⟨T', hT'.trans (Nat.mul_le_mul_left _ hT), hd.mono le_rfl fun _ => hlift⟩⟩

/-- Lift a lower-bounded demonic execution `RDemonicExecAbove w base L_peak` to the `3`-register
compiled `RCode B 3`, scaling steps by `dilation = 14` and shifting resting and peak frontiers by
`+ slots`. -/
theorem compileRCode_rDemonicExecAbove {B : Basis} {r w base L_peak off slots door T : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExecAbove w base L_peak c x T P) (hbase : base ≤ x.frontier) :
    RDemonicExec w (L_peak + slots) (compileRCode φ off slots c)
      (embR base off slots door x) (dilation * T)
      (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) :=
  (compileRCode_demonic_full φ hArity hoff hfit h hbase).1

/-- Zero-overhead specialization of `compileRCode_rDemonicExecAbove` at `base = 0` for plain
`RDemonicExec`. -/
theorem compileRCode_rDemonicExec_base_zero {B : Basis} {r w L_peak off slots door T : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec w L_peak c x T P) :
    RDemonicExec w (L_peak + slots) (compileRCode φ off slots c)
      (embR 0 off slots door x) (dilation * T)
      (fun z => ∃ y, P y ∧ y.frontier ≤ L_peak ∧ z = embR 0 off slots door y) :=
  (compileRCode_rDemonicExecAbove φ hArity hoff hfit (.of_base_zero h) (Nat.zero_le _)).mono
    le_rfl fun _ ⟨y, hp, _, hL, hz⟩ => ⟨y, hp, hL, hz⟩

private theorem dist_wrapLoop {B : Basis} {r w base L_peak L_p off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {loopC : RCode B 3} {x₀ : RData r} {μ₀ : PMF (RData r)} {T' T₀ : ℝ≥0∞}
    (hLp : L_p ≤ L_peak) (hb₀ : base ≤ x₀.frontier) (hL₀ : x₀.frontier ≤ L_p)
    (hT : T' + 8 ≤ (dilation : ℝ≥0∞) * T₀)
    (hsup : ∀ y ∈ μ₀.support, base ≤ y.frontier ∧ y.frontier ≤ L_p)
    (hl : ExecRCodeDist w loopC (embRCond base off slots door t x₀)
      (μ₀.map (embRCond base off slots door t)) T' (L_peak + slots)) :
    ExecRCodeDist w
      (.seq (RCode.ofCode (loadCond φ off t)) (.seq loopC (RCode.ofCode clearScratch)))
      (embR base off slots door x₀) (μ₀.map (embR base off slots door))
      ((dilation : ℝ≥0∞) * T₀) (L_peak + slots) := by
  have hld := ExecRCodeDist.of_demonicExec
    (lift_loadCond (door := door) φ hoff hfit t hb₀ (hL₀.trans hLp))
  obtain ⟨_, _, hcl, hdist, htime⟩ := ExecRCodeDist.lift_bind (B := B) (w := w)
    (embRCond_injective hoff t).injOn (embR base off slots door) (μ₂ := PMF.pure)
    (T₂ := fun _ => (2 : ℝ≥0∞)) fun y hy => by
      obtain ⟨hby, hLy⟩ := hsup y hy
      simpa only [PMF.pure_map] using
        (ExecRCodeDist.of_demonicExec
          (lift_clearScratch (B := B) (w := w) (door := door) t hby (hLy.trans hLp))).congr_dist
            rfl (by norm_num)
  refine (hld.seq_pure (hl.seq hcl)).congr_dist (by simpa only [PMF.bind_pure] using hdist) ?_
  rw [htime, Cslib.Probability.PMF.tsum_mul_const, Nat.cast_ofNat]
  exact le_trans (le_of_eq (by ring)) hT

private theorem dist_branch_lift {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {pos' neg' br' : RCode B 3} {x : RData r} {μ : PMF (RData 3)} {T cost : ℝ≥0∞}
    (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak)
    (hcost1 : 1 ≤ cost) (hcost2 : cost ≤ 2)
    (hbr : ExecRCodeDist w br' (embR base off slots door x) μ
      ((dilation : ℝ≥0∞) * T) (L_peak + slots))
    (hctor : ExecRCodeDist w (.seq (RCode.ofCode clearScratch) br')
      (embRCond base off slots door t x) μ ((2 : ℕ) + (dilation : ℝ≥0∞) * T) (L_peak + slots) →
      ExecRCodeDist w (.branch (condOp t) pos' neg')
        (embRCond base off slots door t x) μ ((2 : ℕ) + (dilation : ℝ≥0∞) * T + cost)
        (L_peak + slots)) :
    ExecRCodeDist w (.seq (RCode.ofCode (loadCond φ off t)) (.branch (condOp t) pos' neg'))
      (embR base off slots door x) μ ((dilation : ℝ≥0∞) * (T + cost)) (L_peak + slots) := by
  have hld := ExecRCodeDist.of_demonicExec (lift_loadCond (door := door) φ hoff hfit t hbase hL)
  have hcs := ExecRCodeDist.of_demonicExec
    (lift_clearScratch (B := B) (w := w) (off := off) (slots := slots) (door := door) t hbase hL)
  refine (hld.seq_pure (hctor (hcs.seq_pure hbr))).mono ?_
  rw [mul_add, Nat.cast_ofNat, Nat.cast_ofNat]
  have hrew : (6 : ℝ≥0∞) + (2 + (dilation : ℝ≥0∞) * T + cost) =
      (dilation : ℝ≥0∞) * T + (8 + cost) := by ring
  rw [hrew]
  refine add_le_add le_rfl ?_
  calc (8 : ℝ≥0∞) + cost ≤ 8 + 2 := add_le_add le_rfl hcost2
    _ ≤ (dilation : ℝ≥0∞) * 1 := by norm_num [dilation]
    _ ≤ (dilation : ℝ≥0∞) * cost := mul_le_mul_right hcost1 _

private theorem dist_loopBody_lift {B : Basis} {r w base L_peak L_p off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {body' : RCode B 3} {x : RData r} {μ₁ : PMF (RData r)} {T₁ : ℝ≥0∞}
    (hLp : L_p ≤ L_peak) (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_p)
    (hcb : ExecRCodeDist w body' (embR base off slots door x)
      (μ₁.map (embR base off slots door)) ((dilation : ℝ≥0∞) * T₁) (L_peak + slots))
    (hs₁ : ∀ y ∈ μ₁.support, base ≤ y.frontier ∧ y.frontier ≤ L_p) :
    ExecRCodeDist w (compileLoopBody φ off t body')
      (embRCond base off slots door t x) (μ₁.map (embRCond base off slots door t))
      ((dilation : ℝ≥0∞) * T₁ + 8) (L_peak + slots) := by
  have hcs := ExecRCodeDist.of_demonicExec
    (lift_clearScratch (B := B) (w := w) (off := off) (slots := slots) (door := door)
      t hbase (hL.trans hLp))
  obtain ⟨_, _, hld, hdist, htime⟩ := ExecRCodeDist.lift_bind (embR_injective hoff).injOn
    (embRCond base off slots door t) (μ₂ := PMF.pure) (T₂ := fun _ => (6 : ℝ≥0∞)) fun y hy => by
      obtain ⟨hby, hLy⟩ := hs₁ y hy
      simpa only [PMF.pure_map] using
        (ExecRCodeDist.of_demonicExec
          (lift_loadCond (door := door) φ hoff hfit t hby (hLy.trans hLp))).congr_dist
            rfl (by norm_num)
  refine (hcs.seq_pure (hcb.seq hld)).congr_dist (by simpa only [PMF.bind_pure] using hdist) ?_
  rw [htime, Cslib.Probability.PMF.tsum_mul_const, Nat.cast_ofNat]
  exact le_of_eq (by ring)

private theorem dist_loop_iter_lift {B : Basis} {r w base L_peak L_p off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {t : Cond r} {body' loopC : RCode B 3} {x : RData r}
    {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hLp : L_p ≤ L_peak) (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_p)
    (hcb : ExecRCodeDist w body' (embR base off slots door x)
      (μ₁.map (embR base off slots door)) ((dilation : ℝ≥0∞) * T₁) (L_peak + slots))
    (hs₁ : ∀ y ∈ μ₁.support, base ≤ y.frontier ∧ y.frontier ≤ L_p)
    (ihl : ∀ y ∈ μ₁.support, ∃ T' : ℝ≥0∞, T' + 8 ≤ (dilation : ℝ≥0∞) * T₂ y ∧
      ExecRCodeDist w loopC (embRCond base off slots door t y)
        ((μ₂ y).map (embRCond base off slots door t)) T' (L_peak + slots))
    (hs₂ : ∀ y ∈ μ₁.support, ∀ z ∈ (μ₂ y).support, base ≤ z.frontier ∧ z.frontier ≤ L_p)
    (hctor : ∀ {μ₂' : RData 3 → PMF (RData 3)} {T₂' : RData 3 → ℝ≥0∞},
      ExecRCodeDist w (compileLoopBody φ off t body')
        (embRCond base off slots door t x) (μ₁.map (embRCond base off slots door t))
        ((dilation : ℝ≥0∞) * T₁ + 8) (L_peak + slots) →
      (∀ z ∈ (μ₁.map (embRCond base off slots door t)).support,
        ExecRCodeDist w loopC z (μ₂' z) (T₂' z) (L_peak + slots)) →
      ExecRCodeDist w loopC (embRCond base off slots door t x)
        ((μ₁.map (embRCond base off slots door t)).bind μ₂')
        (((dilation : ℝ≥0∞) * T₁ + 8) + 2 +
          ∑' z, (μ₁.map (embRCond base off slots door t)) z * T₂' z)
        (L_peak + slots)) :
    (ExecRCodeDist w
      (.seq (RCode.ofCode (loadCond φ off t)) (.seq loopC (RCode.ofCode clearScratch)))
      (embR base off slots door x) ((μ₁.bind μ₂).map (embR base off slots door))
      ((dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y)) (L_peak + slots) ∧
      ∀ z ∈ (μ₁.bind μ₂).support, base ≤ z.frontier ∧ z.frontier ≤ L_p) ∧
    ∃ T' : ℝ≥0∞, T' + 8 ≤ (dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) ∧
      ExecRCodeDist w loopC (embRCond base off slots door t x)
        ((μ₁.bind μ₂).map (embRCond base off slots door t)) T' (L_peak + slots) := by
  classical
  let eC := embRCond (r := r) base off slots door t
  let T2f (y : RData r) : ℝ≥0∞ := if hy : y ∈ μ₁.support then (ihl y hy).choose else 0
  have hbody := dist_loopBody_lift φ hoff hfit (t := t) hLp hbase hL hcb hs₁
  obtain ⟨_, _, hstep, hdist, htime⟩ := ExecRCodeDist.lift_bind (c := loopC) (μ₂ := μ₂) (T₂ := T2f)
    (embRCond_injective (base := base) (door := door) hoff t).injOn eC fun y hy => by
      dsimp only [T2f]
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      exact (ihl y hy).choose_spec.2
  have hle : (∑' y, μ₁ y * T2f y) + 8 ≤ (dilation : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
    have haff1 := Cslib.Probability.PMF.tsum_mul_affine μ₁ T2f 1 8
    have haff2 := Cslib.Probability.PMF.tsum_mul_affine μ₁ T₂ (dilation : ℝ≥0∞) 0
    simp only [one_mul, add_zero] at haff1 haff2
    rw [← haff1, ← haff2]
    exact Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => by
      simp only [T2f, hy, ↓reduceDIte]
      exact (ihl y hy).choose_spec.1
  have hbd : ((dilation : ℝ≥0∞) * T₁ + 8 + 2 + ∑' y, μ₁ y * T2f y) + 8 ≤
      (dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := by
    rw [mul_add, mul_add]
    have hrew : ((dilation : ℝ≥0∞) * T₁ + 8 + 2 + ∑' y, μ₁ y * T2f y) + 8 =
        (dilation : ℝ≥0∞) * T₁ + 10 + ((∑' y, μ₁ y * T2f y) + 8) := by ring
    rw [hrew]
    exact add_le_add (add_le_add le_rfl (by norm_num [dilation])) hle
  have hin := (hctor hbody hstep).congr_dist hdist (by rw [htime])
  have hsup z hz := ((PMF.mem_support_bind_iff ..).mp hz).elim fun y ⟨hy, hyz⟩ => hs₂ y hy z hyz
  exact ⟨⟨dist_wrapLoop φ hoff hfit hLp hbase hL hbd hsup hin, hsup⟩, _, hbd, hin⟩

private theorem compileRCode_dist_full {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots)) :
    ∀ {L_p} (_hLp : L_p ≤ L_peak) {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞},
      ExecRCodeDistAbove w base c x μ T L_p → base ≤ x.frontier →
      (ExecRCodeDist w (compileRCode φ off slots c) (embR base off slots door x)
        (μ.map (embR base off slots door)) ((dilation : ℝ≥0∞) * T) (L_peak + slots) ∧
        ∀ y ∈ μ.support, base ≤ y.frontier ∧ y.frontier ≤ L_p) ∧
      (∀ t body, c = .loop t body → ∃ T' : ℝ≥0∞, T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecRCodeDist w
          (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
          (embRCond base off slots door t x) (μ.map (embRCond base off slots door t)) T'
          (L_peak + slots)) ∧
      (∀ t body, c = .loopUntil t body → ∃ T' : ℝ≥0∞, T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecRCodeDist w
          (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
          (embRCond base off slots door t x) (μ.map (embRCond base off slots door t)) T'
          (L_peak + slots)) := by
  classical
  let eR : RData r → RData 3 := embR base off slots door
  let suppBind {L_p} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
      (h : ∀ y ∈ μ₁.support, ∀ z ∈ (μ₂ y).support, base ≤ z.frontier ∧ z.frontier ≤ L_p) z hz :=
    ((PMF.mem_support_bind_iff ..).mp hz).elim fun y ⟨hy, hyz⟩ => h y hy z hyz
  intro L_p hLp c x μ T h hbase
  induction h with
  | @of_demonicExecAbove L_p _ _ _ y hd =>
    obtain ⟨ho, hl, hlu⟩ := compileRCode_demonic_full φ hArity hoff hfit (door := door)
      (hd.mono_peak hLp) hbase
    obtain ⟨_, ⟨y', rfl, hby', _, _⟩, _⟩ := ho.exists_post_frontier_le
    have hLy' := (ExecRCodeDist.of_demonicExec hd.toRDemonicExec).post_frontier_le y' (by simp)
    have ofD {c' : RCode B 3} {z' : RData 3} {T' : ℕ} {g : RData r → RData 3}
        (hd' : RDemonicExec w (L_peak + slots) c' z' T'
          (fun z => ∃ u, u = y' ∧ base ≤ u.frontier ∧ u.frontier ≤ L_peak ∧ z = g u)) :=
      (ExecRCodeDist.of_demonicExec (hd'.mono le_rfl fun _ ⟨_, he, _, _, hz⟩ =>
        he ▸ hz)).congr_dist (PMF.pure_map g y').symm le_rfl
    exact ⟨⟨(ofD ho).congr_dist rfl (by rw [Nat.cast_mul]), fun _ hz =>
        (PMF.mem_support_pure_iff ..).mp hz ▸ ⟨hby', hLy'⟩⟩,
      fun t b heq => (hl t b heq).elim fun T' h => ⟨T', by exact_mod_cast h.1, ofD h.2⟩,
      fun t b heq => (hlu t b heq).elim fun T' h => ⟨T', by exact_mod_cast h.1, ofD h.2⟩⟩
  | @rand L_p dst src x hL hf =>
    have h1 := ExecRCodeDist.of_demonicExec (lift_rand_load (door := door) φ hoff hfit src hbase
      (hL.trans hLp))
    let step (v : ℕ) := embRWith base off slots door v 0 x
    have h2 : ExecRCodeDist (B := B) w (.rand r0 r0) (step (x.regs src))
        ((ProbComp.unifFin (x.regs src)).eval.map fun k => step k.val) 1 (L_peak + slots) :=
      (ExecRCodeDist.rand (dst := r0) (src := r0) (x := step (x.regs src))
        (Nat.add_le_add_right (hL.trans hLp) slots) hf).congr_dist
        (congrArg (PMF.map · _) (funext fun _ => RData.ext (funext fun i => by fin_cases i <;> rfl)
          rfl rfl)) le_rfl
    obtain ⟨_, _, h3, hdist, htime⟩ := ExecRCodeDist.lift_bind
      (fun (a : Fin (x.regs src + 1)) _ b _ e => Fin.ext (by
        simpa [step, embRWith, embWith, r0] using congrArg (fun d => d.regs r0) e)) eR
      (μ₂ := fun k => PMF.pure (x.set dst k.val)) (T₂ := fun _ => (5 : ℝ≥0∞)) fun k _ =>
        (ExecRCodeDist.of_demonicExec (lift_storeAndClear φ hoff hfit dst hbase (hL.trans hLp)
          k.val 0)).congr_dist (PMF.pure_map ..).symm (by norm_num)
    exact ⟨⟨(h1.seq_pure (h2.seq h3)).congr_dist (hdist.trans (congrArg _ (PMF.bind_pure_comp ..)))
      (by rw [htime, Cslib.Probability.PMF.tsum_mul_const]; norm_num [dilation]),
      fun _ hy => ((PMF.mem_support_map_iff ..).mp hy).elim fun _ ⟨_, he⟩ => he ▸ ⟨hbase, hL⟩⟩,
      fun _ _ => nofun, fun _ _ => nofun⟩
  | mono _ hT ih =>
    obtain ⟨⟨ho, hs⟩, hl, hlu⟩ := ih hLp hbase
    have hm := mul_le_mul_right hT (dilation : ℝ≥0∞)
    exact ⟨⟨ho.mono hm, hs⟩,
      fun t b heq => (hl t b heq).imp fun _ ⟨hT', hd⟩ => ⟨hT'.trans hm, hd⟩,
      fun t b heq => (hlu t b heq).imp fun _ ⟨hT', hd⟩ => ⟨hT'.trans hm, hd⟩⟩
  | mono_peak hL _ ih =>
    obtain ⟨⟨ho, hs⟩, hl, hlu⟩ := ih (hL.trans hLp) hbase
    exact ⟨⟨ho, fun y hy => ⟨(hs y hy).1, (hs y hy).2.trans hL⟩⟩, hl, hlu⟩
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hs₁⟩ := (ih₁ hLp hbase).1
    obtain ⟨_, _, hstep, hdist, htime⟩ := ExecRCodeDist.lift_bind (embR_injective hoff).injOn eR
      (T₂ := fun y => (dilation : ℝ≥0∞) * T₂ y) fun y hy => (ih₂ y hy hLp (hs₁ y hy).1).1.1
    exact ⟨⟨(hc₁.seq hstep).congr_dist hdist (le_of_eq (by
      rw [htime, mul_add]
      simpa only [add_zero] using congrArg (_ + ·)
        (Cslib.Probability.PMF.tsum_mul_affine μ₁ T₂ (dilation : ℝ≥0∞) 0))),
      suppBind fun y hy => (ih₂ y hy hLp (hs₁ y hy).1).1.2⟩, fun _ _ => nofun, fun _ _ => nofun⟩
  | @branch_pos _ t _ _ x _ _ hc hb ih =>
    obtain ⟨ho, hs⟩ := (ih hLp hbase).1
    exact ⟨⟨dist_branch_lift φ hoff hfit hbase (hb.toExecRCodeDist.frontier_le.trans hLp) le_rfl
      (by norm_num) ho (·.branch_pos ((condOp_holdsR base off slots door t x).mpr hc)), hs⟩,
      fun _ _ => nofun, fun _ _ => nofun⟩
  | @branch_neg _ t _ _ x _ _ hc hb ih =>
    exact ⟨⟨dist_branch_lift φ hoff hfit hbase (hb.toExecRCodeDist.frontier_le.trans hLp)
      (by norm_num) le_rfl (ih hLp hbase).1.1
      (·.branch_neg (mt (condOp_holdsR base off slots door t x).mp hc)), (ih hLp hbase).1.2⟩,
      fun _ _ => nofun, fun _ _ => nofun⟩
  | @loop_iter _ t _ x _ _ _ _ hc hb _ ihb ihl =>
    obtain ⟨hcb, hs₁⟩ := (ihb hLp hbase).1
    obtain ⟨hw, hl⟩ := dist_loop_iter_lift φ hoff hfit hLp hbase hb.toExecRCodeDist.frontier_le hcb
      hs₁ (fun y hy => (ihl y hy hLp (hs₁ y hy).1).2.1 _ _ rfl)
      (fun y hy => (ihl y hy hLp (hs₁ y hy).1).1.2)
      (·.loop_iter ((condOp_holdsR base off slots door t x).mpr hc) ·)
    exact ⟨hw, of_loop_eq hl, fun _ _ => nofun⟩
  | @loopUntil_iter _ t _ x _ _ _ _ hc hb _ ihb ihl =>
    obtain ⟨hcb, hs₁⟩ := (ihb hLp hbase).1
    obtain ⟨hw, hl⟩ := dist_loop_iter_lift φ hoff hfit hLp hbase hb.toExecRCodeDist.frontier_le hcb
      hs₁ (fun y hy => (ihl y hy hLp (hs₁ y hy).1).2.2 _ _ rfl)
      (fun y hy => (ihl y hy hLp (hs₁ y hy).1).1.2)
      (·.loopUntil_iter (mt (condOp_holdsR base off slots door t x).mp hc) ·)
    exact ⟨hw, fun _ _ => nofun, of_loopUntil_eq hl⟩
  | @loop_geometric L_p t _ I Q _ T_b B_b _ x hp_pos hp_top hb hB hinv hp_ex hfr hx ih_b =>
    have hxL := hx.elim (fun h => (hb x h.2 h.1).toExecRCodeDist.frontier_le)
      (fun h => hfr x h.1 h.2)
    obtain ⟨hin, hsup⟩ := ExecRCodeDist.loop_geometric_map (embRCond base off slots door t)
      (fun z => base ≤ z.frontier ∧ z.frontier ≤ L_p) I Q (embRCond_injective hoff t).injOn
      (fun z _ => condOp_holdsR base off slots door t z) hp_pos hp_top
      (T_body' := fun z => (dilation : ℝ≥0∞) * T_b z + 8)
      (B_body' := (dilation : ℝ≥0∞) * B_b + 8)
      (fun z hIz hcz ⟨hbz, hLz⟩ =>
        let ⟨hcb, hsb⟩ := (ih_b z hIz hcz hLp hbz).1
        dist_loopBody_lift φ hoff hfit hLp hbz hLz hcb hsb)
      (fun z hIz hcz _ => add_le_add (mul_le_mul_right (hB z hIz hcz) _) le_rfl)
      (fun z hI hc _ => hinv z hI hc) (fun z hI hc hiz => (ih_b z hI hc hLp hiz.1).1.2)
      (fun z hI hc _ => hp_ex z hI hc)
      (fun _ _ _ hiz => Nat.add_le_add_right (hiz.2.trans hLp) slots) hx ⟨hbase, hxL⟩
    exact ⟨⟨dist_wrapLoop φ hoff hfit hLp hbase hxL mul_geom_bound_le hsup hin, hsup⟩,
      of_loop_eq ⟨_, mul_geom_bound_le, hin⟩, fun _ _ => nofun⟩

/-- Lift a lower-bounded distributional execution `ExecRCodeDistAbove w base` to `compileRCode`,
preserving the exact output distribution (under `embR`), scaling expected steps by `dilation = 14`,
and shifting resting and peak frontiers by `+ slots`. -/
theorem compileRCode_execRCodeDistAbove {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDistAbove w base c x μ T L_peak) (hbase : base ≤ x.frontier) :
    ExecRCodeDist w (compileRCode φ off slots c) (embR base off slots door x)
      (μ.map (embR base off slots door)) ((dilation : ℝ≥0∞) * T) (L_peak + slots) ∧
      ∀ y ∈ μ.support, base ≤ y.frontier ∧ y.frontier ≤ L_peak :=
  (compileRCode_dist_full φ hArity hoff hfit le_rfl h hbase).1

/-- Zero-overhead specialization of `compileRCode_execRCodeDistAbove` at `base = 0` for plain
`ExecRCodeDist`. -/
theorem compileRCode_execRCodeDist_base_zero {B : Basis} {r w L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRCodeDist w (compileRCode φ off slots c) (embR 0 off slots door x)
      (μ.map (embR 0 off slots door)) ((dilation : ℝ≥0∞) * T) (L_peak + slots) :=
  (compileRCode_execRCodeDistAbove φ hArity hoff hfit (.of_base_zero h) (Nat.zero_le _)).1

end Cslib.WordRAM.Resizable.RegisterReduce
