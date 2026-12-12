/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.PermEval
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Internal
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# In-Place Cycle-Following `permuteByTargetProg`

This module implements and certifies `permuteByTargetProg`, the scratch-free in-place slot
permutation shared by `fastToCsr` and `csrToFast`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.permuteByTargetProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_permuteByTarget`,
  `permuteByTargetProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local wram_arith] offPoolOwner offPoolFreeStack offBackAux offQuotWhp offHashFp
  offHashBkt

/-- Step initializing `offPermAct[i] := act₀ i` (`d = (((prt, mode), i), ())`). -/
@[irreducible] private def permInitActBodyProg (d : ((PermRt × ℕ) × ℕ) × Unit) :
    Memory.Prog Unit := do
  let prt := d.1.1.1
  let i ← pure d.1.2
  let ad ← permEvalActDestProg d.1
  writePackedGenProg
    ((((prBase prt, prOffPermAct prt), (prPermActBits prt, prW prt)), i), ad.1)

private theorem memoryCost_permInitActBody_pos (d : ((PermRt × ℕ) × ℕ) × Unit)
    (s : Memory.State) : 1 ≤ memoryCost (permInitActBodyProg d) s := by
  unfold permInitActBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ _ + 4
  omega

private theorem realizes_permInitActBody :
    Realizes .exact permInitActBodyProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => match d with
        | (((prt, _), i), ()) =>
          ∃ c U V w₀ n_max,
            WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
            prt = mkPermRt c U V w₀ n_max (prBase prt) ∧
            i < n_max)
      (fun _ _ => 0) := by
  unfold permInitActBodyProg
  realize [realizes_permEvalActDest, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨⟨prt, mode⟩, i⟩, ⟨⟩⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt, hi_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prPermActBits, prOffPermAct] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl, hi_lt⟩
    | exact pr_act_safe henv i hi_lt
  )

/-- Single step of `permuteInnerLoop`: `st = ((running, curDest), (curQ, curV))`
(`d = ((prt, mode), st)`). -/
@[irreducible] private def permInnerStepProg
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let prt := d.1.1
  let running ← pure d.2.1.1
  let curDest ← pure d.2.1.2
  let curQ ← pure d.2.2.1
  let curV ← pure d.2.2.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let qBits ← pure (prQuotBits prt)
  let vBits ← pure (prValBits prt)
  let paBits ← pure (prPermActBits prt)
  let offQ ← pure (prOffQuot prt)
  let offV ← pure (prOffVal prt)
  let offPA ← pure (prOffPermAct prt)
  let zero_v ← pure 0
  let one_v ← pure 1
  if running = zero_v then
    let _ ← Memory.read base
    pure d.2
  else
    let actBit ← readPackedGenProg (((base, offPA), (paBits, w)), curDest)
    if actBit = one_v then
      let ad ← permEvalActDestProg (d.1, curDest)
      let nxtQ ← readPackedGenProg (((base, offQ), (qBits, w)), curDest)
      let nxtV ← readPackedGenProg (((base, offV), (vBits, w)), curDest)
      writePackedGenProg ((((base, offPA), (paBits, w)), curDest), zero_v)
      writePackedGenProg ((((base, offQ), (qBits, w)), curDest), curQ)
      writePackedGenProg ((((base, offV), (vBits, w)), curDest), curV)
      pure ((one_v, ad.2), (nxtQ, nxtV))
    else
      writePackedGenProg ((((base, offQ), (qBits, w)), curDest), curQ)
      writePackedGenProg ((((base, offV), (vBits, w)), curDest), curV)
      pure ((zero_v, curDest), (curQ, curV))

private theorem memoryCost_permInnerStep_pos
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    0 < memoryCost (permInnerStepProg d) s := by
  unfold permInnerStepProg
  simp only [pure_bind]
  split_ifs with hr
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    change 0 < 1 + 0
    omega
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    change 0 < 2 + _
    omega

/-- Precondition for `permInnerStepProg` (`curDest < prNMax prt`). -/
private def PermInnerStepPre (w : ℕ)
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (_s : Memory.State) : Prop :=
  PermRtEnvGen w d.1.1 ∧ d.2.1.2 < prNMax d.1.1

private theorem realizes_permInnerStep :
    Realizes .exact permInnerStepProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      PermInnerStepPre
      (fun _ _ => 0) := by
  unfold permInnerStepProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_permEvalActDest]
  all_goals (
    rcases d with ⟨⟨prt, mode⟩, ⟨running, curDest⟩, curQ, curV⟩
    clear hwords hmem
    dsimp only [PermInnerStepPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hcd_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
      prOffQuot, prOffVal, prOffPermAct] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | (have := henv.fits_hdr_addr (off := 0) (by decide); simpa using this)
    | exact ⟨c, U, V, w, n_max, henv, rfl, hcd_lt⟩
    | (apply to_true_exists (w := w); exact pr_act_safe henv curDest hcd_lt)
    | (apply to_true_exists (w := w); exact henv.quot_safe hcd_lt)
    | (apply to_true_exists (w := w); exact henv.val_safe hcd_lt)
  )

/-- `iterate` wrapper for `permInnerStepProg` (`permuteInnerLoop`). -/
@[irreducible] private def permInnerLoopProg
    (p : ((PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
  iterate permInnerStepProg p.1.1 p.2 p.1.2

private theorem realizes_permInnerLoop :
    Realizes .exact permInnerLoopProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s => iterationSafe permInnerStepProg PermInnerStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) := by
  unfold permInnerLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := PermRt × ℕ))
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
    realizes_permInnerStep
    memoryCost_permInnerStep_pos

/-- Single-pass `CostBoundedStep` semantics of `permInnerStepProg` from any `curDest < n_max`. -/
private theorem permInnerStepProg_step {c U V w n_max base mode running curDest curQ curV : ℕ}
    {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base) (hcd : curDest < n_max) :
    let prt := mkPermRt c U V w n_max base
    let actBit := readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
      s.mem curDest
    let ad := (Memory.spec 0).clientResult s (permEvalActDestProg ((prt, mode), curDest))
    let nxtQ := readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem curDest
    let nxtV := readPacked (base + offValWhp c U w n_max) (valBits V) w s.mem curDest
    let writeQV (m : ℕ → ℕ) :=
      writePacked (base + offValWhp c U w n_max) (valBits V) w
        (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w m curDest curQ)
        curDest curV
    let m1 := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
      s.mem curDest 0
    let s' : Memory.State :=
      if running = 0 then s
      else if actBit = 1 then { mem := writeQV m1, frontier := s.frontier }
      else { mem := writeQV s.mem, frontier := s.frontier }
    let r : (ℕ × ℕ) × (ℕ × ℕ) :=
      if running = 0 then ((running, curDest), (curQ, curV))
      else if actBit = 1 then ((1, ad.2), (nxtQ, nxtV))
      else ((0, curDest), (curQ, curV))
    (∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (permInnerStepProg ((prt, mode), ((running, curDest), (curQ, curV)))) s' r C) ∧
    r.1.2 < n_max := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, hqk_w, hvk_w, _⟩ := perm_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hq_b := seg_add_le (base := base) hseg.1
  have hv_b := seg_add_le (base := base) hseg.2.1
  have hpa_b := seg_add_le (base := base) hseg.2.2.1
  have hbase_lt : base < base + largeSpaceWhp c U V w n_max := by wram_omega
  dsimp only
  unfold permInnerStepProg
  dsimp only [mkPermRt, prBase, prW, prQuotBits, prValBits, prPermActBits,
    prOffQuot, prOffVal, prOffPermAct]
  simp only [pure_bind]
  by_cases hr : running = 0
  · simp only [hr, ↓reduceIte]
    exact ⟨⟨_, (CostBoundedStep.memRead hbase_lt rfl).bind (.pure s _)⟩, hcd⟩
  · simp only [hr, ↓reduceIte]
    by_cases ha : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
        s.mem curDest = 1
    · simp only [ha, ↓reduceIte]
      obtain ⟨r_pe, _, hpe, hpe_lt⟩ := permEvalActDestProg_step (mode := mode) (x := curDest)
        henv (s := s)
      have hpe_res := hpe.clientResult_eq
      dsimp only [mkPermRt] at hpe hpe_res
      refine ⟨⟨_, (CostBoundedStep.readPackedGen hw hcd hpa_b ha).bind <|
        .if_pos rfl <| (hpe.weaken hpe_res.symm le_rfl).bind <|
        (CostBoundedStep.readPackedGen hw hcd hq_b rfl).bind <|
        (CostBoundedStep.readPackedGen hw hcd hv_b rfl).bind <|
        (CostBoundedStep.writePackedGen hw hpa_w hcd hpa_b).bind <|
        (CostBoundedStep.writePackedGen hw hqk_w hcd hq_b).bind <|
        (CostBoundedStep.writePackedGen hw hvk_w hcd hv_b).bind <|
        .pure _ _⟩, hpe_res ▸ hpe_lt⟩
    · simp only [ha, ↓reduceIte]
      exact ⟨⟨_, (CostBoundedStep.readPackedGen hw hcd hpa_b rfl).bind <|
        .if_neg ha <|
        (CostBoundedStep.writePackedGen hw hqk_w hcd hq_b).bind <|
        (CostBoundedStep.writePackedGen hw hvk_w hcd hv_b).bind <| .pure _ _⟩, hcd⟩

/-- Unconditional `iterationSafe` + `ValidProg` for `permInnerLoopProg` from any
`curDest < n_max`. -/
private theorem permInnerLoop_safe_and_valid {c U V w n_max base mode : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let prt := mkPermRt c U V w n_max base
    ∀ k st (s : Memory.State),
      st.1.2 < n_max →
      let prog := permInnerLoopProg (((prt, mode), st), k)
      iterationSafe permInnerStepProg PermInnerStepPre w (prt, mode) k st s ∧
      ((Memory.spec 0).clientResult s prog).1.2 < n_max ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro prt k st s hcd
  unfold permInnerLoopProg
  obtain ⟨hsafe, hvp, hcd'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := permInnerStepProg) (d := (prt, mode))
    (n := k) (safe := PermInnerStepPre) (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) _ => st.1.2 < n_max)
    (fun _ _ ⟨⟨running, curDest⟩, curQ, curV⟩ s hcd => by
      obtain ⟨⟨_, hstep⟩, hlt⟩ := permInnerStepProg_step (mode := mode)
        (running := running) (curQ := curQ) (curV := curV) henv hcd (s := s)
      exact ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hcd⟩, hstep.validProg, hstep.clientResult_eq ▸ hlt⟩)
    hcd
  exact ⟨hsafe, hcd', hvp⟩

/-- Outer step of `permuteOuterLoop` at slot `idx` (`d = (((prt, mode), idx), ())`). -/
@[irreducible] private def permOuterBodyProg (d : ((PermRt × ℕ) × ℕ) × Unit) :
    Memory.Prog Unit := do
  let prt := d.1.1.1
  let idx ← pure d.1.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let nMax ← pure (prNMax prt)
  let qBits ← pure (prQuotBits prt)
  let vBits ← pure (prValBits prt)
  let paBits ← pure (prPermActBits prt)
  let offQ ← pure (prOffQuot prt)
  let offV ← pure (prOffVal prt)
  let offPA ← pure (prOffPermAct prt)
  let zero_v ← pure 0
  let one_v ← pure 1
  let actBit ← readPackedGenProg (((base, offPA), (paBits, w)), idx)
  if actBit = one_v then
    let ad ← permEvalActDestProg d.1
    let q0 ← readPackedGenProg (((base, offQ), (qBits, w)), idx)
    let v0 ← readPackedGenProg (((base, offV), (vBits, w)), idx)
    writePackedGenProg ((((base, offPA), (paBits, w)), idx), zero_v)
    let _ ← permInnerLoopProg (((d.1.1, ((one_v, ad.2), (q0, v0))), nMax))
    pure ()
  else
    pure ()

private theorem memoryCost_permOuterBody_pos (d : ((PermRt × ℕ) × ℕ) × Unit)
    (s : Memory.State) : 1 ≤ memoryCost (permOuterBodyProg d) s := by
  unfold permOuterBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 2 + _
  omega

private theorem realizes_permOuterBody :
    Realizes .exact permOuterBodyProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => match d with
        | (((prt, _), idx), ()) =>
          ∃ c U V w₀ n_max,
            WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
            prt = mkPermRt c U V w₀ n_max (prBase prt) ∧
            idx < n_max)
      (fun _ _ => 0) := by
  unfold permOuterBodyProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_permEvalActDest,
      realizes_permInnerLoop]
  all_goals (
    rcases d with ⟨⟨⟨prt, mode⟩, idx⟩, ⟨⟩⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt, hidx_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
      prOffQuot, prOffVal, prOffPermAct] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl, hidx_lt⟩
    | (apply to_true_exists (w := w); exact pr_act_safe henv idx hidx_lt)
    | (apply to_true_exists (w := w); exact henv.quot_safe hidx_lt)
    | (apply to_true_exists (w := w); exact henv.val_safe hidx_lt)
    | (obtain ⟨r_pe, _, hpe, hlt_pe⟩ :=
         permEvalActDestProg_step (mode := mode) (x := idx) henv (s := s)
       have hlt : ((Memory.spec 0).clientResult s
           (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), idx))).2 < n_max :=
         hpe.clientResult_eq ▸ hlt_pe
       dsimp only [mkPermRt] at hlt
       exact (permInnerLoop_safe_and_valid henv n_max _ _ hlt).1)
  )

/-- Complete in-place `permuteByTarget` in `Memory.Prog` (`d = (prt, mode)`). -/
@[irreducible] def permuteByTargetProg (d : PermRt × ℕ) : Memory.Prog Unit := do
  let nMax ← pure (prNMax d.1)
  forRangeFoldProg permInitActBodyProg d nMax ()
  forRangeFoldProg permOuterBodyProg d nMax ()

theorem realizes_permuteByTarget :
    Realizes .exact permuteByTargetProg
      (WordEncoding.encode (α := PermRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PermRtEnvGen w d.1)
      (fun _ _ => 0) := by
  have hInit := realizes_forRangeFoldProg realizes_permInitActBody memoryCost_permInitActBody_pos
  have hOuter := realizes_forRangeFoldProg realizes_permOuterBody memoryCost_permOuterBody_pos
  unfold permuteByTargetProg
  realize [hInit, hOuter]
  all_goals (
    rcases d with ⟨prt, mode⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hN_eq : prt.1.2.1 = n_max := congrArg prNMax heq_prt
    dsimp only [prNMax] at *
    rw [heq_prt]
    exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
      ⟨⟨c, U, V, w, n_max, henv, rfl, hk⟩, trivial⟩
  )

section PermuteSpec

private def PermTripleMem (base c U V w n_max : ℕ) (act : ℕ → Bool) (qArr vArr : ℕ → ℕ)
    (mem₀ mem : ℕ → ℕ) : Prop :=
  (∀ i < n_max,
    readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w mem i =
      if act i then 1 else 0) ∧
  (∀ i < n_max,
    readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem i = qArr i ∧
    qArr i < 2 ^ quotBitsWhp U n_max) ∧
  (∀ i < n_max,
    readPacked (base + offValWhp c U w n_max) (valBits V) w mem i = vArr i ∧
    vArr i < 2 ^ valBits V) ∧
  (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
    mem a = mem₀ a)

private theorem PermTripleMem.writeAct {base c U V w n_max idx : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max) (b : Bool)
    (htm : PermTripleMem base c U V w n_max act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max (Function.update act idx b) qArr vArr mem₀
      (writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w mem idx
        (if b then 1 else 0)) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  have hbv : (if b then 1 else 0) < 2 ^ (12 * logLogFactor n_max + 4) := by cases b <;> simp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [readPacked_writePacked_update hw hbv (f := fun j => if act j then 1 else 0) (htm.1 i hi)]
    rcases eq_or_ne i idx with rfl | hne <;> simp [*]
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))]; exact htm.2.1 i hi
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))]; exact htm.2.2.1 i hi
  · rw [writePacked_outside hw _ hidx _ (by omega)]; exact htm.2.2.2 a ha

private theorem PermTripleMem.writeQuot {base c U V w n_max idx qv : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max)
    (hqv : qv < 2 ^ quotBitsWhp U n_max)
    (htm : PermTripleMem base c U V w n_max act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max act (Function.update qArr idx qv) vArr mem₀
      (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem idx qv) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]; exact htm.1 i hi
  · refine ⟨readPacked_writePacked_update hw hqv (htm.2.1 i hi).1, ?_⟩
    rcases eq_or_ne i idx with rfl | hne <;> simp [*, (htm.2.1 i hi).2]
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]; exact htm.2.2.1 i hi
  · rw [writePacked_outside hw _ hidx _ (by omega)]; exact htm.2.2.2 a ha

private theorem PermTripleMem.writeVal {base c U V w n_max idx vv : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max)
    (hvv : vv < 2 ^ valBits V)
    (htm : PermTripleMem base c U V w n_max act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max act qArr (Function.update vArr idx vv) mem₀
      (writePacked (base + offValWhp c U w n_max) (valBits V) w mem idx vv) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]; exact htm.1 i hi
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))]; exact htm.2.1 i hi
  · refine ⟨readPacked_writePacked_update hw hvv (htm.2.2.1 i hi).1, ?_⟩
    rcases eq_or_ne i idx with rfl | hne <;> simp [*, (htm.2.2.1 i hi).2]
  · rw [writePacked_outside hw _ hidx _ (by omega)]; exact htm.2.2.2 a ha

private theorem permInitActLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {qArr vArr : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hq : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s₀.mem i = qArr i ∧
      qArr i < 2 ^ quotBitsWhp U n_max)
    (hv : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s₀.mem i = vArr i ∧
      vArr i < 2 ^ valBits V)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).1 =
        (if act₀ x then 1 else 0)) :
    let prog := forRangeFoldProg permInitActBodyProg (mkPermRt c U V w n_max base, mode) n_max ()
    let s' := (Memory.spec 0).clientState s₀ prog
    (∀ i < n_max,
      readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w s'.mem i =
        if act₀ i then 1 else 0) ∧
    (∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s'.mem i = qArr i) ∧
    (∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s'.mem i = vArr i) ∧
    (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
      s'.mem a = s₀.mem a) ∧
    s'.frontier = s₀.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s₀ prog := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, _, _, _⟩ := perm_bounds henv
  have hdisj := perm_seg_disjoint c U V w n_max
  have hpa_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.1
  have hbit_lt : ∀ b : Bool, (if b then 1 else 0) < 2 ^ (12 * logLogFactor n_max + 4) := by
    intro b; cases b <;> simp
  obtain ⟨-, hvp, hact, hqr, hvr, hout, hfr⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True)
    (F := base + largeSpaceWhp c U V w n_max) (body := permInitActBodyProg)
    (env := (mkPermRt c U V w n_max base, mode)) (n := n_max) (init := ()) (s := s₀)
    (fun k _ t =>
      (∀ j < k, readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
        t.mem j = if act₀ j then 1 else 0) ∧
      (∀ j < n_max,
        readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w t.mem j = qArr j) ∧
      (∀ j < n_max, readPacked (base + offValWhp c U w n_max) (valBits V) w t.mem j = vArr j) ∧
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧
      t.frontier = s₀.frontier)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => (hq i hi).1,
      fun i hi => (hv i hi).1, fun _ _ => rfl, rfl⟩
    fun k hk _ t ⟨hact, hqr, hvr, hout, hfr⟩ => by
      obtain ⟨r_pe, C_pe, hpe, _⟩ := permEvalActDestProg_step (mode := mode) (x := k) henv (s := t)
      have hr1 : r_pe.1 = if act₀ k then 1 else 0 := hpe.clientResult_eq ▸ heval k hk t hout
      have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t
          (permInitActBodyProg (((mkPermRt c U V w n_max base, mode), k), ()))
          { mem := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
              t.mem k (if act₀ k then 1 else 0)
            frontier := t.frontier } () (C_pe + 4) := by
        unfold permInitActBodyProg
        dsimp only [mkPermRt, prBase, prOffPermAct, prPermActBits, prW]
        dsimp only [mkPermRt] at hpe
        simp only [pure_bind]
        refine hpe.bind ?_
        rw [hr1]
        exact CostBoundedStep.writePackedGen hw hpa_w hk hpa_b
      rw [hstep.clientState_eq]
      dsimp only
      refine ⟨trivial, hstep.validProg, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
        fun a ha => ?_, hfr⟩
      · rcases eq_or_ne i k with rfl | hne
        · exact readPacked_writePacked_self _ _ _ _ _ (hbit_lt _)
        · exact (readPacked_writePacked_of_ne hw t.mem hne _).trans (hact i (by omega))
      · exact (readPacked_writePacked_disjoint hw hi hk (Or.inl (by omega))).trans (hqr i hi)
      · exact (readPacked_writePacked_disjoint hw hi hk (Or.inl (by omega))).trans (hvr i hi)
      · exact (writePacked_outside hw _ hk _ (by omega)).trans (hout a ha)
  exact ⟨hact, hqr, hvr, hout, hfr, hvp⟩

/-- The words `((running, curDest), (curQ, curV))` that `permInnerStepProg` carries for a chain
state. -/
private def permChainWord : PermChainState → (ℕ × ℕ) × (ℕ × ℕ)
  | (running, curDest, curQ, curV, _) => ((if running then 1 else 0, curDest), (curQ, curV))

/-- Invariant of the chain loop: the packed arrays hold the state's `(act, q, v)`, every active
slot is an initially active slot below `n_max`, and the carried slot and pair fit their fields. -/
private def PermChainInv (base c U V w n_max : ℕ) (act₀ : ℕ → Bool) (mem₀ mem : ℕ → ℕ)
    (st : PermChainState) : Prop :=
  let (_, curDest, curQ, curV, act, q, v) := st
  PermTripleMem base c U V w n_max act q v mem₀ mem ∧
  (∀ i, act i = true → i < n_max ∧ act₀ i = true) ∧
  curDest < n_max ∧ curQ < 2 ^ quotBitsWhp U n_max ∧ curV < 2 ^ valBits V

/-- One step of `permInnerStepProg` performs `permuteInnerStep` on the packed arrays. -/
private theorem permInnerStep_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max)
    (st : PermChainState) (s : Memory.State)
    (hst : PermChainInv base c U V w n_max act₀ s₀.mem s.mem st) :
    let p := permInnerStepProg ((mkPermRt c U V w n_max base, mode), permChainWord st)
    (Memory.spec 0).clientResult s p = permChainWord (permuteInnerStep dest st) ∧
    PermChainInv base c U V w n_max act₀ s₀.mem ((Memory.spec 0).clientState s p).mem
      (permuteInnerStep dest st) ∧
    ((Memory.spec 0).clientState s p).frontier = s.frontier := by
  intro p
  obtain ⟨running, curDest, curQ, curV, act, q, v⟩ := st
  obtain ⟨htm, hinv, hcd, hcq, hcv⟩ := hst
  have hw := henv.2.1
  obtain ⟨⟨_, hstep⟩, _⟩ := permInnerStepProg_step (mode := mode)
    (running := if running then 1 else 0) (curQ := curQ) (curV := curV) henv hcd (s := s)
  have hst_eq : (Memory.spec 0).clientState s p = _ := hstep.clientState_eq
  have hres_eq : (Memory.spec 0).clientResult s p = _ := hstep.clientResult_eq
  cases running with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hst_eq hres_eq
    rw [hst_eq, hres_eq]
    exact ⟨rfl, ⟨htm, hinv, hcd, hcq, hcv⟩, rfl⟩
  | true =>
    have hpa_cd := htm.1 curDest hcd
    by_cases ha : act curDest = true
    · obtain ⟨_, ha0⟩ := hinv curDest ha
      obtain ⟨had2_eq, hdest_lt⟩ := heval curDest hcd s htm.2.2.2 ha0
      have hpa1 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
          s.mem curDest = 1 := by simpa [ha] using hpa_cd
      simp only [↓reduceIte, Nat.one_ne_zero, hpa1] at hst_eq hres_eq
      have hstep_p : permuteInnerStep dest (true, curDest, curQ, curV, act, q, v) =
          (true, dest curDest, q curDest, v curDest, Function.update act curDest false,
            Function.update q curDest curQ, Function.update v curDest curV) := by
        simp [permuteInnerStep, ha]
      rw [hst_eq, hres_eq, had2_eq, (htm.2.1 curDest hcd).1, (htm.2.2.1 curDest hcd).1, hstep_p]
      refine ⟨rfl, ⟨((htm.writeAct hw hcd false).writeQuot hw hcd hcq).writeVal hw hcd hcv,
        fun i hi => ?_, hdest_lt, (htm.2.1 curDest hcd).2, (htm.2.2.1 curDest hcd).2⟩, rfl⟩
      rcases eq_or_ne i curDest with rfl | hne
      · simp at hi
      · exact hinv i (by rwa [Function.update_of_ne hne] at hi)
    · have haf : act curDest = false := Bool.eq_false_iff.mpr ha
      have hpa0 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
          s.mem curDest = 0 := by simpa [haf] using hpa_cd
      simp only [↓reduceIte, Nat.one_ne_zero, hpa0, Nat.zero_ne_one] at hst_eq hres_eq
      have hstep_p : permuteInnerStep dest (true, curDest, curQ, curV, act, q, v) =
          (false, curDest, curQ, curV, act,
            Function.update q curDest curQ, Function.update v curDest curV) := by
        simp [permuteInnerStep, haf]
      rw [hst_eq, hres_eq, hstep_p]
      exact ⟨rfl, ⟨(htm.writeQuot hw hcd hcq).writeVal hw hcd hcv, hinv, hcd, hcq, hcv⟩, rfl⟩

/-- `k` steps of `permInnerLoopProg` perform `permuteInnerLoop dest k` on the packed arrays. -/
private theorem permInnerLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max)
    (k : ℕ) (st : PermChainState) (s : Memory.State)
    (hst : PermChainInv base c U V w n_max act₀ s₀.mem s.mem st) :
    let s' := (Memory.spec 0).clientState s
      (permInnerLoopProg (((mkPermRt c U V w n_max base, mode), permChainWord st), k))
    PermChainInv base c U V w n_max act₀ s₀.mem s'.mem (permuteInnerLoop dest k st) ∧
    s'.frontier = s.frontier := by
  unfold permInnerLoopProg
  obtain ⟨st', -, hinv, hfr, heq⟩ := iterate_invariant_of permInnerStepProg
    (mkPermRt c U V w n_max base, mode)
    (fun j a t => ∃ st', a = permChainWord st' ∧
      PermChainInv base c U V w n_max act₀ s₀.mem t.mem st' ∧ t.frontier = s.frontier ∧
      permuteInnerLoop dest j st' = permuteInnerLoop dest k st)
    (fun _ _ t ⟨st', ha, hinv, hfr, heq⟩ => by
      subst ha
      obtain ⟨hr, hinv', hfr'⟩ := permInnerStep_spec (mode := mode) henv heval st' t hinv
      exact ⟨_, hr, hinv', hfr'.trans hfr, heq⟩)
    ⟨st, rfl, hst, rfl, rfl⟩
  change st' = _ at heq
  subst heq
  exact ⟨hinv, hfr⟩

private theorem permOuterLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest qArr vArr : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max) :
    let prt := mkPermRt c U V w n_max base
    let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
    ∀ s₁ : Memory.State,
      PermTripleMem base c U V w n_max actInit qArr vArr s₀.mem s₁.mem →
      (∀ i, actInit i = true → i < n_max ∧ act₀ i = true) →
      let prog := forRangeFoldProg permOuterBodyProg (prt, mode) n_max ()
      let s' := (Memory.spec 0).clientState s₁ prog
      let fin := permuteOuterLoop n_max dest n_max (actInit, qArr, vArr)
      PermTripleMem base c U V w n_max fin.1 fin.2.1 fin.2.2 s₀.mem s'.mem ∧
      (∀ i, fin.1 i = true → i < n_max ∧ act₀ i = true) ∧
      s'.frontier = s₁.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s₁ prog := by
  intro prt actInit s₁ htm₁ hinv₁
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, _, _, _⟩ := perm_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hq_b := seg_add_le (base := base) hseg.1
  have hv_b := seg_add_le (base := base) hseg.2.1
  have hpa_b := seg_add_le (base := base) hseg.2.2.1
  obtain ⟨-, hvp, htm', hinv', hfr'⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True)
    (F := base + largeSpaceWhp c U V w n_max) (body := permOuterBodyProg) (env := (prt, mode))
    (n := n_max) (init := ()) (s := s₁)
    (fun k _ t =>
      PermTripleMem base c U V w n_max (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).1
        (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).2.1
        (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).2.2 s₀.mem t.mem ∧
      (∀ i, (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).1 i = true →
        i < n_max ∧ act₀ i = true) ∧
      t.frontier = s₁.frontier)
    ⟨htm₁, hinv₁, rfl⟩
    fun k₀ hk_lt _ s ⟨htm, hinv, hfr⟩ => by
      set cur := permuteOuterLoop n_max dest k₀ (actInit, qArr, vArr)
      rcases hcur : cur with ⟨act, q, v⟩
      rw [hcur] at htm hinv
      have hpa_k := htm.1 k₀ hk_lt
      by_cases ha : act k₀ = true
      · obtain ⟨_, ha0⟩ := hinv k₀ ha
        obtain ⟨had2_eq, hdest_lt⟩ := heval k₀ hk_lt s htm.2.2.2 ha0
        obtain ⟨r_pe, C_pe, hpe, _⟩ :=
          permEvalActDestProg_step (mode := mode) (x := k₀) henv (s := s)
        have hr2 : r_pe.2 = dest k₀ := hpe.clientResult_eq ▸ had2_eq
        have hpa1 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
            s.mem k₀ = 1 := by simpa [ha] using hpa_k
        set s_clr : Memory.State :=
          { mem := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
              s.mem k₀ 0
            frontier := s.frontier }
        have hinv_clr : ∀ i, Function.update act k₀ false i = true →
            i < n_max ∧ act₀ i = true := fun i hi => by
          rcases eq_or_ne i k₀ with rfl | hne
          · simp at hi
          · exact hinv i (by rwa [Function.update_of_ne hne] at hi)
        obtain ⟨⟨htm_in, hinv_in, -⟩, hf_in⟩ := permInnerLoop_spec (mode := mode) henv heval n_max
          (true, dest k₀, q k₀, v k₀, Function.update act k₀ false, q, v) s_clr
          ⟨htm.writeAct hw hk_lt false, hinv_clr, hdest_lt, (htm.2.1 k₀ hk_lt).2,
            (htm.2.2.1 k₀ hk_lt).2⟩
        have hvp_in := (permInnerLoop_safe_and_valid (mode := mode) henv n_max
          ((1, dest k₀), (q k₀, v k₀)) s_clr hdest_lt).2.2
        set s_in := (Memory.spec 0).clientState s_clr
          (permInnerLoopProg (((prt, mode), ((1, dest k₀), (q k₀, v k₀))), n_max))
        set C_in := memoryCost
          (permInnerLoopProg (((prt, mode), ((1, dest k₀), (q k₀, v k₀))), n_max)) s_clr
        have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
            (permOuterBodyProg (((prt, mode), k₀), ())) s_in ()
            (2 + (C_pe + (2 + (2 + (4 + (C_in + 0)))))) := by
          unfold permOuterBodyProg
          dsimp only [prt, mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
            prOffQuot, prOffVal, prOffPermAct]
          dsimp only [mkPermRt] at hpe hvp_in
          simp only [pure_bind]
          refine (CostBoundedStep.readPackedGen hw hk_lt hpa_b hpa1).bind <|
            .if_pos rfl <| hpe.bind <|
            (CostBoundedStep.readPackedGen hw hk_lt hq_b (htm.2.1 k₀ hk_lt).1).bind <|
            (CostBoundedStep.readPackedGen hw hk_lt hv_b (htm.2.2.1 k₀ hk_lt).1).bind <|
            (CostBoundedStep.writePackedGen hw hpa_w hk_lt hpa_b).bind ?_
          rw [hr2]
          exact (CostBoundedStep.mk (C := C_in) rfl rfl le_rfl hvp_in).bind (.pure _ _)
        have hstep_cur : permuteOuterLoop n_max dest (k₀ + 1) (actInit, qArr, vArr) =
            (let (_, _, _, _, act', q', v') :=
               permuteInnerLoop dest n_max
                 (true, dest k₀, q k₀, v k₀, Function.update act k₀ false, q, v)
             (act', q', v')) := by
          change permuteOuterStep n_max dest k₀ cur = _
          rw [hcur]; simp [permuteOuterStep, ha]
        rw [hstep.clientState_eq, hstep_cur]
        exact ⟨trivial, hstep.validProg, htm_in, hinv_in, hf_in.trans hfr⟩
      · have haf : act k₀ = false := Bool.eq_false_iff.mpr ha
        have hpa0 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
            s.mem k₀ = 0 := by simpa [haf] using hpa_k
        have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
            (permOuterBodyProg (((prt, mode), k₀), ())) s () (2 + 0) := by
          unfold permOuterBodyProg
          dsimp only [prt, mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
            prOffQuot, prOffVal, prOffPermAct]
          simp only [pure_bind]
          exact (CostBoundedStep.readPackedGen hw hk_lt hpa_b hpa0).bind
            (.if_neg Nat.zero_ne_one (.pure s ()))
        have hstep_cur : permuteOuterLoop n_max dest (k₀ + 1) (actInit, qArr, vArr) =
            (act, q, v) := by
          change permuteOuterStep n_max dest k₀ cur = _
          rw [hcur]; simp [permuteOuterStep, haf]
        rw [hstep.clientState_eq, hstep_cur]
        exact ⟨trivial, hstep.validProg, htm, hinv, hfr⟩
  exact ⟨htm', hinv', hfr', hvp⟩

/-- Exact memory specification of `permuteByTargetProg`: rearranges `offQuotWhp` and `offValWhp`
according to `permuteByTarget n_max dest act₀ qArr vArr` while leaving all memory words outside
`[base + offQuotWhp c w n_max, base + offLocState c U V w n_max)` unchanged. -/
theorem permuteByTargetProg_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest qArr vArr : ℕ → ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hq : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem i = qArr i ∧
      qArr i < 2 ^ quotBitsWhp U n_max)
    (hv : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s.mem i = vArr i ∧
      vArr i < 2 ^ valBits V)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).1 =
          (if act₀ x then 1 else 0) ∧
      (act₀ x = true →
        ((Memory.spec 0).clientResult s'
          (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
        dest x < n_max)) :
    let prog := permuteByTargetProg (mkPermRt c U V w n_max base, mode)
    let s' := (Memory.spec 0).clientState s prog
    let pv := permuteByTarget n_max dest act₀ qArr vArr
    (∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s'.mem i = pv.1 i ∧
      readPacked (base + offValWhp c U w n_max) (valBits V) w s'.mem i = pv.2 i) ∧
    (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
      s'.mem a = s.mem a) ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  set prt := mkPermRt c U V w n_max base
  obtain ⟨hia_a, hia_q, hia_v, hia_o, hia_f, hia_vp⟩ := permInitActLoop_spec (mode := mode) henv
    hq hv (fun x hx s' hout => (heval x hx s' hout).1)
  set s1 := (Memory.spec 0).clientState s
    (forRangeFoldProg permInitActBodyProg (prt, mode) n_max ())
  let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
  have htm1 : PermTripleMem base c U V w n_max actInit qArr vArr s.mem s1.mem := by
    refine ⟨fun i hi => ?_, fun i hi => ⟨hia_q i hi, (hq i hi).2⟩,
      fun i hi => ⟨hia_v i hi, (hv i hi).2⟩, hia_o⟩
    dsimp only [actInit]
    simp only [hi, decide_true, Bool.true_and]
    exact hia_a i hi
  have hinv1 : ∀ i, actInit i = true → i < n_max ∧ act₀ i = true := by
    intro i hi
    dsimp only [actInit] at hi
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hi
  obtain ⟨hol_tm, _, hol_f, hol_vp⟩ := permOuterLoop_spec (mode := mode) (qArr := qArr)
    (vArr := vArr) henv (fun x hx s' hout ha0 => (heval x hx s' hout).2 ha0) s1 htm1 hinv1
  set s2 := (Memory.spec 0).clientState s1 (forRangeFoldProg permOuterBodyProg (prt, mode) n_max ())
  obtain ⟨_, hrun⟩ : ∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (permuteByTargetProg (prt, mode)) s2 () C := by
    unfold permuteByTargetProg
    have hN : prNMax prt = n_max := rfl
    simp only [pure_bind, hN]
    exact ⟨_, (CostBoundedStep.mk rfl rfl le_rfl hia_vp).bind
      (CostBoundedStep.mk rfl rfl le_rfl hol_vp)⟩
  dsimp only
  rw [hrun.clientState_eq]
  exact ⟨fun i hi => ⟨(hol_tm.2.1 i hi).1, (hol_tm.2.2.1 i hi).1⟩, hol_tm.2.2.2,
    hol_f.trans hia_f, hrun.validProg⟩

end PermuteSpec


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
