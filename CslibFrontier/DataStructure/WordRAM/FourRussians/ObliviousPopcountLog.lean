/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.DataStructure.WordRAM.FourRussians.ObliviousPopcountFilter
import CslibFrontier.DataStructure.WordRAM.FourRussians.ObliviousReduce
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Certified Resizable Oblivious Popcount Log (`ObliviousPopcountLog`)

Instantiates `elimFriendly_fullWord_resizableObliviousSequence` on an oblivious randomized
XOR-masked resizable popcount stack/log (`popcountLogSpec w`) supporting `.push x`, `.pop`, and
random-access `.queryAt i` over `popcountFamily`, compiling it to plain `Basis.standard` with
`O((max M 1) ^ δ)` table space and build-time bounds whenever `w ≤ logWidth Cw M`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.PopcountLogOp`: operations of the resizable
  XOR-masked popcount log (`.push x`, `.pop`, `.queryAt i`).
* `Cslib.DataStructure.WordRAM.FourRussians.PopcountLogOp.Result`: observation type of each
  `PopcountLogOp` (`PUnit` for `.push`/`.pop`, `ℕ` for `.queryAt`).
* `Cslib.DataStructure.WordRAM.FourRussians.popcountLogStep`,
  `Cslib.DataStructure.WordRAM.FourRussians.logStackLen`,
  `Cslib.DataStructure.WordRAM.FourRussians.popcountLogValid`,
  `Cslib.DataStructure.WordRAM.FourRussians.logFold`: concrete masked-stack state transition,
  stack-length tracker, operation-sequence admissibility predicate, and transcript fold.
* `Cslib.DataStructure.WordRAM.FourRussians.popcountLogSpec`: oblivious specification sampling a
  uniform `(w - 1)`-bit mask `m ~ Uniform(Fin (2 ^ (w - 1)))` and answering `.queryAt i` with
  the masked popcount `(st[i]!).bitIndices.length`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.randPopcountLogResizable`: certified unshifted
  `Basis.standard` `Resizable.Randomized.ObliviousSequenceImpl` for `popcountLogSpec w` under
  `wMin ≤ w` (with zero outer `Fits` guards), pinning `P'.input`, `C'.encode`, `C'.decode`,
  `C'.initPotential = 0`, `C'.charge`, `C'.initTime`, `C'.spaceBound`, and `C'.peakSpaceBound`,
  with `O((max M 1) ^ δ)` space and build-time overhead whenever `w ≤ logWidth Cw M`.
-/

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.Probability
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open scoped ENNReal

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

/-! ## §1. Specification: Operations, Stack Transition, and Oblivious Contract -/

/-- Operations of the oblivious randomized XOR-masked resizable popcount stack/log. -/
inductive PopcountLogOp : Type
  | push (x : ℕ)
  | pop
  | queryAt (i : ℕ)
  deriving DecidableEq

/-- Typed observation result for each `PopcountLogOp`. -/
@[expose] def PopcountLogOp.Result : PopcountLogOp → Type
  | .push _ => PUnit
  | .pop => PUnit
  | .queryAt _ => ℕ

/-- Concrete list-state transition for a fixed `(w - 1)`-bit mask `m`. -/
@[expose] def popcountLogStep (m : ℕ) (st : List ℕ) :
    (o : PopcountLogOp) → List ℕ × PopcountLogOp.Result o
  | .push x => (st ++ [x ^^^ m], PUnit.unit)
  | .pop => (st.dropLast, PUnit.unit)
  | .queryAt i => (st, (st[i]!).bitIndices.length)

/-- Stack length after executing prefix `ops` under `PopcountLogOp`. -/
@[expose] def logStackLen : List PopcountLogOp → ℕ :=
  List.foldl (fun len o => match o with
    | .push _ => len + 1
    | .pop => len - 1
    | .queryAt _ => len) 0

/-- Admissibility of `PopcountLogOp` sequences starting at stack length `len`. -/
@[expose] def popcountLogValid (w : ℕ) : ℕ → List PopcountLogOp → Prop
  | _, [] => True
  | len, .push x :: ops => x < 2 ^ w ∧ popcountLogValid w (len + 1) ops
  | len, .pop :: ops => 0 < len ∧ popcountLogValid w (len - 1) ops
  | len, .queryAt i :: ops => i < len ∧ popcountLogValid w len ops

/-- Functional transcript of `ops` on masked stack `st` under mask `m`. -/
@[expose] def logFold (m : ℕ) (st : List ℕ) :
    List PopcountLogOp → List (Sigma PopcountLogOp.Result)
  | [] => []
  | o :: ops =>
    let r := popcountLogStep m st o
    ⟨o, r.2⟩ :: logFold m r.1 ops

/-- Specification of the oblivious randomized XOR-masked resizable popcount stack/log using a
uniform `(w - 1)`-bit mask `m ~ Uniform(Fin (2 ^ (w - 1)))`. -/
@[expose] noncomputable def popcountLogSpec (w : ℕ) : ObliviousSequenceSpec.{0, 0} where
  Op := PopcountLogOp
  Result := PopcountLogOp.Result
  ValidOpSeq := popcountLogValid w 0
  Contract ops ν := ν = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map (logFold ·.val [] ops)

/-! ## §2. Raw `popcountFamily` Program & Execution Primitives -/

private def logInitPrefix : RCode (popcountFamily.toBasis .standard none none) 7 :=
  .seq (.op (.alu (.inl .width) 4 Fin.elim0)) (.seq (.op (.const 5 1))
    (.seq (.op (.alu (.inl (.bin .sub)) 4 ![4, 5])) (.seq (.op (.alu (.inl (.bin .shiftLeft)) 5
      ![5, 4])) (.seq (.op (.const 4 1)) (.op (.alu (.inl (.bin .sub)) 5 ![5, 4]))))))

private def logInitTail : RCode (popcountFamily.toBasis .standard none none) 7 :=
  .seq (.grow 6) (.seq (.op (.store 6 4)) (.seq (.op (.const 4 0)) (.op (.const 5 0))))

private def logPushCode : RCode (popcountFamily.toBasis .standard none none) 7 :=
  .seq (.op (.load 4 6)) (.seq (.op (.alu (.inl (.bin .xor)) 2 ![2, 4])) (.seq (.grow 4)
    (.seq (.op (.store 4 2)) (.seq (.op (.const 3 0)) (.op (.const 4 0))))))

private def logPopCode : RCode (popcountFamily.toBasis .standard none none) 7 := .shrink

private def logQueryCode : RCode (popcountFamily.toBasis .standard none none) 7 :=
  .seq (.op (.const 4 1)) (.seq (.op (.alu (.inl (.bin .add)) 4 ![6, 4]))
    (.seq (.op (.alu (.inl (.bin .add)) 4 ![4, 2])) (.seq (.op (.load 4 4))
      (.seq (.op (.alu (.inl .width) 3 Fin.elim0)) (.seq (.op (.alu (.inr ⟨0,
          Nat.zero_lt_one⟩) 0 ![3, 4]))
        (.seq (.op (.const 3 0)) (.op (.const 4 0))))))))

private def popcountLogProg :
    Resizable.SubroutineCode (popcountFamily.toBasis .standard none none) 7 0 where
  baseReg := 6
  initParams := ⟨Fin.elim0, fun a => a.elim0⟩
  input := ![true, true, true, false, false, false, false]
  input_baseReg_false := by decide
  initCode := .seq logInitPrefix (.seq (.rand 4 5) logInitTail)
  code := .seq (.op (.const 3 0))
    (.branch (.lt 3 0) logPushCode (.branch (.lt 3 1) logPopCode logQueryCode))

private def logEncode : PopcountLogOp → Fin 7 → ℕ
  | .push x => ![1, 0, x, 0, 0, 0, 0]
  | .pop => ![0, 1, 0, 0, 0, 0, 0]
  | .queryAt i => ![0, 0, i, 0, 0, 0, 0]

private def logDecode : (o : PopcountLogOp) → (Fin 7 → ℕ) → Option (PopcountLogOp.Result o)
  | .push _, _ | .pop, _ => some PUnit.unit
  | .queryAt _, regs => some (regs 0)

private def logSpaceBound (p : List PopcountLogOp) : ℕ := 1 + logStackLen p

private def logPeakSpaceBound (p : List PopcountLogOp) : PopcountLogOp → ℕ
  | .push _ => 1 + logStackLen p + 1
  | .pop | .queryAt _ => 1 + logStackLen p

private def logCharge : PopcountLogOp → ℕ
  | .push _ => 8
  | .pop => 5
  | .queryAt _ => 13

private theorem logStackLen_append_singleton (p : List PopcountLogOp) (o : PopcountLogOp) :
    logStackLen (p ++ [o]) = match o with
      | .push _ => logStackLen p + 1
      | .pop => logStackLen p - 1
      | .queryAt _ => logStackLen p := by
  simp only [logStackLen, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def LogDataInv (w base : ℕ) (m : Fin (2 ^ (w - 1))) (st : List ℕ) (d : RData 7) : Prop :=
  d.Bounded w ∧ d.regs 6 = base ∧ d.frontier = base + 1 + st.length ∧
    d.mem base = m.val ∧ ∀ i, i < st.length → d.mem (base + 1 + i) = st[i]!

/-! ## §3. Initialization & Step Lowering for `popcountLogProg` -/

private theorem log_init_pre {w base : ℕ} (hw : 1 ≤ w) {x₀ : RData 7} (hfr : x₀.frontier = base) :
    let y := (((((x₀.set 4 w).set 5 1).set 4 (w - 1)).set 5 (2 ^ (w - 1))).set 4 1).set 5
      (2 ^ (w - 1) - 1)
    RDemonicExecAbove base w (base + 1) (capMixedR 0 w logInitPrefix) x₀ 6 (· = y) := by
  have hf1 : Fits w 1 := hw.trans_lt Nat.lt_two_pow_self
  have hpow_lt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hfsub : Fits w (2 ^ (w - 1) - 1) := (Nat.sub_le _ 1).trans_lt hpow_lt
  have hpk (s : RData 7) (hs : s.frontier = base) : s.frontier ≤ base + 1 := hs ▸ Nat.le_succ base
  have hlo (s : RData 7) (hs : s.frontier = base) : base ≤ s.frontier := hs.ge
  have hfr1 : (x₀.set 4 w).frontier = base := (RData.set_frontier _ _ _).trans hfr
  have hfr2 : ((x₀.set 4 w).set 5 1).frontier = base := (RData.set_frontier _ _ _).trans hfr1
  have hfr3 : (((x₀.set 4 w).set 5 1).set 4 (w - 1)).frontier = base :=
    (RData.set_frontier _ _ _).trans hfr2
  have hfr4 : ((((x₀.set 4 w).set 5 1).set 4 (w - 1)).set 5 (2 ^ (w - 1))).frontier = base :=
    (RData.set_frontier _ _ _).trans hfr3
  have hfr5 :
      (((((x₀.set 4 w).set 5 1).set 4 (w - 1)).set 5 (2 ^ (w - 1))).set 4 1).frontier = base :=
    (RData.set_frontier _ _ _).trans hfr4
  dsimp only [logInitPrefix, capMixedR, capMixedOp]
  refine RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_width 4 (hpk _ hfr) (hlo _ hfr))
    (RDemonicExecAbove.seq_eq (RDemonicExecAbove.const 5 1 (hpk _ hfr1) (hlo _ hfr1) hf1)
      (RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_bin_eq .sub 4 4 5 (by
          simp only [BinOp.eval, RData.set_regs]
          update_simp) (hpk _ hfr2) (hlo _ hfr2) (by fits))
        (RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_bin_eq .shiftLeft 5 5 4 (by
            simp only [BinOp.eval, RData.set_regs]
            update_simp
            rw [Nat.shiftLeft_eq, one_mul]) (hpk _ hfr3) (hlo _ hfr3) hpow_lt)
          (RDemonicExecAbove.seq_eq (RDemonicExecAbove.const 4 1 (hpk _ hfr4) (hlo _ hfr4) hf1)
            (RDemonicExecAbove.mixed_bin_eq .sub 5 5 4 (by
              simp only [BinOp.eval, RData.set_regs]
              update_simp) (hpk _ hfr5) (hlo _ hfr5) hfsub)))))

private def logInitData {w : ℕ} (x₀ : RData 7) (base : ℕ) (m : Fin (2 ^ (w - 1))) : RData 7 :=
  ⟨(((x₀.set 4 0).set 5 0).set 6 base).regs, Function.update x₀.mem base m.val, base + 1⟩

private theorem log_init_tail {w base : ℕ} (hfit1 : Fits w (base + 1)) {x₀ y₀ : RData 7}
    (hfr : x₀.frontier = base) (hz : ∀ a, base ≤ a → x₀.mem a = 0)
    (hy0_eq : y₀ = ((((((x₀.set 4 w).set 5 1).set 4 (w - 1)).set 5 (2 ^ (w - 1))).set 4 1).set 5
      (2 ^ (w - 1) - 1))) (m : Fin (2 ^ (w - 1))) :
    RDemonicExecAbove base w (base + 1) (capMixedR 0 w logInitTail) (y₀.set 4 m.val) 4
      (· = logInitData x₀ base m) := by
  have hfr_ys : (y₀.set 4 m.val).frontier = base := by simp only [RData.set_frontier, hy0_eq, hfr]
  have h4 : (y₀.set 4 m.val).regs 4 = m.val := by simp only [RData.set_regs, Function.update_self]
  have hz_ys : ∀ a, (y₀.set 4 m.val).frontier ≤ a → (y₀.set 4 m.val).mem a = 0 := by
    intro a ha
    simp only [RData.set_mem, hy0_eq]
    exact hz a (hfr_ys ▸ ha)
  simp only [logInitTail, capMixedR, capMixedOp]
  rw [show (4 : ℕ) = 2 + (1 + 1) from rfl]
  refine RDemonicExecAbove.grow_store 6 4 (by decide) hz_ys hfr_ys le_rfl le_rfl hfit1
    ((RDemonicExecAbove.const (base' := base) (L_peak := base + 1) 4 0 le_rfl
        (Nat.le_succ base) (fits_zero w)).seq_eq
      ((RDemonicExecAbove.const (base' := base) (L_peak := base + 1) 5 0 (by
            simp only [RData.set_frontier]
            exact le_rfl) (by
            simp only [RData.set_frontier]
            exact Nat.le_succ base) (fits_zero w)).mono le_rfl
        fun z h => by
          subst h
          refine RData.ext (funext fun r => by
            fin_cases r <;> simp only [logInitData, hy0_eq, RData.set_regs] <;> update_simp) (by
            rw [h4]
            simp only [logInitData, hy0_eq, RData.set_mem]) rfl))

private theorem logInitData_inv {w base : ℕ} {x₀ : RData 7} (hw : 1 ≤ w) (hx₀ : x₀.Bounded w)
    (hfr : x₀.frontier = base) (hfit1 : Fits w (base + 1)) (m : Fin (2 ^ (w - 1))) :
    LogDataInv w base m [] (logInitData x₀ base m) ∧
      ∀ addr < base, (logInitData x₀ base m).mem addr = x₀.mem addr := by
  have hm_lt : Fits w m.val := m.isLt.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨⟨⟨⟨fun r => by
      fin_cases r <;> simp only [logInitData, RData.set_regs, RData.toData_regs] <;>
        update_simp <;> first | exact hx₀.regs_fits _ | exact fits_zero w | fits,
      fun a => by
        by_cases ha : a = base
        · simpa only [logInitData, RData.toData_mem, ha, Function.update_self] using hm_lt
        · simp only [logInitData, RData.toData_mem]
          update_simp
          exact hx₀.mem_fits a⟩,
      hfit1, fun a ha => by
        dsimp only [logInitData] at ha ⊢
        rw [Function.update_of_ne (by omega)]
        exact hx₀.zero_above (hfr.symm ▸ Nat.le_trans (Nat.le_succ base) ha)⟩,
      by simp only [logInitData, RData.set_regs, Function.update_self], rfl,
      by simp only [logInitData, Function.update_self], fun _ hi => absurd hi (Nat.not_lt_zero _)⟩,
    fun a ha => by
      dsimp only [logInitData]
      rw [Function.update_of_ne (by omega)]⟩

private theorem logInitData_dist_eq {w base : ℕ} (x₀ y₀ : RData 7) :
    (((ProbComp.unifFin (2 ^ (w - 1) - 1)).eval.map fun k => y₀.set 4 k.val).bind fun z =>
      PMF.pure (logInitData x₀ base ⟨z.regs 4 % 2 ^ (w - 1),
        Nat.mod_lt _ (by positivity)⟩)) =
      ((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m =>
        (⟨m, logInitData x₀ base m⟩ : LatentState _ (RData 7))).map LatentState.data := by
  rw [PMF.bind_map, PMF.map_comp]
  have hfn : (fun k : Fin (2 ^ (w - 1) - 1 + 1) => PMF.pure (logInitData x₀ base
      ⟨(y₀.set 4 k.val).regs 4 % 2 ^ (w - 1), Nat.mod_lt _ (by positivity)⟩)) =
      PMF.pure ∘ fun k => logInitData x₀ base ⟨k.val % 2 ^ (w - 1),
        Nat.mod_lt _ (by positivity)⟩ := by
    funext k
    simp only [Function.comp_def, RData.set_regs, Function.update_self]
  simp only [Function.comp_def] at hfn ⊢
  rw [hfn, ← PMF.bind_pure_comp]
  refine (unifFin_pow_sub_one_map w fun k => logInitData x₀ base
    ⟨k % 2 ^ (w - 1), Nat.mod_lt _ (by positivity)⟩).trans
    (congrArg (fun f => PMF.map f _) (funext fun m => by
      simp only [Nat.mod_eq_of_lt m.isLt, Fin.eta]))

private theorem log_init_exec_above {w base : ℕ} (hw : 1 ≤ w) (hfit1 : Fits w (base + 1))
    {x₀ : RData 7} (hx₀ : x₀.Bounded w) (hfr : x₀.frontier = base) :
    let ν₀ : PMF (LatentState (Fin (2 ^ (w - 1))) (RData 7)) :=
      (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, logInitData x₀ base m⟩
    ExecRCodeDistAbove base w (capMixedR 0 w popcountLogProg.initCode) x₀
      (ν₀.map LatentState.data) 11 (base + 1) ∧
    ∀ t ∈ ν₀.support, LogDataInv w base t.latent [] t.data ∧
      ∀ addr < base, t.data.mem addr = x₀.mem addr := by
  let y₀ := (((((x₀.set 4 w).set 5 1).set 4 (w - 1)).set 5 (2 ^ (w - 1))).set 4 1).set 5
    (2 ^ (w - 1) - 1)
  have hpre : ExecRCodeDistAbove base w (capMixedR 0 w logInitPrefix) x₀ (PMF.pure y₀) 6
      (base + 1) := .of_demonicExec (log_init_pre hw hfr)
  have hr5 : y₀.regs 5 = 2 ^ (w - 1) - 1 := by simp only [y₀, RData.set_regs, Function.update_self]
  have hfr_y : y₀.frontier = base := by simp only [y₀, RData.set_frontier, hfr]
  have hrand : ExecRCodeDistAbove base w
      (capMixedR 0 w (.rand (B := popcountFamily.toBasis .standard none none) 4 5)) y₀
      ((ProbComp.unifFin (2 ^ (w - 1) - 1)).eval.map fun k => y₀.set 4 k.val) 1 (base + 1) := by
    rw [← hr5]
    exact ExecRCodeDistAbove.rand (hfr_y ▸ Nat.le_succ base) hfr_y.ge
      (hr5 ▸ (Nat.sub_le _ 1).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have htail : ∀ z ∈
      ((ProbComp.unifFin (2 ^ (w - 1) - 1)).eval.map fun k => y₀.set 4 k.val).support,
      ExecRCodeDistAbove base w (capMixedR 0 w logInitTail) z
        (PMF.pure (logInitData x₀ base ⟨z.regs 4 % 2 ^ (w - 1), Nat.mod_lt _ (by positivity)⟩))
        4 (base + 1) := by
    rintro z hz
    rcases (PMF.mem_support_map_iff _ _ _).mp hz with ⟨k, _, rfl⟩
    have hkl : k.val < 2 ^ (w - 1) :=
      k.isLt.trans_le (Nat.sub_add_cancel Nat.one_le_two_pow).le
    simpa only [y₀, RData.set_regs, Function.update_self, Nat.mod_eq_of_lt hkl, Fin.eta] using
      (ExecRCodeDistAbove.of_demonicExec
        (log_init_tail hfit1 hfr (fun a ha => hx₀.zero_above (hfr ▸ ha)) rfl ⟨k.val, hkl⟩)).mono
        (by norm_num)
  have hev : (1 : ℝ≥0∞) + ∑' z, ((ProbComp.unifFin (2 ^ (w - 1) - 1)).eval.map fun k =>
      y₀.set 4 k.val) z * 4 = 1 + 4 := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hseq := hpre.seq (μ₂ := fun _ => _) (T₂ := fun _ => 1 + 4) fun _ hz =>
    (PMF.mem_support_pure_iff _ _).mp hz ▸ (hev ▸ hrand.seq htail)
  rw [PMF.pure_bind, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hseq
  have hcost : (6 : ℝ≥0∞) + (1 + 4) = 11 := by norm_num
  rw [hcost, logInitData_dist_eq (w := w) x₀ y₀] at hseq
  exact ⟨by simpa only [popcountLogProg, capMixedR] using hseq, fun t ht => by
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨m, _, rfl⟩
    exact logInitData_inv hw hx₀ hfr hfit1 m⟩

private theorem log_prepare_regs {w : ℕ} {d : RData 7} (hbdd : d.Bounded w) (hw : 1 ≤ w)
    (o : PopcountLogOp) (ho : match o with
      | .push x => x < 2 ^ w | .pop => True | .queryAt idx => idx < 2 ^ w) :
    let x := (capRSubroutine 0 w popcountLogProg).prepare logEncode o d
    (∀ i, (capRSubroutine 0 w popcountLogProg).input i = true → Fits w (logEncode o i)) ∧
      x.Bounded w ∧ x.regs 6 = d.regs 6 ∧ match o with
      | .push x_val => x.regs 0 = 1 ∧ x.regs 2 = x_val | .pop => x.regs 0 = 0 ∧ x.regs 1 = 1
      | .queryAt idx => x.regs 0 = 0 ∧ x.regs 1 = 0 ∧ x.regs 2 = idx := by
  have h1 : Fits w 1 := hw.trans_lt Nat.lt_two_pow_self
  have hfi : ∀ i, (capRSubroutine 0 w popcountLogProg).input i = true →
      Fits w (logEncode o i) := fun i hi => by
    dsimp only [capRSubroutine, popcountLogProg, logEncode] at hi ⊢
    cases o <;> fin_cases i <;>
      first | exact absurd hi (by decide) | exact h1 | exact fits_zero w | exact ho
  exact ⟨hfi, (capRSubroutine 0 w popcountLogProg).prepare_bounded hbdd hfi,
    (by
      simp only [capRSubroutine, popcountLogProg, Resizable.SubroutineCode.prepare,
        Resizable.SubroutineCode.prepareRegs]
      rfl),
    by
      cases o <;>
        simp only [capRSubroutine, popcountLogProg, logEncode,
          Resizable.SubroutineCode.prepare, Resizable.SubroutineCode.prepareRegs]
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩⟩

private theorem log_step_push_inv {w base x_val : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {d x : RData 7} (hxm_lt : Fits w (x_val ^^^ m.val))
    (hfit_pk : Fits w (base + (1 + st.length + 1)))
    (hbdd : d.Bounded w) (hbdd_x : x.Bounded w) (hfr : d.frontier = base + 1 + st.length)
    (hx6 : x.regs 6 = base) (hmem_m : d.mem base = m.val)
    (hmem_st : ∀ i, i < st.length → d.mem (base + 1 + i) = st[i]!) :
    let y : RData 7 := ⟨(((((x.set 3 0).set 4 m.val).set 2 (x_val ^^^ m.val)).set 4
      (base + 1 + st.length)).set 3 0).set 4 0 |>.regs,
      Function.update d.mem (base + 1 + st.length) (x_val ^^^ m.val), base + 1 + st.length + 1⟩
    LogDataInv w base m (st ++ [x_val ^^^ m.val]) y ∧ ∀ addr < base, y.mem addr = d.mem addr := by
  refine ⟨⟨⟨⟨fun r => by
      fin_cases r <;> simp only [RData.set_regs, RData.toData_regs] <;> update_simp <;>
        first | exact fits_zero w | exact hxm_lt | exact hbdd_x.regs_fits _,
      fun a => by
        by_cases ha : a = base + 1 + st.length
        · simpa only [RData.toData_mem, ha, Function.update_self] using hxm_lt
        · simp only [RData.toData_mem]
          update_simp
          exact hbdd.mem_fits a⟩,
      (by simpa only [add_assoc] using hfit_pk), fun a ha => by
        dsimp only at ha ⊢
        rw [Function.update_of_ne (by omega)]
        exact hbdd.zero_above (hfr.symm ▸ Nat.le_trans (Nat.le_succ _) ha)⟩,
    (by
      simp only [RData.set_regs]
      update_simp
      exact hx6), by simp only [List.length_append, List.length_singleton, add_assoc],
    (by
      dsimp only
      rw [Function.update_of_ne (by omega)]
      exact hmem_m), fun i hi => ?_⟩,
    fun a ha => by
      dsimp only
      rw [Function.update_of_ne (by omega)]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa only [List.length_append, List.length_singleton]
      using hi) with hlt | heq
  · dsimp only
    rw [Function.update_of_ne (by omega), hmem_st i hlt, List.getElem!_eq_getElem?_getD,
      List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt]
  · simp only [heq, Function.update_self, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem log_step_push_above {w base x_val : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {d : RData 7} (hw : 1 ≤ w) (hx_lt : x_val < 2 ^ w)
    (hfit_pk : Fits w (base + (1 + st.length + 1))) (hinv : LogDataInv w base m st d) :
    let x := (capRSubroutine 0 w popcountLogProg).prepare logEncode (.push x_val) d
    ∃ y, RDemonicExecAbove base w (base + (1 + st.length + 1))
        (capMixedR 0 w popcountLogProg.code) x 8 (· = y) ∧
      LogDataInv w base m (st ++ [x_val ^^^ m.val]) y ∧
      ∀ addr < base, y.mem addr = d.mem addr := by
  intro x
  obtain ⟨hbdd, hr6, hfr, hmem_m, hmem_st⟩ := hinv
  obtain ⟨_, hbdd_x, hx6_pre, hx0, hx2⟩ := log_prepare_regs hbdd hw (.push x_val) hx_lt
  have hx6 : x.regs 6 = base := hx6_pre.trans hr6
  have hxm_lt : Fits w (x_val ^^^ m.val) := (filter_xor_fit hw hx_lt m).1
  let x₁ := (x.set 3 0).set 4 m.val
  let x₂ := x₁.set 2 (x_val ^^^ m.val)
  let y : RData 7 := ⟨(((x₂.set 4 (base + 1 + st.length)).set 3 0).set 4 0).regs,
    Function.update d.mem (base + 1 + st.length) (x_val ^^^ m.val), base + 1 + st.length + 1⟩
  have hfr0 : x.frontier = base + 1 + st.length := hfr
  have hfr30 : (x.set 3 0).frontier = base + 1 + st.length := (RData.set_frontier x 3 0).trans hfr0
  have hfr_x1 : x₁.frontier = base + 1 + st.length := (RData.set_frontier _ 4 _).trans hfr30
  have hfr_x2 : x₂.frontier = base + 1 + st.length := (RData.set_frontier _ 2 _).trans hfr_x1
  have hlo_pk : base ≤ base + 1 + st.length + 1 := by omega
  refine ⟨y, ?_, log_step_push_inv hxm_lt hfit_pk hbdd hbdd_x hfr hx6 hmem_m hmem_st⟩
  rw [← show base + 1 + st.length + 1 = base + (1 + st.length + 1) by omega]
  simp only [popcountLogProg, capMixedR, capMixedOp, logPushCode]
  rw [show (8 : ℕ) = 1 + ((1 + (1 + (2 + (1 + 1)))) + 1) by omega]
  refine (RDemonicExecAbove.const 3 0 (hfr0.le.trans (by omega)) (hfr0.ge.trans' (by omega))
    (fits_zero w)).seq_eq (.branch_pos (by
      simp only [Cond.Holds, RData.set_regs, RData.toData_regs]
      update_simp
      rw [hx0]
      decide) ?_)
  refine RDemonicExecAbove.seq_eq ((RDemonicExecAbove.load 4 6 (hfr30.le.trans (by omega))
      (hfr30.ge.trans' (by omega)) (by
      simp only [RData.set_regs, hfr30]
      update_simp
      rw [hx6]
      omega)).mono le_rfl fun z hw' => by
      subst hw'
      simp only [x₁, RData.set_regs, RData.set_mem,
        Function.update_of_ne (by decide : (6 : Fin 7) ≠ 3), hx6]
      exact congrArg ((x.set 3 0).set 4 ·) hmem_m)
    (RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_bin_eq .xor 2 2 4 (by
        simp only [BinOp.eval, x₁, RData.set_regs]
        update_simp) (hfr_x1.le.trans (by omega)) (hfr_x1.ge.trans' (by omega)) hxm_lt)
    (RDemonicExecAbove.grow_store 4 2 (by decide) (fun a ha => by
        simp only [x₁, RData.set_mem]
        exact hbdd.zero_above (hfr.symm ▸ hfr_x2 ▸ ha)) hfr_x2
      (by omega) (by omega) (by simpa only [add_assoc] using hfit_pk)
      ((RDemonicExecAbove.const (base' := base) (L_peak := base + 1 + st.length + 1) 3 0 le_rfl
          hlo_pk (fits_zero w)).seq_eq
        ((RDemonicExecAbove.const (base' := base) (L_peak := base + 1 + st.length + 1) 4 0
          ((RData.set_frontier _ _ _).le) ((RData.set_frontier _ _ _).ge.trans' hlo_pk)
          (fits_zero w)).mono le_rfl fun z hw' => by
          subst hw'
          exact RData.ext (funext fun r => by
            fin_cases r <;> simp only [x₁, RData.set_regs] <;> update_simp)
            (by
              simp only [x₁, RData.set_mem, RData.set_regs]
              update_simp) ((RData.set_frontier _ _ _).trans (RData.set_frontier _ _ _))))))

private theorem log_step_pop_above {w base : ℕ} (hw : 1 ≤ w) {m : Fin (2 ^ (w - 1))}
    {st : List ℕ} {d : RData 7} (hst : 0 < st.length) (hinv : LogDataInv w base m st d) :
    let x := (capRSubroutine 0 w popcountLogProg).prepare logEncode .pop d
    ∃ y, RDemonicExecAbove base w (base + (1 + st.length))
        (capMixedR 0 w popcountLogProg.code) x 5 (· = y) ∧
      LogDataInv w base m st.dropLast y ∧ ∀ addr < base, y.mem addr = d.mem addr := by
  intro x
  obtain ⟨hbdd, hr6, hfr, hmem_m, hmem_st⟩ := hinv
  obtain ⟨_, hbdd_x, hx6_pre, hx0, hx1⟩ := log_prepare_regs hbdd hw .pop trivial
  have hx6 : x.regs 6 = base := hx6_pre.trans hr6
  let y : RData 7 := ⟨(x.set 3 0).regs, clear d.mem (base + st.length) 1,
    base + 1 + st.dropLast.length⟩
  have hcl (a : ℕ) (ha : a < base + st.length ∨ base + st.length + 1 ≤ a) :
      clear d.mem (base + st.length) 1 a = d.mem a :=
    clear_of_not_owns fun h => by
      simp only [Block.Owns] at h
      omega
  refine ⟨y, ?_, ?_, fun a ha => hcl a (Or.inl (by omega))⟩
  · have hpk0 : x.frontier ≤ base + (1 + st.length) := hfr.le.trans (by omega)
    have hlo0 : base ≤ x.frontier := hfr.ge.trans' (by omega)
    have hfr30 : (x.set 3 0).frontier = base + 1 + st.length := (RData.set_frontier x 3 0).trans hfr
    simp only [popcountLogProg, capMixedR, capMixedOp, logPopCode]
    rw [show (5 : ℕ) = 1 + ((1 + 1) + 2) from rfl]
    refine (RDemonicExecAbove.const 3 0 hpk0 hlo0 (fits_zero w)).seq_eq (.branch_neg (by
        simp only [Cond.Holds, RData.set_regs, RData.toData_regs]
        update_simp
        rw [hx0]
        decide) (.branch_pos (by
          simp only [Cond.Holds, RData.set_regs, RData.toData_regs]
          update_simp
          rw [hx1]
          decide)
        (.shrink (hfr30.le.trans (add_assoc _ _ _).le) (hfr30.ge.trans' (by omega))
          (RData.ext rfl (by
          simp only [y, RData.set_mem, hfr30]
          rw [show base + 1 + st.length - 1 = base + st.length by omega]
          rfl) (by
          simp only [y, hfr30, List.length_dropLast]
          omega)))))
  · have hfr30 : (x.set 3 0).frontier = base + 1 + st.length := (RData.set_frontier x 3 0).trans hfr
    have hy_eq : (⟨(x.set 3 0).regs, clear x.mem ((x.set 3 0).frontier - 1) 1,
        (x.set 3 0).frontier - 1⟩ : RData 7) = y := RData.ext rfl (by
        rw [hfr30, show base + 1 + st.length - 1 = base + st.length by omega]
        rfl) (by
        dsimp only [y]
        rw [hfr30, List.length_dropLast]
        omega)
    have hshr : y.Bounded w := hy_eq ▸
      (hbdd_x.set (fits_zero w) (i := 3)).shrink (k := 1) (hfr30.symm ▸ by omega)
    refine ⟨hshr, (by
      simp only [y, RData.set_regs]
      update_simp
      exact hx6), rfl,
      (hcl base (Or.inl (by omega))).trans hmem_m, fun i hi => ?_⟩
    have hi' : i < st.length - 1 := by simpa only [List.length_dropLast] using hi
    dsimp only [y]
    rw [hcl (base + 1 + i) (Or.inl (by omega)), hmem_st i (by omega),
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    simp only [List.getElem?_dropLast, hi', ↓reduceIte]

private theorem log_step_query_inv {w base idx : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {d x : RData 7} (hpop_fit : Fits w (st[idx]!).bitIndices.length)
    (hbdd : d.Bounded w) (hbdd_x : x.Bounded w) (hfr : d.frontier = base + 1 + st.length)
    (hx_fr : x.frontier = d.frontier) (hx_mem : x.mem = d.mem)
    (hx6 : x.regs 6 = base) (hmem_m : d.mem base = m.val)
    (hmem_st : ∀ i, i < st.length → d.mem (base + 1 + i) = st[i]!) :
    let x₁ := ((x.set 3 0).set 4 1).set 4 (base + 1)
    let x₂ := x₁.set 4 (base + 1 + idx)
    let y : RData 7 :=
      ((((x₂.set 4 st[idx]!).set 3 w).set 0 (st[idx]!).bitIndices.length).set 3 0).set 4 0
    LogDataInv w base m st y ∧ y.regs 0 = (st[idx]!).bitIndices.length ∧
      ∀ addr < base, y.mem addr = d.mem addr := by
  have hmem_eq : ∀ a, (((((((((x.set 3 0).set 4 1).set 4 (base + 1)).set 4 (base + 1 + idx)).set
      4 st[idx]!).set 3 w).set 0 (st[idx]!).bitIndices.length).set 3 0).set 4 0).mem a =
      d.mem a := fun a => by
    simp only [RData.set_mem, hx_mem]
  refine ⟨⟨⟨⟨fun r => by
        fin_cases r <;> simp only [RData.set_regs, RData.toData_regs] <;> update_simp <;>
          first | exact fits_zero w | exact hpop_fit | exact hbdd_x.regs_fits _,
      fun a => by
        simp only [RData.toData_mem, hmem_eq]
        exact hbdd.mem_fits a⟩, (by
        simp only [RData.set_frontier, hx_fr]
        exact hbdd.frontier_fits), fun a ha => by
        simp only [RData.set_frontier, hx_fr] at ha
        rw [hmem_eq]
        exact hbdd.zero_above ha⟩, (by
        simp only [RData.set_regs]
        update_simp
        exact hx6), (by
        simp only [RData.set_frontier, hx_fr]
        exact hfr), (by
        rw [hmem_eq]
        exact hmem_m), fun i hi => by
        rw [hmem_eq]
        exact hmem_st i hi⟩, (by
      simp only [RData.set_regs]
      update_simp), fun a _ => hmem_eq a⟩

private theorem log_step_query_tail {w base idx len v : ℕ} (hidx : idx < len)
    {x₂ : RData 7} (hfr_x2 : x₂.frontier = base + 1 + len) (h2 : x₂.regs 4 = base + 1 + idx)
    (hm : x₂.mem (base + 1 + idx) = v) (hv : Fits w v) :
    let c : RCode (popcountFamily.toBasis .standard (some 0) (some w)) 7 :=
      .seq (.op (.load 4 4)) (.seq (.op (.alu (.inl .width) 3 Fin.elim0))
        (.seq (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 0 ![3, 4]))
          (.seq (.op (.const 3 0)) (.op (.const 4 0)))))
    RDemonicExecAbove base w (base + (1 + len)) c x₂ 5
      (· = ((((x₂.set 4 v).set 3 w).set 0 v.bitIndices.length).set 3 0).set 4 0) := by
  have hpk (s : RData 7) (hs : s.frontier = base + 1 + len) :
      s.frontier ≤ base + (1 + len) := hs.le.trans (by omega)
  have hlo (s : RData 7) (hs : s.frontier = base + 1 + len) :
      base ≤ s.frontier := hs.ge.trans' (by omega)
  have hfr3 : (x₂.set 4 v).frontier = base + 1 + len := (RData.set_frontier _ _ _).trans hfr_x2
  have hfr4 : ((x₂.set 4 v).set 3 w).frontier = base + 1 + len :=
    (RData.set_frontier _ _ _).trans hfr3
  have hfr5 : (((x₂.set 4 v).set 3 w).set 0 v.bitIndices.length).frontier = base + 1 + len :=
    (RData.set_frontier _ _ _).trans hfr4
  have hfr6 : ((((x₂.set 4 v).set 3 w).set 0 v.bitIndices.length).set 3 0).frontier =
      base + 1 + len := (RData.set_frontier _ _ _).trans hfr5
  have h_inr : RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some w)) base w
      (base + (1 + len)) (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 0 ![3, 4])) ((x₂.set 4 v).set 3 w)
      1 (· = ((x₂.set 4 v).set 3 w).set 0 v.bitIndices.length) :=
    .op (hpk _ hfr4) (hlo _ hfr4) trivial (evalResizable_of_boundedAccess (L := 0) trivial
      (Nat.zero_le _) (popcountFamily_op_eval 0 3 4 le_rfl (by
          simp only [RData.toData_regs, RData.set_regs, Function.update_self]) (by
          simp only [RData.toData_regs, RData.set_regs]
          update_simp) hv ((popcountBitOp_le w ⟨v, hv⟩).trans_lt Nat.lt_two_pow_self))) rfl
  refine RDemonicExecAbove.seq_eq ((RDemonicExecAbove.load 4 4 (hpk _ hfr_x2) (hlo _ hfr_x2) (by
      rw [h2, hfr_x2]
      omega)).mono le_rfl fun z hw' => by
      subst hw'
      rw [h2, hm])
    (RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_width 3 (hpk _ hfr3) (hlo _ hfr3))
      (RDemonicExecAbove.seq_eq h_inr
        ((RDemonicExecAbove.const 3 0 (hpk _ hfr5) (hlo _ hfr5) (fits_zero w)).seq_eq
          (RDemonicExecAbove.const 4 0 (hpk _ hfr6) (hlo _ hfr6) (fits_zero w)))))

private theorem log_step_query_above {w base idx : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {d : RData 7} (hw : 1 ≤ w) (hidx : idx < st.length) (hinv : LogDataInv w base m st d) :
    let x := (capRSubroutine 0 w popcountLogProg).prepare logEncode (.queryAt idx) d
    ∃ y, RDemonicExecAbove base w (base + (1 + st.length))
        (capMixedR 0 w popcountLogProg.code) x 13 (· = y) ∧
      LogDataInv w base m st y ∧ y.regs 0 = (st[idx]!).bitIndices.length ∧
      ∀ addr < base, y.mem addr = d.mem addr := by
  intro x
  obtain ⟨hbdd, hr6, hfr, hmem_m, hmem_st⟩ := hinv
  have hst_lt : Fits w st[idx]! := hmem_st idx hidx ▸ hbdd.mem_fits (base + 1 + idx)
  have hpop_fit : Fits w (st[idx]!).bitIndices.length :=
    (popcountBitOp_le w ⟨st[idx]!, hst_lt⟩).trans_lt Nat.lt_two_pow_self
  have hfr_d := hbdd.frontier_fits
  obtain ⟨_, hbdd_x, hx6_pre, hx0, hx1, _⟩ := log_prepare_regs hbdd hw (.queryAt idx) (by
    dsimp only
    fits)
  have hx6 : x.regs 6 = base := hx6_pre.trans hr6
  let x₁ := ((x.set 3 0).set 4 1).set 4 (base + 1)
  let x₂ := x₁.set 4 (base + 1 + idx)
  let y : RData 7 :=
    ((((x₂.set 4 st[idx]!).set 3 w).set 0 (st[idx]!).bitIndices.length).set 3 0).set 4 0
  have hfr0 : x.frontier = base + 1 + st.length := hfr
  have hfr1 : (x.set 3 0).frontier = base + 1 + st.length := (RData.set_frontier _ _ _).trans hfr0
  have hfr2 : ((x.set 3 0).set 4 1).frontier = base + 1 + st.length :=
    (RData.set_frontier _ _ _).trans hfr1
  have hfr_x1 : x₁.frontier = base + 1 + st.length := (RData.set_frontier _ _ _).trans hfr2
  have hfr_x2 : x₂.frontier = base + 1 + st.length := (RData.set_frontier _ _ _).trans hfr_x1
  refine ⟨y, ?_, log_step_query_inv hpop_fit hbdd hbdd_x hfr rfl rfl hx6 hmem_m hmem_st⟩
  simp only [popcountLogProg, capMixedR, capMixedOp, logQueryCode]
  rw [show (13 : ℕ) = 1 + (((1 + (1 + (1 + 5))) + 2) + 2) from rfl]
  refine (RDemonicExecAbove.const 3 0 (hfr0.le.trans (by omega)) (hfr0.ge.trans' (by omega))
      (fits_zero w)).seq_eq (.branch_neg (by
      simp only [Cond.Holds, RData.set_regs, RData.toData_regs]
      update_simp
      rw [hx0]
      decide) (.branch_neg (by
        simp only [Cond.Holds, RData.set_regs, RData.toData_regs]
        update_simp
        rw [hx1]
        decide) ?_))
  refine RDemonicExecAbove.seq_eq (RDemonicExecAbove.const 4 1 (hfr1.le.trans (by omega))
      (hfr1.ge.trans' (by omega)) (hw.trans_lt Nat.lt_two_pow_self))
    (RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_bin_eq .add 4 6 4 (by
          simp only [BinOp.eval, RData.set_regs]
          update_simp
          rw [hx6]) (hfr2.le.trans (by omega)) (hfr2.ge.trans' (by omega)) (by fits))
      (RDemonicExecAbove.seq_eq (RDemonicExecAbove.mixed_bin_eq .add 4 4 2 (by
            simp only [BinOp.eval, RData.set_regs]
            update_simp) (hfr_x1.le.trans (by omega)) (hfr_x1.ge.trans' (by omega)) (by fits))
        (log_step_query_tail hidx hfr_x2 (by
            simp only [RData.set_regs]
            update_simp)
          (by
            simp only [RData.set_mem]
            exact hmem_st idx hidx) hst_lt)))

private theorem log_step_above {w base : ℕ} (hw : 1 ≤ w)
    (pref : List PopcountLogOp) (o : PopcountLogOp) (m : Fin (2 ^ (w - 1))) (st : List ℕ)
    (d : RData 7) (hlen : st.length = logStackLen pref) (hm_inv : LogDataInv w base m st d)
    (hval : match o with
      | .push x => x < 2 ^ w
      | .pop => 0 < logStackLen pref
      | .queryAt i => i < logStackLen pref)
    (hpk : Fits w (base + logPeakSpaceBound pref o)) :
    ∃ d' : RData 7,
      (∀ i, (capRSubroutine 0 w popcountLogProg).input i = true → Fits w (logEncode o i)) ∧
      ((capRSubroutine 0 w popcountLogProg).prepare logEncode o d).Bounded w ∧
      ExecRCodeDistAbove base w (capRSubroutine 0 w popcountLogProg).code
        ((capRSubroutine 0 w popcountLogProg).prepare logEncode o d) (PMF.pure d')
        (logCharge o : ℝ≥0∞) (base + logPeakSpaceBound pref o) ∧
      LogDataInv w base m (popcountLogStep m.val st o).1 d' ∧
      logDecode o d'.regs = some (popcountLogStep m.val st o).2 ∧
      ∀ addr < base, d'.mem addr = d.mem addr := by
  cases o with
  | push x_val =>
    obtain ⟨hfi, hbd, _⟩ := log_prepare_regs hm_inv.1 hw (.push x_val) hval
    obtain ⟨y, he, hi, hm⟩ := log_step_push_above hw hval
      (by simpa only [logPeakSpaceBound, hlen, add_assoc] using hpk) hm_inv
    exact ⟨y, hfi, hbd, by simpa only [capRSubroutine, logPeakSpaceBound, hlen, logCharge] using
      ExecRCodeDistAbove.of_demonicExec he, hi, rfl, hm⟩
  | pop =>
    obtain ⟨hfi, hbd, _⟩ := log_prepare_regs hm_inv.1 hw .pop trivial
    obtain ⟨y, he, hi, hm⟩ := log_step_pop_above hw (hlen ▸ hval) hm_inv
    exact ⟨y, hfi, hbd, by simpa only [capRSubroutine, logPeakSpaceBound, hlen, logCharge] using
      ExecRCodeDistAbove.of_demonicExec he, hi, rfl, hm⟩
  | queryAt idx =>
    let ⟨hbd_m, _, hfr_m, _⟩ := hm_inv
    have hfr_d := hbd_m.frontier_fits
    obtain ⟨hfi, hbd, _⟩ := log_prepare_regs hbd_m hw (.queryAt idx) (by
      dsimp only
      fits)
    obtain ⟨y, he, hi, hr, hm⟩ := log_step_query_above hw (hlen ▸ hval) hm_inv
    exact ⟨y, hfi, hbd, by simpa only [capRSubroutine, logPeakSpaceBound, hlen, logCharge] using
      ExecRCodeDistAbove.of_demonicExec he, hi,
      by simp only [logDecode, hr, popcountLogStep], hm⟩

private theorem log_steps_above {w base : ℕ} (hw : 1 ≤ w) :
    ∀ (rem pref : List PopcountLogOp) (m_st : Fin (2 ^ (w - 1)) → List ℕ)
      (d_m : Fin (2 ^ (w - 1)) → RData 7)
      (tr : Fin (2 ^ (w - 1)) → List (Sigma PopcountLogOp.Result)),
      (∀ m, (m_st m).length = logStackLen pref ∧ LogDataInv w base m (m_st m) (d_m m)) →
      popcountLogValid w (logStackLen pref) rem →
      Resizable.Randomized.ObliviousPeakFits w base logPeakSpaceBound pref rem → ∃ ν_fin,
      ExecRStepsAbove (capRSubroutine 0 w popcountLogProg) (popcountLogSpec w) (Fin (2 ^ (w - 1)))
        base w base logSpaceBound logPeakSpaceBound logEncode logDecode pref rem
        ((PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m, tr m⟩)
        ν_fin ((rem.map logCharge).sum : ℝ≥0∞) ∧
      ν_fin.map SeqOutcome.transcript =
        (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => tr m ++ logFold m.val (m_st m) rem
  | [], pref, _, d_m, tr, _, _, _ => by
    refine ⟨(PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m, tr m⟩, ?_, ?_⟩
    · rw [List.map_nil, List.sum_nil, Nat.cast_zero]
      exact .nil pref _
    · simp only [PMF.map_comp, Function.comp_def, logFold, List.append_nil]
      rfl
  | o :: os, pref, m_st, d_m, tr, hinv, hval, hpk => by
    rw [Resizable.Randomized.obliviousPeakFits_cons] at hpk
    have hlen' (m) : (popcountLogStep m.val (m_st m) o).1.length = logStackLen (pref ++ [o]) := by
      cases o <;> simp only [popcountLogStep, List.length_append, List.length_singleton,
        List.length_dropLast, (hinv m).1, logStackLen_append_singleton]
    have hstep_m (m : Fin (2 ^ (w - 1))) := log_step_above hw pref o m (m_st m) (d_m m)
      (hinv m).1 (hinv m).2 (by cases o <;> exact hval.1) hpk.1
    let d'_m m := (hstep_m m).choose
    obtain ⟨ν_fin, hst_os, hcon_os⟩ := log_steps_above hw os (pref ++ [o])
      (fun m => (popcountLogStep m.val (m_st m) o).1) d'_m
      (fun m => tr m ++ [⟨o, (popcountLogStep m.val (m_st m) o).2⟩])
      (fun m => match (hstep_m m).choose_spec with | ⟨_, _, _, hinv', _⟩ => ⟨hlen' m, hinv'⟩)
      (by cases o <;> simpa only [logStackLen_append_singleton] using hval.2) hpk.2
    let μ := PMF.uniformOfFintype (Fin (2 ^ (w - 1)))
    have hcost : (∑' t, (μ.map fun m => (⟨m, d_m m, tr m⟩ : SeqOutcome _ _ (RData 7))) t *
          (logCharge o : ℝ≥0∞)) + ((os.map logCharge).sum : ℝ≥0∞) =
        (((o :: os).map logCharge).sum : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, List.map_cons, List.sum_cons, Nat.cast_add]
    let μ_step (t : SeqOutcome (Fin (2 ^ (w - 1))) (popcountLogSpec w).Result (RData 7)) :
        PMF (StepOutcome (Fin (2 ^ (w - 1))) ((popcountLogSpec w).Result o) (RData 7)) :=
      PMF.pure ⟨t.latent, d'_m t.latent, (popcountLogStep t.latent.val (m_st t.latent) o).2⟩
    have hν₁ : ((μ.map fun m => (⟨m, d_m m, tr m⟩ : SeqOutcome (Fin (2 ^ (w - 1)))
          (popcountLogSpec w).Result (RData 7))).bind fun t => (μ_step t).map (t.appendStep o)) =
        μ.map fun m => ⟨m, d'_m m, tr m ++ [⟨o, (popcountLogStep m.val (m_st m) o).2⟩]⟩ := by
      rw [PMF.bind_map]
      simp only [Function.comp_def, μ_step, PMF.map, PMF.pure_bind, SeqOutcome.appendStep]
      rfl
    refine ⟨ν_fin, hcost ▸ .cons (μ_step := μ_step) (fun t ht => ?_) (hν₁ ▸ hst_os),
      by simpa only [logFold, List.append_assoc, List.cons_append, List.nil_append] using hcon_os⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨m, _, rfl⟩
    obtain ⟨hfi_in, hprep_bd, hex_m, ⟨hbd'_m, hreg'_m, hfr'_m, _⟩, hdec_m, hmem_m⟩ :=
      (hstep_m m).choose_spec
    obtain ⟨_, hbd_m, _⟩ := hinv m
    refine ⟨hbd_m, hfi_in, hprep_bd, (PMF.pure_map _ _).symm ▸ hex_m, fun q hq => ?_⟩
    dsimp only [μ_step] at hq
    rw [PMF.mem_support_pure_iff] at hq
    subst hq
    exact ⟨hbd'_m, ⟨hfr'_m ▸ (Nat.le_add_right base 1).trans (Nat.le_add_right _ _),
      ((hfr'_m.trans (congrArg (base + 1 + ·) (hlen' m))).trans (add_assoc base 1 _)).le,
      hreg'_m⟩, hdec_m, hmem_m⟩

/-! ## §4. Raw & Compiled Standard Resizable Popcount-Log Certificates -/

private theorem log_steps_from_init {w base : ℕ} (hw : 1 ≤ w) (ops : List PopcountLogOp)
    {ν₀ : PMF (LatentState (Fin (2 ^ (w - 1))) (RData 7))}
    (hval : (popcountLogSpec w).ValidOpSeq ops)
    (hpk : Resizable.Randomized.ObliviousPeakFits w base logPeakSpaceBound [] ops)
    (hinv : ∃ d_m : Fin (2 ^ (w - 1)) → RData 7, (∀ m, LogDataInv w base m [] (d_m m)) ∧
      ν₀ = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m⟩) :
    ∃ ν_fin,
      ExecRStepsAbove (capRSubroutine 0 w popcountLogProg) (popcountLogSpec w) (Fin (2 ^ (w - 1)))
        base w base logSpaceBound logPeakSpaceBound logEncode logDecode [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_fin ((ops.map logCharge).sum : ℝ≥0∞) ∧
      (popcountLogSpec w).Contract ops (ν_fin.map SeqOutcome.transcript) := by
  rcases hinv with ⟨d_m, hm, rfl⟩
  obtain ⟨ν_fin, hst, hcon⟩ := log_steps_above hw ops [] (fun _ => [])
    d_m (fun _ => []) (fun m => ⟨rfl, hm m⟩) hval hpk
  simp only [List.nil_append] at hcon
  rw [PMF.map_comp]
  exact ⟨ν_fin, hst, hcon⟩

private noncomputable def randPopcountLogRaw (w base : ℕ) (hw : 1 ≤ w) :
    Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0}
      (capRSubroutine 0 w popcountLogProg) (popcountLogSpec w) w base Fin.elim0 where
  Latent := Fin (2 ^ (w - 1))
  spaceBound := logSpaceBound
  peakSpaceBound := logPeakSpaceBound
  initTime := 11
  initPotential := 0
  charge := logCharge
  encode := logEncode
  decode := logDecode
  initInv := fun ν₀ => ∃ d_m : Fin (2 ^ (w - 1)) → RData 7,
    (∀ m, LogDataInv w base m [] (d_m m)) ∧
    ν₀ = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => ⟨m, d_m m⟩
  bounded := fun ⟨_, hm, hν⟩ _ ht => by
    rcases (PMF.mem_support_map_iff _ _ _).mp (hν ▸ ht) with ⟨m, _, rfl⟩
    exact (hm m).1
  frontier_le := fun ⟨_, hm, hν⟩ _ ht => by
    rcases (PMF.mem_support_map_iff _ _ _).mp (hν ▸ ht) with ⟨m, _, rfl⟩
    obtain ⟨_, hreg_m, hfr_m, _⟩ := hm m
    exact ⟨hfr_m ▸ Nat.le_add_right _ _, by
      dsimp only [logSpaceBound]
      have h0 : logStackLen ([] : List (popcountLogSpec w).Op) = 0 := rfl
      rw [h0, hfr_m, List.length_nil], hreg_m⟩
  init_exec := fun {x₀} hx₀ hfr _ hfit₀ => by
    change Fits w (base + 1) at hfit₀
    obtain ⟨hed, hp⟩ := log_init_exec_above hw hfit₀ hx₀ hfr
    exact ⟨_, hed.toExecRCodeDist, ⟨fun m => logInitData x₀ base m,
      fun m => (logInitData_inv hw hx₀ hfr hfit₀ m).1, rfl⟩, fun t ht => (hp t ht).2⟩
  steps_exec := fun ops _ hval hpk hinv =>
    let ⟨ν_fin, hst, hcon⟩ := log_steps_from_init hw ops hval hpk hinv
    ⟨ν_fin, (ops.map logCharge).sum, hst.toExecSteps, hcon, le_add_self⟩

private theorem randPopcountLogRaw_above {w base : ℕ} (hw : 1 ≤ w) :
    let C := randPopcountLogRaw w base hw
    OblivRInitAbove base C ∧ OblivRStepsAbove base C :=
  ⟨fun {x₀} hx₀ hfr _ hfit₀ => by
      change Fits w (base + 1) at hfit₀
      obtain ⟨hed, _⟩ := log_init_exec_above hw hfit₀ hx₀ hfr
      exact ⟨_, hed, ⟨fun m => logInitData x₀ base m,
        fun m => (logInitData_inv hw hx₀ hfr hfit₀ m).1, rfl⟩⟩,
    fun ops _ hval hpk hinv =>
      let ⟨ν_fin, hst, hcon⟩ := log_steps_from_init hw ops hval hpk hinv
      ⟨ν_fin, (ops.map logCharge).sum, hst, hcon, le_add_self⟩⟩

/-- Certified unshifted resizable oblivious randomized XOR-masked popcount log over plain
`Basis.standard` with `O((max M 1) ^ δ)` space and build-time bounds whenever `w ≤ logWidth Cw M`
(`Cw = 0` gives `logWidth 0 M = 0`). -/
theorem randPopcountLogResizable (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd : ℕ) (extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (7 + rAux) 0),
      P'.input = Fin.addCases ![true, true, true, false, false, false, false] (fun _ => false) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w base : ℕ}, wMin ≤ w →
        ∃ C' : Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} P' (popcountLogSpec w)
            w base Fin.elim0,
          (∀ p, C'.spaceBound p ≤ 1 + logStackLen p + extra w) ∧
          (∀ p o, C'.peakSpaceBound p o ≤ extra w + (match o with
            | .push _ => 1 + logStackLen p + 1 | .pop | .queryAt _ => 1 + logStackLen p)) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * 11 + build w ∧ C'.initPotential = 0 ∧
          (∀ o, C'.charge o = K * (match o with
            | .push _ => 8 | .pop => 5 | .queryAt _ => 13)) ∧
          C'.encode = (fun o => Fin.addCases (match o with
            | .push x => ![1, 0, x, 0, 0, 0, 0] | .pop => ![0, 1, 0, 0, 0, 0, 0]
            | .queryAt i => ![0, 0, i, 0, 0, 0, 0]) (fun _ => 0)) ∧
          C'.decode = (fun o regs => match o with
            | .push _ | .pop => some PUnit.unit
            | .queryAt _ => some (regs (Fin.castAdd rAux 0))) := by
  obtain ⟨rAux, wMin₀, K, C_bd, tabW, extra, build, P', _, _, hpin, _, htab, hbd_log, helim⟩ :=
    elimFriendly_fullWord_resizableObliviousSequence popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountLogProg Cw hδ
  refine ⟨rAux, max 1 wMin₀, K, C_bd, extra, build, P', hpin, hbd_log, fun {w base} hwm => ?_⟩
  let ⟨hinit, hsteps⟩ := randPopcountLogRaw_above (w := w) (base := base + tabW w)
    ((le_max_left 1 wMin₀).trans hwm)
  obtain ⟨C', _, hsp, hpk, hit, hip, hch, hen, hdec⟩ :=
    helim _ ((le_max_right 1 wMin₀).trans hwm) hinit hsteps
  refine ⟨C', fun p => ?_, fun p o => ?_, hit, hip.trans (Nat.mul_zero K),
    fun o => (hch o).trans (by cases o <;> rfl),
    hen.trans (funext fun o => by cases o <;> rfl),
    hdec.trans (funext fun o => funext fun regs => by cases o <;> rfl)⟩
  · rw [hsp]
    cases p with
    | nil =>
      dsimp only [obliviousSpaceBound, randPopcountLogRaw, logSpaceBound]
      have h0 : logStackLen ([] : List (popcountLogSpec w).Op) = 0 := rfl
      rw [h0, Nat.max_le]
      exact ⟨Nat.add_le_add_right (htab w) 1 |>.trans_eq (by omega), le_add_self⟩
    | cons _ _ =>
      simp only [obliviousSpaceBound, randPopcountLogRaw, logSpaceBound]
      exact Nat.add_le_add_right (htab w) _ |>.trans_eq (by omega)
  · rw [hpk]
    cases o <;> exact Nat.add_le_add_right (htab w) _

section NonVacuity

private example :
    ∃ (C : Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0}
        (capRSubroutine 0 4 popcountLogProg) (popcountLogSpec 4) 4 0 Fin.elim0)
      (ν₀ : PMF (LatentState C.Latent (RData 7)))
      (ν_final : PMF (SeqOutcome C.Latent PopcountLogOp.Result (RData 7))) (T_ops : ℝ≥0∞),
      let ops : List PopcountLogOp :=
        [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)), .queryAt 0]
      C.initInv ν₀ ∧ C.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      T_ops ≤ 47 ∧ (popcountLogSpec 4).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      ∀ tr ∈ (ν_final.map SeqOutcome.transcript).support,
        ∃ r₁ r₂ : ℕ, tr = [⟨.push 5, ()⟩, ⟨.queryAt 0, r₁⟩, ⟨.pop, ()⟩,
          ⟨.push (5 ^^^ (2 ^ (4 - 1) - 1)), ()⟩, ⟨.queryAt 0, r₂⟩] ∧ r₁ + r₂ = 3 := by
  let ops : List PopcountLogOp :=
    [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)), .queryAt 0]
  let C := randPopcountLogRaw 4 0 (by decide)
  obtain ⟨ν₀, _, hinv₀, _⟩ := C.init_exec (x₀ := ⟨fun _ => 0, fun _ => 0, 0⟩)
    ⟨⟨fun _ => fits_zero 4, fun _ => fits_zero 4⟩, fits_zero 4, fun _ _ => rfl⟩ rfl
    (fun j => j.elim0) (by decide)
  obtain ⟨ν_fin, T_ops, hex, hcon, hT⟩ := C.steps_exec ops ν₀
    ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩ hinv₀
  let proj : List (Sigma PopcountLogOp.Result) → List (Sigma (popcountFilterSpec 4).Result)
    | [_, ⟨.queryAt _, r₁⟩, _, _, ⟨.queryAt _, r₂⟩] =>
      [⟨.query 5, r₁⟩, ⟨.query (5 ^^^ (2 ^ (4 - 1) - 1)), r₂⟩]
    | _ => []
  have hfc : (popcountFilterSpec 4).Contract [.query 5, .query (5 ^^^ (2 ^ (4 - 1) - 1))]
      ((ν_fin.map SeqOutcome.transcript).map proj) := by
    rw [hcon, PMF.map_comp]
    dsimp only [popcountFilterSpec]
    refine congrArg (fun f => PMF.map f _) (funext fun m => ?_)
    dsimp only [Function.comp_apply, ops, logFold, popcountLogStep, proj]
    simp only [List.nil_append, List.dropLast_singleton, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil]
    rfl
  have hch47 : C.initPotential + (ops.map C.charge).sum ≤ 47 := by
    change 0 + (List.map logCharge [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)),
      .queryAt 0]).sum ≤ 47
    decide
  refine ⟨C, ν₀, ν_fin, T_ops, hinv₀, hex, hT.trans (by exact_mod_cast hch47), hcon, fun tr htr =>
    ?_⟩
  obtain ⟨r₁, r₂, hpr, hsum⟩ := popcountFilterSpec_complementary_sum (w := 4) (x := 5)
    (by decide) hfc ((PMF.mem_support_map_iff _ _ _).mpr ⟨tr, htr, rfl⟩)
  rcases (PMF.mem_support_map_iff _ _ _).mp (hcon ▸ htr) with ⟨m, _, rfl⟩
  dsimp only [popcountFilterSpec] at hpr
  simp only [ops, logFold, popcountLogStep, List.nil_append, List.dropLast_singleton,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, proj] at hpr
  have hr1 : (5 ^^^ m.val).bitIndices.length = r₁ :=
    congrArg (fun l : List (Sigma (fun _ : PopcountFilterOp => ℕ)) =>
      match l with | [⟨_, a⟩, _] => a | _ => 0) hpr
  have hr2 : ((5 ^^^ (2 ^ (4 - 1) - 1)) ^^^ m.val).bitIndices.length = r₂ :=
    congrArg (fun l : List (Sigma (fun _ : PopcountFilterOp => ℕ)) =>
      match l with | [_, ⟨_, b⟩] => b | _ => 0) hpr
  exact ⟨r₁, r₂, by simp only [ops, logFold, popcountLogStep, List.nil_append,
    List.dropLast_singleton, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some, hr1, hr2], hsum⟩

private example :
    ∃ (w M rAux K C_bd : ℕ) (extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (7 + rAux) 0)
      (C' : Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} P' (popcountLogSpec w)
        w 0 Fin.elim0)
      (ν₀ : PMF (LatentState C'.Latent (RData (7 + rAux)))),
      ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
      ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
      C'.initPotential = 0 ∧ (∀ p, C'.spaceBound p ≤ 1 + logStackLen p + extra w) ∧
      (∀ o, C'.charge o = K * (match o with
        | .push _ => 8 | .pop => 5 | .queryAt _ => 13)) ∧
      ExecRCodeDist w P'.initCode ⟨fun _ => 0, fun _ => 0, 0⟩ (ν₀.map LatentState.data)
        C'.initTime (0 + C'.spaceBound []) ∧ C'.initInv ν₀ := by
  obtain ⟨rAux, wMin, K, C_bd, extra, build, P', _, hbd_log, helim⟩ :=
    randPopcountLogResizable 1 (δ := 1 / 2) (by norm_num)
  let k := max wMin (C_bd + 3)
  let w := 2 * k
  have hwm : wMin ≤ w := by omega
  have hw_log : w ≤ logWidth 1 (2 ^ w) := by
    simp only [logWidth, Nat.log_pow one_lt_two, one_mul]
    omega
  obtain ⟨hex_bd, hb_bd⟩ := hbd_log hw_log
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
  have hsq : ((2 ^ w : ℕ) : ℝ) ^ (1 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
    have hcast : ((2 ^ w : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [← Nat.cast_pow, ← pow_mul, show k * 2 = w from by omega]
    rw [hcast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 from by norm_num, Real.rpow_one]
  have h1w : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow w 2 two_pos
  have hex_r : ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    (max_eq_left h1w) ▸ hex_bd
  have hb_r : ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    (max_eq_left h1w) ▸ hb_bd
  obtain ⟨C', hsp, _, _, hip, hch, _⟩ := helim (base := 0) hwm
  have hfit : Fits w (0 + C'.spaceBound []) := by
    have hex_nat : extra w ≤ C_bd * 2 ^ k := by
      refine (Nat.cast_le (α := ℝ)).mp ?_
      rw [Nat.cast_mul]
      exact hsq ▸ hex_r
    have hk_pow : C_bd + 2 < 2 ^ k := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    have hmul : (C_bd + 1) * 2 ^ k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) h2k
    rw [add_mul, one_mul, ← pow_add, show k + k = w from by omega] at hmul
    have hsp0 : C'.spaceBound [] ≤ 1 + extra w :=
      (hsp []).trans_eq (by rw [show logStackLen ([] : List (popcountLogSpec w).Op) = 0 from rfl,
        Nat.add_zero])
    change 0 + C'.spaceBound [] < 2 ^ w
    omega
  obtain ⟨ν₀, he_init, hinv₀, _⟩ := C'.init_exec (x₀ := ⟨fun _ => 0, fun _ => 0, 0⟩)
    ⟨⟨fun _ => fits_zero w, fun _ => fits_zero w⟩, fits_zero w, fun _ _ => rfl⟩ rfl
    (fun j => j.elim0) hfit
  exact ⟨w, 2 ^ w, rAux, K, C_bd, extra, build, P', C', ν₀, hex_r, hb_r, hip, hsp, hch,
    he_init, hinv₀⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
