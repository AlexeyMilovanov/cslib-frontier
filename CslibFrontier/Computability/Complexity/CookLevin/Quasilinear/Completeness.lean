/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Decode
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Bounds
import CslibFrontier.Foundations.Data.BitString.List.LowBits

/-!
# Completeness of the quasilinear formula: the base assignment

A sequence of records of `ntm` on `x` gives the base assignment `Layout.σ₀` of the variables below
the fresh ones. It writes the records in the variables of the records, runs Batcher's comparator
network on the payloads of each work tape, and writes the network's arrays and its comparisons,
as flags, in the variables of the networks.

When the records are valid and `ntm` sweeps its input, every assignment that agrees with
`Layout.σ₀` below the fresh variables makes the statement of every constraint true
(`Layout.meaning_of_valid`). For the sorted
positions this holds because the comparator network sorts: the predecessor of each record in the
sorted order is the latest earlier visit of its cell (`StepRecord.tapeAt_of_sorted`), which is
what the record read there. `Satisfiable.lean` gives the fresh variables the values of their
defining gates and derives satisfiability.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.σ₀`: the base assignment of a sequence of
  records.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.meaning_of_valid`: for valid records of a
  machine that sweeps its input, every assignment that agrees with `Layout.σ₀` below the fresh
  variables makes the statement of every constraint true. `Layout.σ_vTT` and `Layout.σ_vFF` give
  its constants.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Cslib.BitonicSort

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### The records written as bits -/

namespace Layout

variable (x : List Bool) (R : ℕ → StepRecord k State)

/-- The finite part of record `t`. -/
private def ctrlRec (t : ℕ) : Ctrl k State :=
  match (R t).state with
  | none => ⟨none, StepRecord.inSym x (R t).inPos, 0, none, (R t).out, (R t).reads,
      fun _ => none, fun _ => 0, (R t).reads⟩
  | some q => ⟨some q, StepRecord.inSym x (R t).inPos, (R t).action.inputTape,
      (R t).action.output, (R t).out, (R t).reads, fun j => ((R t).action.workTapes j).1,
      fun j => ((R t).action.workTapes j).2, fun j => (R t).cellAfter j⟩

omit [Fintype State] in
@[local simp, local grind =]
private theorem ctrlRec_state (t : ℕ) : (ctrlRec x R t).state = (R t).state := by
  cases h : (R t).state <;> simp [ctrlRec, h]

omit [Fintype State] in
@[local simp, local grind =]
private theorem ctrlRec_inSym (t : ℕ) : (ctrlRec x R t).inSym = StepRecord.inSym x (R t).inPos := by
  cases h : (R t).state <;> simp [ctrlRec, h]

omit [Fintype State] in
@[local simp, local grind =]
private theorem ctrlRec_out (t : ℕ) : (ctrlRec x R t).out = (R t).out := by
  cases h : (R t).state <;> simp [ctrlRec, h]

omit [Fintype State] in
@[local simp, local grind =]
private theorem ctrlRec_read (t : ℕ) : (ctrlRec x R t).read = (R t).reads := by
  cases h : (R t).state <;> simp [ctrlRec, h]

omit [Fintype State] in
@[local simp, local grind =]
private theorem ctrlRec_after (t : ℕ) (j : Fin k) :
    (ctrlRec x R t).after j = (R t).cellAfter j := by
  cases h : (R t).state <;> simp [ctrlRec, StepRecord.cellAfter, h]

variable (Λ : Layout)

/-- The offset position of work head `j` in record `t`, as a natural number. -/
private def posNat (t j : ℕ) : ℕ := if h : j < k then ((R t).pos ⟨j, h⟩ + Λ.N).toNat else 0

/-- Bit `f` of record `t`. -/
private noncomputable def recBit (t f : ℕ) : Bool :=
  if f < Λ.C then ctrlBit (ctrlRec x R t) f
  else (Λ.posNat R t ((f - Λ.C) / Λ.W)).testBit ((f - Λ.C) % Λ.W)

/-- The assignment of the constants and the record bits. -/
private noncomputable def σR (v : ℕ) : Bool :=
  if v = 0 then true
  else if v = 1 then false
  else if v % 8 = 2 then Λ.recBit x R ((v - 2) / 8 / Λ.RB) ((v - 2) / 8 % Λ.RB)
  else false

/-- The payloads before the first layer of the network of tape `j`. -/
private noncomputable def pay0Val (j t b : ℕ) : Bool :=
  if b < Λ.P then Λ.σR x R (Λ.pay0 j t b) else false

/-- The sorting key of a payload: its time and position. -/
private def keyOf (p : ℕ → Bool) : ℕ := bitsVal p (Λ.τ + Λ.W)

/-- The arrays of the comparator network of tape `j`. -/
private noncomputable def netArr (j ℓ : ℕ) : ℕ → ℕ → Bool :=
  cmpRun Λ.keyOf (dirFn Λ.τ true) ((schedule Λ.τ).take ℓ) (Λ.pay0Val x R j)

/-- The flags of the comparator network of tape `j`. -/
private noncomputable def netFlag (j : ℕ) : ℕ → ℕ → Bool :=
  cmpFlags Λ.keyOf (dirFn Λ.τ true) (schedule Λ.τ) (Λ.pay0Val x R j)

/-- The assignment of every variable below the fresh ones. -/
noncomputable def σ₀ (v : ℕ) : Bool :=
  if 3 ≤ v ∧ v % 8 = 3 then
    let i := (v - 3) / 8
    Λ.netArr x R (i / Λ.P / Λ.N / Λ.L) (i / Λ.P / Λ.N % Λ.L + 1) (i / Λ.P % Λ.N) (i % Λ.P)
  else if 4 ≤ v ∧ v % 8 = 4 then
    let i := (v - 4) / 8
    Λ.netFlag x R (i / Λ.N / Λ.L) (i / Λ.N % Λ.L) (i % Λ.N)
  else Λ.σR x R v

private theorem σ₀_vTT : Λ.σ₀ x R vTT = true := by simp [σ₀, σR, vTT]

private theorem σ₀_vFF : Λ.σ₀ x R vFF = false := by simp [σ₀, σR, vFF]

private theorem σR_vRec {t f : ℕ} (hf : f < Λ.RB) : Λ.σR x R (Λ.vRec t f) = Λ.recBit x R t f := by
  unfold σR vRec
  split_ifs <;> first | omega |
    simp [Nat.mul_add_div_of_lt _ hf, Nat.mul_add_mod_of_lt hf]

private theorem σ₀_vRec {t f : ℕ} (hf : f < Λ.RB) : Λ.σ₀ x R (Λ.vRec t f) = Λ.recBit x R t f := by
  have := σR_vRec x R Λ (t := t) hf
  grind [σ₀, vRec]

private theorem σ₀_vArr {j ℓ w b : ℕ} (hℓ : ℓ < Λ.L) (hw : w < Λ.N) (hb : b < Λ.P) :
    Λ.σ₀ x R (Λ.vArr j ℓ w b) = Λ.netArr x R j (ℓ + 1) w b := by
  unfold σ₀ vArr
  split_ifs <;> first | omega |
    simp [Nat.mul_add_div_of_lt _ hb, Nat.mul_add_mod_of_lt hb, Nat.mul_add_div_of_lt _ hw,
      Nat.mul_add_mod_of_lt hw, Nat.mul_add_div_of_lt _ hℓ, Nat.mul_add_mod_of_lt hℓ]

private theorem σ₀_vFlag {j ℓ w : ℕ} (hℓ : ℓ < Λ.L) (hw : w < Λ.N) :
    Λ.σ₀ x R (Λ.vFlag j ℓ w) = Λ.netFlag x R j ℓ w := by
  unfold σ₀ vFlag
  split_ifs <;> first | omega |
    simp [Nat.mul_add_div_of_lt _ hw, Nat.mul_add_mod_of_lt hw,
      Nat.mul_add_div_of_lt _ hℓ, Nat.mul_add_mod_of_lt hℓ]

private theorem σ₀_pay0 {j t b : ℕ} : Λ.σ₀ x R (Λ.pay0 j t b) = Λ.σR x R (Λ.pay0 j t b) := by
  grind [σ₀, pay0, vRec]

/-- The variables of the networks hold the arrays of the comparator networks. -/
private theorem σ₀_arrAt {j ℓ w b : ℕ} (hℓ : ℓ ≤ Λ.L) (hw : w < Λ.N) (hb : b < Λ.P) :
    Λ.σ₀ x R (Λ.arrAt j ℓ w b) = Λ.netArr x R j ℓ w b := by
  cases ℓ with
  | zero => simp [σ₀_pay0, netArr, cmpRun, pay0Val, hb]
  | succ ℓ => simpa using σ₀_vArr x R Λ hℓ hw hb

end Layout

namespace Layout

/-! ### The statements of the constraints hold -/

section Meanings

variable {ntm : MultiTapeNTM k Bool State} {κ : ℕ} {x : List Bool} {R : ℕ → StepRecord k State}
  {σ : ℕ → Bool}

local notation "Λ" => layoutOf k State κ
local notation "D" => machineData ntm

private theorem recBit_ctrl {t f : ℕ} (hf : f < (Λ).C) :
    (Λ).recBit x R t f = ctrlBit (Layout.ctrlRec x R t) f := by
  rw [layoutOf_C] at hf
  simp [Layout.recBit, hf]

private theorem recBit_pos {t j i : ℕ} (hi : i < (Λ).W) :
    (Λ).recBit x R t ((Λ).offPos j + i) = ((Λ).posNat R t j).testBit i := by
  have h1 := Nat.mul_add_div_of_lt j hi
  have h2 := Nat.mul_add_mod_of_lt (a := j) hi
  grind [Layout.recBit]

variable (hσ : ∀ v < (layoutOf k State κ).AUX, σ v = (layoutOf k State κ).σ₀ x R v)
include hσ

/-- The constant `true` is true under any assignment that agrees with `Layout.σ₀` below `AUX`. -/
theorem σ_vTT : σ vTT = true := by
  rw [hσ _ (by grind), Layout.σ₀_vTT]

/-- The constant `false` is false under any assignment that agrees with `Layout.σ₀` below `AUX`. -/
theorem σ_vFF : σ vFF = false := by
  rw [hσ _ (by grind), Layout.σ₀_vFF]

private theorem σ_vRec {t f : ℕ} (ht : t < (Λ).N) (hf : f < (Λ).RB) :
    σ ((Λ).vRec t f) = (Λ).recBit x R t f := by
  rw [hσ _ (by grind), Layout.σ₀_vRec x R _ hf]

private theorem σ_ctrl {t f : ℕ} (ht : t < (Λ).N) (hf : f < (Λ).C) :
    σ ((Λ).vRec t f) = ctrlBit (Layout.ctrlRec x R t) f := by
  rw [σ_vRec hσ ht (by grind), recBit_ctrl hf]

private theorem σ_pos {t j i : ℕ} (ht : t < (Λ).N) (hj : j < k) (hi : i < (Λ).W) :
    σ ((Λ).vRec t ((Λ).offPos j + i)) = ((Λ).posNat R t j).testBit i := by
  rw [σ_vRec hσ ht (by grind), recBit_pos hi]

private theorem σ_arrAt {j ℓ w b : ℕ} (hj : j < k) (hℓ : ℓ ≤ (Λ).L) (hw : w < (Λ).N)
    (hb : b < (Λ).P) :
    σ ((Λ).arrAt j ℓ w b) = (Λ).netArr x R j ℓ w b := by
  rw [hσ _ (by grind), Layout.σ₀_arrAt x R _ hℓ hw hb]

private theorem σ_vFlag {j ℓ w : ℕ} (hj : j < k) (hℓ : ℓ < (Λ).L) (hw : w < (Λ).N) :
    σ ((Λ).vFlag j ℓ w) = (Λ).netFlag x R j ℓ w := by
  rw [hσ _ (by grind), Layout.σ₀_vFlag x R _ hℓ hw]

omit hσ in
private theorem posNat_bounds (hR : StepRecord.Valid ntm x (Λ).N R) {t j : ℕ} (ht : t < (Λ).N)
    (hj : j < k) : (Λ).N - t ≤ (Λ).posNat R t j ∧ (Λ).posNat R t j ≤ (Λ).N + t ∧
      ((Λ).posNat R t j : ℤ) = (R t).pos ⟨j, hj⟩ + (Λ).N := by
  have h := abs_le.1 (StepRecord.abs_pos_le hR t ht ⟨j, hj⟩)
  simp only [Layout.posNat, dite_eq_left hj]
  omega

end Meanings

section Families

variable {ntm : MultiTapeNTM k Bool State} {κ : ℕ} {x : List Bool} {R : ℕ → StepRecord k State}
  {σ : ℕ → Bool}

local notation "Λ" => layoutOf k State κ
local notation "D" => machineData ntm

variable (hR : StepRecord.Valid ntm x (layoutOf k State κ).N R)
include hR

/-- **Consecutive records form allowed pairs of finite parts.** -/
private theorem allowed_ctrlRec {t : ℕ} (ht : t + 1 < (Λ).N) :
    Ctrl.Allowed ntm (Layout.ctrlRec x R t) (Layout.ctrlRec x R (t + 1)) := by
  have hf := hR.follows t ht
  rcases hs : (R t).state with _ | q
  · simp only [StepRecord.Follows, hs] at hf
    simp [Ctrl.Allowed, Layout.ctrlRec, hs, hf.1, hf.2.2.2]
  · simp only [StepRecord.Follows, hs] at hf
    have htr := hR.trans t (by omega) q hs
    simp only [Ctrl.Allowed, Layout.ctrlRec_state, Layout.ctrlRec_out, hs, hf.1, hf.2.2.2]
    simp only [Layout.ctrlRec, hs, Ctrl.action, StepRecord.cellAfter, implies_true, and_true]
    exact htr

private theorem pos_succ_ctrlRec {t : ℕ} (ht : t + 1 < (Λ).N) (j : Fin k) :
    (R (t + 1)).pos j = (R t).pos j + (((Layout.ctrlRec x R t).move j : SignType) : ℤ) := by
  have hf := hR.follows t ht
  rcases hs : (R t).state with _ | q <;>
    simp only [StepRecord.Follows, hs] at hf <;> simp [Layout.ctrlRec, hs, hf.2.2.1]

variable (hσ : ∀ v < (layoutOf k State κ).AUX, σ v = (layoutOf k State κ).σ₀ x R v)
include hσ

private theorem meaning_init : (Λ).Meaning D (x[·]?) σ .init 0 := by
  simp only [Layout.Meaning, Layout.initLits, List.forall_mem_append, Layout.litsHold_fieldLits]
  refine ⟨⟨fun i hi => ?_, fun l hl => ?_⟩, fun i hi => ?_⟩
  · have hS : i < stWidth State := by simpa [machineData] using hi
    rw [Nat.zero_add, σ_ctrl hσ (by grind) (by grind), ctrlBit_state _ hS,
      Layout.ctrlRec_state, hR.init_state]
    simp [machineData, List.getD_eq_getElem?_getD, hS]
  · obtain ⟨j, hj, hl⟩ := List.mem_flatMap.1 hl
    rw [List.mem_range, layoutOf_k] at hj
    refine ((Λ).litsHold_fieldLits.2 fun i hi => ?_) l hl
    rw [BitString.length_lowBits] at hi
    rw [σ_pos hσ (by grind) hj hi, BitString.getD_lowBits hi]
    have he := (posNat_bounds hR (t := 0) (by grind) hj).2.2
    rw [hR.init_pos] at he
    congr 1; omega
  · rw [Layout.length_two] at hi
    rw [σ_ctrl hσ (by grind) (by grind), layoutOf_S, ctrlBit_out _ hi,
      Layout.ctrlRec_out, hR.init_out, Layout.getD_two _ hi]

private theorem meaning_final : (Λ).Meaning D (x[·]?) σ .final 0 := by
  simp only [Layout.Meaning, Layout.finalLits, List.forall_mem_append, Layout.litsHold_fieldLits]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hS : i < stWidth State := by simpa [machineData] using hi
    rw [Nat.zero_add, σ_ctrl hσ (by grind) (by grind), ctrlBit_state _ hS,
      Layout.ctrlRec_state, hR.final_state]
    simp [machineData, List.getD_eq_getElem?_getD, hS]
  · rw [Layout.length_two] at hi
    rw [σ_ctrl hσ (by grind) (by grind), layoutOf_S, ctrlBit_out _ hi,
      Layout.ctrlRec_out, hR.final_out, Layout.getD_two _ hi]

private theorem meaning_step {t : ℕ} (ht : t + 1 < (Λ).N) : (Λ).Meaning D (x[·]?) σ .step t := by
  set c := Layout.ctrlRec x R t
  set c' := Layout.ctrlRec x R (t + 1)
  refine ⟨_, List.mem_map.2 ⟨pairBits c c', List.mem_map.2 ⟨(c, c'),
    mem_allowedPairs.2 (allowed_ctrlRec hR ht), rfl⟩, rfl⟩, fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range, layoutOf_C] at hi
  simp only [layoutOf_C, getD_pairBits c c' hi]
  split_ifs with hiC
  · simp only [hiC, ite_true]
    exact σ_ctrl hσ (by omega) (by rwa [layoutOf_C])
  · simp only [hiC, ite_false]
    exact σ_ctrl hσ ht (by rw [layoutOf_C]; omega)

private theorem meaning_inSym (hs : ntm.SweepsInput) {inst : ℕ} (hinst : inst < (Λ).count .inSym) :
    (Λ).Meaning D (x[·]?) σ .inSym inst := by
  simp only [Layout.Meaning, Layout.inSymLits, Layout.litsHold_fieldLits, Layout.length_two]
  intro i hi
  rw [σ_ctrl hσ hinst (by grind), layoutOf_S, ctrlBit_inSym _ hi, Layout.ctrlRec_inSym,
    (StepRecord.inPos_eq_sweepPos hs hR inst hinst).1, StepRecord.inSym_sweepPos,
    Layout.getD_two _ hi]

private theorem meaning_head {inst : ℕ} (hinst : inst < (Λ).count .workMove) :
    (Λ).Meaning D (x[·]?) σ .workMove inst := by
  simp only [Layout.count, layoutOf_k] at hinst
  simp only [Layout.Meaning, layoutOf_k, Layout.length_posPairs]
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
  set t := inst / k
  set j := inst % k
  have ht : t + 1 < (Λ).N := by have := (Nat.div_lt_iff_lt_mul hk).2 hinst; grind
  have hj : j < k := Nat.mod_lt _ hk
  obtain ⟨hlo, hhi, he⟩ := posNat_bounds hR (t := t) (by omega) hj
  obtain ⟨-, hhi', he'⟩ := posNat_bounds hR (t := t + 1) ht hj
  have hpos := pos_succ_ctrlRec hR ht ⟨j, hj⟩
  set m := (Layout.ctrlRec x R t).move ⟨j, hj⟩
  set f := fun i => ((Λ).posNat R t j).testBit i
  have hfv : bitsVal f (Λ).W = (Λ).posNat R t j := bitsVal_testBit _ _ (by grind)
  have hadd := Layout.bitsVal_addTarget_moveBit (w := (Λ).W) m f (by omega) (by grind)
  have hdig : ∀ i < (Λ).W, addTarget (moveBit m 0) (moveBit m 1) f i =
      ((Λ).posNat R (t + 1) j).testBit i :=
    (Layout.digits_iff (by grind)).2 (by omega)
  have hM : ∀ b < 2, σ ((Λ).vRec t ((Λ).offTape j + (4 + b))) = moveBit m b := fun b hb => by
    rw [σ_ctrl hσ (by omega) (by grind), layoutOf_offTape, ← Nat.add_assoc,
      ctrlBit_move _ ⟨j, hj⟩ hb]
  intro i hi
  rw [(Λ).getD_posPairs hi, hM 0 (by omega), hM 1 (by omega), σ_pos hσ ht hj hi, ← hdig i hi]
  exact (addTarget_congr fun j' hj' => by
    rw [(Λ).getD_posPairs (by omega : j' < (Λ).W),
      σ_pos hσ (by omega) hj (by omega)]).symm

omit hR in
private theorem meaning_switch {inst : ℕ} (hinst : inst < (Λ).count .switch) :
    (Λ).Meaning D (x[·]?) σ .switch inst := by
  simp only [Layout.count, layoutOf_k] at hinst
  simp only [Layout.Meaning]
  set b := inst % (Λ).P
  set w := inst / (Λ).P % (Λ).N
  set ℓ := inst / (Λ).P / (Λ).N % (Λ).L
  set j := inst / (Λ).P / (Λ).N / (Λ).L
  have hb : b < (Λ).P := Nat.mod_lt _ (Λ).P_pos
  have hw : w < (Λ).N := Nat.mod_lt _ (Λ).N_pos
  have hℓ : ℓ < (Λ).L := Nat.mod_lt _ (Λ).L_pos
  have hj : j < k := (Nat.div_lt_iff_lt_mul (Λ).L_pos).2
    ((Nat.div_lt_iff_lt_mul (Λ).N_pos).2 ((Nat.div_lt_iff_lt_mul (Λ).P_pos).2 hinst))
  rw [σ_arrAt hσ hj hℓ hw hb,
    σ_arrAt hσ hj hℓ.le (partner_lt ((Λ).expo_lt hℓ) hw) hb,
    σ_arrAt hσ hj hℓ.le hw hb,
    σ_vFlag hσ hj hℓ ((low_le _ _).trans_lt hw)]
  simp only [Layout.netArr, Layout.netFlag, cmpRun_take_succ _ _ _ hℓ, swapLayer, swapSource,
    Layout.expo]
  cases cmpFlags (Λ).keyOf (dirFn (Λ).τ true) (schedule (Λ).τ) ((Λ).pay0Val x R j) ℓ _ <;> rfl

end Families

/-! ### The sorted records -/

section Sorted

variable {ntm : MultiTapeNTM k Bool State} {κ : ℕ} {x : List Bool} {R : ℕ → StepRecord k State}
  {σ : ℕ → Bool}

local notation "Λ" => layoutOf k State κ
local notation "D" => machineData ntm

private theorem pay0Val_time {j t b : ℕ} (hb : b < (Λ).τ) :
    (Λ).pay0Val x R j t b = t.testBit b := by
  grind [Layout.pay0Val, Layout.σR]

private theorem pay0Val_pos {j t i : ℕ} (hj : j < k) (hi : i < (Λ).W) :
    (Λ).pay0Val x R j t ((Λ).τ + i) = ((Λ).posNat R t j).testBit i := by
  rw [Layout.pay0Val, ite_eq_left (by grind), (Λ).pay0_pos _ _ hi,
    Layout.σR_vRec x R _ (by grind), recBit_pos hi]

private theorem pay0Val_read {j t i : ℕ} (hj : j < k) (hi : i < 2) :
    (Λ).pay0Val x R j t ((Λ).τ + (Λ).W + i) = symBit ((R t).reads ⟨j, hj⟩) i := by
  rw [Layout.pay0Val, ite_eq_left (by grind), (Λ).pay0_read _ _ hi,
    Layout.σR_vRec x R _ (by grind), recBit_ctrl (by grind), layoutOf_offTape,
    ctrlBit_read _ ⟨j, hj⟩ hi, Layout.ctrlRec_read]

private theorem pay0Val_after {j t i : ℕ} (hj : j < k) (hi : i < 2) :
    (Λ).pay0Val x R j t ((Λ).τ + (Λ).W + 2 + i) = symBit ((R t).cellAfter ⟨j, hj⟩) i := by
  rw [Layout.pay0Val, ite_eq_left (by grind), (Λ).pay0_after,
    Layout.σR_vRec x R _ (by grind), recBit_ctrl (by grind), layoutOf_offTape,
    ctrlBit_after _ ⟨j, hj⟩ hi, Layout.ctrlRec_after]

variable (hR : StepRecord.Valid ntm x (layoutOf k State κ).N R)
include hR

private theorem keyOf_pay0Val {j t : ℕ} (hj : j < k) (ht : t < (Λ).N) :
    (Λ).keyOf ((Λ).pay0Val x R j t) = t + 2 ^ (Λ).τ * (Λ).posNat R t j := by
  have := posNat_bounds hR ht hj
  rw [Layout.keyOf, bitsVal_add, bitsVal_congr fun _ hb => pay0Val_time hb,
    bitsVal_testBit _ _ ht, bitsVal_congr fun _ hi => pay0Val_pos hj hi,
    bitsVal_testBit _ _ (by grind)]

/-- The end of the comparator network of tape `j` permutes the records, with increasing keys. -/
private theorem netArr_sorted {j : ℕ} (hj : j < k) :
    ∃ π : Equiv.Perm (Fin (Λ).N), (∀ w : Fin (Λ).N,
      (Λ).netArr x R j (Λ).L w = (Λ).pay0Val x R j (π w)) ∧
      ∀ u (hu : u < (Λ).N), 0 < u →
        (π ⟨u - 1, by omega⟩ : ℕ) + 2 ^ (Λ).τ * (Λ).posNat R (π ⟨u - 1, by omega⟩) j <
          π ⟨u, hu⟩ + 2 ^ (Λ).τ * (Λ).posNat R (π ⟨u, hu⟩) j := by
  have hN : (Λ).N = 2 ^ (Λ).τ := rfl
  obtain ⟨π, hπ⟩ := exists_perm_stage (fun p hp => (mem_schedule hp).1.trans_le (mem_schedule hp).2)
    (cmpFlags (Λ).keyOf (dirFn (Λ).τ true) (schedule (Λ).τ) ((Λ).pay0Val x R j))
    ((Λ).pay0Val x R j) (Λ).L le_rfl
  have hfinal : ∀ w : Fin (2 ^ (Λ).τ), (Λ).netArr x R j (Λ).L w = (Λ).pay0Val x R j (π w) :=
    fun w => by rw [← hπ w, stage_cmpFlags _ _ _ _ (Λ).L le_rfl]; rfl
  refine ⟨π, hfinal, fun u hu h0 => ?_⟩
  have hmono := monotone_cmpRun_schedule (Λ).keyOf (Λ).τ ((Λ).pay0Val x R j)
  have hcmp : cmpRun (Λ).keyOf (dirFn (Λ).τ true) (schedule (Λ).τ) ((Λ).pay0Val x R j) =
      (Λ).netArr x R j (Λ).L := by simp [Layout.netArr, Layout.L]
  have hτ : arity (Λ).τ = (Λ).N := arity_eq_two_pow _
  have hle := hmono (show (⟨u - 1, by omega⟩ : Fin (arity (Λ).τ)) ≤ ⟨u, by omega⟩
    from Fin.mk_le_mk.2 (by omega))
  simp only [hcmp, Function.comp_apply, hfinal ⟨u - 1, by omega⟩, hfinal ⟨u, by omega⟩] at hle
  rw [keyOf_pay0Val hR hj ((π _).isLt.trans_eq hN.symm),
    keyOf_pay0Val hR hj ((π _).isLt.trans_eq hN.symm)] at hle
  refine hle.lt_of_ne fun heq => ?_
  have h1 := congrArg (· % 2 ^ (Λ).τ) heq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (π _).isLt] at h1
  exact absurd (π.injective (Fin.ext h1)) (by simp [Fin.ext_iff]; omega)

variable (hσ : ∀ v < (layoutOf k State κ).AUX, σ v = (layoutOf k State κ).σ₀ x R v)
include hσ

private theorem meaning_sorted {inst : ℕ} (hinst : inst < (Λ).count .sorted) :
    (Λ).Meaning D (x[·]?) σ .sorted inst := by
  simp only [Layout.count, layoutOf_k] at hinst
  simp only [Layout.Meaning]
  set j := inst / (Λ).N
  set u := inst % (Λ).N
  have hj : j < k := (Nat.div_lt_iff_lt_mul (Λ).N_pos).2 hinst
  have hu : u < (Λ).N := Nat.mod_lt _ (Λ).N_pos
  obtain ⟨π, hfinal, hkey⟩ := netArr_sorted hR hj
  have hσA : ∀ (w : Fin (Λ).N) {b}, b < (Λ).P →
      σ ((Λ).arrAt j (Λ).L w b) = (Λ).pay0Val x R j (π w) b := fun w b hb =>
    (σ_arrAt hσ hj le_rfl w.isLt hb).trans (congrFun (hfinal w) b)
  set t := π ⟨u, hu⟩ with ht
  have hpeq : ∀ s < (Λ).N, ∀ s' < (Λ).N, (R s).pos ⟨j, hj⟩ = (R s').pos ⟨j, hj⟩ ↔
      (Λ).posNat R s j = (Λ).posNat R s' j := fun s hs s' hs' => by
    have := posNat_bounds hR hs hj
    have := posNat_bounds hR hs' hj
    omega
  have hreads := (hR.reads_eq t t.isLt ⟨j, hj⟩).trans
    (StepRecord.tapeAt_of_sorted R ⟨j, hj⟩ le_rfl π (fun s => (Λ).posNat R s j) hpeq hkey t)
  have hsymm : (π.symm t : ℕ) = u := by simp [ht]
  have hreadBit : ∀ i < 2, σ ((Λ).arrAt j (Λ).L u ((Λ).τ + (Λ).W + i)) =
      symBit ((R t).reads ⟨j, hj⟩) i := fun i hi =>
    (hσA ⟨u, hu⟩ (by grind)).trans (pay0Val_read hj hi)
  have hr0 : σ ((Λ).arrAt j (Λ).L u ((Λ).τ + (Λ).W)) = symBit ((R t).reads ⟨j, hj⟩) 0 := by
    simpa using hreadBit 0 (by omega)
  have hr1 := hreadBit 1 (by omega)
  split_ifs with hu0
  · have hnone : (R t).reads ⟨j, hj⟩ = none := by
      rw [hreads, dite_eq_right (fun h => by omega)]
    simp [← hu0, hr0, hr1, hnone, symBit]
  · set t' := π ⟨u - 1, by omega⟩ with ht'
    have hposBit : ∀ (w : Fin (Λ).N) {i}, i < (Λ).W →
        σ ((Λ).arrAt j (Λ).L w ((Λ).τ + i)) = ((Λ).posNat R (π w) j).testBit i := fun w i hi =>
      (hσA w (by grind)).trans (pay0Val_pos hj hi)
    have hsame_iff : (∀ q ∈ (Λ).samePairs j u, σ q.1 = σ q.2) ↔
        (Λ).posNat R t' j = (Λ).posNat R t j := by
      simp only [Layout.samePairs, List.mem_map, List.mem_range, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      have := posNat_bounds hR t'.isLt hj
      have := posNat_bounds hR t.isLt hj
      refine ⟨fun hs => ?_, fun hp i hi => ?_⟩
      · rw [← bitsVal_testBit ((Λ).posNat R t' j) (Λ).W (by grind),
          ← bitsVal_testBit ((Λ).posNat R t j) (Λ).W (by grind)]
        exact bitsVal_congr fun i hi => by
          simpa [hposBit ⟨u - 1, by omega⟩ hi, hposBit ⟨u, hu⟩ hi] using hs i hi
      · rw [hposBit ⟨u - 1, by omega⟩ hi, hposBit ⟨u, hu⟩ hi, hp]
    have hidx : ∀ h, π ⟨(π.symm t : ℕ) - 1, h⟩ = t' := fun h => by
      simp [ht', hsymm]
    refine ⟨?_, fun hsame => ?_, fun hr => ?_, fun hr => ?_⟩
    · have hkl : bitsVal (fun b => σ (((Λ).keyPairs j u).getD b (0, 0)).1) ((Λ).τ + (Λ).W) =
          (Λ).keyOf ((Λ).pay0Val x R j t') :=
        bitsVal_congr fun b hb => by
          rw [(Λ).getD_keyPairs hb]; exact hσA ⟨u - 1, by omega⟩ (by grind)
      have hkr : bitsVal (fun b => σ (((Λ).keyPairs j u).getD b (0, 0)).2) ((Λ).τ + (Λ).W) =
          (Λ).keyOf ((Λ).pay0Val x R j t) :=
        bitsVal_congr fun b hb => by
          rw [(Λ).getD_keyPairs hb]; exact hσA ⟨u, hu⟩ (by grind)
      rw [Layout.length_keyPairs, hkl, hkr, keyOf_pay0Val hR hj t'.isLt,
        keyOf_pay0Val hR hj t.isLt]
      exact hkey u hu (by omega)
    · have hcell : (R t).reads ⟨j, hj⟩ = (R t').cellAfter ⟨j, hj⟩ := by
        rw [hreads, dite_eq_left ⟨by omega, by rw [hidx]; exact hsame_iff.1 hsame⟩, hidx]
      have ha : ∀ i < 2, σ ((Λ).arrAt j (Λ).L (u - 1) ((Λ).τ + (Λ).W + 2 + i)) =
          symBit ((R t').cellAfter ⟨j, hj⟩) i := fun i hi =>
        (hσA ⟨u - 1, by omega⟩ (by grind)).trans (pay0Val_after hj hi)
      exact ⟨by simpa [hr0, hcell] using (ha 0 (by omega)).symm,
        by rw [hr1, hcell, ha 1 (by omega)]⟩
    · refine hsame_iff.2 (by_contra fun hne => ?_)
      have hnone : (R t).reads ⟨j, hj⟩ = none := by
        rw [hreads, dite_eq_right fun h => hne (by simpa [hidx] using h.2)]
      simp [hr0, hnone, symBit] at hr
    · refine hsame_iff.2 (by_contra fun hne => ?_)
      have hnone : (R t).reads ⟨j, hj⟩ = none := by
        rw [hreads, dite_eq_right fun h => hne (by simpa [hidx] using h.2)]
      simp [hr1, hnone, symBit] at hr

end Sorted

/-! ### Every statement -/

section AllMeanings

variable {ntm : MultiTapeNTM k Bool State} {κ : ℕ} {x : List Bool} {R : ℕ → StepRecord k State}
  {σ : ℕ → Bool}

local notation "Λ" => layoutOf k State κ
local notation "D" => machineData ntm

variable (hR : StepRecord.Valid ntm x (layoutOf k State κ).N R)
  (hσ : ∀ v < (layoutOf k State κ).AUX, σ v = (layoutOf k State κ).σ₀ x R v)
include hR hσ

/-- **The assignment of a valid sequence of records makes every statement true**, for a machine
that sweeps its input. -/
theorem meaning_of_valid (hs : ntm.SweepsInput) {fam : Family} {inst : ℕ}
    (hinst : inst < (Λ).count fam) :
    (Λ).Meaning D (x[·]?) σ fam inst := by
  cases fam
  · exact ⟨σ_vTT hσ, σ_vFF hσ⟩
  · exact meaning_init hR hσ
  · exact meaning_final hR hσ
  · exact meaning_step hR hσ (by grind)
  · exact meaning_inSym hR hσ hs hinst
  · exact meaning_head hR hσ hinst
  · exact meaning_sorted hR hσ hinst
  · exact meaning_switch hσ hinst

end AllMeanings

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
