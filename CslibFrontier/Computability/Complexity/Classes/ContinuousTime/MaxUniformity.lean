/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalHigh
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Semantics
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Tactic.LogSpace

/-!
# Uniform Boolean circuit constructions for the `MAX` continuous-time flow

Discharges all five `nc1Discipline` circuit-compilation obligations for both bounded-entry `MAX`
(`BoundedMaxInstance B`, feeding raw `a.entries` directly into the replicator ODE) and
arbitrary-bit-width `MAX` (`MaxInstance`, precomputing the unique-maximum indicator in
`nc1Discipline.paramClass = LogspaceUniformNC 1` into `{2, 3}`):

* `maxField_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` generation of `maxVectorField`
  via `mem_LogspaceUniformAC_zero_unaryQuery` and logspace unary-pair tokenization.
* `maxDecode_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` decoding of `List.findIdx id`
  via `mem_LogspaceUniformAC_zero_of_dnf_range`.
* `maxShape_uniform`, `boundedMaxShape_uniform`, `maxIndicatorParams_uniform`,
  `boundedMaxParams_uniform`: `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` uniform extraction of
  shape and parameters from `encIntList`, compiled via a shared layered `TC⁰` builder
  (`LayeredTCSpec`) and `Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.
* `maxInit_uniform`, `boundedMaxInit_uniform`: `LogspaceUniformNCAll` initialization of the simplex
  barycenter `(1/m, ..., 1/m)` via `TC⁰ ⊆ L ⊆ NL ⊆ LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll`
  (`LogspaceUniformTC_zero_subset_L`, `NL_subset_logspaceUniformNC_two`) and logspace transducers.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman,
  *A Theory of Complexity for Continuous Time Systems*][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM


/-! ### Part 6: Uniformity theorems (`NC¹` shape/params and `NC` init via `L ⊆ NL ⊆ NC²`) -/

private theorem mem_TC0_of_maxTC_layer (q : MaxTCQuery) (l : ℕ) (hl : l ≤ 21)
    (L : Language Bool)
    (hout : ∀ (N : ℕ) (x : BitString N), evalL q l N x 0 0 0 0 = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 :=
  (maxTC q l).mem_logspaceUniformTC_zero L (maxVal q) (fun _ x i => by simp [maxVal, i.isLt])
    (maxTC_hval_gate q l) fun N x => by
      rw [maxTC_outW q hl N, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      exact hout N x

private theorem mem_TC0_of_maxTC (q : MaxTCQuery) (L : Language Bool)
    (hout : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 :=
  mem_TC0_of_maxTC_layer q 21 le_rfl L hout

private theorem shape_uniform_of_tc {α : Type} (enc : α ↪ List Bool) (q : MaxTCQuery)
    (len : α → ℕ) (hle : ∀ a, len a ≤ (enc a).length)
    (heval : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔
      ∃ (a : α) (k : ℕ), List.ofFn x = encBitQuery enc (k, a) ∧ k < len a) :
    BitComputableIn nc1Discipline.paramClass enc encUnary len := by
  refine ⟨⟨fun L => L, by fun_prop, fun a => by simpa [encUnary_apply] using hle a⟩, ?_, ?_⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputBitLanguage, encUnary_apply]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ =>
      ⟨fun hk => by simp [hk], fun hk => by by_cases hlt : k < len a <;> simp_all⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputLenLanguage, encUnary_apply, List.length_replicate]
    rfl

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for arbitrary-bit-width
`MaxInstance`. -/
theorem maxShape_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc encMaxInstance .shape (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shape_eval x

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for bounded-entry
`BoundedMaxInstance B`. -/
theorem boundedMaxShape_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc (encBoundedMaxInstance B) (.shapeB B) (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shapeB_eval B x

/-- Uniform `NC¹` extraction of the unique-maximum `{2, 3}` indicator parameters
`maxIndicatorParams a` for arbitrary-bit-width `MaxInstance`. -/
theorem maxIndicatorParams_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encRatList
      (fun a => List.ofFn (maxIndicatorParams a)) := by
  refine ⟨⟨fun L => 17 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_indicator_length]
    exact Nat.mul_le_mul_left 17 (length_le_length_encList encIntBin a.entries)
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorBit _ fun N x => ?_)
    rw [indicatorBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorLen _ fun N x => ?_)
    rw [indicatorLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC¹` extraction of the rational parameters `maxParams a.toMaxInstance` for
bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxParams_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn (maxParams a.toMaxInstance)) := by
  refine ⟨⟨fun L => 5 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_maxParams_length]
    have henc : ((encBoundedMaxInstance B) a).length = (encIntList a.entries).length := rfl
    have hl : a.entries.length ≤ (encIntList a.entries).length :=
      length_le_length_encList encIntBin a.entries
    dsimp only
    omega
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedBit B) _ fun N x => ?_)
    rw [boundedBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedLen B) _ fun N x => ?_)
    rw [boundedLen_eval]
    simp only [outputLenLanguage]
    rfl

private def takeHeaderT : Transducer Bool Bool where
  q₀ := true
  step q b := (q && b, if q && b then [true] else [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem takeHeaderT_run_false (w : List Bool) : takeHeaderT.run false w = [] := by
  induction w with | nil => rfl | cons b w ih => simpa [takeHeaderT] using ih

private theorem takeHeaderT_run (n : ℕ) (rest : List Bool) :
    takeHeaderT.run true (List.replicate n true ++ false :: rest) = List.replicate n true := by
  induction n with
  | zero => simpa [takeHeaderT] using takeHeaderT_run_false rest
  | succ n ih => simpa [takeHeaderT, Transducer.run_cons, List.replicate_succ] using ih

private def dropHeaderT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (false, [])
    | false, false => (true, [])
    | true, b => (true, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem dropHeaderT_run_true (w : List Bool) : dropHeaderT.run true w = w := by
  induction w with | nil => rfl | cons b w ih => simpa [dropHeaderT] using ih

private theorem dropHeaderT_run (n : ℕ) (rest : List Bool) :
    dropHeaderT.run false (List.replicate n true ++ false :: rest) = rest := by
  induction n with
  | zero => simpa [dropHeaderT] using dropHeaderT_run_true rest
  | succ n ih => simpa [dropHeaderT, Transducer.run_cons, List.replicate_succ] using ih

private def frameCount'T : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [true])
    | true, _ => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem frameCount'T_run_delimit (w rest : List Bool) :
    frameCount'T.run false (delimit w ++ rest) = true :: frameCount'T.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [delimit_cons, Transducer.run_cons, frameCount'T] using ih

private theorem frameCount'T_run_encIntList (l : List ℤ) :
    frameCount'T.run false (encIntList l) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [encIntList, encList_cons, frameCount'T_run_delimit, ← encIntList, ih, List.length_cons,
      List.replicate_succ]

private theorem logspace_invRatBit :
    ComputableInLogSpace (fun p : ℕ × ℕ => invRatBit p.2 p.1)
      (encProd encUnary encUnary) encBool :=
  (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
      (fun p : ℕ × ℕ => decide (p.1 = 2 * p.2.size + 10)) _ encBool)
    (ComputableInLogSpace.const false)
    (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
        (fun p : ℕ × ℕ => decide (p.1 % 2 = 0)) _ encBool)
      (ComputableInLogSpace.const true)
      (ComputableInLogSpace.ite (by
          logspace : ComputableInLogSpace (fun p : ℕ × ℕ =>
            decide (p.1 / 2 = 0) || decide (p.1 / 2 = 2) || decide (p.1 / 2 = 3)) _ encBool)
        (ComputableInLogSpace.const true)
        (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
            (fun p : ℕ × ℕ => decide (p.1 / 2 < 5)) _ encBool)
          (ComputableInLogSpace.const false)
          (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
            (fun p : ℕ × ℕ => (p.1 / 2 - 5, p.2)) _ (encProd encUnary encUnary))))))).congr_fun
    fun p => by simp [invRatBit, Bool.or_eq_true, decide_eq_true_eq, Bool.or_assoc]

private theorem mem_NC_of_valid_pred {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (hdrop : ∀ a k, encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a)
    (hcount : ∀ a, frameCount'T.run false (enc a) = List.replicate (lenFn a) true)
    (valid : List Bool → Bool) (hvalid : ComputableInLogSpace valid encBits encBool)
    (hvalid_iff : ∀ w, valid w = true ↔ ∃ (a : α) (k : ℕ), w = encBitQuery enc (k, a))
    (pred : ℕ → ℕ → Bool)
    (hpred : ComputableInLogSpace (fun p : ℕ × ℕ => pred p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    {w : List Bool | ∃ a k, w = encBitQuery enc (k, a) ∧ pred k (lenFn a) = true} ∈
      LogspaceUniformNCAll := by
  have hK : ComputableInLogSpace (fun w : List Bool => (takeHeaderT.run true w).length / 2)
      encBits encUnary :=
    ComputableInLogSpace.unaryDiv
      (ComputableInLogSpace.bitsLength.comp (takeHeaderT.computableInLogSpace fun _ => rfl))
      (ComputableInLogSpace.const 2)
  have hd : ComputableInLogSpace (dropHeaderT.run false) encBits encBits :=
    dropHeaderT.computableInLogSpace fun _ => rfl
  have hf : ComputableInLogSpace (frameCount'T.run false) encBits encBits :=
    frameCount'T.computableInLogSpace fun _ => rfl
  have hM : ComputableInLogSpace
      (fun w : List Bool => (frameCount'T.run false (dropHeaderT.run false w)).length)
      encBits encUnary :=
    ComputableInLogSpace.bitsLength.comp (hf.comp hd)
  have hP := hpred.comp' (ComputableInLogSpace.pair hK hM)
  have hKM : ∀ (a : α) (k : ℕ),
      (takeHeaderT.run true (encBitQuery enc (k, a))).length / 2 = k ∧
      (frameCount'T.run false (dropHeaderT.run false (encBitQuery enc (k, a)))).length =
        lenFn a := fun a k =>
    ⟨by rw [hdrop, takeHeaderT_run, List.length_replicate]
        omega,
     by rw [hdrop, dropHeaderT_run, hcount, List.length_replicate]⟩
  refine mem_LogspaceUniformNCAll.mpr ⟨2, NL_subset_logspaceUniformNC_two (L_subset_NL
    ⟨_, ComputableInLogSpace.bool_and hvalid hP, fun w => ?_⟩)⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true]
  refine ⟨fun ⟨a, k, hw, hk⟩ => ?_, fun ⟨hv, hchk⟩ => ?_⟩
  · refine ⟨(hvalid_iff w).mpr ⟨a, k, hw⟩, ?_⟩
    subst hw
    rwa [(hKM a k).1, (hKM a k).2]
  · obtain ⟨a, k, rfl⟩ := (hvalid_iff w).mp hv
    rw [(hKM a k).1, (hKM a k).2] at hchk
    exact ⟨a, k, rfl, hchk⟩

private theorem init_uniform_of_valid {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (h2 : ∀ a, 2 ≤ lenFn a) (hlen : ∀ a, lenFn a ≤ (enc a).length)
    (hdrop : ∀ a k, encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a)
    (hcount : ∀ a, frameCount'T.run false (enc a) = List.replicate (lenFn a) true)
    (valid : List Bool → Bool) (hvalid : ComputableInLogSpace valid encBits encBool)
    (hvalid_iff : ∀ w, valid w = true ↔ ∃ (a : α) (k : ℕ), w = encBitQuery enc (k, a)) :
    BitComputableIn nc1Discipline.initClass enc encRatList
      (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) := by
  have hlenP : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.1 < p.2 * (2 * p.2.size + 11)))
      (encProd encUnary encUnary) encBool := by logspace
  have hbitP : ComputableInLogSpace (fun p : ℕ × ℕ =>
      decide (p.1 < p.2 * (2 * p.2.size + 11)) && invRatBit p.2 (p.1 % (2 * p.2.size + 11)))
      (encProd encUnary encUnary) encBool :=
    ComputableInLogSpace.bool_and hlenP (logspace_invRatBit.comp' (by
      logspace : ComputableInLogSpace (fun p : ℕ × ℕ =>
        (p.1 % (2 * p.2.size + 11), p.2)) _ (encProd encUnary encUnary)))
  refine ⟨⟨fun L => 2 * L ^ 2 + 11 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    have hl := hlen a
    rw [encRatList_inv_length (lenFn a) hm]
    calc lenFn a * (2 * (lenFn a).size + 11)
        ≤ lenFn a * (2 * lenFn a + 11) := Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr Nat.lt_two_pow_self)) 11)
      _ ≤ (enc a).length * (2 * (enc a).length + 11) :=
          Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 11)
      _ = 2 * (enc a).length ^ 2 + 11 * (enc a).length := by ring
  · suffices h : outputBitLanguage enc encRatList
        (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) =
      {w | ∃ a k, w = encBitQuery enc (k, a) ∧
        (decide (k < lenFn a * (2 * (lenFn a).size + 11)) &&
          invRatBit (lenFn a) (k % (2 * (lenFn a).size + 11))) = true} by
      rw [h]
      exact mem_NC_of_valid_pred enc lenFn hdrop hcount valid hvalid hvalid_iff
        (fun k m =>
          decide (k < m * (2 * m.size + 11)) && invRatBit m (k % (2 * m.size + 11))) hbitP
    ext w
    simp only [outputBitLanguage]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ => ?_
    have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    rw [encRatList_inv_getElem?_iff (lenFn a) hm k]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · suffices h : outputLenLanguage enc encRatList
        (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) =
      {w | ∃ a k, w = encBitQuery enc (k, a) ∧
        decide (k < lenFn a * (2 * (lenFn a).size + 11)) = true} by
      rw [h]
      exact mem_NC_of_valid_pred enc lenFn hdrop hcount valid hvalid hvalid_iff
        (fun k m => decide (k < m * (2 * m.size + 11))) hlenP
    ext w
    simp only [outputLenLanguage]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ => ?_
    have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    rw [encRatList_inv_length (lenFn a) hm]
    simp only [decide_eq_true_eq]

private theorem encBitQuery_eq {α : Type} (enc : α ↪ List Bool) (a : α) (k : ℕ) :
    encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a := by
  dsimp only [encBitQuery]
  rw [encProd_apply, encUnary_apply, delimit_replicate_true, List.append_assoc]
  rfl

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for arbitrary-bit-width `MaxInstance`, via `TC⁰ ⊆ L ⊆ NL ⊆ LogspaceUniformNC 2`. -/
theorem maxInit_uniform :
    BitComputableIn nc1Discipline.initClass encMaxInstance encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) := by
  let L_valid : Language Bool :=
    {w | ∃ (a : MaxInstance) (k : ℕ), w = encBitQuery encMaxInstance (k, a)}
  have hTC : L_valid ∈ LogspaceUniformTC 0 :=
    mem_TC0_of_maxTC_layer .shape 12 (by omega) L_valid fun N x => by
      simp only [evalL, ↓reduceIte]
      exact ⟨fun hv => pValidCore_mp x hv, fun ⟨a, k, hx⟩ => pValidCore_mpr x a k hx⟩
  obtain ⟨valid, hvalid, hiff⟩ := LogspaceUniformTC_zero_subset_L hTC
  exact init_uniform_of_valid encMaxInstance (fun a => a.entries.length)
    (fun a => a.two_le_length) (fun a => length_le_length_encList encIntBin a.entries)
    (encBitQuery_eq encMaxInstance) (fun a => frameCount'T_run_encIntList a.entries)
    valid hvalid fun w => (hiff w).symm

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for bounded-entry `BoundedMaxInstance B`, via `TC⁰ ⊆ L ⊆ NL ⊆ LogspaceUniformNC 2`. -/
theorem boundedMaxInit_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.initClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) := by
  let L_validB : Language Bool :=
    {w | ∃ (a : BoundedMaxInstance B) (k : ℕ), w = encBitQuery (encBoundedMaxInstance B) (k, a)}
  have hTC : L_validB ∈ LogspaceUniformTC 0 :=
    mem_TC0_of_maxTC_layer (.shapeB B) 17 (by omega) L_validB fun N x => by
      simp only [evalL, ↓reduceIte, MaxTCQuery.bound?, Bool.and_eq_true]
      refine ⟨fun ⟨hv, hb⟩ => ?_, fun ⟨a, k, hw⟩ => ?_⟩
      · obtain ⟨a, k, hx⟩ := pValidCore_mp x hv
        exact ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩, k, hx⟩
      · have hw' : List.ofFn x = encProd encUnary encMaxInstance (k, a.toMaxInstance) := hw
        exact ⟨pValidCore_mpr x a.toMaxInstance k hw',
          (pAnyBadB_of_encProd_iff B x a.toMaxInstance hw').mpr a.le_bound⟩
  obtain ⟨valid, hvalid, hiff⟩ := LogspaceUniformTC_zero_subset_L hTC
  exact init_uniform_of_valid (encBoundedMaxInstance B) (fun a => a.entries.length)
    (fun a => a.two_le_length) (fun a => length_le_length_encList encIntBin a.entries)
    (encBitQuery_eq (encBoundedMaxInstance B)) (fun a => frameCount'T_run_encIntList a.entries)
    valid hvalid fun w => (hiff w).symm

end Cslib.Complexity.ContinuousTime
