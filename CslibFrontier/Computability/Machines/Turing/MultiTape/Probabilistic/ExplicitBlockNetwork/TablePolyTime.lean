/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.GraphPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime

/-!
# The tables of an explicit block-counting network in polynomial time

The explicit block-counting network on numbers (`Turing.MultiTapePTM.explicitNetworkNum`) is
computable in polynomial time from the input, the block length and the number of intervals in
unary, and the schedule number in binary, provided that `2 ^ b` is bounded by a computed unary
number. Its tables have `2 ^ (number of ports)` entries, at most `(2 ^ b) ^ (2 (3 k + 1) (s + k +
4))`, and each entry decodes letters by arithmetic and evaluates an interval count
(`Turing.MultiTapePTM.computableInPolyTime_localIntervalCount`).

## Main results

* `Turing.MultiTapePTM.computableInPolyTime_decodeControlData`,
  `Turing.MultiTapePTM.computableInPolyTime_contentsCellNum`: decoding letters.
* `Turing.MultiTapePTM.computableInPolyTime_intervalEntryNum`: the tensor of an interval on
  numbers.
* `Turing.MultiTapePTM.computableInPolyTime_explicitNetworkNum`: the explicit network on numbers,
  as its number of edges in unary and its vertices, with ports and table entries in binary.
-/

public section

namespace Turing.MultiTapePTM

open MultiTapeTM ComputableInPolyTime

variable {k s : ℕ} {State : Type} {α : Type} {inp : α ↪ List Bool}

attribute [local fun_prop] computableInPolyTime_digitCount computableInPolyTime_inWindowNum
  computableInPolyTime_edgeTargetNum computableInPolyTime_explicitPortsNum

/-! ### Small numbers and digits -/

/-- A binary number reduced modulo `3`, as an element of `Fin 3`. -/
@[local fun_prop]
private theorem fin3 {v : α → ℕ} (hv : ComputableInPolyTime v inp encNat) :
    ComputableInPolyTime (fun a => (⟨v a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)) inp
      (encFinite (Fin 3)) := by
  have hu : ComputableInPolyTime (fun a => v a % 3) inp encUnary :=
    binary_to_unary_bounded (by polytime) (const 2) fun a => by omega
  have h := (unary_finMod (by norm_num : 0 < 3) (encFinite (Fin 3))).comp hu
  simpa only [Function.comp_def, Nat.mod_mod] using h

/-! ### Decoding letters -/

/-- **Cells of block contents are polynomial-time.** -/
theorem computableInPolyTime_contentsCellNum {b n r : α → ℕ}
    (hb : ComputableInPolyTime b inp encUnary) (hn : ComputableInPolyTime n inp encNat)
    (hr : ComputableInPolyTime r inp encUnary) :
    ComputableInPolyTime (fun a => contentsCellNum k s (b a) (n a) (r a)) inp
      (encSilentOption encBool) := by
  polytime [contentsCellNum, controlCount]

attribute [local fun_prop] computableInPolyTime_contentsCellNum

variable [Finite State]

/-- **Control records of numbers are polynomial-time**, on plain data. -/
theorem computableInPolyTime_decodeControlData (e : State ≃ Fin s) {b n : α → ℕ}
    (hb : ComputableInPolyTime b inp encUnary) (hb0 : ∀ a, 0 < b a)
    (hn : ComputableInPolyTime n inp encNat) :
    ComputableInPolyTime (fun a => decodeControlData (k := k) e (b a) (n a)) inp
      encControlData := by
  have hstate : ComputableInPolyTime (fun a => stateOfFin e
      ⟨min s (n a / (b a ^ (k + 1) * 3)) % (s + 1), Nat.mod_lt _ (by omega)⟩) inp
      (encFinite (Option State)) :=
    (of_finite (encIn := encFinite (Fin (s + 1))) (encOut := encFinite (Option State))
      (stateOfFin e)).comp ((unary_finMod (Nat.succ_pos s) (encFinite (Fin (s + 1)))).comp
        (by polytime))
  have hoff : ComputableInPolyTime (fun a (head : Option (Fin k)) =>
      n a % (b a ^ (k + 1) * 3) / 3 / b a ^ ((finSuccEquiv k).symm head : ℕ) % b a) inp
      (encPi encUnary) :=
    pi fun _ => binary_to_unary_bounded (by polytime) hb fun a => (Nat.mod_lt _ (hb0 a)).le
  exact encControlData_mk_polyTime hstate hoff (by polytime)

/-- Entering control records from letter numbers are polynomial-time. -/
theorem computableInPolyTime_controlDataOfNum (e : State ≃ Fin s) {b n : α → ℕ}
    (hb : ComputableInPolyTime b inp encUnary) (hb0 : ∀ a, 0 < b a)
    (hn : ComputableInPolyTime n inp encNat) :
    ComputableInPolyTime (fun a => controlDataOfNum (k := k) e (b a) (n a)) inp
      encControlData := by
  have _ := computableInPolyTime_decodeControlData (k := k) e hb hb0 hn
  polytime [controlDataOfNum, controlCount]

/-! ### Block indices, movements and the entering window -/

/-- Block indices as digit counts are polynomial-time. -/
theorem computableInPolyTime_blockIndexNum {σ i : α → ℕ}
    (hσ : ComputableInPolyTime σ inp encNat) (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => blockIndexNum k (σ a) (i a)) inp (encPi encIntBin) :=
  pi fun _ => by polytime [blockIndexNum]

/-- Block movements of a schedule number are polynomial-time. -/
theorem computableInPolyTime_blockMoveNum {σ i : α → ℕ}
    (hσ : ComputableInPolyTime σ inp encNat) (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => blockMoveNum k (σ a) (i a)) inp
      (encFinite (Option (Fin k) → SignType)) :=
  (of_finite (encIn := encPi (encFinite SignType))
    (encOut := encFinite (Option (Fin k) → SignType)) id).comp
    (pi fun _ => by polytime)

/-- Previous appearances on numbers are polynomial-time. -/
theorem computableInPolyTime_lastBeforeNum {σ c i δ : α → ℕ}
    (hσ : ComputableInPolyTime σ inp encNat) (hc : ComputableInPolyTime c inp encUnary)
    (hi : ComputableInPolyTime i inp encUnary) (hδ : ComputableInPolyTime δ inp encUnary) :
    ComputableInPolyTime (fun a => lastBeforeNum k (σ a) (c a) (i a) (δ a)) inp
      (encSilentOption encUnary) := by
  polytime [lastBeforeNum]

/-- Window entries on numbers are polynomial-time. -/
theorem computableInPolyTime_portOfNum {σ c i i' δ : α → ℕ}
    (hσ : ComputableInPolyTime σ inp encNat) (hc : ComputableInPolyTime c inp encUnary)
    (hi : ComputableInPolyTime i inp encUnary) (hi' : ComputableInPolyTime i' inp encUnary)
    (hδ : ComputableInPolyTime δ inp encUnary) :
    ComputableInPolyTime (fun a => portOfNum k (σ a) (c a) (i a) (i' a) (δ a)) inp encUnary := by
  polytime [portOfNum]

attribute [local fun_prop] computableInPolyTime_lastBeforeNum computableInPolyTime_portOfNum

/-! ### The tensor of an interval -/

/-- A computed unary bound on `2 ^ b` gives the budget of the interval counts. -/
private theorem budget_of_cap {b cap : α → ℕ} (hcap : ComputableInPolyTime cap inp encUnary)
    (h2b : ∀ a, 2 ^ b a ≤ cap a) :
    ∃ size : ℕ → ℕ, Cslib.PolynomiallyBounded size ∧
      ∀ a, 2 ^ b a * (2 * b a + 1) ≤ size (inp a).length := by
  obtain ⟨bound, hbound, hle⟩ := polyBounded hcap
  refine ⟨fun n => bound n * (2 * bound n + 1), by fun_prop, fun a => ?_⟩
  have h1 : 2 ^ b a ≤ bound (inp a).length := (h2b a).trans (hle a)
  have h2 : b a < 2 ^ b a := Nat.lt_two_pow_self
  exact Nat.mul_le_mul h1 (by omega)

section Interval

variable [DecidableEq State] (e : State ≃ Fin s) (machine : MultiTapePTM k Bool State)
  {x : α → List Bool} {b q σ cap : α → ℕ} {L : α → ℕ → ℕ}

/-- The cells of a window entering an interval are polynomial-time. -/
theorem computableInPolyTime_inCellsNum (h : ℕ) {i : α → ℕ}
    (hb : ComputableInPolyTime b inp encUnary) (hq : ComputableInPolyTime q inp encUnary)
    (hσ : ComputableInPolyTime σ inp encNat)
    (hL : ComputableInPolyTime (fun p : α × ℕ => L p.1 p.2) (encProd inp encUnary) encNat)
    (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => inCellsNum k (q a) s (b a) (σ a) (L a) (i a) h) inp
      (encList (encSilentOption encBool)) := by
  polytime [inCellsNum]

/-- The cells of a window leaving an interval are polynomial-time. -/
theorem computableInPolyTime_outCellsNum (h : ℕ) {i : α → ℕ}
    (hb : ComputableInPolyTime b inp encUnary) (hq : ComputableInPolyTime q inp encUnary)
    (hL : ComputableInPolyTime (fun p : α × ℕ => L p.1 p.2) (encProd inp encUnary) encNat)
    (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => outCellsNum k (q a) s (b a) (L a) (i a) h) inp
      (encList (encSilentOption encBool)) := by
  polytime [outCellsNum]

/-- **The tensor of an interval on numbers is polynomial-time**, from the letter numbers of the
edges, when `2 ^ b` is bounded by a computed unary number. -/
theorem computableInPolyTime_intervalEntryNum {i : α → ℕ}
    (hx : ComputableInPolyTime x inp encBits) (hb : ComputableInPolyTime b inp encUnary)
    (hb0 : ∀ a, 0 < b a) (hq : ComputableInPolyTime q inp encUnary)
    (hσ : ComputableInPolyTime σ inp encNat) (hcap : ComputableInPolyTime cap inp encUnary)
    (h2b : ∀ a, 2 ^ b a ≤ cap a)
    (hL : ComputableInPolyTime (fun p : α × ℕ => L p.1 p.2) (encProd inp encUnary) encNat)
    (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => intervalEntryNum e (b a) machine (x a) (q a) (σ a) (L a) (i a))
      inp encUnary := by
  obtain ⟨size, hsize, hbudget⟩ := budget_of_cap hcap h2b
  have hcond : ∀ a, decide (L a (i a) < controlCount k s (b a) ∧ ∀ h : Fin k, ∀ δ : Fin 3,
      ¬ L a (q a + (δ + 3 * h + k * 3 * i a)) < controlCount k s (b a)) =
      (decide (L a (i a) < controlCount k s (b a)) && (List.finRange k).all fun h =>
        (List.finRange 3).all fun δ =>
          !decide (L a (q a + (δ + 3 * h + k * 3 * i a)) < controlCount k s (b a))) := by
    intro a
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true]
  have hcIn : ComputableInPolyTime
      (fun a => (inControlNum e (b a) machine.initial (L a) (i a) : ControlData k State)) inp
      encControlData := by
    have _ := computableInPolyTime_controlDataOfNum (k := k) e hb hb0 (by polytime :
      ComputableInPolyTime (fun a => L a (i a - 1)) inp encNat)
    polytime [inControlNum]
  unfold intervalEntryNum
  refine ite_decide ?_ ?_ (const 0)
  · simp only [hcond]
    refine bool_and' (by polytime [controlCount])
      (allConst _ fun _ _ => allConst _ fun _ _ => by polytime [controlCount])
  · have hd := encIntervalData_mk_polyTime hx hb
      (computableInPolyTime_blockIndexNum hσ hi) (computableInPolyTime_blockMoveNum hσ hi) hcIn
      (pi fun h : Fin k => computableInPolyTime_inCellsNum (k := k) (s := s) h.val hb hq hσ hL hi)
      (computableInPolyTime_decodeControlData e hb hb0
        (n := fun a => L a (i a)) (by polytime))
      (pi fun h : Fin k => computableInPolyTime_outCellsNum (k := k) (s := s) h.val hb hq hL hi)
    simpa only [IntervalData.count] using
      computableInPolyTime_localIntervalCount machine hd hsize hbudget

end Interval

/-! ### Reading letters and the tables -/

/-- **Letter numbers read from table indices are polynomial-time.** -/
theorem computableInPolyTime_readNum {m j base : α → ℕ} {P : α → List ℕ}
    (hm : ComputableInPolyTime m inp encUnary) (hP : ComputableInPolyTime P inp (encList encNat))
    (hj : ComputableInPolyTime j inp encUnary) (hbase : ComputableInPolyTime base inp encUnary) :
    ComputableInPolyTime (fun a => readNum (m a) (P a) (j a) (base a)) inp encNat := by
  have hbits := (bits_encList_polyTime encBool).2.comp
    (by polytime : ComputableInPolyTime
      (fun a => (List.range (m a)).map fun r => (j a).testBit ((P a).idxOf (base a + r))) inp
      (encList encBool))
  simpa only [readNum, ← ofBits_eq_lsbValue, Function.comp_def] using
    ComputableInPolyTime.bitsToNat.comp hbits

attribute [local fun_prop] computableInPolyTime_readNum

/-- The letter numbers read at an old vertex are polynomial-time, at a computed edge number. -/
theorem computableInPolyTime_lettersAt {q m v j : α → ℕ} {P : α → List ℕ}
    (hq : ComputableInPolyTime q inp encUnary) (hm : ComputableInPolyTime m inp encUnary)
    (hP : ComputableInPolyTime P inp (encList encNat)) (hj : ComputableInPolyTime j inp encUnary)
    (hv : ComputableInPolyTime v inp encUnary) :
    ComputableInPolyTime (fun p : α × ℕ => lettersAt k (q p.1) (m p.1) (P p.1) (j p.1) (v p.1) p.2)
      (encProd inp encUnary) encNat := by
  polytime [lettersAt, halfBase, blockSrcNum]

section Tables

variable [DecidableEq State] (e : State ≃ Fin s) (machine : MultiTapePTM k Bool State)
  {x : α → List Bool} {b q σ cap : α → ℕ}

/-- **Table entries on numbers are polynomial-time.** -/
theorem computableInPolyTime_tableEntryNum {v j : α → ℕ} {P : α → List ℕ}
    (hx : ComputableInPolyTime x inp encBits) (hb : ComputableInPolyTime b inp encUnary)
    (hb0 : ∀ a, 0 < b a) (hq : ComputableInPolyTime q inp encUnary)
    (hσ : ComputableInPolyTime σ inp encNat) (hcap : ComputableInPolyTime cap inp encUnary)
    (h2b : ∀ a, 2 ^ b a ≤ cap a) (hv : ComputableInPolyTime v inp encUnary)
    (hP : ComputableInPolyTime P inp (encList encNat)) (hj : ComputableInPolyTime j inp encUnary) :
    ComputableInPolyTime
      (fun a => tableEntryNum e (b a) machine (x a) (q a) (σ a) (v a) (P a) (j a)) inp encNat := by
  have hm : ComputableInPolyTime (fun a => letterBits k s (b a)) inp encUnary := by
    polytime [letterBits]
  have hL := computableInPolyTime_lettersAt (k := k) hq hm hP hj hv
  have hvalid : ComputableInPolyTime (fun a => validNum k (q a) s (b a) (σ a) (P a) (j a) (v a))
      inp encBool := by
    polytime [validNum, blockSrcNum, letterCount, controlCount]
  have _ : ComputableInPolyTime
      (fun a => acceptNum k s (b a)
        (lettersAt k (q a) (letterBits k s (b a)) (P a) (j a) (v a) (v a - q a))) inp encNat := by
    have hn : ComputableInPolyTime
        (fun a => lettersAt k (q a) (letterBits k s (b a)) (P a) (j a) (v a) (v a - q a))
        inp encNat := hL.comp (id'.prod (unary_sub' hv hq))
    unfold acceptNum
    exact ite_decide (decide_and (binary_lt' hn (by polytime [controlCount])) (by polytime))
      (const 1) (const 0)
  have _ := computableInPolyTime_intervalEntryNum
    (L := fun a => lettersAt k (q a) (letterBits k s (b a)) (P a) (j a) (v a))
    e machine hx hb hb0 hq hσ hcap h2b hL hv
  polytime [tableEntryNum, oldEntryNum]

/-- **Tables on numbers are polynomial-time.** -/
theorem computableInPolyTime_explicitTableNum {v : α → ℕ}
    (hx : ComputableInPolyTime x inp encBits) (hb : ComputableInPolyTime b inp encUnary)
    (hb0 : ∀ a, 0 < b a) (hq : ComputableInPolyTime q inp encUnary)
    (hσ : ComputableInPolyTime σ inp encNat) (hcap : ComputableInPolyTime cap inp encUnary)
    (h2b : ∀ a, 2 ^ b a ≤ cap a) (hv : ComputableInPolyTime v inp encUnary) :
    ComputableInPolyTime (fun a => explicitTableNum e (b a) machine (x a) (q a) (σ a) (v a)) inp
      (encList encNat) := by
  have hm : ComputableInPolyTime (fun a => letterBits k s (b a)) inp encUnary := by
    polytime [letterBits]
  have hP := computableInPolyTime_explicitPortsNum (k := k) hq hm hσ hv
  have hlen : ComputableInPolyTime
      (fun a => 2 ^ (explicitPortsNum k (q a) (letterBits k s (b a)) (σ a) (v a)).length) inp
      encUnary := by
    refine binary_to_unary_bounded (by polytime)
      ((unary_pow (2 * (3 * k + 1) * (s + k + 4))).comp hcap) fun a => ?_
    have : NeZero (b a) := ⟨(hb0 a).ne'⟩
    have hdeg := length_explicitPortsNum_le (q := q a) machine (b a) e (σ a) (v a)
    calc 2 ^ (explicitPortsNum k (q a) (letterBits k s (b a)) (σ a) (v a)).length
        ≤ 2 ^ (b a * (2 * (3 * k + 1) * (s + k + 4))) := by
          refine Nat.pow_le_pow_right two_pos (hdeg.trans (le_of_eq ?_))
          unfold letterBits
          ring
      _ = (2 ^ b a) ^ (2 * (3 * k + 1) * (s + k + 4)) := pow_mul _ _ _
      _ ≤ cap a ^ (2 * (3 * k + 1) * (s + k + 4)) := Nat.pow_le_pow_left (h2b a) _
  have := computableInPolyTime_tableEntryNum e machine (hx.comp (fst _ _)) (hb.comp (fst _ _))
    (fun p => hb0 p.1) (hq.comp (fst _ _)) (hσ.comp (fst _ _)) (hcap.comp (fst _ _))
    (fun p => h2b p.1) (hv.comp (fst _ _)) (hP.comp (fst _ _)) (snd _ _)
  polytime [explicitTableNum]

/-- **The explicit block-counting network on numbers is polynomial-time**, as its number of edges
in unary and its list of vertices, each the pair of its ports and its table as lists of binary
numbers. -/
theorem computableInPolyTime_explicitNetworkNum
    (hx : ComputableInPolyTime x inp encBits) (hb : ComputableInPolyTime b inp encUnary)
    (hb0 : ∀ a, 0 < b a) (hq : ComputableInPolyTime q inp encUnary)
    (hσ : ComputableInPolyTime σ inp encNat) (hcap : ComputableInPolyTime cap inp encUnary)
    (h2b : ∀ a, 2 ^ b a ≤ cap a) :
    ComputableInPolyTime (fun a => ((explicitNetworkNum e (b a) machine (x a) (q a) (σ a)).numEdges,
        (explicitNetworkNum e (b a) machine (x a) (q a) (σ a)).vertices)) inp
      (encProd encUnary (encList (encProd (encList encNat) (encList encNat)))) := by
  have := computableInPolyTime_explicitTableNum e machine (hx.comp (fst _ _)) (hb.comp (fst _ _))
    (fun p => hb0 p.1) (hq.comp (fst _ _)) (hσ.comp (fst _ _)) (hcap.comp (fst _ _))
    (fun p => h2b p.1) (snd _ _)
  polytime [explicitNetworkNum, explicitVerticesNum, letterBits]

end Tables

end Turing.MultiTapePTM
