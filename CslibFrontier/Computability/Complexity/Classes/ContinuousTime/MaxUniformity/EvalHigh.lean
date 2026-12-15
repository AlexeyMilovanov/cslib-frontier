/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalLow

/-!
# Upper-layer evaluation (`evalL_8`–`evalL_21`) and `maxTC_hval_gate`

Proves correctness of layers `8`–`21` and combines all 22 layers into `maxTC_hval_gate`.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private theorem evalL_8_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 0 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists (layer8 q.bound?) x q N (by simp [layer8, hbN])
      (fun p => pBadFrame x b p) (fun p hp => by
          dsimp [layer8]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hbp : 1 ≤ b ∧ b ≤ p
          · simp [evalL, hbp.1, hbp.2, hp]
          · have hlhs : evalL q 7 N x 0 b p 0 = false := by
              simp only [evalL]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]
            have hrhs : pBadFrame x b p = false := Bool.eq_false_iff.mpr fun h => by
              simp only [pBadFrame] at h
              split_ifs at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
            exact hlhs.trans hrhs.symm)]
    simp [evalL, pBadAtS, hbN]
  · exact evalGate_false (layer8 q.bound?) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by simp [layer8, hbN])

private theorem evalL_8_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 2 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [← evalGate_and_forall (layer8 q.bound?) x q N
        (by simp [layer8, show 0 < b by omega, hbc, hcN])
        (fun s' => pBeatsOrNotFrame x s' b c) fun s' hs' => by
          dsimp [layer8]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hs', hb0, hbc, hcN]]
    simp [evalL, pAllSameLenBeats, hb0, hbc, hcN]
  · exact evalGate_false (layer8 q.bound?) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer8, opOr, opNot, opAnd]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_8_a3_some_pos (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hlen : c - b = 2 * (B.size + 1)) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((layer8 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer8 (some B)).wire N 3 b c d j.val)) := by
  rw [← evalGate_and_forall (layer8 (some B)) x q B.size
      (by simp [layer8, show 0 < b by omega, hbc, hcN, hlen])
      (fun j => decide (xBit x (b + 3 + 2 * j) = B.testBit j)) fun j hj => by
        dsimp [layer8]
        have hlt : b + 3 + 2 * j < N := by omega
        by_cases hbit : B.testBit j = true <;>
          simp [hbit, maxVal_lt hlt, maxVal_negInput q x hlt]]
  simp [evalL, pEqB, hq, hb0, hbc, hcN, hlen]

private theorem evalL_8_a3_some (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((layer8 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer8 (some B)).wire N 3 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)
  · exact evalL_8_a3_some_pos B q hq x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
  · have hlhs : evalL q 8 N x 3 b c d = false := by
      simp only [evalL]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases h4 : 1 ≤ b ∧ b < c ∧ c < N
      · rw [ite_eq_left ⟨trivial, h4⟩]
        have hne : c - b ≠ 2 * (B.size + 1) := fun h => hcond ⟨h4.1, h4.2.1, h4.2.2, h⟩
        simp only [pEqB, h4.1, h4.2.1, h4.2.2, hne, and_false, decide_false, Bool.false_and]
      · rw [ite_eq_right (fun h => h4 h.2)]
    exact evalGate_false (layer8 (some B)) x q hlhs (by
      dsimp only [layer8, opOr, opAnd]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)]
      simp only [decide_eq_true_eq]
      split_ifs with hb hbc hcN hlen <;>
        first | rfl | exact absurd ⟨by omega, hbc, hcN, hlen⟩ hcond)

private theorem evalL_8_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 3 b c d j.val)) := by
  rw [getLayer_8]
  cases hq : q.bound? with
  | none =>
    exact evalGate_false (layer8 none) x q
      (by
        simp only [evalL]
        rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_self])
      (by simp [layer8])
  | some B => exact evalL_8_a3_some B q hq x

private theorem evalL_8_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 1 b c d j.val)) := by
  rw [getLayer_8]
  by_cases hbLe : b ≤ N
  · rw [← evalGate_not (layer8 q.bound?) x q (by simp [layer8, hbLe])]
    dsimp [layer8]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, hbLe]
  · exact evalGate_false (layer8 q.bound?) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer8, opOr, opNot, opAnd]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_8 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 8 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N a b c d j.val)) :=
  evalL_cases4 (layer8 q.bound?) q x (getLayer_8 q) (evalL_8_a0 q x) (evalL_8_a1 q x)
    (evalL_8_a2 q x) (evalL_8_a3 q x)
    (fun h0 h1 h2 h3 => by
      simp only [evalL]
      rw [ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h1 h.1),
        ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h3 h.1)])
    (fun h0 h1 h2 h3 => by simp [layer8, h0, h1, h2, h3])

private theorem pLtBAt_iff_forall (B : ℕ) {N b c d : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) (hlen : c - b = 2 * (B.size + 1))
    (hd : d < B.size) (hbit : B.testBit d = true) :
    pLtBAt B x b c d = decide (∀ j < B.size - d,
      (if j = 0 then !xBit x (b + 3 + 2 * d)
       else decide (xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j))) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pLtBAt, hb0, hbc, hcN, hlen, hd, hbit, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hx, hall⟩ j hj =>
      by split_ifs with h0 <;> [exact hx; exact decide_eq_true (hall j hj (by omega))],
    fun h => ⟨by simpa using h 0 (by omega),
      fun j hj1 hj2 => by simpa [show j ≠ 0 by omega] using h j hj1⟩⟩

private theorem evalL_9_a2_some_pos (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hlen : c - b = 2 * (B.size + 1)) (hd : d < B.size) (hbit : B.testBit d = true) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((layer9 (some B)).op N 2 b c d)
      (fun j => maxVal q N x ((layer9 (some B)).wire N 2 b c d j.val)) := by
  rw [← evalGate_and_forall (layer9 (some B)) x q (B.size - d)
      (by simp [layer9, show 0 < b by omega, hbc, hcN, hlen, hd, hbit])
      (fun j => if j = 0 then !xBit x (b + 3 + 2 * d)
        else decide (xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j)))
      fun j hj => by
        dsimp [layer9]
        simp only [decide_eq_true_eq]
        split_ifs with hj0 hbit'
        · exact maxVal_negInput q x (by omega)
        · have hlt : b + 3 + 2 * (d + j) < N := by omega
          simp [hbit', maxVal_lt hlt]
        · have hlt : b + 3 + 2 * (d + j) < N := by omega
          simp [hbit', maxVal_negInput q x hlt]]
  simpa [evalL, hq, hb0, hbc, hcN] using pLtBAt_iff_forall B x hb0 hbc hcN hlen hd hbit

private theorem evalL_9_a2_some (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((layer9 (some B)).op N 2 b c d)
      (fun j => maxVal q N x ((layer9 (some B)).wire N 2 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧
      d < B.size ∧ B.testBit d = true
  · exact evalL_9_a2_some_pos B q hq x hcond.1 hcond.2.1 hcond.2.2.1
      hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2
  · have hlhs : pLtBAt B x b c d = false := Bool.eq_false_iff.mpr fun ht => by
      simp only [pLtBAt, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hcond ht.1.1
    have hlhs' : evalL q 9 N x 2 b c d = false := by
      simp only [evalL]
      rw [hq]
      dsimp only
      rw [hlhs, ite_eq_right (by omega), ite_eq_right (by omega), ite_self]
    exact evalGate_false (layer9 (some B)) x q hlhs' (by
      dsimp only [layer9, opOr, opAnd]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      simp only [decide_eq_true_eq]
      split_ifs with hb hbc hcN hlen hd hbit <;>
        first | rfl | exact absurd ⟨by omega, hbc, hcN, hlen, hd, hbit⟩ hcond)

private theorem evalL_9_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 2 b c d j.val)) := by
  rw [getLayer_9]
  cases hq : q.bound? with
  | none =>
    exact evalGate_false (layer9 none) x q
      (by
        simp only [evalL]
        rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_self])
      (by simp [layer9])
  | some B => exact evalL_9_a2_some B q hq x

private theorem evalL_9_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 0 b c d j.val)) := by
  rw [getLayer_9, ← evalGate_or_exists (layer9 q.bound?) x q N (by simp [layer9])
      (fun s => pBadAtS x s) fun s hs => by
        dsimp [layer9]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, hs]]
  simp [evalL, pAnyBad]

private theorem evalL_9_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 1 b c d j.val)) := by
  rw [getLayer_9]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [← evalGate_and3 (layer9 q.bound?) x q (by simp [layer9, show 0 < b by omega, hbc, hcN])]
    dsimp [layer9]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pStrictMax, hb0, hbc, hcN, show c - b + 1 ≤ N by omega, Bool.and_assoc]
  · exact evalGate_false (layer9 q.bound?) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega)])
      (by
        dsimp only [layer9, opOr, opAnd]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_9 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 9 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N a b c d j.val)) :=
  evalL_cases3 (layer9 q.bound?) q x (getLayer_9 q) (evalL_9_a0 q x) (evalL_9_a1 q x)
    (evalL_9_a2 q x)
    (fun h0 h1 h2 => by
      simp only [evalL]
      rw [ite_eq_right h0, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)])
    (fun h0 h1 h2 => by simp [layer9, h0, h1, h2])

private theorem evalL_10_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 2 b c d j.val)) := by
  rw [getLayer_10]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists (layer10 q.bound?) x q N (by simp [layer10, hbN])
        (fun s => pStrictMax x s b) fun s hs => by
          dsimp [layer10]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hsb : 1 ≤ s ∧ s < b
          · simp [evalL, hsb.1, hsb.2, hbN]
          · simp [evalL, pStrictMax, show ¬ (1 ≤ s ∧ s < b ∧ b < N) from fun h => hsb ⟨h.1, h.2.1⟩]]
    simp [evalL, pMaxTerm, hbN]
  · exact evalGate_false (layer10 q.bound?) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by simp [layer10, hbN])

private theorem evalL_10_a3_eq (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (heq : c - b = 2 * (B.size + 1)) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority
      ((⟨10, layer10 (some B)⟩ : Σ l, GateLayer l).2.op N 3 b c d)
      (fun j => maxVal q N x
        ((⟨10, layer10 (some B)⟩ : Σ l, GateLayer l).2.wire N 3 b c d j.val)) := by
  rw [← evalGate_or_exists (layer10 (some B)) x q (B.size + 1)
      (by simp [layer10, show 0 < b by omega, hbc, hcN, heq])
      (fun j => if j = B.size then pEqB B x b c else pLtBAt B x b c j) fun j hj => by
        dsimp [layer10]
        simp only [decide_eq_true_eq]
        split_ifs <;> rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] <;>
          simp [evalL, hq, hb0, hbc, hcN]]
  have hlhs : evalL q 10 N x 3 b c d = pLeB B x b c := by
    simp only [evalL]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨trivial, hb0, hbc, hcN⟩, hq]
  rw [hlhs, Bool.eq_iff_iff]
  simp only [pLeB, hb0, hbc, hcN, heq, true_and, decide_true, Bool.true_and,
    lt_irrefl, decide_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨i, hi, hi'⟩)
    · exact ⟨B.size, by omega, by simpa using h⟩
    · exact ⟨i, by omega, by simpa [show i ≠ B.size by omega] using hi'⟩
  · rintro ⟨j, hj, hj'⟩
    by_cases h : j = B.size
    · exact Or.inl (by simpa [h] using hj')
    · exact Or.inr ⟨j, by omega, by simpa [h] using hj'⟩

private theorem evalL_10_a3_some_pos (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((layer10 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer10 (some B)).wire N 3 b c d j.val)) := by
  by_cases hlt : c - b < 2 * (B.size + 1)
  · rw [← evalGate_and0 (layer10 (some B)) x q
        (by simp [layer10, show 0 < b by omega, hbc, hcN, hlt])]
    simp [evalL, hq, pLeB, hb0, hbc, hcN, hlt]
  by_cases heq : c - b = 2 * (B.size + 1)
  · simpa [hq] using evalL_10_a3_eq B q hq x hb0 hbc hcN heq
  · refine evalGate_false (layer10 (some B)) x q ?_ ?_
    · simp only [evalL, pLeB]
      rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb0, hbc, hcN⟩]
      simp only [hlt, heq, decide_false, Bool.false_or, Bool.false_and, Bool.and_false]
    · dsimp only [layer10, opNot, opOr, opAnd]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)]
      simp only [decide_eq_true_eq]
      split_ifs <;> rfl

private theorem evalL_10_a3_some (B : ℕ) (q : MaxTCQuery) (hq : q.bound? = some B)
    {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((layer10 (some B)).op N 3 b c d)
      (fun j => maxVal q N x ((layer10 (some B)).wire N 3 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · exact evalL_10_a3_some_pos B q hq x hcond.1 hcond.2.1 hcond.2.2
  · exact evalGate_false (layer10 (some B)) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (fun h => hcond h.2)])
      (by
        dsimp only [layer10, opNot, opOr, opAnd]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_10_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 3 b c d j.val)) := by
  rw [getLayer_10]
  cases hq : q.bound? with
  | none =>
    exact evalGate_false (layer10 none) x q
      (by
        simp only [evalL]
        rw [hq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_self])
      (by simp [layer10])
  | some B => exact evalL_10_a3_some B q hq x

private theorem evalL_10_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 1 b c d j.val)) := by
  rw [getLayer_10]
  by_cases hcond : 1 ≤ b ∧ b < N
  · rcases hcond with ⟨hb0, hbN⟩
    rw [← evalGate_or_exists (layer10 q.bound?) x q N
        (by simp [layer10, show 0 < b by omega, hbN]) (fun p => pStrictMax x b p) fun p hp => by
          dsimp [layer10]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hbp : b < p
          · simp [evalL, hb0, hbp, hp]
          · simp [evalL, pStrictMax, show ¬ (1 ≤ b ∧ b < p ∧ p < N) from fun h => hbp h.2.1]]
    simp [evalL, pStrictMaxAtS, hb0, hbN]
  · exact evalGate_false (layer10 q.bound?) x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer10, opNot, opOr, opAnd]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_10_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 0 b c d j.val)) := by
  rw [getLayer_10, ← evalGate_not (layer10 q.bound?) x q (by simp [layer10])]
  dsimp [layer10]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp [evalL]

private theorem evalL_10 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 10 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N a b c d j.val)) :=
  evalL_cases4 (layer10 q.bound?) q x (getLayer_10 q) (evalL_10_a0 q x) (evalL_10_a1 q x)
    (evalL_10_a2 q x) (evalL_10_a3 q x)
    (fun h0 h1 h2 h3 => by
      simp only [evalL]
      rw [ite_eq_right h0, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1),
        ite_eq_right (fun h => h3 h.1)])
    (fun h0 h1 h2 h3 => by simp [layer10, h0, h1, h2, h3])

private theorem evalL_11_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 0 b c d j.val)) := by
  rw [getLayer_11]
  rw [← evalGate_or_exists layer11 x q N (by simp [layer11]) (fun s => pStrictMaxAtS x s)
      (fun s hs => by
        dsimp [layer11]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        by_cases hs0 : 1 ≤ s
        · simp [evalL, hs0, hs]
        · simp [evalL, pStrictMaxAtS, show ¬ (1 ≤ s ∧ s < N) by omega])]
  simp [evalL, pUniqueMax]

private theorem evalL_11_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 1 b c d j.val)) := by
  rw [getLayer_11]
  by_cases h1c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_not layer11 x q (by simp [layer11, show 0 < b by omega, h1c.2.1, h1c.2.2])]
    dsimp [layer11]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases hq : q.bound? <;> simp [evalL, hq, h1c.1, h1c.2.1, h1c.2.2]
  · exact evalGate_false layer11 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => h1c h.2), ite_eq_right (by omega)])
      (by
        dsimp only [layer11, opOr, opNot, opAnd]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_11_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 2 b c d j.val)) := by
  rw [getLayer_11]
  by_cases h2c : b < N ∧ c < N
  · rw [← evalGate_and2 layer11 x q (by simp [layer11, h2c.1, h2c.2])]
    dsimp [layer11]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pMaxTermCountEq, h2c.1, h2c.1.le, h2c.2]
  · exact evalGate_false layer11 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => h2c h.2)])
      (by
        dsimp only [layer11, opOr, opNot, opAnd]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_11 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 11 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N a b c d j.val)) :=
  evalL_cases3 layer11 q x (getLayer_11 q) (evalL_11_a0 q x) (evalL_11_a1 q x) (evalL_11_a2 q x)
    (fun h0 h1 h2 => by
      simp only [evalL]
      rw [ite_eq_right h0, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)])
    (fun h0 h1 h2 => by simp [layer11, h0, h1, h2])

private theorem evalL_12_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 0 b c d j.val)) := by
  rw [getLayer_12, ← evalGate_and5 layer12 x q (by simp [layer12])]
  dsimp [layer12]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  by_cases h0N : 0 < N
  · simp only [h0N, decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pValidCore, h0N, Bool.and_assoc]
  · simp [evalL, pValidCore, h0N, maxVal_constFalse]

private theorem evalL_12_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 2 b c d j.val)) := by
  rw [getLayer_12]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer12 x q N (by simp [layer12, hbN])
      (fun p => pMaxTermCountEq x p b) (fun p hp => by
          dsimp [layer12]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hp, hbN])]
    simp [evalL, pIndicatorMaxHit, hbN]
  · exact evalGate_false layer12 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
      (by simp [layer12, hbN])

private theorem evalL_12_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 1 b c d j.val)) := by
  rw [getLayer_12]
  by_cases h1c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_and2 layer12 x q (by simp [layer12, show 0 < b by omega, h1c.2.1, h1c.2.2])]
    dsimp [layer12]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    cases hq : q.bound?
    · simp [evalL, hq, h1c.1, h1c.2.1, h1c.2.2]
    · simp [evalL, pBadFrameB, hq, h1c.1, h1c.2.1, h1c.2.2]
  · exact evalGate_false layer12 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => h1c h.2), ite_eq_right (by omega)])
      (by
        dsimp only [layer12, opAnd, opOr]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 12 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N a b c d j.val)) :=
  evalL_cases3 layer12 q x (getLayer_12 q) (evalL_12_a0 q x) (evalL_12_a1 q x) (evalL_12_a2 q x)
    (fun h0 h1 h2 => by
      simp only [evalL]
      rw [ite_eq_right h0, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)])
    (fun h0 h1 h2 => by simp [layer12, h0, h1, h2])

private theorem evalL_13_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 0 b c d j.val)) := by
  rw [getLayer_13]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer13 x q N (by simp [layer13, hbN])
      (fun p => match q.bound? with | some B => pBadFrameB B x b p | none => pIsFrame x b p)
      fun p hp => by
        dsimp [layer13]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        by_cases hbp : 1 ≤ b ∧ b < p
        · cases hq : q.bound? <;> simp [evalL, hq, hbp.1, hbp.2, hp]
        · cases hq : q.bound?
          · simp [evalL, pIsFrame,
              show ¬ (1 ≤ b ∧ b < p ∧ p < N) from fun h => hbp ⟨h.1, h.2.1⟩]
          · simp [evalL, pBadFrameB,
              show ¬ (1 ≤ b ∧ b < p ∧ p < N) from fun h => hbp ⟨h.1, h.2.1⟩]]
    cases hq : q.bound?
    · simp [evalL, hq, hbN]
    · simp [evalL, pBadBAtS, hq, hbN]
  · exact evalGate_false layer13 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by simp [layer13, hbN])

private theorem evalL_13_a3_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb2 : 2 * b + 1 < N) :
    evalL q 13 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 3 b c d j.val)) := by
  rw [getLayer_13, ← evalGate_and3 layer13 x q (by simp [layer13, hb2])]
  dsimp [layer13]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  by_cases h17 : b % 17 = 7
  · simp only [h17, decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pIndicatorBitQ, hb2, show 2 * b < N by omega,
      show b / 17 + 1 ≤ N by omega, show b / 17 < N by omega, h17, Bool.and_assoc]
  · by_cases hdel : delimit2BitNat (b % 17) = 1
    · simp [evalL, pIndicatorBitQ, hb2, show 2 * b < N by omega,
        show b / 17 + 1 ≤ N by omega, h17, hdel, maxVal_constTrue]
    · simp [evalL, pIndicatorBitQ, hb2, show 2 * b < N by omega,
        show b / 17 + 1 ≤ N by omega, h17, hdel, maxVal_constFalse]

private theorem evalL_13_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 3 b c d j.val)) := by
  by_cases hb2 : 2 * b + 1 < N
  · exact evalL_13_a3_pos q x hb2
  · rw [getLayer_13]
    exact evalGate_false layer13 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by simp [layer13, hb2])

private theorem evalL_13_a12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) := by
  rw [getLayer_13]
  by_cases hb2 : 2 * b + 1 < N
  · rcases ha with rfl | rfl
    · rw [← evalGate_and2 layer13 x q (by simp [layer13, hb2])]
      dsimp [layer13]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pShapeQ, hb2, show 2 * b < N by omega, show b + 1 ≤ N by omega]
    · rw [← evalGate_and2 layer13 x q (by simp [layer13, hb2])]
      dsimp [layer13]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, pIndicatorLenQ, hb2, show 2 * b < N by omega, show b / 17 + 1 ≤ N by omega]
  · rcases ha with rfl | rfl <;>
      exact evalGate_false layer13 x q
        (by
          simp only [evalL]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)])
        (by simp [layer13, hb2])

private theorem evalL_13 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) :=
  evalL_cases4 layer13 q x (getLayer_13 q) (evalL_13_a0 q x) (evalL_13_a12 q x (Or.inl rfl))
    (evalL_13_a12 q x (Or.inr rfl)) (evalL_13_a3 q x)
    (fun h0 h1 h2 h3 => by
      simp only [evalL]
      rw [ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h1 h.1),
        ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h3 h.1)])
    (fun h0 h1 h2 h3 => by simp [layer13, h0, h1, h2, h3])

private theorem evalL13_shape_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 1 j 0 0 = pShapeQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pShapeQ]

private theorem evalL13_indicatorLen_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 2 j 0 0 = pIndicatorLenQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pIndicatorLenQ]

private theorem evalL13_indicatorBit_eq (q : MaxTCQuery) {N j : ℕ} (x : BitString N) :
    evalL q 13 N x 3 j 0 0 = pIndicatorBitQ x j := by
  by_cases h : 2 * j + 1 < N <;> simp [evalL, h, pIndicatorBitQ]

private theorem evalL_14_wire2 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hbc : b < c) (hcN : c < N) :
    maxVal q N x (layer14.wire N a b c d 2) =
      let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
      if off < 2 * (c - b + 1) then (if off % 2 = 1 then xBit x (b + off / 2) else true)
      else if off < 2 * (c - b + 1) + 2 then true else false := by
  dsimp [layer14]
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2 h3
  · exact maxVal_lt (by omega)
  · exact maxVal_constTrue q x
  · exact maxVal_constTrue q x
  · exact maxVal_constFalse q x

private theorem evalL_14_pos (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hab : 2 * a + 1 ≤ b) (hbc : b < c) (hcN : c < N) (hdN : d < N)
    (hlo : 2 * (b - (2 * a + 1)) + 3 * d ≤ a)
    (hhi : a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 14).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) := by
  rw [getLayer_14, ← evalGate_and3 layer14 x q
      (by simp [layer14, hbc, hcN, hdN, hlo, hhi, show 2 * a < b by omega])]
  rw [evalL_14_wire2 q x hbc hcN]
  dsimp [layer14]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp [evalL, pBoundedBitCell, hab, hbc, hcN, hdN, hlo, hhi,
    show 1 ≤ b by omega, (hbc.trans hcN).le, Bool.and_assoc]

private theorem evalL_14 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 14).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) := by
  by_cases hcond : 2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
      2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
      a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3
  · exact evalL_14_pos q x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2
  · rw [getLayer_14]
    exact evalGate_false layer14 x q
      (by simp only [evalL, pBoundedBitCell, decide_eq_false hcond, Bool.false_and])
      (by
        dsimp only [layer14]
        simp only [decide_eq_true_eq]
        split_ifs with h1 h2 h3 h4 h5 h6 <;>
          first | rfl | exact absurd ⟨by omega, h2, h3, h4, by omega, h6⟩ hcond)

private theorem evalL_15_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 15 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N 0 b c d j.val)) := by
  rw [getLayer_15]
  rw [← evalGate_or_exists layer15 x q N (by simp [layer15])
      (fun j => match q.bound? with
        | some B => pBadBAtS B x j | none => decide (∃ p < N, pIsFrame x j p = true))
      (fun j hj => by
        dsimp [layer15]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        cases hq : q.bound? <;> simp [evalL, hq, hj])]
  cases hq : q.bound?
  · simp [evalL, hq]
  · simp [evalL, pAnyBadB, hq]

private theorem evalL_15 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 15 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_15_a0 q x
  rw [getLayer_15]
  by_cases ha4 : a < 4
  · rw [← evalGate_or_exists layer15 x q N (by simp [layer15, ha4])
        (fun k => if a = 1 then pShapeQ x k
          else if a = 2 then pIndicatorLenQ x k else pIndicatorBitQ x k)
        fun k hk => by
          rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
          · dsimp [layer15]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL13_shape_eq]
          · dsimp [layer15]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL13_indicatorLen_eq]
          · dsimp [layer15]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL13_indicatorBit_eq]]
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;> simp [evalL]
  · exact evalGate_false layer15 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by simp [layer15, ha4])

private theorem evalL_16_a2_rhs (q : MaxTCQuery) {N b : ℕ} (x : BitString N) :
    maxVal q N x (let pref := 2 * (N - (2 * b + 1))
      if decide (b < pref) then constTrueW N
      else if decide ((b - pref) / 3 + 1 < N + 1) then wire4 N 3 3 N ((b - pref) / 3 + 1) 0
      else constFalseW N) =
      decide (b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat) := by
  have hS : ∑ j ∈ Finset.range N, (pIsTerm x j).toNat ≤ N :=
    (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans (by simp)
  by_cases hbp : b < 2 * (N - (2 * b + 1))
  · simp [hbp, maxVal_constTrue,
      show b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat by omega]
  by_cases hle : (b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ N
  · simp only [hbp, Nat.lt_succ_of_le hle, decide_false, Bool.false_eq_true,
      decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    have h3 : evalL q 3 N x 3 N ((b - 2 * (N - (2 * b + 1))) / 3 + 1) 0 =
        pCountGe x N ((b - 2 * (N - (2 * b + 1))) / 3 + 1) := by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, le_rfl, hle⟩]
    rw [h3, Bool.eq_iff_iff]
    simp only [pCountGe, le_rfl, hle, and_self, decide_true, Bool.true_and, decide_eq_true_eq]
    omega
  · simp [hbp, show ¬ (b - 2 * (N - (2 * b + 1))) / 3 + 1 < N + 1 by omega, maxVal_constFalse,
      show ¬ b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat by omega]

private theorem evalL_16_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 2 b c d j.val)) := by
  rw [getLayer_16]
  by_cases hb2 : 2 * b + 1 < N
  · rw [← evalGate_and2 layer16 x q (by simp [layer16, hb2])]
    dsimp [layer16]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL_16_a2_rhs q x]
    simp [evalL, pBoundedLenQ, hb2, show 2 * b < N by omega]
  · exact evalGate_false layer16 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
      (by simp [layer16, hb2])

private theorem evalL_16_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 1 b c d j.val)) := by
  rw [getLayer_16]
  by_cases hcond : b < N ∧ c < N ∧ d < N
  · rcases hcond with ⟨hbN, hcN, hdN⟩
    rw [← evalGate_or_exists layer16 x q N (by simp [layer16, hbN, hcN, hdN])
        (fun t => pBoundedBitCell x b c d t) fun t ht => by
          dsimp [layer16]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL]]
    simp [evalL, hbN, hcN, hdN]
  · exact evalGate_false layer16 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega)])
      (by
        dsimp only [layer16, opNot, opOr, opAnd]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_16_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 0 b c d j.val)) := by
  rw [getLayer_16, ← evalGate_not layer16 x q (by simp [layer16])]
  dsimp [layer16]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  cases hq : q.bound? <;> simp [evalL, hq]

private theorem evalL_16 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 16 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N a b c d j.val)) :=
  evalL_cases3 layer16 q x (getLayer_16 q) (evalL_16_a0 q x) (evalL_16_a1 q x) (evalL_16_a2 q x)
    (fun h0 h1 h2 => by
      simp only [evalL]
      rw [ite_eq_right h0, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)])
    (fun h0 h1 h2 => by simp [layer16, h0, h1, h2])

private theorem evalL_17_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 1 b c d j.val)) := by
  rw [getLayer_17]
  by_cases hcond : b < N ∧ c < N
  · rcases hcond with ⟨hbN, hcN⟩
    rw [← evalGate_or_exists layer17 x q N (by simp [layer17, hbN, hcN])
        (fun p => decide (∃ t < N, pBoundedBitCell x b c p t = true)) fun p hp => by
          dsimp [layer17]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hbN, hcN, hp]]
    simp [evalL, hbN, hcN]
  · exact evalGate_false layer17 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega)])
      (by
        dsimp only [layer17, opAnd, opOr]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_17_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 2 b c d j.val)) := by
  rw [getLayer_17]
  rw [← evalGate_or_exists layer17 x q N (by simp [layer17]) (fun k => pBoundedLenQ x k)
      (fun k hk => by
        dsimp [layer17]
        simp only [decide_eq_true_eq]
        split_ifs with hk2
        · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hk2]
        · simp [pBoundedLenQ, hk2, maxVal_constFalse])]
  simp [evalL]

private theorem evalL_17_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 0 b c d j.val)) := by
  rw [getLayer_17, ← evalGate_and2 layer17 x q (by simp [layer17])]
  dsimp [layer17]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  cases q.bound? <;> simp [evalL]

private theorem evalL_17 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 17 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N a b c d j.val)) :=
  evalL_cases3 layer17 q x (getLayer_17 q) (evalL_17_a0 q x) (evalL_17_a1 q x) (evalL_17_a2 q x)
    (fun h0 h1 h2 => by
      simp only [evalL]
      rw [ite_eq_right h0, ite_eq_right (fun h => h1 h.1), ite_eq_right h2])
    (fun h0 h1 h2 => by simp [layer17, h0, h1, h2])

private theorem evalL_18_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 18 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N 0 b c d j.val)) := by
  rw [getLayer_18]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer18 x q N (by simp [layer18, hbN])
        (fun s => decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b s p t = true) = true))
        fun s hs => by
          dsimp [layer18]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, hbN, hs]]
    simp [evalL, hbN]
  · exact evalGate_false layer18 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega)])
      (by simp [layer18, hbN])

private theorem evalL_18 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 18 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_18_a0 q x
  rw [getLayer_18]
  exact evalGate_false layer18 x q
    (by
      simp only [evalL]
      rw [ite_eq_right (fun h => h0 h.1)])
    (by simp [layer18, h0])

private theorem evalL_19 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 19 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 19).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 19).2.wire N a b c d j.val)) := by
  rw [getLayer_19]
  rcases eq_or_ne a 0 with rfl | h0
  · by_cases hb2 : 2 * b + 1 < N
    · rw [← evalGate_and2 layer19 x q (by simp [layer19, hb2])]
      dsimp [layer19]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hb2, show 2 * b < N by omega, show b < N by omega]
    · exact evalGate_false layer19 x q
        (by
          simp only [evalL]
          rw [ite_eq_right (by omega)])
        (by simp [layer19, hb2])
  exact evalGate_false layer19 x q
    (by
      simp only [evalL]
      rw [ite_eq_right (fun h => h0 h.1)])
    (by simp [layer19, h0])

private theorem evalL_20 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 20 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 20).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 20).2.wire N a b c d j.val)) := by
  rw [getLayer_20]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_or_exists layer20 x q N (by simp [layer20]) (fun k => evalL q 19 N x 0 k 0 0)
        (fun k hk => by
          dsimp [layer20]
          simp only [decide_eq_true_eq]
          split_ifs with hk2
          · exact maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)
          · simp [evalL, hk2, maxVal_constFalse])]
    rw [Bool.eq_iff_iff]
    simp only [evalL, ↓reduceIte, decide_eq_true_eq]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    by_cases hk2 : 2 * k + 1 < N
    · simp [hk2, Bool.and_eq_true]
    · simp [hk2]
  exact evalGate_false layer20 x q
    (by
      simp only [evalL]
      rw [ite_eq_right h0])
    (by simp [layer20, h0])

private theorem evalL_21_pay (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    maxVal q N x ((layer21 q).wire N 0 b c d 1) = match q with
      | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
      | .indicatorLen => decide (∃ k < N, pIndicatorLenQ x k = true)
      | .indicatorBit => decide (∃ k < N, pIndicatorBitQ x k = true)
      | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
      | .boundedBit _ => decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
          decide (∃ s < N, decide (∃ p < N,
            decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true) := by
  cases q <;> dsimp [layer21] <;>
    rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)] <;> simp [evalL]

private theorem evalL_21 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 21 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 21).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 21).2.wire N a b c d j.val)) := by
  rw [getLayer_21]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_and2 (layer21 q) x q (by simp [layer21])]
    rw [evalL_21_pay q x]
    cases q <;>
      · dsimp [layer21, MaxTCQuery.bound?]
        rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, MaxTCQuery.bound?]
  exact evalGate_false (layer21 q) x q
    (by
      simp only [evalL]
      rw [ite_eq_right h0])
    (by simp [layer21, h0])

/-- Every gate `g` in `maxTC q l` satisfies the semantic layer invariant `maxVal q N x`. -/
theorem maxTC_hval_gate (q : MaxTCQuery) (l N : ℕ) (x : BitString N)
    (g : Fin ((maxTC q l).numG N)) :
    maxVal q N x (N + g.val) =
      Unbounded.extInterpretation majority ((maxTC q l).op N g.val)
        (fun j => maxVal q N x ((maxTC q l).wireAt N g.val j.val)) := by
  have hl : layerIdx g.val N < 22 := (Nat.div_lt_iff_lt_mul (stride4_pos N)).mpr
    (by simpa [maxTC_numG, Nat.mul_comm] using g.isLt)
  have hval_lhs : maxVal q N x (N + g.val) = evalL q (layerIdx g.val N) N x
      (coordA g.val N) (coordB g.val N) (coordC g.val N) (coordD g.val N) := by simp [maxVal]
  rw [hval_lhs, maxTC_op]
  simp_rw [maxTC_wireAt]
  dsimp only [maxTCOp, maxTCWireAt]
  rcases hl_eq : layerIdx g.val N with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | l'
  · exact evalL_0 q x
  · exact evalL_1 q x
  · exact evalL_2 q x
  · exact evalL_3 q x
  · exact evalL_4 q x
  · exact evalL_5 q x
  · exact evalL_6 q x
  · exact evalL_7 q x
  · exact evalL_8 q x
  · exact evalL_9 q x
  · exact evalL_10 q x
  · exact evalL_11 q x
  · exact evalL_12 q x
  · exact evalL_13 q x
  · exact evalL_14 q x
  · exact evalL_15 q x
  · exact evalL_16 q x
  · exact evalL_17 q x
  · exact evalL_18 q x
  · exact evalL_19 q x
  · exact evalL_20 q x
  · exact evalL_21 q x
  · omega


end Cslib.Complexity.ContinuousTime
