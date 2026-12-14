/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Space
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Size
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossing sequences and cut-and-paste for multi-tape Turing machines

Develops the crossing-sequence method for canonical deterministic multi-tape Turing machines
(`Turing.MultiTapeTM`) with a read-only input tape, `k` work tapes, and a write-only output tape.

For a cut `p ∈ {1, …, w.length - 1}` partitioning input positions `{0, …, w.length + 1}` into
`{0, …, p}` and `{p + 1, …, w.length + 1}`, a transition `t → t + 1` is a `p`-crossing when the
input head changes halves. The crossing sequence records the input-independent work-and-output
snapshot (`state`, `output`, `workTapePos`, `workTapes`) immediately after each `p`-crossing.

## Main definitions

* `Turing.MultiTapeTM.WorkOutputSnap`: input-independent work-and-output snapshot.
* `Turing.MultiTapeTM.isCrossingTrans`, `Turing.MultiTapeTM.crossingTimes`,
  `Turing.MultiTapeTM.crossingSeq`, `Turing.MultiTapeTM.crossingCount`: `p`-crossings up to `t₀`.
* `Turing.MultiTapeTM.isMoveTrans`, `Turing.MultiTapeTM.moveStepCount`: input-head move steps.
* `Turing.MultiTapeTM.ValidTapeBounds`, `Turing.MultiTapeTM.CanonicalSnapshot`,
  `Turing.MultiTapeTM.snapshotBitBudget`: finite space-`S` snapshot space and bit budget `B_M(S)`.
* `Turing.MultiTapeTM.SnapshotFits`, `Turing.MultiTapeTM.encodeSnap`: history-independent
  canonical snapshot encoding.

## Main results

* `Turing.MultiTapeTM.cutAndPaste_computes`: universal cut-and-paste for halting runs of any
  deterministic multi-tape Turing machine.
* `Turing.MultiTapeTM.sum_crossingCount_le_moveStepCount`: `∑ p ∈ P, crossingCount ≤ moveStepCount`.
* `Turing.MultiTapeTM.two_le_card_canonicalSnapshot`,
  `Turing.MultiTapeTM.card_canonicalSnapshot_lt_two_pow`: `2 ≤ |CanonicalSnapshot k State S| <
  2 ^ snapshotBitBudget k State S` whenever `k ≤ S` (including `k = S = 0`).
* `Turing.MultiTapeTM.runsInSpace_effective`: effective space `min S (k * (T + 1)) ≥ k`.
* `Turing.MultiTapeTM.snapshotFits_runFrom`, `Turing.MultiTapeTM.encodeSnap_injective`: canonical
  injective embedding of all reachable snapshots of a 1-bit-output run.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*}

/-! ### Work-and-output snapshots and crossing sequences -/

/-- The input-independent portion of a configuration: control state, output tape, work-tape head
positions, and work-tape contents. -/
@[ext]
structure WorkOutputSnap (k : ℕ) (Symbol State : Type*) where
  /-- Control state (`none` when halted). -/
  state : Option State
  /-- Contents of the write-only output tape. -/
  output : List Symbol
  /-- Positions of the `k` work-tape heads. -/
  workTapePos : Fin k → ℤ
  /-- Contents of the `k` work tapes. -/
  workTapes : Fin k → ℤ → Option Symbol

/-- Extract the input-independent work-and-output snapshot from a configuration. -/
@[expose] def _root_.Turing.Cfg.workOutputSnap {input : List Symbol}
    (cfg : Cfg k Symbol State input) : WorkOutputSnap k Symbol State where
  state := cfg.state
  output := cfg.output
  workTapePos := cfg.workTapePos
  workTapes := cfg.workTapes

lemma _root_.Turing.Cfg.workOutputSnap_init (q₀ : State) (input : List Symbol) :
    (Cfg.init (k := k) q₀ input).workOutputSnap =
      ⟨some q₀, [], fun _ => 0, fun _ _ => none⟩ := rfl

/-- Whether transition `t → t + 1` in `tm`'s run on `w` crosses boundary `p`. -/
@[expose] noncomputable def isCrossingTrans (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (p t : ℕ) : Bool :=
  decide ((tm.runFrom (tm.initCfg w) t).inputPos.val ≤ p) !=
    decide ((tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val ≤ p)

/-- Strictly increasing list of transition indices `t < t₀` at which the input head crosses `p`. -/
@[expose] noncomputable def crossingTimes (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) : List ℕ :=
  (List.range t₀).filter (isCrossingTrans tm w p)

/-- The crossing sequence at boundary `p` over the first `t₀` steps. -/
@[expose] noncomputable def crossingSeq (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) : List (WorkOutputSnap k Symbol State) :=
  (crossingTimes tm w t₀ p).map fun t => (tm.runFrom (tm.initCfg w) (t + 1)).workOutputSnap

/-- The number of crossings of boundary `p` during the first `t₀` steps. -/
@[expose] noncomputable def crossingCount (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) : ℕ :=
  (crossingTimes tm w t₀ p).length

/-- Whether the input head changes position at step `t → t + 1`. -/
@[expose] noncomputable def isMoveTrans (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t : ℕ) : Bool :=
  decide ((tm.runFrom (tm.initCfg w) t).inputPos.val ≠
    (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val)

/-- The number of steps `t < t₀` at which the input head changes position. -/
@[expose] noncomputable def moveStepCount (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ : ℕ) : ℕ :=
  ((List.range t₀).filter (isMoveTrans tm w)).length

lemma length_crossingSeq (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t₀ p : ℕ) :
    (crossingSeq tm w t₀ p).length = crossingCount tm w t₀ p := by
  simp only [crossingSeq, crossingCount, List.length_map]

lemma moveStepCount_le (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t₀ : ℕ) :
    moveStepCount tm w t₀ ≤ t₀ := by
  simpa only [moveStepCount, List.length_range] using
    List.length_filter_le (isMoveTrans tm w) (List.range t₀)

/-! ### Input-head movement and crossing count identity -/

private lemma inputPos_runFrom_adj (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t : ℕ) :
    (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val - 1 ≤
        (tm.runFrom (tm.initCfg w) t).inputPos.val ∧
      (tm.runFrom (tm.initCfg w) t).inputPos.val ≤
        (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val + 1 := by
  rw [runFrom_succ]
  set cfg := tm.runFrom (tm.initCfg w) t
  by_cases hq : cfg.state = none
  · rw [step_of_halt hq]; omega
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
    rw [step_inputPos_of_state hq, val_moveInputPos_eq_moveInputPosNat]
    exact le_add_one_of_moveInputPosNat_eq cfg.inputPos.isLt rfl

private lemma isCrossingTrans_iff (tm : MultiTapeTM k Symbol State) (w : List Symbol) (p t : ℕ) :
    isCrossingTrans tm w p t = true ↔
      ((tm.runFrom (tm.initCfg w) t).inputPos.val = p ∧
          (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val = p + 1) ∨
        ((tm.runFrom (tm.initCfg w) t).inputPos.val = p + 1 ∧
          (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val = p) := by
  set a := (tm.runFrom (tm.initCfg w) t).inputPos.val
  set b := (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val
  have hadj : b - 1 ≤ a ∧ a ≤ b + 1 := inputPos_runFrom_adj tm w t
  change (decide (a ≤ p) != decide (b ≤ p)) = true ↔ _
  by_cases h1 : a ≤ p <;> by_cases h2 : b ≤ p <;>
    simp only [h1, h2, decide_true, decide_false, bne_self_eq_false, Bool.bne_false,
      Bool.bne_true, Bool.not_false, Bool.false_eq_true, true_iff, false_iff] <;> omega

private lemma length_filter_range_eq_sum (t₀ : ℕ) (f : ℕ → Bool) :
    ((List.range t₀).filter f).length = ∑ t ∈ Finset.range t₀, if f t = true then 1 else 0 := by
  induction t₀ with
  | zero => simp
  | succ t₀ ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases hf : f t₀ <;> simp [hf]

/-- Across any finite set of boundary cuts `P`, the sum of crossing counts is at most
`moveStepCount`. -/
theorem sum_crossingCount_le_moveStepCount (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ : ℕ) (P : Finset ℕ) :
    ∑ p ∈ P, crossingCount tm w t₀ p ≤ moveStepCount tm w t₀ := by
  simp_rw [crossingCount, crossingTimes, length_filter_range_eq_sum]
  rw [Finset.sum_comm, moveStepCount, length_filter_range_eq_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases hm : isMoveTrans tm w t = true
  · simp only [hm, ↓reduceIte]
    set a := (tm.runFrom (tm.initCfg w) t).inputPos.val
    set b := (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val
    have hsub : P.filter (fun p => isCrossingTrans tm w p t = true) ⊆ {min a b} := by
      intro p hp
      rw [Finset.mem_singleton]
      have hiff := (isCrossingTrans_iff tm w p t).mp (Finset.mem_filter.mp hp).2
      change (a = p ∧ b = p + 1) ∨ (a = p + 1 ∧ b = p) at hiff
      rcases hiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    calc ∑ p ∈ P, (if isCrossingTrans tm w p t = true then 1 else 0)
        = (P.filter (fun p => isCrossingTrans tm w p t = true)).card := by rw [Finset.card_filter]
      _ ≤ ({min a b} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  · have hne : (tm.runFrom (tm.initCfg w) t).inputPos.val =
        (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val := by
      unfold isMoveTrans at hm; rw [decide_eq_true_eq, not_not] at hm; exact hm
    rw [Finset.sum_eq_zero fun p _ => by
      have hf : isCrossingTrans tm w p t = false := by
        unfold isCrossingTrans; rw [hne, bne_self_eq_false]
      rw [hf]; rfl]
    exact Nat.zero_le _

/-! ### Universal cut-and-paste for deterministic multi-tape Turing machines -/

private lemma inputAt_splice_left {w₁ w₂ : List Symbol} {p j : ℕ}
    (hp : p ≤ w₁.length) (hj : j ≤ p) :
    inputAt (w₁.take p ++ w₂.drop p) j = inputAt w₁ j := by
  unfold inputAt
  split_ifs with hz
  · rfl
  · have hlt : j - 1 < (w₁.take p).length := by rw [List.length_take, Nat.min_eq_left hp]; omega
    rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt (by omega)]

private lemma inputAt_splice_right {w₁ w₂ : List Symbol} {p j : ℕ}
    (hp : p ≤ w₁.length) (hj : p < j) :
    inputAt (w₁.take p ++ w₂.drop p) j = inputAt w₂ j := by
  unfold inputAt
  split_ifs with hz
  · omega
  · have hlen_take : (w₁.take p).length = p := by rw [List.length_take, Nat.min_eq_left hp]
    rw [List.getElem?_append_right (by omega), hlen_take, List.getElem?_drop,
      show p + (j - 1 - p) = j - 1 by omega]

private lemma step_match_of_inputAt_eq (tm : MultiTapeTM k Symbol State)
    {w w' : List Symbol} (hlen : w.length = w'.length)
    {cfg : Cfg k Symbol State w} {cfg' : Cfg k Symbol State w'}
    (hsnap : cfg.workOutputSnap = cfg'.workOutputSnap)
    (hpos : cfg.inputPos.val = cfg'.inputPos.val)
    (hinp : inputAt w cfg.inputPos.val = inputAt w' cfg'.inputPos.val) :
    (tm.step cfg).workOutputSnap = (tm.step cfg').workOutputSnap ∧
      (tm.step cfg).inputPos.val = (tm.step cfg').inputPos.val := by
  have hst : cfg.state = cfg'.state := congrArg WorkOutputSnap.state hsnap
  have hout : cfg.output = cfg'.output := congrArg WorkOutputSnap.output hsnap
  have hwpos : cfg.workTapePos = cfg'.workTapePos := congrArg WorkOutputSnap.workTapePos hsnap
  have hwt : cfg.workTapes = cfg'.workTapes := congrArg WorkOutputSnap.workTapes hsnap
  cases hq : cfg.state with
  | none =>
    rw [step_of_halt hq, step_of_halt (hst.symm.trans hq)]
    exact ⟨hsnap, hpos⟩
  | some q =>
    have hsym : cfg.inputSymbol = cfg'.inputSymbol := by
      rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hinp]
    have hwsym : cfg.workTapeSymbols = cfg'.workTapeSymbols := by
      funext i; simp only [Cfg.workTapeSymbols, hwt, hwpos]
    rw [step_of_state hq, step_of_state (hst.symm.trans hq), hsym, hwsym]
    refine ⟨?_, by
      simp only [Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat, hlen, hpos]⟩
    ext <;> simp [Cfg.workOutputSnap, Action.apply, hout, hwpos, hwt]

private lemma runFrom_match_of_inputAt (tm : MultiTapeTM k Symbol State)
    {w w' : List Symbol} (hlen : w.length = w'.length)
    {cfg : Cfg k Symbol State w} {cfg' : Cfg k Symbol State w'}
    (hsnap : cfg.workOutputSnap = cfg'.workOutputSnap)
    (hpos : cfg.inputPos.val = cfg'.inputPos.val)
    {d : ℕ}
    (hinp : ∀ r < d, inputAt w (tm.runFrom cfg r).inputPos.val =
      inputAt w' (tm.runFrom cfg r).inputPos.val) :
    (tm.runFrom cfg d).workOutputSnap = (tm.runFrom cfg' d).workOutputSnap ∧
      (tm.runFrom cfg d).inputPos.val = (tm.runFrom cfg' d).inputPos.val := by
  induction d with
  | zero => exact ⟨hsnap, hpos⟩
  | succ d ih =>
    obtain ⟨hs, hp'⟩ := ih fun r hr => hinp r (Nat.lt_succ_of_lt hr)
    rw [runFrom_succ, runFrom_succ]
    refine step_match_of_inputAt_eq tm hlen hs hp' ?_
    rw [← hp']
    exact hinp d (Nat.lt_succ_self d)

private lemma side_const_of_no_crossing (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (p a b : ℕ) (hab : a ≤ b)
    (hno : ∀ t, a ≤ t → t < b → isCrossingTrans tm w p t = false) :
    ((tm.runFrom (tm.initCfg w) b).inputPos.val ≤ p) ↔
      ((tm.runFrom (tm.initCfg w) a).inputPos.val ≤ p) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hb : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hstep := hno b hb (Nat.lt_succ_self b)
      have hiff : ((tm.runFrom (tm.initCfg w) (b + 1)).inputPos.val ≤ p) ↔
          ((tm.runFrom (tm.initCfg w) b).inputPos.val ≤ p) := by
        set x := (tm.runFrom (tm.initCfg w) b).inputPos.val
        set y := (tm.runFrom (tm.initCfg w) (b + 1)).inputPos.val
        change (decide (x ≤ p) != decide (y ≤ p)) = false at hstep
        by_cases hx : x ≤ p <;> by_cases hy : y ≤ p <;>
          simp only [hx, hy, decide_true, decide_false, bne_self_eq_false, Bool.bne_false,
            Bool.bne_true, Bool.not_false, Bool.true_eq_false] at hstep ⊢
      exact hiff.trans (ih hb fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2))

private lemma crossingTimes_pairwise_lt (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) :
    (crossingTimes tm w t₀ p).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_crossingTimes_iff (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p t : ℕ) :
    t ∈ crossingTimes tm w t₀ p ↔ t < t₀ ∧ isCrossingTrans tm w p t = true := by
  simp only [crossingTimes, List.mem_filter, List.mem_range]

private noncomputable def entryStep (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p i : ℕ) : ℕ :=
  if h : 0 < i ∧ i - 1 < (crossingTimes tm w t₀ p).length then
    (crossingTimes tm w t₀ p)[i - 1]'h.2 + 1
  else 0

private lemma entryStep_zero (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t₀ p : ℕ) :
    entryStep tm w t₀ p 0 = 0 := by simp [entryStep]

private lemma entryStep_succ (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i : ℕ) (hi : i < (crossingTimes tm w t₀ p).length) :
    entryStep tm w t₀ p (i + 1) = (crossingTimes tm w t₀ p)[i]'hi + 1 := by
  simp [entryStep, hi]

private lemma entryStep_le_next (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i : ℕ) (hi : i < (crossingTimes tm w t₀ p).length) :
    entryStep tm w t₀ p i ≤ (crossingTimes tm w t₀ p)[i]'hi := by
  unfold entryStep
  split_ifs with h
  · have hpw := List.pairwise_iff_getElem.mp (crossingTimes_pairwise_lt tm w t₀ p)
    have := hpw (i - 1) i h.2 hi (by omega)
    omega
  · exact Nat.zero_le _

private lemma entryStep_le_t₀ (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i : ℕ) : entryStep tm w t₀ p i ≤ t₀ := by
  unfold entryStep
  split_ifs with h
  · have hlt := ((mem_crossingTimes_iff tm w t₀ p _).mp (List.getElem_mem h.2)).1
    omega
  · exact Nat.zero_le _

private lemma no_crossing_from_entryStep (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i hiBound : ℕ) (hi : i ≤ (crossingTimes tm w t₀ p).length)
    (hhi : if h : i < (crossingTimes tm w t₀ p).length
      then hiBound ≤ (crossingTimes tm w t₀ p)[i]'h else hiBound ≤ t₀) :
    ∀ t, entryStep tm w t₀ p i ≤ t → t < hiBound → isCrossingTrans tm w p t = false := by
  intro t ht1 ht2
  by_contra hne
  have htrue : isCrossingTrans tm w p t = true := by
    cases hb : isCrossingTrans tm w p t <;> simp_all
  have ht_lt : t < t₀ := by
    split_ifs at hhi with h
    · have := ((mem_crossingTimes_iff tm w t₀ p _).mp (List.getElem_mem h)).1; omega
    · omega
  obtain ⟨j, hj, hget⟩ :=
    List.getElem_of_mem ((mem_crossingTimes_iff tm w t₀ p t).mpr ⟨ht_lt, htrue⟩)
  have hpw := List.pairwise_iff_getElem.mp (crossingTimes_pairwise_lt tm w t₀ p)
  rcases lt_or_ge j i with hji | hij
  · have hcond : 0 < i ∧ i - 1 < (crossingTimes tm w t₀ p).length := ⟨by omega, by omega⟩
    have hent : entryStep tm w t₀ p i = (crossingTimes tm w t₀ p)[i - 1]'hcond.2 + 1 := by
      simp [entryStep, hcond]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hji) with rfl | hlt
    · omega
    · have := hpw j (i - 1) hj hcond.2 hlt; omega
  · split_ifs at hhi with h
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · omega
      · have := hpw i j h hj hlt; omega
    · omega

private lemma entryStep_side_and_pos (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) (hp : 1 ≤ p) :
    ∀ i ≤ (crossingTimes tm w t₀ p).length,
      (i % 2 = 0 → (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val ≤ p ∧
        (0 < i → (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val = p)) ∧
      (i % 2 = 1 → p < (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val ∧
        (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val = p + 1) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : (tm.runFrom (tm.initCfg w) 0).inputPos.val = 1 := by
      simp [runFrom, MultiTapeNTM.initCfg, Cfg.init]
    rw [entryStep_zero, h0]
    exact ⟨fun _ => ⟨hp, fun h => absurd h (Nat.not_lt_zero 0)⟩, fun h => by omega⟩
  | succ i ih =>
    intro hi
    have hi_lt : i < (crossingTimes tm w t₀ p).length := hi
    obtain ⟨ihe, iho⟩ := ih (Nat.le_of_succ_le hi)
    set c := (crossingTimes tm w t₀ p)[i]'hi_lt
    have hsame := side_const_of_no_crossing tm w p (entryStep tm w t₀ p i) c
      (entryStep_le_next tm w t₀ p i hi_lt)
      (no_crossing_from_entryStep tm w t₀ p i c (Nat.le_of_succ_le hi) (by simp [hi_lt, c]))
    have hc_cases := (isCrossingTrans_iff tm w p c).mp
      ((mem_crossingTimes_iff tm w t₀ p c).mp (List.getElem_mem hi_lt)).2
    rw [entryStep_succ tm w t₀ p i hi_lt]
    change ((i + 1) % 2 = 0 → (tm.runFrom (tm.initCfg w) (c + 1)).inputPos.val ≤ p ∧
        (0 < i + 1 → (tm.runFrom (tm.initCfg w) (c + 1)).inputPos.val = p)) ∧
      ((i + 1) % 2 = 1 → p < (tm.runFrom (tm.initCfg w) (c + 1)).inputPos.val ∧
        (tm.runFrom (tm.initCfg w) (c + 1)).inputPos.val = p + 1)
    refine ⟨fun heven => ?_, fun hodd => ?_⟩
    · have hprev_gt := (iho (by omega)).1
      have hc_gt : p < (tm.runFrom (tm.initCfg w) c).inputPos.val := by
        by_contra hle
        push Not at hle
        exact absurd (hsame.mp hle) (not_le.mpr hprev_gt)
      rcases hc_cases with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact ⟨by omega, fun _ => h2⟩
    · have hc_le : (tm.runFrom (tm.initCfg w) c).inputPos.val ≤ p := hsame.mpr (ihe (by omega)).1
      rcases hc_cases with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨by omega, h2⟩
      · omega

private lemma runFrom_segment_match (tm : MultiTapeTM k Symbol State)
    {w₁ w₂ : List Symbol} {t₁ t₂ p : ℕ} (hlen : w₁.length = w₂.length) (hp1 : 1 ≤ p)
    (hp2 : p < w₁.length) (i : ℕ) (hi₁ : i ≤ (crossingTimes tm w₁ t₁ p).length)
    (hi₂ : i ≤ (crossingTimes tm w₂ t₂ p).length)
    {hiBound₁ hiBound₂ u : ℕ}
    (hhi₁ : if h : i < (crossingTimes tm w₁ t₁ p).length
      then hiBound₁ ≤ (crossingTimes tm w₁ t₁ p)[i]'h + 1 else hiBound₁ ≤ t₁)
    (hhi₂ : if h : i < (crossingTimes tm w₂ t₂ p).length
      then hiBound₂ ≤ (crossingTimes tm w₂ t₂ p)[i]'h + 1 else hiBound₂ ≤ t₂)
    (he₁ : entryStep tm w₁ t₁ p i ≤ hiBound₁) (he₂ : entryStep tm w₂ t₂ p i ≤ hiBound₂) :
    (i % 2 = 0 →
      (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p i)).workOutputSnap =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p)) u).workOutputSnap →
      (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p i)).inputPos.val =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p)) u).inputPos.val →
      (tm.runFrom (tm.initCfg w₁) hiBound₁).workOutputSnap =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p))
          (u + (hiBound₁ - entryStep tm w₁ t₁ p i))).workOutputSnap ∧
      (tm.runFrom (tm.initCfg w₁) hiBound₁).inputPos.val =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p))
          (u + (hiBound₁ - entryStep tm w₁ t₁ p i))).inputPos.val) ∧
    (i % 2 = 1 →
      (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p i)).workOutputSnap =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p)) u).workOutputSnap →
      (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p i)).inputPos.val =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p)) u).inputPos.val →
      (tm.runFrom (tm.initCfg w₂) hiBound₂).workOutputSnap =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p))
          (u + (hiBound₂ - entryStep tm w₂ t₂ p i))).workOutputSnap ∧
      (tm.runFrom (tm.initCfg w₂) hiBound₂).inputPos.val =
        (tm.runFrom (tm.initCfg (w₁.take p ++ w₂.drop p))
          (u + (hiBound₂ - entryStep tm w₂ t₂ p i))).inputPos.val) := by
  have hlen₁₂ : w₁.length = (w₁.take p ++ w₂.drop p).length := by
    simp [List.length_take, List.length_drop, hlen]; omega
  refine ⟨fun heven hs hp' => ?_, fun hodd hs hp' => ?_⟩
  · have hno := no_crossing_from_entryStep tm w₁ t₁ p i (hiBound₁ - 1) hi₁ (by
      split_ifs at hhi₁ ⊢ with h <;> omega)
    have hle0 := ((entryStep_side_and_pos tm w₁ t₁ p hp1 i hi₁).1 heven).1
    have hres := runFrom_match_of_inputAt tm hlen₁₂ hs hp'
      (d := hiBound₁ - entryStep tm w₁ t₁ p i) fun r hr => by
        rw [← runFrom_add]
        have hstay : (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p i + r)).inputPos.val ≤ p :=
          (side_const_of_no_crossing tm w₁ p _ _ (Nat.le_add_right _ _)
            (fun t ht1 ht2 => hno t ht1 (by omega))).mpr hle0
        exact (inputAt_splice_left hp2.le hstay).symm
    rwa [← runFrom_add, ← runFrom_add, Nat.add_sub_cancel' he₁] at hres
  · have hno := no_crossing_from_entryStep tm w₂ t₂ p i (hiBound₂ - 1) hi₂ (by
      split_ifs at hhi₂ ⊢ with h <;> omega)
    have hgt0 := ((entryStep_side_and_pos tm w₂ t₂ p hp1 i hi₂).2 hodd).1
    have hres := runFrom_match_of_inputAt tm (hlen.symm.trans hlen₁₂) hs hp'
      (d := hiBound₂ - entryStep tm w₂ t₂ p i) fun r hr => by
        rw [← runFrom_add]
        have hstay :
            p < (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p i + r)).inputPos.val := by
          by_contra hle; push Not at hle
          have := (side_const_of_no_crossing tm w₂ p _ _ (Nat.le_add_right _ _)
            (fun t ht1 ht2 => hno t ht1 (by omega))).mp hle
          omega
        exact (inputAt_splice_right hp2.le hstay).symm
    rwa [← runFrom_add, ← runFrom_add, Nat.add_sub_cancel' he₂] at hres

/-- **Universal cut-and-paste for deterministic multi-tape Turing machines.**
If `tm` halts within `t₁` steps on `w₁` and within `t₂` steps on `w₂` with equal lengths, equal
final output `out`, and identical crossing sequences at cut `p` (`1 ≤ p < w₁.length`), then `tm`
halts with the same final output `out` on `w₁.take p ++ w₂.drop p`. -/
theorem cutAndPaste_computes (tm : MultiTapeTM k Symbol State)
    {w₁ w₂ out : List Symbol} {t₁ t₂ p : ℕ}
    (hlen : w₁.length = w₂.length) (hp1 : 1 ≤ p) (hp2 : p < w₁.length)
    (hh₁ : (tm.runFrom (tm.initCfg w₁) t₁).Halted)
    (ho₁ : (tm.runFrom (tm.initCfg w₁) t₁).output = out)
    (hh₂ : (tm.runFrom (tm.initCfg w₂) t₂).Halted)
    (ho₂ : (tm.runFrom (tm.initCfg w₂) t₂).output = out)
    (hcs : crossingSeq tm w₁ t₁ p = crossingSeq tm w₂ t₂ p) :
    tm.Computes (w₁.take p ++ w₂.drop p) out := by
  set w₁₂ := w₁.take p ++ w₂.drop p
  have hlen_cs : (crossingTimes tm w₁ t₁ p).length = (crossingTimes tm w₂ t₂ p).length := by
    simpa only [crossingSeq, List.length_map] using congrArg List.length hcs
  have hsnap_cs (i : ℕ) (h1 : i < (crossingTimes tm w₁ t₁ p).length)
      (h2 : i < (crossingTimes tm w₂ t₂ p).length) :
      (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p (i + 1))).workOutputSnap =
        (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p (i + 1))).workOutputSnap := by
    rw [entryStep_succ tm w₁ t₁ p i h1, entryStep_succ tm w₂ t₂ p i h2]
    have hget := congrArg (fun l => l[i]?) hcs
    simp only [crossingSeq, List.getElem?_map] at hget
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hget
    exact Option.some.inj hget
  have hpaste : ∀ i ≤ (crossingTimes tm w₁ t₁ p).length,
      ∃ u : ℕ,
        (i % 2 = 0 →
          (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p i)).workOutputSnap =
            (tm.runFrom (tm.initCfg w₁₂) u).workOutputSnap ∧
          (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p i)).inputPos.val =
            (tm.runFrom (tm.initCfg w₁₂) u).inputPos.val) ∧
        (i % 2 = 1 →
          (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p i)).workOutputSnap =
            (tm.runFrom (tm.initCfg w₁₂) u).workOutputSnap ∧
          (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p i)).inputPos.val =
            (tm.runFrom (tm.initCfg w₁₂) u).inputPos.val) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨0, fun _ => ⟨by simp [entryStep_zero]; rfl, by simp [entryStep_zero]; rfl⟩,
        fun h => by omega⟩
    | succ i ih =>
      intro hi
      have hi₁ : i < (crossingTimes tm w₁ t₁ p).length := hi
      have hi₂ : i < (crossingTimes tm w₂ t₂ p).length := hlen_cs ▸ hi₁
      obtain ⟨u, he, ho⟩ := ih (Nat.le_of_succ_le hi)
      have hseg := runFrom_segment_match tm hlen hp1 hp2 i (Nat.le_of_succ_le hi)
        (Nat.le_of_succ_le (hlen_cs ▸ hi)) (u := u)
        (hiBound₁ := entryStep tm w₁ t₁ p (i + 1)) (hiBound₂ := entryStep tm w₂ t₂ p (i + 1))
        (by simp [hi₁, entryStep_succ tm w₁ t₁ p i hi₁])
        (by simp [hi₂, entryStep_succ tm w₂ t₂ p i hi₂])
        (by
          rw [entryStep_succ tm w₁ t₁ p i hi₁]
          exact (entryStep_le_next tm w₁ t₁ p i hi₁).trans (Nat.le_succ _))
        (by
          rw [entryStep_succ tm w₂ t₂ p i hi₂]
          exact (entryStep_le_next tm w₂ t₂ p i hi₂).trans (Nat.le_succ _))
      by_cases heven : i % 2 = 0
      · obtain ⟨hs, hp'⟩ := he heven
        obtain ⟨hs_end, hp_end⟩ := hseg.1 heven hs hp'
        refine ⟨u + (entryStep tm w₁ t₁ p (i + 1) - entryStep tm w₁ t₁ p i),
          fun h => by omega, fun _ => ?_⟩
        have hpos₁ := ((entryStep_side_and_pos tm w₁ t₁ p hp1 (i + 1) hi).2 (by omega)).2
        have hpos₂ :=
          ((entryStep_side_and_pos tm w₂ t₂ p hp1 (i + 1) (hlen_cs ▸ hi)).2 (by omega)).2
        exact ⟨(hsnap_cs i hi₁ hi₂).symm.trans hs_end, (hpos₂.trans hpos₁.symm).trans hp_end⟩
      · have hodd : i % 2 = 1 := by omega
        obtain ⟨hs, hp'⟩ := ho hodd
        obtain ⟨hs_end, hp_end⟩ := hseg.2 hodd hs hp'
        refine ⟨u + (entryStep tm w₂ t₂ p (i + 1) - entryStep tm w₂ t₂ p i),
          fun _ => ?_, fun h => by omega⟩
        have hpos₁ :=
          ((entryStep_side_and_pos tm w₁ t₁ p hp1 (i + 1) hi).1 (by omega)).2 (Nat.succ_pos i)
        have hpos₂ :=
          ((entryStep_side_and_pos tm w₂ t₂ p hp1 (i + 1) (hlen_cs ▸ hi)).1 (by omega)).2
            (Nat.succ_pos i)
        exact ⟨(hsnap_cs i hi₁ hi₂).trans hs_end, (hpos₁.trans hpos₂.symm).trans hp_end⟩
  set L := (crossingTimes tm w₁ t₁ p).length
  obtain ⟨u, he, ho⟩ := hpaste L le_rfl
  have hseg := runFrom_segment_match tm hlen hp1 hp2 L le_rfl hlen_cs.le (u := u)
    (hiBound₁ := t₁) (hiBound₂ := t₂)
    (by simp [L]) (by simp [L, hlen_cs])
    (entryStep_le_t₀ tm w₁ t₁ p L) (entryStep_le_t₀ tm w₂ t₂ p L)
  by_cases heven : L % 2 = 0
  · obtain ⟨hs, hp'⟩ := he heven
    obtain ⟨hs_end, _⟩ := hseg.1 heven hs hp'
    exact ⟨u + (t₁ - entryStep tm w₁ t₁ p L),
      (congrArg WorkOutputSnap.state hs_end).symm.trans hh₁,
      (congrArg WorkOutputSnap.output hs_end).symm.trans ho₁⟩
  · have hodd : L % 2 = 1 := by omega
    obtain ⟨hs, hp'⟩ := ho hodd
    obtain ⟨hs_end, _⟩ := hseg.2 hodd hs hp'
    exact ⟨u + (t₂ - entryStep tm w₂ t₂ p L),
      (congrArg WorkOutputSnap.state hs_end).symm.trans hh₂,
      (congrArg WorkOutputSnap.output hs_end).symm.trans ho₂⟩

/-! ### Canonical finite snapshot representation and bit budget -/

/-- Valid left/right tape extent pairs `(a_i, b_i)` for `k` work tapes with
`∑ i, (a_i + b_i + 1) ≤ S`. -/
abbrev ValidTapeBounds (k S : ℕ) : Type :=
  {ab : Fin k → Fin (S + 1) × Fin (S + 1) //
    ∑ i : Fin k, ((ab i).1.val + (ab i).2.val + 1) ≤ S}

/-- Canonical finite ambient space of work-and-output snapshots for a `k`-tape binary machine with
control states `State`, output in `{[], [false], [true]}`, and total active tape span `≤ S`. -/
abbrev CanonicalSnapshot (k : ℕ) (State : Type*) (S : ℕ) : Type _ :=
  Option State × Fin 3 × (Fin k → Fin (S + 1)) ×
    (ab : ValidTapeBounds k S) ×
    ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)

/-- Explicit pure-`ℕ` bit budget `B_M(S)` strictly bounding `log₂ |CanonicalSnapshot k State S|`. -/
@[expose] noncomputable def snapshotBitBudget (k : ℕ) (State : Type*) (S : ℕ) : ℕ :=
  Nat.size (3 * (Nat.card State + 1)) + 3 * k * Nat.size (S + 1) + 2 * S

lemma snapshotBitBudget_le (k : ℕ) (State : Type*) (S : ℕ) :
    snapshotBitBudget k State S ≤
      Nat.size (3 * (Nat.card State + 1)) + (3 * k + 2) * (S + 1) := by
  unfold snapshotBitBudget
  have hs : Nat.size (S + 1) ≤ S + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hmul : 3 * k * Nat.size (S + 1) ≤ 3 * k * (S + 1) := Nat.mul_le_mul_left _ hs
  nlinarith

lemma snapshotBitBudget_mono (k : ℕ) (State : Type*) {S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    snapshotBitBudget k State S₁ ≤ snapshotBitBudget k State S₂ := by
  unfold snapshotBitBudget
  have hmul : 3 * k * Nat.size (S₁ + 1) ≤ 3 * k * Nat.size (S₂ + 1) :=
    Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.add_le_add_right h 1))
  omega

/-- Whenever `k ≤ S` (including `k = S = 0`), `CanonicalSnapshot k State S` has at least `2`
elements. -/
theorem two_le_card_canonicalSnapshot {k S : ℕ} {State : Type*} [Fintype State] (hkS : k ≤ S) :
    2 ≤ Fintype.card (CanonicalSnapshot k State S) := by
  let ab₀ : ValidTapeBounds k S := ⟨fun _ => (0, 0), by simpa using hkS⟩
  let f : Option State × Fin 3 → CanonicalSnapshot k State S :=
    fun p => (p.1, p.2, fun _ => 0, ⟨ab₀, fun _ _ => none⟩)
  have hfinj : Function.Injective f := fun _ _ h =>
    Prod.ext (congrArg (fun x : CanonicalSnapshot k State S => x.1) h)
      (congrArg (fun x : CanonicalSnapshot k State S => x.2.1) h)
  have hbase : 2 ≤ Fintype.card (Option State × Fin 3) := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; omega
  exact hbase.trans (Fintype.card_le_of_injective f hfinj)

/-- Strict power-of-two upper bound `|CanonicalSnapshot k State S| < 2 ^ snapshotBitBudget`,
valid for all `k, S : ℕ` (including `k = S = 0`). -/
theorem card_canonicalSnapshot_lt_two_pow (k S : ℕ) (State : Type*) [Fintype State] :
    Fintype.card (CanonicalSnapshot k State S) < 2 ^ snapshotBitBudget k State S := by
  set Q := Fintype.card State
  have hQ : Nat.card State = Q := Nat.card_eq_fintype_card
  have hcard_valid : Fintype.card (ValidTapeBounds k S) ≤ (S + 1) ^ (2 * k) :=
    calc Fintype.card (ValidTapeBounds k S)
        ≤ Fintype.card (Fin k → Fin (S + 1) × Fin (S + 1)) := Fintype.card_subtype_le _
      _ = ((S + 1) * (S + 1)) ^ k := by simp
      _ = (S + 1) ^ (2 * k) := by rw [← sq, ← pow_mul]
  have hcard_fiber (ab : ValidTapeBounds k S) :
      Fintype.card ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool) ≤
        3 ^ S := by
    rw [Fintype.card_pi]
    calc ∏ i : Fin k, Fintype.card (Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)
        = ∏ i : Fin k, 3 ^ ((ab.val i).1.val + (ab.val i).2.val + 1) :=
          Finset.prod_congr rfl fun i _ => by simp [Fintype.card_option, Fintype.card_bool]
      _ = 3 ^ (∑ i : Fin k, ((ab.val i).1.val + (ab.val i).2.val + 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 3 ^ S := Nat.pow_le_pow_right (by norm_num) ab.property
  have hcard_sigma :
      Fintype.card ((ab : ValidTapeBounds k S) ×
          ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)) ≤
        (S + 1) ^ (2 * k) * 3 ^ S := by
    rw [Fintype.card_sigma]
    calc ∑ ab : ValidTapeBounds k S, Fintype.card _
        ≤ ∑ _ab : ValidTapeBounds k S, 3 ^ S := Finset.sum_le_sum fun ab _ => hcard_fiber ab
      _ = Fintype.card (ValidTapeBounds k S) * 3 ^ S := by simp
      _ ≤ (S + 1) ^ (2 * k) * 3 ^ S := Nat.mul_le_mul_right _ hcard_valid
  have hcard_total :
      Fintype.card (CanonicalSnapshot k State S) ≤
        3 * (Q + 1) * ((S + 1) ^ (3 * k) * 3 ^ S) := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun]
    have hmul : (S + 1) ^ k * Fintype.card ((ab : ValidTapeBounds k S) ×
        ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)) ≤
        (S + 1) ^ (3 * k) * 3 ^ S :=
      calc (S + 1) ^ k * Fintype.card _
          ≤ (S + 1) ^ k * ((S + 1) ^ (2 * k) * 3 ^ S) := Nat.mul_le_mul_left _ hcard_sigma
        _ = (S + 1) ^ (3 * k) * 3 ^ S := by
            rw [← mul_assoc, ← pow_add, show k + 2 * k = 3 * k by omega]
    calc (Q + 1) * (3 * ((S + 1) ^ k * Fintype.card _))
        = 3 * (Q + 1) * ((S + 1) ^ k * Fintype.card _) := by ring
      _ ≤ 3 * (Q + 1) * ((S + 1) ^ (3 * k) * 3 ^ S) := Nat.mul_le_mul_left _ hmul
  have h2 : (S + 1) ^ (3 * k) ≤ 2 ^ (3 * k * Nat.size (S + 1)) :=
    (Nat.pow_le_pow_left (Nat.lt_size_self _).le _).trans_eq (by rw [← pow_mul, Nat.mul_comm])
  have h3 : 3 ^ S ≤ 2 ^ (2 * S) :=
    (Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) S).trans_eq (by rw [← pow_mul])
  calc Fintype.card (CanonicalSnapshot k State S)
      ≤ 3 * (Q + 1) * (2 ^ (3 * k * Nat.size (S + 1)) * 2 ^ (2 * S)) :=
        hcard_total.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))
    _ < 2 ^ Nat.size (3 * (Q + 1)) * (2 ^ (3 * k * Nat.size (S + 1)) * 2 ^ (2 * S)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = 2 ^ snapshotBitBudget k State S := by simp only [snapshotBitBudget, hQ, pow_add, mul_assoc]

/-! ### Effective space capping and history-independent snapshot encoding -/

/-- A snapshot fits inside space bound `S` with a one-bit output prefix when its output lies in
`{[], [false], [true]}` and some tape intervals `[-A_i, B_i]` of total length `≤ S` contain `0`,
every work head, and every non-blank work cell. -/
@[expose] def SnapshotFits (S : ℕ) (snap : WorkOutputSnap k Bool State) : Prop :=
  (snap.output = [] ∨ snap.output = [false] ∨ snap.output = [true]) ∧
    ∃ A B : Fin k → ℕ,
      (∑ i : Fin k, (A i + B i + 1) ≤ S) ∧
      (∀ i, -(A i : ℤ) ≤ snap.workTapePos i ∧ snap.workTapePos i ≤ B i) ∧
      (∀ i z, z < -(A i : ℤ) ∨ (B i : ℤ) < z → snap.workTapes i z = none)

/-- Canonical set of active cells on tape `i` inside `[-S, S]`, depending only on `S` and `snap`. -/
@[expose] def activeCells (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) : Finset ℤ :=
  (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter fun z =>
    z = 0 ∨ z = snap.workTapePos i ∨ snap.workTapes i z ≠ none

lemma zero_mem_activeCells (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    (0 : ℤ) ∈ activeCells S snap i := by
  simp only [activeCells, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, Or.inl trivial⟩

lemma activeCells_nonempty (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    (activeCells S snap i).Nonempty := ⟨0, zero_mem_activeCells S snap i⟩

/-- Canonical left extent `a_i` of `activeCells S snap i`. -/
@[expose] def canonicalLeft (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) : ℕ :=
  (-((activeCells S snap i).min' (activeCells_nonempty S snap i))).toNat

/-- Canonical right extent `b_i` of `activeCells S snap i`. -/
@[expose] def canonicalRight (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) : ℕ :=
  ((activeCells S snap i).max' (activeCells_nonempty S snap i)).toNat

lemma neg_canonicalLeft_eq (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    -(canonicalLeft S snap i : ℤ) =
      (activeCells S snap i).min' (activeCells_nonempty S snap i) := by
  have h0 : (activeCells S snap i).min' (activeCells_nonempty S snap i) ≤ 0 :=
    Finset.min'_le _ 0 (zero_mem_activeCells S snap i)
  unfold canonicalLeft; omega

lemma canonicalRight_eq (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    (canonicalRight S snap i : ℤ) =
      (activeCells S snap i).max' (activeCells_nonempty S snap i) := by
  have h0 : 0 ≤ (activeCells S snap i).max' (activeCells_nonempty S snap i) :=
    Finset.le_max' _ 0 (zero_mem_activeCells S snap i)
  unfold canonicalRight; omega

/-- Encode a one-bit-prefix output list into `Fin 3`. -/
@[expose] def encodeSmallOutput : List Bool → Fin 3
  | [] => 0
  | [false] => 1
  | _ => 2

lemma canonical_sum_le_of_fits {S : ℕ} {snap : WorkOutputSnap k Bool State}
    (hfits : SnapshotFits S snap) :
    ∑ i : Fin k, (canonicalLeft S snap i + canonicalRight S snap i + 1) ≤ S := by
  rcases hfits.2 with ⟨A, B, hAB, hpos, hblank⟩
  refine (Finset.sum_le_sum fun i _ => ?_).trans hAB
  have hmem : ∀ z ∈ activeCells S snap i, -(A i : ℤ) ≤ z ∧ z ≤ B i := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with rfl | rfl | hne
    · exact ⟨by omega, by omega⟩
    · exact hpos i
    · by_contra hnot; exact hne (hblank i z (by omega))
  have hmin := (hmem _ (Finset.min'_mem _ (activeCells_nonempty S snap i))).1
  have hmax := (hmem _ (Finset.max'_mem _ (activeCells_nonempty S snap i))).2
  rw [← neg_canonicalLeft_eq] at hmin; rw [← canonicalRight_eq] at hmax; omega

lemma canonical_head_bounds_of_fits {S : ℕ} {snap : WorkOutputSnap k Bool State}
    (hfits : SnapshotFits S snap) (i : Fin k) :
    -(canonicalLeft S snap i : ℤ) ≤ snap.workTapePos i ∧
      snap.workTapePos i ≤ canonicalRight S snap i := by
  rcases hfits.2 with ⟨A, B, hAB, hpos, _⟩
  have hABi : A i + B i + 1 ≤ S :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hAB
  have hmem : snap.workTapePos i ∈ activeCells S snap i := by
    simp only [activeCells, Finset.mem_filter, Finset.mem_Icc]
    have hp := hpos i
    exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl trivial)⟩
  rw [neg_canonicalLeft_eq, canonicalRight_eq]
  exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

/-- History-independent canonical encoding of any `SnapshotFits S` snapshot into
`CanonicalSnapshot k State S`. -/
@[expose] def encodeSnap (S : ℕ) (x : {snap : WorkOutputSnap k Bool State // SnapshotFits S snap}) :
    CanonicalSnapshot k State S :=
  let hsum := canonical_sum_le_of_fits x.property
  let hle_tape : ∀ i : Fin k, canonicalLeft S x.val i + canonicalRight S x.val i + 1 ≤ S :=
    fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
  let ab : ValidTapeBounds k S :=
    ⟨fun i => (⟨canonicalLeft S x.val i, by have := hle_tape i; omega⟩,
      ⟨canonicalRight S x.val i, by have := hle_tape i; omega⟩), hsum⟩
  let head : Fin k → Fin (S + 1) :=
    fun i => ⟨(x.val.workTapePos i + (canonicalLeft S x.val i : ℤ)).toNat, by
      have hh := canonical_head_bounds_of_fits x.property i
      have ht := hle_tape i; omega⟩
  let contents : (i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool :=
    fun i r => x.val.workTapes i ((r.val : ℤ) - (canonicalLeft S x.val i : ℤ))
  (x.val.state, encodeSmallOutput x.val.output, head, ⟨ab, contents⟩)

private lemma sigma_snd_apply_eq {k S : ℕ}
    {ab₁ ab₂ : ValidTapeBounds k S}
    {w₁ : (i : Fin k) → Fin ((ab₁.val i).1.val + (ab₁.val i).2.val + 1) → Option Bool}
    {w₂ : (i : Fin k) → Fin ((ab₂.val i).1.val + (ab₂.val i).2.val + 1) → Option Bool}
    (heq : (⟨ab₁, w₁⟩ : (ab : ValidTapeBounds k S) ×
        ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)) =
      ⟨ab₂, w₂⟩)
    (i : Fin k) (r : ℕ)
    (hr₁ : r < (ab₁.val i).1.val + (ab₁.val i).2.val + 1)
    (hr₂ : r < (ab₂.val i).1.val + (ab₂.val i).2.val + 1) :
    w₁ i ⟨r, hr₁⟩ = w₂ i ⟨r, hr₂⟩ := by
  cases heq; rfl

/-- `encodeSnap` is injective on `SnapshotFits S`. -/
theorem encodeSnap_injective (S : ℕ) :
    Function.Injective (encodeSnap (k := k) (State := State) S) := by
  rintro ⟨s₁, hf₁⟩ ⟨s₂, hf₂⟩ heq
  apply Subtype.ext
  have hst : s₁.state = s₂.state := congrArg Prod.fst heq
  have hout_code : encodeSmallOutput s₁.output = encodeSmallOutput s₂.output :=
    congrArg (fun x => x.2.1) heq
  have hout : s₁.output = s₂.output := by
    rcases hf₁.1 with h1 | h1 | h1 <;> rcases hf₂.1 with h2 | h2 | h2 <;>
      simp [h1, h2, encodeSmallOutput] at hout_code ⊢
  have hhead_eq := congrArg (fun x => x.2.2.1) heq
  have hsigma := congrArg (fun x => x.2.2.2) heq
  have hab := congrArg Sigma.fst hsigma
  have hL (i : Fin k) : canonicalLeft S s₁ i = canonicalLeft S s₂ i := by
    simpa [encodeSnap] using congrArg (fun x => (x.val i).1.val) hab
  have hR (i : Fin k) : canonicalRight S s₁ i = canonicalRight S s₂ i := by
    simpa [encodeSnap] using congrArg (fun x => (x.val i).2.val) hab
  have hwpos : s₁.workTapePos = s₂.workTapePos := by
    funext i
    have hi := congrArg (fun f => (f i).val) hhead_eq
    simp only [encodeSnap] at hi
    have hb1 := canonical_head_bounds_of_fits hf₁ i
    have hb2 := canonical_head_bounds_of_fits hf₂ i
    have hLi := hL i; omega
  have hblank_outside (s : WorkOutputSnap k Bool State) (hf : SnapshotFits S s)
      (i : Fin k) (z : ℤ) (hz : z < -(canonicalLeft S s i : ℤ) ∨ (canonicalRight S s i : ℤ) < z) :
      s.workTapes i z = none := by
    rcases hf.2 with ⟨A, B, hAB, _, hblank⟩
    have hABi : A i + B i + 1 ≤ S :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hAB
    by_cases hS : -(S : ℤ) ≤ z ∧ z ≤ S
    · by_contra hne
      have hmem : z ∈ activeCells S s i :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hS, Or.inr (Or.inr hne)⟩
      have hlo := Finset.min'_le _ _ hmem
      have hhi := Finset.le_max' _ _ hmem
      rw [← neg_canonicalLeft_eq] at hlo; rw [← canonicalRight_eq] at hhi; omega
    · exact hblank i z (by omega)
  have hwt : s₁.workTapes = s₂.workTapes := by
    funext i z
    by_cases hin : -(canonicalLeft S s₁ i : ℤ) ≤ z ∧ z ≤ canonicalRight S s₁ i
    · have hLi := hL i; have hRi := hR i
      set rVal := (z + (canonicalLeft S s₁ i : ℤ)).toNat
      have hw_cell :=
        sigma_snd_apply_eq hsigma i rVal (by dsimp only; omega) (by dsimp only; omega)
      have hz1 : ((rVal : ℤ) - (canonicalLeft S s₁ i : ℤ)) = z := by omega
      have hz2 : ((rVal : ℤ) - (canonicalLeft S s₂ i : ℤ)) = z := by omega
      simpa only [encodeSnap, hz1, hz2] using hw_cell
    · have hout1 : z < -(canonicalLeft S s₁ i : ℤ) ∨ (canonicalRight S s₁ i : ℤ) < z := by omega
      have hout2 : z < -(canonicalLeft S s₂ i : ℤ) ∨ (canonicalRight S s₂ i : ℤ) < z := by
        rw [← hL i, ← hR i]; exact hout1
      rw [hblank_outside s₁ hf₁ i z hout1, hblank_outside s₂ hf₂ i z hout2]
  exact WorkOutputSnap.ext hst hout hwpos hwt

/-- Effective space capping: if `tm` computes `out` on `w` within time `T` and space `S`, then `tm`
runs in effective space `min S (k * (T + 1))`, which satisfies `k ≤ min S (k * (T + 1))`. -/
theorem runsInSpace_effective (tm : MultiTapeTM k Bool State) {w out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace w out T S) :
    tm.RunsInSpace w (min S (k * (T + 1))) ∧ k ≤ min S (k * (T + 1)) := by
  have hrun_T : tm.RunsInSpace w (k * (T + 1)) :=
    tm.runsInSpace_of_halted (h.runFrom_of_le le_rfl).1
      (MultiTapeNTM.RunPath.space_le_mul_time_add_one _)
  have hrun_eff : tm.RunsInSpace w (min S (k * (T + 1))) := fun p => le_min (h.2.2 p) (hrun_T p)
  exact ⟨hrun_eff, hrun_eff.le⟩

private lemma output_prefix_runFrom_le (tm : MultiTapeTM k Symbol State) {w : List Symbol}
    (cfg : Cfg k Symbol State w) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (tm.runFrom cfg t₁).output <+: (tm.runFrom cfg t₂).output := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, runFrom_succ]
    refine ih.trans ?_
    by_cases hq : (tm.runFrom cfg (t₁ + d)).state = none
    · rw [step_of_halt hq]
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
      rw [step_of_state hq]; exact ⟨_, rfl⟩

/-- Every reachable configuration of a machine computing a 1-bit output `[b]` within time `T` and
space `S` has its work-and-output snapshot satisfying `SnapshotFits (min S (k * (T + 1)))`. -/
theorem snapshotFits_runFrom (tm : MultiTapeTM k Bool State) {w : List Bool} {b : Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace w [b] T S) (t : ℕ) :
    SnapshotFits (min S (k * (T + 1))) (tm.runFrom (tm.initCfg w) t).workOutputSnap := by
  set S_eff := min S (k * (T + 1))
  have hrun_eff : tm.RunsInSpace w S_eff := (runsInSpace_effective tm h).1
  have hT := h.runFrom_of_le le_rfl
  constructor
  · change (tm.runFrom (tm.initCfg w) t).output = [] ∨
      (tm.runFrom (tm.initCfg w) t).output = [false] ∨
      (tm.runFrom (tm.initCfg w) t).output = [true]
    have hpref : (tm.runFrom (tm.initCfg w) t).output <+: [b] := by
      rcases le_total t T with hle | hle
      · rw [← hT.2]; exact output_prefix_runFrom_le tm _ hle
      · rw [runFrom_eq_of_halt tm _ hle hT.1, hT.2]
    rcases hpref with ⟨r, hr⟩
    cases ho : (tm.runFrom (tm.initCfg w) t).output with
    | nil => exact Or.inl rfl
    | cons x xs =>
      rw [ho] at hr
      cases xs with
      | nil => cases x <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      | cons y ys => have hlen := congrArg List.length hr; simp at hlen
  · choose L R hLR using fun i : Fin k => exists_visitedByTapeHead_eq_Icc (tm.initCfg w) t i
    have hLR_zero (i : Fin k) : L i ≤ 0 ∧ 0 ≤ R i :=
      Finset.mem_Icc.mp (hLR i ▸
        MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨0, Nat.zero_le t, rfl⟩)
    refine ⟨fun i => (-L i).toNat, fun i => (R i).toNat, ?_, ?_, ?_⟩
    · calc ∑ i : Fin k, ((-L i).toNat + (R i).toNat + 1)
          = ∑ i : Fin k,
              (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) t).spaceUsedByTape i :=
            Finset.sum_congr rfl fun i _ => by
              rw [MultiTapeNTM.RunPath.spaceUsedByTape, hLR i, Int.card_Icc]
              have := hLR_zero i; omega
        _ ≤ S_eff := space_le_of_runsInSpace hrun_eff t
    · intro i
      dsimp only [Cfg.workOutputSnap]
      have h1 := Finset.mem_Icc.mp (hLR i ▸
        MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨t, le_rfl, rfl⟩)
      have h0 := hLR_zero i; exact ⟨by omega, by omega⟩
    · intro i z hz
      dsimp only [Cfg.workOutputSnap] at hz ⊢
      have h0 := hLR_zero i
      have hnot :
          z ∉ (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) t).visitedByTapeHead i := by
        rw [hLR i, Finset.mem_Icc]; omega
      exact (workTapes_runFrom_eq_of_notMem_visitedByTapeHead hnot).trans rfl

end Turing.MultiTapeTM
