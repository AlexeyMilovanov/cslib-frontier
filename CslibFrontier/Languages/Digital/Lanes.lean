/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Bit-sliced simulation of a netlist

To check a netlist (`Cslib.Digital.Netlist`) on many inputs at once, its signals are simulated in
`L` **lanes**: a lane is one run, and the values of one signal in all lanes are the `L` bits of one
natural number, so that a gate is one Boolean operation on natural numbers for all lanes
(`Cslib.Digital.Netlist.opLanes`). The values of all signals are packed into one number, bit
`L j + ℓ` being the value of signal `j` in lane `ℓ`: the inputs and the state of the lanes give the
first numbers (`Cslib.Digital.Netlist.signalLanes`), each gate adds its own, and the next state
packs the flip-flop inputs (`Cslib.Digital.Netlist.stepLanes`). The kernel computes these
operations directly, so `decide +kernel` simulates a netlist of thousands of gates in hundreds of
lanes in seconds.

**Soundness.** Lane `ℓ` of the simulation is the netlist's own semantics on the inputs and state
of lane `ℓ` (`Cslib.Digital.Netlist.laneBits`): for the signals
(`Cslib.Digital.Netlist.testBit_signalLanes`), the step
(`Cslib.Digital.Netlist.laneBits_stepLanes`) and any number of steps
(`Cslib.Digital.Netlist.laneBits_iterate_stepLanes`).

## Main definitions

* `Cslib.Digital.Netlist.lanesAt`, `Cslib.Digital.Netlist.opLanes`,
  `Cslib.Digital.Netlist.evalLanes`, `Cslib.Digital.Netlist.signalLanes`,
  `Cslib.Digital.Netlist.packLanes`, `Cslib.Digital.Netlist.stepLanes`,
  `Cslib.Digital.Netlist.laneBits`.

## Main results

* `Cslib.Digital.Netlist.testBit_signalLanes`, `Cslib.Digital.Netlist.laneBits_stepLanes`,
  `Cslib.Digital.Netlist.laneBits_iterate_stepLanes`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

open Cslib.Circuits (evalCode evalCodeStep)

/-- The `L` lanes of entry `a` of a packed number `V`: bits `L a` to `L a + L - 1`. -/
def lanesAt (L V a : ℕ) : ℕ := (V >>> (L * a)) % 2 ^ L

/-- A literal of row `r` of a lookup table: the operand `y k` where bit `k` of `r` is set, its
complement in the `L` lanes otherwise. -/
def litLanes (L r k : ℕ) (y : ℕ → ℕ) : ℕ := if r.testBit k then y k else (2 ^ L - 1) ^^^ y k

/-- A gate in `L` lanes, from the lanes `y k` of its operands. A lookup table is the union of its
rows whose output bit is set, a row being the conjunction of its four literals. -/
def opLanes (L : ℕ) : Op → (ℕ → ℕ) → ℕ
  | .not, y => (2 ^ L - 1) ^^^ y 0
  | .and, y => y 0 &&& y 1
  | .or, y => y 0 ||| y 1
  | .xor, y => y 0 ^^^ y 1
  | .xnor, y => (2 ^ L - 1) ^^^ (y 0 ^^^ y 1)
  | .lut4 init, y => (List.range 16).foldl (fun acc r => if init.getLsbD r then
      acc ||| (litLanes L r 0 y &&& litLanes L r 1 y &&& litLanes L r 2 y &&& litLanes L r 3 y)
      else acc) 0

/-- The lanes of the operand `k` of a gate with operands `args`, in the packed values `V`; a
missing operand reads `0`. -/
def argLanes (L V : ℕ) (args : List ℕ) (k : ℕ) : ℕ :=
  match args[k]? with
  | some a => lanesAt L V a
  | none => 0

/-- The gates `gs`, the first of which is signal `n`, added to the packed values `V`. -/
def evalLanes (L : ℕ) : ℕ → ℕ → List (Op × List ℕ) → ℕ
  | _, V, [] => V
  | n, V, (op, args) :: gs =>
    evalLanes L (n + 1) (V ||| (opLanes L op (argLanes L V args) % 2 ^ L) <<< (L * n)) gs

variable (N : Netlist)

/-- **The signals in `L` lanes**, from the packed inputs `U` and the packed state `X`. -/
def signalLanes (L U X : ℕ) : ℕ :=
  evalLanes L (N.inputs + N.regs)
    (U % 2 ^ (L * N.inputs) ||| (X % 2 ^ (L * N.regs)) <<< (L * N.inputs)) N.gates

/-- Words of `L` lanes, packed in their order (each cut to `L` bits). -/
def packWords (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => w % 2 ^ L ||| packWords L ws <<< L

/-- The word whose lane `ℓ < L` is `g ℓ`. -/
def laneWord (L : ℕ) (g : ℕ → Bool) : ℕ :=
  (List.range L).foldl (fun acc ℓ => acc ||| (g ℓ).toNat <<< ℓ) 0

/-- The lanes of the signals `sigs`, packed in their order. -/
def packLanes (L V : ℕ) (sigs : List ℕ) : ℕ := packWords L (sigs.map (lanesAt L V))

/-- **One step in `L` lanes**: the packed next state. -/
def stepLanes (L U X : ℕ) : ℕ := packLanes L (N.signalLanes L U X) N.next

/-- Lane `ℓ` of a packed number, as the bits of `n` entries. -/
def laneBits {n : ℕ} (L V ℓ : ℕ) : BitString n := fun i => V.testBit (L * i + ℓ)

/-- Bit `ℓ < L` of entry `j` sits below entry `n` exactly when `j < n`. -/
private theorem lane_lt_iff {L ℓ j n : ℕ} (hℓ : ℓ < L) : L * j + ℓ < L * n ↔ j < n := by
  constructor
  · intro h
    by_contra hj
    have := Nat.mul_le_mul_left L (not_lt.1 hj)
    omega
  · intro h
    have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

/-- A bit of `V ||| w <<< a` with `V < 2 ^ a`. -/
private theorem testBit_or_shiftLeft {V w a : ℕ} (hV : V < 2 ^ a) (i : ℕ) :
    (V ||| w <<< a).testBit i = if i < a then V.testBit i else w.testBit (i - a) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp [show ¬ i ≥ a by omega]
  · have : V.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this, show i ≥ a by omega]

/-- Bit `ℓ < L` of the lanes of entry `a`. -/
theorem testBit_lanesAt {L V a ℓ : ℕ} (hℓ : ℓ < L) :
    (lanesAt L V a).testBit ℓ = V.testBit (L * a + ℓ) := by
  simp [lanesAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hℓ]

/-- Whether row `r` of a lookup table is selected by the operand values `b`. -/
private def rowMatch (r : ℕ) (b : Fin 4 → Bool) : Bool :=
  (r.testBit 0 == b 0) && (r.testBit 1 == b 1) && (r.testBit 2 == b 2) && (r.testBit 3 == b 3)

/-- Exactly row `lutIndex b` is selected. -/
private theorem rowMatch_eq : ∀ r < 16, ∀ b : Fin 4 → Bool, rowMatch r b = (r == lutIndex b) := by
  decide

/-- A row of a lookup table is below `16`. -/
private theorem lutIndex_lt (b : Fin 4 → Bool) : lutIndex b < 16 := by
  unfold lutIndex
  cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide

/-- A union over a list in which only the entry `r₀` is selected. -/
private theorem any_and_eq {g m : ℕ → Bool} {l : List ℕ} {r₀ : ℕ} (hr₀ : r₀ ∈ l)
    (hm : ∀ r ∈ l, m r = (r == r₀)) : l.any (fun r => g r && m r) = g r₀ := by
  cases h : g r₀
  · simp only [List.any_eq_false, Bool.and_eq_true, not_and]
    intro r hr hg hmr
    rw [hm r hr, beq_iff_eq] at hmr
    subst hmr
    simp_all
  · exact List.any_eq_true.2 ⟨r₀, hr₀, by simp [h, hm r₀ hr₀]⟩

/-- Lane `ℓ < L` of the union of the rows of a lookup table. -/
private theorem testBit_foldl_rows {L ℓ : ℕ} (hℓ : ℓ < L) (init : BitVec 16) (y : ℕ → ℕ) :
    ∀ (rs : List ℕ) (acc : ℕ), (rs.foldl (fun acc r => if init.getLsbD r then
      acc ||| (litLanes L r 0 y &&& litLanes L r 1 y &&& litLanes L r 2 y &&& litLanes L r 3 y)
      else acc) acc).testBit ℓ = (acc.testBit ℓ || rs.any fun r =>
        init.getLsbD r && rowMatch r fun k => (y k).testBit ℓ)
  | [], acc => by simp
  | r :: rs, acc => by
    have hm : (2 ^ L - 1).testBit ℓ = true := by simp [Nat.testBit_two_pow_sub_one, hℓ]
    rw [List.foldl_cons, testBit_foldl_rows hℓ init y rs, List.any_cons]
    split_ifs with h
    · have hl : ∀ k, (litLanes L r k y).testBit ℓ = (r.testBit k == (y k).testBit ℓ) := by
        intro k
        unfold litLanes
        cases r.testBit k <;> simp [Nat.testBit_xor, hm]
      simp only [Nat.testBit_or, Nat.testBit_and, hl, rowMatch, h, Bool.true_and, Bool.or_assoc]
      rfl
    · simp [h]

/-- Lane `ℓ < L` of a gate is the gate on lane `ℓ` of its operands. -/
theorem testBit_opLanes {L ℓ : ℕ} (hℓ : ℓ < L) (op : Op) (y : ℕ → ℕ) :
    (opLanes L op y).testBit ℓ = interpretation op fun k => (y k).testBit ℓ := by
  have hm : (2 ^ L - 1).testBit ℓ = true := by simp [Nat.testBit_two_pow_sub_one, hℓ]
  cases op with
  | not => simp [opLanes, interpretation, Nat.testBit_xor, hm]
  | and => simp [opLanes, interpretation, Nat.testBit_and]
  | or => simp [opLanes, interpretation, Nat.testBit_or]
  | xor => simp [opLanes, interpretation, Nat.testBit_xor]
  | xnor => simp [opLanes, interpretation, Nat.testBit_xor, hm]
  | lut4 init =>
    simp only [opLanes, interpretation, testBit_foldl_rows hℓ, Nat.zero_testBit, Bool.false_or]
    exact any_and_eq (List.mem_range.2 (lutIndex_lt _))
      fun r hr => rowMatch_eq r (List.mem_range.1 hr) _

/-- The invariant of the lanes after `n` signals: lane `ℓ` holds the values `E ℓ`. -/
private def LaneInv (L n V : ℕ) (E : ℕ → List Bool) : Prop :=
  V < 2 ^ (L * n) ∧ ∀ ℓ < L, (E ℓ).length = n ∧ ∀ j, V.testBit (L * j + ℓ) = (E ℓ).getD j false

/-- The lanes of one gate, added as signal `n`, extend the invariant by the gate's value. -/
private theorem laneInv_step {L n V : ℕ} {E : ℕ → List Bool} (h : LaneInv L n V E) (op : Op)
    (args : List ℕ) :
    LaneInv L (n + 1) (V ||| (opLanes L op (argLanes L V args) % 2 ^ L) <<< (L * n))
      fun ℓ => evalCodeStep interpretation false (E ℓ, (op, args)) := by
  obtain ⟨hV, hE⟩ := h
  set W := opLanes L op (argLanes L V args) % 2 ^ L
  have hW : W < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
  have hpow : 2 ^ (L * (n + 1)) = 2 ^ L * 2 ^ (L * n) := by
    rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
  refine ⟨Nat.or_lt_two_pow (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left L (Nat.le_succ n)))) ?_, fun ℓ hℓ => ⟨?_, fun j => ?_⟩⟩
  · rw [Nat.shiftLeft_eq, hpow]
    exact Nat.mul_lt_mul_of_pos_right hW (Nat.two_pow_pos _)
  · simp [evalCodeStep, (hE ℓ hℓ).1]
  simp only [evalCodeStep]
  rw [testBit_or_shiftLeft hV, List.getD_append_singleton, (hE ℓ hℓ).1]
  simp only [lane_lt_iff hℓ]
  rcases lt_trichotomy j n with hj | rfl | hj
  · simp [hj, (hE ℓ hℓ).2 j]
  · simp only [lt_irrefl, ↓reduceIte, Nat.add_sub_cancel_left, W, Nat.testBit_mod_two_pow, hℓ,
      decide_true, Bool.true_and, testBit_opLanes hℓ]
    congr 1
    funext k
    unfold argLanes
    rcases args[k.val]? with _ | w
    · simp
    · simp [testBit_lanesAt hℓ, (hE ℓ hℓ).2 w]
  · have hge : L ≤ L * j + ℓ - L * n := by
      have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at this
      omega
    simp [show ¬ j < n by omega, show j ≠ n by omega,
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) hge))]

/-- The lanes of the gates follow the evaluation of each lane. -/
private theorem evalLanes_inv {L : ℕ} :
    ∀ (gs : List (Op × List ℕ)) (n V : ℕ) (E : ℕ → List Bool), LaneInv L n V E →
      LaneInv L (n + gs.length) (evalLanes L n V gs)
        fun ℓ => evalCode interpretation false (E ℓ) gs
  | [], _, _, _, h => h
  | (op, args) :: gs, n, V, E, h => by
    have := evalLanes_inv gs (n + 1) _ _ (laneInv_step h op args)
    rw [show n + ((op, args) :: gs).length = n + 1 + gs.length by simp; omega]
    exact this

variable {N}

/-- **The signals in lanes**: bit `L j + ℓ` of `signalLanes` is the value of signal `j` in the
netlist run on the inputs and state of lane `ℓ`. -/
theorem testBit_signalLanes {L ℓ : ℕ} (hℓ : ℓ < L) (U X j : ℕ) :
    (N.signalLanes L U X).testBit (L * j + ℓ) =
      (N.signals (laneBits L U ℓ) (laneBits L X ℓ)).getD j false := by
  have hU : U % 2 ^ (L * N.inputs) < 2 ^ (L * N.inputs) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h0 : LaneInv L (N.inputs + N.regs)
      (U % 2 ^ (L * N.inputs) ||| (X % 2 ^ (L * N.regs)) <<< (L * N.inputs))
      fun ℓ => List.ofFn (laneBits (n := N.inputs) L U ℓ) ++
        List.ofFn (laneBits (n := N.regs) L X ℓ) := by
    refine ⟨Nat.or_lt_two_pow ?_ ?_, fun ℓ hℓ => ⟨by simp, fun j => ?_⟩⟩
    · exact lt_of_lt_of_le hU (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_add]; omega))
    · rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_comm, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    rw [testBit_or_shiftLeft hU, List.getD_ofFn_append]
    by_cases hj : j < N.inputs
    · simp [(lane_lt_iff hℓ).2 hj, hj, laneBits, Nat.testBit_mod_two_pow]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
      have hk : L * (N.inputs + k) + ℓ - L * N.inputs = L * k + ℓ := by rw [Nat.mul_add]; omega
      simp [(lane_lt_iff hℓ).not.2 hj, hj, hk, laneBits, Nat.testBit_mod_two_pow, lane_lt_iff hℓ]
  exact ((evalLanes_inv N.gates _ _ _ h0).2 ℓ hℓ).2 j

/-- A bit of packed words: entry `i` of `packWords L ws` is the word `ws[i]`. -/
theorem testBit_packWords {L ℓ : ℕ} (hℓ : ℓ < L) :
    ∀ (ws : List ℕ) (i : ℕ), (packWords L ws).testBit (L * i + ℓ) =
      if i < ws.length then (ws.getD i 0).testBit ℓ else false
  | [], i => by simp [packWords]
  | w :: ws, i => by
    have hlt : w % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
    have hc : L * i + ℓ < L ↔ i < 1 := by simpa using lane_lt_iff (n := 1) (j := i) hℓ
    rw [packWords, testBit_or_shiftLeft hlt]
    simp only [hc]
    rcases i with _ | k
    · simp [Nat.testBit_mod_two_pow, hℓ]
    · have hk : L * (k + 1) + ℓ - L = L * k + ℓ := by rw [Nat.mul_succ]; omega
      simp only [show ¬ k + 1 < 1 by omega, ↓reduceIte, hk, List.length_cons,
        List.getD_cons_succ, Nat.add_lt_add_iff_right]
      exact testBit_packWords hℓ ws k

/-- A bit of a lane word. -/
theorem testBit_laneWord (L : ℕ) (g : ℕ → Bool) (ℓ : ℕ) :
    (laneWord L g).testBit ℓ = (decide (ℓ < L) && g ℓ) := by
  induction L with
  | zero => simp [laneWord]
  | succ L ih =>
    rw [laneWord, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.testBit_or, ← laneWord, ih, Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy ℓ L with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, show ¬ ℓ ≥ L by omega]
    · cases g ℓ <;> simp
    · simp [show ¬ ℓ < L by omega, show ¬ ℓ < L + 1 by omega,
        Nat.testBit_eq_false_of_lt (show (g L).toNat < 2 ^ (ℓ - L) from
          lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega)))]

/-- Entry `i < n` of the packed words `laneWord L (g k)`, `k < n`, in lane `ℓ < L`. -/
theorem testBit_packWords_ofFn {L ℓ n : ℕ} (hℓ : ℓ < L) (g : Fin n → ℕ → Bool) {i : ℕ}
    (hi : i < n) :
    (packWords L (List.ofFn fun k => laneWord L (g k))).testBit (L * i + ℓ) = g ⟨i, hi⟩ ℓ := by
  rw [testBit_packWords hℓ, List.length_ofFn]
  simp [hi, testBit_laneWord, hℓ]

/-- Lane `ℓ` of the packed words `laneWord L (fun ℓ => f ℓ i)`, `i < n`, is `f ℓ`. -/
theorem laneBits_packWords {L ℓ n : ℕ} (hℓ : ℓ < L) (f : ℕ → BitString n) :
    laneBits L (packWords L (List.ofFn fun i => laneWord L fun ℓ => f ℓ i)) ℓ = f ℓ := by
  funext i
  exact testBit_packWords_ofFn hℓ (fun i ℓ => f ℓ i) i.isLt

/-- A bit of packed lanes: entry `i` of `packLanes L V sigs` is the lanes of signal `sigs[i]`. -/
theorem testBit_packLanes {L ℓ : ℕ} (hℓ : ℓ < L) (V : ℕ) (sigs : List ℕ) (i : ℕ) :
    (packLanes L V sigs).testBit (L * i + ℓ) =
      if i < sigs.length then V.testBit (L * sigs.getD i 0 + ℓ) else false := by
  rw [packLanes, testBit_packWords hℓ, List.length_map]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, testBit_lanesAt hℓ,
      List.getD_eq_getElem _ _ h]
  · rfl

/-- **One step in lanes**: lane `ℓ` of `stepLanes` is the netlist's step on lane `ℓ`. -/
theorem laneBits_stepLanes {L ℓ : ℕ} (hℓ : ℓ < L) (U X : ℕ) :
    laneBits (n := N.regs) L (N.stepLanes L U X) ℓ =
      N.step (laneBits L U ℓ) (laneBits L X ℓ) := by
  funext r
  simp [laneBits, stepLanes, testBit_packLanes hℓ, r.isLt, testBit_signalLanes hℓ, step]

/-- **Steps in lanes**: lane `ℓ` of `t` steps of `stepLanes` is `t` steps of the netlist on lane
`ℓ`, with the inputs of lane `ℓ` held. -/
theorem laneBits_iterate_stepLanes {L ℓ : ℕ} (hℓ : ℓ < L) (U X t : ℕ) :
    laneBits (n := N.regs) L ((N.stepLanes L U)^[t] X) ℓ =
      (N.step (laneBits L U ℓ))^[t] (laneBits L X ℓ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', laneBits_stepLanes hℓ, ih]

/-! Clients: any netlist run in lanes packed lane by lane, and a toggle register in four lanes. -/

/-- Lane `ℓ` of `t` steps in lanes, from inputs and states packed lane by lane
(`laneWord`, `packWords`), is `t` steps of the netlist on lane `ℓ`'s inputs and state. -/
private example {L ℓ : ℕ} (hℓ : ℓ < L) (u : ℕ → BitString N.inputs)
    (x : ℕ → BitString N.regs) (t : ℕ) :
    laneBits (n := N.regs) L ((N.stepLanes L
        (packWords L (List.ofFn fun i => laneWord L fun ℓ => u ℓ i)))^[t]
        (packWords L (List.ofFn fun i => laneWord L fun ℓ => x ℓ i))) ℓ =
      (N.step (u ℓ))^[t] (x ℓ) := by
  rw [laneBits_iterate_stepLanes hℓ, laneBits_packWords hℓ, laneBits_packWords hℓ]

/-- A toggle register: one enable input (signal `0`), one flip-flop (signal `1`) and the gate
`XOR` of the two (signal `2`) as its input `D`. In four lanes, with the enables `0101` and the
states `0011` (lane `0` first), one step gives the states `0110`; the kernel computes it. -/
private example : (Netlist.mk 1 [2] [(.xor, [0, 1])]).stepLanes 4 0b1010 0b1100 = 0b0110 := by
  decide +kernel

end Cslib.Digital.Netlist
