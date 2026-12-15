/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Lanes
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import Mathlib.Data.List.GetD

/-!
# Truth tables of netlist signals over a few stable signals

In one clock cycle the value of a signal of a netlist (`Cslib.Digital.Netlist`) is a Boolean
function of the stable signals (inputs and flip-flop outputs). When all but `n` of them are fixed,
it is a function of `n` bits, and its **truth table** is a word of `2 ^ n` bits, bit `a` being the
value for the assignment in which stable signal `S[p]` has bit `p` of `a`. These tables are
computed bit-parallel, in `2 ^ n` lanes (`Cslib.Digital.Netlist.opLanes`), on a **cone** only: a
list of gates closed under operands down to the stable signals
(`Cslib.Digital.Netlist.coneClosed`), so that the cost is that of the cone, not of the netlist.

* `Cslib.Digital.Netlist.varWord n p`: the table of the `p`-th variable, bit `a` being bit `p` of
  `a` (`Cslib.Digital.Netlist.testBit_varWord`), built by doubling, one shift per level.
* `Cslib.Digital.Netlist.stableWord`: the table of a stable signal: a variable if it is in `S`, a
  constant given by the valuation `c` otherwise.
* `Cslib.Digital.Netlist.coneEval`: the tables of the gates of a cone, from the tables of the
  stable signals.

**Soundness** (`Cslib.Digital.Netlist.testBit_truthTable`): for a well-formed netlist and a closed
cone, bit `a < 2 ^ n` of the table of a signal of the cone (or a stable signal) is its value in
the cycle whose stable signals are given by `a` on `S` and by `c` elsewhere. So two signals whose
tables are equal have the same function of the variables, which the kernel checks by comparing two
natural numbers. The construction is generic in the netlist, the variables and the
valuation.

## Main definitions

* `Cslib.Digital.Netlist.varWord`, `Cslib.Digital.Netlist.stableWord`,
  `Cslib.Digital.Netlist.coneEval`, `Cslib.Digital.Netlist.coneClosed`,
  `Cslib.Digital.Netlist.truthTable`, `Cslib.Digital.Netlist.stableAssign`.

## Main results

* `Cslib.Digital.Netlist.testBit_varWord`, `Cslib.Digital.Netlist.testBit_truthTable`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-- **The table of variable `p` over `n` variables**: bit `a` is bit `p` of `a`, for `a < 2 ^ n`.
Built by doubling: a table over `n + 1` variables is the table over `n` variables twice (for
`p < n`), or `2 ^ n` zeros followed by `2 ^ n` ones (for `p = n`). -/
def varWord : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, p => if p < n then varWord n p ||| (varWord n p <<< 2 ^ n)
      else if p = n then (2 ^ 2 ^ n - 1) <<< 2 ^ n else 0

/-- `varWord n p` has at most `2 ^ n` bits. -/
theorem varWord_lt (n p : ℕ) : varWord n p < 2 ^ 2 ^ n := by
  induction n with
  | zero => simp [varWord]
  | succ n ih =>
    have h2 : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by
      rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']
    have hsh (v : ℕ) (hv : v < 2 ^ 2 ^ n) : v <<< 2 ^ n < 2 ^ 2 ^ (n + 1) := by
      rw [Nat.shiftLeft_eq, h2]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    unfold varWord
    split_ifs
    · exact Nat.or_lt_two_pow (ih.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))) (hsh _ ih)
    · exact hsh _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
    · exact Nat.two_pow_pos _

/-- **The bits of `varWord`**: bit `a` of the table of variable `p` is bit `p` of `a`, for
`a < 2 ^ n`, and `false` beyond. -/
theorem testBit_varWord (n p a : ℕ) :
    (varWord n p).testBit a = (decide (a < 2 ^ n) && a.testBit p) := by
  induction n generalizing a with
  | zero =>
    rcases a with _ | a
    · simp [varWord]
    · simp [varWord]
  | succ n ih =>
    unfold varWord
    split_ifs with hp hpn
    · rw [Nat.testBit_or_shiftLeft (varWord_lt n p), ih, ih]
      split_ifs with ha
      · simp [ha, show a < 2 ^ (n + 1) by rw [Nat.pow_succ]; omega]
      · have hsub : (a - 2 ^ n).testBit p = a.testBit p := by
          have hge : 2 ^ n ≤ a := by omega
          conv_rhs => rw [show a = 2 ^ n + (a - 2 ^ n) by omega]
          rw [Nat.testBit_two_pow_add_gt hp]
        simp only [hsub]
        by_cases h2 : a < 2 ^ (n + 1)
        · simp [h2, show a - 2 ^ n < 2 ^ n by rw [Nat.pow_succ] at h2; omega]
        · simp [h2, show ¬ a - 2 ^ n < 2 ^ n by rw [Nat.pow_succ] at h2; omega]
    · subst hpn
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases ha : a < 2 ^ p
      · have : a.testBit p = false := Nat.testBit_lt_two_pow ha
        simp [this, show ¬ a ≥ 2 ^ p by omega]
      · have hge : 2 ^ p ≤ a := by omega
        by_cases h2 : a < 2 ^ (p + 1)
        · have : a.testBit p = true := by
            rw [show a = 2 ^ p + (a - 2 ^ p) by omega, Nat.testBit_two_pow_add_eq,
              Nat.testBit_lt_two_pow (show a - 2 ^ p < 2 ^ p by rw [Nat.pow_succ] at h2; omega)]
            rfl
          simp [h2, this, hge, show a - 2 ^ p < 2 ^ p by rw [Nat.pow_succ] at h2; omega]
        · simp [h2, show ¬ a - 2 ^ p < 2 ^ p by rw [Nat.pow_succ] at h2; omega]
    · have : a.testBit p = false ∨ ¬ a < 2 ^ (n + 1) := by
        by_cases h2 : a < 2 ^ (n + 1)
        · exact .inl (Nat.testBit_lt_two_pow (lt_of_lt_of_le h2
            (Nat.pow_le_pow_right (by omega) (by omega))))
        · exact .inr h2
      rcases this with h | h <;> simp [h]

/-- The value of stable signal `k` under assignment `a` of the variables `S` and the valuation
`c` of the other stable signals. -/
def stableAssign (S : List ℕ) (c : ℕ → Bool) (a k : ℕ) : Bool :=
  match S.idxOf? k with
  | some p => a.testBit p
  | none => c k

/-- **The table of stable signal `k`**: the table of its variable if `k ∈ S`, a constant table
otherwise. -/
def stableWord (n : ℕ) (S : List ℕ) (c : ℕ → Bool) (k : ℕ) : ℕ :=
  match S.idxOf? k with
  | some p => varWord n p
  | none => if c k then 2 ^ 2 ^ n - 1 else 0

/-- The bits of a stable signal's table. -/
theorem testBit_stableWord {n : ℕ} (S : List ℕ) (c : ℕ → Bool) (k : ℕ) {a : ℕ} (ha : a < 2 ^ n) :
    (stableWord n S c k).testBit a = stableAssign S c a k := by
  unfold stableWord stableAssign
  rcases S.idxOf? k with _ | p
  · split_ifs <;> simp [Nat.testBit_two_pow_sub_one, *]
  · simp [testBit_varWord, ha]

variable (N : Netlist)

/-- The lanes of operand `k` of a gate: a stable operand reads `sw`, an operand gate reads the
tables computed so far `acc`, a missing operand reads `0`. -/
def operandWord (sw : ℕ → ℕ) (acc : List (ℕ × ℕ)) (args : List ℕ) (k : ℕ) : ℕ :=
  match args[k]? with
  | some a => if a < N.inputs + N.regs then sw a else (acc.lookup a).getD 0
  | none => 0

/-- **The tables of the gates of a cone**, in `L` lanes, from the tables `sw` of the stable signals:
each gate of the list, in order, is added with its table to `acc`. -/
def coneEval (L : ℕ) (sw : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | j :: cone, acc =>
    let g := N.gates.getD (j - (N.inputs + N.regs)) (.not, [])
    coneEval L sw cone ((j, opLanes L g.1 (N.operandWord sw acc g.2) % 2 ^ L) :: acc)

/-- **Closure of a cone**: every gate of the list is a gate of the netlist, and every operand of it
is a stable signal or a gate earlier in the list (`seen`, then the gates before it). -/
def coneClosed : List ℕ → List ℕ → Bool
  | _, [] => true
  | seen, j :: cone =>
    (decide (N.inputs + N.regs ≤ j) && decide (j < N.signalCount) &&
      (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).2.all fun a =>
        decide (a < N.inputs + N.regs) || seen.contains a) && coneClosed (j :: seen) cone

/-- **The truth table of signal `j`** over the variables `S`, with the valuation `c`, from the
cone `cone`: the table of a stable signal, or the one `coneEval` computed. -/
def truthTable (S : List ℕ) (c : ℕ → Bool) (cone : List ℕ) (j : ℕ) : ℕ :=
  if j < N.inputs + N.regs then stableWord S.length S c j
  else ((N.coneEval (2 ^ S.length) (stableWord S.length S c) cone []).lookup j).getD 0


variable {N}

/-- A gate's value is its operation on its operands' values, in a well-formed netlist. -/
private theorem getD_signals_gate (hN : N.WellFormed = true) (u : BitString N.inputs)
    (x : BitString N.regs) {i : ℕ} (hi : i < N.gates.length) :
    (N.signals u x).getD (N.inputs + N.regs + i) false =
      interpretation N.gates[i].1 fun k =>
        N.gates[i].2[k.val]?.elim false ((N.signals u x).getD · false) := by
  have hcode : Cslib.Circuits.Program.IsCodeFrom signature
      (List.ofFn u ++ List.ofFn x).length 0 N.gates := by
    have := hN
    simp only [WellFormed, Bool.and_eq_true] at this
    simpa using (Cslib.Circuits.codeCheck_eq_true_iff).1 this.1
  have := Cslib.Circuits.getD_evalCode interpretation false (List.ofFn u ++ List.ofFn x) hcode
    (j := i) (List.getElem?_eq_getElem hi)
  simpa [signals] using this

/-- A stable signal's value is the input or the state bit. -/
private theorem getD_signals_stable (u : BitString N.inputs) (x : BitString N.regs) {k : ℕ}
    (hk : k < N.inputs + N.regs) :
    (N.signals u x).getD k false = (List.ofFn u ++ List.ofFn x).getD k false :=
  Cslib.Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hk)

/-- The inputs of lane `ℓ`: bit `ℓ` of each stable signal's word. -/
private def laneInputs (sw : ℕ → ℕ) (ℓ : ℕ) : BitString N.inputs := fun i => (sw i).testBit ℓ

/-- The state of lane `ℓ`: bit `ℓ` of each flip-flop output's word. -/
private def laneState (sw : ℕ → ℕ) (ℓ : ℕ) : BitString N.regs :=
  fun r => (sw (N.inputs + r)).testBit ℓ

private theorem getD_signals_lane_stable (sw : ℕ → ℕ) (ℓ : ℕ) {k : ℕ}
    (hk : k < N.inputs + N.regs) :
    (N.signals (N.laneInputs sw ℓ) (N.laneState sw ℓ)).getD k false = (sw k).testBit ℓ := by
  rw [getD_signals_stable _ _ hk, List.getD_ofFn_append]
  split_ifs with h1 h2
  · rfl
  · simp [laneState, Nat.add_sub_cancel' (not_lt.1 h1)]
  · omega

/-- The invariant of `coneEval`: each signal of `seen` has a word in `acc`, whose lanes are its
values. -/
private def ConeInv (L : ℕ) (sw : ℕ → ℕ) (seen : List ℕ) (acc : List (ℕ × ℕ)) : Prop :=
  ∀ s ∈ seen, ∃ w, acc.lookup s = some w ∧ ∀ ℓ < L,
    w.testBit ℓ = (N.signals (N.laneInputs sw ℓ) (N.laneState sw ℓ)).getD s false

/-- One gate of a closed cone keeps the invariant. -/
private theorem coneInv_cons (hN : N.WellFormed = true) {L : ℕ} {sw : ℕ → ℕ} {seen : List ℕ}
    {acc : List (ℕ × ℕ)} (h : ConeInv (N := N) L sw seen acc) {j : ℕ}
    (hj : N.inputs + N.regs ≤ j) (hjn : j < N.signalCount)
    (hops : ((N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).2.all fun a =>
      decide (a < N.inputs + N.regs) || seen.contains a) = true) :
    ConeInv (N := N) L sw (j :: seen) ((j, opLanes L
      (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).1
      (N.operandWord sw acc (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).2) % 2 ^ L) ::
        acc) := by
  have hi : j - (N.inputs + N.regs) < N.gates.length := by
    simp only [signalCount] at hjn; omega
  have hg : N.gates.getD (j - (N.inputs + N.regs)) (.not, []) = N.gates[j - (N.inputs + N.regs)] :=
    List.getD_eq_getElem _ _ hi
  intro s hs
  by_cases hsj : s = j
  · subst hsj
    refine ⟨_, by simp only [List.lookup, BEq.rfl]; rfl, fun ℓ hℓ => ?_⟩
    have hval := getD_signals_gate hN (N.laneInputs sw ℓ) (N.laneState sw ℓ) hi
    rw [Nat.add_sub_cancel' hj] at hval
    rw [Nat.testBit_mod_two_pow, decide_eq_true hℓ, Bool.true_and, testBit_opLanes hℓ, hval, hg]
    congr 1
    funext k
    simp only [operandWord, hg] at hops ⊢
    rcases ha : N.gates[s - (N.inputs + N.regs)].2[k.val]? with _ | a
    · simp
    · have hmem := List.all_eq_true.1 hops a (List.mem_of_getElem? ha)
      simp only [Option.elim]
      split_ifs with hab
      · exact (getD_signals_lane_stable sw ℓ hab).symm
      · simp only [hab, decide_false, Bool.false_or, List.contains_iff_mem] at hmem
        obtain ⟨w, hw, hwb⟩ := h a hmem
        rw [hw, Option.getD_some, hwb ℓ hℓ]
  · obtain ⟨w, hw, hwb⟩ := h s ((List.mem_cons.1 hs).resolve_left hsj)
    have hb : (s == j) = false := by simpa using hsj
    exact ⟨w, by simp only [List.lookup, hb, hw], hwb⟩

/-- **Soundness of the cone evaluation**: for a well-formed netlist and a cone closed over `seen`,
if `acc` holds the words of `seen`, then after `coneEval` every signal of `seen` and of the cone
has a word whose lanes `ℓ < L` are its values in the cycle of lane `ℓ`. -/
private theorem testBit_coneEval (hN : N.WellFormed = true) {L : ℕ} (sw : ℕ → ℕ) :
    ∀ (cone seen : List ℕ) (acc : List (ℕ × ℕ)), N.coneClosed seen cone = true →
      (∀ s ∈ seen, ∃ w, acc.lookup s = some w ∧ ∀ ℓ < L,
        w.testBit ℓ = (N.signals (N.laneInputs sw ℓ) (N.laneState sw ℓ)).getD s false) →
      ∀ s ∈ seen ++ cone, ∃ w, (N.coneEval L sw cone acc).lookup s = some w ∧ ∀ ℓ < L,
        w.testBit ℓ = (N.signals (N.laneInputs sw ℓ) (N.laneState sw ℓ)).getD s false
  | [], _, _, _, h => by simpa [coneEval] using h
  | j :: cone, seen, acc, hc, h => by
    simp only [coneClosed, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hj, hjn⟩, hops⟩, hrest⟩ := hc
    intro s hs
    refine testBit_coneEval hN sw cone (j :: seen) _ hrest (coneInv_cons hN h hj hjn hops) s ?_
    simp only [List.mem_append, List.mem_cons] at hs ⊢
    tauto

/-- **The truth table of a signal**: for a well-formed netlist and a closed cone, bit `a` of the
table of a stable signal or of a gate of the cone is the signal's value in the cycle whose stable
signals are `stableAssign S c a`. -/
theorem testBit_truthTable (hN : N.WellFormed = true) (S : List ℕ) (c : ℕ → Bool)
    {cone : List ℕ} (hc : N.coneClosed [] cone = true) {j : ℕ}
    (hj : j < N.inputs + N.regs ∨ j ∈ cone) {a : ℕ} (ha : a < 2 ^ S.length) :
    (N.truthTable S c cone j).testBit a = (N.signals (fun i : Fin N.inputs => stableAssign S c a i)
      (fun r : Fin N.regs => stableAssign S c a (N.inputs + r))).getD j false := by
  have hU : N.laneInputs (stableWord S.length S c) a = fun i : Fin N.inputs =>
      stableAssign S c a i := by
    funext i; exact testBit_stableWord S c _ ha
  have hX : N.laneState (stableWord S.length S c) a =
      fun r : Fin N.regs => stableAssign S c a (N.inputs + r) := by
    funext r; exact testBit_stableWord S c _ ha
  rw [← hU, ← hX]
  unfold truthTable
  split_ifs with hs
  · exact (getD_signals_lane_stable _ a hs).symm
  · obtain ⟨w, hw, hwb⟩ := testBit_coneEval hN (L := 2 ^ S.length) (stableWord S.length S c)
      cone [] [] hc (by simp) j (by simpa [hs] using hj)
    rw [hw, Option.getD_some, hwb a ha]

end Cslib.Digital.Netlist
