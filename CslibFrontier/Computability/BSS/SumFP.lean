/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Machine
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Ring

/-!
# Explicit uniform BSS witnesses for `permFamily` and `hcFamily` in `SumFP_BSS`

Constructs explicit uniform `O(n²)` Blum–Shub–Smale register machines (`Cslib.BSS.ryserBSSMachine`
and `Cslib.BSS.hcBSSMachine`) placing the permanent family `permFamily K` and the Hamiltonian-cycle
family `hcFamily K` in Bürgisser's uniform Boolean-sum counting class `SumFP_BSS K` over every
field `K` ([Burgisser2000]).

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.toFieldFuncFamily`: canonical coercion of a
  `PolynomialFamily K` to a `FieldFuncFamily K`.
* `Cslib.BSS.ryserBSSMachine`, `Cslib.BSS.hcBSSMachine`: explicit uniform `O(n²)` BSS witness
  machines for Ryser's permanent formula and the Hamiltonian-cycle polynomial.

## Main results

* `Cslib.BSS.permFamily_mem_SumFP_BSS`: `(permFamily K).toFieldFuncFamily ∈ SumFP_BSS K`.
* `Cslib.BSS.hcFamily_mem_SumFP_BSS`: `(hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K`.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (Boolean-sum counting class `∑·FP_K`)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits.Arithmetic MvPolynomial Finset

universe u

/-- Canonical coercion of a polynomial family `f : PolynomialFamily K` to its pointwise
`FieldFuncFamily K`. -/
@[expose] noncomputable def
    _root_.Cslib.Circuits.Arithmetic.PolynomialFamily.toFieldFuncFamily
    {K : Type u} [CommSemiring K]
    (f : PolynomialFamily K) : FieldFuncFamily K where
  dim := f.vars
  eval n x := MvPolynomial.eval x (f.poly n)


private theorem mem_SumFP_BSS_of_sq_witness {K : Type u} [Field K]
    (poly : ∀ n, MvPolynomial (Fin (n * n)) K) (M : BSSMachine K) (c : ℕ)
    (v : ∀ n, (Fin (n * n) → K) → (Fin (n * n) → Bool) → K)
    (hrun : ∀ n (x : Fin (n * n) → K) (e : Fin (n * n) → Bool),
      M.run (c * (n * n + 1)) (Fin.append x (boolToField e)) = .halted (v n x e))
    (hsum : ∀ n (x : Fin (n * n) → K),
      MvPolynomial.eval x (poly n) = ∑ e : Fin (n * n) → Bool, v n x e) :
    (⟨fun n => n * n, poly⟩ : PolynomialFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id, Polynomial.X, M,
    fun m => c * (m + 1), PolynomiallyBounded.of_forall_le c 1 (fun _ => by simp),
    fun n x => ?_⟩
  refine sumFP_witness_of_eq Polynomial.eval_X ?_
  change Fin (n * n) → K at x
  change ∃ w : (Fin (n * n) → Bool) → K,
    (∀ e, M.run (c * (n * n + 1)) (Fin.append x (boolToField e)) = .halted (w e)) ∧
    MvPolynomial.eval x (poly n) = ∑ e : Fin (n * n) → Bool, w e
  exact ⟨v n x, hrun n x, hsum n x⟩


section UniformSumFPMachines

/-! #### 6.1 Uniform Ryser witness machine (`permFamily K ∈ SumFP_BSS K`) -/

/-- Explicit uniform `BSSMachine K` evaluating the padded Ryser inner witness on input
`(X, e) : Fin (n * n + n * n) → K` in `O(n²)` steps with zero divisions: outputs
`(∏_{n ≤ j < n²} (1 - e j)) * (∏_{j < n} (2 * e j - 1)) * ∏_{i < n} ∑_{j < n} e j * X (i, j)`,
which equals `0` if any padding bit `e_j` (`n ≤ j < n²`) is `1` and the Ryser witness otherwise.
Work registers (`Fin 4`): `0 = acc`, `1 = rowSum`, `2 = term`, `3 = tmp`.
Index registers (`Fin 7`): `0 = N`, `1 = n`, `2 = sq`, `3 = i`, `4 = j`, `5 = ptr`, `6 = rowBase`.
-/
@[expose] def ryserBSSMachine (K : Type u) [Ring K] : BSSMachine K where
  numWork := 4
  numIdx := 7
  prog := [
    -- Phase 1 (0..6): recover `n` and `sq = n * n` from `N = n * n + n * n`.
    .idxAdd 5 2 2,        -- 0: ptr := sq + sq
    .idxBranchEq 5 0 7,   -- 1: if ptr = N goto 7
    .idxAdd 2 2 1,        -- 2: sq := sq + n
    .idxAdd 2 2 1,        -- 3: sq := sq + n
    .idxInc 2,            -- 4: sq := sq + 1
    .idxInc 1,            -- 5: n := n + 1
    .goto 0,              -- 6
    -- Phase 1b (7..16): acc := ∏_{n ≤ j < sq} (1 - tape[sq + j])
    .constLoad 0 1,       -- 7: acc := 1
    .idxCopy 4 1,         -- 8: j := n
    .idxBranchEq 4 2 17,  -- 9: if j = sq goto 17
    .idxAdd 5 2 4,        -- 10: ptr := sq + j
    .load 2 5,            -- 11: term := tape[sq + j]
    .constLoad 3 1,       -- 12: tmp := 1
    .arith .sub 2 3 2,    -- 13: term := 1 - term
    .arith .mul 0 0 2,    -- 14: acc := acc * term
    .idxInc 4,            -- 15: j := j + 1
    .goto 9,              -- 16
    -- Phase 2 (17..27): acc *= ∏_{j < n} (2 * tape[sq + j] - 1)
    .idxZero 4,           -- 17: j := 0
    .idxBranchEq 4 1 28,  -- 18: if j = n goto 28
    .idxAdd 5 2 4,        -- 19: ptr := sq + j
    .load 2 5,            -- 20: term := tape[sq + j]
    .constLoad 3 2,       -- 21: tmp := 2
    .arith .mul 2 3 2,    -- 22: term := 2 * term
    .constLoad 3 1,       -- 23: tmp := 1
    .arith .sub 2 2 3,    -- 24: term := term - 1
    .arith .mul 0 0 2,    -- 25: acc := acc * term
    .idxInc 4,            -- 26: j := j + 1
    .goto 18,             -- 27
    -- Phase 3 (28..46): for i = 0..n-1, acc *= ∑_{j < n} tape[sq + j] * tape[i * n + j]
    .idxZero 3,           -- 28: i := 0
    .idxZero 6,           -- 29: rowBase := 0
    .idxBranchEq 3 1 46,  -- 30: if i = n goto 46
    .constLoad 1 0,       -- 31: rowSum := 0
    .idxZero 4,           -- 32: j := 0
    .idxBranchEq 4 1 42,  -- 33: if j = n goto 42
    .idxAdd 5 2 4,        -- 34: ptr := sq + j
    .load 2 5,            -- 35: term := tape[sq + j]
    .idxAdd 5 6 4,        -- 36: ptr := rowBase + j
    .load 3 5,            -- 37: tmp := tape[rowBase + j]
    .arith .mul 2 2 3,    -- 38: term := term * tmp
    .arith .add 1 1 2,    -- 39: rowSum := rowSum + term
    .idxInc 4,            -- 40: j := j + 1
    .goto 33,             -- 41
    .arith .mul 0 0 1,    -- 42: acc := acc * rowSum
    .idxAdd 6 6 1,        -- 43: rowBase := rowBase + n
    .idxInc 3,            -- 44: i := i + 1
    .goto 30,             -- 45
    .halt 0               -- 46: halt acc
  ]

private theorem BSSMachine.reachIn_idxZero_pair {K : Type u} [Field K] {M : BSSMachine K}
    {pc : ℕ} {r₁ r₂ : Fin M.numIdx} {work : Fin M.numWork → K} {tape : ℕ → K}
    {idx : Fin M.numIdx → ℕ}
    (hp0 : M.prog[pc]? = some (.idxZero r₁)) (hp1 : M.prog[pc + 1]? = some (.idxZero r₂)) :
    M.ReachIn 2 ⟨pc, work, tape, idx⟩
      ⟨pc + 2, work, tape, Function.update (Function.update idx r₁ 0) r₂ 0⟩ :=
  ⟨⟨pc + 1, work, tape, Function.update idx r₁ 0⟩, BSSMachine.step_of_eq hp0 rfl,
    ⟨pc + 2, work, tape, Function.update (Function.update idx r₁ 0) r₂ 0⟩,
    BSSMachine.step_of_eq hp1 rfl, rfl⟩

private theorem BSSMachine.runFrom_one_halted_of_eq {K : Type u} [Field K] {M : BSSMachine K}
    {st : BSSState K M.numWork M.numIdx} {out : Fin M.numWork}
    (hp : M.prog[st.pc]? = some (.halt out)) :
    M.runFrom 1 st = .halted (st.work out) := by
  rw [BSSMachine.runFrom, BSSMachine.step_of_eq_halted hp rfl]

private theorem bss_findN_loop {K : Type u} [Field K] (M : BSSMachine K)
    {r0 r1 r2 r5 : Fin M.numIdx}
    (hdist : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r5 ∧ r1 ≠ r2 ∧ r1 ≠ r5 ∧ r2 ≠ r5 := by decide)
    (hp0 : M.prog[0]? = some (.idxAdd r5 r2 r2))
    (hp1 : M.prog[1]? = some (.idxBranchEq r5 r0 7))
    (hp2 : M.prog[2]? = some (.idxAdd r2 r2 r1))
    (hp3 : M.prog[3]? = some (.idxAdd r2 r2 r1))
    (hp4 : M.prog[4]? = some (.idxInc r2))
    (hp5 : M.prog[5]? = some (.idxInc r1))
    (hp6 : M.prog[6]? = some (.goto 0))
    (n : ℕ) (tape : ℕ → K) (work : Fin M.numWork → K) :
    ∀ k ≤ n, ∀ idx : Fin M.numIdx → ℕ,
      idx r0 = n * n + n * n → idx r1 = k → idx r2 = k * k →
      ∃ idx' : Fin M.numIdx → ℕ,
        idx' r0 = n * n + n * n ∧ idx' r1 = n ∧ idx' r2 = n * n ∧
        M.ReachIn (7 * (n - k) + 2) ⟨0, work, tape, idx⟩ ⟨7, work, tape, idx'⟩ := by
  rcases hdist with ⟨h01, h02, h05, h12, h15, h25⟩
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro idx h0 h1 h2
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    set idx1 := Function.update idx r5 (n * n + n * n)
    have hstep0 : M.step ⟨0, work, tape, idx⟩ = .next ⟨1, work, tape, idx1⟩ :=
      BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, idx1, h2])
    have hstep1 : M.step ⟨1, work, tape, idx1⟩ = .next ⟨7, work, tape, idx1⟩ :=
      BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, idx1, h05, h0])
    exact ⟨idx1, by simp [idx1, h05, h0], by simp [idx1, h15, h1], by simp [idx1, h25, h2],
      ⟨⟨1, work, tape, idx1⟩, hstep0, ⟨7, work, tape, idx1⟩, hstep1, rfl⟩⟩
  | succ r ih =>
    intro idx h0 h1 h2
    have hlt : k < n := by omega
    have hne : k * k + k * k ≠ n * n + n * n := by nlinarith
    set idx1 := Function.update idx r5 (k * k + k * k)
    set idx2 := Function.update idx1 r2 (k * k + k)
    set idx3 := Function.update idx2 r2 (k * k + k + k)
    set idx4 := Function.update idx3 r2 (k * k + k + k + 1)
    set idx5 := Function.update idx4 r1 (k + 1)
    have hstep7 : M.ReachIn 7 ⟨0, work, tape, idx⟩ ⟨0, work, tape, idx5⟩ :=
      ⟨⟨1, work, tape, idx1⟩,
        BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, idx1, h2]),
       ⟨2, work, tape, idx1⟩,
        BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, idx1, h05, h0, hne]),
       ⟨3, work, tape, idx2⟩,
        BSSMachine.step_of_eq hp2 (by simp [BSSInstr.exec, idx2, idx1, h15, h25, h1, h2]),
       ⟨4, work, tape, idx3⟩,
        BSSMachine.step_of_eq hp3 (by simp [BSSInstr.exec, idx3, idx2, idx1, h12, h15, h1]),
       ⟨5, work, tape, idx4⟩,
        BSSMachine.step_of_eq hp4 (by simp [BSSInstr.exec, idx4, idx3]),
       ⟨6, work, tape, idx5⟩,
        BSSMachine.step_of_eq hp5
          (by simp [BSSInstr.exec, idx5, idx4, idx3, idx2, idx1, h12, h15, h1]),
       ⟨0, work, tape, idx5⟩, BSSMachine.step_of_eq hp6 rfl, rfl⟩
    obtain ⟨idx', h0', h1', h2', hrest⟩ := ih (k + 1) (by omega) (by omega) idx5
      (by simp [idx5, idx4, idx3, idx2, idx1, h01, h02, h05, h0])
      (by simp [idx5])
      (by
        simp only [idx5, Function.update_of_ne h12.symm, idx4, Function.update_self]
        ring)
    exact ⟨idx', h0', h1', h2', by
      rw [show 7 * (r + 1) + 2 = 7 + (7 * r + 2) by omega]
      exact hstep7.trans hrest⟩

private theorem ryser_findN {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) (work : Fin 4 → K) :
    ∀ k ≤ n, ∀ idx : Fin 7 → ℕ,
      idx 0 = n * n + n * n → idx 1 = k → idx 2 = k * k →
      ∃ idx' : Fin 7 → ℕ,
        idx' 0 = n * n + n * n ∧ idx' 1 = n ∧ idx' 2 = n * n ∧
        (ryserBSSMachine K).ReachIn (7 * (n - k) + 2)
          ⟨0, work, tape, idx⟩ ⟨7, work, tape, idx'⟩ :=
  bss_findN_loop (ryserBSSMachine K) (r0 := (0 : Fin 7)) (r1 := (1 : Fin 7)) (r2 := (2 : Fin 7))
    (r5 := (5 : Fin 7)) (by dsimp [ryserBSSMachine]; decide) rfl rfl rfl rfl rfl rfl rfl
    n tape work

private theorem ryser_prodLoop {K : Type u} [Field K] (hi pcStart pcExit stepCount : ℕ)
    (tape : ℕ → K) (f : ℕ → K) (Inv : ℕ → (Fin 7 → ℕ) → Prop)
    (hdone : ∀ (w : Fin 4 → K) (idx : Fin 7 → ℕ), Inv hi idx →
      (ryserBSSMachine K).ReachIn 1 ⟨pcStart, w, tape, idx⟩ ⟨pcExit, w, tape, idx⟩)
    (hstep : ∀ k < hi, ∀ (w : Fin 4 → K) (idx : Fin 7 → ℕ), Inv k idx →
      ∃ (w' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        w' 0 = w 0 * f k ∧ Inv (k + 1) idx' ∧
        (ryserBSSMachine K).ReachIn stepCount ⟨pcStart, w, tape, idx⟩ ⟨pcStart, w', tape, idx'⟩) :
    ∀ k ≤ hi, ∀ (w : Fin 4 → K) (idx : Fin 7 → ℕ), Inv k idx →
      ∃ (w' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        w' 0 = w 0 * ∏ j ∈ Finset.Ico k hi, f j ∧ Inv hi idx' ∧
        (ryserBSSMachine K).ReachIn (stepCount * (hi - k) + 1)
          ⟨pcStart, w, tape, idx⟩ ⟨pcExit, w', tape, idx'⟩ := by
  intro k hk
  induction hrem : hi - k generalizing k with
  | zero =>
    intro w idx hInv
    obtain rfl : k = hi := by omega
    exact ⟨w, idx, by simp, hInv, hdone w idx hInv⟩
  | succ r ih =>
    intro w idx hInv
    have hlt : k < hi := by omega
    obtain ⟨w1, idx1, hw1, hInv1, hs⟩ := hstep k hlt w idx hInv
    obtain ⟨w', idx', hw', hInv', hr⟩ := ih (k + 1) (by omega) (by omega) w1 idx1 hInv1
    refine ⟨w', idx', ?_, hInv', ?_⟩
    · rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one,
        Finset.prod_insert (by simp), ← mul_assoc, hw', hw1]
    · rw [show stepCount * (r + 1) + 1 = stepCount + (stepCount * r + 1) by ring]
      exact hs.trans hr

private theorem ryser_signLoop {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K)
    (work : Fin 4 → K) (idx : Fin 7 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) :
    ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
      work' 0 = (∏ j ∈ Finset.Ico n (n * n), (1 - tape (n * n + j))) *
        ∏ j ∈ Finset.range n, (2 * tape (n * n + j) - 1) ∧
      idx' 1 = n ∧ idx' 2 = n * n ∧
      (ryserBSSMachine K).ReachIn (8 * (n * n - n) + 10 * n + 5)
        ⟨7, work, tape, idx⟩ ⟨28, work', tape, idx'⟩ := by
  set w0 : Fin 4 → K := Function.update work 0 1
  set idx0 : Fin 7 → ℕ := Function.update idx 4 n
  have hsetup : (ryserBSSMachine K).ReachIn 2 ⟨7, work, tape, idx⟩ ⟨9, w0, tape, idx0⟩ :=
    ⟨_, BSSMachine.step_of_eq rfl rfl,
      _, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w0, idx0, h1]), rfl⟩
  obtain ⟨w1, idx1, hw10, ⟨h1_1, h1_2, _⟩, hpad⟩ :=
    ryser_prodLoop (n * n) 9 17 8 tape (fun j => 1 - tape (n * n + j))
      (fun k f => f 1 = n ∧ f 2 = n * n ∧ f 4 = k)
      (fun w f ⟨_, h2, h4⟩ =>
        ⟨_, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h2, h4]), rfl⟩)
      (fun k hlt w f ⟨h1, h2, h4⟩ => by
        refine ⟨_, _, ?_, ?_,
          ⟨10, w, tape, f⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h2, h4, show k ≠ n * n by omega]),
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, rfl⟩ <;>
          simp [h1, h2, h4])
      n (by nlinarith) w0 idx0 ⟨by simp [idx0, h1], by simp [idx0, h2], by simp [idx0]⟩
  set idx2 : Fin 7 → ℕ := Function.update idx1 4 0
  have hzero4 : (ryserBSSMachine K).ReachIn 1 ⟨17, w1, tape, idx1⟩ ⟨18, w1, tape, idx2⟩ :=
    ⟨_, BSSMachine.step_of_eq rfl rfl, rfl⟩
  obtain ⟨w2, idx3, hw20, ⟨h3_1, h3_2, _⟩, hsign⟩ :=
    ryser_prodLoop n 18 28 10 tape (fun j => 2 * tape (n * n + j) - 1)
      (fun k f => f 1 = n ∧ f 2 = n * n ∧ f 4 = k)
      (fun w f ⟨h1, _, h4⟩ =>
        ⟨_, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4]), rfl⟩)
      (fun k hlt w f ⟨h1, h2, h4⟩ => by
        refine ⟨_, _, ?_, ?_,
          ⟨19, w, tape, f⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4, show k ≠ n by omega]),
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
          _, BSSMachine.step_of_eq rfl rfl, rfl⟩ <;>
          simp [h1, h2, h4])
      0 (Nat.zero_le n) w1 idx2 ⟨by simp [idx2, h1_1], by simp [idx2, h1_2], by simp [idx2]⟩
  refine ⟨w2, idx3, ?_, h3_1, h3_2, ?_⟩
  · simp only [Nat.Ico_zero_eq_range] at hw20
    rw [hw20, hw10, show w0 0 = 1 from by simp [w0], one_mul]
  · rw [show 8 * (n * n - n) + 10 * n + 5 =
      2 + (8 * (n * n - n) + 1) + 1 + (10 * (n - 0) + 1) by omega]
    exact ((hsetup.trans hpad).trans hzero4).trans hsign

private theorem ryser_innerLoop {K : Type u} [Field K] (n i : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 4 → K) (idx : Fin 7 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 3 = i → idx 4 = k → idx 6 = i * n →
      ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        work' 0 = work 0 ∧
        work' 1 = work 1 + ∑ j ∈ Finset.Ico k n, tape (n * n + j) * tape (i * n + j) ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = i ∧ idx' 6 = i * n ∧
        (ryserBSSMachine K).ReachIn (9 * (n - k) + 1)
          ⟨33, work, tape, idx⟩ ⟨42, work', tape, idx'⟩ := by
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx h1 h2 h3 h4 h6
    obtain rfl : k = n := by omega
    exact ⟨work, idx, rfl, by simp, h1, h2, h3, h6,
      ⟨_, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4]), rfl⟩⟩
  | succ r ih =>
    intro work idx h1 h2 h3 h4 h6
    have hlt : k < n := by omega
    have hstep9 : ∃ (w' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        w' 0 = work 0 ∧ w' 1 = work 1 + tape (n * n + k) * tape (i * n + k) ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = i ∧ idx' 4 = k + 1 ∧ idx' 6 = i * n ∧
        (ryserBSSMachine K).ReachIn 9 ⟨33, work, tape, idx⟩ ⟨33, w', tape, idx'⟩ := by
      refine ⟨_, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ⟨34, work, tape, idx⟩,
          BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4, show k ≠ n by omega]),
        _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
        _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
        _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
        _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩ <;>
        simp [h1, h2, h3, h4, h6]
    obtain ⟨w4, idx3, hw40, hw41, h1', h2', h3', h4', h6', h9⟩ := hstep9
    obtain ⟨work', idx', hw0, hw1, h1'', h2'', h3'', h6'', hrest⟩ :=
      ih (k + 1) (by omega) (by omega) w4 idx3 h1' h2' h3' h4' h6'
    refine ⟨work', idx', hw0.trans hw40, ?_, h1'', h2'', h3'', h6'', ?_⟩
    · rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one,
        Finset.sum_insert (by simp), ← add_assoc, hw1, hw41]
    · rw [show 9 * (r + 1) + 1 = 9 + (9 * r + 1) by omega]
      exact h9.trans hrest

private theorem ryser_outerLoop {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K)
    (work : Fin 4 → K) (idx : Fin 7 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = 0) (h6 : idx 6 = 0) :
    ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
      work' 0 = work 0 *
        ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range n, tape (n * n + j) * tape (i * n + j) ∧
      (ryserBSSMachine K).ReachIn ((9 * n + 8) * n + 1)
        ⟨30, work, tape, idx⟩ ⟨46, work', tape, idx'⟩ := by
  obtain ⟨work', idx', hw', _, hr⟩ :=
    ryser_prodLoop n 30 46 (9 * n + 8) tape
      (fun i => ∑ j ∈ Finset.range n, tape (n * n + j) * tape (i * n + j))
      (fun k f => f 1 = n ∧ f 2 = n * n ∧ f 3 = k ∧ f 6 = k * n)
      (fun w f ⟨h1, _, h3, _⟩ =>
        ⟨_, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3]), rfl⟩)
      (fun k hlt w f ⟨h1, h2, h3, h6⟩ => by
        set w0 : Fin 4 → K := Function.update w 1 0
        set f0 : Fin 7 → ℕ := Function.update f 4 0
        have hpre : (ryserBSSMachine K).ReachIn 3 ⟨30, w, tape, f⟩ ⟨33, w0, tape, f0⟩ :=
          ⟨⟨31, w, tape, f⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3, show k ≠ n by omega]),
            _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩
        obtain ⟨w1, idx1, hw10, hw11, h1', h2', h3', h6', hinner⟩ :=
          ryser_innerLoop n k tape 0 (Nat.zero_le n) w0 f0 (by simp [f0, h1]) (by simp [f0, h2])
            (by simp [f0, h3]) (by simp [f0]) (by simp [f0, h6])
        simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at hinner hw11
        rw [show 9 * n + 8 = 3 + (9 * n + 1) + 4 by omega]
        refine ⟨_, _, ?_, ?_, (hpre.trans hinner).trans
          ⟨_, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl,
            _, BSSMachine.step_of_eq rfl rfl, _, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩
        · simp [hw10, hw11, w0]
        · refine ⟨by simp [h1'], by simp [h2'], by simp [h3'], ?_⟩
          simp [h6', h1']
          ring)
      0 (Nat.zero_le n) work idx ⟨h1, h2, h3, by simpa using h6⟩
  exact ⟨work', idx', by simpa only [Nat.Ico_zero_eq_range] using hw',
    by simpa only [Nat.sub_zero] using hr⟩

/-- **Uniform BSS membership of the permanent in Bürgisser's `∑·FP_K`:** over every field `K`,
`(permFamily K).toFieldFuncFamily ∈ SumFP_BSS K`, witnessed by the explicit uniform `O(n²)`-time
machine `ryserBSSMachine K` with polynomial witness length `w = X` (`n²` bits, multiplicatively
zero-checked on padding indices `n ≤ j < n²`). -/
theorem permFamily_mem_SumFP_BSS (K : Type u) [Field K] :
    (permFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine mem_SumFP_BSS_of_sq_witness (fun n => (genericMatrix K n).permanent)
    (ryserBSSMachine K) 80 (fun n x e =>
      if ∀ j : Fin (n * n), n ≤ j.val → e j = false then
        (∏ j : Fin n, (2 * boolToField e ⟨j.val, by nlinarith [j.isLt]⟩ - 1)) *
          ∏ i : Fin n, ∑ j : Fin n,
            boolToField e ⟨j.val, by nlinarith [j.isLt]⟩ * x (finProdFinEquiv (i, j))
      else 0) (fun n x e => ?_) (fun n x => ?_)
  · set inp : Fin (n * n + n * n) → K := Fin.append x (boolToField e)
    set st0 : BSSState K 4 7 := (ryserBSSMachine K).initState inp
    obtain ⟨idx1, _, h1_1, h1_2, hfind⟩ :=
      ryser_findN n st0.tape st0.work 0 (Nat.zero_le n) st0.idx
        (by simp [st0, BSSMachine.initState]) (by simp [st0, BSSMachine.initState])
        (by simp [st0, BSSMachine.initState])
    obtain ⟨w2, idx3, hw20, h3_1, h3_2, hsign⟩ :=
      ryser_signLoop n st0.tape st0.work idx1 h1_1 h1_2
    set idx4 : Fin 7 → ℕ := Function.update (Function.update idx3 3 0) 6 0
    obtain ⟨w3, _, hw30, houter⟩ :=
      ryser_outerLoop n st0.tape w2 idx4 (by simp [idx4, h3_1]) (by simp [idx4, h3_2])
        (by simp [idx4]) (by simp [idx4])
    have htape_e (j : Fin (n * n)) : st0.tape (n * n + j.val) = boolToField e j := by
      have h : (⟨n * n + j.val, Nat.add_lt_add_left j.isLt _⟩ : Fin (n * n + n * n)) =
          Fin.natAdd (n * n) j := Fin.ext rfl
      simp only [st0, BSSMachine.initState, Nat.add_lt_add_left j.isLt, ↓reduceDIte, h, inp,
        Fin.append_right]
    have htape_x (i j : Fin n) : st0.tape (i.val * n + j.val) = x (finProdFinEquiv (i, j)) := by
      have hlt : i.val * n + j.val < n * n + n * n := by nlinarith [i.isLt, j.isLt]
      simpa [st0, BSSMachine.initState, hlt, inp] using
        congrArg inp (Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]) :
          (⟨i.val * n + j.val, hlt⟩ : Fin _) = Fin.castAdd (n * n) (finProdFinEquiv (i, j)))
    refine (BSSMachine.runFrom_halted_mono
      ((BSSMachine.runFrom_add_of_reachIn
        (((hfind.trans hsign).trans
          (BSSMachine.reachIn_idxZero_pair rfl rfl)).trans houter)).trans
        (BSSMachine.runFrom_one_halted_of_eq rfl))
      (by
        simp only [Nat.sub_zero]
        nlinarith [Nat.sub_le (n * n) n])).trans (congrArg BSSOutcome.halted ?_)
    dsimp only
    rw [hw30, hw20]
    split_ifs with hpad
    · rw [Finset.prod_eq_one fun j hj => by
          simp [htape_e ⟨j, (Finset.mem_Ico.1 hj).2⟩, boolToField,
            hpad ⟨j, (Finset.mem_Ico.1 hj).2⟩ (Finset.mem_Ico.1 hj).1],
        one_mul]
      simp only [← Fin.prod_univ_eq_prod_range, ← Fin.sum_univ_eq_sum_range]
      congr 1
      · exact Finset.prod_congr rfl fun j _ => by rw [htape_e ⟨j.val, by nlinarith [j.isLt]⟩]
      · exact Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [htape_e ⟨j.val, by nlinarith [j.isLt]⟩, htape_x i j]
    · obtain ⟨j, hj, hne⟩ : ∃ j : Fin (n * n), n ≤ j.val ∧ e j ≠ false := by simpa using hpad
      rw [Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hj, j.isLt⟩)
          (by simp [htape_e j, boolToField, Bool.eq_true_of_not_eq_false hne]),
        zero_mul, zero_mul]
  · rw [← booleanSum_ryserPoly (R := K) n, booleanSum, map_sum, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun e _ j => if hj : j.val < n then e ⟨j.val, hj⟩ else false)
      (fun e _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
        simp [show ¬ j.val < n by omega]⟩)
      (fun e₁ _ e₂ _ h => funext fun j => by
        simpa [j.isLt] using congrFun h ⟨j.val, by nlinarith [j.isLt]⟩)
      (fun e he => ⟨fun j => e ⟨j.val, by nlinarith [j.isLt]⟩, Finset.mem_univ _, funext fun j => by
        by_cases hj : j.val < n
        · simp [hj]
        · simp [hj, (Finset.mem_filter.1 he).2 j (by omega)]⟩)
      (fun e _ => ?_)
    simp only [ryserPoly, map_mul, map_prod, map_sub, map_ofNat, map_one, map_sum,
      projection_X, booleanAssignment, Fin.append_right, Fin.append_left, Sum.elim_inr,
      Sum.elim_inl, eval_X, eval_C, Fin.is_lt, ↓reduceDIte, boolToField, Bool.cond_eq_ite]

/-! #### 6.2 Uniform Hamiltonian-cycle witness machine (`hcFamily K ∈ SumFP_BSS K`) -/

/-- Explicit uniform `BSSMachine K` evaluating the Hamiltonian-cycle permutation-table witness on
input `(X, e) : Fin (n * n + n * n) → K` in `O(n²)` steps over **every** field `K` (including
characteristic `2`, using integer counters rather than field-characteristic sums).
Work registers (`Fin 2`): `0 = acc`, `1 = tmp`.
Index registers (`Fin 10`): `0 = N`, `1 = n`, `2 = sq`, `3 = i`, `4 = u`, `5 = ptr`, `6 = base`,
`7 = cnt/v`, `8 = one`, `9 = aux`. -/
@[expose] def hcBSSMachine (K : Type u) [Ring K] : BSSMachine K where
  numWork := 2
  numIdx := 10
  prog := [
    -- Phase 1 (0..6): recover `n`, `sq = n * n` from `N = sq + sq`
    .idxAdd 5 2 2,        -- 0: ptr := sq + sq
    .idxBranchEq 5 0 7,   -- 1: if ptr = N goto 7
    .idxAdd 2 2 1,        -- 2: sq := sq + n
    .idxAdd 2 2 1,        -- 3: sq := sq + n
    .idxInc 2,            -- 4: sq := sq + 1
    .idxInc 1,            -- 5: n := n + 1
    .goto 0,              -- 6
    -- Setup & n = 0 & e(0,0) check (7..12)
    .constLoad 0 1,       -- 7: acc := 1
    .idxZero 8,           -- 8: one := 0
    .idxBranchEq 1 8 81,  -- 9: if n = 0 goto 81 (halt 0 with acc = 1)
    .idxInc 8,            -- 10: one := 1
    .load 1 2,            -- 11: tmp := tape[sq] = e(0, 0)
    .branch .zero 1 79,   -- 12: if tmp = 0 goto 79 (haltZero)
    -- Phase 2 (13..30): verify every row i < n has exactly one u < n with e(i, u) ≠ 0
    .idxZero 3,           -- 13: i := 0
    .idxZero 6,           -- 14: base := 0
    .idxBranchEq 3 1 31,  -- 15: if i = n goto 31
    .idxZero 7,           -- 16: cnt := 0
    .idxZero 4,           -- 17: u := 0
    .idxBranchEq 4 1 26,  -- 18: if u = n goto 26
    .idxAdd 5 2 6,        -- 19: ptr := sq + base
    .idxAdd 5 5 4,        -- 20: ptr := sq + base + u
    .load 1 5,            -- 21: tmp := tape[ptr]
    .branch .zero 1 24,   -- 22: if tmp = 0 goto 24
    .idxInc 7,            -- 23: cnt := cnt + 1
    .idxInc 4,            -- 24: u := u + 1
    .goto 18,             -- 25
    .idxBranchEq 7 8 28,  -- 26: if cnt = 1 goto 28
    .goto 79,             -- 27: goto haltZero
    .idxAdd 6 6 1,        -- 28: base := base + n
    .idxInc 3,            -- 29: i := i + 1
    .goto 15,             -- 30
    -- Phase 3 (31..48): verify every col u < n has exactly one i < n with e(i, u) ≠ 0
    .idxZero 4,           -- 31: u := 0
    .idxBranchEq 4 1 49,  -- 32: if u = n goto 49
    .idxZero 7,           -- 33: cnt := 0
    .idxZero 3,           -- 34: i := 0
    .idxZero 6,           -- 35: base := 0
    .idxBranchEq 3 1 45,  -- 36: if i = n goto 45
    .idxAdd 5 2 6,        -- 37: ptr := sq + base
    .idxAdd 5 5 4,        -- 38: ptr := sq + base + u
    .load 1 5,            -- 39: tmp := tape[ptr]
    .branch .zero 1 42,   -- 40: if tmp = 0 goto 42
    .idxInc 7,            -- 41: cnt := cnt + 1
    .idxAdd 6 6 1,        -- 42: base := base + n
    .idxInc 3,            -- 43: i := i + 1
    .goto 36,             -- 44
    .idxBranchEq 7 8 47,  -- 45: if cnt = 1 goto 47
    .goto 79,             -- 46: goto haltZero
    .idxInc 4,            -- 47: u := u + 1
    .goto 32,             -- 48
    -- Phase 4 (49..78): multiply edges X(π i, π (finRotate n i)) for i = 0..n-1
    .idxZero 3,           -- 49: i := 0
    .idxZero 6,           -- 50: base := 0
    .idxBranchEq 3 1 81,  -- 51: if i = n goto 81 (halt acc)
    .idxZero 4,           -- 52: u := 0
    .idxZero 9,           -- 53: aux := 0 (= u * n)
    .idxAdd 5 2 6,        -- 54: ptr := sq + base
    .idxAdd 5 5 4,        -- 55: ptr := sq + base + u
    .load 1 5,            -- 56: tmp := tape[ptr]
    .branch .zero 1 59,   -- 57: if tmp = 0 goto 59
    .goto 62,             -- 58: found u!
    .idxInc 4,            -- 59: u := u + 1
    .idxAdd 9 9 1,        -- 60: aux := aux + n
    .goto 54,             -- 61
    .idxInc 3,            -- 62: i := i + 1
    .idxAdd 6 6 1,        -- 63: base := base + n
    .idxBranchEq 3 1 66,  -- 64: if i = n goto 66
    .goto 67,             -- 65
    .idxZero 6,           -- 66: base := 0 (wrap to position 0)
    .idxZero 7,           -- 67: v := 0
    .idxAdd 5 2 6,        -- 68: ptr := sq + base
    .idxAdd 5 5 7,        -- 69: ptr := sq + base + v
    .load 1 5,            -- 70: tmp := tape[ptr]
    .branch .zero 1 73,   -- 71: if tmp = 0 goto 73
    .goto 75,             -- 72: found v!
    .idxInc 7,            -- 73: v := v + 1
    .goto 68,             -- 74
    .idxAdd 5 9 7,        -- 75: ptr := aux + v (= u * n + v)
    .load 1 5,            -- 76: tmp := tape[ptr]
    .arith .mul 0 0 1,    -- 77: acc := acc * tmp
    .goto 51,             -- 78
    -- HaltZero (79..80) and HaltAcc (81)
    .constLoad 0 0,       -- 79: acc := 0
    .halt 0,              -- 80
    .halt 0               -- 81
  ]

private def hcOrderBits (n : ℕ) (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun q => decide (π (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q).2)

private theorem hcOrderBits_injective (n : ℕ) : Function.Injective (hcOrderBits n) := by
  intro π π' h
  exact Equiv.ext fun i => Eq.symm (of_decide_eq_true <| by
    simpa only [hcOrderBits, Equiv.symm_apply_apply, decide_true] using
      (congrFun h (finProdFinEquiv (i, π i))).symm)

private theorem hc_findN {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) (work : Fin 2 → K) :
    ∀ k ≤ n, ∀ idx : Fin 10 → ℕ,
      idx 0 = n * n + n * n → idx 1 = k → idx 2 = k * k →
      ∃ idx' : Fin 10 → ℕ,
        idx' 1 = n ∧ idx' 2 = n * n ∧
        (hcBSSMachine K).ReachIn (7 * (n - k) + 2) ⟨0, work, tape, idx⟩ ⟨7, work, tape, idx'⟩ := by
  intro k hk idx h0 h1 h2
  obtain ⟨idx', _, h1', h2', hr⟩ :=
    bss_findN_loop (hcBSSMachine K) (r0 := (0 : Fin 10)) (r1 := (1 : Fin 10)) (r2 := (2 : Fin 10))
      (r5 := (5 : Fin 10)) (by dsimp [hcBSSMachine]; decide) rfl rfl rfl rfl rfl rfl rfl
      n tape work k hk idx h0 h1 h2
  exact ⟨idx', h1', h2', hr⟩

private theorem hc_load_entry {K : Type u} [Field K] {pc : ℕ} {r : Fin 10} (hr5 : r ≠ 5)
    (hp0 : (hcBSSMachine K).prog[pc]? = some (.idxAdd (5 : Fin 10) (2 : Fin 10) (6 : Fin 10)))
    (hp1 : (hcBSSMachine K).prog[pc + 1]? = some (.idxAdd (5 : Fin 10) (5 : Fin 10) r))
    (hp2 : (hcBSSMachine K).prog[pc + 2]? = some (.load (1 : Fin 2) (5 : Fin 10)))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) :
    (hcBSSMachine K).ReachIn 3 ⟨pc, work, tape, idx⟩
      ⟨pc + 3, Function.update work (1 : Fin 2) (tape (idx 2 + idx 6 + idx r)), tape,
        Function.update idx (5 : Fin 10) (idx 2 + idx 6 + idx r)⟩ := by
  set idx1 := Function.update idx 5 (idx 2 + idx 6)
  set idx2 := Function.update idx 5 (idx 2 + idx 6 + idx r)
  have hupd : Function.update idx1 5 (idx1 5 + idx1 r) = idx2 := by
    simp [idx1, idx2, Function.update_of_ne hr5, Function.update_idem]
  refine ⟨⟨pc + 1, work, tape, idx1⟩, BSSMachine.step_of_eq hp0 rfl,
    ⟨pc + 2, work, tape, idx2⟩, BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, hupd]),
    ⟨pc + 3, Function.update work (1 : Fin 2) (tape (idx 2 + idx 6 + idx r)), tape, idx2⟩,
    BSSMachine.step_of_eq hp2 (by simp [BSSInstr.exec, idx2, Nat.add_assoc]; rfl), rfl⟩

private theorem hc_branch_inc_cnt {K : Type u} [Field K] [DecidableEq K] {pc : ℕ}
    (hp0 : (hcBSSMachine K).prog[pc]? = some (.branch .zero (1 : Fin 2) (pc + 2)))
    (hp1 : (hcBSSMachine K).prog[pc + 1]? = some (.idxInc (7 : Fin 10)))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) :
    ∃ (tb : ℕ) (idxB : Fin 10 → ℕ), tb ≤ 2 ∧
      (∀ r : Fin 10, r ≠ 7 → idxB r = idx r) ∧
      idxB 7 = idx 7 + (if work 1 = 0 then 0 else 1) ∧
      (hcBSSMachine K).ReachIn tb ⟨pc, work, tape, idx⟩ ⟨pc + 2, work, tape, idxB⟩ := by
  classical
  by_cases hw : work 1 = 0
  · exact ⟨1, idx, by omega, fun _ _ => rfl, by simp [hw],
      ⟨⟨pc + 2, work, tape, idx⟩, BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, hw]), rfl⟩⟩
  · set idx3 := Function.update idx 7 (idx 7 + 1)
    exact ⟨2, idx3, le_rfl, fun r hr => Function.update_of_ne hr _ _, by simp [idx3, hw],
      ⟨⟨pc + 1, work, tape, idx⟩, BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, hw]),
        ⟨pc + 2, work, tape, idx3⟩, BSSMachine.step_of_eq hp1 rfl, rfl⟩⟩

private theorem hc_check_one_abort {K : Type u} [Field K] {pc : ℕ}
    (hp0 : (hcBSSMachine K).prog[pc]? = some (.idxBranchEq (7 : Fin 10) (8 : Fin 10) (pc + 2)))
    (hp1 : (hcBSSMachine K).prog[pc + 1]? = some (.goto 79))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) (hne : idx 7 ≠ idx 8) :
    (hcBSSMachine K).ReachIn 2 ⟨pc, work, tape, idx⟩ ⟨79, work, tape, idx⟩ :=
  ⟨⟨pc + 1, work, tape, idx⟩, BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, hne]),
    ⟨79, work, tape, idx⟩, BSSMachine.step_of_eq hp1 rfl, rfl⟩

private theorem hc_ico_loop {K : Type u} [Field K] (n pcStart pcExit stepBound : ℕ)
    (tape : ℕ → K) (Inv : ℕ → (Fin 10 → ℕ) → Prop) (P : ℕ → Prop)
    (hdone : ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv n idx →
      (hcBSSMachine K).ReachIn 1 ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work, tape, idx⟩)
    (hstep : ∀ k < n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      (P k → ∃ (t : ℕ) (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ stepBound ∧ w' 0 = work 0 ∧ Inv (k + 1) idx' ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcStart, w', tape, idx'⟩) ∧
      (¬ P k → ∃ (t : ℕ) (w' : Fin 2 → K) (idx' : Fin 10 → ℕ), t ≤ stepBound + 2 ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨79, w', tape, idx'⟩)) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      ((∀ i ∈ Finset.Ico k n, P i) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ stepBound * (n - k) + 1 ∧ work' 0 = work 0 ∧ Inv n idx' ∧
          (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work', tape, idx'⟩) ∧
      ((∃ i ∈ Finset.Ico k n, ¬ P i) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ stepBound * (n - k) + 2 ∧
          (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨79, work', tape, idx'⟩) := by
  classical
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx hinv
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    exact ⟨fun _ => ⟨1, work, idx, by omega, rfl, hinv, hdone work idx hinv⟩,
      fun ⟨i, hi, _⟩ => by have := Finset.mem_Ico.mp hi; omega⟩
  | succ r ih =>
    intro work idx hinv
    have hlt : k < n := by omega
    have hbound : stepBound * (r + 1) = stepBound * r + stepBound := by ring
    obtain ⟨hok, hfail⟩ := hstep k hlt work idx hinv
    by_cases hPk : P k
    · obtain ⟨ts, w1, idx1, hts, hw1, hinv1, hstep_r⟩ := hok hPk
      obtain ⟨ihOk, ihFail⟩ := ih (k + 1) (by omega) (by omega) w1 idx1 hinv1
      refine ⟨fun hall => ?_, fun ⟨i, hi, hni⟩ => ?_⟩
      · obtain ⟨tr, w', idx', htr, hw', hinv', hrest⟩ := ihOk fun i hi =>
          hall i (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
            (Finset.mem_Ico.mp hi).2⟩)
        exact ⟨ts + tr, w', idx', by omega, hw'.trans hw1, hinv', hstep_r.trans hrest⟩
      · have hik : i ≠ k := fun h => hni (h ▸ hPk)
        obtain ⟨tr, w', idx', htr, hrest⟩ := ihFail ⟨i,
          Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
            (Finset.mem_Ico.mp hi).2⟩, hni⟩
        exact ⟨ts + tr, w', idx', by omega, hstep_r.trans hrest⟩
    · refine ⟨fun hall => absurd (hall k (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)) hPk, fun _ => ?_⟩
      obtain ⟨tf, wf, idxf, htf, hfail_r⟩ := hfail hPk
      exact ⟨tf, wf, idxf, by omega, hfail_r⟩

private theorem card_filter_Ico_succ_left {K : Type u} [Zero K] [DecidableEq K]
    (f : ℕ → K) {k n : ℕ} (hlt : k < n) :
    #{u ∈ Finset.Ico k n | f u ≠ 0} =
      (if f k = 0 then 0 else 1) + #{u ∈ Finset.Ico (k + 1) n | f u ≠ 0} := by
  rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one, Finset.filter_insert]
  by_cases h0 : f k = 0
  · simp [h0]
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
    omega

private def hcGridInv (n r c rowOff : ℕ) (f : Fin 10 → ℕ) : Prop :=
  f 1 = n ∧ f 2 = n * n ∧ f 3 = r ∧ f 4 = c ∧ f 6 = rowOff ∧ f 8 = 1

private theorem hc_count_loop {K : Type u} [Field K] [DecidableEq K]
    (n pcStart pcExit postSteps : ℕ) (rLoop : Fin 10) (tape : ℕ → K) (addr : ℕ → ℕ)
    (Inv : ℕ → (Fin 10 → ℕ) → Prop)
    (hInv_eq : ∀ k idx, Inv k idx → idx 1 = n ∧ idx rLoop = k ∧ idx 2 + idx 6 + idx 4 = addr k)
    (hpost : ∀ k < n, ∀ (work : Fin 2 → K) (idx idxB : Fin 10 → ℕ),
      Inv k idx → (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update idx 5 (addr k) r) →
      ∃ idxN : Fin 10 → ℕ, Inv (k + 1) idxN ∧ idxN 7 = idxB 7 ∧
        (hcBSSMachine K).ReachIn postSteps ⟨pcStart + 6, work, tape, idxB⟩
          ⟨pcStart, work, tape, idxN⟩)
    (hp_br : (hcBSSMachine K).prog[pcStart]? = some (.idxBranchEq rLoop (1 : Fin 10) pcExit) :=
      by rfl)
    (hp_l0 :
      (hcBSSMachine K).prog[pcStart + 1]? = some (.idxAdd (5 : Fin 10) (2 : Fin 10) (6 : Fin 10)) :=
        by rfl)
    (hp_l1 :
      (hcBSSMachine K).prog[pcStart + 2]? = some (.idxAdd (5 : Fin 10) (5 : Fin 10) (4 : Fin 10)) :=
        by rfl)
    (hp_l2 : (hcBSSMachine K).prog[pcStart + 3]? = some (.load (1 : Fin 2) (5 : Fin 10)) := by rfl)
    (hp_b0 :
      (hcBSSMachine K).prog[pcStart + 4]? = some (.branch .zero (1 : Fin 2) (pcStart + 6)) :=
        by rfl)
    (hp_b1 : (hcBSSMachine K).prog[pcStart + 5]? = some (.idxInc (7 : Fin 10)) := by rfl) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ (postSteps + 6) * (n - k) + 1 ∧ work' 0 = work 0 ∧ Inv n idx' ∧
        idx' 7 = idx 7 + #{u ∈ Finset.Ico k n | tape (addr u) ≠ 0} ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work', tape, idx'⟩ := by
  classical
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx hInv
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    obtain ⟨h1, hr, _⟩ := hInv_eq n idx hInv
    exact ⟨1, work, idx, by omega, rfl, hInv, by simp,
      ⟨⟨pcExit, work, tape, idx⟩,
        BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, h1, hr]), rfl⟩⟩
  | succ r ih =>
    intro work idx hInv
    have hlt : k < n := by omega
    obtain ⟨h1, hr, haddr⟩ := hInv_eq k idx hInv
    have hne : k ≠ n := by omega
    have hbr0 : (hcBSSMachine K).ReachIn 1 ⟨pcStart, work, tape, idx⟩
        ⟨pcStart + 1, work, tape, idx⟩ :=
      ⟨⟨pcStart + 1, work, tape, idx⟩,
        BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, h1, hr, hne]), rfl⟩
    have hload := hc_load_entry (K := K) (pc := pcStart + 1) (r := 4) (by decide)
      hp_l0 hp_l1 hp_l2 work tape idx
    rw [haddr] at hload
    set w1 := Function.update work 1 (tape (addr k))
    set idx2 := Function.update idx 5 (addr k)
    obtain ⟨tb, idxB, htb, hb_ne, hb7, hbr⟩ :=
      hc_branch_inc_cnt (K := K) (pc := pcStart + 4) hp_b0 hp_b1 w1 tape idx2
    obtain ⟨idxN, hInvN, hN7, hpost_r⟩ := hpost k hlt w1 idx idxB hInv hb_ne
    obtain ⟨t, work', idx', ht, hw0, hInv', h7', hrest⟩ :=
      ih (k + 1) (by omega) (by omega) w1 idxN hInvN
    refine ⟨1 + 3 + tb + postSteps + t, work', idx', by nlinarith, by rw [hw0]; simp [w1], hInv',
      ?_, (((hbr0.trans hload).trans hbr).trans hpost_r).trans hrest⟩
    rw [h7', card_filter_Ico_succ_left (fun u => tape (addr u)) hlt, hN7, hb7]
    simp only [w1, idx2, Function.update_self, Function.update_of_ne (by decide : (7 : Fin 10) ≠ 5)]
    omega

private theorem hc_rowCount {K : Type u} [Field K] [DecidableEq K] (n i : ℕ) (tape : ℕ → K)
    (k : ℕ) (hk : k ≤ n) (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = i) (h4 : idx 4 = k)
    (h6 : idx 6 = i * n) (h8 : idx 8 = 1) :
    ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      t ≤ 8 * (n - k) + 1 ∧ work' 0 = work 0 ∧
      idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = i ∧ idx' 6 = i * n ∧ idx' 8 = 1 ∧
      idx' 7 = idx 7 + #{u ∈ Finset.Ico k n | tape (n * n + i * n + u) ≠ 0} ∧
      (hcBSSMachine K).ReachIn t ⟨18, work, tape, idx⟩ ⟨26, work', tape, idx'⟩ := by
  have hstep : ∀ j < n, ∀ (w : Fin 2 → K) (f idxB : Fin 10 → ℕ), hcGridInv n i j (i * n) f →
      (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update f 5 (n * n + i * n + j) r) →
      ∃ idxN : Fin 10 → ℕ, hcGridInv n i (j + 1) (i * n) idxN ∧ idxN 7 = idxB 7 ∧
        (hcBSSMachine K).ReachIn 2 ⟨24, w, tape, idxB⟩ ⟨18, w, tape, idxN⟩ := by
    intro j _ w f idxB ⟨f1, f2, f3, f4, f6, f8⟩ hb
    set idxN := Function.update idxB 4 (j + 1)
    exact ⟨idxN, ⟨by simp [idxN, hb 1 (by decide), f1], by simp [idxN, hb 2 (by decide), f2],
        by simp [idxN, hb 3 (by decide), f3], by simp [idxN],
        by simp [idxN, hb 6 (by decide), f6], by simp [idxN, hb 8 (by decide), f8]⟩,
      by simp [idxN],
      ⟨⟨25, w, tape, idxN⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idxN, hb 4 (by decide), f4]),
        ⟨18, w, tape, idxN⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', h3', _, h6', h8'⟩, h7', hr⟩ :=
    (hc_count_loop n 18 26 2 4 tape (fun u => n * n + i * n + u) (fun j => hcGridInv n i j (i * n))
      (fun _ _ ⟨f1, f2, _, f4, f6, _⟩ => ⟨f1, f4, by rw [f2, f6, f4]⟩) hstep)
      k hk work idx ⟨h1, h2, h3, h4, h6, h8⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h3', h6', h8', h7', hr⟩

private theorem hc_colCount {K : Type u} [Field K] [DecidableEq K] (n u : ℕ) (tape : ℕ → K)
    (k : ℕ) (hk : k ≤ n) (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = k) (h4 : idx 4 = u)
    (h6 : idx 6 = k * n) (h8 : idx 8 = 1) :
    ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      t ≤ 9 * (n - k) + 1 ∧ work' 0 = work 0 ∧
      idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 4 = u ∧ idx' 8 = 1 ∧
      idx' 7 = idx 7 + #{i ∈ Finset.Ico k n | tape (n * n + i * n + u) ≠ 0} ∧
      (hcBSSMachine K).ReachIn t ⟨36, work, tape, idx⟩ ⟨45, work', tape, idx'⟩ := by
  have hstep : ∀ j < n, ∀ (w : Fin 2 → K) (f idxB : Fin 10 → ℕ), hcGridInv n j u (j * n) f →
      (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update f 5 (n * n + j * n + u) r) →
      ∃ idxN : Fin 10 → ℕ, hcGridInv n (j + 1) u ((j + 1) * n) idxN ∧ idxN 7 = idxB 7 ∧
        (hcBSSMachine K).ReachIn 3 ⟨42, w, tape, idxB⟩ ⟨36, w, tape, idxN⟩ := by
    intro j _ w f idxB ⟨f1, f2, f3, f4, f6, f8⟩ hb
    set idxC := Function.update idxB 6 (j * n + n)
    set idxN := Function.update idxC 3 (j + 1)
    exact ⟨idxN, ⟨by simp [idxN, idxC, hb 1 (by decide), f1],
        by simp [idxN, idxC, hb 2 (by decide), f2], by simp [idxN],
        by simp [idxN, idxC, hb 4 (by decide), f4],
        by simp only [idxN, Function.update_of_ne (by decide : (6 : Fin 10) ≠ 3), idxC,
          Function.update_self]; ring,
        by simp [idxN, idxC, hb 8 (by decide), f8]⟩,
      by simp [idxN, idxC],
      ⟨⟨43, w, tape, idxC⟩,
        BSSMachine.step_of_eq rfl
          (by simp [BSSInstr.exec, idxC, hb 6 (by decide), hb 1 (by decide), f6, f1]),
        ⟨44, w, tape, idxN⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idxN, idxC, hb 3 (by decide), f3]),
        ⟨36, w, tape, idxN⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', _, h4', _, h8'⟩, h7', hr⟩ :=
    (hc_count_loop n 36 45 3 3 tape (fun i => n * n + i * n + u) (fun j => hcGridInv n j u (j * n))
      (fun _ _ ⟨f1, f2, f3, f4, f6, _⟩ => ⟨f1, f3, by rw [f2, f6, f4]⟩) hstep)
      k hk work idx ⟨h1, h2, h3, h4, h6, h8⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h4', h8', h7', hr⟩

private theorem hc_rowLoop {K : Type u} [Field K] [DecidableEq K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 3 = k → idx 6 = k * n → idx 8 = 1 →
      ((∀ i ∈ Finset.Ico k n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (8 * n + 8) * (n - k) + 1 ∧ work' 0 = work 0 ∧
          idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 8 = 1 ∧
          (hcBSSMachine K).ReachIn t ⟨15, work, tape, idx⟩ ⟨31, work', tape, idx'⟩) ∧
      ((∃ i ∈ Finset.Ico k n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} ≠ 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (8 * n + 8) * (n - k) + 2 ∧
          (hcBSSMachine K).ReachIn t ⟨15, work, tape, idx⟩ ⟨79, work', tape, idx'⟩) := by
  classical
  let Inv (k : ℕ) (idx : Fin 10 → ℕ) : Prop :=
    idx 1 = n ∧ idx 2 = n * n ∧ idx 3 = k ∧ idx 6 = k * n ∧ idx 8 = 1
  have hloop := hc_ico_loop n 15 31 (8 * n + 8) tape Inv
    (fun i => #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (fun work idx ⟨h1, _, h3, _, _⟩ =>
      ⟨⟨31, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3]), rfl⟩)
    (fun k hlt work idx ⟨h1, h2, h3, h6, h8⟩ => by
      have hne : k ≠ n := by omega
      have h15 : (hcBSSMachine K).ReachIn 1 ⟨15, work, tape, idx⟩ ⟨16, work, tape, idx⟩ :=
        ⟨⟨16, work, tape, idx⟩,
          BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3, hne]), rfl⟩
      have h16 : (hcBSSMachine K).ReachIn 2 ⟨16, work, tape, idx⟩
          ⟨18, work, tape, Function.update (Function.update idx (7 : Fin 10) 0) (4 : Fin 10) 0⟩ :=
        BSSMachine.reachIn_idxZero_pair rfl rfl
      set idx2 := Function.update (Function.update idx 7 0) 4 0
      obtain ⟨tc, w1, idx3, htc, hw0, h1', h2', h3', h6', h8', h7', hcnt⟩ :=
        hc_rowCount n k tape 0 (Nat.zero_le n) work idx2
          (by simp [idx2, h1]) (by simp [idx2, h2]) (by simp [idx2, h3]) (by simp [idx2])
          (by simp [idx2, h6]) (by simp [idx2, h8])
      simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at htc h7'
      have h7eq : idx3 7 = #{u ∈ Finset.range n | tape (n * n + k * n + u) ≠ 0} := by
        simpa [idx2] using h7'
      refine ⟨fun hk1 => ?_, fun hk1 => ?_⟩
      · set idx4 := Function.update idx3 6 (k * n + n)
        set idx5 := Function.update idx4 3 (k + 1)
        have hpost : (hcBSSMachine K).ReachIn 4 ⟨26, w1, tape, idx3⟩ ⟨15, w1, tape, idx5⟩ :=
          ⟨⟨28, w1, tape, idx3⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h7eq, hk1, h8']),
            ⟨29, w1, tape, idx4⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx4, h6', h1']),
            ⟨30, w1, tape, idx5⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx5, idx4, h3']),
            ⟨15, w1, tape, idx5⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
        exact ⟨1 + 2 + tc + 4, w1, idx5, by omega, hw0,
          ⟨by simp [idx5, idx4, h1'], by simp [idx5, idx4, h2'], by simp [idx5],
            by
              simp only [idx5, Function.update_of_ne (by decide : (6 : Fin 10) ≠ 3), idx4,
                Function.update_self]
              ring,
            by simp [idx5, idx4, h8']⟩,
          (((h15.trans h16).trans hcnt).trans hpost)⟩
      · exact ⟨1 + 2 + tc + 2, w1, idx3, by omega,
          (((h15.trans h16).trans hcnt).trans
            (hc_check_one_abort (pc := 26) rfl rfl w1 tape idx3
              (by rw [h7eq, h8']; exact hk1)))⟩)
  intro k hk work idx h1 h2 h3 h6 h8
  obtain ⟨hok, hfail⟩ := hloop k hk work idx ⟨h1, h2, h3, h6, h8⟩
  exact ⟨fun hall => by
    obtain ⟨t, w', idx', ht, hw', ⟨h1', h2', _, _, h8'⟩, hr⟩ := hok hall
    exact ⟨t, w', idx', ht, hw', h1', h2', h8', hr⟩, hfail⟩

private theorem hc_colLoop {K : Type u} [Field K] [DecidableEq K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 4 = k → idx 8 = 1 →
      ((∀ u ∈ Finset.Ico k n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (9 * n + 9) * (n - k) + 1 ∧ work' 0 = work 0 ∧
          idx' 1 = n ∧ idx' 2 = n * n ∧
          (hcBSSMachine K).ReachIn t ⟨32, work, tape, idx⟩ ⟨49, work', tape, idx'⟩) ∧
      ((∃ u ∈ Finset.Ico k n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} ≠ 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (9 * n + 9) * (n - k) + 2 ∧
          (hcBSSMachine K).ReachIn t ⟨32, work, tape, idx⟩ ⟨79, work', tape, idx'⟩) := by
  classical
  let Inv (k : ℕ) (idx : Fin 10 → ℕ) : Prop :=
    idx 1 = n ∧ idx 2 = n * n ∧ idx 4 = k ∧ idx 8 = 1
  have hloop := hc_ico_loop n 32 49 (9 * n + 9) tape Inv
    (fun u => #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (fun work idx ⟨h1, _, h4, _⟩ =>
      ⟨⟨49, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4]), rfl⟩)
    (fun k hlt work idx ⟨h1, h2, h4, h8⟩ => by
      have hne : k ≠ n := by omega
      have h32 : (hcBSSMachine K).ReachIn 1 ⟨32, work, tape, idx⟩ ⟨33, work, tape, idx⟩ :=
        ⟨⟨33, work, tape, idx⟩,
          BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4, hne]), rfl⟩
      have h33 : (hcBSSMachine K).ReachIn 2 ⟨33, work, tape, idx⟩
          ⟨35, work, tape, Function.update (Function.update idx (7 : Fin 10) 0) (3 : Fin 10) 0⟩ :=
        BSSMachine.reachIn_idxZero_pair rfl rfl
      set idx2 := Function.update (Function.update idx 7 0) 3 0
      set idx3 := Function.update idx2 6 0
      have h35 : (hcBSSMachine K).ReachIn 1 ⟨35, work, tape, idx2⟩ ⟨36, work, tape, idx3⟩ :=
        ⟨⟨36, work, tape, idx3⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
      obtain ⟨tc, w1, idx4, htc, hw0, h1', h2', h4', h8', h7', hcnt⟩ :=
        hc_colCount n k tape 0 (Nat.zero_le n) work idx3
          (by simp [idx3, idx2, h1]) (by simp [idx3, idx2, h2]) (by simp [idx3, idx2])
          (by simp [idx3, idx2, h4]) (by simp [idx3]) (by simp [idx3, idx2, h8])
      simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at htc h7'
      have h7eq : idx4 7 = #{i ∈ Finset.range n | tape (n * n + i * n + k) ≠ 0} := by
        simpa [idx3, idx2] using h7'
      refine ⟨fun hk1 => ?_, fun hk1 => ?_⟩
      · set idx5 := Function.update idx4 4 (k + 1)
        have hpost : (hcBSSMachine K).ReachIn 3 ⟨45, w1, tape, idx4⟩ ⟨32, w1, tape, idx5⟩ :=
          ⟨⟨47, w1, tape, idx4⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h7eq, hk1, h8']),
            ⟨48, w1, tape, idx5⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx5, h4']),
            ⟨32, w1, tape, idx5⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
        exact ⟨1 + 2 + 1 + tc + 3, w1, idx5, by omega, hw0,
          ⟨by simp [idx5, h1'], by simp [idx5, h2'], by simp [idx5], by simp [idx5, h8']⟩,
          ((((h32.trans h33).trans h35).trans hcnt).trans hpost)⟩
      · exact ⟨1 + 2 + 1 + tc + 2, w1, idx4, by omega,
          ((((h32.trans h33).trans h35).trans hcnt).trans
            (hc_check_one_abort (pc := 45) rfl rfl w1 tape idx4 (by rw [h7eq, h8']; exact hk1)))⟩)
  intro k hk work idx h1 h2 h4 h8
  obtain ⟨hok, hfail⟩ := hloop k hk work idx ⟨h1, h2, h4, h8⟩
  exact ⟨fun hall => by
    obtain ⟨t, w', idx', ht, hw', ⟨h1', h2', _, _⟩, hr⟩ := hok hall
    exact ⟨t, w', idx', ht, hw', h1', h2', hr⟩, hfail⟩

private theorem hc_find_loop {K : Type u} [Field K]
    (n b target pcStart pcExit missSteps : ℕ) (r : Fin 10) (hr5 : r ≠ 5) (tape : ℕ → K)
    (Inv : ℕ → (Fin 10 → ℕ) → Prop)
    (hzero : ∀ u < target, tape (n * n + b + u) = 0) (hnz : tape (n * n + b + target) ≠ 0)
    (hp_l0 :
      (hcBSSMachine K).prog[pcStart]? = some (.idxAdd (5 : Fin 10) (2 : Fin 10) (6 : Fin 10)))
    (hp_l1 : (hcBSSMachine K).prog[pcStart + 1]? = some (.idxAdd (5 : Fin 10) (5 : Fin 10) r))
    (hp_l2 : (hcBSSMachine K).prog[pcStart + 2]? = some (.load (1 : Fin 2) (5 : Fin 10)))
    (hp_br :
      (hcBSSMachine K).prog[pcStart + 3]? = some (.branch .zero (1 : Fin 2) (pcStart + 5)))
    (hp_hit : (hcBSSMachine K).prog[pcStart + 4]? = some (.goto pcExit))
    (hInv_eq : ∀ u f, Inv u f → f 2 = n * n ∧ f 6 = b ∧ f r = u)
    (hInv_5 : ∀ u f v, Inv u f → Inv u (Function.update f 5 v))
    (hmiss : ∀ u < target, ∀ (w : Fin 2 → K) (f : Fin 10 → ℕ), Inv u f →
      ∃ f' : Fin 10 → ℕ, Inv (u + 1) f' ∧
        (hcBSSMachine K).ReachIn missSteps
          ⟨pcStart + 5, w, tape, Function.update f (5 : Fin 10) (n * n + b + u)⟩
          ⟨pcStart, w, tape, f'⟩) :
    ∀ u ≤ target, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv u idx →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ (missSteps + 4) * (target - u) + 5 ∧ work' 0 = work 0 ∧ Inv target idx' ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work', tape, idx'⟩ := by
  intro u hu
  induction hrem : target - u generalizing u with
  | zero =>
    intro work idx hInv
    have hut : u = target := by omega
    rcases hut.symm with rfl
    obtain ⟨h2, h6, hr⟩ := hInv_eq target idx hInv
    have hload :=
      hc_load_entry (K := K) (pc := pcStart) (r := r) hr5 hp_l0 hp_l1 hp_l2 work tape idx
    rw [h2, h6, hr] at hload
    set w1 := Function.update work 1 (tape (n * n + b + target))
    set idx2 := Function.update idx 5 (n * n + b + target)
    have htail : (hcBSSMachine K).ReachIn 2 ⟨pcStart + 3, w1, tape, idx2⟩
        ⟨pcExit, w1, tape, idx2⟩ :=
      ⟨⟨pcStart + 4, w1, tape, idx2⟩,
        BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, w1, hnz]),
        ⟨pcExit, w1, tape, idx2⟩, BSSMachine.step_of_eq hp_hit rfl, rfl⟩
    exact ⟨3 + 2, w1, idx2, by omega, by simp [w1], hInv_5 target idx _ hInv, hload.trans htail⟩
  | succ rem ih =>
    intro work idx hInv
    have hlt : u < target := by omega
    have hz : tape (n * n + b + u) = 0 := hzero u hlt
    obtain ⟨h2, h6, hr⟩ := hInv_eq u idx hInv
    have hload :=
      hc_load_entry (K := K) (pc := pcStart) (r := r) hr5 hp_l0 hp_l1 hp_l2 work tape idx
    rw [h2, h6, hr] at hload
    set w1 := Function.update work 1 (tape (n * n + b + u))
    set idx2 := Function.update idx 5 (n * n + b + u)
    have hbr : (hcBSSMachine K).ReachIn 1 ⟨pcStart + 3, w1, tape, idx2⟩
        ⟨pcStart + 5, w1, tape, idx2⟩ :=
      ⟨⟨pcStart + 5, w1, tape, idx2⟩, BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, w1, hz]),
        rfl⟩
    obtain ⟨idx', hInv', hmiss_r⟩ := hmiss u hlt w1 idx hInv
    obtain ⟨t, work', idx'', ht, hw0, hInv'', hrest⟩ :=
      ih (u + 1) (by omega) (by omega) w1 idx' hInv'
    exact ⟨3 + 1 + missSteps + t, work', idx'', by nlinarith, by rw [hw0]; simp [w1], hInv'',
      ((hload.trans hbr).trans hmiss_r).trans hrest⟩

private theorem hc_findU {K : Type u} [Field K] (n b target : ℕ) (tape : ℕ → K)
    (hzero : ∀ u < target, tape (n * n + b + u) = 0) (hnz : tape (n * n + b + target) ≠ 0) :
    ∀ u ≤ target, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 4 = u → idx 6 = b → idx 9 = u * n →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ 7 * (target - u) + 5 ∧ work' 0 = work 0 ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = idx 3 ∧ idx' 6 = b ∧ idx' 9 = target * n ∧
        (hcBSSMachine K).ReachIn t ⟨54, work, tape, idx⟩ ⟨62, work', tape, idx'⟩ := by
  intro u hu work idx h1 h2 h4 h6 h9
  let Inv (j : ℕ) (f : Fin 10 → ℕ) : Prop :=
    f 1 = n ∧ f 2 = n * n ∧ f 3 = idx 3 ∧ f 4 = j ∧ f 6 = b ∧ f 9 = j * n
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', h3', _, h6', h9'⟩, hr⟩ :=
    hc_find_loop n b target 54 62 3 4 (by decide) tape Inv hzero hnz rfl rfl rfl rfl rfl
      (fun _ _ ⟨_, f2, _, f4, f6, _⟩ => ⟨f2, f6, f4⟩)
      (fun _ _ _ ⟨f1, f2, f3, f4, f6, f9⟩ =>
        ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f4], by simp [f6], by simp [f9]⟩)
      (fun j _ w f ⟨f1, f2, f3, f4, f6, f9⟩ => by
        set f2' := Function.update f 5 (n * n + b + j)
        set f3' := Function.update f2' 4 (j + 1)
        set f4' := Function.update f3' 9 (j * n + n)
        exact ⟨f4', ⟨by simp [f4', f3', f2', f1], by simp [f4', f3', f2', f2],
            by simp [f4', f3', f2', f3], by simp [f4', f3'], by simp [f4', f3', f2', f6],
            by simp only [f4', Function.update_self]; ring⟩,
          ⟨⟨60, w, tape, f3'⟩,
            BSSMachine.step_of_eq rfl (by
              have h4' : f2' 4 = j := by simp [f2', f4]
              simp only [BSSInstr.exec, f3']
              exact congrArg (fun a => BSSStepResult.next
                ⟨60, w, tape, Function.update f2' 4 (a + 1)⟩) h4'),
            ⟨61, w, tape, f4'⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, f4', f3', f2', f9, f1]),
            ⟨54, w, tape, f4'⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩)
      u hu work idx ⟨h1, h2, rfl, h4, h6, h9⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h3', h6', h9', hr⟩

private theorem hc_findV {K : Type u} [Field K] (n b target : ℕ) (tape : ℕ → K)
    (hzero : ∀ v < target, tape (n * n + b + v) = 0) (hnz : tape (n * n + b + target) ≠ 0) :
    ∀ v ≤ target, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 6 = b → idx 7 = v →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ 6 * (target - v) + 5 ∧ work' 0 = work 0 ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = idx 3 ∧ idx' 6 = b ∧ idx' 7 = target ∧
        idx' 9 = idx 9 ∧
        (hcBSSMachine K).ReachIn t ⟨68, work, tape, idx⟩ ⟨75, work', tape, idx'⟩ := by
  intro v hv work idx h1 h2 h6 h7
  let Inv (j : ℕ) (f : Fin 10 → ℕ) : Prop :=
    f 1 = n ∧ f 2 = n * n ∧ f 3 = idx 3 ∧ f 6 = b ∧ f 7 = j ∧ f 9 = idx 9
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', h3', h6', h7', h9'⟩, hr⟩ :=
    hc_find_loop n b target 68 75 2 7 (by decide) tape Inv hzero hnz rfl rfl rfl rfl rfl
      (fun _ _ ⟨_, f2, _, f6, f7, _⟩ => ⟨f2, f6, f7⟩)
      (fun _ _ _ ⟨f1, f2, f3, f6, f7, f9⟩ =>
        ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f6], by simp [f7], by simp [f9]⟩)
      (fun j _ w f ⟨f1, f2, f3, f6, f7, f9⟩ => by
        set f2' := Function.update f 5 (n * n + b + j)
        set f3' := Function.update f2' 7 (j + 1)
        exact ⟨f3', ⟨by simp [f3', f2', f1], by simp [f3', f2', f2],
            by simp [f3', f2', f3], by simp [f3', f2', f6], by simp [f3'],
            by simp [f3', f2', f9]⟩,
          ⟨⟨74, w, tape, f3'⟩,
            BSSMachine.step_of_eq rfl (by
              have h7' : f2' 7 = j := by simp [f2', f7]
              simp only [BSSInstr.exec, f3']
              exact congrArg (fun a => BSSStepResult.next
                ⟨74, w, tape, Function.update f2' 7 (a + 1)⟩) h7'),
            ⟨68, w, tape, f3'⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩)
      v hv work idx ⟨h1, h2, rfl, h6, h7, rfl⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h3', h6', h7', h9', hr⟩

private theorem hc_edgeLoop_wrap {K : Type u} [Field K] {k m : ℕ} (hlt : m < k + 1)
    (w1 : Fin 2 → K) (tape : ℕ → K) (idx3 : Fin 10 → ℕ)
    (h1' : idx3 1 = k + 1) (h2' : idx3 2 = (k + 1) * (k + 1)) (h3'' : idx3 3 = m)
    (h6' : idx3 6 = m * (k + 1)) :
    let mi : Fin (k + 1) := ⟨m, hlt⟩
    ∃ idx4 : Fin 10 → ℕ,
      idx4 1 = k + 1 ∧ idx4 2 = (k + 1) * (k + 1) ∧ idx4 3 = m + 1 ∧
      idx4 6 = (finRotate (k + 1) mi).val * (k + 1) ∧ idx4 7 = 0 ∧ idx4 9 = idx3 9 ∧
      (hcBSSMachine K).ReachIn 5 ⟨62, w1, tape, idx3⟩ ⟨68, w1, tape, idx4⟩ := by
  intro mi
  have hrot_val : (finRotate (k + 1) mi).val = if m + 1 = k + 1 then 0 else m + 1 := by
    rw [finRotate_apply, Fin.val_add_one]
    by_cases hlast : mi = Fin.last k
    · have hm_eq : m = k := by simpa only [mi, Fin.val_last] using congrArg Fin.val hlast
      simp [hlast, hm_eq]
    · have hm_ne : m ≠ k := fun he => hlast (Fin.ext (by simpa only [mi, Fin.val_last] using he))
      simp [hlast, hm_ne, mi]
  set ia := Function.update idx3 3 (m + 1)
  set ib := Function.update ia 6 (m * (k + 1) + (k + 1))
  have h62_64 : (hcBSSMachine K).ReachIn 2 ⟨62, w1, tape, idx3⟩ ⟨64, w1, tape, ib⟩ :=
    ⟨⟨63, w1, tape, ia⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ia, h3'']),
      ⟨64, w1, tape, ib⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ib, ia, h6', h1']),
      rfl⟩
  by_cases hwrap : m + 1 = k + 1
  · set ic := Function.update ib 6 0
    set id_ := Function.update ic 7 0
    have htail : (hcBSSMachine K).ReachIn 3 ⟨64, w1, tape, ib⟩ ⟨68, w1, tape, id_⟩ :=
      ⟨⟨66, w1, tape, ib⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ib, ia, h1', hwrap]),
        ⟨67, w1, tape, ic⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ic]),
        ⟨68, w1, tape, id_⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, id_]), rfl⟩
    refine ⟨id_, by simp [id_, ic, ib, ia, h1'], by simp [id_, ic, ib, ia, h2'],
      by simp [id_, ic, ib, ia], ?_, by simp [id_], by simp [id_, ic, ib, ia], h62_64.trans htail⟩
    simp only [hrot_val, hwrap, ↓reduceIte, zero_mul, id_,
      Function.update_of_ne (by decide : (6 : Fin 10) ≠ 7), ic, Function.update_self]
  · set id_ := Function.update ib 7 0
    have hmk : m ≠ k := by omega
    have htail : (hcBSSMachine K).ReachIn 3 ⟨64, w1, tape, ib⟩ ⟨68, w1, tape, id_⟩ :=
      ⟨⟨65, w1, tape, ib⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ib, ia, h1', hmk]),
        ⟨67, w1, tape, ib⟩, BSSMachine.step_of_eq rfl rfl,
        ⟨68, w1, tape, id_⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, id_]), rfl⟩
    refine ⟨id_, by simp [id_, ib, ia, h1'], by simp [id_, ib, ia, h2'], by simp [id_, ib, ia], ?_,
      by simp [id_], by simp [id_, ib, ia], h62_64.trans htail⟩
    simp only [hrot_val, hwrap, ↓reduceIte, id_,
      Function.update_of_ne (by decide : (6 : Fin 10) ≠ 7), ib, Function.update_self]
    ring

private theorem hc_edgeLoop {K : Type u} [Field K] {k : ℕ} (π : Equiv.Perm (Fin (k + 1)))
    (tape : ℕ → K)
    (htape : ∀ (i u : Fin (k + 1)),
      tape ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) = if π i = u then 1 else 0) :
    ∀ m ≤ k + 1, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = k + 1 → idx 2 = (k + 1) * (k + 1) → idx 3 = m →
      (m < k + 1 → idx 6 = m * (k + 1)) →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ (13 * (k + 1) + 25) * (k + 1 - m) + 1 ∧
        work' 0 = work 0 *
          ∏ i : Fin (k + 1) with m ≤ i.val,
            tape ((π i).val * (k + 1) + (π (finRotate (k + 1) i)).val) ∧
        (hcBSSMachine K).ReachIn t ⟨51, work, tape, idx⟩ ⟨81, work', tape, idx'⟩ := by
  classical
  intro m hm
  induction hrem : (k + 1) - m generalizing m with
  | zero =>
    intro work idx h1 h2 h3 _
    have hmn : m = k + 1 := by omega
    rcases hmn.symm with rfl
    have hemp : (Finset.univ.filter fun i : Fin (k + 1) => k + 1 ≤ i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact i.isLt
    exact ⟨1, work, idx, by omega, by rw [hemp, Finset.prod_empty, mul_one],
      ⟨⟨81, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3]), rfl⟩⟩
  | succ r ih =>
    intro work idx h1 h2 h3 h6
    have hlt : m < k + 1 := by omega
    have hne : m ≠ k + 1 := by omega
    have h6m : idx 6 = m * (k + 1) := h6 hlt
    set mi : Fin (k + 1) := ⟨m, hlt⟩
    set uT := (π mi).val
    set vT := (π (finRotate (k + 1) mi)).val
    have h51 : (hcBSSMachine K).ReachIn 1 ⟨51, work, tape, idx⟩ ⟨52, work, tape, idx⟩ :=
      ⟨⟨52, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3, hne]), rfl⟩
    set idx2 := Function.update (Function.update idx (4 : Fin 10) 0) (9 : Fin 10) 0
    have hrow_spec (j : Fin (k + 1)) :
        (∀ u < (π j).val, tape ((k + 1) * (k + 1) + j.val * (k + 1) + u) = 0) ∧
        tape ((k + 1) * (k + 1) + j.val * (k + 1) + (π j).val) ≠ 0 :=
      ⟨fun u hu => by
          have h := htape j ⟨u, hu.trans (π j).isLt⟩
          have hne_u : π j ≠ ⟨u, hu.trans (π j).isLt⟩ := fun he => hu.ne' (congrArg Fin.val he)
          simpa only [hne_u, ↓reduceIte] using h,
        by
          have h := htape j (π j)
          simp only [↓reduceIte] at h
          rw [h]
          exact one_ne_zero⟩
    obtain ⟨tu, w1, idx3, htu, hw10, h1', h2', h3', h6', h9', hfu⟩ :=
      hc_findU (k + 1) (m * (k + 1)) uT tape (hrow_spec mi).1 (hrow_spec mi).2 0 (Nat.zero_le _)
        work idx2 (by simp [idx2, h1]) (by simp [idx2, h2]) (by simp [idx2])
        (by simp [idx2, h6m]) (by simp [idx2])
    have h3'' : idx3 3 = m := by
      rw [h3']
      simp [idx2, h3]
    obtain ⟨idx4, h4_1, h4_2, h4_3, h4_6, h4_7, h4_9, hmid_r⟩ :=
      hc_edgeLoop_wrap hlt w1 tape idx3 h1' h2' h3'' h6'
    obtain ⟨tv, w2, idx5, htv, hw20, h5_1, h5_2, h5_3, h5_6, h5_7, h5_9, hfv⟩ :=
      hc_findV (k + 1) ((finRotate (k + 1) mi).val * (k + 1)) vT tape
        (hrow_spec (finRotate (k + 1) mi)).1 (hrow_spec (finRotate (k + 1) mi)).2
        0 (Nat.zero_le _) w1 idx4 h4_1 h4_2 h4_6 h4_7
    set idx6 := Function.update idx5 5 (uT * (k + 1) + vT)
    set w3 := Function.update w2 1 (tape (uT * (k + 1) + vT))
    set w4 := Function.update w3 0 (w2 0 * tape (uT * (k + 1) + vT))
    have hpost : (hcBSSMachine K).ReachIn 4 ⟨75, w2, tape, idx5⟩ ⟨51, w4, tape, idx6⟩ :=
      ⟨⟨76, w2, tape, idx6⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx6, h5_9, h4_9, h9', h5_7]),
        ⟨77, w3, tape, idx6⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w3, idx6]),
        ⟨78, w4, tape, idx6⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w4, w3]),
        ⟨51, w4, tape, idx6⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
    have h6_next : m + 1 < k + 1 → idx6 6 = (m + 1) * (k + 1) := fun hlt1 => by
      have hne_last : mi ≠ Fin.last k := fun he => by
        have := congrArg Fin.val he
        simp only [mi, Fin.val_last] at this
        omega
      have hrot : (finRotate (k + 1) mi).val = m + 1 := by
        rw [finRotate_apply, Fin.val_add_one]
        simp only [hne_last, ↓reduceIte, mi]
      simp only [idx6, Function.update_of_ne (by decide : (6 : Fin 10) ≠ 5), h5_6, hrot]
    obtain ⟨tr, work', idx', htr, hw', hrest⟩ :=
      ih (m + 1) (by omega) (by omega) w4 idx6
        (by simp [idx6, h5_1]) (by simp [idx6, h5_2]) (by simp [idx6, h5_3, h4_3]) h6_next
    have htu_b : tu ≤ 7 * (k + 1) + 5 := by
      have := (π mi).isLt
      omega
    have htv_b : tv ≤ 6 * (k + 1) + 5 := by
      have := (π (finRotate (k + 1) mi)).isLt
      omega
    refine ⟨1 + 2 + tu + 5 + tv + 4 + tr, work', idx', ?_, ?_,
      (((((h51.trans (BSSMachine.reachIn_idxZero_pair rfl rfl)).trans hfu).trans hmid_r).trans
        hfv).trans hpost).trans hrest⟩
    · have hstep_b : (13 * (k + 1) + 25) * (r + 1) =
          (13 * (k + 1) + 25) * r + (13 * (k + 1) + 25) := by ring
      omega
    · have hfilt : (Finset.univ.filter fun i : Fin (k + 1) => m ≤ i.val) =
          insert mi (Finset.univ.filter fun i : Fin (k + 1) => m + 1 ≤ i.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, mi]
        omega
      rw [hw', hfilt, Finset.prod_insert (by simp [mi]),
        show w4 0 = work 0 * tape (uT * (k + 1) + vT) from by simp [w4, w3, hw20, hw10], mul_assoc]

private theorem hc_bool_bijection {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (e : Fin (n * n) → Bool)
    (hrow : ∀ i : Fin n, #{u ∈ Finset.range n |
      (if hu : u < n then (if e (finProdFinEquiv (i, ⟨u, hu⟩)) then (1 : K) else 0)
        else 0) ≠ 0} = 1)
    (hcol : ∀ u : Fin n, #{i ∈ Finset.range n |
      (if hi : i < n then (if e (finProdFinEquiv (⟨i, hi⟩, u)) then (1 : K) else 0)
        else 0) ≠ 0} = 1) :
    ∃ π : Equiv.Perm (Fin n), hcOrderBits n π = e := by
  classical
  have toFinCard : ∀ (p : Fin n → Bool),
      #{t ∈ Finset.range n | (if ht : t < n then (if p ⟨t, ht⟩ then (1 : K) else 0) else 0) ≠ 0} =
        1 → #{t : Fin n | p t = true} = 1 := fun p hp => by
    rw [← hp]
    refine Finset.card_bij (fun t _ => t.val)
      (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht])
      (fun _ _ _ _ h => Fin.ext h) (fun t ht => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    refine ⟨⟨t, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hf
    exact ht.2 (by simp [ht.1, Bool.eq_false_iff.mpr hf])
  have hrow' (i : Fin n) := toFinCard (fun u => e (finProdFinEquiv (i, u))) (hrow i)
  have hcol' (u : Fin n) := toFinCard (fun i => e (finProdFinEquiv (i, u))) (hcol u)
  have hex (i : Fin n) : ∃! u : Fin n, e (finProdFinEquiv (i, u)) = true := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hrow' i)
    have hmem : u ∈ Finset.univ.filter (fun t => e (finProdFinEquiv (i, t)) = true) :=
      hu ▸ Finset.mem_singleton_self u
    exact ⟨u, (Finset.mem_filter.mp hmem).2, fun v hv =>
      Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  choose f hf huniq using hex
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hcol' (f i))
    exact (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf i⟩)).trans
      (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij ▸ hf j⟩)).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), funext fun q => ?_⟩
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Bool.eq_iff_iff]
  simp only [hcOrderBits, Equiv.symm_apply_apply, decide_eq_true_iff, Equiv.ofBijective_apply]
  exact ⟨fun hu => hu ▸ hf i, fun hu => (huniq i u hu).symm⟩

private noncomputable def hcWitnessVal {K : Type u} [Field K] :
    ∀ (n : ℕ), (Fin (n * n) → K) → (Fin (n * n) → Bool) → K
  | 0, _, _ => 1
  | k + 1, x, e =>
      @dite _ (∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0)
        (Classical.propDecidable _)
        (fun h => ∏ i : Fin (k + 1),
          x (finProdFinEquiv (h.choose i, h.choose (finRotate (k + 1) i))))
        (fun _ => 0)

private theorem hc_haltZero {K : Type u} [Field K] (w : Fin 2 → K) (tape : ℕ → K)
    (ix : Fin 10 → ℕ) :
    (hcBSSMachine K).runFrom 2 ⟨79, w, tape, ix⟩ = .halted 0 := by
  set w0 : Fin 2 → K := Function.update w 0 0
  have hs1 : (hcBSSMachine K).step ⟨79, w, tape, ix⟩ = .next ⟨80, w0, tape, ix⟩ :=
    BSSMachine.step_of_eq rfl rfl
  have hs2 : (hcBSSMachine K).step ⟨80, w0, tape, ix⟩ = .halted (w0 0) :=
    BSSMachine.step_of_eq_halted rfl rfl
  change (hcBSSMachine K).runFrom (1 + 1) ⟨79, w, tape, ix⟩ = .halted 0
  rw [BSSMachine.runFrom, hs1]
  change (hcBSSMachine K).runFrom (0 + 1) ⟨80, w0, tape, ix⟩ = .halted 0
  rw [BSSMachine.runFrom, hs2]
  simp [w0]

private theorem hc_run_init {K : Type u} [Field K] {n : ℕ}
    (x : Fin (n * n) → K) (e : Fin (n * n) → Bool) :
    let st0 : BSSState K 2 10 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
    ∃ idx2 : Fin 10 → ℕ,
      idx2 1 = n ∧ idx2 2 = n * n ∧ idx2 8 = 0 ∧
      (hcBSSMachine K).ReachIn (7 * n + 4) st0
        ⟨9, Function.update st0.work (0 : Fin 2) (1 : K), st0.tape, idx2⟩ := by
  intro st0
  obtain ⟨idx1, h1_1, h1_2, hfind⟩ :=
    hc_findN n st0.tape st0.work 0 (Nat.zero_le n) st0.idx
      (by simp [st0, BSSMachine.initState]) (by simp [st0, BSSMachine.initState])
      (by simp [st0, BSSMachine.initState])
  set w1 : Fin 2 → K := Function.update st0.work 0 (1 : K)
  set idx2 : Fin 10 → ℕ := Function.update idx1 8 0
  have h78 : (hcBSSMachine K).ReachIn 2 ⟨7, st0.work, st0.tape, idx1⟩ ⟨9, w1, st0.tape, idx2⟩ :=
    ⟨⟨8, w1, st0.tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1]),
      ⟨9, w1, st0.tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx2]), rfl⟩
  exact ⟨idx2, by simp [idx2, h1_1], by simp [idx2, h1_2], by simp [idx2], by
    rw [show 7 * n + 4 = (7 * (n - 0) + 2) + 2 by omega]
    exact hfind.trans h78⟩

private theorem hc_run_zero {K : Type u} [Field K]
    (x : Fin (0 * 0) → K) (e : Fin (0 * 0) → Bool) :
    (hcBSSMachine K).run (60 * (0 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal 0 x e) := by
  set st0 : BSSState K 2 10 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
  obtain ⟨idx2, h1, _, h8, hinit⟩ := hc_run_init x e
  set w1 : Fin 2 → K := Function.update st0.work 0 (1 : K)
  have h9 : (hcBSSMachine K).ReachIn 1 ⟨9, w1, st0.tape, idx2⟩ ⟨81, w1, st0.tape, idx2⟩ :=
    ⟨⟨81, w1, st0.tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h8]), rfl⟩
  have hhalt : (hcBSSMachine K).runFrom 1 ⟨81, w1, st0.tape, idx2⟩ = .halted 1 := by
    have hs : (hcBSSMachine K).step ⟨81, w1, st0.tape, idx2⟩ = .halted (w1 0) :=
      BSSMachine.step_of_eq_halted rfl rfl
    rw [BSSMachine.runFrom, hs]
    simp [w1]
  exact BSSMachine.runFrom_halted_mono
    ((BSSMachine.runFrom_add_of_reachIn (hinit.trans h9)).trans hhalt) (by norm_num)

private theorem hc_card_one_of_unique {K : Type u} [Zero K] [DecidableEq K] {m : ℕ}
    (f : ℕ → K) (t : Fin m) (hft : ∀ j : Fin m, f j.val ≠ 0 ↔ j = t) :
    #{j ∈ Finset.range m | f j ≠ 0} = 1 := by
  have hfilt : (Finset.range m).filter (fun j => f j ≠ 0) = {t.val} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hnz⟩ => congrArg Fin.val ((hft ⟨j, hj⟩).mp hnz),
      fun h => h ▸ ⟨t.isLt, (hft t).mpr rfl⟩⟩
  rw [hfilt, Finset.card_singleton]

private theorem hc_run_succ_main {K : Type u} [Field K] [DecidableEq K] {k : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool)
    (he00 : e (finProdFinEquiv (0, 0)) = true)
    (hrows : ∀ i ∈ Finset.Ico 0 (k + 1),
      #{u ∈ Finset.range (k + 1) |
        ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
          ((k + 1) * (k + 1) + i * (k + 1) + u) ≠ 0} = 1)
    (hcols : ∀ u ∈ Finset.Ico 0 (k + 1),
      #{i ∈ Finset.range (k + 1) |
        ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
          ((k + 1) * (k + 1) + i * (k + 1) + u) ≠ 0} = 1)
    (htape_e : ∀ i u : Fin (k + 1),
      ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
        ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) =
        if e (finProdFinEquiv (i, u)) then 1 else 0)
    (htape_x : ∀ u v : Fin (k + 1),
      ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
        (u.val * (k + 1) + v.val) = x (finProdFinEquiv (u, v)))
    {w4 : Fin 2 → K} {idx8 : Fin 10 → ℕ}
    (hw40 : w4 0 = 1) (h8_1 : idx8 1 = k + 1) (h8_2 : idx8 2 = (k + 1) * (k + 1)) :
    ∃ (te : ℕ) (w5 : Fin 2 → K) (idx11 : Fin 10 → ℕ),
      te ≤ (13 * (k + 1) + 25) * (k + 1) + 3 ∧
      w5 0 = hcWitnessVal (k + 1) x e ∧
      (hcBSSMachine K).ReachIn te
        ⟨49, w4, ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape, idx8⟩
        ⟨81, w5, ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape, idx11⟩ := by
  classical
  set st0 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
  have hrow_fin (i : Fin (k + 1)) : #{u ∈ Finset.range (k + 1) |
      (if hu : u < k + 1 then (if e (finProdFinEquiv (i, ⟨u, hu⟩)) then (1 : K) else 0)
        else 0) ≠ 0} = 1 := by
    convert hrows i.val (Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩) using 2
    exact Finset.filter_congr fun u hu => by
      have hult := Finset.mem_range.mp hu
      simp [hult, htape_e i ⟨u, hult⟩]
  have hcol_fin (u : Fin (k + 1)) : #{i ∈ Finset.range (k + 1) |
      (if hi : i < k + 1 then (if e (finProdFinEquiv (⟨i, hi⟩, u)) then (1 : K) else 0)
        else 0) ≠ 0} = 1 := by
    convert hcols u.val (Finset.mem_Ico.mpr ⟨Nat.zero_le _, u.isLt⟩) using 2
    exact Finset.filter_congr fun i hi => by
      have hilt := Finset.mem_range.mp hi
      simp [hilt, htape_e ⟨i, hilt⟩ u]
  obtain ⟨π, hπ⟩ := hc_bool_bijection (K := K) e hrow_fin hcol_fin
  have hπ0 : π 0 = 0 := by
    simpa only [hcOrderBits, Equiv.symm_apply_apply, he00, decide_eq_true_eq] using
      congrFun hπ (finProdFinEquiv (0, 0))
  have htape_π (i u : Fin (k + 1)) :
      st0.tape ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) = if π i = u then 1 else 0 := by
    rw [htape_e i u, ← hπ]
    simp [hcOrderBits]
  set idx10 := Function.update (Function.update idx8 (3 : Fin 10) 0) (6 : Fin 10) 0
  obtain ⟨te, w5, idx11, hte, hw50, hedge_r⟩ :=
    hc_edgeLoop π st0.tape htape_π 0 (Nat.zero_le (k + 1)) w4 idx10
      (by simp [idx10, h8_1]) (by simp [idx10, h8_2]) (by simp [idx10]) (fun _ => by simp [idx10])
  have hhex : ∃ π' : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π' = e ∧ π' 0 = 0 :=
    ⟨π, hπ, hπ0⟩
  have hval : w5 0 = hcWitnessVal (k + 1) x e := by
    rw [hw50, hw40, one_mul, hcWitnessVal]
    simp only [hhex, ↓reduceDIte,
      hcOrderBits_injective (k + 1) (hhex.choose_spec.1.trans hπ.symm),
      Nat.zero_le, Finset.filter_true]
    exact Finset.prod_congr rfl fun i _ => htape_x (π i) (π (finRotate (k + 1) i))
  exact ⟨2 + te, w5, idx11, by simp only [Nat.sub_zero] at hte; omega, hval,
    (BSSMachine.reachIn_idxZero_pair rfl rfl).trans hedge_r⟩

private theorem hc_initState_tape_entries {K : Type u} [Field K] {m : ℕ}
    (x : Fin (m * m) → K) (e : Fin (m * m) → Bool) :
    let st0 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
    (∀ i u : Fin m,
      st0.tape (m * m + i.val * m + u.val) = if e (finProdFinEquiv (i, u)) then 1 else 0) ∧
    (∀ u v : Fin m, st0.tape (u.val * m + v.val) = x (finProdFinEquiv (u, v))) := by
  intro st0
  refine ⟨fun i u => ?_, fun u v => ?_⟩
  · have hlt : m * m + i.val * m + u.val < m * m + m * m := by
      have hi : i.val + 1 ≤ m := i.isLt
      have hu : u.val < m := u.isLt
      nlinarith
    have heq : (⟨m * m + i.val * m + u.val, hlt⟩ : Fin (m * m + m * m)) =
        Fin.natAdd (m * m) (finProdFinEquiv (i, u)) := by
      ext
      simp [finProdFinEquiv]
      ring
    simp only [st0, BSSMachine.initState, hlt, ↓reduceDIte, heq, Fin.append_right, boolToField]
  · have hlt : u.val * m + v.val < m * m + m * m := by
      have hu : u.val + 1 ≤ m := u.isLt
      have hv : v.val < m := v.isLt
      nlinarith
    have heq : (⟨u.val * m + v.val, hlt⟩ : Fin (m * m + m * m)) =
        Fin.castAdd (m * m) (finProdFinEquiv (u, v)) := by
      ext
      simp [finProdFinEquiv]
      ring
    simp only [st0, BSSMachine.initState, hlt, ↓reduceDIte, heq, Fin.append_left]

private theorem hc_run_succ_haltZero {K : Type u} [Field K] {k t : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool)
    (hnotex : ¬ ∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0)
    (wf : Fin 2 → K) (idxf : Fin 10 → ℕ)
    (hreach : (hcBSSMachine K).ReachIn t
      ((hcBSSMachine K).initState (Fin.append x (boolToField e)))
      ⟨79, wf, ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape, idxf⟩)
    (ht : t + 2 ≤ 60 * (k + 1 + 1) ^ 2) :
    (hcBSSMachine K).run (60 * (k + 1 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal (k + 1) x e) := by
  rw [hcWitnessVal, dite_eq_right hnotex]
  exact BSSMachine.runFrom_halted_mono
    ((BSSMachine.runFrom_add_of_reachIn hreach).trans (hc_haltZero wf _ idxf)) ht

private theorem hc_run_succ {K : Type u} [Field K] {k : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool) :
    (hcBSSMachine K).run (60 * (k + 1 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal (k + 1) x e) := by
  classical
  let m := k + 1
  set inp : Fin (m * m + m * m) → K := Fin.append x (boolToField e)
  set st0 : BSSState K 2 10 := (hcBSSMachine K).initState inp
  obtain ⟨idx2, h1_1, h1_2, h2_8, hinit⟩ := hc_run_init x e
  set w1 := Function.update st0.work 0 (1 : K)
  set idx3 := Function.update idx2 8 1
  set w2 := Function.update w1 1 (st0.tape (m * m))
  have h9_12 : (hcBSSMachine K).ReachIn 3 ⟨9, w1, st0.tape, idx2⟩ ⟨12, w2, st0.tape, idx3⟩ :=
    ⟨⟨10, w1, st0.tape, idx2⟩,
      BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1_1, h2_8]),
      ⟨11, w1, st0.tape, idx3⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx3, h2_8]),
      ⟨12, w2, st0.tape, idx3⟩,
      BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, idx3, h1_2, m]), rfl⟩
  obtain ⟨htape_e, htape_x⟩ := hc_initState_tape_entries x e
  by_cases he00 : e (finProdFinEquiv (0, 0)) = false
  · have hzero00 : st0.tape (m * m) = 0 := by
      simpa only [Fin.val_zero, zero_mul, add_zero, he00, Bool.false_eq_true, ↓reduceIte] using
        htape_e 0 0
    have h12 : (hcBSSMachine K).ReachIn 1 ⟨12, w2, st0.tape, idx3⟩ ⟨79, w2, st0.tape, idx3⟩ :=
      ⟨⟨79, w2, st0.tape, idx3⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, hzero00]),
        rfl⟩
    refine hc_run_succ_haltZero x e (fun ⟨π, hπ, hπ0⟩ => ?_) w2 idx3
      ((hinit.trans h9_12).trans h12) (by clear * -; nlinarith)
    have := congrFun hπ (finProdFinEquiv (0, 0))
    simp [hcOrderBits, hπ0, he00] at this
  · have he00_t : e (finProdFinEquiv (0, 0)) = true := Bool.eq_true_of_not_eq_false he00
    have hnz00 : st0.tape (m * m) ≠ 0 := by
      have h := htape_e 0 0
      simp only [Fin.val_zero, zero_mul, add_zero, he00_t, ↓reduceIte] at h
      rw [h]
      exact one_ne_zero
    have h12 : (hcBSSMachine K).ReachIn 1 ⟨12, w2, st0.tape, idx3⟩ ⟨13, w2, st0.tape, idx3⟩ :=
      ⟨⟨13, w2, st0.tape, idx3⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, hnz00]), rfl⟩
    set idx5 := Function.update (Function.update idx3 (3 : Fin 10) 0) (6 : Fin 10) 0
    have hpre := (hinit.trans h9_12).trans (h12.trans (BSSMachine.reachIn_idxZero_pair rfl rfl))
    obtain ⟨hrowOk, hrowFail⟩ := hc_rowLoop m st0.tape 0 (Nat.zero_le m) w2 idx5
      (by simp [idx5, idx3, h1_1, m]) (by simp [idx5, idx3, h1_2, m])
      (by simp [idx5]) (by simp [idx5]) (by simp [idx5, idx3])
    by_cases hrows : ∀ i ∈ Finset.Ico 0 m,
        #{u ∈ Finset.range m | st0.tape (m * m + i * m + u) ≠ 0} = 1
    · obtain ⟨tr, w3, idx6, htr, hw30, h6_1, h6_2, h6_8, hrow_r⟩ := hrowOk hrows
      set idx7 := Function.update idx6 4 0
      have h31 : (hcBSSMachine K).ReachIn 1 ⟨31, w3, st0.tape, idx6⟩ ⟨32, w3, st0.tape, idx7⟩ :=
        ⟨⟨32, w3, st0.tape, idx7⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx7]), rfl⟩
      obtain ⟨hcolOk, hcolFail⟩ := hc_colLoop m st0.tape 0 (Nat.zero_le m) w3 idx7
        (by simp [idx7, h6_1]) (by simp [idx7, h6_2]) (by simp [idx7]) (by simp [idx7, h6_8])
      by_cases hcols : ∀ u ∈ Finset.Ico 0 m,
          #{i ∈ Finset.range m | st0.tape (m * m + i * m + u) ≠ 0} = 1
      · obtain ⟨tc, w4, idx8, htc, hw40, h8_1, h8_2, hcol_r⟩ := hcolOk hcols
        obtain ⟨te, w5, idx11, hte, hval, hedge_r⟩ :=
          hc_run_succ_main x e he00_t hrows hcols htape_e htape_x (w4 := w4) (idx8 := idx8)
            (by rw [hw40, hw30]; simp [w2, w1]) h8_1 h8_2
        rw [← hval]
        exact BSSMachine.runFrom_halted_mono
          ((BSSMachine.runFrom_add_of_reachIn
            ((((hpre.trans hrow_r).trans h31).trans hcol_r).trans hedge_r)).trans
              (BSSMachine.runFrom_one_halted_of_eq rfl))
          (by
            clear * - htr htc hte
            dsimp only [m] at htr htc ⊢
            simp only [Nat.sub_zero] at *
            nlinarith)
      · push Not at hcols
        obtain ⟨tf, wf, idxf, htf, hcol_f⟩ := hcolFail hcols
        refine hc_run_succ_haltZero x e (fun ⟨π, hπ, _⟩ => ?_) wf idxf
          (((hpre.trans hrow_r).trans h31).trans hcol_f)
          (by
            clear * - htr htf
            dsimp only [m] at htr htf ⊢
            simp only [Nat.sub_zero] at *
            nlinarith)
        rcases hcols with ⟨u, hu, hne1⟩
        exact hne1 (hc_card_one_of_unique _ (π.symm ⟨u, (Finset.mem_Ico.mp hu).2⟩) fun i => by
          rw [htape_e i ⟨u, (Finset.mem_Ico.mp hu).2⟩, ← hπ]
          simp [hcOrderBits, Equiv.eq_symm_apply])
    · push Not at hrows
      obtain ⟨tf, wf, idxf, htf, hrow_f⟩ := hrowFail hrows
      refine hc_run_succ_haltZero x e (fun ⟨π, hπ, _⟩ => ?_) wf idxf (hpre.trans hrow_f)
        (by clear * - htf; dsimp only [m] at htf ⊢; simp only [Nat.sub_zero] at *; nlinarith)
      rcases hrows with ⟨i, hi, hne1⟩
      exact hne1 (hc_card_one_of_unique _ (π ⟨i, (Finset.mem_Ico.mp hi).2⟩) fun u => by
        rw [htape_e ⟨i, (Finset.mem_Ico.mp hi).2⟩ u, ← hπ]
        simp [hcOrderBits, eq_comm])

private theorem hcFamily_sum_witness {K : Type u} [Field K] (n : ℕ) (x : Fin (n * n) → K) :
    ∑ e : Fin (n * n) → Bool, hcWitnessVal n x e = MvPolynomial.eval x ((hcFamily K).poly n) := by
  classical
  dsimp only [hcFamily]
  cases n with
  | zero =>
    have : IsEmpty (Fin (0 * 0)) := ⟨fun i => i.elim0⟩
    rw [Matrix.hamiltonianCycleSum, Finset.sum_eq_single_of_mem 1
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.bijOn_univ.2 (Equiv.bijective _),
        fun i => i.elim0⟩) fun σ _ hne => absurd (Subsingleton.elim _ _) hne]
    simp [hcWitnessVal]
  | succ k =>
    rw [RingHom.map_hamiltonianCycleSum, Matrix.hamiltonianCycleSum_eq_sum_orders]
    symm
    rw [← Finset.sum_subset
      (Finset.subset_univ ((Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π 0 = 0).image
        (hcOrderBits (k + 1)))),
      Finset.sum_image (hcOrderBits_injective (k + 1)).injOn]
    · refine Finset.sum_congr rfl fun π hπ => ?_
      have hπ0 : π 0 = 0 := (Finset.mem_filter.mp hπ).2
      have hex : ∃ π' : Equiv.Perm (Fin (k + 1)),
          hcOrderBits (k + 1) π' = hcOrderBits (k + 1) π ∧ π' 0 = 0 := ⟨π, rfl, hπ0⟩
      have hch : hex.choose = π := hcOrderBits_injective (k + 1) hex.choose_spec.1
      simp only [hcWitnessVal, hex, ↓reduceDIte, hch]
      exact Finset.prod_congr rfl fun i _ => by simp [genericMatrix]
    · intro e _ he
      have hnotex : ¬ ∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0 := by
        rintro ⟨π, rfl, hπ0⟩
        exact he (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ0⟩))
      simp [hcWitnessVal, hnotex]

/-- **Uniform BSS membership of the Hamiltonian cycle polynomial in Bürgisser's `∑·FP_K`:** over
**every** field `K` (including characteristic `2`!), `(hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K`,
witnessed by the explicit uniform `O(n²)`-time machine `hcBSSMachine K` summing over `n²` Boolean
permutation-table bits. -/
theorem hcFamily_mem_SumFP_BSS (K : Type u) [Field K] :
    (hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine mem_SumFP_BSS_of_sq_witness (fun n => (genericMatrix K n).hamiltonianCycleSum)
    (hcBSSMachine K) 120 hcWitnessVal (fun n x e => ?_) (fun n x => (hcFamily_sum_witness n x).symm)
  have hle : 60 * (n + 1) ^ 2 ≤ 120 * (n * n + 1) := by
    have h2n : 2 * n ≤ n * n + 1 := by
      cases n with
      | zero => omega
      | succ k => nlinarith
    nlinarith
  cases n with
  | zero => exact BSSMachine.runFrom_halted_mono (hc_run_zero x e) hle
  | succ k => exact BSSMachine.runFrom_halted_mono (hc_run_succ x e) hle

end UniformSumFPMachines

end Cslib.BSS
