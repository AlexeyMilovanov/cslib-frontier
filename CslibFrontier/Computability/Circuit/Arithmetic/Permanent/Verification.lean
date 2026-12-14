/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Verifying the permanent with guessed arithmetic circuits

When integer polynomial identity testing (`Cslib.Circuits.Arithmetic.IntPIT`) is easy and the
generic permanent family (`Cslib.Circuits.Arithmetic.permFamily ℤ`) has small integer arithmetic
circuits, every bit of `Cslib.Complexity.ZeroOnePermanent` can be certified nondeterministically:

1. Guess raw codes for candidate integer arithmetic circuits `C 0, …, C m`, where `m = A.length` is
   the dimension of the Boolean table `A`, and validate that each `C k` is a well-formed circuit on
   `k * k` inputs with one output.
2. Compile the `m + 1` Laplace-expansion identity checks (`laplaceBaseCode`, `laplaceStepCode`) and
   verify via a conjunctive truth-table reduction to `IntPIT` that every check vanishes; by
   `forall_laplaceCheck_mem_IntPIT_iff`, this holds if and only if every `C k` computes
   `(genericMatrix ℤ k).permanent`.
3. Evaluate `C m` on the 0/1 entries of `A` modulo `2 ^ (m * m + 1)` using `intModularOutputs`.
   Because `ZeroOnePermanent A ≤ m! ≤ m ^ m < 2 ^ (m * m + 1)`, the single modular evaluation
   recovers `ZeroOnePermanent A` exactly and checks bit `i` against `true` or `false`.

Because the same positive `IntPIT` certificates validate both `1`-bits and `0`-bits (and
non-canonical bitstrings outside the encoding image are recognized in polynomial time), this gives
three regimes (callers starting from rational `PIT` obtain the `IntPIT` hypothesis via
`polyTimeReducible_IntPIT_PIT`):

* **Polynomial regime:** under `IntPIT ∈ NP` and `HasPolyBitSizeIntCircuits`, the bit graph
  `bitGraph encBoolTable ZeroOnePermanent` lies in `NP encBits ∩ coNP encBits`
  (`bitGraph_zeroOnePermanent_mem_NP`, `bitGraph_zeroOnePermanent_mem_coNP`), and oracle lowness
  (`PWithOracle_subset_NP_inter_coNP`) places `P` with the permanent bit-graph oracle inside
  `NP ∩ coNP` (`PWithOracle_bitGraph_zeroOnePermanent_subset`).
* **Subexponential `IntPIT` regime:** under `IntPIT ∈ NSUBEXP` and `HasPolyBitSizeIntCircuits`,
  both `bitGraph encBoolTable ZeroOnePermanent` and its complement lie in `NSUBEXP encBits`
  (`bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`).
* **Subexponential permanent-circuit regime:** under `IntPIT ∈ NP` and
  `HasSubexpBitSizeIntCircuits`, both `bitGraph encBoolTable ZeroOnePermanent` and its complement
  lie in `NSUBEXP encBits`
  (`bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`,
  `compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`).

This is the permanent-verification step in the self-reducibility argument of
[Kabanets and Impagliazzo][KabanetsImpagliazzo2004] (#891, #16468); the full lower-bound theorem
is tracked in #16469.

## Main results

* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP`: under `IntPIT ∈ NP` and polynomial
  bit-size integer circuits for the permanent, `bitGraph encBoolTable ZeroOnePermanent ∈ NP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP`: under the same hypotheses,
  `bitGraph encBoolTable ZeroOnePermanent ∈ coNP`.
* `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset`: under the same
  hypotheses, `P` with oracle `bitGraph encBoolTable ZeroOnePermanent` lies in `NP ∩ coNP` for
  every instance encoding.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP` and
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`:
  under `IntPIT ∈ NSUBEXP` and polynomial bit-size permanent circuits, the permanent bit graph and
  its complement lie in `NSUBEXP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`
  and `compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`: under
  `IntPIT ∈ NP` and subexponential bit-size permanent circuits, the permanent bit graph and its
  complement lie in `NSUBEXP`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Turing.MultiTapeTM Cslib.Complexity

/-! ### Evaluating a permanent circuit on a Boolean table -/

/-- The integer point of a Boolean table `A` with `m` rows: coordinate `(i, j)`, in the row-major
order of the generic `m × m` matrix, is the entry `(i, j)` of the 0/1 matrix of `A`. -/
private def tablePoint (A : List (List Bool)) (p : Fin (A.length * A.length)) : ℤ :=
  (boolTableMatrix A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℕ)

/-- The generic permanent evaluated at the point of a Boolean table is its 0/1 permanent. -/
private theorem eval_tablePoint_permanent (A : List (List Bool)) :
    MvPolynomial.eval (tablePoint A) (genericMatrix ℤ A.length).permanent =
      (ZeroOnePermanent A : ℤ) := by
  rw [RingHom.map_permanent, ZeroOnePermanent, ← Nat.coe_castRingHom,
    (Nat.castRingHom ℤ).map_permanent]
  congr 1
  ext i j
  simp [genericMatrix, tablePoint]

/-- The 0/1 permanent of a table with `m` rows is less than `2 ^ (m * m + 1)`. -/
private theorem zeroOnePermanent_lt_two_pow (A : List (List Bool)) :
    ZeroOnePermanent A < 2 ^ (A.length * A.length + 1) := by
  calc ZeroOnePermanent A ≤ A.length.factorial := by
        rw [zeroOnePermanent_eq_card]
        exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_perm])
    _ ≤ A.length ^ A.length := Nat.factorial_le_pow _
    _ ≤ (2 ^ A.length) ^ A.length := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (A.length * A.length) := (pow_mul _ _ _).symm
    _ < 2 ^ (A.length * A.length + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

/-- The entries of a Boolean table with `m` rows as a list of `m * m` numbers `0` and `1`, in
row-major order; missing entries are `0`. -/
private def tableInputs (A : List (List Bool)) : List ℕ :=
  (List.range (A.length * A.length)).map fun p =>
    ((A.getD (p / A.length) []).getD (p % A.length) false).toNat

/-- The entries of a table are the residues of its integer point, for every modulus above `1`. -/
private theorem tableInputs_eq_ofFn (A : List (List Bool)) {M : ℕ} (hM : 1 < M) :
    tableInputs A = List.ofFn fun p => ((tablePoint A p : ℤ) : ZMod M).val := by
  refine List.ext_getElem (by simp [tableInputs]) fun p h₁ _ => ?_
  have hp : p < A.length * A.length := by simpa [tableInputs] using h₁
  have hdiv : p / A.length < A.length := Nat.div_lt_of_lt_mul hp
  have hval (b : Bool) : ((b.toNat : ℤ) : ZMod M).val = b.toNat := by
    rw [Int.cast_natCast, ZMod.val_natCast_of_lt ((Bool.toNat_le b).trans_lt hM)]
  simp only [tableInputs, List.getElem_map, List.getElem_range, List.getElem_ofFn, tablePoint,
    boolTableMatrix_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, hval,
    Fin.getElem_fin]
  rw [List.getD_eq_getElem _ _ hdiv]

/-- Evaluating the code of a circuit computing the generic `m × m` permanent on the entries of a
Boolean table with `m` rows modulo `2 ^ (m * m + 1)` returns the 0/1 permanent of the table. -/
private theorem intModularOutputs_tableInputs (A : List (List Bool))
    {C : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hC : C.polynomial 0 = (genericMatrix ℤ A.length).permanent) :
    intModularOutputs (2 ^ (A.length * A.length + 1)) (tableInputs A) C.code =
      [ZeroOnePermanent A] := by
  have hM : 1 < 2 ^ (A.length * A.length + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have : NeZero (2 ^ (A.length * A.length + 1)) := ⟨by positivity⟩
  rw [tableInputs_eq_ofFn A hM, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero,
    ← Circuit.eval_polynomial, hC, eval_tablePoint_permanent, Int.cast_natCast,
    ZMod.val_natCast_of_lt (zeroOnePermanent_lt_two_pow A)]

/-! ### Chains of raw candidate codes -/

/-- Candidate `k` of a list of raw integer codes: the circuit on `k * k` inputs with one output
that entry `k` of the list encodes, if the entry exists and is the code of such a circuit. -/
private def chainCircuit (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) (k : ℕ) :
    Option (Circuit (arithSignature ℤ) (k * k) 1) :=
  Circuit.ofCode (k * k) 1 (codes.getD k ([], []))

/-- Identity test `k` of the Laplace check of a list of raw integer codes: the base check of
candidate `0`, or the step check of candidates `k - 1` and `k`. When a candidate involved is not a
circuit, the test is a fixed circuit; validity of the candidates is checked separately. -/
private def laplaceQuery (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) :
    ℕ → Σ n, Circuit (arithSignature ℤ) n 1
  | 0 =>
    match chainCircuit codes 0 with
    | some C => ⟨0 * 0, laplaceBaseCircuit C⟩
    | none => ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (ArithOp.const 0) Fin.elim0⟩
  | k + 1 =>
    match chainCircuit codes k, chainCircuit codes (k + 1) with
    | some C, some C' => ⟨(k + 1) * (k + 1), laplaceStepCircuit k C C'⟩
    | _, _ => ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (ArithOp.const 0) Fin.elim0⟩

/-- **Soundness and completeness of the Laplace check on raw codes.** When the first `m + 1`
candidates of a list of raw codes are circuits, their `m + 1` integer identity tests all lie in
`IntPIT` if and only if every candidate `k ≤ m` computes the generic `k × k` permanent. -/
private theorem forall_laplaceQuery_mem_IntPIT_iff
    {codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)} {m : ℕ}
    (hvalid : ∀ k ≤ m, (chainCircuit codes k).isSome) :
    (∀ k < m + 1, laplaceQuery codes k ∈ IntPIT) ↔
      ∀ k ≤ m, ∀ C, chainCircuit codes k = some C →
        C.polynomial 0 = (genericMatrix ℤ k).permanent := by
  let chain : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1 := fun k =>
    (chainCircuit codes k).get (hvalid k (Nat.lt_succ_iff.mp k.isLt))
  have hget (k : Fin (m + 1)) : chainCircuit codes k = some (chain k) :=
    (Option.some_get _).symm
  have hquery (k : Fin (m + 1)) :
      laplaceQuery codes k = ⟨k * k, laplaceCheck chain k⟩ :=
    Fin.cases
      (by simp only [Fin.val_zero, laplaceQuery,
        show chainCircuit codes 0 = some (chain 0) from hget 0, laplaceCheck_zero])
      (fun k => by
        simp only [Fin.val_succ, laplaceQuery,
          show chainCircuit codes k = some (chain k.castSucc) from hget k.castSucc,
          show chainCircuit codes (k + 1) = some (chain k.succ) from hget k.succ,
          laplaceCheck_succ]) k
  calc (∀ k < m + 1, laplaceQuery codes k ∈ IntPIT)
      ↔ ∀ k : Fin (m + 1),
          (⟨k * k, laplaceCheck chain k⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT := by
        refine ⟨fun h k => hquery k ▸ h k k.isLt, fun h k hk => ?_⟩
        simpa only [hquery ⟨k, hk⟩] using h ⟨k, hk⟩
    _ ↔ ∀ k : Fin (m + 1), (chain k).polynomial 0 = (genericMatrix ℤ k).permanent :=
        forall_laplaceCheck_mem_IntPIT_iff chain
    _ ↔ ∀ k ≤ m, ∀ C, chainCircuit codes k = some C →
          C.polynomial 0 = (genericMatrix ℤ k).permanent := by
        refine ⟨fun h k hk C hC => ?_, fun h k => h k (Nat.lt_succ_iff.mp k.isLt) _ (hget k)⟩
        obtain rfl := Option.some.inj (hC.symm.trans (hget ⟨k, Nat.lt_succ_of_le hk⟩))
        exact h ⟨k, Nat.lt_succ_of_le hk⟩

/-- Bit `i` of the value that candidate `m` of a list of raw codes takes, modulo
`2 ^ (m * m + 1)`, on the entries of a Boolean table with `m` rows. -/
private def chainBit (x : List (List Bool) × ℕ)
    (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) : Bool :=
  ((intModularOutputs (2 ^ (x.1.length * x.1.length + 1)) (tableInputs x.1)
    (codes.getD x.1.length ([], []))).headD 0).testBit x.2

/-- A candidate that computes the generic permanent of the right dimension yields the bits of the
0/1 permanent of the table. -/
private theorem chainBit_eq_testBit (x : List (List Bool) × ℕ)
    {codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    {C : Circuit (arithSignature ℤ) (x.1.length * x.1.length) 1}
    (hC : chainCircuit codes x.1.length = some C)
    (hpoly : C.polynomial 0 = (genericMatrix ℤ x.1.length).permanent) :
    chainBit x codes = (ZeroOnePermanent x.1).testBit x.2 := by
  rw [chainBit, ← Circuit.code_of_ofCode_eq_some hC, intModularOutputs_tableInputs x.1 hpoly,
    List.headD_cons]

/-! ### Polynomial-time checks -/

section Checks

open ComputableInPolyTime

/-- Whether the first `m + 1` candidates of a list of raw codes are circuits. -/
private def chainValid (m : ℕ) (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) : Bool :=
  (List.range (m + 1)).all fun k => (chainCircuit codes k).isSome

/-- `chainValid m codes` says that candidates `0, …, m` are circuits. -/
private theorem chainValid_eq_true_iff {m : ℕ} {codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)} :
    chainValid m codes = true ↔ ∀ k ≤ m, (chainCircuit codes k).isSome := by
  simp [chainValid]

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Validity of the first `m + 1` candidates is decided in polynomial time, for `m` in unary. -/
private theorem computableInPolyTime_chainValid {m : γ → ℕ}
    {codes : γ → List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcodes : ComputableInPolyTime codes encIn (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => chainValid (m a) (codes a)) encIn encBool := by
  have _ : ComputableInPolyTime (fun p : γ × ℕ => (chainCircuit (codes p.1) p.2).isSome)
      (encProd encIn encUnary) encBool :=
    computableInPolyTime_isSome_ofCode (by polytime) (by polytime)
      (listGetDWithInput (by polytime) (by polytime) ([], []))
  exact allWithInput (by polytime) ‹_›

attribute [local fun_prop] binary_mod' binary_div' in
/-- The bit read off candidate `m` is computed in polynomial time. -/
private theorem computableInPolyTime_chainBit {x : γ → List (List Bool) × ℕ}
    {codes : γ → List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    (hx : ComputableInPolyTime x encIn (encProd encBoolTable encNat))
    (hcodes : ComputableInPolyTime codes encIn (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => chainBit (x a) (codes a)) encIn encBool := by
  have hentry : ComputableInPolyTime
      (fun p : γ × ℕ => (((x p.1).1.getD (p.2 / (x p.1).1.length) []).getD
        (p.2 % (x p.1).1.length) false).toNat) (encProd encIn encUnary) encNat := by
    have hrow := listGetD_binary (encA := encList encBool) (encL := encBoolTable)
      (d := ([] : List Bool)) (by polytime) (by polytime)
    have _ := listGetD_binary (encA := encBool) (encL := encList encBool) (d := false)
      hrow (by polytime)
    polytime
  have hm : ComputableInPolyTime (fun a => (x a).1.length) encIn encUnary := by polytime
  have hinputs : ComputableInPolyTime (fun a => tableInputs (x a).1) encIn (encList encNat) :=
    listTabulate (unary_mul' hm hm) hentry
  have hout := computableInPolyTime_intModularOutputs.comp
    ((binary_pow' (const 2) (unary_add' (unary_mul' hm hm) (const 1))).prod
      (hinputs.prod (listGetDWithInput hcodes hm ([], []))))
  exact binary_testBit_binary (listHeadDWithInput hout (const 0)) (by polytime)

/-- The input count and the raw integer code of `laplaceQuery codes k`. -/
private def laplaceQueryCode (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) (k : ℕ) :
    ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ) :=
  if k = 0 then
    if (chainCircuit codes 0).isSome then
      (0, laplaceBaseCode 0 (codes.getD 0 ([], [])))
    else (0, ([(ArithOp.const 0, [])], [0]))
  else if (chainCircuit codes (k - 1)).isSome && (chainCircuit codes k).isSome then
    (k * k, laplaceStepCode (k - 1) (codes.getD (k - 1) ([], [])) (codes.getD k ([], [])))
  else (0, ([(ArithOp.const 0, [])], [0]))

private theorem encIntArithCircuit_laplaceQuery
    (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) (k : ℕ) :
    encIntArithCircuit 1 (laplaceQuery codes k) =
      encProd encUnary encIntArithCode (laplaceQueryCode codes k) := by
  rw [Circuit.encCircuit_apply]
  congr 1
  match k with
  | 0 =>
    rw [laplaceQuery, laplaceQueryCode, ite_eq_left rfl]
    match h : chainCircuit codes 0 with
    | none => simp [Circuit.code_oneGate]
    | some C => simp [code_laplaceBaseCircuit, Circuit.code_of_ofCode_eq_some h]
  | k + 1 =>
    rw [laplaceQuery, laplaceQueryCode, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    match h : chainCircuit codes k, h' : chainCircuit codes (k + 1) with
    | some C, some C' =>
      simp [code_laplaceStepCircuit, Circuit.code_of_ofCode_eq_some h,
        Circuit.code_of_ofCode_eq_some h']
    | none, _ | some _, none => simp [Circuit.code_oneGate]

/-- The identity tests of the Laplace check are compiled in polynomial time from the encoded
candidates, for the index of the test in unary. -/
private theorem computableInPolyTime_laplaceQuery {k : γ → ℕ}
    {codes : γ → List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    (hcodes : ComputableInPolyTime codes encIn (encList encIntArithCode))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => laplaceQuery (codes a) (k a)) encIn (encIntArithCircuit 1) := by
  have hvalid {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
      ComputableInPolyTime (fun a => (chainCircuit (codes a) (j a)).isSome) encIn encBool :=
    computableInPolyTime_isSome_ofCode (unary_mul' hj hj) (const 1)
      (listGetDWithInput hcodes hj ([], []))
  have hpred : ComputableInPolyTime (fun a => k a - 1) encIn encUnary := by polytime
  have hzero : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encUnary := const 0
  have _ := computableInPolyTime_laplaceBaseCode (const 0)
    (listGetDWithInput hcodes hzero ([], []))
  have _ := computableInPolyTime_laplaceStepCode hpred
    (listGetDWithInput hcodes hpred ([], [])) (listGetDWithInput hcodes hk ([], []))
  have _ : _ ∧ _ ∧ _ := ⟨hvalid hzero, hvalid hpred, hvalid hk⟩
  refine (?_ : ComputableInPolyTime (fun a => laplaceQueryCode (codes a) (k a)) encIn
    (encProd encUnary encIntArithCode)).of_enc_eq fun a =>
      encIntArithCircuit_laplaceQuery _ _
  polytime [laplaceQueryCode]

end Checks

/-! ### Internal boundary checks -/

-- Row-major ordering on an asymmetric 2 × 2 Boolean table (distinguishing rows from columns).
private example : tableInputs [[true, false], [true, true]] = [1, 0, 1, 1] := by decide

-- Concrete 2 × 2 permanent circuit `x₀ * x₃ + x₁ * x₂` on `[[true, true], [true, true]]`
-- (permanent = 2): bit 1 is `true`, bit 0 is `false`, and `chainValid` rejects an empty list.
private example :
    let perm2Code : List (ArithOp ℤ × List ℕ) × List ℕ :=
      ([(.mul, [0, 3]), (.mul, [1, 2]), (.add, [4, 5])], [6])
    let codes := [([(.const 1, [])], [0]), ([], [0]), perm2Code]
    chainValid 2 codes = true ∧ chainValid 2 [] = false ∧
      chainBit ([[true, true], [true, true]], 1) codes = true ∧
      chainBit ([[true, true], [true, true]], 0) codes = false := by
  decide

/-! ### The verification lemma -/

section Verification

open ComputableInPolyTime

/-- A total decoder for raw integer circuit codes, backed by `partialDecoderIntCode`. -/
private def decoderIntCode : Decoder encIntArithCode where
  decode w := (partialDecoderIntCode.decode w).getD ([], [])
  decode_enc c := by rw [partialDecoderIntCode.decode_enc]; rfl
  computable :=
    (optionGetDWithInput partialDecoderIntCode.computable (const ([], []))).exists_degree

/-- The pairs of an instance `(A, i)` and a list of raw codes that certify bit `i` of the 0/1
permanent of `A` to be `b`: the first `A.length + 1` codes are circuits, the last of them
evaluates on `A` to a number with bit `i` equal to `b`, and all identity tests of the Laplace
check hold. -/
private def certified (b : Bool) :
    Set ((List (List Bool) × ℕ) × List (List (ArithOp ℤ × List ℕ) × List ℕ)) :=
  {y | (chainValid y.1.1.length y.2 && (chainBit y.1 y.2 == b)) = true ∧
    y ∈ {y | ∀ k < y.1.1.length + 1, laplaceQuery y.2 k ∈ IntPIT}}

private theorem certified_ctt :
    PolyTimeCTTReducible (encProd (encProd encBoolTable encNat) (encList encIntArithCode))
      (encIntArithCircuit 1)
      {y | ∀ k < y.1.1.length + 1, laplaceQuery y.2 k ∈ IntPIT} IntPIT :=
  ⟨fun y => y.1.1.length + 1, fun q => laplaceQuery q.1.2 q.2,
    ⟨by polytime, computableInPolyTime_laplaceQuery (by polytime) (by polytime)⟩,
    fun _ => Iff.rfl⟩

private theorem computableInPolyTime_certifiedGuard (b : Bool) :
    ComputableInPolyTime
      (fun y : (List (List Bool) × ℕ) × List (List (ArithOp ℤ × List ℕ) × List ℕ) =>
        chainValid y.1.1.length y.2 && (chainBit y.1 y.2 == b))
      (encProd (encProd encBoolTable encNat) (encList encIntArithCode)) encBool :=
  bool_and' (computableInPolyTime_chainValid (by polytime) (by polytime))
    (beq (computableInPolyTime_chainBit (by polytime) (by polytime)) (const b))

private theorem certified_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1)) (b : Bool) :
    certified b ∈ NP (encProd (encProd encBoolTable encNat) (encList encIntArithCode)) :=
  mem_NP_of_guard (computableInPolyTime_certifiedGuard b) (certified_ctt.mem_NP hPIT)
    fun _ => Iff.rfl

private theorem certified_mem_NSUBEXP (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (b : Bool) :
    certified b ∈ NSUBEXP (encProd (encProd encBoolTable encNat) (encList encIntArithCode)) :=
  mem_NSUBEXP_of_guard (computableInPolyTime_certifiedGuard b) (certified_ctt.mem_NSUBEXP hPIT)
    fun _ => Iff.rfl

private theorem certified_sound {b : Bool} {x : List (List Bool) × ℕ}
    {codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)} (h : (x, codes) ∈ certified b) :
    (ZeroOnePermanent x.1).testBit x.2 = b := by
  obtain ⟨hcheck, htest⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq] at hcheck
  have hvalid := chainValid_eq_true_iff.mp hcheck.1
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (hvalid x.1.length le_rfl)
  have hpoly := (forall_laplaceQuery_mem_IntPIT_iff hvalid).mp htest _ le_rfl C hC
  exact (chainBit_eq_testBit x hC hpoly).symm.trans hcheck.2

private theorem certified_complete {b : Bool}
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent)
    {x : List (List Bool) × ℕ} (hx : (ZeroOnePermanent x.1).testBit x.2 = b) :
    (x, (List.range (x.1.length + 1)).map fun k => (c k).code) ∈ certified b := by
  have hcodes (k : ℕ) (hk : k ≤ x.1.length) :
      chainCircuit ((List.range (x.1.length + 1)).map fun k => (c k).code) k = some (c k) := by
    rw [chainCircuit, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hk),
      List.getElem_map, List.getElem_range]
    exact Circuit.ofCode_code (c k)
  have hvalid : ∀ k ≤ x.1.length,
      (chainCircuit ((List.range (x.1.length + 1)).map fun k => (c k).code) k).isSome :=
    fun k hk => by rw [hcodes k hk]; rfl
  refine ⟨?_, ?_⟩
  · rw [chainValid_eq_true_iff.mpr hvalid, Bool.true_and, beq_iff_eq,
      chainBit_eq_testBit x (hcodes _ le_rfl) (hc x.1.length)]
    exact hx
  · exact (forall_laplaceQuery_mem_IntPIT_iff hvalid).mpr fun j hj C hC => by
      obtain rfl := Option.some.inj (hC.symm.trans (hcodes j hj))
      exact hc j

private theorem length_encList_chainCodes_le {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    {B d : ℕ} (hB : ∀ k, (encIntArithCircuit 1 ⟨k * k, c k⟩).length ≤ B * (k + 1) ^ d)
    (x : List (List Bool) × ℕ) :
    (encList encIntArithCode ((List.range (x.1.length + 1)).map fun k => (c k).code)).length ≤
      ((Polynomial.X + 1) * (2 * (Polynomial.C B * (Polynomial.X + 1) ^ d) + 1)).eval
        (encProd encBoolTable encNat x).length := by
  have hlen : x.1.length ≤ (encProd encBoolTable encNat x).length :=
    (length_le_length_encList (encList encBool) x.1).trans (by enc_len [encBoolTable])
  have helem : ∀ e ∈ (List.range (x.1.length + 1)).map fun k => (c k).code,
      (encIntArithCode e).length ≤ B * (x.1.length + 1) ^ d := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k ≤ x.1.length := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have h1 : (encIntArithCode (c k).code).length ≤
        (encIntArithCircuit 1 ⟨k * k, c k⟩).length := by
      enc_len [Circuit.encCircuit_apply]
    exact (h1.trans (hB k)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine (length_encList_le_mul encIntArithCode (n := x.1.length + 1) (by simp) helem).trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

private theorem setOf_testBit_eq_exists_certified
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1} {B d : ℕ}
    (hB : ∀ k, (encIntArithCircuit 1 ⟨k * k, c k⟩).length ≤ B * (k + 1) ^ d)
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} =
      {x | ∃ codes, (encList encIntArithCode codes).length ≤
        ((Polynomial.X + 1) * (2 * (Polynomial.C B * (Polynomial.X + 1) ^ d) + 1)).eval
          (encProd encBoolTable encNat x).length ∧ (x, codes) ∈ certified b} :=
  Set.ext fun x =>
    ⟨fun hx => ⟨_, length_encList_chainCodes_le hB x, certified_complete hc hx⟩,
      fun ⟨_, _, hcert⟩ => certified_sound hcert⟩

private abbrev decoderBoolTableNat : Decoder (encProd encBoolTable encNat) :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.bool)) Decoder.nat

/-- Under `IntPIT ∈ NP` and polynomial bit-size integer circuits for the permanent, for each target
bit `b` the pairs `(A, i)` with `(ZeroOnePermanent A).testBit i = b` form a problem in `NP`. -/
private theorem setOf_zeroOnePermanent_testBit_eq_mem_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈
      NP (encProd encBoolTable encNat) := by
  obtain ⟨c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  rw [setOf_testBit_eq_exists_certified hB hc b]
  exact mem_NP_setOf_exists_mem (Decoder.list decoderIntCode) (certified_mem_NP hPIT b) _

/-- **Permanent verification, `NP` side.** If integer identity testing is in `NP` and the generic
permanent has integer circuits of polynomial bit size, then the bit graph of the 0/1 permanent
lies in `NP`. -/
theorem bitGraph_zeroOnePermanent_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits :=
  mem_NP_image decoderBoolTableNat (setOf_zeroOnePermanent_testBit_eq_mem_NP hPIT hperm true)

/-- **Permanent verification, `coNP` side.** Under the same hypotheses the bit graph of the 0/1
permanent lies in `coNP`: a word outside it either is not the encoding of an instance, or encodes
an instance whose requested bit is certified to be `0`. -/
theorem bitGraph_zeroOnePermanent_mem_coNP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits := by
  have hzero := mem_NP_image decoderBoolTableNat
    (setOf_zeroOnePermanent_testBit_eq_mem_NP hPIT hperm false)
  have hrange : (encProd encBoolTable encNat '' Set.univ)ᶜ ∈ NP encBits :=
    P_subset_NP (compl_mem_P (mem_P_image decoderBoolTableNat univ_mem_P))
  rw [mem_coNP]
  convert union_mem_NP hzero hrange using 1
  ext w
  simp only [Set.mem_compl_iff, bitGraph, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_univ, true_and, not_exists, not_and]
  constructor
  · intro hw
    by_cases hex : ∃ x, encProd encBoolTable encNat x = w
    · obtain ⟨x, rfl⟩ := hex
      exact Or.inl ⟨x, Bool.eq_false_iff.mpr fun h => hw x h rfl, rfl⟩
    · exact Or.inr fun x hx => hex ⟨x, hx⟩
  · rintro (⟨x, hx, rfl⟩ | hw) y hy hyw
    · obtain rfl := (encProd encBoolTable encNat).injective hyw
      exact Bool.false_ne_true (hx.symm.trans hy)
    · exact hw y hyw

/-- **Oracle collapse for the 0/1 permanent (polynomial regime).** If integer identity testing is
in `NP` and the generic permanent has integer circuits of polynomial bit size, then every problem
decided in polynomial time with the bits of the 0/1 permanent as an oracle lies in `NP ∩ coNP`. -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_zeroOnePermanent_mem_NP hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP hPIT hperm)

/-! ### Subexponential verification regimes -/

private theorem setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈
      NSUBEXP (encProd encBoolTable encNat) := by
  obtain ⟨c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  rw [setOf_testBit_eq_exists_certified hB hc b]
  exact mem_NSUBEXP_setOf_exists_mem (Decoder.list decoderIntCode) (certified_mem_NSUBEXP hPIT b) _

/-- **Permanent verification, subexponential `IntPIT` regime (positive side).** If integer identity
testing is in `NSUBEXP` and the generic permanent has integer circuits of polynomial bit size, then
the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm true)

/-- **Permanent verification, subexponential `IntPIT` regime (complement side).** Under the same
hypotheses, the complement of the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm false
    using 1
  ext x
  simp

private theorem setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_hasSubexp
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈
      NSUBEXP (encProd encBoolTable encNat) := by
  obtain ⟨c, hsubexp, hc⟩ := hperm
  refine mem_NSUBEXP_of_NP_subexp_witness (Decoder.list decoderIntCode) (certified_mem_NP hPIT b)
    (fun _ _ => certified_sound) fun δ hδ => ?_
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsubexp (δ / 2) (half_pos hδ))
  let B₀ : ℕ := (Finset.range K₀).sup fun k => (encIntArithCircuit 1 ⟨k * k, c k⟩).length
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((show PolynomiallyBounded fun n => 2 * B₀ + n + 1 by
        fun_prop).eventually_le_two_pow_ceil_rpow (half_pos hδ)).and
      (tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_mul_rpow_add_le_rpow (half_lt_self hδ) hδ 2 4)))
  refine ⟨N₀, fun x hx hbig => ⟨(List.range (x.1.length + 1)).map fun k => (c k).code,
    certified_complete hc hx, ?_⟩⟩
  set n := (encProd encBoolTable encNat x).length
  obtain ⟨hdom, hexp⟩ := hN₀ n hbig
  have hlen : x.1.length ≤ n :=
    (length_le_length_encList (encList encBool) x.1).trans
      (by dsimp only [n]; enc_len [encBoolTable])
  have helem : ∀ e ∈ (List.range (x.1.length + 1)).map fun k => (c k).code,
      (encIntArithCode e).length ≤ B₀ + 2 ^ ⌈(n : ℝ) ^ (δ / 2)⌉₊ := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k ≤ n := (Nat.lt_succ_iff.mp (List.mem_range.mp hk)).trans hlen
    have h1 : (encIntArithCode (c k).code).length ≤
        (encIntArithCircuit 1 ⟨(permFamily ℤ).vars k, c k⟩).length := by
      enc_len [Circuit.encCircuit_apply]
    by_cases hkl : K₀ ≤ k
    · have hmono : ⌈(k : ℝ) ^ (δ / 2)⌉₊ ≤ ⌈(n : ℝ) ^ (δ / 2)⌉₊ :=
        Nat.ceil_mono (Real.rpow_le_rpow k.cast_nonneg (by exact_mod_cast hk') (half_pos hδ).le)
      exact (h1.trans ((hK₀ k hkl).trans (Nat.pow_le_pow_right two_pos hmono))).trans
        (Nat.le_add_left _ _)
    · have hleB : (encIntArithCircuit 1 ⟨(permFamily ℤ).vars k, c k⟩).length ≤ B₀ :=
        Finset.le_sup (f := fun k => (encIntArithCircuit 1 ⟨k * k, c k⟩).length)
          (Finset.mem_range.mpr (by omega))
      exact (h1.trans hleB).trans (Nat.le_add_right _ _)
  have hlist := length_encList_le_mul encIntArithCode (n := x.1.length + 1) (by simp) helem
  set E := ⌈(n : ℝ) ^ (δ / 2)⌉₊
  change 2 * B₀ + n + 1 ≤ 2 ^ E at hdom
  have hbound : (n + 1) * (2 * (B₀ + 2 ^ E) + 1) ≤ 2 ^ (2 * E + 2) := by
    have hnE : n + 1 ≤ 2 ^ E := by omega
    have hBE : 2 * B₀ + 1 ≤ 2 ^ E := by omega
    have hmul := Nat.mul_le_mul hnE (show 2 * (B₀ + 2 ^ E) + 1 ≤ 3 * 2 ^ E by omega)
    calc (n + 1) * (2 * (B₀ + 2 ^ E) + 1) ≤ 2 ^ E * (3 * 2 ^ E) := hmul
      _ ≤ 4 * (2 ^ E * 2 ^ E) := by nlinarith
      _ = 2 ^ (2 * E + 2) := by rw [← pow_add, pow_add]; ring
  have hexp' : 2 * E + 2 ≤ ⌈(n : ℝ) ^ δ⌉₊ := by
    have hceil : (E : ℝ) ≤ (n : ℝ) ^ (δ / 2) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg _)).le
    have hcast : ((2 * E + 2 : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ δ⌉₊ : ℝ) := by
      cast_linarith [Nat.le_ceil ((n : ℝ) ^ δ)]
    exact_mod_cast hcast
  exact hlist.trans ((Nat.mul_le_mul_right _ (by omega)).trans
    (hbound.trans (Nat.pow_le_pow_right two_pos hexp')))

/-- **Permanent verification, subexponential-circuit regime (positive side).** If integer identity
testing is in `NP` and the generic permanent has integer circuits of subexponential bit size, then
the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_hasSubexp hPIT hperm true)

/-- **Permanent verification, subexponential-circuit regime (complement side).** Under the same
hypotheses, the complement of the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_hasSubexp hPIT hperm false using 1
  ext x
  simp

end Verification

end Cslib.Circuits.Arithmetic
