/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# The promise class `PromiseBQP`

`PromiseBQP` is the promise-problem analogue of `BQP` (`Cslib.Complexity.BQP`), following the
semantic promise-class convention of [Goldreich][Goldreich2006] and the uniform quantum circuit
model of [Bernstein, Vazirani][BernsteinVazirani1997] and [Arora, Barak][AroraBarak09], Chapter 10:
a promise problem `Q : PromiseProblem α` belongs to `PromiseBQP enc` when a polynomial-time uniform
family `F : Cslib.Quantum.UniformCircuitFamily` over Hadamard, NOT, CNOT and Toffoli gates accepts
the encoding of every yes-instance with probability at least `2 / 3` and that of every no-instance
with probability at most `1 / 3`, with no constraint outside the promise.

On total decision problems `PromiseProblem.ofSet A`, `PromiseBQP` agrees definitionally with `BQP`
(`Cslib.Complexity.ofSet_mem_PromiseBQP`). It contains the lifted class `promiseClass (BQP enc)`
(`Cslib.Complexity.promiseClass_BQP_subset_PromiseBQP`) and therefore `PromiseP`
(`Cslib.Complexity.PromiseP_subset_PromiseBQP`), is closed under complement
(`Cslib.Complexity.compl_mem_PromiseBQP_iff`), under shrinking the promise
(`Cslib.Complexity.mem_PromiseBQP_of_subset`), and under deterministic polynomial-time promise
reductions (`Cslib.Complexity.PromiseProblem.PolyTimeReducible.mem_PromiseBQP`), which also yields
many-one reduction closure for `BQP` (`Cslib.Complexity.PolyTimeReducible.mem_BQP`).

The standard robustness properties of `BQP` lift unchanged to `PromiseBQP`:

* **Controlled phase gates**: adding `S`, `Λ(S)` and their inverses does not change the class
  (`Cslib.Complexity.mem_PromiseBQP_iff_phase`), via the exact real simulation
  `Cslib.Quantum.UniformPhaseCircuitFamily.realify` ([Aharonov][Aharonov2003],
  [Kitaev][Kitaev1997]).
* **Exponential error reduction**: the error `1 / 3` can be reduced to `2^{-q(n)}` for any
  polynomial `q` (`Cslib.Complexity.mem_PromiseBQP_iff_forall_errorExponent`), via
  `Cslib.Quantum.UniformCircuitFamily.amplify`.
* **Arbitrary constant gap**: any constants `s < c` define the same class
  (`Cslib.Complexity.mem_PromiseBQP_of_gap`, `Cslib.Complexity.mem_PromiseBQP_iff_exists_gap`), via
  the Hoeffding threshold-vote bounds of
  `CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap`.

## Main definitions

* `Cslib.Complexity.PromiseBQP`: promise problems solved with bounded error `(2 / 3, 1 / 3)` by a
  polynomial-time uniform family of quantum circuits.

## Main results

* `Cslib.Complexity.ofSet_mem_PromiseBQP`: `PromiseBQP` agrees with `BQP` on decision problems.
* `Cslib.Complexity.mem_PromiseBQP_of_subset`: shrinking the promise preserves membership.
* `Cslib.Complexity.compl_mem_PromiseBQP_iff`: `PromiseBQP` is closed under complement.
* `Cslib.Complexity.promiseClass_BQP_subset_PromiseBQP`,
  `Cslib.Complexity.PromiseP_subset_PromiseBQP`: inclusions of lifted `BQP` and `PromiseP`.
* `Cslib.Complexity.mem_PromiseBQP_iff_phase`: characterization with controlled phase gates.
* `Cslib.Complexity.mem_PromiseBQP_iff_forall_errorExponent`: exponential error reduction.
* `Cslib.Complexity.mem_PromiseBQP_of_gap`, `Cslib.Complexity.mem_PromiseBQP_iff_exists_gap`:
  characterization from any constant gap `s < c`.
* `Cslib.Complexity.exists_uniformCircuitFamily_comp`: exact composition of a uniform quantum
  circuit family with polynomial-time classical preprocessing.
* `Cslib.Complexity.PromiseProblem.PolyTimeReducible.mem_PromiseBQP`,
  `Cslib.Complexity.PolyTimeReducible.mem_BQP`: closure under polynomial-time reductions.

## References

* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
* [A. Yu. Kitaev, *Quantum computations: algorithms and error correction*][Kitaev1997]
-/

public section

namespace Cslib.Complexity

open Quantum PromiseProblem Turing.MultiTapeTM

section Basic

variable {α : Type*}

/-- The promise problems solved with bounded error by polynomial-time uniform families of quantum
circuits over the Hadamard, NOT, CNOT and Toffoli gates, with respect to the encoding `enc` of
instances: yes-instances are accepted with probability at least `2 / 3`, and no-instances with
probability at most `1 / 3`; instances outside the promise are unconstrained. -/
def PromiseBQP (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ F : UniformCircuitFamily, ∀ a,
    (a ∈ Q.yes → 2 / 3 ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ 1 / 3)}

variable {enc : α ↪ List Bool} {Q Q' : PromiseProblem α}

/-- Membership in `PromiseBQP` unfolded to a uniform quantum circuit family. -/
theorem mem_PromiseBQP : Q ∈ PromiseBQP enc ↔ ∃ F : UniformCircuitFamily, ∀ a,
    (a ∈ Q.yes → 2 / 3 ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ 1 / 3) :=
  Iff.rfl

/-- A promise problem with fewer yes-instances and fewer no-instances than one in `PromiseBQP`
belongs to `PromiseBQP`. -/
theorem mem_PromiseBQP_of_subset (hQ : Q ∈ PromiseBQP enc) (hyes : Q'.yes ⊆ Q.yes)
    (hno : Q'.no ⊆ Q.no) : Q' ∈ PromiseBQP enc :=
  let ⟨F, hF⟩ := hQ
  ⟨F, fun a => ⟨fun ha => (hF a).1 (hyes ha), fun ha => (hF a).2 (hno ha)⟩⟩

private theorem compl_mem_PromiseBQP (hQ : Q ∈ PromiseBQP enc) : Qᶜ ∈ PromiseBQP enc := by
  obtain ⟨F, hF⟩ := hQ
  refine ⟨F.appendNot, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have := (hF a).2 ha
    rw [UniformCircuitFamily.acceptProb_appendNot]
    linarith
  · have := (hF a).1 ha
    rw [UniformCircuitFamily.acceptProb_appendNot]
    linarith

/-- **`PromiseBQP` is closed under complement**: a final NOT gate on qubit `0` exchanges acceptance
and rejection. -/
@[simp]
theorem compl_mem_PromiseBQP_iff : Qᶜ ∈ PromiseBQP enc ↔ Q ∈ PromiseBQP enc :=
  ⟨fun h => PromiseProblem.compl_compl (Q := Q) ▸ compl_mem_PromiseBQP h, compl_mem_PromiseBQP⟩

/-- **`PromiseBQP` is unchanged by the controlled phase gates**: a promise problem is in
`PromiseBQP` exactly when a polynomial-time uniform family over Hadamard, NOT, CNOT, Toffoli and
the controlled phase gates `S`, `Λ(S)` and their inverses solves it with bounds `2 / 3` and
`1 / 3`. -/
theorem mem_PromiseBQP_iff_phase : Q ∈ PromiseBQP enc ↔ ∃ F : UniformPhaseCircuitFamily, ∀ a,
    (a ∈ Q.yes → 2 / 3 ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ 1 / 3) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F.toPhaseFamily, fun a => by simpa using hF a⟩
  · rintro ⟨F, hF⟩
    exact ⟨F.realify, fun a => by simpa using hF a⟩

/-- **Error reduction for `PromiseBQP`**: a promise problem is in `PromiseBQP` exactly when, for
every polynomial `q`, some uniform family accepts yes-instances with probability at least
`1 - 2^{-q(n)}` and no-instances with probability at most `2^{-q(n)}`, where `n` is the length of
the encoded instance. -/
theorem mem_PromiseBQP_iff_forall_errorExponent : Q ∈ PromiseBQP enc ↔
    ∀ q : Polynomial ℕ, ∃ F : UniformCircuitFamily, ∀ a,
      (a ∈ Q.yes → 1 - ((2 : ℝ) ^ q.eval (enc a).length)⁻¹ ≤ F.acceptProb (enc a)) ∧
      (a ∈ Q.no → F.acceptProb (enc a) ≤ ((2 : ℝ) ^ q.eval (enc a).length)⁻¹) := by
  constructor
  · rintro ⟨F, hF⟩ q
    have hr : ComputableInPolyTime (fun n => 6 * q.eval n) encUnary encUnary := by fun_prop
    exact ⟨F.amplify _ hr, fun a =>
      ⟨fun ha => le_trans (by linarith [eight_ninths_pow_le (q.eval (enc a).length)])
          (F.one_sub_le_acceptProb_amplify hr ((hF a).1 ha)),
       fun ha => (F.acceptProb_amplify_le hr ((hF a).2 ha)).trans (eight_ninths_pow_le _)⟩⟩
  · intro h
    obtain ⟨F, hF⟩ := h (Polynomial.C 2)
    refine ⟨F, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · have h1 := (hF a).1 ha
      simp only [Polynomial.eval_C] at h1
      norm_num at h1 ⊢
      linarith
    · have h2 := (hF a).2 ha
      simp only [Polynomial.eval_C] at h2
      norm_num at h2 ⊢
      linarith

/-- **`PromiseBQP` from any constant gap**: a uniform family accepting yes-instances with
probability at least `c` and no-instances with probability at most `s`, for constants `s < c`,
places the promise problem in `PromiseBQP`. -/
theorem mem_PromiseBQP_of_gap {s c : ℝ} (hsc : s < c) (F : UniformCircuitFamily)
    (hF : ∀ a, (a ∈ Q.yes → c ≤ F.acceptProb (enc a)) ∧
      (a ∈ Q.no → F.acceptProb (enc a) ≤ s)) : Q ∈ PromiseBQP enc :=
  let ⟨G, hG⟩ := F.exists_threshold_of_gap hsc
  ⟨G, fun a => ⟨fun ha => (hG (enc a)).1 ((hF a).1 ha), fun ha => (hG (enc a)).2 ((hF a).2 ha)⟩⟩

/-- **`PromiseBQP` is the class of promise problems solved with some constant gap**:
`Q ∈ PromiseBQP enc` iff for some constants `s < c`, a uniform family accepts yes-instances with
probability at least `c` and no-instances with probability at most `s`. -/
theorem mem_PromiseBQP_iff_exists_gap : Q ∈ PromiseBQP enc ↔
    ∃ s c : ℝ, s < c ∧ ∃ F : UniformCircuitFamily, ∀ a,
      (a ∈ Q.yes → c ≤ F.acceptProb (enc a)) ∧
      (a ∈ Q.no → F.acceptProb (enc a) ≤ s) :=
  ⟨fun ⟨F, hF⟩ => ⟨1 / 3, 2 / 3, by norm_num, F, hF⟩,
   fun ⟨_, _, hsc, F, hF⟩ => mem_PromiseBQP_of_gap hsc F hF⟩

end Basic

section DecisionAndInclusions

variable {α : Type} {enc : α ↪ List Bool}

/-- A decision problem, as a promise problem, is in `PromiseBQP` iff it is in `BQP`. -/
@[simp]
theorem ofSet_mem_PromiseBQP {A : Set α} : ofSet A ∈ PromiseBQP enc ↔ A ∈ BQP enc :=
  Iff.rfl

/-- Every promise problem separated by a language in `BQP` belongs to `PromiseBQP`. -/
theorem promiseClass_BQP_subset_PromiseBQP : promiseClass (BQP enc) ⊆ PromiseBQP enc := by
  rintro Q ⟨A, ⟨F, hF⟩, hyes, hno⟩
  exact ⟨F, fun a => ⟨fun ha => (hF a).1 (hyes ha),
    fun ha => (hF a).2 (Set.disjoint_right.mp hno ha)⟩⟩

/-- **`PromiseP ⊆ PromiseBQP`**: every promise problem solved in deterministic polynomial time is
solved in `PromiseBQP`. -/
theorem PromiseP_subset_PromiseBQP : PromiseP enc ⊆ PromiseBQP enc :=
  (promiseClass_mono P_subset_BQP).trans promiseClass_BQP_subset_PromiseBQP

end DecisionAndInclusions

/-! ### Composition with polynomial-time classical preprocessing -/

section Composition

open Circuits Circuits.Boolean GateCode

/-- Fixed-width encoding of `g w` for inputs of length `n`: `M n + 1` one-hot length indicators
for `(g w).length`, followed by `M n` zero-padded output bits of `g w`. -/
private def redEncFn (M : ℕ → ℕ) (g : List Bool → List Bool) : ℕ × List Bool → List Bool :=
  fun ⟨n, w⟩ =>
    ((List.range (M n + 1)).map fun ℓ => decide ((g w).length = ℓ)) ++
      ((List.range (M n)).map fun i => (g w).getD i false)

/-- Classical preprocessing prefix: reversibly evaluates `code n`, stages its `M n` data bits into
the contiguous buffer at `z + 2`, and fans them out into `M n + 1` disjoint `W n`-qubit blocks via
`Cslib.Quantum.Amplify.copyCodes`. -/
private def preprocPrep (M W : ℕ → ℕ) (code : ℕ → List (Op × List ℕ) × List ℕ) (n : ℕ) :
    List GateCode :=
  let z := n + (code n).1.length
  Reversible.codes n z (code n).1 ++
    ((List.range (M n)).map fun i =>
      ⟨false, z + 2 + i, [Reversible.outQubit z ((code n).2.getD (M n + 1 + i) 0)]⟩) ++
    (Amplify.copyCodes (M n) (W n) (M n + 1)).map (GateCode.shift (z + 2))

private theorem isClassical_preprocPrep {M W : ℕ → ℕ} {code : ℕ → List (Op × List ℕ) × List ℕ}
    (hMW : ∀ n, M n < W n) (n : ℕ) :
    IsClassical (n + (code n).1.length + 2 + W n + (M n + 1) * W n) (preprocPrep M W code n) := by
  set z := n + (code n).1.length
  have hMnW := hMW n
  have hout (a : ℕ) : Reversible.outQubit z a < z + 1 := (Nat.min_le_left z a).trans_lt (by omega)
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨Reversible.isClassical_codes le_rfl (by omega),
      isClassical_cnotCopy _ _ (fun _ _ => by omega) (fun _ _ => (hout _).trans (by omega))
        (fun _ _ => ne_of_gt ((hout _).trans (by omega)))⟩,
    isClassical_map_shift (Amplify.base_eq (W n) (M n + 1) ▸ by omega)
      (Amplify.isClassical_copyCodes hMnW.le le_rfl)⟩

/-- Combined gate codes for preprocessing an input of length `n` via `preprocPrep`, running
`F.gates 0, …, F.gates (M n)` on the copied blocks, and multiplexing the selected block's answer
into qubit `0` via `Cslib.Quantum.parallelSelectCodes`. -/
private def preprocGates (M W : ℕ → ℕ) (code : ℕ → List (Op × List ℕ) × List ℕ)
    (F : UniformCircuitFamily) (n : ℕ) : List GateCode :=
  let z := n + (code n).1.length
  preprocPrep M W code n ++
    parallelSelectCodes (M n + 1) (W n) (z + 2 + W n) (z + 1)
      (fun ℓ => Reversible.outQubit z ((code n).2.getD ℓ 0)) (fun ℓ => F.gates ℓ.val)

private theorem computableInPolyTime_preprocGates {M W : ℕ → ℕ}
    {code : ℕ → List (Op × List ℕ) × List ℕ} {F : UniformCircuitFamily}
    (hM : ComputableInPolyTime M encUnary encUnary)
    (hW : ComputableInPolyTime W encUnary encUnary)
    (hcode : ComputableInPolyTime code encUnary encCode) :
    ComputableInPolyTime (preprocGates M W code F) encUnary (encList encGateCode) := by
  have _ : ComputableInPolyTime (fun n => Reversible.codes n (n + (code n).1.length) (code n).1)
      encUnary (encList encGateCode) :=
    Reversible.computableInPolyTime_codes (by polytime) (by polytime) (by polytime)
  have _ := F.computableInPolyTime_gates
  change ComputableInPolyTime (fun n => preprocGates M W code F n) encUnary (encList encGateCode)
  simp only [preprocGates, preprocPrep, parallelSelectCodes_eq_range]
  polytime [Amplify.copyCodes, Reversible.outQubit, GateCode.shift, GateCode.relabel,
    swapCodes, swapWireCodes]

private theorem wellFormed_preprocGates {M W : ℕ → ℕ} {code : ℕ → List (Op × List ℕ) × List ℕ}
    {F : UniformCircuitFamily} (hMW : ∀ n, M n < W n) (hW_le : ∀ n ℓ, ℓ ≤ M n → F.width ℓ ≤ W n)
    (n : ℕ) :
    ∀ g ∈ preprocGates M W code F n,
      g.WellFormed (n + (code n).1.length + 2 + W n + (M n + 1) * W n) :=
  List.forall_mem_append.mpr
    ⟨fun g hg => (isClassical_preprocPrep hMW n g hg).2,
     wellFormed_parallelSelectCodes (Nat.lt_of_le_of_lt (Nat.zero_le _) (hMW n)) (by omega)
       (by omega) le_rfl (fun _ _ => (Nat.min_le_left _ _).trans_lt (by omega))
       (fun _ _ => ne_of_lt ((Nat.min_le_left _ _).trans_lt (by omega)))
       fun ℓ g hg => (F.wellFormed ℓ.val g hg).mono (hW_le n ℓ.val (Nat.lt_succ_iff.mp ℓ.isLt))⟩

private theorem acceptProb_preprocGates {M W : ℕ → ℕ} {g : List Bool → List Bool}
    {C : (n : ℕ) → Circuit signature n (M n + 1 + M n)} {F : UniformCircuitFamily}
    (hMW : ∀ n, M n < W n) (hW_le : ∀ n ℓ, ℓ ≤ M n → F.width ℓ ≤ W n)
    (hM_bd : ∀ w, (g w).length ≤ M w.length)
    (hC_sem : ∀ n (x : Fin n → Bool) (j : Fin (M n + 1 + M n)),
      (C n).eval interpretation x j = (redEncFn M g (n, List.ofFn x)).getD j.val false)
    (x : List Bool) :
    Quantum.acceptProb
        (x.length + (C x.length).code.1.length + 2 + W x.length + (M x.length + 1) * W x.length)
        (preprocGates M W (fun k => (C k).code) F x.length) x =
      F.acceptProb (g x) := by
  set n := x.length
  set z := n + (C n).code.1.length
  set N := z + 2 + W n + (M n + 1) * W n
  have hMnW := hMW n
  have hout (a : ℕ) : Reversible.outQubit z a < z + 1 := (Nat.min_le_left z a).trans_lt (by omega)
  have hN_base : z + 2 + Amplify.base (W n) (M n + 1) ≤ N := Amplify.base_eq .. ▸ by omega
  set X0 := classicalRun (Reversible.codes n z (C n).code.1) (inputState N x)
  have hrev := Reversible.readBit_shiftedCodes_outQubit (W := N) (xB := 0) (C n) (by omega) rfl
    (Y₀ := inputState N x) fun p _ _ => readBit_inputState (by omega) p
  simp only [show (shift 0 : GateCode → GateCode) = id from funext GateCode.shift_zero,
    List.map_id, Nat.zero_add] at hrev
  have hX0_zero (p : ℕ) (hp : z < p) : readBit X0 p = false :=
    (hrev.1 p (Or.inr hp)).trans (readBit_inputState_of_le (by omega))
  have hX0_out (j : Fin (M n + 1 + M n)) :
      readBit X0 (Reversible.outQubit z ((C n).code.2.getD j.val 0)) =
        (redEncFn M g (n, x)).getD j.val false := by
    rw [hrev.2 j, hC_sem n (fun i : Fin n => x[i.val]) j, List.ofFn_getElem]
  let bitWire (i : ℕ) : ℕ := Reversible.outQubit z ((C n).code.2.getD (M n + 1 + i) 0)
  set X1 := classicalRun ((List.range (M n)).map fun i => ⟨false, z + 2 + i, [bitWire i]⟩) X0
  obtain ⟨hX1_in, hX1_out⟩ := readBit_classicalRun_cnotCopy (m := N) (k := M n) (z + 2 + ·) bitWire
    (fun _ _ => by omega) (fun _ _ _ _ h => by omega)
    (fun _ _ _ _ => ne_of_gt ((hout _).trans (by omega))) X0
  have hcopy_cl0 := Amplify.isClassical_copyCodes (n := M n) (k := M n + 1) hMnW.le le_rfl
  set X2 := classicalRun ((Amplify.copyCodes (M n) (W n) (M n + 1)).map (shift (z + 2))) X1
  have hX2_pre {p : ℕ} (hp : p < z + 2) : readBit X2 p = readBit X0 p :=
    (congrArg (readBit · p) (classicalRun_map_shift hN_base hcopy_cl0 X1)).trans <|
      (readBit_glue_of_forall_ne (blockEmb (z + 2) hN_base) _ X1 fun i =>
        ne_of_gt (hp.trans_le (blockEmb_apply_val _ hN_base i ▸ Nat.le_add_left _ i.val))).trans
        (hX1_out p fun _ _ => by omega)
  set j₀ : Fin (M n + 1) := ⟨(g x).length, Nat.lt_succ_of_le (hM_bd x)⟩
  have hblk_eq : z + 2 + (j₀.val + 1) * W n = z + 2 + W n + j₀.val * W n :=
    Nat.add_mul j₀.val 1 (W n) ▸ by omega
  have hX2_blk (h : z + 2 + W n + j₀.val * W n + W n ≤ N) :
      X2 ∘ blockEmb (z + 2 + W n + j₀.val * W n) h = inputState (W n) (g x) := by
    rw [show blockEmb (z + 2 + W n + j₀.val * W n) h = blockEmb (z + 2 + (j₀.val + 1) * W n)
      (hblk_eq ▸ h) from Function.Embedding.ext fun i =>
        Fin.ext (by simp only [blockEmb_apply_val, hblk_eq])]
    exact Amplify.classicalRun_copyCodes_comp_blockEmb (o := z + 2) (j := j₀) hMnW.le le_rfl hN_base
      (hM_bd x) (hblk_eq ▸ h)
      (fun i hi => by
        rw [hX1_in i hi, hX0_zero _ (by omega), Bool.false_xor,
          show readBit X0 (bitWire i) = _ from hX0_out ⟨M n + 1 + i, by omega⟩]
        simp [redEncFn, List.getD_eq_getElem?_getD, hi])
      fun i _ => (hX1_out _ fun _ _ => by omega).trans (hX0_zero _ (by omega))
  rw [Quantum.acceptProb, preprocGates, Circuit.run, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append,
    Circuit.eval_ofCodes_ket (show IsClassical N (preprocPrep M W (fun k => (C k).code) n) from
      isClassical_preprocPrep hMW n),
    preprocPrep, classicalRun_append, classicalRun_append,
    measureProb_parallelSelectCodes (by omega) (by omega) (by omega) le_rfl
      (fun _ _ => (hout _).trans (by omega)) (fun _ _ => ne_of_lt (hout _))
      (fun ℓ g hg => (F.wellFormed ℓ.val g hg).mono (hW_le n ℓ.val (Nat.lt_succ_iff.mp ℓ.isLt)))
      X2 (by rw [hX2_pre (by omega), hX0_zero _ (by omega)]) (some j₀) fun ℓ hℓ => by
        rw [hX2_pre ((hout _).trans (by omega)), hX0_out ⟨ℓ, by omega⟩, redEncFn,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hℓ])]
        simp [hℓ, j₀],
    Option.elim_some, hX2_blk]
  exact acceptProb_of_width_le (F.width_pos _) (hW_le n _ (hM_bd x)) (F.wellFormed _) (g x)

/-- **Exact composition of a uniform quantum circuit family with polynomial-time classical
preprocessing**: for any polynomial-time function `f : α → β` and uniform quantum circuit family
`F`, there is a uniform quantum circuit family `G` whose acceptance probability on `encA a` equals
`F.acceptProb (encB (f a))` for every `a`. -/
theorem exists_uniformCircuitFamily_comp {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) (F : UniformCircuitFamily) :
    ∃ G : UniformCircuitFamily, ∀ a, G.acceptProb (encA a) = F.acceptProb (encB (f a)) := by
  obtain ⟨g, hg_pt, hg_eq⟩ := hf.exists_bits_extension
  obtain ⟨cg, dg, hglen⟩ :=
    (ComputableInPolyTime.length_bits.comp hg_pt).polyBounded_length.exists_le
  let M (n : ℕ) : ℕ := cg * (n + 1) ^ dg
  have hM_pt : ComputableInPolyTime M encUnary encUnary := by fun_prop
  have hM_bd (w : List Bool) : (g w).length ≤ M w.length := by
    simpa [M, encUnary_apply, encBits_apply] using hglen w
  obtain ⟨cF, dF, hFlen⟩ := F.computableInPolyTime_width.polyBounded_length.exists_le
  let W (n : ℕ) : ℕ := M n + 1 + cF * (M n + 1) ^ dF
  have hW_pt : ComputableInPolyTime W encUnary encUnary := by fun_prop
  have hMW (n : ℕ) : M n < W n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hW_le (n ℓ : ℕ) (hℓ : ℓ ≤ M n) : F.width ℓ ≤ W n :=
    ((by simpa [encUnary_apply] using hFlen ℓ : F.width ℓ ≤ cF * (ℓ + 1) ^ dF).trans
      (Nat.mul_le_mul_left cF (Nat.pow_le_pow_left (Nat.succ_le_succ hℓ) dF))).trans
      (Nat.le_add_left _ _)
  obtain ⟨C, hC_pt, hC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encUnary) (n := id) (m := fun n => M n + 1 + M n) (F := redEncFn M g)
    (by fun_prop) (by fun_prop) (by polytime [redEncFn])
  refine ⟨{
    width := fun n => n + (C n).code.1.length + 2 + W n + (M n + 1) * W n
    gates := preprocGates M W (fun n => (C n).code) F
    computableInPolyTime_width := by fun_prop
    computableInPolyTime_gates := computableInPolyTime_preprocGates hM_pt hW_pt hC_pt
    le_width := fun n => by omega
    width_pos := fun n => by omega
    wellFormed := wellFormed_preprocGates hMW hW_le
  }, fun a => ?_⟩
  rw [UniformCircuitFamily.acceptProb, acceptProb_preprocGates hMW hW_le hM_bd hC_sem, hg_eq a]

end Composition

section Reductions

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

/-- **`PromiseBQP` is closed under polynomial-time promise reductions.** -/
theorem PromiseProblem.PolyTimeReducible.mem_PromiseBQP {X : PromiseProblem α}
    {Y : PromiseProblem β} (h : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hY : Y ∈ PromiseBQP encB) : X ∈ PromiseBQP encA := by
  obtain ⟨f, hf, hfyes, hfno⟩ := h
  obtain ⟨F, hF⟩ := hY
  obtain ⟨G, hG⟩ := exists_uniformCircuitFamily_comp hf F
  exact ⟨G, fun a => ⟨fun ha => hG a ▸ (hF (f a)).1 (hfyes ha),
    fun ha => hG a ▸ (hF (f a)).2 (hfno ha)⟩⟩

/-- **`BQP` is closed under polynomial-time many-one reductions.** -/
theorem PolyTimeReducible.mem_BQP {A : Set α} {B : Set β}
    (h : PolyTimeReducible encA encB A B) (hB : B ∈ BQP encB) : A ∈ BQP encA :=
  ofSet_mem_PromiseBQP.mp
    ((PromiseProblem.polyTimeReducible_ofSet_iff.mpr h).mem_PromiseBQP
      (ofSet_mem_PromiseBQP.mpr hB))

end Reductions

/-! ### Checked non-vacuity and boundary witnesses -/

section Examples

open Finset GateCode

/-- Input-reading promise problem on bit strings: bit `0` is the answer, promised that bit `1` is
`false`. Strings with bit `1 = true` lie outside the promise. -/
private def firstBitPromise : PromiseProblem (List Bool) where
  yes := {x | x.getD 0 false = true ∧ x.getD 1 false = false}
  no := {x | x.getD 0 false = false ∧ x.getD 1 false = false}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => Bool.false_ne_true (h2.1.symm.trans h1.1)

/-- Uniform 2-gate quantum family: Hadamard on ancilla `max n 2`, then Toffoli targeting qubit `0`
controlled by qubits `1` and `max n 2`. On promised inputs (`x[1] = false`) it returns `x[0]`
exactly; off the promise (`x[1] = true`) it accepts with probability `1 / 2`. -/
private def firstBitBoundaryFamily : UniformCircuitFamily where
  width n := max n 2 + 1
  gates n := [⟨true, max n 2, []⟩, ⟨false, 0, [1, max n 2]⟩]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := by fun_prop
  le_width n := by omega
  width_pos n := by omega
  wellFormed n g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by omega, rfl⟩
    · exact wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem acceptProb_firstBitBoundaryFamily (x : List Bool) :
    firstBitBoundaryFamily.acceptProb x =
      if x.getD 1 false then 1 / 2 else if x.getD 0 false then 1 else 0 := by
  rw [UniformCircuitFamily.acceptProb]
  dsimp only [firstBitBoundaryFamily]
  rw [Quantum.acceptProb, Circuit.run]
  set m := max x.length 2
  set W := m + 1
  set X := inputState W x
  have hm : 2 ≤ m := le_max_right _ _
  have hx : x.length ≤ m := le_max_left _ _
  have hXm : X ⟨m, by omega⟩ = false :=
    (readBit_fin X ⟨m, by omega⟩).symm.trans (readBit_inputState_of_le hx)
  set X' := Function.update X ⟨m, by omega⟩ true
  have hne : X' ≠ X := fun h =>
    Bool.false_ne_true (hXm.symm.trans ((congrFun h ⟨m, by omega⟩).symm.trans
      (Function.update_self _ _ _)))
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
    (isSome_toPlacedGate?_iff.mpr (show WellFormed W ⟨true, m, []⟩ from ⟨by omega, rfl⟩))
  have htof_cl : IsClassical W [⟨false, 0, [1, m]⟩] := List.forall_mem_singleton.mpr
    ⟨rfl, wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hnorm (Y : Fin W → Bool) :
      ‖(Circuit.eval (Circuit.ofCodes W [⟨true, m, []⟩]) (ket X)).ofLp Y‖ ^ 2 =
        (if Y = X' then (1 / 2 : ℝ) else 0) + (if Y = X then 1 / 2 else 0) := by
    have hupd_f : Function.update X ⟨m, by omega⟩ false = X :=
      Function.update_eq_self_iff.mpr hXm.symm
    have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    rw [show Circuit.ofCodes W [⟨true, m, []⟩] = [pg] by simp [Circuit.ofCodes, hpg],
      Circuit.eval_cons, Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hpg (by omega)]
    simp only [hXm, hupd_f, Fintype.sum_bool, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      one_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    change ‖(if Y = X' then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) +
      (if Y = X then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 = _
    by_cases h1 : Y = X'
    · simp only [ite_eq_left h1, ite_eq_right (h1 ▸ hne), add_zero, hsq]
    · by_cases h2 : Y = X
      · simp only [ite_eq_right h1, ite_eq_left h2, zero_add, hsq]
      · simp only [ite_eq_right h1, ite_eq_right h2, add_zero, norm_zero, zero_pow two_ne_zero]
  have hacc (Y : Fin W → Bool) :
      classicalRun [⟨false, 0, [1, m]⟩] Y ∈ accepting W ↔
        (readBit Y 0 ^^ (readBit Y 1 && readBit Y m)) = true := by
    rw [mem_accepting (by omega), classicalRun_cons, classicalRun_nil,
      ← readBit_fin (classicalStep ⟨false, 0, [1, m]⟩ Y) ⟨0, by omega⟩, readBit_classicalStep]
    simp [show (0 : ℕ) < W by omega]
  rw [show ([⟨true, m, []⟩, ⟨false, 0, [1, m]⟩] : List GateCode) =
        [⟨true, m, []⟩] ++ [⟨false, 0, [1, m]⟩] from rfl,
    Circuit.ofCodes_append, Circuit.eval_append, Circuit.measureProb_eval_ofCodes htof_cl,
    Finset.sum_eq_add X' X hne
      (fun Y _ hY => by simp only [hnorm, ite_eq_right hY.1, ite_eq_right hY.2, add_zero, ite_self])
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h),
    hnorm X', hnorm X, ite_eq_left rfl, ite_eq_right hne, ite_eq_right hne.symm, ite_eq_left rfl,
    add_zero, zero_add, if_congr (hacc X') rfl rfl, if_congr (hacc X) rfl rfl]
  simp only [X', readBit_update, show (0 : ℕ) ≠ m by omega, show (1 : ℕ) ≠ m by omega,
    ↓reduceIte, X, readBit_inputState (show x.length ≤ W by omega), List.getD_eq_default x false hx]
  cases x.getD 0 false <;> cases x.getD 1 false <;> norm_num

/-- Non-vacuity and off-promise quantum boundary witness: `firstBitPromise` has non-empty yes,
no, and off-promise instances, belongs to `PromiseBQP encBits` via `firstBitBoundaryFamily`, and
that same family accepts the off-promise instance `[false, true]` with probability `1 / 2`,
strictly between `1 / 3` and `2 / 3`, so it witnesses no total language in `BQP encBits`. -/
private example :
    [true, false] ∈ firstBitPromise.yes ∧
    [false, false] ∈ firstBitPromise.no ∧
    [false, true] ∉ firstBitPromise.promise ∧
    firstBitPromise ∈ PromiseBQP encBits ∧
    firstBitPromiseᶜ ∈ PromiseBQP encBits ∧
    firstBitBoundaryFamily.acceptProb [false, true] = 1 / 2 ∧
    ∀ A : Set (List Bool), ¬ ∀ x,
      (x ∈ A → 2 / 3 ≤ firstBitBoundaryFamily.acceptProb (encBits x)) ∧
      (x ∉ A → firstBitBoundaryFamily.acceptProb (encBits x) ≤ 1 / 3) := by
  have hmem : firstBitPromise ∈ PromiseBQP encBits := by
    refine ⟨firstBitBoundaryFamily, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rw [encBits_apply, acceptProb_firstBitBoundaryFamily, hx.1, hx.2]
      norm_num
    · rw [encBits_apply, acceptProb_firstBitBoundaryFamily, hx.1, hx.2]
      norm_num
  have hoff : firstBitBoundaryFamily.acceptProb [false, true] = 1 / 2 := by
    rw [acceptProb_firstBitBoundaryFamily]
    simp
  refine ⟨by simp [firstBitPromise], by simp [firstBitPromise],
    by simp [firstBitPromise, PromiseProblem.promise], hmem,
    compl_mem_PromiseBQP_iff.mpr hmem, hoff, fun A hA => ?_⟩
  by_cases h : [false, true] ∈ A
  · have := (hA [false, true]).1 h
    rw [encBits_apply, hoff] at this
    linarith
  · have := (hA [false, true]).2 h
    rw [encBits_apply, hoff] at this
    linarith

/-- Gap boundary and negative witness: a small constant gap `(49 / 100, 51 / 100)` still places
`firstBitPromise` in `PromiseBQP encBits`, whereas a family accepting every input with probability
`1 / 2` fails the `PromiseBQP` acceptance bound on any problem with a yes-instance. -/
private example :
    firstBitPromise ∈ PromiseBQP encBits ∧
    ∀ F : UniformCircuitFamily, (∀ x, F.acceptProb x = 1 / 2) →
      ¬ ∀ x, (x ∈ firstBitPromise.yes → 2 / 3 ≤ F.acceptProb (encBits x)) ∧
        (x ∈ firstBitPromise.no → F.acceptProb (encBits x) ≤ 1 / 3) := by
  refine ⟨mem_PromiseBQP_of_gap (s := 49 / 100) (c := 51 / 100) (by norm_num)
    firstBitBoundaryFamily fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun F hF hsol => ?_⟩
  · rw [encBits_apply, acceptProb_firstBitBoundaryFamily, hx.1, hx.2]
    norm_num
  · rw [encBits_apply, acceptProb_firstBitBoundaryFamily, hx.1, hx.2]
    norm_num
  · have h := (hsol [true, false]).1 (by simp [firstBitPromise])
    rw [hF] at h
    linarith

end Examples

end Cslib.Complexity
