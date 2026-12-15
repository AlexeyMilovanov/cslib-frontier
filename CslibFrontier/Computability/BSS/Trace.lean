/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.RootCircuit
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symbolic rational tracing, circuit synthesis, and rational extraction for `AlgTree`

Develops the symbolic polynomial-fraction (`Cslib.BSS.SymRat`) engine, simultaneous arithmetic
circuit `Synthesis` along symbolic traces (reused by `CslibFrontier.Computability.BSS.OrderedTree`),
unified symbolic trace modulo any prime-ideal predicate `P` (`AlgTree.traceMod`), division-free
total-degree bounds, and generic-path / Schwartz–Zippel rational extraction over arbitrary infinite
and large finite fields ([Strassen1973b; Burgisser2000]).

## Main definitions

* `Cslib.BSS.SymRat`, `Cslib.BSS.AlgArg.symRat`, `Cslib.BSS.AlgOp.symRat`,
  `Cslib.BSS.SymRat.appendOpStep`, `Cslib.BSS.RatValsMatch`: formal polynomial fractions and
  concrete/symbolic matching invariant.
* `Cslib.BSS.bssEvalFn`, `Cslib.BSS.bssTraceStateSet`: shared polynomial-synthesis state set along
  symbolic traces.
* `Cslib.BSS.AlgTraceResult`, `Cslib.BSS.AlgTree.traceModFrom`, `Cslib.BSS.AlgTree.traceMod`,
  `Cslib.BSS.AlgTree.genericTrace`: symbolic trace modulo any prime-like vanishing predicate `P`.

## Main results

* `Cslib.BSS.AlgTree.traceMod_invariants`, `Cslib.BSS.AlgTree.traceMod_eval_sound`,
  `Cslib.BSS.AlgTree.synthesis_traceModFrom`: unified prime-ideal trace soundness and simultaneous
  `5 * T.depth` circuit synthesis bounds.
* `Cslib.BSS.AlgTree.traceModFrom_divFree_totalDegree_le`: division-free `2 ^ mulDepth` degree
  bound on traced zero-tests.
* `Cslib.BSS.AlgTree.genericTrace_extract`: shared generic-path rational extraction with degree and
  circuit-size bounds.
* `Cslib.BSS.AlgTree.exists_rational_repr_of_infinite`: generic-path rational extraction over every
  infinite field (`HasCircuit` size `≤ 5 * T.depth + 3`, zero uncountability required).
* `Cslib.BSS.AlgTree.exists_rational_repr_of_card_gt`: quantitative Schwartz–Zippel rational
  extraction over finite fields when `(T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K`.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Finset

universe u

/-! ### Shared symbolic rational fractions -/

/-- A formal polynomial fraction `num / den` in `MvPolynomial σ K`. -/
structure SymRat (K : Type u) (σ : Type*) [CommSemiring K] where
  /-- Numerator polynomial. -/
  num : MvPolynomial σ K
  /-- Denominator polynomial. -/
  den : MvPolynomial σ K

/-- Symbolic fraction of a scoped operand given the tuple of previously computed symbolic
fractions. -/
@[expose] noncomputable def AlgArg.symRat {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) : AlgArg K σ k → SymRat K σ
  | .input i => ⟨X i, 1⟩
  | .const c => ⟨C c, 1⟩
  | .val j => vals j

/-- Symbolic fraction of an input operand is `X i / 1`. -/
@[simp, scoped grind =]
theorem AlgArg.symRat_input {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (i : σ) :
    (AlgArg.input i : AlgArg K σ k).symRat vals = ⟨X i, 1⟩ := rfl

/-- Symbolic fraction of a constant operand is `C c / 1`. -/
@[simp, scoped grind =]
theorem AlgArg.symRat_const {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (c : K) :
    (AlgArg.const c : AlgArg K σ k).symRat vals = ⟨C c, 1⟩ := rfl

/-- Symbolic fraction of a computed-value operand is `vals j`. -/
@[simp, scoped grind =]
theorem AlgArg.symRat_val {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (j : Fin k) :
    (AlgArg.val j : AlgArg K σ k).symRat vals = vals j := rfl

/-- Symbolic fraction operation on two formal fractions. -/
@[expose] noncomputable def AlgOp.symRat {K : Type u} [CommRing K] {σ : Type*} :
    AlgOp → SymRat K σ → SymRat K σ → SymRat K σ
  | .add, fa, fb => ⟨fa.num * fb.den + fb.num * fa.den, fa.den * fb.den⟩
  | .sub, fa, fb => ⟨fa.num * fb.den - fb.num * fa.den, fa.den * fb.den⟩
  | .mul, fa, fb => ⟨fa.num * fb.num, fa.den * fb.den⟩
  | .div, fa, fb => ⟨fa.num * fb.den, fa.den * fb.num⟩

/-- Append the symbolic fraction computed by `op` on operands `a, b` to `vals`. -/
noncomputable abbrev SymRat.appendOpStep {K : Type u} [CommRing K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (op : AlgOp) (a b : AlgArg K σ k) : Fin (k + 1) → SymRat K σ :=
  Fin.snoc vals (op.symRat (a.symRat vals) (b.symRat vals))

/-- Predicate stating that concrete values `cvals` match symbolic fractions `svals` at `x` with
every denominator nonzero at `x`. -/
@[expose] def RatValsMatch {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    (x : σ → K) (svals : Fin k → SymRat K σ) (cvals : Fin k → K) : Prop :=
  ∀ j : Fin k, eval x (svals j).den ≠ 0 ∧ cvals j = eval x (svals j).num / eval x (svals j).den

/-- Empty symbolic and concrete value tuples match vacuously. -/
theorem ratValsMatch_nil {K : Type u} [Field K] {σ : Type*} (x : σ → K) :
    RatValsMatch x Fin.elim0 Fin.elim0 :=
  fun j => j.elim0

/-- Evaluating any scoped operand under matching symbolic/concrete environments yields a nonzero
denominator and exact fraction value. -/
theorem eval_algArg_of_ratValsMatch {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) (a : AlgArg K σ k) :
    eval x (a.symRat svals).den ≠ 0 ∧
      a.eval x cvals = eval x (a.symRat svals).num / eval x (a.symRat svals).den := by
  cases a with
  | input i => simp
  | const c => simp
  | val j => exact hm j

/-- Extending matching symbolic and concrete value tuples by a matching element preserves
`RatValsMatch`. -/
theorem ratValsMatch_append {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) {fr : SymRat K σ} {r : K}
    (hden : eval x fr.den ≠ 0) (hr : r = eval x fr.num / eval x fr.den) :
    RatValsMatch x (Fin.snoc svals fr) (Fin.snoc cvals r) :=
  Fin.lastCases (by simpa using ⟨hden, hr⟩) (fun j => by simpa using hm j)

/-- Shared step soundness for `add`, `sub`, `mul` on `RatValsMatch`. -/
theorem ratValsMatch_step_nondiv {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) (op : AlgOp) (hop : op ≠ .div) (a b : AlgArg K σ k) :
    let fa := a.symRat svals
    let fb := b.symRat svals
    let fr := op.symRat fa fb
    let v : K := match op with
      | .add => a.eval x cvals + b.eval x cvals
      | .sub => a.eval x cvals - b.eval x cvals
      | .mul => a.eval x cvals * b.eval x cvals
      | .div => 0
    RatValsMatch x (Fin.snoc svals fr) (Fin.snoc cvals v) := by
  obtain ⟨hda, ha⟩ := eval_algArg_of_ratValsMatch hm a
  obtain ⟨hdb, hb⟩ := eval_algArg_of_ratValsMatch hm b
  cases op with
  | add =>
    refine ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hdb) ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb, map_add, map_mul, map_mul, map_mul]
    field_simp [hda, hdb]
  | sub =>
    refine ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hdb) ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb, map_sub, map_mul, map_mul, map_mul]
    field_simp [hda, hdb]
  | mul =>
    refine ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hdb) ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb, map_mul, map_mul]
    field_simp [hda, hdb]
  | div => exact absurd rfl hop

/-- Shared step soundness for `div` on `RatValsMatch` when the divisor numerator is nonzero at `x`.
-/
theorem ratValsMatch_step_div {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) (a b : AlgArg K σ k)
    (hbnum : eval x (b.symRat svals).num ≠ 0) :
    b.eval x cvals ≠ 0 ∧
      RatValsMatch x (Fin.snoc svals (AlgOp.div.symRat (a.symRat svals) (b.symRat svals)))
        (Fin.snoc cvals (a.eval x cvals / b.eval x cvals)) := by
  obtain ⟨hda, ha⟩ := eval_algArg_of_ratValsMatch hm a
  obtain ⟨hdb, hb⟩ := eval_algArg_of_ratValsMatch hm b
  refine ⟨by rw [hb]; exact div_ne_zero hbnum hdb,
    ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hbnum) ?_⟩
  dsimp only [AlgOp.symRat]
  rw [ha, hb, map_mul, map_mul]
  field_simp [hda, hdb, hbnum]

/-- Denominator non-membership in a prime-like predicate `P` (where `¬ P 1`) for `a.symRat vals`. -/
theorem algArg_symRat_den_not_P {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1)
    {vals : Fin k → SymRat K σ} (hvals : ∀ j, ¬ P (vals j).den) (a : AlgArg K σ k) :
    ¬ P (a.symRat vals).den := by
  cases a with
  | input _ | const _ => exact hP1
  | val j => exact hvals j

/-- Shared non-division step invariant for `¬ P (vals j).den` across `traceMod` and
`lexTraceMod`. -/
theorem symRat_nondiv_den_not_P {K : Type u} [CommRing K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    {vals : Fin k → SymRat K σ} (hvals : ∀ j, ¬ P (vals j).den)
    (op : AlgOp) (hop : op ≠ .div) (a b : AlgArg K σ k) :
    ∀ j, ¬ P (SymRat.appendOpStep vals op a b j).den :=
  Fin.lastCases (by
    simp only [SymRat.appendOpStep, Fin.snoc_last]
    have hden : (op.symRat (a.symRat vals) (b.symRat vals)).den =
        (a.symRat vals).den * (b.symRat vals).den := by
      cases op with
      | add | sub | mul => rfl
      | div => exact absurd rfl hop
    rw [hden]
    intro h
    exact (hPmul _ _ h).elim (algArg_symRat_den_not_P hP1 hvals a)
      (algArg_symRat_den_not_P hP1 hvals b))
    (fun j => by simpa [SymRat.appendOpStep] using hvals j)

/-- Shared division-free operand degree bound (reused by `AlgTree` and `OrderedTree`). -/
theorem divFree_symRat_arg {K : Type u} [CommSemiring K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d) (a : AlgArg K σ m) :
    (a.symRat vals).den = 1 ∧ (a.symRat vals).num.totalDegree ≤ 2 ^ d := by
  cases a with
  | input i =>
    exact ⟨rfl, (MvPolynomial.totalDegree_X_le i).trans (Nat.one_le_pow d 2 (by decide))⟩
  | const _ => exact ⟨rfl, by simp⟩
  | val j => exact hvals j

/-- Shared division-free step degree preservation for `.add` and `.sub`. -/
theorem divFree_symRat_step_add_sub {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (op : AlgOp) (hop : op = .add ∨ op = .sub) (a b : AlgArg K σ m) :
    ∀ j, (SymRat.appendOpStep vals op a b j).den = 1 ∧
      (SymRat.appendOpStep vals op a b j).num.totalDegree ≤ 2 ^ d :=
  Fin.lastCases (by
    simp only [SymRat.appendOpStep, Fin.snoc_last]
    have ha := divFree_symRat_arg hvals a
    have hb := divFree_symRat_arg hvals b
    rcases hop with rfl | rfl
    · rw [AlgOp.symRat, ha.1, hb.1, mul_one, mul_one]
      exact ⟨one_mul 1, (totalDegree_add _ _).trans (max_le ha.2 hb.2)⟩
    · rw [AlgOp.symRat, ha.1, hb.1, mul_one, mul_one]
      exact ⟨one_mul 1, (totalDegree_sub _ _).trans (max_le ha.2 hb.2)⟩)
    (fun j => by simpa [SymRat.appendOpStep] using hvals j)

/-- Shared division-free step degree bound for `.mul` (doubling the exponent `d ↦ d + 1`). -/
theorem divFree_symRat_step_mul {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (a b : AlgArg K σ m) :
    ∀ j, (SymRat.appendOpStep vals .mul a b j).den = 1 ∧
      (SymRat.appendOpStep vals .mul a b j).num.totalDegree ≤ 2 ^ (d + 1) := by
  have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp only [SymRat.appendOpStep, Fin.snoc_last]
    have ha := divFree_symRat_arg hvals a
    have hb := divFree_symRat_arg hvals b
    rw [AlgOp.symRat, ha.1, hb.1, mul_one, pow_succ, mul_two]
    exact ⟨rfl, (totalDegree_mul _ _).trans (Nat.add_le_add ha.2 hb.2)⟩
  · simp only [SymRat.appendOpStep, Fin.snoc_castSucc]
    exact ⟨(hvals j).1, (hvals j).2.trans hle⟩

/-! ### Reusable simultaneous `Synthesis` engine along symbolic traces -/

section RatSynthesis

variable {K : Type u} [CommRing K]

/-- Lift a polynomial `p : MvPolynomial (Fin n) K` to its `aeval` function. -/
@[expose] noncomputable def bssEvalFn {n : ℕ} (p : MvPolynomial (Fin n) K) :
    (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
  fun y => aeval y p

/-- `bssEvalFn` on variable `X i` is coordinate projection. -/
theorem bssEvalFn_X {n : ℕ} (i : Fin n) :
    bssEvalFn (X i : MvPolynomial (Fin n) K) = fun y => y i :=
  funext fun y => aeval_X y i

/-- `bssEvalFn` on scalar `C c` is the constant function `C c`. -/
theorem bssEvalFn_C {n : ℕ} (c : K) :
    bssEvalFn (C c : MvPolynomial (Fin n) K) = fun _ => C c :=
  funext fun y => aeval_C y c

/-- `bssEvalFn` distributes over addition. -/
theorem bssEvalFn_add {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p + q) = fun y => bssEvalFn p y + bssEvalFn q y :=
  funext fun y => map_add (aeval y) p q

/-- `bssEvalFn` distributes over multiplication. -/
theorem bssEvalFn_mul {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p * q) = fun y => bssEvalFn p y * bssEvalFn q y :=
  funext fun y => map_mul (aeval y) p q

/-- `bssEvalFn` expands subtraction using `C (-1)`. -/
theorem bssEvalFn_sub {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p - q) = fun y => bssEvalFn p y + C (-1 : K) * bssEvalFn q y := by
  funext y
  simp only [bssEvalFn, map_sub, map_neg, map_one]
  ring

/-- Available polynomial functions from inputs, `{1, -1, B}`, all numerators/denominators of
`vals`, and all zero-test polynomials `Es`, renamed along `e : σ ≃ Fin n`. Shared across
`AlgTree` and `OrderedTree`. -/
@[expose] noncomputable def bssTraceStateSet {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K) :=
  inputs n ∪
    {bssEvalFn (C (1 : K)), bssEvalFn (C (-1 : K)), bssEvalFn (rename e B)} ∪
    {g | ∃ j : Fin m, g = bssEvalFn (rename e (vals j).num) ∨
      g = bssEvalFn (rename e (vals j).den)} ∪
    {g | ∃ E ∈ Es, g = bssEvalFn (rename e E)}

/-- `C 1` lies in every `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_one {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (C (1 : K)) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert _ _)))

/-- `C (-1)` lies in every `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_neg_one {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (C (-1 : K)) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

/-- The guard polynomial `B` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_B {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (rename e B) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))

/-- Every numerator `(vals j).num` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_num {σ : Type*} {n m : ℕ} {e : σ ≃ Fin n}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    (j : Fin m) :
    bssEvalFn (rename e (vals j).num) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inr ⟨j, Or.inl rfl⟩)

/-- Every denominator `(vals j).den` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_den {σ : Type*} {n m : ℕ} {e : σ ≃ Fin n}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    (j : Fin m) :
    bssEvalFn (rename e (vals j).den) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inr ⟨j, Or.inr rfl⟩)

/-- Every zero-test polynomial `E ∈ Es` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_zeroTest {σ : Type*} {n m : ℕ} {e : σ ≃ Fin n}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {E : MvPolynomial σ K} (hE : E ∈ Es) :
    bssEvalFn (rename e E) ∈ bssTraceStateSet e vals B Es :=
  Or.inr ⟨E, hE, rfl⟩

/-- Synthesize the initial trace state `{1, -1}` from `inputs n` in `2` gates. -/
theorem synthesis_initial_bssTraceStateSet {σ : Type*} {n : ℕ} (e : σ ≃ Fin n) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet e (Fin.elim0 : Fin 0 → SymRat K σ) 1 []) 2 := by
  have h1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn (C (1 : K))} 1 := by
    rw [bssEvalFn_C]
    exact Synthesis.arith_const (constant := C) (1 : K)
  have hm1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn (C (-1 : K))} 1 := by
    rw [bssEvalFn_C]
    exact Synthesis.arith_const (constant := C) (-1 : K)
  refine ((Synthesis.of_subset Set.Subset.rfl).union (h1.union hm1)).mono Set.Subset.rfl ?_
    (by omega)
  intro g hg
  rcases hg with ((h | h) | ⟨j, _⟩) | ⟨_, h, _⟩
  · exact Or.inl h
  · rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have h1eq : rename e (1 : MvPolynomial σ K) = C (1 : K) := by rw [map_one, C_1]
      rw [h1eq]
      exact Or.inr (Or.inl rfl)
  · exact j.elim0
  · exact absurd h List.not_mem_nil

private theorem synthesis_bssMul {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K} (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p * q)} 1 := by
  rw [bssEvalFn_mul]
  exact Synthesis.arith_mul hp hq

private theorem synthesis_bssAdd {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K} (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p + q)} 1 := by
  rw [bssEvalFn_add]
  exact Synthesis.arith_add hp hq

private theorem synthesis_bssSub {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K}
    (hm1 : bssEvalFn (C (-1 : K)) ∈ S) (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p - q)} 2 := by
  have hneg : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (C (-1 : K) * q)} 1 :=
    synthesis_bssMul hm1 hq
  have hadd : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (S ∪ {bssEvalFn (C (-1 : K) * q)}) {bssEvalFn (p + C (-1 : K) * q)} 1 :=
    synthesis_bssAdd (Set.mem_union_left _ hp) (Set.mem_union_right _ rfl)
  refine (hneg.trans hadd).mono Set.Subset.rfl ?_ (by omega)
  intro g hg
  rcases hg with rfl
  simp only [Set.mem_singleton_iff]
  rw [bssEvalFn_sub, bssEvalFn_add, bssEvalFn_mul, bssEvalFn_C]

private theorem synthesis_bssTraceArg {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a : AlgArg K σ m) :
    (bssEvalFn (rename e (a.symRat vals).num) ∈ bssTraceStateSet e vals B Es ∧
      bssEvalFn (rename e (a.symRat vals).den) ∈ bssTraceStateSet e vals B Es) ∨
    ((a.symRat vals).den = 1 ∧
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (a.symRat vals).num)} 1) := by
  cases a with
  | input i =>
    left
    refine ⟨?_, ?_⟩
    · simp only [AlgArg.symRat_input, rename_X, bssEvalFn_X]
      exact Or.inl (Or.inl (Or.inl ⟨e i, rfl⟩))
    · rw [AlgArg.symRat_input, map_one, ← C_1]
      exact mem_bssTraceStateSet_one e vals B Es
  | const c =>
    right
    refine ⟨rfl, ?_⟩
    simpa only [AlgArg.symRat_const, rename_C, bssEvalFn_C] using
      Synthesis.arith_const (constant := C) (n := n) c
  | val j =>
    exact Or.inl ⟨mem_bssTraceStateSet_num j, mem_bssTraceStateSet_den j⟩

/-- Synthesize both the numerator and denominator of any scoped operand `a` in at most `1` gate. -/
theorem synthesis_bssTraceArg_le_one {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e (a.symRat vals).num), bssEvalFn (rename e (a.symRat vals).den)} 1 := by
  rcases synthesis_bssTraceArg e vals B Es a with ⟨hn, hd⟩ | ⟨hd1, hsyn⟩
  · exact (Synthesis.of_subset (by rintro g (rfl | rfl) <;> assumption)).mono
      Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
  · have hdmem : bssEvalFn (rename e (a.symRat vals).den) ∈ bssTraceStateSet e vals B Es := by
      rw [hd1, map_one, ← C_1]
      exact mem_bssTraceStateSet_one e vals B Es
    refine (hsyn.union (Synthesis.of_mem hdmem)).mono Set.Subset.rfl ?_ (by omega)
    rintro g (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem bssTraceStateSet_append_subset {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (fr : SymRat K σ) (B : MvPolynomial σ K)
    (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e (Fin.snoc vals fr) B Es ⊆
      bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} := by
  rintro g (((h | h) | ⟨j, hj⟩) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · refine Fin.lastCases ?_ (fun j' => ?_) j hj
    · intro hj'
      simp only [Fin.snoc_last] at hj'
      exact Or.inr hj'
    · intro hj'
      simp only [Fin.snoc_castSucc] at hj'
      exact Or.inl (Or.inl (Or.inr ⟨j', hj'⟩))
  · exact Or.inl (Or.inr h)

private theorem bssTraceStateSet_cons_Es_subset {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B E : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e vals B (E :: Es) ⊆
      bssTraceStateSet e vals B Es ∪ {bssEvalFn (rename e E)} := by
  rintro g (((h | h) | h) | ⟨E', hE', rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · rcases List.mem_cons.mp hE' with rfl | hE'
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨E', hE', rfl⟩)

private theorem bssTraceStateSet_update_B_subset {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B B' : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e vals B' Es ⊆
      bssTraceStateSet e vals B Es ∪ {bssEvalFn (rename e B')} := by
  rintro g (((h | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · rcases h with rfl | rfl | rfl
    · exact Or.inl (mem_bssTraceStateSet_one e vals B Es)
    · exact Or.inl (mem_bssTraceStateSet_neg_one e vals B Es)
    · exact Or.inr rfl
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)

private theorem bssTraceStateSet_append_update_B_subset {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (fr : SymRat K σ) (B B' : MvPolynomial σ K)
    (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e (Fin.snoc vals fr) B' Es ⊆
      bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den), bssEvalFn (rename e B')} := by
  intro g hg
  rcases bssTraceStateSet_append_subset e vals fr B' Es hg with h | h
  · rcases bssTraceStateSet_update_B_subset e vals B B' Es h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr h'))
  · rcases h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

private theorem synthesis_bssTraceStep_linear {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ m)
    (op₁ : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K)
    (op₂ : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K)
    (hop : ∀ p q, rename e (op₁ p q) = op₂ (rename e p) (rename e q))
    (k : ℕ) (hk : k ≤ 2)
    (hcomb : ∀ {S} {p q : MvPolynomial (Fin n) K},
      bssEvalFn (C (-1 : K)) ∈ S → bssEvalFn p ∈ S → bssEvalFn q ∈ S →
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn (op₂ p q)} k) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    let fr : SymRat K σ := ⟨op₁ (fa.num * fb.den) (fb.num * fa.den), fa.den * fb.den⟩
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) (bssTraceStateSet e (Fin.snoc vals fr) B Es) 5 := by
  intro fa fb fr
  have hm1 : bssEvalFn (C (-1 : K)) ∈ bssTraceStateSet e vals B Es :=
    mem_bssTraceStateSet_neg_one e vals B Es
  have hfr : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 5 := by
    have hnum_eq : rename e fr.num =
        op₂ (rename e fa.num * rename e fb.den) (rename e fb.num * rename e fa.den) := by
      simp only [fr, hop, map_mul]
    have hden_eq : rename e fr.den = rename e fa.den * rename e fb.den := by
      simp only [fr, map_mul]
    have hjoin : ∀ {c₁ c₂ : ℕ},
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es) {bssEvalFn (rename e fr.num)} c₁ →
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es) {bssEvalFn (rename e fr.den)} c₂ →
        c₁ + c₂ ≤ 5 →
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es)
          {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 5 :=
      fun hn hd hle => (hn.union hd).mono Set.Subset.rfl (fun _ h => h.imp id id) hle
    rcases synthesis_bssTraceArg e vals B Es a with ⟨han, had⟩ | ⟨had1, hasyn⟩ <;>
    rcases synthesis_bssTraceArg e vals B Es b with ⟨hbn, hbd⟩ | ⟨hbd1, hbsyn⟩
    · exact hjoin
        (hnum_eq.symm ▸ ((synthesis_bssMul han hbd).union (synthesis_bssMul hbn had)).trans
          (hcomb (Set.mem_union_left _ hm1) (Set.mem_union_right _ (Or.inl rfl))
            (Set.mem_union_right _ (Or.inr rfl))))
        (hden_eq.symm ▸ synthesis_bssMul had hbd) (by omega)
    · exact hjoin
        (by rw [hnum_eq, hbd1, map_one, mul_one]
            exact hbsyn.trans ((synthesis_bssMul (Set.mem_union_right _ rfl)
              (Set.mem_union_left _ had)).trans (hcomb
                (Set.mem_union_left _ (Set.mem_union_left _ hm1))
                (Set.mem_union_left _ (Set.mem_union_left _ han))
                (Set.mem_union_right _ rfl))))
        (by rw [hden_eq, hbd1, map_one, mul_one]; exact Synthesis.of_mem had) (by omega)
    · exact hjoin
        (by rw [hnum_eq, had1, map_one, mul_one]
            exact hasyn.trans ((synthesis_bssMul (Set.mem_union_right _ rfl)
              (Set.mem_union_left _ hbd)).trans (hcomb
                (Set.mem_union_left _ (Set.mem_union_left _ hm1))
                (Set.mem_union_right _ rfl)
                (Set.mem_union_left _ (Set.mem_union_left _ hbn)))))
        (by rw [hden_eq, had1, map_one, one_mul]; exact Synthesis.of_mem hbd) (by omega)
    · exact hjoin
        (by rw [hnum_eq, had1, hbd1, map_one, mul_one, mul_one]
            exact (hasyn.union hbsyn).trans (hcomb (Set.mem_union_left _ hm1)
              (Set.mem_union_right _ (Or.inl rfl)) (Set.mem_union_right _ (Or.inr rfl))))
        (by rw [hden_eq, had1, hbd1, map_one, mul_one, ← C_1]
            exact Synthesis.of_mem (mem_bssTraceStateSet_one e vals B Es)) (by omega)
  exact ((Synthesis.of_subset Set.Subset.rfl).union hfr).mono Set.Subset.rfl
    (bssTraceStateSet_append_subset e vals fr B Es) (by omega)

private theorem synthesis_bssTracePair_mul {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ m) (isDiv : Bool) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    let fr := (if isDiv then AlgOp.div else AlgOp.mul).symRat fa fb
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 4 := by
  intro fa fb fr
  have hargs := (synthesis_bssTraceArg_le_one e vals B Es a).union
    (synthesis_bssTraceArg_le_one e vals B Es b)
  let S' := bssTraceStateSet e vals B Es ∪
    ({bssEvalFn (rename e fa.num), bssEvalFn (rename e fa.den)} ∪
      {bssEvalFn (rename e fb.num), bssEvalFn (rename e fb.den)})
  have ha_num : bssEvalFn (rename e fa.num) ∈ S' := Set.mem_union_right _ (Or.inl (Or.inl rfl))
  have ha_den : bssEvalFn (rename e fa.den) ∈ S' := Set.mem_union_right _ (Or.inl (Or.inr rfl))
  have hb_num : bssEvalFn (rename e fb.num) ∈ S' := Set.mem_union_right _ (Or.inr (Or.inl rfl))
  have hb_den : bssEvalFn (rename e fb.den) ∈ S' := Set.mem_union_right _ (Or.inr (Or.inr rfl))
  have hmulPair {p₁ q₁ p₂ q₂ : MvPolynomial σ K}
      (hp₁ : bssEvalFn (rename e p₁) ∈ S') (hq₁ : bssEvalFn (rename e q₁) ∈ S')
      (hp₂ : bssEvalFn (rename e p₂) ∈ S') (hq₂ : bssEvalFn (rename e q₂) ∈ S')
      (hnum : fr.num = p₁ * q₁) (hden : fr.den = p₂ * q₂) :
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 2 := by
    refine ((synthesis_bssMul hp₁ hq₁).union (synthesis_bssMul hp₂ hq₂)).mono
      Set.Subset.rfl ?_ le_rfl
    rintro g (rfl | rfl)
    · exact Or.inl (by simp [hnum, map_mul])
    · exact Or.inr (by simp [hden, map_mul])
  have hpair : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 2 := by
    cases isDiv with
    | false => exact hmulPair ha_num hb_num ha_den hb_den rfl rfl
    | true => exact hmulPair ha_num hb_den ha_den hb_num rfl rfl
  exact (hargs.trans hpair).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesize any single `AlgOp` step on `bssTraceStateSet` (leaving `B` and `Es` unchanged) in at
most `5` gates. Reused across `AlgTree` and `OrderedTree`. -/
theorem synthesis_bssTraceStep_op {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (op : AlgOp) (a b : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e (SymRat.appendOpStep vals op a b) B Es) 5 := by
  cases op with
  | add =>
    exact synthesis_bssTraceStep_linear e vals B Es a b (· + ·) (· + ·)
      (fun p q => map_add (rename e) p q) 1 (by omega) (fun _ hp hq => synthesis_bssAdd hp hq)
  | sub =>
    exact synthesis_bssTraceStep_linear e vals B Es a b (· - ·) (· - ·)
      (fun p q => map_sub (rename e) p q) 2 le_rfl (fun hm1 hp hq => synthesis_bssSub hm1 hp hq)
  | mul =>
    exact ((Synthesis.of_subset Set.Subset.rfl).union
      (synthesis_bssTracePair_mul e vals B Es a b false)).mono Set.Subset.rfl
      (bssTraceStateSet_append_subset e vals _ B Es) (by omega)
  | div =>
    exact ((Synthesis.of_subset Set.Subset.rfl).union
      (synthesis_bssTracePair_mul e vals B Es a b true)).mono Set.Subset.rfl
      (bssTraceStateSet_append_subset e vals _ B Es) (by omega)

/-- Compose one `AlgOp` step on `bssTraceStateSet` with a downstream synthesis continuation
(reused in `OrderedTree`). -/
theorem synthesis_bssTraceCompOp {σ : Type*} {n m c : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (op : AlgOp) (a b : AlgArg K σ m)
    {T : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (hnext : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e (SymRat.appendOpStep vals op a b) B Es) T c) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) T (5 + c) :=
  (synthesis_bssTraceStep_op e vals B Es op a b).trans
    (hnext.mono Set.subset_union_right Set.Subset.rfl le_rfl)

/-- Synthesize one non-vanishing `.div` step together with `B * fb.num` in at most `5` gates. -/
theorem synthesis_bssTraceStep_div_guard {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ m) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e (Fin.snoc vals (AlgOp.div.symRat fa fb)) (B * fb.num) Es) 5 := by
  intro fa fb
  set fr := AlgOp.div.symRat fa fb
  let S' := bssTraceStateSet e vals B Es ∪
    ({bssEvalFn (rename e fa.num), bssEvalFn (rename e fa.den)} ∪
      {bssEvalFn (rename e fb.num), bssEvalFn (rename e fb.den)})
  have hB' : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den),
        bssEvalFn (rename e (B * fb.num))} 3 := by
    have hm1 := synthesis_bssMul (K := K) (S := S') (Set.mem_union_right _ (Or.inl (Or.inl rfl)))
      (Set.mem_union_right _ (Or.inr (Or.inr rfl)))
    have hm2 := synthesis_bssMul (K := K) (S := S') (Set.mem_union_right _ (Or.inl (Or.inr rfl)))
      (Set.mem_union_right _ (Or.inr (Or.inl rfl)))
    have hm3 := synthesis_bssMul (K := K) (S := S')
      (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es))
      (Set.mem_union_right _ (Or.inr (Or.inl rfl)))
    refine ((hm1.union hm2).union hm3).mono Set.Subset.rfl ?_ (by omega)
    rintro g (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (by simp [fr, AlgOp.symRat, map_mul]))
    · exact Or.inl (Or.inr (by simp [fr, AlgOp.symRat, map_mul]))
    · exact Or.inr (by simp [map_mul])
  have hnew := ((synthesis_bssTraceArg_le_one e vals B Es a).union
    (synthesis_bssTraceArg_le_one e vals B Es b)).trans hB'
  exact ((Synthesis.of_subset Set.Subset.rfl).union hnew).mono Set.Subset.rfl
    (bssTraceStateSet_append_update_B_subset e vals fr B (B * fb.num) Es) (by omega)

/-- Record a tested numerator `(v.symRat vals).num` into `Es` in at most `1` gate. -/
theorem synthesis_bssTraceStep_cons_Es {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (v : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e vals B ((v.symRat vals).num :: Es)) 1 := by
  have hv : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (v.symRat vals).num)} 1 :=
    (synthesis_bssTraceArg_le_one e vals B Es v).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr (Or.inl rfl)) le_rfl
  exact ((Synthesis.of_subset Set.Subset.rfl).union hv).mono Set.Subset.rfl
    (bssTraceStateSet_cons_Es_subset e vals B (v.symRat vals).num Es) (by omega)

/-- Multiply a tested numerator `(v.symRat vals).num` into the guard `B` in at most `2` gates. -/
theorem synthesis_bssTraceStep_update_B {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (v : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e vals (B * (v.symRat vals).num) Es) 2 := by
  have hv := synthesis_bssTraceArg_le_one e vals B Es v
  have hmul : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e (v.symRat vals).num), bssEvalFn (rename e (v.symRat vals).den)})
      {bssEvalFn (rename e (B * (v.symRat vals).num))} 1 := by
    simp only [map_mul]
    exact synthesis_bssMul (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es))
      (Set.mem_union_right _ (Or.inl rfl))
  have hB' : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (B * (v.symRat vals).num))} 2 :=
    (hv.trans hmul).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  exact ((Synthesis.of_subset Set.Subset.rfl).union hB').mono Set.Subset.rfl
    (bssTraceStateSet_update_B_subset e vals B (B * (v.symRat vals).num) Es) (by omega)

/-- Convert a `Synthesis` of `{bssEvalFn P}` from `inputs n` directly into `HasCircuit P cost`. -/
theorem hasCircuit_of_synthesis_bssEvalFn {n : ℕ} {P : MvPolynomial (Fin n) K} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn P} cost) :
    HasCircuit P cost := by
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_polynomial
  exact ⟨c, by simpa only [bssEvalFn, aeval_X_left_apply] using hc, hsize⟩

/-- Extract `HasCircuit` bounds for numerator and denominator of `a.symRat vals` given a synthesis
of `bssTraceStateSet (Equiv.refl (Fin n)) vals B Es` in `cost` gates. -/
theorem hasCircuit_symRat_of_synthesis_traceStateSet {n m : ℕ}
    {vals : Fin m → SymRat K (Fin n)} {B : MvPolynomial (Fin n) K}
    {Es : List (MvPolynomial (Fin n) K)} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet (Equiv.refl (Fin n)) vals B Es) cost)
    (a : AlgArg K (Fin n) m) :
    HasCircuit (a.symRat vals).num (cost + 1) ∧ HasCircuit (a.symRat vals).den (cost + 1) := by
  have harg := synthesis_bssTraceArg_le_one (Equiv.refl (Fin n)) vals B Es a
  have hfull := hsyn.trans (harg.mono Set.subset_union_right Set.Subset.rfl le_rfl)
  have hextract {p : MvPolynomial (Fin n) K}
      (hp : bssEvalFn (rename (Equiv.refl (Fin n)) p) ∈
        ({bssEvalFn (rename (Equiv.refl (Fin n)) (a.symRat vals).num),
          bssEvalFn (rename (Equiv.refl (Fin n)) (a.symRat vals).den)} : Set _)) :
      HasCircuit p (cost + 1) := by
    have h := hfull.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hp) le_rfl
    exact hasCircuit_of_synthesis_bssEvalFn
      (by simpa only [Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply] using h)
  exact ⟨hextract (Or.inl rfl), hextract (Or.inr rfl)⟩

/-- Extract a `HasCircuit` bound for any `E ∈ Es` from a synthesis of
`bssTraceStateSet (Equiv.refl (Fin n)) vals B Es`. -/
theorem hasCircuit_zeroTest_of_synthesis_traceStateSet {n m : ℕ}
    {vals : Fin m → SymRat K (Fin n)} {B : MvPolynomial (Fin n) K}
    {Es : List (MvPolynomial (Fin n) K)} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet (Equiv.refl (Fin n)) vals B Es) cost)
    {E : MvPolynomial (Fin n) K} (hE : E ∈ Es) :
    HasCircuit E cost := by
  have h := hsyn.mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr (mem_bssTraceStateSet_zeroTest hE)) le_rfl
  exact hasCircuit_of_synthesis_bssEvalFn
    (by simpa only [Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply] using h)

end RatSynthesis

/-! ### Unified symbolic trace modulo a prime predicate `P` and rational extraction -/

/-- Result of tracing an equality-branching `AlgTree` symbolically modulo a polynomial vanishing
predicate `P` (including `AlgTree.genericTrace` at `P p := p = 0`). -/
structure AlgTraceResult (K : Type u) (σ : Type*) (α : ℕ → Type*) [CommSemiring K] where
  /-- Number of symbolic values computed along the traced path. -/
  len : ℕ
  /-- Leaf outcome reached along the traced path (`none` indicates division by zero modulo `P`). -/
  outcome : Option (α len)
  /-- Symbolic rational fractions computed along the traced path. -/
  vals : Fin len → SymRat K σ
  /-- Product of all `¬ P` divisor numerators and `no`-branch tested numerators along the path. -/
  denomProd : MvPolynomial σ K
  /-- Numerators satisfying `P` encountered along the path (including the divisor numerator if
  `outcome = none`). -/
  zeroTests : List (MvPolynomial σ K)

/-- Trace an equality-branching `AlgTree` symbolically modulo a predicate `P`: take `yes` at
`.branch .zero` iff `P fv.num`, and abort at `.comp .div` iff `P fb.num`. -/
noncomputable def AlgTree.traceModFrom {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    (P : MvPolynomial σ K → Prop) :
    {m : ℕ} → (Fin m → SymRat K σ) → MvPolynomial σ K → List (MvPolynomial σ K) →
      AlgTree K σ α EqBranch m → AlgTraceResult K σ α
  | m, vals, B, Es, .leaf out => ⟨m, some out, vals, B, Es⟩
  | _, vals, B, Es, .comp .add a b next =>
      next.traceModFrom P (SymRat.appendOpStep vals .add a b) B Es
  | _, vals, B, Es, .comp .sub a b next =>
      next.traceModFrom P (SymRat.appendOpStep vals .sub a b) B Es
  | _, vals, B, Es, .comp .mul a b next =>
      next.traceModFrom P (SymRat.appendOpStep vals .mul a b) B Es
  | m, vals, B, Es, .comp .div a b next =>
      let fb := b.symRat vals
      @ite _ (P fb.num) (Classical.propDecidable _) ⟨m, none, vals, B, fb.num :: Es⟩
        (next.traceModFrom P (Fin.snoc vals (AlgOp.div.symRat (a.symRat vals) fb))
          (B * fb.num) Es)
  | _, vals, B, Es, .branch .zero v yes no =>
      let fv := v.symRat vals
      @ite _ (P fv.num) (Classical.propDecidable _)
        (yes.traceModFrom P vals B (fv.num :: Es))
        (no.traceModFrom P vals (B * fv.num) Es)

/-- Trace an equality-branching `AlgTree` from the root modulo a predicate `P`. -/
@[expose] noncomputable def AlgTree.traceMod {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    (P : MvPolynomial σ K → Prop) (T : AlgTree K σ α EqBranch 0) : AlgTraceResult K σ α :=
  T.traceModFrom P Fin.elim0 1 []

/-- Trace `T` symbolically from the root along its generic path (`P p := p = 0`). -/
@[expose] noncomputable def AlgTree.genericTrace {K : Type u} [CommRing K] {σ : Type*}
    {α : ℕ → Type*} (T : AlgTree K σ α EqBranch 0) : AlgTraceResult K σ α :=
  T.traceMod (· = 0)

section TraceModProps

private theorem traceModFrom_comp_div_pos {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {m : ℕ} {P : MvPolynomial σ K → Prop} {vals : Fin m → SymRat K σ}
    {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {a b : AlgArg K σ m} {next : AlgTree K σ α EqBranch (m + 1)}
    (hP : P (b.symRat vals).num) :
    (AlgTree.comp .div a b next).traceModFrom P vals B Es =
      ⟨m, none, vals, B, (b.symRat vals).num :: Es⟩ := by
  dsimp only [AlgTree.traceModFrom]
  simp only [hP, ↓reduceIte]

private theorem traceModFrom_comp_div_neg {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {m : ℕ} {P : MvPolynomial σ K → Prop} {vals : Fin m → SymRat K σ}
    {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {a b : AlgArg K σ m} {next : AlgTree K σ α EqBranch (m + 1)}
    (hP : ¬ P (b.symRat vals).num) :
    (AlgTree.comp .div a b next).traceModFrom P vals B Es =
      next.traceModFrom P (SymRat.appendOpStep vals .div a b) (B * (b.symRat vals).num) Es := by
  dsimp only [AlgTree.traceModFrom]
  simp only [hP, ↓reduceIte]

private theorem traceModFrom_branch_pos {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {m : ℕ} {P : MvPolynomial σ K → Prop} {vals : Fin m → SymRat K σ}
    {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {v : AlgArg K σ m} {yes no : AlgTree K σ α EqBranch m}
    (hP : P (v.symRat vals).num) :
    (AlgTree.branch .zero v yes no).traceModFrom P vals B Es =
      yes.traceModFrom P vals B ((v.symRat vals).num :: Es) := by
  dsimp only [AlgTree.traceModFrom]
  simp only [hP, ↓reduceIte]

private theorem traceModFrom_branch_neg {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {m : ℕ} {P : MvPolynomial σ K → Prop} {vals : Fin m → SymRat K σ}
    {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {v : AlgArg K σ m} {yes no : AlgTree K σ α EqBranch m}
    (hP : ¬ P (v.symRat vals).num) :
    (AlgTree.branch .zero v yes no).traceModFrom P vals B Es =
      no.traceModFrom P vals (B * (v.symRat vals).num) Es := by
  dsimp only [AlgTree.traceModFrom]
  simp only [hP, ↓reduceIte]

/-- Unified trace invariants for any prime-like predicate `P` (`¬ P 1` and
`P (p * q) → P p ∨ P q`). -/
theorem AlgTree.traceModFrom_invariants {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)),
      ¬ P B → (∀ E ∈ Es, P E) → (∀ j, ¬ P (vals j).den) →
      let res := T.traceModFrom P vals B Es
      ¬ P res.denomProd ∧ (B ∣ res.denomProd) ∧
      (∀ E ∈ res.zeroTests, P E) ∧ (∀ E ∈ Es, E ∈ res.zeroTests) ∧
      (∀ j, ¬ P (res.vals j).den)
  | _, .leaf _, _, _, _, hB, hEs, hvals => ⟨hB, dvd_refl _, hEs, fun _ h => h, hvals⟩
  | _, .comp op a b next, vals, B, Es, hB, hEs, hvals => by
      cases op with
      | add | sub | mul =>
        dsimp only [AlgTree.traceModFrom]
        exact AlgTree.traceModFrom_invariants hP1 hPmul next _ B Es hB hEs
          (symRat_nondiv_den_not_P hP1 hPmul hvals _ (by decide) a b)
      | div =>
        by_cases hP : P (b.symRat vals).num
        · rw [show (AlgTree.comp .div a b next).traceModFrom P vals B Es = _ from
            traceModFrom_comp_div_pos hP]
          refine ⟨hB, dvd_refl _, ?_, fun E hE => List.mem_cons_of_mem _ hE, hvals⟩
          intro E hE
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact hP
          · exact hEs E hE'
        · rw [show (AlgTree.comp .div a b next).traceModFrom P vals B Es = _ from
            traceModFrom_comp_div_neg hP]
          have hB' : ¬ P (B * (b.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
          have hvals' : ∀ j, ¬ P (SymRat.appendOpStep vals .div a b j).den :=
            Fin.lastCases (by
              simp only [SymRat.appendOpStep, Fin.snoc_last, AlgOp.symRat]
              intro h
              exact (hPmul _ _ h).elim (algArg_symRat_den_not_P hP1 hvals a) hP)
              (fun j => by simpa [SymRat.appendOpStep] using hvals j)
          obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul next _
            (B * (b.symRat vals).num) Es hB' hEs hvals'
          exact ⟨h1, dvd_trans (dvd_mul_right B _) h2, h3, h4, h5⟩
  | _, .branch .zero v yes no, vals, B, Es, hB, hEs, hvals => by
      by_cases hP : P (v.symRat vals).num
      · rw [show (AlgTree.branch .zero v yes no).traceModFrom P vals B Es = _ from
          traceModFrom_branch_pos hP]
        have hEs' : ∀ E ∈ (v.symRat vals).num :: Es, P E := by
          intro E hE
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact hP
          · exact hEs E hE'
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul yes vals B
          ((v.symRat vals).num :: Es) hB hEs' hvals
        exact ⟨h1, h2, h3, fun E hE => h4 E (List.mem_cons_of_mem _ hE), h5⟩
      · rw [show (AlgTree.branch .zero v yes no).traceModFrom P vals B Es = _ from
          traceModFrom_branch_neg hP]
        have hB' : ¬ P (B * (v.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul no vals
          (B * (v.symRat vals).num) Es hB' hEs hvals
        exact ⟨h1, dvd_trans (dvd_mul_right B _) h2, h3, h4, h5⟩

/-- Root-level trace invariants for `T.traceMod P`. -/
theorem AlgTree.traceMod_invariants {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    (T : AlgTree K σ α EqBranch 0) :
    let res := T.traceMod P
    ¬ P res.denomProd ∧ (∀ E ∈ res.zeroTests, P E) ∧ (∀ j, ¬ P (res.vals j).den) := by
  have h := AlgTree.traceModFrom_invariants hP1 hPmul T Fin.elim0 1 [] hP1
    (fun _ h => absurd h List.not_mem_nil) (fun j => j.elim0)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-- Unified semantic soundness of `traceModFrom`: at any point `x` avoiding `res.denomProd = 0`
and satisfying all `E ∈ res.zeroTests`, concrete execution matches the symbolic trace. -/
theorem AlgTree.traceModFrom_sound {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ) (cvals : Fin m → K)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (x : σ → K),
      ¬ P B → (∀ E ∈ Es, P E) → (∀ j, ¬ P (vals j).den) →
      RatValsMatch x vals cvals →
      let res := T.traceModFrom P vals B Es
      MvPolynomial.eval x res.denomProd ≠ 0 →
      (∀ E ∈ res.zeroTests, MvPolynomial.eval x E = 0) →
      match res.outcome with
      | none => T.runFrom x cvals = none
      | some out => ∃ cvals' : Fin res.len → K, T.runFrom x cvals = some ⟨res.len, out, cvals'⟩ ∧
          RatValsMatch x res.vals cvals'
  | _, .leaf out, _, cvals, _, _, _, _, _, _, hm, _, _ => ⟨cvals, AlgTree.runFrom_leaf .., hm⟩
  | _, .comp op a b next, vals, cvals, B, Es, x, hB, hEs, hvals, hm, hden, hzero => by
      cases op with
      | add | sub | mul =>
        first
        | rw [AlgTree.runFrom_comp_add]
        | rw [AlgTree.runFrom_comp_sub]
        | rw [AlgTree.runFrom_comp_mul]
        exact AlgTree.traceModFrom_sound hP1 hPmul next _ _ B Es x hB hEs
          (symRat_nondiv_den_not_P hP1 hPmul hvals _ (by decide) a b)
          (ratValsMatch_step_nondiv hm _ (by decide) a b) hden hzero
      | div =>
        rw [AlgTree.runFrom_comp_div]
        by_cases hP : P (b.symRat vals).num
        · rw [traceModFrom_comp_div_pos hP] at hden hzero ⊢
          have hb0 : MvPolynomial.eval x (b.symRat vals).num = 0 := hzero _ (List.mem_cons_self ..)
          have hbeval : b.eval x cvals = 0 := by
            rw [(eval_algArg_of_ratValsMatch hm b).2, hb0, zero_div]
          simp only [hbeval, ↓reduceIte]
        · rw [traceModFrom_comp_div_neg hP] at hden hzero ⊢
          have hB' : ¬ P (B * (b.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
          have hvals' : ∀ j, ¬ P (SymRat.appendOpStep vals .div a b j).den :=
            Fin.lastCases (by
              simp only [SymRat.appendOpStep, Fin.snoc_last, AlgOp.symRat]
              intro h
              exact (hPmul _ _ h).elim (algArg_symRat_den_not_P hP1 hvals a) hP)
              (fun j => by simpa [SymRat.appendOpStep] using hvals j)
          have hdvd := (AlgTree.traceModFrom_invariants hP1 hPmul next _
            (B * (b.symRat vals).num) Es hB' hEs hvals').2.1
          have hbnum : MvPolynomial.eval x (b.symRat vals).num ≠ 0 :=
            right_ne_zero_of_mul fun hz => by
              rcases hdvd with ⟨q, hq⟩
              exact hden (by rw [hq, map_mul, map_mul, hz, zero_mul])
          obtain ⟨hbeval_ne, hm'⟩ := ratValsMatch_step_div hm a b hbnum
          simp only [hbeval_ne, ↓reduceIte]
          exact AlgTree.traceModFrom_sound hP1 hPmul next _ _ (B * (b.symRat vals).num) Es x
            hB' hEs hvals' hm' hden hzero
  | _, .branch .zero v yes no, vals, cvals, B, Es, x, hB, hEs, hvals, hm, hden, hzero => by
      classical
      rw [AlgTree.runFrom_branch]
      simp only [branchPred_zero]
      by_cases hP : P (v.symRat vals).num
      · rw [traceModFrom_branch_pos hP] at hden hzero ⊢
        have hEs' : ∀ E ∈ (v.symRat vals).num :: Es, P E :=
          fun E hE => (List.mem_cons.mp hE).elim (· ▸ hP) (hEs E)
        have hmem := (AlgTree.traceModFrom_invariants hP1 hPmul yes vals B
          ((v.symRat vals).num :: Es) hB hEs' hvals).2.2.2.1 _ (List.mem_cons_self ..)
        have hveval : v.eval x cvals = 0 := by
          rw [(eval_algArg_of_ratValsMatch hm v).2, hzero _ hmem, zero_div]
        simp only [hveval, ↓reduceIte]
        exact AlgTree.traceModFrom_sound hP1 hPmul yes vals cvals B ((v.symRat vals).num :: Es) x
          hB hEs' hvals hm hden hzero
      · rw [traceModFrom_branch_neg hP] at hden hzero ⊢
        have hB' : ¬ P (B * (v.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
        have hdvd := (AlgTree.traceModFrom_invariants hP1 hPmul no vals
          (B * (v.symRat vals).num) Es hB' hEs hvals).2.1
        have hvnum : MvPolynomial.eval x (v.symRat vals).num ≠ 0 :=
          right_ne_zero_of_mul fun hz => by
            rcases hdvd with ⟨q, hq⟩
            exact hden (by rw [hq, map_mul, map_mul, hz, zero_mul])
        have hveval_ne : v.eval x cvals ≠ 0 := by
          rw [(eval_algArg_of_ratValsMatch hm v).2]
          exact div_ne_zero hvnum (eval_algArg_of_ratValsMatch hm v).1
        simp only [hveval_ne, ↓reduceIte]
        exact AlgTree.traceModFrom_sound hP1 hPmul no vals cvals (B * (v.symRat vals).num) Es x
          hB' hEs hvals hm hden hzero

/-- Root-level evaluation soundness of `T.traceMod P`. -/
theorem AlgTree.traceMod_eval_sound {K : Type u} [Field K] {σ γ : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    (T : AlgTree K σ (fun _ => γ) EqBranch 0) (x : σ → K)
    (hden : MvPolynomial.eval x (T.traceMod P).denomProd ≠ 0)
    (hzero : ∀ E ∈ (T.traceMod P).zeroTests, MvPolynomial.eval x E = 0) :
    T.eval x = (T.traceMod P).outcome := by
  have hs := AlgTree.traceModFrom_sound hP1 hPmul T Fin.elim0 Fin.elim0 1 [] x hP1
    (fun _ h => absurd h List.not_mem_nil) (fun j => j.elim0)
    (ratValsMatch_nil x) hden hzero
  cases hout : (T.traceMod P).outcome with
  | none =>
    rw [show T.traceModFrom P Fin.elim0 1 [] = T.traceMod P from rfl, hout] at hs
    simp only [AlgTree.eval, AlgTree.evalFrom, hs, Option.map_none]
  | some out =>
    rw [show T.traceModFrom P Fin.elim0 1 [] = T.traceMod P from rfl, hout] at hs
    rcases hs with ⟨cvals', hrun, _⟩
    simp only [AlgTree.eval, AlgTree.evalFrom, hrun, Option.map_some]

/-- Unified simultaneous circuit synthesis bound along `traceModFrom`: the synthesis cost plus
`3` times the number of new zero-tests is at most `5 * T.depth`. -/
theorem AlgTree.synthesis_traceModFrom {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {n : ℕ} (e : σ ≃ Fin n) (P : MvPolynomial σ K → Prop) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)),
      let res := T.traceModFrom P vals B Es
      Es.length ≤ res.zeroTests.length ∧
      ∃ cost : ℕ, cost + 3 * (res.zeroTests.length - Es.length) ≤ 5 * T.depth ∧
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es)
          (bssTraceStateSet e res.vals res.denomProd res.zeroTests) cost
  | _, .leaf _, _, _, _ =>
      ⟨le_rfl, 0, by dsimp only [AlgTree.traceModFrom]; simp,
        Synthesis.of_subset Set.Subset.rfl⟩
  | _, .comp op a b next, vals, B, Es => by
      cases op with
      | add | sub | mul =>
        obtain ⟨hlen, cost, hcost, hsyn⟩ := AlgTree.synthesis_traceModFrom e P next _ B Es
        refine ⟨hlen, 5 + cost, by dsimp only [AlgTree.traceModFrom, AlgTree.depth]; omega,
          (synthesis_bssTraceStep_op e vals B Es _ a b).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
      | div =>
        by_cases hP : P (b.symRat vals).num
        · rw [traceModFrom_comp_div_pos hP]
          refine ⟨Nat.le_succ _, 1, by simp only [AlgTree.depth_comp, List.length_cons]; omega,
            synthesis_bssTraceStep_cons_Es e vals B Es b⟩
        · rw [traceModFrom_comp_div_neg hP]
          obtain ⟨hlen, cost, hcost, hsyn⟩ :=
            AlgTree.synthesis_traceModFrom e P next _ (B * (b.symRat vals).num) Es
          refine ⟨hlen, 5 + cost, by simp only [AlgTree.depth_comp]; omega,
            (synthesis_bssTraceStep_div_guard e vals B Es a b).trans
              (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
  | _, .branch .zero v yes no, vals, B, Es => by
      by_cases hP : P (v.symRat vals).num
      · rw [traceModFrom_branch_pos hP]
        obtain ⟨hlen, cost, hcost, hsyn⟩ :=
          AlgTree.synthesis_traceModFrom e P yes vals B ((v.symRat vals).num :: Es)
        simp only [List.length_cons] at hlen hcost
        refine ⟨by omega, 1 + cost, by simp only [AlgTree.depth_branch]; omega,
          (synthesis_bssTraceStep_cons_Es e vals B Es v).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
      · rw [traceModFrom_branch_neg hP]
        obtain ⟨hlen, cost, hcost, hsyn⟩ :=
          AlgTree.synthesis_traceModFrom e P no vals (B * (v.symRat vals).num) Es
        refine ⟨hlen, 2 + cost, by simp only [AlgTree.depth_branch]; omega,
          (synthesis_bssTraceStep_update_B e vals B Es v).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩

/-- Single non-division `.comp` step for division-free total-degree invariants on `vals` and `Es`:
preserves denominator `1` and advances the exponent `d` by `1` iff `op = .mul`. -/
theorem divFree_symRat_step_op {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ} {Es : List (MvPolynomial σ K)}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (hEs : ∀ E ∈ Es, E.totalDegree ≤ 2 ^ d)
    {op : AlgOp} (hndiv : op ≠ .div) (a b : AlgArg K σ m) :
    (∀ j, (SymRat.appendOpStep vals op a b j).den = 1 ∧
      (SymRat.appendOpStep vals op a b j).num.totalDegree ≤ 2 ^ (if op = .mul then d + 1 else d)) ∧
    (∀ E ∈ Es, E.totalDegree ≤ 2 ^ (if op = .mul then d + 1 else d)) := by
  cases op with
  | add => exact ⟨divFree_symRat_step_add_sub hvals .add (Or.inl rfl) a b, hEs⟩
  | sub => exact ⟨divFree_symRat_step_add_sub hvals .sub (Or.inr rfl) a b, hEs⟩
  | mul =>
    have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
    exact ⟨divFree_symRat_step_mul hvals a b, fun E hE => (hEs E hE).trans hle⟩
  | div => exact absurd rfl hndiv

/-- Shared `.comp` induction step for division-free total-degree bounds across equality- and
order-branching traces. -/
theorem AlgTree.divFree_comp_degree_bound {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {β : Type} {m d : ℕ} {op : AlgOp} {a b : AlgArg K σ m} {next : AlgTree K σ α β (m + 1)}
    {vals : Fin m → SymRat K σ} {Es : List (MvPolynomial σ K)} {E : MvPolynomial σ K}
    (hndiv : op ≠ .div)
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (hEs : ∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ d)
    (hrec : (∀ j, (SymRat.appendOpStep vals op a b j).den = 1 ∧
        (SymRat.appendOpStep vals op a b j).num.totalDegree ≤
          2 ^ (if op = .mul then d + 1 else d)) →
      (∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ (if op = .mul then d + 1 else d)) →
      E.totalDegree ≤ 2 ^ ((if op = .mul then d + 1 else d) + next.mulDepth)) :
    E.totalDegree ≤ 2 ^ (d + (AlgTree.comp op a b next).mulDepth) := by
  obtain ⟨hv', hEs'⟩ := divFree_symRat_step_op hvals hEs hndiv a b
  have hpow : (if op = .mul then d + 1 else d) + next.mulDepth =
      d + (AlgTree.comp op a b next).mulDepth := by
    cases op with
    | add | sub => simp
    | mul =>
      simp only [↓reduceIte, AlgTree.mulDepth_comp_mul]
      omega
    | div => exact absurd rfl hndiv
  rw [← hpow]
  exact hrec hv' hEs'

/-- Shared `.branch` degree monotonicity helper for division-free symbolic traces: lifts a
`2 ^ (d + child.mulDepth)` bound from either branch child to the parent `.branch` node. -/
theorem AlgTree.divFree_branch_le {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    {m d : ℕ} {kind : β} {v : AlgArg K σ m} {yes no : AlgTree K σ α β m} {E : MvPolynomial σ K}
    (h : E.totalDegree ≤ 2 ^ (d + yes.mulDepth) ∨ E.totalDegree ≤ 2 ^ (d + no.mulDepth)) :
    E.totalDegree ≤ 2 ^ (d + (AlgTree.branch kind v yes no).mulDepth) := by
  refine h.elim ?_ ?_ <;> intro hE
  · exact hE.trans
      (Nat.pow_le_pow_right (by decide) (by simp only [AlgTree.mulDepth_branch]; omega))
  · exact hE.trans
      (Nat.pow_le_pow_right (by decide) (by simp only [AlgTree.mulDepth_branch]; omega))

/-- Appending the symbolic numerator of an argument preserves a `2 ^ d` total-degree invariant. -/
theorem AlgTree.divFree_zeroTests_cons {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ} {Es : List (MvPolynomial σ K)}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (hEs : ∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ d) (v : AlgArg K σ m) :
    ∀ E' ∈ (v.symRat vals).num :: Es, E'.totalDegree ≤ 2 ^ d :=
  fun E' hE' => (List.mem_cons.mp hE').elim (· ▸ (divFree_symRat_arg hvals v).2) (hEs E')

/-- Division-free total-degree bound on all `zeroTests` of `T.traceModFrom P`. -/
theorem AlgTree.traceModFrom_divFree_totalDegree_le {K : Type u} [CommRing K] {σ : Type*}
    {α : ℕ → Type*} (P : MvPolynomial σ K → Prop) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (d : ℕ),
      T.IsDivFree →
      (∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d) →
      (∀ E ∈ Es, E.totalDegree ≤ 2 ^ d) →
      ∀ E ∈ (T.traceModFrom P vals B Es).zeroTests, E.totalDegree ≤ 2 ^ (d + T.mulDepth)
  | _, .leaf _, _, _, _, _, _, _, hEs, E, hE =>
      (hEs E hE).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | _, .comp op a b next, vals, B, Es, d, hdf, hvals, hEs, E, hE => by
      rcases (AlgTree.isDivFree_comp op a b next).mp hdf with ⟨hndiv, hnext⟩
      exact AlgTree.divFree_comp_degree_bound (op := op) (a := a) (b := b) (next := next) hndiv
        hvals hEs fun hv' hEs' => by
          cases op with
          | add | sub | mul =>
            exact AlgTree.traceModFrom_divFree_totalDegree_le P next _ B Es _ hnext hv' hEs' E hE
          | div => exact absurd rfl hndiv
  | _, .branch .zero v yes no, vals, B, Es, d, hdf, hvals, hEs, E, hE => by
      classical
      rcases (AlgTree.isDivFree_branch .zero v yes no).mp hdf with ⟨hy, hn⟩
      dsimp only [AlgTree.traceModFrom] at hE
      by_cases hP : P (v.symRat vals).num
      · simp only [hP, ↓reduceIte] at hE
        exact AlgTree.divFree_branch_le <| Or.inl <|
          AlgTree.traceModFrom_divFree_totalDegree_le P yes vals B _ d hy hvals
            (AlgTree.divFree_zeroTests_cons hvals hEs v) E hE
      · simp only [hP, ↓reduceIte] at hE
        exact AlgTree.divFree_branch_le <| Or.inr <|
          AlgTree.traceModFrom_divFree_totalDegree_le P no vals _ Es d hn hvals hEs E hE

private theorem totalDegree_symRat_arg_le {K : Type u} [CommSemiring K] {σ : Type*} {m M : ℕ}
    (hM : 1 ≤ M)
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).num.totalDegree ≤ M ∧ (vals j).den.totalDegree ≤ M)
    (a : AlgArg K σ m) :
    (a.symRat vals).num.totalDegree ≤ M ∧ (a.symRat vals).den.totalDegree ≤ M := by
  cases a with
  | input i =>
    simp only [AlgArg.symRat_input, totalDegree_one, Nat.zero_le, and_true]
    exact (MvPolynomial.totalDegree_X_le i).trans hM
  | const c =>
    simp only [AlgArg.symRat_const, totalDegree_C, totalDegree_one, Nat.zero_le, and_self]
  | val j => exact hvals j

private theorem totalDegree_symRat_append_le {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).num.totalDegree ≤ 2 ^ d ∧ (vals j).den.totalDegree ≤ 2 ^ d)
    (op : AlgOp) (a b : AlgArg K σ m) :
    ∀ j, (SymRat.appendOpStep vals op a b j).num.totalDegree ≤ 2 ^ (d + 1) ∧
      (SymRat.appendOpStep vals op a b j).den.totalDegree ≤ 2 ^ (d + 1) := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have ha := totalDegree_symRat_arg_le h1 hvals a
  have hb := totalDegree_symRat_arg_le h1 hvals b
  have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp only [SymRat.appendOpStep, Fin.snoc_last]
    rw [pow_succ, mul_two]
    cases op with
    | add =>
      exact ⟨(totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))),
        (totalDegree_mul _ _).trans (by omega)⟩
    | sub =>
      exact ⟨(totalDegree_sub _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))),
        (totalDegree_mul _ _).trans (by omega)⟩
    | mul =>
      exact ⟨(totalDegree_mul _ _).trans (by omega), (totalDegree_mul _ _).trans (by omega)⟩
    | div =>
      exact ⟨(totalDegree_mul _ _).trans (by omega), (totalDegree_mul _ _).trans (by omega)⟩
  · simp only [SymRat.appendOpStep, Fin.snoc_castSucc]
    exact ⟨(hvals j).1.trans hle, (hvals j).2.trans hle⟩

private theorem totalDegree_traceModFrom_le {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    (P : MvPolynomial σ K → Prop) :
    ∀ {m : ℕ} (T : AlgTree K σ α EqBranch m) (vals : Fin m → SymRat K σ)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (d : ℕ),
      (∀ j, (vals j).num.totalDegree ≤ 2 ^ d ∧ (vals j).den.totalDegree ≤ 2 ^ d) →
      let res := T.traceModFrom P vals B Es
      (∀ j, (res.vals j).num.totalDegree ≤ 2 ^ (d + T.depth) ∧
        (res.vals j).den.totalDegree ≤ 2 ^ (d + T.depth)) ∧
      res.denomProd.totalDegree ≤ B.totalDegree + T.depth * 2 ^ (d + T.depth)
  | _, .leaf _, _, _, _, _, hvals =>
      ⟨by simpa only [AlgTree.traceModFrom, AlgTree.depth_leaf, add_zero] using hvals,
        by simp [AlgTree.traceModFrom]⟩
  | _, .comp op a b next, vals, B, Es, d, hvals => by
      cases op with
      | add | sub | mul =>
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P next _ B Es (d + 1)
          (totalDegree_symRat_append_le hvals _ a b)
        rw [show d + 1 + next.depth = d + (next.depth + 1) by omega] at hv hB
        refine ⟨hv, hB.trans ?_⟩
        simp only [AlgTree.depth_comp]
        have := Nat.mul_le_mul_right (2 ^ (d + (next.depth + 1))) (Nat.le_add_right next.depth 1)
        omega
      | div =>
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        by_cases hP : P (b.symRat vals).num
        · rw [traceModFrom_comp_div_pos hP]
          have hle : 2 ^ d ≤ 2 ^ (d + (next.depth + 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
          exact ⟨fun j => ⟨(hvals j).1.trans hle, (hvals j).2.trans hle⟩,
            Nat.le_add_right _ _⟩
        · rw [traceModFrom_comp_div_neg hP]
          obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P next _ (B * (b.symRat vals).num) Es
            (d + 1) (totalDegree_symRat_append_le hvals .div a b)
          rw [show d + 1 + next.depth = d + (next.depth + 1) by omega] at hv hB
          refine ⟨hv, hB.trans ?_⟩
          have hbm : (B * (b.symRat vals).num).totalDegree ≤
              B.totalDegree + 2 ^ (d + (next.depth + 1)) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add_left
              ((totalDegree_symRat_arg_le h1 hvals b).1.trans
                (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)
          simp only [AlgTree.depth_comp, add_mul, one_mul]
          omega
  | _, .branch .zero v yes no, vals, B, Es, d, hvals => by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      by_cases hP : P (v.symRat vals).num
      · rw [traceModFrom_branch_pos hP]
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P yes vals B ((v.symRat vals).num :: Es) d
          hvals
        have hle_p : 2 ^ (d + yes.depth) ≤ 2 ^ (d + (max yes.depth no.depth + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact ⟨fun j => ⟨(hv j).1.trans hle_p, (hv j).2.trans hle_p⟩,
          hB.trans (by
            simp only [AlgTree.depth_branch]
            exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) hle_p) _)⟩
      · rw [traceModFrom_branch_neg hP]
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P no vals (B * (v.symRat vals).num) Es d
          hvals
        have hle_p : 2 ^ (d + no.depth) ≤ 2 ^ (d + (max yes.depth no.depth + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        refine ⟨fun j => ⟨(hv j).1.trans hle_p, (hv j).2.trans hle_p⟩, hB.trans ?_⟩
        have hbm : (B * (v.symRat vals).num).totalDegree ≤
            B.totalDegree + 2 ^ (d + (max yes.depth no.depth + 1)) :=
          (totalDegree_mul _ _).trans (Nat.add_le_add_left
            ((totalDegree_symRat_arg_le h1 hvals v).1.trans
              (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)
        have := Nat.mul_le_mul (le_max_right yes.depth no.depth) hle_p
        simp only [AlgTree.depth_branch, add_mul, one_mul]
        omega

/-- **Generic-path rational extraction (shared core):** any `AlgTree` of depth `t` yields a nonzero
guard `denomProd` and, whenever `res.outcome = some out`, formal polynomials `N, D` with `D ≠ 0`,
`HasCircuit N (5 * t + 3)`, `HasCircuit D (5 * t + 3)`, degree bounds `≤ 2 ^ t`, guard degree
`≤ t * 2 ^ t`, and `T.evalArg x = some (eval x N / eval x D)` at every point `x` with
`eval x res.denomProd ≠ 0`. -/
theorem AlgTree.genericTrace_extract {K : Type u} [Field K] {n : ℕ}
    (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0) :
    let res := T.genericTrace
    res.denomProd ≠ 0 ∧ res.denomProd.totalDegree ≤ T.depth * 2 ^ T.depth ∧
    (∀ x, MvPolynomial.eval x res.denomProd ≠ 0 → res.outcome = none → T.evalArg x = none) ∧
    (∀ out, res.outcome = some out →
      let fr := out.symRat res.vals
      fr.den ≠ 0 ∧ fr.num.totalDegree ≤ 2 ^ T.depth ∧ fr.den.totalDegree ≤ 2 ^ T.depth ∧
      HasCircuit fr.num (5 * T.depth + 3) ∧ HasCircuit fr.den (5 * T.depth + 3) ∧
      ∀ x, MvPolynomial.eval x res.denomProd ≠ 0 →
        MvPolynomial.eval x fr.den ≠ 0 ∧
          T.evalArg x = some (MvPolynomial.eval x fr.num / MvPolynomial.eval x fr.den)) := by
  intro res
  have hP1 : ¬ ((1 : MvPolynomial (Fin n) K) = 0) := one_ne_zero
  have hPmul : ∀ p q : MvPolynomial (Fin n) K, p * q = 0 → p = 0 ∨ q = 0 :=
    fun _ _ h => mul_eq_zero.mp h
  have hinv := T.traceMod_invariants (P := (· = 0)) hP1 hPmul
  have hdeg := totalDegree_traceModFrom_le (· = 0) T Fin.elim0 1 [] 0 (fun j => j.elim0)
  simp only [zero_add, totalDegree_one] at hdeg
  have hsound (x : Fin n → K) (hx : MvPolynomial.eval x res.denomProd ≠ 0) :=
    AlgTree.traceModFrom_sound (P := (· = 0)) hP1 hPmul T Fin.elim0 Fin.elim0 1 [] x hP1
      (fun _ h => absurd h List.not_mem_nil) (fun j => j.elim0)
      (ratValsMatch_nil x) hx (fun E hE => by rw [hinv.2.1 E hE, map_zero])
  refine ⟨hinv.1, hdeg.2, ?_, ?_⟩
  · intro x hx hnone
    have hs := hsound x hx
    rw [show T.traceModFrom (· = 0) Fin.elim0 1 [] = res from rfl, hnone] at hs
    simp only [AlgTree.evalArg, AlgTree.evalArgFrom, hs, Option.map_none]
  · intro out hout fr
    have hfr_den : fr.den ≠ 0 := algArg_symRat_den_not_P (P := (· = 0)) hP1 hinv.2.2 out
    have hfr_deg := totalDegree_symRat_arg_le (Nat.one_le_pow T.depth 2 (by decide)) hdeg.1 out
    obtain ⟨_, cost, hcost, hsyn⟩ := AlgTree.synthesis_traceModFrom (Equiv.refl (Fin n)) (· = 0)
      T Fin.elim0 1 []
    have hsyn_full : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        (inputs n) (bssTraceStateSet (Equiv.refl (Fin n)) res.vals res.denomProd res.zeroTests)
        (2 + cost) :=
      (synthesis_initial_bssTraceStateSet (Equiv.refl (Fin n))).trans
        (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)
    obtain ⟨hN, hD⟩ := hasCircuit_symRat_of_synthesis_traceStateSet hsyn_full out
    refine ⟨hfr_den, hfr_deg.1, hfr_deg.2, hN.mono (by omega), hD.mono (by omega), fun x hx => ?_⟩
    have hs := hsound x hx
    rw [show T.traceModFrom (· = 0) Fin.elim0 1 [] = res from rfl, hout] at hs
    obtain ⟨cvals', hrun, hm⟩ := hs
    obtain ⟨hden_x, hev_x⟩ := eval_algArg_of_ratValsMatch hm out
    exact ⟨hden_x, by
      simp only [AlgTree.evalArg, AlgTree.evalArgFrom, hrun, Option.map_some, hev_x, fr]⟩

private theorem AlgTree.exists_rational_repr_of_nonvanish {K : Type u} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f))
    (hnonvan : ∀ p : MvPolynomial (Fin n) K, p ≠ 0 →
      p.totalDegree ≤ (T.depth + 1) * 2 ^ T.depth + f.totalDegree →
      ∃ x : Fin n → K, MvPolynomial.eval x p ≠ 0) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) := by
  obtain ⟨hB0, hBdeg, hnone, hsome⟩ := T.genericTrace_extract
  have hB_le : T.genericTrace.denomProd.totalDegree ≤
      (T.depth + 1) * 2 ^ T.depth + f.totalDegree := by
    have : T.depth * 2 ^ T.depth ≤ (T.depth + 1) * 2 ^ T.depth :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  cases hout : T.genericTrace.outcome with
  | none =>
    obtain ⟨x₀, hx₀⟩ := hnonvan _ hB0 hB_le
    have h1 := hnone x₀ hx₀ hout
    have h2 := hcomp x₀
    rw [h1] at h2
    exact nomatch h2
  | some out =>
    obtain ⟨hD0, hNdeg, hDdeg, hN, hD, hsound⟩ := hsome out hout
    set fr := out.symRat T.genericTrace.vals
    refine ⟨fr.num, fr.den, hD0, ?_, hN, hD⟩
    have hprod_zero : T.genericTrace.denomProd * (f * fr.den - fr.num) = 0 := by
      by_contra hne
      have hpdeg : (T.genericTrace.denomProd * (f * fr.den - fr.num)).totalDegree ≤
          (T.depth + 1) * 2 ^ T.depth + f.totalDegree := by
        have hsub : (f * fr.den - fr.num).totalDegree ≤ f.totalDegree + 2 ^ T.depth :=
          (totalDegree_sub _ _).trans (max_le
            ((totalDegree_mul _ _).trans (Nat.add_le_add_left hDdeg _))
            (hNdeg.trans (Nat.le_add_left _ _)))
        have hmul := (totalDegree_mul _ _).trans (Nat.add_le_add hBdeg hsub)
        rw [add_mul, one_mul]
        omega
      obtain ⟨x₀, hx₀⟩ := hnonvan _ hne hpdeg
      rw [map_mul] at hx₀
      have hBx : MvPolynomial.eval x₀ T.genericTrace.denomProd ≠ 0 := left_ne_zero_of_mul hx₀
      have hdiff : MvPolynomial.eval x₀ (f * fr.den - fr.num) ≠ 0 := right_ne_zero_of_mul hx₀
      obtain ⟨hDx, hTev⟩ := hsound x₀ hBx
      have heq : MvPolynomial.eval x₀ fr.num / MvPolynomial.eval x₀ fr.den =
          MvPolynomial.eval x₀ f :=
        Option.some.inj (hTev.symm.trans (hcomp x₀))
      apply hdiff
      rw [map_sub, map_mul, ← heq, div_mul_cancel₀ _ hDx, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hB0)

/-- **Generic-path rational extraction over every infinite field `K`** (all characteristics, zero
uncountability required): if `T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0` computes
`eval · f` at every point of `K ^ n`, then there exist `N, D : MvPolynomial (Fin n) K` with
`D ≠ 0`, `f * D = N`, `HasCircuit N (5 * T.depth + 3)`, and `HasCircuit D (5 * T.depth + 3)`. -/
theorem AlgTree.exists_rational_repr_of_infinite {K : Type u} [Field K] [Infinite K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) :=
  T.exists_rational_repr_of_nonvanish hcomp fun _ hp _ =>
    not_forall.mp fun h => hp (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)

/-- **Quantitative large-finite-field rational extraction via Schwartz–Zippel:** over any finite
field `K` with `(T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K`, if `T` computes
`eval · f` everywhere on `K ^ n`, then `f` has a rational representation `f * D = N` (`D ≠ 0`) with
`HasCircuit N (5 * T.depth + 3)` and `HasCircuit D (5 * T.depth + 3)`. -/
theorem AlgTree.exists_rational_repr_of_card_gt {K : Type u} [Field K] [Fintype K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)) EqBranch 0)
    (hcard : (T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) :=
  T.exists_rational_repr_of_nonvanish hcomp fun _ hp hdeg => by
    obtain ⟨x₀, _, hx₀⟩ :=
      Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hp
      (S := Finset.univ) (by simpa only [Finset.card_univ] using lt_of_le_of_lt hdeg hcard)
    exact ⟨x₀, hx₀⟩

end TraceModProps

end Cslib.BSS
