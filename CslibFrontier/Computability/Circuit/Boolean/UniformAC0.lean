/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.Time

import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Degree
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-uniform `AC⁰`, `LH ⊆ DLOGTIME-uniform AC⁰`, and strict separations

This module defines `DLOGTIME`-uniform `AC⁰` (`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`) over the
library's canonical unbounded-fan-in Boolean basis `Unbounded.signature` and binary direct
connection language encoding `encTC0DCLQuery` (following [BarringtonImmermanStraubing1990] and
[Vollmer1999, Definition 4.28]), proves its structural inclusions into `AC0` and
`DLOGTIMEUniformTC0`, proves the forward `FO(≤, BIT)`-to-`AC⁰` compilation step
`LH ⊆ DLOGTIMEUniformAC0` of the Barrington–Immerman–Straubing characterization
`LH = DLOGTIME-uniform AC⁰` (following [BarringtonImmermanStraubing1990] and [Vollmer1999,
Definition 4.28] for binary-DCL `DLOGTIME`-uniformity; cf. [Immerman1999, Theorems 5.22 and 5.30,
Corollary 5.32], which states `AC⁰` with FO-uniformity as in Definitions 5.16–5.17; the converse
`DLOGTIMEUniformAC0 ⊆ LH` remains open, tracked in #15177), and derives the strict separations
`DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0` and `DLOGTIMEUniformAC0 ⊂ AC0`.

## Proof outline

1. **Basis embedding into `DLOGTIMEUniformTC0`** (`DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`):
   translating an `Unbounded.signature` circuit family along `Unbounded.toExt` preserves circuit
   semantics, size, depth, fan-in, and the binary direct connection language verbatim because
   `AC0GateKind.toNat` aligns codes `0 = not`, `1 = and`, `2 = or` with `TC0GateKind.toNat`.
2. **Forward `FO(≤, BIT)`-to-`AC⁰` compilation (`LH_subset_DLOGTIMEUniformAC0`)**:
   every ordered first-order sentence `φ` over `language (wordLanguage Bool)` is compiled in
   post-order into a fixed flat table of `M` nodes of maximum bound-variable arity `K`. For
   `n ≥ 2`, letting `w := Nat.size n` (so `n < 2 ^ w ≤ 2 * n`), gate index
   `g = id * 2 ^ (K * w) + ∑_{r < K} v_r * 2 ^ (r * w)` puts the post-order node index `id < M` in
   the high bits above the `K` fixed-width `w`-bit variable slots, making topological order
   (`childGate < parentGate`), depth `≤ M`, polynomial size `M * 2 ^ (K * w)`, and fan-in `≤ n + 2`
   automatic. Because all coordinate extractions, shifts, comparisons, and `Nat.testBit` run in
   strict linear time (`ComputableInDegree ... 1 1` via `degree` and
   `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear`), the direct
   connection language lies in `DTIME encTC0DCLQuery id`. Finite lengths `n = 0, 1` use 1-gate
   circuits.
3. **Strict separations**:
   `majority_notMem_AC0` and `majority_mem_DLOGTIMEUniformTC0` separate
   `DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0`; countability of `P` (`countable_P`) via
   `DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 ⊆ P` against the uncountably many unary-slice
   languages in `AC0` yields `DLOGTIMEUniformAC0 ⊂ AC0`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0GateKind`, `AC0GateKind.ofOp`, `AC0GateKind.toNat`: gate tags in
  `Unbounded.signature` aligned with `TC0GateKind`.
* `Cslib.Circuits.Boolean.ac0DirectConnectionLanguage`: binary direct connection language for
  single-output `Unbounded.signature` circuit families.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`: `DLOGTIME`-uniform `AC⁰`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_AC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`: structural inclusions.
* `Cslib.Circuits.Boolean.LH_subset_DLOGTIMEUniformAC0`: forward compilation step
  `LH ⊆ DLOGTIMEUniformAC0` of `LH = DLOGTIME-uniform AC⁰` (converse tracked in #15177).
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_AC0`: strict separations.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [N. Immerman, *Descriptive Complexity*, Definitions 5.16–5.17, Theorems 5.22 and 5.30,
  Corollary 5.32][Immerman1999]
* [E. Allender, *The Permanent Requires Large Uniform Threshold Circuits*][Allender1999]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*]
  [FurstSaxeSipser1984]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open FirstOrder Language

namespace Cslib.Circuits.Boolean

/-! ### `DLOGTIME`-uniform `AC⁰` definitions, inclusions, and separations -/

/-- Gate operation tag in the unbounded-fan-in `AC⁰` basis `Unbounded.signature`. -/
inductive AC0GateKind where
  /-- Unary negation gate (`Unbounded.Op.not`). -/
  | not
  /-- Unbounded-fan-in conjunction gate (`Unbounded.Op.and m`). -/
  | and
  /-- Unbounded-fan-in disjunction gate (`Unbounded.Op.or m`). -/
  | or
  deriving DecidableEq, Repr

/-- Extract the `AC0GateKind` of an unbounded-fan-in gate operation. -/
@[expose] def AC0GateKind.ofOp : Unbounded.Op → AC0GateKind
  | .not => .not
  | .and _ => .and
  | .or _ => .or

/-- Natural code of an `AC0GateKind`: `0` = `not`, `1` = `and`, `2` = `or`, matching
`TC0GateKind.toNat`. -/
@[expose] def AC0GateKind.toNat : AC0GateKind → ℕ
  | .not => 0
  | .and => 1
  | .or => 2

/-- Direct connection language for single-output `Unbounded.signature` circuit families, reusing
`TC0DCLQuery` (`not` = 0, `and` = 1, `or` = 2) so inclusions into `DLOGTIMEUniformTC0` keep the
same binary query encoding (after [BarringtonImmermanStraubing1990], [Vollmer1999,
Definition 4.28]). -/
@[expose] def ac0DirectConnectionLanguage (C : ∀ n, Circuit Unbounded.signature n 1) :
    Set TC0DCLQuery :=
  {q | match q.tag with
    | 0 => q.arg0 = ((C q.inputLen).outputs 0).toNat ∧ q.arg1 = 0 ∧ q.arg2 = 0
    | 1 => ∃ hg : q.arg0 < (C q.inputLen).size,
        (AC0GateKind.ofOp ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op).toNat = q.arg1 ∧
        q.arg2 = 0
    | 2 => ∃ (hg : q.arg0 < (C q.inputLen).size)
        (hj : q.arg1 < ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op.arity),
        (((C q.inputLen).program.lines ⟨q.arg0, hg⟩).wires ⟨q.arg1, hj⟩).toNat = q.arg2
    | _ => False}

/-- **`DLOGTIME`-uniform `AC⁰`** (after [BarringtonImmermanStraubing1990], [Vollmer1999,
Definition 4.28]): constant-depth, polynomial-size/fan-in single-output `Unbounded.signature`
circuit families whose binary direct connection language lies in
`Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC0 : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ac0DirectConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ AC⁰`**. -/
theorem DLOGTIMEUniformAC0_subset_AC0 : DLOGTIMEUniformAC0 ⊆ AC0 := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ConstDepth.mem_iff.mpr ⟨d, s, hs, fun n =>
    ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- Translating an `Unbounded.signature` circuit family into `Unbounded.extSignature` via
`Unbounded.toExt` preserves its binary direct connection language verbatim. -/
theorem directConnectionLanguage_mapOp_toExt
    (C : ∀ n, Circuit Unbounded.signature n 1) :
    directConnectionLanguage (fun n => (C n).mapOp Unbounded.toExt) =
      ac0DirectConnectionLanguage C := by
  ext ⟨tag, n, a0, a1, a2⟩
  simp only [directConnectionLanguage, ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
  match tag with
  | 0 => simp only [Circuit.mapOp_outputs]; exact Iff.rfl
  | 1 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program, Program.lines_mapOp, Line.mapOp_op]
    refine exists_congr fun hg => ?_
    cases ((C n).program.lines ⟨a0, hg⟩).op <;> rfl
  | 2 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program]
    exact exists_congr fun hg => exists_wires_mapOp Unbounded.toExt (C n).program ⟨a0, hg⟩ a1 a2
  | tag + 3 => exact Iff.rfl

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ DLOGTIME`-uniform `TC⁰`**: embedding `Unbounded.signature` into
`Unbounded.extSignature` via `Unbounded.toExt` preserves the binary direct connection language
verbatim. -/
theorem DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs, ?_, fun n => ?_⟩
  · rwa [directConnectionLanguage_mapOp_toExt]
  · refine ⟨(hC n).1.mapOp, ?_, ?_, ?_⟩
    · simpa only [Circuit.depth_mapOp] using (hC n).2.1
    · simpa only [Circuit.size_mapOp] using (hC n).2.2.1
    · simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ DLOGTIME`-uniform `TC⁰`**: witnessed unconditionally by
`Language.ofSlices majority` (from `majority_mem_DLOGTIMEUniformTC0` and
`majority_notMem_AC0`). -/
theorem DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0 :=
  (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0).2
    ⟨Language.ofSlices majority, majority_mem_DLOGTIMEUniformTC0,
      fun h => majority_notMem_AC0 (DLOGTIMEUniformAC0_subset_AC0 h)⟩

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ AC⁰`**: every unary-slice language `{w | w.length ∈ S}` lies in
non-uniform `AC⁰` (by a 1-gate constant circuit at each length), giving uncountably many languages
in `AC⁰`, whereas `DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 ⊆ P encBits` is countable. -/
theorem DLOGTIMEUniformAC0_ssubset_AC0 : DLOGTIMEUniformAC0 ⊂ AC0 := by
  classical
  refine (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_AC0).2 ?_
  by_contra hnot
  push Not at hnot
  have hsub : AC0 ⊆ Complexity.P encBits := fun L hL =>
    DLOGTIMEUniformTC0_subset_P (DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 (hnot L hL))
  let unaryLang : Set ℕ → Language Bool := fun S => {w | w.length ∈ S}
  have hunary_AC0 (S : Set ℕ) : unaryLang S ∈ AC0 := by
    refine ConstDepth.mem_iff.mpr ⟨1, fun _ => 1, by fun_prop, fun n => ?_⟩
    refine ⟨Unbounded.constCircuit (Signature.Hom.id _) (decide (n ∈ S)),
      fun x => funext fun _ => ?_, Unbounded.depth_constCircuit_le _,
      (Unbounded.size_constCircuit _).le⟩
    rw [Unbounded.eval_constCircuit, single, Bool.eq_iff_iff, decide_eq_true_eq,
      Language.slice_eq_true_iff]
    change n ∈ S ↔ (List.ofFn x).length ∈ S
    rw [List.length_ofFn]
  have hinj : Function.Injective fun S : Set ℕ =>
      (⟨unaryLang S, hsub (hunary_AC0 S)⟩ : Complexity.P encBits) := by
    intro S T hST
    ext n
    have hmem := Set.ext_iff.mp (congrArg Subtype.val hST) (List.replicate n false)
    simpa only [unaryLang, Set.mem_ofPred_eq, List.length_replicate] using hmem
  have : Countable (Complexity.P encBits) := (Complexity.countable_P encBits).to_subtype
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

/-! ### `LH ⊆ DLOGTIMEUniformAC0`: ordered `FO(≤, BIT)` compilation -/

private def evalTermNat (n : ℕ) (env : ℕ → ℕ) {m : ℕ} :
    (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr i) => env i.val
  | .func (.inl f) _ => f.elim
  | .func (.inr c) _ => c.index n

private theorem evalTermNat_eq_realize {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
    (v : Fin m → Fin w.length) (env : ℕ → ℕ)
    (henv : ∀ r : Fin m, env r.val = (v r).val) :
    evalTermNat w.length env t =
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
        (Sum.elim Empty.elim v) t).val := by
  rcases t with (e | i) | ⟨f | c, _⟩
  · exact e.elim
  · exact henv i
  · exact f.elim
  · cases c <;> rfl

private theorem evalTermNat_lt {n m : ℕ} (hn : 2 ≤ n) {env : ℕ → ℕ}
    (henv : ∀ r : Fin m, env r.val < n)
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m)) :
    evalTermNat n env t < n := by
  rcases t with (e | i) | ⟨f | c, _⟩
  · exact e.elim
  · exact henv i
  · exact f.elim
  · exact c.index_lt hn

private theorem evalTermNat_congr {n m : ℕ} {env₁ env₂ : ℕ → ℕ}
    (h : ∀ r : Fin m, env₁ r.val = env₂ r.val)
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m)) :
    evalTermNat n env₁ t = evalTermNat n env₂ t := by
  rcases t with (e | i) | ⟨f | c, _⟩
  · exact e.elim
  · exact h i
  · exact f.elim
  · rfl

/-- Input-independent numeric/logical atomic formulas over ordered binary words with `m` bound
variables. -/
private inductive StaticAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
  | lt (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
  | le (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
  | bit (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))

private def StaticAtom.eval (n : ℕ) (env : ℕ → ℕ) {m : ℕ} : StaticAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (evalTermNat n env t₁ = evalTermNat n env t₂)
  | .lt t₁ t₂ => decide (evalTermNat n env t₁ < evalTermNat n env t₂)
  | .le t₁ t₂ => decide (evalTermNat n env t₁ ≤ evalTermNat n env t₂)
  | .bit t₁ t₂ => (evalTermNat n env t₁).testBit (evalTermNat n env t₂)

private theorem StaticAtom.eval_congr {n m : ℕ} {env₁ env₂ : ℕ → ℕ}
    (h : ∀ r : Fin m, env₁ r.val = env₂ r.val) (a : StaticAtom m) :
    a.eval n env₁ = a.eval n env₂ := by
  cases a <;> simp only [StaticAtom.eval, evalTermNat_congr h]

/-- First-order AST over `{static, letter, not, or, all}` so every AST node compiles to one gate
per variable assignment. -/
private inductive FOAst : ℕ → Type where
  | static {m : ℕ} (a : StaticAtom m) : FOAst m
  | letter {m : ℕ} (b : Bool)
      (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
        (Empty ⊕ Fin m)) : FOAst m
  | not {m : ℕ} (ψ : FOAst m) : FOAst m
  | or {m : ℕ} (ψ₁ ψ₂ : FOAst m) : FOAst m
  | all {m : ℕ} (ψ : FOAst (m + 1)) : FOAst m

private def FOAst.ofBoundedFormula :
    {m : ℕ} →
      (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m → FOAst m
  | _, .falsum => .static .falsum
  | _, .equal t₁ t₂ => .static (.eq t₁ t₂)
  | _, .rel (.inl .lt) ts => .static (.lt (ts 0) (ts 1))
  | _, .rel (.inl (.letter b)) ts => .letter b (ts 0)
  | _, .rel (.inr .le) ts => .static (.le (ts 0) (ts 1))
  | _, .rel (.inr .bit) ts => .static (.bit (ts 0) (ts 1))
  | _, .imp φ₁ φ₂ => .or (.not (ofBoundedFormula φ₁)) (ofBoundedFormula φ₂)
  | _, .all ψ => .all (ofBoundedFormula ψ)

private def FOAst.eval (n : ℕ) (bits : ℕ → Bool) : {m : ℕ} → FOAst m → (ℕ → ℕ) → Bool
  | _, .static a, env => a.eval n env
  | _, .letter b t, env =>
    let pos := evalTermNat n env t
    decide (pos < n) && decide (bits pos = b)
  | _, .not ψ, env => !ψ.eval n bits env
  | _, .or ψ₁ ψ₂, env => ψ₁.eval n bits env || ψ₂.eval n bits env
  | m, .all ψ, env => decide (∀ j < n, ψ.eval n bits (Function.update env m j) = true)

private theorem FOAst.eval_ofBoundedFormula {w : List Bool} (hw : 2 ≤ w.length) :
    ∀ {m : ℕ}
      (φ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m)
      (v : Fin m → Fin w.length) (env : ℕ → ℕ),
      (∀ r : Fin m, env r.val = (v r).val) →
      ((FOAst.ofBoundedFormula φ).eval w.length (fun i => w.getD i false) env = true ↔
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ Empty.elim v)
  | _, .falsum, _, _, _ => by
    change false = true ↔ False
    simp only [Bool.false_eq_true]
  | _, .equal t₁ t₂, v, env, henv => by
    change decide (evalTermNat w.length env t₁ = evalTermNat w.length env t₂) = true ↔
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) t₁ =
        @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) t₂
    rw [decide_eq_true_eq, evalTermNat_eq_realize hw t₁ v env henv,
      evalTermNat_eq_realize hw t₂ v env henv, Fin.val_inj]
  | _, .rel (.inl .lt) ts, v, env, henv => by
    let xs : Fin 2 → Fin w.length := fun i =>
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
    simp only [FOAst.ofBoundedFormula, FOAst.eval, StaticAtom.eval, decide_eq_true_eq,
      evalTermNat_eq_realize hw _ v env henv]
    exact Fin.lt_def.symm.trans (Cslib.Logic.WordMSO.wordStructure.relMap_ltSymb w xs).symm
  | _, .rel (.inl (.letter b)) ts, v, env, henv => by
    let xs : Fin 1 → Fin w.length := fun i =>
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
    have hval : evalTermNat w.length env (ts 0) = (xs 0).val :=
      evalTermNat_eq_realize hw _ v env henv
    change (decide (evalTermNat w.length env (ts 0) < w.length) &&
        decide (w.getD (evalTermNat w.length env (ts 0)) false = b)) = true ↔ _
    rw [hval, decide_eq_true (xs 0).isLt, Bool.true_and, decide_eq_true_eq,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (xs 0).isLt, Option.getD_some]
    exact (Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb w b xs).symm
  | _, .rel (.inr .le) ts, v, env, henv => by
    change decide (evalTermNat w.length env (ts 0) ≤ evalTermNat w.length env (ts 1)) = true ↔
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts 0) ≤
        @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts 1))
    rw [decide_eq_true_eq, evalTermNat_eq_realize hw (ts 0) v env henv,
      evalTermNat_eq_realize hw (ts 1) v env henv, Fin.le_def]
  | _, .rel (.inr .bit) ts, v, env, henv => by
    change (evalTermNat w.length env (ts 0)).testBit (evalTermNat w.length env (ts 1)) = true ↔
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
          (Sum.elim Empty.elim v) (ts 0)).val.testBit
        (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
          (Sum.elim Empty.elim v) (ts 1)).val = true
    rw [evalTermNat_eq_realize hw (ts 0) v env henv, evalTermNat_eq_realize hw (ts 1) v env henv]
  | _, .imp φ₁ φ₂, v, env, henv => by
    change (!(FOAst.ofBoundedFormula φ₁).eval w.length (fun i => w.getD i false) env ||
        (FOAst.ofBoundedFormula φ₂).eval w.length (fun i => w.getD i false) env) = true ↔
      (@BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ₁ Empty.elim v →
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ₂ Empty.elim v)
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ← eval_ofBoundedFormula hw φ₁ v env henv, ← eval_ofBoundedFormula hw φ₂ v env henv]
    tauto
  | m, .all ψ, v, env, henv => by
    change decide (∀ j < w.length,
        (FOAst.ofBoundedFormula ψ).eval w.length (fun i => w.getD i false)
          (Function.update env m j) = true) = true ↔
      ∀ j : Fin w.length,
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ ψ Empty.elim
          (Fin.snoc v j)
    rw [decide_eq_true_eq]
    have hupd (j : Fin w.length) (r : Fin (m + 1)) :
        Function.update env m j.val r.val = (Fin.snoc (α := fun _ => Fin w.length) v j r).val :=
      Fin.lastCases (by simp only [Fin.val_last, Function.update_self, Fin.snoc_last])
        (fun r' => by simp only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt),
          Fin.snoc_castSucc, henv]) r
    exact ⟨fun h j => (eval_ofBoundedFormula hw ψ (Fin.snoc v j) _ (hupd j)).mp (h j.val j.isLt),
      fun h j hj => (eval_ofBoundedFormula hw ψ (Fin.snoc v ⟨j, hj⟩) _ (hupd ⟨j, hj⟩)).mpr
        (h ⟨j, hj⟩)⟩

/-- Post-order compiled node of an `FOAst`. -/
private inductive FlatNode where
  | static (m : ℕ) (a : StaticAtom m)
  | letter (m : ℕ) (b : Bool)
      (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
        (Empty ⊕ Fin m))
  | not (m : ℕ) (child : ℕ)
  | or (m : ℕ) (left right : ℕ)
  | all (m : ℕ) (body : ℕ)

private def FlatNode.maxArity : FlatNode → ℕ
  | .static m _ | .letter m _ _ | .not m _ | .or m _ _ => m
  | .all m _ => m + 1

/-- Well-formedness of a flat post-order node at index `idx` under arity ceiling `K`. -/
private def FlatNode.Valid (K idx : ℕ) : FlatNode → Prop
  | .static m _ | .letter m _ _ => m ≤ K
  | .not m c => m ≤ K ∧ c < idx
  | .or m l r => m ≤ K ∧ l < idx ∧ r < idx
  | .all m b => m + 1 ≤ K ∧ b < idx

private def compileAcc (acc : List FlatNode) : {m : ℕ} → FOAst m → List FlatNode
  | m, .static a => acc ++ [.static m a]
  | m, .letter b t => acc ++ [.letter m b t]
  | m, .not ψ =>
    let acc₁ := compileAcc acc ψ
    acc₁ ++ [.not m (acc₁.length - 1)]
  | m, .or ψ₁ ψ₂ =>
    let acc₁ := compileAcc acc ψ₁
    let acc₂ := compileAcc acc₁ ψ₂
    acc₂ ++ [.or m (acc₁.length - 1) (acc₂.length - 1)]
  | m, .all ψ =>
    let acc₁ := compileAcc acc ψ
    acc₁ ++ [.all m (acc₁.length - 1)]

private def maxListArity (nodes : List FlatNode) : ℕ :=
  nodes.foldl (fun acc node => max acc node.maxArity) 0

private theorem le_maxListArity_of_mem {nodes : List FlatNode} {node : FlatNode}
    (h : node ∈ nodes) : node.maxArity ≤ maxListArity nodes := by
  have hfold (l : List FlatNode) (init : ℕ) :
      init ≤ l.foldl (fun a x => max a x.maxArity) init ∧
      ∀ x ∈ l, x.maxArity ≤ l.foldl (fun a y => max a y.maxArity) init := by
    induction l generalizing init with
    | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max init a.maxArity)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  exact (hfold nodes 0).2 node h

/-! #### Bit-packed gate arithmetic -/

private abbrev gateCoord (w g r : ℕ) : ℕ :=
  (g / 2 ^ (r * w)) % 2 ^ w

private theorem gateCoord_mul_two_pow_add {w M r a b : ℕ} (hr : r < M) :
    gateCoord w (a * 2 ^ (M * w) + b) r = gateCoord w b r := by
  have hsplit : M * w = r * w + (w + (M - 1 - r) * w) := by
    have : M = r + (1 + (M - 1 - r)) := by omega
    conv_lhs => rw [this]
    ring
  have hpow1 : a * 2 ^ (M * w) = 2 ^ (r * w) * (a * 2 ^ (w + (M - 1 - r) * w)) := by
    rw [hsplit, pow_add]; ring
  have hpow2 : a * 2 ^ (w + (M - 1 - r) * w) = 2 ^ w * (a * 2 ^ ((M - 1 - r) * w)) := by
    rw [pow_add]; ring
  rw [gateCoord, gateCoord, hpow1, Nat.mul_add_div (by positivity), hpow2, Nat.mul_add_mod]

private theorem gateCoord_mod_two_pow {w M r g : ℕ} (hr : r < M) :
    gateCoord w (g % 2 ^ (M * w)) r = gateCoord w g r := by
  have h := gateCoord_mul_two_pow_add (w := w) (M := M) (r := r) (a := g / 2 ^ (M * w))
    (b := g % 2 ^ (M * w)) hr
  rw [Nat.mul_comm, Nat.div_add_mod] at h
  exact h.symm

private theorem childGate_lt_parent {w K c id g : ℕ} (hc : c < id) (hid : id = g / 2 ^ (K * w)) :
    c * 2 ^ (K * w) + g % 2 ^ (K * w) < g := by
  have hmod : g % 2 ^ (K * w) < 2 ^ (K * w) := Nat.mod_lt _ (by positivity)
  have hle : (c + 1) * 2 ^ (K * w) ≤ (g / 2 ^ (K * w)) * 2 ^ (K * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdiv : (g / 2 ^ (K * w)) * 2 ^ (K * w) ≤ g := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le g _
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

private theorem allChildGate_low_lt {w K m j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    j * 2 ^ (m * w) + g % 2 ^ (m * w) < 2 ^ (K * w) := by
  have hmod : g % 2 ^ (m * w) < 2 ^ (m * w) := Nat.mod_lt _ (by positivity)
  have hstep : (j + 1) * 2 ^ (m * w) ≤ 2 ^ w * 2 ^ (m * w) := Nat.mul_le_mul_right _ (by omega)
  have hpow : 2 ^ w * 2 ^ (m * w) = 2 ^ ((m + 1) * w) := by rw [← pow_add]; congr 1; ring
  have hle : 2 ^ ((m + 1) * w) ≤ 2 ^ (K * w) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hm)
  rw [Nat.add_mul, Nat.one_mul] at hstep
  omega

private theorem allChildGate_lt_parent {w K m b id j g : ℕ} (hb : b < id)
    (hid : id = g / 2 ^ (K * w)) (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w)) < g := by
  have hlow := allChildGate_low_lt (g := g) hm hj
  have hle : (b + 1) * 2 ^ (K * w) ≤ (g / 2 ^ (K * w)) * 2 ^ (K * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdiv : (g / 2 ^ (K * w)) * 2 ^ (K * w) ≤ g := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le g _
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

private theorem gateCoord_allChild {w K m b j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w)
    (r : Fin (m + 1)) :
    gateCoord w (b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w))) r.val =
      Function.update (gateCoord w g) m j r.val := by
  refine Fin.lastCases ?_ (fun r' => ?_) r
  · simp only [Fin.val_last, Function.update_self]
    rw [gateCoord_mul_two_pow_add (by omega : m < K), gateCoord,
      Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity)), Nat.mod_eq_of_lt hj]
  · simp only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
    have hrew : b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w)) =
        (b * 2 ^ ((K - m) * w) + j) * 2 ^ (m * w) + g % 2 ^ (m * w) := by
      have hsplit : 2 ^ (K * w) = 2 ^ ((K - m) * w) * 2 ^ (m * w) := by
        rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [hsplit]; ring
    rw [hrew, gateCoord_mul_two_pow_add r'.isLt, gateCoord_mod_two_pow r'.isLt]

private theorem toNat_castLE {n a b : ℕ} (h : a ≤ b) (w : Wire n a) :
    (Wire.castLE h w).toNat = w.toNat := by
  cases w <;> rfl

/-! #### Flat-table `AC⁰` circuit construction for `n ≥ 2` -/

private def nodeKindCode (n g : ℕ) : FlatNode → ℕ
  | .static _ a => if a.eval n (gateCoord (Nat.size n) g) then 1 else 2
  | .letter _ b t =>
    if evalTermNat n (gateCoord (Nat.size n) g) t < n then (if b then 1 else 0) else 2
  | .not _ _ => 0
  | .or _ _ _ => 2
  | .all _ _ => 1

private def nodeEdgeMatch (K n g j v : ℕ) : FlatNode → Bool
  | .static _ _ => false
  | .letter _ _ t =>
    let pos := evalTermNat n (gateCoord (Nat.size n) g) t
    decide (pos < n) && decide (j = 0) && decide (v = pos)
  | .not _ c =>
    decide (j = 0) && decide (v = n + (c * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))
  | .or _ l r =>
    (decide (j = 0) && decide (v = n + (l * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))) ||
    (decide (j = 1) && decide (v = n + (r * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n))))
  | .all m b =>
    decide (j < n) &&
    decide (v = n + (b * 2 ^ (K * Nat.size n) +
      (j * 2 ^ (m * Nat.size n) + g % 2 ^ (m * Nat.size n))))

private def flatGateLineOfNode (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n g :=
  let w := Nat.size n
  let stride := 2 ^ (K * w)
  match node, hv with
  | .static _ a, _ =>
    if a.eval n (gateCoord w g) then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  | .letter _ b t, _ =>
    let pos := evalTermNat n (gateCoord w g) t
    if hpos : pos < n then
      if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
    else ⟨.or 0, Fin.elim0⟩
  | .not _ c, hv =>
    ⟨.not, fun _ => .gate ⟨c * stride + g % stride, childGate_lt_parent hv.2 rfl⟩⟩
  | .or _ l r, hv =>
    ⟨.or 2, fun j =>
      if j.val = 0 then .gate ⟨l * stride + g % stride, childGate_lt_parent hv.2.1 rfl⟩
      else .gate ⟨r * stride + g % stride, childGate_lt_parent hv.2.2 rfl⟩⟩
  | .all m b, hv =>
    ⟨.and n, fun j =>
      .gate ⟨b * stride + (j.val * 2 ^ (m * w) + g % 2 ^ (m * w)),
        allChildGate_lt_parent hv.2 rfl hv.1 (lt_trans j.isLt (Nat.lt_size_self n))⟩⟩

private theorem flatGateLineOfNode_arity_le (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (flatGateLineOfNode K n g node hv).op.arity ≤ n + 2 := by
  cases node with
  | static _ _ | letter _ _ _ =>
    simp only [flatGateLineOfNode]; split_ifs <;> simp only [Unbounded.Op.arity] <;> omega
  | not _ _ | or _ _ _ | all _ _ => simp only [flatGateLineOfNode, Unbounded.Op.arity]; omega

private theorem flatGateLineOfNode_kind (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (AC0GateKind.ofOp (flatGateLineOfNode K n g node hv).op).toNat = nodeKindCode n g node := by
  cases node with
  | static _ _ => simp only [flatGateLineOfNode, nodeKindCode]; split_ifs <;> rfl
  | letter _ b _ => simp only [flatGateLineOfNode, nodeKindCode]; split_ifs <;> cases b <;> rfl
  | not _ _ | or _ _ _ | all _ _ => rfl

private theorem flatGateLineOfNode_edge_iff (K n g j v : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (∃ hj : j < (flatGateLineOfNode K n g node hv).op.arity,
      ((flatGateLineOfNode K n g node hv).wires ⟨j, hj⟩).toNat = v) ↔
      nodeEdgeMatch K n g j v node = true := by
  cases node with
  | static _ _ =>
    dsimp only [flatGateLineOfNode]
    simp only [nodeEdgeMatch, Bool.false_eq_true, iff_false, not_exists]
    split_ifs <;> (intro hj; simp only [Unbounded.Op.arity] at hj; omega)
  | letter _ b t =>
    dsimp only [flatGateLineOfNode]
    simp only [nodeEdgeMatch, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hpos : evalTermNat n (gateCoord (Nat.size n) g) t < n
    · rw [dite_eq_left hpos]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Unbounded.Op.arity, hpos, true_and] <;>
        exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
    · rw [dite_eq_right hpos]
      simp only [Unbounded.Op.arity, hpos, false_and, iff_false, not_exists]; intro hj; omega
  | not _ _ =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
  | or _ _ _ =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hj, hw⟩
      by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, Wire.toNat_gate] at hw
      · exact Or.inl ⟨hj0, hw.symm⟩
      · exact Or.inr ⟨by omega, hw.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, rfl⟩
  | all _ _ =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩⟩

private theorem wire_ne_gate_of_letter {n g : ℕ} (b : Bool) (pos : ℕ) [hdec : Decidable (pos < n)] :
    let line : Line Unbounded.signature n g :=
      if hpos : pos < n then
        if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
        else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    ∀ (a : Fin line.op.arity) (j : Fin g), line.wires a ≠ .gate j := by
  cases hdec with
  | isFalse _ => intro _ a; exact a.elim0
  | isTrue _ => cases b <;> (intro _ _ _ h; cases h)

private theorem flatGateLineOfNode_gate_div_lt (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n)))
    (a : Fin (flatGateLineOfNode K n g node hv).op.arity) (j : Fin g)
    (hw : (flatGateLineOfNode K n g node hv).wires a = .gate j) :
    j.val / 2 ^ (K * Nat.size n) < g / 2 ^ (K * Nat.size n) := by
  cases node with
  | static _ _ => dsimp only [flatGateLineOfNode] at a; split_ifs at a <;> exact a.elim0
  | letter _ b t =>
    exact False.elim (wire_ne_gate_of_letter b (evalTermNat n (gateCoord (Nat.size n) g) t) a j hw)
  | not _ _ =>
    dsimp only [flatGateLineOfNode] at hw
    rw [← congrArg Fin.val (Wire.gate.inj hw),
      Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity))]
    exact hv.2
  | or _ _ _ =>
    dsimp only [flatGateLineOfNode] at hw
    split_ifs at hw <;>
      rw [← congrArg Fin.val (Wire.gate.inj hw),
        Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity))]
    · exact hv.2.1
    · exact hv.2.2
  | all m _ =>
    dsimp only [flatGateLineOfNode] at hw
    rw [← congrArg Fin.val (Wire.gate.inj hw),
      Nat.mul_add_div_of_lt _ (allChildGate_low_lt hv.1 (lt_trans a.isLt (Nat.lt_size_self n)))]
    exact hv.2

private def flatGateLine (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (n : ℕ) (k : Fin (nodes.length * 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n k.val :=
  have hid : k.val / 2 ^ (K * Nat.size n) < nodes.length :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr k.isLt
  flatGateLineOfNode K n k.val nodes[k.val / 2 ^ (K * Nat.size n)] (hvalid _ hid)

private def flatCircuit (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) : Circuit Unbounded.signature n 1 where
  size := nodes.length * 2 ^ (K * Nat.size n)
  program := Program.ofLines (flatGateLine nodes K hvalid n)
  outputs := fun _ =>
    .gate ⟨(nodes.length - 1) * 2 ^ (K * Nat.size n),
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩

private theorem flatCircuit_fanInAtMost (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).FanInAtMost (n + 2) := by
  rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
  intro k
  dsimp only [flatCircuit] at k ⊢
  rw [Program.lines_ofLines]
  exact flatGateLineOfNode_arity_le K n k.val _ _

private theorem flatCircuit_depth_le (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).depth ≤ nodes.length := by
  set stride := 2 ^ (K * Nat.size n)
  set f := flatGateLine nodes K hvalid n
  have hgate : ∀ id : ℕ, ∀ k : Fin (nodes.length * stride),
      k.val / stride = id → (Program.ofLines f).depths k ≤ id + 1 := by
    intro id
    induction id using Nat.strong_induction_on with
    | _ id ih =>
      intro k hk
      rw [Program.depths_eq_depth_lines, Program.lines_ofLines, ← Line.depthWith_one,
        Line.depthWith_eq_sup]
      simp only [Pi.one_apply, Line.mapWires, Function.comp_apply]
      refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
      cases hwf : (f k).wires a with
      | input _ => simp only [Wire.castLE, Program.wireDepths_input, Nat.zero_le]
      | gate j' =>
        simp only [Wire.castLE, Program.wireDepths_gateWire]
        have hj_lt : j'.val / stride < id :=
          hk ▸ flatGateLineOfNode_gate_div_lt K n k.val _ _ a j' hwf
        exact Nat.le_of_lt_succ (Nat.lt_of_le_of_lt
          (ih (j'.val / stride) hj_lt (j'.castLE k.isLt.le) rfl) (Nat.succ_lt_succ hj_lt))
  rw [Circuit.depth_le_iff]
  intro _
  have hle := hgate (nodes.length - 1) ⟨(nodes.length - 1) * stride,
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩ (Nat.mul_div_cancel _ (by positivity))
  change (Program.ofLines f).depths ⟨(nodes.length - 1) * stride, _⟩ ≤ nodes.length
  omega

/-! #### Compilation correctness and semantic equivalence -/

private theorem compileAcc_prefix_lt (acc : List FlatNode) {m : ℕ} (φ : FOAst m) :
    acc <+: compileAcc acc φ ∧ acc.length < (compileAcc acc φ).length := by
  induction φ generalizing acc with
  | static _ | letter _ _ =>
    refine ⟨List.prefix_append _ _, ?_⟩
    simp only [compileAcc, List.length_append, List.length_singleton]; omega
  | not _ ih | all _ ih =>
    obtain ⟨hp, hl⟩ := ih acc
    refine ⟨hp.trans (List.prefix_append _ _), ?_⟩
    simp only [compileAcc, List.length_append, List.length_singleton]; omega
  | or _ _ ih₁ ih₂ =>
    obtain ⟨hp₁, hl₁⟩ := ih₁ acc
    obtain ⟨hp₂, hl₂⟩ := ih₂ (compileAcc acc _)
    refine ⟨hp₁.trans (hp₂.trans (List.prefix_append _ _)), ?_⟩
    simp only [compileAcc, List.length_append, List.length_singleton]; omega

private theorem compileAcc_valid (acc : List FlatNode) {m : ℕ} (φ : FOAst m) :
    (∀ i (hi : i < acc.length), FlatNode.Valid (maxListArity acc) i acc[i]) →
    ∀ i (hi : i < (compileAcc acc φ).length),
      FlatNode.Valid (maxListArity (compileAcc acc φ)) i (compileAcc acc φ)[i] := by
  have hmono {K₁ K₂ idx : ℕ} {node : FlatNode} (hK : K₁ ≤ K₂) (hv : node.Valid K₁ idx) :
      node.Valid K₂ idx := by
    cases node with
    | static _ _ | letter _ _ _ => exact hv.trans hK
    | not _ _ | or _ _ _ | all _ _ => exact ⟨hv.1.trans hK, hv.2⟩
  have happend (l : List FlatNode) (node : FlatNode)
      (hl : ∀ i (hi : i < l.length), FlatNode.Valid (maxListArity l) i l[i])
      (hnode : FlatNode.Valid node.maxArity l.length node)
      (i : ℕ) (hi : i < (l ++ [node]).length) :
      FlatNode.Valid (maxListArity (l ++ [node])) i (l ++ [node])[i] := by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < l.length
    · rw [List.getElem_append_left hlt]
      refine hmono ?_ (hl i hlt)
      simp only [maxListArity, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact le_max_left _ _
    · obtain rfl : i = l.length := by omega
      rw [List.getElem_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem_singleton] using
        hmono (le_maxListArity_of_mem
          (List.mem_append_right l (List.mem_singleton_self node))) hnode
  induction φ generalizing acc with
  | @static m a => exact fun hacc => happend acc (.static m a) hacc le_rfl
  | @letter m b t => exact fun hacc => happend acc (.letter m b t) hacc le_rfl
  | @not m ψ ih =>
    intro hacc; have := (compileAcc_prefix_lt acc ψ).2
    exact happend _ (.not m _) (ih acc hacc) ⟨le_rfl, by omega⟩
  | @or m ψ₁ ψ₂ ih₁ ih₂ =>
    intro hacc
    have := (compileAcc_prefix_lt acc ψ₁).2
    obtain ⟨hp₂, hl₂⟩ := compileAcc_prefix_lt (compileAcc acc ψ₁) ψ₂
    have := hp₂.length_le
    exact happend _ (.or m _ _) (ih₂ _ (ih₁ acc hacc)) ⟨le_rfl, by omega, by omega⟩
  | @all m ψ ih =>
    intro hacc; have := (compileAcc_prefix_lt acc ψ).2
    exact happend _ (.all m _) (ih acc hacc) ⟨le_rfl, by omega⟩

private theorem eval_letterLine {n N g : ℕ} {p : Program Unbounded.signature n N}
    {x : Fin n → Bool} (b : Bool) {pos : ℕ} (hpos : pos < n) (hg : g ≤ N) :
    let line : Line Unbounded.signature n g :=
      if h : pos < n then
        if b then ⟨.and 1, fun _ => .input ⟨pos, h⟩⟩ else ⟨.not, fun _ => .input ⟨pos, h⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    Unbounded.interpretation line.op (fun a => p.trace Unbounded.interpretation x
      (Wire.castLE hg (line.wires a))) = decide (x ⟨pos, hpos⟩ = b) := by
  intro line
  have step : ∀ (l₁ l₂ : Line Unbounded.signature n g), l₁ = l₂ →
      Unbounded.interpretation l₁.op (fun a => p.trace Unbounded.interpretation x
        (Wire.castLE hg (l₁.wires a))) =
      Unbounded.interpretation l₂.op (fun a => p.trace Unbounded.interpretation x
        (Wire.castLE hg (l₂.wires a))) := by
    rintro _ _ rfl; rfl
  cases b
  · rw [step line ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
      (by simp only [line, hpos, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte])]
    simp only [Unbounded.interpretation_not, Wire.castLE, Program.trace_input]
    cases x ⟨pos, hpos⟩ <;> rfl
  · rw [step line ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
      (by simp only [line, hpos, ↓reduceDIte, ↓reduceIte])]
    simp only [Unbounded.interpretation_and, Wire.castLE, Program.trace_input, Fin.forall_fin_one]

private theorem flatCircuit_trace_gate {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n : ℕ} (x : BitString n) (l : List FlatNode) (node : FlatNode) (hpref : l ++ [node] <+: nodes)
    (g : Fin (nodes.length * 2 ^ (K * Nat.size n)))
    (hgid : g.val / 2 ^ (K * Nat.size n) = (l ++ [node]).length - 1) :
    ∃ hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)),
      g.val / 2 ^ (K * Nat.size n) = l.length ∧
      (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x (.gate g) =
      Unbounded.interpretation (flatGateLineOfNode K n g.val node hv).op fun a =>
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (Wire.castLE g.isLt.le ((flatGateLineOfNode K n g.val node hv).wires a)) := by
  have hgid' : g.val / 2 ^ (K * Nat.size n) = l.length := by
    simp only [List.length_append, List.length_singleton] at hgid; omega
  have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mpr g.isLt
  have hget := List.IsPrefix.getElem hpref (i := l.length)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hnode : nodes[g.val / 2 ^ (K * Nat.size n)]'hlt = node := by
    simpa only [hgid', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      using hget.symm
  have hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)) := hnode ▸ hvalid _ hlt
  refine ⟨hv, hgid', ?_⟩
  rw [Program.trace_gate, Program.lines_ofLines]
  have hcongr : ∀ (l₁ l₂ : Line Unbounded.signature n g.val), l₁ = l₂ →
      Unbounded.interpretation l₁.op (fun a =>
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (Wire.castLE g.isLt.le (l₁.wires a))) =
      Unbounded.interpretation l₂.op (fun a =>
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (Wire.castLE g.isLt.le (l₂.wires a))) := by
    rintro _ _ rfl; rfl
  simp only [flatGateLine, Line.mapWires, Function.comp_apply]
  have hline : ∀ (nd : FlatNode) (h₁ : nd.Valid K (g.val / 2 ^ (K * Nat.size n))), nd = node →
      flatGateLineOfNode K n g.val nd h₁ = flatGateLineOfNode K n g.val node hv := by
    rintro _ _ rfl; rfl
  exact hcongr _ _ (hline _ _ hnode)

private theorem flatCircuit_eval_compileAcc {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n : ℕ} (hn : 2 ≤ n) (x : BitString n) :
    ∀ {m : ℕ} (φ : FOAst m) (acc : List FlatNode),
      compileAcc acc φ <+: nodes →
      ∀ (env : ℕ → ℕ) (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
        g.val / 2 ^ (K * Nat.size n) = (compileAcc acc φ).length - 1 →
        (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = env r.val) →
        (∀ r : Fin m, env r.val < n) →
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) = φ.eval n (fun i => (List.ofFn x).getD i false) env := by
  set prog := Program.ofLines (flatGateLine nodes K hvalid n)
  set bits : ℕ → Bool := fun i => (List.ofFn x).getD i false
  have heval_child {m : ℕ} {ψ : FOAst m} {acc' : List FlatNode}
      (ih : ∀ acc, compileAcc acc ψ <+: nodes →
        ∀ env (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
          g.val / 2 ^ (K * Nat.size n) = (compileAcc acc ψ).length - 1 →
          (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = env r.val) →
          (∀ r : Fin m, env r.val < n) →
          prog.trace Unbounded.interpretation x (.gate g) = ψ.eval n bits env)
      (hpref' : compileAcc acc' ψ <+: nodes) (env : ℕ → ℕ)
      (g : Fin (nodes.length * 2 ^ (K * Nat.size n))) (hvm : m ≤ K)
      (henv : ∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = env r.val)
      (hlt : ∀ r : Fin m, env r.val < n)
      (hc_lt : (compileAcc acc' ψ).length - 1 < g.val / 2 ^ (K * Nat.size n)) :
      prog.trace Unbounded.interpretation x (.gate ⟨((compileAcc acc' ψ).length - 1) *
        2 ^ (K * Nat.size n) + g.val % 2 ^ (K * Nat.size n),
        lt_trans (childGate_lt_parent hc_lt rfl) g.isLt⟩) = ψ.eval n bits env :=
    ih acc' hpref' env _ (Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity)))
      (fun r => by rw [gateCoord_mul_two_pow_add (lt_of_lt_of_le r.isLt hvm),
        gateCoord_mod_two_pow (lt_of_lt_of_le r.isLt hvm), henv r]) hlt
  intro m φ
  induction φ with
  | @static m a =>
    intro acc hpref env g hgid henv _
    obtain ⟨hv, _, htr⟩ := flatCircuit_trace_gate hvalid x acc (.static m a) hpref g hgid
    rw [htr, FOAst.eval, ← a.eval_congr henv]
    dsimp only [flatGateLineOfNode]
    cases a.eval n (gateCoord (Nat.size n) g.val)
    · exact decide_eq_false fun ⟨j, _⟩ => j.elim0
    · exact decide_eq_true fun j => j.elim0
  | @letter m b t =>
    intro acc hpref env g hgid henv hlt
    obtain ⟨hv, _, htr⟩ := flatCircuit_trace_gate hvalid x acc (.letter m b t) hpref g hgid
    have hpos_eq : evalTermNat n (gateCoord (Nat.size n) g.val) t = evalTermNat n env t :=
      evalTermNat_congr henv t
    have hpos : evalTermNat n (gateCoord (Nat.size n) g.val) t < n :=
      hpos_eq ▸ evalTermNat_lt hn hlt t
    rw [htr, FOAst.eval]
    dsimp only [flatGateLineOfNode]
    rw [eval_letterLine b hpos g.isLt.le,
      show decide (evalTermNat n env t < n) = true from decide_eq_true (hpos_eq ▸ hpos),
      Bool.true_and]
    simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hpos_eq ▸ hpos, ↓reduceDIte,
      Option.getD_some, hpos_eq]
  | @not m ψ ih =>
    intro acc hpref env g hgid henv hlt
    have hlen₁ := (compileAcc_prefix_lt acc ψ).2
    obtain ⟨hv, hgid', htr⟩ := flatCircuit_trace_gate hvalid x _ (.not m _) hpref g hgid
    rw [htr]
    simp only [flatGateLineOfNode, FOAst.eval, Unbounded.interpretation_not, Wire.castLE,
      Fin.castLE_mk]
    exact congrArg (!·) (heval_child ih ((List.prefix_append _ _).trans hpref) env g hv.1 henv hlt
      (by omega))
  | @or m ψ₁ ψ₂ ih₁ ih₂ =>
    intro acc hpref env g hgid henv hlt
    have hlen₁ := (compileAcc_prefix_lt acc ψ₁).2
    obtain ⟨hp₂, hlen₂⟩ := compileAcc_prefix_lt (compileAcc acc ψ₁) ψ₂
    obtain ⟨hv, hgid', htr⟩ := flatCircuit_trace_gate hvalid x _ (.or m _ _) hpref g hgid
    have hpref₂ : compileAcc (compileAcc acc ψ₁) ψ₂ <+: nodes :=
      (List.prefix_append _ _).trans hpref
    have hle12 := hp₂.length_le
    have hleft := heval_child ih₁ (hp₂.trans hpref₂) env g hv.1 henv hlt (by omega)
    have hright := heval_child ih₂ hpref₂ env g hv.1 henv hlt (by omega)
    dsimp only [prog] at hleft hright
    rw [htr]
    simp only [flatGateLineOfNode, FOAst.eval, Unbounded.interpretation_or]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_two, Fin.val_zero, ↓reduceIte,
      Fin.val_one, Nat.one_ne_zero, Wire.castLE, Fin.castLE_mk, hleft, hright]
  | @all m ψ ih =>
    intro acc hpref env g hgid henv hlt
    have hlen₁ := (compileAcc_prefix_lt acc ψ).2
    obtain ⟨hv, hgid', htr⟩ := flatCircuit_trace_gate hvalid x _ (.all m _) hpref g hgid
    have hchild (j : Fin n) :
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate ⟨((compileAcc acc ψ).length - 1) * 2 ^ (K * Nat.size n) +
            (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n)),
            lt_trans (allChildGate_lt_parent (by omega) rfl hv.1
              (lt_trans j.isLt (Nat.lt_size_self n))) g.isLt⟩) =
        ψ.eval n bits (Function.update env m j.val) :=
      have hjw := lt_trans j.isLt (Nat.lt_size_self n)
      ih acc ((List.prefix_append _ _).trans hpref) (Function.update env m j.val) _
        (Nat.mul_add_div_of_lt _ (allChildGate_low_lt hv.1 hjw))
        (fun r => (gateCoord_allChild hv.1 hjw r).trans
          (Fin.lastCases (by simp only [Fin.val_last, Function.update_self])
            (fun r' => by simp only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt),
              henv r']) r))
        (fun r => Fin.lastCases (by simp only [Fin.val_last, Function.update_self]; exact j.isLt)
          (fun (r' : Fin m) => by
            simp only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
            exact hlt r') r)
    rw [htr]
    simp only [flatGateLineOfNode, FOAst.eval, Unbounded.interpretation_and, Wire.castLE,
      Fin.castLE_mk]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, hchild]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.isLt⟩

/-! #### Linear-time DCL decider for compiled `FlatNode` circuits -/

private theorem deg_evalTerm {m : ℕ}
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m)) :
    ComputableInDegree
      (fun q : TC0DCLQuery => evalTermNat q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) t)
      encTC0DCLQuery encNat 1 1 := by
  rcases t with (e | i) | ⟨f | c, _⟩
  · exact e.elim
  · dsimp only [evalTermNat, gateCoord]; degree
  · exact f.elim
  · cases c <;> (dsimp only [evalTermNat, Cslib.Logic.FO.Ordered.NumericFunction.index]; degree)

private theorem deg_evalStaticAtom {m : ℕ} (a : StaticAtom m) :
    ComputableInDegree
      (fun q : TC0DCLQuery => a.eval q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0))
      encTC0DCLQuery encBool 1 1 := by
  cases a with
  | falsum => degree [StaticAtom.eval]
  | eq t₁ t₂ | lt t₁ t₂ | le t₁ t₂ | bit t₁ t₂ =>
    have := deg_evalTerm t₁; have := deg_evalTerm t₂; degree [StaticAtom.eval]

private def dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool) :
    List (FlatNode × ℕ) → TC0DCLQuery → Bool
  | [], _ => false
  | (node, idx) :: rest, q =>
    (decide (q.arg0 / 2 ^ (K * Nat.size q.inputLen) = idx) && matchNode node q) ||
    dclNodeList K matchNode rest q

private abbrev dclKindList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1)

private abbrev dclEdgeList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node

private theorem deg_nodeKindEq (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1))
      encTC0DCLQuery encBool 1 1 := by
  cases node with
  | static _ a => have := deg_evalStaticAtom a; degree [nodeKindCode]
  | letter _ _ t => have := deg_evalTerm t; degree [nodeKindCode]
  | not _ _ | or _ _ _ | all _ _ => degree [nodeKindCode]

private theorem deg_nodeEdgeMatch (K : ℕ) (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node)
      encTC0DCLQuery encBool 1 1 := by
  cases node with
  | letter _ _ t => have := deg_evalTerm t; degree [nodeEdgeMatch]
  | static _ _ | not _ _ | or _ _ _ | all _ _ => degree [nodeEdgeMatch]

private theorem deg_dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (hm : ∀ node, ComputableInDegree (matchNode node) encTC0DCLQuery encBool 1 1)
    (pairs : List (FlatNode × ℕ)) :
    ComputableInDegree (dclNodeList K matchNode pairs) encTC0DCLQuery encBool 1 1 := by
  induction pairs with
  | nil =>
    change ComputableInDegree (fun _ => false) encTC0DCLQuery encBool 1 1
    degree
  | cons p rest ih =>
    change ComputableInDegree (fun q : TC0DCLQuery =>
      (decide (q.arg0 / 2 ^ (K * Nat.size q.inputLen) = p.2) && matchNode p.1 q) ||
      dclNodeList K matchNode rest q) encTC0DCLQuery encBool 1 1
    have := hm p.1
    degree

private theorem dclNodeList_eq_true_iff (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (pairs : List (FlatNode × ℕ)) (q : TC0DCLQuery) :
    dclNodeList K matchNode pairs q = true ↔
      ∃ p ∈ pairs, q.arg0 / 2 ^ (K * Nat.size q.inputLen) = p.2 ∧ matchNode p.1 q = true := by
  induction pairs with
  | nil => simp only [dclNodeList, Bool.false_eq_true, List.not_mem_nil, false_and, exists_false]
  | cons p rest ih =>
    simp only [dclNodeList, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact ⟨fun
        | .inl ⟨h1, h2⟩ => ⟨p, .inl rfl, h1, h2⟩
        | .inr ⟨r, hr, h1, h2⟩ => ⟨r, .inr hr, h1, h2⟩,
      fun
        | ⟨_, .inl rfl, h1, h2⟩ => .inl ⟨h1, h2⟩
        | ⟨r, .inr hr, h1, h2⟩ => .inr ⟨r, hr, h1, h2⟩⟩

/-! #### Small-length (`n = 0, 1`) single-gate circuits and per-length DCL specifications -/

private def circuitLen0 (b0 : Bool) : Circuit Unbounded.signature 0 1 :=
  if b0 then Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  else Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0

private def circuitLen1 (b10 b11 : Bool) : Circuit Unbounded.signature 1 1 :=
  match b10, b11 with
  | false, false => Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0
  | true, true => Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  | false, true => Circuit.oneGate (σ := Unbounded.signature) (.and 1) fun _ => 0
  | true, false => Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0

private theorem eval_circuitLen0 (b0 : Bool) (x : BitString 0) :
    (circuitLen0 b0).eval Unbounded.interpretation x 0 = b0 := by
  cases b0 <;> simp [circuitLen0, Circuit.eval_oneGate]

private theorem eval_circuitLen1 (b10 b11 : Bool) (x : BitString 1) :
    (circuitLen1 b10 b11).eval Unbounded.interpretation x 0 = if x 0 then b11 else b10 := by
  cases b10 <;> cases b11 <;> cases h : x 0 <;> simp [circuitLen1, Circuit.eval_oneGate, h]

private def dclOneGate (n kindCode : ℕ) (hasEdge : Bool) (q : TC0DCLQuery) : Bool :=
  (decide (q.tag = 0) && decide (q.arg0 = n) && decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 1) && decide (q.arg0 = 0) && decide (q.arg1 = kindCode) &&
    decide (q.arg2 = 0)) ||
  (hasEdge && decide (q.tag = 2) && decide (q.arg0 = 0) && decide (q.arg1 = 0) &&
    decide (q.arg2 = 0))

private theorem deg_dclOneGate (n kindCode : ℕ) (hasEdge : Bool) :
    ComputableInDegree (dclOneGate n kindCode hasEdge) encTC0DCLQuery encBool 1 1 := by
  degree [dclOneGate]

private theorem dcl_oneGate_iff {n : ℕ} (op : Unbounded.Op) (wires : Fin op.arity → Fin n)
    (har : op.arity ≤ 1) (hw : ∀ i, (wires i).val = 0) (tag a0 a1 a2 : ℕ) :
    let C₁ := Circuit.oneGate (σ := Unbounded.signature) op wires
    (match tag with
      | 0 => a0 = (C₁.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C₁.size,
          (AC0GateKind.ofOp (C₁.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C₁.size)
          (hj : a1 < (C₁.program.lines ⟨a0, hg⟩).op.arity),
          ((C₁.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate n (AC0GateKind.ofOp op).toNat (decide (op.arity = 1))
      ⟨tag, n, a0, a1, a2⟩ = true := by
  intro C₁
  match tag with
  | 0 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Wire.toNat_gate, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, OfNat.zero_ne_ofNat, true_and, false_and, and_false,
      or_false]; omega
  | 1 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.one_ne_zero, Nat.reduceEqDiff, and_false, false_and, false_or,
      or_false, true_and]
    exact ⟨fun ⟨hg, hk, ha2⟩ => by
        obtain rfl : a0 = 0 := by omega
        exact ⟨⟨rfl, hk.symm⟩, ha2⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ => by subst h0 h1; exact ⟨Nat.zero_lt_one, rfl, h2⟩⟩
  | 2 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reduceEqDiff, false_and, false_or]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp har with har0 | har1
    · exact ⟨fun ⟨hg, hj, _⟩ => by
          obtain rfl : a0 = 0 := by omega
          change a1 < op.arity at hj; omega,
        fun ⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩ => by omega⟩
    · constructor
      · rintro ⟨hg, hj, hwire⟩
        obtain rfl : a0 = 0 := by omega
        change a1 < op.arity at hj
        obtain rfl : a1 = 0 := by omega
        exact ⟨⟨⟨⟨har1, trivial⟩, rfl⟩, rfl⟩, hwire.symm.trans (hw ⟨0, hj⟩)⟩
      · rintro ⟨⟨⟨⟨_, _⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Nat.zero_lt_one, show 0 < op.arity by omega, hw _⟩
  | tag + 3 =>
    simp only [dclOneGate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, Nat.reduceEqDiff, or_self]

private def kindCodeLen1 (b10 b11 : Bool) : ℕ :=
  match b10, b11 with
  | false, false => 2
  | true, true | false, true => 1
  | true, false => 0

private theorem dcl_circuitLen0_iff (b0 : Bool) (tag a0 a1 a2 : ℕ) :
    (match tag with
      | 0 => a0 = ((circuitLen0 b0).outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < (circuitLen0 b0).size,
          (AC0GateKind.ofOp ((circuitLen0 b0).program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < (circuitLen0 b0).size)
          (hj : a1 < ((circuitLen0 b0).program.lines ⟨a0, hg⟩).op.arity),
          (((circuitLen0 b0).program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate 0 (if b0 then 1 else 2) false ⟨tag, 0, a0, a1, a2⟩ = true := by
  cases b0 <;> exact dcl_oneGate_iff _ _ (by decide) (fun i => i.elim0) tag a0 a1 a2

private theorem dcl_circuitLen1_iff (b10 b11 : Bool) (tag a0 a1 a2 : ℕ) :
    (match tag with
      | 0 => a0 = ((circuitLen1 b10 b11).outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < (circuitLen1 b10 b11).size,
          (AC0GateKind.ofOp ((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < (circuitLen1 b10 b11).size)
          (hj : a1 < ((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).op.arity),
          (((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) ⟨tag, 1, a0, a1, a2⟩ = true := by
  cases b10 <;> cases b11 <;>
    exact dcl_oneGate_iff _ _ (by decide) (fun i => by first | exact i.elim0 | rfl) tag a0 a1 a2

private theorem circuitLen0_bounds (b0 : Bool) :
    (circuitLen0 b0).depth ≤ 1 ∧ (circuitLen0 b0).size ≤ 1 ∧ (circuitLen0 b0).FanInAtMost 1 := by
  cases b0 <;> exact ⟨(Circuit.depth_oneGate _ _).le, le_rfl,
    (Circuit.fanInAtMost_oneGate _ _ _).mpr (by decide)⟩

private theorem circuitLen1_bounds (b10 b11 : Bool) :
    (circuitLen1 b10 b11).depth ≤ 1 ∧ (circuitLen1 b10 b11).size ≤ 1 ∧
      (circuitLen1 b10 b11).FanInAtMost 1 := by
  cases b10 <;> cases b11 <;> exact ⟨(Circuit.depth_oneGate _ _).le, le_rfl,
    (Circuit.fanInAtMost_oneGate _ _ _).mpr (by decide)⟩

private theorem dcl_flatCircuit_iff (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (m tag a0 a1 a2 : ℕ) :
    let C := flatCircuit nodes K hvalid hne m
    (match tag with
      | 0 => a0 = (C.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C.size,
          (AC0GateKind.ofOp (C.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C.size)
          (hj : a1 < (C.program.lines ⟨a0, hg⟩).op.arity),
          ((C.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    ((decide (tag = 0) &&
        decide (a0 = m + (nodes.length - 1) * 2 ^ (K * Nat.size m)) &&
        decide (a1 = 0) && decide (a2 = 0)) ||
      (decide (tag = 1) && dclKindList K nodes.zipIdx ⟨tag, m, a0, a1, a2⟩ && decide (a2 = 0)) ||
      (decide (tag = 2) && dclEdgeList K nodes.zipIdx ⟨tag, m, a0, a1, a2⟩)) = true := by
  have hlookup (P : FlatNode → Prop) :
      (∃ p ∈ nodes.zipIdx, a0 / 2 ^ (K * Nat.size m) = p.2 ∧ P p.1) ↔
      ∃ hg : a0 < nodes.length * 2 ^ (K * Nat.size m),
        P (nodes[a0 / 2 ^ (K * Nat.size m)]'((Nat.div_lt_iff_lt_mul (by positivity)).mpr hg)) := by
    refine ⟨fun ⟨⟨node, idx⟩, hp, hdiv, hP⟩ => ?_, fun ⟨hg, hP⟩ => ?_⟩
    · obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      exact ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mp (hdiv ▸ hidx),
        by simpa only [hdiv, hget] using hP⟩
    · have hid := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hg
      exact ⟨⟨nodes[a0 / 2 ^ (K * Nat.size m)], a0 / 2 ^ (K * Nat.size m)⟩,
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hid, rfl⟩), rfl, hP⟩
  simp only [flatCircuit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  match tag with
  | 0 => simp only [Wire.toNat_gate, true_and, OfNat.zero_ne_ofNat, false_and, or_false]; tauto
  | 1 =>
    simp only [Nat.one_ne_zero, false_and, true_and, Nat.reduceEqDiff, false_or, or_false,
      dclKindList, dclNodeList_eq_true_iff, decide_eq_true_eq,
      hlookup (fun node => nodeKindCode m a0 node = a1), Program.lines_ofLines, Line.mapWires_op,
      flatGateLine, flatGateLineOfNode_kind]
    tauto
  | 2 =>
    simp only [Nat.reduceEqDiff, false_and, false_or, true_and, dclEdgeList,
      dclNodeList_eq_true_iff, hlookup (fun node => nodeEdgeMatch K m a0 a1 a2 node = true)]
    refine exists_congr fun hg => ?_
    rw [Program.lines_ofLines]
    simp only [Line.mapWires, Function.comp_apply, toNat_castLE, flatGateLine]
    exact flatGateLineOfNode_edge_iff K m a0 a1 a2 _ _
  | tag + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
      Nat.reduceEqDiff, or_self]

/-- Forward inclusion `Complexity.LH encBits ⊆ DLOGTIMEUniformAC0`: the uniform
`FO(≤, BIT)`-to-`AC⁰` compilation step of the Barrington–Immerman–Straubing characterization
`LH = DLOGTIME-uniform AC⁰` (following [BarringtonImmermanStraubing1990] and [Vollmer1999,
Definition 4.28] for binary-DCL `DLOGTIME`-uniformity; cf. [Immerman1999, Theorems 5.22 and 5.30,
Corollary 5.32], which states `AC⁰` with FO-uniformity as in Definitions 5.16–5.17; the converse
`DLOGTIMEUniformAC0 ⊆ LH` remains open, tracked in #15177). Every ordered first-order sentence over
`FO(≤, BIT)` on binary words compiles to a `DLOGTIME`-uniform `AC⁰` circuit family, with finite
lengths `n = 0, 1` handled by 1-gate circuits. -/
theorem LH_subset_DLOGTIMEUniformAC0 :
    Complexity.LH encBits ⊆ DLOGTIMEUniformAC0 := by
  classical
  rintro (A : Language Bool) ⟨φ, hφ⟩
  let ast : FOAst 0 := FOAst.ofBoundedFormula φ
  let nodes : List FlatNode := compileAcc [] ast
  let K : ℕ := maxListArity nodes
  have hne : 0 < nodes.length := (compileAcc_prefix_lt [] ast).2
  have hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i] :=
    compileAcc_valid [] ast (fun _ hi => absurd hi (Nat.not_lt_zero _))
  let b0 : Bool := decide ([] ∈ A)
  let b10 : Bool := decide ([false] ∈ A)
  let b11 : Bool := decide ([true] ∈ A)
  let C : ∀ n, Circuit Unbounded.signature n 1
    | 0 => circuitLen0 b0
    | 1 => circuitLen1 b10 b11
    | n + 2 => flatCircuit nodes K hvalid hne (n + 2)
  refine ⟨C, max 1 nodes.length, fun n => nodes.length * (2 * n + 2) ^ K + n + 2, by fun_prop,
    ?_, fun n => ?_⟩
  · let pairs := nodes.zipIdx
    let dec : TC0DCLQuery → Bool := fun q =>
      if decide (q.inputLen = 0) then dclOneGate 0 (if b0 then 1 else 2) false q
      else if decide (q.inputLen = 1) then dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) q
      else
        (decide (q.tag = 0) &&
          decide (q.arg0 = q.inputLen + (nodes.length - 1) * 2 ^ (K * Nat.size q.inputLen)) &&
          decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
        (decide (q.tag = 1) && dclKindList K pairs q && decide (q.arg2 = 0)) ||
        (decide (q.tag = 2) && dclEdgeList K pairs q)
    have hdec : ComputableInDegree dec encTC0DCLQuery encBool 1 1 := by
      have := deg_dclOneGate 0 (if b0 then 1 else 2) false
      have := deg_dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11)
      have := deg_dclNodeList K _ deg_nodeKindEq pairs
      have := deg_dclNodeList K _ (deg_nodeEdgeMatch K) pairs
      degree [dec, dclKindList, dclEdgeList]
    have hset : ac0DirectConnectionLanguage C = {q | dec q = true} := by
      ext ⟨tag, n, a0, a1, a2⟩
      simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
      match n with
      | 0 =>
        simp only [dec, decide_true, ↓reduceIte, C]
        exact dcl_circuitLen0_iff b0 tag a0 a1 a2
      | 1 =>
        simp only [dec, Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
          decide_true, C]
        exact dcl_circuitLen1_iff b10 b11 tag a0 a1 a2
      | n + 2 =>
        have hm0 : n + 2 ≠ 0 := by omega
        have hm1 : n + 2 ≠ 1 := by omega
        simp only [dec, hm0, hm1, decide_false, Bool.false_eq_true, ↓reduceIte, C]
        exact dcl_flatCircuit_iff nodes K hvalid hne (n + 2) tag a0 a1 a2
    rw [hset]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
  · match n with
    | 0 =>
      obtain ⟨hd, hs, hf⟩ := circuitLen0_bounds b0
      refine ⟨fun x => funext fun o => ?_, hd.trans (le_max_left 1 _),
        hs.trans (Nat.le_add_left 1 _), hf.mono (Nat.le_add_left 1 _)⟩
      rw [Subsingleton.elim o 0, eval_circuitLen0, single, Bool.eq_iff_iff,
        Language.slice_eq_true_iff, List.eq_nil_of_length_eq_zero List.length_ofFn,
        decide_eq_true_eq]
    | 1 =>
      obtain ⟨hd, hs, hf⟩ := circuitLen1_bounds b10 b11
      refine ⟨fun x => funext fun o => ?_, hd.trans (le_max_left 1 _),
        hs.trans (Nat.le_add_left 1 _), hf.mono (Nat.le_add_left 1 _)⟩
      rw [Subsingleton.elim o 0, eval_circuitLen1, single, Bool.eq_iff_iff,
        Language.slice_eq_true_iff, List.ofFn_succ, List.ofFn_zero]
      cases x 0 <;> simp [b10, b11]
    | n + 2 =>
      refine ⟨fun x => funext fun o => ?_,
        (flatCircuit_depth_le nodes K hvalid hne (n + 2)).trans (le_max_right 1 _), ?_,
        (flatCircuit_fanInAtMost nodes K hvalid hne (n + 2)).mono (Nat.le_add_left _ _)⟩
      · rw [Subsingleton.elim o 0, single, Bool.eq_iff_iff, Language.slice_eq_true_iff]
        have hge2 : 2 ≤ (List.ofFn x).length :=
          (List.length_ofFn (f := x)).symm ▸ Nat.le_add_left 2 n
        have heval := flatCircuit_eval_compileAcc hvalid (by omega) x ast [] (List.prefix_refl _)
          (fun _ => 0) ⟨(nodes.length - 1) * 2 ^ (K * Nat.size (n + 2)),
            Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩
          (Nat.mul_div_cancel _ (by positivity)) (fun r => r.elim0) (fun r => r.elim0)
        have hreal := FOAst.eval_ofBoundedFormula (w := List.ofFn x) hge2 φ Fin.elim0 (fun _ => 0)
          (fun r => r.elim0)
        have hlen_eq : FOAst.eval (n + 2) (fun i => (List.ofFn x).getD i false) ast (fun _ => 0) =
            FOAst.eval (List.ofFn x).length (fun i => (List.ofFn x).getD i false) ast
              (fun _ => 0) := by
          rw [List.length_ofFn]
        have hgoal : (flatCircuit nodes K hvalid hne (n + 2)).eval Unbounded.interpretation x 0 =
            true ↔ φ.Realize (Cslib.Logic.FO.Ordered.ofWord (List.ofFn x) hge2) := by
          simp only [flatCircuit, Circuit.eval, Function.comp_apply]
          rw [heval, hlen_eq, hreal, Sentence.Realize, Formula.Realize,
            Subsingleton.elim (default : Fin 0 → _) Fin.elim0,
            Subsingleton.elim (default : Empty → _) Empty.elim]
          exact Iff.rfl
        exact hgoal.trans (hφ (List.ofFn x) hge2).symm
      · have h2w : 2 ^ Nat.size (n + 2) ≤ 2 * (n + 2) + 2 := by
          have h := two_pow_length_encNat_le (n + 2)
          rwa [encNat_apply, Nat.size_eq_bits_len] at h
        have hpow : 2 ^ (K * Nat.size (n + 2)) ≤ (2 * (n + 2) + 2) ^ K := by
          rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2w K
        exact ((Nat.mul_le_mul_left nodes.length hpow).trans (Nat.le_add_right _ _)).trans
          (Nat.le_add_right _ _)

end Cslib.Circuits.Boolean
