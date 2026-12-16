/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP.UniversalSearch
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Levin-Search Block-Infinitely-Often Core and Abstract Ben-David–Halevi Deduction Steps

This module formalizes the unconditional algorithmic Levin-search core (`SAT_mem_blockIO_DTIME`),
uniform machine-grounded `Π₁⁰`/`Σ₂⁰` formula descriptions with pointwise `Universal.runBool`
soundness and completeness specifications, and conditional `ArithDeductiveSystem` `T + True(Π₁⁰)`
deduction steps (after Ben-David and Halevi 1992, unpublished unrefereed Technion CS TR 714,
locator not verified; and Aaronson 2003, *Bull. EATCS* 81, Section 5, unrefereed survey column,
locator not verified) for uniform deterministic time (`SAT` via `Cslib.Complexity.SAT.levinStage`
and `Cslib.Complexity.DTIME`) and non-uniform Boolean circuits (`Cslib.Circuits.Boolean.SIZE` and
`PPoly`), together with conditional Natural Proofs usefulness consequences across massive intervals,
Gödelian padded polynomial-time deciders, and unconditional massive-interval diagonal separations.

First-order `PA`/`ZFC` syntax, internal provable totality of `H̃ ∘ H̃`, and internal provability of
`SAT.levinStage` monotonicity are not formalized here; deductive wrappers over an abstract
`T : ArithDeductiveSystem` take `T.ProvesSatBlockImpliesHard` and
`T.ProvesCircuitBlockImpliesHard` as explicit hypotheses. This file resides alongside proof-system
modules under `Computability/Complexity/ProofSystem/` while using `namespace
Cslib.Complexity.Independence` so arithmetical `Π₁⁰`/`Σ₂⁰` reflection remains distinct from
Cook–Reckhow propositional proof systems in `Cslib.Complexity.ProofSystem`.

## Main definitions

* `Cslib.Complexity.Independence.Pi1Form`, `Pi1True`, `ComputesBool`, `Sigma2Form`,
  `Sigma2Form.FiberTrue`, `Sigma2Form.Holds`, `Pi2NegHolds`, `Sigma2Form.fiber`: uniform
  machine-grounded `Π₁⁰`, `Σ₂⁰`, and `Π₂⁰` arithmetic sentences over
  `Turing.MultiTapeTM.Universal.Desc`.
* `Cslib.Complexity.Independence.IsTotalGrowthDesc`, `TotalGrowthDesc`, `clockedGrowth`,
  `slowInverse`: self-clocked strictly increasing growth functions and their unary polynomial-time
  computable slow inverse.
* `Cslib.Complexity.Independence.BlockInfinitelyOften`: slice-inhabited massive-interval
  infinitely-often class on intervals `[H k, H (H k)]`.
* `Cslib.Complexity.Independence.levinSatCheck`, `levinSatForm`, `satBlockHardCheck`,
  `satBlockHardPi1`, `circuitEasyCheck`, `circuitEasyForm`, `circuitBlockHardCheck`,
  `circuitBlockHardPi1`: explicit total checkers and uniform machine-grounded `Σ₂⁰` / `Π₁⁰`
  descriptions for `SAT ∈ P`, `L ∈ P/poly`, and massive-interval hardness.
* `Cslib.Complexity.Independence.ArithDeductiveSystem`, `pi1TrueExtension`,
  `sigma1CompleteFragment`, `semanticImpFragment`: abstract `Π₁⁰`/`Σ₂⁰` deductive interface, its
  single-premise `True(Π₁⁰)` extension, a toy `table = []` fragment, and a non-r.e. semantic
  implication witness.
* `Cslib.Complexity.Independence.hasBoundedRefutation`, `godelPaddedFun`, `diagPolyCheck`,
  `diagEasyForm`, `jekyllAnchor`, `jekyllSpike`, `jekyllHydeLanguage`: Gödelian padded deciders,
  diagonal `Σ₂⁰` checker, and sparse-spike separation language.

## Main results

* `Cslib.Complexity.Independence.eq_of_computesBool`,
  `Cslib.Complexity.Independence.exists_pi1Form_ne_nil_of_isComputable`,
  `Cslib.Complexity.Independence.exists_sigma2Form_ne_nil_of_isComputable`: intensional
  uniqueness of computed checkers and machine compilation retaining pointwise `runBool` specs.
* `Cslib.Complexity.Independence.computableInPolyTime_slowInverse`,
  `Cslib.Complexity.Independence.lt_slowInverse_iff_clockedGrowth_le`,
  `Cslib.Complexity.Independence.exists_totalGrowthDesc_of_isComputable`,
  `Cslib.Complexity.Independence.exists_expGrowthDesc`: unary polynomial-time computability,
  Galois inversion, and arbitrary computable / exponential self-clocked growth constructions.
* `Cslib.Complexity.Independence.BlockInfinitelyOften.mem_infinitelyOften`,
  `Cslib.Complexity.Independence.BlockInfinitelyOften.polyTimeReducible_subinterval`,
  `Cslib.Complexity.Independence.mem_NP_subinterval_of_SAT_blockIO`: unconditional inclusion into
  `InfinitelyOften` and non-vacuous sub-interval transfer under super-polynomial growth.
* `Cslib.Complexity.Independence.SAT_mem_blockIO_DTIME`,
  `Cslib.Complexity.Independence.SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard`,
  `Cslib.Complexity.Independence.levinSatForm_holds_iff_SAT_mem_P`,
  `Cslib.Complexity.Independence.circuitEasyForm_holds_iff_mem_PPoly`,
  `Cslib.Complexity.Independence.exists_isComputable_sliceComplexity_le`: unconditional
  Levin-search padded `DTIME` decider (with `B ⊆ SAT`), slice-complexity computability, and
  pointwise-specified `Σ₂⁰` characterizations.
* `Cslib.Complexity.Independence.SAT_notMem_P_iff_unprovable_in_pi1TrueExtension`,
  `Cslib.Complexity.Independence.notMem_PPoly_iff_unprovable_in_pi1TrueExtension`,
  `Cslib.Complexity.Independence.SAT_mem_blockIO_DTIME_of_provesSatBlockImpliesHard`,
  `Cslib.Complexity.Independence.circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
  `Cslib.Complexity.Independence.circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
  `Cslib.Complexity.Independence.not_eventually_mem_useful_of_provesCircuitBlockImpliesHard`:
  abstract `T + True(Π₁⁰)` equivalences and conditional massive-interval `DTIME` / `SIZE` /
  Natural Proofs usefulness steps.
* `Cslib.Complexity.Independence.godelPaddedFun_decides_iff_pi1True`,
  `Cslib.Complexity.Independence.godelPaddedMachine_decides_in_P_and_implies_con`,
  `Cslib.Complexity.Independence.diagonal_notMem_blockIO_DTIME`,
  `Cslib.Complexity.Independence.exists_sigma1Complete_unprovable_true_Sigma2`,
  `Cslib.Complexity.Independence.sigma1CompleteFragment_unprovable_diagEasyForm_notMem_blockIO`,
  `Cslib.Complexity.Independence.exists_blockIO_P_notMem_DTIME`,
  `Cslib.Complexity.Independence.jekyllHydeLanguage_linear_mem_EXP`: Gödelian padded deciders,
  toy-fragment separations, exponential diagonal block-i.o. lower bound, and sparse-spike
  `BlockInfinitelyOften encBits H (P encBits) \ DTIME(2 ^ (n / 4))` separation.

## References

* S. Ben-David and S. Halevi, *On the Independence of P Versus NP*, Technion Computer Science
  Technical Report 714 (1992) (unpublished, unrefereed technical report; locator not verified
  against primary PDF).
* S. Aaronson, *Is P Versus NP Formally Independent?*, Bulletin of the EATCS 81 (2003), 109–136
  (unrefereed survey column; Section 5 locator not verified against primary PDF).
* J. Hartmanis and J. E. Hopcroft, *Independence Results in Computer Science*, ACM SIGACT News
  8(4) (1976), 13–24 (unrefereed newsletter article; locator not verified against primary PDF).
* [L. A. Levin, *Universal Sequential Search Problems*][Levin1973].
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09].
-/

public section

namespace Cslib.Complexity.Independence

open Cslib Cslib.Logic.PL Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Uniform machine-grounded `Π₁⁰`, `Σ₂⁰`, and `Π₂⁰` sentences -/

/-- A machine-grounded `Π₁⁰` sentence: a universal multi-tape machine description `d` representing
the universal claim that `d` never halts with `[false]` on any binary-encoded natural number. -/
abbrev Pi1Form := Universal.Desc

/-- Semantic truth in `ℕ` for a `Pi1Form`: no input `n` and step budget `t` causes `d` to halt
with output `[false]`. -/
@[expose] def Pi1True (d : Pi1Form) : Prop :=
  ∀ n t : ℕ, Universal.runBool d (encNat n) t ≠ some false

/-- Pointwise clocked soundness and eventual completeness of `d : Universal.Desc` for a total
Boolean checker `f : α → Bool` under encoding `enc`: `d` never halts with a wrong bit on `enc a`,
and halts with `some (f a)` from some step budget `T` onward. -/
@[expose] def ComputesBool {α : Type} (enc : α ↪ List Bool) (d : Universal.Desc)
    (f : α → Bool) : Prop :=
  (∀ a t b, Universal.runBool d (enc a) t = some b → b = f a) ∧
    (∀ a, ∃ T, ∀ t ≥ T, Universal.runBool d (enc a) t = some (f a))

/-- Any universal machine description `d` computes at most one total Boolean function under `enc`;
consequently, two pointwise distinct checkers always have distinct `Universal.Desc` witnesses. -/
theorem eq_of_computesBool {α : Type} {enc : α ↪ List Bool} {d : Universal.Desc}
    {f₁ f₂ : α → Bool} (h₁ : ComputesBool enc d f₁) (h₂ : ComputesBool enc d f₂) :
    f₁ = f₂ := by
  funext a
  obtain ⟨T₁, hT₁⟩ := h₁.2 a
  obtain ⟨T₂, hT₂⟩ := h₂.2 a
  exact h₂.1 a (max T₁ T₂) (f₁ a) (hT₁ (max T₁ T₂) (le_max_left _ _))

/-- A uniform machine-grounded `Σ₂⁰` sentence
`∃ c : ℕ, ∀ n t : ℕ, Universal.runBool desc (encProd encNat encNat (c, n)) t ≠ some false`
(whose negation is the `Π₂⁰` sentence `∀ c : ℕ, ¬ ...`), represented by a single universal
multi-tape machine description `desc` taking binary-encoded pairs `(c, n)`. -/
structure Sigma2Form where
  /-- Single universal machine description checking `(c, n)` via `encProd encNat encNat`. -/
  desc : Universal.Desc

/-- Semantic truth in `ℕ` of the `c`-th `Π₁⁰` fiber of `s : Sigma2Form`: no input `n` and step
budget `t` causes `s.desc` to halt with `[false]` on `encProd encNat encNat (c, n)`. -/
@[expose] def Sigma2Form.FiberTrue (s : Sigma2Form) (c : ℕ) : Prop :=
  ∀ n t : ℕ, Universal.runBool s.desc (encProd encNat encNat (c, n)) t ≠ some false

/-- Semantic truth of a uniform `Σ₂⁰` sentence: some index `c` satisfies `s.FiberTrue c`. -/
@[expose] def Sigma2Form.Holds (s : Sigma2Form) : Prop :=
  ∃ c : ℕ, s.FiberTrue c

/-- Semantic truth of the negated (`Π₂⁰`) sentence: every index `c` fails `s.FiberTrue c`. -/
@[expose] def Pi2NegHolds (s : Sigma2Form) : Prop :=
  ∀ c : ℕ, ¬ s.FiberTrue c

/-- Once `Universal.runBool` halts with bit `b`, giving it more steps preserves `some b`. -/
private theorem runBool_mono {d : Universal.Desc} {w : List Bool} {b : Bool} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : Universal.runBool d w t₁ = some b) :
    Universal.runBool d w t₂ = some b := by
  have hu := Universal.runBool_eq_some_iff.mp h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine Universal.runBool_eq_some_iff.mpr ?_
  simp only [Universal.universal, Universal.simulate] at hu ⊢
  rcases hiter : (Universal.stepOut d (w.map Universal.eBit))^[t₁] (Universal.init d, []) with
    ⟨c, out⟩
  obtain ⟨rfl, hstate⟩ : out = [Universal.eBit b] ∧ c.state = none := by
    simpa only [hiter, Prod.mk.injEq, Option.isNone_iff_eq_none] using hu
  rw [Nat.add_comm, Function.iterate_add_apply, hiter,
    Function.iterate_fixed (Universal.stepOut_of_state_eq_none hstate [Universal.eBit b])]
  simp [hstate]

private theorem table_ne_nil_of_exists_runBool_some {d : Universal.Desc} {w : List Bool} {t : ℕ}
    {b : Bool} (h : Universal.runBool d w t = some b) : d.table ≠ [] := by
  intro htab
  have hu := Universal.runBool_eq_some_iff.mp h
  rcases t with _ | t
  · simp [Universal.universal, Universal.simulate, Universal.init] at hu
  · simp only [Universal.universal, Universal.simulate] at hu
    rw [Function.iterate_succ_apply,
      show Universal.stepOut d (w.map Universal.eBit) (Universal.init d, []) =
        ({ state := none, inputPos := 1, workTapes := List.replicate d.tapes Universal.Tape.blank },
          []) by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.Tape.blank, htab],
      Function.iterate_fixed (Universal.stepOut_of_state_eq_none rfl [])] at hu
    simp at hu

/-- Any machine with empty transition table never halts with `[false]`, so it is `Pi1True`. -/
theorem pi1True_of_table_eq_nil {d : Pi1Form} (htab : d.table = []) : Pi1True d :=
  fun _ _ h => table_ne_nil_of_exists_runBool_some h htab

/-- Every computable Boolean predicate `f : ℕ → Bool` is computed by a non-empty-table `Pi1Form`
retaining pointwise `Universal.runBool` soundness and eventual completeness, whose `Pi1True`
semantics is equivalent to `∀ n, f n = true`. -/
theorem exists_pi1Form_ne_nil_of_isComputable {f : ℕ → Bool}
    (hf : IsComputable f encNat encBool) :
    ∃ d : Pi1Form, d.table ≠ [] ∧
      (∀ n t b, Universal.runBool d (encNat n) t = some b → b = f n) ∧
      (∀ n, ∃ T, ∀ t ≥ T, Universal.runBool d (encNat n) t = some (f n)) ∧
      (Pi1True d ↔ ∀ n : ℕ, f n = true) := by
  obtain ⟨d, hsound, hcomp⟩ := hf.exists_runBool
  obtain ⟨T, hT⟩ := hcomp 0
  refine ⟨d, table_ne_nil_of_exists_runBool_some (hT T le_rfl), hsound, hcomp,
    ⟨fun htrue n => ?_, fun hall n t hfalse => ?_⟩⟩
  · obtain ⟨Tn, hTn⟩ := hcomp n
    have hrun := hTn Tn le_rfl
    cases hfn : f n with
    | true => rfl
    | false => rw [hfn] at hrun; exact absurd hrun (htrue n Tn)
  · have hEq := hsound n t false hfalse
    rw [hall n] at hEq
    cases hEq

/-- Every computable binary Boolean predicate `f : ℕ × ℕ → Bool` is computed by a uniform
non-empty-table `Sigma2Form` retaining pointwise `Universal.runBool` soundness and eventual
completeness on `encProd encNat encNat`, whose fibers satisfy `s.FiberTrue c ↔ ∀ n, f (c, n) = true`
and whose truth satisfies `s.Holds ↔ ∃ c, ∀ n, f (c, n) = true`. -/
theorem exists_sigma2Form_ne_nil_of_isComputable {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) :
    ∃ s : Sigma2Form, s.desc.table ≠ [] ∧
      (∀ p t b, Universal.runBool s.desc (encProd encNat encNat p) t = some b → b = f p) ∧
      (∀ p, ∃ T, ∀ t ≥ T, Universal.runBool s.desc (encProd encNat encNat p) t = some (f p)) ∧
      (∀ c : ℕ, s.FiberTrue c ↔ ∀ n : ℕ, f (c, n) = true) ∧
      (s.Holds ↔ ∃ c : ℕ, ∀ n : ℕ, f (c, n) = true) := by
  obtain ⟨d, hsound, hcomp⟩ := hf.exists_runBool
  obtain ⟨T, hT⟩ := hcomp (0, 0)
  have hfib : ∀ c : ℕ, (⟨d⟩ : Sigma2Form).FiberTrue c ↔ ∀ n : ℕ, f (c, n) = true := by
    intro c
    refine ⟨fun htrue n => ?_, fun hall n t hfalse => ?_⟩
    · obtain ⟨Tn, hTn⟩ := hcomp (c, n)
      have hrun := hTn Tn le_rfl
      cases hfn : f (c, n) with
      | true => rfl
      | false => rw [hfn] at hrun; exact absurd hrun (htrue n Tn)
    · have hEq := hsound (c, n) t false hfalse
      rw [hall n] at hEq
      cases hEq
  exact ⟨⟨d⟩, table_ne_nil_of_exists_runBool_some (hT T le_rfl), hsound, hcomp, hfib,
    exists_congr hfib⟩

private theorem isComputable_natToUnary : IsComputable (fun n : ℕ => n) encNat encUnary :=
  let ⟨_, h, _⟩ := ComputableInOWithOutput.natToUnary
  h.isComputable

private def pi1TrivEmpty : Pi1Form :=
  { tapes := 0, q₀ := 0, table := [] }

private def pi1NonEmptyTrue : Pi1Form :=
  { tapes := 0
    q₀ := 0
    table := [(⟨0, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit true), none⟩)] }

private theorem pi1NonEmptyTrue_table_ne_nil : pi1NonEmptyTrue.table ≠ [] := by
  simp [pi1NonEmptyTrue]

private theorem not_runBool_pi1NonEmptyTrue_false (w : List Bool) (t : ℕ) :
    Universal.runBool pi1NonEmptyTrue w t ≠ some false := by
  intro hfalse
  have hu := Universal.runBool_eq_some_iff.mp hfalse
  rcases t with _ | t
  · simp [Universal.universal, Universal.simulate, Universal.init, pi1NonEmptyTrue] at hu
  · cases hbits : w.map Universal.eBit with
    | nil =>
      have h1 : Universal.stepOut pi1NonEmptyTrue [] (Universal.init pi1NonEmptyTrue, []) =
          ({ state := none, inputPos := 1, workTapes := [] }, [Universal.eBit true]) := by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
          Universal.Act.apply, Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
          pi1NonEmptyTrue]
      simp only [Universal.universal, Universal.simulate] at hu
      rw [hbits, Function.iterate_succ_apply, h1,
        Function.iterate_fixed
          (Universal.stepOut_of_state_eq_none rfl [Universal.eBit true])] at hu
      simp [Universal.eBit] at hu
    | cons hd tl =>
      have h1 : Universal.stepOut pi1NonEmptyTrue (hd :: tl) (Universal.init pi1NonEmptyTrue, []) =
          ({ state := none, inputPos := 1, workTapes := [] }, []) := by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
          Universal.inputSymbol, pi1NonEmptyTrue]
      simp only [Universal.universal, Universal.simulate] at hu
      rw [hbits, Function.iterate_succ_apply, h1,
        Function.iterate_fixed (Universal.stepOut_of_state_eq_none rfl [])] at hu
      simp at hu

private theorem pi1True_pi1NonEmptyTrue : Pi1True pi1NonEmptyTrue :=
  fun n t => not_runBool_pi1NonEmptyTrue_false (encNat n) t

private def fiberCheck (d : Universal.Desc) (c m : ℕ) : Bool :=
  let u := Ladner.word m
  let n := Decoder.nat.decode (undelimit u)
  let t := (dropDelimited u).length
  Universal.runBool d (encProd encNat encNat (c, n)) t != some false

private theorem isComputable_fiberCheck (d : Universal.Desc) (c : ℕ) :
    IsComputable (fiberCheck d c) encNat encBool := by
  have _ := Ladner.computableInPolyTime_word
  have _ := Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime
      (fun m => Universal.runBool d
        (encProd encNat encNat (c, Decoder.nat.decode (undelimit (Ladner.word m))))
        (dropDelimited (Ladner.word m)).length) encUnary (encOption encBool) :=
    Universal.computableInPolyTime_runBool (.const d)
      (encoding_comp (by polytime : ComputableInPolyTime
        (fun m => (c, Decoder.nat.decode (undelimit (Ladner.word m))))
        encUnary (encProd encNat encNat))) (by polytime)
  have hpoly : ComputableInPolyTime (fiberCheck d c) encUnary encBool := by
    have heq : fiberCheck d c = fun m =>
        !decide (Universal.runBool d
          (encProd encNat encNat (c, Decoder.nat.decode (undelimit (Ladner.word m))))
          (dropDelimited (Ladner.word m)).length = some false) := by
      funext m
      dsimp only [fiberCheck]
      cases Universal.runBool d
        (encProd encNat encNat (c, Decoder.nat.decode (undelimit (Ladner.word m))))
        (dropDelimited (Ladner.word m)).length with
      | none => rfl
      | some b => cases b <;> rfl
    rw [heq]
    polytime
  exact hpoly.isComputable.comp isComputable_natToUnary

/-- The `c`-th `Π₁⁰` fiber description of a uniform `s : Sigma2Form`: returns the empty-table
description when `s.desc.table = []`, and otherwise compiles the clocked dovetailed checker for
`s.FiberTrue c` into a non-empty-table `Pi1Form` via `exists_pi1Form_ne_nil_of_isComputable`. -/
noncomputable def Sigma2Form.fiber (s : Sigma2Form) (c : ℕ) : Pi1Form :=
  if s.desc.table = [] then pi1TrivEmpty
  else (exists_pi1Form_ne_nil_of_isComputable (isComputable_fiberCheck s.desc c)).choose

/-- `s.fiber c` has an empty transition table if and only if `s.desc` has an empty transition
table. -/
theorem Sigma2Form.fiber_table_eq_nil_iff (s : Sigma2Form) (c : ℕ) :
    (s.fiber c).table = [] ↔ s.desc.table = [] := by
  unfold Sigma2Form.fiber
  split_ifs with h
  · simp [pi1TrivEmpty, h]
  · have hne :=
      (exists_pi1Form_ne_nil_of_isComputable (isComputable_fiberCheck s.desc c)).choose_spec.1
    exact ⟨fun heq => absurd heq hne, fun heq => absurd heq h⟩

/-- `Pi1True (s.fiber c)` is equivalent to `s.FiberTrue c` for every `s : Sigma2Form` and `c : ℕ`.
-/
theorem Sigma2Form.pi1True_fiber_iff (s : Sigma2Form) (c : ℕ) :
    Pi1True (s.fiber c) ↔ s.FiberTrue c := by
  unfold Sigma2Form.fiber
  split_ifs with h
  · refine ⟨fun _ n t hfalse => table_ne_nil_of_exists_runBool_some hfalse h,
      fun _ => pi1True_of_table_eq_nil rfl⟩
  · have hspec :=
      (exists_pi1Form_ne_nil_of_isComputable (isComputable_fiberCheck s.desc c)).choose_spec.2.2.2
    refine hspec.trans ⟨fun hall n t => ?_, fun hfib m => ?_⟩
    · let m := Ladner.index (encProd encNat encUnary (n, t))
      have hm := hall m
      simpa only [fiberCheck, m, Ladner.word_index, encProd_apply, encUnary_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, Decoder.nat.decode_enc,
        List.length_replicate, bne_iff_ne, ne_eq] using hm
    · simp only [fiberCheck, bne_iff_ne, ne_eq]
      exact hfib _ _

/-! ### Part 2: Self-clocked growth functions and polynomial-time `slowInverse` -/

/-- A machine description `d` is a total growth description when it halts on every binary-encoded
natural number `k`. -/
@[expose] def IsTotalGrowthDesc (d : Universal.Desc) : Prop :=
  ∀ k : ℕ, ∃ t o, Universal.runWord d (encNat k) t = some o

private def haltsWithin (d : Universal.Desc) (j bound : ℕ) : Bool :=
  match Universal.runWord d (encNat j) bound with
  | none => false
  | some o => decide (Decoder.nat.decode o + j + 1 ≤ bound)

private theorem haltsWithin_eq_true_iff {d : Universal.Desc} {j bound : ℕ} :
    haltsWithin d j bound = true ↔
      ∃ o, Universal.runWord d (encNat j) bound = some o ∧
        Decoder.nat.decode o + j + 1 ≤ bound := by
  unfold haltsWithin
  cases h : Universal.runWord d (encNat j) bound with
  | none => simp
  | some o => simp

private theorem haltsWithin_mono {d : Universal.Desc} {j b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : haltsWithin d j b₁ = true) :
    haltsWithin d j b₂ = true := by
  obtain ⟨o, hrun, hle⟩ := haltsWithin_eq_true_iff.mp h
  exact haltsWithin_eq_true_iff.mpr ⟨o, Universal.runWord_mono hb hrun, by omega⟩

private def fitsClocked (d : Universal.Desc) (k n : ℕ) : Bool :=
  (List.range (k + 1)).all fun j =>
    decide (k - j + 1 ≤ n) && haltsWithin d j (n - (k - j + 1))

private theorem fitsClocked_eq_true_iff {d : Universal.Desc} {k n : ℕ} :
    fitsClocked d k n = true ↔
      ∀ j ≤ k, k - j + 1 ≤ n ∧ haltsWithin d j (n - (k - j + 1)) = true := by
  simp only [fitsClocked, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, decide_eq_true_eq]

private theorem fitsClocked_mono_right {d : Universal.Desc} {k n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) (h : fitsClocked d k n₁ = true) :
    fitsClocked d k n₂ = true := by
  rw [fitsClocked_eq_true_iff] at h ⊢
  intro j hj
  obtain ⟨hle, hhw⟩ := h j hj
  exact ⟨by omega, haltsWithin_mono (by omega) hhw⟩

private theorem fitsClocked_pred_of_succ {d : Universal.Desc} {k n : ℕ}
    (h : fitsClocked d (k + 1) n = true) :
    1 ≤ n ∧ fitsClocked d k (n - 1) = true := by
  rw [fitsClocked_eq_true_iff] at h
  have h0 := h 0 (Nat.zero_le _)
  refine ⟨by omega, fitsClocked_eq_true_iff.mpr fun j hj => ?_⟩
  obtain ⟨hle, hhw⟩ := h j (Nat.le_succ_of_le hj)
  have hsub : n - 1 - (k - j + 1) = n - (k + 1 - j + 1) := by omega
  rw [hsub]
  exact ⟨by omega, hhw⟩

private theorem fitsClocked_anti_left {d : Universal.Desc} {k₁ k₂ n : ℕ}
    (hk : k₁ ≤ k₂) (h : fitsClocked d k₂ n = true) :
    fitsClocked d k₁ n = true := by
  induction hk with
  | refl => exact h
  | @step m _ ih =>
    exact ih (fitsClocked_mono_right (Nat.sub_le n 1) (fitsClocked_pred_of_succ h).2)

private theorem add_two_le_of_fitsClocked {d : Universal.Desc} {k n : ℕ}
    (h : fitsClocked d k n = true) : k + 2 ≤ n := by
  obtain ⟨hle, hhw⟩ := (fitsClocked_eq_true_iff.mp h) 0 (Nat.zero_le k)
  obtain ⟨_, _, hbound⟩ := haltsWithin_eq_true_iff.mp hhw
  omega

private theorem exists_fitsClocked {d : Universal.Desc} (htot : IsTotalGrowthDesc d) (k : ℕ) :
    ∃ n : ℕ, fitsClocked d k n = true := by
  induction k with
  | zero =>
    obtain ⟨t, o, hrun⟩ := htot 0
    let b := max t (Decoder.nat.decode o + 1)
    refine ⟨b + 1, fitsClocked_eq_true_iff.mpr fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    refine ⟨by omega, haltsWithin_eq_true_iff.mpr ⟨o, ?_, by omega⟩⟩
    have hsub : b + 1 - (0 - 0 + 1) = b := by omega
    rw [hsub]
    exact Universal.runWord_mono (le_max_left _ _) hrun
  | succ k ih =>
    obtain ⟨n₀, hn₀⟩ := ih
    obtain ⟨t, o, hrun⟩ := htot (k + 1)
    let b := max t (Decoder.nat.decode o + (k + 1) + 1)
    refine ⟨max (n₀ + 1) (b + 1), fitsClocked_eq_true_iff.mpr fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hj' : j ≤ k := Nat.lt_succ_iff.mp hlt
      obtain ⟨hle, hhw⟩ := (fitsClocked_eq_true_iff.mp hn₀) j hj'
      refine ⟨by omega, haltsWithin_mono (by omega) hhw⟩
    · refine ⟨by omega, haltsWithin_eq_true_iff.mpr ⟨o, ?_, by omega⟩⟩
      exact Universal.runWord_mono (by omega) hrun

/-- The strictly increasing self-clocked growth function `H̃(k)` of a total machine description `d`:
the least `n` such that for every `j ≤ k`, `d` halts on `encNat j` within `n - (k - j + 1)` steps
emitting `o` with `Decoder.nat.decode o + k + 2 ≤ n`. -/
noncomputable def clockedGrowth (d : Universal.Desc) (htot : IsTotalGrowthDesc d) (k : ℕ) : ℕ :=
  Nat.find (exists_fitsClocked htot k)

private theorem fitsClocked_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    (k : ℕ) : fitsClocked d k (clockedGrowth d htot k) = true :=
  Nat.find_spec (exists_fitsClocked htot k)

private theorem clockedGrowth_le_iff {d : Universal.Desc} (htot : IsTotalGrowthDesc d) {k n : ℕ} :
    clockedGrowth d htot k ≤ n ↔ fitsClocked d k n = true :=
  ⟨fun h => fitsClocked_mono_right h (fitsClocked_clockedGrowth htot k),
    fun h => Nat.find_min' (exists_fitsClocked htot k) h⟩

/-- Threshold characterization of `clockedGrowth d htot k ≤ n` in terms of `Universal.runWord`. -/
theorem clockedGrowth_le_iff_forall_runWord {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    {k n : ℕ} :
    clockedGrowth d htot k ≤ n ↔
      ∀ j ≤ k, ∃ o, Universal.runWord d (encNat j) (n - (k - j + 1)) = some o ∧
        Decoder.nat.decode o + k + 2 ≤ n := by
  rw [clockedGrowth_le_iff htot, fitsClocked_eq_true_iff]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [haltsWithin_eq_true_iff]
  constructor
  · rintro ⟨hle, o, hrun, hb⟩
    exact ⟨o, hrun, by omega⟩
  · rintro ⟨o, hrun, hb⟩
    exact ⟨by omega, o, hrun, by omega⟩

/-- `clockedGrowth d htot` is strictly increasing. -/
theorem strictMono_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) :
    StrictMono (clockedGrowth d htot) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have ⟨hpos, hfit⟩ := fitsClocked_pred_of_succ (fitsClocked_clockedGrowth htot (k + 1))
  have hle : clockedGrowth d htot k ≤ clockedGrowth d htot (k + 1) - 1 :=
    (clockedGrowth_le_iff htot).mpr hfit
  omega

/-- `clockedGrowth d htot k` dominates the decoded output of `d` on `encNat k` plus `k + 2`. -/
theorem clockedGrowth_ge_decoded_output {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    {k t : ℕ} {o : List Bool} (hrun : Universal.runWord d (encNat k) t = some o) :
    Decoder.nat.decode o + k + 2 ≤ clockedGrowth d htot k := by
  have hfit := (fitsClocked_eq_true_iff.mp (fitsClocked_clockedGrowth htot k)) k le_rfl
  obtain ⟨o', hrun', hle'⟩ := haltsWithin_eq_true_iff.mp hfit.2
  have h1 := Universal.runWord_mono (le_max_left t (clockedGrowth d htot k - (k - k + 1))) hrun
  have h2 := Universal.runWord_mono (le_max_right t (clockedGrowth d htot k - (k - k + 1))) hrun'
  have ho : o = o' := Option.some.inj (h1.symm.trans h2)
  subst ho
  omega

/-- The slow inverse of `clockedGrowth d`: counts the indices `k < n` whose self-clocked prefix
budget fits within `n`. Equals `0` below `clockedGrowth d htot 0` and `k + 1` at
`n = clockedGrowth d htot k`. -/
def slowInverse (d : Universal.Desc) (n : ℕ) : ℕ :=
  (List.range n).countP (fun k => fitsClocked d k n)

/-- At length `0`, `slowInverse d 0 = 0`. -/
@[simp]
theorem slowInverse_zero (d : Universal.Desc) : slowInverse d 0 = 0 := by rfl

/-- `slowInverse d n` never exceeds `n`. -/
theorem slowInverse_le_self (d : Universal.Desc) (n : ℕ) : slowInverse d n ≤ n := by
  simpa only [slowInverse, List.length_range] using
    List.countP_le_length (p := fun k => fitsClocked d k n) (l := List.range n)

private theorem range_split {a b : ℕ} (h : a ≤ b) :
    List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
  rw [← List.range_add, Nat.add_sub_cancel' h]

private theorem countP_range_of_downward {p : ℕ → Bool} {n m : ℕ}
    (hm : m ≤ n) (hanti : ∀ a b, a ≤ b → p b = true → p a = true) :
    ((List.range n).countP p ≥ m ↔ ∀ j < m, p j = true) := by
  constructor
  · intro hge j hj
    by_contra hfalse
    have hfp : p j = false := Bool.eq_false_iff.mpr hfalse
    have hsplit := range_split (by omega : j ≤ n)
    have hzero : ((List.range (n - j)).map (j + ·)).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      intro hpx
      exact absurd (hanti j (j + r) (Nat.le_add_right j r) hpx) (by rw [hfp]; decide)
    have hle : (List.range n).countP p ≤ j := by
      rw [hsplit, List.countP_append, hzero, Nat.add_zero]
      simpa only [List.length_range] using List.countP_le_length (p := p) (l := List.range j)
    omega
  · intro hall
    rw [range_split hm, List.countP_append]
    have hleft : (List.range m).countP p = m := by
      rw [List.countP_eq_length.mpr fun x hx => hall x (List.mem_range.mp hx), List.length_range]
    omega

/-- Galois connection between `slowInverse` and `clockedGrowth`:
`k < slowInverse d n ↔ clockedGrowth d htot k ≤ n`. -/
theorem lt_slowInverse_iff_clockedGrowth_le {d : Universal.Desc} (htot : IsTotalGrowthDesc d)
    {k n : ℕ} :
    k < slowInverse d n ↔ clockedGrowth d htot k ≤ n := by
  rw [clockedGrowth_le_iff htot]
  constructor
  · intro hlt
    have hk_le : k + 1 ≤ n := by
      have := slowInverse_le_self d n
      omega
    have hall := (countP_range_of_downward hk_le
      (fun _ _ hab hb => fitsClocked_anti_left hab hb)).mp hlt
    exact hall k (Nat.lt_succ_self k)
  · intro hfit
    have hk2 := add_two_le_of_fitsClocked hfit
    exact (countP_range_of_downward (by omega : k + 1 ≤ n)
      (fun _ _ hab hb => fitsClocked_anti_left hab hb)).mpr
      fun j hj => fitsClocked_anti_left (Nat.lt_succ_iff.mp hj) hfit

/-- Evaluating `slowInverse d` at `clockedGrowth d htot k` returns `k + 1`. -/
theorem slowInverse_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) (k : ℕ) :
    slowInverse d (clockedGrowth d htot k) = k + 1 := by
  have h1 : k < slowInverse d (clockedGrowth d htot k) :=
    (lt_slowInverse_iff_clockedGrowth_le htot).mpr le_rfl
  have h2 : ¬ (k + 1 < slowInverse d (clockedGrowth d htot k)) := by
    rw [lt_slowInverse_iff_clockedGrowth_le htot]
    exact not_le.mpr (strictMono_clockedGrowth htot (Nat.lt_succ_self k))
  omega

private theorem computableInPolyTime_haltsWithin (d : Universal.Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => haltsWithin d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have _ : ComputableInPolyTime
      (fun p : ℕ × ℕ => Universal.runWord d (encNat p.1) p.2)
      (encProd encUnary encUnary) (encOption encBits) :=
    Universal.computableInPolyTime_runWord (.const d)
      (encoding_comp (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
        (encProd encUnary encUnary) encNat)) (by polytime)
  have _ := Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.1.1)
      (encProd (encProd encUnary encUnary) encBits) encNat := by polytime
  have _ : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.1.2)
      (encProd (encProd encUnary encUnary) encBits) encNat := by polytime
  have heq : (fun p : ℕ × ℕ => haltsWithin d p.1 p.2) =
      fun p => (Universal.runWord d (encNat p.1) p.2).elim false
        (fun o => decide (Decoder.nat.decode o + p.1 + 1 ≤ p.2)) := by
    funext p
    unfold haltsWithin
    cases Universal.runWord d (encNat p.1) p.2 <;> rfl
  rw [heq]
  polytime

private theorem computableInPolyTime_fitsClocked (d : Universal.Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fitsClocked d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have _ := computableInPolyTime_haltsWithin d
  polytime [fitsClocked]

/-- `slowInverse d` is computable in polynomial time with both input and output in unary `encUnary`
(with no totality assumption on `d` needed for the polynomial-time certificate). -/
theorem computableInPolyTime_slowInverse (d : Universal.Desc) :
    ComputableInPolyTime (slowInverse d) encUnary encUnary := by
  have _ := computableInPolyTime_fitsClocked d
  polytime [slowInverse]

/-- `clockedGrowth d htot` is computable in unary `encUnary` (by linear search via
`exists_partial_iterateWhile`). -/
theorem isComputable_clockedGrowth {d : Universal.Desc} (htot : IsTotalGrowthDesc d) :
    IsComputable (clockedGrowth d htot) encUnary encUnary := by
  let encSt : Option (ℕ × ℕ) ↪ List Bool := encOption (encProd encUnary encUnary)
  let init : ℕ → Option (ℕ × ℕ) := fun k => some (k, 0)
  let step : Option (ℕ × ℕ) → Option (ℕ × ℕ) := fun s =>
    s.elim none fun p => if fitsClocked d p.1 p.2 then none else some (p.1, p.2 + 1)
  let fin : Option (ℕ × ℕ) → ℕ := fun s => s.elim 0 Prod.snd
  have _ := computableInPolyTime_fitsClocked d
  have hinit : ComputableInPolyTime init encUnary encSt := by polytime [init]
  have hstep : ComputableInPolyTime step encSt encSt := by polytime [step]
  have hfin : ComputableInPolyTime fin encSt encUnary := by polytime [fin]
  obtain ⟨k, State, hfinS, tm, c, deg, hterm, -⟩ :=
    exists_partial_iterateWhile hinit hstep hfin
  have hiter : ∀ (a n : ℕ), (∀ m < n, fitsClocked d a m = false) →
      step^[n] (init a) = some (a, n) := by
    intro a n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hlt
      rw [Function.iterate_succ_apply', ih fun m hm => hlt m (Nat.lt_succ_of_lt hm)]
      simp [step, hlt n (Nat.lt_succ_self n)]
  refine isComputable_iff.mpr ⟨k, State, hfinS, tm, fun a => ?_⟩
  let r := clockedGrowth d htot a
  have hnone : ∀ m < r, fitsClocked d a m = false := fun m hm =>
    Bool.eq_false_iff.mpr fun h => Nat.not_lt_of_ge ((clockedGrowth_le_iff htot).mpr h) hm
  have hst : ∀ n ≤ r, step^[n] (init a) = some (a, n) := fun n hn =>
    hiter a n fun m hm => hnone m (lt_of_lt_of_le hm hn)
  have hstop : encSt (step^[r + 1] (init a)) = [] := by
    rw [Function.iterate_succ_apply', hst r le_rfl]
    simp [step, r, fitsClocked_clockedGrowth htot a, encSt]
  have hlen : ∀ n ≤ r, (encSt (step^[n] (init a))).length ≤ 2 * a + r + 3 := by
    intro n hn
    rw [hst n hn]
    simp only [encSt, encOption_some, encProd_apply, encUnary_apply,
      List.length_cons, List.length_append, length_delimit, List.length_replicate]
    omega
  have hne : ∀ n < r, encSt (step^[n + 1] (init a)) ≠ [] := by
    intro n hn
    rw [hst (n + 1) (Nat.succ_le_of_lt hn)]
    simp [encSt]
  have hcomp := (hterm a r (2 * a + r + 3) hlen hne hstop).1
  rw [hst r le_rfl] at hcomp
  exact hcomp

/-- Every computable function `f : ℕ → ℕ` on binary encodings is dominated by `clockedGrowth d htot`
for a total universal machine description `d` satisfying `f k + k + 2 ≤ clockedGrowth d htot k` for
every `k : ℕ`. -/
theorem exists_totalGrowthDesc_of_isComputable {f : ℕ → ℕ} (hf : IsComputable f encNat encNat) :
    ∃ (d : Universal.Desc) (htot : IsTotalGrowthDesc d),
      ∀ k : ℕ, f k + k + 2 ≤ clockedGrowth d htot k := by
  obtain ⟨k, State, hfinS, tm, htm⟩ := isComputable_iff.mp hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Universal.Desc := Universal.desc eS Universal.eBit tm
  have htot : IsTotalGrowthDesc d := fun n => by
    obtain ⟨t, hhalt, hout⟩ := htm n
    refine ⟨t, encNat (f n), ?_⟩
    simpa only [hout] using Universal.runWord_desc_of_halted eS tm hhalt le_rfl
  refine ⟨d, htot, fun n => ?_⟩
  obtain ⟨t, hhalt, hout⟩ := htm n
  have hrun : Universal.runWord d (encNat n) t = some (encNat (f n)) := by
    simpa only [hout] using Universal.runWord_desc_of_halted eS tm hhalt le_rfl
  have hge := clockedGrowth_ge_decoded_output htot hrun
  rwa [Decoder.nat.decode_enc] at hge

/-- Concrete exponential growth description: there exists a total description `d` whose
self-clocked growth satisfies `2 ^ k + k + 2 ≤ clockedGrowth d htot k` for every `k : ℕ`. -/
theorem exists_expGrowthDesc :
    ∃ (d : Universal.Desc) (htot : IsTotalGrowthDesc d),
      ∀ k : ℕ, 2 ^ k + k + 2 ≤ clockedGrowth d htot k :=
  exists_totalGrowthDesc_of_isComputable
    (ComputableInPolyTime.binary_two_pow.isComputable.comp isComputable_natToUnary)

/-! ### Part 3: Massive-interval `BlockInfinitelyOften` and sub-interval reduction closure -/

/-- **Massive-interval infinitely-often class `BlockInfinitelyOften enc H C`**:
`A` agrees with some `B ∈ C` on infinitely many slice-inhabited intervals `[H k, H (H k)]` with
`M ≤ H k` and at least one encoded instance of length in `[H k, H (H k)]` (after Ben-David and
Halevi 1992, unrefereed Technion TR 714, and Aaronson 2003, Section 5, unrefereed survey column;
locators not verified). Including `M ≤ H k` and interval inhabitation matches upstream
`Cslib.Complexity.InfinitelyOften` and prevents vacuous collapse on bounded or non-divergent `H`. -/
@[expose] def BlockInfinitelyOften {α : Type*} (enc : α ↪ List Bool) (H : ℕ → ℕ)
    (C : Set (Set α)) : Set (Set α) :=
  {A | ∃ B ∈ C, ∀ M : ℕ, ∃ k ≥ M,
    M ≤ H k ∧
    (∃ a : α, H k ≤ (enc a).length ∧ (enc a).length ≤ H (H k)) ∧
    ∀ a : α, H k ≤ (enc a).length → (enc a).length ≤ H (H k) → (a ∈ A ↔ a ∈ B)}

/-- Every problem in `BlockInfinitelyOften enc H C` lies in `InfinitelyOften enc C`. -/
theorem BlockInfinitelyOften.mem_infinitelyOften {α : Type*} {enc : α ↪ List Bool}
    {H : ℕ → ℕ} {C : Set (Set α)} :
    BlockInfinitelyOften enc H C ⊆ InfinitelyOften enc C := by
  rintro A ⟨B, hB, hblk⟩
  refine ⟨B, hB, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨k, -, hNHk, ⟨a₀, hlo, hhi⟩, hagree⟩ := hblk N
  exact ⟨(enc a₀).length, le_trans hNHk hlo, ⟨a₀, rfl⟩,
    fun a ha => hagree a (ha ▸ hlo) (ha ▸ hhi)⟩

/-- Polynomial-reduction sub-interval transfer for `BlockInfinitelyOften`: if `encA` eventually
inhabits all lengths, `H` eventually dominates every polynomial (`∀ c d, ∀ᶠ m in atTop,
c * (m + 1) ^ d ≤ H m`), `f` reduces `A` to `B` in polynomial time without shrinking encoded
length (`|encA a| ≤ |encB (f a)|`), and `B` belongs to `BlockInfinitelyOften encB H (DTIME encB t)`
for monotone `t`, then there exist constants `c, d` and a set
`A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d))` agreeing with `A` on infinitely
many inhabited sub-intervals `{a | H k ≤ |encA a| ∧ c * (|encA a| + 1) ^ d ≤ H (H k)}` with
`M ≤ H k`. -/
theorem BlockInfinitelyOften.polyTimeReducible_subinterval
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {H t : ℕ → ℕ} (ht : Monotone t)
    (hInhab : ∀ᶠ n in atTop, ∃ a : α, (encA a).length = n)
    (hSuper : ∀ c d : ℕ, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ H m)
    {f : α → β} (hf : ComputableInPolyTime f encA encB)
    (hred : ∀ a, a ∈ A ↔ f a ∈ B)
    (hnonshrink : ∀ a, (encA a).length ≤ (encB (f a)).length)
    (hB : B ∈ BlockInfinitelyOften encB H (DTIME encB t)) :
    ∃ (c d : ℕ) (A' : Set α),
      A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ H k ∧
        (∃ a : α, H k ≤ (encA a).length ∧ c * ((encA a).length + 1) ^ d ≤ H (H k)) ∧
        ∀ a : α,
          H k ≤ (encA a).length →
          c * ((encA a).length + 1) ^ d ≤ H (H k) →
          (a ∈ A ↔ a ∈ A') := by
  obtain ⟨B', hB'DT, hblk⟩ := hB
  obtain ⟨T, S, hT, -, hfO⟩ := hf.exists_computableInO
  obtain ⟨c, d, hcd⟩ := (hT.add hf.polyBounded_length).exists_le
  have hpre : f ⁻¹' B' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) := by
    refine preimage_mem_DTIME (C := 1) hB'DT hfO fun a => ?_
    have hca := hcd a
    have htb : t (encB (f a)).length ≤ t (c * ((encA a).length + 1) ^ d) :=
      ht (by omega)
    omega
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hInhab
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hSuper c d)
  refine ⟨c, d, f ⁻¹' B', hpre, fun M => ?_⟩
  let M' := max M (max N₁ N₂)
  obtain ⟨k, hk, hM'Hk, -, hagree⟩ := hblk M'
  have hN₁Hk : N₁ ≤ H k :=
    le_trans (le_trans (le_max_left N₁ N₂) (le_max_right M _)) hM'Hk
  have hN₂Hk : N₂ ≤ H k :=
    le_trans (le_trans (le_max_right N₁ N₂) (le_max_right M _)) hM'Hk
  obtain ⟨a₀, ha₀⟩ := hN₁ (H k) hN₁Hk
  refine ⟨k, le_trans (le_max_left M _) hk, le_trans (le_max_left M _) hM'Hk,
    ⟨a₀, le_of_eq ha₀.symm, ha₀.symm ▸ hN₂ (H k) hN₂Hk⟩, fun a hlo hhi => ?_⟩
  have hca := hcd a
  have hlo' : H k ≤ (encB (f a)).length := le_trans hlo (hnonshrink a)
  have hhi' : (encB (f a)).length ≤ H (H k) := le_trans (by omega) hhi
  exact (hred a).trans (hagree (f a) hlo' hhi')

private theorem eval_tautClause (σ : ℕ → Bool) :
    Clause.eval σ [(0, true), (0, false)] = true := by
  simp [Clause.eval, Literal.eval]

private theorem padSAT_satisfiable_iff (n : ℕ) (φ : CNF ℕ) :
    ((List.replicate n [(0, true), (0, false)] ++ φ : CNF ℕ)).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    simp only [CNF.eval, List.all_append, Bool.and_eq_true] at hσ
    exact hσ.2
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    simp only [CNF.eval, List.all_append, Bool.and_eq_true]
    refine ⟨?_, hσ⟩
    simp only [List.all_eq_true, List.mem_replicate]
    rintro _ ⟨_, rfl⟩
    exact eval_tautClause σ

private theorem length_le_encCNF_padSAT (n : ℕ) (φ : CNF ℕ) :
    n ≤ (encCNF (List.replicate n [(0, true), (0, false)] ++ φ)).length := by
  have hlen : n ≤ (List.replicate n [(0, true), (0, false)] ++ φ).length := by simp
  exact hlen.trans (length_le_length_encList _ _)

private theorem length_encCNF_replicate_nil (n : ℕ) :
    (encCNF (List.replicate n ([] : Clause ℕ))).length = n := by
  induction n with
  | zero => simp [encCNF]
  | succ n ih =>
    have hcons : List.replicate (n + 1) ([] : Clause ℕ) = [] :: List.replicate n [] := rfl
    rw [hcons]
    have hstep : (encCNF ([] :: List.replicate n ([] : Clause ℕ))).length =
        (encCNF (List.replicate n ([] : Clause ℕ))).length + 1 := by
      simp [encCNF, Cslib.Encoding.delimit]
    omega

/-- Unconditional `NP` sub-interval transfer from `SAT`: if `encA` eventually inhabits all lengths,
`H` eventually dominates every polynomial (`∀ c d, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ H m`), and
`SAT ∈ BlockInfinitelyOften encCNF H (DTIME encCNF t)` for monotone `t`, then every `A ∈ NP encA`
admits a set `A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d))` agreeing with `A`
on infinitely many inhabited sub-intervals `{a | H k ≤ |encA a| ∧ c * (|encA a| + 1) ^ d ≤ H (H k)}`
with `M ≤ H k` (via `CookLevin.SAT_npComplete` padded with tautological clauses). -/
theorem mem_NP_subinterval_of_SAT_blockIO {α : Type} {encA : α ↪ List Bool}
    {A : Set α} {H t : ℕ → ℕ} (ht : Monotone t)
    (hInhab : ∀ᶠ n in atTop, ∃ a : α, (encA a).length = n)
    (hSuper : ∀ c d : ℕ, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ H m)
    (hA : A ∈ NP encA)
    (hSAT : SAT ∈ BlockInfinitelyOften encCNF H (DTIME encCNF t)) :
    ∃ (c d : ℕ) (A' : Set α),
      A' ∈ DTIME encA (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ H k ∧
        (∃ a : α, H k ≤ (encA a).length ∧ c * ((encA a).length + 1) ^ d ≤ H (H k)) ∧
        ∀ a : α,
          H k ≤ (encA a).length →
          c * ((encA a).length + 1) ^ d ≤ H (H k) →
          (a ∈ A ↔ a ∈ A') := by
  obtain ⟨f, hf, hred⟩ := CookLevin.SAT_npComplete.2 encA A hA
  let fPad : α → CNF ℕ := fun a => List.replicate (encA a).length [(0, true), (0, false)] ++ f a
  have hfPad : ComputableInPolyTime fPad encA encCNF := by
    let taut : Clause ℕ := [(0, true), (0, false)]
    have hrep : ComputableInPolyTime
        (fun a : α => List.replicate (encA a).length taut)
        encA (encList (encList (encProd encNat encBool))) := by
      have h1 : ComputableInPolyTime (fun n : ℕ => List.replicate n taut)
          encUnary (encList (encList (encProd encNat encBool))) := by
        have hmap : (fun n : ℕ => List.replicate n taut) =
            fun n => (List.range n).map (fun _ => taut) := by
          funext n
          simp
        rw [hmap]
        exact mapWithInput range (.const taut)
      exact h1.comp (encoding_length encA)
    exact (listAppend (encList (encProd encNat encBool))).comp (hrep.prod hf)
  exact BlockInfinitelyOften.polyTimeReducible_subinterval (B := SAT) ht hInhab hSuper hfPad
    (fun a => (hred a).trans (padSAT_satisfiable_iff (encA a).length (f a)).symm)
    (fun a => length_le_encCNF_padSAT (encA a).length (f a))
    hSAT

/-! ### Part 4: Pointwise-specified `Σ₂⁰` / `Π₁⁰` formulas and unconditional Levin-search core -/

/-- Bounded computability combinator: mapping a computable Boolean predicate `f (a, i)` over
`i ∈ [0, count a)` (with `count a` in binary `encNat`) is computable via
`exists_partial_iterateWhile` and `IsComputable.exists_runBool`. -/
private theorem isComputable_map_range_binary {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : α × ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encNat)
    (hf : IsComputable f (encProd encA encNat) encBool) :
    IsComputable (fun a => (List.range (count a)).map fun i => f (a, i)) encA encBits := by
  obtain ⟨d, hsound, hcomp⟩ := hf.exists_runBool
  let encSt : Option (α × ℕ × ℕ × List Bool) ↪ List Bool :=
    encOption (encProd encA (encProd encNat (encProd encUnary encBits)))
  let init : α → Option (α × ℕ × ℕ × List Bool) := fun a => some (a, 0, 0, [])
  let step : Option (α × ℕ × ℕ × List Bool) → Option (α × ℕ × ℕ × List Bool) := fun s =>
    s.elim none fun q =>
      let a := q.1
      let i := q.2.1
      let t := q.2.2.1
      let acc := q.2.2.2
      if decide (i < count a) then
        (Universal.runBool d (encProd encA encNat (a, i)) t).elim
          (some (a, i, t + 1, acc))
          (fun b => some (a, i + 1, 0, acc ++ [b]))
      else none
  let fin : Option (α × ℕ × ℕ × List Bool) → List Bool := fun s =>
    s.elim [] fun q => q.2.2.2
  have hinit : ComputableInPolyTime init encA encSt :=
    (optionSome _).comp (id'.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod
      ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.const (encOut := encBits) []))))
  have hstep : ComputableInPolyTime step encSt encSt := by
    let encQ := encProd encA (encProd encNat (encProd encUnary encBits))
    have hq := id' (encIn := encQ)
    have ha : ComputableInPolyTime (fun q : α × ℕ × ℕ × List Bool => q.1) encQ encA := hq.fst'
    have hi : ComputableInPolyTime (fun q : α × ℕ × ℕ × List Bool => q.2.1) encQ encNat :=
      hq.snd'.fst'
    have ht : ComputableInPolyTime (fun q : α × ℕ × ℕ × List Bool => q.2.2.1) encQ encUnary :=
      hq.snd'.snd'.fst'
    have hacc : ComputableInPolyTime (fun q : α × ℕ × ℕ × List Bool => q.2.2.2) encQ encBits :=
      hq.snd'.snd'.snd'
    have hcond : ComputableInPolyTime (fun q : α × ℕ × ℕ × List Bool => decide (q.2.1 < count q.1))
        encQ encBool :=
      binary_lt' hi (hcount.comp ha)
    have hrun : ComputableInPolyTime
        (fun q : α × ℕ × ℕ × List Bool =>
          Universal.runBool d (encProd encA encNat (q.1, q.2.1)) q.2.2.1)
        encQ (encOption encBool) :=
      Universal.computableInPolyTime_runBool (.const d)
        (encoding_comp (ha.prod hi)) ht
    have hnone : ComputableInPolyTime
        (fun q : α × ℕ × ℕ × List Bool => some (q.1, q.2.1, q.2.2.1 + 1, q.2.2.2)) encQ encSt :=
      (optionSome _).comp (ha.prod (hi.prod ((unary_add' ht (.const 1)).prod hacc)))
    have hsome : ComputableInPolyTime
        (fun r : (α × ℕ × ℕ × List Bool) × Bool =>
          some (r.1.1, r.1.2.1 + 1, 0, r.1.2.2.2 ++ [r.2]))
        (encProd encQ encBool) encSt := by
      have hr := id' (encIn := encProd encQ encBool)
      have hra := ha.comp hr.fst'
      have hri := hi.comp hr.fst'
      have hracc := hacc.comp hr.fst'
      have hrb : ComputableInPolyTime (fun r : (α × ℕ × ℕ × List Bool) × Bool => [r.2])
          (encProd encQ encBool) encBits :=
        (of_eq (encIn := encBool) (encOut := encBits) fun _ => rfl).comp hr.snd'
      exact (optionSome _).comp
        (hra.prod ((binary_add' hri (ComputableInPolyTime.const (encOut := encNat) 1)).prod
          ((ComputableInPolyTime.const (encOut := encUnary) 0).prod (bitsAppend hracc hrb))))
    have hbranch : ComputableInPolyTime
        (fun q : α × ℕ × ℕ × List Bool =>
          if decide (q.2.1 < count q.1) then
            (Universal.runBool d (encProd encA encNat (q.1, q.2.1)) q.2.2.1).elim
              (some (q.1, q.2.1, q.2.2.1 + 1, q.2.2.2))
              (fun b => some (q.1, q.2.1 + 1, 0, q.2.2.2 ++ [b]))
          else none) encQ encSt :=
      hcond.ite' (hrun.optionElimWithInput hnone hsome) (.const none)
    exact id'.optionElimWithInput (.const none) (hbranch.comp (snd encSt _))
  have hfin : ComputableInPolyTime fin encSt encBits :=
    id'.optionElimWithInput (.const [])
      ((snd encUnary encBits).comp ((snd encNat _).comp ((snd encA _).comp (snd encSt _))))
  obtain ⟨k, State, hfinS, tm, c, deg, hterm, -⟩ :=
    exists_partial_iterateWhile hinit hstep hfin
  refine isComputable_iff.mpr ⟨k, State, hfinS, tm, fun a => ?_⟩
  have hreach : ∀ m ≤ count a, ∃ r : ℕ,
      step^[r] (init a) = some (a, m, 0, (List.range m).map fun i => f (a, i)) ∧
      ∀ n < r, (step^[n + 1] (init a)).isSome = true := by
    intro m hm
    induction m with
    | zero => exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨r₀, hr₀, hne₀⟩ := ih (Nat.le_of_succ_le hm)
      have hex : ∃ t, (Universal.runBool d (encProd encA encNat (a, m)) t).isSome = true := by
        obtain ⟨T, hT⟩ := hcomp (a, m)
        exact ⟨T, by rw [hT T le_rfl]; rfl⟩
      classical
      let T₀ := Nat.find hex
      have hlt_none : ∀ t < T₀, Universal.runBool d (encProd encA encNat (a, m)) t = none :=
        fun t ht => Option.not_isSome_iff_eq_none.mp (Nat.find_min hex ht)
      obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      have hb₀_eq : b₀ = f (a, m) := hsound (a, m) T₀ b₀ hb₀
      have hwalk : ∀ t ≤ T₀,
          step^[r₀ + t] (init a) = some (a, m, t, (List.range m).map fun i => f (a, i)) := by
        intro t ht
        induction t with
        | zero => simpa only [Nat.add_zero] using hr₀
        | succ t iht =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', iht (Nat.le_of_succ_le ht)]
          have hlt_m : m < count a := Nat.lt_of_succ_le hm
          have hnone_t := hlt_none t (Nat.lt_of_succ_le ht)
          change (if decide (m < count a) then
            (Universal.runBool d (encProd encA encNat (a, m)) t).elim
              (some (a, m, t + 1, (List.range m).map fun i => f (a, i)))
              (fun b => some (a, m + 1, 0, ((List.range m).map fun i => f (a, i)) ++ [b]))
            else none) = _
          rw [decide_eq_true hlt_m, ite_eq_left rfl, hnone_t]
          rfl
      have hfinal : step^[r₀ + T₀ + 1] (init a) =
          some (a, m + 1, 0, (List.range (m + 1)).map fun i => f (a, i)) := by
        rw [Function.iterate_succ_apply', hwalk T₀ le_rfl]
        have hlt_m : m < count a := Nat.lt_of_succ_le hm
        change (if decide (m < count a) then
          (Universal.runBool d (encProd encA encNat (a, m)) T₀).elim
            (some (a, m, T₀ + 1, (List.range m).map fun i => f (a, i)))
            (fun b => some (a, m + 1, 0, ((List.range m).map fun i => f (a, i)) ++ [b]))
          else none) = _
        rw [decide_eq_true hlt_m, ite_eq_left rfl, hb₀, Option.elim_some, hb₀_eq, List.range_succ,
          List.map_append, List.map_singleton]
      refine ⟨r₀ + T₀ + 1, hfinal, fun n hn => ?_⟩
      rcases Nat.lt_or_ge n r₀ with h1 | h1
      · exact hne₀ n h1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
        · have hle : n + 1 - r₀ ≤ T₀ := by omega
          have heq : n + 1 = r₀ + (n + 1 - r₀) := by omega
          rw [heq, hwalk (n + 1 - r₀) hle]
          rfl
        · rw [hfinal]
          rfl
  obtain ⟨r, hr, hne⟩ := hreach (count a) le_rfl
  let l := (List.range (r + 1)).foldl (fun mx n => max mx (encSt (step^[n] (init a))).length) 0
  have hl_le : ∀ n ≤ r, (encSt (step^[n] (init a))).length ≤ l := by
    have hfold : ∀ (xs : List ℕ) (acc : ℕ),
        (∀ x ∈ xs, (encSt (step^[x] (init a))).length ≤
          xs.foldl (fun mx n => max mx (encSt (step^[n] (init a))).length) acc) ∧
        acc ≤ xs.foldl (fun mx n => max mx (encSt (step^[n] (init a))).length) acc := by
      intro xs
      induction xs with
      | nil => intro acc; exact ⟨fun _ h => absurd h List.not_mem_nil, le_rfl⟩
      | cons x xs ih =>
        intro acc
        obtain ⟨hxs, hacc⟩ := ih (max acc (encSt (step^[x] (init a))).length)
        refine ⟨fun y hy => ?_, le_trans (le_max_left _ _) hacc⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_trans (le_max_right _ _) hacc
        · exact hxs y hy'
    intro n hn
    exact (hfold (List.range (r + 1)) 0).1 n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hne_enc : ∀ n < r, encSt (step^[n + 1] (init a)) ≠ [] := by
    intro n hn
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hne n hn)
    rw [hv]
    simp [encSt]
  have hstop : encSt (step^[r + 1] (init a)) = [] := by
    rw [Function.iterate_succ_apply', hr]
    simp [step, encSt]
  have hrun := (hterm a r l hl_le hne_enc hstop).1
  rw [hr] at hrun
  exact hrun

private theorem computableInPolyTime_ladnerWord_binary :
    ComputableInPolyTime Ladner.word encNat encBits := by
  have h : Ladner.word = fun j => (encNat (j + 1)).take ((encNat (j + 1)).length - 1) := by
    funext j
    simp [Ladner.word, encNat_apply, List.dropLast_eq_take]
  rw [h]
  have _ : ComputableInPolyTime (fun j : ℕ => encNat (j + 1)) encNat encBits :=
    encoding_comp (by polytime : ComputableInPolyTime (fun j : ℕ => j + 1) encNat encNat)
  polytime

/-- Uniform binary Boolean checker for Levin search on `SAT`: at `p = (c, n)`, decodes `n` into a
pair `(φ, w)` via `Ladner.word` and checks that `SAT.verifier (φ, w)` implies stage
`c * (|encCNF φ| + 1) ^ c` of `SAT.levinStage` succeeds. -/
def levinSatCheck (p : ℕ × ℕ) : Bool :=
  let u := Ladner.word p.2
  let φ := cnfDecoder.decode (undelimit u)
  let w := dropDelimited u
  !SAT.verifier (φ, w) || (SAT.levinStage φ (p.1 * ((encCNF φ).length + 1) ^ p.1)).isSome

/-- At `p = (0, 0)`, `levinSatCheck (0, 0) = false` (the empty CNF `[]` is satisfied by `[]`,
while `SAT.levinStage [] 0 = none`). -/
theorem levinSatCheck_zero_zero : levinSatCheck (0, 0) = false := by
  have hunf : Cslib.Encoding.undelimit (Ladner.word 0) = encCNF ([] : CNF ℕ) := rfl
  have hdec : cnfDecoder.decode (Cslib.Encoding.undelimit (Ladner.word 0)) = [] := by
    rw [hunf, cnfDecoder.decode_enc]
  simp [levinSatCheck, hdec, SAT.verifier, CNF.eval]

private theorem isComputable_levinSatCheck :
    IsComputable levinSatCheck (encProd encNat encNat) encBool := by
  let encU := encProd encUnary encUnary
  have htoU : IsComputable (id : ℕ × ℕ → ℕ × ℕ) (encProd encNat encNat) encU := by
    have hp := (isComputable_natToUnary.comp (fst encNat encNat).isComputable).prod (enc := encU)
      (isComputable_natToUnary.comp (snd encNat encNat).isComputable)
    have hid : (fun a : ℕ × ℕ => (((fun n => n) ∘ fun p : ℕ × ℕ => p.1) a,
        ((fun n => n) ∘ fun p : ℕ × ℕ => p.2) a)) = id := funext fun ⟨_, _⟩ => rfl
    rwa [hid] at hp
  have _ := Ladner.computableInPolyTime_word
  have _ := cnfDecoder.computableInPolyTime
  have _ := SAT.computableInPolyTime_verifier
  have hφ : ComputableInPolyTime (fun p : ℕ × ℕ => cnfDecoder.decode (undelimit (Ladner.word p.2)))
      encU encCNF := by polytime
  have hver : ComputableInPolyTime
      (fun p : ℕ × ℕ => SAT.verifier (cnfDecoder.decode (undelimit (Ladner.word p.2)),
        dropDelimited (Ladner.word p.2))) encU encBool := by polytime
  have hlen1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (encCNF (cnfDecoder.decode (undelimit (Ladner.word p.2)))).length + 1)
      encU encNat := by polytime
  have hKbin : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        p.1 * ((encCNF (cnfDecoder.decode (undelimit (Ladner.word p.2)))).length + 1) ^ p.1)
      encU encNat :=
    binary_mul' (unary_to_binary.comp (fst encUnary encUnary))
      (binary_pow' hlen1 (fst encUnary encUnary))
  have hK : IsComputable
      (fun p : ℕ × ℕ =>
        p.1 * ((encCNF (cnfDecoder.decode (undelimit (Ladner.word p.2)))).length + 1) ^ p.1)
      encU encUnary :=
    isComputable_natToUnary.comp hKbin.isComputable
  have hstage : IsComputable
      (fun p : ℕ × ℕ => (SAT.levinStage (cnfDecoder.decode (undelimit (Ladner.word p.2)))
        (p.1 * ((encCNF (cnfDecoder.decode (undelimit (Ladner.word p.2)))).length + 1) ^
          p.1)).isSome)
      encU encBool := by
    simpa only [Function.comp_def] using
      (optionIsSome (Complexity.computableInPolyTime_levinStage
        SAT.computableInPolyTime_verifier)).isComputable.comp
          (hφ.isComputable.prod (enc := encProd encCNF encUnary) hK)
  have hU : IsComputable levinSatCheck encU encBool := by
    unfold levinSatCheck
    simpa only [Function.comp_def] using
      bool_or.isComputable.comp
        ((bool_not.comp hver).isComputable.prod (enc := encProd encBool encBool) hstage)
  simpa only [Function.comp_id] using hU.comp htoU

/-- For each degree parameter `c : ℕ`, `∀ n, levinSatCheck (c, n) = true` holds iff every
satisfiable CNF formula `φ ∈ SAT` succeeds at stage `c * (|encCNF φ| + 1) ^ c` of `SAT.levinStage`.
-/
theorem forall_levinSatCheck_eq_true_iff (c : ℕ) :
    (∀ n : ℕ, levinSatCheck (c, n) = true) ↔
      ∀ φ ∈ SAT, (SAT.levinStage φ (c * ((encCNF φ).length + 1) ^ c)).isSome = true := by
  constructor
  · intro hall φ hφ
    obtain ⟨w, -, hw⟩ := (SAT.isVerifier φ).mp hφ
    let n := Ladner.index (encProd encCNF encBits (φ, w))
    have hchk := hall n
    simpa only [levinSatCheck, n, Ladner.word_index, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, cnfDecoder.decode_enc, hw,
      Bool.not_true, Bool.false_or] using hchk
  · intro hsat n
    simp only [levinSatCheck, Bool.or_eq_true, Bool.not_eq_true']
    cases hv : SAT.verifier
        (cnfDecoder.decode (undelimit (Ladner.word n)), dropDelimited (Ladner.word n))
    · exact Or.inl rfl
    · exact Or.inr (hsat _ ⟨SAT.assignment _ _, hv⟩)

/-- Uniform machine-grounded `Σ₂⁰` sentence for `SAT ∈ P encCNF`: compiled from `levinSatCheck` via
`exists_sigma2Form_ne_nil_of_isComputable`, retaining pointwise `Universal.runBool` soundness and
eventual completeness. -/
noncomputable def levinSatForm : Sigma2Form :=
  (exists_sigma2Form_ne_nil_of_isComputable isComputable_levinSatCheck).choose

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `levinSatForm.desc` against `levinSatCheck`. -/
theorem runBool_levinSatForm_spec :
    levinSatForm.desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) levinSatForm.desc levinSatCheck := by
  have h := (exists_sigma2Form_ne_nil_of_isComputable isComputable_levinSatCheck).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Fiber truth characterization for `levinSatForm`: `levinSatForm.FiberTrue c` holds iff every
`φ ∈ SAT` is solved by `SAT.levinStage` within stage budget `c * (|encCNF φ| + 1) ^ c`. -/
theorem levinSatForm_fiberTrue_iff (c : ℕ) :
    levinSatForm.FiberTrue c ↔
      ∀ φ ∈ SAT, (SAT.levinStage φ (c * ((encCNF φ).length + 1) ^ c)).isSome = true :=
  ((exists_sigma2Form_ne_nil_of_isComputable isComputable_levinSatCheck).choose_spec.2.2.2.1 c
    ).trans (forall_levinSatCheck_eq_true_iff c)

/-- Uniform `Σ₂⁰` characterization of `SAT ∈ P encCNF`: `levinSatForm.Holds ↔ SAT ∈ P encCNF`. -/
theorem levinSatForm_holds_iff_SAT_mem_P : levinSatForm.Holds ↔ SAT ∈ P encCNF := by
  rw [SAT_mem_P_iff, ← SAT.exists_poly_levinStage_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [levinSatForm_fiberTrue_iff] at hc
    refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ c, fun φ hφ => ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using hc φ hφ
  · rintro ⟨p, hp⟩
    obtain ⟨c₀, d₀, hle⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
    let c := max c₀ d₀
    refine ⟨c, (levinSatForm_fiberTrue_iff c).mpr fun φ hφ => ?_⟩
    have hp_le : p.eval (encCNF φ).length ≤ c * ((encCNF φ).length + 1) ^ c :=
      (hle _).trans (Nat.mul_le_mul (le_max_left c₀ d₀)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right c₀ d₀)))
    exact isSome_levinStage_mono hp_le (hp φ hφ)

private structure SatBlockParams where
  k : ℕ
  lo : ℕ
  hi : ℕ
  kMax : ℕ

private enc_structure encSatBlockParams : SatBlockParams where
  k : encUnary,
  lo : encUnary,
  hi : encUnary,
  kMax : encUnary

attribute [fun_prop] encSatBlockParams_k_polyTime encSatBlockParams_lo_polyTime
  encSatBlockParams_hi_polyTime encSatBlockParams_kMax_polyTime encSatBlockParams_mk_polyTime

/-- Single-index witness test for `SAT` interval hardness: decodes `q.2` via `Ladner.word` into a
single pair `(φ, w)` and returns `true` iff `q.1.lo ≤ |encCNF φ| ≤ q.1.hi`, `SAT.verifier (φ, w)`
accepts, and `SAT.levinStage φ` fails at stage `min q.1.kMax (q.1.k * (|encCNF φ| + 1) ^ q.1.k)`. -/
private def satWitnessAtIndex (q : SatBlockParams × ℕ) : Bool :=
  let u := Ladner.word q.2
  let φ := cnfDecoder.decode (undelimit u)
  let w := dropDelimited u
  let len := (encCNF φ).length
  let budget := min q.1.kMax (q.1.k * (len + 1) ^ q.1.k)
  decide (q.1.lo ≤ len) && decide (len ≤ q.1.hi) && SAT.verifier (φ, w) &&
    !(SAT.levinStage φ budget).isSome

private theorem computableInPolyTime_satWitnessAtIndex :
    ComputableInPolyTime satWitnessAtIndex (encProd encSatBlockParams encNat) encBool := by
  let encIn := encProd encSatBlockParams encNat
  have _ := computableInPolyTime_ladnerWord_binary
  have _ := cnfDecoder.computableInPolyTime
  have _ := SAT.computableInPolyTime_verifier
  have _ := Complexity.computableInPolyTime_levinStage SAT.computableInPolyTime_verifier
  have hlen1 : ComputableInPolyTime
      (fun q : SatBlockParams × ℕ =>
        (encCNF (cnfDecoder.decode (undelimit (Ladner.word q.2)))).length + 1) encIn encNat := by
    polytime
  have _ : ComputableInPolyTime
      (fun q : SatBlockParams × ℕ =>
        min q.1.kMax
          (q.1.k * ((encCNF (cnfDecoder.decode (undelimit (Ladner.word q.2)))).length + 1) ^ q.1.k))
      encIn encUnary :=
    binary_min_unary' (by polytime) (binary_mul' (by polytime) (binary_pow' hlen1 (by polytime)))
  have _ : ComputableInPolyTime
      (fun q : SatBlockParams × ℕ =>
        !(SAT.levinStage (cnfDecoder.decode (undelimit (Ladner.word q.2)))
          (min q.1.kMax (q.1.k *
            ((encCNF (cnfDecoder.decode (undelimit (Ladner.word q.2)))).length + 1) ^
              q.1.k))).isSome)
      encIn encBool :=
    bool_not.comp ((optionIsSome (Complexity.computableInPolyTime_levinStage
      SAT.computableInPolyTime_verifier)).comp
      (g := fun q : SatBlockParams × ℕ =>
        (cnfDecoder.decode (undelimit (Ladner.word q.2)),
          min q.1.kMax (q.1.k *
            ((encCNF (cnfDecoder.decode (undelimit (Ladner.word q.2)))).length + 1) ^ q.1.k)))
      (by polytime))
  polytime [satWitnessAtIndex]

/-- Explicit Boolean checker for `SAT` interval hardness at threshold `M` and block index `k`:
returns `true` vacuously for `k < M`, and for `k ≥ M` scans all encoded pairs `(φ, w)` below
`2 ^ (3 * H̃ (H̃ k) + 2)` to test whether some satisfiable `φ` with `|encCNF φ| ∈ [H̃ k, H̃ (H̃ k)]`
fails `SAT.levinStage` at stage `k * (|encCNF φ| + 1) ^ k`. -/
noncomputable def satBlockHardCheck (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M k : ℕ) : Bool :=
  if decide (M ≤ k) then
    let lo := clockedGrowth d_H htot k
    let hi := clockedGrowth d_H htot lo
    let kMax := k * (hi + 1) ^ k
    ((List.range (2 ^ (3 * hi + 2))).map
      fun i => satWitnessAtIndex (⟨k, lo, hi, kMax⟩, i)).any id
  else true

private theorem isComputable_satBlockHardCheck (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) (M : ℕ) :
    IsComputable (satBlockHardCheck d_H htot M) encNat encBool := by
  have hcount : ComputableInPolyTime (fun p : SatBlockParams => 2 ^ (3 * p.hi + 2))
      encSatBlockParams encNat := by polytime
  have hscan : IsComputable
      (fun p : SatBlockParams =>
        ((List.range (2 ^ (3 * p.hi + 2))).map fun i => satWitnessAtIndex (p, i)).any id)
      encSatBlockParams encBool := by
    have hmap := isComputable_map_range_binary hcount
      computableInPolyTime_satWitnessAtIndex.isComputable
    have hany : ComputableInPolyTime (fun bs : List Bool => bs.any id) encBits encBool :=
      anyWithInput (bitsToList.comp id') (snd encBits encBool)
    exact hany.isComputable.comp hmap
  have hlo : IsComputable (clockedGrowth d_H htot) encUnary encUnary :=
    isComputable_clockedGrowth htot
  have hhi : IsComputable (fun k => clockedGrowth d_H htot (clockedGrowth d_H htot k))
      encUnary encUnary :=
    hlo.comp hlo
  have hkMaxBin : IsComputable
      (fun k => k * (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1) ^ k)
      encUnary encNat := by
    have hp : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * (q.2 + 1) ^ q.1)
        (encProd encUnary encUnary) encNat := by
      have _ : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + 1)
          (encProd encUnary encUnary) encNat := by polytime
      polytime
    exact hp.isComputable.comp ((isComputable_id encUnary).prod hhi)
  have hkMax : IsComputable
      (fun k => k * (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1) ^ k)
      encUnary encUnary :=
    isComputable_natToUnary.comp hkMaxBin
  have hparams : IsComputable
      (fun k : ℕ => SatBlockParams.mk k (clockedGrowth d_H htot k)
        (clockedGrowth d_H htot (clockedGrowth d_H htot k))
        (k * (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1) ^ k))
      encUnary encSatBlockParams := by
    have h4 : IsComputable
        (fun k : ℕ => (k, clockedGrowth d_H htot k,
          clockedGrowth d_H htot (clockedGrowth d_H htot k),
          k * (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1) ^ k))
        encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) :=
      (isComputable_id encUnary).prod
        (enc := encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (hlo.prod (enc := encProd encUnary (encProd encUnary encUnary))
          (hhi.prod (enc := encProd encUnary encUnary) hkMax))
    have hmk : ComputableInPolyTime
        (fun q : ℕ × ℕ × ℕ × ℕ => SatBlockParams.mk q.1 q.2.1 q.2.2.1 q.2.2.2)
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) encSatBlockParams :=
      encSatBlockParams_mk_polyTime id'.fst' id'.snd'.fst' id'.snd'.snd'.fst' id'.snd'.snd'.snd'
    exact hmk.isComputable.comp h4
  have hcond : IsComputable (fun k : ℕ => decide (M ≤ k)) encUnary encBool :=
    (unary_le' (.const M) id').isComputable
  exact (IsComputable.ite hcond (hscan.comp hparams)
    (ComputableInPolyTime.const true).isComputable).comp isComputable_natToUnary

/-- Pointwise characterization of `satBlockHardCheck d_H htot M k = true` at each `k : ℕ`. -/
theorem satBlockHardCheck_eq_true_iff (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M k : ℕ) :
    satBlockHardCheck d_H htot M k = true ↔
      (M ≤ k → ∃ φ ∈ SAT,
        clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
        (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        (SAT.levinStage φ (k * ((encCNF φ).length + 1) ^ k)).isSome = false) := by
  by_cases hk : M ≤ k
  · simp only [satBlockHardCheck, hk, decide_true, ↓reduceIte, List.any_eq_true, List.mem_map,
      List.mem_range, id_eq, true_imp_iff]
    constructor
    · rintro ⟨_, ⟨i, -, rfl⟩, hsat⟩
      simp only [satWitnessAtIndex, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsat
      obtain ⟨⟨⟨hlo_le, hhi_le⟩, hver⟩, hst⟩ := hsat
      let φ := cnfDecoder.decode (undelimit (Ladner.word i))
      have hmin : min (k * (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1) ^ k)
          (k * ((encCNF φ).length + 1) ^ k) = k * ((encCNF φ).length + 1) ^ k :=
        Nat.min_eq_right
          (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.add_le_add_right hhi_le 1) k))
      rw [hmin] at hst
      exact ⟨φ, ⟨SAT.assignment φ _, hver⟩, hlo_le, hhi_le, hst⟩
    · rintro ⟨φ, hφ, hlo_le, hhi_le, hst⟩
      obtain ⟨w, hw_len, hw_ver⟩ := (SAT.isVerifier φ).mp hφ
      let z := encProd encCNF encBits (φ, w)
      let i := Ladner.index z
      have hz_len : z.length ≤ 3 * clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1 := by
        simp only [z, length_encProd, encBits_apply]
        simp only [Polynomial.eval_X] at hw_len
        omega
      have hi_lt : i < 2 ^ (3 * clockedGrowth d_H htot (clockedGrowth d_H htot k) + 2) := by
        have hidx := Ladner.index_add_two_le z
        have hpow : 2 ^ (z.length + 1) ≤
            2 ^ (3 * clockedGrowth d_H htot (clockedGrowth d_H htot k) + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine ⟨true, ⟨i, hi_lt, ?_⟩, rfl⟩
      have hmin : min (k * (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1) ^ k)
          (k * ((encCNF φ).length + 1) ^ k) = k * ((encCNF φ).length + 1) ^ k :=
        Nat.min_eq_right
          (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.add_le_add_right hhi_le 1) k))
      simp only [satWitnessAtIndex, i, z, Ladner.word_index, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, cnfDecoder.decode_enc, hmin,
        hlo_le, hhi_le, decide_true, hw_ver, hst, Bool.not_false, Bool.and_self]
  · simp [satBlockHardCheck, hk]

/-- Machine-grounded `Π₁⁰` interval-hardness sentence for `SAT`: compiled from
`satBlockHardCheck d_H htot M` via `exists_pi1Form_ne_nil_of_isComputable`, retaining pointwise
`Universal.runBool` soundness and eventual completeness. -/
noncomputable def satBlockHardPi1 (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M : ℕ) : Pi1Form :=
  (exists_pi1Form_ne_nil_of_isComputable (isComputable_satBlockHardCheck d_H htot M)).choose

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `satBlockHardPi1 d_H htot M` against `satBlockHardCheck d_H htot M`. -/
theorem runBool_satBlockHardPi1_spec (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M : ℕ) :
    (satBlockHardPi1 d_H htot M).table ≠ [] ∧
      ComputesBool encNat (satBlockHardPi1 d_H htot M) (satBlockHardCheck d_H htot M) := by
  have h :=
    (exists_pi1Form_ne_nil_of_isComputable (isComputable_satBlockHardCheck d_H htot M)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `satBlockHardPi1 d_H htot M` has a non-empty transition table. -/
theorem satBlockHardPi1_table_ne_nil (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M : ℕ) : (satBlockHardPi1 d_H htot M).table ≠ [] :=
  (runBool_satBlockHardPi1_spec d_H htot M).1

/-- `Pi1True (satBlockHardPi1 d_H htot M)` holds iff for every `k ≥ M`, some `φ ∈ SAT` with
`|encCNF φ| ∈ [H̃ k, H̃ (H̃ k)]` defeats stage `k * (|encCNF φ| + 1) ^ k` of `SAT.levinStage`. -/
theorem pi1True_satBlockHardPi1_iff (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M : ℕ) :
    Pi1True (satBlockHardPi1 d_H htot M) ↔
      ∀ k ≥ M, ∃ φ ∈ SAT,
        clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
        (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        (SAT.levinStage φ (k * ((encCNF φ).length + 1) ^ k)).isSome = false :=
  (exists_pi1Form_ne_nil_of_isComputable
    (isComputable_satBlockHardCheck d_H htot M)).choose_spec.2.2.2.trans
    (forall_congr' fun k => satBlockHardCheck_eq_true_iff d_H htot M k)

/-- Semantic soundness of the `SAT` interval-hardness step (after Ben-David and Halevi 1992,
unrefereed Technion TR 714, locator not verified): `Pi1True (satBlockHardPi1 d_H htot M)`
unconditionally implies `Pi2NegHolds levinSatForm` in `ℕ`. -/
theorem pi2NegHolds_levinSatForm_of_pi1True_satBlockHard (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) (M : ℕ)
    (hHard : Pi1True (satBlockHardPi1 d_H htot M)) :
    Pi2NegHolds levinSatForm := by
  intro c hc
  rw [levinSatForm_fiberTrue_iff] at hc
  obtain ⟨φ, hφ, -, -, hfail⟩ :=
    (pi1True_satBlockHardPi1_iff d_H htot M).mp hHard (max c M) (le_max_right c M)
  have hle : c * ((encCNF φ).length + 1) ^ c ≤
      max c M * ((encCNF φ).length + 1) ^ max c M :=
    Nat.mul_le_mul (le_max_left c M)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left c M))
  have hok := isSome_levinStage_mono hle (hc φ hφ)
  rw [hfail] at hok
  cases hok

/-- **Unconditional algorithmic core of massive-interval Levin-search `DTIME` reflection** (after
Ben-David and Halevi 1992, unrefereed Technion TR 714; locator not verified): if on infinitely
many intervals `[H̃ k, H̃ (H̃ k)]`, stage `k * (|encCNF φ| + 1) ^ k` of `SAT.levinStage` solves
every satisfiable `φ` in that interval, then there exist a constant `C` (depending on `d_H`,
independent of `n, k, M`) and a subset `B ⊆ SAT` (zero false positives at any length) in
`DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))` agreeing with `SAT` on
infinitely many inhabited intervals `[H̃ k, H̃ (H̃ k)]` (witnessing `SAT ∈ BlockInfinitelyOften`).
Note that slow `d_H` (e.g. `H̃ k = k + 2`) yields trivial super-exponential time
`(n + 1) ^ (C * n)`, whereas exponential `d_H` (`exists_expGrowthDesc`) yields quasipolynomial
time `n ^ O(log n)`. -/
theorem SAT_mem_blockIO_DTIME
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (hEasy : ∀ M : ℕ, ∃ k ≥ M, ∀ φ ∈ SAT,
      clockedGrowth d_H htot k ≤ (encCNF φ).length →
      (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
      (SAT.levinStage φ (k * ((encCNF φ).length + 1) ^ k)).isSome = true) :
    ∃ (C : ℕ) (B : Set (CNF ℕ)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1))) ∧
      (∀ M : ℕ, ∃ k ≥ M,
        M ≤ clockedGrowth d_H htot k ∧
        (∃ φ : CNF ℕ, clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
          (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k)) ∧
        ∀ φ : CNF ℕ,
          clockedGrowth d_H htot k ≤ (encCNF φ).length →
          (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
          (φ ∈ SAT ↔ φ ∈ B)) ∧
      SAT ∈ BlockInfinitelyOften encCNF (clockedGrowth d_H htot)
        (DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  let ν : CNF ℕ → ℕ := fun φ =>
    (slowInverse d_H (encCNF φ).length + 1) * Nat.size ((encCNF φ).length + 1)
  have hν : ComputableInPolyTime ν encCNF encUnary := by
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length) encCNF encUnary :=
      encoding_length encCNF
    have hinv : ComputableInPolyTime (fun φ : CNF ℕ => slowInverse d_H (encCNF φ).length + 1)
        encCNF encUnary :=
      unary_add' ((computableInPolyTime_slowInverse d_H).comp hlen) (.const 1)
    have hsz : ComputableInPolyTime (fun φ : CNF ℕ => Nat.size ((encCNF φ).length + 1))
        encCNF encUnary :=
      binary_size.comp (unary_to_binary.comp (unary_add' hlen (.const 1)))
    exact unary_mul' hinv hsz
  have hstage : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (SAT.levinStage p.1 p.2).isSome)
      (encProd encCNF encUnary) encBool :=
    optionIsSome (Complexity.computableInPolyTime_levinStage SAT.computableInPolyTime_verifier)
  obtain ⟨C₀, D, hO⟩ := hstage.exists_computableInO_pad hν
  let C := 3 * D + 1
  let B : Set (CNF ℕ) := {φ | (SAT.levinStage φ (2 ^ ν φ)).isSome = true}
  have hB_sub : B ⊆ SAT := fun φ hφ => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hφ
    exact ⟨SAT.assignment φ w, verifier_of_levinStage_eq_some hw⟩
  have hB_DT : B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1))) := by
    have hdt0 : B ∈ DTIME encCNF
        (fun n => C₀ * 2 ^ (D * ((slowInverse d_H n + 1) * Nat.size (n + 1))) * (n + 1) ^ D) :=
      setOf_mem_DTIME_of_computableInO hO fun _ => le_rfl
    refine DTIME_mono_of_le_mul_add (C := C₀ * 2 ^ D + 1) (fun n => ?_) hdt0
    rcases n with _ | n
    · simp only [slowInverse_zero, zero_add, Nat.size_one, mul_one, one_pow, mul_one]
      have h1 : 1 ≤ C₀ * 2 ^ D + 1 := Nat.le_add_left _ _
      nlinarith
    · set m := n + 1
      set h := slowInverse d_H m
      have hpb := (polynomialPaddingPower_bounds (h + 1) m).2
      have h2le : 2 ≤ m + 1 := by omega
      have hpow2 : 2 ^ (h + 1) ≤ (m + 1) ^ (h + 1) := Nat.pow_le_pow_left h2le (h + 1)
      have hnu_le : 2 ^ ((h + 1) * Nat.size (m + 1)) ≤ (m + 1) ^ (2 * (h + 1)) := by
        calc 2 ^ ((h + 1) * Nat.size (m + 1))
            ≤ 2 ^ (h + 1) * (m + 1) ^ (h + 1) := hpb
          _ ≤ (m + 1) ^ (h + 1) * (m + 1) ^ (h + 1) := Nat.mul_le_mul_right _ hpow2
          _ = (m + 1) ^ (2 * (h + 1)) := by rw [← pow_add, two_mul]
      have hD_le : 2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D ≤
          (m + 1) ^ (C * (h + 1)) := by
        calc 2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D
            = (2 ^ ((h + 1) * Nat.size (m + 1))) ^ D * (m + 1) ^ D := by
              rw [Nat.mul_comm D, pow_mul]
          _ ≤ ((m + 1) ^ (2 * (h + 1))) ^ D * (m + 1) ^ D :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnu_le D)
          _ = (m + 1) ^ (2 * (h + 1) * D + D) := by rw [← pow_mul, ← pow_add]
          _ ≤ (m + 1) ^ (C * (h + 1)) := by
              refine Nat.pow_le_pow_right (by omega) ?_
              dsimp only [C]
              nlinarith
      have hC0_le : C₀ ≤ C₀ * 2 ^ D + 1 := by
        have hpos : 1 ≤ 2 ^ D := Nat.one_le_two_pow
        nlinarith
      calc C₀ * 2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D
          = C₀ * (2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D) := by ring
        _ ≤ (C₀ * 2 ^ D + 1) * (m + 1) ^ (C * (h + 1)) := Nat.mul_le_mul hC0_le hD_le
        _ ≤ (C₀ * 2 ^ D + 1) * (m + 1) ^ (C * (h + 1)) + (C₀ * 2 ^ D + 1) := Nat.le_add_right _ _
  have hblk : ∀ M : ℕ, ∃ k ≥ M,
      M ≤ clockedGrowth d_H htot k ∧
      (∃ φ : CNF ℕ, clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
        (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k)) ∧
      ∀ φ : CNF ℕ,
        clockedGrowth d_H htot k ≤ (encCNF φ).length →
        (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
        (φ ∈ SAT ↔ φ ∈ B) := by
    intro M
    obtain ⟨k, hk, hall⟩ := hEasy M
    have hsm := strictMono_clockedGrowth htot
    have hMHk : M ≤ clockedGrowth d_H htot k := hk.trans (hsm.id_le k)
    have hstep : clockedGrowth d_H htot k ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) :=
      hsm.id_le (clockedGrowth d_H htot k)
    let φ₀ : CNF ℕ := List.replicate (clockedGrowth d_H htot k) []
    have hφ₀_len : (encCNF φ₀).length = clockedGrowth d_H htot k :=
      length_encCNF_replicate_nil _
    refine ⟨k, hk, hMHk, ⟨φ₀, le_of_eq hφ₀_len.symm, hφ₀_len.symm ▸ hstep⟩,
      fun φ hlo hhi => ⟨fun hφ => ?_, fun hBφ => hB_sub hBφ⟩⟩
    have hok := hall φ hφ hlo hhi
    have hk_lt : k < slowInverse d_H (encCNF φ).length :=
      (lt_slowInverse_iff_clockedGrowth_le htot).mpr hlo
    have hinv_le : slowInverse d_H (encCNF φ).length ≤ (encCNF φ).length :=
      slowInverse_le_self d_H _
    have hK_le : k * ((encCNF φ).length + 1) ^ k ≤ 2 ^ ν φ := by
      have h1 : k * ((encCNF φ).length + 1) ^ k ≤
          ((encCNF φ).length + 1) ^ (slowInverse d_H (encCNF φ).length + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt hk_lt))
      exact h1.trans (polynomialPaddingPower_bounds (slowInverse d_H (encCNF φ).length + 1) _).1
    exact isSome_levinStage_mono hK_le hok
  exact ⟨C, B, hB_sub, hB_DT, hblk, ⟨B, hB_DT, hblk⟩⟩

/-- Formula-level corollary of `SAT_mem_blockIO_DTIME`: if every `satBlockHardPi1 d_H htot M` fails
in `ℕ`, then `SAT` admits a zero-false-positive (`B ⊆ SAT`) native
`DTIME((n + 1) ^ (C * (slowInverse d_H n + 1)))` decider agreeing with `SAT` on infinitely many
inhabited intervals `[H̃ k, H̃ (H̃ k)]`. -/
theorem SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (hNot : ∀ M : ℕ, ¬ Pi1True (satBlockHardPi1 d_H htot M)) :
    ∃ (C : ℕ) (B : Set (CNF ℕ)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1))) ∧
      (∀ M : ℕ, ∃ k ≥ M,
        M ≤ clockedGrowth d_H htot k ∧
        (∃ φ : CNF ℕ, clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
          (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k)) ∧
        ∀ φ : CNF ℕ,
          clockedGrowth d_H htot k ≤ (encCNF φ).length →
          (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
          (φ ∈ SAT ↔ φ ∈ B)) ∧
      SAT ∈ BlockInfinitelyOften encCNF (clockedGrowth d_H htot)
        (DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  refine SAT_mem_blockIO_DTIME d_H htot fun M => ?_
  have hM := hNot M
  rw [pi1True_satBlockHardPi1_iff] at hM
  push Not at hM
  obtain ⟨k, hk, hall⟩ := hM
  exact ⟨k, hk, fun φ hφ hlo hhi => Bool.eq_true_of_not_eq_false (hall φ hφ hlo hhi)⟩

/-! #### Non-uniform circuit `Σ₂⁰` / `Π₁⁰` encodings via `MCSP ∈ NP ⊆ EXP` -/

private theorem ofFn_truthTable_eq_map_range (L : Language Bool) (f : List Bool → Bool)
    (hf : ∀ w, w ∈ L ↔ f w = true) (n : ℕ) :
    List.ofFn (MCSP.truthTable n (L.slice n)) =
      (List.range (2 ^ n)).map fun i => f ((List.range n).map fun j => i.testBit j) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < 2 ^ n := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, MCSP.truthTable_apply]
  have hw : List.ofFn ((BitString.equivFin n).symm ⟨i, hi'⟩) =
      (List.range n).map fun j => i.testBit j := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < n := by simpa using hj
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range,
      BitString.equivFin_symm_apply]
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hw, hf]

/-- Computability of slice circuit complexity: for any decidable language `L`, the predicate
`complexity interpretation (single (L.slice n)) ≤ s` is computable as a total function
`ℕ × ℕ → Bool` on `encProd encNat encNat` (via `MCSP.mem_NP`, `NP_subset_EXP`, and
`isDecidable_of_mem_EXP`). -/
theorem exists_isComputable_sliceComplexity_le (L : Language Bool)
    (hDec : IsDecidable L encBits) :
    ∃ g : ℕ × ℕ → Bool,
      IsComputable g (encProd encNat encNat) encBool ∧
      ∀ n s : ℕ,
        g (n, s) = true ↔
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (L.slice n)) ≤ s := by
  obtain ⟨f, hf_comp, hf_spec⟩ := hDec.exists_isComputable
  have hbits : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j => p.2.testBit j)
      (encProd encUnary encNat) encBits := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).map fun j => p.2.testBit j)
        (encProd encUnary encNat) (encList encBool) :=
      mapWithInput (range.comp (fst encUnary encNat))
        (binary_testBit ((snd encUnary encNat).comp (fst _ _)) (snd _ _))
    exact listToBits.comp hmap
  have hf_pair : IsComputable
      (fun p : ℕ × ℕ => f ((List.range p.1).map fun j => p.2.testBit j))
      (encProd encUnary encNat) encBool :=
    hf_comp.comp hbits.isComputable
  have htt_unary : IsComputable
      (fun n : ℕ => (List.range (2 ^ n)).map fun i =>
        f ((List.range n).map fun j => i.testBit j))
      encUnary encBits :=
    isComputable_map_range_binary binary_two_pow hf_pair
  have htt : IsComputable
      (fun n : ℕ => List.ofFn (MCSP.truthTable n (L.slice n))) encNat encBits := by
    have heq : (fun n : ℕ => List.ofFn (MCSP.truthTable n (L.slice n))) =
        fun n => (List.range (2 ^ n)).map fun i => f ((List.range n).map fun j => i.testBit j) :=
      funext (ofFn_truthTable_eq_map_range L f hf_spec)
    rw [heq]
    exact htt_unary.comp isComputable_natToUnary
  obtain ⟨dM, hdM_comp, hdM_spec⟩ :=
    (isDecidable_of_mem_EXP (NP_subset_EXP MCSP.mem_NP)).exists_isComputable
  let mkInst : ℕ × ℕ → MCSP.Instance := fun p => ⟨p.1, MCSP.truthTable p.1 (L.slice p.1), p.2⟩
  have hmk : IsComputable mkInst (encProd encNat encNat) MCSP.encInstance := by
    have hpair : IsComputable
        (fun p : ℕ × ℕ => (List.ofFn (MCSP.truthTable p.1 (L.slice p.1)), p.2))
        (encProd encNat encNat) (encProd encBits encNat) :=
      (htt.comp (fst encNat encNat).isComputable).prod (snd encNat encNat).isComputable
    obtain ⟨k, State, hfinS, tm, htm⟩ := isComputable_iff.mp hpair
    exact isComputable_iff.mpr ⟨k, State, hfinS, tm, fun p => htm p⟩
  refine ⟨dM ∘ mkInst, hdM_comp.comp hmk, fun n s => ?_⟩
  simpa only [Function.comp_apply, mkInst, MCSP.mk_truthTable_mem_iff] using
    (hdM_spec (mkInst (n, s))).symm

/-- Uniform binary Boolean checker for `L ∈ P/poly`: at `p = (c, n)`, tests whether `L.slice n` has
De Morgan circuit complexity at most `c * (n + 1) ^ c`. -/
noncomputable def circuitEasyCheck (L : Language Bool) (p : ℕ × ℕ) : Bool :=
  open Classical in
  decide (Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
    (Cslib.Circuits.single (L.slice p.2)) ≤ p.1 * (p.2 + 1) ^ p.1)

/-- Pointwise characterization of `circuitEasyCheck L (c, n) = true`. -/
theorem circuitEasyCheck_eq_true_iff (L : Language Bool) (c n : ℕ) :
    circuitEasyCheck L (c, n) = true ↔
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (L.slice n)) ≤ c * (n + 1) ^ c := by
  classical
  simp [circuitEasyCheck]

private theorem isComputable_circuitEasyCheck (L : Language Bool)
    (hDec : IsDecidable L encBits) :
    IsComputable (circuitEasyCheck L) (encProd encNat encNat) encBool := by
  obtain ⟨g, hg_comp, hg_spec⟩ := exists_isComputable_sliceComplexity_le L hDec
  have hcU : IsComputable (Prod.fst : ℕ × ℕ → ℕ) (encProd encNat encNat) encUnary :=
    isComputable_natToUnary.comp (fst encNat encNat).isComputable
  have hpow : ComputableInPolyTime (fun q : ℕ × ℕ => (q.2 + 1) ^ q.1)
      (encProd encUnary encNat) encNat :=
    binary_pow' (binary_add' (snd encUnary encNat) (.const 1)) (fst encUnary encNat)
  have hpow_in : IsComputable (fun p : ℕ × ℕ => (p.2 + 1) ^ p.1)
      (encProd encNat encNat) encNat :=
    hpow.isComputable.comp (hcU.prod (enc := encProd encUnary encNat)
      (snd encNat encNat).isComputable)
  have hbud : IsComputable (fun p : ℕ × ℕ => p.1 * (p.2 + 1) ^ p.1)
      (encProd encNat encNat) encNat :=
    (binary_mul' (fst encNat encNat) (snd encNat encNat)).isComputable.comp
      ((fst encNat encNat).isComputable.prod (enc := encProd encNat encNat) hpow_in)
  have hfn : IsComputable (fun p : ℕ × ℕ => g (p.2, p.1 * (p.2 + 1) ^ p.1))
      (encProd encNat encNat) encBool :=
    hg_comp.comp ((snd encNat encNat).isComputable.prod (enc := encProd encNat encNat) hbud)
  have heq : (fun p : ℕ × ℕ => g (p.2, p.1 * (p.2 + 1) ^ p.1)) = circuitEasyCheck L := by
    funext ⟨c, n⟩
    exact Bool.eq_iff_iff.mpr ((hg_spec n (c * (n + 1) ^ c)).trans
      (circuitEasyCheck_eq_true_iff L c n).symm)
  rwa [heq] at hfn

/-- Uniform machine-grounded `Σ₂⁰` sentence for `L ∈ P/poly`: compiled from `circuitEasyCheck L`
via `exists_sigma2Form_ne_nil_of_isComputable`, retaining pointwise `Universal.runBool` soundness
and eventual completeness. -/
noncomputable def circuitEasyForm (L : Language Bool) (hDec : IsDecidable L encBits) :
    Sigma2Form :=
  (exists_sigma2Form_ne_nil_of_isComputable (isComputable_circuitEasyCheck L hDec)).choose

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `(circuitEasyForm L hDec).desc` against `circuitEasyCheck L`. -/
theorem runBool_circuitEasyForm_spec (L : Language Bool) (hDec : IsDecidable L encBits) :
    (circuitEasyForm L hDec).desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) (circuitEasyForm L hDec).desc (circuitEasyCheck L) := by
  have h :=
    (exists_sigma2Form_ne_nil_of_isComputable (isComputable_circuitEasyCheck L hDec)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Fiber truth characterization for `circuitEasyForm L hDec`. -/
theorem circuitEasyForm_fiberTrue_iff (L : Language Bool) (hDec : IsDecidable L encBits)
    (c : ℕ) :
    (circuitEasyForm L hDec).FiberTrue c ↔
      ∀ n : ℕ,
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (L.slice n)) ≤ c * (n + 1) ^ c :=
  ((exists_sigma2Form_ne_nil_of_isComputable
    (isComputable_circuitEasyCheck L hDec)).choose_spec.2.2.2.1 c).trans
    (forall_congr' fun n => circuitEasyCheck_eq_true_iff L c n)

/-- Uniform `Σ₂⁰` characterization of `L ∈ P/poly`. -/
theorem circuitEasyForm_holds_iff_mem_PPoly (L : Language Bool) (hDec : IsDecidable L encBits) :
    (circuitEasyForm L hDec).Holds ↔ L ∈ Cslib.Circuits.Boolean.PPoly := by
  rw [Cslib.Circuits.Boolean.mem_PPoly_iff_exists_mem_SIZE]
  exact exists_congr fun c => circuitEasyForm_fiberTrue_iff L hDec c

/-- Explicit Boolean checker for non-uniform circuit interval hardness of `L` at threshold `M` and
block index `k`: returns `true` vacuously for `k < M`, and for `k ≥ M` tests whether some slice
`n ∈ [H̃ k, H̃ (H̃ k)]` of `L` has De Morgan circuit complexity strictly greater than
`k * (n + 1) ^ k`. -/
noncomputable def circuitBlockHardCheck (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (M k : ℕ) : Bool :=
  open Classical in
  if decide (M ≤ k) then
    ((List.range (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1)).map fun n =>
      decide (clockedGrowth d_H htot k ≤ n) &&
        decide (k * (n + 1) ^ k <
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (L.slice n)))).any id
  else true

/-- Pointwise characterization of `circuitBlockHardCheck d_H htot L M k = true` at each `k : ℕ`. -/
theorem circuitBlockHardCheck_eq_true_iff (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (M k : ℕ) :
    circuitBlockHardCheck d_H htot L M k = true ↔
      (M ≤ k → ∃ n : ℕ,
        clockedGrowth d_H htot k ≤ n ∧
        n ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        k * (n + 1) ^ k <
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (L.slice n))) := by
  classical
  by_cases hk : M ≤ k
  · simp only [circuitBlockHardCheck, hk, decide_true, ↓reduceIte, List.any_eq_true, List.mem_map,
      List.mem_range, Nat.lt_succ_iff, id_eq, true_imp_iff]
    constructor
    · rintro ⟨_, ⟨n, hhi, rfl⟩, hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨n, hcond.1, hhi, hcond.2⟩
    · rintro ⟨n, hlo, hhi, hlt⟩
      exact ⟨true, ⟨n, hhi, by simp [hlo, hlt]⟩, rfl⟩
  · simp [circuitBlockHardCheck, hk]

private theorem isComputable_circuitBlockHardCheck (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) :
    IsComputable (circuitBlockHardCheck d_H htot L M) encNat encBool := by
  obtain ⟨g, hg_comp, hg_spec⟩ := exists_isComputable_sliceComplexity_le L hDec
  let encP := encProd encUnary (encProd encUnary encUnary)
  have hpred : IsComputable
      (fun q : (ℕ × ℕ × ℕ) × ℕ =>
        decide (q.1.2.1 ≤ q.2) && !g (q.2, q.1.1 * (q.2 + 1) ^ q.1.1))
      (encProd encP encNat) encBool := by
    have hle : IsComputable (fun q : (ℕ × ℕ × ℕ) × ℕ => decide (q.1.2.1 ≤ q.2))
        (encProd encP encNat) encBool :=
      (by have _ : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1)
            (encProd encP encNat) encNat := by polytime
          polytime : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => decide (q.1.2.1 ≤ q.2))
            (encProd encP encNat) encBool).isComputable
    have hthresh : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1 * (q.2 + 1) ^ q.1.1)
        (encProd encP encNat) encNat := by polytime
    have hgq : IsComputable
        (fun q : (ℕ × ℕ × ℕ) × ℕ => !g (q.2, q.1.1 * (q.2 + 1) ^ q.1.1))
        (encProd encP encNat) encBool :=
      bool_not.isComputable.comp
        (hg_comp.comp ((snd encP encNat).isComputable.prod
          (enc := encProd encNat encNat) hthresh.isComputable))
    exact bool_and.isComputable.comp (hle.prod (enc := encProd encBool encBool) hgq)
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2 + 1) encP encNat := by polytime
  have hscan : IsComputable
      (fun p : ℕ × ℕ × ℕ =>
        ((List.range (p.2.2 + 1)).map fun n =>
          decide (p.2.1 ≤ n) && !g (n, p.1 * (n + 1) ^ p.1)).any id)
      encP encBool := by
    have hmap := isComputable_map_range_binary hcount hpred
    have hany : ComputableInPolyTime (fun bs : List Bool => bs.any id) encBits encBool :=
      anyWithInput (bitsToList.comp id') (snd encBits encBool)
    exact hany.isComputable.comp hmap
  have hlo : IsComputable (clockedGrowth d_H htot) encUnary encUnary :=
    isComputable_clockedGrowth htot
  have hhi : IsComputable (fun k => clockedGrowth d_H htot (clockedGrowth d_H htot k))
      encUnary encUnary :=
    hlo.comp hlo
  have htuple : IsComputable
      (fun k => (k, clockedGrowth d_H htot k, clockedGrowth d_H htot (clockedGrowth d_H htot k)))
      encUnary encP :=
    (isComputable_id encUnary).prod (enc := encP) (hlo.prod (enc := encProd encUnary encUnary) hhi)
  let checkK : ℕ → Bool := fun k =>
    if decide (M ≤ k) then
      ((List.range (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1)).map fun n =>
        decide (clockedGrowth d_H htot k ≤ n) && !g (n, k * (n + 1) ^ k)).any id
    else true
  have hcheckK : IsComputable checkK encNat encBool := by
    have hcond : IsComputable (fun k : ℕ => decide (M ≤ k)) encUnary encBool :=
      (unary_le' (.const M) id').isComputable
    exact (IsComputable.ite hcond (hscan.comp htuple)
      (ComputableInPolyTime.const true).isComputable).comp isComputable_natToUnary
  have heq : checkK = circuitBlockHardCheck d_H htot L M := by
    classical
    funext k
    simp only [checkK, circuitBlockHardCheck]
    split_ifs
    · congr 1
      refine List.map_congr_left fun n _ => ?_
      congr 1
      rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, ← not_le, ← hg_spec]
      cases g (n, k * (n + 1) ^ k) <;> simp
    · rfl
  rwa [heq] at hcheckK

/-- Machine-grounded `Π₁⁰` interval-hardness sentence for `L ∉ P/poly`: compiled from
`circuitBlockHardCheck d_H htot L M` via `exists_pi1Form_ne_nil_of_isComputable`, retaining
pointwise `Universal.runBool` soundness and eventual completeness. -/
noncomputable def circuitBlockHardPi1 (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) : Pi1Form :=
  (exists_pi1Form_ne_nil_of_isComputable
    (isComputable_circuitBlockHardCheck d_H htot L hDec M)).choose

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `circuitBlockHardPi1 d_H htot L hDec M` against `circuitBlockHardCheck d_H htot L M`. -/
theorem runBool_circuitBlockHardPi1_spec (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) :
    (circuitBlockHardPi1 d_H htot L hDec M).table ≠ [] ∧
      ComputesBool encNat (circuitBlockHardPi1 d_H htot L hDec M)
        (circuitBlockHardCheck d_H htot L M) := by
  have h := (exists_pi1Form_ne_nil_of_isComputable
    (isComputable_circuitBlockHardCheck d_H htot L hDec M)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `circuitBlockHardPi1 d_H htot L hDec M` has a non-empty transition table. -/
theorem circuitBlockHardPi1_table_ne_nil (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) :
    (circuitBlockHardPi1 d_H htot L hDec M).table ≠ [] :=
  (runBool_circuitBlockHardPi1_spec d_H htot L hDec M).1

/-- `Pi1True (circuitBlockHardPi1 d_H htot L hDec M)` holds iff for every `k ≥ M`, some slice
`n ∈ [H̃ k, H̃ (H̃ k)]` of `L` requires strictly more than `k * (n + 1) ^ k` De Morgan gates. -/
theorem pi1True_circuitBlockHardPi1_iff (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) :
    Pi1True (circuitBlockHardPi1 d_H htot L hDec M) ↔
      ∀ k ≥ M, ∃ n : ℕ,
        clockedGrowth d_H htot k ≤ n ∧
        n ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        k * (n + 1) ^ k <
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (L.slice n)) :=
  (exists_pi1Form_ne_nil_of_isComputable
    (isComputable_circuitBlockHardCheck d_H htot L hDec M)).choose_spec.2.2.2.trans
    (forall_congr' fun k => circuitBlockHardCheck_eq_true_iff d_H htot L M k)

/-- Semantic soundness of the circuit interval-hardness step (after Ben-David and Halevi 1992,
unrefereed Technion TR 714, locator not verified): `Pi1True (circuitBlockHardPi1 ...)`
unconditionally implies `Pi2NegHolds (circuitEasyForm L hDec)` (`L ∉ P/poly`). -/
theorem pi2NegHolds_circuitEasyForm_of_pi1True_circuitBlockHard (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ)
    (hHard : Pi1True (circuitBlockHardPi1 d_H htot L hDec M)) :
    Pi2NegHolds (circuitEasyForm L hDec) := by
  intro c hc
  rw [circuitEasyForm_fiberTrue_iff] at hc
  obtain ⟨n, -, -, hlt⟩ :=
    (pi1True_circuitBlockHardPi1_iff d_H htot L hDec M).mp hHard (max c M) (le_max_right c M)
  have hle : c * (n + 1) ^ c ≤ max c M * (n + 1) ^ max c M :=
    Nat.mul_le_mul (le_max_left c M) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left c M))
  exact Nat.not_lt_of_ge ((hc n).trans hle) hlt

/-! ### Part 5: Deductive `T + True(Π₁⁰)` interface, conditional steps, and Natural Proofs -/

/-- Abstract `Π₁⁰`/`Σ₁⁰`/`Σ₂⁰`/`Π₂⁰` deductive interface recording soundness, modus ponens,
existential fiber introduction, and weakening under a single `Π₁⁰` premise (without first-order
`PA`/`ZFC` instantiation). -/
structure ArithDeductiveSystem where
  /-- `T` proves the `Π₁⁰` sentence `d`. -/
  ProvesPi1 : Pi1Form → Prop
  /-- `T` proves the `Σ₁⁰` negation `¬ Pi1True d`. -/
  ProvesNotPi1 : Pi1Form → Prop
  /-- `T` proves the uniform `Σ₂⁰` sentence `s` (`∃ c, s.FiberTrue c`). -/
  ProvesSigma2 : Sigma2Form → Prop
  /-- `T` proves the `Π₂⁰` sentence `¬ s` (`∀ c, ¬ s.FiberTrue c`). -/
  ProvesPi2 : Sigma2Form → Prop
  /-- `T` proves `φ → s` (`T + φ ⊢ s`) for a single `Π₁⁰` premise `φ`. -/
  ProvesPi1ImpSigma2 : Pi1Form → Sigma2Form → Prop
  /-- `T` proves `φ → ¬ s` (`T + φ ⊢ ¬ s`) for a single `Π₁⁰` premise `φ`. -/
  ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop
  /-- Soundness on `Π₁⁰` theorems. -/
  sound_pi1 : ∀ d, ProvesPi1 d → Pi1True d
  /-- Soundness on `Σ₁⁰` theorems. -/
  sound_notPi1 : ∀ d, ProvesNotPi1 d → ¬ Pi1True d
  /-- Soundness on `Σ₂⁰` theorems. -/
  sound_sigma2 : ∀ s, ProvesSigma2 s → s.Holds
  /-- Soundness on `Π₂⁰` theorems. -/
  sound_pi2 : ∀ s, ProvesPi2 s → Pi2NegHolds s
  /-- Soundness of `Π₁⁰`-conditional `Σ₂⁰` proofs. -/
  sound_pi1ImpSigma2 : ∀ φ s, ProvesPi1ImpSigma2 φ s → Pi1True φ → s.Holds
  /-- Soundness of `Π₁⁰`-conditional `Π₂⁰` proofs. -/
  sound_pi1ImpPi2 : ∀ φ s, ProvesPi1ImpPi2 φ s → Pi1True φ → Pi2NegHolds s
  /-- Modus ponens from a proved `Π₁⁰` sentence to a `Σ₂⁰` conclusion. -/
  mp_sigma2 : ∀ φ s, ProvesPi1 φ → ProvesPi1ImpSigma2 φ s → ProvesSigma2 s
  /-- Modus ponens from a proved `Π₁⁰` sentence to a `Π₂⁰` conclusion. -/
  mp_pi2 : ∀ φ s, ProvesPi1 φ → ProvesPi1ImpPi2 φ s → ProvesPi2 s
  /-- Existential introduction from the `c`-th `Π₁⁰` fiber `s.fiber c` of `s`. -/
  exists_intro : ∀ (s : Sigma2Form) (c : ℕ), ProvesPi1ImpSigma2 (s.fiber c) s
  /-- Weakening of unconditional `Σ₂⁰` theorems under any `Π₁⁰` premise. -/
  weaken_sigma2 : ∀ φ s, ProvesSigma2 s → ProvesPi1ImpSigma2 φ s
  /-- Weakening of unconditional `Π₂⁰` theorems under any `Π₁⁰` premise. -/
  weaken_pi2 : ∀ φ s, ProvesPi2 s → ProvesPi1ImpPi2 φ s

/-- A deductive system `T` is `Σ₁`-complete when it proves every true `Σ₁⁰` sentence
`¬ Pi1True d`. -/
@[expose] def ArithDeductiveSystem.IsSigma1Complete (T : ArithDeductiveSystem) : Prop :=
  ∀ d : Pi1Form, ¬ Pi1True d → T.ProvesNotPi1 d

/-- Single-premise `True(Π₁⁰)` extension of `T : ArithDeductiveSystem`: sets `ProvesPi1 := Pi1True`,
leaves `ProvesNotPi1` unchanged (`T.ProvesNotPi1`), and closes `ProvesSigma2` / `ProvesPi2` under
detachment from a single true `Π₁⁰` sentence (`∃ φ, Pi1True φ ∧ T.ProvesPi1Imp* φ s`, without
requiring finite-conjunction closure on `Pi1Form`). -/
@[expose] def pi1TrueExtension (T : ArithDeductiveSystem) : ArithDeductiveSystem where
  ProvesPi1 d := Pi1True d
  ProvesNotPi1 d := T.ProvesNotPi1 d
  ProvesSigma2 s := ∃ φ : Pi1Form, Pi1True φ ∧ T.ProvesPi1ImpSigma2 φ s
  ProvesPi2 s := ∃ φ : Pi1Form, Pi1True φ ∧ T.ProvesPi1ImpPi2 φ s
  ProvesPi1ImpSigma2 ψ s :=
    T.ProvesPi1ImpSigma2 ψ s ∨ ∃ φ : Pi1Form, Pi1True φ ∧ T.ProvesPi1ImpSigma2 φ s
  ProvesPi1ImpPi2 ψ s :=
    T.ProvesPi1ImpPi2 ψ s ∨ ∃ φ : Pi1Form, Pi1True φ ∧ T.ProvesPi1ImpPi2 φ s
  sound_pi1 _ h := h
  sound_notPi1 := T.sound_notPi1
  sound_sigma2 _ := fun ⟨φ, hφ, himp⟩ => T.sound_pi1ImpSigma2 φ _ himp hφ
  sound_pi2 _ := fun ⟨φ, hφ, himp⟩ => T.sound_pi1ImpPi2 φ _ himp hφ
  sound_pi1ImpSigma2 ψ s h hψ := h.elim (fun h1 => T.sound_pi1ImpSigma2 ψ s h1 hψ)
    (fun ⟨φ, hφ, himp⟩ => T.sound_pi1ImpSigma2 φ s himp hφ)
  sound_pi1ImpPi2 ψ s h hψ := h.elim (fun h1 => T.sound_pi1ImpPi2 ψ s h1 hψ)
    (fun ⟨φ, hφ, himp⟩ => T.sound_pi1ImpPi2 φ s himp hφ)
  mp_sigma2 ψ _ hψ h := h.elim (fun h1 => ⟨ψ, hψ, h1⟩) id
  mp_pi2 ψ _ hψ h := h.elim (fun h1 => ⟨ψ, hψ, h1⟩) id
  exists_intro s c := Or.inl (T.exists_intro s c)
  weaken_sigma2 _ _ h := Or.inr h
  weaken_pi2 _ _ h := Or.inr h

/-- `pi1TrueExtension T` proves every true `Σ₂⁰` sentence (`T + True(Π₁⁰)` is `Σ₂`-complete). -/
theorem pi1TrueExtension_provesSigma2_of_holds (T : ArithDeductiveSystem) {s : Sigma2Form}
    (hs : s.Holds) : (pi1TrueExtension T).ProvesSigma2 s :=
  let ⟨c, hc⟩ := hs
  ⟨s.fiber c, (s.pi1True_fiber_iff c).mpr hc, T.exists_intro s c⟩

/-- Equivalence between `SAT ∉ P encCNF` and unprovability of `levinSatForm` in
`pi1TrueExtension T` over any sound `T : ArithDeductiveSystem` (after Aaronson 2003, unrefereed
*Bull. EATCS* 81 survey column; locator not verified). -/
theorem SAT_notMem_P_iff_unprovable_in_pi1TrueExtension (T : ArithDeductiveSystem) :
    SAT ∉ P encCNF ↔ ¬ (pi1TrueExtension T).ProvesSigma2 levinSatForm :=
  ⟨fun hnot hprov =>
    hnot (levinSatForm_holds_iff_SAT_mem_P.mp ((pi1TrueExtension T).sound_sigma2 _ hprov)),
    fun hUnprov hSAT =>
      hUnprov (pi1TrueExtension_provesSigma2_of_holds T
        (levinSatForm_holds_iff_SAT_mem_P.mpr hSAT))⟩

/-- Equivalence between `L ∉ PPoly` and unprovability of `circuitEasyForm L hDec` in
`pi1TrueExtension T` over any sound `T : ArithDeductiveSystem` (after Aaronson 2003, unrefereed
*Bull. EATCS* 81 survey column; locator not verified). -/
theorem notMem_PPoly_iff_unprovable_in_pi1TrueExtension (T : ArithDeductiveSystem)
    (L : Language Bool) (hDec : IsDecidable L encBits) :
    L ∉ Cslib.Circuits.Boolean.PPoly ↔
      ¬ (pi1TrueExtension T).ProvesSigma2 (circuitEasyForm L hDec) :=
  ⟨fun hnot hprov =>
    hnot ((circuitEasyForm_holds_iff_mem_PPoly L hDec).mp
      ((pi1TrueExtension T).sound_sigma2 _ hprov)),
    fun hUnprov hL =>
      hUnprov (pi1TrueExtension_provesSigma2_of_holds T
        ((circuitEasyForm_holds_iff_mem_PPoly L hDec).mpr hL))⟩

/-- A universal machine description paired with semantic totality `IsTotalGrowthDesc` in `ℕ`. -/
structure TotalGrowthDesc where
  /-- Universal machine description computing the growth function. -/
  desc : Universal.Desc
  /-- Semantic totality of `desc` in `ℕ`. -/
  total : IsTotalGrowthDesc desc

/-- The strictly increasing self-clocked growth function `H̃` of `H : TotalGrowthDesc`. -/
@[expose] noncomputable def TotalGrowthDesc.clockedGrowth
    (H : TotalGrowthDesc) : ℕ → ℕ :=
  Independence.clockedGrowth H.desc H.total

/-- Explicit proof-theoretic bridge hypothesis for the uniform `SAT` deduction step: for every `M`,
`T` proves `satBlockHardPi1 H.desc H.total M → ¬ levinSatForm` (in first-order `PA`/`ZFC`, this
obligation corresponds to internal provable totality of `H̃ ∘ H̃` and monotonicity of
`SAT.levinStage`, which is assumed here). -/
@[expose] def ArithDeductiveSystem.ProvesSatBlockImpliesHard (T : ArithDeductiveSystem)
    (H : TotalGrowthDesc) : Prop :=
  ∀ M : ℕ, T.ProvesPi1ImpPi2 (satBlockHardPi1 H.desc H.total M) levinSatForm

/-- Explicit proof-theoretic bridge hypothesis for the non-uniform circuit deduction step: for
every `M`, `T` proves `circuitBlockHardPi1 H.desc H.total L hDec M → ¬ circuitEasyForm L hDec`
(abstract bridge assumption without first-order `PA`/`ZFC` instantiation). -/
@[expose] def ArithDeductiveSystem.ProvesCircuitBlockImpliesHard (T : ArithDeductiveSystem)
    (H : TotalGrowthDesc) (L : Language Bool) (hDec : IsDecidable L encBits) : Prop :=
  ∀ M : ℕ, T.ProvesPi1ImpPi2 (circuitBlockHardPi1 H.desc H.total L hDec M)
    (circuitEasyForm L hDec)

/-- Conditional deductive step for `SAT` (after Ben-David and Halevi 1992, unrefereed Technion TR
714, and Aaronson 2003, Section 5, unrefereed survey column, locators not verified; abstract
conditional step assuming `hBridge : T.ProvesSatBlockImpliesHard H`, not the full first-order
`PA`/`ZFC` theorem; see `SAT_mem_blockIO_DTIME` for the unconditional algorithmic core): if `T`
satisfies `ProvesSatBlockImpliesHard H` and `pi1TrueExtension T` fails to prove `¬ levinSatForm`
(`ProvesPi2 levinSatForm`, i.e. `P ≠ NP`), then there exist `C` and a native Levin-search decider
`B ⊆ SAT` (zero false positives at any length) in
`DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1)))` agreeing with `SAT` on
infinitely many inhabited intervals `[H̃ k, H̃ (H̃ k)]` (so `SAT ∈ BlockInfinitelyOften ...`). -/
theorem SAT_mem_blockIO_DTIME_of_provesSatBlockImpliesHard
    (T : ArithDeductiveSystem) (H : TotalGrowthDesc)
    (hBridge : T.ProvesSatBlockImpliesHard H)
    (hUnprov : ¬ (pi1TrueExtension T).ProvesPi2 levinSatForm) :
    ∃ (C : ℕ) (B : Set (CNF ℕ)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1))) ∧
      (∀ M : ℕ, ∃ k ≥ M,
        M ≤ H.clockedGrowth k ∧
        (∃ φ : CNF ℕ, H.clockedGrowth k ≤ (encCNF φ).length ∧
          (encCNF φ).length ≤ H.clockedGrowth (H.clockedGrowth k)) ∧
        ∀ φ : CNF ℕ,
          H.clockedGrowth k ≤ (encCNF φ).length →
          (encCNF φ).length ≤ H.clockedGrowth (H.clockedGrowth k) →
          (φ ∈ SAT ↔ φ ∈ B)) ∧
      SAT ∈ BlockInfinitelyOften encCNF H.clockedGrowth
        (DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1)))) :=
  SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard H.desc H.total
    fun M hTrue => hUnprov ⟨satBlockHardPi1 H.desc H.total M, hTrue, hBridge M⟩

/-- Conditional deductive step for non-uniform Boolean circuits (after Ben-David and Halevi 1992,
unrefereed Technion TR 714, and Aaronson 2003, Section 5, unrefereed survey column, locators not
verified; abstract conditional step assuming `hBridge : T.ProvesCircuitBlockImpliesHard H L hDec`,
without first-order `PA`/`ZFC` instantiation): for any decidable language `L`, if `T`
satisfies `ProvesCircuitBlockImpliesHard H L hDec` and `pi1TrueExtension T` fails to prove
`¬ circuitEasyForm L hDec` (`ProvesPi2`, i.e. `L ∉ P/poly`), then on infinitely many massive
intervals `[H̃ k, H̃ (H̃ k)]`, every slice `L.slice n` has De Morgan circuit complexity at most
`slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n)`. -/
theorem circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard
    (T : ArithDeductiveSystem) (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits)
    (hBridge : T.ProvesCircuitBlockImpliesHard H L hDec)
    (hUnprov : ¬ (pi1TrueExtension T).ProvesPi2 (circuitEasyForm L hDec)) :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n →
      n ≤ H.clockedGrowth (H.clockedGrowth k) →
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (L.slice n)) ≤
        slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) := by
  intro M
  have hNot : ¬ Pi1True (circuitBlockHardPi1 H.desc H.total L hDec M) :=
    fun hTrue => hUnprov ⟨circuitBlockHardPi1 H.desc H.total L hDec M, hTrue, hBridge M⟩
  rw [pi1True_circuitBlockHardPi1_iff] at hNot
  push Not at hNot
  obtain ⟨k, hk, hall⟩ := hNot
  refine ⟨k, hk, fun n hlo hhi => ?_⟩
  have hle : Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (L.slice n)) ≤ k * (n + 1) ^ k :=
    hall n hlo hhi
  have hk_le : k ≤ slowInverse H.desc n :=
    Nat.le_of_lt ((lt_slowInverse_iff_clockedGrowth_le H.total).mpr hlo)
  exact hle.trans (Nat.mul_le_mul hk_le (Nat.pow_le_pow_right (Nat.succ_pos n) hk_le))

/-- Conditional deductive step phrasing `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`
directly in `BlockInfinitelyOften encBits H.clockedGrowth` on `Cslib.Circuits.Boolean.SIZE`
(abstract conditional step assuming `hBridge : T.ProvesCircuitBlockImpliesHard H L hDec`). -/
theorem circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard
    (T : ArithDeductiveSystem) (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits)
    (hBridge : T.ProvesCircuitBlockImpliesHard H L hDec)
    (hUnprov : ¬ (pi1TrueExtension T).ProvesPi2 (circuitEasyForm L hDec)) :
    (L : Set (List Bool)) ∈ BlockInfinitelyOften encBits H.clockedGrowth
      (Cslib.Circuits.Boolean.SIZE
        (fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)) := by
  classical
  let s : ℕ → ℕ := fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n)
  let B : Language Bool := Language.ofSlices fun n =>
    if Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (L.slice n)) ≤ s n
    then L.slice n else fun _ => false
  have hB_size : B ∈ Cslib.Circuits.Boolean.SIZE (fun n => s n + 1) := by
    intro n
    rw [Language.slice_ofSlices]
    split_ifs with h
    · exact h.trans (Nat.le_succ _)
    · exact (Cslib.Circuits.Synthesis.const false).complexity_le.trans (Nat.le_add_left 1 (s n))
  refine ⟨B, hB_size, fun M => ?_⟩
  obtain ⟨k, hk, hblk⟩ :=
    circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard T H L hDec hBridge hUnprov M
  have hsm := strictMono_clockedGrowth H.total
  have hMHk : M ≤ H.clockedGrowth k := hk.trans (hsm.id_le k)
  have hstep : H.clockedGrowth k ≤ H.clockedGrowth (H.clockedGrowth k) :=
    hsm.id_le (H.clockedGrowth k)
  let w₀ : List Bool := List.replicate (H.clockedGrowth k) false
  have hw₀ : (encBits w₀).length = H.clockedGrowth k := by simp [w₀]
  refine ⟨k, hk, hMHk, ⟨w₀, le_of_eq hw₀.symm, hw₀.symm ▸ hstep⟩, fun w hlo hhi => ?_⟩
  have hcmplx := hblk w.length hlo hhi
  have hslice : B.slice w.length = L.slice w.length := by
    rw [Language.slice_ofSlices, ite_eq_left hcmplx]
  have hw : List.ofFn (fun i : Fin w.length => w[i.val]) = w := by
    simp only [List.ofFn_getElem]
  have h1 : w ∈ L ↔ L.slice w.length (fun i : Fin w.length => w[i.val]) = true := by
    rw [Language.slice_eq_true_iff, hw]
  have h2 : w ∈ B ↔ B.slice w.length (fun i : Fin w.length => w[i.val]) = true := by
    rw [Language.slice_eq_true_iff, hw]
  exact (h1.trans (by rw [hslice])).trans h2.symm

/-! #### Natural Proofs largeness note and conditional usefulness incompatibility -/

/-- Auxiliary observation on [RazborovRudich1997]: for any language `L : Language Bool`, the
singleton slice property `fun n => {L.slice n}` has cardinality `1` at each `n` and therefore fails
`Cslib.Circuits.Boolean.NaturalProof.IsLarge`. -/
theorem not_isLarge_singleton_slices (L : Language Bool) :
    ¬ Cslib.Circuits.Boolean.NaturalProof.IsLarge (fun n => {L.slice n}) := by
  rintro ⟨c, hc⟩
  have hlt := PolynomiallyBounded.eventually_lt_two_pow (f := fun n => c * n) (by fun_prop)
  obtain ⟨n, h1, h2⟩ := (hc.and hlt).exists
  rw [Set.ncard_singleton, mul_one] at h1
  have hle : 2 ^ n ≤ c * n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  omega

/-- Conditional step on Natural Proofs usefulness across massive intervals (after Ben-David and
Halevi 1992, unrefereed Technion TR 714, locator not verified, and [RazborovRudich1997]; abstract
conditional step assuming `hBridge : T.ProvesCircuitBlockImpliesHard H L hDec`): if a
Boolean-function property `C` is useful against
`SIZE (fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)`, and
`pi1TrueExtension T` fails to prove `¬ circuitEasyForm L hDec`, then `L.slice n ∉ C n` across
infinitely many massive intervals `[H̃ k, H̃ (H̃ k)]`. -/
theorem not_eventually_mem_useful_of_provesCircuitBlockImpliesHard
    (T : ArithDeductiveSystem) (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits)
    (hBridge : T.ProvesCircuitBlockImpliesHard H L hDec)
    (hUnprov : ¬ (pi1TrueExtension T).ProvesPi2 (circuitEasyForm L hDec))
    {C : ∀ n, Set (Cslib.BooleanFunction n)}
    (hUse : Cslib.Circuits.Boolean.NaturalProof.IsUseful
      (Cslib.Circuits.Boolean.SIZE
        (fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)) C) :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n →
      n ≤ H.clockedGrowth (H.clockedGrowth k) →
      L.slice n ∉ C n := by
  have hev := hUse.eventually_lt_complexity (s := fun n =>
      slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)
    subset_rfl (fun _ => Nat.le_add_left 1 _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  intro M
  obtain ⟨k, hk, hblk⟩ :=
    circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard T H L hDec hBridge hUnprov (max M N₀)
  refine ⟨k, le_trans (le_max_left M N₀) hk, fun n hlo hhi hmem => ?_⟩
  have hn_ge : N₀ ≤ n :=
    le_trans (le_trans (le_max_right M N₀) hk)
      (le_trans ((strictMono_clockedGrowth H.total).id_le k) hlo)
  have hgt := hN₀ n hn_ge (L.slice n) hmem
  have hle := hblk n hlo hhi
  omega

/-! #### Toy deductive fragments and semantic non-vacuity witnesses -/

/-- A toy sound `ArithDeductiveSystem` fragment that is `Σ₁`-complete via semantic `ProvesNotPi1`
while proving only empty-table `Π₁⁰`/`Σ₂⁰` descriptions (`d.table = []`) and 1-step falsified `Π₂⁰`
sentences (`runBool s.desc (encProd encNat encNat (c, 0)) 1 = some false`). Note that this is a
minimal finite-table model of `ArithDeductiveSystem`, **not** a formalization of `PA`, `ZFC`, or an
r.e. first-order proof system, and `ProvesPi1ImpPi2` ignores its `Π₁⁰` premise. -/
@[expose] def sigma1CompleteFragment : ArithDeductiveSystem where
  ProvesPi1 d := d.table = []
  ProvesNotPi1 d := ¬ Pi1True d
  ProvesSigma2 s := s.desc.table = []
  ProvesPi2 s := ∀ c, Universal.runBool s.desc (encProd encNat encNat (c, 0)) 1 = some false
  ProvesPi1ImpSigma2 φ s := (∃ c, s.fiber c = φ) ∨ s.desc.table = []
  ProvesPi1ImpPi2 _ s :=
    ∀ c, Universal.runBool s.desc (encProd encNat encNat (c, 0)) 1 = some false
  sound_pi1 _ h := pi1True_of_table_eq_nil h
  sound_notPi1 _ h := h
  sound_sigma2 s h :=
    ⟨0, (s.pi1True_fiber_iff 0).mp (pi1True_of_table_eq_nil ((s.fiber_table_eq_nil_iff 0).mpr h))⟩
  sound_pi2 _ h c hc := hc 0 1 (h c)
  sound_pi1ImpSigma2 _ s h hφ :=
    h.elim (fun ⟨c, hc⟩ => ⟨c, (s.pi1True_fiber_iff c).mp (hc.symm ▸ hφ)⟩) fun hnil =>
      ⟨0, (s.pi1True_fiber_iff 0).mp
        (pi1True_of_table_eq_nil ((s.fiber_table_eq_nil_iff 0).mpr hnil))⟩
  sound_pi1ImpPi2 _ _ h _ c hc := hc 0 1 (h c)
  mp_sigma2 _ s hφ h :=
    h.elim (fun ⟨c, hc⟩ => (s.fiber_table_eq_nil_iff c).mp (hc.symm ▸ hφ)) id
  mp_pi2 _ _ _ h := h
  exists_intro _ c := Or.inl ⟨c, rfl⟩
  weaken_sigma2 _ _ h := Or.inr h
  weaken_pi2 _ _ h := h

/-- `sigma1CompleteFragment` satisfies `IsSigma1Complete`. -/
theorem sigma1CompleteFragment_isSigma1Complete : sigma1CompleteFragment.IsSigma1Complete :=
  fun _ h => h

/-- A **non-r.e. semantic** `ArithDeductiveSystem` fragment extending `sigma1CompleteFragment` by
closing `ProvesPi1ImpSigma2` and `ProvesPi1ImpPi2` under all semantically true implications from
non-empty-table `Π₁⁰` premises (`φ.table ≠ []`). Because `pi1NonEmptyTrue` is true and has a
non-empty table, `(pi1TrueExtension semanticImpFragment).ProvesPi2 s ↔ Pi2NegHolds s`
(`pi1TrueExtension_semanticImpFragment_provesPi2_iff`), so unprovability of `¬ s` in
`pi1TrueExtension semanticImpFragment` collapses semantically to `s.Holds`. -/
@[expose] def semanticImpFragment : ArithDeductiveSystem where
  ProvesPi1 d := d.table = []
  ProvesNotPi1 d := ¬ Pi1True d
  ProvesSigma2 s := s.desc.table = []
  ProvesPi2 s := ∀ c, Universal.runBool s.desc (encProd encNat encNat (c, 0)) 1 = some false
  ProvesPi1ImpSigma2 φ s :=
    (∃ c, s.fiber c = φ) ∨ s.desc.table = [] ∨ (φ.table ≠ [] ∧ (Pi1True φ → s.Holds))
  ProvesPi1ImpPi2 φ s :=
    (∀ c, Universal.runBool s.desc (encProd encNat encNat (c, 0)) 1 = some false) ∨
      (φ.table ≠ [] ∧ (Pi1True φ → Pi2NegHolds s))
  sound_pi1 _ h := pi1True_of_table_eq_nil h
  sound_notPi1 _ h := h
  sound_sigma2 s h :=
    ⟨0, (s.pi1True_fiber_iff 0).mp (pi1True_of_table_eq_nil ((s.fiber_table_eq_nil_iff 0).mpr h))⟩
  sound_pi2 _ h c hc := hc 0 1 (h c)
  sound_pi1ImpSigma2 _ s h hφ := by
    rcases h with ⟨c, hc⟩ | hnil | ⟨-, himp⟩
    · exact ⟨c, (s.pi1True_fiber_iff c).mp (hc.symm ▸ hφ)⟩
    · exact ⟨0, (s.pi1True_fiber_iff 0).mp
        (pi1True_of_table_eq_nil ((s.fiber_table_eq_nil_iff 0).mpr hnil))⟩
    · exact himp hφ
  sound_pi1ImpPi2 _ _ h hφ := by
    rcases h with h1 | ⟨-, himp⟩
    · exact fun c hc => hc 0 1 (h1 c)
    · exact himp hφ
  mp_sigma2 _ s hφ h := by
    rcases h with ⟨c, hc⟩ | h2 | ⟨hne, -⟩
    · exact (s.fiber_table_eq_nil_iff c).mp (hc.symm ▸ hφ)
    · exact h2
    · exact absurd hφ hne
  mp_pi2 _ _ hφ h := by
    rcases h with h1 | ⟨hne, -⟩
    · exact h1
    · exact absurd hφ hne
  exists_intro _ c := Or.inl ⟨c, rfl⟩
  weaken_sigma2 _ _ h := Or.inr (Or.inl h)
  weaken_pi2 _ _ h := Or.inl h

/-- Exact semantic collapse of `pi1TrueExtension semanticImpFragment` on `Π₂⁰` sentences:
`(pi1TrueExtension semanticImpFragment).ProvesPi2 s ↔ Pi2NegHolds s`. -/
theorem pi1TrueExtension_semanticImpFragment_provesPi2_iff (s : Sigma2Form) :
    (pi1TrueExtension semanticImpFragment).ProvesPi2 s ↔ Pi2NegHolds s :=
  ⟨(pi1TrueExtension semanticImpFragment).sound_pi2 s,
    fun h => ⟨pi1NonEmptyTrue, pi1True_pi1NonEmptyTrue,
      Or.inr ⟨pi1NonEmptyTrue_table_ne_nil, fun _ => h⟩⟩⟩

private theorem semanticImpFragment_provesPi1ImpPi2_of_ne_nil {φ : Pi1Form} {s : Sigma2Form}
    (hne : φ.table ≠ []) (himp : Pi1True φ → Pi2NegHolds s) :
    semanticImpFragment.ProvesPi1ImpPi2 φ s :=
  Or.inr ⟨hne, himp⟩

/-- Semantic witness: `semanticImpFragment` satisfies `ProvesSatBlockImpliesHard H` for every
`H : TotalGrowthDesc`. -/
theorem semanticImpFragment_provesSatBlockImpliesHard
    (H : TotalGrowthDesc) :
    semanticImpFragment.ProvesSatBlockImpliesHard H :=
  fun M => semanticImpFragment_provesPi1ImpPi2_of_ne_nil
    (satBlockHardPi1_table_ne_nil H.desc H.total M)
    (pi2NegHolds_levinSatForm_of_pi1True_satBlockHard H.desc H.total M)

/-- Semantic witness: `semanticImpFragment` satisfies `ProvesCircuitBlockImpliesHard H L hDec` for
every `H : TotalGrowthDesc` and decidable language `L`. -/
theorem semanticImpFragment_provesCircuitBlockImpliesHard
    (H : TotalGrowthDesc) (L : Language Bool)
    (hDec : IsDecidable L encBits) :
    semanticImpFragment.ProvesCircuitBlockImpliesHard H L hDec :=
  fun M => semanticImpFragment_provesPi1ImpPi2_of_ne_nil
    (circuitBlockHardPi1_table_ne_nil H.desc H.total L hDec M)
    (pi2NegHolds_circuitEasyForm_of_pi1True_circuitBlockHard H.desc H.total L hDec M)

/-! ### Part 6: Toy-fragment separation, Gödelian padded deciders, and diagonal separations -/

/-- Abstract separation on `ArithDeductiveSystem`: the toy `table = []` fragment
`sigma1CompleteFragment` satisfies `IsSigma1Complete` yet fails to prove a true uniform `Σ₂⁰`
sentence `S` (`S.Holds`) that becomes provable in `pi1TrueExtension sigma1CompleteFragment` (this
witnesses separation on the abstract `ArithDeductiveSystem` interface via `sigma1CompleteFragment`,
not on `PA`, `ZFC`, or an r.e. proof system). -/
theorem exists_sigma1Complete_unprovable_true_Sigma2 :
    ∃ (T : ArithDeductiveSystem) (S : Sigma2Form),
      T.IsSigma1Complete ∧ S.Holds ∧ ¬ T.ProvesSigma2 S ∧ (pi1TrueExtension T).ProvesSigma2 S := by
  let S : Sigma2Form := ⟨pi1NonEmptyTrue⟩
  have hHolds : S.Holds := ⟨0, fun n t => not_runBool_pi1NonEmptyTrue_false _ t⟩
  refine ⟨sigma1CompleteFragment, S, sigma1CompleteFragment_isSigma1Complete, hHolds,
    pi1NonEmptyTrue_table_ne_nil,
    pi1TrueExtension_provesSigma2_of_holds sigma1CompleteFragment hHolds⟩

/-- Bounded contradiction search up to length `n`: returns `true` iff some `m < n` refutes `d_con`
within `n` steps. -/
@[expose] def hasBoundedRefutation (d_con : Pi1Form) (n : ℕ) : Bool :=
  (List.range n).any fun m => decide (Universal.runBool d_con (encNat m) n = some false)

/-- Characterization of `hasBoundedRefutation d_con n = true`. -/
theorem hasBoundedRefutation_eq_true_iff {d_con : Pi1Form} {n : ℕ} :
    hasBoundedRefutation d_con n = true ↔
      ∃ m < n, Universal.runBool d_con (encNat m) n = some false := by
  simp only [hasBoundedRefutation, List.any_eq_true, List.mem_range, decide_eq_true_eq]

/-- `hasBoundedRefutation d_con` is computable in polynomial time on unary lengths `encUnary`. -/
theorem computableInPolyTime_hasBoundedRefutation (d_con : Pi1Form) :
    ComputableInPolyTime (hasBoundedRefutation d_con) encUnary encBool := by
  have _ : ComputableInPolyTime
      (fun q : ℕ × ℕ => Universal.runBool d_con (encNat q.2) q.1)
      (encProd encUnary encUnary) (encOption encBool) :=
    Universal.computableInPolyTime_runBool (.const d_con)
      (encoding_comp (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.2)
        (encProd encUnary encUnary) encNat)) (by polytime)
  polytime [hasBoundedRefutation]

/-- Gödelian padded decider (after Hartmanis and Hopcroft 1976, unrefereed *SIGACT News* article,
and Aaronson 2003, unrefereed survey column; locators not verified): runs `f x`, flipping the
answer whenever `d_con` outputs `[false]` within `|x|` steps on some input `m < |x|`. -/
@[expose] def godelPaddedFun (d_con : Pi1Form) (f : List Bool → Bool) (x : List Bool) : Bool :=
  if hasBoundedRefutation d_con x.length then !f x else f x

/-- If `f` is polynomial-time on `encBits`, then `godelPaddedFun d_con f` is polynomial-time on
`encBits` for every `d_con : Pi1Form`. -/
theorem computableInPolyTime_godelPaddedFun (d_con : Pi1Form) {f : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBool) :
    ComputableInPolyTime (godelPaddedFun d_con f) encBits encBool := by
  have _ := computableInPolyTime_hasBoundedRefutation d_con
  polytime [godelPaddedFun]

/-- For any set `A : Set (List Bool)`, Boolean function `f : List Bool → Bool` deciding `A`
(`∀ x, x ∈ A ↔ f x = true`), and machine description `d_con : Pi1Form`, `godelPaddedFun d_con f`
decides `A` on all inputs if and only if `Pi1True d_con` holds (see
`computableInPolyTime_godelPaddedFun` and `godelPaddedMachine_decides_in_P_and_implies_con` for
polynomial-time complexity). -/
theorem godelPaddedFun_decides_iff_pi1True (d_con : Pi1Form) {A : Set (List Bool)}
    {f : List Bool → Bool} (hA : ∀ x, x ∈ A ↔ f x = true) :
    (∀ x, x ∈ A ↔ godelPaddedFun d_con f x = true) ↔ Pi1True d_con := by
  constructor
  · intro hdec m t hfalse
    let n := max (m + 1) t
    let x := List.replicate n false
    have hrun : Universal.runBool d_con (encNat m) n = some false :=
      runBool_mono (le_max_right (m + 1) t) hfalse
    have href : hasBoundedRefutation d_con x.length = true := by
      rw [hasBoundedRefutation_eq_true_iff]
      exact ⟨m, by simp [x, n], by simpa [x] using hrun⟩
    have h1 := (hA x).symm.trans (hdec x)
    simp only [godelPaddedFun, href, ↓reduceIte] at h1
    cases hfx : f x <;> simp [hfx] at h1
  · intro hcon x
    have href : hasBoundedRefutation d_con x.length = false := by
      rw [Bool.eq_false_iff, ne_eq, hasBoundedRefutation_eq_true_iff]
      rintro ⟨m, -, hfalse⟩
      exact hcon m x.length hfalse
    simp only [godelPaddedFun, href, Bool.false_eq_true, ↓reduceIte]
    exact hA x

/-- Packaging of `godelPaddedFun` for any `A ∈ P encBits` and `d_con : Pi1Form`: there exists a
polynomial-time `MultiTapeTM` Boolean function `g` that decides `A` on all inputs iff
`Pi1True d_con`. -/
theorem godelPaddedMachine_decides_in_P_and_implies_con (d_con : Pi1Form)
    {A : Set (List Bool)} (hA : A ∈ P encBits) :
    ∃ g : List Bool → Bool,
      ComputableInPolyTime g encBits encBool ∧
      ((∀ x, x ∈ A ↔ g x = true) ↔ Pi1True d_con) := by
  obtain ⟨f, hf, hspec⟩ := mem_P.mp hA
  exact ⟨godelPaddedFun d_con f, computableInPolyTime_godelPaddedFun d_con hf,
    godelPaddedFun_decides_iff_pi1True d_con hspec⟩

/-! #### Exponential diagonal non-membership in `BlockInfinitelyOften` -/

private theorem mul_succ_le_two_pow_of_five_le : ∀ q : ℕ, 5 ≤ q → q * (q + 1) ≤ 2 ^ q
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | q + 6, _ => by
    have ih := mul_succ_le_two_pow_of_five_le (q + 5) (by omega)
    have hstep : (q + 6) * (q + 7) ≤ 2 * ((q + 5) * (q + 6)) := by nlinarith
    calc (q + 6) * (q + 7) ≤ 2 * ((q + 5) * (q + 6)) := hstep
      _ ≤ 2 * 2 ^ (q + 5) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (q + 6) := by rw [Nat.mul_comm, ← Nat.pow_succ]

private theorem pow_dominated_by_two_pow_of_quad_le {n C k c₁ c₂ : ℕ}
    (hn : 16 * (C * (k + 2) + c₁ + c₂ + 2) ^ 2 ≤ n) :
    c₁ * (n + 1) ^ (C * (k + 2)) + c₂ ≤ 2 ^ n := by
  let e := C * (k + 2) + c₁ + c₂ + 2
  have he2 : 2 ≤ e := by dsimp only [e]; omega
  let q := n / (2 * e)
  have h2e_pos : 0 < 2 * e := by omega
  have hq_mul : 2 * e * q ≤ n := Nat.mul_div_le n (2 * e)
  have hq_lt : n < 2 * e * (q + 1) := by
    have hdiv := Nat.lt_div_mul_add (a := n) h2e_pos
    dsimp only [q]
    nlinarith
  have hq_ge : 8 * e ≤ q := by
    have hmul : (2 * e) * (8 * e) ≤ n := by
      have : (2 * e) * (8 * e) = 16 * e ^ 2 := by ring
      rw [this]
      exact hn
    exact (Nat.le_div_iff_mul_le h2e_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hq5 : 5 ≤ q := by omega
  have hn1 : n + 1 ≤ 2 ^ q := by
    have h1 : n + 1 ≤ 2 * e * (q + 1) := by omega
    have h2 : 2 * e * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right _ (by omega)
    exact (h1.trans h2).trans (mul_succ_le_two_pow_of_five_le q hq5)
  have hpow : (n + 1) ^ (C * (k + 2)) ≤ 2 ^ (q * e) := by
    calc (n + 1) ^ (C * (k + 2)) ≤ (n + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      _ ≤ (2 ^ q) ^ e := Nat.pow_le_pow_left hn1 e
      _ = 2 ^ (q * e) := by rw [← pow_mul]
  have hcoef : c₁ + c₂ ≤ 2 ^ (q * e) := by
    have h1 : c₁ + c₂ ≤ e := by dsimp only [e]; omega
    have h2 : e ≤ q * e := Nat.le_mul_of_pos_left e (by omega)
    exact (h1.trans h2).trans Nat.lt_two_pow_self.le
  have hpos : 1 ≤ (n + 1) ^ (C * (k + 2)) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc c₁ * (n + 1) ^ (C * (k + 2)) + c₂
      ≤ (c₁ + c₂) * (n + 1) ^ (C * (k + 2)) := by nlinarith
    _ ≤ 2 ^ (q * e) * 2 ^ (q * e) := Nat.mul_le_mul hcoef hpow
    _ = 2 ^ (2 * e * q) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hq_mul

/-- The canonical exponential-time diagonal language `{x | diagonal x = true} ∈ EXP \ P` lies
outside `BlockInfinitelyOften encBits (clockedGrowth d_H htot)` of
`DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))` for every `C : ℕ` whenever
`2 ^ k ≤ clockedGrowth d_H htot k`. -/
theorem diagonal_notMem_blockIO_DTIME {d_H : Universal.Desc} (htot : IsTotalGrowthDesc d_H)
    (hexp : ∀ k, 2 ^ k ≤ clockedGrowth d_H htot k) (C : ℕ) :
    {x | diagonal x = true} ∉ BlockInfinitelyOften encBits (clockedGrowth d_H htot)
      (DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  rintro ⟨B, ⟨c₁, c₂, hB⟩, hblk⟩
  obtain ⟨g, ⟨kM, State, hfinS, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hB
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let code := Universal.eDesc (Universal.desc eS Universal.eBit tm)
  have hev := PolynomiallyBounded.eventually_lt_two_pow
    (f := fun k => 16 * (C * (k + 2) + c₁ + c₂ + 2) ^ 2) (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
  let M := max M₁ (2 * code.length + 1)
  obtain ⟨k, hk, -, -, hagree⟩ := hblk M
  let n := clockedGrowth d_H htot k
  have hn_ge_pow : 2 ^ k ≤ n := hexp k
  have hk1 : M₁ ≤ k := le_trans (le_max_left _ _) hk
  have hn_quad : 16 * (C * (k + 2) + c₁ + c₂ + 2) ^ 2 ≤ n :=
    le_trans (hM₁ k hk1).le hn_ge_pow
  have hcode_le : 2 * code.length + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) hk) (Nat.lt_two_pow_self.le.trans hn_ge_pow)
  let pad := List.replicate (n - (2 * code.length + 1)) false
  let x := delimit code ++ pad
  have hx_len : x.length = n := by
    simp only [x, pad, List.length_append, length_delimit, List.length_replicate]
    omega
  have hinv : slowInverse d_H x.length = k + 1 := by
    rw [hx_len]
    exact slowInverse_clockedGrowth htot k
  have htime : c₁ * (x.length + 1) ^ (C * (slowInverse d_H x.length + 1)) + c₂ ≤ 2 ^ x.length := by
    rw [hinv, hx_len]
    exact pow_dominated_by_two_pow_of_quad_le hn_quad
  obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le htime
  have hdiag := diagonal_desc eS tm pad hhalt hout
  have hstep : clockedGrowth d_H htot k ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) :=
    (strictMono_clockedGrowth htot).monotone ((strictMono_clockedGrowth htot).id_le k)
  have hmem := hagree x (le_of_eq hx_len.symm) (hx_len.symm ▸ hstep)
  have hgx := hg x
  change diagonal x = true ↔ x ∈ B at hmem
  rw [show diagonal x = !g x from hdiag, hgx] at hmem
  cases h : g x <;> simp [h] at hmem

/-- Uniform binary Boolean checker for `{x | diagonal x = true} ∈ P encBits`: at `p = (c, 0)`
returns `true` (avoiding 1-step refutation at `0`), and at `p = (c, m + 1)` tests whether the
machine decoded from `Ladner.word c` decides `diagonal` on `Ladner.word m` within
`c * (|x| + 1) ^ c` steps. -/
def diagPolyCheck (p : ℕ × ℕ) : Bool :=
  match p.2 with
  | 0 => true
  | m + 1 =>
    let x := Ladner.word m
    let d := Universal.decodeDesc (undelimit (Ladner.word p.1))
    Universal.runBool d x (p.1 * (x.length + 1) ^ p.1) == some (diagonal x)

/-- At `n = 0`, `diagPolyCheck (c, 0) = true` for every `c : ℕ`. -/
@[simp]
theorem diagPolyCheck_zero (c : ℕ) : diagPolyCheck (c, 0) = true := by rfl

private theorem isComputable_diagPolyCheck :
    IsComputable diagPolyCheck (encProd encNat encNat) encBool := by
  let encU := encProd encUnary encUnary
  have htoU : IsComputable (id : ℕ × ℕ → ℕ × ℕ) (encProd encNat encNat) encU := by
    have hp := (isComputable_natToUnary.comp (fst encNat encNat).isComputable).prod (enc := encU)
      (isComputable_natToUnary.comp (snd encNat encNat).isComputable)
    have hid : (fun a : ℕ × ℕ => (((fun n => n) ∘ fun p : ℕ × ℕ => p.1) a,
        ((fun n => n) ∘ fun p : ℕ × ℕ => p.2) a)) = id := funext fun ⟨_, _⟩ => rfl
    rwa [hid] at hp
  have hdiag : IsComputable diagonal encBits encBool :=
    let ⟨_, h, _⟩ := computableInO_diagonal
    h.isComputable
  have _ := Ladner.computableInPolyTime_word
  have _ := Universal.descDecoder.computableInPolyTime
  have hx : ComputableInPolyTime (fun p : ℕ × ℕ => Ladner.word (p.2 - 1)) encU encBits := by
    polytime
  have hd : ComputableInPolyTime
      (fun p : ℕ × ℕ => Universal.decodeDesc (undelimit (Ladner.word p.1)))
      encU Universal.eDesc := by
    polytime
  have hbudBin : ComputableInPolyTime
      (fun p : ℕ × ℕ => p.1 * ((Ladner.word (p.2 - 1)).length + 1) ^ p.1) encU encNat := by
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => (Ladner.word (p.2 - 1)).length + 1)
        encU encNat := by polytime
    polytime
  have hbud : IsComputable
      (fun p : ℕ × ℕ => p.1 * ((Ladner.word (p.2 - 1)).length + 1) ^ p.1) encU encUnary :=
    isComputable_natToUnary.comp hbudBin.isComputable
  let encRun := encProd Universal.eDesc (encProd encBits encUnary)
  have hrun : IsComputable
      (fun p : ℕ × ℕ => Universal.runBool (Universal.decodeDesc (undelimit (Ladner.word p.1)))
        (Ladner.word (p.2 - 1)) (p.1 * ((Ladner.word (p.2 - 1)).length + 1) ^ p.1))
      encU (encOption encBool) := by
    have hpolyRun : ComputableInPolyTime
        (fun r : Universal.Desc × List Bool × ℕ => Universal.runBool r.1 r.2.1 r.2.2)
        encRun (encOption encBool) :=
      Universal.computableInPolyTime_runBool (by polytime) (by polytime) (by polytime)
    simpa only [Function.comp_def] using
      hpolyRun.isComputable.comp (hd.isComputable.prod (enc := encRun)
        (hx.isComputable.prod (enc := encProd encBits encUnary) hbud))
  have hrhs : IsComputable (fun p : ℕ × ℕ => some (diagonal (Ladner.word (p.2 - 1))))
      encU (encOption encBool) := by
    simpa only [Function.comp_def] using
      (optionSome encBool).isComputable.comp (hdiag.comp hx.isComputable)
  have heq_m : IsComputable
      (fun p : ℕ × ℕ => decide
        (Universal.runBool (Universal.decodeDesc (undelimit (Ladner.word p.1)))
          (Ladner.word (p.2 - 1)) (p.1 * ((Ladner.word (p.2 - 1)).length + 1) ^ p.1) =
          some (diagonal (Ladner.word (p.2 - 1))))) encU encBool := by
    simpa only [Function.comp_def] using
      (by polytime : ComputableInPolyTime (fun p : Option Bool × Option Bool => decide (p.1 = p.2))
        (encProd (encOption encBool) (encOption encBool)) encBool).isComputable.comp
          (hrun.prod (enc := encProd (encOption encBool) (encOption encBool)) hrhs)
  have hzero : IsComputable (fun p : ℕ × ℕ => decide (p.2 = 0)) encU encBool :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
      encU encBool).isComputable
  have hU : IsComputable diagPolyCheck encU encBool := by
    have heq : diagPolyCheck = fun p =>
        if decide (p.2 = 0) then true
        else decide (Universal.runBool (Universal.decodeDesc (undelimit (Ladner.word p.1)))
          (Ladner.word (p.2 - 1)) (p.1 * ((Ladner.word (p.2 - 1)).length + 1) ^ p.1) =
          some (diagonal (Ladner.word (p.2 - 1)))) := by
      funext ⟨c, n⟩
      cases n with
      | zero => rfl
      | succ m =>
        have hif : decide ((c, m + 1).2 = 0) = false := rfl
        simp only [diagPolyCheck, hif, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)
    rw [heq]
    exact IsComputable.ite hzero (ComputableInPolyTime.const true).isComputable heq_m
  simpa only [Function.comp_id] using hU.comp htoU

/-- For each machine index `c : ℕ`, `∀ n, diagPolyCheck (c, n) = true` holds iff the machine
decoded from `Ladner.word c` decides `diagonal` on all inputs `x` within `c * (|x| + 1) ^ c` steps.
-/
theorem forall_diagPolyCheck_eq_true_iff (c : ℕ) :
    (∀ n : ℕ, diagPolyCheck (c, n) = true) ↔
      ∀ x : List Bool,
        Universal.runBool (Universal.decodeDesc (undelimit (Ladner.word c))) x
          (c * (x.length + 1) ^ c) = some (diagonal x) := by
  constructor
  · intro hall x
    have hm := hall (Ladner.index x + 1)
    simpa only [diagPolyCheck, Ladner.word_index, beq_iff_eq] using hm
  · intro hx n
    cases n with
    | zero => rfl
    | succ m => simpa only [diagPolyCheck, beq_iff_eq] using hx (Ladner.word m)

/-- Uniform machine-grounded `Σ₂⁰` sentence asserting `{x | diagonal x = true} ∈ P encBits`:
compiled from `diagPolyCheck` via `exists_sigma2Form_ne_nil_of_isComputable`, retaining pointwise
`Universal.runBool` soundness and eventual completeness. -/
noncomputable def diagEasyForm : Sigma2Form :=
  (exists_sigma2Form_ne_nil_of_isComputable isComputable_diagPolyCheck).choose

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `diagEasyForm.desc` against `diagPolyCheck`. -/
theorem runBool_diagEasyForm_spec :
    diagEasyForm.desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) diagEasyForm.desc diagPolyCheck := by
  have h := (exists_sigma2Form_ne_nil_of_isComputable isComputable_diagPolyCheck).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Uniform `Σ₂⁰` characterization of `{x | diagonal x = true} ∈ P encBits` (both sides false since
`diagonal ∉ P encBits`). -/
theorem diagEasyForm_holds_iff_mem_P :
    diagEasyForm.Holds ↔ {x | diagonal x = true} ∈ P encBits := by
  constructor
  · rintro ⟨c, hc⟩
    have hfib :=
      (exists_sigma2Form_ne_nil_of_isComputable isComputable_diagPolyCheck).choose_spec.2.2.2.1 c
    have hspec := (forall_diagPolyCheck_eq_true_iff c).mp (hfib.mp hc)
    let d := Universal.decodeDesc (undelimit (Ladner.word c))
    let f : List Bool → Bool := fun x =>
      (Universal.runBool d x (c * (x.length + 1) ^ c)).getD false
    refine mem_P.mpr ⟨f, ?_, fun x => ?_⟩
    · have hrun : ComputableInPolyTime
          (fun x : List Bool => Universal.runBool d x (c * (x.length + 1) ^ c))
          encBits (encOption encBool) :=
        Universal.computableInPolyTime_runBool (.const d) id'
          (unary_mul' (.const c) ((unary_pow c).comp (unary_add' length_bits (.const 1))))
      exact optionGetDWithInput hrun (.const false)
    · simp only [Set.mem_ofPred_eq, f]
      rw [hspec x]
      rfl
  · intro hmem
    exact absurd hmem diagonal_notMem_P

/-- Combined diagonal separation and toy-fragment unprovability: for an exponential total growth
description `d_H`, `{x | diagonal x = true} ∈ EXP \ P` lies outside
`BlockInfinitelyOften encBits (clockedGrowth d_H htot) (DTIME ...)` for every `C : ℕ`, while the
toy `table = []` fragment `sigma1CompleteFragment` fails to prove `¬ diagEasyForm` (`ProvesPi2
diagEasyForm`). Note that `sigma1CompleteFragment` is a finite-table toy fragment (not `PA`/`ZFC`),
ignores its `Π₁⁰` premise so `pi1TrueExtension sigma1CompleteFragment` also fails to prove
`¬ diagEasyForm` (satisfying no block-to-hardness bridge), and the language separated here is
`diagonal` rather than `SAT` (contrast Ben-David and Halevi 1992, unrefereed Technion TR 714,
locator not verified). -/
theorem sigma1CompleteFragment_unprovable_diagEasyForm_notMem_blockIO :
    ∃ (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H),
      {x | diagonal x = true} ∈ EXP encBits ∧
      {x | diagonal x = true} ∉ P encBits ∧
      (Pi2NegHolds diagEasyForm ↔ {x | diagonal x = true} ∉ P encBits) ∧
      sigma1CompleteFragment.IsSigma1Complete ∧
      ¬ sigma1CompleteFragment.ProvesPi2 diagEasyForm ∧
      ¬ (pi1TrueExtension sigma1CompleteFragment).ProvesPi2 diagEasyForm ∧
      ∀ C : ℕ, {x | diagonal x = true} ∉ BlockInfinitelyOften encBits (clockedGrowth d_H htot)
        (DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  obtain ⟨d_H, htot, hexp⟩ := exists_expGrowthDesc
  have hnot0 : Universal.runBool diagEasyForm.desc (encProd encNat encNat (0, 0)) 1 ≠
      some false := by
    intro hfalse
    have hEq := runBool_diagEasyForm_spec.2.1 (0, 0) 1 false hfalse
    simp [diagPolyCheck] at hEq
  have hunprov : ¬ sigma1CompleteFragment.ProvesPi2 diagEasyForm :=
    fun hprov => hnot0 (hprov 0)
  have hunprov_ext : ¬ (pi1TrueExtension sigma1CompleteFragment).ProvesPi2 diagEasyForm :=
    fun ⟨_, _, himp⟩ => hnot0 (himp 0)
  exact ⟨d_H, htot, setOf_diagonal_mem_EXP, diagonal_notMem_P,
    not_exists.symm.trans (not_congr diagEasyForm_holds_iff_mem_P),
    sigma1CompleteFragment_isSigma1Complete, hunprov, hunprov_ext,
    fun C => diagonal_notMem_blockIO_DTIME htot (fun k => by have := hexp k; omega) C⟩

/-! #### Unconditional sparse-spike `BlockInfinitelyOften(P) \ DTIME(2 ^ (n / 4))` separation -/

/-- Disjoint anchor sequence for the sparse-spike ("Jekyll-and-Hyde") construction: `a 0 = 0`,
`a (j + 1) = H (H (a j)) + 2`. -/
@[expose] def jekyllAnchor (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => H (H (jekyllAnchor H j)) + 2

/-- Diagonal spike immediately following the `j`-th massive interval `[H (a j), H (H (a j))]`. -/
@[expose] def jekyllSpike (H : ℕ → ℕ) (j : ℕ) : ℕ :=
  H (H (jekyllAnchor H j)) + 1

/-- `jekyllAnchor H` is strictly increasing whenever `H` is strictly increasing. -/
theorem strictMono_jekyllAnchor {H : ℕ → ℕ} (hInc : StrictMono H) :
    StrictMono (jekyllAnchor H) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h1 : jekyllAnchor H j ≤ H (jekyllAnchor H j) := hInc.id_le _
  have h2 : H (jekyllAnchor H j) ≤ H (H (jekyllAnchor H j)) := hInc.id_le _
  simp only [jekyllAnchor]
  omega

/-- `jekyllSpike H` is strictly increasing whenever `H` is strictly increasing. -/
theorem strictMono_jekyllSpike {H : ℕ → ℕ} (hInc : StrictMono H) :
    StrictMono (jekyllSpike H) :=
  fun _ _ hlt => Nat.add_lt_add_right (hInc (hInc (strictMono_jekyllAnchor hInc hlt))) 1

/-- Every spike `jekyllSpike H i` lies strictly outside every massive interval
`[H (jekyllAnchor H j), H (H (jekyllAnchor H j))]`. -/
theorem jekyllSpike_notMem_interval {H : ℕ → ℕ} (hInc : StrictMono H) (i j : ℕ) :
    ¬ (H (jekyllAnchor H j) ≤ jekyllSpike H i ∧ jekyllSpike H i ≤ H (H (jekyllAnchor H j))) := by
  rintro ⟨hlo, hhi⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsucc : jekyllAnchor H (i + 1) ≤ jekyllAnchor H j :=
      (strictMono_jekyllAnchor hInc).monotone (Nat.succ_le_of_lt hlt)
    have hHj : jekyllAnchor H j ≤ H (jekyllAnchor H j) := hInc.id_le _
    simp only [jekyllSpike, jekyllAnchor] at hlo hsucc
    omega
  · simp only [jekyllSpike] at hhi
    omega
  · have hlt_spike : H (H (jekyllAnchor H j)) < jekyllSpike H i := by
      have h1 : H (H (jekyllAnchor H j)) < jekyllSpike H j := Nat.lt_succ_self _
      exact lt_trans h1 (strictMono_jekyllSpike hInc hgt)
    omega

/-- Sparse-spike ("Jekyll-and-Hyde") separation language for `H` (after Aaronson 2003, Section 5,
unrefereed survey column; locator not verified): coincides with `timeDiagonal (2 ^ ·)` on the
isolated diagonal spikes `jekyllSpike H j` and is empty on all other lengths (in particular on
every massive interval `[H (jekyllAnchor H j), H (H (jekyllAnchor H j))]`). -/
@[expose] def jekyllHydeLanguage (H : ℕ → ℕ) : Set (List Bool) :=
  {x | (∃ j, x.length = jekyllSpike H j) ∧ timeDiagonal (fun n => 2 ^ n) x = true}

/-- `jekyllHydeLanguage H` belongs to `BlockInfinitelyOften encBits H (P encBits)` for every
strictly increasing `H` (matching `∅ ∈ P encBits` on infinitely many inhabited intervals). -/
theorem jekyllHydeLanguage_mem_blockIO_P {H : ℕ → ℕ} (hInc : StrictMono H) :
    jekyllHydeLanguage H ∈ BlockInfinitelyOften encBits H (P encBits) := by
  have hempty : (∅ : Set (List Bool)) ∈ P encBits :=
    mem_P.mpr ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  refine ⟨∅, hempty, fun M => ?_⟩
  let k := jekyllAnchor H M
  have hk : M ≤ k := (strictMono_jekyllAnchor hInc).id_le M
  have hMHk : M ≤ H k := hk.trans (hInc.id_le k)
  have hstep : H k ≤ H (H k) := hInc.id_le (H k)
  let w₀ : List Bool := List.replicate (H k) false
  have hw₀ : (encBits w₀).length = H k := by simp [w₀]
  refine ⟨k, hk, hMHk, ⟨w₀, le_of_eq hw₀.symm, hw₀.symm ▸ hstep⟩, fun x hlo hhi => ?_⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, hi⟩, -⟩
  exact jekyllSpike_notMem_interval hInc i M ⟨hi ▸ hlo, hi ▸ hhi⟩

private theorem linear_two_pow_quarter_le {c₁ c₂ n : ℕ}
    (hn : 4 * (c₁ + c₂ + 2) ≤ n) :
    c₁ * 2 ^ (n / 4) + c₂ ≤ 2 ^ n := by
  have hrem : c₁ + c₂ + 2 ≤ n - n / 4 := by omega
  have h1 : c₁ + c₂ ≤ 2 ^ (n - n / 4) :=
    (by omega : c₁ + c₂ ≤ c₁ + c₂ + 2).trans (hrem.trans Nat.lt_two_pow_self.le)
  have hpos : 1 ≤ 2 ^ (n / 4) := Nat.one_le_two_pow
  calc c₁ * 2 ^ (n / 4) + c₂ ≤ (c₁ + c₂) * 2 ^ (n / 4) := by nlinarith
    _ ≤ 2 ^ (n - n / 4) * 2 ^ (n / 4) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self n 4)]

/-- `jekyllHydeLanguage H` lies outside `DTIME encBits (fun n => 2 ^ (n / 4))` for every strictly
increasing `H`. -/
theorem jekyllHydeLanguage_notMem_DTIME {H : ℕ → ℕ} (hInc : StrictMono H) :
    jekyllHydeLanguage H ∉ DTIME encBits (fun n => 2 ^ (n / 4)) := by
  rintro ⟨c₁, c₂, hA⟩
  obtain ⟨g, ⟨kM, State, hfinS, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hA
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let code := Universal.eDesc (Universal.desc eS Universal.eBit tm)
  let N := max (2 * code.length + 1 + 2 ^ code.length) (4 * (c₁ + c₂ + 2))
  let j := N
  let n := jekyllSpike H j
  have hn_ge : N ≤ n := (strictMono_jekyllSpike hInc).id_le N
  have hbase : 2 * code.length + 1 ≤ n :=
    le_trans (Nat.le_add_right _ _) (le_trans (le_max_left _ _) hn_ge)
  have hcode : 2 ^ code.length ≤ n :=
    le_trans (Nat.le_add_left _ _) (le_trans (le_max_left _ _) hn_ge)
  let pad := List.replicate (n - (2 * code.length + 1)) false
  let x := delimit code ++ pad
  have hlen : x.length = n := by
    simp only [x, pad, List.length_append, length_delimit, List.length_replicate]
    omega
  have hshort : Diagonal.shortDesc x = true := by
    simp only [Diagonal.shortDesc, x, undelimit_delimit_append, hlen, decide_eq_true_eq]
    exact hcode
  have htime : c₁ * 2 ^ (x.length / 4) + c₂ ≤ 2 ^ x.length := by
    rw [hlen]
    exact linear_two_pow_quarter_le (le_trans (le_max_right _ _) hn_ge)
  obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le htime
  have hd := clockedDiagonal_desc eS tm pad (fun m => 2 ^ m) hhalt hout
  have hgx := hg x
  have hmem : x ∈ jekyllHydeLanguage H ↔ timeDiagonal (fun m => 2 ^ m) x = true := by
    simp only [jekyllHydeLanguage, Set.mem_ofPred_eq]
    exact and_iff_right ⟨j, hlen⟩
  rw [hmem, timeDiagonal, ite_eq_left hshort, hd] at hgx
  cases h : g x <;> simp [h] at hgx

/-- Unconditional separation `BlockInfinitelyOften encBits H (P encBits) \ DTIME(2 ^ (n / 4))`
(after Aaronson 2003, Section 5, unrefereed survey column; locator not verified): for every
strictly increasing `H : ℕ → ℕ`, `jekyllHydeLanguage H` belongs to
`BlockInfinitelyOften encBits H (P encBits)` yet lies outside
`DTIME encBits (fun n => 2 ^ (n / 4))`. Note that `jekyllHydeLanguage H` is a synthetic diagonal
language (not `NP`-complete and not `SAT`), and membership in `EXP encBits` is proved below only
for the linear schedule `H n = 2 * n + 1` (`jekyllHydeLanguage_linear_mem_EXP`); this refutes the
class inclusion `BlockInfinitelyOften encBits H (P encBits) ⊆ DTIME encBits (fun n => 2 ^ (n / 4))`,
not a complexity bound for `SAT`. -/
theorem exists_blockIO_P_notMem_DTIME (H : ℕ → ℕ) (hInc : StrictMono H) :
    ∃ L : Set (List Bool),
      L ∈ BlockInfinitelyOften encBits H (P encBits) ∧
      L ∉ DTIME encBits (fun n => 2 ^ (n / 4)) :=
  ⟨jekyllHydeLanguage H, jekyllHydeLanguage_mem_blockIO_P hInc,
    jekyllHydeLanguage_notMem_DTIME hInc⟩

/-- Concrete decidability witness inside `EXP`: for the linear schedule `H n = 2 * n + 1`,
`jekyllHydeLanguage H` lies in `EXP encBits` (in addition to separating
`BlockInfinitelyOften encBits H (P encBits)` from `DTIME encBits (fun n => 2 ^ (n / 4))`). -/
theorem jekyllHydeLanguage_linear_mem_EXP :
    jekyllHydeLanguage (fun n => 2 * n + 1) ∈ EXP encBits := by
  let H : ℕ → ℕ := fun n => 2 * n + 1
  have hInc : StrictMono H := fun _ _ h => by dsimp only [H]; omega
  let stepRec : ℕ → ℕ := fun a => H (H a) + 2
  let isSpike : ℕ → Bool := fun n =>
    (List.range (n + 1)).any fun j =>
      decide (H (H (stepRec^[j] 0)) + 1 = n)
  have hanchor : ∀ j, jekyllAnchor H j = stepRec^[j] 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  have hisSpike : ∀ n, isSpike n = true ↔ ∃ j, n = jekyllSpike H j := by
    intro n
    simp only [isSpike, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨j, -, hj⟩
      exact ⟨j, by rw [jekyllSpike, hanchor j, hj]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (strictMono_jekyllSpike hInc).id_le j, by rw [← hanchor j]; rfl⟩
  have hisSpike_poly : ComputableInPolyTime isSpike encUnary encBool := by
    have hcap : ∀ j n, decide (H (H (stepRec^[j] 0)) + 1 = n) =
        decide (min (n + 1) (H (H (stepRec^[j] 0)) + 1) = n) := by
      intro j n
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega
    let capStep : ℕ × ℕ → ℕ := fun p => min (p.1 + 1) (H (H p.2) + 2)
    have hcapIter : ∀ j n, min (n + 1) (stepRec^[j] 0) =
        (fun a => capStep (n, a))^[j] 0 := by
      intro j n
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        dsimp only [capStep, stepRec, H]
        omega
    have hcap_poly : ComputableInPolyTime
        (fun q : ℕ × ℕ => (fun a => capStep (q.1, a))^[q.2] 0)
        (encProd encUnary encUnary) encUnary := by
      refine iterateWith (encIn := encProd encUnary encUnary)
        (encState := encUnary) (encPar := encUnary)
        (par := Prod.fst) (count := Prod.snd) (init := fun _ => 0)
        (step := fun n a => min (n + 1) (2 * (2 * a + 1) + 1 + 2))
        (fst encUnary encUnary) (snd encUnary encUnary) (.const 0)
        (by fun_prop)
        (bound := fun q => (encProd encUnary encUnary q).length + 1)
        (PolyBounded.self.add (.const 1))
        fun q i _ => ?_
      have hle : ((fun a => min (q.1 + 1) (2 * (2 * a + 1) + 1 + 2))^[i] 0) ≤ q.1 + 1 := by
        cases i with
        | zero => simp
        | succ i =>
          rw [Function.iterate_succ_apply']
          exact min_le_left _ _
      simp only [encUnary_apply, List.length_replicate, length_encProd]
      omega
    have htest : ComputableInPolyTime
        (fun q : ℕ × ℕ => decide (H (H (stepRec^[q.2] 0)) + 1 = q.1))
        (encProd encUnary encUnary) encBool := by
      have heq : (fun q : ℕ × ℕ => decide (H (H (stepRec^[q.2] 0)) + 1 = q.1)) =
          fun q =>
            decide (min (q.1 + 1) (H (H ((fun a => capStep (q.1, a))^[q.2] 0)) + 1) = q.1) := by
        funext ⟨n, j⟩
        rw [hcap j n, ← hcapIter j n]
        dsimp only [H]
        by_cases h : stepRec^[j] 0 ≤ n + 1
        · rw [Nat.min_eq_right h]
        · have h1 : min (n + 1) (stepRec^[j] 0) = n + 1 := Nat.min_eq_left (by omega)
          rw [h1]
          have h2 : min (n + 1) (2 * (2 * (stepRec^[j] 0) + 1) + 1 + 1) = n + 1 :=
            Nat.min_eq_left (by omega)
          have h3 : min (n + 1) (2 * (2 * (n + 1) + 1) + 1 + 1) = n + 1 :=
            Nat.min_eq_left (by omega)
          rw [h2, h3]
      rw [heq]
      have hn := fst encUnary encUnary
      have hval := unary_min.comp ((unary_add' hn (.const 1)).prod
        (unary_add' (unary_add' (unary_mul' (.const 2)
          (unary_add' (unary_mul' (.const 2) hcap_poly) (.const 1))) (.const 1)) (.const 1)))
      exact decide_eq' hval hn
    exact anyWithInput (range.comp (unary_add' id' (.const 1))) htest
  have htd := computableInO_timeDiagonal timeConstructible_two_pow
  have hspO : ∃ d, ComputableInOWithOutput (fun x : List Bool => isSpike x.length) encBits encBool
      (fun x => (x.length + 1) ^ d) (fun x => (x.length + 1) ^ d) :=
    (hisSpike_poly.comp length_bits).exists_computableInO_pow
  obtain ⟨d, hd⟩ := hspO
  have hpair := hd.prod htd
  have hand :
    ComputableInOWithOutput (fun x : List Bool => isSpike x.length && timeDiagonal (2 ^ ·) x)
      encBits encBool
      (fun x => (x.length + 1) ^ d + (x.length + 1) ^ 5 * (2 ^ x.length + 1) ^ 3 + 1)
      (fun x => (x.length + 1) ^ d + (x.length + 1) ^ 5 * (2 ^ x.length + 1) ^ 3 + 1) := by
    have hfin : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encProd encBool encBool) encBool := bool_and
    obtain ⟨e, he⟩ := hfin.exists_computableInO_pow
    have hcomp := he.comp hpair
    refine hcomp.mono (16 ^ e + 1) (fun x => ?_) (fun x => ?_)
    all_goals
      have hlen :
          (encProd encBool encBool (isSpike x.length, timeDiagonal (2 ^ ·) x)).length ≤ 4 := by
        simp [encBool_apply]
      have hpow5 : ((encProd encBool encBool
          (isSpike x.length, timeDiagonal (2 ^ ·) x)).length + 1) ^ e ≤ 16 ^ e :=
        Nat.pow_le_pow_left (by omega) e
      set A := (x.length + 1) ^ d + (x.length + 1) ^ 5 * (2 ^ x.length + 1) ^ 3
      have hmul : (16 ^ e + 1) * (A + 1 + 1) = 16 ^ e * A + 2 * 16 ^ e + A + 2 := by ring
      omega
  have hset : jekyllHydeLanguage H =
      {x | (isSpike x.length && timeDiagonal (2 ^ ·) x) = true} := by
    ext x
    simp only [jekyllHydeLanguage, Set.mem_ofPred_eq, Bool.and_eq_true, hisSpike]
  rw [hset]
  have hdt := setOf_mem_DTIME_of_computableInO hand (t := fun n =>
    (n + 1) ^ d + (n + 1) ^ 5 * (2 ^ n + 1) ^ 3 + 1) fun _ => le_rfl
  refine DTIME_two_pow_subset_EXP (h := fun n => d * (n + 1) + 5 * (n + 1) + 4 * n + 10)
    (by fun_prop) (DTIME_mono_of_eventually_le ?_ hdt)
  have hev1 := PolynomiallyBounded.eventually_lt_two_pow (f := fun n => (n + 1) ^ d) (by fun_prop)
  have hev2 := PolynomiallyBounded.eventually_lt_two_pow (f := fun n => (n + 1) ^ 5) (by fun_prop)
  filter_upwards [hev1, hev2] with n h1 h2
  have hpow3 : (2 ^ n + 1) ^ 3 ≤ (2 * 2 ^ n) ^ 3 :=
    Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := n); omega) 3
  have hmul : (2 * 2 ^ n) ^ 3 = 8 * 2 ^ (3 * n) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 3]; norm_num
  have hprod : (n + 1) ^ 5 * (2 ^ n + 1) ^ 3 ≤ 8 * 2 ^ (4 * n) := by
    calc (n + 1) ^ 5 * (2 ^ n + 1) ^ 3 ≤ 2 ^ n * (8 * 2 ^ (3 * n)) :=
          Nat.mul_le_mul h2.le (hpow3.trans_eq hmul)
      _ = 8 * 2 ^ (4 * n) := by rw [← mul_left_comm, ← pow_add]; congr 2; omega
  have h2_le : 2 ^ (4 * n) ≤ 2 ^ (d * (n + 1) + 5 * (n + 1) + 4 * n) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1_le : (n + 1) ^ d ≤ 2 ^ (4 * n) :=
    h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h10 : 2 ^ (d * (n + 1) + 5 * (n + 1) + 4 * n + 10) =
      1024 * 2 ^ (d * (n + 1) + 5 * (n + 1) + 4 * n) := by
    rw [pow_add, Nat.mul_comm]; norm_num
  have hpos : 1 ≤ 2 ^ (4 * n) := Nat.one_le_two_pow
  omega

end Cslib.Complexity.Independence
