/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# Twin Diffie–Hellman Trapdoor Test (Finite-Group Step)

This module formalizes the finite-group algebraic and `PMF` core of the Twin Diffie–Hellman (`2DH`)
Trapdoor Test: the `isTwinDH` relation, trapdoor key reparametrization, the exact single-query
Trapdoor Test acceptance probabilities, and adaptive `Q`-query oracle-simulation bounds (`≤ Q / q`)
over any prime-order cyclic group written as an additive `ZMod q`-module `G` (`[Fact q.Prime]`,
`Fintype.card G = q`, nonzero generator `g : G`).

## Overview

1. **Structures and predicates (`TwinQuery`, `TrapdoorKey`, `isDH`, `isTwinDH`, `trapdoorSecond`,
   `trapdoorShift`, `trapdoorTest`, `trapdoorTestBool`):**
   - `isDH q g X Y Z` asserts `∃ y : ZMod q, Y = y • g ∧ Z = y • X`.
   - `isTwinDH q g X₁ X₂ qry` asserts `∃ y : ZMod q, qry.Y = y • g ∧ qry.Z₁ = y • X₁ ∧
     qry.Z₂ = y • X₂` (equivalent to `isDH q g X₁ qry.Y qry.Z₁ ∧ isDH q g X₂ qry.Y qry.Z₂` when
     `g ≠ 0`, `isTwinDH_iff_and_isDH`).
   - Given `X₁ = x₁ • g` and trapdoor scalars `(r, s)`, `trapdoorSecond g X₁ r s = s • g - r • X₁`
     equals `x₂ • g` when `s = trapdoorShift x₁ x₂ r = x₂ + r * x₁`.
   - `trapdoorTest r s qry` checks `qry.Z₂ + r • qry.Z₁ = s • qry.Y`, with computable Boolean test
     `trapdoorTestBool`.
   - The core predicates omit `[Fact q.Prime]` so degenerate (`g = 0`) and composite-modulus
     (e.g. `ZMod 6`) counterexamples can invoke them directly.

2. **Trapdoor key uniformity and reparametrization (`eval_trapdoorSecond_uniform`,
   `eval_trapdoorKey_uniform`, `eval_trapdoor_reparam`):**
   - For fixed `X₁` and uniform `(r, s) : ZMod q × ZMod q`, `X₂ = trapdoorSecond g X₁ r s` is
     exact uniform over `G`.
   - For fixed `x₁ : ZMod q` and uniform `(r, s)`, `⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩`
     has the exact same joint `PMF` as drawing independent uniform `(x₂, r)` and setting
     `s = trapdoorShift x₁ x₂ r` (`eval_trapdoor_reparam`).

3. **Exact Trapdoor Test probabilities (`trapdoorTest_of_isTwinDH`, `eval_trapdoorTest_of_isTwinDH`,
   `not_trapdoorTest_of_fst_eq_snd_ne`, `eval_trapdoorTest_eq_zero`,
   `eval_trapdoorTest_eq_inv_q`, `eval_trapdoorTest_le_inv_q`):**
   For fixed `x₁, x₂ : ZMod q` and any query `qry` with `qry.Y = y • g`:
   - **Completeness:** if `isTwinDH q g (x₁ • g) (x₂ • g) qry`, every `r : ZMod q` passes
     (`Pr = 1`).
   - **False-accept case 1 (`qry.Z₁ = y • (x₁ • g)` and `qry.Z₂ ≠ y • (x₂ • g)`):** zero `r` pass
     (`Pr = 0`).
   - **False-accept case 2 (`qry.Z₁ ≠ y • (x₁ • g)`):** a unique `r` passes, giving exact `PMF`
     acceptance probability `(q : ℝ≥0∞)⁻¹`.
   - **Uniform false-accept bound:** for every `¬ isTwinDH q g (x₁ • g) (x₂ • g) qry`, acceptance
     probability is at most `(q : ℝ≥0∞)⁻¹`.

4. **Adaptive `Q`-query oracle simulation (`advantage_adaptive_real_trapdoor_le`,
   `advantage_adaptive_fullKey_le`):**
   - Any randomized adaptive `Q`-query adversary
     `adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` with `adv.IsQueryBounded Q`,
     executed via `ProbComp.eval (adv.run fun qry => pure (O qry))`, satisfies distinguishing
     advantage at most `(Q : ℝ≥0) / (q : ℝ≥0)` between `realTwinDHOracle` and
     `trapdoorTestBool r s`, both for fixed `(x₁, x₂)` and averaged over full key generation
     `(r, s)` with fixed `x₁`.

## Main definitions

* `Cslib.Crypto.TwinDH.TwinQuery`: triple `(Y, Z₁, Z₂)` queried to a Twin-DH or trapdoor oracle.
* `Cslib.Crypto.TwinDH.TrapdoorKey`: tuple `(X₁, X₂, r, s)` pairing a public Twin-DH key with its
  trapdoor scalars.
* `Cslib.Crypto.TwinDH.isDH`, `Cslib.Crypto.TwinDH.isTwinDH`: Diffie–Hellman and Twin
  Diffie–Hellman predicates with respect to generator `g`.
* `Cslib.Crypto.TwinDH.trapdoorSecond`, `Cslib.Crypto.TwinDH.trapdoorShift`: trapdoor second public
  key `s • g - r • X₁` and matching shift `x₂ + r * x₁`.
* `Cslib.Crypto.TwinDH.trapdoorTest`, `Cslib.Crypto.TwinDH.trapdoorTestBool`: propositional and
  computable Boolean trapdoor test `Z₂ + r • Z₁ = s • Y`.
* `Cslib.Crypto.TwinDH.realTwinDHOracle`: classical Boolean indicator of `isTwinDH q g X₁ X₂`.

## Main results

* `Cslib.Crypto.TwinDH.isTwinDH_iff_and_isDH`: `isTwinDH` splits into two `isDH` instances when
  `g ≠ 0`.
* `Cslib.Crypto.TwinDH.eval_trapdoorSecond_uniform`,
  `Cslib.Crypto.TwinDH.eval_trapdoorKey_uniform`,
  `Cslib.Crypto.TwinDH.eval_trapdoor_reparam`: exact uniformity and reparametrization of the
  trapdoor key.
* `Cslib.Crypto.TwinDH.trapdoorTest_of_isTwinDH`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_of_isTwinDH`: exact completeness (`Pr = 1`).
* `Cslib.Crypto.TwinDH.not_trapdoorTest_of_fst_eq_snd_ne`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_eq_zero`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_eq_inv_q`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_le_inv_q`: exact Trapdoor Test false-accept law (`0` in
  case 1, `q⁻¹` in case 2, `≤ q⁻¹` uniformly).
* `Cslib.Crypto.TwinDH.advantage_adaptive_real_trapdoor_le`,
  `Cslib.Crypto.TwinDH.advantage_adaptive_fullKey_le`: adaptive `Q`-query `ProbOracleComp`
  oracle-simulation bounds (`≤ Q / q`) for fixed `(x₁, x₂)` and averaged over trapdoor key
  generation with fixed `x₁`.

## Scope

* This module is an intermediate finite-group algebraic and `PMF` step toward the Trapdoor Test
  Lemma and Strong Twin Diffie–Hellman (`2DH`) reductions tracked in #11843. Asymptotic uniform
  strict-PPT reductions from Strong `2DH` to `CDH` (`IsPPTOn` / `PrimeOrderGroupFamily`),
  primary-source citation/result registration, and concrete Twin-DH PKE/KEM constructions are
  tracked in #11843.

## References

* Mathematical background context: D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman
  Problem and Applications*, EUROCRYPT 2008 / *J. Cryptology* 2009.
-/

public section

namespace Cslib.Crypto.TwinDH

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Core structures, predicates, and computable trapdoor test -/

/-- A query triple `(Y, Z₁, Z₂)` submitted to a Twin Diffie–Hellman or trapdoor oracle. -/
structure TwinQuery (G : Type*) where
  /-- Base challenge element `Y`. -/
  Y : G
  /-- First candidate Diffie–Hellman value `Z₁`. -/
  Z₁ : G
  /-- Second candidate Diffie–Hellman value `Z₂`. -/
  Z₂ : G
  deriving DecidableEq

/-- A public Twin Diffie–Hellman key `(X₁, X₂)` bundled with trapdoor scalars `(r, s)`. -/
structure TrapdoorKey (q : ℕ) (G : Type*) where
  /-- First public group element `X₁`. -/
  X₁ : G
  /-- Second public group element `X₂`. -/
  X₂ : G
  /-- First trapdoor scalar `r`. -/
  r : ZMod q
  /-- Second trapdoor scalar `s`. -/
  s : ZMod q
  deriving DecidableEq

section BasicDefs

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Diffie–Hellman triple predicate relative to modulus `q` and generator `g`: `Y = y • g` and
`Z = y • X` for some scalar `y : ZMod q`. -/
@[expose] def isDH (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g X Y Z : G) : Prop :=
  ∃ y : ZMod q, Y = y • g ∧ Z = y • X

/-- Twin Diffie–Hellman predicate relative to modulus `q`, generator `g`, and public pair
`(X₁, X₂)`: `qry.Y = y • g`, `qry.Z₁ = y • X₁`, and `qry.Z₂ = y • X₂` for a common scalar
`y : ZMod q`. -/
@[expose] def isTwinDH (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g X₁ X₂ : G) (qry : TwinQuery G) : Prop :=
  ∃ y : ZMod q, qry.Y = y • g ∧ qry.Z₁ = y • X₁ ∧ qry.Z₂ = y • X₂

/-- Trapdoor derivation of the second public key `X₂ = s • g - r • X₁`. -/
@[expose] def trapdoorSecond (g X₁ : G) (r s : ZMod q) : G :=
  s • g - r • X₁

/-- Shift `s = x₂ + r * x₁` such that `trapdoorSecond g (x₁ • g) r s = x₂ • g`. -/
@[expose] def trapdoorShift (x₁ x₂ r : ZMod q) : ZMod q :=
  x₂ + r * x₁

/-- Propositional trapdoor test: `qry.Z₂ + r • qry.Z₁ = s • qry.Y`. -/
@[expose] def trapdoorTest (r s : ZMod q) (qry : TwinQuery G) : Prop :=
  qry.Z₂ + r • qry.Z₁ = s • qry.Y

/-- Computable Boolean trapdoor test `decide (qry.Z₂ + r • qry.Z₁ = s • qry.Y)`. -/
@[expose] def trapdoorTestBool [DecidableEq G] (r s : ZMod q) (qry : TwinQuery G) : Bool :=
  decide (qry.Z₂ + r • qry.Z₁ = s • qry.Y)

/-- `trapdoorTestBool` returns `true` iff `trapdoorTest` holds. -/
@[simp] theorem trapdoorTestBool_eq_true_iff [DecidableEq G] (r s : ZMod q) (qry : TwinQuery G) :
    trapdoorTestBool r s qry = true ↔ trapdoorTest r s qry :=
  decide_eq_true_iff

/-- Classical Boolean indicator for the real Twin Diffie–Hellman oracle `isTwinDH q g X₁ X₂`. -/
noncomputable def realTwinDHOracle (q : ℕ) {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (g X₁ X₂ : G) (qry : TwinQuery G) : Bool :=
  open scoped Classical in
  decide (isTwinDH q g X₁ X₂ qry)

/-- `realTwinDHOracle` returns `true` iff `isTwinDH q g X₁ X₂ qry` holds. -/
@[simp] theorem realTwinDHOracle_eq_true_iff (g X₁ X₂ : G) (qry : TwinQuery G) :
    realTwinDHOracle q g X₁ X₂ qry = true ↔ isTwinDH q g X₁ X₂ qry := by
  classical
  exact decide_eq_true_iff

/-- Setting `s = trapdoorShift x₁ x₂ r` makes `trapdoorSecond g (x₁ • g) r s` equal `x₂ • g`. -/
theorem trapdoorSecond_trapdoorShift (g : G) (x₁ x₂ r : ZMod q) :
    trapdoorSecond g (x₁ • g) r (trapdoorShift x₁ x₂ r) = x₂ • g := by
  rw [trapdoorSecond, trapdoorShift, add_smul, mul_smul, add_sub_cancel_right]

/-- **Completeness of the trapdoor test**: every valid Twin-DH query passes `trapdoorTest` for
every scalar `r : ZMod q` when `s = trapdoorShift x₁ x₂ r`. -/
theorem trapdoorTest_of_isTwinDH {g : G} {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (h : isTwinDH q g (x₁ • g) (x₂ • g) qry) (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry := by
  rcases h with ⟨y, hY, hZ₁, hZ₂⟩
  rw [trapdoorTest, trapdoorShift, hY, hZ₁, hZ₂]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

/-- **Trapdoor Test false-accept case 1**: if `qry.Y = y • g`, `qry.Z₁ = y • (x₁ • g)`, and
`qry.Z₂ ≠ y • (x₂ • g)`, no scalar `r : ZMod q` passes the trapdoor test. -/
theorem not_trapdoorTest_of_fst_eq_snd_ne {g : G} {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = y • (x₁ • g)) (hZ₂ : qry.Z₂ ≠ y • (x₂ • g))
    (r : ZMod q) :
    ¬ trapdoorTest r (trapdoorShift x₁ x₂ r) qry := by
  intro htest
  rw [trapdoorTest, trapdoorShift, hY, hZ₁] at htest
  have hrhs : (x₂ + r * x₁) • (y • g) = y • (x₂ • g) + r • (y • (x₁ • g)) := by
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  rw [hrhs] at htest
  exact hZ₂ (add_right_cancel htest)

end BasicDefs

/-! ### Reparametrization and completeness/zero-probability laws (`NeZero q`) -/

section NeZeroOrder

variable {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Trapdoor reparametrization (fixed `x₁`)**: sampling independent uniform `(r, s)` and setting
`X₂ = s • g - r • (x₁ • g)` induces the exact same `PMF` on `TrapdoorKey q G` as sampling
independent uniform `(x₂, r)` and setting `s = x₂ + r * x₁`. -/
theorem eval_trapdoor_reparam (g : G) (x₁ : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).map fun s =>
        (⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩ : TrapdoorKey q G)) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
      (PMF.uniformOfFintype (ZMod q)).map fun r =>
        (⟨x₁ • g, x₂ • g, r, trapdoorShift x₁ x₂ r⟩ : TrapdoorKey q G)) := by
  have hinner : ∀ r : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).map fun s =>
          (⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩ : TrapdoorKey q G)) =
        ((PMF.uniformOfFintype (ZMod q)).map fun x₂ =>
          (⟨x₁ • g, x₂ • g, r, trapdoorShift x₁ x₂ r⟩ : TrapdoorKey q G)) := fun r => by
    relabel_uniform ← Equiv.addRight (r * x₁) with x₂
    simp only [Equiv.coe_addRight]
    rw [← trapdoorShift, trapdoorSecond_trapdoorShift]
  simp_rw [hinner]
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _

/-- **Exact completeness probability (`Pr = 1`)**: if `isTwinDH q g (x₁ • g) (x₂ • g) qry`, the
trapdoor test accepts with probability `1` over uniform `r : ZMod q`. -/
theorem eval_trapdoorTest_of_isTwinDH [DecidableEq G] {g : G} {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (h : isTwinDH q g (x₁ • g) (x₂ • g) qry) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = 1 := by
  have hfun : (fun r : ZMod q => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) =
      Function.const (ZMod q) true := funext fun r =>
    (trapdoorTestBool_eq_true_iff _ _ _).mpr (trapdoorTest_of_isTwinDH h r)
  rw [hfun, PMF.map_const, PMF.pure_apply]
  simp only [↓reduceIte]

/-- **Trapdoor Test exact `0` probability (case 1)**: when `qry.Z₁ = y • (x₁ • g)` and
`qry.Z₂ ≠ y • (x₂ • g)`, the trapdoor test accepts with probability `0`. -/
theorem eval_trapdoorTest_eq_zero [DecidableEq G] {g : G} {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = y • (x₁ • g)) (hZ₂ : qry.Z₂ ≠ y • (x₂ • g)) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = 0 := by
  have hfun : (fun r : ZMod q => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) =
      Function.const (ZMod q) false := funext fun r =>
    decide_eq_false (not_trapdoorTest_of_fst_eq_snd_ne hY hZ₁ hZ₂ r)
  rw [hfun, PMF.map_const, PMF.pure_apply]
  simp only [Bool.true_eq_false, ↓reduceIte]

end NeZeroOrder

/-! ### Prime-order module algebra, key uniformity, and false-accept law -/

section PrimeOrder

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

private theorem smul_bijective [Fintype G] (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) :
    Function.Bijective fun a : ZMod q => a • g := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨smul_left_injective (ZMod q) hg, ?_⟩
  rw [ZMod.card, hcard]

/-- Over a prime-order module with `g ≠ 0`, `isTwinDH q g X₁ X₂ qry` is equivalent to the
conjunction of two `isDH` triples. -/
theorem isTwinDH_iff_and_isDH {g X₁ X₂ : G} (hg : g ≠ 0) (qry : TwinQuery G) :
    isTwinDH q g X₁ X₂ qry ↔ isDH q g X₁ qry.Y qry.Z₁ ∧ isDH q g X₂ qry.Y qry.Z₂ := by
  constructor
  · rintro ⟨y, hY, hZ₁, hZ₂⟩
    exact ⟨⟨y, hY, hZ₁⟩, ⟨y, hY, hZ₂⟩⟩
  · rintro ⟨⟨y₁, hY₁, hZ₁⟩, ⟨y₂, hY₂, hZ₂⟩⟩
    have hy : y₁ = y₂ := smul_left_injective (ZMod q) hg (hY₁.symm.trans hY₂)
    subst hy
    exact ⟨y₁, hY₁, hZ₁, hZ₂⟩

/-- **Single-scalar trapdoor uniformity**: for any fixed `X₁ : G` and `r : ZMod q`,
`trapdoorSecond g X₁ r s` is uniformly distributed over `G` when `s` is uniform in `ZMod q`. -/
theorem eval_trapdoorSecond_uniform [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (X₁ : G) (r : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun s => trapdoorSecond g X₁ r s) =
      PMF.uniformOfFintype G := by
  let e : ZMod q ≃ G :=
    (Equiv.ofBijective _ (smul_bijective hcard hg)).trans (Equiv.subRight (r • X₁))
  exact PMF.uniformOfFintype_map_equiv e

/-- **Public-key uniformity**: for fixed `X₁ : G` and uniform `(r, s) : ZMod q × ZMod q`, the pair
`(X₁, trapdoorSecond g X₁ r s)` has the exact law of `(X₁, X₂)` for uniform `X₂ : G`. -/
theorem eval_trapdoorKey_uniform [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (X₁ : G) :
    (PMF.uniformOfFintype (ZMod q × ZMod q)).map
        (fun rs => (X₁, trapdoorSecond g X₁ rs.fst rs.snd)) =
      (PMF.uniformOfFintype G).map (fun X₂ => (X₁, X₂)) := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hstep : ∀ r : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).map (fun s => (r, s))).map
          (fun rs => (X₁, trapdoorSecond g X₁ rs.fst rs.snd)) =
        (PMF.uniformOfFintype G).map (fun X₂ => (X₁, X₂)) := fun r => by
    rw [PMF.map_comp]
    change (PMF.uniformOfFintype (ZMod q)).map
        ((fun X₂ => (X₁, X₂)) ∘ fun s => trapdoorSecond g X₁ r s) = _
    rw [← PMF.map_comp, eval_trapdoorSecond_uniform hcard hg X₁ r]
  simp_rw [hstep]
  exact PMF.bind_const _ _

private theorem trapdoorTest_trapdoorShift_iff {g : G} (hg : g ≠ 0) {x₁ x₂ y z₁ z₂ : ZMod q}
    {qry : TwinQuery G} (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = z₁ • g) (hZ₂ : qry.Z₂ = z₂ • g)
    (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry ↔ r * (z₁ - y * x₁) = y * x₂ - z₂ := by
  rw [trapdoorTest, trapdoorShift, hY, hZ₁, hZ₂]
  simp only [smul_smul, ← add_smul]
  constructor
  · intro h
    have hsc : z₂ + r * z₁ - (x₂ + r * x₁) * y = 0 :=
      sub_eq_zero.mpr (smul_left_injective (ZMod q) hg h)
    apply sub_eq_zero.mp
    rw [← hsc]
    ring
  · intro h
    congr 1
    have hsc : r * (z₁ - y * x₁) - (y * x₂ - z₂) = 0 := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    rw [← hsc]
    ring

private theorem trapdoorTest_iff_eq_unique {g : G} (hg : g ≠ 0) {x₁ x₂ y z₁ z₂ : ZMod q}
    {qry : TwinQuery G} (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = z₁ • g) (hZ₂ : qry.Z₂ = z₂ • g)
    (hne : qry.Z₁ ≠ y • (x₁ • g)) (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry ↔
      r = (y * x₂ - z₂) * (z₁ - y * x₁)⁻¹ := by
  have hdiff : z₁ - y * x₁ ≠ 0 := by
    intro h0
    apply hne
    rw [hZ₁, smul_smul, sub_eq_zero.mp h0]
  rw [trapdoorTest_trapdoorShift_iff hg hY hZ₁ hZ₂]
  constructor
  · intro hr
    rw [← hr, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
  · intro hr
    rw [hr, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]

/-- **Trapdoor Test exact `1 / q` probability (case 2)**: when `qry.Y = y • g` and
`qry.Z₁ ≠ y • (x₁ • g)`, the trapdoor test accepts with exact probability `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_trapdoorTest_eq_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hne : qry.Z₁ ≠ y • (x₁ • g)) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨z₁, hz₁⟩ := (smul_bijective hcard hg).surjective qry.Z₁
  obtain ⟨z₂, hz₂⟩ := (smul_bijective hcard hg).surjective qry.Z₂
  have hfun : (fun r : ZMod q => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) =
      fun r => decide (r = (y * x₂ - z₂) * (z₁ - y * x₁)⁻¹) := funext fun r =>
    decide_eq_decide.mpr (trapdoorTest_iff_eq_unique hg hY hz₁.symm hz₂.symm hne r)
  rw [hfun, Cslib.Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]

/-- **Uniform single-query false-accept bound (`ℝ≥0∞`)**: for every non-Twin-DH query `qry`,
the trapdoor test accepts with probability at most `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_trapdoorTest_le_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (hnot : ¬ isTwinDH q g (x₁ • g) (x₂ • g) qry) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true ≤ (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨y, hy⟩ := (smul_bijective hcard hg).surjective qry.Y
  by_cases hZ₁ : qry.Z₁ = y • (x₁ • g)
  · have hZ₂ : qry.Z₂ ≠ y • (x₂ • g) := fun h2 => hnot ⟨y, hy.symm, hZ₁, h2⟩
    rw [eval_trapdoorTest_eq_zero hy.symm hZ₁ hZ₂]
    exact zero_le
  · exact le_of_eq (eval_trapdoorTest_eq_inv_q hcard hg hy.symm hZ₁)

end PrimeOrder

/-! ### Adaptive `Q`-query `ProbOracleComp` oracle simulation bounds -/

section AdaptiveBounds

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem tsum_disagree_le_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) (qry : TwinQuery G) :
    (∑' r : ZMod q, PMF.uniformOfFintype (ZMod q) r *
      if (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry !=
          realTwinDHOracle q g (x₁ • g) (x₂ • g) qry) then (1 : ℝ≥0∞) else 0) ≤
      (q : ℝ≥0∞)⁻¹ := by
  by_cases h : isTwinDH q g (x₁ • g) (x₂ • g) qry
  · have hzero : ∀ r : ZMod q,
        (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry !=
          realTwinDHOracle q g (x₁ • g) (x₂ • g) qry) = false := fun r => by
      rw [(trapdoorTestBool_eq_true_iff _ _ _).mpr (trapdoorTest_of_isTwinDH h r),
        (realTwinDHOracle_eq_true_iff _ _ _ _).mpr h]
      rfl
    simp [hzero]
  · have hfalse : realTwinDHOracle q g (x₁ • g) (x₂ • g) qry = false := by
      cases hb : realTwinDHOracle q g (x₁ • g) (x₂ • g) qry with
      | false => rfl
      | true => exact absurd ((realTwinDHOracle_eq_true_iff _ _ _ _).mp hb) h
    have hsum :
        (∑' r : ZMod q, PMF.uniformOfFintype (ZMod q) r *
          if (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry !=
              realTwinDHOracle q g (x₁ • g) (x₂ • g) qry) then (1 : ℝ≥0∞) else 0) =
        ((PMF.uniformOfFintype (ZMod q)).map
          fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true := by
      rw [PMF.map_apply]
      refine tsum_congr fun r => ?_
      rw [hfalse]
      cases trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry <;> simp
    rw [hsum]
    exact eval_trapdoorTest_le_inv_q hcard hg h

/-- **Adaptive oracle-simulation distinguishing bound (randomized adversary)**: for any fixed
`(x₁, x₂)` and any randomized adaptive `Q`-query adversary
`adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` with `adv.IsQueryBounded Q`,
the distinguishing advantage between `realTwinDHOracle` and
`trapdoorTestBool r (trapdoorShift x₁ x₂ r)` (with uniform `r : ZMod q`) is at most
`(Q : ℝ≥0) / (q : ℝ≥0)`. -/
theorem advantage_adaptive_real_trapdoor_le [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ}
    {adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool} (hq : adv.IsQueryBounded Q) :
    Game.advantage
      (ProbComp.eval (adv.run fun qry => pure (realTwinDHOracle q g (x₁ • g) (x₂ • g) qry)))
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        ProbComp.eval (adv.run fun qry => pure (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry))) ≤
      (Q : ℝ≥0) / (q : ℝ≥0) := by
  let realO := realTwinDHOracle q g (x₁ • g) (x₂ • g)
  let trapO : ZMod q → TwinQuery G → Bool := fun r qry =>
    trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry
  have hadv := Game.advantage_run_bind_le_of_stateless (PMF.uniformOfFintype (ZMod q))
    trapO realO (fun r qry => trapO r qry != realO qry) (fun _ => PMF.pure) hq
    (fun r qry h => by simpa [bne_eq_false_iff_eq] using h)
    (fun qry => tsum_disagree_le_inv_q hcard hg x₁ x₂ qry)
  simpa only [PMF.bind_pure, PMF.bind_const] using (Game.advantage_comm _ _).trans_le hadv

/-- **Adaptive oracle-simulation bound averaged over trapdoor key generation
(fixed `X₁ = x₁ • g`)**: for any fixed `x₁ : ZMod q` and any family of randomized adaptive `Q`-query
adversaries `adv : G → G → ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` with
`∀ X₂, (adv (x₁ • g) X₂).IsQueryBounded Q`, comparing the real `isTwinDH` oracle on
`(x₁ • g, x₂ • g)` for uniform `x₂` against the trapdoor oracle on
`(x₁ • g, trapdoorSecond g (x₁ • g) r s)` for uniform `(r, s)` gives distinguishing advantage at
most `(Q : ℝ≥0) / (q : ℝ≥0)`. -/
theorem advantage_adaptive_fullKey_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ : ZMod q) {Q : ℕ}
    (adv : G → G → ProbOracleComp (fun _ : TwinQuery G => Bool) Bool)
    (hq : ∀ X₂ : G, (adv (x₁ • g) X₂).IsQueryBounded Q) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
        ProbComp.eval
          ((adv (x₁ • g) (x₂ • g)).run fun qry =>
            pure (realTwinDHOracle q g (x₁ • g) (x₂ • g) qry)))
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          ProbComp.eval
            ((adv (x₁ • g) (trapdoorSecond g (x₁ • g) r s)).run fun qry =>
              pure (trapdoorTestBool r s qry))) ≤
      (Q : ℝ≥0) / (q : ℝ≥0) := by
  have hreparam :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          ProbComp.eval
            ((adv (x₁ • g) (trapdoorSecond g (x₁ • g) r s)).run fun qry =>
              pure (trapdoorTestBool r s qry))) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval
            ((adv (x₁ • g) (x₂ • g)).run fun qry =>
              pure (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry))) := by
    have hbind := congrArg (fun μ => μ.bind fun k : TrapdoorKey q G =>
      ProbComp.eval ((adv k.X₁ k.X₂).run fun qry => pure (trapdoorTestBool k.r k.s qry)))
      (eval_trapdoor_reparam g x₁)
    simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using hbind
  rw [hreparam]
  exact Game.advantage_bind_le_of_support (PMF.uniformOfFintype (ZMod q)) _ _ fun x₂ _ =>
    advantage_adaptive_real_trapdoor_le hcard hg x₁ x₂ (hq (x₂ • g))

end AdaptiveBounds

end Cslib.Crypto.TwinDH
