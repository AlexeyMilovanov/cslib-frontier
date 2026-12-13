/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Unrestricted depth-3 circuits, `SPCircuit` collapse, and finite-field rank splitting

Defines unrestricted (non-homogeneous, arbitrary product fan-in) depth-3 (`ΣΠΣ`) arithmetic
circuits (`DepthThreeTerm` and `DepthThreeCircuit`), collapses arbitrary `SPCircuit`s of
`productDepth ≤ 1` into `DepthThreeCircuit`s without `IsSimple` or wire-count assumptions, and
proves the Grigoriev–Karpinski / Grigoriev–Razborov finite-field rank-splitting lemma.

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthThreeTerm`: a product-of-affine-linear-forms gate of arbitrary
  fan-in.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit`: a finite sum of `DepthThreeTerm`s, with
  `topFanIn`, `totalSize`, `polynomial`, `compAffine`, and `restrictLast`.

## Main results

* `Cslib.Circuits.Arithmetic.SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one`: any
  `SPCircuit` of `productDepth ≤ 1` collapses into a `DepthThreeCircuit` of top fan-in at most
  `circ.size + 1` computing the exact same formal polynomial.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.exists_lowDegree_approx`: for any rank cutoff `t`,
  a depth-3 circuit `D` over `F_q` agrees with a polynomial `Q` of total degree at most
  `(t - 1) * (q - 1)` outside a bad set `E` of size at most
  `D.topFanIn * ((q - 1) / q) ^ t * q ^ |σ|`.

## Implementation notes

* `DepthThreeTerm.polynomial`, `DepthThreeCircuit.topFanIn`, `DepthThreeCircuit.totalSize`, and
  `DepthThreeCircuit.polynomial` are `@[expose]` so downstream clients (such as Newton–Girard
  homogenization) can unfold them directly.
* `DepthThreeCircuit.compAffine` and `DepthThreeCircuit.restrictLast` are non-exposed public
  operations accompanied by their `topFanIn` and `polynomial`/`eval` specification lemmas.
* High-rank terms (`linRank ≥ t`) are bounded by exhibiting `t` linearly independent affine forms
  and counting non-vanishing points via a linear-algebraic product decomposition with the kernel;
  low-rank terms (`linRank < t`) are rewritten as polynomials in a basis of size `< t` and reduced
  coordinate-wise via `reducePolyExponents`.

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Fintype

universe u v

/-! ### Unrestricted depth-3 circuits and affine substitution -/

/-- A product-of-affine-linear-forms gate of arbitrary fan-in `fanIn : ℕ` over `K` in variables
`σ`. -/
structure DepthThreeTerm (K : Type u) (σ : Type v) where
  /-- Product fan-in of this multiplication gate. -/
  fanIn : ℕ
  /-- Underlying depth-3 term of fan-in `fanIn`. -/
  term : Cslib.Circuits.DepthThree.Term K σ fanIn

namespace DepthThreeTerm

variable {K : Type u} {σ : Type v}

/-- The multivariate polynomial computed by an unrestricted depth-3 product term. -/
@[expose] noncomputable def polynomial [CommRing K] [Fintype σ] (T : DepthThreeTerm K σ) :
    MvPolynomial σ K :=
  T.term.polynomial

/-- Construct a `DepthThreeTerm` of fan-in `1` computing an affine linear polynomial
`c₀ + ∑ i, coeff i * X i`. -/
private def ofAffine (coeff : σ → K) (c₀ : K) : DepthThreeTerm K σ where
  fanIn := 1
  term :=
    { coefficients := fun _ => coeff
      constants := fun _ => c₀ }

@[simp] private theorem polynomial_ofAffine [CommRing K] [Fintype σ] (coeff : σ → K) (c₀ : K) :
    (ofAffine coeff c₀).polynomial = (∑ i : σ, C (coeff i) * X i) + C c₀ := by
  rw [polynomial, ofAffine, Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_one]
  simp [smul_eq_C_mul]

/-- Scale a `DepthThreeTerm` by a scalar `a : K`. If `fanIn = 0`, we introduce one constant
factor `a`; otherwise we scale the `0`-th factor. -/
private def smul [CommRing K] (a : K) (T : DepthThreeTerm K σ) : DepthThreeTerm K σ :=
  match T with
  | ⟨0, _⟩ => ofAffine (fun _ => 0) a
  | ⟨d + 1, t⟩ =>
    { fanIn := d + 1
      term :=
        { coefficients := fun j =>
            if j = 0 then fun i => a * t.coefficients 0 i else t.coefficients j
          constants := fun j => if j = 0 then a * t.constants 0 else t.constants j } }

@[simp] private theorem polynomial_smul [CommRing K] [Fintype σ] (a : K) (T : DepthThreeTerm K σ) :
    (T.smul a).polynomial = C a * T.polynomial := by
  rcases T with ⟨d, t⟩
  cases d with
  | zero =>
    rw [smul, polynomial_ofAffine, polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
    simp
  | succ d =>
    rw [smul, polynomial, Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_succ]
    change ((∑ v : σ, (if (0 : Fin (d + 1)) = 0 then fun i => a * t.coefficients 0 i
        else t.coefficients 0) v • X v) +
        C (if (0 : Fin (d + 1)) = 0 then a * t.constants 0 else t.constants 0)) *
      ∏ i : Fin d, ((∑ v : σ, (if i.succ = 0 then fun k => a * t.coefficients 0 k
        else t.coefficients i.succ) v • X v) +
        C (if i.succ = 0 then a * t.constants 0 else t.constants i.succ)) =
      C a * (DepthThree.Term.mk t.coefficients t.constants).polynomial
    rw [Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_succ]
    -- Factor `C a` out of the `0`-th affine form; remaining factors are unchanged.
    have h0 :
        ((∑ v : σ, (if (0 : Fin (d + 1)) = 0 then fun i => a * t.coefficients 0 i
          else t.coefficients 0) v • X v) +
          C (if (0 : Fin (d + 1)) = 0 then a * t.constants 0 else t.constants 0)) =
        C a * ((∑ v : σ, t.coefficients 0 v • X v) + C (t.constants 0)) := by
      simp only [↓reduceIte, smul_eq_C_mul, mul_add, Finset.mul_sum, map_mul, mul_assoc]
    have hrest :
        ∏ i : Fin d, ((∑ v : σ, (if i.succ = 0 then fun k => a * t.coefficients 0 k
          else t.coefficients i.succ) v • X v) +
          C (if i.succ = 0 then a * t.constants 0 else t.constants i.succ)) =
        ∏ i : Fin d, ((∑ v : σ, t.coefficients i.succ v • X v) + C (t.constants i.succ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.succ_ne_zero]
    rw [h0, hrest, mul_assoc]

/-- Substitute an affine map `σ → MvPolynomial τ K` (given explicitly by linear parts `A` and
constant parts `b`) into a `DepthThreeTerm`, preserving product fan-in. -/
private def compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K) (b : σ → K)
    (T : DepthThreeTerm K σ) : DepthThreeTerm K τ where
  fanIn := T.fanIn
  term :=
    { coefficients := fun j k => ∑ i : σ, T.term.coefficients j i * A i k
      constants := fun j => (∑ i : σ, T.term.coefficients j i * b i) + T.term.constants j }

@[simp] private theorem polynomial_compAffine {τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (A : σ → τ → K) (b : σ → K) (T : DepthThreeTerm K σ) :
    (T.compAffine A b).polynomial =
      aeval (fun i => (∑ k : τ, C (A i k) * X k) + C (b i)) T.polynomial := by
  rw [compAffine, polynomial, polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  sum_ring [smul_eq_C_mul, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]

end DepthThreeTerm

/-- An **unrestricted (non-homogeneous, arbitrary product fan-in) depth-3 (`ΣΠΣ`) arithmetic
circuit** over `K` in variables `σ`: a finite sum of `DepthThreeTerm`s of arbitrary fan-ins. -/
structure DepthThreeCircuit (K : Type u) (σ : Type v) where
  /-- List of product-of-affine-forms terms summed at the output gate. -/
  terms : List (DepthThreeTerm K σ)

namespace DepthThreeCircuit

variable {K : Type u} {σ : Type v}

/-- Top fan-in (number of multiplication terms) of an unrestricted depth-3 circuit. -/
@[expose] def topFanIn (D : DepthThreeCircuit K σ) : ℕ :=
  D.terms.length

/-- Total size (top fan-in plus sum of product fan-ins) of an unrestricted depth-3 circuit. -/
@[expose] def totalSize (D : DepthThreeCircuit K σ) : ℕ :=
  D.terms.length + (D.terms.map DepthThreeTerm.fanIn).sum

theorem topFanIn_le_totalSize (D : DepthThreeCircuit K σ) : D.topFanIn ≤ D.totalSize :=
  Nat.le_add_right _ _

/-- The formal multivariate polynomial computed by an unrestricted depth-3 circuit. -/
@[expose] noncomputable def polynomial [CommRing K] [Fintype σ] (D : DepthThreeCircuit K σ) :
    MvPolynomial σ K :=
  (D.terms.map DepthThreeTerm.polynomial).sum

/-- Substitute an affine map `i ↦ (∑ k, C (A i k) * X k) + C (b i)` into a `DepthThreeCircuit`,
without increasing `topFanIn`. -/
def compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K) (b : σ → K)
    (D : DepthThreeCircuit K σ) : DepthThreeCircuit K τ where
  terms := D.terms.map (DepthThreeTerm.compAffine A b)

/-- Affine substitution preserves the top fan-in of a depth-3 circuit. -/
@[simp] theorem topFanIn_compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K)
    (b : σ → K) (D : DepthThreeCircuit K σ) : (D.compAffine A b).topFanIn = D.topFanIn := by
  simp [compAffine, topFanIn]

/-- The polynomial computed by an affine substitution of `D` is `aeval` applied to
`D.polynomial`. -/
@[simp] theorem polynomial_compAffine {τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (A : σ → τ → K) (b : σ → K) (D : DepthThreeCircuit K σ) :
    (D.compAffine A b).polynomial =
      aeval (fun i => (∑ k : τ, C (A i k) * X k) + C (b i)) D.polynomial := by
  simp [compAffine, polynomial, List.map_map, Function.comp_def, map_list_sum]

/-- Restrict variable `last m` (`z`) to a constant `z₀ : K` inside
`DepthThreeCircuit K (Fin (m + 1))`. Preserves `topFanIn`. -/
def restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) :
    DepthThreeCircuit K (Fin m) :=
  D.compAffine
    (Fin.snoc (α := fun _ => Fin m → K)
      (fun i j => if i = j then (1 : K) else 0) (fun _ => 0))
    (Fin.snoc (α := fun _ => K) (fun _ => 0) z₀)

/-- Restricting the last variable preserves top fan-in. -/
@[simp] theorem topFanIn_restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) :
    (D.restrictLast z₀).topFanIn = D.topFanIn :=
  D.topFanIn_compAffine _ _

/-- Evaluating `D.restrictLast z₀` at `y` agrees with evaluating `D` at `Fin.snoc y z₀`. -/
theorem eval_restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) (y : Fin m → K) :
    eval y (D.restrictLast z₀).polynomial = eval (Fin.snoc y z₀) D.polynomial := by
  rw [restrictLast, polynomial_compAffine, aeval_def, eval_eval₂]
  have harg :
      (fun i : Fin (m + 1) =>
        eval y ((∑ k : Fin m, C (Fin.snoc (α := fun _ => Fin m → K)
          (fun a b => if a = b then (1 : K) else 0) (fun _ => 0) i k) * X k) +
          C (Fin.snoc (α := fun _ => K) (fun _ => 0) z₀ i))) =
      Fin.snoc y z₀ := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, map_add, map_sum, map_mul, eval_C, eval_X, ite_mul, one_mul,
        zero_mul, add_zero]
      simp [Finset.sum_ite_eq]
  rw [harg]
  have hcomp : RingHom.comp (eval y) (algebraMap K (MvPolynomial (Fin m) K)) = RingHom.id K := by
    ext x
    simp [algebraMap_eq]
  rw [hcomp]
  rfl

end DepthThreeCircuit

/-! ### Collapse of product-depth-1 `SPCircuit`s to `DepthThreeCircuit` -/

section SPCircuitCollapse

variable {K : Type u} [CommRing K] {N : ℕ}

/-- Any polynomial computed by an `SPFormula` of `productDepth = 0` is affine linear:
`c₀ + ∑ i, coeff i * X i`. -/
private theorem exists_affine_of_productDepth_eq_zero
    (F : SPFormula K N) (hF : F.productDepth = 0) :
    ∃ (coeff : Fin N → K) (c₀ : K), F.polynomial = (∑ i : Fin N, C (coeff i) * X i) + C c₀ := by
  induction F with
  | input i =>
    refine ⟨fun j => if j = i then 1 else 0, 0, ?_⟩
    simp [SPFormula.polynomial]
  | gate op args ih =>
    cases op with
    | add m c =>
      have harg : ∀ j : Fin m, SPFormula.productDepth (args j) = 0 := fun j => by
        rw [SPFormula.productDepth_add] at hF
        exact Nat.eq_zero_of_le_zero ((Finset.le_sup (Finset.mem_univ j)).trans hF.le)
      choose coeff c₀ hc using fun j => ih j (harg j)
      refine ⟨fun i => ∑ j : Fin m, c j * coeff j i, ∑ j : Fin m, c j * c₀ j, ?_⟩
      sum_ring [SPFormula.polynomial_add, hc, map_sum, map_mul]
    | mul m =>
      simp [SPFormula.productDepth_mul] at hF
    | const a =>
      refine ⟨0, a, ?_⟩
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [SPFormula.polynomial_const]

private theorem eq_const_of_mem_support_linComb_const
    {a : K} {args : Fin 0 → SPFormula K N} {H : SPFormula K N}
    (hH : H ∈ (SPFormula.linComb (Formula.gate (SigmaPiOp.const a) args)).support) :
    H = SPFormula.const a := by
  classical
  obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
  change H ∈ (SPFormula.linComb (SPFormula.const a)).support at hH
  rw [SPFormula.linComb_const] at hH
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hH)

private theorem support_linComb_not_add
    (G H : SPFormula K N) (hH : H ∈ (SPFormula.linComb G).support)
    (m' : ℕ) (c' : Fin m' → K) (args' : Fin m' → SPFormula K N) :
    H ≠ Formula.gate (SigmaPiOp.add m' c') args' := by
  classical
  induction G with
  | input _ =>
    intro heq
    rw [SPFormula.linComb_input] at hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq
    cases heq
  | gate op args ih =>
    intro heq
    cases op with
    | add _ _ =>
      rw [SPFormula.linComb_add] at hH
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      exact ih j (Finsupp.support_smul hj) heq
    | mul _ =>
      rw [SPFormula.linComb_mul] at hH
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq
      cases (Formula.gate.inj heq).1
    | const a =>
      rw [eq_const_of_mem_support_linComb_const hH] at heq
      cases (Formula.gate.inj heq).1

open Classical in
private theorem mem_support_linComb_mul_exists
    (circ : SPCircuit K N) (G : SPFormula K N)
    (hG : G ∈ Finset.univ.image circ.program.wireFormula)
    {H : SPFormula K N} (hH : H ∈ (SPFormula.linComb G).support)
    (m0 : ℕ) (args0 : Fin m0 → SPFormula K N)
    (heq0 : H = Formula.gate (SigmaPiOp.mul m0) args0) :
    ∃ k : Fin circ.size, ∃ (m : ℕ) (args : Fin m → SPFormula K N),
      (circ.program.lines k).op = SigmaPiOp.mul m ∧
      H = SPFormula.mul (fun j => SPFormula.flatten (args j)) ∧
      circ.program.gateFormula k = Formula.gate (SigmaPiOp.mul m) args := by
  -- Every child of a wire formula in `circ` is again a wire formula of `circ`.
  have hS : ∀ op args, Formula.gate op args ∈ Finset.univ.image circ.program.wireFormula →
      ∀ j, args j ∈ Finset.univ.image circ.program.wireFormula := by
    intro op args h j
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h
    obtain ⟨w', hw'⟩ := circ.program.exists_wireFormula_eq_of_eq_gate hw j
    exact Finset.mem_image.mpr ⟨w', Finset.mem_univ _, hw'⟩
  induction G with
  | input _ =>
    rw [SPFormula.linComb_input] at hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq0
    cases heq0
  | gate op args ih =>
    cases op with
    | add _ _ =>
      rw [SPFormula.linComb_add] at hH
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      exact ih j (hS _ _ hG j) (Finsupp.support_smul hj)
    | const a =>
      rw [eq_const_of_mem_support_linComb_const hH] at heq0
      cases (Formula.gate.inj heq0).1
    | mul m =>
      rw [SPFormula.linComb_mul] at hH
      have hH_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hH)
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hG
      cases w with
      | input _ => cases hw
      | gate k =>
        rw [circ.program.wireFormula_gate, circ.program.gateFormula_eq_gate] at hw
        have hop : (circ.program.lines k).op = SigmaPiOp.mul m := (Formula.gate.inj hw).1
        refine ⟨k, m, args, hop, hH_eq, ?_⟩
        rw [circ.program.gateFormula_eq_gate]
        exact hw

omit [CommRing K] in
private theorem productDepth_args_eq_zero_of_mul_le_one {m : ℕ}
    (args : Fin m → SPFormula K N)
    (h : SPFormula.productDepth (SPFormula.mul args) ≤ 1) (j : Fin m) :
    SPFormula.productDepth (args j) = 0 := by
  rw [SPFormula.productDepth_mul] at h
  exact Nat.eq_zero_of_le_zero
    ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.succ_le_succ_iff.mp h))

private noncomputable def mulToDepthThreeTerm
    (f : SPFormula K N →₀ K) (H : SPFormula K N) (hH : SPFormula.productDepth H ≤ 1) :
    DepthThreeTerm K (Fin N) :=
  match H, hH with
  | .gate (.mul m) args, h =>
    let coeff : Fin m → Fin N → K := fun j =>
      Classical.choose (exists_affine_of_productDepth_eq_zero (args j)
        (productDepth_args_eq_zero_of_mul_le_one args h j))
    let c₀ : Fin m → K := fun j =>
      Classical.choose (Classical.choose_spec (exists_affine_of_productDepth_eq_zero (args j)
        (productDepth_args_eq_zero_of_mul_le_one args h j)))
    (DepthThreeTerm.mk m ⟨coeff, c₀⟩).smul (f (SPFormula.mul args))
  | _, _ => DepthThreeTerm.ofAffine 0 0

private theorem polynomial_mulToDepthThreeTerm {m : ℕ}
    (f : SPFormula K N →₀ K) (args : Fin m → SPFormula K N)
    (h : SPFormula.productDepth (SPFormula.mul args) ≤ 1) :
    (mulToDepthThreeTerm f (SPFormula.mul args) h).polynomial =
      C (f (SPFormula.mul args)) * (SPFormula.mul args).polynomial := by
  change ((DepthThreeTerm.mk m ⟨_, _⟩).smul (f (SPFormula.mul args))).polynomial = _
  rw [DepthThreeTerm.polynomial_smul, SPFormula.polynomial_mul]
  congr 1
  simp only [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hc := Classical.choose_spec (Classical.choose_spec
    (exists_affine_of_productDepth_eq_zero (args j)
      (productDepth_args_eq_zero_of_mul_le_one args h j)))
  simpa [smul_eq_C_mul] using hc.symm

private def isMulFormula : SPFormula K N → Bool
  | .gate (.mul _) _ => true
  | _ => false

private theorem productDepth_eq_zero_of_not_isMulFormula
    {F H : SPFormula K N} (hmem : H ∈ (SPFormula.linComb F).support)
    (hnot : !isMulFormula H = true) : H.productDepth = 0 := by
  cases H with
  | input _ => rfl
  | gate op args =>
    cases op with
    | const _ => rfl
    | mul _ => simp [isMulFormula] at hnot
    | add m c => exact absurd rfl (support_linComb_not_add F _ hmem m c args)

open Classical in
private theorem mulSupport_card_le_size
    (circ : SPCircuit K N) (F : SPFormula K N)
    (hF_mem : F ∈ Finset.univ.image circ.program.wireFormula) :
    ((SPFormula.linComb F).support.filter (fun H => isMulFormula H)).card ≤ circ.size := by
  set mulSupport := (SPFormula.linComb F).support.filter (fun H => isMulFormula H)
  -- Each multiplicative summand comes from some multiplication gate of `circ`.
  have hmul_witness : ∀ H ∈ mulSupport,
      ∃ k : Fin circ.size, ∃ (m : ℕ) (args : Fin m → SPFormula K N),
        H = SPFormula.mul (fun j => SPFormula.flatten (args j)) ∧
        circ.program.gateFormula k = Formula.gate (SigmaPiOp.mul m) args := by
    intro H hH
    obtain ⟨hmem, his⟩ := Finset.mem_filter.mp hH
    cases hHeq : H with
    | input _ =>
      rw [hHeq] at his
      simp [isMulFormula] at his
    | gate op args =>
      cases op with
      | add _ _ | const _ =>
        rw [hHeq] at his
        simp [isMulFormula] at his
      | mul m =>
        obtain ⟨k, m', args', -, h1, h2⟩ :=
          mem_support_linComb_mul_exists circ F hF_mem hmem m args hHeq
        exact ⟨k, m', args', hHeq.symm.trans h1, h2⟩
  -- Inject `mulSupport` into `Fin circ.size` via the witnessing gate index.
  by_cases hne : mulSupport.Nonempty
  · obtain ⟨H₀, hH₀⟩ := hne
    let k₀ := Classical.choose (hmul_witness H₀ hH₀)
    let g : SPFormula K N → Fin circ.size := fun H =>
      if h : H ∈ mulSupport then Classical.choose (hmul_witness H h) else k₀
    calc mulSupport.card
        ≤ (Finset.univ : Finset (Fin circ.size)).card := by
          refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
          intro H₁ h₁ H₂ h₂ hkeq
          have hweq : Classical.choose (hmul_witness H₁ h₁) =
              Classical.choose (hmul_witness H₂ h₂) := by
            have h1' : H₁ ∈ mulSupport := Finset.mem_coe.mp h₁
            have h2' : H₂ ∈ mulSupport := Finset.mem_coe.mp h₂
            simpa only [g, h1', h2', ↓reduceDIte] using hkeq
          obtain ⟨m₁, args₁, hH₁, hg₁⟩ := Classical.choose_spec (hmul_witness H₁ h₁)
          obtain ⟨m₂, args₂, hH₂, hg₂⟩ := Classical.choose_spec (hmul_witness H₂ h₂)
          rw [hweq] at hg₁
          have heq := hg₁.symm.trans hg₂
          obtain rfl : m₁ = m₂ := SigmaPiOp.mul.inj (Formula.gate.inj heq).1
          rw [hH₁, hH₂, eq_of_heq (Formula.gate.inj heq).2]
      _ = circ.size := Finset.card_fin circ.size
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private theorem exists_ofAffine_eq_linSupport_sum
    (f : SPFormula K N →₀ K) (linSupport : Finset (SPFormula K N))
    (hlin_zero : ∀ H ∈ linSupport, H.productDepth = 0) :
    ∃ linTerm : DepthThreeTerm K (Fin N),
      linTerm.polynomial = ∑ H ∈ linSupport, f H • H.polynomial := by
  classical
  let hcoeff (H : SPFormula K N) : (Fin N → K) × K :=
    if h : H ∈ linSupport then
      let hex := exists_affine_of_productDepth_eq_zero H (hlin_zero H h)
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else (0, 0)
  have hhcoeff : ∀ H ∈ linSupport,
      H.polynomial = (∑ i : Fin N, C ((hcoeff H).1 i) * X i) + C ((hcoeff H).2) := by
    intro H hH
    simp only [hcoeff, hH, ↓reduceDIte]
    exact Classical.choose_spec
      (Classical.choose_spec (exists_affine_of_productDepth_eq_zero H (hlin_zero H hH)))
  refine ⟨DepthThreeTerm.ofAffine (fun i => ∑ H ∈ linSupport, f H * (hcoeff H).1 i)
    (∑ H ∈ linSupport, f H * (hcoeff H).2), ?_⟩
  rw [DepthThreeTerm.polynomial_ofAffine]
  have hrhs : ∑ H ∈ linSupport, f H • H.polynomial =
      ∑ H ∈ linSupport, C (f H) * ((∑ i : Fin N, C ((hcoeff H).1 i) * X i) + C ((hcoeff H).2)) :=
    Finset.sum_congr rfl fun H hH => by rw [smul_eq_C_mul, hhcoeff H hH]
  rw [hrhs]
  sum_ring [map_sum, map_mul]

/-- Any `SPCircuit` of `productDepth ≤ 1` collapses into a `DepthThreeCircuit` of top fan-in at
most `circ.size + 1` computing the exact same formal polynomial. -/
theorem SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one
    (circ : SPCircuit K N) (hC : circ.productDepth ≤ 1) :
    ∃ D : DepthThreeCircuit K (Fin N),
      D.topFanIn ≤ circ.size + 1 ∧ D.polynomial = circ.polynomial := by
  classical
  -- Flatten the top addition DAG into a linear combination of non-addition subformulas.
  let F : SPFormula K N := circ.toFormula 0
  have hFΔ : F.productDepth ≤ 1 :=
    (circ.depthWith_toFormula_le 0 SigmaPiOp.mulCost).trans hC
  let f : SPFormula K N →₀ K := SPFormula.linComb F
  have hFdep : ∀ H ∈ f.support, H.productDepth ≤ 1 := fun H hH =>
    (SPFormula.productDepth_le_of_mem_support_linComb F H hH).trans hFΔ
  let mulSupport := f.support.filter (fun H => isMulFormula H)
  let linSupport := f.support.filter (fun H => !isMulFormula H)
  -- Collapse all product-depth-0 summands into a single affine term.
  obtain ⟨linTerm, hlin_poly⟩ := exists_ofAffine_eq_linSupport_sum f linSupport fun H hH => by
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hH
    exact productDepth_eq_zero_of_not_isMulFormula hmem hnot
  -- Convert each distinct multiplicative summand into one `DepthThreeTerm`.
  let pickTerm (H : SPFormula K N) : DepthThreeTerm K (Fin N) :=
    if h : H ∈ f.support then mulToDepthThreeTerm f H (hFdep H h)
    else DepthThreeTerm.ofAffine 0 0
  have hmul_poly :
      ∑ H ∈ mulSupport, (pickTerm H).polynomial = ∑ H ∈ mulSupport, f H • H.polynomial := by
    refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨hmem, his⟩ := Finset.mem_filter.mp hH
    simp only [pickTerm, hmem, ↓reduceDIte, smul_eq_C_mul]
    cases H with
    | input _ => simp [isMulFormula] at his
    | gate op args =>
      cases op with
      | add _ _ | const _ => simp [isMulFormula] at his
      | mul m => exact polynomial_mulToDepthThreeTerm f args (hFdep _ hmem)
  have hmul_card : mulSupport.card ≤ circ.size :=
    mulSupport_card_le_size circ F (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  -- Assemble the depth-3 circuit and verify top fan-in and formal polynomial identity.
  refine ⟨⟨linTerm :: mulSupport.toList.map pickTerm⟩, ?_, ?_⟩
  · simp only [DepthThreeCircuit.topFanIn, List.length_cons, List.length_map, Finset.length_toList]
    omega
  · simp only [DepthThreeCircuit.polynomial, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def]
    have hlist : (mulSupport.toList.map fun x => (pickTerm x).polynomial).sum =
        ∑ H ∈ mulSupport, (pickTerm H).polynomial := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hlist, hlin_poly, hmul_poly, add_comm, ← circ.polynomial_toFormula]
    calc (∑ H ∈ mulSupport, f H • H.polynomial) + (∑ H ∈ linSupport, f H • H.polynomial)
        = (∑ H ∈ f.support with isMulFormula H = true, f H • H.polynomial) +
            ∑ H ∈ f.support with ¬isMulFormula H = true, f H • H.polynomial := by
          simp [mulSupport, linSupport]
      _ = ∑ H ∈ f.support, f H • H.polynomial :=
          Finset.sum_filter_add_sum_filter_not f.support (fun H => isMulFormula H = true) _
      _ = F.polynomial := by
          rw [← SPFormula.linearCombination_linComb F, Finsupp.linearCombination_apply, Finsupp.sum]

end SPCircuitCollapse

/-! ### Finite-field rank splitting -/

section FiniteFieldRankSplitting

open Cslib.FieldTheory.Finite
  (redExp redExp_zero redExp_le redExp_le_self reducePolyExponents eval_reducePolyExponents)

namespace DepthThreeTerm

variable {K : Type u} [Field K] {σ : Type v}

/-- The `K`-linear subspace spanned by the coefficient vectors of a `DepthThreeTerm`. -/
private noncomputable def linSpace (T : DepthThreeTerm K σ) :
    Submodule K (σ → K) :=
  Submodule.span K (Set.range T.term.coefficients)

/-- The linear rank of a `DepthThreeTerm`: the `K`-dimension of the span of its linear-form
coefficient vectors. -/
private noncomputable def linRank (T : DepthThreeTerm K σ) : ℕ :=
  Module.finrank K T.linSpace

private theorem exists_basis_coeffs_mem_range (T : DepthThreeTerm K σ) :
    ∃ b : Module.Basis (Fin T.linRank) K T.linSpace,
      ∀ a : Fin T.linRank, ((b a : T.linSpace) : σ → K) ∈ Set.range T.term.coefficients := by
  classical
  let V := T.linSpace
  let S : Set V := {u : V | (u : σ → K) ∈ Set.range T.term.coefficients}
  -- Show the generators `S` span all of `T.linSpace`.
  have hspan : ⊤ ≤ Submodule.span K S := by
    intro u _
    have hu : (u : σ → K) ∈ Submodule.span K (Set.range T.term.coefficients) := u.property
    have hsub : Submodule.span K (Set.range T.term.coefficients) ≤
        Submodule.map V.subtype (Submodule.span K S) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩, ?_, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp (hsub hu)
    rwa [Subtype.coe_inj.mp hweq] at hw
  have hSfin : S.Finite :=
    (Set.finite_range T.term.coefficients).preimage Subtype.coe_injective.injOn
  -- Extract a basis from `S` and reindex it by `Fin T.linRank`.
  have mkRes : ∀ {ι₀ : Type (max u v)} (b : Module.Basis ι₀ K V), Set.range b ⊆ S →
      ∃ b' : Module.Basis (Fin T.linRank) K V,
        ∀ a : Fin T.linRank, ((b' a : T.linSpace) : σ → K) ∈ Set.range T.term.coefficients := by
    intro ι₀ b₀ hsub₀
    have : Finite ↑(Set.range b₀) := (hSfin.subset hsub₀).to_subtype
    have : Finite ι₀ := Finite.of_injective (fun a => (⟨b₀ a, ⟨a, rfl⟩⟩ : Set.range b₀))
      fun _ _ h => b₀.injective (Subtype.mk.inj h)
    let _ : Fintype ι₀ := Fintype.ofFinite ι₀
    have hcard : Fintype.card ι₀ = T.linRank := (Module.finrank_eq_card_basis b₀).symm
    let e : ι₀ ≃ Fin T.linRank := (Fintype.equivFin ι₀).trans (finCongr hcard)
    refine ⟨b₀.reindex e, fun a => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact hsub₀ ⟨e.symm a, rfl⟩
  exact mkRes (Module.Basis.ofSpan hspan) (Module.Basis.ofSpan_subset hspan)

private def dotLinMap [Fintype σ] {t : ℕ}
    (w : Fin t → σ → K) : (σ → K) →ₗ[K] (Fin t → K) where
  toFun x a := ∑ i : σ, w a i * x i
  map_add' x y := funext fun a => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := funext fun a => by sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private theorem surjective_dotLin_of_linearIndependent
    [Fintype σ] {t : ℕ} {w : Fin t → σ → K} (hw : LinearIndependent K w) :
    Function.Surjective (dotLinMap w) := by
  classical
  let A := dotLinMap w
  change Function.Surjective A
  rw [← LinearMap.range_eq_top]
  by_contra hne
  -- Produce a nonzero linear functional `φ` vanishing on `range A`.
  let U := LinearMap.range A
  have : Nontrivial ((Fin t → K) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne
  let b := Module.Basis.ofVectorSpace K ((Fin t → K) ⧸ U)
  obtain ⟨y, hy⟩ := exists_ne (0 : (Fin t → K) ⧸ U)
  have hrep : b.repr y ≠ 0 := fun h => hy (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hrep
  have hcoord_ne : b.coord i₀ y ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  let φ : (Fin t → K) →ₗ[K] K := (b.coord i₀).comp U.mkQ
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective U y
  have hφ_ne : φ y₀ ≠ 0 := hcoord_ne
  have hφ_A : ∀ x : σ → K, φ (A x) = 0 := fun x => by
    change (b.coord i₀) (Submodule.Quotient.mk (A x)) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr (LinearMap.mem_range_self A x), map_zero]
  -- Evaluate `φ ∘ A` on standard basis vectors to obtain a linear dependence among `w`.
  have hlin_zero : (∑ a : Fin t, φ (Pi.single a 1) • w a) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hAi := hφ_A (Pi.single i 1)
    have hA_eq : A (Pi.single i 1) = ∑ a : Fin t, w a i • Pi.single a (1 : K) := by
      ext a
      simp [A, dotLinMap, Pi.single_apply]
    rw [hA_eq, map_sum] at hAi
    simp only [map_smul, smul_eq_mul] at hAi
    calc (∑ a : Fin t, φ (Pi.single a 1) * w a i)
        = ∑ a : Fin t, w a i * φ (Pi.single a 1) :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = 0 := hAi
  -- Linear independence forces `φ = 0` on all basis vectors, contradicting `φ y₀ ≠ 0`.
  have hcoeffs_zero := Fintype.linearIndependent_iff.mp hw (fun a => φ (Pi.single a 1)) hlin_zero
  apply hφ_ne
  have hy₀_eq : y₀ = ∑ a : Fin t, y₀ a • Pi.single a (1 : K) := by
    ext a
    simp [Pi.single_apply]
  conv_lhs => rw [hy₀_eq, map_sum]
  simp [map_smul, hcoeffs_zero]

open Classical in
private theorem card_filter_affine_ne_zero [Fintype K]
    [Fintype σ] [DecidableEq σ] {t : ℕ} {A : (σ → K) →ₗ[K] (Fin t → K)}
    (hsurj : Function.Surjective A) (c : Fin t → K) :
    (Finset.univ.filter fun x : σ → K => ∀ a : Fin t, A x a + c a ≠ 0).card *
        (Fintype.card K) ^ t =
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  let sec : (Fin t → K) → σ → K := Function.surjInv hsurj
  have hsec (y : Fin t → K) : A (sec y) = y := Function.surjInv_eq hsurj y
  -- Decompose `σ → K` as `(Fin t → K) × ker A` via a section of `A`.
  let equivProd : (σ → K) ≃ (Fin t → K) × LinearMap.ker A :=
    { toFun := fun x => (A x, ⟨x - sec (A x), by
        simp only [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩)
      invFun := fun p => sec p.1 + (p.2 : σ → K)
      left_inv := fun x => by simp [add_sub_cancel]
      right_inv := fun p => by
        ext a <;> simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero,
          add_sub_cancel_left] }
  have hcard_total : (Fintype.card K) ^ (Fintype.card σ) =
      (Fintype.card K) ^ t * Fintype.card (LinearMap.ker A) := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr equivProd
  -- Restrict the decomposition to points where every shifted coordinate `A x a + c a` is a unit.
  let goodLinear : Finset (σ → K) := Finset.univ.filter fun x => ∀ a : Fin t, A x a + c a ≠ 0
  let equivGood : {x : σ → K // x ∈ goodLinear} ≃
      (Fin t → Kˣ) × LinearMap.ker A :=
    { toFun := fun x =>
        (fun a => Units.mk0 (A x.val a + c a) ((Finset.mem_filter.mp x.property).2 a),
          ⟨x.val - sec (A x.val), by simp only [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩)
      invFun := fun p =>
        ⟨sec (fun a => (p.1 a : K) - c a) + (p.2 : σ → K), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
          simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero, sub_add_cancel]
          exact (p.1 a).ne_zero⟩
      left_inv := fun x => Subtype.ext (by simp [add_sub_cancel])
      right_inv := fun p => by
        refine Prod.ext (funext fun a => Units.ext ?_) (Subtype.ext ?_)
        · simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero, sub_add_cancel,
            Units.val_mk0]
        · ext i
          simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero,
            add_sub_cancel_left] }
  have hgood_card :
      goodLinear.card = (Fintype.card K - 1) ^ t * Fintype.card (LinearMap.ker A) := by
    rw [← Fintype.card_coe goodLinear, Fintype.card_congr equivGood]
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_units]
  rw [hgood_card, hcard_total]
  ring

open Classical in
/-- **High-rank vanishing**: a `DepthThreeTerm` of linear rank at least `t` vanishes outside at
most a `(1 - 1 / q) ^ t` fraction of `K ^ σ`. -/
private theorem card_filter_eval_term_ne_zero_le [Fintype K]
    [Fintype σ] [DecidableEq σ] (T : DepthThreeTerm K σ) {t : ℕ} (ht : t ≤ T.linRank) :
    ((Finset.univ : Finset (σ → K)).filter (fun x => MvPolynomial.eval x T.polynomial ≠ 0)).card *
        (Fintype.card K) ^ t ≤
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  classical
  obtain ⟨b, hmem⟩ := T.exists_basis_coeffs_mem_range
  let e : Fin t ↪ Fin T.linRank := Fin.castLEEmb ht
  let pick (a : Fin t) : Fin T.fanIn := Classical.choose (hmem (e a))
  have hpick (a : Fin t) : T.term.coefficients (pick a) = ((b (e a) : T.linSpace) : σ → K) :=
    Classical.choose_spec (hmem (e a))
  let w : Fin t → σ → K := fun a => T.term.coefficients (pick a)
  let c : Fin t → K := fun a => T.term.constants (pick a)
  have hw_indep : LinearIndependent K w := by
    have hb_indep : LinearIndependent K (fun a : Fin t => ((b (e a) : T.linSpace) : σ → K)) :=
      (b.linearIndependent.comp e e.injective).map' T.linSpace.subtype (Submodule.ker_subtype _)
    simpa [w, hpick] using hb_indep
  -- If `T` is nonzero at `x`, all `t` linearly independent affine factors are nonzero at `x`.
  have hsub : Finset.univ.filter (fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0) ⊆
      Finset.univ.filter (fun x => ∀ a : Fin t, dotLinMap w x a + c a ≠ 0) := by
    intro x hx
    have hx_ne : MvPolynomial.eval x T.polynomial ≠ 0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial] at hx_ne
    simp only [smul_eq_C_mul, map_prod, map_add, map_sum, map_mul, eval_C, eval_X] at hx_ne
    exact Finset.prod_ne_zero_iff.mp hx_ne (pick a) (Finset.mem_univ _)
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq
    (card_filter_affine_ne_zero (surjective_dotLin_of_linearIndependent hw_indep) c)

private theorem exists_aeval_linBasis_eq_polynomial
    [Fintype σ] (T : DepthThreeTerm K σ) :
    ∃ (Y : Fin T.linRank → MvPolynomial σ K) (P : MvPolynomial (Fin T.linRank) K),
      (∀ a, (Y a).totalDegree ≤ 1) ∧ MvPolynomial.aeval Y P = T.polynomial := by
  classical
  obtain ⟨b, _⟩ := T.exists_basis_coeffs_mem_range
  let r := T.linRank
  let Y : Fin r → MvPolynomial σ K := fun a =>
    ∑ i : σ, C (((b a : T.linSpace) : σ → K) i) * X i
  let c (j : Fin T.fanIn) : Fin r → K := fun a =>
    (b.repr ⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩) a
  let P : MvPolynomial (Fin r) K :=
    ∏ j : Fin T.fanIn, ((∑ a : Fin r, C (c j a) * X a) + C (T.term.constants j))
  refine ⟨Y, P, fun a => by total_degree, ?_⟩
  rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  simp only [P, smul_eq_C_mul, map_prod, map_add, map_sum, map_mul, aeval_C, aeval_X,
    algebraMap_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj_vec : T.term.coefficients j =
      ∑ a : Fin r, c j a • ((b a : T.linSpace) : σ → K) := by
    have hcoe := congrArg T.linSpace.subtype
      (b.sum_repr ⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [map_sum] at hcoe
    simpa [c, map_smul] using hcoe.symm
  have hlin : (∑ a : Fin r, C (c j a) * Y a) = ∑ i : σ, C (T.term.coefficients j i) * X i := by
    have hci (i : σ) : T.term.coefficients j i =
        ∑ a : Fin r, c j a * ((b a : T.linSpace) : σ → K) i := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hj_vec i
    sum_ring [Y, hci, map_sum, map_mul]
  rw [hlin]

/-- **Low-rank degree reduction**: a `DepthThreeTerm` of linear rank strictly less than `t` agrees
pointwise on `K ^ σ` with a polynomial of total degree at most `(t - 1) * (q - 1)`. -/
private theorem exists_mvPolynomial_totalDegree_le_of_linRank_lt [Fintype K]
    [Fintype σ] (T : DepthThreeTerm K σ) {t : ℕ} (ht : T.linRank < t) :
    ∃ Q : MvPolynomial σ K,
      Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) ∧
      ∀ x : σ → K, MvPolynomial.eval x Q = MvPolynomial.eval x T.polynomial := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨Y, P, hY_deg, hTP⟩ := T.exists_aeval_linBasis_eq_polynomial
  -- Reduce exponents of `P` modulo `|K| - 1` and substitute back the linear basis forms `Y`.
  let Pred : MvPolynomial (Fin T.linRank) K := reducePolyExponents (Fintype.card K) P
  let Q : MvPolynomial σ K := MvPolynomial.aeval Y Pred
  have hQ_deg : Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    simp only [Q, Pred, reducePolyExponents, map_sum, aeval_monomial, algebraMap_eq]
    total_degree
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    total_degree
    exact (Finset.sum_le_card_nsmul _ _ _ fun a _ => redExp_le hq).trans
      (by simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        Nat.mul_le_mul_right _ (by omega))
  refine ⟨Q, hQ_deg, fun x => ?_⟩
  -- Pull `eval x` through `aeval Y` to apply `eval_reducePolyExponents`.
  have hcomp : RingHom.comp (MvPolynomial.eval x) MvPolynomial.C = RingHom.id K := by
    ext a
    simp
  have haeval_eval (R : MvPolynomial (Fin T.linRank) K) :
      MvPolynomial.eval x (MvPolynomial.aeval Y R) =
        MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) R := by
    rw [MvPolynomial.aeval_def]
    change (MvPolynomial.eval x) (MvPolynomial.eval₂ MvPolynomial.C Y R) = _
    rw [MvPolynomial.hom_eval₂, hcomp]
    rfl
  calc MvPolynomial.eval x Q
      = MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) Pred := haeval_eval Pred
    _ = MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) P :=
        eval_reducePolyExponents (RingHom.id K) P _
    _ = MvPolynomial.eval x (MvPolynomial.aeval Y P) := (haeval_eval P).symm
    _ = MvPolynomial.eval x T.polynomial := by rw [hTP]

end DepthThreeTerm

namespace DepthThreeCircuit

variable {K : Type u} [Field K] {σ : Type v}

open Classical in
private theorem card_highRank_badSet_le [Fintype K]
    [Fintype σ] (D : DepthThreeCircuit K σ) (t : ℕ) :
    (Finset.univ.filter fun x : σ → K =>
      ∃ T ∈ D.terms.filter (fun T => decide (t ≤ T.linRank)),
        MvPolynomial.eval x T.polynomial ≠ 0).card * (Fintype.card K) ^ t ≤
      D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  let highTerms := D.terms.filter (fun T => decide (t ≤ T.linRank))
  let E : Finset (σ → K) :=
    Finset.univ.filter fun x => ∃ T ∈ highTerms, MvPolynomial.eval x T.polynomial ≠ 0
  let termCard (T : DepthThreeTerm K σ) : ℕ :=
    (Finset.univ.filter fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0).card
  have hsub : E ⊆ highTerms.toFinset.biUnion
      (fun T => Finset.univ.filter fun x => MvPolynomial.eval x T.polynomial ≠ 0) := by
    intro x hx
    obtain ⟨T, hT, hne⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr
      ⟨T, List.mem_toFinset.mpr hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  have hle3 : ∑ T ∈ highTerms.toFinset, (termCard T * (Fintype.card K) ^ t) ≤
      highTerms.toFinset.card *
        ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := by
    calc ∑ T ∈ highTerms.toFinset, (termCard T * (Fintype.card K) ^ t)
        ≤ ∑ _T ∈ highTerms.toFinset,
            ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) :=
          Finset.sum_le_sum fun T hT => T.card_filter_eval_term_ne_zero_le
            (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hT)).2)
      _ = highTerms.toFinset.card *
            ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hres : E.card * (Fintype.card K) ^ t ≤
      D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) :=
    calc E.card * (Fintype.card K) ^ t
        ≤ (∑ T ∈ highTerms.toFinset, termCard T) * (Fintype.card K) ^ t :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ T ∈ highTerms.toFinset, (termCard T * (Fintype.card K) ^ t) := Finset.sum_mul _ _ _
      _ ≤ highTerms.toFinset.card *
            ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := hle3
      _ ≤ D.topFanIn * ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) :=
          Nat.mul_le_mul_right _
            ((List.toFinset_card_le highTerms).trans (List.length_filter_le _ _))
      _ = D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by ring
  simpa [E, highTerms] using hres

open Classical in
private theorem list_sum_split_by_rank
    [Fintype σ] (t : ℕ) (pickLow : DepthThreeTerm K σ → MvPolynomial σ K)
    (x : σ → K) (hpick : ∀ T, T.linRank < t →
      MvPolynomial.eval x (pickLow T) = MvPolynomial.eval x T.polynomial)
    (L : List (DepthThreeTerm K σ)) :
    (L.map fun T => MvPolynomial.eval x T.polynomial).sum =
      ((L.filter fun T => decide (T.linRank < t)).map
        fun T => MvPolynomial.eval x (pickLow T)).sum +
      ((L.filter fun T => decide (t ≤ T.linRank)).map
        fun T => MvPolynomial.eval x T.polynomial).sum := by
  induction L with
  | nil => simp
  | cons T rest ih =>
    simp only [List.filter_cons]
    by_cases hlt : T.linRank < t
    · have hle : ¬(t ≤ T.linRank) := by omega
      simp only [List.map_cons, List.sum_cons, decide_eq_true_eq, hlt, hle, ↓reduceIte, ih,
        hpick T hlt]
      abel
    · have hle : t ≤ T.linRank := by omega
      simp only [List.map_cons, List.sum_cons, decide_eq_true_eq, hlt, hle, ↓reduceIte, ih]
      abel

/-- **Finite-field rank-splitting lemma**: for every `DepthThreeCircuit` `D` over `F_q` and any rank
threshold `t`, there exist a bad set `E ⊆ K ^ σ` of size at most
`D.topFanIn * ((q - 1) / q) ^ t * q ^ |σ|` and a polynomial `Q` of total degree at most
`(t - 1) * (q - 1)` agreeing with `D.polynomial` everywhere on `(K ^ σ) \ E`. -/
theorem exists_lowDegree_approx [Fintype K]
    [Fintype σ] (D : DepthThreeCircuit K σ) (t : ℕ) :
    ∃ (E : Finset (σ → K)) (Q : MvPolynomial σ K),
      E.card * (Fintype.card K) ^ t ≤
        D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) ∧
      Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) ∧
      ∀ x : σ → K, x ∉ E → MvPolynomial.eval x Q = MvPolynomial.eval x D.polynomial := by
  classical
  -- Partition `D.terms` by linear rank `< t` vs `≥ t`, and collect the bad set `E` of high-rank
  -- non-vanishing points.
  let highTerms := D.terms.filter (fun T => decide (t ≤ T.linRank))
  let lowTerms := D.terms.filter (fun T => decide (T.linRank < t))
  let E : Finset (σ → K) :=
    Finset.univ.filter fun x => ∃ T ∈ highTerms, MvPolynomial.eval x T.polynomial ≠ 0
  -- Replace each low-rank term by its reduced-degree equivalent and sum them into `Q`.
  let pickLow (T : DepthThreeTerm K σ) : MvPolynomial σ K :=
    if h : T.linRank < t then
      Classical.choose (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt h)
    else 0
  have hpick_deg (T : DepthThreeTerm K σ) :
      (pickLow T).totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    total_degree
    exact (Classical.choose_spec (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt ‹_›)).1
  let Q : MvPolynomial σ K := (lowTerms.map pickLow).sum
  have hQ_deg : Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    change (lowTerms.map pickLow).sum.totalDegree ≤ _
    induction lowTerms with
    | nil => simp
    | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (totalDegree_add _ _).trans (max_le (hpick_deg T) ih)
  -- Outside `E`, all high-rank terms vanish, so `Q` agrees pointwise with `D.polynomial`.
  refine ⟨E, Q, by convert D.card_highRank_badSet_le t, hQ_deg, fun x hx => ?_⟩
  have hhigh_zero : (highTerms.map fun T => MvPolynomial.eval x T.polynomial).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hy
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hT, hne⟩)
  have hpick_eval (T : DepthThreeTerm K σ) (hlt : T.linRank < t) :
      MvPolynomial.eval x (pickLow T) = MvPolynomial.eval x T.polynomial := by
    simp only [pickLow, hlt, ↓reduceDIte]
    exact (Classical.choose_spec (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt hlt)).2 x
  have hsplit := list_sum_split_by_rank t pickLow x hpick_eval D.terms
  simp only [Q, DepthThreeCircuit.polynomial, map_list_sum, List.map_map, Function.comp_def]
  rw [hsplit]
  change _ = _ + (highTerms.map fun T => MvPolynomial.eval x T.polynomial).sum
  rw [hhigh_zero, add_zero]

end DepthThreeCircuit

end FiniteFieldRankSplitting

end Cslib.Circuits.Arithmetic
