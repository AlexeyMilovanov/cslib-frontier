/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.MCSP.CommunicationCut
public import CslibFrontier.Computability.MCSP.Restrictions
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.Data.Code.ReedMuller
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-degree Reed–Muller test and linear-size circuits

The computable Reed–Muller degree test `isDeg d m` and its linear-size De Morgan circuit/formula
constructions are original to this formalization, while [KabanetsCai2000] and
[OliveiraPichSanthanam2019] are cited for MCSP/GapMCSP and [Reed1954] and [Muller1954] for
Reed–Muller polynomial spaces over `𝔽₂`.

We define the computable `𝔽₂`-algebraic-degree-`≤ d` test `isDegFn d m` (and its `2 ^ m`-bit
truth-table form `isDeg d m`) and prove that for fixed `d`:
1. Via `Cslib.BitString.bitEquiv`, `isDegFn d m f = true` holds if and only if the `ZMod 2`
   evaluation table of `f` belongs to `Cslib.Code.reedMuller (ZMod 2) m d`
   (`isDegFn_eq_true_iff_mem_reedMuller`, `isDeg_eq_true_iff_mem_reedMuller`);
2. `isDegFn d m` is closed under XOR, complement, and degree addition under AND, and accepts every
   constant, linear (`a ⬝ᵥ z`), and rank-1 quadratic function (`isDegFn_two_rankOneQuad`);
3. `isDeg d m` is invariant under every invertible `𝔽₂`-affine bijection
   `e : BitString m ≃ BitString m` with `IsAffine e` (`isDeg_agl_invariant`), output complement
   (`isDeg_notTable`), and De Morgan truth-table duality (`isDeg_dualTable`);
4. `isDeg d m` accepts `2 ^ rmDim d m` truth tables (`card_accepting_isDeg`); at `d = 2`
   this obeys `(acceptingTables (isDeg 2 m)).card ≤ 2 ^ descriptionBitBound m`
   (`card_accepting_isDeg2_le_mcspBound`), whereas for `3 ≤ d` and `1024 ≤ m` it strictly
   exceeds `2 ^ descriptionBitBound m` (`mcspBound_lt_card_accepting_isDeg`);
5. `isDeg d m` has De Morgan circuits of size linear in `2 ^ m` (`complexity_isDeg_le`:
   `≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d`, hence `≤ 10 * 2 ^ m + m ^ 2` at `d = 2`;
   and uniformly `< (4 * d + 3) * 2 ^ m` by `complexity_isDeg_lt_mul`) and
   De Morgan formulas of leaf size linear in `2 ^ m` (`formulaSize_isDeg_le`:
   `≤ 2 * 4 ^ d * 2 ^ m`, hence `≤ 32 * 2 ^ m` at `d = 2`).

We also exhibit explicit point (`pointFn` for `d < m` and `3 ≤ m`) and 9-bit prefix
(`CommunicationCut.probe`) witnesses accepted by `mcspSquare` and rejected by `isDeg d`, as well as
the cubic witness `monomial3` rejected by `isDeg 2` (`isDeg_monomial3_false`).

## Main definitions

* `Cslib.MCSP.PolynomialBarrier.isDegFn`, `Cslib.MCSP.PolynomialBarrier.isDeg`: computable
  `𝔽₂`-degree-`≤ d` test on `BooleanFunction m` and `2 ^ m`-bit truth tables.
* `Cslib.MCSP.PolynomialBarrier.rmDim`: Reed–Muller `𝔽₂`-dimension `∑ j ≤ d, m.choose j`.
* `Cslib.MCSP.PolynomialBarrier.pointFn`: explicit separation witness against fixed-degree tests.
* `Cslib.MCSP.PolynomialBarrier.monomial3`: cubic witness rejected by `isDeg 2`.

## Main results

* `Cslib.MCSP.PolynomialBarrier.isDegFn_eq_true_iff_mem_reedMuller`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_eq_true_iff_mem_reedMuller`: equivalence between the
  computable cofactor test and `Cslib.Code.reedMuller (ZMod 2) m d`.
* `Cslib.MCSP.PolynomialBarrier.isDegFn_two_rankOneQuad`: rank-1 quadratic functions have degree
  at most `2`.
* `Cslib.MCSP.PolynomialBarrier.isDeg_agl_invariant`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_dualTable`: invariance under `AGL(m, 𝔽₂)` and De Morgan
  truth-table duality.
* `Cslib.MCSP.PolynomialBarrier.card_accepting_isDeg`,
  `Cslib.MCSP.PolynomialBarrier.card_accepting_isDeg2_le_mcspBound`,
  `Cslib.MCSP.PolynomialBarrier.mcspBound_lt_card_accepting_isDeg`: exact count `2 ^ rmDim d m`,
  MCSP sparsity bound at degree `2`, and failure of that bound for `3 ≤ d` and `1024 ≤ m`.
* `Cslib.MCSP.PolynomialBarrier.complexity_isDeg_le`,
  `Cslib.MCSP.PolynomialBarrier.complexity_isDeg2_le`,
  `Cslib.MCSP.PolynomialBarrier.complexity_isDeg_lt_mul`,
  `Cslib.MCSP.PolynomialBarrier.formulaSize_isDeg_le`: linear De Morgan circuit and formula size
  upper bounds for `isDeg d m`.
* `Cslib.MCSP.PolynomialBarrier.mcspSquare_ne_isDeg_of_pointFn`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_prefix_probe_sep_32`: explicit separations against
  `mcspSquare`.
* `Cslib.MCSP.PolynomialBarrier.isDeg_monomial3_false`: `isDeg 2 m` rejects `monomial3 m hm`.

## References

* [I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*][Reed1954]
* [D. E. Muller, *Application of Boolean algebra to switching circuit design and to error
  detection*][Muller1954]
* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [I. C. Oliveira, J. Pich, R. Santhanam, *Hardness magnification near state-of-the-art lower
  bounds*][OliveiraPichSanthanam2019]
-/

public section

namespace Cslib.MCSP.PolynomialBarrier

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.CommunicationCut
open scoped Finset

/-! ### Recursive `𝔽₂`-degree-`≤ d` test and algebraic closure -/

/-- Recursive `𝔽₂`-algebraic-degree-`≤ d` test for a Boolean function `f : BitString m → Bool`. -/
@[expose] def isDegFn : (d m : ℕ) → BooleanFunction m → Bool
  | 0, _, f => decide (∀ z, f z = f 0)
  | _ + 1, 0, _ => true
  | d + 1, m + 1, f =>
      isDegFn (d + 1) m (fun y => f (Fin.cons false y)) &&
      isDegFn d m (fun y => f (Fin.cons false y) ^^ f (Fin.cons true y))

/-- Truth-table formulation of the `𝔽₂`-degree-`≤ d` test on `2 ^ m`-bit strings. -/
@[expose] def isDeg (d m : ℕ) : BooleanFunction (2 ^ m) :=
  fun T => isDegFn d m ((MCSP.truthTable m).symm T)

/-- Evaluating `isDeg d m` on `MCSP.truthTable m f` recovers `isDegFn d m f`. -/
@[simp] theorem isDeg_truthTable (d m : ℕ) (f : BooleanFunction m) :
    isDeg d m (MCSP.truthTable m f) = isDegFn d m f := by
  simp [isDeg]

private def degreeValues {m : ℕ} (f : BooleanFunction m) : BitString m → ZMod 2 :=
  fun x => bitVal (ZMod 2) (f x)

private theorem monomial_cons {m : ℕ} (S : Finset (Fin (m + 1))) :
    let T := Finset.univ.filter fun i : Fin m => i.succ ∈ S
    (#T + (if 0 ∈ S then 1 else 0) = #S) ∧
      ∀ b y, monomial (ZMod 2) S (Fin.cons b y) =
        (if 0 ∈ S then bitVal (ZMod 2) b else 1) * monomial (ZMod 2) T y := by
  intro T
  have hn : (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := by simp
  have ht (i : Fin m) : i.succ ∈ T.map (Fin.succEmb m) ↔ i.succ ∈ S := by simp [T]
  have hm (x : BitString (m + 1)) :
      monomial (ZMod 2) (T.map (Fin.succEmb m)) x = monomial (ZMod 2) T (Fin.tail x) := by
    simp [monomial, Finset.prod_map, Fin.tail]
  by_cases h : (0 : Fin (m + 1)) ∈ S
  · have he : insert 0 (T.map (Fin.succEmb m)) = S := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h]
      · simp [ht]
    constructor
    · simpa only [h, ite_true, Finset.card_insert_of_notMem hn, Finset.card_map] using
        (congrArg Finset.card he)
    · intro b y
      have hsplit (x : BitString (m + 1)) :
          monomial (ZMod 2) S x =
            bitVal (ZMod 2) (x 0) * monomial (ZMod 2) (T.map (Fin.succEmb m)) x := by
        conv_lhs => rw [← he]
        simp [monomial, Finset.prod_insert hn]
      rw [hsplit, hm, Fin.cons_zero, Fin.tail_cons, ite_eq_left h]
  · have he : T.map (Fin.succEmb m) = S := by
      ext i
      exact Fin.cases (by simp [h, hn]) ht i
    refine ⟨?_, fun b y => by simpa [he, h] using hm (Fin.cons b y)⟩
    simpa only [h, ite_false, Nat.add_zero, Finset.card_map] using congrArg Finset.card he

private theorem lowDegree_tail {m d : ℕ} {u : BitString m → ZMod 2}
    (hu : u ∈ lowDegree (ZMod 2) (Fin m) d) :
    (fun x : BitString (m + 1) => u (Fin.tail x)) ∈ lowDegree (ZMod 2) (Fin (m + 1)) d := by
  induction hu using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    convert monomial_mem_lowDegree (R := ZMod 2) (S := S.map (Fin.succEmb m))
      (by simpa using hS : #((S : Finset (Fin m)).map (Fin.succEmb m)) ≤ d) using 1
    funext x
    simp [monomial, Finset.prod_map, Fin.tail]
  | zero => exact Submodule.zero_mem _
  | add g h _ _ hg hh => exact Submodule.add_mem _ hg hh
  | smul a g _ hg => exact Submodule.smul_mem _ a hg

private theorem lowDegree_cons_iff {m d : ℕ} {f : BitString (m + 1) → ZMod 2} :
    f ∈ lowDegree (ZMod 2) (Fin (m + 1)) (d + 1) ↔
      (fun x => f (Fin.cons false x)) ∈ lowDegree (ZMod 2) (Fin m) (d + 1) ∧
      (fun x => f (Fin.cons false x) + f (Fin.cons true x)) ∈ lowDegree (ZMod 2) (Fin m) d := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      change #S ≤ d + 1 at hS
      obtain ⟨hc, he⟩ := monomial_cons S
      by_cases h : (0 : Fin (m + 1)) ∈ S
      · simp only [h, ite_true] at hc he
        simp only [he, bitVal_false, bitVal_true, zero_mul, one_mul, zero_add]
        exact ⟨Submodule.zero_mem _, monomial_mem_lowDegree (by omega)⟩
      · simp only [h, ite_false, Nat.add_zero] at hc he
        simp only [he, one_mul, CharTwo.add_self_eq_zero]
        exact ⟨monomial_mem_lowDegree (by omega), Submodule.zero_mem _⟩
    | zero =>
      refine ⟨Submodule.zero_mem _, ?_⟩
      simpa only [Pi.zero_apply, zero_add] using const_mem_lowDegree (ι := Fin m) d (0 : ZMod 2)
    | add f g _ _ hf hg =>
      refine ⟨Submodule.add_mem _ hf.1 hg.1, ?_⟩
      convert Submodule.add_mem _ hf.2 hg.2 using 1
      funext x
      simp only [Pi.add_apply]
      ring
    | smul a f _ hf =>
      refine ⟨Submodule.smul_mem _ a hf.1, ?_⟩
      convert Submodule.smul_mem _ a hf.2 using 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_add]
  · rintro ⟨h0, h1⟩
    have H := Submodule.add_mem _ (lowDegree_tail h0) (by
      simpa only [Nat.add_comm 1 d] using mul_mem_lowDegree (bitVal_mem_lowDegree
        (R := ZMod 2) (0 : Fin (m + 1))) (lowDegree_tail h1))
    convert H using 1
    funext x
    obtain ⟨b, y, rfl⟩ : ∃ (b : Bool) (y : BitString m), Fin.cons b y = x :=
      ⟨x 0, Fin.tail x, Fin.cons_self_tail x⟩
    cases b <;> simp [Fin.tail_cons, ← add_assoc, CharTwo.add_self_eq_zero]

private theorem lowDegree_zero_iff {m : ℕ} {f : BitString m → ZMod 2} :
    f ∈ lowDegree (ZMod 2) (Fin m) 0 ↔ ∀ x, f x = f 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      have h : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      simp [h]
    | zero => simp
    | add g h _ _ hg hh => simp [hg, hh]
    | smul a g _ hg => simp [hg]
  · have he : f = fun _ => f 0 := funext h
    rw [he]
    exact const_mem_lowDegree _ _

private theorem isDegFn_eq_true_iff_mem_lowDegree {d m : ℕ} {f : BooleanFunction m} :
    isDegFn d m f = true ↔ degreeValues f ∈ lowDegree (ZMod 2) (Fin m) d := by
  induction m generalizing d with
  | zero =>
    have h : degreeValues f ∈ lowDegree (ZMod 2) (Fin 0) d := by
      rw [show degreeValues f = fun _ => degreeValues f 0 from
        funext fun x => congrArg (degreeValues f) (Subsingleton.elim x 0)]
      exact const_mem_lowDegree _ _
    cases d with
    | zero => simp [isDegFn, h]
    | succ d => simp [isDegFn, h]
  | succ m ih =>
    cases d with
    | zero => simp [isDegFn, lowDegree_zero_iff, degreeValues, bitVal_zmod_two_injective.eq_iff]
    | succ d =>
      simp only [isDegFn, Bool.and_eq_true, ih, lowDegree_cons_iff]
      have he :
          degreeValues (fun y => f (Fin.cons false y) ^^ f (Fin.cons true y)) =
            (fun (y : BitString m) => degreeValues f (Fin.cons false y) +
              degreeValues f (Fin.cons true y)) := funext fun _ => bitVal_xor_of_char_two _ _
      rw [he]
      rfl

private theorem degreePoly_eval {m : ℕ} (P : MvPolynomial (Fin m) (ZMod 2)) (x : BitString m) :
    MvPolynomial.aeval (fun (i : Fin m) (y : BitString m) => bitVal (ZMod 2) (y i)) P x =
      MvPolynomial.eval (bitEquiv.symm ∘ x) P := by
  change (Pi.evalAlgHom (ZMod 2) (fun _ : BitString m => ZMod 2) x)
    (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def]
  simp [Function.comp_def, bitEquiv_symm_apply, MvPolynomial.eval₂_id]

/-- `isDegFn d m f = true` holds exactly when the `ZMod 2` evaluation table of `f` is a
Reed–Muller codeword. -/
theorem isDegFn_eq_true_iff_mem_reedMuller {d m : ℕ} {f : BooleanFunction m} :
    isDegFn d m f = true ↔
      (fun x : Fin m → ZMod 2 => bitEquiv.symm (f (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) m d := by
  rw [isDegFn_eq_true_iff_mem_lowDegree, lowDegree_eq_map_restrictTotalDegree,
    Submodule.mem_map, Cslib.Code.mem_reedMuller]
  simp only [MvPolynomial.mem_restrictTotalDegree]
  refine exists_congr fun P => and_congr_right fun _ => ?_
  constructor
  · intro h
    funext x
    have hx := congrFun h (bitEquiv ∘ x)
    change MvPolynomial.aeval (fun (i : Fin m) (y : BitString m) => bitVal (ZMod 2) (y i)) P
      (bitEquiv ∘ x) = degreeValues f (bitEquiv ∘ x) at hx
    rw [degreePoly_eval] at hx
    simpa [degreeValues, Function.comp_def, bitEquiv_symm_apply] using hx
  · intro h
    funext x
    change MvPolynomial.aeval (fun (i : Fin m) (y : BitString m) => bitVal (ZMod 2) (y i)) P x =
      degreeValues f x
    rw [degreePoly_eval]
    simpa [degreeValues, Function.comp_def, ← bitEquiv_symm_apply] using
      congrFun h (bitEquiv.symm ∘ x)

/-- `isDeg d m T = true` holds if and only if the `ZMod 2` truth-table function of `T` is a
codeword of `Cslib.Code.reedMuller (ZMod 2) m d`. -/
theorem isDeg_eq_true_iff_mem_reedMuller {d m : ℕ} {T : BitString (2 ^ m)} :
    isDeg d m T = true ↔
      (fun x : Fin m → ZMod 2 => bitEquiv.symm ((MCSP.truthTable m).symm T (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) m d :=
  isDegFn_eq_true_iff_mem_reedMuller

/-- Degree `≤ 0` means the function is constant. -/
theorem isDegFn_zero_iff {m : ℕ} {f : BooleanFunction m} :
    isDegFn 0 m f = true ↔ ∀ z : BitString m, f z = f 0 := by
  simp [isDegFn]

/-- Every constant function has degree at most `d`. -/
theorem isDegFn_const (d m : ℕ) (c : Bool) :
    isDegFn d m (fun _ => c) = true :=
  isDegFn_eq_true_iff_mem_lowDegree.mpr (const_mem_lowDegree d (bitVal (ZMod 2) c))

/-- Monotonicity of the degree bound `isDegFn d m`. -/
theorem isDegFn_mono {d₁ d₂ m : ℕ} (hd : d₁ ≤ d₂) {f : BooleanFunction m}
    (hf : isDegFn d₁ m f = true) : isDegFn d₂ m f = true :=
  isDegFn_eq_true_iff_mem_lowDegree.mpr
    (lowDegree_mono hd (isDegFn_eq_true_iff_mem_lowDegree.mp hf))

/-- Pointwise XOR preserves the common degree bound. -/
theorem isDegFn_xor {d m : ℕ} {f g : BooleanFunction m}
    (hf : isDegFn d m f = true) (hg : isDegFn d m g = true) :
    isDegFn d m (fun x => f x ^^ g x) = true := by
  apply isDegFn_eq_true_iff_mem_lowDegree.mpr
  convert Submodule.add_mem _ (isDegFn_eq_true_iff_mem_lowDegree.mp hf)
    (isDegFn_eq_true_iff_mem_lowDegree.mp hg) using 1
  funext x
  exact bitVal_xor_of_char_two _ _

/-- Complementing outputs preserves `isDegFn d m`. -/
theorem isDegFn_not (d m : ℕ) (f : BooleanFunction m) :
    isDegFn d m (fun z => !(f z)) = isDegFn d m f := by
  have hInv (g : BooleanFunction m) : isDegFn d m g = true →
      isDegFn d m (fun z => !(g z)) = true := fun hg => by
    have hEq : (fun z => !(g z)) = fun z => g z ^^ true := by
      funext z; cases g z <;> rfl
    rw [hEq]
    exact isDegFn_xor hg (isDegFn_const d m true)
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, hInv f⟩
  have hEq : f = fun z => !(!(f z)) := by funext z; simp
  rw [hEq]
  exact hInv (fun z => !(f z)) h

/-- Pointwise AND adds the degree bounds. -/
theorem isDegFn_and {d₁ d₂ m : ℕ} {f g : BooleanFunction m}
    (hf : isDegFn d₁ m f = true) (hg : isDegFn d₂ m g = true) :
    isDegFn (d₁ + d₂) m (fun z => f z && g z) = true := by
  apply isDegFn_eq_true_iff_mem_lowDegree.mpr
  convert mul_mem_lowDegree (isDegFn_eq_true_iff_mem_lowDegree.mp hf)
    (isDegFn_eq_true_iff_mem_lowDegree.mp hg) using 1
  funext x
  simp only [degreeValues, Pi.mul_apply, ← bitEquiv_symm_apply, ← map_mul]
  rfl

/-- Every coordinate projection has degree at most `1`. -/
theorem isDegFn_one_coord (m : ℕ) (i : Fin m) :
    isDegFn 1 m (fun z => z i) = true :=
  isDegFn_eq_true_iff_mem_lowDegree.mpr (bitVal_mem_lowDegree i)

/-- Sums of coordinate subsets over `𝔽₂` have degree at most `1`. -/
private theorem isDegFn_one_add_sum (m : ℕ) (c : Bool) (T : Finset (Fin m)) :
    isDegFn 1 m (fun z => c + ∑ j ∈ T, z j) = true := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, add_zero] using isDegFn_const 1 m c
  | @insert j S hj ih =>
    have hEq : (fun z : BitString m => c + ∑ i ∈ insert j S, z i) =
        fun z => z j ^^ (c + ∑ i ∈ S, z i) := funext fun z => by
      rw [Finset.sum_insert hj, add_left_comm]
      generalize z j = a
      generalize c + ∑ i ∈ S, z i = b
      cases a <;> cases b <;> rfl
    rw [hEq]
    exact isDegFn_xor (isDegFn_one_coord m j) ih

/-- Every linear inner product `z ↦ a ⬝ᵥ z` has `𝔽₂`-degree at most `1`. -/
theorem isDegFn_one_dot (m : ℕ) (a : BitString m) :
    isDegFn 1 m (fun z => a ⬝ᵥ z) = true := by
  have hEq : (fun z : BitString m => a ⬝ᵥ z) =
      fun z => false + ∑ j ∈ Finset.univ.filter (fun i => a i = true), z j := by
    funext z
    rw [dotProduct, Finset.sum_filter]
    have h0 : false + ∑ x : Fin m, (if a x = true then z x else 0) =
        ∑ x : Fin m, (if a x = true then z x else 0) := zero_add _
    rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases a i <;> cases z i <;> rfl
  rw [hEq]
  exact isDegFn_one_add_sum m false _

/-- Every rank-1 quadratic function `z ↦ b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))`
has `𝔽₂`-degree at most `2`. -/
theorem isDegFn_two_rankOneQuad (m : ℕ) (b0 : Bool) (a c d : BitString m) :
    isDegFn 2 m (fun z => b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))) = true := by
  have hAff : isDegFn 2 m (fun z => b0 ^^ (a ⬝ᵥ z)) = true :=
    isDegFn_mono (by omega : 1 ≤ 2) (isDegFn_xor (isDegFn_const 1 m b0) (isDegFn_one_dot m a))
  have hQuad : isDegFn 2 m (fun z => (c ⬝ᵥ z) && (d ⬝ᵥ z)) = true :=
    isDegFn_and (isDegFn_one_dot m c) (isDegFn_one_dot m d)
  exact isDegFn_xor hAff hQuad

/-! ### `AGL(m, 𝔽₂)` and De Morgan duality invariance -/

private theorem boolFn_succ_decomp {k : ℕ} (f : BooleanFunction (k + 1)) (w : BitString (k + 1)) :
    f w = (f (Fin.cons false (Fin.tail w)) ^^
      (w 0 && (f (Fin.cons false (Fin.tail w)) ^^ f (Fin.cons true (Fin.tail w))))) := by
  cases hw : w 0 with
  | false =>
    have hW : Fin.cons false (Fin.tail w) = w := by
      simpa [hw] using Fin.cons_self_tail w
    rw [hW]
    generalize f w = x
    generalize f (Fin.cons true (Fin.tail w)) = y
    cases x <;> cases y <;> decide
  | true =>
    have hW : Fin.cons true (Fin.tail w) = w := by
      simpa [hw] using Fin.cons_self_tail w
    rw [hW]
    generalize f (Fin.cons false (Fin.tail w)) = x
    generalize f w = y
    cases x <;> cases y <;> decide

private theorem isDegFn_one_of_isAffine {m : ℕ} {g : BitString m → Bool} (hg : IsAffine g) :
    isDegFn 1 m g = true := by
  obtain ⟨T, -, hT⟩ := exists_affine_of_add_add (M := Finset.univ)
    (fun u u' h => congrArg g (funext fun j => h j (Finset.mem_univ j))) hg
  have hEq : g = fun z => g 0 + ∑ j ∈ T, z j := funext hT
  rw [hEq]
  exact isDegFn_one_add_sum m (g 0) T

/-- Composition with any `𝔽₂`-affine map (`Cslib.BitString.IsAffine`) preserves `isDegFn d ·`. -/
theorem isDegFn_comp_affine {d m k : ℕ} {f : BooleanFunction k} {Φ : BitString m → BitString k}
    (hf : isDegFn d k f = true) (hΦ : IsAffine Φ) :
    isDegFn d m (fun z => f (Φ z)) = true := by
  induction k generalizing d with
  | zero =>
    have hEq : (fun z => f (Φ z)) = fun _ => f 0 := funext fun z => by
      rw [Subsingleton.elim (Φ z) 0]
    rw [hEq]
    exact isDegFn_const d m _
  | succ k ih =>
    cases d with
    | zero =>
      have hConst := isDegFn_zero_iff.mp hf
      have hEq : (fun z => f (Φ z)) = fun _ => f 0 := funext fun z => hConst (Φ z)
      rw [hEq]
      exact isDegFn_const 0 m _
    | succ d =>
      change isDegFn (d + 1) k _ && isDegFn d k _ = true at hf
      rw [Bool.and_eq_true] at hf
      let f0 : BooleanFunction k := fun y => f (Fin.cons false y)
      let df : BooleanFunction k := fun y => f (Fin.cons false y) ^^ f (Fin.cons true y)
      let Φ' : BitString m → BitString k := fun z => Fin.tail (Φ z)
      have hΦ' : IsAffine Φ' := fun x y z => by
        funext j
        exact congrFun (hΦ x y z) j.succ
      have hf0Comp : isDegFn (d + 1) m (fun z => f0 (Φ' z)) = true := ih hf.1 hΦ'
      have hdfComp : isDegFn d m (fun z => df (Φ' z)) = true := ih hf.2 hΦ'
      have h0Comp : isDegFn 1 m (fun z => Φ z 0) = true :=
        isDegFn_one_of_isAffine fun x y z => congrFun (hΦ x y z) 0
      have hProd : isDegFn (1 + d) m (fun z => Φ z 0 && df (Φ' z)) = true :=
        isDegFn_and h0Comp hdfComp
      have hProd' : isDegFn (d + 1) m (fun z => Φ z 0 && df (Φ' z)) = true := by
        simpa [Nat.add_comm] using hProd
      have hEq : (fun z => f (Φ z)) = fun z => f0 (Φ' z) ^^ (Φ z 0 && df (Φ' z)) :=
        funext fun z => boolFn_succ_decomp f (Φ z)
      rw [hEq]
      exact isDegFn_xor hf0Comp hProd'

/-- Full `AGL(m, 𝔽₂)` invariance of `isDeg d m`: every invertible affine bijection on
`BitString m` preserves `isDeg d m`. -/
theorem isDeg_agl_invariant (d m : ℕ) (e : BitString m ≃ BitString m)
    (he : IsAffine e) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => T (BitString.equivFin m (e ((BitString.equivFin m).symm i)))) =
      isDeg d m T := by
  have hes : IsAffine e.symm := fun x y z => e.injective <| by
    calc e (e.symm (x + y + z)) = x + y + z := e.apply_symm_apply _
      _ = e (e.symm x) + e (e.symm y) + e (e.symm z) := by simp only [e.apply_symm_apply]
      _ = e (e.symm x + e.symm y + e.symm z) := (he _ _ _).symm
  have hFn :
      (MCSP.truthTable m).symm
          (fun i => T (BitString.equivFin m (e ((BitString.equivFin m).symm i)))) =
        fun z => (MCSP.truthTable m).symm T (e z) := by
    funext z
    simp [MCSP.truthTable]
  change isDegFn d m ((MCSP.truthTable m).symm _) = isDegFn d m ((MCSP.truthTable m).symm T)
  rw [hFn]
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, fun h => isDegFn_comp_affine h he⟩
  have hEq : (MCSP.truthTable m).symm T = fun z => (MCSP.truthTable m).symm T (e (e.symm z)) :=
    funext fun z => by simp
  rw [hEq]
  exact isDegFn_comp_affine (f := fun w => (MCSP.truthTable m).symm T (e w)) h hes

/-- Complementing truth-table outputs preserves `isDeg d m`. -/
theorem isDeg_notTable (d m : ℕ) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => !(T i)) = isDeg d m T := by
  have hFn : (MCSP.truthTable m).symm (fun i => !(T i)) =
      fun z => !((MCSP.truthTable m).symm T z) := by
    funext z; simp [MCSP.truthTable]
  change isDegFn d m ((MCSP.truthTable m).symm _) = isDegFn d m ((MCSP.truthTable m).symm T)
  rw [hFn]
  exact isDegFn_not d m _

/-- Exact invariance of `isDeg d m` under De Morgan truth-table duality. -/
theorem isDeg_dualTable (d m : ℕ) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => !(T (BitString.equivFin m (fun k => !((BitString.equivFin m).symm i k))))) =
      isDeg d m T := by
  let e : BitString m ≃ BitString m :=
    { toFun := fun x k => !(x k)
      invFun := fun x k => !(x k)
      left_inv := fun x => funext fun k => Bool.not_not (x k)
      right_inv := fun x => funext fun k => Bool.not_not (x k) }
  have he : IsAffine e := fun x y z => funext fun k => by
    simp only [e, Equiv.coe_fn_mk, Pi.add_apply]
    cases x k <;> cases y k <;> cases z k <;> rfl
  rw [isDeg_notTable]
  exact isDeg_agl_invariant d m e he T

/-! ### Exact accepting-table count and sparsity vs `mcspSquare m` -/

/-- Reed–Muller `𝔽₂`-dimension `∑ j ∈ Finset.range (d + 1), m.choose j`. -/
@[expose] def rmDim : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d + 1, m + 1 => rmDim (d + 1) m + rmDim d m

/-- `rmDim 0 m = 1`. -/
@[simp] theorem rmDim_zero (m : ℕ) : rmDim 0 m = 1 := by
  cases m <;> rfl

/-- `rmDim (d + 1) 0 = 1`. -/
@[simp] theorem rmDim_succ_zero (d : ℕ) : rmDim (d + 1) 0 = 1 :=
  rfl

/-- Pascal recurrence for `rmDim`. -/
@[simp] theorem rmDim_succ_succ (d m : ℕ) :
    rmDim (d + 1) (m + 1) = rmDim (d + 1) m + rmDim d m :=
  rfl

/-- Binomial-sum identity `rmDim d m = ∑ j ∈ Finset.range (d + 1), m.choose j`. -/
theorem rmDim_eq_sum_choose (d m : ℕ) :
    rmDim d m = ∑ j ∈ Finset.range (d + 1), m.choose j := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp
    | succ d =>
      rw [rmDim_succ_zero, Finset.sum_range_succ']
      simp
  | succ m ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [rmDim_succ_succ, ih (d + 1), ih d,
        Finset.sum_range_succ' (f := fun j => (m + 1).choose j) (n := d + 1),
        Finset.sum_range_succ' (f := fun j => m.choose j) (n := d + 1)]
      simp only [Nat.choose_zero_right]
      have hSub :
          (∑ k ∈ Finset.range (d + 1), (m.choose (k + 1) + m.choose k)) =
            ∑ k ∈ Finset.range (d + 1), (m + 1).choose (k + 1) :=
        Finset.sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ', Nat.add_comm]
      rw [Finset.sum_add_distrib] at hSub
      omega

/-- `rmDim 2 m = 1 + m + m.choose 2`. -/
private theorem rmDim_two (m : ℕ) : rmDim 2 m = 1 + m + m.choose 2 := by
  rw [rmDim_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.add_assoc]

private def splitXorEquiv (m : ℕ) :
    BooleanFunction (m + 1) ≃ BooleanFunction m × BooleanFunction m where
  toFun f := (fun y => f (Fin.cons false y), fun y => f (Fin.cons false y) ^^ f (Fin.cons true y))
  invFun p := fun z => if z 0 then p.1 (Fin.tail z) ^^ p.2 (Fin.tail z) else p.1 (Fin.tail z)
  left_inv f := funext fun z => by
    cases hz : z 0 with
    | false =>
      have hW : Fin.cons false (Fin.tail z) = z := by
        simpa [hz] using Fin.cons_self_tail z
      simp [hz, hW]
    | true =>
      have hW : Fin.cons true (Fin.tail z) = z := by
        simpa [hz] using Fin.cons_self_tail z
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd hz h),
        show f (Fin.cons true (Fin.tail z)) = f z from by rw [hW]]
      generalize f (Fin.cons false (Fin.tail z)) = x
      generalize f z = y
      cases x <;> cases y <;> decide
  right_inv p := by
    ext y
    · simp [Fin.cons_zero]
    · simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.tail_cons]
      generalize p.1 y = x
      generalize p.2 y = z
      cases x <;> cases z <;> decide

private theorem card_isDegFn (d m : ℕ) :
    (Finset.univ.filter fun f : BooleanFunction m => isDegFn d m f = true).card =
      2 ^ rmDim d m := by
  classical
  induction m generalizing d with
  | zero =>
    cases d with
    | zero =>
      have hSet : (Finset.univ.filter fun f : BooleanFunction 0 => isDegFn 0 0 f = true) =
          Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [isDegFn_zero_iff]
        intro z
        rw [Subsingleton.elim z 0]
      rw [hSet, Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_bool,
        rmDim_zero]
      decide
    | succ d =>
      have hSet : (Finset.univ.filter fun f : BooleanFunction 0 => isDegFn (d + 1) 0 f = true) =
          Finset.univ := by
        ext f; simp [isDegFn]
      rw [hSet, Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_bool,
        rmDim_succ_zero]
      decide
  | succ m ih =>
    cases d with
    | zero =>
      let S :=
        Finset.univ.filter fun f : BooleanFunction (m + 1) => isDegFn 0 (m + 1) f = true
      have hEq :
          S = Finset.image (fun b : Bool => (fun _ : BitString (m + 1) => b)) Finset.univ := by
        ext f
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hf
          refine ⟨f 0, funext fun z => (isDegFn_zero_iff.mp hf z).symm⟩
        · rintro ⟨b, rfl⟩
          exact isDegFn_const 0 (m + 1) b
      have hinj : Function.Injective (fun b : Bool => (fun _ : BitString (m + 1) => b)) := by
        intro b₁ b₂ h
        exact congrFun h 0
      change S.card = _
      rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_bool,
        rmDim_zero, pow_one]
    | succ d =>
      let A := Finset.univ.filter fun g : BooleanFunction m => isDegFn (d + 1) m g = true
      let B := Finset.univ.filter fun h : BooleanFunction m => isDegFn d m h = true
      let S := Finset.univ.filter fun f : BooleanFunction (m + 1) =>
        isDegFn (d + 1) (m + 1) f = true
      have hMap : S.map (splitXorEquiv m).toEmbedding = A ×ˢ B := by
        ext p
        simp only [S, A, B, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, isDegFn, Bool.and_eq_true]
        change (isDegFn (d + 1) m (splitXorEquiv m ((splitXorEquiv m).symm p)).1 = true ∧
            isDegFn d m (splitXorEquiv m ((splitXorEquiv m).symm p)).2 = true) ↔ _
        rw [(splitXorEquiv m).apply_symm_apply]
      have hCard : S.card = A.card * B.card := by
        rw [← Finset.card_map (f := (splitXorEquiv m).toEmbedding), hMap, Finset.card_product]
      change S.card = _
      rw [hCard, ih (d + 1), ih d, rmDim_succ_succ, pow_add]

/-- Exact number of truth tables accepted by `isDeg d m` is `2 ^ rmDim d m`. -/
theorem card_accepting_isDeg (d m : ℕ) :
    (acceptingTables (isDeg d m)).card = 2 ^ rmDim d m := by
  classical
  let A := Finset.univ.filter fun f : BooleanFunction m => isDegFn d m f = true
  have hMap : A.map (MCSP.truthTable m).toEmbedding = acceptingTables (isDeg d m) := by
    ext T
    simp only [A, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_acceptingTables, isDeg]
  rw [← hMap, Finset.card_map, card_isDegFn]

/-- `rmDim 2 m` never exceeds `descriptionBitBound m`. -/
private theorem rmDim_two_le_descriptionBitBound (m : ℕ) :
    rmDim 2 m ≤ descriptionBitBound m := by
  rw [rmDim_two]
  have hChoose : m.choose 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self (m * (m - 1)) 2).trans (by
      have hSub : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      nlinarith [hSub])
  have hm2 : m ≤ m ^ 2 + 1 := by nlinarith
  have hBound : 3 * (m ^ 2 + 1) ≤ descriptionBitBound m := by
    dsimp only [descriptionBitBound, computableFunctionsLogBound]
    nlinarith
  omega

/-- Degree-`≤ 2` Boolean functions satisfy the exact quadratic-MCSP sparsity bound. -/
theorem card_accepting_isDeg2_le_mcspBound (m : ℕ) :
    (acceptingTables (isDeg 2 m)).card ≤ 2 ^ descriptionBitBound m := by
  rw [card_accepting_isDeg]
  exact Nat.pow_le_pow_right (by decide) (rmDim_two_le_descriptionBitBound m)

/-- Original cutoff for the description-count sparsity test: for `3 ≤ d` and `1024 ≤ m`,
`isDeg d m` accepts strictly more than `2 ^ descriptionBitBound m` truth tables (in contrast
with `card_accepting_isDeg2_le_mcspBound` at `d = 2`). -/
theorem mcspBound_lt_card_accepting_isDeg {d m : ℕ} (hd : 3 ≤ d) (hm : 1024 ≤ m) :
    2 ^ descriptionBitBound m < (acceptingTables (isDeg d m)).card := by
  have cubic (k : ℕ) : k ^ 3 ≤ 6 * rmDim 3 k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have htwo : k ^ 2 = 2 * k.choose 2 + k := by
        cases k with
        | zero => simp
        | succ k =>
          have h := Nat.add_one_mul_choose_eq k 1
          rw [Nat.choose_one_right] at h
          nlinarith
      rw [rmDim_succ_succ 2 k, rmDim_two]
      nlinarith
  have grow (a : ℕ) (ha : 64 ≤ a) : (16 * (a + 1)) ^ 2 ≤ 2 ^ a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ 2 a]
      nlinarith
  have hlog : 16 * Nat.clog 2 (m + m ^ 2 + 1) ≤ m := by
    apply (Nat.mul_le_mul_left 16 (show Nat.clog 2 (m + m ^ 2 + 1) ≤ m / 16 from
      Nat.clog_le_of_le_pow ?_)).trans (Nat.mul_div_le m 16)
    calc
      m + m ^ 2 + 1 ≤ (m + 1) ^ 2 := by nlinarith
      _ ≤ (16 * (m / 16 + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2 ^ (m / 16) := grow _ (by omega)
  have hdim : rmDim 3 m ≤ rmDim d m := by
    rw [rmDim_eq_sum_choose, rmDim_eq_sum_choose]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hd))
  have hs : 6 * descriptionBitBound m < m ^ 3 := by
    unfold descriptionBitBound computableFunctionsLogBound
    nlinarith only [Nat.mul_le_mul_left (m ^ 2 + 1) hlog, hm,
      Nat.mul_le_mul_right m hm, Nat.mul_le_mul_right (m ^ 2) hm]
  rw [card_accepting_isDeg]
  exact Nat.pow_lt_pow_right (by decide) (by have := cubic m; omega)

/-! ### Explicit linear-size De Morgan circuit upper bound -/

private def circBound : ℕ → ℕ → ℕ
  | 0, m => 2 * 2 ^ m
  | _ + 1, 0 => 1
  | d + 1, m + 1 => 4 * 2 ^ m + circBound (d + 1) m + circBound d m + 1

private def isDegOn {N : ℕ} (d m : ℕ) (w : BitString m → BooleanFunction N) : BooleanFunction N :=
  fun x => isDegFn d m (fun z => w z x)

private theorem foldBits_synthesis {N m : ℕ} {s : Set (BooleanFunction N)}
    (op : Bool → Bool → Bool) [Std.Commutative op] [Std.Associative op]
    (hop : ∀ f g : BooleanFunction N,
      Synthesis interpretation {f, g} {fun x => op (f x) (g x)} 1)
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s { (fun x => ((Finset.univ : Finset (BitString m)).erase 0).fold
      op (w 0 x) (fun z => w z x)) } (2 ^ m - 1) := by
  simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    BitString.card] using Synthesis.finset_fold op 1 hop (Finset.univ.erase (0 : BitString m))
      (Synthesis.of_mem (hw 0)) (fun z _ => Synthesis.of_mem (hw z))

private theorem isDegOn_zero_synthesis {N m : ℕ} {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {isDegOn 0 m w} (circBound 0 m) := by
  let I := (Finset.univ : Finset (BitString m)).erase 0
  have hAll := foldBits_synthesis (· && ·)
    (fun f g => (Synthesis.of_mem (by simp : f ∈ ({f, g} : Set _))).and
      (Synthesis.of_mem (by simp : g ∈ ({f, g} : Set _)))) w hw
  have hAny := foldBits_synthesis (· || ·)
    (fun f g => (Synthesis.of_mem (by simp : f ∈ ({f, g} : Set _))).or
      (Synthesis.of_mem (by simp : g ∈ ({f, g} : Set _)))) w hw
  have hAllEval (x) : I.fold (· && ·) (w 0 x) (fun z => w z x) = true ↔
      ∀ z, w z x = true := by
    rw [Finset.fold_op_rel_iff_and (op := (· && ·)) (r := fun _ b => b = true)
      (fun {_ a b} => (Bool.and_eq_true a b).to_iff) (c := true)]
    refine ⟨fun ⟨h0, h⟩ z => ?_, fun h => ⟨h 0, fun z _ => h z⟩⟩
    by_cases hz : z = 0
    · simpa only [hz] using h0
    · exact h z (by simp [I, hz])
  have hAnyEval (x) : I.fold (· || ·) (w 0 x) (fun z => w z x) = true ↔
      ∃ z, w z x = true := by
    rw [Finset.fold_op_rel_iff_or (op := (· || ·)) (r := fun _ b => b = true)
      (fun {_ a b} => (Bool.or_eq_true a b).to_iff) (c := true)]
    constructor
    · rintro (h0 | ⟨z, _, hz⟩)
      · exact ⟨0, h0⟩
      · exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      by_cases h : z = 0
      · exact Or.inl (h ▸ hz)
      · exact Or.inr ⟨z, by simp [I, h], hz⟩
  have hAnyFalse (x) : I.fold (· || ·) (w 0 x) (fun z => w z x) = false ↔
      ∀ z, w z x = false := by
    rw [← Bool.not_eq_true, hAnyEval, not_exists]
    exact forall_congr' fun z => (Bool.not_eq_true (w z x)).to_iff
  refine ((hAll.or hAny.not).congr_iff fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
  · change (I.fold (· && ·) (w 0 x) (fun z => w z x) ||
        !(I.fold (· || ·) (w 0 x) (fun z => w z x))) = true ↔ _
    simp only [Bool.or_eq_true, Bool.not_eq_true', hAllEval, hAnyFalse, isDegOn, isDegFn,
      decide_eq_true_eq]
    constructor
    · rintro (h | h) z
      · rw [h z, h 0]
      · rw [h z, h 0]
    · intro h
      cases h0 : w 0 x
      · right
        intro z
        simp [h z, h0]
      · left
        intro z
        rw [h z, h0]
  · have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [show circBound 0 m = 2 * 2 ^ m by cases m <;> rfl]
    omega

private theorem isDegOn_synthesis {N : ℕ} (d m : ℕ) {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {isDegOn d m w} (circBound d m) := by
  induction m generalizing d s with
  | zero =>
    cases d with
    | zero => exact isDegOn_zero_synthesis w hw
    | succ d =>
      exact (Synthesis.of_forall_eq_const true (fun _ => rfl)).mono
        Set.Subset.rfl Set.Subset.rfl (by dsimp [circBound]; omega)
  | succ m ih =>
    cases d with
    | zero => exact isDegOn_zero_synthesis w hw
    | succ d =>
      let w0 : BitString m → BooleanFunction N := fun y => w (Fin.cons false y)
      let w1 : BitString m → BooleanFunction N := fun y => w (Fin.cons true y)
      let wDelta : BitString m → BooleanFunction N := fun y x => w0 y x ^^ w1 y x
      have hDelta : Synthesis interpretation s (Set.range wDelta) (4 * 2 ^ m) := by
        have hFam := Synthesis.family wDelta (fun _ => 4) fun y =>
          (Synthesis.of_mem (hw (Fin.cons false y))).xor (Synthesis.of_mem (hw (Fin.cons true y)))
        simpa [Finset.sum_const, smul_eq_mul, BitString.card, Nat.mul_comm] using hFam
      have h0 := ih (d + 1) (s := s ∪ Set.range wDelta) w0 (fun y => Set.mem_union_left _ (hw _))
      have h1 := ih d (s := s ∪ Set.range wDelta) wDelta (fun y => Set.mem_union_right _ ⟨y, rfl⟩)
      have hBoth := h0.and h1
      have hEq : (fun x => isDegOn (d + 1) m w0 x && isDegOn d m wDelta x) =
          isDegOn (d + 1) (m + 1) w := funext fun x => rfl
      rw [hEq] at hBoth
      have hFull := hDelta.trans hBoth
      exact hFull.mono Set.Subset.rfl Set.Subset.rfl (by dsimp [circBound]; omega)

private theorem circBound_zero (m : ℕ) : circBound 0 m = 2 * 2 ^ m := by
  cases m <;> rfl

private theorem circBound_one_le (m : ℕ) : circBound 1 m ≤ 6 * 2 ^ m + m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hStep : circBound 1 (m + 1) = 4 * 2 ^ m + circBound 1 m + circBound 0 m + 1 := rfl
    rw [hStep, circBound_zero, pow_succ]
    omega

private theorem circBound_two_le (m : ℕ) : circBound 2 m ≤ 10 * 2 ^ m + m ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hStep : circBound 2 (m + 1) = 4 * 2 ^ m + circBound 2 m + circBound 1 m + 1 := rfl
    have h1 := circBound_one_le m
    rw [hStep, pow_succ]
    nlinarith

private theorem poly_slack_step (a d : ℕ) :
    (d + 2) * (a + 1) ^ (d + 2) + (d + 1) * (a + 1) ^ (d + 1) + 1 ≤
      (d + 2) * (a + 2) ^ (d + 2) := by
  have hBase : ∀ k ≥ 2, (a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1 ≤ (a + 2) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show 2 - 1 = 1 by rfl]
      nlinarith
    | succ k hk ihk =>
      have hSplit : (a + 1) ^ k = (a + 1) ^ (k - 1) * (a + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hMul : ((a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1) * (a + 2) ≤ (a + 2) ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right (a + 2) ihk
      have hMid : (a + 1) ^ (k + 1) + (k + 1) * (a + 1) ^ k + 1 ≤
          ((a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1) * (a + 2) := by
        have hLHS : (a + 1) ^ (k + 1) + (k + 1) * (a + 1) ^ k + 1 =
            (a + 1) ^ k * (a + 1) + k * (a + 1) ^ k + (a + 1) ^ k + 1 := by
          rw [pow_succ]; ring
        have hRHS : ((a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1) * (a + 2) =
            (a + 1) ^ k * (a + 1) + (a + 1) ^ k + k * ((a + 1) ^ (k - 1) * (a + 1)) +
              k * (a + 1) ^ (k - 1) + a + 2 := by ring
        rw [hLHS, hRHS, ← hSplit]
        omega
      rw [show k + 1 - 1 = k by omega]
      exact hMid.trans hMul
  have h2 := hBase (d + 2) (by omega)
  rw [show d + 2 - 1 = d + 1 by omega] at h2
  have hMul : (d + 2) * ((a + 1) ^ (d + 2) + (d + 2) * (a + 1) ^ (d + 1) + 1) ≤
      (d + 2) * (a + 2) ^ (d + 2) := Nat.mul_le_mul_left (d + 2) h2
  have hQuad : d + 1 ≤ (d + 2) * (d + 2) := by nlinarith
  have hY : (d + 1) * (a + 1) ^ (d + 1) ≤ (d + 2) * (d + 2) * (a + 1) ^ (d + 1) :=
    Nat.mul_le_mul_right _ hQuad
  have hOne : 1 ≤ d + 2 := by omega
  have hExp : (d + 2) * ((a + 1) ^ (d + 2) + (d + 2) * (a + 1) ^ (d + 1) + 1) =
      (d + 2) * (a + 1) ^ (d + 2) + (d + 2) * (d + 2) * (a + 1) ^ (d + 1) + (d + 2) := by ring
  omega

private theorem circBound_le (d m : ℕ) :
    circBound d m ≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      change 1 ≤ (4 * (d + 1) + 2) * 2 ^ 0 + (d + 1) * (0 + 1) ^ (d + 1)
      simp only [pow_zero, Nat.mul_one]
      omega
  | succ m ih =>
    cases d with
    | zero =>
      rw [circBound_zero]
      omega
    | succ d =>
      cases d with
      | zero =>
        have h1 := circBound_one_le (m + 1)
        simp only [Nat.zero_add, Nat.mul_one, pow_one]
        omega
      | succ d =>
        change circBound (d + 2) (m + 1) ≤
          (4 * (d + 2) + 2) * 2 ^ (m + 1) + (d + 2) * (m + 2) ^ (d + 2)
        have hA := ih (d + 2)
        have hB := ih (d + 1)
        have hP := poly_slack_step m d
        have hStep : circBound (d + 2) (m + 1) =
            4 * 2 ^ m + circBound (d + 2) m + circBound (d + 1) m + 1 := rfl
        have hAlg : 4 * 2 ^ m + (4 * (d + 2) + 2) * 2 ^ m + (4 * (d + 1) + 2) * 2 ^ m ≤
            (4 * (d + 2) + 2) * 2 ^ (m + 1) := by
          rw [pow_succ 2 m]
          nlinarith
        omega

private theorem complexity_isDeg_le_circBound (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) ≤ circBound d m := by
  have hSyn := isDegOn_synthesis d m (N := 2 ^ m) (s := inputs (2 ^ m))
    (fun z => fun T : BitString (2 ^ m) => T (BitString.equivFin m z))
    (fun z => ⟨BitString.equivFin m z, rfl⟩)
  have hEq : isDegOn d m (fun z => fun T : BitString (2 ^ m) => T (BitString.equivFin m z)) =
      isDeg d m := rfl
  rw [hEq] at hSyn
  exact hSyn.complexity_le

/-- Explicit linear-size De Morgan circuit upper bound for `isDeg d m`. -/
theorem complexity_isDeg_le (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) ≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d :=
  (complexity_isDeg_le_circBound d m).trans (circBound_le d m)

/-- At `d = 2`, `isDeg 2 m` has De Morgan circuit complexity at most `10 * 2 ^ m + m ^ 2`. -/
theorem complexity_isDeg2_le (m : ℕ) :
    complexity interpretation (single (isDeg 2 m)) ≤ 10 * 2 ^ m + m ^ 2 :=
  (complexity_isDeg_le_circBound 2 m).trans (circBound_two_le m)

/-- Original uniform De Morgan circuit upper bound for `isDeg d m`: strictly fewer than
`(4 * d + 3) * 2 ^ m` gates for every degree `d` and arity `m`, absorbing the additive
polynomial term of `complexity_isDeg_le` into one extra gate per truth-table entry. -/
theorem complexity_isDeg_lt_mul (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) < (4 * d + 3) * 2 ^ m := by
  apply (complexity_isDeg_le_circBound d m).trans_lt
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      rw [circBound, pow_zero, Nat.mul_one]
      omega
  | succ m ih =>
    cases d with
    | zero =>
      rw [circBound_zero]
      have := Nat.two_pow_pos (m + 1)
      omega
    | succ d =>
      rw [circBound, pow_succ 2 m]
      nlinarith only [ih d, ih (d + 1)]

/-! ### Explicit linear-size De Morgan formula leaf-size upper bound -/

private theorem leafSize_bind_mul_le {k n c : ℕ} (G : Fin k → Formula signature n)
    (hG : ∀ i, (G i).leafSize ≤ c) (F : Formula signature k) :
    (F.bind G).leafSize ≤ c * F.leafSize := by
  induction F with
  | input i => simpa using hG i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSize_gate, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih j

private def andAllFormula {n : ℕ} : (m : ℕ) → (BitString m → Formula signature n) →
    Formula signature n
  | 0, F => F 0
  | m + 1, F =>
      (andAllFormula m fun y => F (Fin.cons false y)).and
        (andAllFormula m fun y => F (Fin.cons true y))

private theorem eval_andAllFormula {n : ℕ} (m : ℕ) (F : BitString m → Formula signature n)
    (x : BitString n) :
    (andAllFormula m F).eval interpretation x = true ↔
      ∀ z : BitString m, (F z).eval interpretation x = true := by
  induction m with
  | zero =>
    change (F 0).eval interpretation x = true ↔ _
    exact ⟨fun h z => by rwa [Subsingleton.elim z 0], fun h => h 0⟩
  | succ m ih =>
    simp only [andAllFormula, Formula.eval_and, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ z
      have hz := Fin.cons_self_tail z
      cases hz0 : z 0
      · have : z = Fin.cons false (Fin.tail z) := by simpa [hz0] using hz.symm
        rw [this]; exact h0 _
      · have : z = Fin.cons true (Fin.tail z) := by simpa [hz0] using hz.symm
        rw [this]; exact h1 _
    · intro h
      exact ⟨fun y => h _, fun y => h _⟩

private theorem leafSize_andAllFormula {n : ℕ} (m : ℕ) (F : BitString m → Formula signature n)
    (hF : ∀ z, (F z).leafSize = 1) :
    (andAllFormula m F).leafSize = 2 ^ m := by
  induction m with
  | zero => simpa [andAllFormula] using hF 0
  | succ m ih =>
    simp only [andAllFormula, Formula.leafSize_and]
    rw [ih (fun y => F (Fin.cons false y)) (fun y => hF _),
      ih (fun y => F (Fin.cons true y)) (fun y => hF _), pow_succ]
    omega

private def idx0 {m : ℕ} (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  BitString.equivFin (m + 1) (Fin.cons false ((BitString.equivFin m).symm i))

private def idx1 {m : ℕ} (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  BitString.equivFin (m + 1) (Fin.cons true ((BitString.equivFin m).symm i))

private def degFormula : (d m : ℕ) → Formula signature (2 ^ m)
  | 0, m =>
      (andAllFormula m fun z => Formula.input (BitString.equivFin m z)).or
        (andAllFormula m fun z => (Formula.input (BitString.equivFin m z)).not)
  | _ + 1, 0 => Formula.const true
  | d + 1, m + 1 =>
      ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
        ((degFormula d m).bind fun i => (Formula.input (idx0 i)).xor (Formula.input (idx1 i)))

private theorem degFormula_zero_computes (m : ℕ) :
    (degFormula 0 m).Computes interpretation (isDeg 0 m) := by
  intro T
  have hEq0 : degFormula 0 m =
      (andAllFormula m fun z => Formula.input (BitString.equivFin m z)).or
        (andAllFormula m fun z => (Formula.input (BitString.equivFin m z)).not) := by
    cases m <;> rfl
  rw [hEq0, Formula.eval_or, isDeg]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, eval_andAllFormula, Formula.eval_not, Formula.eval_input,
    isDegFn, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro (hT | hF) z
    · have h0 := hT 0
      have hz := hT z
      change T (BitString.equivFin m z) = T (BitString.equivFin m 0)
      exact hz.trans h0.symm
    · have h0 := hF 0
      have hz := hF z
      change T (BitString.equivFin m z) = T (BitString.equivFin m 0)
      exact hz.trans h0.symm
  · intro h
    cases h0 : T (BitString.equivFin m 0)
    · right
      intro z
      have hz : T (BitString.equivFin m z) = T (BitString.equivFin m 0) := h z
      rw [hz, h0]
    · left
      intro z
      have hz : T (BitString.equivFin m z) = T (BitString.equivFin m 0) := h z
      rw [hz, h0]

private theorem degFormula_computes (d m : ℕ) :
    (degFormula d m).Computes interpretation (isDeg d m) := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => exact degFormula_zero_computes 0
    | succ d =>
      intro T
      rfl
  | succ m ih =>
    cases d with
    | zero => exact degFormula_zero_computes (m + 1)
    | succ d =>
      intro T
      change (((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
          ((degFormula d m).bind fun i =>
            (Formula.input (idx0 i)).xor (Formula.input (idx1 i)))).eval interpretation T =
        isDeg (d + 1) (m + 1) T
      simp only [Formula.eval_and, Formula.eval_bind, Formula.eval_xor, Formula.eval_input]
      have h0 :
          (degFormula (d + 1) m).eval interpretation (fun i => T (idx0 i)) =
            isDegFn (d + 1) m (fun y => (MCSP.truthTable (m + 1)).symm T (Fin.cons false y)) := by
        have hComp := ih (d + 1)
          (MCSP.truthTable m (fun y => (MCSP.truthTable (m + 1)).symm T (Fin.cons false y)))
        have hIn : (fun i => T (idx0 i)) =
            MCSP.truthTable m (fun y => (MCSP.truthTable (m + 1)).symm T (Fin.cons false y)) := by
          funext i
          simp [idx0, MCSP.truthTable]
        rw [hIn, hComp, isDeg_truthTable]
      have h1 :
          (degFormula d m).eval interpretation (fun i => T (idx0 i) ^^ T (idx1 i)) =
            isDegFn d m (fun y =>
              (MCSP.truthTable (m + 1)).symm T (Fin.cons false y) ^^
              (MCSP.truthTable (m + 1)).symm T (Fin.cons true y)) := by
        have hComp := ih d (MCSP.truthTable m (fun y =>
          (MCSP.truthTable (m + 1)).symm T (Fin.cons false y) ^^
          (MCSP.truthTable (m + 1)).symm T (Fin.cons true y)))
        have hIn : (fun i => T (idx0 i) ^^ T (idx1 i)) =
            MCSP.truthTable m (fun y =>
              (MCSP.truthTable (m + 1)).symm T (Fin.cons false y) ^^
              (MCSP.truthTable (m + 1)).symm T (Fin.cons true y)) := by
          funext i
          simp [idx0, idx1, MCSP.truthTable]
        rw [hIn, hComp, isDeg_truthTable]
      rw [h0, h1]
      rfl

private theorem leafSize_degFormula_le (d m : ℕ) :
    (degFormula d m).leafSize ≤ 2 * 4 ^ d * 2 ^ m := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero =>
      simp only [degFormula, Formula.leafSize_or]
      rw [leafSize_andAllFormula 0 _ (fun _ => rfl),
        leafSize_andAllFormula 0 _
          (fun _ => by simp [Formula.leafSize_not, Formula.leafSize_input])]
      decide
    | succ d =>
      simp [degFormula, Formula.leafSize_const]
  | succ m ih =>
    cases d with
    | zero =>
      have hEq0 : degFormula 0 (m + 1) =
          (andAllFormula (m + 1) fun z => Formula.input (BitString.equivFin (m + 1) z)).or
            (andAllFormula (m + 1) fun z => (Formula.input (BitString.equivFin (m + 1) z)).not) :=
        rfl
      rw [hEq0, Formula.leafSize_or,
        leafSize_andAllFormula (m + 1) _ (fun _ => rfl),
        leafSize_andAllFormula (m + 1) _ (fun _ => by
          simp [Formula.leafSize_not, Formula.leafSize_input])]
      simp only [pow_zero, Nat.mul_one]
      omega
    | succ d =>
      have hStep : degFormula (d + 1) (m + 1) =
          ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
            ((degFormula d m).bind fun i =>
              (Formula.input (idx0 i)).xor (Formula.input (idx1 i))) := rfl
      rw [hStep, Formula.leafSize_and]
      have hL : ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).leafSize ≤
          (degFormula (d + 1) m).leafSize :=
        Formula.leafSize_bind_le (fun _ => le_rfl) _
      have hR :
          ((degFormula d m).bind fun i =>
            (Formula.input (idx0 i)).xor (Formula.input (idx1 i))).leafSize ≤
            4 * (degFormula d m).leafSize :=
        leafSize_bind_mul_le _ (fun _ => by simp [Formula.leafSize_xor, Formula.leafSize_input]) _
      have hL' : ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).leafSize ≤
          2 * 4 ^ (d + 1) * 2 ^ m := hL.trans (ih (d + 1))
      have hR' :
          ((degFormula d m).bind fun i =>
            (Formula.input (idx0 i)).xor (Formula.input (idx1 i))).leafSize ≤
            2 * 4 ^ (d + 1) * 2 ^ m := by
        calc
          _ ≤ 4 * (degFormula d m).leafSize := hR
          _ ≤ 4 * (2 * 4 ^ d * 2 ^ m) := Nat.mul_le_mul_left 4 (ih d)
          _ = 2 * 4 ^ (d + 1) * 2 ^ m := by rw [pow_succ]; ring
      calc
        ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).leafSize +
            ((degFormula d m).bind fun i =>
              (Formula.input (idx0 i)).xor (Formula.input (idx1 i))).leafSize
            ≤ 2 * 4 ^ (d + 1) * 2 ^ m + 2 * 4 ^ (d + 1) * 2 ^ m := Nat.add_le_add hL' hR'
        _ = 2 * 4 ^ (d + 1) * 2 ^ (m + 1) := by rw [pow_succ 2 m]; ring

/-- Explicit linear-size De Morgan formula upper bound `formulaSize (isDeg d m) ≤ 2 * 4^d * 2^m`. -/
theorem formulaSize_isDeg_le (d m : ℕ) :
    formulaSize (isDeg d m) ≤ 2 * 4 ^ d * 2 ^ m :=
  (formulaSize_le (degFormula_computes d m)).trans (leafSize_degFormula_le d m)

/-! ### Explicit `mcspSquare` separation witnesses -/

/-- Point-indicator function on `m` bits: `true` solely at `a : BitString m`. -/
@[expose] def pointFn (m : ℕ) (a : BitString m) : BooleanFunction m :=
  fun z => decide (z = a)

/-- Any point-indicator on `m > d` variables has `𝔽₂`-degree strictly greater than `d`. -/
theorem isDegFn_pointFn_false : ∀ {d m : ℕ} (_hdm : d < m) (a : BitString m),
    isDegFn d m (pointFn m a) = false
  | 0, m + 1, _, a => by
    rw [Bool.eq_false_iff]
    intro hT
    have hConst := isDegFn_zero_iff.mp hT
    let aFlip : BitString (m + 1) := fun j => if j = 0 then !(a 0) else a j
    have h1 := hConst a
    have h2 := hConst aFlip
    have ha : pointFn (m + 1) a a = true := by simp [pointFn]
    have haf : pointFn (m + 1) a aFlip = false := by
      simp only [pointFn, decide_eq_false_iff_not]
      intro hEq
      have h0Eq := congrFun hEq 0
      simp only [aFlip, ↓reduceIte] at h0Eq
      exact Bool.not_ne_self (a 0) h0Eq
    rw [ha] at h1
    rw [haf] at h2
    have hBad : true = false := h1.trans h2.symm
    cases hBad
  | d + 1, m + 1, hdm, a => by
    have hDeriv :
        (fun y => pointFn (m + 1) a (Fin.cons false y) ^^
          pointFn (m + 1) a (Fin.cons true y)) =
        pointFn m (Fin.tail a) := by
      funext y
      by_cases hy : y = Fin.tail a
      · subst hy
        cases ha0 : a 0
        · have h0 : Fin.cons false (Fin.tail a) = a := by
            simpa [ha0] using Fin.cons_self_tail a
          have h1 : Fin.cons true (Fin.tail a) ≠ a := by
            intro hEq
            have := congrFun hEq 0
            simp [ha0] at this
          simp [pointFn, h0, h1]
        · have h1 : Fin.cons true (Fin.tail a) = a := by
            simpa [ha0] using Fin.cons_self_tail a
          have h0 : Fin.cons false (Fin.tail a) ≠ a := by
            intro hEq
            have := congrFun hEq 0
            simp [ha0] at this
          simp [pointFn, h0, h1]
      · have hNe (b : Bool) : Fin.cons b y ≠ a := fun hEq =>
          hy (funext fun j => by simpa [Fin.tail] using congrFun hEq j.succ)
        simp [pointFn, hNe false, hNe true, hy]
    simp only [isDegFn, hDeriv, Bool.and_eq_false_iff]
    right
    exact isDegFn_pointFn_false (by omega) (Fin.tail a)

/-- For `3 ≤ m`, `mcspSquare m` accepts every point-indicator truth table. -/
private theorem mcspSquare_accepts_pointFn {m : ℕ} (hm : 3 ≤ m) (a : BitString m) :
    mcspSquare m (MCSP.truthTable m (pointFn m a)) = true := by
  have hSyn := Boolean.synthesis_minterm (n := m) id a
  have hEq : (fun x : BitString m => decide ((fun i => x (id i)) = a)) = pointFn m a := rfl
  rw [hEq] at hSyn
  have hBudget : 2 * m + 1 ≤ m ^ 2 := by nlinarith
  rw [mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  exact hSyn.complexity_le.trans hBudget

/-- Separation witness between `mcspSquare m` and `isDeg d m` via `pointFn m a`. -/
theorem mcspSquare_ne_isDeg_of_pointFn {d m : ℕ} (hdm : d < m) (hm : 3 ≤ m) (a : BitString m) :
    mcspSquare m (MCSP.truthTable m (pointFn m a)) = true ∧
      isDeg d m (MCSP.truthTable m (pointFn m a)) = false :=
  ⟨mcspSquare_accepts_pointFn hm a, by
    rw [isDeg_truthTable]
    exact isDegFn_pointFn_false hdm a⟩

/-- Explicit degree-`3` monomial `z₀ ∧ z₁ ∧ z₂`. -/
@[expose] def monomial3 (m : ℕ) (hm : 3 ≤ m) : BooleanFunction m :=
  fun z => (z ⟨0, by omega⟩ && z ⟨1, by omega⟩) && z ⟨2, by omega⟩

/-- `isDeg 2 m` rejects `monomial3 m hm` for every `3 ≤ m`. -/
theorem isDeg_monomial3_false {m : ℕ} (hm : 3 ≤ m) :
    isDeg 2 m (MCSP.truthTable m (monomial3 m hm)) = false := by
  rw [isDeg_truthTable, Bool.eq_false_iff]
  intro hDeg
  let Φ : BitString 3 → BitString m := fun w => BitString.zeroExtend w
  have hΦ : IsAffine Φ := isAffine_zeroExtend
  have hComp : (fun w : BitString 3 => monomial3 m hm (Φ w)) = pointFn 3 (fun _ => true) := by
    funext w
    have h0 : Φ w ⟨0, by omega⟩ = w 0 := by simp [Φ, BitString.zeroExtend]
    have h1 : Φ w ⟨1, by omega⟩ = w 1 := by simp [Φ, BitString.zeroExtend]
    have h2 : Φ w ⟨2, by omega⟩ = w 2 := by simp [Φ, BitString.zeroExtend]
    simp only [monomial3, pointFn, h0, h1, h2]
    cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hw2 : w 2 <;>
      simp [funext_iff, Fin.forall_fin_succ, hw0, hw1, hw2]
  have hBad := isDegFn_comp_affine hDeg hΦ
  rw [hComp, isDegFn_pointFn_false (d := 2) (m := 3) (by decide) (fun _ => true)] at hBad
  cases hBad

/-- At `m = 32`, `CommunicationCut.probe 22 (pointFn 9 0)` is accepted by `mcspSquare 32` while
rejected by `isDeg d 32` for every `d < 9`. -/
theorem isDeg_prefix_probe_sep_32 (d : ℕ) (hd : d < 9) :
    mcspSquare 32 (CommunicationCut.probe 22 (pointFn 9 0)) = true ∧
      isDeg d 32 (CommunicationCut.probe 22 (pointFn 9 0)) = false := by
  let f9 : BooleanFunction 9 := pointFn 9 0
  have hAcc : mcspSquare 32 (CommunicationCut.probe 22 f9) = true :=
    probe_is_accepted_shannon (k := 2) (d := 7) (s := 22) f9 (by decide)
  refine ⟨hAcc, ?_⟩
  rw [Bool.eq_false_iff]
  intro hDeg
  change isDeg d (9 + (22 + 1)) (CommunicationCut.probe 22 f9) = true at hDeg
  change isDegFn d (9 + (22 + 1))
    ((MCSP.truthTable (9 + (22 + 1))).symm (CommunicationCut.probe 22 f9)) = true at hDeg
  let Φ : BitString 9 → BitString (9 + (22 + 1)) := fun w => BitString.zeroExtend w
  have hΦ : IsAffine Φ := isAffine_zeroExtend
  have hComp :
      (fun w : BitString 9 =>
        ((MCSP.truthTable (9 + (22 + 1))).symm (CommunicationCut.probe 22 f9)) (Φ w)) = f9 := by
    funext w
    rw [CommunicationCut.truthTable_symm_probe]
    congr 1
    funext i
    simp [Φ, BitString.zeroExtend, i.isLt]
  have hBad := isDegFn_comp_affine hDeg hΦ
  rw [hComp, isDegFn_pointFn_false hd 0] at hBad
  cases hBad

end Cslib.MCSP.PolynomialBarrier
