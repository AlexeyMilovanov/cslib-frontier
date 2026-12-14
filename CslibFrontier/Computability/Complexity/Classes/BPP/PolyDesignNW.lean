/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Explicit Polynomial Nisan–Wigderson Designs and Generators

Explicit prime-field Nisan–Wigderson designs provide blocks computable in time polynomial in the
unary parameters `(p, nIn, a, j)` (and full generator outputs in time polynomial in unary
`(p, nIn, a, mOut)`, avoiding the `2 ^ (p ^ 2)` greedy enumeration cost when `mOut` is polynomial),
with pairwise overlap at most `a` [NisanWigderson1994], [ImpagliazzoWigderson2001].

This module constructs the explicit polynomial design over `ZMod p` for any prime `p ≥ nIn`,
reducing the pairwise overlap bound directly to `Cslib.card_polynomialBlock_inter_le`, and equips
it with executable polynomial-time block restriction and Nisan–Wigderson generator evaluation.

## Main definitions

* `Cslib.Complexity.evalPolyMod`: evaluates the base-`p` degree-`≤ a` polynomial indexed by `j`
  at `x` modulo `p`.
* `Cslib.Complexity.polyNWDesign`: the `(p * p, nIn, a, m)` Nisan–Wigderson design whose `j`-th
  block is `{x * p + evalPolyMod p a j x | x < nIn}`, in strictly increasing order.
* `Cslib.Complexity.polyRestrict`: executable seed restriction onto block `j` of `polyNWDesign`.
* `Cslib.Complexity.polyNWGen`: executable Nisan–Wigderson generator for `polyNWDesign`.

## Main results

* `Cslib.Complexity.evalPolyMod_lt`: `evalPolyMod p a j x < p` for `0 < p`.
* `Cslib.Complexity.ofFn_restrict_polyNWDesign`,
  `Cslib.Complexity.ofFn_generator_polyNWDesign`: exact agreement of `polyRestrict` and `polyNWGen`
  with `Design.restrict` and `NisanWigderson.generator` on `polyNWDesign`.
* `Cslib.Complexity.computableInPolyTime_evalPolyMod`,
  `Cslib.Complexity.computableInPolyTime_polyRestrict`,
  `Cslib.Complexity.computableInPolyTime_polyNWGen`: uniform polynomial-time certificates.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [R. Impagliazzo, A. Wigderson, *Randomness vs. Time: De-randomization under a Uniform
  Assumption*][ImpagliazzoWigderson2001]
-/

public section

open Turing Turing.MultiTapeTM Finset
open Cslib Cslib.BitString Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

namespace Cslib.Complexity

/-! ### 1. Base-`p` Polynomial Evaluation Modulo `p` -/

/-- Evaluate the polynomial of degree `≤ a` whose coefficients are the first `a + 1` base-`p`
digits of `j`, at `x`, modulo `p` (returning `0` when `p = 0`). -/
@[expose] def evalPolyMod (p a j x : ℕ) : ℕ :=
  if p = 0 then 0 else
  match (List.range (a + 1)).foldl
      (fun ((acc, pow), rem) _ =>
        (((acc + (rem % p) * pow) % p, (pow * x) % p), rem / p))
      ((0, 1 % p), j) with
  | ((res, _), _) => res

/-- The first `a + 1` base-`p` digits of `j`, cast to `ZMod p`. -/
private def basePDigits (p a j : ℕ) : Fin (a + 1) → ZMod p :=
  fun r => (((j / p ^ r.val) % p : ℕ) : ZMod p)

theorem evalPolyMod_lt {p : ℕ} (hp : 0 < p) (a j x : ℕ) :
    evalPolyMod p a j x < p := by
  unfold evalPolyMod
  rw [ite_eq_right (by omega : p ≠ 0), List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  exact Nat.mod_lt _ hp

private theorem evalPolyMod_cast_eq_sum {p : ℕ} (hp : 0 < p) (a j x : ℕ) :
    ((evalPolyMod p a j x : ℕ) : ZMod p) =
      ∑ r : Fin (a + 1), basePDigits p a j r * (x : ZMod p) ^ (r : ℕ) := by
  let step : ((ℕ × ℕ) × ℕ) → ℕ → ((ℕ × ℕ) × ℕ) := fun ((acc, pow), rem) _ =>
    (((acc + (rem % p) * pow) % p, (pow * x) % p), rem / p)
  have hinv : ∀ k,
      let st := (List.range k).foldl step ((0, 1 % p), j)
      ((st.1.1 : ℕ) : ZMod p) =
        ∑ r ∈ Finset.range k, (((j / p ^ r) % p : ℕ) : ZMod p) * (x : ZMod p) ^ r ∧
      ((st.1.2 : ℕ) : ZMod p) = (x : ZMod p) ^ k ∧
      st.2 = j / p ^ k := by
    intro k
    induction k with
    | zero =>
      simp [ZMod.natCast_mod]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, h3⟩ := ih
      set st := (List.range k).foldl step ((0, 1 % p), j)
      refine ⟨?_, ?_, ?_⟩
      · simp only [step, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, h1, h2, h3,
          Finset.sum_range_succ]
      · simp only [step, ZMod.natCast_mod, Nat.cast_mul, h2, pow_succ]
      · simp only [step, h3, Nat.div_div_eq_div_mul, pow_succ]
  have hfin := (hinv (a + 1)).1
  rw [evalPolyMod, ite_eq_right (by omega : p ≠ 0)]
  dsimp only [basePDigits]
  rw [Fin.sum_univ_eq_sum_range (fun r => (((j / p ^ r) % p : ℕ) : ZMod p) * (x : ZMod p) ^ r)]
  exact hfin

private theorem basePDigits_injective {p a j₁ j₂ : ℕ} (hp : 1 < p)
    (h1 : j₁ < p ^ (a + 1)) (h2 : j₂ < p ^ (a + 1))
    (heq : basePDigits p a j₁ = basePDigits p a j₂) : j₁ = j₂ := by
  have : NeZero p := ⟨by omega⟩
  have hdig : ∀ r < a + 1, (j₁ / p ^ r) % p = (j₂ / p ^ r) % p := by
    intro r hr
    have hc := congrFun heq ⟨r, hr⟩
    dsimp only [basePDigits] at hc
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hv
  exact Nat.eq_of_div_pow_mod_eq h1 h2 hdig

/-! ### 2. The Explicit Polynomial Nisan–Wigderson Design -/

/-- The strictly increasing block-index embedding `x ↦ x * p + evalPolyMod p a j x` into
`Fin (p * p)`. -/
private def polyPointEmb {p nIn : ℕ} (hp : 0 < p) (hn : nIn ≤ p) (a j : ℕ) :
    Fin nIn ↪o Fin (p * p) :=
  OrderEmbedding.ofStrictMono
    (fun x : Fin nIn =>
      ⟨x.val * p + evalPolyMod p a j x.val, by
        have hlt := evalPolyMod_lt hp a j x.val
        have hxp : (x.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
        nlinarith⟩)
    (fun x y hxy => by
      change x.val * p + evalPolyMod p a j x.val < y.val * p + evalPolyMod p a j y.val
      have hx := evalPolyMod_lt hp a j x.val
      have hstep : (x.val + 1) * p ≤ y.val * p := Nat.mul_le_mul_right p (by omega)
      nlinarith)

/-- **Explicit polynomial Nisan–Wigderson design** over `ZMod p` for prime `p ≥ nIn`:
universe `p * p`, block size `nIn`, overlap bound `a`, and `m ≤ p ^ (a + 1)` blocks.
The pairwise intersection bound is proved via `Cslib.card_polynomialBlock_inter_le`. -/
def polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p) (hm : m ≤ p ^ (a + 1)) :
    Design (p * p) nIn a m where
  block j := Finset.univ.map (polyPointEmb hp.pos hn a j.val).toEmbedding
  card_block j := by simp
  card_inter_le {i j} hij := by
    classical
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hne : basePDigits p a i.val ≠ basePDigits p a j.val := fun h =>
      hij (Fin.ext (basePDigits_injective hp.one_lt (lt_of_lt_of_le i.isLt hm)
        (lt_of_lt_of_le j.isLt hm) h))
    have hmem_block : ∀ (k : ℕ) (pt : Fin (p * p)),
        pt ∈ Finset.univ.map (polyPointEmb hp.pos hn a k).toEmbedding →
        (((pt.val / p : ℕ) : ZMod p), ((pt.val % p : ℕ) : ZMod p)) ∈
          polynomialBlock (ZMod p) (a + 1) (basePDigits p a k) := by
      intro k pt hpt
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding] at hpt
      obtain ⟨x, hx⟩ := hpt
      have hxv : x.val * p + evalPolyMod p a k x.val = pt.val := congrArg Fin.val hx
      have hrem := evalPolyMod_lt hp.pos a k x.val
      have hdiv : pt.val / p = x.val := by
        rw [← hxv, Nat.mul_comm x.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrem, add_zero]
      have hmod : pt.val % p = evalPolyMod p a k x.val := by
        rw [← hxv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
      rw [mem_polynomialBlock, hdiv, hmod]
      exact evalPolyMod_cast_eq_sum hp.pos a k x.val
    refine (Finset.card_le_card_of_injOn
      (t := polynomialBlock (ZMod p) (a + 1) (basePDigits p a i.val) ∩
        polynomialBlock (ZMod p) (a + 1) (basePDigits p a j.val))
      (fun pt : Fin (p * p) => (((pt.val / p : ℕ) : ZMod p), ((pt.val % p : ℕ) : ZMod p)))
      (fun pt hpt => ?_) (fun pt₁ _ pt₂ _ heq => ?_)).trans
      (by simpa only [Nat.add_sub_cancel] using card_polynomialBlock_inter_le hne)
    · rw [Finset.mem_coe, Finset.mem_inter] at hpt ⊢
      exact ⟨hmem_block i.val pt hpt.1, hmem_block j.val pt hpt.2⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
      have hd1 : pt₁.val / p < p := Nat.div_lt_of_lt_mul pt₁.isLt
      have hd2 : pt₂.val / p < p := Nat.div_lt_of_lt_mul pt₂.isLt
      have hm1 : pt₁.val % p < p := Nat.mod_lt _ hp.pos
      have hm2 : pt₂.val % p < p := Nat.mod_lt _ hp.pos
      have hdiv : pt₁.val / p = pt₂.val / p := by
        have hv := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt hd1, ZMod.val_natCast_of_lt hd2] at hv
      have hmod : pt₁.val % p = pt₂.val % p := by
        have hv := congrArg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt hm1, ZMod.val_natCast_of_lt hm2] at hv
      exact Fin.ext (by
        have e1 := Nat.div_add_mod pt₁.val p
        have e2 := Nat.div_add_mod pt₂.val p
        rw [hdiv, hmod] at e1
        omega)

/-- Executable seed restriction onto block `j` of `polyNWDesign`. -/
@[expose] def polyRestrict (p nIn a j : ℕ) (z : List Bool) : List Bool :=
  (List.range nIn).map fun x => z.getD (x * p + evalPolyMod p a j x) false

/-- Executable Nisan–Wigderson generator using `polyNWDesign`. -/
@[expose] def polyNWGen (p nIn a mOut : ℕ) (f : List Bool → Bool) (z : List Bool) : List Bool :=
  (List.range mOut).map fun j => f (polyRestrict p nIn a j z)

private theorem orderEmbOfFin_polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (j : Fin m) :
    ((polyNWDesign hp hn hm).block j).orderEmbOfFin ((polyNWDesign hp hn hm).card_block j) =
      polyPointEmb hp.pos hn a j.val := by
  refine RelEmbedding.ext fun x => ?_
  exact congrFun (Finset.orderEmbOfFin_unique ((polyNWDesign hp hn hm).card_block j)
    (fun y => by simp [polyNWDesign]) (polyPointEmb hp.pos hn a j.val).strictMono).symm x

/-- `polyRestrict` computes the exact block restriction of `polyNWDesign`. -/
theorem ofFn_restrict_polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (j : Fin m) (z : Fin (p * p) → Bool) :
    List.ofFn ((polyNWDesign hp hn hm).restrict j z) =
      polyRestrict p nIn a j.val (List.ofFn z) := by
  refine List.ext_getElem (by simp [polyRestrict]) fun x hx₁ hx₂ => ?_
  have hx : x < nIn := by simpa using hx₁
  simp only [List.getElem_ofFn, Design.restrict, orderEmbOfFin_polyNWDesign, polyRestrict,
    List.getElem_map, List.getElem_range]
  have hlt : x * p + evalPolyMod p a j.val x < p * p :=
    (polyPointEmb hp.pos hn a j.val ⟨x, hx⟩).isLt
  rw [List.getD_ofFn_of_lt z hlt false]
  rfl

/-- `polyNWGen` computes the exact Nisan–Wigderson generator of `polyNWDesign`. -/
theorem ofFn_generator_polyNWDesign {p nIn a m : ℕ} (hp : p.Prime) (hn : nIn ≤ p)
    (hm : m ≤ p ^ (a + 1)) (f : List Bool → Bool) (z : Fin (p * p) → Bool) :
    List.ofFn (generator (polyNWDesign hp hn hm) (fun u => f (List.ofFn u)) z) =
      polyNWGen p nIn a m f (List.ofFn z) := by
  refine List.ext_getElem (by simp [polyNWGen]) fun j hj₁ hj₂ => ?_
  have hj : j < m := by simpa using hj₁
  simp only [List.getElem_ofFn, polyNWGen, List.getElem_map, List.getElem_range]
  change f (List.ofFn ((polyNWDesign hp hn hm).restrict ⟨j, hj⟩ z)) = _
  rw [ofFn_restrict_polyNWDesign hp hn hm ⟨j, hj⟩ z]

/-! ### 3. Uniform Polynomial-Time Certificates -/

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Accumulator state for the base-`p` evaluation loop of `evalPolyMod`. -/
private structure PolyEvalState where
  /-- Partial polynomial value modulo `p` (unary `encUnary`). -/
  acc : ℕ
  /-- Current power `x^k mod p` (unary `encUnary`). -/
  pow : ℕ
  /-- Remaining quotient of the coefficient index `j` (unary `encUnary`). -/
  rem : ℕ

/-- Purely private flat right-nested encoding of `PolyEvalState`: framed unary `acc`, framed unary
`pow`, then unary `rem`. -/
private enc_structure encPolyEvalState : PolyEvalState where
  acc : encUnary,
  pow : encUnary,
  rem : encUnary

/-- `evalPolyMod` is polynomial-time in unary parameters. -/
@[fun_prop]
theorem computableInPolyTime_evalPolyMod {p a j x : α → ℕ}
    (hp : ComputableInPolyTime p input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun u => evalPolyMod (p u) (a u) (j u) (x u)) input encUnary := by
  let stepFn (px : ℕ × ℕ) (st : PolyEvalState) (_ : ℕ) : PolyEvalState :=
    if px.1 = 0 then ⟨0, 0, 0⟩ else
    ⟨(st.acc + (st.rem % px.1) * st.pow) % px.1,
      (st.pow * px.2) % px.1, st.rem / px.1⟩
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × PolyEvalState) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encPolyEvalState) encUnary) encPolyEvalState :=
    (by polytime [stepFn] :
        ComputableInPolyTime (fun q : (ℕ × ℕ) × PolyEvalState => stepFn q.1 q.2 0)
          (encProd (encProd encUnary encUnary) encPolyEvalState) encPolyEvalState).comp (fst _ _)
  have hsz : PolyBounded (fun u => (input u).length)
      (fun u => 4 * (p u + 1) + 2 * (p u + 1) + j u + 10) := by
    have h1 := hp.polyBounded.add (.const 1)
    exact (((PolyBounded.const 4).mul h1).add ((PolyBounded.const 2).mul h1)).add
      (hj.polyBounded.add (.const 10))
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encPolyEvalState) (par := fun u => (p u, x u))
    (list := fun u => List.range (a u + 1)) (init := fun u => (⟨0, 1 % p u, j u⟩ : PolyEvalState))
    (step := stepFn) (by polytime) (by polytime) (by polytime) hstep
    (fun u _ st => st.acc ≤ p u ∧ st.pow ≤ p u + 1 ∧ st.rem ≤ j u)
    (fun u => ⟨Nat.zero_le _, (Nat.mod_le 1 (p u)).trans (by omega), le_rfl⟩)
    (fun u _ st _ _ h => by
      dsimp only [stepFn]
      split_ifs with hp0
      · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · have hpos : 0 < p u := Nat.pos_of_ne_zero hp0
        exact ⟨(Nat.mod_lt _ hpos).le, (Nat.mod_lt _ hpos).le.trans (by omega),
          (Nat.div_le_self _ _).trans h.2.2⟩)
    hsz (fun u _ st _ h => by
      simp only [encPolyEvalState_apply, encPolyEvalStateFields, length_encProd, encUnary_apply,
        List.length_replicate]
      omega)).1
  have hres : ComputableInPolyTime
      (fun u => if p u = 0 then 0 else
        ((List.range (a u + 1)).foldl (stepFn (p u, x u)) ⟨0, 1 % p u, j u⟩).acc)
      input encUnary := by
    polytime
  convert hres using 1
  funext u
  unfold evalPolyMod
  by_cases hp0 : p u = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    have hfoldEq (l : List ℕ) (acc pow rem : ℕ) :
        (l.foldl (stepFn (p u, x u)) ⟨acc, pow, rem⟩).acc =
          (l.foldl (fun s (_ : ℕ) =>
            (((s.1.1 + (s.2 % p u) * s.1.2) % p u, (s.1.2 * x u) % p u), s.2 / p u))
            ((acc, pow), rem)).1.1 := by
      induction l generalizing acc pow rem with
      | nil => rfl
      | cons _ tl ih =>
        rw [List.foldl_cons, List.foldl_cons]
        dsimp only [stepFn]
        rw [ite_eq_right (fun h => absurd h hp0)]
        exact ih _ _ _
    exact (hfoldEq (List.range (a u + 1)) 0 (1 % p u) (j u)).symm

/-- `polyRestrict` is computable in time polynomial in unary `(p, nIn, a, j)` and the seed `z`. -/
@[fun_prop]
theorem computableInPolyTime_polyRestrict {p nIn a j : α → ℕ} {z : α → List Bool}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun u => polyRestrict (p u) (nIn u) (a u) (j u) (z u)) input encBits := by
  unfold polyRestrict
  refine mapToBitsWithInput (unary_range' hnIn) ?_
  fun_prop

/-- `polyNWGen` is computable in time polynomial in unary `(p, nIn, a, mOut)` and the seed `z`,
uniformly in any oracle `f` certified jointly with the input. -/
theorem computableInPolyTime_polyNWGen {p nIn a mOut : α → ℕ} {f : α → List Bool → Bool}
    {z : α → List Bool}
    (hp : ComputableInPolyTime p input encUnary)
    (hnIn : ComputableInPolyTime nIn input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hmOut : ComputableInPolyTime mOut input encUnary)
    (hf : ComputableInPolyTime (fun q : α × List Bool => f q.1 q.2)
      (encProd input encBits) encBool)
    (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun u => polyNWGen (p u) (nIn u) (a u) (mOut u) (f u) (z u))
      input encBits := by
  unfold polyNWGen
  refine mapToBitsWithInput (unary_range' hmOut) ?_
  exact hf.comp ((fst _ _).prod (computableInPolyTime_polyRestrict (hp.comp (fst _ _))
    (hnIn.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _) (hz.comp (fst _ _))))

end PolyTime

end Cslib.Complexity
