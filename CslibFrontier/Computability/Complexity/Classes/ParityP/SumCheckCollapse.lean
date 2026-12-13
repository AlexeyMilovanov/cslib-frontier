/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
public import CslibFrontier.Computability.Complexity.Classes.ModP
public import CslibFrontier.Computability.Complexity.Classes.ModP.Time
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.ParityP
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.ModP.Composite
import CslibFrontier.Computability.Complexity.Classes.PP.SumCheck
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Combinators
import CslibFrontier.Computability.Complexity.Classes.SharpP.Machine
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Toda.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LFKN sum-check collapses for `ModP p`, `ParityP`, `PH`, and `ModEXP` / `ParityEXP`

This module formalizes the non-relativizing Lund–Fortnow–Karloff–Nisan (LFKN) sum-check collapse
for modular counting classes over finite extension fields `𝔽_{p^w} = 𝔽_p[X] / (g(X))`
[LundFortnowKarloffNisan1992], [BabaiFortnowNisanWigderson1993],
[Toda1991], [BeigelGill1992]:

1. **Extension-field LFKN sum-check over `𝔽_{p^w}` for every prime `p`**:
   for a CNF formula `φ` with `m = φ.numVars` variables and `D = φ.vars.length` literal
   occurrences, choose `w = ⌈log_p (16 (m + 1) (D + 1) + 2)⌉` so that `p ^ w > 16 (m + 1) (D + 1)`
   while `p ^ w = O_p(n ^ 2)` stays polynomially bounded in unary. Using an explicit monic
   irreducible polynomial `g ∈ (ZMod p)[X]` of degree `w` found by a bounded no-zero-divisors
   search over `[0, p ^ w)`, every element of `GaloisRingArith.ModRing p g ≅ 𝔽_{p^w}` is
   represented by its `w` coordinates in the power basis `1, α, …, α ^ (w - 1)`. Because addition
   in `𝔽_{p^w}` is coordinatewise
   modulo `p`, each coordinate of the direct CNF partial sum `SumCheck.partialSum φ r` is the
   residue modulo `p` of a `#P` sum (`honestCoordSum`). Under `ModP p ⊆ P/poly`, the residue
   decision predicate lies in `P/poly`, allowing Merlin to supply polynomial advice encoding the
   prover circuits while Arthur runs the `m`-round sum-check protocol with perfect completeness
   `1` and soundness error at most `2 m D / p ^ w ≤ 1 / 8`.
2. **Modular counting collapses for all moduli `k : ℕ`**:
   * `Cslib.Complexity.ModP_subset_MA_of_ModP_subset_PPolyOn`: for every modulus `k : ℕ` (prime,
     prime-power, or composite via Hertrampf's prime-factorization union decomposition
     `mem_ModP_iff_primeFactors` [BeigelGill1992] and `union_mem_MA`),
     `ModP k ⊆ P/poly → ModP k ⊆ MA` for every instance encoding.
   * `Cslib.Complexity.ParityP_subset_MA_of_ParityP_subset_PPolyOn`: `k = 2` specialization
     (`⊕P ⊆ P/poly → ⊕P ⊆ MA`).
3. **Toda + LFKN collapse of `PH` to `MA`**:
   * `Cslib.Complexity.PH_eq_MA_of_ParityP_subset_PPolyOn`: combining Toda's `PH ⊆ BP·⊕P` at
     error `1 / 8` (`Toda.exists_isRandomParityRep_alternation`, [Toda1991]) with the
     length-uniform prover advice for `ParitySAT` collapses `PH = MA` under `⊕P ⊆ P/poly`.
4. **Exponential modular counting classes and padding**:
   * `Cslib.Complexity.ModEXP`, `Cslib.Complexity.ParityEXP`,
     `Cslib.Complexity.ModEXP_subset_MAEXP_of_ModP_subset_MA`,
     `Cslib.Complexity.ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn`,
     `Cslib.Complexity.ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn` (reusing the shared
     exponential `MA` unpadding `ArthurMerlin.mem_MAEXP_of_expPadWord_mem_MA` in
     `CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp`).

## Main definitions

* `Cslib.Complexity.ModEXP`, `Cslib.Complexity.ParityEXP`: exponential-time modular and parity
  counting classes.

## Main results

* `Cslib.Complexity.ModP_subset_MA_of_ModP_subset_PPolyOn`: `ModP k ⊆ P/poly → ModP k ⊆ MA`.
* `Cslib.Complexity.ParityP_subset_MA_of_ParityP_subset_PPolyOn`: `⊕P ⊆ P/poly → ⊕P ⊆ MA`.
* `Cslib.Complexity.PH_eq_MA_of_ParityP_subset_PPolyOn`: `⊕P ⊆ P/poly → PH = MA`.
* `Cslib.Complexity.ModEXP_subset_MAEXP_of_ModP_subset_MA`,
  `Cslib.Complexity.ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn`,
  `Cslib.Complexity.ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn`: exponential padding
  collapses.

## References

* [R. Beigel, J. Gill, *Counting classes: thresholds, parity, mods, and fewness*][BeigelGill1992]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Cslib.Logic.PL Finset GaloisRingArith Polynomial
  Turing.MultiTapeTM

/-! ### 1. Executable Base-`p` Digits and Quotient-Ring Arithmetic in `(ZMod p)[X] / (g)` -/

namespace ModSumCheck

/-- Fixed-length `w` base-`p` little-endian digit expansion of `c`. -/
private def basePDigits (p w c : ℕ) : List ℕ :=
  ((List.range w).foldl (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, [])).2

private theorem basePDigits_foldl (p w : ℕ) :
    ∀ (c : ℕ) (acc : List ℕ),
      (List.range w).foldl (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, acc) =
        (c / p ^ w, acc ++ basePDigits p w c) := by
  induction w with
  | zero =>
    intro c acc
    simp [basePDigits]
  | succ w ih =>
    intro c acc
    have h1 : (List.range (w + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, acc) =
        (c / p ^ (w + 1), (acc ++ [c % p]) ++ basePDigits p w (c / p)) := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      change (List.range w).foldl _ (c / p, acc ++ [c % p]) = _
      rw [ih (c / p) (acc ++ [c % p]), Nat.div_div_eq_div_mul, ← pow_succ']
    have h0 : (List.range (w + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, []) =
        (c / p ^ (w + 1), ([] ++ [c % p]) ++ basePDigits p w (c / p)) := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      change (List.range w).foldl _ (c / p, [] ++ [c % p]) = _
      rw [ih (c / p) ([] ++ [c % p]), Nat.div_div_eq_div_mul, ← pow_succ']
    have hbase : basePDigits p (w + 1) c = (c % p) :: basePDigits p w (c / p) := by
      change ((List.range (w + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, [])).2 = _
      rw [h0]
      rfl
    rw [h1, hbase]
    simp [List.append_assoc]

private theorem basePDigits_zero (p c : ℕ) : basePDigits p 0 c = [] := rfl

private theorem basePDigits_succ (p w c : ℕ) :
    basePDigits p (w + 1) c = (c % p) :: basePDigits p w (c / p) := by
  have h := basePDigits_foldl p (w + 1) c []
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, basePDigits_foldl] at h
  have h2 := congrArg Prod.snd h
  simpa only [List.nil_append, List.singleton_append] using h2.symm

private theorem length_basePDigits (p w c : ℕ) : (basePDigits p w c).length = w := by
  induction w generalizing c with
  | zero => rfl
  | succ w ih => simp [basePDigits_succ, ih]

private theorem mem_basePDigits_lt {p : ℕ} (hp : 0 < p) (w c : ℕ) :
    ∀ a ∈ basePDigits p w c, a < p := by
  induction w generalizing c with
  | zero => simp [basePDigits_zero]
  | succ w ih =>
    intro a ha
    rw [basePDigits_succ, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Nat.mod_lt c hp
    · exact ih (c / p) a ha

private theorem basePDigits_zero_val (p w : ℕ) :
    basePDigits p w 0 = List.replicate w 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [basePDigits_succ, Nat.zero_mod, Nat.zero_div, ih, List.replicate_succ]

private theorem evalCoeffList_lt_pow {p : ℕ} (ds : List ℕ) (hds : ∀ a ∈ ds, a < p) :
    Polynomial.evalCoeffList p ds < p ^ ds.length := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha : a < p := hds a (by simp)
    have hih : Polynomial.evalCoeffList p ds < p ^ ds.length :=
      ih fun b hb => hds b (by simp [hb])
    rw [Polynomial.evalCoeffList_cons, List.length_cons, pow_succ']
    have hmul : p * (Polynomial.evalCoeffList p ds + 1) ≤ p * p ^ ds.length :=
      Nat.mul_le_mul_left p hih
    nlinarith

private theorem evalCoeffList_basePDigits {p : ℕ} (hp : 0 < p) :
    ∀ (w c : ℕ), c < p ^ w → Polynomial.evalCoeffList p (basePDigits p w c) = c := by
  intro w
  induction w with
  | zero =>
    intro c hc
    simp only [pow_zero] at hc
    rw [basePDigits_zero, Polynomial.evalCoeffList_nil]
    omega
  | succ w ih =>
    intro c hc
    rw [basePDigits_succ, Polynomial.evalCoeffList_cons]
    have hdiv : c / p < p ^ w := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa only [pow_succ, mul_comm] using hc
    rw [ih (c / p) hdiv]
    exact Nat.mod_add_div c p

private theorem basePDigits_evalCoeffList {p : ℕ} (hp : 0 < p) (ds : List ℕ)
    (hds : ∀ a ∈ ds, a < p) :
    basePDigits p ds.length (Polynomial.evalCoeffList p ds) = ds := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have ha : a < p := hds a (by simp)
    have htl : ∀ b ∈ ds, b < p := fun b hb => hds b (by simp [hb])
    rw [List.length_cons, basePDigits_succ, Polynomial.evalCoeffList_cons,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add, ih htl]

/-- Constant `c % p` embedded into `ModRing p g` as a reduced coefficient list of length
`g.length`. -/
private def extConst (p : ℕ) (g : List ℕ) (c : ℕ) : List ℕ :=
  addSmulMod p g (zero g) c (one g)

/-- No-zero-divisors irreducibility test for `(monicOf g).map (Int.castRingHom (ZMod p))` over
unary element bound `q`. -/
private def isIrreducibleMonicP (p q : ℕ) (g : List ℕ) : Bool :=
  decide (1 ≤ g.length) &&
    (List.range q).all fun u =>
      (List.range q).all fun v =>
        decide (u = 0) || decide (v = 0) ||
          !decide (mulMod p g (basePDigits p g.length u) (basePDigits p g.length v) = zero g)

/-- Deterministic search for the least code `< q` whose base-`p` monic polynomial of degree `w`
is irreducible over `ZMod p`. -/
private def leastIrreducibleMonicP (p q w : ℕ) : List ℕ :=
  ((List.range q).find? fun c => isIrreducibleMonicP p q (basePDigits p w c)).elim
    (List.replicate w 0) (basePDigits p w)

/-- Multiplicative inverse in `ModRing p g` by exhaustive search over `< q`. -/
private def extInv (p q : ℕ) (g a : List ℕ) : List ℕ :=
  ((List.range q).find? fun c =>
    decide (mulMod p g a (basePDigits p g.length c) = extConst p g 1)).elim
    (zero g) (basePDigits p g.length)

/-! #### Algebraic correctness of quotient-ring operations -/

private theorem modVal_extConst (p : ℕ) (g : List ℕ) (c : ℕ) :
    modVal p g (extConst p g c) = (c : ModRing p g) := by
  simp [extConst, modVal_addSmulMod]

private theorem modVal_sub {p : ℕ} (hp : 0 < p) (g a b : List ℕ) :
    modVal p g (addSmulMod p g a (p - 1) b) = modVal p g a - modVal p g b := by
  rw [modVal_addSmulMod, Nat.cast_sub hp, natCast_modulus, Nat.cast_one, zero_sub, neg_one_mul,
    ← sub_eq_add_neg]

/-- `basePDigits p g.length 0` represents `0` in `ModRing p g`. -/
private theorem modVal_basePDigits_zero (p : ℕ) (g : List ℕ) :
    modVal p g (basePDigits p g.length 0) = 0 := by
  have h : basePDigits p g.length 0 = zero g := by
    rw [basePDigits_zero_val, zero, List.map_const', List.length_range]
  rw [h, modVal_zero]

/-- `basePDigits p g.length 1` represents `1` in `ModRing p g`. -/
private theorem modVal_basePDigits_one (p : ℕ) (g : List ℕ) :
    modVal p g (basePDigits p g.length 1) = 1 := by
  rcases eq_or_ne p 1 with rfl | hp
  · exact (subsingleton_of_zero_eq_one
      ((natCast_modulus (n := 1) (fl := g)).symm.trans Nat.cast_one)).elim _ _
  have h : basePDigits p g.length 1 = one g := by
    cases g with
    | nil => rfl
    | cons _ _ =>
      rw [List.length_cons, basePDigits_succ, Nat.one_mod_eq_one.2 hp,
        Nat.div_eq_zero_iff.2 (by omega), basePDigits_zero_val]
      refine List.ext_getElem (by simp [one]) fun i _ _ => ?_
      cases i <;> simp [one]
  rw [h, modVal_one]

private theorem node_injOn_range {p : ℕ} (hp : 0 < p) (g : List ℕ) :
    Set.InjOn (fun v : ℕ => modVal p g (basePDigits p g.length v))
      (Finset.range (p ^ g.length) : Set ℕ) := by
  intro u hu v hv huv
  simp only [Finset.coe_range, Set.mem_Iio] at hu hv
  have heq := eq_of_modVal_eq (length_basePDigits p g.length u)
    (length_basePDigits p g.length v) (mem_basePDigits_lt hp g.length u)
    (mem_basePDigits_lt hp g.length v) huv
  simpa only [evalCoeffList_basePDigits hp g.length u hu,
    evalCoeffList_basePDigits hp g.length v hv] using congrArg (Polynomial.evalCoeffList p) heq

private theorem exists_basePDigits_modVal {p : ℕ} [NeZero p] {g : List ℕ} (x : ModRing p g) :
    ∃ c < p ^ g.length, modVal p g (basePDigits p g.length c) = x := by
  obtain ⟨ds, hlen, hlt, rfl⟩ := exists_modVal_eq x
  refine ⟨Polynomial.evalCoeffList p ds, hlen ▸ evalCoeffList_lt_pow ds hlt, ?_⟩
  rw [← hlen, basePDigits_evalCoeffList (Nat.pos_of_neZero p) ds hlt]

/-! #### Irreducibility check and existence of irreducible monic polynomials -/

private theorem exists_irreducible_monic_natDegree_eq {p : ℕ} [Fact p.Prime] {w : ℕ}
    (hw : 1 ≤ w) :
    ∃ g : List ℕ, g.length = w ∧ (∀ a ∈ g, a < p) ∧
      Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) (GaloisField p w)
  have hint : IsIntegral (ZMod p) α := .of_finite _ α
  let f := minpoly (ZMod p) α
  have hdeg : f.natDegree = w := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
      GaloisField.finrank p (by omega)]
  let g : List ℕ := (List.range f.natDegree).map fun i => (f.coeff i).val
  have hglen : g.length = f.natDegree := by simp [g]
  have hfmon : f.Monic := minpoly.monic hint
  have hfg : (monicOf g).map (Int.castRingHom (ZMod p)) = f := by
    rw [map_monicOf, hglen]
    conv_rhs => rw [hfmon.as_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [List.getD_eq_getElem _ _ (by simpa only [hglen] using Finset.mem_range.mp hi)]
    simp [g]
  refine ⟨g, hglen.trans hdeg, fun a ha => ?_, hfg.symm ▸ minpoly.irreducible hint⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
  exact ZMod.val_lt _

/-- `(monicOf g).map (Int.castRingHom (ZMod p))` is irreducible over `ZMod p` iff
`isIrreducibleMonicP p (p ^ g.length) g = true`. -/
private theorem irreducible_iff_isIrreducibleMonicP {p : ℕ} [Fact p.Prime] {g : List ℕ} :
    Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))) ↔
      isIrreducibleMonicP p (p ^ g.length) g = true := by
  rcases Nat.lt_or_ge g.length 1 with hg0 | hg
  · simp [monicOf_eq_sum, Nat.lt_one_iff.mp hg0, isIrreducibleMonicP]
  have hp : p.Prime := Fact.out
  have hm : ((monicOf g).map (Int.castRingHom (ZMod p))).Monic := (monic_monicOf g).map _
  have hdom : Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))) ↔
      IsDomain (ModRing p g) := by
    rw [irreducible_iff_prime, ← Ideal.span_singleton_prime hm.ne_zero,
      ← Ideal.Quotient.isDomain_iff_prime]
    rfl
  have : Nontrivial (ModRing p g) := AdjoinRoot.nontrivial _ <| by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, (monic_monicOf g).natDegree_map,
      natDegree_monicOf]
    exact_mod_cast (show g.length ≠ 0 by omega)
  have hmul_zero (a b : List ℕ) :
      mulMod p g a b = zero g ↔ modVal p g a * modVal p g b = 0 :=
    ⟨fun h => by rw [← modVal_mulMod hp.pos, h, modVal_zero],
     fun h => eq_of_modVal_eq (length_mulMod ..) (length_zero g)
       (fun _ => lt_of_mem_mulMod hp.pos)
       (fun _ hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; exact hp.pos)
       (by rw [modVal_mulMod hp.pos, h, modVal_zero])⟩
  have hnode_zero {u : ℕ} (hu : u < p ^ g.length)
      (h : modVal p g (basePDigits p g.length u) = 0) : u = 0 :=
    node_injOn_range hp.pos g (Finset.mem_range.mpr hu)
      (Finset.mem_range.mpr (pow_pos hp.pos _)) (h.trans (modVal_basePDigits_zero p g).symm)
  rw [hdom]
  simp only [isIrreducibleMonicP, hg, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, hmul_zero]
  refine ⟨fun _ u hu v hv => ?_, fun hall => ?_⟩
  · by_cases h : modVal p g (basePDigits p g.length u) *
        modVal p g (basePDigits p g.length v) = 0
    · exact Or.inl ((mul_eq_zero.mp h).imp (hnode_zero hu) (hnode_zero hv))
    · exact Or.inr h
  · have : NoZeroDivisors (ModRing p g) := ⟨fun {x y} hxy => by
      obtain ⟨u, hu, rfl⟩ := exists_basePDigits_modVal x
      obtain ⟨v, hv, rfl⟩ := exists_basePDigits_modVal y
      rcases hall u hu v hv with (rfl | rfl) | hne
      · exact Or.inl (modVal_basePDigits_zero p g)
      · exact Or.inr (modVal_basePDigits_zero p g)
      · exact (hne hxy).elim⟩
    exact NoZeroDivisors.to_isDomain _

/-- `leastIrreducibleMonicP p (p ^ w) w` produces a length-`w` coefficient list with entries `< p`
whose monic polynomial is irreducible over `ZMod p`. -/
private theorem leastIrreducibleMonicP_spec {p : ℕ} [Fact p.Prime] {w : ℕ} (hw : 1 ≤ w) :
    let g := leastIrreducibleMonicP p (p ^ w) w
    g.length = w ∧ (∀ a ∈ g, a < p) ∧
      Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨g₀, hg₀_len, hg₀_lt, hg₀_irr⟩ := exists_irreducible_monic_natDegree_eq (p := p) hw
  let c₀ := Polynomial.evalCoeffList p g₀
  have hc₀_lt : c₀ < p ^ w := hg₀_len ▸ evalCoeffList_lt_pow g₀ hg₀_lt
  have hdig₀ : basePDigits p w c₀ = g₀ := hg₀_len ▸ basePDigits_evalCoeffList hp.pos g₀ hg₀_lt
  have hok₀ : isIrreducibleMonicP p (p ^ w) (basePDigits p w c₀) = true := by
    rw [hdig₀, ← hg₀_len]
    exact irreducible_iff_isIrreducibleMonicP.1 hg₀_irr
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun c => isIrreducibleMonicP p (p ^ w) (basePDigits p w c))).2
      ⟨c₀, List.mem_range.2 hc₀_lt, hok₀⟩)
  have htest := List.find?_some hc
  have hres : leastIrreducibleMonicP p (p ^ w) w = basePDigits p w c := by
    unfold leastIrreducibleMonicP
    rw [hc, Option.elim_some]
  have hlen : (basePDigits p w c).length = w := length_basePDigits p w c
  rw [hres]
  refine ⟨hlen, mem_basePDigits_lt hp.pos w c, ?_⟩
  rw [irreducible_iff_isIrreducibleMonicP, hlen]
  exact htest

/-! #### Multiplicative inverse and `FieldOps` instance for `ModRing p g` -/

private theorem modVal_extInv {p : ℕ} [Fact p.Prime] {g : List ℕ}
    [Fact (Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))))]
    {a : List ℕ} (ha : modVal p g a ≠ 0) :
    modVal p g (extInv p (p ^ g.length) g a) = (modVal p g a)⁻¹ := by
  have hp : p.Prime := Fact.out
  obtain ⟨c₀, hc₀_lt, hc₀_val⟩ := exists_basePDigits_modVal (modVal p g a)⁻¹
  have hmul₀ : mulMod p g a (basePDigits p g.length c₀) = extConst p g 1 :=
    eq_of_modVal_eq (length_mulMod ..) (length_addSmulMod ..)
      (fun _ => lt_of_mem_mulMod hp.pos) (fun _ => lt_of_mem_addSmulMod hp.pos)
      (by rw [modVal_mulMod hp.pos, hc₀_val, mul_inv_cancel₀ ha, modVal_extConst, Nat.cast_one])
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun c =>
      decide (mulMod p g a (basePDigits p g.length c) = extConst p g 1))).2
      ⟨c₀, List.mem_range.2 hc₀_lt, decide_eq_true hmul₀⟩)
  have hspec := List.find?_some hc
  have hprod : modVal p g a * modVal p g (basePDigits p g.length c) = 1 := by
    rw [← modVal_mulMod hp.pos, of_decide_eq_true hspec, modVal_extConst, Nat.cast_one]
  rw [extInv, hc, Option.elim_some]
  exact mul_left_cancel₀ ha (hprod.trans (mul_inv_cancel₀ ha).symm)

/-- Executable `FieldOps (List ℕ)` for `ModRing p g` parameterized by `(q, g)`, where `q`
is the unary search bound for `extInv` (callers using only `evalCNF` may pass `q = 0`). -/
private def extOps (p : ℕ) (qg : ℕ × List ℕ) : FieldOps (List ℕ) where
  zero := zero qg.2
  one := extConst p qg.2 1
  norm a := addSmulMod p qg.2 (zero qg.2) 1 a
  inv := extInv p qg.1 qg.2
  add a b := addSmulMod p qg.2 a 1 b
  sub a b := addSmulMod p qg.2 a (p - 1) b
  mul := mulMod p qg.2
  node := basePDigits p qg.2.length

private theorem extOps_ringLawful {p : ℕ} (hp : 0 < p) {q : ℕ} {g : List ℕ} :
    (extOps p (q, g)).RingLawful (modVal p g) where
  toRing_zero := modVal_zero
  toRing_one := by simp [extOps, modVal_extConst]
  toRing_norm a := by simp [extOps, modVal_addSmulMod]
  toRing_add a b := by simp [extOps, modVal_addSmulMod]
  toRing_sub := modVal_sub hp g
  toRing_mul := modVal_mulMod hp

private theorem extOps_lawful {p : ℕ} [Fact p.Prime] {g : List ℕ}
    [Fact (Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))))] :
    (extOps p (p ^ g.length, g)).Lawful (modVal p g) (p ^ g.length) := by
  have hp : p.Prime := Fact.out
  exact
    { toRingLawful := extOps_ringLawful hp.pos
      norm_eq_iff := fun a b =>
        ⟨fun h => by simpa [extOps, modVal_addSmulMod] using congrArg (modVal p g) h,
         fun h => eq_of_modVal_eq (length_addSmulMod ..) (length_addSmulMod ..)
           (fun _ => lt_of_mem_addSmulMod hp.pos) (fun _ => lt_of_mem_addSmulMod hp.pos)
           (by simp [extOps, modVal_addSmulMod, h])⟩
      toField_inv := modVal_extInv
      toField_node_zero := modVal_basePDigits_zero p g
      toField_node_one := modVal_basePDigits_one p g
      node_injOn := node_injOn_range hp.pos g }

/-! #### Polynomial-time certificates for `ModSumCheck` operations -/

section PolyTimeExt

open ComputableInPolyTime

private lemma length_encList_unary_le_of_lt {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a < B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  have hsum := List.sum_le_length_nsmul (l.map fun a => 2 * (encUnary a).length + 1) (2 * B + 1)
    fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      simp only [encUnary_apply, List.length_replicate]
      have := h a ha
      omega
  simpa only [List.length_map, smul_eq_mul] using hsum

private lemma basePDigits_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {w c : γ → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => basePDigits p (w x) (c x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : (γ × (ℕ × List ℕ)) × ℕ => (q.1.2.1 / p, q.1.2.2 ++ [q.1.2.1 % p]))
      (encProd (encProd encIn (encProd encUnary (encList encUnary))) encUnary)
      (encProd encUnary (encList encUnary)) := by fun_prop
  exact (snd encUnary (encList encUnary)).comp
    (foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (hc.prod (const [])) ⟨range.comp hw, hstep, inferInstance, inferInstance⟩
      (growth := fun _ => 2 * p + 1) ⟨.const _, fun _ st _ _ => by
        have hdiv : st.1 / p ≤ st.1 := Nat.div_le_self _ _
        have hmod : st.1 % p < p := Nat.mod_lt _ hp
        enc_len [encList_append]⟩)

private lemma listBinaryToUnary_of_le {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ)
    {l : γ → List ℕ} (hl : ComputableInPolyTime l encIn (encList encNat))
    (hle : ∀ x, ∀ a ∈ l x, a ≤ p) :
    ComputableInPolyTime l encIn (encList encUnary) :=
  ((map (binary_min_unary' (const p) id')).comp hl).of_enc_eq fun x => by
    congr 1
    exact (l x).map_id.symm.trans
      (List.map_congr_left fun a ha => (Nat.min_eq_right (hle x a ha)).symm)

private lemma zero_pt {γ : Type} {encIn : γ ↪ List Bool} {g : γ → List ℕ}
    (hg : ComputableInPolyTime g encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => zero (g x)) encIn (encList encUnary) := by
  unfold GaloisRingArith.zero
  fun_prop

private lemma addSmulMod_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {g a b : γ → List ℕ} {k : γ → ℕ}
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => addSmulMod p (g x) (a x) (k x) (b x))
      encIn (encList encUnary) :=
  listBinaryToUnary_of_le p
    (computableInPolyTime_addSmulMod (const p) (hg.reencodeList unary_to_binary)
      (ha.reencodeList unary_to_binary) (unary_to_binary.comp hk)
      (hb.reencodeList unary_to_binary))
    fun _ _ h => (lt_of_mem_addSmulMod hp h).le

private lemma extConst_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {g : γ → List ℕ} {c : γ → ℕ}
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => extConst p (g x) (c x)) encIn (encList encUnary) := by
  have hg' := hg.reencodeList unary_to_binary
  exact listBinaryToUnary_of_le p
    (computableInPolyTime_addSmulMod (const p) hg' (computableInPolyTime_zero hg')
      (unary_to_binary.comp hc) (computableInPolyTime_one hg'))
    fun _ _ h => (lt_of_mem_addSmulMod hp h).le

private lemma mulMod_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {g a b : γ → List ℕ}
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => mulMod p (g x) (a x) (b x)) encIn (encList encUnary) :=
  listBinaryToUnary_of_le p
    (computableInPolyTime_mulMod (const p) (fun _ => hp) (hg.reencodeList unary_to_binary)
      (ha.reencodeList unary_to_binary) (hb.reencodeList unary_to_binary))
    fun _ _ h => (lt_of_mem_mulMod hp h).le

private lemma isIrreducibleMonicP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q : γ → ℕ} {g : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => isIrreducibleMonicP p (q x) (g x)) encIn encBool := by
  have hx := (fst (encProd encIn encUnary) encUnary).fst'
  have hglen := ((length_list encUnary).comp hg).comp hx
  have _ := mulMod_pt p hp (hg.comp hx)
    (basePDigits_pt p hp hglen (fst (encProd encIn encUnary) encUnary).snd')
    (basePDigits_pt p hp hglen (snd (encProd encIn encUnary) encUnary))
  have _ := zero_pt (hg.comp hx)
  polytime [isIrreducibleMonicP]

private lemma leastIrreducibleMonicP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q w : γ → ℕ} (hq : ComputableInPolyTime q encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => leastIrreducibleMonicP p (q x) (w x))
      encIn (encList encUnary) := by
  have _ := basePDigits_pt p hp (hw.comp (fst encIn encUnary)) (snd encIn encUnary)
  have _ := isIrreducibleMonicP_pt p hp (hq.comp (fst encIn encUnary))
    (basePDigits_pt p hp (hw.comp (fst encIn encUnary)) (snd encIn encUnary))
  have _ := replicate (encA := encUnary) hw (const 0)
  polytime [leastIrreducibleMonicP]

private lemma extInv_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q : γ → ℕ} {g a : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extInv p (q x) (g x) (a x)) encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  have _ := basePDigits_pt p hp (hglen.comp (fst encIn encUnary)) (snd encIn encUnary)
  have _ := mulMod_pt p hp (hg.comp (fst encIn encUnary)) (ha.comp (fst encIn encUnary))
    (basePDigits_pt p hp (hglen.comp (fst encIn encUnary)) (snd encIn encUnary))
  have _ := extConst_pt p hp (hg.comp (fst encIn encUnary)) (const 1)
  have _ := zero_pt hg
  polytime [extInv]

/-- Polynomial-time certificate for the extension-field operations `extOps p`. -/
private theorem extOps_isPolyTime (p : ℕ) (hp : 0 < p) :
    FieldOps.IsPolyTime (extOps p)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  let encP := encProd encUnary (encList encUnary)
  have hlen : ComputableInPolyTime (fun qg : ℕ × List ℕ => qg.2.length) encP encUnary :=
    by polytime
  exact
    { zero_pt := zero_pt (by polytime)
      one_pt := extConst_pt p hp (by polytime) (const 1)
      norm_pt := addSmulMod_pt p hp (by polytime) (zero_pt (by polytime)) (const 1) (by polytime)
      inv_pt := extInv_pt p hp (by polytime) (by polytime) (by polytime)
      add_pt := addSmulMod_pt p hp (by polytime) (by polytime) (const 1) (by polytime)
      sub_pt := addSmulMod_pt p hp (by polytime) (by polytime) (const (p - 1)) (by polytime)
      mul_pt := mulMod_pt p hp (by polytime) (by polytime) (by polytime)
      node_pt := basePDigits_pt p hp (by polytime) (by polytime)
      elemBound := ⟨fun qg => qg.2.length * (2 * p + 1), (polyBounded hlen).mul (.const _),
        fun qg a => (length_encList_unary_le_of_lt
          fun _ => lt_of_mem_addSmulMod hp).trans_eq (by simp),
        fun qg a b => (length_encList_unary_le_of_lt
          fun _ => lt_of_mem_addSmulMod hp).trans_eq (by simp),
        fun qg a b => (length_encList_unary_le_of_lt
          fun _ => lt_of_mem_addSmulMod hp).trans_eq (by simp),
        fun qg a b => (length_encList_unary_le_of_lt
          fun _ => lt_of_mem_mulMod hp).trans_eq (by simp)⟩ }

end PolyTimeExt

/-- Private oracle-call record `(ctx, prefixVals, point)` used by `extOracleOf_pt`. -/
private structure ExtOracleCall (γ : Type) where
  /-- Outer verification context. -/
  ctx : γ
  /-- Previous challenge vectors already fixed. -/
  prefixVals : List (List ℕ)
  /-- Evaluation point index `u` (unary). -/
  point : ℕ

/-- Private flattened right-nested `encProd` encoding of `ExtOracleCall γ` (`ctx` via `encIn`,
`prefixVals` via `encList (encList encUnary)`, `point` in unary `encUnary`); purely private helper
layout (no public encoded words change). -/
private enc_structure encExtOracleCall (γ : Type) (encIn : γ ↪ List Bool) :
    ExtOracleCall γ where
  ctx : encIn,
  prefixVals : (encList (encList encUnary)),
  point : encUnary

end ModSumCheck

/-! ### 3. `ModP p` Prover Oracle and `ModP p ⊆ P/poly → ModP p ⊆ MA` -/

section ModPCollapse


/-- A query to the extension-field sum-check prover for `ModP p`: the CNF formula, monic modulus
coefficients `g`, assigned field prefix, coordinate index `j`, and candidate residue `a`. -/
private structure ExtSumCheckQuery where
  /-- The CNF formula being summed. -/
  formula : CNF ℕ
  /-- Lower coefficients of the monic modulus `g` (encoded in unary). -/
  modulus : List ℕ
  /-- Field values already assigned to the first variables (encoded as lists of unary digits). -/
  prefixVals : List (List ℕ)
  /-- Coordinate index `j < modulus.length` to extract (encoded in unary). -/
  coordIdx : ℕ
  /-- Candidate residue `a` modulo `p` (encoded in unary). -/
  residue : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ExtSumCheckQuery` as `encCNF` paired with unary modulus, prefix coordinates,
coordinate index, and candidate residue. -/
private enc_structure encExtSumCheckQuery : ExtSumCheckQuery where
  formula : encCNF,
  modulus : (encList encUnary),
  prefixVals : (encList (encList encUnary)),
  coordIdx : encUnary,
  residue : encUnary

private def extSumCheckQueryDecoder : Decoder encExtSumCheckQuery :=
  (cnfDecoder.pair
    ((Decoder.list Decoder.unary).pair
      ((Decoder.list (Decoder.list Decoder.unary)).pair
        (Decoder.unary.pair Decoder.unary)))).map
    (fun ⟨φ, g, r, j, a⟩ => ⟨φ, g, r, j, a⟩)
    (fun q => (q.formula, q.modulus, q.prefixVals, q.coordIdx, q.residue))
    (fun ⟨_, _, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _, _⟩ => rfl)

/-- Unreduced sum of coordinate `q.coordIdx` of `extOps.evalCNF` over all Boolean suffixes. -/
private def honestCoordSum (p : ℕ) (q : ExtSumCheckQuery) : ℕ :=
  ∑ b : Fin (q.formula.numVars - q.prefixVals.length) → Bool,
    List.getD ((ModSumCheck.extOps p (0, q.modulus)).evalCNF q.formula
      (q.prefixVals ++
        (List.ofFn b).map fun bit => if bit then ModSumCheck.extConst p q.modulus 1 else []))
      q.coordIdx 0

private theorem honestCoordSum_residue_irrel (p : ℕ) (φ : CNF ℕ) (g : List ℕ)
    (r : List (List ℕ)) (j a b : ℕ) :
    honestCoordSum p ⟨φ, g, r, j, a⟩ = honestCoordSum p ⟨φ, g, r, j, b⟩ := rfl

private theorem natCast_honestCoordSum {p : ℕ} [Fact p.Prime] {g : List ℕ}
    (φ : CNF ℕ) (r : List (List ℕ)) (j : ℕ) (hj : j < g.length) (a : ℕ) :
    ((honestCoordSum p ⟨φ, g, r, j, a⟩ : ℕ) : ZMod p) =
      (AdjoinRoot.modByMonicHom ((monic_monicOf g).map (Int.castRingHom (ZMod p)))
        (SumCheck.partialSum φ (r.map (modVal p g)))).coeff j := by
  have hp : p.Prime := Fact.out
  unfold honestCoordSum
  rw [SumCheck.partialSum_eq, Nat.cast_sum, map_sum, List.length_map]
  change _ = Polynomial.lcoeff (ZMod p) j
    (∑ b : Fin (φ.numVars - r.length) → Bool,
      AdjoinRoot.modByMonicHom ((monic_monicOf g).map (Int.castRingHom (ZMod p)))
        (SumCheck.cnfPoly φ.distinctVars
          (fun i =>
            if i < r.length then
              (r.map (modVal p g)).getD i 0
            else if (List.ofFn b).getD (i - r.length) false then 1
            else 0) φ))
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ =
    (AdjoinRoot.modByMonicHom ((monic_monicOf g).map (Int.castRingHom (ZMod p))) _).coeff j
  have hcoeff := coeff_modByMonicHom_modVal (n := p) (fl := g)
    ((ModSumCheck.extOps p (0, g)).evalCNF φ
      (r ++ (List.ofFn b).map fun bit => if bit then ModSumCheck.extConst p g 1 else [])) j
  rw [ite_eq_left hj] at hcoeff
  rw [← hcoeff, (ModSumCheck.extOps_ringLawful hp.pos).toRing_evalCNF]
  refine congrArg (fun x =>
      (AdjoinRoot.modByMonicHom ((monic_monicOf g).map (Int.castRingHom (ZMod p))) x).coeff j)
    (SumCheck.cnfPoly_congr fun v _ => ?_)
  set t := φ.distinctVars.idxOf v
  by_cases hlt : t < r.length
  · simp only [hlt, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hlt,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt),
      List.getElem_map]
  · simp only [hlt, ↓reduceIte]
    by_cases hlt2 : t - r.length < (List.ofFn b).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; omega),
        List.getElem_append_right (Nat.not_lt.1 hlt), List.getElem_map,
        List.getD_eq_getElem _ _ hlt2]
      cases (List.ofFn b)[t - r.length]
      · simp [modVal]
      · simp [ModSumCheck.modVal_extConst]
    · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_map]; omega),
        List.getD_eq_default _ _ (Nat.not_lt.1 hlt2)]
      simp [ModSumCheck.extOps]

/-- The `#P` counting verifier for `honestCoordSum p`: given `(q, b ++ s)`, checks that the
binary value of `s` is strictly below the `q.coordIdx`-th coordinate of `extOps.evalCNF`. -/
private def honestCoordVerifier (p : ℕ) (x : ExtSumCheckQuery × List Bool) : Bool :=
  let q := x.1
  let rem := q.formula.numVars - q.prefixVals.length
  let u := x.2.take rem
  let s := x.2.drop rem
  let val := List.getD ((ModSumCheck.extOps p (0, q.modulus)).evalCNF q.formula
    (q.prefixVals ++ u.map fun bit => if bit then ModSumCheck.extConst p q.modulus 1 else []))
    q.coordIdx 0
  decide (BitString.boundedBinaryValue p s < val)

private theorem honestCoordSum_mem_SharpP {p : ℕ} (hp : 0 < p) :
    honestCoordSum p ∈ SharpP encExtSumCheckQuery := by
  open ComputableInPolyTime in
  let sBits : ℕ := Nat.log 2 p + 1
  have hrem : ComputableInPolyTime
      (fun q : ExtSumCheckQuery => q.formula.numVars - q.prefixVals.length)
      encExtSumCheckQuery encUnary := by
    have h1 : ComputableInPolyTime (fun q : ExtSumCheckQuery => q.formula.numVars)
        encExtSumCheckQuery encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun q : ExtSumCheckQuery => q.prefixVals.length)
        encExtSumCheckQuery encUnary := (length_list (encList encUnary)).comp (by fun_prop)
    exact unary_sub' h1 h2
  have hlen : ComputableInPolyTime
      (fun q : ExtSumCheckQuery => (q.formula.numVars - q.prefixVals.length) + sBits)
      encExtSumCheckQuery encUnary :=
    unary_add' hrem (const sBits)
  have hV : ComputableInPolyTime (honestCoordVerifier p)
      (encProd encExtSumCheckQuery encBits) encBool := by
    unfold honestCoordVerifier
    have hrem' := hrem.comp (fst encExtSumCheckQuery encBits)
    have hu := bitsTakeWithInput (snd encExtSumCheckQuery encBits) hrem'
    have hs := bitsDropWithInput (snd encExtSumCheckQuery encBits) hrem'
    have hg : ComputableInPolyTime (fun x : ExtSumCheckQuery × List Bool => x.1.modulus)
        (encProd encExtSumCheckQuery encBits) (encList encUnary) :=
      encExtSumCheckQuery_modulus_polyTime (fst _ _)
    have huVec : ComputableInPolyTime
        (fun x : ExtSumCheckQuery × List Bool =>
          (x.2.take (x.1.formula.numVars - x.1.prefixVals.length)).map
            fun bit => if bit then ModSumCheck.extConst p x.1.modulus 1 else [])
        (encProd encExtSumCheckQuery encBits) (encList (encList encUnary)) :=
      mapWithInput (bitsToList.comp hu)
        (ite' (snd (encProd encExtSumCheckQuery encBits) encBool)
          (ModSumCheck.extConst_pt p hp
            (hg.comp (fst (encProd encExtSumCheckQuery encBits) encBool)) (const 1))
          (const []))
    have hxs := listAppend' (encExtSumCheckQuery_prefixVals_polyTime (fst _ _)) huVec
    have heval := (ModSumCheck.extOps_isPolyTime p hp).evalCNF
      ((const 0).prod hg) (encExtSumCheckQuery_formula_polyTime (fst _ _)) hxs
    have hval := listGetDWithInput heval (encExtSumCheckQuery_coordIdx_polyTime (fst _ _)) 0
    exact unary_lt' (bitsBoundedBinaryValueWithInput (const p) hs) hval
  have hcount : ∀ q : ExtSumCheckQuery,
      acceptCount (honestCoordVerifier p) q
        ((q.formula.numVars - q.prefixVals.length) + sBits) = honestCoordSum p q := by
    intro q
    set rem := q.formula.numVars - q.prefixVals.length
    have hs_gt : p < 2 ^ sBits := Nat.lt_pow_succ_log_self one_lt_two p
    unfold acceptCount honestCoordSum honestCoordVerifier
    dsimp only
    rw [BitString.card_filter_ofFn_add rem sBits fun u s =>
      decide (BitString.boundedBinaryValue p s <
        List.getD ((ModSumCheck.extOps p (0, q.modulus)).evalCNF q.formula
          (q.prefixVals ++ u.map fun bit =>
            if bit then ModSumCheck.extConst p q.modulus 1 else []))
          q.coordIdx 0) = true]
    refine Finset.sum_congr rfl fun b _ => ?_
    set vec := (ModSumCheck.extOps p (0, q.modulus)).evalCNF q.formula
      (q.prefixVals ++ (List.ofFn b).map fun bit =>
        if bit then ModSumCheck.extConst p q.modulus 1 else [])
    have hval_lt : vec.getD q.coordIdx 0 < p := by
      have hmem : ∀ x ∈ vec, x < p :=
        (ModSumCheck.extOps p (0, q.modulus)).evalCNF_closed (P := fun v => ∀ x ∈ v, x < p)
          (fun _ => lt_of_mem_addSmulMod hp)
          (fun _ _ _ => lt_of_mem_mulMod hp) q.formula _
      by_cases hlt : q.coordIdx < vec.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact hmem _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.1 hlt)]
        exact hp
    have hfilt : (Finset.univ.filter fun s : Fin sBits → Bool =>
        decide (BitString.boundedBinaryValue p (List.ofFn s) < vec.getD q.coordIdx 0) = true) =
        Finset.univ.filter fun s : Fin sBits → Bool =>
          BitString.binaryValue (List.ofFn s) < vec.getD q.coordIdx 0 := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        BitString.boundedBinaryValue_eq, min_lt_iff]
      omega
    rw [hfilt, BitString.card_filter_binaryValue_lt (by omega : vec.getD q.coordIdx 0 ≤ 2 ^ sBits)]
  convert mem_SharpP_of_polyTime_length hV hlen using 1
  funext q
  exact (hcount q).symm

/-- The residue test set: `honestCoordSum p q % p = q.residue % p`. -/
private def proverResidueSet (p : ℕ) : Set ExtSumCheckQuery :=
  {q | honestCoordSum p q % p = q.residue % p}

private theorem proverResidueSet_mem_PPolyOn {p : ℕ} (hp : p.Prime)
    (hModP : ModP p encBits ⊆ PPolyOn encBits) :
    proverResidueSet p ∈ PPolyOn encExtSumCheckQuery := by
  open ComputableInPolyTime in
  have hshift_pt : ComputableInPolyTime (fun q : ExtSumCheckQuery => p - q.residue % p)
      encExtSumCheckQuery encNat :=
    unary_to_binary.comp
      (unary_sub' (const p) (unary_mod' (encExtSumCheckQuery_residue_polyTime id') (const p)))
  have hsum_sharp : (fun q => honestCoordSum p q + (p - q.residue % p)) ∈
      SharpP encExtSumCheckQuery :=
    SharpP.add_mem (honestCoordSum_mem_SharpP hp.pos) (mem_SharpP_of_polyTime hshift_pt)
  have hcoMod : proverResidueSet p ∈ coModP p encExtSumCheckQuery := by
    refine mem_coModP_iff_exists_SharpP.2 ⟨_, hsum_sharp, fun q => ?_⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    change honestCoordSum p q % p = q.residue % p ↔
      (honestCoordSum p q + (p - q.residue % p)) % p = 0
    rw [← ZMod.natCast_eq_natCast_iff', ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, add_neg_eq_zero]
  have hMod : proverResidueSet p ∈ ModP p encExtSumCheckQuery := by
    rwa [coModP_eq_ModP hp] at hcoMod
  have hvalid : ({w : List Bool | encExtSumCheckQuery (extSumCheckQueryDecoder.decode w) = w} :
      Set (List Bool)) ∈ P encBits :=
    ⟨fun w => decide (encExtSumCheckQuery (extSumCheckQueryDecoder.decode w) = w),
      decide_eq' (encoding_comp extSumCheckQueryDecoder.computableInPolyTime) id',
      fun _ => ⟨decide_eq_true, of_decide_eq_true⟩⟩
  have hpre : (extSumCheckQueryDecoder.decode ⁻¹' proverResidueSet p) ∈ ModP p encBits :=
    PolyTimeReducible.mem_ModP
      ⟨extSumCheckQueryDecoder.decode, extSumCheckQueryDecoder.computableInPolyTime,
        fun _ => Iff.rfl⟩ hMod
  have heq_img : encExtSumCheckQuery '' proverResidueSet p =
      {w : List Bool | encExtSumCheckQuery (extSumCheckQueryDecoder.decode w) = w} ∩
        (extSumCheckQueryDecoder.decode ⁻¹' proverResidueSet p) := by
    ext w
    exact ⟨fun ⟨b, hb, hbw⟩ =>
        hbw ▸ ⟨congrArg encExtSumCheckQuery (extSumCheckQueryDecoder.decode_enc b), by
          change extSumCheckQueryDecoder.decode (encExtSumCheckQuery b) ∈ proverResidueSet p
          rwa [extSumCheckQueryDecoder.decode_enc b]⟩,
      fun ⟨hw, hb⟩ => ⟨extSumCheckQueryDecoder.decode w, hb, hw⟩⟩
  have himg : encExtSumCheckQuery '' proverResidueSet p ∈ PPolyOn encBits :=
    hModP (heq_img ▸ inter_mem_ModP hp (P_subset_ModP hp.two_le hvalid) hpre)
  obtain ⟨M, hM, hspec⟩ := himg
  refine ⟨M, hM, fun q => ?_⟩
  have hs := hspec (encExtSumCheckQuery q)
  simp only [encBits_apply] at hs
  rw [← hs]
  exact ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨q', hq', heq⟩ => encExtSumCheckQuery.injective heq ▸ hq'⟩

/-! #### Extension-field parameters, bounds, and polynomial-time MA verifier for `ModSAT p` -/

/-- Minimum field size bound guaranteeing `p ^ w > 16 (m + 1) (D + 1)`. -/
private def extTargetSize (φ : CNF ℕ) : ℕ :=
  16 * (φ.numVars + 1) * (φ.vars.length + 1) + 2

/-- Extension degree `w = ⌈log_p (16 (m + 1) (D + 1) + 2)⌉`. -/
private def extDeg (p : ℕ) (φ : CNF ℕ) : ℕ :=
  Nat.clog p (extTargetSize φ)

/-- Extension field cardinality `q = p ^ extDeg p φ`. -/
private def extCard (p : ℕ) (φ : CNF ℕ) : ℕ :=
  p ^ extDeg p φ

/-- Bit width `W = ⌊log₂ (p ^ w)⌋ + 1` for sampling challenges in `𝔽_{p^w}`. -/
private def extFieldBits (p : ℕ) (φ : CNF ℕ) : ℕ :=
  Nat.log 2 (extCard p φ) + 1

private theorem one_le_extDeg {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) : 1 ≤ extDeg p φ :=
  Nat.clog_pos hp (by unfold extTargetSize; omega)

private theorem extTargetSize_le_extCard {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    extTargetSize φ ≤ extCard p φ :=
  Nat.le_pow_clog hp _

private theorem extCard_le {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    extCard p φ ≤ p * extTargetSize φ := by
  have hw := one_le_extDeg hp φ
  have hlt : p ^ (extDeg p φ - 1) < extTargetSize φ := by
    unfold extDeg at hw ⊢
    exact (Nat.lt_clog_iff_pow_lt hp).1 (by omega)
  have heq : extCard p φ = p * p ^ (extDeg p φ - 1) := by
    unfold extCard
    conv_lhs => rw [show extDeg p φ = (extDeg p φ - 1) + 1 by omega, pow_succ']
  rw [heq]
  exact Nat.mul_le_mul_left p hlt.le

private theorem extDeg_le_extTargetSize {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    extDeg p φ ≤ extTargetSize φ := by
  have hw := one_le_extDeg hp φ
  have h1 : extDeg p φ ≤ p ^ (extDeg p φ - 1) + 1 := by
    have h2 : extDeg p φ - 1 < 2 ^ (extDeg p φ - 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (extDeg p φ - 1) ≤ p ^ (extDeg p φ - 1) := Nat.pow_le_pow_left (by omega) _
    omega
  have hlt : p ^ (extDeg p φ - 1) < extTargetSize φ := by
    unfold extDeg at hw ⊢
    exact (Nat.lt_clog_iff_pow_lt hp).1 (by omega)
  omega

private theorem extCard_lt_two_pow_extFieldBits (p : ℕ) (φ : CNF ℕ) :
    extCard p φ < 2 ^ extFieldBits p φ :=
  Nat.lt_pow_succ_log_self one_lt_two _

private theorem two_pow_extFieldBits_le {p : ℕ} (hp : 0 < p) (φ : CNF ℕ) :
    2 ^ extFieldBits p φ ≤ 2 * extCard p φ := by
  unfold extFieldBits
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (pow_pos hp _).ne')

private theorem extTargetSize_le_poly {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    extTargetSize φ ≤ 18 * (n + 1) ^ 2 := by
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  unfold extTargetSize
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hm 1) (Nat.add_le_add_right hD 1)
  nlinarith

private theorem extFieldBits_le_linear {p : ℕ} (hp : 1 < p) {φ : CNF ℕ} {n : ℕ}
    (hD : φ.vars.length ≤ n) :
    extFieldBits p φ ≤ 2 * n + p + 8 := by
  have hT := extTargetSize_le_poly hD
  have hC : extCard p φ ≤ 18 * p * (n + 1) ^ 2 :=
    (extCard_le hp φ).trans (by nlinarith)
  have hpow : extCard p φ < 2 ^ (2 * n + p + 7) := by
    have hn : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
    have h2 : (n + 1) ^ 2 ≤ 2 ^ (2 * n + 2) := by
      calc (n + 1) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left hn 2
        _ = 2 ^ (2 * n + 2) := by rw [← pow_mul]; congr 1; ring
    have hp2 : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
    have h18 : 18 < 2 ^ 5 := by norm_num
    calc extCard p φ ≤ 18 * p * (n + 1) ^ 2 := hC
      _ < 2 ^ 5 * p * (n + 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h18 (by omega)) (by positivity)
      _ ≤ 2 ^ 5 * 2 ^ p * 2 ^ (2 * n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) h2
      _ = 2 ^ (2 * n + p + 7) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hpos : 0 < extCard p φ := pow_pos (by omega) _
  unfold extFieldBits
  have hlog : Nat.log 2 (extCard p φ) < 2 * n + p + 7 :=
    (Nat.log_lt_iff_lt_pow one_lt_two hpos.ne').2 hpow
  omega

private noncomputable def extQueryBoundPoly (p : ℕ) : Polynomial ℕ :=
  Polynomial.C (300 * (2 * p + 1) ^ 2 + 100) * (Polynomial.X + 1) ^ 4

private noncomputable def extRandPoly (p : ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (p + 8) * Polynomial.X

private theorem extRandLen_le {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    φ.numVars * extFieldBits p φ ≤ (extRandPoly p).eval (encCNF φ).length := by
  set n := (encCNF φ).length
  have hD : φ.vars.length ≤ n := SAT.length_vars_le φ
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have hW := extFieldBits_le_linear hp hD
  have hmul := Nat.mul_le_mul hm hW
  simp only [extRandPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith

private theorem length_encExtSumCheckQuery_le {p : ℕ} (hp : 1 < p) {φ : CNF ℕ}
    {g : List ℕ} {r : List (List ℕ)} {uVec : List ℕ} {j a : ℕ}
    (hg_len : g.length = extDeg p φ) (hg_lt : ∀ x ∈ g, x < p)
    (hr_len : r.length ≤ φ.numVars)
    (hr_props : ∀ v ∈ r, v.length = extDeg p φ ∧ ∀ x ∈ v, x < p)
    (hu_len : uVec.length = extDeg p φ) (hu_lt : ∀ x ∈ uVec, x < p)
    (hj : j < extDeg p φ) (ha : a < p) :
    (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩).length ≤
      (extQueryBoundPoly p).eval (encCNF φ).length := by
  set n := (encCNF φ).length
  have hD : φ.vars.length ≤ n := SAT.length_vars_le φ
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have hw_le : extDeg p φ ≤ 18 * (n + 1) ^ 2 :=
    (extDeg_le_extTargetSize hp φ).trans (extTargetSize_le_poly hD)
  have hg_enc : (encList encUnary g).length ≤ extDeg p φ * (2 * p + 1) := by
    rw [← hg_len]
    exact ModSumCheck.length_encList_unary_le_of_lt hg_lt
  have hr_enc : (encList (encList encUnary) (r ++ [uVec])).length ≤
      (n + 1) * (2 * (extDeg p φ * (2 * p + 1)) + 1) := by
    rw [length_encList]
    have hsum := List.sum_le_length_nsmul
      ((r ++ [uVec]).map fun v => 2 * (encList encUnary v).length + 1)
      (2 * (extDeg p φ * (2 * p + 1)) + 1)
      fun y hy => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
        have hv_le : (encList encUnary v).length ≤ extDeg p φ * (2 * p + 1) := by
          rcases List.mem_append.1 hv with hv | hv
          · obtain ⟨hl, hlt⟩ := hr_props v hv
            rw [← hl]
            exact ModSumCheck.length_encList_unary_le_of_lt hlt
          · rw [List.mem_singleton.1 hv, ← hu_len]
            exact ModSumCheck.length_encList_unary_le_of_lt hu_lt
        omega
    simp only [List.length_map, List.length_append, List.length_singleton, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ (by omega))
  rw [encExtSumCheckQuery_apply, encExtSumCheckQueryFields, length_encProd, length_encProd,
    length_encProd, length_encProd]
  simp only [encUnary_apply, List.length_replicate, extQueryBoundPoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  set P := 2 * p + 1
  have hP1 : 1 ≤ P := by omega
  have hP2 : P ≤ P ^ 2 := Nat.le_self_pow two_ne_zero P
  have h1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) (n + 1)
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hwn : (n + 1) * extDeg p φ ≤ 18 * (n + 1) ^ 3 := by
    calc (n + 1) * extDeg p φ ≤ (n + 1) * (18 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hw_le
      _ = 18 * (n + 1) ^ 3 := by ring
  have hwnP : (n + 1) * (extDeg p φ * P) ≤ 18 * P ^ 2 * (n + 1) ^ 4 := by
    calc (n + 1) * (extDeg p φ * P) = ((n + 1) * extDeg p φ) * P := by ring
      _ ≤ (18 * (n + 1) ^ 3) * P := Nat.mul_le_mul_right P hwn
      _ ≤ (18 * (n + 1) ^ 4) * P ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 18 h3) hP2
      _ = 18 * P ^ 2 * (n + 1) ^ 4 := by ring
  have hwP : extDeg p φ * P ≤ 18 * P ^ 2 * (n + 1) ^ 4 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hwnP
  have h1_4 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hp_le : p ≤ P ^ 2 * (n + 1) ^ 4 := by
    have : p ≤ P ^ 2 := (by omega : p ≤ P).trans hP2
    exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hr_exp : (n + 1) * (2 * (extDeg p φ * P) + 1) =
      2 * ((n + 1) * (extDeg p φ * P)) + (n + 1) := by ring
  rw [hr_exp] at hr_enc
  nlinarith

private theorem extTargetSize_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extTargetSize (φ x)) encIn encUnary := by
  unfold extTargetSize; fun_prop

private theorem extDeg_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extDeg p (φ x)) encIn encUnary :=
  (ComputableInPolyTime.unary_clog_const p).comp (extTargetSize_pt hφ)

private theorem extCard_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extCard p (φ x)) encIn encUnary :=
  ComputableInPolyTime.unary_pow_clog_const (extTargetSize_pt hφ) p p

private theorem extFieldBits_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extFieldBits p (φ x)) encIn encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp (extCard_pt p hφ)) (ComputableInPolyTime.const 1)

/-- The deterministic irreducible modulus `g` selected for formula `φ` over `ZMod p`. -/
private def extModulus (p : ℕ) (φ : CNF ℕ) : List ℕ :=
  ModSumCheck.leastIrreducibleMonicP p (extCard p φ) (extDeg p φ)

private theorem extModulus_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {φ : γ → CNF ℕ} (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extModulus p (φ x)) encIn (encList encUnary) :=
  ModSumCheck.leastIrreducibleMonicP_pt p hp (extCard_pt p hφ) (extDeg_pt p hφ)

/-- Reconstruct a field element `oracle r u ∈ 𝔽_{p^w}` from advice `adv` by querying
`proverResidueSet p` across each coordinate `j < w` and residue `a < p`. -/
private def extOracleOf (p : ℕ) (S W_blk : Polynomial ℕ) (m : ℕ) (φ : CNF ℕ) (g : List ℕ)
    (adv : List Bool) (rPref : List (List ℕ)) (u : ℕ) : List ℕ :=
  let w := g.length
  let uVec := ModSumCheck.basePDigits p w u
  (List.range w).map fun j =>
    ((List.range p).find? fun a =>
      evalAdvice (S.eval m) (W_blk.eval m) adv
        (encExtSumCheckQuery ⟨φ, g, rPref ++ [uVec], j, a⟩)).getD 0

private theorem extOracleOf_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    (S W_blk : Polynomial ℕ) {m : γ → ℕ} {φ : γ → CNF ℕ} {g : γ → List ℕ} {adv : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hadv : ComputableInPolyTime adv encIn encBits) :
    ComputableInPolyTime
      (fun t : ModSumCheck.ExtOracleCall γ =>
        extOracleOf p S W_blk (m t.ctx) (φ t.ctx) (g t.ctx) (adv t.ctx) t.prefixVals t.point)
      (ModSumCheck.encExtOracleCall γ encIn) (encList encUnary) := by
  open ComputableInPolyTime in
  let encQ := ModSumCheck.encExtOracleCall γ encIn
  have hγ : ComputableInPolyTime (fun t : ModSumCheck.ExtOracleCall γ => t.ctx) encQ encIn :=
    ModSumCheck.encExtOracleCall_ctx_polyTime γ encIn id'
  have hr : ComputableInPolyTime (fun t : ModSumCheck.ExtOracleCall γ => t.prefixVals)
      encQ (encList (encList encUnary)) :=
    ModSumCheck.encExtOracleCall_prefixVals_polyTime γ encIn id'
  have hu : ComputableInPolyTime (fun t : ModSumCheck.ExtOracleCall γ => t.point) encQ encUnary :=
    ModSumCheck.encExtOracleCall_point_polyTime γ encIn id'
  have hglen : ComputableInPolyTime (fun t : ModSumCheck.ExtOracleCall γ => (g t.ctx).length)
      encQ encUnary := (length_list encUnary).comp (hg.comp hγ)
  have huVec := ModSumCheck.basePDigits_pt p hp hglen hu
  have hpref := listAppend' hr (cons' huVec (const []))
  unfold extOracleOf
  refine mapWithInput (range.comp hglen) ?_
  have hq : ComputableInPolyTime
      (fun z : (ModSumCheck.ExtOracleCall γ × ℕ) × ℕ =>
        encExtSumCheckQuery
          ⟨φ z.1.1.ctx, g z.1.1.ctx,
            z.1.1.prefixVals ++ [ModSumCheck.basePDigits p (g z.1.1.ctx).length z.1.1.point],
            z.1.2, z.2⟩)
      (encProd (encProd encQ encUnary) encUnary) encBits :=
    encoding_comp (encExtSumCheckQuery_mk_polyTime
      (hφ.comp (hγ.comp (fst _ _).fst'))
      (hg.comp (hγ.comp (fst _ _).fst'))
      (hpref.comp (fst _ _).fst')
      ((fst _ _).snd')
      (snd _ _))
  have _ := computableInPolyTime_evalAdvice_eval S W_blk
    (hm.comp (hγ.comp (fst _ _).fst'))
    (hadv.comp (hγ.comp (fst _ _).fst')) hq
  polytime

/-- Honest completeness of `extOracleOf` when `adv` correctly decides `proverResidueSet p` on all
queries of length `≤ extQueryBoundPoly p |>.eval m` with `(encCNF φ).length ≤ m`. -/
private theorem extOracleOf_honest {p : ℕ} [Fact p.Prime] {L_prover : Language Bool}
    (hL_spec : ∀ q : ExtSumCheckQuery, q ∈ proverResidueSet p ↔ encExtSumCheckQuery q ∈ L_prover)
    {S W_blk : Polynomial ℕ} {m : ℕ} {adv : List Bool}
    (hadv_eval : ∀ w : List Bool, w.length ≤ (extQueryBoundPoly p).eval m →
      (evalAdvice (S.eval m) (W_blk.eval m) adv w = true ↔ w ∈ L_prover))
    {φ : CNF ℕ} (hφm : (encCNF φ).length ≤ m) :
    let g := extModulus p φ
    ∀ r : List (List ℕ), r.length < φ.numVars →
      (∀ v ∈ r, v.length = g.length ∧ ∀ a ∈ v, a < p) →
      ∀ u ≤ φ.vars.length,
        modVal p g (extOracleOf p S W_blk m φ g adv r u) =
          SumCheck.partialSum φ ((r ++ [ModSumCheck.basePDigits p g.length u]).map
            (modVal p g)) := by
  have hp : p.Prime := Fact.out
  intro g r hrlen hrprops u hu
  have hw1 : 1 ≤ extDeg p φ := one_le_extDeg hp.one_lt φ
  obtain ⟨hglen, hglt, _⟩ := ModSumCheck.leastIrreducibleMonicP_spec (p := p) hw1
  change g.length = extDeg p φ at hglen
  change ∀ a ∈ g, a < p at hglt
  have hmono : (extQueryBoundPoly p).eval (encCNF φ).length ≤ (extQueryBoundPoly p).eval m := by
    simp only [extQueryBoundPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hφm 1) 4)
  set uVec := ModSumCheck.basePDigits p g.length u
  have hu_len : uVec.length = extDeg p φ := by rw [ModSumCheck.length_basePDigits, hglen]
  have hu_lt : ∀ x ∈ uVec, x < p := ModSumCheck.mem_basePDigits_lt hp.pos g.length u
  have hcoord (j : ℕ) (hj : j < g.length) :
      ((extOracleOf p S W_blk m φ g adv r u).getD j 0 : ZMod p) =
        (AdjoinRoot.modByMonicHom ((monic_monicOf g).map (Int.castRingHom (ZMod p)))
          (SumCheck.partialSum φ ((r ++ [uVec]).map (modVal p g)))).coeff j := by
    rw [← natCast_honestCoordSum φ (r ++ [uVec]) j hj 0]
    set a₀ := honestCoordSum p ⟨φ, g, r ++ [uVec], j, 0⟩ % p
    have ha₀_lt : a₀ < p := Nat.mod_lt _ hp.pos
    have htest (a : ℕ) (ha : a < p) :
        evalAdvice (S.eval m) (W_blk.eval m) adv
          (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩) = decide (a = a₀) := by
      have hqlen := (length_encExtSumCheckQuery_le hp.one_lt hglen hglt hrlen.le
        (fun v hv => by simpa only [hglen] using hrprops v hv) hu_len hu_lt
        (hglen ▸ hj) ha).trans hmono
      rw [Bool.eq_iff_iff, hadv_eval _ hqlen, ← hL_spec, decide_eq_true_eq]
      change honestCoordSum p ⟨φ, g, r ++ [uVec], j, a⟩ % p = a % p ↔ a = a₀
      rw [honestCoordSum_residue_irrel p φ g (r ++ [uVec]) j a 0, Nat.mod_eq_of_lt ha]
      exact eq_comm
    have hfind : ((List.range p).find? fun a =>
        evalAdvice (S.eval m) (W_blk.eval m) adv
          (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)) = some a₀ := by
      have hcongr : ((List.range p).find? fun a =>
          evalAdvice (S.eval m) (W_blk.eval m) adv
            (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)) =
          (List.range p).find? (fun a => decide (a = a₀)) := by
        have haux (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
            l.find? (fun a => evalAdvice (S.eval m) (W_blk.eval m) adv
              (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)) =
            l.find? (fun a => decide (a = a₀)) := by
          induction l with
          | nil => rfl
          | cons x l ih =>
            simp only [List.find?_cons, htest x (hl x (by simp))]
            cases decide (x = a₀)
            · exact ih fun y hy => hl y (by simp [hy])
            · rfl
        exact haux (List.range p) fun a ha => List.mem_range.1 ha
      rw [hcongr]
      have hsome : ((List.range p).find? fun a => decide (a = a₀)).isSome :=
        List.find?_isSome.2 ⟨a₀, List.mem_range.2 ha₀_lt, decide_eq_true rfl⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
      have hba : b = a₀ := of_decide_eq_true (List.find?_some (p := fun a => decide (a = a₀)) hb)
      rw [hb, hba]
    have hj_len : j < (extOracleOf p S W_blk m φ g adv r u).length := by
      simp [extOracleOf, hj]
    rw [List.getD_eq_getElem _ _ hj_len]
    simp only [extOracleOf, List.getElem_map, List.getElem_range]
    change (((List.range p).find? fun a =>
      evalAdvice (S.eval m) (W_blk.eval m) adv
        (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)).getD 0 : ZMod p) = _
    rw [hfind, Option.getD_some, ZMod.natCast_mod]
  obtain ⟨ys, -, -, hys⟩ := exists_modVal_eq
    (SumCheck.partialSum φ ((r ++ [uVec]).map (modVal p g)))
  rw [← hys, modVal_eq_mk, modVal_eq_mk]
  refine congrArg (AdjoinRoot.mk _) (Finset.sum_congr rfl fun j hj => ?_)
  have hj' : j < g.length := Finset.mem_range.mp hj
  have hc := hcoord j hj'
  rw [← hys, coeff_modByMonicHom_modVal, ite_eq_left hj'] at hc
  rw [hc]

/-- Extract `φ.numVars` field challenges from `coins` in `𝔽_{p^w}`. -/
private def extChallengesOf (p : ℕ) (φ : CNF ℕ) (coins : List Bool) : List (List ℕ) :=
  let w := extDeg p φ
  let q := extCard p φ
  let W := extFieldBits p φ
  (BitString.listRows φ.numVars W coins).map fun row =>
    ModSumCheck.basePDigits p w (BitString.boundedBinaryValue (2 * q) row % q)

private theorem extChallengesOf_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {φ : γ → CNF ℕ} {coins : γ → List Bool}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => extChallengesOf p (φ x) (coins x))
      encIn (encList (encList encUnary)) := by
  open ComputableInPolyTime in
  have hm : ComputableInPolyTime (fun x => (φ x).numVars) encIn encUnary :=
    SAT.computableInPolyTime_numVars.comp hφ
  have hw := extDeg_pt p hφ
  have hq := extCard_pt p hφ
  have hW := extFieldBits_pt p hφ
  have hrows := bitsRowsWithInput hm hW hcoins
  unfold extChallengesOf
  refine mapWithInput hrows ?_
  have h2q := unary_mul' (const 2) (hq.comp (fst encIn encBits))
  have hval := unary_mod' (bitsBoundedBinaryValueWithInput h2q (snd encIn encBits))
    (hq.comp (fst encIn encBits))
  exact ModSumCheck.basePDigits_pt p hp (hw.comp (fst encIn encBits)) hval

/-- Core extension-field LFKN check for `SharpSAT φ ≡ c₀ (mod p)` using advice `adv` (for length
parameter `m`) and random string `coins`. -/
private def extVerifyFormula (p : ℕ) (S W_blk : Polynomial ℕ) (m : ℕ) (φ : CNF ℕ)
    (c₀ : ℕ) (adv coins : List Bool) : Bool :=
  (ModSumCheck.extOps p (extCard p φ, extModulus p φ)).verify φ
    (ModSumCheck.extConst p (extModulus p φ) c₀)
    (extOracleOf p S W_blk m φ (extModulus p φ) adv) (extChallengesOf p φ coins)

section ExtVerifyPT

attribute [local irreducible] extModulus extCard extDeg extOracleOf extChallengesOf
  ModSumCheck.extConst ModSumCheck.extOps

private theorem extVerifyFormula_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    (S W_blk : Polynomial ℕ) {m c₀ : γ → ℕ} {φ : γ → CNF ℕ} {adv coins : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hc₀ : ComputableInPolyTime c₀ encIn encUnary)
    (hadv : ComputableInPolyTime adv encIn encBits)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => extVerifyFormula p S W_blk (m x) (φ x) (c₀ x) (adv x) (coins x))
      encIn encBool := by
  open ComputableInPolyTime in
  have hg := extModulus_pt p hp hφ
  unfold extVerifyFormula
  exact (ModSumCheck.extOps_isPolyTime p hp).verify ((extCard_pt p hφ).prod hg) hφ
    (ModSumCheck.extConst_pt p hp hg hc₀) (extChallengesOf_pt p hp hφ hcoins)
    ((extOracleOf_pt p hp S W_blk hm hφ hg hadv).comp
      (ModSumCheck.encExtOracleCall_mk_polyTime γ encIn (fst _ _).fst' (fst _ _).snd' (snd _ _)))

end ExtVerifyPT

private theorem extModulus_params {p : ℕ} [Fact p.Prime] (φ : CNF ℕ) :
    let g := extModulus p φ
    g.length = extDeg p φ ∧ Irreducible ((monicOf g).map (Int.castRingHom (ZMod p))) ∧
      extCard p φ = p ^ g.length ∧ φ.vars.length < p ^ g.length := by
  have hp : p.Prime := Fact.out
  obtain ⟨hglen, _, hgirr⟩ :=
    ModSumCheck.leastIrreducibleMonicP_spec (p := p) (one_le_extDeg hp.one_lt φ)
  set g := extModulus p φ
  have hg_len : g.length = extDeg p φ := hglen
  have hcard : extCard p φ = p ^ g.length := by rw [hg_len]; rfl
  have hD : φ.vars.length < p ^ g.length := by
    rw [← hcard]
    have h1 := extTargetSize_le_extCard hp.one_lt φ
    unfold extTargetSize at h1
    nlinarith
  exact ⟨hg_len, hgirr, hcard, hD⟩

private theorem card_filter_ofFn_eq_of_eq {m n : ℕ} (h : m = n) (P : List Bool → Prop)
    [DecidablePred fun w : Fin m → Bool => P (List.ofFn w)]
    [DecidablePred fun w : Fin n → Bool => P (List.ofFn w)] :
    (Finset.univ.filter fun w : Fin m → Bool => P (List.ofFn w)).card =
      (Finset.univ.filter fun w : Fin n → Bool => P (List.ofFn w)).card := by
  subst h
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Perfect completeness of `extVerifyFormula`: if `SharpSAT φ % p = c₀ % p`, honest advice `adv`
causes `extVerifyFormula` to accept EVERY coin string. -/
private theorem extVerifyFormula_complete {p : ℕ} [Fact p.Prime] {L_prover : Language Bool}
    (hL_spec : ∀ q : ExtSumCheckQuery, q ∈ proverResidueSet p ↔ encExtSumCheckQuery q ∈ L_prover)
    {S W_blk : Polynomial ℕ} {m : ℕ} {adv : List Bool}
    (hadv_eval : ∀ w : List Bool, w.length ≤ (extQueryBoundPoly p).eval m →
      (evalAdvice (S.eval m) (W_blk.eval m) adv w = true ↔ w ∈ L_prover))
    {φ : CNF ℕ} (hφm : (encCNF φ).length ≤ m) {c₀ : ℕ}
    (hc₀ : SharpSAT φ % p = c₀ % p) (coins : List Bool) :
    extVerifyFormula p S W_blk m φ c₀ adv coins = true := by
  obtain ⟨_, hgirr, hcard, hD⟩ := extModulus_params (p := p) φ
  have : Fact (Irreducible ((monicOf (extModulus p φ)).map (Int.castRingHom (ZMod p)))) := ⟨hgirr⟩
  have hc₀_eq : modVal p (extModulus p φ)
        (ModSumCheck.extConst p (extModulus p φ) c₀) =
      (SharpSAT φ : ModRing p (extModulus p φ)) := by
    rw [ModSumCheck.modVal_extConst]
    have hz : (c₀ : ZMod p) = (SharpSAT φ : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' c₀ (SharpSAT φ) p).2 hc₀.symm
    change AdjoinRoot.of _ (c₀ : ZMod p) = AdjoinRoot.of _ (SharpSAT φ : ZMod p)
    rw [hz]
  unfold extVerifyFormula
  rw [hcard]
  exact ModSumCheck.extOps_lawful.verify_complete φ hD _ hc₀_eq _
    (fun r hr hnorm => extOracleOf_honest hL_spec hadv_eval hφm r hr fun v hv => by
      obtain ⟨x, rfl⟩ := hnorm v hv
      exact ⟨length_addSmulMod .., fun _ => lt_of_mem_addSmulMod (Fact.out : p.Prime).pos⟩)
    _ (by simp [extChallengesOf])

/-- Soundness of `extVerifyFormula`: if `SharpSAT φ % p ≠ c₀ % p`, then for EVERY advice string
`adv` and EVERY coin length `R ≥ φ.numVars * extFieldBits p φ`, at most `1 / 8` of all `R`-bit
coin strings are accepted. -/
private theorem extVerifyFormula_sound {p : ℕ} [Fact p.Prime] (S W_blk : Polynomial ℕ)
    (m : ℕ) {φ : CNF ℕ} {c₀ : ℕ} (hc₀ : SharpSAT φ % p ≠ c₀ % p) (adv : List Bool)
    {R : ℕ} (hR : φ.numVars * extFieldBits p φ ≤ R) :
    8 * (Finset.univ.filter fun coins : Fin R → Bool =>
      extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn coins) = true).card ≤ 2 ^ R := by
  have hp : p.Prime := Fact.out
  obtain ⟨hglen, hgirr, hcard, hD⟩ := extModulus_params (p := p) φ
  set g := extModulus p φ
  have : Fact (Irreducible ((monicOf g).map (Int.castRingHom (ZMod p)))) := ⟨hgirr⟩
  let : Field (ModRing p g) := AdjoinRoot.instField
  have hqW : p ^ g.length ≤ 2 ^ extFieldBits p φ :=
    (hcard ▸ extCard_lt_two_pow_extFieldBits p φ).le
  have hc₀_ne : modVal p g (ModSumCheck.extConst p g c₀) ≠ (SharpSAT φ : ModRing p g) := by
    rw [ModSumCheck.modVal_extConst]
    intro heq
    have hz : (c₀ : ZMod p) = (SharpSAT φ : ZMod p) :=
      RingHom.injective (AdjoinRoot.of ((monicOf g).map (Int.castRingHom (ZMod p))))
        (by simpa only [map_natCast] using heq)
    exact hc₀ ((ZMod.natCast_eq_natCast_iff' c₀ (SharpSAT φ) p).1 hz).symm
  set R₀ := φ.numVars * extFieldBits p φ
  have htake_eq (coins : Fin R → Bool) :
      extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn coins) =
        extVerifyFormula p S W_blk m φ c₀ adv ((List.ofFn coins).take R₀) := by
    unfold extVerifyFormula extChallengesOf
    dsimp only
    rw [BitString.listRows_take]
  simp_rw [htake_eq]
  have hcard_take : (Finset.univ.filter fun coins : Fin R → Bool =>
      extVerifyFormula p S W_blk m φ c₀ adv ((List.ofFn coins).take R₀) = true).card =
      (Finset.univ.filter fun v : Fin R₀ → Bool =>
        extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn v) = true).card * 2 ^ (R - R₀) := by
    rw [card_filter_ofFn_eq_of_eq (Nat.add_sub_cancel' hR).symm
        (fun w => extVerifyFormula p S W_blk m φ c₀ adv (w.take R₀) = true),
      BitString.card_filter_ofFn_add R₀ (R - R₀)
        (fun u _ => extVerifyFormula p S W_blk m φ c₀ adv u = true)]
    have hconst (u : Fin R₀ → Bool) :
        (Finset.univ.filter fun _ : Fin (R - R₀) → Bool =>
          extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn u) = true).card =
        if extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn u) = true then 2 ^ (R - R₀) else 0 := by
      split_ifs with hu <;> simp [hu]
    simp_rw [hconst]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  rw [hcard_take, show 2 ^ R = 2 ^ R₀ * 2 ^ (R - R₀) by rw [← pow_add, Nat.add_sub_cancel' hR],
    ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have hsound := ModSumCheck.extOps_lawful.verify_sound φ hD hqW
    (ModSumCheck.extConst p g c₀) hc₀_ne (extOracleOf p S W_blk m φ g adv)
  have hrow_eq (v : Fin R₀ → Bool) :
      extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn v) =
        (ModSumCheck.extOps p (p ^ g.length, g)).verify φ (ModSumCheck.extConst p g c₀)
          (extOracleOf p S W_blk m φ g adv)
          ((BitString.listRows φ.numVars (extFieldBits p φ) (List.ofFn v)).map fun row =>
            ModSumCheck.basePDigits p g.length (BitString.binaryValue row % p ^ g.length)) := by
    unfold extVerifyFormula extChallengesOf
    dsimp only
    rw [hcard, hglen]
    congr 1
    refine List.map_congr_left fun row hrow => ?_
    have hrow_lt : BitString.binaryValue row < 2 ^ extFieldBits p φ := by
      simpa only [BitString.length_of_mem_listRows hrow] using BitString.binaryValue_lt_two_pow row
    have hle_2q : BitString.binaryValue row ≤ 2 * p ^ extDeg p φ := by
      simpa only [extCard] using hrow_lt.le.trans (two_pow_extFieldBits_le hp.pos φ)
    rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hle_2q]
  simp_rw [hrow_eq]
  have h16 : 16 * φ.numVars * φ.vars.length ≤ p ^ g.length := by
    rw [← hcard]
    have h1 := extTargetSize_le_extCard hp.one_lt φ
    unfold extTargetSize at h1
    nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp.pos g.length)
  calc p ^ g.length * (8 * _) = 8 * (p ^ g.length * _) := Nat.mul_left_comm _ _ _
    _ ≤ 8 * (2 * φ.numVars * φ.vars.length * 2 ^ R₀) := Nat.mul_le_mul_left 8 hsound
    _ = (16 * φ.numVars * φ.vars.length) * 2 ^ R₀ := by ring
    _ ≤ p ^ g.length * 2 ^ R₀ := Nat.mul_le_mul_right _ h16

/-- The `MA` verifier for `ModSAT p`: Merlin sends `(c₀, adv)` (`cBits` bits for `c₀ ∈ {1,…,p-1}`
followed by the circuit advice string `adv`), and Arthur checks `0 < c₀ < p` and runs
`extVerifyFormula`. -/
private def modSATMAVerifier (p : ℕ) (S W_blk P_adv : Polynomial ℕ)
    (x : CNF ℕ × List Bool) : Bool :=
  let cBits := Nat.log 2 p + 1
  let n := (encCNF x.1).length
  let c₀ := BitString.boundedBinaryValue p (x.2.take cBits)
  let adv := (x.2.drop cBits).take (P_adv.eval n)
  let coins := x.2.drop (cBits + P_adv.eval n)
  decide (0 < c₀) && decide (c₀ < p) && extVerifyFormula p S W_blk n x.1 c₀ adv coins

private theorem computableInPolyTime_modSATMAVerifier {p : ℕ} (hp : 0 < p)
    (S W_blk P_adv : Polynomial ℕ) :
    ComputableInPolyTime (modSATMAVerifier p S W_blk P_adv) (encProd encCNF encBits) encBool := by
  open ComputableInPolyTime in
  let cBits := Nat.log 2 p + 1
  have hn : ComputableInPolyTime (fun x : CNF ℕ × List Bool => (encCNF x.1).length)
      (encProd encCNF encBits) encUnary := (encoding_length encCNF).comp (fst _ _)
  have hc₀ : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => BitString.boundedBinaryValue p (x.2.take cBits))
      (encProd encCNF encBits) encUnary :=
    bitsBoundedBinaryValueWithInput (const p) (bitsTakeWithInput (snd _ _) (const cBits))
  have hadv : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => (x.2.drop cBits).take (P_adv.eval (encCNF x.1).length))
      (encProd encCNF encBits) encBits :=
    bitsTakeWithInput (bitsDropWithInput (snd _ _) (const cBits)) ((unary_eval P_adv).comp hn)
  have hcoins : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => x.2.drop (cBits + P_adv.eval (encCNF x.1).length))
      (encProd encCNF encBits) encBits :=
    bitsDropWithInput (snd _ _) (unary_add' (const cBits) ((unary_eval P_adv).comp hn))
  unfold modSATMAVerifier
  exact bool_and' (bool_and' (unary_lt' (const 0) hc₀) (unary_lt' hc₀ (const p)))
    (extVerifyFormula_pt p hp S W_blk hn (fst _ _) hc₀ hadv hcoins)

/-- **LFKN checkability of `ModSAT p` under `ModP p ⊆ P/poly`** for prime `p`
[LundFortnowKarloffNisan1992]. -/
private theorem modSAT_mem_MA_of_prime {p : ℕ} (hp : p.Prime)
    (hModP : ModP p encBits ⊆ PPolyOn encBits) :
    ModSAT p ∈ MA encCNF := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L_prover, hL_PPoly, hL_spec⟩ := proverResidueSet_mem_PPolyOn hp hModP
  obtain ⟨S, W_blk, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
    PPoly.exists_evalAdvice hL_PPoly (extQueryBoundPoly p)
  let cBits := Nat.log 2 p + 1
  have hcBits_gt : p < 2 ^ cBits := Nat.lt_pow_succ_log_self one_lt_two p
  refine ⟨Polynomial.C cBits + P_adv, extRandPoly p, modSATMAVerifier p S W_blk P_adv,
    computableInPolyTime_modSATMAVerifier hp.pos S W_blk P_adv, fun φ => ?_⟩
  set n := (encCNF φ).length
  have hq_eval : (Polynomial.C cBits + P_adv).eval n = cBits + P_adv.eval n := by
    simp only [Polynomial.eval_add, Polynomial.eval_C]
  constructor
  · -- Completeness: Merlin sends `c₀ = SharpSAT φ % p` and the honest advice `α_adv n`.
    intro hφ
    set c₀ := SharpSAT φ % p
    have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero hφ
    have hc₀_lt : c₀ < p := Nat.mod_lt _ hp.pos
    obtain ⟨u_c, hu_c⟩ := BitString.exists_binaryValue_eq (hc₀_lt.trans hcBits_gt)
    let y : Fin ((Polynomial.C cBits + P_adv).eval n) → Bool :=
      BitString.ofList _ (List.ofFn u_c ++ α_adv n)
    have hy_list : List.ofFn y = List.ofFn u_c ++ α_adv n :=
      BitString.ofFn_ofList (by rw [List.length_append, List.length_ofFn, hα_len n, hq_eval])
    refine ⟨y, ?_⟩
    dsimp only [BoundedErrorAt]
    have hall : ∀ coins : Fin ((extRandPoly p).eval n) → Bool,
        modSATMAVerifier p S W_blk P_adv (φ, List.ofFn y ++ List.ofFn coins) = true := by
      intro coins
      unfold modSATMAVerifier
      dsimp only
      rw [hy_list, List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_ofFn]),
        List.take_of_length_le (by rw [List.length_ofFn]),
        List.drop_left' List.length_ofFn,
        List.take_left' (hα_len n),
        ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, List.length_ofFn, hα_len n])]
      rw [BitString.boundedBinaryValue_eq, hu_c, Nat.min_eq_right hc₀_lt.le]
      simp only [hc₀_pos, hc₀_lt, decide_true, Bool.true_and]
      exact extVerifyFormula_complete hL_spec (hα_eval n) le_rfl (Nat.mod_mod _ p).symm _
    rw [Finset.filter_true_of_mem fun coins _ => hall coins,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  · -- Soundness: `SharpSAT φ % p = 0`, so any `c₀ ∈ {1,…,p-1}` disagrees with `SharpSAT φ` mod `p`.
    intro hφ y
    have hzero : SharpSAT φ % p = 0 := Classical.not_not.1 hφ
    dsimp only [BoundedErrorAt]
    change 2 * 2 ^ ((extRandPoly p).eval n) ≤
      3 * (Finset.univ.filter fun coins : Fin ((extRandPoly p).eval n) → Bool =>
        modSATMAVerifier p S W_blk P_adv (φ, List.ofFn y ++ List.ofFn coins) = false).card
    have hylen : (List.ofFn y).length = cBits + P_adv.eval n := by rw [List.length_ofFn, hq_eval]
    set c₀ := BitString.boundedBinaryValue p ((List.ofFn y).take cBits)
    set adv := ((List.ofFn y).drop cBits).take (P_adv.eval n)
    have hval_eq (coins : Fin ((extRandPoly p).eval n) → Bool) :
        modSATMAVerifier p S W_blk P_adv (φ, List.ofFn y ++ List.ofFn coins) =
          (decide (0 < c₀) && decide (c₀ < p) &&
            extVerifyFormula p S W_blk n φ c₀ adv (List.ofFn coins)) := by
      have h1 : cBits ≤ (List.ofFn y).length := by omega
      have h2 : P_adv.eval n ≤ ((List.ofFn y).drop cBits).length := by rw [List.length_drop]; omega
      dsimp only [modSATMAVerifier]
      change (decide (0 < BitString.boundedBinaryValue p
            ((List.ofFn y ++ List.ofFn coins).take cBits)) &&
          decide (BitString.boundedBinaryValue p
            ((List.ofFn y ++ List.ofFn coins).take cBits) < p) &&
          extVerifyFormula p S W_blk n φ
            (BitString.boundedBinaryValue p ((List.ofFn y ++ List.ofFn coins).take cBits))
            (((List.ofFn y ++ List.ofFn coins).drop cBits).take (P_adv.eval n))
            ((List.ofFn y ++ List.ofFn coins).drop (cBits + P_adv.eval n))) = _
      simp only [List.take_append_of_le_length h1, List.drop_append_of_le_length h1,
        List.take_append_of_le_length h2, List.drop_left' hylen, c₀, adv]
    simp_rw [hval_eq]
    by_cases hvalid : 0 < c₀ ∧ c₀ < p
    · have hc₀_ne : SharpSAT φ % p ≠ c₀ % p := by
        rw [hzero, Nat.mod_eq_of_lt hvalid.2]; omega
      have hsound := extVerifyFormula_sound S W_blk n hc₀_ne adv
        (R := (extRandPoly p).eval n) (extRandLen_le hp.one_lt φ)
      simp only [hvalid.1, hvalid.2, decide_true, Bool.true_and]
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun coins : Fin ((extRandPoly p).eval n) → Bool =>
          extVerifyFormula p S W_blk n φ c₀ adv (List.ofFn coins) = false)
      simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at htot
      omega
    · have hfalse : (decide (0 < c₀) && decide (c₀ < p)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
      simp only [hfalse, Bool.false_and, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      omega

private theorem biUnion_mem_MA {α : Type} {enc : α ↪ List Bool} (s : Finset ℕ) (B : ℕ → Set α)
    (hB : ∀ p ∈ s, B p ∈ MA enc) : (⋃ p ∈ s, B p) ∈ MA enc := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
      NP_subset_MA (P_subset_NP empty_mem_P)
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_MA (hB a (Finset.mem_insert_self a s))
      (ih fun p hp => hB p (Finset.mem_insert_of_mem hp))

/-- **LFKN collapse for `ModP k`** for every modulus `k : ℕ` (prime, prime-power, or composite)
[LundFortnowKarloffNisan1992], [BeigelGill1992]: if
`ModP k encBits ⊆ PPolyOn encBits`, then `ModP k enc ⊆ MA enc` for every instance encoding `enc`.
Prime moduli use extension-field sum-check over `𝔽_{p^w}`; composite moduli follow via Hertrampf's
prime-factorization union decomposition (`mem_ModP_iff_primeFactors`) and union closure of `MA`
(`union_mem_MA`). -/
theorem ModP_subset_MA_of_ModP_subset_PPolyOn {k : ℕ} {α : Type} {enc : α ↪ List Bool}
    (hModP : ModP k encBits ⊆ PPolyOn encBits) :
    ModP k enc ⊆ MA enc := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ModP_zero]
    exact NP_subset_MA
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := (mem_ModP_iff_primeFactors hk).mp hA
    refine biUnion_mem_MA k.primeFactors B fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ppoly : ModP p encBits ⊆ PPolyOn encBits :=
      (ModP_subset_ModP_of_dvd (Nat.dvd_of_mem_primeFactors hp) hk).trans hModP
    exact ((ModSAT_modPComplete p).2 enc _ (hB p hp)).mem_MA
      (modSAT_mem_MA_of_prime hp_prime hp_ppoly)

/-- **LFKN collapse for `⊕P`** [LundFortnowKarloffNisan1992]:
if `ParityP encBits ⊆ PPolyOn encBits`, then `ParityP enc ⊆ MA enc` for every instance encoding
`enc`. -/
theorem ParityP_subset_MA_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    ParityP enc ⊆ MA enc := by
  rw [← ModP_two] at hParity ⊢
  exact ModP_subset_MA_of_ModP_subset_PPolyOn hParity

/-! ### 4. Toda + LFKN Collapse: `⊕P ⊆ P/poly → PH = MA` -/

open Classical in
private theorem ph_ma_complete {rLen sLen m : ℕ} {S W_blk : Polynomial ℕ}
    {L_prover : Language Bool}
    (hL_spec : ∀ q : ExtSumCheckQuery, q ∈ proverResidueSet 2 ↔ encExtSumCheckQuery q ∈ L_prover)
    {adv : List Bool}
    (hadv_eval : ∀ w : List Bool, w.length ≤ (extQueryBoundPoly 2).eval m →
      (evalAdvice (S.eval m) (W_blk.eval m) adv w = true ↔ w ∈ L_prover))
    {f : (Fin rLen → Bool) → CNF ℕ}
    (hf_le : ∀ r, (encCNF (f r)).length ≤ m)
    (hbad : 8 * (Finset.univ.filter fun r : Fin rLen → Bool => f r ∉ ParitySAT).card ≤ 2 ^ rLen) :
    2 * (2 ^ rLen * 2 ^ sLen) ≤
      3 * ∑ r : Fin rLen → Bool,
        (Finset.univ.filter fun s : Fin sLen → Bool =>
          extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let goodR (r : Fin rLen → Bool) : Prop := f r ∈ ParitySAT
  have hgood_lb : 7 * 2 ^ rLen ≤ 8 * (Finset.univ.filter goodR).card := by
    have hcard_univ : (Finset.univ : Finset (Fin rLen → Bool)).card = 2 ^ rLen := by simp
    finset_card [hcard_univ, hbad]
  have hsum_lb : (Finset.univ.filter goodR).card * 2 ^ sLen ≤
      ∑ r : Fin rLen → Bool,
        (Finset.univ.filter fun s : Fin sLen → Bool =>
          extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card := by
    calc (Finset.univ.filter goodR).card * 2 ^ sLen
        = ∑ _r ∈ Finset.univ.filter goodR, 2 ^ sLen := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ r ∈ Finset.univ.filter goodR,
          (Finset.univ.filter fun s : Fin sLen → Bool =>
            extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_sat : SharpSAT (f r) % 2 = 1 % 2 := by
            have hodd : Odd (SharpSAT (f r)) := (Finset.mem_filter.1 hr).2
            rwa [Nat.odd_iff] at hodd
          have hall (s : Fin sLen → Bool) :=
            extVerifyFormula_complete hL_spec hadv_eval (hf_le r) hr_sat (List.ofFn s)
          rw [Finset.filter_true_of_mem fun s _ => hall s,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ ∑ r : Fin rLen → Bool, _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hmul : 7 * (2 ^ rLen * 2 ^ sLen) ≤ 8 * ((Finset.univ.filter goodR).card * 2 ^ sLen) := by
    calc 7 * (2 ^ rLen * 2 ^ sLen) = (7 * 2 ^ rLen) * 2 ^ sLen := by ring
      _ ≤ (8 * (Finset.univ.filter goodR).card) * 2 ^ sLen := Nat.mul_le_mul_right _ hgood_lb
      _ = 8 * ((Finset.univ.filter goodR).card * 2 ^ sLen) := by ring
  have h8 := hmul.trans (Nat.mul_le_mul_left 8 hsum_lb)
  omega

open Classical in
private theorem ph_ma_sound {rLen sLen m : ℕ} {S W_blk : Polynomial ℕ} (adv : List Bool)
    {f : (Fin rLen → Bool) → CNF ℕ}
    (hR_le : ∀ r, (f r).numVars * extFieldBits 2 (f r) ≤ sLen)
    (hbad : 8 * (Finset.univ.filter fun r : Fin rLen → Bool => f r ∈ ParitySAT).card ≤ 2 ^ rLen) :
    4 * ∑ r : Fin rLen → Bool,
      (Finset.univ.filter fun s : Fin sLen → Bool =>
        extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card ≤
      2 ^ rLen * 2 ^ sLen := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let badR (r : Fin rLen → Bool) : Prop := f r ∈ ParitySAT
  have h8 : 8 * ∑ r : Fin rLen → Bool,
      (Finset.univ.filter fun s : Fin sLen → Bool =>
        extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card ≤
      2 * (2 ^ rLen * 2 ^ sLen) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) badR, mul_add]
    have hpart1 : 8 * ∑ r ∈ Finset.univ.filter badR,
        (Finset.univ.filter fun s : Fin sLen → Bool =>
          extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card ≤
        2 ^ rLen * 2 ^ sLen :=
      calc 8 * ∑ r ∈ Finset.univ.filter badR, _
          ≤ 8 * ∑ _r ∈ Finset.univ.filter badR, 2 ^ sLen :=
            Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun _ _ =>
              (Finset.card_filter_le _ _).trans_eq (by simp))
        _ = (8 * (Finset.univ.filter badR).card) * 2 ^ sLen := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 2 ^ rLen * 2 ^ sLen := Nat.mul_le_mul_right _ hbad
    have hpart2 : 8 * ∑ r ∈ Finset.univ.filter (fun r => ¬badR r),
        (Finset.univ.filter fun s : Fin sLen → Bool =>
          extVerifyFormula 2 S W_blk m (f r) 1 adv (List.ofFn s) = true).card ≤
        2 ^ rLen * 2 ^ sLen := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ Finset.univ.filter (fun r => ¬badR r), _
          ≤ ∑ _r ∈ Finset.univ.filter (fun r => ¬badR r), 2 ^ sLen :=
            Finset.sum_le_sum fun r hr => by
              have hnot : ¬Odd (SharpSAT (f r)) := (Finset.mem_filter.1 hr).2
              rw [Nat.odd_iff] at hnot
              exact extVerifyFormula_sound S W_blk m (by omega) adv (hR_le r)
        _ = (Finset.univ.filter (fun r : Fin rLen → Bool => ¬badR r)).card * 2 ^ sLen := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ rLen * 2 ^ sLen :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
    exact (Nat.add_le_add hpart1 hpart2).trans_eq (by ring)
  omega

open Classical in
private theorem exists_random_paritySAT_of_mem_PH {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ PH enc) :
    ∃ (ρ M_poly : Polynomial ℕ) (red : α × List Bool → CNF ℕ),
      ComputableInPolyTime red (encProd enc encBits) encCNF ∧
      (∀ (a : α) (r : Fin (ρ.eval (enc a).length) → Bool),
        (encCNF (red (a, List.ofFn r))).length ≤ M_poly.eval (enc a).length) ∧
      (∀ a : α, 8 * (Finset.univ.filter fun r : Fin (ρ.eval (enc a).length) → Bool =>
        ¬(red (a, List.ofFn r) ∈ ParitySAT ↔ a ∈ L)).card ≤ 2 ^ ρ.eval (enc a).length) := by
  open ComputableInPolyTime in
  obtain ⟨k, ps, V₀, -, hV₀, hLV₀⟩ := mem_PH.1 hL
  obtain ⟨ρ, ζ, W, hW, hrep⟩ := Toda.exists_isRandomParityRep_alternation hV₀ ps true 0 3
  let L' : Set (α × List Bool) :=
    {x | Odd (acceptCount (fun y => W (y.1, x.2 ++ y.2)) x.1 (ζ.eval (enc x.1).length))}
  have hL'_Parity : L' ∈ ParityP (encProd enc encBits) := by
    refine mem_ParityP.2 ⟨ζ,
      padVerifier (fun x : α × List Bool => ζ.eval (enc x.1).length)
        (fun x : (α × List Bool) × List Bool => W (x.1.1, x.1.2 ++ x.2)),
      computableInPolyTime_padVerifier
        ((unary_eval ζ).comp ((encoding_length enc).comp (fst enc encBits)))
        (hW.comp (((fst (encProd enc encBits) encBits).fst').prod
          (bitsAppend ((fst (encProd enc encBits) encBits).snd')
            (snd (encProd enc encBits) encBits)))),
      fun x => ?_⟩
    rw [acceptCount_padVerifier_of_le _ _ (a := x)
      (Polynomial.eval_mono _ (length_le_encProd_left _ _ x))]
    rfl
  obtain ⟨red, hred, hiff⟩ := ParitySAT_parityPComplete.2 (encProd enc encBits) L' hL'_Parity
  obtain ⟨M_red, hM_red⟩ := ((encoding_length encCNF).comp hred).polyBounded.exists_polynomial
  let M_poly : Polynomial ℕ := M_red.comp (2 * Polynomial.X + 1 + ρ)
  refine ⟨ρ, M_poly, red, hred, fun a r => ?_, fun a => ?_⟩
  · have h1 := hM_red (a, List.ofFn r)
    have hpair : (encProd enc encBits (a, List.ofFn r)).length =
        (2 * Polynomial.X + 1 + ρ).eval (enc a).length := by
      simp only [length_encProd, encBits_apply, List.length_ofFn, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    rwa [hpair, ← Polynomial.eval_comp] at h1
  · have h1 := hrep a [] (by simp)
    simp only [Polynomial.eval_ofNat, List.nil_append, ← hLV₀ a] at h1
    convert h1 using 2
    exact congrArg Finset.card (Finset.filter_congr fun r _ =>
      not_congr (iff_congr (hiff (a, List.ofFn r)).symm Iff.rfl))

/-- Forward direction `PH enc ⊆ MA enc` under `⊕P ⊆ P/poly`, combining Toda's `PH ⊆ BP·⊕P` at error
`1 / 8` with the length-uniform `P/poly` prover advice over `𝔽_{2^w}`. -/
private theorem PH_subset_MA_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    PH enc ⊆ MA enc := by
  open ComputableInPolyTime in
  intro L hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ρ, M_poly, red, hred, hred_le, hrep_err⟩ := exists_random_paritySAT_of_mem_PH hL
  obtain ⟨L_prover, hL_PPoly, hL_spec⟩ :=
    proverResidueSet_mem_PPolyOn Nat.prime_two (ModP_two.symm ▸ hParity)
  obtain ⟨S, W_blk, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
    PPoly.exists_evalAdvice hL_PPoly (extQueryBoundPoly 2)
  let Q : Polynomial ℕ := P_adv.comp M_poly
  let R_sc : Polynomial ℕ := (extRandPoly 2).comp M_poly
  let V_ma (x : α × List Bool) : Bool :=
    let n := (enc x.1).length
    let coins := x.2.drop (Q.eval n)
    extVerifyFormula 2 S W_blk (M_poly.eval n) (red (x.1, coins.take (ρ.eval n))) 1
      (x.2.take (Q.eval n)) (coins.drop (ρ.eval n))
  have hV_ma : ComputableInPolyTime V_ma (encProd enc encBits) encBool := by
    have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encProd enc encBits) encUnary := (encoding_length enc).comp (fst enc encBits)
    have hcoins := bitsDropWithInput (snd enc encBits) ((unary_eval Q).comp hn)
    exact extVerifyFormula_pt 2 (by omega) S W_blk ((unary_eval M_poly).comp hn)
      (hred.comp ((fst enc encBits).prod (bitsTakeWithInput hcoins ((unary_eval ρ).comp hn))))
      (const 1) (bitsTakeWithInput (snd enc encBits) ((unary_eval Q).comp hn))
      (bitsDropWithInput hcoins ((unary_eval ρ).comp hn))
  refine ⟨Q, ρ + R_sc, V_ma, hV_ma, fun a => ?_⟩
  set n := (enc a).length
  set m := M_poly.eval n
  have hQ_eq : Q.eval n = P_adv.eval m := Polynomial.eval_comp
  have hRsc_eq : R_sc.eval n = (extRandPoly 2).eval m := Polynomial.eval_comp
  have hsum_eval : (ρ + R_sc).eval n = ρ.eval n + R_sc.eval n := Polynomial.eval_add
  classical
  have ha_rep := hrep_err a
  have hsplit_V (adv : List Bool) (hadv : adv.length = Q.eval n) (b : Bool) :
      (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, adv ++ List.ofFn coins) = b).card =
      ∑ r : Fin (ρ.eval n) → Bool,
        (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
          extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 adv (List.ofFn s) = b).card := by
    rw [card_filter_ofFn_eq_of_eq hsum_eval (fun w => V_ma (a, adv ++ w) = b),
      ← BitString.card_filter_ofFn_add (ρ.eval n) (R_sc.eval n)
        (fun u v => extVerifyFormula 2 S W_blk m (red (a, u)) 1 adv v = b)]
    exact congrArg Finset.card (Finset.filter_congr fun coins _ => by
      simp only [V_ma, List.take_left' hadv, List.drop_left' hadv, n, m])
  constructor
  · intro ha
    let y : Fin (Q.eval n) → Bool := BitString.ofList (Q.eval n) (α_adv m)
    have hy_list : List.ofFn y = α_adv m := BitString.ofFn_ofList (by rw [hα_len m, hQ_eq])
    refine ⟨y, ?_⟩
    dsimp only [BoundedErrorAt]
    change 2 * 2 ^ ((ρ + R_sc).eval n) ≤
      3 * (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = true).card
    rw [hsplit_V (List.ofFn y) List.length_ofFn true, hy_list, hsum_eval, pow_add]
    have hbad : 8 * (Finset.univ.filter fun r : Fin (ρ.eval n) → Bool =>
        red (a, List.ofFn r) ∉ ParitySAT).card ≤ 2 ^ ρ.eval n :=
      (Nat.mul_le_mul_left 8 (Finset.card_le_card fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; tauto)).trans ha_rep
    exact ph_ma_complete hL_spec (hα_eval m) (hred_le a) hbad
  · intro ha y
    dsimp only [BoundedErrorAt]
    change 2 * 2 ^ ((ρ + R_sc).eval n) ≤
      3 * (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = false).card
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = false)
    simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htot
    have hbad : 8 * (Finset.univ.filter fun r : Fin (ρ.eval n) → Bool =>
        red (a, List.ofFn r) ∈ ParitySAT).card ≤ 2 ^ ρ.eval n :=
      (Nat.mul_le_mul_left 8 (Finset.card_le_card fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; tauto)).trans ha_rep
    have hacc : 4 * (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = true).card ≤ 2 ^ ((ρ + R_sc).eval n) := by
      rw [hsplit_V (List.ofFn y) List.length_ofFn true, hsum_eval, pow_add]
      exact ph_ma_sound (List.ofFn y)
        (fun r => (extRandLen_le one_lt_two _).trans
          (hRsc_eq ▸ Polynomial.eval_mono _ (hred_le a r)))
        hbad
    omega

/-- **Collapse `PH = MA` under `⊕P ⊆ P/poly`** [LundFortnowKarloffNisan1992],
[Toda1991]: combining `PH ⊆ MA` (from Toda's `PH ⊆ BP·⊕P` at error `1 / 8` and
length-uniform `P/poly` prover advice over `𝔽_{2^w}`) with `MA ⊆ Σ₂ ⊆ PH`
(`MA_subset_SigmaP_two`, `SigmaP_subset_PH`). -/
theorem PH_eq_MA_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    PH enc = MA enc :=
  (PH_subset_MA_of_ParityP_subset_PPolyOn hParity).antisymm
    (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2))

end ModPCollapse

/-! ### 5. Exponential Modular Counting Classes (`ModEXP`, `ParityEXP`) and Padding -/

section ModEXPPadding


/-- **Exponential-time modular counting (`Mod_k EXP`)**: the union of `ModTIME k enc (2 ^ n ^ d)`
over `d : ℕ`. -/
@[expose] def ModEXP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ d, ModTIME k enc fun n => 2 ^ n ^ d

/-- **Exponential-time parity (`⊕EXP`)**: the union of `ParityTIME enc (2 ^ n ^ d)` over `d : ℕ`.
-/
@[expose] def ParityEXP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ d, ParityTIME enc fun n => 2 ^ n ^ d

theorem mem_ModEXP_iff {k : ℕ} {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ ModEXP k enc ↔ ∃ d, A ∈ ModTIME k enc fun n => 2 ^ n ^ d :=
  Set.mem_iUnion

theorem mem_ParityEXP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ ParityEXP enc ↔ ∃ d, A ∈ ParityTIME enc fun n => 2 ^ n ^ d :=
  Set.mem_iUnion

/-- Modulo two, `ModEXP 2 = ParityEXP`. -/
theorem ModEXP_two {α : Type} {enc : α ↪ List Bool} : ModEXP 2 enc = ParityEXP enc := by
  ext A
  simp only [mem_ModEXP_iff, mem_ParityEXP_iff, ModTIME_two]

/-- **`ModP k ⊆ ModEXP k`** for every fixed modulus `k`. -/
theorem ModP_subset_ModEXP {k : ℕ} {α : Type} {enc : α ↪ List Bool} :
    ModP k enc ⊆ ModEXP k enc := by
  intro A hA
  obtain ⟨d, hd⟩ := mem_ModP_iff_exists_mem_ModTIME.mp hA
  refine mem_ModEXP_iff.mpr ⟨d + 1, ?_⟩
  obtain ⟨f, hf, hAf⟩ := hd
  refine ⟨f, SharpTIME_mono_of_le_mul_add (C := d ^ d + 1) (fun n => ?_) hf, hAf⟩
  by_cases hnd : n ≤ d
  · have h1 : n ^ d ≤ d ^ d := Nat.pow_le_pow_left hnd d
    exact h1.trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))
  · have hdn : d * n ≤ n ^ (d + 1) := by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp
      · have hn1 : 1 ≤ n := by omega
        calc d * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          _ = n ^ 2 := (sq n).symm
          _ ≤ n ^ (d + 1) := Nat.pow_le_pow_right hn1 (by omega)
    have h1 : n ^ d ≤ 2 ^ n ^ (d + 1) := by
      calc n ^ d ≤ (2 ^ n) ^ d := Nat.pow_le_pow_left Nat.lt_two_pow_self.le d
        _ = 2 ^ (n * d) := (pow_mul 2 n d).symm
        _ = 2 ^ (d * n) := by rw [Nat.mul_comm]
        _ ≤ 2 ^ n ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) hdn
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _))

/-- **`⊕P ⊆ ⊕EXP`**. -/
theorem ParityP_subset_ParityEXP {α : Type} {enc : α ↪ List Bool} :
    ParityP enc ⊆ ParityEXP enc := by
  rw [← ModP_two, ← ModEXP_two]
  exact ModP_subset_ModEXP

private theorem modPadLang_mem_ModP {k d : ℕ} {A : Set (List Bool)}
    (hA : A ∈ ModTIME k encBits fun n => 2 ^ n ^ d) :
    ArthurMerlin.expPadWord d '' A ∈ ModP k encBits := by
  obtain ⟨f, ⟨c₁, c₂, tapes, State, hfin, machine, _, hm⟩, hAf⟩ := hA
  obtain ⟨width, hwidth, hcodes⟩ := machine.exists_branchWidth
  let p_cert : Polynomial ℕ :=
    (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂) * Polynomial.C width
  let V_pad (z : List Bool × List Bool) : Bool :=
    ArthurMerlin.isValidExpPad d z.1 &&
      Turing.MultiTapeCTM.Checker.checkBinary machine width true
        ((ArthurMerlin.expPadDec.decode z.1).1, z.2)
  have hV_pad : ComputableInPolyTime V_pad (encProd encBits encBits) encBool := by
    have hval := ArthurMerlin.computableInPolyTime_isValidExpPad d
    have hdec := ArthurMerlin.expPadDec.computableInPolyTime
    have hchk := Turing.MultiTapeCTM.Checker.computableInPolyTime_checkBinary machine width true
    polytime [V_pad]
  refine ⟨fun w => acceptCount V_pad w (p_cert.eval w.length),
    ⟨p_cert, V_pad, hV_pad, fun _ => rfl⟩, fun w => ?_⟩
  have hacc_pad (x : List Bool) :
      acceptCount V_pad (ArthurMerlin.expPadWord d x)
        (p_cert.eval (ArthurMerlin.expPadWord d x).length) = f x := by
    have hdec : ArthurMerlin.expPadDec.decode (ArthurMerlin.expPadWord d x) =
        (x, 2 ^ x.length ^ d) := ArthurMerlin.expPadDec_expPadWord d x
    have hvis : ArthurMerlin.isValidExpPad d (ArthurMerlin.expPadWord d x) = true :=
      (ArthurMerlin.isValidExpPad_eq_true_iff d _).mpr ⟨x, rfl⟩
    have hpeq : p_cert.eval (ArthurMerlin.expPadWord d x).length =
        (c₁ * (ArthurMerlin.expPadWord d x).length + c₂) * width := by
      simp only [p_cert, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
    have hacc1 : acceptCount V_pad (ArthurMerlin.expPadWord d x)
          (p_cert.eval (ArthurMerlin.expPadWord d x).length) =
        acceptCount (Turing.MultiTapeCTM.Checker.checkBinary machine width true) x
          ((c₁ * (ArthurMerlin.expPadWord d x).length + c₂) * width) := by
      rw [hpeq]
      unfold acceptCount
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      simp only [V_pad, hvis, hdec, Bool.true_and]
    rw [hacc1, Turing.MultiTapeCTM.Checker.acceptCount_checkBinary machine hwidth x (hcodes x)]
    obtain ⟨hhalt, hcount⟩ := hm x
    simp only [encBits_apply] at hhalt hcount
    have hlen : 2 ^ x.length ^ d ≤ (ArthurMerlin.expPadWord d x).length := by
      rw [ArthurMerlin.length_expPadWord]
      omega
    have hclock : c₁ * 2 ^ x.length ^ d + c₂ ≤ c₁ * (ArthurMerlin.expPadWord d x).length + c₂ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hlen) c₂
    have hstable := hhalt.branchCount_eq hclock (fun out => (out == [true]) == true)
    simpa only [Turing.MultiTapeCTM.acceptCount, beq_true] using hstable.trans hcount
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only
    rw [hacc_pad x]
    exact (hAf x).1 hx
  · intro hne
    dsimp only at hne
    have hpos : 0 < acceptCount V_pad w (p_cert.eval w.length) := by
      by_contra h0
      have hzero : acceptCount V_pad w (p_cert.eval w.length) = 0 := by omega
      simp [hzero] at hne
    obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
    have hr' := (Finset.mem_filter.1 hr).2
    simp only [V_pad, Bool.and_eq_true] at hr'
    obtain ⟨x, rfl⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff d w).mp hr'.1
    refine ⟨x, (hAf x).2 ?_, rfl⟩
    rwa [hacc_pad x] at hne

/-- **Exponential padding for `ModP k ⊆ MA`**: for every modulus `k`, if
`ModP k encBits ⊆ MA encBits`, then `ModEXP k encBits ⊆ MAEXP encBits`. -/
theorem ModEXP_subset_MAEXP_of_ModP_subset_MA (k : ℕ)
    (h : ModP k encBits ⊆ MA encBits) :
    ModEXP k encBits ⊆ MAEXP encBits := fun _ hA =>
  let ⟨_, hd⟩ := mem_ModEXP_iff.mp hA
  ArthurMerlin.mem_MAEXP_of_expPadWord_mem_MA (h (modPadLang_mem_ModP hd))

/-- **LFKN collapse for `ModEXP k`** for every modulus `k : ℕ` (prime, prime-power, or composite):
if `ModEXP k encBits ⊆ PPolyOn encBits`, then `ModEXP k encBits ⊆ MAEXP encBits`. -/
theorem ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn {k : ℕ}
    (h : ModEXP k encBits ⊆ PPolyOn encBits) :
    ModEXP k encBits ⊆ MAEXP encBits :=
  ModEXP_subset_MAEXP_of_ModP_subset_MA k
    (ModP_subset_MA_of_ModP_subset_PPolyOn (ModP_subset_ModEXP.trans h))

/-- **LFKN collapse for `⊕EXP`**: if `ParityEXP encBits ⊆ PPolyOn encBits`, then
`ParityEXP encBits ⊆ MAEXP encBits`. -/
theorem ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn
    (h : ParityEXP encBits ⊆ PPolyOn encBits) :
    ParityEXP encBits ⊆ MAEXP encBits := by
  rw [← ModEXP_two] at h ⊢
  exact ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn h

end ModEXPPadding

end Cslib.Complexity
