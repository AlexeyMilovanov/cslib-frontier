/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.List.GetD

/-!
# Algebraic definitions and correctness for arithmetic in `(ℤ / n)[U] / (f)`

Executable coefficient-list arithmetic in `ModRing n fl = (ℤ / n)[U] / (monicOf fl)` and its
power-of-two specialization `Ring p fl = (ℤ / 2 ^ p)[U] / (monicOf fl)` from [OpenAI2026ETH]
(Appendix D.4.1, pp. 57–58), together with algebraic correctness and reduced-output invariants.
Polynomial-time certificates live in
`CslibFrontier/Computability/PolyTime/GaloisRingArithmetic.lean`.

## Main definitions

* `Cslib.GaloisRingArith.monicOf`, `Cslib.GaloisRingArith.ModRing`, `Cslib.GaloisRingArith.Ring`,
  `Cslib.GaloisRingArith.modVal`, `Cslib.GaloisRingArith.val`.
* `Cslib.GaloisRingArith.addSmulMod`, `Cslib.GaloisRingArith.mulXMod`,
  `Cslib.GaloisRingArith.mulMod`, `Cslib.GaloisRingArith.prodMod`.
* `Cslib.GaloisRingArith.add`, `Cslib.GaloisRingArith.mulX`, `Cslib.GaloisRingArith.mul`,
  `Cslib.GaloisRingArith.zero`, `Cslib.GaloisRingArith.one`, `Cslib.GaloisRingArith.pow`,
  `Cslib.GaloisRingArith.neg`, `Cslib.GaloisRingArith.sub`.
* `Cslib.GaloisRingArith.seedStep`, `Cslib.GaloisRingArith.seed`,
  `Cslib.GaloisRingArith.newton`, `Cslib.GaloisRingArith.inv`.

## Main results

* `Cslib.GaloisRingArith.modVal_mulMod`, `Cslib.GaloisRingArith.modVal_prodMod`,
  `Cslib.GaloisRingArith.coeff_modByMonicHom_modVal`, `Cslib.GaloisRingArith.eq_of_modVal_eq`,
  `Cslib.GaloisRingArith.exists_modVal_eq`.
* `Cslib.GaloisRingArith.val_add`, `Cslib.GaloisRingArith.val_mulX`,
  `Cslib.GaloisRingArith.val_mul`, `Cslib.GaloisRingArith.val_one`,
  `Cslib.GaloisRingArith.val_pow`, `Cslib.GaloisRingArith.val_neg`,
  `Cslib.GaloisRingArith.val_sub`, `Cslib.GaloisRingArith.val_seed`,
  `Cslib.GaloisRingArith.val_mul_inv`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.4.1 (p. 57).
-/

public section

namespace Cslib.GaloisRingArith

open Polynomial Finset

private theorem degree_sum_C_mul_X_pow_lt {R : Type*} [Semiring R] (f : ℕ → R) (e : ℕ) :
    (∑ i ∈ range e, C (f i) * X ^ i).degree < (e : WithBot ℕ) :=
  (degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun _ hi =>
      (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hi))

/-- The monic polynomial `U ^ e + ∑ i < e, fl i U ^ i` of degree `e = fl.length`: the coefficient
list `fl` followed by `1`. -/
@[expose] noncomputable def monicOf (fl : List ℕ) : ℤ[X] :=
  ofCoeffList (fl.map ((↑) : ℕ → ℤ) ++ [1])

/-- `monicOf fl` as a sum of monomials. -/
theorem monicOf_eq_sum (fl : List ℕ) :
    monicOf fl = X ^ fl.length + ∑ i ∈ range fl.length, C (fl.getD i 0 : ℤ) * X ^ i := by
  rw [monicOf, ofCoeffList_append_singleton, ofCoeffList_eq_sum, map_one, one_mul, add_comm,
    List.length_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fl[i]? <;> simp

/-- `monicOf fl` is monic, of degree `fl.length`. -/
theorem monic_monicOf (fl : List ℕ) : (monicOf fl).Monic :=
  (monic_ofCoeffList_append_one _).1

/-- `monicOf fl` has degree `fl.length`. -/
theorem natDegree_monicOf (fl : List ℕ) : (monicOf fl).natDegree = fl.length :=
  (monic_ofCoeffList_append_one _).2.trans (List.length_map _)

/-- The reduction of `monicOf fl` modulo `n`. -/
theorem map_monicOf (n : ℕ) (fl : List ℕ) : (monicOf fl).map (Int.castRingHom (ZMod n)) =
    X ^ fl.length + ∑ i ∈ range fl.length, C ((fl.getD i 0 : ℕ) : ZMod n) * X ^ i := by
  simp [monicOf_eq_sum, Polynomial.map_sum]

/-- The ring `(ℤ / n)[U] / (f)` for `f = monicOf fl`. -/
abbrev ModRing (n : ℕ) (fl : List ℕ) : Type :=
  AdjoinRoot ((monicOf fl).map (Int.castRingHom (ZMod n)))

/-- The ring `A_p = (ℤ / 2 ^ p)[U] / (f)` for `f = monicOf fl`. -/
abbrev Ring (p : ℕ) (fl : List ℕ) : Type := ModRing (2 ^ p) fl

/-- The value `∑ i < e, c i U ^ i` of a coefficient list in `(ℤ / n)[U] / (f)`, with
`e = fl.length`. Coordinates past `e` are ignored and missing ones are zero. -/
@[expose] noncomputable def modVal (n : ℕ) (fl c : List ℕ) : ModRing n fl :=
  ∑ i ∈ range fl.length, ((c.getD i 0 : ℕ) : ModRing n fl) * AdjoinRoot.root _ ^ i

/-- The value of a coefficient list in `A_p`. -/
@[expose] noncomputable def val (p : ℕ) (fl c : List ℕ) : Ring p fl := modVal (2 ^ p) fl c

/-- Coordinatewise sum modulo `2 ^ p`. -/
@[expose] def add (p : ℕ) (fl c d : List ℕ) : List ℕ :=
  (List.range fl.length).map fun i => (c.getD i 0 + d.getD i 0) % 2 ^ p

/-- Add `k` times `d` to `c`, coordinatewise modulo `n`. -/
@[expose] def addSmulMod (n : ℕ) (fl c : List ℕ) (k : ℕ) (d : List ℕ) : List ℕ :=
  (List.range fl.length).map fun i => (c.getD i 0 + k * d.getD i 0) % n

/-- Add `k` times `d` to `c`, coordinatewise modulo `2 ^ p`. -/
@[expose] def addSmul (p : ℕ) (fl c : List ℕ) (k : ℕ) (d : List ℕ) : List ℕ :=
  addSmulMod (2 ^ p) fl c k d

/-- Multiplication by `U` modulo `n`: shift the coordinates up and subtract the top coordinate
times the lower coefficients of `f`. -/
@[expose] def mulXMod (n : ℕ) (fl c : List ℕ) : List ℕ :=
  (List.range fl.length).map fun i =>
    ((0 :: c).getD i 0 + (n - c.getD (fl.length - 1) 0 * fl.getD i 0 % n)) % n

/-- Multiplication by `U` modulo `2 ^ p`. -/
@[expose] def mulX (p : ℕ) (fl c : List ℕ) : List ℕ := mulXMod (2 ^ p) fl c

/-- The zero element, with `e` coordinates. -/
@[expose] def zero (fl : List ℕ) : List ℕ := (List.range fl.length).map fun _ => 0

/-- One step of shift-and-add multiplication by `c` modulo `n`: from
`(U ^ i d, ∑ j < i, c j U ^ j d)`, add `c i U ^ i d` to the accumulator and multiply the current
power by `U`. -/
@[expose] def mulStepMod (n : ℕ) (fl c : List ℕ) (s : List ℕ × List ℕ) (i : ℕ) :
    List ℕ × List ℕ :=
  (mulXMod n fl s.1, addSmulMod n fl s.2 (c.getD i 0) s.1)

/-- **Multiplication modulo `n`** by shift-and-add. -/
@[expose] def mulMod (n : ℕ) (fl c d : List ℕ) : List ℕ :=
  ((List.range fl.length).foldl (mulStepMod n fl c) (d, zero fl)).2

/-- **Multiplication** modulo `2 ^ p`. -/
@[expose] def mul (p : ℕ) (fl c d : List ℕ) : List ℕ := mulMod (2 ^ p) fl c d

/-- The unit element `1`, with `e` coordinates. -/
@[expose] def one (fl : List ℕ) : List ℕ :=
  (List.range fl.length).map fun i => if i = 0 then 1 else 0

/-- The product of a list of elements modulo `n`. -/
@[expose] def prodMod (n : ℕ) (fl : List ℕ) (l : List (List ℕ)) : List ℕ :=
  l.foldl (mulMod n fl) (one fl)

/-- **Powers** `c ^ k`, by `k` multiplications; the exponent is read in unary. -/
@[expose] def pow (p : ℕ) (fl c : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc _ => mul p fl acc c) (one fl)

/-- Negation, coordinatewise modulo `2 ^ p`. -/
@[expose] def neg (p : ℕ) (fl c : List ℕ) : List ℕ :=
  (List.range fl.length).map fun i => (2 ^ p - c.getD i 0 % 2 ^ p) % 2 ^ p

/-- Subtraction. -/
@[expose] def sub (p : ℕ) (fl c d : List ℕ) : List ℕ := add p fl c (neg p fl d)

/-- One step of the seed of inversion: from `(x ^ 2 ^ j, x ^ (2 ^ (j + 1) - 2))`, square the power
and multiply it in. -/
@[expose] def seedStep (p : ℕ) (fl : List ℕ) (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (mul p fl s.1 s.1, mul p fl s.2 (mul p fl s.1 s.1))

/-- The seed `x ^ (2 ^ e - 2) = x ^ 2 x ^ 4 ⋯ x ^ (2 ^ (e - 1))` of inversion, by `e - 1`
squarings. In a Galois ring it inverts `x` modulo `2`, since the residue field has `2 ^ e`
elements. -/
@[expose] def seed (p : ℕ) (fl x : List ℕ) : List ℕ :=
  ((List.range (fl.length - 1)).foldl (fun s _ => seedStep p fl s) (x, one fl)).2

/-- One Newton step `y (2 - x y)` towards the inverse of `x`. -/
@[expose] def newton (p : ℕ) (fl x y : List ℕ) : List ℕ :=
  mul p fl y (sub p fl (add p fl (one fl) (one fl)) (mul p fl x y))

/-- **Inversion**: `p` Newton steps from the seed. It is the inverse of `x` whenever the seed
inverts `x` modulo `2` (`val_mul_inv`), in particular for every unit of a Galois ring. -/
@[expose] def inv (p : ℕ) (fl x : List ℕ) : List ℕ :=
  (List.range p).foldl (fun y _ => newton p fl x y) (seed p fl x)

/-! ### Correctness modulo any number -/

section ModCorrectness

variable {n : ℕ} {fl : List ℕ}

theorem natCast_modulus : (n : ModRing n fl) = 0 := by
  rw [← map_natCast (algebraMap (ZMod n) (ModRing n fl)), ZMod.natCast_self, map_zero]

theorem natCast_mod_modulus (x : ℕ) : ((x % n : ℕ) : ModRing n fl) = (x : ModRing n fl) := by
  conv_rhs => rw [← Nat.mod_add_div x n]
  rw [Nat.cast_add, Nat.cast_mul, natCast_modulus, zero_mul, add_zero]

/-- The root satisfies `U ^ e = -∑ i < e, fl i U ^ i`. -/
theorem root_pow_length :
    (AdjoinRoot.root _ : ModRing n fl) ^ fl.length =
      -∑ i ∈ range fl.length, ((fl.getD i 0 : ℕ) : ModRing n fl) * AdjoinRoot.root _ ^ i := by
  have h := AdjoinRoot.eval₂_root ((monicOf fl).map (Int.castRingHom (ZMod n)))
  conv at h =>
    lhs
    arg 3
    rw [map_monicOf]
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_natCast, eval₂_X_pow,
    map_natCast] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp] theorem modVal_zero : modVal n fl (zero fl) = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [zero, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- **Adding a multiple is correct modulo `n`.** -/
theorem modVal_addSmulMod (c : List ℕ) (k : ℕ) (d : List ℕ) :
    modVal n fl (addSmulMod n fl c k d) = modVal n fl c + (k : ModRing n fl) * modVal n fl d := by
  rw [modVal, modVal, modVal, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [addSmulMod, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range, natCast_mod_modulus, Nat.cast_add,
    Nat.cast_mul]
  ring

/-- Shifting coordinates and subtracting the top one times the lower coefficients of `f` is
multiplication by a root of `f`, in any commutative ring. -/
private theorem shift_sub_mul_sum {R : Type*} [CommRing R] (r : R) (cs fs : ℕ → R) (e : ℕ)
    (hroot : r ^ (e + 1) = -∑ i ∈ range (e + 1), fs i * r ^ i) :
    ∑ i ∈ range (e + 1), ((if i = 0 then 0 else cs (i - 1)) - cs e * fs i) * r ^ i =
      r * ∑ i ∈ range (e + 1), cs i * r ^ i := by
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_range_succ' (fun i => (if i = 0 then 0 else cs (i - 1)) * r ^ i)]
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, ite_true, zero_mul, add_zero]
  rw [mul_sum, sum_range_succ (fun i => r * (cs i * r ^ i)),
    show r * (cs e * r ^ e) = cs e * r ^ (e + 1) by ring, hroot, mul_neg, mul_sum,
    ← sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => by ring

/-- **Multiplication by `U` is correct modulo a positive `n`.** -/
theorem modVal_mulXMod (hn : 0 < n) (c : List ℕ) :
    modVal n fl (mulXMod n fl c) = AdjoinRoot.root _ * modVal n fl c := by
  have hcoord (i : ℕ) (hi : i < fl.length) : (((mulXMod n fl c).getD i 0 : ℕ) : ModRing n fl) =
      (if i = 0 then 0 else (c.getD (i - 1) 0 : ModRing n fl)) -
        (c.getD (fl.length - 1) 0 : ModRing n fl) * (fl.getD i 0 : ModRing n fl) := by
    rw [mulXMod, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, natCast_mod_modulus, Nat.cast_add]
    rw [Nat.cast_sub (Nat.mod_lt _ hn).le, natCast_modulus, natCast_mod_modulus, Nat.cast_mul]
    rcases i with _ | i <;> simp [sub_eq_add_neg]
  rcases Nat.eq_zero_or_pos fl.length with he | he
  · simp [modVal, he]
  obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_lt he
  rw [Nat.zero_add] at he'
  have hroot := root_pow_length (n := n) (fl := fl)
  rw [modVal, modVal, sum_congr rfl fun i hi => by rw [hcoord i (mem_range.mp hi)]]
  rw [he', Nat.add_sub_cancel] at *
  exact shift_sub_mul_sum _ (fun i => (c.getD i 0 : ModRing n fl))
    (fun i => (fl.getD i 0 : ModRing n fl)) e hroot

/-- **Multiplication is correct modulo a positive `n`.** -/
theorem modVal_mulMod (hn : 0 < n) (c d : List ℕ) :
    modVal n fl (mulMod n fl c d) = modVal n fl c * modVal n fl d := by
  have hinv (j : ℕ) :
      modVal n fl ((List.range j).foldl (mulStepMod n fl c) (d, zero fl)).1 =
          AdjoinRoot.root _ ^ j * modVal n fl d ∧
        modVal n fl ((List.range j).foldl (mulStepMod n fl c) (d, zero fl)).2 =
          (∑ i ∈ range j, ((c.getD i 0 : ℕ) : ModRing n fl) * AdjoinRoot.root _ ^ i) *
            modVal n fl d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, mulStepMod]
      refine ⟨?_, ?_⟩
      · rw [modVal_mulXMod hn, ih.1, pow_succ]
        ring
      · rw [modVal_addSmulMod, ih.1, ih.2, sum_range_succ]
        ring
  rw [mulMod, (hinv fl.length).2]
  rfl

/-- The single coordinate list `[c]` has value `c` modulo `n`. -/
@[simp] theorem modVal_singleton (c : ℕ) : modVal n fl [c] = (c : ModRing n fl) := by
  rcases Nat.eq_zero_or_pos fl.length with he | he
  · have h1 : (monicOf fl).map (Int.castRingHom (ZMod n)) = 1 := by simp [monicOf_eq_sum, he]
    have h : (1 : ModRing n fl) = 0 := by
      rw [← map_one (AdjoinRoot.mk ((monicOf fl).map (Int.castRingHom (ZMod n)))),
        AdjoinRoot.mk_eq_zero, h1]
    exact (subsingleton_of_zero_eq_one h.symm).elim _ _
  · obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_lt he
    rw [modVal, he', Nat.zero_add, sum_range_succ']
    simp

/-- **The unit is correct.** -/
@[simp] theorem modVal_one : modVal n fl (one fl) = 1 := by
  have h : modVal n fl (one fl) = modVal n fl [1] :=
    sum_congr rfl fun i hi => by
      rw [one, List.getD_eq_getElem _ _ (by simpa using hi),
        List.getElem_map, List.getElem_range]
      rcases i with _ | i <;> simp
  rw [h, modVal_singleton, Nat.cast_one]

/-- **Products are correct modulo a positive `n`.** -/
theorem modVal_prodMod (hn : 0 < n) (l : List (List ℕ)) :
    modVal n fl (prodMod n fl l) = (l.map (modVal n fl)).prod := by
  have h (c : List ℕ) :
      modVal n fl (l.foldl (mulMod n fl) c) = modVal n fl c * (l.map (modVal n fl)).prod := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, modVal_mulMod hn, List.map_cons, List.prod_cons,
        mul_assoc]
  rw [prodMod, h, modVal_one, one_mul]

/-- A coefficient list is the class of the polynomial with those coefficients. -/
theorem modVal_eq_mk (c : List ℕ) : modVal n fl c = AdjoinRoot.mk _
    (∑ i ∈ range fl.length, C ((c.getD i 0 : ℕ) : ZMod n) * X ^ i) := by
  simp only [modVal, map_sum, map_mul, map_pow, AdjoinRoot.mk_X, map_natCast]

/-- The coordinates of the value of a coefficient list, read off by division by the monic
polynomial. -/
theorem coeff_modByMonicHom_modVal (c : List ℕ) (i : ℕ) :
    (AdjoinRoot.modByMonicHom ((monic_monicOf fl).map (Int.castRingHom (ZMod n)))
      (modVal n fl c)).coeff i = if i < fl.length then ((c.getD i 0 : ℕ) : ZMod n) else 0 := by
  rcases subsingleton_or_nontrivial (ZMod n) with _ | _
  · exact Subsingleton.elim _ _
  rw [modVal_eq_mk, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff ((monic_monicOf fl).map _)).mpr]
  · simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_range]
  · rw [(monic_monicOf fl).degree_map, degree_eq_natDegree (monic_monicOf fl).ne_zero,
      natDegree_monicOf]
    exact degree_sum_C_mul_X_pow_lt (fun i => ((c.getD i 0 : ℕ) : ZMod n)) fl.length

/-- **A reduced coefficient list is determined by its value.** -/
theorem eq_of_modVal_eq {c d : List ℕ} (hc : c.length = fl.length) (hd : d.length = fl.length)
    (hcn : ∀ x ∈ c, x < n) (hdn : ∀ x ∈ d, x < n) (h : modVal n fl c = modVal n fl d) :
    c = d := by
  refine List.ext_getElem (hc.trans hd.symm) fun i hic hid => ?_
  have := congrArg (fun y => (AdjoinRoot.modByMonicHom
    ((monic_monicOf fl).map (Int.castRingHom (ZMod n))) y).coeff i) h
  simp only [coeff_modByMonicHom_modVal, hc ▸ hic, ↓reduceIte, List.getD_eq_getElem _ _ hic,
    List.getD_eq_getElem _ _ hid] at this
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
  rwa [Nat.mod_eq_of_lt (hcn _ (List.getElem_mem hic)),
    Nat.mod_eq_of_lt (hdn _ (List.getElem_mem hid))] at this

/-- **Every element is the value of a reduced coefficient list**, for a nonzero modulus. -/
theorem exists_modVal_eq [NeZero n] (y : ModRing n fl) :
    ∃ r : List ℕ, r.length = fl.length ∧ (∀ x ∈ r, x < n) ∧ modVal n fl r = y := by
  have hg : ((monicOf fl).map (Int.castRingHom (ZMod n))).Monic := (monic_monicOf fl).map _
  rcases subsingleton_or_nontrivial (ZMod n) with _ | _
  · have : Subsingleton (ModRing n fl) :=
      (AdjoinRoot.of ((monicOf fl).map (Int.castRingHom (ZMod n)))).codomain_trivial
    exact ⟨zero fl, by simp [zero], by simp [zero, Nat.pos_of_neZero n], Subsingleton.elim _ _⟩
  have he : ((monicOf fl).map (Int.castRingHom (ZMod n))).natDegree = fl.length := by
    rw [(monic_monicOf fl).natDegree_map, natDegree_monicOf]
  set P := AdjoinRoot.modByMonicHom hg y
  refine ⟨(List.range fl.length).map fun i => (P.coeff i).val, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ZMod.val_lt _
  · have hsum := (AdjoinRoot.powerBasis' hg).basis.sum_repr y
    have hrepr : ∀ i, (AdjoinRoot.powerBasis' hg).basis.repr y i = P.coeff i := fun _ => rfl
    rw [PowerBasis.coe_basis] at hsum
    simp only [AdjoinRoot.powerBasis'_gen, hrepr] at hsum
    rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i • AdjoinRoot.root _ ^ i),
      AdjoinRoot.powerBasis'_dim, he] at hsum
    conv_rhs => rw [← hsum]
    rw [modVal]
    refine sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      Algebra.smul_def, ← map_natCast (algebraMap (ZMod n) _), ZMod.natCast_zmod_val]

end ModCorrectness

/-! ### Correctness -/

section Correctness

variable {p : ℕ} {fl : List ℕ}

theorem natCast_two_pow : ((2 ^ p : ℕ) : Ring p fl) = 0 := natCast_modulus

theorem natCast_mod_two_pow (x : ℕ) : ((x % 2 ^ p : ℕ) : Ring p fl) = (x : Ring p fl) :=
  natCast_mod_modulus x

@[simp] theorem val_zero : val p fl (zero fl) = 0 := modVal_zero

/-- The single coordinate list `[c]` has value `c`. -/
@[simp] theorem val_singleton (c : ℕ) : val p fl [c] = (c : Ring p fl) := modVal_singleton c

/-- **Addition is correct.** -/
theorem val_add (c d : List ℕ) : val p fl (add p fl c d) = val p fl c + val p fl d := by
  simp only [val, modVal]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [add, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range, natCast_mod_two_pow, Nat.cast_add, add_mul]

/-- **Adding a multiple is correct.** -/
theorem val_addSmul (c : List ℕ) (k : ℕ) (d : List ℕ) :
    val p fl (addSmul p fl c k d) = val p fl c + (k : Ring p fl) * val p fl d :=
  modVal_addSmulMod c k d

/-- **Multiplication by `U` is correct.** -/
theorem val_mulX (c : List ℕ) : val p fl (mulX p fl c) = AdjoinRoot.root _ * val p fl c :=
  modVal_mulXMod (Nat.two_pow_pos p) c

/-- **Multiplication is correct.** -/
theorem val_mul (c d : List ℕ) : val p fl (mul p fl c d) = val p fl c * val p fl d :=
  modVal_mulMod (Nat.two_pow_pos p) c d

/-- **The unit is correct.** -/
@[simp] theorem val_one : val p fl (one fl) = 1 := modVal_one

/-- **Powers are correct.** -/
theorem val_pow (c : List ℕ) (k : ℕ) : val p fl (pow p fl c k) = val p fl c ^ k := by
  rw [pow]
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      val_mul, ih, pow_succ]

/-- **Negation is correct.** -/
theorem val_neg (c : List ℕ) : val p fl (neg p fl c) = -val p fl c := by
  simp only [val, modVal]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [neg, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range, natCast_mod_two_pow]
  rw [Nat.cast_sub (Nat.mod_lt _ (Nat.two_pow_pos p)).le, natCast_two_pow, natCast_mod_two_pow]
  ring

/-- **Subtraction is correct.** -/
theorem val_sub (c d : List ℕ) : val p fl (sub p fl c d) = val p fl c - val p fl d := by
  rw [sub, val_add, val_neg, sub_eq_add_neg]

/-- **The seed is the power `x ^ (2 ^ e - 2)`.** -/
theorem val_seed (x : List ℕ) : val p fl (seed p fl x) = val p fl x ^ (2 ^ fl.length - 2) := by
  have hinv (j : ℕ) :
      val p fl ((List.range j).foldl (fun s _ => seedStep p fl s) (x, one fl)).1 =
          val p fl x ^ 2 ^ j ∧
        val p fl ((List.range j).foldl (fun s _ => seedStep p fl s) (x, one fl)).2 =
          val p fl x ^ (2 ^ (j + 1) - 2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, seedStep]
      refine ⟨?_, ?_⟩
      · rw [val_mul, ih.1, ← pow_add, ← two_mul, ← pow_succ']
      · rw [val_mul, val_mul, ih.1, ih.2, ← pow_add, ← pow_add]
        congr 1
        have : 2 ≤ 2 ^ (j + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ 2 (j + 1)]
        omega
  rw [seed, (hinv _).2]
  rcases Nat.eq_zero_or_pos fl.length with he | he
  · simp [he]
  · rw [Nat.sub_add_cancel he]

/-- **Newton's step squares the defect**: if `x y = 1 + 2 ^ m w` then
`x (y (2 - x y)) = 1 + 2 ^ (2 m) (-w ^ 2)`. -/
theorem val_mul_newton (x y : List ℕ) {m : ℕ} {w : Ring p fl}
    (h : val p fl x * val p fl y = 1 + 2 ^ m * w) :
    val p fl x * val p fl (newton p fl x y) = 1 + 2 ^ (2 * m) * -w ^ 2 := by
  rw [newton, val_mul, val_sub, val_add, val_mul, val_one]
  have : val p fl x * (val p fl y * (1 + 1 - val p fl x * val p fl y)) =
      (val p fl x * val p fl y) * (2 - val p fl x * val p fl y) := by ring
  rw [this, h, show (2 : Ring p fl) ^ (2 * m) = 2 ^ m * 2 ^ m by rw [two_mul, pow_add]]
  ring

/-- **Inversion is correct** when the seed inverts `x` modulo `2`. -/
theorem val_mul_inv (x : List ℕ) {w : Ring p fl}
    (h : val p fl x * val p fl x ^ (2 ^ fl.length - 2) = 1 + 2 * w) :
    val p fl x * val p fl (inv p fl x) = 1 := by
  have hstep (k : ℕ) : ∃ w' : Ring p fl, val p fl x *
      val p fl ((List.range k).foldl (fun y _ => newton p fl x y) (seed p fl x)) =
        1 + 2 ^ 2 ^ k * w' := by
    induction k with
    | zero => exact ⟨w, by rw [List.range_zero, List.foldl_nil, val_seed, h, pow_zero, pow_one]⟩
    | succ k ih =>
      obtain ⟨w', hw'⟩ := ih
      refine ⟨-w' ^ 2, ?_⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        val_mul_newton _ _ hw', show 2 ^ (k + 1) = 2 * 2 ^ k by ring]
  obtain ⟨w', hw'⟩ := hstep p
  rw [inv, hw']
  have hp : (2 : Ring p fl) ^ 2 ^ p = 0 := by
    have h2p : (2 : Ring p fl) ^ p = 0 := by
      rw [show (2 : Ring p fl) ^ p = ((2 ^ p : ℕ) : Ring p fl) by push_cast; rfl,
        natCast_two_pow]
    exact pow_eq_zero_of_le Nat.lt_two_pow_self.le h2p
  rw [hp, zero_mul, add_zero]

end Correctness

/-! ### Reduced outputs -/

@[simp] theorem length_add (p : ℕ) (fl c d : List ℕ) : (add p fl c d).length = fl.length := by
  simp [add]

@[simp] theorem length_addSmulMod (n : ℕ) (fl c : List ℕ) (k : ℕ) (d : List ℕ) :
    (addSmulMod n fl c k d).length = fl.length := by
  simp [addSmulMod]

@[simp] theorem length_addSmul (p : ℕ) (fl c : List ℕ) (k : ℕ) (d : List ℕ) :
    (addSmul p fl c k d).length = fl.length := by
  simp [addSmul]

@[simp] theorem length_mulXMod (n : ℕ) (fl c : List ℕ) : (mulXMod n fl c).length = fl.length := by
  simp [mulXMod]

@[simp] theorem length_mulX (p : ℕ) (fl c : List ℕ) : (mulX p fl c).length = fl.length := by
  simp [mulX]

@[simp] theorem length_zero (fl : List ℕ) : (zero fl).length = fl.length := by simp [zero]

@[simp] theorem length_one (fl : List ℕ) : (one fl).length = fl.length := by simp [one]

theorem lt_of_mem_add {p : ℕ} {fl c d : List ℕ} {x : ℕ} (hx : x ∈ add p fl c d) : x < 2 ^ p := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (Nat.two_pow_pos p)

theorem lt_of_mem_addSmulMod {n : ℕ} (hn : 0 < n) {fl c : List ℕ} {k : ℕ} {d : List ℕ} {x : ℕ}
    (hx : x ∈ addSmulMod n fl c k d) : x < n := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ hn

theorem lt_of_mem_addSmul {p : ℕ} {fl c : List ℕ} {k : ℕ} {d : List ℕ} {x : ℕ}
    (hx : x ∈ addSmul p fl c k d) : x < 2 ^ p :=
  lt_of_mem_addSmulMod (Nat.two_pow_pos p) hx

theorem lt_of_mem_mulXMod {n : ℕ} (hn : 0 < n) {fl c : List ℕ} {x : ℕ}
    (hx : x ∈ mulXMod n fl c) : x < n := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ hn

theorem lt_of_mem_mulX {p : ℕ} {fl c : List ℕ} {x : ℕ} (hx : x ∈ mulX p fl c) : x < 2 ^ p :=
  lt_of_mem_mulXMod (Nat.two_pow_pos p) hx

@[simp] theorem length_mulMod (n : ℕ) (fl c d : List ℕ) :
    (mulMod n fl c d).length = fl.length := by
  rcases Nat.eq_zero_or_pos fl.length with he | he
  · simp [mulMod, he, zero]
  obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_lt he
  rw [mulMod, Nat.zero_add] at *
  rw [he', List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, mulStepMod,
    length_addSmulMod, he']

theorem length_mul (p : ℕ) (fl c d : List ℕ) : (mul p fl c d).length = fl.length :=
  length_mulMod ..

theorem lt_of_mem_mulMod {n : ℕ} (hn : 0 < n) {fl c d : List ℕ} {x : ℕ}
    (hx : x ∈ mulMod n fl c d) : x < n := by
  rcases Nat.eq_zero_or_pos fl.length with he | he
  · simp [mulMod, he, zero] at hx
  obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_lt he
  rw [Nat.zero_add] at he'
  rw [mulMod, he', List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    mulStepMod] at hx
  exact lt_of_mem_addSmulMod hn hx

theorem lt_of_mem_mul {p : ℕ} {fl c d : List ℕ} {x : ℕ} (hx : x ∈ mul p fl c d) : x < 2 ^ p :=
  lt_of_mem_mulMod (Nat.two_pow_pos p) hx

@[simp] theorem length_prodMod (n : ℕ) (fl : List ℕ) (l : List (List ℕ)) :
    (prodMod n fl l).length = fl.length := by
  rcases l.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
  · simp [prodMod, one]
  · simp [prodMod]

end Cslib.GaloisRingArith
