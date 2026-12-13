/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.BigOperators.Fin

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card

/-!
# Free Lie Structure Constants, Ordered PBW Monomials, and Straightening Action

Characteristic-free Lie structure constants `FreeLieStruct R d` on the free rank-`d` module
`Fin d → R` over any `[CommRing R]` (including characteristic `2` and torsion rings such as
`ZMod 4`), ordered Poincaré–Birkhoff–Witt monomials `PBWMonomial d` with graded and filtered
binomial cardinalities, and Humphreys's computable bounded-degree straightening action
`PBWAction.rhoMon` (Humphreys, *Introduction to Lie Algebras and Representation Theory*, §17.3).

## Main results

* `Cslib.Algebra.PBWAndGrassmannPlucker.FreeLieStruct`: characteristic-free Lie structure constants
  requiring `[e_i, e_i] = 0`, skew-symmetry, and the Jacobi identity.
* `Cslib.Algebra.PBWAndGrassmannPlucker.IsLieBracket` and `lieBracketVec_lie_axioms`: bilinear,
  alternating, skew-symmetric, and Jacobi axioms for `lieBracketVec L`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.FreeLieStruct.ofLinearEquiv` and
  `lieBracketVec_ofLinearEquiv`: extraction of computable structure constants from any finite-rank
  free Mathlib `LieAlgebra R L`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.card_pbwMonomialDeg` and `card_pbwMonomialLe`: exact
  binomial cardinalities `Nat.choose (d + k - 1) k` and `Nat.choose (d + k) k`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.PBWAction.rhoMon`, `PBWAction.rhoMon_support`, and
  `PBWAction.rhoMon_cast_le`: computable bounded-degree ordered-monomial action with degree-cast
  invariance and leading-support control.

## Implementation notes

* All definitions are strictly computable (`0 noncomputable`) and avoid `Real` and `Complex`.
* `PBWMonomial d`, `PBWMonomialDeg d k`, and `PBWMonomialLe d k` are `@[expose]` subtypes of
  weakly increasing `List (Fin d)` so `w.val` reduces definitionally without auxiliary wrappers.
* `PBWAction.straightenStep` factors the recursive straightening branch of `PBWAction.rhoMon` once
  so its defining equation `rhoMon_succ_gt` carries no `let` bindings and no duplicated sum terms.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.PBWAndGrassmannPlucker

open scoped BigOperators

universe u v

/-! ### 1. Characteristic-free Lie structure constants -/

section FreeLie

variable {R : Type u} [CommRing R] {d : ℕ}

/-- Characteristic-free Lie algebra structure constants on the free rank-`d` module `Fin d → R`
over an arbitrary commutative ring `R` (requiring `[e_i, e_i] = 0` so valid in `char 2`). -/
structure FreeLieStruct (R : Type u) [CommRing R] (d : ℕ) where
  /-- Structure constant `structConst i j k` giving the `e_k`-coefficient of `[e_i, e_j]`. -/
  structConst : Fin d → Fin d → Fin d → R
  /-- Alternating law `[e_i, e_i] = 0` (essential in characteristic `2`). -/
  alt : ∀ i k : Fin d, structConst i i k = 0
  /-- Skew-symmetry `[e_i, e_j] + [e_j, e_i] = 0`. -/
  skew : ∀ i j k : Fin d, structConst i j k + structConst j i k = 0
  /-- Jacobi identity `[e_i, [e_j, e_k]] + [e_j, [e_k, e_i]] + [e_k, [e_i, e_j]] = 0`. -/
  jacobi : ∀ i j k r : Fin d,
    (∑ m : Fin d, structConst j k m * structConst i m r) +
      (∑ m : Fin d, structConst k i m * structConst j m r) +
      (∑ m : Fin d, structConst i j m * structConst k m r) = 0

/-- The five characteristic-free Lie bracket axioms (left and right `R`-linearity, alternating
law `[u, u] = 0`, skew-symmetry, and Jacobi identity) for a binary operation on `Fin d → R`. -/
structure IsLieBracket (br : (Fin d → R) → (Fin d → R) → (Fin d → R)) : Prop where
  /-- Left `R`-linearity `[r • u + v, w] = r • [u, w] + [v, w]`. -/
  linear_left : ∀ (r : R) (u v w : Fin d → R),
    br (r • u + v) w = r • br u w + br v w
  /-- Right `R`-linearity `[u, r • v + w] = r • [u, v] + [u, w]`. -/
  linear_right : ∀ (r : R) (u v w : Fin d → R),
    br u (r • v + w) = r • br u v + br u w
  /-- Alternating law `[u, u] = 0` (valid in characteristic `2`). -/
  alt : ∀ u : Fin d → R, br u u = 0
  /-- Skew-symmetry `[v, u] = -[u, v]`. -/
  skew : ∀ u v : Fin d → R, br v u = -br u v
  /-- Jacobi identity `[u, [v, w]] + [v, [w, u]] + [w, [u, v]] = 0`. -/
  jacobi : ∀ u v w : Fin d → R,
    br u (br v w) + br v (br w u) + br w (br u v) = 0

/-- Computable bilinear Lie bracket `[u, v]` on `Fin d → R` induced by `L : FreeLieStruct R d`. -/
@[expose] def lieBracketVec (L : FreeLieStruct R d) (u v : Fin d → R) : Fin d → R :=
  fun k => ∑ i : Fin d, ∑ j : Fin d, u i * v j * L.structConst i j k

/-- Bilinearity, alternating law `[u, u] = 0` (even in `char 2`), skew-symmetry, and Jacobi
identity for `lieBracketVec L` over every commutative ring `R`. -/
theorem lieBracketVec_lie_axioms (L : FreeLieStruct R d) :
    IsLieBracket (lieBracketVec L) where
  linear_left r u v w := by
    funext k
    sum_ring [lieBracketVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_right r u v w := by
    funext k
    sum_ring [lieBracketVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  alt u := by
    funext k
    simp only [lieBracketVec, Pi.zero_apply]
    rw [← Fintype.sum_prod_type' (fun i j => u i * u j * L.structConst i j k)]
    -- Partition `Fin d × Fin d` into diagonal, upper-triangular (`i < j`), and lower-triangular.
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d × Fin d => p.1 = p.2)]
    have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2),
        u p.1 * u p.2 * L.structConst p.1 p.2 k) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, L.alt, mul_zero]
    let sOff := Finset.univ.filter (fun p : Fin d × Fin d => ¬ p.1 = p.2)
    rw [hdiag, zero_add, ← Finset.sum_filter_add_sum_filter_not sOff (fun p => p.1 < p.2)]
    have hbij :
        (∑ p ∈ sOff.filter (fun p => ¬ p.1 < p.2), u p.1 * u p.2 * L.structConst p.1 p.2 k) =
          ∑ p ∈ sOff.filter (fun p => p.1 < p.2), u p.1 * u p.2 * L.structConst p.2 p.1 k := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_
        (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_
        (fun p _ => by rw [mul_comm (u p.1) (u p.2)])
      · intro p hp
        simp only [sOff, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨Ne.symm hp.1, lt_of_le_of_ne (not_lt.mp hp.2) (Ne.symm hp.1)⟩
      · intro p hp
        simp only [sOff, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [sOff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Ne.symm hp.1, not_lt_of_gt hp.2⟩
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by rw [← mul_add, L.skew, mul_zero]
  skew u v := by
    funext k
    simp only [lieBracketVec, Pi.neg_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j) (u i), eq_neg_of_add_eq_zero_right (L.skew i j k), mul_neg]
  jacobi u v w := by
    funext r'
    simp only [Pi.add_apply, Pi.zero_apply]
    have hterm (a b c : Fin d → R) :
        lieBracketVec L a (lieBracketVec L b c) r' =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            a i * b j * c k * (∑ m : Fin d, L.structConst j k m * L.structConst i m r') := by
      have h1 : lieBracketVec L a (lieBracketVec L b c) r' =
          ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ k : Fin d,
            a i * b j * c k * (L.structConst j k m * L.structConst i m r') := by
        sum_ring [lieBracketVec]
      rw [h1]
      sum_ring
    -- Reindex the two cyclic permutations onto the common `(i, j, k)` triple sum.
    have hrot (f : Fin d → Fin d → Fin d → R) :
        (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, f i j k) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := by
      calc (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, f i j k)
          = ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d, f i j k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := Finset.sum_comm
    rw [hterm u v w, hterm v w u, hterm w u v,
      hrot (fun i j k => v j * w k * u i * ∑ m : Fin d, L.structConst k i m * L.structConst j m r'),
      ← hrot (fun k i j =>
        w k * u i * v j * ∑ m : Fin d, L.structConst i j m * L.structConst k m r')]
    have hsum :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            u i * v j * w k * (∑ m : Fin d, L.structConst j k m * L.structConst i m r')) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            v j * w k * u i * (∑ m : Fin d, L.structConst k i m * L.structConst j m r')) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            w k * u i * v j * (∑ m : Fin d, L.structConst i j m * L.structConst k m r')) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, u i * v j * w k *
            ((∑ m : Fin d, L.structConst j k m * L.structConst i m r') +
              (∑ m : Fin d, L.structConst k i m * L.structConst j m r') +
              (∑ m : Fin d, L.structConst i j m * L.structConst k m r')) := by
      sum_ring
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => by rw [L.jacobi, mul_zero]

section LinearEquivBridge

variable {L : Type v} [LieRing L] [LieAlgebra R L]

/-- Expand any `z : L` in the standard basis pulled back along `e : L ≃ₗ[R] (Fin d → R)`. -/
private theorem linearEquiv_basis_expansion (e : L ≃ₗ[R] (Fin d → R)) (z : L) :
    ∑ m : Fin d, e z m • e.symm (fun s => if s = m then 1 else 0) = z := by
  apply e.injective
  rw [map_sum]
  funext s
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
  rw [Fintype.sum_eq_single s (fun m hm => by simp [Ne.symm hm])]
  simp

/-- Extract computable `FreeLieStruct R d` structure constants from any Mathlib `LieAlgebra R L`
equipped with a linear equivalence `e : L ≃ₗ[R] (Fin d → R)`. -/
@[expose] def FreeLieStruct.ofLinearEquiv (e : L ≃ₗ[R] (Fin d → R)) : FreeLieStruct R d where
  structConst i j k :=
    e ⁅e.symm (fun r => if r = i then 1 else 0), e.symm (fun r => if r = j then 1 else 0)⁆ k
  alt i k := by simp
  skew i j k := by
    rw [← Pi.add_apply, ← map_add, ← lie_skew, neg_add_cancel, map_zero, Pi.zero_apply]
  jacobi i j k r := by
    let b : Fin d → L := fun t => e.symm (fun s => if s = t then 1 else 0)
    have hterm (a c t : Fin d) :
        (∑ m : Fin d, (e ⁅b c, b t⁆ m) * (e ⁅b a, b m⁆ r)) = e ⁅b a, ⁅b c, b t⁆⁆ r := by
      calc (∑ m : Fin d, (e ⁅b c, b t⁆ m) * (e ⁅b a, b m⁆ r))
          = (∑ m : Fin d, e ⁅b a, e ⁅b c, b t⁆ m • b m⁆ r) :=
            Finset.sum_congr rfl fun m _ => by simp [lie_smul]
        _ = e ⁅b a, ∑ m : Fin d, e ⁅b c, b t⁆ m • b m⁆ r := by
            rw [lie_sum, map_sum, Finset.sum_apply]
        _ = e ⁅b a, ⁅b c, b t⁆⁆ r := by rw [linearEquiv_basis_expansion e]
    change (∑ m : Fin d, e ⁅b j, b k⁆ m * e ⁅b i, b m⁆ r) +
        (∑ m : Fin d, e ⁅b k, b i⁆ m * e ⁅b j, b m⁆ r) +
        (∑ m : Fin d, e ⁅b i, b j⁆ m * e ⁅b k, b m⁆ r) = 0
    rw [hterm i j k, hterm j k i, hterm k i j, ← Pi.add_apply, ← Pi.add_apply, ← map_add, ← map_add,
      lie_jacobi, map_zero, Pi.zero_apply]

/-- `FreeLieStruct.ofLinearEquiv e` reproduces the Lie bracket of `L` under `e`. -/
theorem lieBracketVec_ofLinearEquiv (e : L ≃ₗ[R] (Fin d → R)) (x y : L) :
    lieBracketVec (FreeLieStruct.ofLinearEquiv e) (e x) (e y) = e ⁅x, y⁆ := by
  funext k
  conv_rhs => rw [← linearEquiv_basis_expansion e x, ← linearEquiv_basis_expansion e y]
  rw [sum_lie, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_lie, lie_smul, map_smul, Pi.smul_apply, smul_eq_mul, FreeLieStruct.ofLinearEquiv,
    mul_assoc]
  exact mul_left_comm (e x i) (e y j) _

end LinearEquivBridge

end FreeLie

/-! ### 2. Ordered PBW monomials and binomial cardinalities -/

section Monomials

/-- Weakly increasing words in `Fin d`, indexing the canonical Poincaré–Birkhoff–Witt basis. -/
@[expose] def PBWMonomial (d : ℕ) : Type :=
  {w : List (Fin d) // w.Pairwise (· ≤ ·)}

/-- Computable `DecidableEq` on `PBWMonomial d`. -/
instance instDecidableEqPBWMonomial (d : ℕ) : DecidableEq (PBWMonomial d) :=
  fun u v => decidable_of_iff (u.val = v.val) Subtype.ext_iff.symm

/-- Homogeneous degree-`k` PBW monomials (weakly increasing words of length `k`). -/
@[expose] def PBWMonomialDeg (d k : ℕ) : Type :=
  {w : PBWMonomial d // w.val.length = k}

/-- Filtered degree-`≤ k` PBW monomials (weakly increasing words of length at most `k`). -/
@[expose] def PBWMonomialLe (d k : ℕ) : Type :=
  {w : PBWMonomial d // w.val.length ≤ k}

/-- Singleton degree-`1` PBW monomial `[i]`. -/
@[expose] def pbwSingleMon {d : ℕ} (i : Fin d) : PBWMonomial d :=
  ⟨[i], List.pairwise_singleton _ i⟩

private def pbwMonomialDegEquivFun (d k : ℕ) :
    PBWMonomialDeg d k ≃ {v : Fin k → Fin d // Monotone v} where
  toFun w :=
    ⟨fun i => w.val.val.get (i.cast w.property.symm), fun i j hij => by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp w.val.property i.val j.val
          (w.property.symm ▸ i.isLt) (w.property.symm ▸ j.isLt) hlt⟩
  invFun v :=
    ⟨⟨List.ofFn v.val, List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_ofFn]
      exact v.property (Nat.le_of_lt hij)⟩, List.length_ofFn⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change List.ofFn (fun i : Fin k => w.val.val.get (i.cast w.property.symm)) = w.val.val
    refine List.ext_get (by simp [w.property]) fun n h1 h2 => ?_
    simp [List.getElem_ofFn]
  right_inv v := by
    apply Subtype.ext
    funext i
    change (List.ofFn v.val).get (i.cast _) = v.val i
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg v.val (Fin.ext rfl)

private instance instDecidableMonotoneFin (d k : ℕ) :
    DecidablePred (fun v : Fin k → Fin d => Monotone v) :=
  fun v => decidable_of_iff (∀ i j : Fin k, i ≤ j → v i ≤ v j) Iff.rfl

/-- Computable `Fintype` structure on `PBWMonomialDeg d k`. -/
@[no_expose] instance instFintypePBWMonomialDeg (d k : ℕ) : Fintype (PBWMonomialDeg d k) :=
  Fintype.ofEquiv {v : Fin k → Fin d // Monotone v} (pbwMonomialDegEquivFun d k).symm

private def pbwMonomialLeEquivSigma (d k : ℕ) :
    PBWMonomialLe d k ≃ Σ j : Fin (k + 1), PBWMonomialDeg d j.val where
  toFun w := ⟨⟨w.val.val.length, Nat.lt_succ_of_le w.property⟩, ⟨w.val, rfl⟩⟩
  invFun p := ⟨p.snd.val, by
    have h1 := p.fst.isLt
    have h2 := p.snd.property
    omega⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨w, hw⟩⟩
    dsimp only at hw
    subst hw
    rfl

/-- Computable `Fintype` structure on `PBWMonomialLe d k`. -/
@[no_expose] instance instFintypePBWMonomialLe (d k : ℕ) : Fintype (PBWMonomialLe d k) :=
  Fintype.ofEquiv (Σ j : Fin (k + 1), PBWMonomialDeg d j.val) (pbwMonomialLeEquivSigma d k).symm

private def pbwMonomialDegEquivSym (d k : ℕ) : PBWMonomialDeg d k ≃ Sym (Fin d) k where
  toFun w := ⟨Multiset.ofList w.val.val, by simpa using w.property⟩
  invFun s :=
    ⟨⟨s.val.sort (· ≤ ·), Multiset.pairwise_sort s.val (· ≤ ·)⟩,
      (Multiset.length_sort (· ≤ ·)).trans s.property⟩
  left_inv w :=
    Subtype.ext (Subtype.ext
      ((List.mergeSort_perm w.val.val (· ≤ ·)).eq_of_pairwise'
        (Multiset.pairwise_sort (Multiset.ofList w.val.val) (· ≤ ·))
        w.val.property))
  right_inv s := Subtype.ext (Multiset.sort_eq s.val (· ≤ ·))

/-- Graded binomial cardinality `|PBWMonomialDeg d k| = Nat.choose (d + k - 1) k` for all `d, k`. -/
theorem card_pbwMonomialDeg (d k : ℕ) :
    Fintype.card (PBWMonomialDeg d k) = Nat.choose (d + k - 1) k := by
  classical
  rw [Fintype.card_congr (pbwMonomialDegEquivSym d k), Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Filtered binomial cardinality `|PBWMonomialLe d k| = Nat.choose (d + k) k` for all `d, k`. -/
theorem card_pbwMonomialLe (d k : ℕ) :
    Fintype.card (PBWMonomialLe d k) = Nat.choose (d + k) k := by
  classical
  rw [Fintype.card_congr (pbwMonomialLeEquivSigma d k), Fintype.card_sigma]
  calc ∑ j : Fin (k + 1), Fintype.card (PBWMonomialDeg d j.val)
      = ∑ j : Fin (k + 1), Nat.multichoose d j.val :=
        Finset.sum_congr rfl fun j _ => by
          rw [Fintype.card_congr (pbwMonomialDegEquivSym d j.val),
            Sym.card_sym_eq_multichoose, Fintype.card_fin]
    _ = ∑ i ∈ Finset.range (k + 1), Nat.multichoose d i :=
        Fin.sum_univ_eq_sum_range (Nat.multichoose d) (k + 1)
    _ = (k + d).choose d := Nat.sum_range_multichoose k d
    _ = (d + k).choose k := by
        rw [add_comm k d, Nat.choose_symm_of_eq_add (add_comm d k)]

end Monomials

/-! ### 3. Humphreys's computable bounded-degree straightening action -/

namespace PBWAction

variable {R : Type u} [CommRing R] {d : ℕ}

/-- Evaluate a bounded-degree coefficient vector `f : PBWMonomialLe d N → R` on any
`w : PBWMonomial d`, returning `0` above degree `N`. -/
@[expose] def coeffOfLe {N : ℕ} (f : PBWMonomialLe d N → R) (w : PBWMonomial d) : R :=
  if h : w.val.length ≤ N then f ⟨w, h⟩ else 0

/-- Kronecker indicator vector of a PBW monomial `w` inside `PBWMonomialLe d N → R`. -/
@[expose] def basisVec (N : ℕ) (w : PBWMonomial d) : PBWMonomialLe d N → R :=
  fun u => if u.val = w then 1 else 0

/-- Reindex a degree-`≤ M` coefficient table to degree `≤ N`, zero-padding degrees above `M`. -/
@[expose] def castLe {M N : ℕ} (f : PBWMonomialLe d M → R) :
    PBWMonomialLe d N → R :=
  fun u => if hu : u.val.val.length ≤ M then f ⟨u.val, hu⟩ else 0

/-- A sum over `PBWMonomialLe d N` collapses to a single term when all other monomials vanish. -/
theorem sum_eq_single {α : Type v} [AddCommMonoid α] {N : ℕ}
    (a : PBWMonomialLe d N) (f : PBWMonomialLe d N → α)
    (h : ∀ b : PBWMonomialLe d N, b.val ≠ a.val → f b = 0) :
    ∑ b : PBWMonomialLe d N, f b = f a :=
  Fintype.sum_eq_single a fun b hb => h b fun heq => hb (Subtype.ext heq)

/-- Reindex a sum over `PBWMonomialLe d M` to `PBWMonomialLe d N` (`M ≤ N`) when the larger sum
vanishes outside degree `≤ M`. -/
theorem sum_le_congr {α : Type v} [AddCommMonoid α] {M N : ℕ} (hMN : M ≤ N)
    (f : PBWMonomialLe d M → α) (g : PBWMonomialLe d N → α)
    (hagree : ∀ w : PBWMonomialLe d M, f w = g ⟨w.val, le_trans w.property hMN⟩)
    (hzero : ∀ w : PBWMonomialLe d N, ¬ w.val.val.length ≤ M → g w = 0) :
    (∑ w : PBWMonomialLe d M, f w) = ∑ w : PBWMonomialLe d N, g w := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
    fun w : PBWMonomialLe d N => w.val.val.length ≤ M))]
  · refine Finset.sum_bij (fun w _ => ⟨w.val, le_trans w.property hMN⟩) ?_ ?_ ?_ ?_
    · intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property⟩
    · intro w₁ _ w₂ _ heq
      have hval : w₁.val = w₂.val := congrArg (fun u : PBWMonomialLe d N => u.val) heq
      exact Subtype.ext hval
    · intro w hw
      have hwl : w.val.val.length ≤ M := (Finset.mem_filter.mp hw).right
      exact ⟨⟨w.val, hwl⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro w _
      exact hagree w
  · intro w _ hnw
    exact hzero w fun h => hnw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem allLe_cons_of_le {x y : Fin d} {v : List (Fin d)}
    (hxy : x ≤ y) (hyv : (y :: v).Pairwise (· ≤ ·)) :
    ∀ a ∈ y :: v, x ≤ a := fun _ ha =>
  (List.mem_cons.mp ha).elim (fun h => h ▸ hxy)
    (fun hav => le_trans hxy ((List.pairwise_cons.mp hyv).left _ hav))

/-- One straightening step expressing `x · (y · u)` (`x > y`) in terms of a lower-degree action
`act : Fin d → PBWMonomialLe d k → PBWMonomialLe d (k + 1) → R`. -/
@[expose] def straightenStep (L : FreeLieStruct R d) (k : ℕ)
    (act : Fin d → PBWMonomialLe d k → PBWMonomialLe d (k + 1) → R)
    (x y : Fin d) (u : PBWMonomialLe d k) (z : PBWMonomialLe d (k + 2)) : R :=
  (∑ w : PBWMonomialLe d (k + 1),
    if hw : w.val.val.length ≤ k then
      act x u w * castLe (act y ⟨w.val, hw⟩) z
    else if hhead : ∀ a ∈ w.val.val, y ≤ a then
      act x u w *
        basisVec (k + 2) ⟨y :: w.val.val, List.pairwise_cons.mpr ⟨hhead, w.val.property⟩⟩ z
    else 0) +
  ∑ m : Fin d, L.structConst x y m * castLe (act m u) z

/-- Humphreys's computable bounded-degree left generator action on `PBWMonomialLe d k`. -/
def rhoMon (L : FreeLieStruct R d) :
    (k : ℕ) → Fin d → PBWMonomialLe d k → (PBWMonomialLe d (k + 1) → R)
  | 0, x, _ => basisVec 1 (pbwSingleMon x)
  | k + 1, x, u =>
    match hval : u.val.val with
    | [] => basisVec (k + 2) (pbwSingleMon x)
    | y :: v =>
      have hul : (y :: v).Pairwise (· ≤ ·) := hval ▸ u.val.property
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hu_len : (y :: v).length ≤ k + 1 := hval ▸ u.property
      have hv_len : v.length ≤ k := Nat.le_of_succ_le_succ hu_len
      if hxy : x ≤ y then
        basisVec (k + 2)
          (⟨x :: y :: v, List.pairwise_cons.mpr ⟨allLe_cons_of_le hxy hul, hul⟩⟩ : PBWMonomial d)
      else
        straightenStep L k (rhoMon L k) x y ⟨⟨v, hv_pair⟩, hv_len⟩

/-- `castLe` evaluated at `⟨z, hz⟩` agrees with `coeffOfLe`. -/
theorem castLe_apply_mk {M N : ℕ} (f : PBWMonomialLe d M → R)
    (z : PBWMonomial d) (hz : z.val.length ≤ N) :
    castLe f ⟨z, hz⟩ = coeffOfLe f z :=
  rfl

/-- Evaluating `coeffOfLe` on a Kronecker indicator `basisVec N w` (with `|w| ≤ N`). -/
theorem coeffOfLe_basisVec (N : ℕ) (w : PBWMonomial d) (hw : w.val.length ≤ N)
    (z : PBWMonomial d) :
    coeffOfLe (basisVec (R := R) N w) z = if z = w then 1 else 0 := by
  dsimp only [coeffOfLe, basisVec]
  by_cases hzw : z = w
  · subst hzw
    simp only [hw, ↓reduceDIte, ↓reduceIte]
  · by_cases hz : z.val.length ≤ N
    · simp only [hz, ↓reduceDIte, hzw, ↓reduceIte]
    · simp only [hz, ↓reduceDIte, hzw, ↓reduceIte]

/-- Action of `rhoMon` on the empty word at degree `0`. -/
theorem rhoMon_zero (L : FreeLieStruct R d) (x : Fin d) (u : PBWMonomialLe d 0) :
    rhoMon L 0 x u = basisVec 1 (pbwSingleMon x) := by
  rfl

/-- Action of `rhoMon` when `x :: y :: v` is already ordered simply prepends `x` to `y :: v`. -/
theorem rhoMon_succ_le (L : FreeLieStruct R d) (k : ℕ) (x y : Fin d) (v : List (Fin d))
    (hulen : (y :: v).length ≤ k + 1) (hxyv : (x :: y :: v).Pairwise (· ≤ ·)) :
    rhoMon L (k + 1) x ⟨⟨y :: v, (List.pairwise_cons.mp hxyv).right⟩, hulen⟩ =
      basisVec (k + 2) ⟨x :: y :: v, hxyv⟩ := by
  have hxy : x ≤ y := (List.pairwise_cons.mp hxyv).left y List.mem_cons_self
  dsimp only [rhoMon]
  simp only [hxy, ↓reduceDIte]

/-- Action of `rhoMon` when `¬ x ≤ y` expands via `straightenStep`. -/
theorem rhoMon_succ_gt (L : FreeLieStruct R d) (k : ℕ) (x y : Fin d) (v : List (Fin d))
    (hul : (y :: v).Pairwise (· ≤ ·)) (hulen : (y :: v).length ≤ k + 1) (hxy : ¬ x ≤ y)
    (z : PBWMonomialLe d (k + 2)) :
    rhoMon L (k + 1) x ⟨⟨y :: v, hul⟩, hulen⟩ z =
      straightenStep L k (rhoMon L k) x y
        ⟨⟨v, (List.pairwise_cons.mp hul).right⟩, Nat.le_of_succ_le_succ hulen⟩ z := by
  dsimp only [rhoMon]
  simp only [hxy, ↓reduceDIte]

private theorem eq_of_basisVec_ne_zero {N : ℕ} {w : PBWMonomial d} {z : PBWMonomialLe d N}
    (h : basisVec (R := R) N w z ≠ 0) : z.val = w := by
  by_contra hne
  exact h (by simp only [basisVec, hne, ↓reduceIte])

private theorem exists_of_castLe_ne_zero {M N : ℕ} {f : PBWMonomialLe d M → R}
    {z : PBWMonomialLe d N} (h : castLe f z ≠ 0) :
    ∃ hz : z.val.val.length ≤ M, f ⟨z.val, hz⟩ ≠ 0 := by
  dsimp only [castLe] at h
  split_ifs at h with hz
  · exact ⟨hz, h⟩
  · exact absurd rfl h

/-- Degree bound and leading-term support of `rhoMon L k x u`: every nonzero term `z` satisfies
`|z| ≤ |u| + 1`, and any top-degree term (`|z| = |u| + 1`) uses only letters from `{x} ∪ u`. -/
theorem rhoMon_support (L : FreeLieStruct R d) :
    ∀ (k : ℕ) (x : Fin d) (u : PBWMonomialLe d k) (z : PBWMonomialLe d (k + 1)),
      rhoMon L k x u z ≠ 0 →
        z.val.val.length ≤ u.val.val.length + 1 ∧
          (z.val.val.length = u.val.val.length + 1 →
            ∀ a ∈ z.val.val, a = x ∨ a ∈ u.val.val) := by
  intro k
  induction k with
  | zero =>
    intro x u z hz
    rw [eq_of_basisVec_ne_zero hz]
    refine ⟨?_, fun _ _ ha => Or.inl (List.mem_singleton.mp ha)⟩
    simp only [pbwSingleMon, List.length_singleton]
    omega
  | succ k ih =>
    intro x u z hz
    rcases u with ⟨⟨ul, hul⟩, hulen⟩
    cases ul with
    | nil =>
      rw [eq_of_basisVec_ne_zero hz]
      exact ⟨Nat.le_add_left 1 _, fun _ _ ha => Or.inl (List.mem_singleton.mp ha)⟩
    | cons y v =>
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hv_len : v.length ≤ k := Nat.le_of_succ_le_succ hulen
      let u1 : PBWMonomialLe d k := ⟨⟨v, hv_pair⟩, hv_len⟩
      by_cases hxy : x ≤ y
      · -- Ordered case `x ≤ y`: `rhoMon` is a single basis vector `x :: y :: v`.
        have hxyv : (x :: y :: v).Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨allLe_cons_of_le hxy hul, hul⟩
        rw [rhoMon_succ_le L k x y v hulen hxyv] at hz
        rw [eq_of_basisVec_ne_zero hz]
        exact ⟨le_rfl, fun _ _ ha => (List.mem_cons.mp ha).imp_right id⟩
      · -- Straightening case `y < x`: extract a nonzero summand from `straightenStep`.
        rw [rhoMon_succ_gt L k x y v hul hulen hxy z] at hz
        have hne :
            (∃ w : PBWMonomialLe d (k + 1),
              (if hw : w.val.val.length ≤ k then
                rhoMon L k x u1 w *
                  castLe (rhoMon L k y ⟨w.val, hw⟩) z
              else if hhead : ∀ a ∈ w.val.val, y ≤ a then
                rhoMon L k x u1 w *
                  basisVec (k + 2)
                    ⟨y :: w.val.val, List.pairwise_cons.mpr ⟨hhead, w.val.property⟩⟩ z
              else 0) ≠ 0) ∨
            (∃ m : Fin d,
              L.structConst x y m *
                castLe (rhoMon L k m u1) z ≠ 0) := by
          by_contra hnone
          push Not at hnone
          exact hz (by
            dsimp only [straightenStep]
            rw [Finset.sum_eq_zero fun w _ => hnone.1 w,
              Finset.sum_eq_zero fun m _ => hnone.2 m, add_zero])
        rcases hne with ⟨w, hwne⟩ | ⟨m, hmne⟩
        · split_ifs at hwne with hw hhead
          · obtain ⟨hzle, hrz⟩ := exists_of_castLe_ne_zero (right_ne_zero_of_mul hwne)
            obtain ⟨hw_len, hw_mem⟩ := ih x u1 w (left_ne_zero_of_mul hwne)
            obtain ⟨hz_len, hz_mem⟩ := ih y ⟨w.val, hw⟩ ⟨z.val, hzle⟩ hrz
            dsimp only [u1] at hw_len hw_mem hz_len hz_mem ⊢
            refine ⟨?_, fun hzeq a ha => ?_⟩
            · rw [List.length_cons]
              omega
            rw [List.length_cons] at hzeq
            rcases hz_mem (by omega) a ha with rfl | haw
            · exact Or.inr List.mem_cons_self
            · exact (hw_mem (by omega) a haw).imp_right (List.mem_cons_of_mem y)
          · obtain ⟨hw_len, hw_mem⟩ := ih x u1 w (left_ne_zero_of_mul hwne)
            dsimp only [u1] at hw_len hw_mem ⊢
            rw [eq_of_basisVec_ne_zero (right_ne_zero_of_mul hwne)]
            dsimp only
            refine ⟨?_, fun hlen a ha => ?_⟩
            · simp only [List.length_cons]
              omega
            rw [List.length_cons, List.length_cons] at hlen
            rcases List.mem_cons.mp ha with rfl | haw
            · exact Or.inr List.mem_cons_self
            · exact (hw_mem (by omega) a haw).imp_right (List.mem_cons_of_mem y)
          · exact absurd rfl hwne
        · obtain ⟨hzle, hrm⟩ := exists_of_castLe_ne_zero (right_ne_zero_of_mul hmne)
          obtain ⟨hz_len, _⟩ := ih m u1 ⟨z.val, hzle⟩ hrm
          dsimp only [u1] at hz_len ⊢
          refine ⟨?_, fun hzeq => ?_⟩
          · rw [List.length_cons]
            omega
          · rw [List.length_cons] at hzeq
            omega

/-- Any top-degree monomial in the support of `rhoMon L k x v` has all letters `≥ y` when `y ≤ x`
and every letter of `v` is `≥ y`. -/
theorem rhoMon_support_all_le (L : FreeLieStruct R d) {k : ℕ} {x y : Fin d} {v : List (Fin d)}
    (hxy : y ≤ x) (hyv : ∀ a ∈ v, y ≤ a) (hv_pair : v.Pairwise (· ≤ ·)) (hv_len : v.length ≤ k)
    (u : PBWMonomialLe d (k + 1)) (hu_ne : rhoMon L k x ⟨⟨v, hv_pair⟩, hv_len⟩ u ≠ 0)
    (hu_gt : v.length < u.val.val.length) :
    ∀ a ∈ u.val.val, y ≤ a := by
  obtain ⟨hu_len, hu_mem⟩ := rhoMon_support L k x ⟨⟨v, hv_pair⟩, hv_len⟩ u hu_ne
  dsimp only at hu_len hu_mem
  intro a ha
  exact (hu_mem (by omega) a ha).elim (fun h => h ▸ hxy) (hyv a)

private theorem rhoMon_cast (L : FreeLieStruct R d) :
    ∀ (k : ℕ) (x : Fin d) (u : PBWMonomialLe d k) (z : PBWMonomial d),
      coeffOfLe (rhoMon L k x u) z =
        coeffOfLe (rhoMon L (k + 1) x ⟨u.val, Nat.le_succ_of_le u.property⟩) z := by
  intro k
  induction k with
  | zero =>
    intro x ⟨⟨ul, hul⟩, hulen⟩ z
    have hnil : ul = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hulen)
    subst hnil
    exact (coeffOfLe_basisVec 1 (pbwSingleMon x) le_rfl z).trans
      (coeffOfLe_basisVec 2 (pbwSingleMon x) (Nat.le_succ 1) z).symm
  | succ k ih =>
    intro x ⟨⟨ul, hul⟩, hulen⟩ z
    cases ul with
    | nil =>
      have h1 : (pbwSingleMon x).val.length ≤ k + 2 := Nat.le_add_left 1 (k + 1)
      exact (coeffOfLe_basisVec (k + 2) _ h1 z).trans
        (coeffOfLe_basisVec (k + 3) _ (Nat.le_succ_of_le h1) z).symm
    | cons y v =>
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hul).left
      have hv_len : v.length ≤ k := Nat.le_of_succ_le_succ hulen
      let u1 : PBWMonomialLe d k := ⟨⟨v, hv_pair⟩, hv_len⟩
      let u2 : PBWMonomialLe d (k + 1) := ⟨⟨v, hv_pair⟩, Nat.le_succ_of_le hv_len⟩
      by_cases hxy : x ≤ y
      · -- Ordered case `x ≤ y`: both sides are the same single basis vector `x :: y :: v`.
        have hxyv : (x :: y :: v).Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨allLe_cons_of_le hxy hul, hul⟩
        have hlen2 : (⟨x :: y :: v, hxyv⟩ : PBWMonomial d).val.length ≤ k + 2 :=
          Nat.succ_le_succ hulen
        rw [rhoMon_succ_le L k x y v hulen hxyv,
          rhoMon_succ_le L (k + 1) x y v (Nat.le_succ_of_le hulen) hxyv,
          coeffOfLe_basisVec (k + 2) _ hlen2,
          coeffOfLe_basisVec (k + 3) _ (Nat.le_succ_of_le hlen2)]
      · -- Straightening case `y < x`: compare degree-`≤ k + 2` and degree-`> k + 2` targets `z`.
        have hxy_lt : y < x := lt_of_not_ge hxy
        by_cases hz_le : z.val.length ≤ k + 2
        · have hz_le3 : z.val.length ≤ k + 3 := Nat.le_succ_of_le hz_le
          simp only [coeffOfLe, hz_le, hz_le3, ↓reduceDIte]
          rw [rhoMon_succ_gt L k x y v hul hulen hxy ⟨z, hz_le⟩,
            rhoMon_succ_gt L (k + 1) x y v hul (Nat.le_succ_of_le hulen) hxy ⟨z, hz_le3⟩]
          dsimp only [straightenStep]
          refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => congrArg
            (L.structConst x y m * ·) (by
              rw [castLe_apply_mk, castLe_apply_mk]
              exact ih m u1 z))
          -- Reindex the `PBWMonomialLe d (k + 1)` sum to `PBWMonomialLe d (k + 2)`.
          refine sum_le_congr (Nat.le_succ (k + 1)) _ _ (fun w => ?_) (fun w hw => ?_)
          · have hw1 : w.val.val.length ≤ k + 1 := w.property
            have ht : rhoMon L k x u1 w =
                rhoMon L (k + 1) x u2 ⟨w.val, Nat.le_succ_of_le hw1⟩ := by
              have h := ih x u1 w.val
              simp only [coeffOfLe, hw1, Nat.le_succ_of_le hw1, ↓reduceDIte] at h
              exact h
            simp only [u1, u2] at ht
            simp only [hw1, ↓reduceDIte, ← ht]
            by_cases hwk : w.val.val.length ≤ k
            · simp only [hwk, ↓reduceDIte]
              refine congrArg (rhoMon L k x u1 w * ·) ?_
              rw [castLe_apply_mk, castLe_apply_mk]
              exact ih y ⟨w.val, hwk⟩ z
            · simp only [hwk, ↓reduceDIte]
              by_cases htw0 : rhoMon L k x u1 w = 0
              · dsimp only [u1] at htw0
                split_ifs <;> simp only [htw0, zero_mul]
              · have hhead :=
                  rhoMon_support_all_le L (le_of_lt hxy_lt) hy_le hv_pair hv_len w htw0 (by omega)
                rw [dite_eq_left_of_eq_true (eq_true hhead)]
                refine congrArg (rhoMon L k x u1 w * ·) ?_
                simp only [castLe_apply_mk, coeffOfLe, hz_le, ↓reduceDIte]
                rcases w with ⟨⟨wl, hwl⟩, hwlen⟩
                cases wl with
                | nil => exact absurd (Nat.zero_le k) hwk
                | cons a tl =>
                  exact congrFun (rhoMon_succ_le L k y a tl hwlen
                    (List.pairwise_cons.mpr ⟨hhead, hwl⟩)).symm ⟨z, hz_le⟩
          · simp only [hw, ↓reduceDIte]
            have hts : rhoMon L (k + 1) x u2 w = 0 := by
              by_contra hne
              have hlen := (rhoMon_support L (k + 1) x u2 w hne).left
              dsimp only [u2] at hlen
              omega
            dsimp only [u2] at hts
            split_ifs
            · simp only [hts, zero_mul]
            · rfl
        · simp only [coeffOfLe, hz_le, ↓reduceDIte]
          split_ifs with hz3
          · symm
            by_contra hne
            have hlen := (rhoMon_support L (k + 2) x
              ⟨⟨y :: v, hul⟩, Nat.le_succ_of_le hulen⟩ ⟨z, hz3⟩ hne).left
            simp only [List.length_cons] at hlen
            omega
          · rfl

/-- Degree-bound invariance of `rhoMon`: raising the ambient degree bound from `M` to `N ≥ M`
leaves every monomial coefficient unchanged. -/
theorem rhoMon_cast_le (L : FreeLieStruct R d) {M N : ℕ} (hMN : M ≤ N) (x : Fin d)
    (u : PBWMonomialLe d M) (z : PBWMonomial d) :
    coeffOfLe (rhoMon L M x u) z =
      coeffOfLe (rhoMon L N x ⟨u.val, le_trans u.property hMN⟩) z := by
  induction hMN with
  | refl => rfl
  | @step m h ih =>
    rw [ih, rhoMon_cast L m x ⟨u.val, le_trans u.property h⟩ z]

/-- Structural induction on a generator `x : Fin d` acting on a PBW monomial `w : PBWMonomial d`,
splitting into the already-ordered case (`∀ a ∈ w, x ≤ a`) and the straightening step (`y < x`
on `y :: v` with `|v| ≤ n`). -/
theorem monomial_ind_le_or_gt {d : ℕ} (P : Fin d → PBWMonomial d → Prop)
    (hle : ∀ (x : Fin d) (w : PBWMonomial d), (∀ a ∈ w.val, x ≤ a) → P x w)
    (hgt : ∀ (n : ℕ) (x y : Fin d) (v : List (Fin d)) (hwl : (y :: v).Pairwise (· ≤ ·)),
      v.length ≤ n → y < x →
      (∀ (u : PBWMonomial d), u.val.length ≤ n → ∀ a : Fin d, P a u) →
      P x ⟨y :: v, hwl⟩) :
    ∀ (n : ℕ) (w : PBWMonomial d), w.val.length ≤ n → ∀ x : Fin d, P x w := by
  intro n
  induction n with
  | zero =>
    intro w hw x
    have hnil : w.val = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    exact hle x w fun a ha => by
      rw [hnil] at ha
      exact (List.not_mem_nil ha).elim
  | succ n ih =>
    intro w hw x
    by_cases hwn : w.val.length ≤ n
    · exact ih w hwn x
    · rcases w with ⟨wl, hwl⟩
      cases wl with
      | nil => exact absurd (Nat.zero_le n) hwn
      | cons y v =>
        have hv_len : v.length ≤ n := Nat.le_of_succ_le_succ hw
        by_cases hxy : x ≤ y
        · exact hle x ⟨y :: v, hwl⟩ (allLe_cons_of_le hxy hwl)
        · exact hgt n x y v hwl hv_len (lt_of_not_ge hxy) ih

end PBWAction

end Cslib.Algebra.PBWAndGrassmannPlucker
