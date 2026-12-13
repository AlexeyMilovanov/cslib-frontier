/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
import Mathlib.Data.List.GetD

/-!
# Augmented-System Coordinate Recovery for Pivot-Reduced Bases over `ZMod p`

Facts about `Cslib.Complexity.ZModLinAlg.vecListInsert` and `Cslib.Complexity.ZModLinAlg.reduceVec`
for solving a consistent augmented linear system `[M | s]` modulo a prime `p`. Rows inserted by
`vecListInsert` vanish before their pivot; if every inserted vector `w` lies in the hyperplane
`∑ j, w j.castSucc * c j = w (Fin.last (m + 1))`, then no pivot lands on the augmentation
column, and reducing `(e₀, 0)` recovers `-c 0` in the augmentation coordinate whenever
`(e₀, c 0)` lies in the span of the inserted vectors.

## Main results

* `Cslib.Complexity.ZModLinAlg.getD_eq_zero_of_firstNonzero_eq_some`: entries before the first
  nonzero coordinate vanish.
* `Cslib.Complexity.ZModLinAlg.getD_eq_zero_of_lt_index_vecListInsert`: rows inserted by
  `vecListInsert` vanish before their pivot.
* `Cslib.Complexity.ZModLinAlg.index_lt_of_mem_vecListInsert_of_hyperplane`: a basis built from
  vectors in the hyperplane never pivots on the augmentation column.
* `Cslib.Complexity.ZModLinAlg.natCast_reduceVec_getD_augmented`: reducing `(e₀, 0)` against such a
  basis yields `-c 0` in the augmentation coordinate.
-/

public section

namespace Cslib.Complexity.ZModLinAlg

/-- Every entry of `v` before its first nonzero coordinate vanishes. -/
theorem getD_eq_zero_of_firstNonzero_eq_some {v : List ℕ} {piv : ℕ}
    (h : firstNonzero v = some piv) {j : ℕ} (hj : j < piv) : v.getD j 0 = 0 := by
  unfold firstNonzero at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨x, idx⟩, hfind, rfl⟩
  rw [List.find?_eq_some_iff_getElem] at hfind
  obtain ⟨_, i, hi, hget, hbefore⟩ := hfind
  simp only [List.length_zipIdx] at hi
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
  rcases hget with ⟨_, rfl⟩
  have hfalse := hbefore j hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Bool.not_eq_true', bne_eq_false_iff_eq] at hfalse
  rw [List.getD_eq_getElem _ _ (hj.trans hi)]
  exact hfalse

/-- Rows inserted by `vecListInsert` vanish before their pivot coordinate whenever the rows of the
initial basis do. -/
theorem getD_eq_zero_of_lt_index_vecListInsert {p : ℕ} {B : PivotBasis} {vs : List (List ℕ)}
    (hB : ∀ pr ∈ B, ∀ j < pr.index, pr.row.getD j 0 = 0) :
    ∀ pr ∈ vecListInsert p B vs, ∀ j < pr.index, pr.row.getD j 0 = 0 := by
  unfold vecListInsert
  induction vs generalizing B with
  | nil => exact hB
  | cons v vs ih =>
    refine ih fun pr hpr j hj => ?_
    simp only [insertBasis] at hpr
    split at hpr
    next => exact hB pr hpr j hj
    next piv hfn =>
      rcases List.mem_append.mp hpr with hpr | hpr
      · exact hB pr hpr j hj
      · obtain rfl := List.mem_singleton.mp hpr
        rw [scaleMod_getD, getD_eq_zero_of_firstNonzero_eq_some hfn hj, Nat.mul_zero,
          Nat.zero_mod]

/-- A pivot basis built by `vecListInsert` from length-`m + 2` vectors lying in the hyperplane
`∑ j, w j.castSucc * c j = w (Fin.last (m + 1))` never pivots on the last coordinate. -/
theorem index_lt_of_mem_vecListInsert_of_hyperplane {p m : ℕ} (hp : p.Prime)
    (c : Fin (m + 1) → ZMod p) {vs : List (List ℕ)} (hlen : ∀ v ∈ vs, v.length = m + 2)
    (hhyp : ∀ v ∈ vs, ∑ j : Fin (m + 1), toZModVec p (m + 2) v j.castSucc * c j =
      toZModVec p (m + 2) v (Fin.last (m + 1))) :
    ∀ pr ∈ vecListInsert p [] vs, pr.index < m + 1 := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hnil : IsPivotBasis p (m + 2) [] := ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
  let φ : (Fin (m + 2) → ZMod p) →ₗ[ZMod p] ZMod p :=
    (∑ j : Fin (m + 1), c j • LinearMap.proj j.castSucc) - LinearMap.proj (Fin.last (m + 1))
  have hφ (w : Fin (m + 2) → ZMod p) :
      φ w = ∑ j : Fin (m + 1), w j.castSucc * c j - w (Fin.last (m + 1)) := by
    simp [φ, mul_comm]
  have hspan : spanOfBasis p (m + 2) (vecListInsert p [] vs) ≤ LinearMap.ker φ := by
    rw [spanOfBasis_vecListInsert hp hnil hlen, spanOfBasis_nil, bot_sup_eq, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hhyp v hv, sub_self]
  intro pr hpr
  obtain ⟨hidx, -, -, hone⟩ := (isPivotBasis_vecListInsert hp hnil hlen).1 pr hpr
  by_contra hge
  have hk : pr.index = m + 1 := by omega
  have hzero := getD_eq_zero_of_lt_index_vecListInsert (p := p) (vs := vs)
    (fun _ h => by cases h) pr hpr
  have hmem := LinearMap.mem_ker.mp (hspan (mem_spanOfBasis_of_mem hpr))
  rw [hφ, Finset.sum_eq_zero fun j _ => by
    rw [toZModVec_apply, Fin.val_castSucc, hzero j.val (by omega), Nat.cast_zero, zero_mul],
    zero_sub, toZModVec_apply, Fin.val_last, ← hk, hone, Nat.cast_one, neg_eq_zero] at hmem
  exact one_ne_zero hmem

/-- Reducing `(e₀, 0)` against the pivot basis built by `vecListInsert` from length-`m + 2` vectors
in the hyperplane `∑ j, w j.castSucc * c j = w (Fin.last (m + 1))` yields `-c 0` in the augmentation
coordinate, provided `(e₀, c 0)` lies in the span of those vectors. -/
theorem natCast_reduceVec_getD_augmented {p m : ℕ} [Fact p.Prime] (c : Fin (m + 1) → ZMod p)
    {vs : List (List ℕ)} (hlen : ∀ v ∈ vs, v.length = m + 2)
    (hhyp : ∀ v ∈ vs, ∑ j : Fin (m + 1), toZModVec p (m + 2) v j.castSucc * c j =
      toZModVec p (m + 2) v (Fin.last (m + 1)))
    (hu : Fin.snoc (Pi.single 0 1 : Fin (m + 1) → ZMod p) (c 0) ∈
      Submodule.span (ZMod p) {w | ∃ v ∈ vs, w = toZModVec p (m + 2) v}) :
    ((reduceVec p (vecListInsert p [] vs) (1 :: List.replicate (m + 1) 0)).getD (m + 1) 0 :
      ZMod p) = -c 0 := by
  have hp : p.Prime := Fact.out
  have hnil : IsPivotBasis p (m + 2) [] := ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
  have hB := isPivotBasis_vecListInsert hp hnil hlen
  have ht : (1 :: List.replicate (m + 1) 0).length = m + 2 := by simp
  have hu_B : Fin.snoc (Pi.single 0 1 : Fin (m + 1) → ZMod p) (c 0) ∈
      spanOfBasis p (m + 2) (vecListInsert p [] vs) := by
    rwa [spanOfBasis_vecListInsert hp hnil hlen, spanOfBasis_nil, bot_sup_eq]
  have ht_head (j : Fin (m + 1)) :
      toZModVec p (m + 2) (1 :: List.replicate (m + 1) 0) j.castSucc =
        (Pi.single 0 1 : Fin (m + 1) → ZMod p) j := by
    cases j using Fin.cases <;> simp [Fin.succ_ne_zero]
  have hz := eq_zero_of_mem_spanOfBasis_of_pivots_zero hB
    (Submodule.add_mem _ (reduceVec_sub_mem_span hp.pos (fun q hq => (hB.1 q hq).2.1) ht) hu_B)
    fun pr hpr h => by
      have hlt := index_lt_of_mem_vecListInsert_of_hyperplane hp c hlen hhyp pr hpr
      have hcs : (⟨pr.index, h⟩ : Fin (m + 2)) = Fin.castSucc ⟨pr.index, hlt⟩ := rfl
      simp only [hcs, Pi.add_apply, Pi.sub_apply, ht_head, Fin.snoc_castSucc, toZModVec_apply,
        Fin.val_castSucc, reduceVec_pivot_zero hp.pos hB ht pr hpr, Nat.cast_zero, zero_sub,
        neg_add_cancel]
  have hlast := congrFun hz (Fin.last (m + 1))
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, toZModVec_apply, Fin.val_last,
    Fin.snoc_last] at hlast
  simpa using eq_neg_of_add_eq_zero_left hlast

end Cslib.Complexity.ZModLinAlg
