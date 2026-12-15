/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Basic
public import Mathlib.Order.Antisymmetrization
import Mathlib.Algebra.BigOperators.Fin

/-!
# Grouping the first two tensor parties

Pairing the first two coordinates implements the corresponding pushforward. A family of
coefficient matrices on the first coordinate gives a tensor cover when its contributions
sum to the target entries.
-/

public section

open Finset
namespace Cslib.PartyTensor
variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- A matrix on the first leg and coordinate maps on all other legs give a restriction. -/
theorem le_of_head_matrix (s t : PartyTensor K (Fin (n + 1)))
    (c : s.Index 0 → t.Index 0 → K) (g : ∀ i : Fin n, s.Index i.succ → t.Index i.succ)
    (h : ∀ x, s.entry x = ∑ b, c (x 0) b * t.entry (Fin.cons b fun i => g i (x i.succ))) :
    s ≤ t := by
  let L : ∀ i, s.Index i → t.Index i → K := Fin.cases c (fun i a b => if b = g i a then 1 else 0)
  refine ⟨⟨fun p => Matrix.of (L p)⟩, funext fun x => ?_⟩
  symm
  refine (h x).trans ?_
  let summand := fun y : ∀ p, t.Index p => (∏ i, L i (x i) (y i)) * t.entry y
  change _ = ∑ y, summand y
  rw [← (Fin.consEquiv t.Index).sum_comp summand, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [summand, Fin.prod_univ_succ, L, Fin.consEquiv, Fin.cases_zero, Fin.cases_succ,
    mul_assoc]
  have hh := LocalMap.eval_select (fun (i : Fin n) (_ : s.Index i.succ) => (1 : K)) g
    (fun y => t.entry (Fin.cons b y)) (fun i => x i.succ)
  simpa [LocalMap.eval, LocalMap.select, Finset.mul_sum] using
    (congrArg (fun z => c (x 0) b * z) hh).symm

/-- Group the first two tensor legs into one party carrying the pair of coordinates. -/
@[expose] def groupFirstTwo (T : PartyTensor K (Fin (n + 2))) : PartyTensor K (Fin (n + 1)) where
  Index := Fin.cases (motive := fun _ => Type) (T.Index 0 × T.Index (Fin.succ 0))
    (fun i => T.Index i.succ.succ)
  fintype := Fin.cases (inferInstance : Fintype (T.Index 0 × T.Index (Fin.succ 0)))
    (fun i => T.fintype i.succ.succ)
  decEq := Fin.cases (inferInstance : DecidableEq (T.Index 0 × T.Index (Fin.succ 0)))
    (fun i => T.decEq i.succ.succ)
  entry (x : ∀ p : Fin (n + 1), Fin.cases (motive := fun _ => Type)
      (T.Index 0 × T.Index (Fin.succ 0)) (fun i => T.Index i.succ.succ) p) :=
    T.entry (Fin.cons (x 0).1 (Fin.cons (x 0).2 fun i => x i.succ))

private def mergeParties : Fin (n + 2) → Fin (n + 1) := Fin.cases 0 id

/-- Pairing the first two coordinates gives the same restriction class as pushing the two parties
onto their common label. -/
theorem groupFirstTwo_equiv_push (T : PartyTensor K (Fin (n + 2))) :
    AntisymmRel (· ≤ ·) (push (Fin.cases 0 id) T) (groupFirstTwo T) := by
  let unpack : ∀ q, (push mergeParties T).Index q → (groupFirstTwo T).Index q :=
    Fin.cases (fun x => (x ⟨0, rfl⟩, x ⟨Fin.succ 0, rfl⟩))
      (fun k x => x ⟨k.succ.succ, rfl⟩)
  let pack : ∀ q, (groupFirstTwo T).Index q → (push mergeParties T).Index q :=
    Fin.cases
      (fun (x : T.Index 0 × T.Index (Fin.succ 0)) j =>
        Fin.cases (motive := fun l => mergeParties l = 0 → T.Index l) (fun _ => x.1)
          (fun k h => (show k = 0 from h).symm ▸ x.2) j.val j.property)
      (fun k (x : T.Index k.succ.succ) j =>
        Fin.cases (motive := fun l => mergeParties l = k.succ → T.Index l)
          (fun h => (Fin.succ_ne_zero k h.symm).elim)
          (fun l h => (show l = k.succ from h).symm ▸ x) j.val j.property)
  constructor
  · apply le_of_entry_eq unpack
    intro x
    apply congrArg T.entry
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  · apply le_of_entry_eq pack
    intro x
    apply congrArg T.entry
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl

/-- Local coefficient matrices on the first leg yield a cover when their evaluated rows sum
to the desired tensor. Each summand can also relabel the remaining coordinates. -/
theorem coveredBy_of_head_expansion {ι : Type} [Fintype ι] (S : PartyTensor K (Fin (n + 1)))
    (T : ι → PartyTensor K (Fin (n + 1))) (c : ∀ j, S.Index 0 → (T j).Index 0 → K)
    (g : ∀ j (i : Fin n), S.Index i.succ → (T j).Index i.succ)
    (h : ∀ x, S.entry x = ∑ j, ∑ t, c j (x 0) t *
      (T j).entry (Fin.cons t (fun i => g j i (x i.succ)))) : S.CoveredBy T := by
  let V (j : ι) (x : ∀ i, S.Index i) := ∑ t, c j (x 0) t *
    (T j).entry (Fin.cons t (fun i => g j i (x i.succ)))
  exact coveredBy_iff.mpr ⟨V, h, fun j => le_of_head_matrix (S.withEntry (V j)) (T j)
    (c j) (g j) (fun _ => rfl)⟩

end Cslib.PartyTensor
