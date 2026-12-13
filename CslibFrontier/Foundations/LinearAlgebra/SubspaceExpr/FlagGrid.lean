/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Flag
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.StairExpression
public import CslibFrontier.Foundations.Order.Choquet

/-!
# The grid of two flags

For two finite flags, an upper set `S` selects a sum of intersections of thresholds.
We sum over the whole upper set in place of the minimal elements used in
[OpenAI2026HamiltonianPermanent]. Deeper intersections lie in shallower ones. We use
the two-chain identity for modular lattices to compute the intersection of two such sums.

## Main definitions

* `Cslib.SubspaceExpr.Flag.gridExpr`, `Cslib.SubspaceExpr.Flag.gridDim`,
  `Cslib.SubspaceExpr.Flag.eventDim`.

## Main results

* `Flag.eval_gridExpr` identifies this sum for every substitution.
* `Flag.eval_gridExpr_inter` and `Flag.eval_gridExpr_union` compute meets and joins.
* `Flag.gridDim_modular` and `Flag.supermodularOn_eventDim` give the dimension identities
  used in the comparison with an indicator flag.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  24 November 2026, flags.tex, lines 299–309 and 337–345][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} {J : Type*} [Field K]

namespace Flag

variable (F G : Flag K J)

/-- The column just after the last missing cell in rows `k` and above, or zero if none
is missing there. For upper sets this is the first included column of row `k`. -/
private def stairIdx (S : Finset (Fin F.n × Fin G.n)) (k : ℕ) : ℕ :=
  (univ.filter fun p : Fin F.n × Fin G.n => k ≤ p.1.val ∧ p ∉ S).sup fun p => p.2.val + 1

-- Specialization would require publicly importing the staircase implementation.
/-- Sum the intersections at cells whose entire upper cone lies in `S`.
For an upper set these are all cells of `S`. -/
@[nospecialize] def gridExpr (S : Finset (Fin F.n × Fin G.n)) : PPExpr K J Unit :=
  stairExpr F.thr (fun k => G.thr (F.stairIdx G S k)) F.n

variable {F G} {S T : Finset (Fin F.n × Fin G.n)}

private theorem mem_iff_stairIdx_le (hS : IsUpperSet (S : Set (Fin F.n × Fin G.n)))
    (k : Fin F.n) (l : Fin G.n) : (k, l) ∈ S ↔ F.stairIdx G S k ≤ l := by
  rw [stairIdx, Finset.sup_le_iff]
  constructor
  · intro h p hp
    obtain ⟨hkp, hpS⟩ := (mem_filter.mp hp).2
    exact Nat.succ_le_of_lt (lt_of_not_ge fun hlp =>
      hpS (hS (Prod.mk_le_mk.mpr ⟨hkp, hlp⟩) h))
  · intro h
    by_contra hkl
    exact Nat.not_succ_le_self l.val (h (k, l) (by simp [hkl]))

private theorem stairIdx_inter (k : ℕ) :
    F.stairIdx G (S ∩ T) k = F.stairIdx G S k ⊔ F.stairIdx G T k := by
  unfold stairIdx
  rw [← Finset.sup_union]
  congr 1
  ext p
  simp only [mem_union, mem_filter, mem_inter]
  tauto

private theorem stairIdx_anti (S : Finset (Fin F.n × Fin G.n)) :
    Antitone (F.stairIdx G S) := by
  intro k l hkl
  exact sup_mono fun p hp => mem_filter.mpr ⟨mem_univ p, hkl.trans (mem_filter.mp hp).2.1,
    (mem_filter.mp hp).2.2⟩

variable {M : Type u} [AddCommGroup M] [Module K M]

/-- The grid of an upper set evaluates to the supremum of all its terms. -/
theorem eval_gridExpr (hS : IsUpperSet (S : Set (Fin F.n × Fin G.n))) (Sub : J → Submodule K M) :
    (F.gridExpr G S).eval Sub =
      S.sup fun p => (F.thr (p.1 : ℕ)).eval Sub ⊓ (G.thr (p.2 : ℕ)).eval Sub := by
  rw [gridExpr, eval_stairExpr, Cslib.Order.stair_eq_sup]
  refine le_antisymm (Finset.sup_le fun k hk => ?_) (Finset.sup_le fun p hp => ?_)
  · rw [mem_range] at hk
    by_cases hc : F.stairIdx G S k < G.n
    · exact le_sup_of_le (b := (⟨k, hk⟩, ⟨_, hc⟩)) ((mem_iff_stairIdx_le hS _ _).mpr le_rfl)
        le_rfl
    · rw [G.thr_of_le (not_lt.mp hc), PPExpr.eval_zero, inf_bot_eq]
      exact bot_le
  · refine le_sup_of_le (b := (p.1 : ℕ)) (mem_range.mpr p.1.isLt) ?_
    exact inf_le_inf_left _ (G.thr_anti ((mem_iff_stairIdx_le hS p.1 p.2).mp hp) M Sub)

/-- Unions of upper sets correspond to sums of subspaces. -/
theorem eval_gridExpr_union (hS : IsUpperSet (S : Set (Fin F.n × Fin G.n)))
    (hT : IsUpperSet (T : Set (Fin F.n × Fin G.n))) (Sub : J → Submodule K M) :
    (F.gridExpr G (S ∪ T)).eval Sub = (F.gridExpr G S).eval Sub ⊔ (F.gridExpr G T).eval Sub := by
  rw [eval_gridExpr (by simpa using hS.union hT), eval_gridExpr hS, eval_gridExpr hT, sup_union]

/-- Intersections correspond to intersections of subspaces by the two-chain identity.
This works for arbitrary subsets since taking the largest upper subset preserves meets. -/
theorem eval_gridExpr_inter (Sub : J → Submodule K M) :
    (F.gridExpr G (S ∩ T)).eval Sub = (F.gridExpr G S).eval Sub ⊓ (F.gridExpr G T).eval Sub := by
  simp only [gridExpr, eval_stairExpr]
  have hG : Antitone fun i => (G.thr i).eval Sub := fun _ _ h => G.thr_anti h M Sub
  have hmono (U : Finset (Fin F.n × Fin G.n)) :
      Monotone fun i => (G.thr (F.stairIdx G U i)).eval Sub := hG.comp (stairIdx_anti U)
  rw [Cslib.Order.stair_inf_stair F.n _ _ _ (fun _ _ h => F.thr_anti h M Sub)
    (hmono S) (hmono T)
    (fun a => (le_total (F.stairIdx G T a) (F.stairIdx G S a)).imp
      (fun h => hG h) (fun h => hG h))]
  congr 1
  funext k
  simp only [Pi.inf_apply, stairIdx_inter]
  exact hG.map_sup _ _

theorem eval_gridExpr_mono (hST : S ⊆ T) (Sub : J → Submodule K M) :
    (F.gridExpr G S).eval Sub ≤ (F.gridExpr G T).eval Sub := by
  rw [← inf_eq_left, ← eval_gridExpr_inter, inter_eq_left.mpr hST]

/-- A terminal segment of rows is upper in the product order. -/
theorem isUpperSet_rows (k : ℕ) :
    IsUpperSet (((univ.filter fun p : Fin F.n × Fin G.n => k ≤ (p.1 : ℕ)) : Finset _) :
      Set (Fin F.n × Fin G.n)) :=
  fun _ _ hpq hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.trans hpq.1⟩

/-- A terminal segment of columns is upper in the product order. -/
theorem isUpperSet_cols (l : ℕ) :
    IsUpperSet (((univ.filter fun p : Fin F.n × Fin G.n => l ≤ (p.2 : ℕ)) : Finset _) :
      Set (Fin F.n × Fin G.n)) :=
  fun _ _ hpq hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.trans hpq.2⟩

private theorem eval_gridExpr_rect (k l : ℕ) (Sub : J → Submodule K M) :
    (F.gridExpr G (univ.filter fun p => k ≤ p.1.val ∧ l ≤ p.2.val)).eval Sub =
      (F.thr k).eval Sub ⊓ (G.thr l).eval Sub := by
  have hu : IsUpperSet (↑(univ.filter fun p : Fin F.n × Fin G.n =>
      k ≤ p.1.val ∧ l ≤ p.2.val) : Set (Fin F.n × Fin G.n)) := by
    intro p q hpq hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hp.1.trans hpq.1, hp.2.trans hpq.2⟩
  rw [eval_gridExpr hu]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · obtain ⟨hk, hl⟩ := (mem_filter.mp hp).2
    exact inf_le_inf (F.thr_anti hk M Sub) (G.thr_anti hl M Sub)
  · by_cases hk : k < F.n
    · by_cases hl : l < G.n
      · exact le_sup_of_le (b := (⟨k, hk⟩, ⟨l, hl⟩)) (by simp) le_rfl
      · simp [G.thr_of_le (not_lt.mp hl), PPExpr.eval_zero]
    · simp [F.thr_of_le (not_lt.mp hk), PPExpr.eval_zero]

/-- The rows from `k` on give the threshold `F k`, including the zero tail. -/
theorem eval_gridExpr_rows (k : ℕ) (Sub : J → Submodule K M) :
    (F.gridExpr G (univ.filter fun p => k ≤ (p.1 : ℕ))).eval Sub = (F.thr k).eval Sub := by
  simpa [G.eval_thr_zero] using eval_gridExpr_rect (F := F) (G := G) k 0 Sub

/-- The columns from `l` on give the threshold `G l`, including the zero tail. -/
theorem eval_gridExpr_cols (l : ℕ) (Sub : J → Submodule K M) :
    (F.gridExpr G (univ.filter fun p => l ≤ (p.2 : ℕ))).eval Sub = (G.thr l).eval Sub := by
  simpa [F.eval_thr_zero] using eval_gridExpr_rect (F := F) (G := G) 0 l Sub

theorem eval_gridExpr_univ (Sub : J → Submodule K M) :
    (F.gridExpr G univ).eval Sub = ⊤ := by
  simpa [F.eval_thr_zero] using eval_gridExpr_rows (F := F) (G := G) 0 Sub

theorem eval_gridExpr_empty (Sub : J → Submodule K M) :
    (F.gridExpr G ∅).eval Sub = ⊥ := by
  rw [eval_gridExpr (by simpa only [coe_empty] using isUpperSet_empty), sup_empty]

/-! ### Dimensions on the grid -/

variable (D : DimCalculus K J)

variable (F G) in
/-- The modular valuation `S ↦ dim_* U_S` on upper sets of the grid. -/
@[expose] noncomputable def gridDim (S : Finset (Fin F.n × Fin G.n)) : ℝ := D.dim (F.gridExpr G S)

/-- On upper sets the grid dimension is a modular valuation. -/
theorem gridDim_modular (hS : IsUpperSet (S : Set (Fin F.n × Fin G.n)))
    (hT : IsUpperSet (T : Set (Fin F.n × Fin G.n))) :
    F.gridDim G D S + F.gridDim G D T = F.gridDim G D (S ∪ T) + F.gridDim G D (S ∩ T) := by
  unfold gridDim
  rw [← D.dim_add_add_dim_inf]
  refine congrArg₂ (· + ·) (D.dim_eq_of_eval_eq ?_) (D.dim_eq_of_eval_eq ?_)
  · intro N _ _ Sub
    rw [PPExpr.eval_add, eval_gridExpr_union hS hT]
  · intro N _ _ Sub
    rw [PPExpr.eval_inf, eval_gridExpr_inter]

theorem gridDim_mono (hST : S ⊆ T) : F.gridDim G D S ≤ F.gridDim G D T :=
  D.dim_mono fun _ _ _ Sub => eval_gridExpr_mono hST Sub

theorem gridDim_empty : F.gridDim G D ∅ = 0 := by
  rw [gridDim, ← D.dim_zero_expr Unit]
  exact D.dim_eq_of_eval_eq fun _ _ _ Sub => by rw [eval_gridExpr_empty, PPExpr.eval_zero]

variable (F G) in
/-- The function `S ↦ dim_*(A ∩ U_S)` of an event `A`. -/
@[expose] noncomputable def eventDim (A : PPExpr K J Unit) (S : Finset (Fin F.n × Fin G.n)) : ℝ :=
  D.dim (A.inf (F.gridExpr G S))

/-- `S ↦ dim_*(A ∩ U_S)` is supermodular on upper sets. The sum of two intersections with `A`
lies in the intersection of `A` with the sum. -/
theorem supermodularOn_eventDim (A : PPExpr K J Unit) :
    Cslib.Order.SupermodularOn (F.eventDim G D A) := by
  intro S T hS hT
  unfold eventDim
  rw [← D.dim_add_add_dim_inf]
  refine add_le_add (D.dim_mono ?_) (D.dim_mono ?_)
  · intro N _ _ Sub
    simp only [PPExpr.eval_add, PPExpr.eval_inf, eval_gridExpr_union hS hT]
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  · intro N _ _ Sub
    simp only [PPExpr.eval_inf, eval_gridExpr_inter]
    exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem eventDim_empty (A : PPExpr K J Unit) : F.eventDim G D A ∅ = 0 := by
  rw [eventDim, ← D.dim_zero_expr Unit]
  exact D.dim_eq_of_eval_eq fun _ _ _ Sub => by
    rw [PPExpr.eval_inf, eval_gridExpr_empty, PPExpr.eval_zero, inf_bot_eq]

end Flag

end Cslib.SubspaceExpr
