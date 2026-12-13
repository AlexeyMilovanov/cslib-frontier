/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.HPV.BlockTrajectory
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-pushdown graphs and the PPST (1983) segregator theorem

Formalizes the combinatorial core of
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]:

1. **Non-crossing DAGs (`IsNonCrossing`, `card_edges_nonCrossing_le`):** every non-crossing
   directed graph on `Fin m` (`u < v`, no `u₁ < u₂ < v₁ < v₂`) has at most `2 * m` edges, and
   condensing into contiguous blocks of size `s` preserves the non-crossing property.
2. **Multi-pushdown graphs (`MultiPushdownGraph`) and HPV schedule embedding:** every
   `k`-work-tape `Turing.MultiTapePTM.Schedule k q` induces a `MultiPushdownGraph (2 * k + 1) q`
   (`scheduleMultiPushdownGraph`) covering the control spine `(i - 1) → i` and all 3-block window
   provider edges `prevSlot σ i ℓ η = some (j, η')`, by splitting each work tape into right- and
   left-excursion non-crossing layers.
3. **PPST Segregator Theorem (`exists_segregator_multiPushdown_logStar`):** using a tower of `t`
   nested power-of-two block partitions, pigeonhole over disjoint level-edge classes, and
   high-in-degree block pruning on the condensed non-crossing graph, every
   `G : MultiPushdownGraph r N` admits a segregator `J : Finset (Fin N)` with
   `#J = O(r · N / Nat.logStar N)` and
   `#(ancestorsAvoiding G J v) = O(r · N / Nat.logStar N)` for every vertex `v : Fin N`.

## Main definitions

* `Cslib.Complexity.PPST.IsNonCrossing`: non-crossing topological edge relation on `Fin m`.
* `Cslib.Complexity.PPST.MultiPushdownGraph`: union of `r` non-crossing in-degree-`≤ 1` DAGs on
  `Fin N` (generalizing the multi-pushdown graph class `H_r(N)`).
* `Cslib.Complexity.PPST.scheduleMultiPushdownGraph`: embedding of an HPV block movement schedule
  into `MultiPushdownGraph (2 * k + 1) q`.
* `Cslib.Complexity.PPST.ancestorsAvoiding`: `J`-avoiding ancestor cone of a vertex `v`.

## Main results

* `Cslib.Complexity.PPST.card_edges_nonCrossing_le`: outerplanar `≤ 2 * m` edge bound.
* `Cslib.Complexity.PPST.scheduleMultiPushdownGraph_adj_of_prevSlot`: all HPV window dependencies
  are edges of `scheduleMultiPushdownGraph`.
* `Cslib.Complexity.PPST.exists_segregator_multiPushdown_logStar`: PPST segregator theorem.

## References

* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On Determinism Versus Non-Determinism
  and Related Problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
-/

public section

namespace Cslib.Complexity.PPST

open Finset Turing.MultiTapePTM Cslib.Complexity.HPV

/-! ### Part 1: Non-crossing DAGs and the outerplanar edge bound -/

/-- A topological edge relation `R` on `Fin m` is *non-crossing* if every edge goes forward
(`u < v`) and no two edges interleave (`u₁ < u₂ < v₁ < v₂`). -/
@[expose] def IsNonCrossing {m : ℕ} (R : Fin m → Fin m → Prop) : Prop :=
  (∀ u v, R u v → u < v) ∧
  ∀ u₁ v₁ u₂ v₂, R u₁ v₁ → R u₂ v₂ → ¬ (u₁ < u₂ ∧ u₂ < v₁ ∧ v₁ < v₂)

private lemma IsNonCrossing.preimage {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f)
    {R : Fin m → Fin m → Prop} (hnc : IsNonCrossing R) :
    IsNonCrossing (fun a b => R (f a) (f b)) :=
  ⟨fun _ _ h => hf.lt_iff_lt.mp (hnc.1 _ _ h),
    fun _ _ _ _ h₁ h₂ hc => hnc.2 _ _ _ _ h₁ h₂ ⟨hf hc.1, hf hc.2.1, hf hc.2.2⟩⟩

private lemma card_edges_nonCrossing_no_chord {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hm : 2 ≤ m) (hnc : IsNonCrossing R)
    (hchord : ∀ p q : Fin m, R p q → p.val + 1 < q.val → p.val = 0 ∧ m ≤ q.val + 1) :
    #(univ.filter fun p : Fin m × Fin m => R p.1 p.2) ≤ 2 * m - 3 := by
  classical
  let E : Finset (Fin m × Fin m) := univ.filter fun p => R p.1 p.2
  let adjImg : Finset (Fin m × Fin m) :=
    (univ.filter fun i : Fin m => i.val + 1 < m).image fun i =>
      (i, ⟨min (i.val + 1) (m - 1), by omega⟩)
  let outerImg : Finset (Fin m × Fin m) :=
    if 3 ≤ m then {(⟨0, by omega⟩, ⟨m - 1, by omega⟩)} else ∅
  have hsub : E ⊆ adjImg ∪ outerImg := by
    intro ⟨u, v⟩ huv
    have hR : R u v := (mem_filter.mp huv).2
    have hlt : u.val < v.val := hnc.1 u v hR
    rw [mem_union]
    by_cases hadj : u.val + 1 = v.val
    · exact Or.inl (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, by omega⟩,
        Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩)
    · have h0 := hchord u v hR (by omega)
      have hm3 : 3 ≤ m := by omega
      refine Or.inr ?_
      simp only [outerImg, hm3, ↓reduceIte, mem_singleton]
      exact Prod.ext (Fin.ext h0.1) (Fin.ext (by dsimp only; omega))
  have hcard_adj : #adjImg ≤ m - 1 := by
    refine card_image_le.trans ?_
    have hsub2 : (univ.filter fun i : Fin m => i.val + 1 < m) ⊆
        univ.erase ⟨m - 1, by omega⟩ := fun i hi =>
      mem_erase.mpr ⟨fun h => by
        have hval := congrArg Fin.val h
        have hlt := (mem_filter.mp hi).2
        dsimp only at hval
        omega, mem_univ _⟩
    exact (card_le_card hsub2).trans (by rw [card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin])
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  change #E ≤ 2 * m - 3
  by_cases hm3 : 3 ≤ m
  · have : #outerImg = 1 := by simp [outerImg, hm3]
    omega
  · have : #outerImg = 0 := by simp [outerImg, hm3]
    omega

/-- Outerplanar edge bound: every non-crossing relation on `Fin m` (`m ≥ 2`) has at most
`2 * m - 3` edges. -/
private theorem card_edges_nonCrossing_le_two_mul_sub_three :
    ∀ (m : ℕ) (R : Fin m → Fin m → Prop) [DecidableRel R],
      2 ≤ m → IsNonCrossing R →
      #(univ.filter fun p : Fin m × Fin m => R p.1 p.2) ≤ 2 * m - 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro R _ hm hnc
    classical
    by_cases hchord : ∃ p q : Fin m, R p q ∧ p.val + 1 < q.val ∧ (0 < p.val ∨ q.val + 1 < m)
    · obtain ⟨p, q, hpq, hgap, hstrict⟩ := hchord
      let mA : ℕ := q.val - p.val + 1
      let mB : ℕ := m - (q.val - p.val) + 1
      let fA (i : Fin mA) : Fin m := ⟨p.val + i.val, by omega⟩
      let fB (i : Fin mB) : Fin m :=
        if h : i.val ≤ p.val then ⟨i.val, by omega⟩ else ⟨q.val + (i.val - (p.val + 1)), by omega⟩
      have hfA_mono : StrictMono fA := fun _ _ hab => Nat.add_lt_add_left hab p.val
      have hfB_mono : StrictMono fB := fun a b hab => by
        change (fB a).val < (fB b).val
        dsimp only [fB]
        split_ifs <;> dsimp only <;> omega
      let RA (a b : Fin mA) : Prop := R (fA a) (fA b)
      let RB (a b : Fin mB) : Prop := R (fB a) (fB b)
      let EA := univ.filter fun x : Fin mA × Fin mA => RA x.1 x.2
      let EB := univ.filter fun x : Fin mB × Fin mB => RB x.1 x.2
      have hEA_le : #EA ≤ 2 * mA - 3 := ih mA (by omega) RA (by omega) (hnc.preimage hfA_mono)
      have hEB_le : #EB ≤ 2 * mB - 3 := ih mB (by omega) RB (by omega) (hnc.preimage hfB_mono)
      let imgA := EA.image fun x => (fA x.1, fA x.2)
      let imgB := EB.image fun x => (fB x.1, fB x.2)
      have hcardA : #imgA = #EA := card_image_of_injective EA fun _ _ hxy =>
        Prod.ext (hfA_mono.injective (Prod.mk.inj hxy).1) (hfA_mono.injective (Prod.mk.inj hxy).2)
      have hcardB : #imgB = #EB := card_image_of_injective EB fun _ _ hxy =>
        Prod.ext (hfB_mono.injective (Prod.mk.inj hxy).1) (hfB_mono.injective (Prod.mk.inj hxy).2)
      let idx (w : Fin m) (hw : w.val ≤ p.val ∨ q.val ≤ w.val) : Fin mB :=
        if h : w.val ≤ p.val then ⟨w.val, by omega⟩ else ⟨p.val + 1 + (w.val - q.val), by omega⟩
      have hfB_idx (w : Fin m) (hw : w.val ≤ p.val ∨ q.val ≤ w.val) : fB (idx w hw) = w := by
        apply Fin.ext
        by_cases h1 : w.val ≤ p.val
        · simp only [fB, idx, h1, ↓reduceDIte]
        · simp only [fB, idx, h1, ↓reduceDIte,
            dite_eq_right (by omega : ¬p.val + 1 + (w.val - q.val) ≤ p.val)]
          omega
      have hsub : (univ.filter fun e : Fin m × Fin m => R e.1 e.2) ⊆ imgA ∪ imgB := by
        intro ⟨u, v⟩ huv
        have hR : R u v := (mem_filter.mp huv).2
        have huv_lt : u < v := hnc.1 u v hR
        rw [mem_union]
        by_cases hInA : p.val ≤ u.val ∧ v.val ≤ q.val
        · refine Or.inl (mem_image.mpr ⟨(⟨u.val - p.val, by omega⟩, ⟨v.val - p.val, by omega⟩),
            mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext (Fin.ext (by dsimp only [fA]; omega))
              (Fin.ext (by dsimp only [fA]; omega))⟩)
          have h1 : fA ⟨u.val - p.val, by omega⟩ = u := Fin.ext (by dsimp only [fA]; omega)
          have h2 : fA ⟨v.val - p.val, by omega⟩ = v := Fin.ext (by dsimp only [fA]; omega)
          simpa only [RA, h1, h2] using hR
        · have hnot_u : u.val ≤ p.val ∨ q.val ≤ u.val := by
            by_contra hcon
            exact hnc.2 p q u v hpq hR ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
              Fin.lt_def.mpr (by omega)⟩
          have hnot_v : v.val ≤ p.val ∨ q.val ≤ v.val := by
            by_contra hcon
            exact hnc.2 u v p q hR hpq ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
              Fin.lt_def.mpr (by omega)⟩
          refine Or.inr (mem_image.mpr ⟨(idx u hnot_u, idx v hnot_v),
            mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Prod.ext (hfB_idx u hnot_u) (hfB_idx v hnot_v)⟩)
          simpa only [RB, hfB_idx u hnot_u, hfB_idx v hnot_v] using hR
      have hpq_inter : (p, q) ∈ imgA ∩ imgB := by
        have hpA : fA ⟨0, by omega⟩ = p := Fin.ext (by dsimp only [fA]; omega)
        have hqA : fA ⟨q.val - p.val, by omega⟩ = q := Fin.ext (by dsimp only [fA]; omega)
        have hpB : fB (idx p (Or.inl le_rfl)) = p := hfB_idx p (Or.inl le_rfl)
        have hqB : fB (idx q (Or.inr le_rfl)) = q := hfB_idx q (Or.inr le_rfl)
        refine mem_inter.mpr ⟨mem_image.mpr ⟨(⟨0, by omega⟩, ⟨q.val - p.val, by omega⟩),
            mem_filter.mpr ⟨mem_univ _, by simpa only [RA, hpA, hqA] using hpq⟩,
            Prod.ext hpA hqA⟩,
          mem_image.mpr ⟨(idx p (Or.inl le_rfl), idx q (Or.inr le_rfl)),
            mem_filter.mpr ⟨mem_univ _, by simpa only [RB, hpB, hqB] using hpq⟩,
            Prod.ext hpB hqB⟩⟩
      have hcard_inter : 1 ≤ #(imgA ∩ imgB) := card_pos.mpr ⟨(p, q), hpq_inter⟩
      have hunion := card_union_add_card_inter imgA imgB
      have hEle := card_le_card hsub
      omega
    · push Not at hchord
      exact card_edges_nonCrossing_no_chord R hm hnc fun p q hpq hgap => by
        have := hchord p q hpq hgap
        omega

/-- Every non-crossing relation on `Fin m` has at most `2 * m` edges. -/
theorem card_edges_nonCrossing_le {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hnc : IsNonCrossing R) :
    #(univ.filter fun p : Fin m × Fin m => R p.1 p.2) ≤ 2 * m := by
  rcases lt_or_ge m 2 with hm | hm
  · have hemp : (univ.filter fun p : Fin m × Fin m => R p.1 p.2) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ⟨u, v⟩ _ hR
      have := hnc.1 u v hR
      omega
    rw [hemp, card_empty]
    exact Nat.zero_le _
  · exact (card_edges_nonCrossing_le_two_mul_sub_three m R hm hnc).trans (by omega)

/-- Condensing a non-crossing relation on `Fin N` into contiguous blocks of size `s`
preserves the non-crossing property. -/
theorem isNonCrossing_condense {N m s : ℕ} {R : Fin N → Fin N → Prop}
    (hnc : IsNonCrossing R) :
    IsNonCrossing fun p q : Fin m =>
      p < q ∧ ∃ u v : Fin N, u.val / s = p.val ∧ v.val / s = q.val ∧ R u v := by
  refine ⟨fun _ _ h => h.1, fun p₁ q₁ p₂ q₂ h₁ h₂ hc => ?_⟩
  obtain ⟨-, u₁, v₁, hu₁, hv₁, hR₁⟩ := h₁
  obtain ⟨-, u₂, v₂, hu₂, hv₂, hR₂⟩ := h₂
  have hlt1 : u₁ < u₂ := Fin.lt_def.mpr (by
    by_contra hge
    have hdiv := Nat.div_le_div_right (c := s) (Nat.le_of_not_lt hge)
    have : p₁.val < p₂.val := hc.1
    omega)
  have hlt2 : u₂ < v₁ := Fin.lt_def.mpr (by
    by_contra hge
    have hdiv := Nat.div_le_div_right (c := s) (Nat.le_of_not_lt hge)
    have : p₂.val < q₁.val := hc.2.1
    omega)
  have hlt3 : v₁ < v₂ := Fin.lt_def.mpr (by
    by_contra hge
    have hdiv := Nat.div_le_div_right (c := s) (Nat.le_of_not_lt hge)
    have : q₁.val < q₂.val := hc.2.2
    omega)
  exact hnc.2 u₁ v₁ u₂ v₂ hR₁ hR₂ ⟨hlt1, hlt2, hlt3⟩

/-! ### Part 2: Multi-pushdown graphs `H_r(N)` and HPV schedule embedding -/

/-- A multi-pushdown graph: the union of `r` non-crossing forward-directed graphs on `Fin N`, each
with in-degree at most `1` (generalizing the PPST 1983 class `H_r(N)`, which also bounds out-degree
by `1`; the segregator construction requires only the in-degree bound)
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]. -/
structure MultiPushdownGraph (r N : ℕ) where
  /-- The `r` non-crossing edge layers. -/
  edge : Fin r → Fin N → Fin N → Prop
  /-- Each layer is non-crossing and forward-directed (`u < v`). -/
  nonCrossing : ∀ a, IsNonCrossing (edge a)
  /-- Each layer has in-degree at most `1`. -/
  inDeg_le_one : ∀ a u₁ u₂ v, edge a u₁ v → edge a u₂ v → u₁ = u₂

namespace MultiPushdownGraph

variable {r N : ℕ} (G : MultiPushdownGraph r N)

/-- Union adjacency relation of a `MultiPushdownGraph`. -/
@[expose] def Adj (u v : Fin N) : Prop :=
  ∃ a : Fin r, G.edge a u v

theorem lt_of_adj {u v : Fin N} (h : G.Adj u v) : u < v :=
  let ⟨a, ha⟩ := h
  (G.nonCrossing a).1 u v ha

/-- Total edge count of `G`: at most `r * N`. -/
theorem card_edges_le [DecidableRel G.Adj] :
    #(univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2) ≤ r * N := by
  classical
  have hsub : (univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2) ⊆
      univ.biUnion fun a : Fin r => univ.filter fun p : Fin N × Fin N => G.edge a p.1 p.2 := by
    intro p hp
    obtain ⟨a, ha⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  have hlayer (a : Fin r) : #(univ.filter fun p : Fin N × Fin N => G.edge a p.1 p.2) ≤ N := by
    have hinj : Set.InjOn Prod.snd
        (univ.filter fun p : Fin N × Fin N => G.edge a p.1 p.2 : Set (Fin N × Fin N)) := by
      intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
      dsimp only at hv
      subst hv
      exact Prod.ext (G.inDeg_le_one a u₁ u₂ v₁ (mem_filter.mp h₁).2 (mem_filter.mp h₂).2) rfl
    have hcard := card_image_of_injOn hinj
    rw [← hcard]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  calc ∑ a : Fin r, #(univ.filter fun p : Fin N × Fin N => G.edge a p.1 p.2)
      ≤ ∑ _a : Fin r, N := sum_le_sum fun a _ => hlayer a
    _ = r * N := by simp

end MultiPushdownGraph

/-! #### Embedding HPV block-movement schedules into `MultiPushdownGraph (2 * k + 1) q` -/

private theorem scheduleBlock_succ_sub_abs_le_one {k q : ℕ} (σ : Schedule k q)
    {j : ℕ} (hj : j < q) (head : Option (Fin k)) :
    |scheduleBlock σ (j + 1) head - scheduleBlock σ j head| ≤ 1 := by
  rw [scheduleBlock_succ σ hj head, add_sub_cancel_left]
  cases σ ⟨j, hj⟩ head <;> decide

/-- A unit-step integer walk `f` on `[u, v]` (`u + 1 < v`) starting in `[z - 1, z + 1]`, avoiding
`[z - 1, z + 1]` on `(u, v)`, and ending at `f v = z + s` (`s ∈ {1, -1}`) stays on the `s`-side
(`2 ≤ s * (f j - z)`) throughout `(u, v)` and starts at `f u = z + s`. -/
private theorem unitStep_excursion {f : ℕ → ℤ} {u v : ℕ} {z s : ℤ}
    (hs : s = 1 ∨ s = -1) (hgap : u + 1 < v)
    (hstep : ∀ j, u ≤ j → j < v → |f (j + 1) - f j| ≤ 1)
    (havoid : ∀ j, u < j → j < v → ¬ |f j - z| ≤ 1)
    (hu_win : |f u - z| ≤ 1) (hv : f v = z + s) :
    (∀ j, u < j → j < v → 2 ≤ s * (f j - z)) ∧ f u = z + s := by
  have hg_step (j : ℕ) (h1 : u ≤ j) (h2 : j < v) :
      |s * (f (j + 1) - z) - s * (f j - z)| ≤ 1 := by
    have hst := hstep j h1 h2
    rw [abs_le] at hst ⊢
    rcases hs with rfl | rfl <;> omega
  have hout (j : ℕ) (h1 : u < j) (h2 : j < v) :
      s * (f j - z) ≤ -2 ∨ 2 ≤ s * (f j - z) := by
    have h := havoid j h1 h2
    rw [abs_le] at h
    rcases hs with rfl | rfl <;> omega
  have hgv : s * (f v - z) = 1 := by
    rcases hs with rfl | rfl <;> omega
  have hlast : 2 ≤ s * (f (v - 1) - z) := by
    have hst := hg_step (v - 1) (by omega) (by omega)
    rw [show v - 1 + 1 = v by omega, hgv, abs_le] at hst
    rcases hout (v - 1) (by omega) (by omega) with h | h <;> omega
  have hall : ∀ d : ℕ, d < v - u - 1 → 2 ≤ s * (f (v - 1 - d) - z) := by
    intro d
    induction d with
    | zero => intro _; simpa using hlast
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hst := hg_step (v - 1 - (d + 1)) (by omega) (by omega)
      rw [show v - 1 - (d + 1) + 1 = v - 1 - d by omega, abs_le] at hst
      rcases hout (v - 1 - (d + 1)) (by omega) (by omega) with h | h <;> omega
  have hge_all : ∀ j, u < j → j < v → 2 ≤ s * (f j - z) := by
    intro j h1 h2
    have h := hall (v - 1 - j) (by omega)
    rw [show v - 1 - (v - 1 - j) = j by omega] at h
    exact h
  have hu1 : 2 ≤ s * (f (u + 1) - z) := hge_all (u + 1) (by omega) hgap
  have hustep := hg_step u le_rfl (by omega)
  rw [abs_le] at hustep hu_win
  exact ⟨hge_all, by rcases hs with rfl | rfl <;> omega⟩

private theorem prevSlot_excursion {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} {ℓ : Fin k} {η η' : Fin 3}
    (hη : η = ⟨0, by decide⟩ ∨ η = ⟨2, by decide⟩)
    (hgap : u.val + 1 < v.val) (hprev : prevSlot σ v ℓ η = some (u, η')) :
    (∀ j : Fin q, u < j → j < v →
        2 ≤ (1 - (η.val : ℤ)) * (scheduleBlock σ j (some ℓ) - portBlock σ v ℓ η)) ∧
      scheduleBlock σ u (some ℓ) = scheduleBlock σ v (some ℓ) ∧
      η' = η := by
  obtain ⟨-, hpb, hbetween⟩ := prevSlot_eq_some_iff.mp hprev
  have hpb_v : portBlock σ v ℓ η = scheduleBlock σ v (some ℓ) + (η.val : ℤ) - 1 := rfl
  have hpb_u : scheduleBlock σ u (some ℓ) + (η'.val : ℤ) - 1 = portBlock σ v ℓ η := hpb
  have hη'_lt := η'.isLt
  have hs : (1 - (η.val : ℤ)) = 1 ∨ (1 - (η.val : ℤ)) = -1 := by
    rcases hη with rfl | rfl <;> simp
  obtain ⟨hge, hu⟩ := unitStep_excursion (f := fun j => scheduleBlock σ j (some ℓ))
    (z := portBlock σ v ℓ η) (s := 1 - (η.val : ℤ)) hs hgap
    (fun j _ hj => scheduleBlock_succ_sub_abs_le_one σ (by omega) (some ℓ))
    (fun j h1 h2 => hbetween ⟨j, by omega⟩ (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h2))
    (by rw [abs_le]; omega) (by omega)
  exact ⟨fun j h1 h2 => hge j.val h1 h2, by omega, Fin.ext (by omega)⟩

/-- Center-slot (`η = 1`) providers are always the immediately preceding epoch (`u + 1 = v`). -/
private theorem prevSlot_one_eq_pred {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} {ℓ : Fin k} {η' : Fin 3}
    (hprev : prevSlot σ v ℓ ⟨1, by decide⟩ = some (u, η')) :
    u.val + 1 = v.val := by
  obtain ⟨huv, -, hbetween⟩ := prevSlot_eq_some_iff.mp hprev
  by_contra hne
  have hnot := hbetween ⟨v.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    (Fin.lt_def.mpr (by dsimp only; omega))
  have hstep := scheduleBlock_succ_sub_abs_le_one σ (j := v.val - 1) (by omega) (some ℓ)
  rw [show v.val - 1 + 1 = v.val by omega] at hstep
  have hpb : portBlock σ v ℓ ⟨1, by decide⟩ = scheduleBlock σ v (some ℓ) := by
    simp only [portBlock]; ring
  rw [InWindow, hpb, abs_sub_comm] at hnot
  exact hnot hstep

private abbrev scheduleEdge {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) (u v : Fin q) : Prop :=
  if _h0 : a.val = 0 then u.val + 1 = v.val
  else
    let ℓ : Fin k := ⟨(a.val - 1) / 2, by have := a.isLt; omega⟩
    let η : Fin 3 := if (a.val - 1) % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
    u.val + 1 < v.val ∧ ∃ η', prevSlot σ v ℓ η = some (u, η')

private theorem scheduleMultiPushdownGraph_nonCrossing {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) : IsNonCrossing (scheduleEdge σ a) := by
  by_cases ha0 : a.val = 0
  · refine ⟨fun u v h => ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc => ?_⟩
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h
      exact Fin.lt_def.mpr (by omega)
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
      have : u₁.val < u₂.val := hc.1
      have : u₂.val < v₁.val := hc.2.1
      omega
  · refine ⟨fun u v h => ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc => ?_⟩
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h
      exact Fin.lt_def.mpr (by omega)
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
      set η : Fin 3 := if (a.val - 1) % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      have hη : η = ⟨0, by decide⟩ ∨ η = ⟨2, by decide⟩ := by
        dsimp only [η]
        split_ifs <;> simp
      obtain ⟨hg₁, η₁', hp₁⟩ := h₁
      obtain ⟨hg₂, η₂', hp₂⟩ := h₂
      obtain ⟨hge₁, hu₁v₁, -⟩ := prevSlot_excursion σ hη hg₁ hp₁
      obtain ⟨hge₂, hu₂v₂, -⟩ := prevSlot_excursion σ hη hg₂ hp₂
      have hA := hge₁ u₂ hc.1 hc.2.1
      have hB := hge₂ v₁ hc.2.1 hc.2.2
      simp only [portBlock] at hA hB
      rcases hη with h | h <;>
        · rw [h] at hA hB
          simp only [Nat.cast_zero, Nat.cast_ofNat] at hA hB
          omega

private theorem scheduleMultiPushdownGraph_inDeg_le_one {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) (u₁ u₂ v : Fin q)
    (h₁ : scheduleEdge σ a u₁ v) (h₂ : scheduleEdge σ a u₂ v) : u₁ = u₂ := by
  by_cases ha0 : a.val = 0
  · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
    exact Fin.ext (by omega)
  · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
    obtain ⟨-, η₁', hp₁⟩ := h₁
    obtain ⟨-, η₂', hp₂⟩ := h₂
    have heq := Option.some.inj (hp₁.symm.trans hp₂)
    exact congrArg Prod.fst heq

/-- The HPV block-dependency graph of a `k`-work-tape movement schedule `σ : Schedule k q` as a
`MultiPushdownGraph (2 * k + 1) q`: layer `0` is the control spine `(u, u + 1)`, and layers
`1 + 2 * ℓ` and `2 + 2 * ℓ` are the right- and left-excursion return edges on work tape `ℓ`. -/
def scheduleMultiPushdownGraph {k q : ℕ} (σ : Schedule k q) :
    MultiPushdownGraph (2 * k + 1) q where
  edge := scheduleEdge σ
  nonCrossing := scheduleMultiPushdownGraph_nonCrossing σ
  inDeg_le_one := scheduleMultiPushdownGraph_inDeg_le_one σ

/-- Layer-by-layer edge characterization of `scheduleMultiPushdownGraph σ`: layer `0` is the
control spine `u + 1 = v`, and non-zero layers `1 + 2 * ℓ` and `2 + 2 * ℓ` carry the
non-adjacent right- (`η = 0`) and left- (`η = 2`) excursion `prevSlot` return edges on work
tape `ℓ`. -/
theorem scheduleMultiPushdownGraph_edge_iff {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) (u v : Fin q) :
    (scheduleMultiPushdownGraph σ).edge a u v ↔
      if _h0 : a.val = 0 then u.val + 1 = v.val
      else
        let ℓ : Fin k := ⟨(a.val - 1) / 2, by have := a.isLt; omega⟩
        let η : Fin 3 := if (a.val - 1) % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
        u.val + 1 < v.val ∧ ∃ η', prevSlot σ v ℓ η = some (u, η') :=
  Iff.rfl

/-- Every spine edge `(u, u + 1)` is an edge of `scheduleMultiPushdownGraph σ`. -/
theorem scheduleMultiPushdownGraph_adj_of_succ {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} (h : u.val + 1 = v.val) :
    (scheduleMultiPushdownGraph σ).Adj u v :=
  ⟨⟨0, by omega⟩, by simp [scheduleMultiPushdownGraph, scheduleEdge, h]⟩

/-- Every HPV window dependency `prevSlot σ v ℓ η = some (u, η')` is an edge of
`scheduleMultiPushdownGraph σ`. -/
theorem scheduleMultiPushdownGraph_adj_of_prevSlot {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} {ℓ : Fin k} {η η' : Fin 3}
    (hprev : prevSlot σ v ℓ η = some (u, η')) :
    (scheduleMultiPushdownGraph σ).Adj u v := by
  have huv : u < v := (prevSlot_eq_some_iff.mp hprev).1
  by_cases hadj : u.val + 1 = v.val
  · exact scheduleMultiPushdownGraph_adj_of_succ σ hadj
  · have hgap : u.val + 1 < v.val := by omega
    fin_cases η
    · refine ⟨⟨1 + 2 * ℓ.val, by omega⟩, ?_⟩
      simp only [scheduleMultiPushdownGraph, scheduleEdge, show 1 + 2 * ℓ.val ≠ 0 by omega,
        ↓reduceDIte]
      have hdiv : (1 + 2 * ℓ.val - 1) / 2 = ℓ.val := by omega
      have hmod : (1 + 2 * ℓ.val - 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      refine ⟨hgap, η', ?_⟩
      convert hprev using 2
      exact Fin.ext hdiv
    · exact absurd (prevSlot_one_eq_pred σ hprev) hadj
    · refine ⟨⟨2 + 2 * ℓ.val, by omega⟩, ?_⟩
      simp only [scheduleMultiPushdownGraph, scheduleEdge, show 2 + 2 * ℓ.val ≠ 0 by omega,
        ↓reduceDIte]
      have hdiv : (2 + 2 * ℓ.val - 1) / 2 = ℓ.val := by omega
      have hmod : (2 + 2 * ℓ.val - 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      refine ⟨hgap, η', ?_⟩
      convert hprev using 2
      exact Fin.ext hdiv

/-- Exact adjacency characterization of `scheduleMultiPushdownGraph σ`: an edge `(u, v)` is
present if and only if it is a control spine step `u + 1 = v` or an HPV window dependency
`prevSlot σ v ℓ η = some (u, η')`. -/
theorem scheduleMultiPushdownGraph_adj_iff {k q : ℕ} (σ : Schedule k q)
    (u v : Fin q) :
    (scheduleMultiPushdownGraph σ).Adj u v ↔
      u.val + 1 = v.val ∨
        ∃ (ℓ : Fin k) (η η' : Fin 3), prevSlot σ v ℓ η = some (u, η') := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases ha0 : a.val = 0
    · left
      simpa only [scheduleMultiPushdownGraph, scheduleEdge, ha0, ↓reduceDIte] using ha
    · simp only [scheduleMultiPushdownGraph, scheduleEdge, ha0, ↓reduceDIte] at ha
      obtain ⟨-, η', hprev⟩ := ha
      exact Or.inr ⟨_, _, η', hprev⟩
  · rintro (h | ⟨ℓ, η, η', hprev⟩)
    · exact scheduleMultiPushdownGraph_adj_of_succ σ h
    · exact scheduleMultiPushdownGraph_adj_of_prevSlot σ hprev

/-! ### Part 3: `J`-avoiding ancestor cones and the PPST Segregator Theorem -/

/-- The `J`-avoiding ancestor cone of `v` in `G`: `v` together with every `u ∉ J` that can reach
`v` through a path whose vertices before `v` avoid `J`. -/
noncomputable def ancestorsAvoiding {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  insert v ((@Finset.filter (Fin N) (fun u => G.Adj u v ∧ u ∉ J)
    (fun _ => Classical.propDecidable _) univ).biUnion fun u =>
    if _h : u.val < v.val then ancestorsAvoiding G J u else ∅)
termination_by v.val

/-- Defining membership recurrence for `ancestorsAvoiding G J v`: `u` lies in the `J`-avoiding
ancestor cone of `v` if and only if `u = v` or `u` lies in the `J`-avoiding ancestor cone of some
direct predecessor `w ∉ J` of `v`. -/
theorem mem_ancestorsAvoiding_iff {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (u v : Fin N) :
    u ∈ ancestorsAvoiding G J v ↔
      u = v ∨ ∃ w : Fin N, G.Adj w v ∧ w ∉ J ∧ u ∈ ancestorsAvoiding G J w := by
  conv_lhs => rw [ancestorsAvoiding]
  rw [mem_insert, mem_biUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, hw, huw⟩
    obtain ⟨hadj, hwJ⟩ := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hw |>.2
    have hlt : w.val < v.val := G.lt_of_adj hadj
    rw [dite_eq_left hlt] at huw
    exact ⟨w, hadj, hwJ, huw⟩
  · rintro ⟨w, hadj, hwJ, huw⟩
    have hlt : w.val < v.val := G.lt_of_adj hadj
    refine ⟨w, (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨mem_univ _, hadj, hwJ⟩, ?_⟩
    rwa [dite_eq_left hlt]

theorem self_mem_ancestorsAvoiding {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (v : Fin N) : v ∈ ancestorsAvoiding G J v :=
  (mem_ancestorsAvoiding_iff G J v v).mpr (Or.inl rfl)

theorem le_of_mem_ancestorsAvoiding {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) {u v : Fin N} (hu : u ∈ ancestorsAvoiding G J v) : u ≤ v := by
  induction vn : v.val using Nat.strong_induction_on generalizing v u with
  | ind n ih =>
    rcases (mem_ancestorsAvoiding_iff G J u v).mp hu with rfl | ⟨w, hadj, -, huw⟩
    · exact le_rfl
    · have hwv : w < v := G.lt_of_adj hadj
      exact (ih w.val (vn ▸ hwv) huw rfl).trans hwv.le

/-- Closure of `ancestorsAvoiding G J v`: every direct predecessor `u` of any
`w ∈ ancestorsAvoiding G J v` lies in `J` or in `ancestorsAvoiding G J v`. -/
theorem mem_or_mem_ancestorsAvoiding_of_adj {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) {u w v : Fin N}
    (hw : w ∈ ancestorsAvoiding G J v) (huw : G.Adj u w) :
    u ∈ J ∨ u ∈ ancestorsAvoiding G J v := by
  induction vn : v.val using Nat.strong_induction_on generalizing v w with
  | ind n ih =>
    by_cases huJ : u ∈ J
    · exact Or.inl huJ
    · right
      rcases (mem_ancestorsAvoiding_iff G J w v).mp hw with rfl | ⟨w₀, hadj₀, hw₀J, hww₀⟩
      · exact (mem_ancestorsAvoiding_iff G J u w).mpr
          (Or.inr ⟨u, huw, huJ, self_mem_ancestorsAvoiding G J u⟩)
      · have hlt : w₀ < v := G.lt_of_adj hadj₀
        rcases ih w₀.val (vn ▸ hlt) hww₀ huw rfl with huJ' | huw₀
        · exact absurd huJ' huJ
        · exact (mem_ancestorsAvoiding_iff G J u v).mpr (Or.inr ⟨w₀, hadj₀, hw₀J, huw₀⟩)

/-- Bounding `#(ancestorsAvoiding G J v)` for arbitrary `v` from a uniform bound on `u ∉ J`. -/
private theorem card_ancestorsAvoiding_le_of_notMem {r N M : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (hM : ∀ u : Fin N, u ∉ J → #(ancestorsAvoiding G J u) ≤ M)
    (v : Fin N) :
    #(ancestorsAvoiding G J v) ≤ 1 + r * M := by
  let preds : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun u => G.Adj u v ∧ u ∉ J) (fun _ => Classical.propDecidable _) univ
  have hsub_anc : ancestorsAvoiding G J v ⊆
      insert v (preds.biUnion fun u => ancestorsAvoiding G J u) := by
    intro x hx
    rcases (mem_ancestorsAvoiding_iff G J x v).mp hx with rfl | ⟨w, hadj, hwJ, hxw⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨w, (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
          ⟨mem_univ _, hadj, hwJ⟩, hxw⟩)
  refine (card_le_card hsub_anc).trans ((card_insert_le _ _).trans ?_)
  have hpred_card : #preds ≤ r := by
    classical
    have hsub : preds ⊆
        (univ : Finset (Fin r)).biUnion fun a => univ.filter fun u => G.edge a u v := by
      intro u hu
      obtain ⟨a, ha⟩ := ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hu).2.1
      exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    have h1 (a : Fin r) : #(univ.filter fun u : Fin N => G.edge a u v) ≤ 1 :=
      card_le_one.mpr fun u₁ h₁ u₂ h₂ =>
        G.inDeg_le_one a u₁ u₂ v (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    calc ∑ a : Fin r, #(univ.filter fun u : Fin N => G.edge a u v)
        ≤ ∑ _a : Fin r, 1 := sum_le_sum fun a _ => h1 a
      _ = r := by simp
  have hbi_le : #(preds.biUnion fun u => ancestorsAvoiding G J u) ≤ r * M := by
    refine (card_biUnion_le).trans ?_
    calc ∑ u ∈ preds, #(ancestorsAvoiding G J u)
        ≤ ∑ _u ∈ preds, M := sum_le_sum fun u hu =>
            hM u ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hu).2.2
      _ = #preds * M := by simp
      _ ≤ r * M := Nat.mul_le_mul_right M hpred_card
  omega

/-! #### Tower of block-count exponents for the PPST proof -/

/-- Backward exponent recurrence: `c_t = 0`, `c_i = K * (2 ^ c_{i+1} + 1)` (written forward in
step count `d = t - i`). -/
private def ppstExp (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => K * (2 ^ ppstExp K d + 1)

private theorem ppstExp_strictMono {K : ℕ} (hK : 1 ≤ K) : StrictMono (ppstExp K) :=
  strictMono_nat_of_lt_succ fun d => by
    simp only [ppstExp]
    have h1 : ppstExp K d < 2 ^ ppstExp K d := Nat.lt_two_pow_self
    have h2 : 2 ^ ppstExp K d + 1 ≤ K * (2 ^ ppstExp K d + 1) :=
      Nat.le_mul_of_pos_left _ hK
    omega

private theorem three_mul_add_two_le_two_pow (K : ℕ) (hK : 1 ≤ K) :
    3 * K + 2 ≤ 2 ^ (K + 2) := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K hK ih =>
    rw [show K + 1 + 2 = (K + 2) + 1 by omega, pow_succ]
    omega

/-- Upper bound `ppstExp K d ≤ Nat.twoTower (d + Nat.logStar (K + 2))` for `K ≥ 1`. -/
private theorem ppstExp_le_twoTower {K : ℕ} (hK : 1 ≤ K) (d : ℕ) :
    ppstExp K d + K + 2 ≤ Nat.twoTower (d + Nat.logStar (K + 2)) := by
  induction d with
  | zero =>
    simp only [ppstExp, zero_add]
    exact Nat.le_twoTower_logStar (K + 2)
  | succ d ih =>
    rw [show d + 1 + Nat.logStar (K + 2) = (d + Nat.logStar (K + 2)) + 1 by omega,
      Nat.twoTower_succ]
    have h1 : ppstExp K (d + 1) + K + 2 ≤ (3 * K + 2) * 2 ^ ppstExp K d := by
      simp only [ppstExp]
      have hpos : 1 ≤ 2 ^ ppstExp K d := Nat.one_le_two_pow
      nlinarith
    have h2 : (3 * K + 2) * 2 ^ ppstExp K d ≤ 2 ^ (ppstExp K d + K + 2) := by
      rw [Nat.add_assoc, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (three_mul_add_two_le_two_pow K hK)
    exact (h1.trans h2).trans (Nat.pow_le_pow_right Nat.one_lt_two.le ih)

/-- Geometric-sum bound for depth-`k` in-degree-`≤ D` trees in a DAG. -/
private theorem card_reachable_blocks_le {M D : ℕ} (R : Fin M → Fin M → Prop) [DecidableRel R]
    (hindeg : ∀ b, #(univ.filter fun a => R a b) ≤ D)
    (level : Fin M → ℕ) (hlev : ∀ a b, R a b → level a < level b)
    (b₀ : Fin M) :
    ∃ S : Finset (Fin M), b₀ ∈ S ∧ (∀ b ∈ S, ∀ a, R a b → a ∈ S) ∧
      #S ≤ (D + 1) ^ (level b₀) := by
  classical
  induction lv : level b₀ using Nat.strong_induction_on generalizing b₀ with
  | ind l ih =>
    let preds := univ.filter fun a : Fin M => R a b₀
    have hchoose : ∀ a : Fin M, a ∈ preds →
        ∃ Sa : Finset (Fin M), a ∈ Sa ∧ (∀ b ∈ Sa, ∀ c, R c b → c ∈ Sa) ∧
          #Sa ≤ (D + 1) ^ level a := by
      intro a ha
      have hRa : R a b₀ := (mem_filter.mp ha).2
      exact ih (level a) (lv ▸ hlev a b₀ hRa) a rfl
    choose f hf_mem hf_cl hf_card using hchoose
    let S : Finset (Fin M) := insert b₀ (preds.attach.biUnion fun a => f a.val a.property)
    refine ⟨S, mem_insert_self _ _, fun b hb c hcb => ?_, ?_⟩
    · rcases mem_insert.mp hb with rfl | hbi
      · have hc_pred : c ∈ preds := mem_filter.mpr ⟨mem_univ _, hcb⟩
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨⟨c, hc_pred⟩, mem_attach _ _, hf_mem c hc_pred⟩)
      · obtain ⟨a, -, hba⟩ := mem_biUnion.mp hbi
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨a, mem_attach _ _,
            hf_cl a.val a.property b hba c hcb⟩)
    · refine (card_insert_le _ _).trans ?_
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · have hemp : preds = ∅ := by
          rw [filter_eq_empty_iff]
          intro a _ hRa
          have := hlev a b₀ hRa
          omega
        have hbi0 : (preds.attach.biUnion fun a => f a.val a.property) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨⟨a, ha⟩, -, -⟩ := mem_biUnion.mp hx
          rw [hemp] at ha
          exact notMem_empty _ ha
        simp [hbi0]
      · have hbi : #(preds.attach.biUnion fun a => f a.val a.property) ≤ D * (D + 1) ^ (l - 1) := by
          refine (card_biUnion_le).trans ?_
          have hsum : ∑ a ∈ preds.attach, #(f a.val a.property) ≤
              ∑ _a ∈ preds.attach, (D + 1) ^ (l - 1) := by
            refine sum_le_sum fun a _ => (hf_card a.val a.property).trans ?_
            have hlt : level a.val < l := lv ▸ hlev a.val b₀ (mem_filter.mp a.property).2
            exact Nat.pow_le_pow_right (Nat.succ_pos D) (by omega)
          refine hsum.trans ?_
          rw [sum_const, card_attach, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hindeg b₀)
        have hpow : (D + 1) ^ l = D * (D + 1) ^ (l - 1) + (D + 1) ^ (l - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hlpos]
          rw [pow_succ', Nat.add_mul, one_mul]
        have h1 : 1 ≤ (D + 1) ^ (l - 1) := Nat.one_le_pow _ _ (Nat.succ_pos D)
        omega

private def condensedAdj {r N : ℕ} (G : MultiPushdownGraph r N) (m s : ℕ)
    (p q : Fin m) : Prop :=
  p < q ∧ ∃ u v : Fin N, u.val / s = p.val ∧ v.val / s = q.val ∧ G.Adj u v

open Classical in
private lemma card_condensed_highIndeg_le {r N m s D : ℕ} (G : MultiPushdownGraph r N) :
    #(univ.filter fun q : Fin m =>
      D < #(univ.filter fun p : Fin m => condensedAdj G m s p q)) * D ≤ 2 * r * m := by
  let Ra (a : Fin r) (p q : Fin m) : Prop :=
    p < q ∧ ∃ u v : Fin N, u.val / s = p.val ∧ v.val / s = q.val ∧ G.edge a u v
  have hR_card : #(univ.filter fun pq : Fin m × Fin m => condensedAdj G m s pq.1 pq.2) ≤
      2 * r * m := by
    have hsub : (univ.filter fun pq : Fin m × Fin m => condensedAdj G m s pq.1 pq.2) ⊆
        univ.biUnion fun a : Fin r => univ.filter fun pq : Fin m × Fin m => Ra a pq.1 pq.2 := by
      intro pq hpq
      obtain ⟨hlt, u, v, hu, hv, a, ha⟩ := (mem_filter.mp hpq).2
      exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt, u, v, hu, hv, ha⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ a : Fin r, #(univ.filter fun pq : Fin m × Fin m => Ra a pq.1 pq.2)
        ≤ ∑ _a : Fin r, (2 * m) := sum_le_sum fun a _ =>
          card_edges_nonCrossing_le (Ra a) (isNonCrossing_condense (G.nonCrossing a))
      _ = 2 * r * m := by simp [Nat.mul_assoc, Nat.mul_left_comm]
  let highBlks := univ.filter fun q : Fin m =>
    D < #(univ.filter fun p : Fin m => condensedAdj G m s p q)
  have hsum_eq : ∑ q ∈ highBlks, #(univ.filter fun p : Fin m => condensedAdj G m s p q) =
      #(highBlks.biUnion fun q => (univ.filter fun p : Fin m => condensedAdj G m s p q).image
        fun p => (p, q)) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun _ _ => (card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1).symm
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro pq h1 h2
      obtain ⟨_, -, rfl⟩ := mem_image.mp h1
      obtain ⟨_, -, h2'⟩ := mem_image.mp h2
      exact hne (Prod.mk.inj h2').2.symm
  have hbi_le : #(highBlks.biUnion fun q =>
      (univ.filter fun p : Fin m => condensedAdj G m s p q).image fun p => (p, q)) ≤
      #(univ.filter fun pq : Fin m × Fin m => condensedAdj G m s pq.1 pq.2) := by
    refine card_le_card fun pq hpq => ?_
    obtain ⟨_, -, hpq'⟩ := mem_biUnion.mp hpq
    obtain ⟨_, hp, rfl⟩ := mem_image.mp hpq'
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  calc #highBlks * D = ∑ _q ∈ highBlks, D := by simp
    _ ≤ ∑ q ∈ highBlks, #(univ.filter fun p : Fin m => condensedAdj G m s p q) :=
        sum_le_sum fun q hq => (mem_filter.mp hq).2.le
    _ ≤ 2 * r * m := by rw [hsum_eq]; exact hbi_le.trans hR_card

open Classical in
private lemma exists_sparse_level_edges {r N t : ℕ} (ht : 1 ≤ t) (G : MultiPushdownGraph r N)
    (s : ℕ → ℕ) (hdvd : ∀ i j, i < j → s (i + 1) ∣ s j) :
    ∃ iStar : Fin t,
      #(univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧
          p.1.val / s iStar.val < p.2.val / s iStar.val ∧
          p.1.val / s (iStar.val + 1) = p.2.val / s (iStar.val + 1)) ≤ r * N / t := by
  let F (i : Fin t) : Finset (Fin N × Fin N) :=
    univ.filter fun p => G.Adj p.1 p.2 ∧ p.1.val / s i.val < p.2.val / s i.val ∧
      p.1.val / s (i.val + 1) = p.2.val / s (i.val + 1)
  have hF_disj : Set.PairwiseDisjoint (univ : Finset (Fin t)) F := by
    have hlt_disj (i j : Fin t) (hlt : i.val < j.val) : Disjoint (F i) (F j) := by
      rw [disjoint_left]
      intro p hpi hpj
      have h1 := (mem_filter.mp hpi).2
      have h2 := (mem_filter.mp hpj).2
      obtain ⟨q, hq⟩ := hdvd i.val j.val hlt
      have heq : p.1.val / s j.val = p.2.val / s j.val := by
        rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1.2.2]
      omega
    intro i _ j _ hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hlt_disj i j hlt
    · exact (hlt_disj j i hlt).symm
  have hsum_F : ∑ i : Fin t, #(F i) ≤ r * N := by
    rw [← card_biUnion hF_disj]
    refine (card_le_card fun p hp => ?_).trans G.card_edges_le
    obtain ⟨_, -, hpi⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpi).2.1⟩
  by_contra hall
  push Not at hall
  have hsum_ge : t * (r * N / t + 1) ≤ ∑ i : Fin t, #(F i) :=
    (by simp : t * (r * N / t + 1) = ∑ _i : Fin t, (r * N / t + 1)).trans_le
      (sum_le_sum fun i _ => hall i)
  have := Nat.div_add_mod (r * N) t
  have := Nat.mod_lt (r * N) (by omega : 0 < t)
  nlinarith

open Classical in
private lemma card_ancestorsAvoiding_block_bound {r N m₀ m₁ s₀ s₁ D : ℕ}
    (G : MultiPushdownGraph r N) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hdvd : s₀ ∣ s₁)
    (hm_mul : m₀ * s₀ = m₁ * s₁) (hdiv : ∀ u : Fin N, u.val / s₀ < m₀)
    {J : Finset (Fin N)}
    (hJ_edge : ∀ u v : Fin N, G.Adj u v → u.val / s₀ < v.val / s₀ →
      u.val / s₁ = v.val / s₁ → v ∈ J)
    (hJ_high : ∀ v : Fin N,
      D < #(univ.filter fun p : Fin m₀ => condensedAdj G m₀ s₀ p ⟨v.val / s₀, hdiv v⟩) → v ∈ J)
    {u : Fin N} (huJ : u ∉ J) :
    #(ancestorsAvoiding G J u) ≤ (D + 1) ^ m₁ * s₀ := by
  let highBlks : Finset (Fin m₀) :=
    univ.filter fun q => D < #(univ.filter fun p : Fin m₀ => condensedAdj G m₀ s₀ p q)
  let lev (q : Fin m₀) : ℕ := (q.val * s₀) / s₁
  let R_good (p q : Fin m₀) : Prop := q ∉ highBlks ∧ condensedAdj G m₀ s₀ p q ∧ lev p < lev q
  have hR_good_indeg (q : Fin m₀) : #(univ.filter fun p : Fin m₀ => R_good p q) ≤ D := by
    by_cases hq : q ∈ highBlks
    · have hemp : (univ.filter fun p : Fin m₀ => R_good p q) = ∅ :=
        filter_eq_empty_iff.mpr fun _ _ h => h.1 hq
      simp [hemp]
    · have hnot : ¬ (D < #(univ.filter fun p : Fin m₀ => condensedAdj G m₀ s₀ p q)) :=
        fun hgt => hq (mem_filter.mpr ⟨mem_univ _, hgt⟩)
      exact (card_le_card fun p hp =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2.1⟩).trans (Nat.le_of_not_lt hnot)
  have hlev_lt (q : Fin m₀) : lev q < m₁ := by
    dsimp only [lev]
    rw [Nat.div_lt_iff_lt_mul hs₁, ← hm_mul]
    exact Nat.mul_lt_mul_of_pos_right q.isLt hs₀
  have hlev_eq (w : Fin N) : lev ⟨w.val / s₀, hdiv w⟩ = w.val / s₁ := by
    obtain ⟨q, hq⟩ := hdvd
    dsimp only [lev]
    rw [hq, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hs₀, ← Nat.div_div_eq_div_mul]
  let b₀ : Fin m₀ := ⟨u.val / s₀, hdiv u⟩
  obtain ⟨S_blk, hb₀_mem, hS_cl, hS_card⟩ :=
    card_reachable_blocks_le R_good hR_good_indeg lev (fun _ _ h => h.2.2) b₀
  have hgen_anc : ∀ (n : ℕ) (v : Fin N), v.val = n → v ∉ J →
      (⟨v.val / s₀, hdiv v⟩ : Fin m₀) ∈ S_blk →
      ∀ w ∈ ancestorsAvoiding G J v, (⟨w.val / s₀, hdiv w⟩ : Fin m₀) ∈ S_blk := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v vn hvJ hvS w hw
      rcases (mem_ancestorsAvoiding_iff G J w v).mp hw with rfl | ⟨w', hadj, hw'J, hww'⟩
      · exact hvS
      · have hlt : w' < v := G.lt_of_adj hadj
        have hw'S : (⟨w'.val / s₀, hdiv w'⟩ : Fin m₀) ∈ S_blk := by
          by_cases hsame : w'.val / s₀ = v.val / s₀
          · convert hvS using 1
            exact Fin.ext hsame
          · have hdiv_lt : w'.val / s₀ < v.val / s₀ := by
              have := Nat.div_le_div_right (c := s₀) hlt.le
              omega
            have hv_notHigh : (⟨v.val / s₀, hdiv v⟩ : Fin m₀) ∉ highBlks := fun h =>
              hvJ (hJ_high v (mem_filter.mp h).2)
            have hnext_lt : w'.val / s₁ < v.val / s₁ := by
              have := Nat.div_le_div_right (c := s₁) hlt.le
              by_contra hge
              exact hvJ (hJ_edge w' v hadj hdiv_lt (by omega))
            refine hS_cl _ hvS _ ⟨hv_notHigh, ⟨Fin.lt_def.mpr hdiv_lt, w', v, rfl, rfl, hadj⟩, ?_⟩
            rw [hlev_eq w', hlev_eq v]
            exact hnext_lt
        exact ih w'.val (vn ▸ hlt) w' rfl hw'J hw'S w hww'
  have hanc_sub : ancestorsAvoiding G J u ⊆ S_blk.biUnion fun q =>
      univ.filter fun w : Fin N => w.val / s₀ = q.val := fun w hw =>
    mem_biUnion.mpr ⟨⟨w.val / s₀, hdiv w⟩, hgen_anc u.val u rfl huJ hb₀_mem w hw,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have h1 : #(ancestorsAvoiding G J u) ≤ #S_blk * s₀ := by
    refine (card_le_card hanc_sub).trans (card_biUnion_le.trans ?_)
    calc ∑ q ∈ S_blk, #(univ.filter fun w : Fin N => w.val / s₀ = q.val)
        ≤ ∑ _q ∈ S_blk, s₀ := sum_le_sum fun q _ => Fin.card_filter_div_eq_le hs₀ q.val
      _ = #S_blk * s₀ := by simp
  exact h1.trans (Nat.mul_le_mul_right _
    (hS_card.trans (Nat.pow_le_pow_right (Nat.succ_pos D) (hlev_lt b₀).le)))

open Classical in
/-- **PPST Segregator Theorem (explicit parameter form):**
for any `G : MultiPushdownGraph r N` (`1 ≤ r`, `1 ≤ N`) and parameter `t ≥ 1` with
`ppstExp (Nat.size t + Nat.size (4 * r * t + 1) + 2) t ≤ Nat.size (N - 1)` (so the `t`-level
nested power-of-two block tower fits inside `2 ^ E ≤ 2 * N`), there exists a segregator
`J : Finset (Fin N)` containing `⟨N - 1, _⟩` such that:
1. `#J ≤ (r + 1) * N / t + 2`, and
2. `∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + r * (2 * N / t)`. -/
private theorem exists_segregator_multiPushdown {r N t : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (ht : 1 ≤ t)
    (G : MultiPushdownGraph r N)
    (hfit : ppstExp (Nat.size t + Nat.size (4 * r * t + 1) + 2) t ≤ Nat.size (N - 1)) :
    ∃ J : Finset (Fin N),
      ⟨N - 1, by omega⟩ ∈ J ∧
      #J ≤ (r + 1) * N / t + 2 ∧
      ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + r * (2 * N / t) := by
  let E : ℕ := Nat.size (N - 1)
  have hN_le_2E : N ≤ 2 ^ E := by
    have hlt := Nat.lt_size_self (N - 1)
    change N ≤ 2 ^ (N - 1).size
    omega
  have h2E_le : 2 ^ E ≤ 2 * N := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp [E]
    · have hpos : 0 < E := Nat.size_pos.mpr (by omega)
      have hlt : 2 ^ (E - 1) ≤ N - 1 := Nat.lt_size.mp (by omega)
      rw [show E = (E - 1) + 1 by omega, pow_succ]
      omega
  let D : ℕ := 4 * r * t
  let K : ℕ := Nat.size t + Nat.size (D + 1) + 2
  have hK_pos : 1 ≤ K := Nat.le_add_left 1 _
  let c (i : ℕ) : ℕ := ppstExp K (t - i)
  have hc_le_E (i : ℕ) : c i ≤ E :=
    ((ppstExp_strictMono hK_pos).monotone (Nat.sub_le t i)).trans hfit
  let m (i : ℕ) : ℕ := 2 ^ c i
  let s (i : ℕ) : ℕ := 2 ^ (E - c i)
  have hs_pos (i : ℕ) : 0 < s i := Nat.two_pow_pos _
  have hm_mul_s (i : ℕ) : m i * s i = 2 ^ E :=
    (pow_add 2 _ _).symm.trans (congrArg (2 ^ ·) (Nat.add_sub_cancel' (hc_le_E i)))
  have hdiv_lt_m (i : ℕ) (u : Fin N) : u.val / s i < m i :=
    (Nat.div_lt_iff_lt_mul (hs_pos i)).mpr (hm_mul_s i ▸ u.isLt.trans_le hN_le_2E)
  have hs_dvd (i j : ℕ) (hij : i ≤ j) : s i ∣ s j :=
    Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left ((ppstExp_strictMono hK_pos).monotone (by omega)) E)
  obtain ⟨iStar, hiStar⟩ := exists_sparse_level_edges ht G s fun i j hij => hs_dvd (i + 1) j hij
  let F_star : Finset (Fin N × Fin N) := univ.filter fun p =>
    G.Adj p.1 p.2 ∧ p.1.val / s iStar.val < p.2.val / s iStar.val ∧
      p.1.val / s (iStar.val + 1) = p.2.val / s (iStar.val + 1)
  let highBlks : Finset (Fin (m iStar.val)) := univ.filter fun q =>
    D < #(univ.filter fun p : Fin (m iStar.val) => condensedAdj G (m iStar.val) (s iStar.val) p q)
  let J₁ : Finset (Fin N) := F_star.image Prod.snd
  let J₂ : Finset (Fin N) := univ.filter fun v : Fin N =>
    (⟨v.val / s iStar.val, hdiv_lt_m iStar.val v⟩ : Fin (m iStar.val)) ∈ highBlks
  let J : Finset (Fin N) := insert ⟨N - 1, by omega⟩ (J₁ ∪ J₂)
  have hJ₂_card : #J₂ ≤ N / t := by
    have hJ₂_sub : J₂ ⊆ highBlks.biUnion fun q =>
        univ.filter fun v : Fin N => v.val / s iStar.val = q.val := fun v hv =>
      mem_biUnion.mpr ⟨⟨v.val / s iStar.val, hdiv_lt_m iStar.val v⟩, (mem_filter.mp hv).2,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hle : #J₂ ≤ #highBlks * s iStar.val :=
      (card_le_card hJ₂_sub).trans (card_biUnion_le.trans
        ((sum_le_sum fun q _ =>
          Fin.card_filter_div_eq_le (hs_pos _) q.val).trans (by simp)))
    have hJ₂_mul : #J₂ * t * (4 * r) ≤ N * (4 * r) := calc
      #J₂ * t * (4 * r) = #J₂ * D := by dsimp only [D]; ring
      _ ≤ (#highBlks * D) * s iStar.val :=
          (Nat.mul_le_mul_right D hle).trans_eq (by ring)
      _ ≤ (2 * r * m iStar.val) * s iStar.val :=
          Nat.mul_le_mul_right _ (card_condensed_highIndeg_le G)
      _ = 2 * r * (m iStar.val * s iStar.val) := by ring
      _ ≤ 2 * r * (2 * N) := hm_mul_s iStar.val ▸ Nat.mul_le_mul_left _ h2E_le
      _ = N * (4 * r) := by ring
    exact (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
      (Nat.le_of_mul_le_mul_right hJ₂_mul (by omega : 0 < 4 * r))
  have hJ_card : #J ≤ (r + 1) * N / t + 2 := by
    have h1 : #J ≤ #J₁ + #J₂ + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le J₁ J₂) 1)
    have hJ₁_card : #J₁ ≤ r * N / t := card_image_le.trans hiStar
    have hadd := Nat.div_add_div_le_add_div (x := r * N) (y := N) (z := t)
    rw [show r * N + N = (r + 1) * N by ring] at hadd
    omega
  have hm_ge : t * (D + 1) ^ m (iStar.val + 1) ≤ m iStar.val := by
    have hc_eq : c iStar.val = K * (m (iStar.val + 1) + 1) := by
      change ppstExp K (t - iStar.val) = K * (2 ^ ppstExp K (t - (iStar.val + 1)) + 1)
      rw [show t - iStar.val = (t - (iStar.val + 1)) + 1 by omega, ppstExp]
    have hexp_le : Nat.size t + Nat.size (D + 1) * m (iStar.val + 1) ≤ c iStar.val := by
      rw [hc_eq, Nat.mul_add, mul_one]
      have h3 := Nat.mul_le_mul_right (m (iStar.val + 1))
        (by dsimp only [K]; omega : Nat.size (D + 1) ≤ K)
      dsimp only [K] at h3 ⊢
      omega
    calc t * (D + 1) ^ m (iStar.val + 1)
        ≤ 2 ^ Nat.size t * (2 ^ Nat.size (D + 1)) ^ m (iStar.val + 1) :=
          Nat.mul_le_mul (Nat.lt_size_self t).le (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
      _ = 2 ^ (Nat.size t + Nat.size (D + 1) * m (iStar.val + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ m iStar.val := Nat.pow_le_pow_right Nat.one_lt_two.le hexp_le
  suffices hanc_notMem : ∀ u : Fin N, u ∉ J → #(ancestorsAvoiding G J u) ≤ 2 * N / t from
    ⟨J, mem_insert_self _ _, hJ_card, card_ancestorsAvoiding_le_of_notMem G J hanc_notMem⟩
  intro u huJ
  have hanc_le := card_ancestorsAvoiding_block_bound (J := J) G (hs_pos iStar.val)
    (hs_pos (iStar.val + 1)) (hs_dvd iStar.val (iStar.val + 1) (Nat.le_succ _))
    ((hm_mul_s iStar.val).trans (hm_mul_s (iStar.val + 1)).symm) (hdiv_lt_m iStar.val)
    (fun a b hab h1 h2 => mem_insert_of_mem (mem_union_left J₂
      (mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab, h1, h2⟩, rfl⟩)))
    (fun v hv => mem_insert_of_mem (mem_union_right J₁
      (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hv⟩⟩))) huJ
  rw [Nat.le_div_iff_mul_le (by omega : 0 < t)]
  calc #(ancestorsAvoiding G J u) * t
      ≤ (t * (D + 1) ^ m (iStar.val + 1)) * s iStar.val :=
        (Nat.mul_le_mul_right t hanc_le).trans_eq (by ring)
    _ ≤ m iStar.val * s iStar.val := Nat.mul_le_mul_right _ hm_ge
    _ ≤ 2 * N := hm_mul_s iStar.val ▸ h2E_le

private theorem logStar_mul_le (a b : ℕ) :
    Nat.logStar (a * b) ≤ Nat.logStar a + Nat.logStar b + 2 := by
  let k := max (Nat.logStar a) (Nat.logStar b)
  have ha : a ≤ Nat.twoTower k :=
    (Nat.le_twoTower_logStar a).trans (Nat.twoTower_monotone (le_max_left _ _))
  have hb : b ≤ Nat.twoTower k :=
    (Nat.le_twoTower_logStar b).trans (Nat.twoTower_monotone (le_max_right _ _))
  have h2x (x : ℕ) (hx : 1 ≤ x) : 2 * x ≤ 2 ^ x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hx : 1 ≤ Nat.twoTower k := Nat.twoTower_pos k
  have hsq : Nat.twoTower k * Nat.twoTower k ≤ Nat.twoTower (k + 2) := by
    calc Nat.twoTower k * Nat.twoTower k
        ≤ 2 ^ Nat.twoTower k * 2 ^ Nat.twoTower k :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * Nat.twoTower k) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 ^ Nat.twoTower k) := Nat.pow_le_pow_right Nat.two_pos (h2x _ hx)
      _ = Nat.twoTower (k + 2) := rfl
  have hle : Nat.logStar (a * b) ≤ k + 2 :=
    Nat.logStar_le_iff.mpr ((Nat.mul_le_mul ha hb).trans hsq)
  omega

/-- **PPST Segregator Theorem (asymptotic `Nat.logStar` form):**
for every `r : ℕ`, there exists `N₀ ≥ 1` such that every `G : MultiPushdownGraph r N` with `N ≥ N₀`
admits a segregator `J : Finset (Fin N)` containing `⟨N - 1, _⟩` with
`#J ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) + 2` and
`∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * r * N / (Nat.logStar N + 1)`. -/
theorem exists_segregator_multiPushdown_logStar {r : ℕ} :
    ∃ N₀ : ℕ, ∃ hN₀ : 1 ≤ N₀, ∀ (N : ℕ) (hN : N₀ ≤ N) (G : MultiPushdownGraph r N),
      ∃ J : Finset (Fin N),
        ⟨N - 1, by omega⟩ ∈ J ∧
        #J ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) + 2 ∧
        ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * r * N / (Nat.logStar N + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, le_rfl, fun N hN G =>
      ⟨{⟨N - 1, by omega⟩}, mem_singleton_self _, by simp, fun v => ?_⟩⟩
    simpa using card_ancestorsAvoiding_le_of_notMem G {⟨N - 1, by omega⟩}
      (M := N) (fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin N)) v
  let C_r : ℕ := Nat.logStar (16 * r + 16) + 12
  refine ⟨Nat.twoTower (4 * C_r + 16) + 2, by omega, fun N hN G => ?_⟩
  have hN_pos : 1 ≤ N := by omega
  have hls_ge : 4 * C_r + 16 ≤ Nat.logStar N := by
    rw [← Nat.logStar_twoTower (4 * C_r + 16)]
    exact Nat.logStar_mono (by omega)
  let t : ℕ := Nat.logStar N / 4
  have ht_ge : C_r + 4 ≤ t := by dsimp only [t]; omega
  have ht_pos : 1 ≤ t := by omega
  let K : ℕ := Nat.size t + Nat.size (4 * r * t + 1) + 2
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  -- Bound `K + 2 ≤ (16 * r + 16) * t` (since `Nat.size m ≤ m`).
  have hK_le : K + 2 ≤ (16 * r + 16) * t := by
    have h1 : Nat.size t ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
    have h2 : Nat.size (4 * r * t + 1) ≤ 4 * r * t + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [K]
    nlinarith
  have hlsK : Nat.logStar (K + 2) ≤ t + C_r := by
    have h1 := (Nat.logStar_mono hK_le).trans (logStar_mul_le (16 * r + 16) t)
    have h2 : Nat.logStar t ≤ t := Nat.logStar_le_self t
    dsimp only [C_r]
    omega
  -- Check `t + Nat.logStar (K + 2) + 2 ≤ Nat.logStar N`.
  have hsum_ls : t + Nat.logStar (K + 2) + 2 ≤ Nat.logStar N := by
    dsimp only [t] at hlsK ⊢
    omega
  -- Hence `Nat.twoTower (t + Nat.logStar (K + 2)) ≤ Nat.size (N - 1)`.
  have htower_le_size : Nat.twoTower (t + Nat.logStar (K + 2)) ≤ Nat.size (N - 1) := by
    have h1 : Nat.twoTower (t + Nat.logStar (K + 2) + 1) < N :=
      not_le.mp fun hle => by
        have := Nat.logStar_le_iff.mpr hle
        omega
    have h2 : 2 ^ Nat.twoTower (t + Nat.logStar (K + 2)) ≤ N - 1 := by
      rw [Nat.twoTower_succ] at h1; omega
    have h3 : Nat.twoTower (t + Nat.logStar (K + 2)) < Nat.size (N - 1) :=
      Nat.lt_size.mpr h2
    omega
  have hfit : ppstExp K t ≤ Nat.size (N - 1) := by
    have h1 := ppstExp_le_twoTower hK_pos t
    omega
  obtain ⟨J, hlast, hJ_card, hanc⟩ := exists_segregator_multiPushdown hr hN_pos ht_pos G hfit
  have h8t : Nat.logStar N + 1 ≤ 8 * t := by dsimp only [t]; omega
  refine ⟨J, hlast, hJ_card.trans ?_, fun v => (hanc v).trans ?_⟩
  · have hdiv : (r + 1) * N / t ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
      calc (r + 1) * N / t * (Nat.logStar N + 1)
          ≤ (r + 1) * N / t * (8 * t) := Nat.mul_le_mul_left _ h8t
        _ = 8 * ((r + 1) * N / t * t) := by ring
        _ ≤ 8 * ((r + 1) * N) := Nat.mul_le_mul_left 8 (Nat.div_mul_le_self _ _)
        _ = 8 * (r + 1) * N := by ring
    omega
  · have hdiv : r * (2 * N / t) ≤ 16 * r * N / (Nat.logStar N + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
      calc r * (2 * N / t) * (Nat.logStar N + 1)
          ≤ r * (2 * N / t) * (8 * t) := Nat.mul_le_mul_left _ h8t
        _ = 8 * r * (2 * N / t * t) := by ring
        _ ≤ 8 * r * (2 * N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ = 16 * r * N := by ring
    omega

end Cslib.Complexity.PPST
