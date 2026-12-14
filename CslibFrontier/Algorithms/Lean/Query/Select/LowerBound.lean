/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Select.LowerBound.Certificate
public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import CslibFrontier.Algorithms.Lean.Query.Select.MinMax.Basic
public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.Bounds.DistinctInputs
import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.Adversary
import CslibFrontier.Foundations.Relation.TopologicalOrder
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Order

/-!
# Comparison lower bounds for general-rank selection

Two worst-case comparison lower bounds for selecting an element of zero-based rank `k` (`0 ≤ k < n`)
from `n` distinct keys in cslib's comparison-query model `FreeM (LEQuery α)`:

* **Adversary lower bound** (`Cslib.Query.SelectsRankOn.exists_adversary_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_adversary_le_countQueries`): some linear order forces at least
  `n - 1 + min k (n - 1 - k)` comparisons (following the crucial/non-crucial adversary of
  [BlumFloydPrattRivestTarjan1973] and [Knuth1998], Section 5.3.3). For median selection
  (`k = (n - 1) / 2` or `k = n / 2`), this yields `n - 1 + (n - 1) / 2 = ⌊3(n - 1)/2⌋`
  comparisons (`Cslib.Query.IsRankSelectAlg.lowerBound_median_adversary_infinite`).
* **Fussenegger–Gabow counting lower bound**
  (`Cslib.Query.SelectsRankOn.exists_fusseneggerGabow_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_fusseneggerGabow_le_countQueries`): some linear order forces
  at least
  `max (k + ⌈log₂ (n.choose (k + 1))⌉) (n - 1 - k + ⌈log₂ (n.choose k)⌉)`
  comparisons ([FusseneggerGabow1979]). This unifies the `n - 1` minimum bound (`k = 0`),
  Kislitsyn's `n + ⌈log₂ n⌉ - 2` second-minimum bound (`k = 1`), and the exact 6-comparison lower
  bound for selecting the median of five distinct keys (`n = 5, k = 2`), showing that
  `Cslib.Query.medianFive` is optimal
  (`Cslib.Query.SelectsRankOn.exists_medianFive_countQueries_le`).

Both proofs allow arbitrary `LEQuery` comparisons, including self-comparisons and queries involving
keys outside the input list, by placing all keys outside the input strictly above the input keys.

Sharpening the median lower bound beyond `(3/2) n` to the `2n - o(n)` bound of [BentJohn1985]
remains open under issue #3279.

## Main results

* `Cslib.Query.select_isRankSelectAlg`, `Cslib.Query.IsMinAlg.toIsRankSelectAlg`,
  `Cslib.Query.IsSecondMinAlg.toIsRankSelectAlg`, `Cslib.Query.medianFive_selectsRankOn`: bridges
  from existing selection algorithms and specifications.
* `Cslib.Query.SelectsRankOn.exists_adversary_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_adversary_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.lowerBound_adversary_infinite`,
  `Cslib.Query.IsRankSelectAlg.lowerBound_median_adversary_infinite`: the
  `n - 1 + min k (n - 1 - k)` adversary lower bound.
* `Cslib.Query.SelectsRankOn.exists_fusseneggerGabow_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.exists_fusseneggerGabow_le_countQueries`,
  `Cslib.Query.IsRankSelectAlg.lowerBound_fusseneggerGabow_infinite`: the Fussenegger–Gabow
  information-theoretic and crucial-comparison lower bound.
* `Cslib.Query.SelectsRankOn.exists_medianFive_countQueries_le`: `medianFive` attains the exact
  6-comparison lower bound on every five distinct keys.

## References

* [M. Blum, R. W. Floyd, V. Pratt, R. L. Rivest and R. E. Tarjan, *Time bounds for
  selection*][BlumFloydPrattRivestTarjan1973].
* [F. Fussenegger and H. N. Gabow, *A Counting Approach to Lower Bounds for Selection
  Problems*][FusseneggerGabow1979].
* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*][Knuth1998],
  Section 5.3.3.
* [S. W. Bent and J. W. John, *Finding the median requires 2n comparisons*][BentJohn1985].
-/

public section

namespace Cslib.Query

variable {α : Type}

/-! ## Bridges to existing selection algorithms and specifications -/

/-- `Cslib.Query.select` instantiated with any rank function meets `IsRankSelectAlg`. -/
theorem select_isRankSelectAlg (rank : ℕ → ℕ) :
    IsRankSelectAlg (α := α) rank (fun xs => select (rank xs.length) xs) where
  correct _ _ hk r _ _ oracle horacle := select_isOrderStatistic r oracle horacle hk

/-- Any correct minimum algorithm is a correct rank-`0` selection algorithm. -/
theorem IsMinAlg.toIsRankSelectAlg {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsMinAlg alg) : IsRankSelectAlg (fun _ => 0) alg where
  correct xs _ hk r _ _ oracle horacle := by
    obtain ⟨m, hm, hmem, hmin⟩ := halg.correct r oracle horacle xs (List.ne_nil_of_length_pos hk)
    refine ⟨m, hm, hmem, ?_, ?_⟩
    · rw [List.countP_eq_zero.mpr fun x hx => by simp [hmin x hx]]
    · exact List.countP_pos_iff.mpr ⟨m, hmem, by simp [hmin m hmem]⟩

/-- Any correct second-minimum algorithm is a correct rank-`1` selection algorithm. -/
theorem IsSecondMinAlg.toIsRankSelectAlg {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsSecondMinAlg alg) : IsRankSelectAlg (fun _ => 1) alg where
  correct xs hxs hk r _ _ oracle horacle := halg.correct r oracle horacle xs hxs (by omega)

/-- `medianFive` selects the rank-`2` order statistic of its five inputs against every linear
order. -/
theorem medianFive_selectsRankOn (x : Fin 5 → α) :
    SelectsRankOn [x 0, x 1, x 2, x 3, x 4] 2 (some <$> medianFive x) := by
  intro r _ _ oracle horacle
  let xs : List α := [x 0, x 1, x 2, x 3, x 4]
  have heval : (some <$> medianFive x).eval oracle =
      some ((xs.mergeSort fun a b => oracle (.le a b)).getD 2 (x 0)) := by
    rw [FreeM.eval_map, eval_medianFive r oracle horacle x]
  have hperm := mergeSort_perm oracle xs
  have hsorted := mergeSort_sorted r oracle horacle xs
  rw [eval_mergeSort] at hperm hsorted
  have hlen : (xs.mergeSort fun a b => oracle (.le a b)).length = 5 := by
    rw [hperm.length_eq]; rfl
  have hk : 2 < (xs.mergeSort fun a b => oracle (.le a b)).length := by omega
  refine ⟨_, heval, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.isOrderStatistic_getElem_of_perm hperm hsorted hk

/-! ## Shared linear-order helpers -/

/-- Order `α` lexicographically by a `ℕ`-valued tier first and by `rel (tier a)` within each
tier. -/
private def tierOrderBy (tier : α → ℕ) (rel : ℕ → α → α → Prop) (a b : α) : Prop :=
  tier a < tier b ∨ (tier a = tier b ∧ rel (tier a) a b)

private theorem isLinearOrder_tierOrderBy (tier : α → ℕ) (rel : ℕ → α → α → Prop)
    [∀ i, IsLinearOrder α (rel i)] : IsLinearOrder α (tierOrderBy tier rel) where
  refl a := Or.inr ⟨rfl, refl_of (rel (tier a)) a⟩
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab, hrab⟩ <;> rcases hbc with hbc | ⟨hbc, hrbc⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab.symm ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, _root_.trans hrab (hab ▸ hrbc)⟩
  antisymm a b hab hba := by
    rcases hab with hab | ⟨hab, hrab⟩ <;> rcases hba with hba | ⟨_, hrba⟩
    · omega
    · omega
    · omega
    · exact antisymm hrab (hab ▸ hrba)
  total a b := by
    rcases lt_trichotomy (tier a) (tier b) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (total_of (rel (tier a)) a b).imp
        (fun hr => Or.inr ⟨h, hr⟩) fun hr => Or.inr ⟨h.symm, h ▸ hr⟩
    · exact Or.inr (Or.inl h)

/-- Every type admits a linear order, returned without leaking a `LinearOrder` instance into the
caller's `DecidableEq` synthesis. -/
private theorem exists_linearOrder (α : Type) : ∃ r : α → α → Prop, IsLinearOrder α r := by
  let := (exists_wellFoundedLT α).choose
  exact ⟨(· ≤ ·), inferInstance⟩

/-- If `A` lies below `S \ A` and `|A| ≤ |{z ∈ S | P z}|` for a downward-closed predicate `P`,
then every element of `A` satisfies `P`. -/
private theorem mem_of_card_le_card_filter [DecidableEq α] {S A : Finset α} {r : α → α → Prop}
    {P : α → Prop} [DecidablePred P] (hlt : ∀ x ∈ A, ∀ y ∈ S \ A, r x y)
    (hdown : ∀ x y, r x y → P y → P x) (hcard : A.card ≤ (S.filter P).card) {x : α}
    (hx : x ∈ A) : P x := by
  by_contra hPx
  have hsub : S.filter P ⊆ A.erase x := fun z hz => by
    obtain ⟨hzS, hPz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_erase.mpr ⟨fun h => hPx (h ▸ hPz), ?_⟩
    by_contra hzA
    exact hPx (hdown x z (hlt x hx z (Finset.mem_sdiff.mpr ⟨hzS, hzA⟩)) hPz)
  finset_card

/-- Under an order placing `S` strictly below `Sᶜ`, all keys below an element of `S` lie in `S`. -/
private theorem mem_of_rel_of_mem {S : Finset α} {r : α → α → Prop} [IsLinearOrder α r]
    (hSlt : ∀ x ∈ S, ∀ z ∉ S, r x z) {x y : α} (hy : y ∈ S) (hxy : r x y) : x ∈ S := by
  by_contra hx
  exact hx (antisymm hxy (hSlt y hy x hx) ▸ hy)

/-- Lift a per-nodup-input oracle lower bound to a `LowerBound` over an infinite type. -/
private theorem lowerBound_of_exists_oracle [Infinite α] {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} {f : ℕ → ℕ}
    (h : ∀ {xs : List α}, xs.Nodup → rank xs.length < xs.length →
      ∃ g : α → α → Bool, IsLinearOrder α (fun a b => g a b = true) ∧
        f xs.length ≤ (alg xs).countQueries (LEQuery.oracleOf g)) :
    LowerBound alg List.length (fun n => if rank n < n then f n else 0) := by
  refine LowerBound.of_nodup fun xs hxs => ?_
  by_cases hk : rank xs.length < xs.length
  · obtain ⟨g, -, hg⟩ := h hxs hk
    exact ⟨LEQuery.oracleOf g, by simpa [hk] using hg⟩
  · exact ⟨LEQuery.oracleOf fun _ _ => true, by simp [hk]⟩

/-! ## General-rank adversary lower bound: `n - 1 + min k (n - 1 - k)` -/

section Adversary

open Classical in
/-- Whether query `q` crosses between `L` and `H`. -/
private noncomputable def crosses (L H : Finset α) (q : α × α) : Bool :=
  decide ((q.1 ∈ L ∧ q.2 ∈ H) ∨ (q.2 ∈ L ∧ q.1 ∈ H))

open Classical in
/-- Adversary invariant for the `n - 1 + min k (n - 1 - k)` bound on input set `S` and rank `k`:
`L` (`|L| ≤ k`) and `H` (`|H| ≤ |S| - 1 - k`) are disjoint subsets of `S` ordered `L < U < H < Sᶜ`,
at least `max |L| |H|` queries in `T` cross between `L` and `H`, and until `L` or `H` reaches its
quota no comparison in `T` between two distinct elements of `S` touches `U = S \ (L ∪ H)`. -/
private def AdvInv (S : Finset α) (k : ℕ) (r : α → α → Prop) (T : List (α × α)) : Prop :=
  ∃ L H : Finset α,
    L ⊆ S ∧ H ⊆ S ∧ Disjoint L H ∧ L.card ≤ k ∧ H.card ≤ S.card - 1 - k ∧
    (∀ x ∈ L, ∀ y ∈ S \ L, r x y) ∧
    (∀ x ∈ S \ H, ∀ y ∈ H, r x y) ∧
    (∀ x ∈ S, ∀ z ∉ S, r x z) ∧
    L.card ≤ (T.filter (crosses L H)).length ∧
    H.card ≤ (T.filter (crosses L H)).length ∧
    (L.card < k → H.card < S.card - 1 - k →
      ∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → c ∈ L ∪ H ∧ d ∈ L ∪ H)

private theorem length_filter_mono {β : Type*} (l : List β) (p q : β → Bool)
    (hpq : ∀ x, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · cases q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    · simp only [hpq x hp, ↓reduceIte, List.length_cons]; omega

open Classical in
/-- Reorder `r` into tiers `L' < U' < H' < Sᶜ`, preserving all earlier answers in `T` whenever
every strict comparison in `T` within `S` stays inside `L ∪ H ⊆ L' ∪ H'`. -/
private theorem adv_rebalance {S L H L' H' : Finset α} {r : α → α → Prop} [IsLinearOrder α r]
    {T : List (α × α)} (hL'S : L' ⊆ S) (hH'S : H' ⊆ S) (hdisj' : Disjoint L' H')
    (hLL' : L ⊆ L') (hHH' : H ⊆ H')
    (hLlt : ∀ x ∈ L, ∀ y ∈ S \ L, r x y) (hSlt : ∀ x ∈ S, ∀ z ∉ S, r x z)
    (hT : ∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → c ∈ L ∪ H ∧ d ∈ L ∪ H) :
    let tier : α → ℕ := fun x =>
      if x ∈ L' then 0 else if x ∈ H' then 2 else if x ∈ S then 1 else 3
    let s := tierOrderBy tier (fun _ => r)
    IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      (∀ x ∈ L', ∀ y ∈ S \ L', s x y) ∧
      (∀ x ∈ S \ H', ∀ y ∈ H', s x y) ∧
      (∀ x ∈ S, ∀ z ∉ S, s x z) := by
  intro tier s
  have htierL' : ∀ x ∈ L', tier x = 0 := fun x hx => by simp [tier, hx]
  have htierH' : ∀ x ∈ H', tier x = 2 := fun x hx => by
    simp [tier, Finset.disjoint_right.mp hdisj' hx, hx]
  have htierS : ∀ x ∈ S, tier x ≤ 2 := fun x _ => by simp only [tier]; split_ifs <;> omega
  have htierOut : ∀ z ∉ S, tier z = 3 := fun z hz => by
    have h1 : z ∉ L' := fun h => hz (hL'S h)
    have h2 : z ∉ H' := fun h => hz (hH'S h)
    simp [tier, hz, h1, h2]
  have hLlt_H : ∀ x ∈ L, ∀ y ∈ H, r x y := fun x hx y hy =>
    hLlt x hx y (Finset.mem_sdiff.mpr
      ⟨hH'S (hHH' hy), fun h => Finset.disjoint_left.mp hdisj' (hLL' h) (hHH' hy)⟩)
  have hlt_iff {c d : α} (ht : tier c < tier d) (hrcd : r c d) : r c d ↔ s c d :=
    iff_of_true hrcd (Or.inl ht)
  have hgt_iff {c d : α} (hne : c ≠ d) (ht : tier d < tier c) (hrdc : r d c) : r c d ↔ s c d :=
    iff_of_false (fun h => hne (antisymm h hrdc)) (by simp [s, tierOrderBy]; omega)
  refine ⟨isLinearOrder_tierOrderBy tier (fun _ => r), ?_, ?_, ?_, ?_⟩
  · intro c d hcd
    rcases eq_or_ne c d with rfl | hne
    · have := isLinearOrder_tierOrderBy tier (fun _ => r)
      exact iff_of_true (refl_of r c) (refl_of s c)
    by_cases hcS : c ∈ S <;> by_cases hdS : d ∈ S
    · obtain ⟨hcLH, hdLH⟩ := hT c d hcd hcS hdS hne
      rcases Finset.mem_union.mp hcLH with hcL | hcH <;>
        rcases Finset.mem_union.mp hdLH with hdL | hdH
      · simp [s, tierOrderBy, htierL' c (hLL' hcL), htierL' d (hLL' hdL)]
      · exact hlt_iff (by rw [htierL' c (hLL' hcL), htierH' d (hHH' hdH)]; omega)
          (hLlt_H c hcL d hdH)
      · exact hgt_iff hne (by rw [htierH' c (hHH' hcH), htierL' d (hLL' hdL)]; omega)
          (hLlt_H d hdL c hcH)
      · simp [s, tierOrderBy, htierH' c (hHH' hcH), htierH' d (hHH' hdH)]
    · exact hlt_iff (by have := htierS c hcS; rw [htierOut d hdS]; omega) (hSlt c hcS d hdS)
    · exact hgt_iff hne (by have := htierS d hdS; rw [htierOut c hcS]; omega) (hSlt d hdS c hcS)
    · simp [s, tierOrderBy, htierOut c hcS, htierOut d hdS]
  · intro x hx y hy
    obtain ⟨hyS, hynL'⟩ := Finset.mem_sdiff.mp hy
    exact Or.inl (by simp only [tier, hx, hynL', hyS, ↓reduceIte]; split_ifs <;> omega)
  · intro x hx y hy
    obtain ⟨hxS, hxnH'⟩ := Finset.mem_sdiff.mp hx
    have htx : tier x ≤ 1 := by simp only [tier, hxnH', hxS, ↓reduceIte]; split_ifs <;> omega
    have hty := htierH' y hy
    exact Or.inl (by omega)
  · intro x hx z hz
    have htx := htierS x hx
    exact Or.inl (by rw [htierOut z hz]; omega)

open Classical in
private theorem adv_step (S : Finset α) (k : ℕ) (r : α → α → Prop) [IsLinearOrder α r]
    (T : List (α × α)) (hinv : AdvInv S k r T) (a b : α) :
    ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      AdvInv S k s (T ++ [(a, b)]) := by
  obtain ⟨L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt, hSlt, hLc, hHc, hU⟩ := hinv
  have keep (hguard : L.card < k → H.card < S.card - 1 - k →
      a ∈ S → b ∈ S → a ≠ b → a ∈ L ∪ H ∧ b ∈ L ∪ H) :
      ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
        AdvInv S k s (T ++ [(a, b)]) := by
    refine ⟨r, inferInstance, fun _ _ _ => Iff.rfl, L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt,
      hSlt, by simp only [List.filter_append, List.length_append]; omega,
      by simp only [List.filter_append, List.length_append]; omega,
      fun h1 h2 c d hcd hcS hdS hne => ?_⟩
    rcases List.mem_append.mp hcd with hcd | hcd
    · exact hU h1 h2 c d hcd hcS hdS hne
    · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
      exact hguard h1 h2 hcS hdS hne
  by_cases hfull : ¬ (L.card < k ∧ H.card < S.card - 1 - k)
  · exact keep fun h1 h2 _ _ _ => (hfull ⟨h1, h2⟩).elim
  push Not at hfull
  by_cases hact : a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ (a ∈ L ∪ H ∧ b ∈ L ∪ H)
  swap
  · exact keep fun _ _ haS hbS hab => by by_contra hnot; exact hact ⟨haS, hbS, hab, hnot⟩
  obtain ⟨haS, hbS, hab, hnotboth⟩ := hact
  obtain ⟨hLk_lt, hHk_lt⟩ := hfull
  -- Commit `L'` and `H'` when `(a, b)` becomes a crossing query between `L'` and `H'`.
  have commit (L' H' : Finset α) (hL'S : L' ⊆ S) (hH'S : H' ⊆ S) (hdisj' : Disjoint L' H')
      (hLL' : L ⊆ L') (hHH' : H ⊆ H')
      (hL'step : L'.card ≤ L.card + 1) (hH'step : H'.card ≤ H.card + 1)
      (hab_cross : (a ∈ L' ∧ b ∈ H') ∨ (b ∈ L' ∧ a ∈ H')) :
      ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
        AdvInv S k s (T ++ [(a, b)]) := by
    obtain ⟨hs, hkeep, hL'lt, hH'lt, hS'lt⟩ :=
      adv_rebalance hL'S hH'S hdisj' hLL' hHH' hLlt hSlt (hU hLk_lt hHk_lt)
    have hmono : (T.filter (crosses L H)).length ≤ (T.filter (crosses L' H')).length :=
      length_filter_mono T _ _ fun q hq => by
        simp only [crosses, decide_eq_true_eq] at hq ⊢
        exact hq.imp (fun ⟨h1, h2⟩ => ⟨hLL' h1, hHH' h2⟩) fun ⟨h1, h2⟩ => ⟨hLL' h1, hHH' h2⟩
    have hnew : ((T ++ [(a, b)]).filter (crosses L' H')).length =
        (T.filter (crosses L' H')).length + 1 := by
      simp [List.filter_append, crosses, hab_cross]
    refine ⟨_, hs, hkeep, L', H', hL'S, hH'S, hdisj', by omega, by omega, hL'lt, hH'lt, hS'lt,
      by omega, by omega, fun _ _ c d hcd hcS hdS hne => ?_⟩
    rcases List.mem_append.mp hcd with hcd | hcd
    · obtain ⟨hc, hd⟩ := hU hLk_lt hHk_lt c d hcd hcS hdS hne
      exact ⟨Finset.union_subset_union hLL' hHH' hc, Finset.union_subset_union hLL' hHH' hd⟩
    · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
      rcases hab_cross with ⟨haL', hbH'⟩ | ⟨hbL', haH'⟩
      · exact ⟨Finset.mem_union_left _ haL', Finset.mem_union_right _ hbH'⟩
      · exact ⟨Finset.mem_union_right _ haH', Finset.mem_union_left _ hbL'⟩
  have addH {u v : α} (huS : u ∈ S) (huLH : u ∉ L ∪ H) (hvL : v ∈ L)
      (hp : (a = v ∧ b = u) ∨ (b = v ∧ a = u)) :=
    commit L (insert u H) hLS (Finset.insert_subset huS hHS)
      (Finset.disjoint_insert_right.mpr ⟨fun h => huLH (Finset.mem_union_left _ h), hdisj⟩)
      Finset.Subset.rfl (Finset.subset_insert _ _) (by omega) (Finset.card_insert_le _ _)
      (hp.imp (fun ⟨h1, h2⟩ => ⟨h1 ▸ hvL, h2 ▸ Finset.mem_insert_self _ _⟩)
        fun ⟨h1, h2⟩ => ⟨h1 ▸ hvL, h2 ▸ Finset.mem_insert_self _ _⟩)
  have addL {u v : α} (huS : u ∈ S) (huLH : u ∉ L ∪ H) (hvH : v ∈ H)
      (hp : (a = u ∧ b = v) ∨ (b = u ∧ a = v)) :=
    commit (insert u L) H (Finset.insert_subset huS hLS) hHS
      (Finset.disjoint_insert_left.mpr ⟨fun h => huLH (Finset.mem_union_right _ h), hdisj⟩)
      (Finset.subset_insert _ _) Finset.Subset.rfl (Finset.card_insert_le _ _) (by omega)
      (hp.imp (fun ⟨h1, h2⟩ => ⟨h1 ▸ Finset.mem_insert_self _ _, h2 ▸ hvH⟩)
        fun ⟨h1, h2⟩ => ⟨h1 ▸ Finset.mem_insert_self _ _, h2 ▸ hvH⟩)
  by_cases haL : a ∈ L
  · exact addH hbS (fun h => hnotboth ⟨Finset.mem_union_left _ haL, h⟩) haL (Or.inl ⟨rfl, rfl⟩)
  · by_cases haH : a ∈ H
    · exact addL hbS (fun h => hnotboth ⟨Finset.mem_union_right _ haH, h⟩) haH (Or.inr ⟨rfl, rfl⟩)
    · have haLH : a ∉ L ∪ H := by simp [haL, haH]
      by_cases hbL : b ∈ L
      · exact addH haS haLH hbL (Or.inr ⟨rfl, rfl⟩)
      · by_cases hbH : b ∈ H
        · exact addL haS haLH hbH (Or.inl ⟨rfl, rfl⟩)
        · exact commit (insert a L) (insert b H) (Finset.insert_subset haS hLS)
            (Finset.insert_subset hbS hHS)
            (Finset.disjoint_insert_left.mpr
              ⟨by simp [hab, haH], Finset.disjoint_insert_right.mpr ⟨hbL, hdisj⟩⟩)
            (Finset.subset_insert _ _) (Finset.subset_insert _ _)
            (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)
            (Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)

/-- **General-rank adversary lower bound, per program.** For every comparison program selecting
zero-based rank `k < n` on a list of `n` distinct keys, some linear order forces at least
`n - 1 + min k (n - 1 - k)` comparisons ([BlumFloydPrattRivestTarjan1973]; [Knuth1998],
Section 5.3.3). -/
theorem SelectsRankOn.exists_adversary_le_countQueries {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (hk : k < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      xs.length - 1 + min k (xs.length - 1 - k) ≤ p.countQueries (LEQuery.oracleOf f) := by
  classical
  let S := xs.toFinset
  have hScard : S.card = xs.length := List.toFinset_card_of_nodup hxs
  obtain ⟨r_base, hr_base⟩ := exists_linearOrder α
  let r₀ : α → α → Prop := tierOrderBy (fun x => if x ∈ S then 0 else 1) (fun _ => r_base)
  have hr₀ : IsLinearOrder α r₀ := isLinearOrder_tierOrderBy _ _
  have hinit : AdvInv S k r₀ [] :=
    ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Nat.zero_le _, Nat.zero_le _, by simp, by simp,
      fun x hx z hz => Or.inl (by simp [hx, hz]), by simp, by simp, by simp⟩
  obtain ⟨f, hr, hinv⟩ := LEQuery.exists_adversary_run_from p (AdvInv S k) r₀ hr₀ hinit
    (fun r hr T hT a b => @adv_step α S k r hr T hT a b)
  refine ⟨f, hr, ?_⟩
  let r : α → α → Prop := fun a b => f a b = true
  let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf f
  have horacle : ∀ a b, oracle (.le a b) = decide (r a b) := fun a b => by simp [oracle, r]
  obtain ⟨L, H, hLS, hHS, hdisj, hLk, hHk, hLlt, hHlt, hSlt, hLc, hHc, hU⟩ := hinv
  obtain ⟨m, hm, hstat, hlo, hhi⟩ := hp.observedPaths hxs r oracle horacle
  obtain ⟨m', hm', -, hcross_bound⟩ :=
    hp.length_sub_one_add_crossing_le_countQueries hxs r oracle horacle
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
  -- Step 1: At termination, either `L` or `H` reached its quota; otherwise an uncompared `u ∈ U`
  -- distinct from `m` would have no observed path to or from `m`.
  have hsat : L.card = k ∨ H.card = S.card - 1 - k := by
    by_contra hnot
    push Not at hnot
    have hLlt_k : L.card < k := lt_of_le_of_ne hLk hnot.1
    have hHlt_k : H.card < S.card - 1 - k := lt_of_le_of_ne hHk hnot.2
    have hUerase : ((S \ (L ∪ H)).erase m).Nonempty := by finset_card
    obtain ⟨u, hu⟩ := hUerase
    obtain ⟨hum, huSdiff⟩ := Finset.mem_erase.mp hu
    obtain ⟨huS, huLH⟩ := Finset.mem_sdiff.mp huSdiff
    have hbad {v : α} (hvS : v ∈ S) (hne : u ≠ v)
        (hT : (u, v) ∈ LEQuery.queriedPairs oracle p ∨ (v, u) ∈ LEQuery.queriedPairs oracle p) :
        False :=
      hT.elim (fun h => huLH (hU hLlt_k hHlt_k u v h huS hvS hne).1)
        fun h => huLH (hU hLlt_k hHlt_k v u h hvS huS hne.symm).2
    rcases total_of r u m with hum_le | hmu_le
    · rcases Relation.ReflTransGen.cases_head (hlo u (List.mem_toFinset.mp huS) hum_le) with
        rfl | ⟨v, ⟨hne, -, hT⟩, hvm⟩
      · exact hum rfl
      · exact hbad (mem_of_rel_of_mem hSlt hmS (rel_of_reflTransGen_observedBefore (r := r) hvm))
          hne hT
    · rcases hhi u (List.mem_toFinset.mp huS) hmu_le with _ | ⟨-, ⟨hne, hvu, hT⟩⟩
      · exact hum rfl
      · exact hbad (mem_of_rel_of_mem hSlt huS hvu) hne.symm hT.symm
  -- Step 2: Every element of `L` lies strictly below `m`, and every element of `H` strictly above.
  obtain ⟨hcard_lo, hcard_hi⟩ := card_lt_and_gt_of_isOrderStatistic hxs hstat
  have hL_below : ∀ x ∈ L, x ≠ m ∧ r x m := fun x =>
    mem_of_card_le_card_filter (P := fun z => z ≠ m ∧ r z m) hLlt
      (fun _ _ hxy ⟨hym, hrm⟩ => ⟨fun h => hym (antisymm hrm (h ▸ hxy)), _root_.trans hxy hrm⟩)
      (by rw [hcard_lo]; exact hLk)
  have hH_above : ∀ y ∈ H, y ≠ m ∧ r m y := fun y =>
    mem_of_card_le_card_filter (r := Function.swap r) (P := fun z => z ≠ m ∧ r m z)
      (fun x hx y hy => hHlt y hy x hx)
      (fun _ _ hyx ⟨hym, hmy⟩ => ⟨fun h => hym (antisymm (h ▸ hyx) hmy), _root_.trans hmy hyx⟩)
      (by rw [hcard_hi, ← hScard]; exact hHk)
  -- Step 3: Every `L`-vs-`H` comparison strictly crosses `m`.
  change L.card ≤ ((LEQuery.queriedPairs oracle p).filter (crosses L H)).length at hLc
  change H.card ≤ ((LEQuery.queriedPairs oracle p).filter (crosses L H)).length at hHc
  have hcross_le :
      ((LEQuery.queriedPairs oracle p).filter (crosses L H)).length ≤
      ((LEQuery.queriedPairs oracle p).filter fun q =>
        decide ((q.1 ≠ m ∧ r q.1 m ∧ q.2 ≠ m ∧ r m q.2) ∨
          (q.2 ≠ m ∧ r q.2 m ∧ q.1 ≠ m ∧ r m q.1))).length :=
    length_filter_mono _ _ _ fun q hq => by
      simp only [crosses, decide_eq_true_eq] at hq ⊢
      exact hq.imp
        (fun ⟨h1, h2⟩ => let ⟨a, b⟩ := hL_below q.1 h1; let ⟨c, d⟩ := hH_above q.2 h2; ⟨a, b, c, d⟩)
        fun ⟨h1, h2⟩ => let ⟨a, b⟩ := hL_below q.2 h1; let ⟨c, d⟩ := hH_above q.1 h2; ⟨a, b, c, d⟩
  change xs.length - 1 + min k (xs.length - 1 - k) ≤ p.countQueries oracle
  rcases hsat with hL_eq | hH_eq <;> omega

/-- **General-rank adversary lower bound for an algorithm.** -/
theorem IsRankSelectAlg.exists_adversary_le_countQueries {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg)
    {xs : List α} (hxs : xs.Nodup) (hk : rank xs.length < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      xs.length - 1 + min (rank xs.length) (xs.length - 1 - rank xs.length) ≤
        (alg xs).countQueries (LEQuery.oracleOf f) :=
  (halg.correct xs hxs hk).exists_adversary_le_countQueries hxs hk

/-- **General-rank adversary lower bound**, as a `Cslib.Query.LowerBound` over an infinite type. -/
theorem IsRankSelectAlg.lowerBound_adversary_infinite [Infinite α] {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg) :
    LowerBound alg List.length
      (fun n => if rank n < n then n - 1 + min (rank n) (n - 1 - rank n) else 0) :=
  lowerBound_of_exists_oracle fun hxs hk => halg.exists_adversary_le_countQueries hxs hk

/-- **Median adversary lower bound**, as a `Cslib.Query.LowerBound` over an infinite type:
selecting the lower median of `n` elements requires at least `n - 1 + (n - 1) / 2 = ⌊3(n - 1)/2⌋`
comparisons. -/
theorem IsRankSelectAlg.lowerBound_median_adversary_infinite [Infinite α]
    {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsRankSelectAlg (fun n => (n - 1) / 2) alg) :
    LowerBound alg List.length (fun n => n - 1 + (n - 1) / 2) := by
  apply LowerBound.of_nodup
  intro xs hxs
  rcases eq_or_ne xs.length 0 with h0 | hpos
  · exact ⟨LEQuery.oracleOf fun _ _ => true, by simp [h0]⟩
  · have hk : (xs.length - 1) / 2 < xs.length := by omega
    obtain ⟨f, -, h⟩ := halg.exists_adversary_le_countQueries hxs hk
    have hmin : min ((xs.length - 1) / 2) (xs.length - 1 - (xs.length - 1) / 2) =
        (xs.length - 1) / 2 := by omega
    exact ⟨LEQuery.oracleOf f, hmin ▸ h⟩

end Adversary

/-! ## Fussenegger–Gabow information-theoretic and crucial-comparison lower bound -/

section FusseneggerGabow

/-- Directed reachability along the strict comparison edges `E`. -/
private def Reaches (E : List (α × α)) (u v : α) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v

/-- A directed edge list `E` is acyclic if no edge `(u, v) ∈ E` has a return path `v →* u`. -/
private def Acyclic (E : List (α × α)) : Prop :=
  ∀ u v, (u, v) ∈ E → ¬ Reaches E v u

private theorem reaches_cons {E : List (α × α)} {x y a b : α}
    (h : Reaches ((x, y) :: E) a b) : Reaches E a b ∨ (Reaches E a x ∧ Reaches E y b) := by
  induction h with
  | refl => exact Or.inl .refl
  | tail _ hstep ih =>
    rcases List.mem_cons.mp hstep with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases ih with hax | ⟨hax, _⟩
      · exact Or.inr ⟨hax, .refl⟩
      · exact Or.inr ⟨hax, .refl⟩
    · rcases ih with hac | ⟨hax, hyc⟩
      · exact Or.inl (hac.tail hmem)
      · exact Or.inr ⟨hax, hyc.tail hmem⟩

private theorem reaches_cons_mono {E : List (α × α)} {x y a b : α}
    (h : Reaches E a b) : Reaches ((x, y) :: E) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (List.mem_cons_of_mem _ hs)

private theorem acyclic_cons_iff {E : List (α × α)} {x y : α} :
    Acyclic ((x, y) :: E) ↔ Acyclic E ∧ ¬ Reaches E y x := by
  constructor
  · intro h
    exact ⟨fun u v huv hvu => h u v (List.mem_cons_of_mem _ huv) (reaches_cons_mono hvu),
      fun hyx => h x y (List.mem_cons_self ..) (reaches_cons_mono hyx)⟩
  · rintro ⟨hE, hnyx⟩ u v huv hvu
    rcases List.mem_cons.mp huv with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases reaches_cons hvu with h | ⟨h, _⟩ <;> exact hnyx h
    · rcases reaches_cons hvu with h | ⟨hvx, hyu⟩
      · exact hE u v hmem h
      · exact hnyx ((hyu.tail hmem).trans hvx)

private theorem acyclic_not_antisymm {E : List (α × α)} (hE : Acyclic E) {a b : α}
    (hab : Reaches E a b) (hba : Reaches E b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact (hE a c hac (hcb.trans hba)).elim

/-- A linear order `r` extending the strict comparisons `E` on `S` and placing all of `S` strictly
below `Sᶜ` (ordered by `r₀` on `Sᶜ`). -/
private def Extends (S : Finset α) (r₀ : α → α → Prop) (E : List (α × α))
    (r : α → α → Prop) : Prop :=
  IsLinearOrder α r ∧
    (∀ u v, (u, v) ∈ E → u ≠ v ∧ r u v) ∧
    (∀ x ∈ S, ∀ z ∉ S, r x z) ∧
    (∀ z₁ ∉ S, ∀ z₂ ∉ S, r z₁ z₂ ↔ r₀ z₁ z₂)

/-- Any acyclic edge list `E` on `S` with a downward-closed subset `L ⊆ S` extends to a linear
order `r` with `L < S \ L < Sᶜ` agreeing with `r₀` on `Sᶜ`. -/
private theorem exists_extends_split [DecidableEq α] {S L : Finset α} {r₀ : α → α → Prop}
    [IsLinearOrder α r₀] {E : List (α × α)} (hE : Acyclic E)
    (hES : ∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v) (hLS : L ⊆ S)
    (hdown : ∀ u v, (u, v) ∈ E → v ∈ L → u ∈ L) :
    ∃ r : α → α → Prop, Extends S r₀ E r ∧ ∀ x ∈ L, ∀ y ∈ S \ L, r x y := by
  have hE_acyc : Relation.Acyclic fun a b => (a, b) ∈ E := ⟨fun a h => by
    obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp h
    exact hE a b hab hba⟩
  obtain ⟨lt, hsto, hord⟩ := hE_acyc.exists_strictTotalOrder
  let rE : α → α → Prop := fun a b => lt a b ∨ a = b
  have hrE : IsLinearOrder α rE :=
    { refl := fun _ => Or.inr rfl
      trans := fun _ _ _ h1 h2 => h1.elim
        (fun h => Or.inl (h2.elim (hsto.trans _ _ _ h) (· ▸ h))) (· ▸ h2)
      antisymm := fun a b h1 h2 => h1.elim
        (fun h => h2.elim (fun h' => (hsto.irrefl a (hsto.trans _ _ _ h h')).elim) Eq.symm) id
      total := fun a b => or_iff_not_imp_left.2 fun h => or_iff_not_imp_left.2 fun h' =>
        (hsto.trichotomous a b (fun hab => h (Or.inl hab)) h').symm }
  let tier : α → ℕ := fun x => if x ∈ L then 0 else if x ∈ S then 1 else 2
  let rel : ℕ → α → α → Prop
    | 0 => rE
    | 1 => rE
    | _ => r₀
  have : ∀ i, IsLinearOrder α (rel i)
    | 0 => hrE
    | 1 => hrE
    | _ + 2 => ‹IsLinearOrder α r₀›
  let r : α → α → Prop := tierOrderBy tier rel
  refine ⟨r, ⟨isLinearOrder_tierOrderBy tier rel, ?_, ?_, ?_⟩, ?_⟩
  · intro u v huv
    obtain ⟨huS, hvS, hne⟩ := hES u v huv
    refine ⟨hne, ?_⟩
    by_cases hvL : v ∈ L
    · have huL : u ∈ L := hdown u v huv hvL
      exact Or.inr ⟨by simp [tier, huL, hvL], by simp [tier, huL, rel, rE, hord huv]⟩
    · by_cases huL : u ∈ L
      · exact Or.inl (by simp [tier, huL, hvL, hvS])
      · exact Or.inr ⟨by simp [tier, huL, hvL, huS, hvS],
          by simp [tier, huL, huS, rel, rE, hord huv]⟩
  · intro x hx z hz
    have hzL : z ∉ L := fun h => hz (hLS h)
    exact Or.inl (by simp only [tier, hx, hzL, hz, ↓reduceIte]; split_ifs <;> omega)
  · intro z₁ hz₁ z₂ hz₂
    have h1L : z₁ ∉ L := fun h => hz₁ (hLS h)
    have h2L : z₂ ∉ L := fun h => hz₂ (hLS h)
    simp [r, tierOrderBy, tier, rel, h1L, h2L, hz₁, hz₂]
  · intro x hx y hy
    obtain ⟨hyS, hynL⟩ := Finset.mem_sdiff.mp hy
    exact Or.inl (by simp [tier, hx, hynL, hyS])

/-- Undirected reachability inside `L` along edges of `E` with both endpoints in `L`. -/
private def UndirReach (E : List (α × α)) (L : Finset α) (x y : α) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)) x y

private theorem undirReach_symm {E : List (α × α)} {L : Finset α} {x y : α}
    (h : UndirReach E L x y) : UndirReach E L y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩).trans ih

open Classical in
/-- The connected component of `x` in the undirected graph `(L, E ∩ (L × L))`. -/
private noncomputable def comp (E : List (α × α)) (L : Finset α) (x : α) : Finset α :=
  L.filter fun y => UndirReach E L x y

open Classical in
/-- The number of connected components of the undirected graph `(L, E ∩ (L × L))`. -/
private noncomputable def cc (E : List (α × α)) (L : Finset α) : ℕ :=
  (L.image (comp E L)).card

private theorem comp_eq_iff {E : List (α × α)} {L : Finset α} {x z : α} (hx : x ∈ L) :
    comp E L z = comp E L x ↔ UndirReach E L z x := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : x ∈ comp E L z := h.symm ▸ Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
    exact (Finset.mem_filter.mp this).2
  · ext w
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hw, hzw⟩ => ⟨hw, (undirReach_symm h).trans hzw⟩,
      fun ⟨hw, hxw⟩ => ⟨hw, h.trans hxw⟩⟩

private theorem cc_nil (L : Finset α) : cc [] L = L.card := by
  classical
  have hcomp : ∀ x ∈ L, comp [] L x = {x} := fun x hx => by
    ext y
    simp only [comp, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => by subst h; exact ⟨hx, .refl⟩⟩
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, ⟨_, _, hmem⟩, _⟩
    · rfl
    · simp at hmem
  calc cc [] L = (L.image fun x => ({x} : Finset α)).card :=
        congrArg Finset.card (Finset.image_congr hcomp)
    _ = L.card := Finset.card_image_of_injective L Finset.singleton_injective

private theorem cc_eq_one {E : List (α × α)} {L : Finset α} {m : α} (hm : m ∈ L)
    (hconn : ∀ x ∈ L, UndirReach E L x m) : cc E L = 1 := by
  classical
  have hcomp : ∀ x ∈ L, comp E L x = L := fun x hx => by
    ext y
    simp only [comp, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hy => (hconn x hx).trans (undirReach_symm (hconn y hy))
  have himg : L.image (comp E L) = {L} := by
    ext C
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx, hC⟩ => hC ▸ hcomp x hx, fun h => ⟨m, hm, h ▸ hcomp m hm⟩⟩
  rw [cc, himg, Finset.card_singleton]

private theorem undirReach_cons_iff {E : List (α × α)} {L : Finset α} {x y a b : α} :
    UndirReach ((x, y) :: E) L a b ↔
      UndirReach E L a b ∨
      (x ∈ L ∧ y ∈ L ∧
        ((UndirReach E L a x ∧ UndirReach E L y b) ∨
          (UndirReach E L a y ∧ UndirReach E L x b))) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @tail c d _ hstep ih =>
      obtain ⟨hcL, hdL, hmem⟩ := hstep
      rcases (by simp only [List.mem_cons] at hmem; tauto :
          (c, d) = (x, y) ∨ (d, c) = (x, y) ∨ ((c, d) ∈ E ∨ (d, c) ∈ E)) with
        heq | heq | hE
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases ih with hax | ⟨_, _, ⟨hax, _⟩ | ⟨hay, _⟩⟩
        · exact Or.inr ⟨hcL, hdL, Or.inl ⟨hax, .refl⟩⟩
        · exact Or.inr ⟨hcL, hdL, Or.inl ⟨hax, .refl⟩⟩
        · exact Or.inl hay
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases ih with hay | ⟨_, _, ⟨hax, _⟩ | ⟨hay, _⟩⟩
        · exact Or.inr ⟨hdL, hcL, Or.inr ⟨hay, .refl⟩⟩
        · exact Or.inl hax
        · exact Or.inr ⟨hdL, hcL, Or.inr ⟨hay, .refl⟩⟩
      · exact ih.imp (·.tail ⟨hcL, hdL, hE⟩) fun ⟨hxL, hyL, h⟩ =>
          ⟨hxL, hyL, h.imp (fun ⟨h1, h2⟩ => ⟨h1, h2.tail ⟨hcL, hdL, hE⟩⟩)
            fun ⟨h1, h2⟩ => ⟨h1, h2.tail ⟨hcL, hdL, hE⟩⟩⟩
  · have hmono : ∀ {u v}, UndirReach E L u v → UndirReach ((x, y) :: E) L u v := by
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        exact ih.tail ⟨hs.1, hs.2.1, hs.2.2.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
    rintro (h | ⟨hxL, hyL, ⟨hax, hyb⟩ | ⟨hay, hxb⟩⟩)
    · exact hmono h
    · exact ((hmono hax).tail ⟨hxL, hyL, Or.inl (List.mem_cons_self ..)⟩).trans (hmono hyb)
    · exact ((hmono hay).tail ⟨hyL, hxL, Or.inr (List.mem_cons_self ..)⟩).trans (hmono hxb)

private theorem cc_cons_eq {E : List (α × α)} {L : Finset α} {x y : α}
    (h : x ∈ L → y ∈ L → UndirReach E L x y) : cc ((x, y) :: E) L = cc E L := by
  classical
  have hiff (a b : α) : UndirReach ((x, y) :: E) L a b ↔ UndirReach E L a b := by
    rw [undirReach_cons_iff]
    exact ⟨fun h' => h'.elim id fun ⟨hx, hy, h''⟩ => h''.elim
      (fun ⟨hax, hyb⟩ => (hax.trans (h hx hy)).trans hyb)
      fun ⟨hay, hxb⟩ => (hay.trans (undirReach_symm (h hx hy))).trans hxb, Or.inl⟩
  unfold cc comp
  congr 1; ext C; simp [hiff]

private theorem cc_cons_of_not_reach {E : List (α × α)} {L : Finset α} {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hnot : ¬ UndirReach E L x y) :
    2 ≤ cc E L ∧ cc ((x, y) :: E) L = cc E L - 1 := by
  classical
  set Cx := comp E L x
  set Cy := comp E L y
  set Cs := L.image (comp E L)
  have hCx_mem : Cx ∈ Cs := Finset.mem_image_of_mem _ hx
  have hCy_mem : Cy ∈ Cs := Finset.mem_image_of_mem _ hy
  have hCx_ne_Cy : Cx ≠ Cy := fun h => hnot ((comp_eq_iff hy).mp h)
  have htwo : 2 ≤ Cs.card := Finset.one_lt_card.mpr ⟨Cx, hCx_mem, Cy, hCy_mem, hCx_ne_Cy⟩
  have hmerge_x : comp ((x, y) :: E) L x = Cx ∪ Cy := by
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_union, Cx, Cy, undirReach_cons_iff]
    refine ⟨fun ⟨hw, h⟩ => ?_, fun h => h.elim (fun ⟨hw, hxw⟩ => ⟨hw, Or.inl hxw⟩)
      fun ⟨hw, hyw⟩ => ⟨hw, Or.inr ⟨hx, hy, Or.inl ⟨.refl, hyw⟩⟩⟩⟩
    rcases h with hxw | ⟨_, _, ⟨_, hyw⟩ | ⟨hxy, _⟩⟩
    · exact Or.inl ⟨hw, hxw⟩
    · exact Or.inr ⟨hw, hyw⟩
    · exact (hnot hxy).elim
  have hmerge {z : α} (h : UndirReach E L z x ∨ UndirReach E L z y) :
      comp ((x, y) :: E) L z = Cx ∪ Cy := by
    rw [← hmerge_x, comp_eq_iff hx, undirReach_cons_iff]
    exact h.imp id fun hzy => ⟨hx, hy, Or.inr ⟨hzy, .refl⟩⟩
  have hsame {z : α} (hzx : ¬ UndirReach E L z x) (hzy : ¬ UndirReach E L z y) :
      comp ((x, y) :: E) L z = comp E L z := by
    ext w
    simp only [comp, Finset.mem_filter, undirReach_cons_iff]
    refine ⟨fun ⟨hw, h⟩ => ⟨hw, h.elim id fun ⟨_, _, h'⟩ =>
      h'.elim (fun ⟨h1, _⟩ => (hzx h1).elim) fun ⟨h1, _⟩ => (hzy h1).elim⟩,
      fun ⟨hw, hzw⟩ => ⟨hw, Or.inl hzw⟩⟩
  have himg : L.image (comp ((x, y) :: E) L) =
      insert (Cx ∪ Cy) ((Cs.erase Cx).erase Cy) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h : UndirReach E L z x ∨ UndirReach E L z y
      · exact Or.inl (hmerge h)
      · push Not at h
        rw [hsame h.1 h.2]
        exact Or.inr ⟨mt (comp_eq_iff hy).mp h.2, mt (comp_eq_iff hx).mp h.1,
          Finset.mem_image_of_mem _ hz⟩
    · rintro (rfl | ⟨hCneCy, hCneCx, hCCs⟩)
      · exact ⟨x, hx, hmerge_x⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hCCs
        exact ⟨z, hz, hsame (mt (comp_eq_iff hx).mpr hCneCx) (mt (comp_eq_iff hy).mpr hCneCy)⟩
  have hnotmem : Cx ∪ Cy ∉ (Cs.erase Cx).erase Cy := by
    intro hmem
    obtain ⟨_, hneCx, hCs⟩ := by simpa only [Finset.mem_erase] using hmem
    obtain ⟨z, _, heq⟩ := Finset.mem_image.mp hCs
    have hxCz : x ∈ comp E L z :=
      heq ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, .refl⟩)
    exact hneCx (heq.symm.trans ((comp_eq_iff hx).mpr (Finset.mem_filter.mp hxCz).2))
  refine ⟨htwo, ?_⟩
  change (L.image (comp ((x, y) :: E) L)).card = Cs.card - 1
  rw [himg, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hCx_ne_Cy.symm, hCy_mem⟩),
    Finset.card_erase_of_mem hCx_mem]
  omega

/-- A subset `L ⊆ S` of size `k + 1` is compatible with the strict comparisons `E` if `E` is
acyclic and `L` is downward-closed under `E`. -/
private def Compat (S : Finset α) (k : ℕ) (E : List (α × α)) (L : Finset α) : Prop :=
  Acyclic E ∧ L ∈ S.powersetCard (k + 1) ∧ ∀ u v, (u, v) ∈ E → v ∈ L → u ∈ L

open Classical in
/-- The Fussenegger–Gabow potential: sum of `2 ^ (cc E L - 1)` over all subsets `L ⊆ S` of size
`k + 1` compatible with `E`. -/
private noncomputable def phi (S : Finset α) (k : ℕ) (E : List (α × α)) : ℕ :=
  ∑ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E), 2 ^ (cc E L - 1)

private theorem phi_nil (S : Finset α) (k : ℕ) :
    phi S k [] = S.card.choose (k + 1) * 2 ^ k := by
  classical
  unfold phi
  have hfilt : (S.powersetCard (k + 1)).filter (Compat S k []) = S.powersetCard (k + 1) := by
    ext L
    simp [Compat, Acyclic]
  rw [hfilt]
  have hterm : ∀ L ∈ S.powersetCard (k + 1), 2 ^ (cc [] L - 1) = 2 ^ k := by
    intro L hL
    rw [cc_nil, (Finset.mem_powersetCard.mp hL).2]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- When `L` is downward-closed in `E`, every directed path in `E` ending in `L` stays inside `L`,
so directed reachability between two elements of `L` implies undirected reachability inside `L`. -/
private theorem undirReach_of_reaches_down {E : List (α × α)} {L : Finset α}
    (hdown : ∀ u v, (u, v) ∈ E → v ∈ L → u ∈ L) {a b : α} (hb : b ∈ L) (h : Reaches E a b) :
    a ∈ L ∧ UndirReach E L a b := by
  induction h with
  | refl => exact ⟨hb, .refl⟩
  | @tail c d hac hcd ih =>
    have hcL : c ∈ L := hdown c d hcd hb
    obtain ⟨haL, hreach⟩ := ih hcL
    exact ⟨haL, hreach.tail ⟨hcL, hb, Or.inl hcd⟩⟩

/-- Every term of `phi S k E` is covered by the sum of the two child potentials for any distinct
`a, b ∈ S`. -/
private theorem phi_le_add (S : Finset α) (k : ℕ) (E : List (α × α)) {a b : α}
    (hab : a ≠ b) :
    phi S k E ≤ phi S k ((a, b) :: E) + phi S k ((b, a) :: E) := by
  classical
  let W (E' : List (α × α)) (L : Finset α) : ℕ :=
    if Compat S k E' L then 2 ^ (cc E' L - 1) else 0
  have hrewrite (E' : List (α × α)) : phi S k E' = ∑ L ∈ S.powersetCard (k + 1), W E' L := by
    rw [phi, Finset.sum_filter]
  rw [hrewrite, hrewrite, hrewrite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun L hL => ?_
  by_cases hcompat : Compat S k E L
  swap
  · simp [W, hcompat]
  rw [show W E L = 2 ^ (cc E L - 1) by simp [W, hcompat]]
  obtain ⟨hE, _, hdown⟩ := hcompat
  have hcomp_cons (x y : α) (hnyx : ¬ Reaches E y x) (hxy_down : y ∈ L → x ∈ L) :
      Compat S k ((x, y) :: E) L :=
    ⟨acyclic_cons_iff.mpr ⟨hE, hnyx⟩, hL, fun u v huv hvL =>
      (List.mem_cons.mp huv).elim
        (fun h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hxy_down hvL)
        fun hmem => hdown u v hmem hvL⟩
  by_cases hmerge : a ∈ L ∧ b ∈ L ∧ ¬ UndirReach E L a b
  · obtain ⟨haL, hbL, hreach⟩ := hmerge
    have hc1 := hcomp_cons a b (fun h => hreach (undirReach_symm
      (undirReach_of_reaches_down hdown haL h).2)) fun _ => haL
    have hc2 := hcomp_cons b a (fun h => hreach (undirReach_of_reaches_down hdown hbL h).2)
      fun _ => hbL
    obtain ⟨htwo, hcc1⟩ := cc_cons_of_not_reach haL hbL hreach
    obtain ⟨_, hcc2⟩ := cc_cons_of_not_reach hbL haL (fun h => hreach (undirReach_symm h))
    simp only [W, hc1, hc2, ↓reduceIte, hcc1, hcc2, Nat.sub_sub]
    rw [show cc E L - 1 = (cc E L - 2) + 1 by omega, pow_succ, Nat.mul_two]
  · have hcc : a ∈ L → b ∈ L → UndirReach E L a b := fun ha hb =>
      by_contra fun h => hmerge ⟨ha, hb, h⟩
    by_cases h1 : ¬ Reaches E b a ∧ (b ∈ L → a ∈ L)
    · have : W ((a, b) :: E) L = 2 ^ (cc E L - 1) := by
        simp [W, hcomp_cons a b h1.1 h1.2, cc_cons_eq hcc]
      omega
    · have hnab : ¬ Reaches E a b := fun hab' => h1
        ⟨fun hba => hab (acyclic_not_antisymm hE hab' hba),
          fun hbL => (undirReach_of_reaches_down hdown hbL hab').1⟩
      have hab_mem : a ∈ L → b ∈ L := fun haL =>
        by_contra fun hnb => h1
          ⟨fun hba => hnb (undirReach_of_reaches_down hdown haL hba).1, fun hb => (hnb hb).elim⟩
      have : W ((b, a) :: E) L = 2 ^ (cc E L - 1) := by
        simp [W, hcomp_cons b a hnab hab_mem, cc_cons_eq fun hb ha => undirReach_symm (hcc ha hb)]
      omega

/-- Two linear orders extending `E` answer a comparison `c ≤ d` alike when `E` decides it, that is,
whenever `c` and `d` are distinct elements of `S`. -/
private theorem Extends.rel_iff {S : Finset α} {r₀ : α → α → Prop} {E : List (α × α)}
    {r s : α → α → Prop} (hr : Extends S r₀ E r) (hs : Extends S r₀ E s) {c d : α}
    (hcd : c ∈ S → d ∈ S → c ≠ d → (c, d) ∈ E ∨ (d, c) ∈ E) : r c d ↔ s c d := by
  have := hr.1
  have := hs.1
  rcases eq_or_ne c d with rfl | hne
  · exact iff_of_true (refl_of r c) (refl_of s c)
  have hrdc (h : r d c) : ¬ r c d := fun h' => hne (antisymm h' h)
  have hsdc (h : s d c) : ¬ s c d := fun h' => hne (antisymm h' h)
  by_cases hcS : c ∈ S <;> by_cases hdS : d ∈ S
  · rcases hcd hcS hdS hne with h | h
    · exact iff_of_true (hr.2.1 c d h).2 (hs.2.1 c d h).2
    · exact iff_of_false (hrdc (hr.2.1 d c h).2) (hsdc (hs.2.1 d c h).2)
  · exact iff_of_true (hr.2.2.1 c hcS d hdS) (hs.2.2.1 c hcS d hdS)
  · exact iff_of_false (hrdc (hr.2.2.1 d hdS c hcS)) (hsdc (hs.2.2.1 d hdS c hcS))
  · exact (hr.2.2.2 c hcS d hdS).trans (hs.2.2.2 c hcS d hdS).symm

/-- A positive potential leaves a compatible subset, hence a linear order extending `E`. -/
private theorem exists_extends_of_phi_pos {S : Finset α} {k : ℕ} {r₀ : α → α → Prop}
    [IsLinearOrder α r₀] {E : List (α × α)} (hES : ∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v)
    (hpos : 0 < phi S k E) : ∃ r, Extends S r₀ E r := by
  classical
  obtain ⟨L, hL⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
  obtain ⟨hE, hLP, hdown⟩ := (Finset.mem_filter.mp hL).2
  exact (exists_extends_split hE hES (Finset.mem_powersetCard.mp hLP).1 hdown).imp fun _ h => h.1

/-- Fussenegger–Gabow adversary invariant on input set `S` and rank `k`: the current order `r`
extends a list `E` of strict comparisons within `S` deciding every comparison of the transcript `T`
between distinct elements of `S`, and each answer has kept at least half of the potential. -/
private def FGInv (S : Finset α) (k : ℕ) (r₀ r : α → α → Prop) (T : List (α × α)) : Prop :=
  ∃ E : List (α × α), (∀ u v, (u, v) ∈ E → u ∈ S ∧ v ∈ S ∧ u ≠ v) ∧ Extends S r₀ E r ∧
    (∀ c d, (c, d) ∈ T → c ∈ S → d ∈ S → c ≠ d → (c, d) ∈ E ∨ (d, c) ∈ E) ∧
    0 < phi S k E ∧ phi S k [] ≤ 2 ^ T.length * phi S k E

/-- The Fussenegger–Gabow adversary answers a comparison between distinct elements of `S` by the
orientation keeping at least half of the potential, and every other comparison as before. -/
private theorem fgInv_step {S : Finset α} {k : ℕ} {r₀ r : α → α → Prop} [IsLinearOrder α r₀]
    {T : List (α × α)} (hinv : FGInv S k r₀ r T) (a b : α) :
    ∃ s, IsLinearOrder α s ∧ (∀ c d, (c, d) ∈ T → (r c d ↔ s c d)) ∧
      FGInv S k r₀ s (T ++ [(a, b)]) := by
  obtain ⟨E, hES, hExt, hTE, hpos, hbound⟩ := hinv
  have hlen : 2 ^ (T ++ [(a, b)]).length = 2 * 2 ^ T.length := by
    rw [List.length_append, List.length_singleton, pow_succ, Nat.mul_comm]
  by_cases hinside : a ∈ S ∧ b ∈ S ∧ a ≠ b
  · obtain ⟨haS, hbS, hab⟩ := hinside
    obtain ⟨x, y, hxS, hyS, hxy, hpair, hhalf⟩ : ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
        ((a, b) = (x, y) ∨ (b, a) = (x, y)) ∧ phi S k E ≤ 2 * phi S k ((x, y) :: E) := by
      have := phi_le_add S k E hab
      by_cases h : phi S k ((b, a) :: E) ≤ phi S k ((a, b) :: E)
      · exact ⟨a, b, haS, hbS, hab, Or.inl rfl, by omega⟩
      · exact ⟨b, a, hbS, haS, hab.symm, Or.inr rfl, by omega⟩
    have hES' : ∀ u v, (u, v) ∈ (x, y) :: E → u ∈ S ∧ v ∈ S ∧ u ≠ v := by
      intro u v huv
      rcases List.mem_cons.mp huv with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hxS, hyS, hxy⟩
      · exact hES u v hmem
    obtain ⟨s, hs⟩ := exists_extends_of_phi_pos (k := k) (r₀ := r₀) hES' (by omega)
    have hsE : Extends S r₀ E s :=
      ⟨hs.1, fun u v huv => hs.2.1 u v (List.mem_cons_of_mem _ huv), hs.2.2⟩
    refine ⟨s, hs.1, fun c d hcd => hExt.rel_iff hsE (hTE c d hcd), _, hES', hs, ?_, by omega, ?_⟩
    · intro c d hcd hcS hdS hne
      rcases List.mem_append.mp hcd with hcd | hcd
      · exact (hTE c d hcd hcS hdS hne).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
        rcases hpair with h | h <;> simp [h]
    · rw [hlen, Nat.mul_comm 2, Nat.mul_assoc]
      exact hbound.trans (Nat.mul_le_mul_left _ hhalf)
  · refine ⟨r, hExt.1, fun _ _ _ => Iff.rfl, E, hES, hExt, ?_, hpos, ?_⟩
    · intro c d hcd hcS hdS hne
      rcases List.mem_append.mp hcd with hcd | hcd
      · exact hTE c d hcd hcS hdS hne
      · rcases Prod.mk.inj (List.mem_singleton.mp hcd) with ⟨rfl, rfl⟩
        exact (hinside ⟨hcS, hdS, hne⟩).elim
    · rw [hlen, Nat.mul_assoc]
      exact hbound.trans (Nat.le_mul_of_pos_left _ two_pos)

/-- One-sided Fussenegger–Gabow bound: `k + ⌈log₂ (n.choose (k + 1))⌉` comparisons. -/
private theorem fusseneggerGabow_left {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (hk : k < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      k + Nat.clog 2 (xs.length.choose (k + 1)) ≤ p.countQueries (LEQuery.oracleOf f) := by
  classical
  let S := xs.toFinset
  have hScard : S.card = xs.length := List.toFinset_card_of_nodup hxs
  obtain ⟨r₀, hr₀⟩ := exists_linearOrder α
  have hpos₀ : 0 < phi S k [] := by
    rw [phi_nil, hScard]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.two_pow_pos k)
  obtain ⟨rinit, hinit⟩ := exists_extends_of_phi_pos (r₀ := r₀) (E := []) (by simp) hpos₀
  -- Run the adversary to obtain one order `f` and the comparisons `E` it committed to.
  obtain ⟨f, hf, E, hES, hExt, hTE, hpos, hbound⟩ := LEQuery.exists_adversary_run_from p
    (FGInv S k r₀) rinit hinit.1 ⟨[], by simp, hinit, by simp, hpos₀, by simp⟩
    fun _ _ _ hT a b => fgInv_step hT a b
  let r : α → α → Prop := fun a b => f a b = true
  let oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf f
  set T := LEQuery.queriedPairs oracle p
  obtain ⟨m, hm, -⟩ := hp r oracle fun a b => by simp [oracle, r]
  -- Every compatible `L` equals `S.filter (Reaches E · m)` and has `cc E L = 1`.
  have huniq : ∀ L ∈ (S.powersetCard (k + 1)).filter (Compat S k E),
      L = S.filter (Reaches E · m) ∧ cc E L = 1 := by
    intro L hL
    obtain ⟨hEL, hLP, hdown⟩ := (Finset.mem_filter.mp hL).2
    obtain ⟨hLS, hLcard⟩ := Finset.mem_powersetCard.mp hLP
    obtain ⟨rL, hExtL, hsplit⟩ := exists_extends_split (r₀ := r₀) hEL hES hLS hdown
    have := hExtL.1
    -- `rL` answers every comparison of the run as `f` does, so it drives `p` along the same path.
    let oracleL : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf fun a b => decide (rL a b)
    have hagree : ∀ a b, (a, b) ∈ T → oracle (.le a b) = oracleL (.le a b) := fun a b h => by
      simp only [oracle, oracleL, LEQuery.oracleOf_le]
      exact Bool.eq_iff_iff.mpr ((hExt.rel_iff hExtL (hTE a b h)).trans decide_eq_true_iff.symm)
    obtain ⟨m', hm', hstat, hlo, -⟩ := hp.observedPaths hxs rL oracleL (fun _ _ => rfl)
    have hmm' : m' = m := by
      rw [LEQuery.eval_eq_of_agree _ _ p hagree, hm] at hm'
      exact (Option.some.inj hm').symm
    rw [hmm', LEQuery.queriedPairs_eq_of_agree _ _ p hagree] at hlo
    rw [hmm'] at hstat
    have hmS : m ∈ S := List.mem_toFinset.mpr hstat.mem
    -- Every `x ∈ L` satisfies `rL x m`, and `m ∈ L` since otherwise all `k + 1` keys of `L` would
    -- lie strictly below `m`.
    have hL_le : ∀ x ∈ L, rL x m := fun x =>
      mem_of_card_le_card_filter hsplit (fun _ _ => _root_.trans)
        (by rw [hLcard, hxs.card_eq_countP]; exact hstat.lt_countP_le)
    have hmL : m ∈ L := by
      by_contra hmnotL
      have hsub : L ⊆ S.filter (fun z => z ≠ m ∧ rL z m) := fun x hxL =>
        Finset.mem_filter.mpr ⟨hLS hxL, fun h => hmnotL (h ▸ hxL), hL_le x hxL⟩
      have : (S.filter fun z => z ≠ m ∧ rL z m).card = k :=
        (card_lt_and_gt_of_isOrderStatistic hxs hstat).1
      finset_card
    -- Every `x ∈ L` has an observed path to `m` in `T`, hence a directed path in `E`.
    have hstep_E : ∀ {u v}, SecondMin.ObservedBefore rL T u v → rL v m → (u, v) ∈ E := by
      intro u v ⟨hne, huv, hT⟩ hvm
      have hvS := mem_of_rel_of_mem hExtL.2.2.1 hmS hvm
      have huS := mem_of_rel_of_mem hExtL.2.2.1 hvS huv
      have hmem : (u, v) ∈ E ∨ (v, u) ∈ E :=
        hT.elim (fun h => hTE u v h huS hvS hne) fun h => (hTE v u h hvS huS hne.symm).symm
      exact hmem.resolve_right fun h => hne (antisymm huv (hExtL.2.1 v u h).2)
    have hreach_m : ∀ x ∈ L, Reaches E x m := fun x hxL => by
      suffices ∀ z, Relation.ReflTransGen (SecondMin.ObservedBefore rL T) z m → Reaches E z m from
        this x (hlo x (List.mem_toFinset.mp (hLS hxL)) (hL_le x hxL))
      intro z hz
      induction hz using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head huv hvm ih =>
        exact .head (hstep_E huv (rel_of_reflTransGen_observedBefore hvm)) ih
    refine ⟨?_,
      cc_eq_one hmL fun x hxL => (undirReach_of_reaches_down hdown hmL (hreach_m x hxL)).2⟩
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hxL => ⟨hLS hxL, hreach_m x hxL⟩,
      fun ⟨_, hxm⟩ => (undirReach_of_reaches_down hdown hmL hxm).1⟩
  have hleaf : phi S k E ≤ 1 := by
    calc phi S k E = ((S.powersetCard (k + 1)).filter (Compat S k E)).card := by
            rw [phi, Finset.card_eq_sum_ones]
            exact Finset.sum_congr rfl fun L hL => by simp [(huniq L hL).2]
      _ ≤ ({S.filter (Reaches E · m)} : Finset (Finset α)).card :=
            Finset.card_le_card fun L hL => Finset.mem_singleton.mpr (huniq L hL).1
      _ = 1 := Finset.card_singleton _
  -- Conclude from `n.choose (k + 1) * 2 ^ k = phi S k [] ≤ 2 ^ d * phi S k E ≤ 2 ^ d`.
  refine ⟨f, hf, ?_⟩
  rw [LEQuery.length_queriedPairs, phi_nil, hScard] at hbound
  set d := p.countQueries oracle
  have hbound' : xs.length.choose (k + 1) * 2 ^ k ≤ 2 ^ d :=
    hbound.trans ((Nat.mul_le_mul_left _ hleaf).trans_eq (Nat.mul_one _))
  have hkd : k ≤ d := (Nat.pow_le_pow_iff_right one_lt_two).mp
    ((Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))).trans hbound')
  have := Nat.clog_le_of_le_pow (Nat.le_of_mul_le_mul_right
    (by rwa [← Nat.pow_add, Nat.sub_add_cancel hkd] :
      xs.length.choose (k + 1) * 2 ^ k ≤ 2 ^ (d - k) * 2 ^ k) (Nat.two_pow_pos k))
  omega

/-- **Fussenegger–Gabow comparison lower bound, per program.** For every comparison program
selecting zero-based rank `k < n` on a list of `n` distinct keys, some linear order forces at least
`max (k + ⌈log₂ (n.choose (k + 1))⌉) (n - 1 - k + ⌈log₂ (n.choose k)⌉)` comparisons
([FusseneggerGabow1979]). -/
theorem SelectsRankOn.exists_fusseneggerGabow_le_countQueries {xs : List α} {k : ℕ}
    {p : FreeM (LEQuery α) (Option α)} (hp : SelectsRankOn xs k p) (hxs : xs.Nodup)
    (hk : k < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      max (k + Nat.clog 2 (xs.length.choose (k + 1)))
        (xs.length - 1 - k + Nat.clog 2 (xs.length.choose k)) ≤
        p.countQueries (LEQuery.oracleOf f) := by
  by_cases hside : xs.length - 1 - k + Nat.clog 2 (xs.length.choose k) ≤
      k + Nat.clog 2 (xs.length.choose (k + 1))
  · obtain ⟨f, hf, hbound⟩ := fusseneggerGabow_left hp hxs hk
    exact ⟨f, hf, (Nat.max_eq_left hside).symm ▸ hbound⟩
  · obtain ⟨f, hf, hbound⟩ := fusseneggerGabow_left (hp.flip hxs) hxs (by omega)
    let g : α → α → Bool := fun a b => f b a
    have hg : IsLinearOrder α (fun a b => g a b = true) :=
      inferInstanceAs (IsLinearOrder α (Function.swap fun a b => f a b = true))
    have hcount : (flipQueries p).countQueries (LEQuery.oracleOf f) =
        p.countQueries (LEQuery.oracleOf g) := by
      rw [countQueries_flipQueries]; congr 1
    have hchoose : xs.length.choose (xs.length - 1 - k + 1) = xs.length.choose k := by
      rw [show xs.length - 1 - k + 1 = xs.length - k by omega, Nat.choose_symm (by omega)]
    rw [hcount, hchoose] at hbound
    exact ⟨g, hg, (Nat.max_eq_right (le_of_not_ge hside)).symm ▸ hbound⟩

/-- **Fussenegger–Gabow comparison lower bound for an algorithm.** -/
theorem IsRankSelectAlg.exists_fusseneggerGabow_le_countQueries {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg)
    {xs : List α} (hxs : xs.Nodup) (hk : rank xs.length < xs.length) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      max (rank xs.length + Nat.clog 2 (xs.length.choose (rank xs.length + 1)))
        (xs.length - 1 - rank xs.length + Nat.clog 2 (xs.length.choose (rank xs.length))) ≤
        (alg xs).countQueries (LEQuery.oracleOf f) :=
  (halg.correct xs hxs hk).exists_fusseneggerGabow_le_countQueries hxs hk

/-- **Fussenegger–Gabow lower bound**, as a `Cslib.Query.LowerBound` over an infinite type. -/
theorem IsRankSelectAlg.lowerBound_fusseneggerGabow_infinite [Infinite α] {rank : ℕ → ℕ}
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankSelectAlg rank alg) :
    LowerBound alg List.length (fun n =>
      if rank n < n then
        max (rank n + Nat.clog 2 (n.choose (rank n + 1)))
          (n - 1 - rank n + Nat.clog 2 (n.choose (rank n)))
      else 0) :=
  lowerBound_of_exists_oracle fun hxs hk => halg.exists_fusseneggerGabow_le_countQueries hxs hk

/-- **Optimality of `Cslib.Query.medianFive`.** Any comparison program selecting the median of
five distinct keys makes, on some linear order, at least as many comparisons as `medianFive`
makes on every oracle (namely `6`). -/
theorem SelectsRankOn.exists_medianFive_countQueries_le {x : Fin 5 → α}
    (hx : Function.Injective x) {p : FreeM (LEQuery α) (Option α)}
    (hp : SelectsRankOn [x 0, x 1, x 2, x 3, x 4] 2 p)
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      (medianFive x).countQueries oracle ≤ p.countQueries (LEQuery.oracleOf f) := by
  have hnodup : ([x 0, x 1, x 2, x 3, x 4] : List α).Nodup := by
    have hfin : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
    simpa [List.map] using hfin.map hx
  obtain ⟨f, hf, hbound⟩ := hp.exists_fusseneggerGabow_le_countQueries hnodup (by simp)
  refine ⟨f, hf, ?_⟩
  rw [medianFive_countQueries]
  exact le_trans (by decide : 6 ≤ max (2 + Nat.clog 2 ((5 : ℕ).choose 3))
    (5 - 1 - 2 + Nat.clog 2 ((5 : ℕ).choose 2))) hbound

end FusseneggerGabow

end Cslib.Query
