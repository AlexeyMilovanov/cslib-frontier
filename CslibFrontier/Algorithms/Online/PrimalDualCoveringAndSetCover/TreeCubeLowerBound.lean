/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree–Hypercube Deterministic Online Set Cover Lower Bound

This module formalizes the deterministic tree–hypercube lower bound for online set cover from
[AlonAwerbuchAzarBuchbinderNaor2009]. On the `(k, r)` tree–hypercube set system of `m = r ^ k` sets
and `n = ∑ i < k, r ^ i * 2 ^ r` elements, every deterministic monotone online set cover algorithm
(`IsDetOnlineSetCover`) can be forced to select at least `k * (r - 1)` sets on a request sequence
covered by a single optimal set (`OPT = 1`), yielding the quantitative bound
`log m · log n / (log log m + log log n) ≤ 6 * ALG`.

## Main definitions

* `Cslib.Algorithms.Online.PrimalDualCovering.IsDetOnlineSetCover`: deterministic monotone online
  set cover algorithm interface.
* `Cslib.Algorithms.Online.PrimalDualCovering.TreeCubeElem`, `TreeCubeSet`, `treeCubeCovers`:
  ground-set elements, set indices, and incidence predicate of the `(k, r)` tree–hypercube family.

## Main results

* `Cslib.Algorithms.Online.PrimalDualCovering.card_treeCube`: exact cardinalities `m = r ^ k` and
  `n = ∑ i ∈ range k, r ^ i * 2 ^ r`.
* `Cslib.Algorithms.Online.PrimalDualCovering.exists_treeCube_lower_bound`: every deterministic
  online set cover algorithm selects at least `k * (r - 1)` sets vs `OPT = 1`.
* `Cslib.Algorithms.Online.PrimalDualCovering.exists_binaryTree_setCover_lower_bound`: binary-tree
  specialization (`r = 2`) giving `k = log₂ m ≤ ALG` vs `OPT = 1`.
* `Cslib.Algorithms.Online.PrimalDualCovering.log_mul_log_le_treeCube_alg`: quantitative
  `Ω(log m · log n / (log log m + log log n))` lower bound under `k * log r ≤ r` (`1 ≤ k`,
  `4 ≤ r`).

## Implementation notes

* The inner per-level adversary (`treeCube_level_adversary`) and outer multi-level adversary
  (`treeCube_outer_adversary`) record their invariants in private `Prop`-valued structures
  (`LevelState`, `OuterLevelWitness`, `OuterState`) so witness extraction in
  `exists_treeCube_lower_bound` uses named fields directly without tuple-projection chains.
* The logarithmic parameter estimates are packaged in `TreeCubeLogBounds`, keeping this module
  independent of the fractional-covering and probabilistic rounding submodules.

## References

* [N. Alon, B. Awerbuch, Y. Azar, N. Buchbinder, and J. Naor, *The Online Set Cover
  Problem*][AlonAwerbuchAzarBuchbinderNaor2009]
-/

public section

namespace Cslib.Algorithms.Online.PrimalDualCovering

open Finset
open scoped BigOperators

/-- Valid deterministic monotone online set cover algorithm. -/
@[expose] def IsDetOnlineSetCover {X S : Type} (covers : S → X → Prop)
    (alg : List X → Finset S) : Prop :=
  (∀ reqs x, alg reqs ⊆ alg (reqs ++ [x])) ∧
    ∀ reqs x, (∃ s, covers s x) → ∃ s ∈ alg (reqs ++ [x]), covers s x

/-- Ground-set elements of the `(k, r)` tree–hypercube set system. -/
abbrev TreeCubeElem (k r : ℕ) : Type := Σ i : Fin k, (Fin i.val → Fin r) × (Fin r → Bool)

/-- Set indices of the `(k, r)` tree–hypercube set system (`m = r ^ k` sets). -/
abbrev TreeCubeSet (k r : ℕ) : Type := Fin k → Fin r

/-- Incidence predicate of the `(k, r)` tree–hypercube set system. -/
@[expose] def treeCubeCovers {k r : ℕ} (f : TreeCubeSet k r) : TreeCubeElem k r → Prop
  | ⟨i, (pref, mask)⟩ =>
      (∀ j : Fin i.val, f ⟨j.val, j.isLt.trans i.isLt⟩ = pref j) ∧ mask (f i) = true

/-- Exact cardinalities of the `(k, r)` tree–hypercube set system. -/
theorem card_treeCube (k r : ℕ) :
    Fintype.card (TreeCubeSet k r) = r ^ k ∧
      Fintype.card (TreeCubeElem k r) = ∑ i ∈ range k, r ^ i * 2 ^ r := by
  constructor
  · simp only [TreeCubeSet, Fintype.card_fun, Fintype.card_fin]
  · simp only [TreeCubeElem, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    exact Fin.sum_univ_eq_sum_range (fun i => r ^ i * 2 ^ r) k

private theorem isDetOnlineSetCover_mono_append {X S : Type} {covers : S → X → Prop}
    {alg : List X → Finset S} (halg : IsDetOnlineSetCover covers alg) (reqs₁ reqs₂ : List X) :
    alg reqs₁ ⊆ alg (reqs₁ ++ reqs₂) := by
  induction reqs₂ using List.reverseRecOn with
  | nil => simp only [List.append_nil, Finset.Subset.refl]
  | append_singleton rs x ih =>
    rw [← List.append_assoc]
    exact Finset.Subset.trans ih (halg.1 (reqs₁ ++ rs) x)

section TreeCubeAdversary

variable {k r : ℕ}

/-- Inner-loop state at level `i`: `t` distinct branch coordinates `B` have been forced into
`alg reqs` along prefix `p`. -/
private structure LevelState (alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r))
    (i : ℕ) (hi : i < k) (p : Fin i → Fin r)
    (reqs₀ reqs : List (TreeCubeElem k r)) (B : Finset (Fin r)) (t : ℕ) : Prop where
  prefix_le : reqs₀ <+: reqs
  nodup : reqs.Nodup
  mem_or_level : ∀ e ∈ reqs, e ∈ reqs₀ ∨
    ∃ S : Finset (Fin r),
      S.card < t ∧ S ⊆ B ∧ e = ⟨⟨i, hi⟩, (p, fun b => decide (b ∉ S))⟩
  card_eq : B.card = t
  witness : ∀ b ∈ B, ∃ f ∈ alg reqs,
    (∀ j : Fin i, f ⟨j.val, j.isLt.trans hi⟩ = p j) ∧ f ⟨i, hi⟩ = b

/-- Per-level distinct-set witness block accumulated across the first `m` levels. -/
private structure OuterLevelWitness {m : ℕ} (hm : m ≤ k)
    (alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r))
    (reqs : List (TreeCubeElem k r)) (p : Fin m → Fin r)
    (i : Fin m) (B : Finset (Fin r)) : Prop where
  card_eq : B.card = r - 1
  root_notMem : p i ∉ B
  witness : ∀ b ∈ B, ∃ f ∈ alg reqs,
    (∀ j : Fin i.val, f ⟨j.val, j.isLt.trans (i.isLt.trans_le hm)⟩ =
      p ⟨j.val, j.isLt.trans i.isLt⟩) ∧
    f ⟨i.val, i.isLt.trans_le hm⟩ = b

/-- Outer-loop state after processing the first `m` levels of the tree–hypercube. -/
private structure OuterState {m : ℕ} (hm : m ≤ k)
    (alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r))
    (reqs : List (TreeCubeElem k r)) (p : Fin m → Fin r)
    (Bs : Fin m → Finset (Fin r)) : Prop where
  nodup : reqs.Nodup
  level_lt : ∀ e ∈ reqs, e.1.val < m
  covered_by_ext : ∀ e ∈ reqs, ∀ f : TreeCubeSet k r,
    (∀ j : Fin m, f ⟨j.val, j.isLt.trans_le hm⟩ = p j) → treeCubeCovers f e
  levels : ∀ i : Fin m, OuterLevelWitness hm alg reqs p i (Bs i)

private theorem treeCube_level_adversary (hr : 2 ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg)
    (i : ℕ) (hi : i < k) (p : Fin i → Fin r) (reqs₀ : List (TreeCubeElem k r))
    (hnod₀ : reqs₀.Nodup) (hlt₀ : ∀ e ∈ reqs₀, e.1.val < i) :
    ∀ t ≤ r - 1, ∃ (reqs : List (TreeCubeElem k r)) (B : Finset (Fin r)),
      LevelState alg i hi p reqs₀ reqs B t := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨reqs₀, ∅, ⟨List.prefix_refl _, hnod₀, fun _ he => Or.inl he,
      Finset.card_empty, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  | succ t ih =>
    intro ht
    obtain ⟨reqs, B, hst⟩ := ih (by omega)
    have hcard_lt : B.card < (Finset.univ : Finset (Fin r)).card := by
      rw [hst.card_eq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b0, _, hb0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    -- Request the element banning all coordinates already forced into `B`.
    let eNew : TreeCubeElem k r := ⟨⟨i, hi⟩, (p, fun b => decide (b ∉ B))⟩
    have hcov_ex : ∃ f : TreeCubeSet k r, treeCubeCovers f eNew := by
      refine ⟨fun l => if hlt : l.val < i then p ⟨l.val, hlt⟩ else b0, ?_, ?_⟩
      · intro j
        simp only [j.isLt, ↓reduceDIte]
      · simp only [lt_self_iff_false, ↓reduceDIte, decide_eq_true_eq]
        exact hb0
    obtain ⟨fNew, hfNew_mem, hfNew_cov⟩ := halg.2 reqs eNew hcov_ex
    have hbNew_not : fNew ⟨i, hi⟩ ∉ B := by
      have h := hfNew_cov.2
      simp only [decide_eq_true_eq] at h
      exact h
    have heNew_not : eNew ∉ reqs := fun hmem_new => by
      rcases hst.mem_or_level eNew hmem_new with he0 | ⟨S, hScard, _, heq⟩
      · exact lt_irrefl i (hlt₀ eNew he0)
      · have hmask : (fun b : Fin r => decide (b ∉ B)) = (fun b : Fin r => decide (b ∉ S)) :=
          congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
        have hSB : B = S := by
          ext b
          have hb := congrFun hmask b
          simp only [decide_eq_decide] at hb
          tauto
        have hcardB := hst.card_eq
        rw [hSB] at hcardB
        omega
    -- Record the newly forced coordinate `fNew ⟨i, hi⟩` in `B`.
    refine ⟨reqs ++ [eNew], insert (fNew ⟨i, hi⟩) B,
      ⟨hst.prefix_le.trans (List.prefix_append reqs [eNew]),
        List.nodup_append.mpr ⟨hst.nodup, List.nodup_singleton eNew, fun x hx y hy => by
          simp only [List.mem_singleton] at hy
          subst hy
          exact fun h => heNew_not (h ▸ hx)⟩,
        ?_, by rw [Finset.card_insert_of_notMem hbNew_not, hst.card_eq], ?_⟩⟩
    · intro e he
      rcases List.mem_append.mp he with her | hee
      · rcases hst.mem_or_level e her with he0 | ⟨S, hScard, hSB, heq⟩
        · exact Or.inl he0
        · exact Or.inr ⟨S, Nat.lt_succ_of_lt hScard, hSB.trans (Finset.subset_insert _ _), heq⟩
      · simp only [List.mem_singleton] at hee
        subst hee
        have hcardB := hst.card_eq
        exact Or.inr ⟨B, by omega, Finset.subset_insert _ _, rfl⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbB
      · exact ⟨fNew, hfNew_mem, hfNew_cov.1, rfl⟩
      · obtain ⟨f, hf, hfp, hfb⟩ := hst.witness b hbB
        exact ⟨f, halg.1 reqs eNew hf, hfp, hfb⟩

private theorem treeCube_outer_step_covers {m : ℕ} (hm : m + 1 ≤ k)
    {reqs₀ reqs : List (TreeCubeElem k r)} {p₀ : Fin m → Fin r} {B : Finset (Fin r)}
    {bStar : Fin r} (hbStar : bStar ∉ B)
    (hcov₀ : ∀ e ∈ reqs₀, ∀ f : TreeCubeSet k r,
      (∀ j : Fin m, f ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩ = p₀ j) →
      treeCubeCovers f e)
    (hmem : ∀ e ∈ reqs, e ∈ reqs₀ ∨
      ∃ S : Finset (Fin r),
        S.card < r - 1 ∧ S ⊆ B ∧ e = ⟨⟨m, hm⟩, (p₀, fun b => decide (b ∉ S))⟩) :
    ∀ e ∈ reqs, ∀ f : TreeCubeSet k r,
      (∀ j : Fin (m + 1),
        f ⟨j.val, j.isLt.trans_le hm⟩ = Fin.snoc (α := fun _ => Fin r) p₀ bStar j) →
      treeCubeCovers f e := by
  intro e he f hf
  rcases hmem e he with he0 | ⟨S, _, hSB, heq⟩
  · exact hcov₀ e he0 f fun j => by
      have := hf j.castSucc
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using this
  · rw [heq]
    constructor
    · intro j
      have h1 := hf j.castSucc
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h1
    · have hf_last := hf (Fin.last m)
      simp only [Fin.snoc_last, Fin.val_last] at hf_last
      change decide (f ⟨m, hm⟩ ∉ S) = true
      rw [hf_last, decide_eq_true_eq]
      exact fun hmemS => hbStar (hSB hmemS)

private theorem treeCube_outer_adversary (hr : 2 ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ∃ (reqs : List (TreeCubeElem k r)) (p : Fin m → Fin r)
        (Bs : Fin m → Finset (Fin r)),
        OuterState hm alg reqs p Bs := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], Fin.elim0, Fin.elim0, ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun i => i.elim0⟩⟩
  | succ m ih =>
    intro hm
    obtain ⟨reqs₀, p₀, Bs₀, hst₀⟩ := ih (by omega)
    have hm_lt : m < k := by omega
    obtain ⟨reqs, B, hlev⟩ := treeCube_level_adversary hr halg m hm_lt p₀ reqs₀
      hst₀.nodup hst₀.level_lt (r - 1) (le_refl _)
    have hcard_lt : B.card < (Finset.univ : Finset (Fin r)).card := by
      rw [hlev.card_eq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨bStar, _, hbStar⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    -- Extend the optimal path `p₀` by the unique unforced branch `bStar ∉ B`.
    let p : Fin (m + 1) → Fin r := Fin.snoc p₀ bStar
    let Bs : Fin (m + 1) → Finset (Fin r) := Fin.snoc Bs₀ B
    obtain ⟨suf, hsuf⟩ := hlev.prefix_le
    have hmono_alg : alg reqs₀ ⊆ alg reqs := by
      rw [← hsuf]
      exact isDetOnlineSetCover_mono_append halg reqs₀ suf
    refine ⟨reqs, p, Bs,
      ⟨hlev.nodup, ?_, treeCube_outer_step_covers hm hbStar hst₀.covered_by_ext hlev.mem_or_level,
        ?_⟩⟩
    · intro e he
      rcases hlev.mem_or_level e he with he0 | ⟨_, _, _, heq⟩
      · have := hst₀.level_lt e he0
        omega
      · rw [heq]
        dsimp only
        omega
    · intro i
      cases i using Fin.lastCases with
      | last =>
        refine ⟨by simpa only [Bs, Fin.snoc_last] using hlev.card_eq,
          by simpa only [p, Bs, Fin.snoc_last] using hbStar, fun b hb => ?_⟩
        simp only [Bs, Fin.snoc_last] at hb
        obtain ⟨f, hf, hfp, hfb⟩ := hlev.witness b hb
        refine ⟨f, hf, fun j => ?_, hfb⟩
        change f ⟨j.val, j.isLt.trans hm⟩ = Fin.snoc (α := fun _ => Fin r) p₀ bStar j.castSucc
        rw [Fin.snoc_castSucc]
        exact hfp j
      | cast i' =>
        have hw0 := hst₀.levels i'
        refine ⟨by simpa only [Bs, Fin.snoc_castSucc] using hw0.card_eq,
          by simpa only [p, Bs, Fin.snoc_castSucc] using hw0.root_notMem, fun b hb => ?_⟩
        simp only [Bs, Fin.snoc_castSucc] at hb
        obtain ⟨f, hf, hfp, hfb⟩ := hw0.witness b hb
        refine ⟨f, hmono_alg hf, fun j => ?_, hfb⟩
        change f ⟨j.val, _⟩ =
          Fin.snoc (α := fun _ => Fin r) p₀ bStar (⟨j.val, j.isLt.trans i'.isLt⟩ : Fin m).castSucc
        rw [Fin.snoc_castSucc]
        exact hfp j

/-- **AAABN deterministic online set cover lower bound (`[AlonAwerbuchAzarBuchbinderNaor2009]`):**
`k * (r - 1)` sets selected vs `OPT = 1` on the `(k, r)` tree–hypercube family. -/
theorem exists_treeCube_lower_bound (hr : 2 ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    ∃ (reqs : List (TreeCubeElem k r)) (fStar : TreeCubeSet k r),
      reqs.Nodup ∧ (∀ e ∈ reqs, treeCubeCovers fStar e) ∧ k * (r - 1) ≤ #(alg reqs) := by
  classical
  obtain ⟨reqs, fStar, Bs, hst⟩ := treeCube_outer_adversary hr halg k (le_refl k)
  refine ⟨reqs, fStar, hst.nodup, fun e he => hst.covered_by_ext e he fStar (fun _ => rfl), ?_⟩
  -- Pick one witness set per `(level, forced branch)` pair and show they are pairwise distinct.
  let pick : (Σ i : Fin k, {b : Fin r // b ∈ Bs i}) → TreeCubeSet k r := fun x =>
    ((hst.levels x.1).witness x.2.val x.2.property).choose
  have hpick_mem : ∀ x, pick x ∈ alg reqs := fun x =>
    ((hst.levels x.1).witness x.2.val x.2.property).choose_spec.1
  have hpick_inj : Function.Injective pick := by
    rintro ⟨i₁, b₁, hb₁⟩ ⟨i₂, b₂, hb₂⟩ heq
    dsimp only [pick] at heq
    have hs1 := ((hst.levels i₁).witness b₁ hb₁).choose_spec.2
    have hs2 := ((hst.levels i₂).witness b₂ hb₂).choose_spec.2
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | heqi | hgt
      · have h1 := hs1.2
        have h2 := hs2.1 ⟨i₁.val, hlt⟩
        rw [← heq] at h2
        exact absurd ((h2.symm.trans h1) ▸ hb₁) (hst.levels i₁).root_notMem
      · exact heqi
      · have h2 := hs2.2
        have h1 := hs1.1 ⟨i₂.val, hgt⟩
        rw [heq] at h1
        exact absurd ((h1.symm.trans h2) ▸ hb₂) (hst.levels i₂).root_notMem
    subst hi_eq
    have hb_eq : b₁ = b₂ := by
      have h1 := hs1.2
      have h2 := hs2.2
      rw [heq] at h1
      exact h1.symm.trans h2
    subst hb_eq
    rfl
  have hcard_dom : Fintype.card (Σ i : Fin k, {b : Fin r // b ∈ Bs i}) = k * (r - 1) := by
    simp only [Fintype.card_sigma, Fintype.card_coe]
    calc
      ∑ i : Fin k, (Bs i).card = ∑ _ : Fin k, (r - 1) :=
        Finset.sum_congr rfl fun i _ => (hst.levels i).card_eq
      _ = k * (r - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    k * (r - 1) = Fintype.card (Σ i : Fin k, {b : Fin r // b ∈ Bs i}) := hcard_dom.symm
    _ = (Finset.univ.image pick).card := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
    _ ≤ #(alg reqs) := Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ => hpick_mem x)

/-- **Binary-tree specialization (`r = 2`):** `k = log₂ m ≤ #(alg reqs)` vs `OPT = 1`. -/
theorem exists_binaryTree_setCover_lower_bound
    {alg : List (TreeCubeElem k 2) → Finset (TreeCubeSet k 2)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    ∃ (reqs : List (TreeCubeElem k 2)) (fStar : TreeCubeSet k 2),
      (∀ e ∈ reqs, treeCubeCovers fStar e) ∧ k ≤ #(alg reqs) := by
  obtain ⟨reqs, fStar, _, hcov, hcard⟩ := exists_treeCube_lower_bound (le_refl 2) halg
  exact ⟨reqs, fStar, hcov, by simpa only [Nat.reduceSub, mul_one] using hcard⟩

/-! ### Quantitative `Ω(log m · log n / (log log m + log log n))` Bound -/

/-- Logarithmic dimension bounds for the `(k, r)` tree–hypercube family. -/
private structure TreeCubeLogBounds (k r : ℕ) : Prop where
  log_m_eq : Real.log (Fintype.card (TreeCubeSet k r) : ℝ) = (k : ℝ) * Real.log (r : ℝ)
  denom_pos : 0 < Real.log (Real.log (Fintype.card (TreeCubeSet k r) : ℝ)) +
    Real.log (Real.log (Fintype.card (TreeCubeElem k r) : ℝ))
  denom_ge : (1 / 2 : ℝ) * Real.log (r : ℝ) ≤
    Real.log (Real.log (Fintype.card (TreeCubeSet k r) : ℝ)) +
      Real.log (Real.log (Fintype.card (TreeCubeElem k r) : ℝ))
  log_n_le : Real.log (Fintype.card (TreeCubeElem k r) : ℝ) ≤ 2 * (r : ℝ)

private theorem treeCube_log_n_upper (hk : 1 ≤ k) (hr : 4 ≤ r)
    (hkr : (k : ℝ) * Real.log r ≤ r) :
    Real.log (Fintype.card (TreeCubeElem k r) : ℝ) ≤ 2 * (r : ℝ) := by
  have hn_card := (card_treeCube k r).2
  set n := Fintype.card (TreeCubeElem k r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    real_log [h2e]
  have hn_pos : 0 < n := by
    rw [hn_card]
    have h0 : 0 ∈ range k := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => r ^ i * 2 ^ r) (fun _ _ => Nat.zero_le _) h0
    simp only [pow_zero, one_mul] at hle
    exact lt_of_lt_of_le (Nat.two_pow_pos r) hle
  have hsum_geom : ∀ t : ℕ, ∑ i ∈ range t, r ^ i ≤ r ^ t := by
    intro t
    induction t with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : r ^ j * 2 ≤ r ^ j * r := Nat.mul_le_mul_left (r ^ j) (by omega)
      omega
  have hn_le : n ≤ r ^ k * 2 ^ r := by
    rw [hn_card, ← Finset.sum_mul]
    exact Nat.mul_le_mul_right (2 ^ r) (hsum_geom k)
  have hn_real : (n : ℝ) ≤ (r : ℝ) ^ k * (2 : ℝ) ^ r := by exact_mod_cast hn_le
  real_log [hn_real]

private theorem treeCube_log_bounds (hk : 1 ≤ k) (hr : 4 ≤ r)
    (hkr : (k : ℝ) * Real.log r ≤ r) : TreeCubeLogBounds k r := by
  obtain ⟨hm_card, hn_card⟩ := card_treeCube k r
  set m := Fintype.card (TreeCubeSet k r)
  set n := Fintype.card (TreeCubeElem k r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    real_log [he4]
  have hlogm_eq : Real.log (m : ℝ) = (k : ℝ) * Real.log (r : ℝ) := by
    rw [hm_card, Nat.cast_pow, Real.log_pow]
  have hlogr_gt1 : 1 < Real.log (r : ℝ) := by
    have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
    real_log [Real.exp_one_lt_d9, hr4]
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [hlogm_eq]
    cast_nlinarith
  have hloglogm_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hlogm_gt1
  have hn_ge : (2 ^ r : ℕ) ≤ n := by
    rw [hn_card]
    have h0 : 0 ∈ range k := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => r ^ i * 2 ^ r) (fun _ _ => Nat.zero_le _) h0
    simpa only [pow_zero, one_mul] using hle
  have hlogn_ge : (r : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h2rn : (2 : ℝ) ^ r ≤ n := by exact_mod_cast hn_ge
    real_log [h2rn]
  have hlogn_ge_half_r : (r : ℝ) / 2 ≤ Real.log (n : ℝ) := by nlinarith
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by cast_linarith
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hdenom_ge : (1 / 2 : ℝ) * Real.log (r : ℝ) ≤
      Real.log (Real.log (m : ℝ)) + Real.log (Real.log (n : ℝ)) := by
    have hsq : (r : ℝ) ≤ ((r : ℝ) / 2) ^ (2 : ℕ) := by cast_nlinarith
    real_log [hsq, hlogn_ge_half_r]
  exact
    { log_m_eq := hlogm_eq
      denom_pos := by linarith
      denom_ge := hdenom_ge
      log_n_le := treeCube_log_n_upper hk hr hkr }

/-- **Quantitative `Ω(log m · log n / (log log m + log log n))` lower bound**
(`k * log r ≤ r`, `[AlonAwerbuchAzarBuchbinderNaor2009]`). -/
theorem log_mul_log_le_treeCube_alg (hk : 1 ≤ k) (hr : 4 ≤ r)
    (hkr : (k : ℝ) * Real.log r ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    0 < Real.log (Real.log (Fintype.card (TreeCubeSet k r))) +
        Real.log (Real.log (Fintype.card (TreeCubeElem k r))) ∧
      ∃ (reqs : List (TreeCubeElem k r)) (fStar : TreeCubeSet k r),
        (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
        Real.log (Fintype.card (TreeCubeSet k r)) * Real.log (Fintype.card (TreeCubeElem k r)) /
          (Real.log (Real.log (Fintype.card (TreeCubeSet k r))) +
            Real.log (Real.log (Fintype.card (TreeCubeElem k r)))) ≤
          6 * (#(alg reqs) : ℝ) := by
  set m := Fintype.card (TreeCubeSet k r)
  set n := Fintype.card (TreeCubeElem k r)
  have hlogs := treeCube_log_bounds hk hr hkr
  refine ⟨hlogs.denom_pos, ?_⟩
  obtain ⟨reqs, fStar, _, hcov, hcard⟩ := exists_treeCube_lower_bound (by omega : 2 ≤ r) halg
  refine ⟨reqs, fStar, hcov, ?_⟩
  have hcard_real : (k : ℝ) * ((r : ℝ) - 1) ≤ (#(alg reqs) : ℝ) := by
    have h1 : ((k * (r - 1) : ℕ) : ℝ) ≤ (#(alg reqs) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1
    exact h1
  have h6alg : 4 * ((k : ℝ) * (r : ℝ)) ≤ 6 * (#(alg reqs) : ℝ) := by
    have h34 : (3 / 4 : ℝ) * (r : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith
    have hk_mul : (3 / 4 : ℝ) * ((k : ℝ) * (r : ℝ)) ≤ (k : ℝ) * ((r : ℝ) - 1) := by nlinarith
    linarith
  have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by cast_linarith)
  rw [div_le_iff₀ hlogs.denom_pos]
  calc
    Real.log (m : ℝ) * Real.log (n : ℝ)
        ≤ ((k : ℝ) * Real.log (r : ℝ)) * (2 * (r : ℝ)) := by
          rw [hlogs.log_m_eq]
          exact mul_le_mul_of_nonneg_left hlogs.log_n_le (by positivity)
    _ = 4 * ((k : ℝ) * (r : ℝ)) * ((1 / 2 : ℝ) * Real.log (r : ℝ)) := by ring
    _ ≤ 6 * (#(alg reqs) : ℝ) * (Real.log (Real.log (m : ℝ)) + Real.log (Real.log (n : ℝ))) :=
      mul_le_mul h6alg hlogs.denom_ge (by positivity) (by positivity)

end TreeCubeAdversary

end Cslib.Algorithms.Online.PrimalDualCovering
