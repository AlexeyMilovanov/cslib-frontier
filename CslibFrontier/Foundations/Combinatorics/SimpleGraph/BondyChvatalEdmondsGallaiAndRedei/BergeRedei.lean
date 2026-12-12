/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Perm

import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Berge's Digraph-Complement Parity Theorem and Rédei's Odd-Path Theorem

Zero-`Real` formalization of tournament relations (`IsTournament`), directed Hamiltonian paths
(`IsDigraphHamPath`), Berge's universal digraph-complement Hamiltonian-path parity theorem, and
Rédei's (1934) odd-Hamiltonian-path theorem for finite tournaments.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsTournament`: irreflexive complete oriented relation.
* `Cslib.Combinatorics.HamiltonianAndGallai.IsDigraphHamPath`: directed Hamiltonian path encoded
  as a permutation `Equiv.Perm (Fin n)`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.digraph_hamPath_card_mod_two_eq_compl`: Berge's
  universal parity identity between the Hamiltonian path counts of a digraph and its complement.
* `Cslib.Combinatorics.HamiltonianAndGallai.redei_odd_tournament_hamPaths_fin`,
  `Cslib.Combinatorics.HamiltonianAndGallai.redei_exists_and_odd_tournament_hamPaths`: Rédei's
  theorem that every nonempty finite tournament has an odd number of directed Hamiltonian paths.

## Implementation notes

Berge's parity identity is proved over `ZMod 2` by expanding the indicator product
`∏ i, (1 + 1_E(p i, p (i + 1)))` over proper subsets `S ⊂ Fin (n - 1)` and pairing the
resulting configurations `(S, p)` via the fixed-point-free block-swap involution `bergePhi`, which
swaps the first two maximal contiguous runs of `S`. Rédei's theorem then follows by arc-flip
invariance (`tour_flip_parity`) and induction on the number of backward arcs relative to a fixed
linear order on `Fin n`, whose base case is the transitive tournament with unique Hamiltonian path
`1 : Equiv.Perm (Fin n)`.

## References

* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Sci. Szeged **7** (1934), 39–43.
* C. Berge, *Graphs and Hypergraphs*, North-Holland, Amsterdam, 1973, Ch. 10, §2.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Tournaments and directed Hamiltonian paths -/

/-- A tournament relation: irreflexive and oriented uniquely on every unordered pair of distinct
vertices. -/
structure IsTournament {V : Type u} (T : V → V → Prop) : Prop where
  /-- No vertex beats itself. -/
  irrefl : ∀ v : V, ¬ T v v
  /-- Between every pair of distinct vertices, exactly one directed arc is present. -/
  complete : ∀ u v : V, u ≠ v → (T u v ↔ ¬ T v u)

/-- A permutation `p : Equiv.Perm (Fin n)` is a directed Hamiltonian path of `D`. -/
@[expose] def IsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin (n - 1), D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

instance instDecidablePredIsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D] :
    DecidablePred (IsDigraphHamPath D) :=
  fun _ => by
    unfold IsDigraphHamPath
    infer_instance

/-! ### Berge's block-swap involution and complement parity theorem -/

private def bergeBlockSwapFun (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) : Fin n :=
  if h1 : j.val < b then ⟨j.val + a, by omega⟩
  else if h2 : j.val < a + b then ⟨j.val - b, by omega⟩
  else j

private lemma bergeBlockSwapFun_invol (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) :
    bergeBlockSwapFun n b a (by omega) (bergeBlockSwapFun n a b hab j) = j := by
  dsimp only [bergeBlockSwapFun]
  by_cases h1 : j.val < b
  · have ha1 : ¬ (j.val + a < a) := by omega
    have ha2 : j.val + a < b + a := by omega
    simp only [h1, ha1, ha2, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    omega
  · by_cases h2 : j.val < a + b
    · have ha1 : j.val - b < a := by omega
      simp only [h1, h2, ha1, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · have ha1 : ¬ (j.val < a) := by omega
      have ha2 : ¬ (j.val < b + a) := by omega
      simp only [h1, h2, ha1, ha2, ↓reduceDIte]

private def bergeBlockSwap (n a b : ℕ) (hab : a + b ≤ n) : Equiv.Perm (Fin n) where
  toFun := bergeBlockSwapFun n a b hab
  invFun := bergeBlockSwapFun n b a (by omega)
  left_inv := bergeBlockSwapFun_invol n a b hab
  right_inv := bergeBlockSwapFun_invol n b a (by omega)

private lemma bergeBlockSwap_apply (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) :
    bergeBlockSwap n a b hab j = bergeBlockSwapFun n a b hab j := rfl

private def bergeFirstBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h : (Finset.univ \ S).Nonempty then ((Finset.univ \ S).min' h).val else n - 1

private def bergeSecondBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h1 : (Finset.univ \ S).Nonempty then
    let r := (Finset.univ \ S).min' h1
    if h2 : ((Finset.univ \ S).erase r).Nonempty then
      (((Finset.univ \ S).erase r).min' h2).val
    else n - 1
  else n - 1

private def bergePhi (n : ℕ) (x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1)) × Equiv.Perm (Fin n) :=
  if hlt : bergeFirstBreak n x.fst < bergeSecondBreak n x.fst ∧
      bergeSecondBreak n x.fst ≤ n - 1 then
    let r := bergeFirstBreak n x.fst
    let s := bergeSecondBreak n x.fst
    let a := r + 1
    let b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ x.fst)
    (S', (bergeBlockSwap n a b (by omega)).trans x.snd)
  else x

/-- Proper-subset expansion of `IsDigraphHamPath D` over `ZMod 2` in terms of the complement
digraph `E u v := u ≠ v ∧ ¬ D u v`. -/
private lemma hamPath_zmod2_expansion {n : ℕ}
    (D : Fin n → Fin n → Prop) [DecidableRel D] :
    let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
    ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) +
        ((Finset.univ.filter fun x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n) =>
          x.fst ≠ Finset.univ ∧
            ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)).card :
          ZMod 2) := by
  intro E
  have hD_ind (p : Equiv.Perm (Fin n)) :
      (if IsDigraphHamPath D p then (1 : ZMod 2) else 0) =
        ∏ i : Fin (n - 1),
          (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) := by
    have hstep : ∀ i : Fin (n - 1),
        (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
          if D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
      intro i
      have hne : p ⟨i.val, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val (p.injective h)
        dsimp only at hv
        omega
      by_cases hD : D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
      · simp [E, hD]
      · have hE : E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := ⟨hne, hD⟩
        simp only [hD, hE, ↓reduceIte]
        decide
    simp only [hstep]
    by_cases hP : IsDigraphHamPath D p
    · simp only [hP, ↓reduceIte]
      exact (Finset.prod_eq_one fun i _ => by simp only [hP i, ↓reduceIte]).symm
    · simp only [hP, ↓reduceIte]
      unfold IsDigraphHamPath at hP
      push Not at hP
      obtain ⟨i, hi⟩ := hP
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])).symm
  have hprod_S : ∀ (p : Equiv.Perm (Fin n)) (S : Finset (Fin (n - 1))),
      (∏ i ∈ S, if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
        if ∀ i ∈ S, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
    intro p S
    split_ifs with hS
    · exact Finset.prod_eq_one fun i hi => by simp only [hS i hi, ↓reduceIte]
    · push Not at hS
      obtain ⟨i, hiS, hiE⟩ := hS
      exact Finset.prod_eq_zero hiS (by simp only [hiE, ↓reduceIte])
  let Ω : Finset (Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun x =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)
  rw [← Finset.sum_boole]
  simp_rw [hD_ind, Finset.prod_one_add, hprod_S]
  rw [Finset.sum_comm, show (Finset.univ : Finset (Fin (n - 1))).powerset = Finset.univ by
      ext S; simp,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (n - 1))))]
  congr 1
  · rw [Finset.sum_boole]
    congr 2
    ext p
    simp [IsDigraphHamPath]
  · have hΩcard : (Ω.card : ZMod 2) = ∑ _x ∈ Ω, (1 : ZMod 2) := by simp
    rw [hΩcard, show Ω =
        (Finset.univ.erase (Finset.univ : Finset (Fin (n - 1)))).biUnion fun S =>
          (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
            ∀ i ∈ S, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)).image fun p => (S, p) by
        ext ⟨S, p⟩; simp [Ω],
      Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).right), Finset.sum_boole,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro _ hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
      exact hne (Prod.mk.inj heq).left.symm

/-- Specification of the first two missing indices (`bergeFirstBreak`, `bergeSecondBreak`) of a
proper subset `S ⊂ Fin (n - 1)`. -/
private lemma bergeBreaks_spec {n : ℕ} {S : Finset (Fin (n - 1))} (hSne : S ≠ Finset.univ) :
    bergeFirstBreak n S < bergeSecondBreak n S ∧ bergeSecondBreak n S ≤ n - 1 ∧
    (∀ i : Fin (n - 1), i.val < bergeFirstBreak n S → i ∈ S) ∧
    (∀ h : bergeFirstBreak n S < n - 1, (⟨bergeFirstBreak n S, h⟩ : Fin (n - 1)) ∉ S) ∧
    (∀ i : Fin (n - 1), bergeFirstBreak n S < i.val → i.val < bergeSecondBreak n S → i ∈ S) ∧
    (∀ h : bergeSecondBreak n S < n - 1, (⟨bergeSecondBreak n S, h⟩ : Fin (n - 1)) ∉ S) := by
  have hne : (Finset.univ \ S).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hSne (Finset.eq_univ_iff_forall.mpr fun i => hempty (Finset.mem_univ i))
  let r0 := (Finset.univ \ S).min' hne
  have hr_eq : bergeFirstBreak n S = r0.val := by
    simp only [bergeFirstBreak, hne, ↓reduceDIte, r0]
  have hr0_notS : r0 ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).right
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bergeSecondBreak, hne, ↓reduceDIte, hr_eq]
    split_ifs with h2
    · have hmem := Finset.mem_erase.mp (Finset.min'_mem _ h2)
      have hle : r0.val ≤ (((Finset.univ \ S).erase r0).min' h2).val :=
        Finset.min'_le _ _ hmem.right
      have hne' : (((Finset.univ \ S).erase r0).min' h2).val ≠ r0.val :=
        fun heq => hmem.left (Fin.ext heq)
      exact lt_of_le_of_ne hle hne'.symm
    · exact r0.isLt
  · simp only [bergeSecondBreak, hne, ↓reduceDIte]
    split_ifs with h2
    · exact le_of_lt (((Finset.univ \ S).erase r0).min' h2).isLt
    · exact le_rfl
  · intro i hi
    rw [hr_eq] at hi
    by_contra hiS
    have hle : r0.val ≤ i.val := Finset.min'_le _ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩)
    omega
  · intro h
    rw [show (⟨bergeFirstBreak n S, h⟩ : Fin (n - 1)) = r0 from Fin.ext hr_eq]
    exact hr0_notS
  · intro i hi1 hi2
    rw [hr_eq] at hi1
    simp only [bergeSecondBreak, hne, ↓reduceDIte] at hi2
    by_contra hiS
    have hi_er : i ∈ (Finset.univ \ S).erase r0 :=
      Finset.mem_erase.mpr ⟨fun h => by rw [h] at hi1; omega,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
    have h2 : ((Finset.univ \ S).erase r0).Nonempty := ⟨i, hi_er⟩
    have hi2' : i.val < (((Finset.univ \ S).erase r0).min' h2).val := by
      simpa only [r0, h2, ↓reduceDIte] using hi2
    have hle : (((Finset.univ \ S).erase r0).min' h2).val ≤ i.val := Finset.min'_le _ i hi_er
    omega
  · intro h
    simp only [bergeSecondBreak, hne, ↓reduceDIte] at h ⊢
    split_ifs with h2
    · have hmem := Finset.mem_erase.mp (Finset.min'_mem _ h2)
      exact (Finset.mem_sdiff.mp hmem.right).right
    · simp only [h2, ↓reduceDIte] at h
      omega

/-- Uniqueness characterization of `(bergeFirstBreak n S, bergeSecondBreak n S)`. -/
private lemma bergeBreaks_eq_of {n : ℕ} {S : Finset (Fin (n - 1))} {r s : ℕ}
    (hrs : r < s) (hsn : s ≤ n - 1)
    (h1 : ∀ i : Fin (n - 1), i.val < r → i ∈ S)
    (h2 : (⟨r, by omega⟩ : Fin (n - 1)) ∉ S)
    (h3 : ∀ i : Fin (n - 1), r < i.val → i.val < s → i ∈ S)
    (h4 : ∀ h : s < n - 1, (⟨s, h⟩ : Fin (n - 1)) ∉ S) :
    S ≠ Finset.univ ∧ bergeFirstBreak n S = r ∧ bergeSecondBreak n S = s := by
  have hSne : S ≠ Finset.univ := fun heq => h2 (heq ▸ Finset.mem_univ _)
  obtain ⟨hrs', hsn', h1', h2', h3', h4'⟩ := bergeBreaks_spec hSne
  have hr : bergeFirstBreak n S = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2' (by omega) (h1 ⟨bergeFirstBreak n S, by omega⟩ hlt)
    · exact h2 (h1' ⟨r, by omega⟩ hgt)
  have hs : bergeSecondBreak n S = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h4' (by omega) (h3 ⟨bergeSecondBreak n S, by omega⟩ (by dsimp only; omega) hlt)
    · exact h4 (by omega) (h3' ⟨s, by omega⟩ (by dsimp only; omega) hgt)
  exact ⟨hSne, hr, hs⟩

/-- `bergePhi n` is a fixed-point-free involution on the proper-subset configuration finset `Ω`,
establishing `Even Ω.card`. -/
private lemma even_card_bergeOmega {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Even (Finset.univ.filter fun x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n) =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)).card := by
  let Ω : Finset (Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun x =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)
  change Even Ω.card
  by_cases hn2 : n < 2
  · have hΩempty : Ω = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨S, p⟩ hx =>
      (Finset.mem_filter.mp hx).right.left (Finset.eq_univ_iff_forall.mpr fun i => by
        have := i.isLt; omega)
    rw [hΩempty, Finset.card_empty]
    exact ⟨0, rfl⟩
  have hS'_breaks (S : Finset (Fin (n - 1))) (hSne : S ≠ Finset.univ) :
      let r := bergeFirstBreak n S
      let s := bergeSecondBreak n S
      let b := s - r
      let S' : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
      S' ≠ Finset.univ ∧ bergeFirstBreak n S' = b - 1 ∧ bergeSecondBreak n S' = s := by
    obtain ⟨hrs, hsn, _, _, _, hs_not⟩ := bergeBreaks_spec hSne
    refine bergeBreaks_eq_of (by omega) hsn
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Or.inl (by omega)⟩)
      (fun hm => (Finset.mem_filter.mp hm).right.left rfl)
      (fun i hi1 hi2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Or.inl hi2⟩)
      (fun h hm => (Finset.mem_filter.mp hm).right.right.elim (by dsimp only; omega) (hs_not h))
  have hphi_eq (S : Finset (Fin (n - 1))) (p : Equiv.Perm (Fin n)) (hSne : S ≠ Finset.univ)
      (r s a b : ℕ) (hr : bergeFirstBreak n S = r) (hs : bergeSecondBreak n S = s)
      (ha : a = r + 1) (hb : b = s - r) (hab : a + b ≤ n) :
      bergePhi n (S, p) =
        (Finset.univ.filter (fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)),
          (bergeBlockSwap n a b hab).trans p) := by
    subst hr hs ha hb
    obtain ⟨hrs, hsn, _, _, _, _⟩ := bergeBreaks_spec hSne
    simp only [bergePhi, hrs, hsn, and_self, ↓reduceDIte]
  refine Finset.even_card_of_involution (bergePhi n) ?_ ?_ ?_
  · rintro ⟨S, p⟩ hx
    obtain ⟨hSne, hpE⟩ := (Finset.mem_filter.mp hx).right
    dsimp only at hSne hpE
    obtain ⟨hrs, hsn, hlt_r, _, hbtwn, hs_not⟩ := bergeBreaks_spec hSne
    generalize hr : bergeFirstBreak n S = r at hrs hlt_r hbtwn
    generalize hs : bergeSecondBreak n S = s at hrs hsn hbtwn hs_not
    let a := r + 1
    let b := s - r
    rw [hphi_eq S p hSne r s a b hr hs rfl rfl (by omega), Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by
      have hbr := (hS'_breaks S hSne).left
      simpa only [hr, hs] using hbr, fun i hi => ?_⟩
    obtain ⟨hne_b, hior⟩ := (Finset.mem_filter.mp hi).right
    have hilt := i.isLt
    simp only [Equiv.trans_apply, bergeBlockSwap_apply]
    dsimp only [bergeBlockSwapFun]
    by_cases h1 : i.val < b - 1
    · simp only [show i.val < b by omega, show i.val + 1 < b by omega, ↓reduceDIte]
      have hE := hpE ⟨i.val + a, by omega⟩ (hbtwn ⟨i.val + a, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega))
      convert hE using 2
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : i.val < s
      · simp only [show ¬ i.val < b by omega, show i.val < a + b by omega,
          show ¬ i.val + 1 < b by omega, show i.val + 1 < a + b by omega, ↓reduceDIte]
        have hE := hpE ⟨i.val - b, by omega⟩ (hlt_r ⟨i.val - b, by omega⟩ (by dsimp only; omega))
        convert hE using 2
        exact Fin.ext (by dsimp only; omega)
      · have hiS : i ∈ S := hior.resolve_left h2
        have hne_s : i.val ≠ s := fun heq =>
          hs_not (by omega) ((Fin.ext heq.symm : (⟨s, by omega⟩ : Fin (n - 1)) = i) ▸ hiS)
        simp only [show ¬ i.val < b by omega, show ¬ i.val < a + b by omega,
          show ¬ i.val + 1 < b by omega, show ¬ i.val + 1 < a + b by omega, ↓reduceDIte]
        exact hpE i hiS
  · rintro ⟨S, p⟩ hx
    obtain ⟨hSne, _⟩ := (Finset.mem_filter.mp hx).right
    dsimp only at hSne
    obtain ⟨hrs, hsn, hlt_r, hr_not, hbtwn, _⟩ := bergeBreaks_spec hSne
    obtain ⟨hS'ne, hr', hs'⟩ := hS'_breaks S hSne
    generalize hr : bergeFirstBreak n S = r at hrs hlt_r hr_not hbtwn hS'ne hr' hs'
    generalize hs : bergeSecondBreak n S = s at hrs hsn hbtwn hS'ne hr' hs'
    let a := r + 1
    let b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
    rw [hphi_eq S p hSne r s a b hr hs rfl rfl (by omega),
      hphi_eq S' ((bergeBlockSwap n a b (by omega)).trans p) hS'ne (b - 1) s b a hr' hs'
        (by omega) (by omega) (by omega)]
    ext1
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
      constructor
      · rintro ⟨hner, hlt | ⟨_, hlt | hiS⟩⟩
        · exact if h : i.val < r then hlt_r i h else hbtwn i (by omega) hlt
        · exact if h : i.val < r then hlt_r i h else hbtwn i (by omega) hlt
        · exact hiS
      · intro hiS
        have hner : i.val ≠ r := fun heq =>
          hr_not (by omega) ((Fin.ext heq.symm : (⟨r, by omega⟩ : Fin (n - 1)) = i) ▸ hiS)
        exact ⟨by omega, if h : i.val < s then Or.inl h else Or.inr ⟨by omega, Or.inr hiS⟩⟩
    · apply Equiv.ext
      intro j
      simp only [Equiv.trans_apply, bergeBlockSwap_apply]
      exact congrArg p (bergeBlockSwapFun_invol n b a (by omega) j)
  · rintro ⟨S, p⟩ hx heq
    obtain ⟨hSne, _⟩ := (Finset.mem_filter.mp hx).right
    dsimp only at hSne
    obtain ⟨hrs, hsn, _, _, _, _⟩ := bergeBreaks_spec hSne
    generalize hr : bergeFirstBreak n S = r at hrs
    generalize hs : bergeSecondBreak n S = s at hrs hsn
    rw [hphi_eq S p hSne r s (r + 1) (s - r) hr hs rfl rfl (by omega)] at heq
    have h0 := Equiv.congr_fun (Prod.mk.inj heq).right ⟨0, by omega⟩
    simp only [Equiv.trans_apply, bergeBlockSwap_apply, bergeBlockSwapFun,
      show 0 < s - r by omega, ↓reduceDIte] at h0
    have hinj := congrArg Fin.val (p.injective h0)
    dsimp only at hinj
    omega

/-- **Berge's digraph-complement parity theorem** (Berge 1973; exact locators not verified
offline): the number of directed Hamiltonian paths of `D` has the same parity as that of its
complement `fun u v => u ≠ v ∧ ¬ D u v`. -/
theorem digraph_hamPath_card_mod_two_eq_compl {n : ℕ}
    (D : Fin n → Fin n → Prop) [DecidableRel D] :
    (Finset.univ.filter (IsDigraphHamPath D)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (fun u v => u ≠ v ∧ ¬ D u v))).card % 2 := by
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  suffices hZ : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hZ
  rw [hamPath_zmod2_expansion D]
  obtain ⟨k, hk⟩ := even_card_bergeOmega E
  have hk2 : ((Finset.univ.filter fun x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n) =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)).card :
        ZMod 2) = 0 := by
    rw [hk, Nat.cast_add]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _
  rw [hk2, add_zero]

/-! ### Arc-flip parity invariance and Rédei's odd-path theorem -/

section Redei

/-- Tournament relation obtained from `T` by reversing the single arc `a → b` to `b → a`. -/
private def flipArc {n : ℕ} (T : Fin n → Fin n → Prop) (a b u v : Fin n) : Prop :=
  if u = a ∧ v = b then False else if u = b ∧ v = a then True else T u v

private instance instDecidableRelFlipArc {n : ℕ} (T : Fin n → Fin n → Prop) [DecidableRel T]
    (a b : Fin n) : DecidableRel (flipArc T a b) :=
  fun _ _ => by
    unfold flipArc
    infer_instance

/-- Reversing every arc of a digraph preserves its number of directed Hamiltonian paths via
`p ↦ Fin.revPerm.trans p`. -/
private lemma card_hamPath_rev {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    (Finset.univ.filter (IsDigraphHamPath fun u v => R v u)).card =
      (Finset.univ.filter (IsDigraphHamPath R)).card := by
  have hrev_invol (p : Equiv.Perm (Fin n)) : Fin.revPerm.trans (Fin.revPerm.trans p) = p := by
    ext i
    simp [Fin.rev_rev]
  have hrev_step : ∀ (p : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      (Fin.revPerm.trans p) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ =
        p ⟨(n - 2 - i.val) + 1, by have := i.isLt; omega⟩ ∧
      (Fin.revPerm.trans p) ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
        p ⟨n - 2 - i.val, by have := i.isLt; omega⟩ := by
    intro p i
    have hi := i.isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply]
    exact ⟨congrArg p (Fin.ext (by simp only [Fin.val_rev]; omega)),
      congrArg p (Fin.ext (by simp only [Fin.val_rev]; omega))⟩
  refine Finset.card_bij (fun p _ => Fin.revPerm.trans p)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩)
    (fun p₁ _ p₂ _ h => by
      have h' := congrArg (Fin.revPerm.trans ·) h
      rwa [hrev_invol, hrev_invol] at h')
    (fun q hq => ⟨Fin.revPerm.trans q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
      hrev_invol q⟩)
  · have hpair := hrev_step p i
    rw [hpair.1, hpair.2]
    exact (Finset.mem_filter.mp hp).2 ⟨n - 2 - i.val, by have := i.isLt; omega⟩
  · have hpair := hrev_step q i
    rw [hpair.1, hpair.2]
    exact (Finset.mem_filter.mp hq).2 ⟨n - 2 - i.val, by have := i.isLt; omega⟩

private lemma tour_flip_parity {n : ℕ}
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T)
    {a b : Fin n} (hab : T a b) :
    (Finset.univ.filter (IsDigraphHamPath T)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (flipArc T a b))).card % 2 := by
  have hne : a ≠ b := fun h => hT.irrefl a (h ▸ hab)
  have hnotba : ¬ T b a := (hT.complete a b hne).mp hab
  let D : Fin n → Fin n → Prop := fun u v => T u v ∧ ¬ (u = a ∧ v = b)
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  let Eop : Fin n → Fin n → Prop := fun u v => E v u
  have hT_and_T' (u v : Fin n) : (T u v ∧ flipArc T a b u v) ↔ D u v := by
    dsimp only [flipArc, D]
    split_ifs with h1 h2
    · simp [h1]
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hnotba]
    · simp [h1]
  have hEop_iff (u v : Fin n) : Eop u v ↔ T u v ∨ flipArc T a b u v := by
    dsimp only [Eop, E, D, flipArc]
    by_cases huv : u = v
    · subst huv
      simp only [ne_eq, not_true_eq_false, false_and, hT.irrefl, false_or, false_iff]
      split_ifs with h1 h2
      · exact not_false
      · exact False.elim (hne (h2.2.symm.trans h2.1))
      · exact not_false
    · split_ifs with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hne.symm, hnotba, hab]
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hne]
      · have h3 : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        simp only [eq_true (Ne.symm huv), h3, not_false_eq_true, true_and, and_true, or_self]
        exact (hT.complete u v huv).symm
  have hunion : Finset.univ.filter (IsDigraphHamPath Eop) =
      Finset.univ.filter (IsDigraphHamPath T) ∪
        Finset.univ.filter (IsDigraphHamPath (flipArc T a b)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hp => ?_, fun hp => hp.elim
      (fun h i => (hEop_iff _ _).mpr (Or.inl (h i)))
      (fun h i => (hEop_iff _ _).mpr (Or.inr (h i)))⟩
    by_contra hboth
    push Not at hboth
    unfold IsDigraphHamPath at hboth
    push Not at hboth
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hboth
    have hi' : flipArc T a b (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) :=
      ((hEop_iff _ _).mp (hp i)).resolve_left hi
    have hj' : T (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩) :=
      ((hEop_iff _ _).mp (hp j)).resolve_right hj
    have hba : p ⟨i.val, by omega⟩ = b ∧ p ⟨i.val + 1, by omega⟩ = a := by
      dsimp only [flipArc] at hi'
      by_cases h1 : p ⟨i.val, by omega⟩ = a ∧ p ⟨i.val + 1, by omega⟩ = b
      · simp only [eq_true h1, ↓reduceIte] at hi'
      · by_cases h2 : p ⟨i.val, by omega⟩ = b ∧ p ⟨i.val + 1, by omega⟩ = a
        · exact h2
        · simp only [eq_false h1, eq_false h2, ↓reduceIte] at hi'
          exact False.elim (hi hi')
    have hab' : p ⟨j.val, by omega⟩ = a ∧ p ⟨j.val + 1, by omega⟩ = b := by
      dsimp only [flipArc] at hj
      by_cases h1 : p ⟨j.val, by omega⟩ = a ∧ p ⟨j.val + 1, by omega⟩ = b
      · exact h1
      · by_cases h2 : p ⟨j.val, by omega⟩ = b ∧ p ⟨j.val + 1, by omega⟩ = a
        · simp only [eq_false h1, eq_true h2, ↓reduceIte, not_true_eq_false] at hj
        · simp only [eq_false h1, eq_false h2, ↓reduceIte] at hj
          exact False.elim (hj hj')
    have h1 := congrArg Fin.val (p.injective (hba.1.trans hab'.2.symm))
    have h2 := congrArg Fin.val (p.injective (hba.2.trans hab'.1.symm))
    dsimp only at h1 h2
    omega
  have hinter : Finset.univ.filter (IsDigraphHamPath T) ∩
      Finset.univ.filter (IsDigraphHamPath (flipArc T a b)) =
      Finset.univ.filter (IsDigraphHamPath D) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, IsDigraphHamPath]
    exact ⟨fun ⟨h1, h2⟩ i => (hT_and_T' _ _).mp ⟨h1 i, h2 i⟩,
      fun h => ⟨fun i => ((hT_and_T' _ _).mpr (h i)).1, fun i => ((hT_and_T' _ _).mpr (h i)).2⟩⟩
  have hinc := Finset.card_union_add_card_inter (Finset.univ.filter (IsDigraphHamPath T))
    (Finset.univ.filter (IsDigraphHamPath (flipArc T a b)))
  rw [← hunion, hinter, card_hamPath_rev E] at hinc
  have hberge : (Finset.univ.filter (IsDigraphHamPath D)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath E)).card % 2 :=
    digraph_hamPath_card_mod_two_eq_compl D
  omega

/-- **Rédei's odd-Hamiltonian-path theorem on `Fin n`** (Rédei 1934; exact locators not verified
offline): every tournament on `Fin n` (`1 ≤ n`) has an odd number of directed Hamiltonian paths. -/
theorem redei_odd_tournament_hamPaths_fin {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T) :
    Odd (Finset.univ.filter (IsDigraphHamPath T)).card := by
  -- Induct on the number of backward arcs `(i < j with T j i)`.
  suffices h : ∀ m : ℕ, ∀ (T : Fin n → Fin n → Prop) [DecidableRel T], IsTournament T →
      ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).card = m →
      Odd (Finset.univ.filter (IsDigraphHamPath T)).card from
    h _ T hT rfl
  intro m
  induction m with
  | zero =>
    intro T _ hT hzero
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
    have htrans : ∀ i j : Fin n, i < j → T i j := by
      intro i j hij
      have hnot : ¬ (i < j ∧ T j i) := fun hpair =>
        hzero (i, j) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hpair⟩)
      have hnotji : ¬ T j i := fun h => hnot ⟨hij, h⟩
      exact (hT.complete i j (ne_of_lt hij)).mpr hnotji
    have hlt_of_T : ∀ u v : Fin n, T u v → u < v := by
      intro u v huv
      by_contra hge
      have hle : v ≤ u := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hT.irrefl v huv
      · exact ((hT.complete v u (ne_of_lt hlt)).mp (htrans v u hlt)) huv
    have hfilter_eq : Finset.univ.filter (IsDigraphHamPath T) = {1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        have hmono : StrictMono p := fun a b hab => by
          have hstep : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d + 1 < n) →
              p ⟨k, by omega⟩ < p ⟨k + d + 1, hk⟩ := fun d => by
            induction d with
            | zero => intro k hk; exact hlt_of_T _ _ (hp ⟨k, by omega⟩)
            | succ d ih =>
              intro k hk
              exact (ih k (by omega)).trans (hlt_of_T _ _ (hp ⟨k + d + 1, by omega⟩))
          have := hstep (b.val - a.val - 1) a.val (by omega)
          simpa only [show a.val + (b.val - a.val - 1) + 1 = b.val by omega, Fin.eta] using this
        have hle_id (q : Equiv.Perm (Fin n)) (hq : StrictMono q) : ∀ k (hk : k < n),
            k ≤ (q ⟨k, hk⟩).val := fun k => by
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have := hq (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
            have := ih (by omega)
            omega
        have hsymm_mono : StrictMono p.symm := fun a b hab => by
          by_contra hle
          exact not_lt_of_ge (hmono.monotone (le_of_not_gt hle)) (by simpa using hab)
        ext i
        have h1 := hle_id p hmono i.val i.isLt
        have h2 := hle_id p.symm hsymm_mono (p i).val (p i).isLt
        simp only [Fin.eta, Equiv.symm_apply_apply, Equiv.Perm.one_apply] at h1 h2 ⊢
        omega
      · rintro rfl i
        refine htrans ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ?_
        change i.val < i.val + 1
        omega
    rw [hfilter_eq, Finset.card_singleton]
    exact odd_one
  | succ m ih =>
    intro T _ hT hcard
    have hne : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨i0, j0⟩, hij0⟩ := hne
    rw [Finset.mem_filter] at hij0
    obtain ⟨hij_lt, hTji⟩ := hij0.right
    let T' := flipArc T j0 i0
    have hT' : IsTournament T' := by
      refine ⟨fun v => ?_, fun u v huv => ?_⟩
      · dsimp only [T', flipArc]
        split_ifs with h1 h2
        · exact not_false
        · exact False.elim (ne_of_lt hij_lt (h2.1.symm.trans h2.2))
        · exact hT.irrefl v
      · dsimp only [T', flipArc]
        have hne : i0 ≠ j0 := ne_of_lt hij_lt
        by_cases h1 : u = j0 ∧ v = i0
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hne]
        · by_cases h2 : u = i0 ∧ v = j0
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hne]
          · simp only [eq_false h1, eq_false h2,
              eq_false (fun h : v = j0 ∧ u = i0 => h2 ⟨h.2, h.1⟩),
              eq_false (fun h : v = i0 ∧ u = j0 => h1 ⟨h.2, h.1⟩), ↓reduceIte]
            exact hT.complete u v huv
    have hinv_eq : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst) =
        ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst).erase (i0, j0) := by
      ext ⟨u, v⟩
      rw [Finset.mem_erase, ne_eq, Prod.mk.injEq]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        T', flipArc]
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩
        simp
      · rcases h2 with ⟨rfl, rfl⟩
        simp [lt_asymm hij_lt]
      · refine ⟨fun ⟨hlt, hTvu⟩ => ⟨fun ⟨hu, hv⟩ => h1 ⟨hv, hu⟩, hlt, hTvu⟩,
          fun ⟨_, hlt, hTvu⟩ => ⟨hlt, hTvu⟩⟩
    have hcard' : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst).card = m := by
      rw [hinv_eq]
      have hmem0 : (i0, j0) ∈ (Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij_lt, hTji⟩
      have := Finset.card_erase_add_one hmem0
      omega
    have hodd' := ih T' hT' hcard'
    have hpar := tour_flip_parity T hT hTji
    rw [Nat.odd_iff] at hodd' ⊢
    exact hpar.trans hodd'

/-- **Rédei's odd-Hamiltonian-path theorem on arbitrary finite types** (Rédei 1934; exact locators
not verified offline): every tournament on a nonempty finite type has a directed Hamiltonian path,
and under every enumeration `e : Fin (Fintype.card V) ≃ V` the number of directed Hamiltonian
paths is odd. -/
theorem redei_exists_and_odd_tournament_hamPaths {V : Type u} [Fintype V]
    [Nonempty V] (T : V → V → Prop) [DecidableRel T] (hT : IsTournament T) :
    (∃ l : List V, l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain T) ∧
      ∀ e : Fin (Fintype.card V) ≃ V,
        Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ‹Nonempty V›
  have hodd : ∀ e : Fin (Fintype.card V) ≃ V,
      Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
    intro e
    have hTe : IsTournament (fun i j => T (e i) (e j)) :=
      ⟨fun i => hT.irrefl (e i),
        fun i j hij => hT.complete (e i) (e j) (fun h => hij (e.injective h))⟩
    exact redei_odd_tournament_hamPaths_fin hn (fun i j => T (e i) (e j)) hTe
  refine ⟨?_, hodd⟩
  let e' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have ho := hodd e'
  have hpos : 0 < (Finset.univ.filter (IsDigraphHamPath fun i j => T (e' i) (e' j))).card := by
    obtain ⟨k, hk⟩ := ho
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  let l : List V := (List.finRange (Fintype.card V)).map fun i => e' (p i)
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    simp only [l, List.length_map, List.length_finRange] at ha hb
    dsimp only at hab
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hab
    have heq := congrArg Fin.val (p.injective (e'.injective hab))
    dsimp only at heq
    exact Fin.ext heq
  · simp only [l, List.length_map, List.length_finRange]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [l, List.length_map, List.length_finRange] at hi
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact hp.right ⟨i, by omega⟩

end Redei

end Cslib.Combinatorics.HamiltonianAndGallai
