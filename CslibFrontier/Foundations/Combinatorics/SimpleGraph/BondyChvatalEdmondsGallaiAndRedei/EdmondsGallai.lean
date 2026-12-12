/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma

/-!
# Edmonds–Gallai Matching Decomposition Theorem

Zero-`Real` formalization of the Gallai–Edmonds matching structure theorem
(`edmonds_gallai_decomposition`), following Schrijver's stability-lemma proof ([Schrijver2003],
Vol. A, §24.4b).

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.edmonds_gallai_decomposition`: characterizes the
  canonical partition `(gallaiD G, gallaiA G, gallaiC G)`, proves every component of `G[D]` is
  factor-critical and odd, describes the exact structure of every maximum edge matching across
  `D`, `A`, and `C`, and establishes the Tutte–Berge barrier identity
  `2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card =`
  `Fintype.card V + (gallaiA G).card`.

## Implementation notes

The proof proceeds by induction on `(gallaiA G).card`:
* **Base case (`edmonds_gallai_base`, `gallaiA G = ∅`):** structural walk induction in each
  component `K` of `G[D]` (`gallaiD_comp_miss_le_one`) paired with `symmDiff_component_flip` shows
  no maximum matching misses two distinct vertices of the same component `K` of `G[D]`, yielding
  factor-criticality, oddness of each `K`, and `2 * ν(G) + |comp(D)| = |V|`.
* **Stability step (`schrijver_stability`, `edmonds_gallai_ind_step`):** deleting any vertex
  `a ∈ gallaiA G` reduces `maxMatchingSize` by `1` while preserving `gallaiD` verbatim, so
  `|gallaiA|` drops by `1` and components of `G[D]` lift isomorphically (`isFactorCritical_of_iso`).
* **Maximum-matching structure:** zero-slack counting across `D`, `A`, and `C` forces every vertex
  of `C` to match within `C`, every vertex of `A` to match into a distinct component of `G[D]`, and
  every component `K` of `G[D]` to carry `(K.card - 1) / 2` internal matching edges.

## References

* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **8** (1963),
  373–395; *Maximale Systeme unabhängiger Kanten*, ibid. **9** (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. **17** (1965), 449–467.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

private lemma exists_unique_comp_of_mem {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∃ K ∈ inducedCompFinsets G S, v ∈ K :=
  ⟨iterInducedNbh G S S.card {v}, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)⟩

section EdmondsGallai

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma isEdgeMatching_insert
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    {u v : V} (hadj : G.Adj u v) (hu : u ∉ matchedFinset M) (hv : v ∉ matchedFinset M) :
    IsEdgeMatching G (insert s(u, v) M) ∧ s(u, v) ∉ M := by
  have hnotM : s(u, v) ∉ M := fun hmem =>
    hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), hmem, Sym2.mem_mk_left u v⟩)
  refine ⟨⟨Finset.insert_subset_iff.mpr
      ⟨(G.mem_edgeFinset).mpr hadj, hM.left⟩, fun e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩ => ?_⟩, hnotM⟩
  rw [Finset.mem_insert] at h1 h2
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact hne rfl
  · rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2, hw2⟩)
    · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2, hw2⟩)
  · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
    · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1, hw1⟩)
    · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1, hw1⟩)
  · exact hM.right e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩

private lemma disjoint_matchedFinset_of_disjoint
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M₁ M₂ : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (h1 : M₁ ⊆ M) (h2 : M₂ ⊆ M) (hdisj : Disjoint M₁ M₂) :
    Disjoint (matchedFinset M₁) (matchedFinset M₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨e₁, he₁, hve₁⟩ := (Finset.mem_filter.mp hv1).right
  obtain ⟨e₂, he₂, hve₂⟩ := (Finset.mem_filter.mp hv2).right
  have hne : e₁ ≠ e₂ := fun heq => Finset.disjoint_left.mp hdisj he₁ (heq ▸ he₂)
  exact hM.right e₁ (h1 he₁) e₂ (h2 he₂) hne v ⟨hve₁, hve₂⟩

private lemma card_inter_matchedFinset_of_cross
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M' : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) {S T : Finset V} (hdisj : Disjoint S T)
    (hcross : ∀ e ∈ M', ∃ s ∈ S, ∃ t ∈ T, e = s(s, t)) :
    (S ∩ matchedFinset M').card = M'.card := by
  classical
  refine Finset.card_bij (fun s hs =>
      ((Finset.mem_filter.mp (Finset.mem_inter.mp hs).right).right).choose) ?_ ?_ ?_
  · intro s hs
    exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hs).right).right).choose_spec.left
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hsp1 := ((Finset.mem_filter.mp (Finset.mem_inter.mp hs₁).right).right).choose_spec
    have hsp2 := ((Finset.mem_filter.mp (Finset.mem_inter.mp hs₂).right).right).choose_spec
    obtain ⟨s0, _, t0, ht0, he_eq⟩ := hcross _ hsp1.left
    have hs1e : s₁ ∈ s(s0, t0) := he_eq ▸ hsp1.right
    have hs2e : s₂ ∈ s(s0, t0) := he_eq ▸ (hEq ▸ hsp2.right)
    have h1ne : s₁ ≠ t0 := fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hs₁).left (h ▸ ht0)
    have h2ne : s₂ ≠ t0 := fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hs₂).left (h ▸ ht0)
    rcases Sym2.mem_iff.mp hs1e with rfl | h1
    · exact (Sym2.mem_iff.mp hs2e).resolve_right h2ne |>.symm
    · exact False.elim (h1ne h1)
  · intro e he
    obtain ⟨s, hsS, t, _, he_eq⟩ := hcross e he
    have hs_in : s ∈ S ∩ matchedFinset M' := Finset.mem_inter.mpr
      ⟨hsS, Finset.mem_filter.mpr ⟨Finset.mem_univ s, e, he, he_eq ▸ Sym2.mem_mk_left s t⟩⟩
    refine ⟨s, hs_in, ?_⟩
    have hch := ((Finset.mem_filter.mp (Finset.mem_inter.mp hs_in).right).right).choose_spec
    by_contra hne
    exact hM.right _ (hsub hch.left) _ (hsub he) hne s ⟨hch.right, he_eq ▸ Sym2.mem_mk_left s t⟩

private lemma sdiff_matchedFinset_eq_biUnion_gallaiD
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M) :
    Finset.univ \ matchedFinset M =
      (inducedCompFinsets G (gallaiD G)).biUnion fun K => K \ matchedFinset M := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hvM
    have hvD : v ∈ gallaiD G := (mem_gallaiD_iff G v).mpr ⟨M, hM, hvM⟩
    obtain ⟨K, hK, hvK⟩ := exists_unique_comp_of_mem G (gallaiD G) hvD
    exact ⟨K, hK, hvK, hvM⟩
  · rintro ⟨_, _, _, hvM⟩
    exact hvM

private lemma exists_partner_of_mem_matchedFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) {v : V} (hv : v ∈ matchedFinset M) :
    ∃ w : V, s(v, w) ∈ M ∧ G.Adj v w := by
  obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp hv).right
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM.left heM)
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨y, heM, hxy⟩
    · exact ⟨x, Sym2.eq_swap ▸ heM, hxy.symm⟩

private lemma isEdgeMatching_map_embedding {W₁ W₂ : Type u} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (f : W₁ ↪ W₂) (hf : ∀ x y : W₁, H₁.Adj x y → H₂.Adj (f x) (f y))
    {M₁ : Finset (Sym2 W₁)} (hM₁ : IsEdgeMatching H₁ M₁) :
    let emb : Sym2 W₁ ↪ Sym2 W₂ := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    IsEdgeMatching H₂ (M₁.map emb) ∧
      ∀ y : W₂, y ∈ matchedFinset (M₁.map emb) ↔ ∃ x ∈ matchedFinset M₁, f x = y := by
  intro emb
  refine ⟨⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩, fun y => ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.ind with
    | _ x y =>
      exact SimpleGraph.mem_edgeFinset.mpr (hf x y (SimpleGraph.mem_edgeFinset.mp (hM₁.left he')))
  · obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_map.mp h2
    obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hv1
    obtain ⟨x₂, hx₂, hEq⟩ := Sym2.mem_map.mp hv2
    exact hM₁.right e₁' he₁' e₂' he₂' (fun h => hne (h ▸ rfl)) x₁ ⟨hx₁, f.injective hEq ▸ hx₂⟩
  · simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨e', he', rfl⟩, hye⟩
      obtain ⟨x, hxe', rfl⟩ := Sym2.mem_map.mp hye
      exact ⟨x, ⟨e', he', hxe'⟩, rfl⟩
    · rintro ⟨x, ⟨e', he', hxe'⟩, rfl⟩
      exact ⟨emb e', ⟨e', he', rfl⟩, Sym2.mem_map.mpr ⟨x, hxe', rfl⟩⟩

private lemma isEdgeMatching_pullback {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (f : W₁ ↪ W₂) (hf : ∀ x y : W₁, H₁.Adj x y ↔ H₂.Adj (f x) (f y))
    {M₂ : Finset (Sym2 W₂)} (hM₂ : IsEdgeMatching H₂ M₂)
    (hrange : ∀ e ∈ M₂, ∀ w ∈ e, ∃ x : W₁, f x = w) :
    let emb : Sym2 W₁ ↪ Sym2 W₂ := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    ∃ M₁ : Finset (Sym2 W₁), IsEdgeMatching H₁ M₁ ∧ M₁.map emb = M₂ := by
  classical
  intro emb
  let M₁ : Finset (Sym2 W₁) := Finset.univ.filter fun e => emb e ∈ M₂
  refine ⟨M₁, ⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩ => ?_⟩, ?_⟩
  · induction e using Sym2.ind with
    | _ x y =>
      exact SimpleGraph.mem_edgeFinset.mpr
        ((hf x y).mpr (SimpleGraph.mem_edgeFinset.mp (hM₂.left (Finset.mem_filter.mp he).right)))
  · exact hM₂.right _ (Finset.mem_filter.mp h1).right _ (Finset.mem_filter.mp h2).right
      (fun h => hne (emb.injective h)) (f x)
      ⟨Sym2.mem_map.mpr ⟨x, hx1, rfl⟩, Sym2.mem_map.mpr ⟨x, hx2, rfl⟩⟩
  · ext e
    simp only [Finset.mem_map, M₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, he', rfl⟩
      exact he'
    · intro heM
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨x, rfl⟩ := hrange _ heM u (Sym2.mem_mk_left u v)
        obtain ⟨y, rfl⟩ := hrange _ heM v (Sym2.mem_mk_right (f x) v)
        exact ⟨s(x, y), heM, rfl⟩

private lemma card_subtype_erase_univ {W : Type u} [Fintype W] [DecidableEq W] (u : W)
    [Fintype {x : W // x ∈ (Finset.univ.erase u : Finset W)}] :
    Fintype.card {x : W // x ∈ (Finset.univ.erase u : Finset W)} = Fintype.card W - 1 := by
  rw [← Finset.card_univ]
  have hbij : (Finset.univ : Finset {x : W // x ∈ (Finset.univ.erase u : Finset W)}).card =
      (Finset.univ.erase u : Finset W).card :=
    Finset.card_bij (fun x _ => x.val) (fun x _ => x.property)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- No maximum edge matching can miss two distinct vertices of the same component `K` of
`G[gallaiD G]`, proved by structural induction on a walk inside `G[K]`. -/
private lemma gallaiD_comp_miss_le_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} (hK : K ∈ inducedCompFinsets G (gallaiD G))
    {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M)
    {x z : V} (hx : x ∈ K) (hz : z ∈ K)
    (hxM : x ∉ matchedFinset M) (hzM : z ∉ matchedFinset M) :
    x = z := by
  classical
  have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
  obtain ⟨p⟩ := hKprops.connected.preconnected ⟨x, hx⟩ ⟨z, hz⟩
  suffices ∀ {a b : ↥(K : Set V)} (q : (G.induce (K : Set V)).Walk a b),
      ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
        a.val ∉ matchedFinset M → b.val ∉ matchedFinset M → a = b from
    congrArg Subtype.val (this p M hM hxM hzM)
  intro a b q
  induction q with
  | nil => intros; rfl
  | @cons x y z hxy q ih =>
    intro M hM hxM hzM
    by_contra hxz
    have hxz' : x.val ≠ z.val := fun h => hxz (Subtype.ext h)
    have hyM : y.val ∈ matchedFinset M := by
      by_contra hyNot
      have ⟨hM_ins, hnotM⟩ := isEdgeMatching_insert hM.left hxy hxM hyNot
      have hle := matching_card_le_max G hM_ins
      rw [Finset.card_insert_of_notMem hnotM, hM.right] at hle
      omega
    obtain ⟨N, hN, hyN⟩ := (mem_gallaiD_iff G y.val).mp (hKprops.subset y.property)
    obtain ⟨Q, hQ, hyQ⟩ :=
      exists_unique_comp_of_mem (symmDiffGraph M N) Finset.univ (Finset.mem_univ y.val)
    have hflip := symmDiff_component_flip G hM.left hN.left hQ
    let M' := symmDiff M (edgesWithin (symmDiff M N) Q)
    let N' := symmDiff N (edgesWithin (symmDiff M N) Q)
    let D₁ := matchedOnlyIn M N Q
    let D₂ := matchedOnlyIn N M Q
    have hD1_ge : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨y.val, Finset.mem_filter.mpr ⟨hyQ, hyM, hyN⟩⟩
    have hM'_le : M'.card ≤ maxMatchingSize G := matching_card_le_max G hflip.isMatching₁
    have hN'_le : N'.card ≤ maxMatchingSize G := matching_card_le_max G hflip.isMatching₂
    have hMeq : M.card = maxMatchingSize G := hM.right
    have hNeq : N.card = maxMatchingSize G := hN.right
    have hcard1 : 2 * M'.card + D₁.card = 2 * M.card + D₂.card := hflip.card_eq₁
    have hcard2 : 2 * N'.card + D₂.card = 2 * N.card + D₁.card := hflip.card_eq₂
    have hDle : D₁.card + D₂.card ≤ 2 := hflip.card_diff_le_two
    have hM'_max : IsMaxEdgeMatching G M' := ⟨hflip.isMatching₁, by omega⟩
    obtain ⟨t, htD2⟩ := Finset.card_pos.mp (by omega : 0 < D₂.card)
    have hD2_eq : ∀ w ∈ D₂, w = t := fun w hw =>
      Finset.card_le_one.mp (by omega : D₂.card ≤ 1) w hw t htD2
    have hmiss_M' (v : V) (hvM : v ∉ matchedFinset M) (hvt : v ≠ t) : v ∉ matchedFinset M' := by
      rw [hflip.mem_matched₁ v]
      split_ifs with hvQ
      · exact fun hvN => hvt (hD2_eq v (Finset.mem_filter.mpr ⟨hvQ, hvN, hvM⟩))
      · exact hvM
    have hy_miss_M' : y.val ∉ matchedFinset M' := by
      rw [hflip.mem_matched₁ y.val]
      simp only [hyQ, ↓reduceIte]
      exact hyN
    by_cases htz : t = z.val
    · have ⟨hM_ins, hnotM'⟩ := isEdgeMatching_insert hM'_max.left hxy
        (hmiss_M' x.val hxM (htz ▸ hxz')) hy_miss_M'
      have hle := matching_card_le_max G hM_ins
      rw [Finset.card_insert_of_notMem hnotM', hM'_max.right] at hle
      omega
    · have hyz : y = z := ih M' hM'_max hy_miss_M' (hmiss_M' z.val hzM (Ne.symm htz))
      exact hzM (hyz ▸ hyM)

/-- Base case of Edmonds–Gallai when `gallaiA G = ∅`: every component of `G[D]` is factor-critical
and odd, and `2 * ν(G) + |comp(D)| = |V|`. -/
private lemma edmonds_gallai_base
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : gallaiA G = ∅) :
    (∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card) ∧
    (2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card = Fintype.card V) := by
  classical
  have hK_isolated (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G))
      {u w : V} (hu : u ∈ K) (hadj : G.Adj u w) : w ∈ K := by
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hwD : w ∈ gallaiD G := by_contra fun hnotD =>
      Finset.notMem_empty w (hA ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnotD⟩, u, hKprops.subset hu, hadj.symm⟩)
    exact hKprops.closed u hu w hwD hadj
  have hFC : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card := by
    intro K hK
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hFC_K : @IsFactorCritical _ _ _ (G.induce (K : Set V))
        (fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))) := by
      refine ⟨⟨⟨hKprops.nonempty.choose, hKprops.nonempty.choose_spec⟩⟩, fun v => ?_⟩
      obtain ⟨M, hM, hvM⟩ := (mem_gallaiD_iff G v.val).mp (hKprops.subset v.property)
      let MK := M.filter fun e => ∀ w ∈ e, w ∈ K
      have hMK_m : IsEdgeMatching G MK := edgeMatching_subset hM.left (Finset.filter_subset ..)
      let f : {x : ↥(K : Set V) // x ∈ (Finset.univ.erase v : Finset ↥(K : Set V))} ↪ V :=
        ⟨fun x => x.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
      let _ : DecidableRel ((G.induce (K : Set V)).induce
          ((Finset.univ.erase v : Finset ↥(K : Set V)) : Set _)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val.val b.val.val))
      obtain ⟨Msub, hMsub, hMsub_eq⟩ := isEdgeMatching_pullback
        (H₁ := (G.induce (K : Set V)).induce
          ((Finset.univ.erase v : Finset ↥(K : Set V)) : Set _))
        f (fun _ _ => Iff.rfl) hMK_m fun e he w hwe => by
          have hwK : w ∈ K := (Finset.mem_filter.mp he).right w hwe
          have hwne : w ≠ v.val := fun h =>
            hvM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).left,
              h ▸ hwe⟩)
          exact ⟨⟨⟨w, hwK⟩, Finset.mem_erase.mpr
            ⟨fun h => hwne (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, rfl⟩
      refine ⟨Msub, hMsub, Finset.eq_univ_iff_forall.mpr fun x => ?_⟩
      have hxne : x.val.val ≠ v.val := fun h =>
        (Finset.mem_erase.mp x.property).left (Subtype.ext h)
      have hxM : x.val.val ∈ matchedFinset M := by_contra fun hnot =>
        hxne (gallaiD_comp_miss_le_one hK hM x.val.property v.property hnot hvM)
      obtain ⟨w, hxwM, hxw⟩ := exists_partner_of_mem_matchedFinset hM.left hxM
      have hwK : w ∈ K := hK_isolated K hK x.val.property hxw
      have hxMK : f x ∈ matchedFinset MK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(f x, w),
        Finset.mem_filter.mpr ⟨hxwM, fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact x.val.property
          · exact hwK⟩, Sym2.mem_mk_left _ _⟩
      rw [← hMsub_eq] at hxMK
      obtain ⟨y, hy, hyx⟩ :=
        (isEdgeMatching_map_embedding f (fun _ _ h => h) hMsub).2 (f x) |>.mp hxMK
      exact f.injective hyx ▸ hy
    refine ⟨hFC_K, ?_⟩
    obtain ⟨v0⟩ := hFC_K.left
    obtain ⟨M0, hM0⟩ := hFC_K.right v0
    have h2 := matchedFinset_card_eq_two_mul hM0.left
    have hcardK : Fintype.card ↥(K : Set V) = K.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]
    have hcardEr : Fintype.card ↥((Finset.univ.erase v0 : Finset ↥(K : Set V)) : Set ↥(K : Set V)) =
        K.card - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcardK]
    rw [hM0.right, Finset.card_univ, hcardEr] at h2
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKprops.nonempty
    exact ⟨M0.card, by omega⟩
  refine ⟨hFC, ?_⟩
  obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
  have hmiss_each : ∀ K ∈ inducedCompFinsets G (gallaiD G), (K \ matchedFinset M).card = 1 := by
    intro K hK
    have hle1 : (K \ matchedFinset M).card ≤ 1 := Finset.card_le_one.mpr fun x hx z hz =>
      gallaiD_comp_miss_le_one hK hM (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hz).1
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hz).2
    have hne0 : (K \ matchedFinset M).card ≠ 0 := fun h0 => by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      let MK := M.filter fun e => ∀ w ∈ e, w ∈ K
      have hMK_m : IsEdgeMatching G MK := edgeMatching_subset hM.left (Finset.filter_subset ..)
      have hcovK : matchedFinset MK = K := by
        ext w
        simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, MK]
        refine ⟨fun ⟨_, ⟨_, hall⟩, hwe⟩ => hall w hwe, fun hwK => ?_⟩
        obtain ⟨u, hwuM, hwu⟩ := exists_partner_of_mem_matchedFinset hM.left (h0 hwK)
        refine ⟨s(w, u), ⟨hwuM, fun z hz => ?_⟩, Sym2.mem_mk_left w u⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hwK
        · exact hK_isolated K hK hwK hwu
      have hev := matchedFinset_card_eq_two_mul hMK_m
      rw [hcovK] at hev
      obtain ⟨q, hq⟩ := (hFC K hK).right
      omega
    omega
  have hunm_card : (Finset.univ \ matchedFinset M).card =
      (inducedCompFinsets G (gallaiD G)).card := by
    rw [sdiff_matchedFinset_eq_biUnion_gallaiD G hM, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun K hK => hmiss_each K hK, Finset.sum_const, smul_eq_mul, mul_one]
    · exact fun K₁ hK₁ K₂ hK₂ hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne)
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedFinset M))
  rw [Finset.card_univ, hunm_card, matchedFinset_card_eq_two_mul hM.left, hM.right] at hsdiff
  omega

/-- **Schrijver's Stability Lemma** (after [Schrijver2003], Vol. A, §24.4b): deleting any vertex
`a ∈ gallaiA G` drops `maxMatchingSize` by `1` and preserves `gallaiD` verbatim. -/
private lemma schrijver_stability
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (ha : a ∈ gallaiA G)
    (G' : SimpleGraph {v : V // v ∈ (Finset.univ.erase a : Finset V)})
    [DecidableRel G'.Adj] (hG' : G' = G.induce ((Finset.univ.erase a : Finset V) : Set V)) :
    maxMatchingSize G' + 1 = maxMatchingSize G ∧
    ∀ x : {v : V // v ∈ (Finset.univ.erase a : Finset V)}, x ∈ gallaiD G' ↔ x.val ∈ gallaiD G := by
  classical
  have hG'_adj : ∀ x y : {v : V // v ∈ (Finset.univ.erase a : Finset V)},
      G'.Adj x y ↔ G.Adj x.val y.val := fun x y => by
    rw [hG']
    rfl
  have hanotD : a ∉ gallaiD G := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).left).right
  obtain ⟨d0, hd0D, had0⟩ := (Finset.mem_filter.mp ha).right
  let subEmb : {v : V // v ∈ (Finset.univ.erase a : Finset V)} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let embEdge : Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)} ↪ Sym2 V :=
    ⟨Sym2.map subEmb, Sym2.map.injective subEmb.injective⟩
  have hlift_M {M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)})}
      (hM' : IsEdgeMatching G' M') :
      IsEdgeMatching G (M'.map embEdge) ∧ (M'.map embEdge).card = M'.card ∧
      a ∉ matchedFinset (M'.map embEdge) ∧
      ∀ x : {v : V // v ∈ (Finset.univ.erase a : Finset V)},
        x.val ∈ matchedFinset (M'.map embEdge) ↔ x ∈ matchedFinset M' := by
    have ⟨hMl, hcov⟩ := isEdgeMatching_map_embedding subEmb (fun x y h => (hG'_adj x y).mp h) hM'
    refine ⟨hMl, Finset.card_map embEdge, fun haM => ?_, fun x => ?_⟩
    · obtain ⟨y, _, hya⟩ := (hcov a).mp haM
      exact (Finset.mem_erase.mp y.property).left hya
    · rw [hcov x.val]
      exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hrestrict_M {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) (haM : a ∉ matchedFinset M) :
      ∃ M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)}),
        IsEdgeMatching G' M' ∧ M'.map embEdge = M :=
    isEdgeMatching_pullback subEmb hG'_adj hM fun e he w hwe =>
      ⟨⟨w, Finset.mem_erase.mpr ⟨fun h => haM (Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, e, he, h ▸ hwe⟩), Finset.mem_univ _⟩⟩, rfl⟩
  have hrestrict_max {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M) :
      ∃ ea ∈ M, ∃ M' : Finset (Sym2 {v : V // v ∈ (Finset.univ.erase a : Finset V)}),
        IsEdgeMatching G' M' ∧ M'.map embEdge = M.erase ea := by
    have haM : a ∈ matchedFinset M := by_contra fun hnot =>
      hanotD ((mem_gallaiD_iff G a).mpr ⟨M, hM, hnot⟩)
    obtain ⟨ea, heaM, haea⟩ := (Finset.mem_filter.mp haM).right
    have ha_not_er : a ∉ matchedFinset (M.erase ea) := fun hmem => by
      obtain ⟨e', he', hae'⟩ := (Finset.mem_filter.mp hmem).right
      exact hM.left.right e' (Finset.mem_erase.mp he').2 ea heaM (Finset.mem_erase.mp he').1 a
        ⟨hae', haea⟩
    obtain ⟨M', hM', hM'eq⟩ :=
      hrestrict_M (edgeMatching_subset hM.left (Finset.erase_subset ..)) ha_not_er
    exact ⟨ea, heaM, M', hM', hM'eq⟩
  -- Phase 2: prove `ν(G') + 1 = ν(G)` using `a ∉ D(G)`.
  have hnu : maxMatchingSize G' + 1 = maxMatchingSize G := by
    obtain ⟨M', hM'⟩ := exists_isMaxEdgeMatching G'
    have ⟨hMl, hMlcard, haMl, _⟩ := hlift_M hM'.left
    have hle : maxMatchingSize G' ≤ maxMatchingSize G := by
      rw [← hM'.right, ← hMlcard]
      exact matching_card_le_max G hMl
    have hlt : maxMatchingSize G' < maxMatchingSize G := by_contra fun hge =>
      hanotD ((mem_gallaiD_iff G a).mpr ⟨M'.map embEdge,
        ⟨hMl, by
          rw [hMlcard, hM'.right]
          omega⟩, haMl⟩)
    obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
    obtain ⟨ea, heaM, M0', hM0', hM0eq⟩ := hrestrict_max hM
    have h1 : (M0'.map embEdge).card = M0'.card := Finset.card_map embEdge
    rw [hM0eq, Finset.card_erase_of_mem heaM, hM.right] at h1
    have hge' := matching_card_le_max G' hM0'
    omega
  -- Phase 3: show `x ∈ D(G') ↔ x.val ∈ D(G)` by flipping components of `symmDiff M1 M2`.
  refine ⟨hnu, fun x => ⟨fun hxD' => ?_, fun hxD => ?_⟩⟩
  · by_cases hxd : x.val = d0
    · exact hxd ▸ hd0D
    obtain ⟨M1', hM1', hxM1'⟩ := (mem_gallaiD_iff G' x).mp hxD'
    have ⟨hM1, hM1card, haM1, hcov1⟩ := hlift_M hM1'.left
    set M1 := M1'.map embEdge
    have hM1_sz : M1.card = maxMatchingSize G - 1 := by
      rw [hM1card, hM1'.right]
      omega
    have hxM1 : x.val ∉ matchedFinset M1 := fun h => hxM1' ((hcov1 x).mp h)
    obtain ⟨M2, hM2, hd0M2⟩ := (mem_gallaiD_iff G d0).mp hd0D
    let H := symmDiffGraph M1 M2
    obtain ⟨P, hP, haP⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ a)
    have hflipP := symmDiff_component_flip G hM1 hM2.left hP
    let D1P := matchedOnlyIn M1 M2 P
    let D2P := matchedOnlyIn M2 M1 P
    have hother_le (Q : Finset V) (hQ : Q ∈ inducedCompFinsets H Finset.univ) (hQne : Q ≠ P) :
        (matchedOnlyIn M2 M1 Q).card ≤ (matchedOnlyIn M1 M2 Q).card := by
      have ha_notQ : a ∉ Q := fun haQ =>
        Finset.disjoint_left.mp (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQne)
          haQ haP
      have hflipQ := symmDiff_component_flip G hM1 hM2.left hQ
      have ha_notM1Q : a ∉ matchedFinset (symmDiff M1 (edgesWithin (symmDiff M1 M2) Q)) := by
        rw [hflipQ.mem_matched₁ a]
        simp only [ha_notQ, ↓reduceIte]
        exact haM1
      obtain ⟨MQ', hMQ', hMQeq⟩ := hrestrict_M hflipQ.isMatching₁ ha_notM1Q
      have hMQle := matching_card_le_max G' hMQ'
      have hcard_eq : MQ'.card = (symmDiff M1 (edgesWithin (symmDiff M1 M2) Q)).card := by
        rw [← Finset.card_map embEdge, hMQeq]
      have := hflipQ.card_eq₁
      omega
    have hall_le (Q : Finset V) (hQ : Q ∈ inducedCompFinsets H Finset.univ) :
        (matchedOnlyIn M1 M2 Q).card ≤ (matchedOnlyIn M2 M1 Q).card := by
      have hflipQ := symmDiff_component_flip G hM1 hM2.left hQ
      have := matching_card_le_max G hflipQ.isMatching₂
      have := hM2.right
      have := hflipQ.card_eq₂
      omega
    have hsum_diff : ∑ Q ∈ inducedCompFinsets H Finset.univ, (matchedOnlyIn M2 M1 Q).card =
        ∑ Q ∈ inducedCompFinsets H Finset.univ, (matchedOnlyIn M1 M2 Q).card + 2 := by
      have hsum_filter (A B : Finset V) :
          ∑ Q ∈ inducedCompFinsets H Finset.univ, (Q.filter fun v => v ∈ A ∧ v ∉ B).card =
            (A \ B).card := by
        rw [← Finset.card_biUnion fun Q₁ hQ₁ Q₂ hQ₂ hne =>
            Disjoint.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
              (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q₁ hQ₁ Q₂ hQ₂ hne)]
        congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨fun ⟨_, _, _, hv⟩ => hv, fun hv => ?_⟩
        obtain ⟨Q, hQ, hvQ⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ v)
        exact ⟨Q, hQ, hvQ, hv⟩
      rw [hsum_filter, hsum_filter]
      have hc1 := matchedFinset_card_eq_two_mul hM1
      have hc2 : (matchedFinset M2).card = 2 * maxMatchingSize G := by
        rw [matchedFinset_card_eq_two_mul hM2.left, hM2.right]
      finset_card [matchedFinset M1, matchedFinset M2]
    have hrest_eq : ∑ Q ∈ (inducedCompFinsets H Finset.univ).erase P, (matchedOnlyIn M2 M1 Q).card =
        ∑ Q ∈ (inducedCompFinsets H Finset.univ).erase P, (matchedOnlyIn M1 M2 Q).card :=
      Finset.sum_congr rfl fun Q hQ =>
        le_antisymm (hother_le Q (Finset.mem_erase.mp hQ).2 (Finset.mem_erase.mp hQ).1)
          (hall_le Q (Finset.mem_erase.mp hQ).2)
    rw [← Finset.add_sum_erase _ _ hP, ← Finset.add_sum_erase _ _ hP, hrest_eq] at hsum_diff
    change D2P.card + _ = D1P.card + _ + 2 at hsum_diff
    have hDP_le' : D1P.card + D2P.card ≤ 2 := hflipP.card_diff_le_two
    have hD1P0 : D1P.card = 0 := by omega
    have hD2P2 : D2P.card = 2 := by omega
    by_cases hxP : x.val ∈ P
    · have hfinish (M0 : Finset (Sym2 V)) (hM0 : IsEdgeMatching G M0)
          (hM0card : M0.card = maxMatchingSize G - 1)
          (ha0 : a ∉ matchedFinset M0) (hd0 : d0 ∉ matchedFinset M0)
          (hx0 : x.val ∉ matchedFinset M0) : x.val ∈ gallaiD G := by
        have ⟨hins, hnot_in⟩ := isEdgeMatching_insert hM0 had0 ha0 hd0
        refine (mem_gallaiD_iff G x.val).mpr ⟨insert s(a, d0) M0,
          ⟨hins, by
            rw [Finset.card_insert_of_notMem hnot_in, hM0card]
            omega⟩, fun hx_in => ?_⟩
        obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx_in).right
        rcases Finset.mem_insert.mp he with rfl | he
        · rcases Sym2.mem_iff.mp hxe with hxa | hxd'
          · exact (Finset.mem_erase.mp x.property).left hxa
          · exact hxd hxd'
        · exact hx0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hxe⟩)
      by_cases hd0M1 : d0 ∈ matchedFinset M1
      · obtain ⟨Q, hQ, hd0Q⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ d0)
        have hQneP : Q ≠ P := fun heq => by
          have : 0 < D1P.card := Finset.card_pos.mpr
            ⟨d0, Finset.mem_filter.mpr ⟨heq ▸ hd0Q, hd0M1, hd0M2⟩⟩
          omega
        have ha_notQ : a ∉ Q := fun haQ => Finset.disjoint_left.mp
          (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQneP) haQ haP
        have hx_notQ : x.val ∉ Q := fun hxQ => Finset.disjoint_left.mp
          (inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP hQneP) hxQ hxP
        have hflipQ := symmDiff_component_flip G hM1 hM2.left hQ
        have hD1Q_eq : (matchedOnlyIn M2 M1 Q).card = (matchedOnlyIn M1 M2 Q).card :=
          le_antisymm (hother_le Q hQ hQneP) (hall_le Q hQ)
        have hcard1Q := hflipQ.card_eq₁
        exact hfinish _ hflipQ.isMatching₁ (by omega)
          (by
            rw [hflipQ.mem_matched₁ a]
            simp only [ha_notQ, ↓reduceIte]
            exact haM1)
          (by
            rw [hflipQ.mem_matched₁ d0]
            simp only [hd0Q, ↓reduceIte]
            exact hd0M2)
          (by
            rw [hflipQ.mem_matched₁ x.val]
            simp only [hx_notQ, ↓reduceIte]
            exact hxM1)
      · exact hfinish M1 hM1 hM1_sz haM1 hd0M1 hxM1
    · have hcard1P' : 2 * (symmDiff M1 (edgesWithin (symmDiff M1 M2) P)).card + D1P.card =
          2 * M1.card + D2P.card := hflipP.card_eq₁
      refine (mem_gallaiD_iff G x.val).mpr ⟨_, ⟨hflipP.isMatching₁, by omega⟩, ?_⟩
      rw [hflipP.mem_matched₁ x.val]
      simp only [hxP, ↓reduceIte]
      exact hxM1
  · obtain ⟨M, hM, hxM⟩ := (mem_gallaiD_iff G x.val).mp hxD
    obtain ⟨ea, heaM, M', hM', hM'eq⟩ := hrestrict_max hM
    have h1 : (M'.map embEdge).card = M'.card := Finset.card_map embEdge
    rw [hM'eq, Finset.card_erase_of_mem heaM, hM.right] at h1
    refine (mem_gallaiD_iff G' x).mpr ⟨M', ⟨hM', by omega⟩, fun hxM' => ?_⟩
    have hx_er : x.val ∈ matchedFinset (M.erase ea) :=
      hM'eq ▸ ((hlift_M hM').2.2.2 x).mpr hxM'
    obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx_er).right
    exact hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, Finset.mem_of_mem_erase he, hxe⟩)

private lemma isFactorCritical_of_iso {W₁ W₂ : Type u} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (e : W₁ ≃ W₂) (hadj : ∀ x y : W₁, H₁.Adj x y ↔ H₂.Adj (e x) (e y))
    (hFC : IsFactorCritical H₁) : IsFactorCritical H₂ := by
  refine ⟨⟨e hFC.left.some⟩, fun v => ?_⟩
  let u := e.symm v
  obtain ⟨M₁, hM₁⟩ := hFC.right u
  let liftU : {x : W₁ // x ∈ (Finset.univ.erase u : Finset W₁)} ↪
      {y : W₂ // y ∈ (Finset.univ.erase v : Finset W₂)} :=
    ⟨fun x => ⟨e x.val, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.property).left
      (by rw [← e.symm_apply_apply x.val, h]), Finset.mem_univ _⟩⟩,
      fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  let emb : Sym2 _ ↪ Sym2 _ := ⟨Sym2.map liftU, Sym2.map.injective liftU.injective⟩
  let _ : DecidableRel (H₁.induce ((Finset.univ.erase u : Finset W₁) : Set W₁)).Adj :=
    fun a b => inferInstanceAs (Decidable (H₁.Adj a.val b.val))
  let _ : DecidableRel (H₂.induce ((Finset.univ.erase v : Finset W₂) : Set W₂)).Adj :=
    fun a b => inferInstanceAs (Decidable (H₂.Adj a.val b.val))
  have hM₂_valid : IsEdgeMatching (H₂.induce ((Finset.univ.erase v : Finset W₂) : Set W₂))
      (M₁.map emb) :=
    (isEdgeMatching_map_embedding liftU (fun x y h => (hadj x.val y.val).mp h) hM₁.left).left
  refine ⟨M₁.map emb, hM₂_valid, Finset.eq_univ_of_card _ ?_⟩
  have h2M₁ :
      2 * M₁.card = Fintype.card ↥((Finset.univ.erase u : Finset W₁) : Set W₁) := by
    have hcardM := matchedFinset_card_eq_two_mul hM₁.left
    rw [hM₁.right, Finset.card_univ] at hcardM
    exact hcardM.symm
  rw [matchedFinset_card_eq_two_mul hM₂_valid, Finset.card_map, h2M₁]
  have hcardW : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr e
  have hc1 : Fintype.card ↥((Finset.univ.erase u : Finset W₁) : Set W₁) = Fintype.card W₁ - 1 :=
    card_subtype_erase_univ u
  have hc2 : Fintype.card ↥((Finset.univ.erase v : Finset W₂) : Set W₂) = Fintype.card W₂ - 1 :=
    card_subtype_erase_univ v
  rw [hc1, hc2, hcardW]

private lemma edmonds_gallai_ind_step {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a : W} (haA : a ∈ gallaiA H)
    (hIH : ∀ {W' : Type u} [Fintype W'] [DecidableEq W']
      (G' : SimpleGraph W') [DecidableRel G'.Adj], (gallaiA G').card + 1 = (gallaiA H).card →
      (∀ K' ∈ inducedCompFinsets G' (gallaiD G'),
        (letI : DecidableRel (G'.induce (K' : Set W')).Adj :=
          fun a b => inferInstanceAs (Decidable (G'.Adj a.val b.val))
         IsFactorCritical (G'.induce (K' : Set W'))) ∧ Odd K'.card) ∧
      (2 * maxMatchingSize G' + (inducedCompFinsets G' (gallaiD G')).card =
        Fintype.card W' + (gallaiA G').card)) :
    (∀ K ∈ inducedCompFinsets H (gallaiD H),
      (letI : DecidableRel (H.induce (K : Set W)).Adj :=
        fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
       IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
    (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
      Fintype.card W + (gallaiA H).card) := by
  suffices hstep : ∀ (H' : SimpleGraph {v : W // v ∈ (Finset.univ.erase a : Finset W)})
      [DecidableRel H'.Adj],
      H' = H.induce ((Finset.univ.erase a : Finset W) : Set W) →
      (∀ K ∈ inducedCompFinsets H (gallaiD H),
        (letI : DecidableRel (H.induce (K : Set W)).Adj :=
          fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
         IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
      (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
        Fintype.card W + (gallaiA H).card) from
    @hstep (H.induce ((Finset.univ.erase a : Finset W) : Set W))
      (fun x y => inferInstanceAs (Decidable (H.Adj x.val y.val))) rfl
  intro H' _ hH'
  have hH'_adj : ∀ x y : {v : W // v ∈ (Finset.univ.erase a : Finset W)},
      H'.Adj x y ↔ H.Adj x.val y.val := by
    intro x y
    rw [hH']
    rfl
  -- Apply Schrijver's stability lemma and transport `A(H')` and `comp(D(H'))`.
  have ⟨hnu, hD_iff⟩ := schrijver_stability H haA H' hH'
  have hanotD : a ∉ gallaiD H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).left).right
  have hA_iff : ∀ x : {v : W // v ∈ (Finset.univ.erase a : Finset W)},
      x ∈ gallaiA H' ↔ x.val ∈ (gallaiA H).erase a := by
    intro x
    simp only [gallaiA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨hxnotD', d, hdD', hadj⟩
      exact ⟨(Finset.mem_erase.mp x.property).left, fun h => hxnotD' ((hD_iff x).mpr h),
        d.val, (hD_iff d).mp hdD', (hH'_adj x d).mp hadj⟩
    · rintro ⟨_, hxnotD, d, hdD, hadj⟩
      have hdne : d ≠ a := fun h => hanotD (h ▸ hdD)
      let d' : {v : W // v ∈ (Finset.univ.erase a : Finset W)} :=
        ⟨d, Finset.mem_erase.mpr ⟨hdne, Finset.mem_univ d⟩⟩
      exact ⟨fun h => hxnotD ((hD_iff x).mp h), d', (hD_iff d').mpr hdD, (hH'_adj x d').mpr hadj⟩
  have hA'_card : (gallaiA H').card + 1 = (gallaiA H).card := by
    have hbij : (gallaiA H').card = ((gallaiA H).erase a).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact (hA_iff x).mp hx
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
      · intro v hv
        have hvne : v ≠ a := (Finset.mem_erase.mp hv).left
        refine ⟨⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩⟩, (hA_iff _).mpr hv, rfl⟩
    rw [hbij, Finset.card_erase_add_one haA]
  have ⟨hFC', hTB'⟩ := hIH H' hA'_card
  have hcomp_lift : ∀ x : {v : W // v ∈ (Finset.univ.erase a : Finset W)},
      x ∈ gallaiD H' →
      (iterInducedNbh H' (gallaiD H') (gallaiD H').card {x}).image Subtype.val =
        iterInducedNbh H (gallaiD H) (gallaiD H).card {x.val} := by
    intro x hxD'
    have hxD : x.val ∈ gallaiD H := (hD_iff x).mp hxD'
    ext w
    simp only [Finset.mem_image]
    by_cases hwD : w ∈ gallaiD H
    · have hwne : w ≠ a := fun h => hanotD (h ▸ hwD)
      let w' : {v : W // v ∈ (Finset.univ.erase a : Finset W)} :=
        ⟨w, Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ w⟩⟩
      have hwD' : w' ∈ gallaiD H' := (hD_iff w').mpr hwD
      rw [mem_iterInducedNbh_iff_reachable H (gallaiD H) hxD hwD]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyEq : y = w' := Subtype.ext rfl
        rw [hyEq] at hy
        have hr' := (mem_iterInducedNbh_iff_reachable H' (gallaiD H') hxD' hwD').mp hy
        obtain ⟨p⟩ := hr'
        let fHom : H'.induce (gallaiD H' : Set _) →g H.induce (gallaiD H : Set W) :=
          { toFun := fun z => ⟨z.val.val, (hD_iff z.val).mp z.property⟩
            map_rel' := fun h => (hH'_adj _ _).mp h }
        exact (p.map fHom).reachable
      · intro hr
        refine ⟨w', (mem_iterInducedNbh_iff_reachable H' (gallaiD H') hxD' hwD').mpr ?_, rfl⟩
        obtain ⟨p⟩ := hr
        let gHom : H.induce (gallaiD H : Set W) →g H'.induce (gallaiD H' : Set _) :=
          { toFun := fun z =>
              let z' : {v : W // v ∈ (Finset.univ.erase a : Finset W)} :=
                ⟨z.val, Finset.mem_erase.mpr
                  ⟨fun h => hanotD (h ▸ z.property), Finset.mem_univ _⟩⟩
              ⟨z', (hD_iff z').mpr z.property⟩
            map_rel' := fun h => (hH'_adj _ _).mpr h }
        exact (p.map gHom).reachable
    · constructor
      · rintro ⟨y, hy, rfl⟩
        have hyD' := iterInducedNbh_subset H' (gallaiD H') (gallaiD H').card {x}
          (Finset.singleton_subset_iff.mpr hxD') hy
        exact False.elim (hwD ((hD_iff y).mp hyD'))
      · intro hw
        exact False.elim (hwD (iterInducedNbh_subset H (gallaiD H) (gallaiD H).card {x.val}
          (Finset.singleton_subset_iff.mpr hxD) hw))
  have hcomp_card_eq : (inducedCompFinsets H' (gallaiD H')).card =
      (inducedCompFinsets H (gallaiD H)).card := by
    refine Finset.card_bij (fun K' _ => K'.image Subtype.val) ?_ ?_ ?_
    · intro K' hK'
      rw [inducedCompFinsets, Finset.mem_image] at hK' ⊢
      obtain ⟨x, hxD', rfl⟩ := hK'
      exact ⟨x.val, (hD_iff x).mp hxD', (hcomp_lift x hxD').symm⟩
    · intro K₁' _ K₂' _ hEq
      ext x
      have h1 : x.val ∈ K₁'.image Subtype.val ↔ x.val ∈ K₂'.image Subtype.val := by rw [hEq]
      simpa only [Finset.mem_image, Subtype.val_injective.eq_iff, exists_eq_right] using h1
    · intro K hK
      rw [inducedCompFinsets, Finset.mem_image] at hK
      obtain ⟨v, hvD, rfl⟩ := hK
      have hvne : v ≠ a := fun h => hanotD (h ▸ hvD)
      let x : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
        ⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩⟩
      have hxD' : x ∈ gallaiD H' := (hD_iff x).mpr hvD
      exact ⟨iterInducedNbh H' (gallaiD H') (gallaiD H').card {x},
        Finset.mem_image.mpr ⟨x, hxD', rfl⟩, hcomp_lift x hxD'⟩
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [inducedCompFinsets, Finset.mem_image] at hK
    obtain ⟨v, hvD, rfl⟩ := hK
    have hvne : v ≠ a := fun h => hanotD (h ▸ hvD)
    let x : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
      ⟨v, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩⟩
    have hxD' : x ∈ gallaiD H' := (hD_iff x).mpr hvD
    let K' := iterInducedNbh H' (gallaiD H') (gallaiD H').card {x}
    have hK' : K' ∈ inducedCompFinsets H' (gallaiD H') := Finset.mem_image.mpr ⟨x, hxD', rfl⟩
    have hKeq : K'.image Subtype.val = iterInducedNbh H (gallaiD H) (gallaiD H).card {v} :=
      hcomp_lift x hxD'
    have ⟨hFC_K', hOdd_K'⟩ := hFC' K' hK'
    have hcard_K : (iterInducedNbh H (gallaiD H) (gallaiD H).card {v}).card = K'.card := by
      rw [← hKeq, Finset.card_image_of_injective K' Subtype.val_injective]
    refine ⟨?_, hcard_K ▸ hOdd_K'⟩
    let eK : ↥(K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)}) ≃
        ↥((iterInducedNbh H (gallaiD H) (gallaiD H).card {v} : Finset W) : Set W) :=
      { toFun := fun z => ⟨z.val.val, by
          rw [Finset.mem_coe, ← hKeq]
          exact Finset.mem_image_of_mem Subtype.val z.property⟩
        invFun := fun u =>
          have huK' : u.val ∈ K'.image Subtype.val := by
            rw [hKeq]
            exact u.property
          have hu_ne : u.val ≠ a := by
            obtain ⟨z, _, hzEq⟩ := Finset.mem_image.mp huK'
            rw [← hzEq]
            exact (Finset.mem_erase.mp z.property).left
          let u' : {u : W // u ∈ (Finset.univ.erase a : Finset W)} :=
            ⟨u.val, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩⟩
          ⟨u', by
            obtain ⟨z, hzK', hzEq⟩ := Finset.mem_image.mp huK'
            have huz : u' = z := Subtype.ext hzEq.symm
            rw [huz]
            exact hzK'⟩
        left_inv := fun z => Subtype.ext (Subtype.ext rfl)
        right_inv := fun u => Subtype.ext rfl }
    have hhadj : ∀ x y : ↥(K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)}),
        (H'.induce (K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)})).Adj x y ↔
        (H.induce ((iterInducedNbh H (gallaiD H) (gallaiD H).card {v} : Finset W) : Set W)).Adj
          (eK x) (eK y) :=
      fun x y => hH'_adj x.val y.val
    exact @isFactorCritical_of_iso _ _ _ _ _ _
      (H'.induce (K' : Set {u : W // u ∈ (Finset.univ.erase a : Finset W)}))
      (fun a b => inferInstanceAs (Decidable (H'.Adj a.val b.val)))
      (H.induce ((iterInducedNbh H (gallaiD H) (gallaiD H).card {v} : Finset W) : Set W))
      (fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val)))
      eK hhadj hFC_K'
  · rw [card_subtype_erase_univ a, hcomp_card_eq] at hTB'
    have hposW : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
    omega

/-- Vertex-count balance inside a component `K` of `G[gallaiD G]` for any edge matching `M`:
twice the internal edges plus `A`–`K` edges plus unmatched vertices of `K` equals `K.card`. -/
private lemma gallaiD_comp_matching_balance
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    {K : Finset V} (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
    2 * (M.filter fun e => ∀ v ∈ e, v ∈ K).card +
      (M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)).card +
      (K \ matchedFinset M).card = K.card := by
  classical
  have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
  have hdisjDA := (gallai_partition_props G).disjoint_DA
  let MK := M.filter fun e => ∀ v ∈ e, v ∈ K
  let AK := M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)
  have hK_part : K = matchedFinset MK ∪ (K ∩ matchedFinset AK) ∪ (K \ matchedFinset M) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨fun hvK => ?_, fun h => ?_⟩
    · by_cases hvM : v ∈ matchedFinset M
      · obtain ⟨w, hvwM, hvw⟩ := exists_partner_of_mem_matchedFinset hM hvM
        by_cases hwD : w ∈ gallaiD G
        · have hwK : w ∈ K := hKprops.closed v hvK w hwD hvw
          exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(v, w),
            Finset.mem_filter.mpr ⟨hvwM, fun z hz => by
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩,
            Sym2.mem_mk_left v w⟩))
        · have hwA : w ∈ gallaiA G := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwD⟩, v, hKprops.subset hvK, hvw.symm⟩
          exact Or.inl (Or.inr ⟨hvK, Finset.mem_filter.mpr ⟨Finset.mem_univ v, s(v, w),
            Finset.mem_filter.mpr ⟨hvwM, w, hwA, v, hvK, Sym2.eq_swap⟩, Sym2.mem_mk_left v w⟩⟩)
      · exact Or.inr ⟨hvK, hvM⟩
    · rcases h with (h | ⟨hvK, _⟩) | ⟨hvK, _⟩
      · obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp h).right
        exact (Finset.mem_filter.mp he).right v hve
      · exact hvK
      · exact hvK
  have hd1 : Disjoint (matchedFinset MK) (K ∩ matchedFinset AK) :=
    Disjoint.mono_right Finset.inter_subset_right
      (disjoint_matchedFinset_of_disjoint hM (Finset.filter_subset ..) (Finset.filter_subset ..)
        (Finset.disjoint_left.mpr fun _ h1 h2 => by
          obtain ⟨a, haA, d, _, rfl⟩ := (Finset.mem_filter.mp h2).right
          exact Finset.disjoint_left.mp hdisjDA
            (hKprops.subset ((Finset.mem_filter.mp h1).right a (Sym2.mem_mk_left a d))) haA))
  have hd2 : Disjoint (matchedFinset MK ∪ (K ∩ matchedFinset AK)) (K \ matchedFinset M) := by
    refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp h1).right
      exact (Finset.mem_sdiff.mp h2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).1, hve⟩)
    · obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).right
      exact (Finset.mem_sdiff.mp h2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, (Finset.mem_filter.mp he).1, hve⟩)
  have hKAK_card : (K ∩ matchedFinset AK).card = AK.card :=
    card_inter_matchedFinset_of_cross hM (Finset.filter_subset ..)
      (Disjoint.mono_left hKprops.subset hdisjDA) fun _ he => by
        obtain ⟨a, haA, d, hdK, he_eq⟩ := (Finset.mem_filter.mp he).right
        exact ⟨d, hdK, a, haA, he_eq.trans Sym2.eq_swap⟩
  have hcard_K := congrArg Finset.card hK_part
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    matchedFinset_card_eq_two_mul (edgeMatching_subset hM (Finset.filter_subset ..)),
    hKAK_card] at hcard_K
  exact hcard_K.symm

/-- Counting endpoints in `gallaiA G` bounds matching edges incident to `gallaiA G`:
`|M_AD| + 2 * |M_AA| + |M_AC| ≤ |gallaiA G|`. -/
private lemma gallaiA_matching_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ gallaiD G, e = s(a, d)).card +
      2 * (M.filter fun e => ∃ a₁ ∈ gallaiA G, ∃ a₂ ∈ gallaiA G, e = s(a₁, a₂)).card +
      (M.filter fun e => ∃ a ∈ gallaiA G, ∃ c ∈ gallaiC G, e = s(a, c)).card ≤
      (gallaiA G).card := by
  classical
  have hpart := gallai_partition_props G
  let M_AD := M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ gallaiD G, e = s(a, d)
  let M_AA := M.filter fun e => ∃ a₁ ∈ gallaiA G, ∃ a₂ ∈ gallaiA G, e = s(a₁, a₂)
  let M_AC := M.filter fun e => ∃ a ∈ gallaiA G, ∃ c ∈ gallaiC G, e = s(a, c)
  have hA_disj_of {M₁ M₂ : Finset (Sym2 V)} (h1 : M₁ ⊆ M) (h2 : M₂ ⊆ M) (hd : Disjoint M₁ M₂) :
      Disjoint (gallaiA G ∩ matchedFinset M₁) (gallaiA G ∩ matchedFinset M₂) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (disjoint_matchedFinset_of_disjoint hM h1 h2 hd)
  have hdisj_cross {S₁ T₁ S₂ T₂ : Finset V} (hT₁S₂ : Disjoint T₁ S₂) (hT₁T₂ : Disjoint T₁ T₂) :
      Disjoint (M.filter fun e => ∃ x ∈ S₁, ∃ y ∈ T₁, e = s(x, y))
        (M.filter fun e => ∃ x ∈ S₂, ∃ y ∈ T₂, e = s(x, y)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, y₁, hy₁, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨x₂, hx₂, y₂, hy₂, heq⟩ := (Finset.mem_filter.mp h2).2
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.disjoint_left.mp hT₁T₂ hy₁ hy₂
      · exact Finset.disjoint_left.mp hT₁S₂ hy₁ hx₂
  have hd1 : Disjoint (gallaiA G ∩ matchedFinset M_AD) (gallaiA G ∩ matchedFinset M_AA) :=
    hA_disj_of (Finset.filter_subset ..) (Finset.filter_subset ..)
      (hdisj_cross hpart.disjoint_DA hpart.disjoint_DA)
  have hd2 : Disjoint (gallaiA G ∩ matchedFinset M_AD ∪ gallaiA G ∩ matchedFinset M_AA)
      (gallaiA G ∩ matchedFinset M_AC) :=
    Finset.disjoint_union_left.mpr
      ⟨hA_disj_of (Finset.filter_subset ..) (Finset.filter_subset ..)
        (hdisj_cross hpart.disjoint_DA hpart.disjoint_DC),
       hA_disj_of (Finset.filter_subset ..) (Finset.filter_subset ..)
        (hdisj_cross hpart.disjoint_AC.symm hpart.disjoint_AC.symm).symm⟩
  have hAAD : (gallaiA G ∩ matchedFinset M_AD).card = M_AD.card :=
    card_inter_matchedFinset_of_cross hM (Finset.filter_subset ..) hpart.disjoint_DA.symm
      fun _ he => (Finset.mem_filter.mp he).2
  have hAAA : (gallaiA G ∩ matchedFinset M_AA).card = 2 * M_AA.card := by
    have hEq : gallaiA G ∩ matchedFinset M_AA = matchedFinset M_AA := by
      ext v
      simp only [Finset.mem_inter, and_iff_right_iff_imp, matchedFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro ⟨_, he, hve⟩
      obtain ⟨_, ha₁, _, ha₂, rfl⟩ := (Finset.mem_filter.mp he).2
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> assumption
    rw [hEq, matchedFinset_card_eq_two_mul (edgeMatching_subset hM (Finset.filter_subset ..))]
  have hAAC : (gallaiA G ∩ matchedFinset M_AC).card = M_AC.card :=
    card_inter_matchedFinset_of_cross hM (Finset.filter_subset ..) hpart.disjoint_AC
      fun _ he => (Finset.mem_filter.mp he).2
  have hle := Finset.card_le_card (Finset.union_subset
    (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left
    : gallaiA G ∩ matchedFinset M_AD ∪ gallaiA G ∩ matchedFinset M_AA ∪
        gallaiA G ∩ matchedFinset M_AC ⊆ gallaiA G)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hAAD, hAAA, hAAC] at hle
  exact hle

/-- **Edmonds–Gallai structure theorem** (Gallai 1963/1964; Edmonds 1965; exact locators not
verified offline): characterizes the canonical `(gallaiD G, gallaiA G, gallaiC G)` partition,
factor-critical odd components of `G[D]`, the exact structure of every maximum matching, and the
Tutte–Berge barrier identity `2 * ν(G) + |comp(D)| = |V| + |A|`. -/
theorem edmonds_gallai_decomposition (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Disjoint (gallaiD G) (gallaiA G) ∧ Disjoint (gallaiD G) (gallaiC G) ∧
      Disjoint (gallaiA G) (gallaiC G) ∧ gallaiD G ∪ gallaiA G ∪ gallaiC G = Finset.univ ∧
      ∀ d ∈ gallaiD G, ∀ c ∈ gallaiC G, ¬ G.Adj d c) ∧
    (∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card) ∧
    (∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
      (∀ c ∈ gallaiC G, ∃ c' ∈ gallaiC G, s(c, c') ∈ M) ∧
      (∀ a₁ ∈ gallaiA G, ∀ a₂ ∈ gallaiA G, s(a₁, a₂) ∉ M) ∧
      (∀ a ∈ gallaiA G, ∀ c ∈ gallaiC G, s(a, c) ∉ M) ∧
      (∀ a ∈ gallaiA G, ∃ K ∈ inducedCompFinsets G (gallaiD G), ∃ d ∈ K, s(a, d) ∈ M) ∧
      (∀ K ∈ inducedCompFinsets G (gallaiD G),
        (M.filter (fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d))).card ≤ 1 ∧
        2 * (M.filter (fun e => ∀ v ∈ e, v ∈ K)).card = K.card - 1)) ∧
    (2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card =
      Fintype.card V + (gallaiA G).card) := by
  have hAC : ∀ k : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], (gallaiA H).card = k →
      (∀ K ∈ inducedCompFinsets H (gallaiD H),
        (letI : DecidableRel (H.induce (K : Set W)).Adj :=
          fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
         IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
      (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
        Fintype.card W + (gallaiA H).card) := by
    intro k
    induction k with
    | zero =>
      intro W _ _ H _ hk0
      have ⟨hFC, hTB⟩ := edmonds_gallai_base H (Finset.card_eq_zero.mp hk0)
      exact ⟨hFC, by rw [hk0, Nat.add_zero]; exact hTB⟩
    | succ k ih =>
      intro W _ _ H _ hk
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (gallaiA H).card)
      exact edmonds_gallai_ind_step H haA fun G' _ hcard => ih G' (by omega)
  have hpart := gallai_partition_props G
  have ⟨hFC, hTB⟩ := hAC (gallaiA G).card G rfl
  refine ⟨⟨hpart.disjoint_DA, hpart.disjoint_DC, hpart.disjoint_AC, hpart.union_eq_univ,
    hpart.no_edge_DC⟩, hFC, fun M hM => ?_, hTB⟩
  classical
  have hcov_notD (v : V) (hv : v ∉ gallaiD G) : v ∈ matchedFinset M :=
    by_contra fun hnot => hv ((mem_gallaiD_iff G v).mpr ⟨M, hM, hnot⟩)
  let cK (K : Finset V) := (M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d)).card
  let uK (K : Finset V) := (K \ matchedFinset M).card
  let mK (K : Finset V) := (M.filter fun e => ∀ v ∈ e, v ∈ K).card
  have hK_ident (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
      2 * mK K + cK K + uK K = K.card := gallaiD_comp_matching_balance G hM.left hK
  have hc_add_u_ge (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
      1 ≤ cK K + uK K := by
    have := hK_ident K hK
    obtain ⟨q, hq⟩ := (hFC K hK).right
    omega
  have hsum_u : (gallaiA G).card + ∑ K ∈ inducedCompFinsets G (gallaiD G), uK K =
      (inducedCompFinsets G (gallaiD G)).card := by
    have hunm : (Finset.univ \ matchedFinset M).card =
        ∑ K ∈ inducedCompFinsets G (gallaiD G), uK K := by
      rw [sdiff_matchedFinset_eq_biUnion_gallaiD G hM, Finset.card_biUnion]
      exact fun K₁ hK₁ K₂ hK₂ hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne)
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (matchedFinset M))
    rw [Finset.card_univ, hunm, matchedFinset_card_eq_two_mul hM.left, hM.right] at hsdiff
    omega
  let M_AD := M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ gallaiD G, e = s(a, d)
  let M_AA := M.filter fun e => ∃ a₁ ∈ gallaiA G, ∃ a₂ ∈ gallaiA G, e = s(a₁, a₂)
  let M_AC := M.filter fun e => ∃ a ∈ gallaiA G, ∃ c ∈ gallaiC G, e = s(a, c)
  have hsum_c : ∑ K ∈ inducedCompFinsets G (gallaiD G), cK K = M_AD.card := by
    have hbiU : M_AD = (inducedCompFinsets G (gallaiD G)).biUnion fun K =>
        M.filter fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d) := by
      ext e
      simp only [M_AD, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨heM, a, haA, d, hdD, rfl⟩
        obtain ⟨K, hK, hdK⟩ := exists_unique_comp_of_mem G (gallaiD G) hdD
        exact ⟨K, hK, heM, a, haA, d, hdK, rfl⟩
      · rintro ⟨K, hK, heM, a, haA, d, hdK, rfl⟩
        exact ⟨heM, a, haA, d, (mem_inducedCompFinsets_props G (gallaiD G) hK).subset hdK, rfl⟩
    rw [hbiU, Finset.card_biUnion]
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
    obtain ⟨a₁, ha₁, d₁, hd₁, rfl⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, _, d₂, hd₂, heq⟩ := (Finset.mem_filter.mp h2).2
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp
        (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne) hd₁ hd₂
    · exact Finset.disjoint_left.mp hpart.disjoint_DA
        ((mem_inducedCompFinsets_props G (gallaiD G) hK₂).subset hd₂) ha₁
  have hA_card_bound : M_AD.card + 2 * M_AA.card + M_AC.card ≤ (gallaiA G).card :=
    gallaiA_matching_bound G hM.left
  have hsum_ge : (inducedCompFinsets G (gallaiD G)).card ≤
      ∑ K ∈ inducedCompFinsets G (gallaiD G), (cK K + uK K) := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := inducedCompFinsets G (gallaiD G)) fun K hK => hc_add_u_ge K hK
  rw [Finset.sum_add_distrib, hsum_c] at hsum_ge
  have hnoAA (a₁ : V) (ha₁ : a₁ ∈ gallaiA G) (a₂ : V) (ha₂ : a₂ ∈ gallaiA G)
      (hmem : s(a₁, a₂) ∈ M) : False := by
    have : 0 < M_AA.card := Finset.card_pos.mpr
      ⟨s(a₁, a₂), Finset.mem_filter.mpr ⟨hmem, a₁, ha₁, a₂, ha₂, rfl⟩⟩
    omega
  have hnoAC (a : V) (haA : a ∈ gallaiA G) (c : V) (hcC : c ∈ gallaiC G)
      (hmem : s(a, c) ∈ M) : False := by
    have : 0 < M_AC.card := Finset.card_pos.mpr
      ⟨s(a, c), Finset.mem_filter.mpr ⟨hmem, a, haA, c, hcC, rfl⟩⟩
    omega
  have hcu_eq_one : ∀ K ∈ inducedCompFinsets G (gallaiD G), cK K + uK K = 1 := by
    have hsum_eq : ∑ _K ∈ inducedCompFinsets G (gallaiD G), 1 =
        ∑ K ∈ inducedCompFinsets G (gallaiD G), (cK K + uK K) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_c]
      omega
    exact fun K hK => ((Finset.sum_eq_sum_iff_of_le hc_add_u_ge).mp hsum_eq K hK).symm
  refine ⟨fun c hcC => ?_, hnoAA, hnoAC, fun a haA => ?_, fun K hK => ?_⟩
  · obtain ⟨w, hcwM, hcw⟩ := exists_partner_of_mem_matchedFinset hM.left
      (hcov_notD c fun h => Finset.disjoint_left.mp hpart.disjoint_DC h hcC)
    have hw_u : w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G := hpart.union_eq_univ ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hw_u with hwDA | hwC
    · rcases Finset.mem_union.mp hwDA with hwD | hwA
      · exact False.elim (hpart.no_edge_DC w hwD c hcC hcw.symm)
      · exact False.elim (hnoAC w hwA c hcC (Sym2.eq_swap ▸ hcwM))
    · exact ⟨w, hwC, hcwM⟩
  · obtain ⟨w, hawM, _⟩ := exists_partner_of_mem_matchedFinset hM.left
      (hcov_notD a fun h => Finset.disjoint_left.mp hpart.disjoint_DA h haA)
    have hw_u : w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G := hpart.union_eq_univ ▸ Finset.mem_univ w
    have hwD : w ∈ gallaiD G := by
      rcases Finset.mem_union.mp hw_u with hwDA | hwC
      · rcases Finset.mem_union.mp hwDA with hwD | hwA
        · exact hwD
        · exact False.elim (hnoAA a haA w hwA hawM)
      · exact False.elim (hnoAC a haA w hwC hawM)
    obtain ⟨K, hK, hwK⟩ := exists_unique_comp_of_mem G (gallaiD G) hwD
    exact ⟨K, hK, w, hwK, hawM⟩
  · have h1 := hcu_eq_one K hK
    have hid := hK_ident K hK
    dsimp only [cK, mK] at h1 hid
    exact ⟨by omega, by omega⟩

end EdmondsGallai

end Cslib.Combinatorics.HamiltonianAndGallai
