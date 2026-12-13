/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.JordanHolderSchreierSchurZassenhausAndFitting

/-!
# Composition Factors of Finite Groups

This module packages the composition-factor predicate `IsCompFactor` and its Jordan–Hölder
extension, quotient, and third-isomorphism closure lemmas directly atop `SubnormalChain`,
`SubnormalChain.IsComposition`, `SubnormalChain.factor`, `jordan_holder_uniqueness`, and
`exists_composition_subnormalChain` from
`CslibFrontier.Foundations.GroupTheory.JordanHolderSchreierSchurZassenhausAndFitting`.

It serves as shared group-theoretic foundation for downstream finite permutation-group results,
including the suborbit composition-factor prerequisite toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/11385`;
[Babai2017GraphIsomorphism]).

## Main definitions

* `Cslib.GroupTheory.IsCompFactor`: `IsCompFactor S G` holds when `S` is isomorphic to some
  factor of a composition `SubnormalChain` of `G`.

## Main results

* `Cslib.GroupTheory.isCompFactor_congr_left`, `isCompFactor_of_mulEquiv`: invariance under
  group isomorphisms on either side.
* `Cslib.GroupTheory.isCompFactor_iff_forall_composition`: Jordan–Hölder universal
  characterization across all composition series of a finite group.
* `Cslib.GroupTheory.IsCompFactor.not_subsingleton`, `IsCompFactor.card_dvd`: triviality
  exclusion and divisibility of group order.
* `Cslib.GroupTheory.isCompFactor_of_normal_or_quotient`, `isCompFactor_of_surjective_iff`,
  `isCompFactor_range_of_ker_eq`, `isCompFactor_map_quotient_equiv`,
  `isCompFactor_quotient_le_iff`: extension, surjective-image, and third-isomorphism closure.

## References

* [Babai2017GraphIsomorphism]: background context for composition-factor constraints in
  permutation-group algorithms for graph isomorphism (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/11385`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory

open Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

universe u v w

/-- `IsCompFactor S G` holds when `S` is isomorphic to some factor of a composition
`SubnormalChain` of `G`. -/
@[expose] def IsCompFactor (S : Type u) (G : Type v) [Group S] [Group G] : Prop :=
  ∃ (s : SubnormalChain G) (i : Fin s.series.length),
    s.IsComposition ∧ Nonempty (S ≃* s.factor i)

/-- Composition-factor membership is invariant under isomorphism of the simple factor `S`. -/
theorem isCompFactor_congr_left {S₁ : Type u} {S₂ : Type w} {G : Type v}
    [Group S₁] [Group S₂] [Group G] (e : S₁ ≃* S₂) :
    IsCompFactor S₁ G ↔ IsCompFactor S₂ G :=
  ⟨fun ⟨s, i, hs, ⟨eS⟩⟩ => ⟨s, i, hs, ⟨e.symm.trans eS⟩⟩,
   fun ⟨s, i, hs, ⟨eS⟩⟩ => ⟨s, i, hs, ⟨e.trans eS⟩⟩⟩

private theorem subgroup_map_step_normal {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) {A B : Subgroup G₁} (hAB : A ≤ B) [hN : (A.subgroupOf B).Normal] :
    ((A.map f).subgroupOf (B.map f)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer
    ((Subgroup.map_mono ((Subgroup.normal_subgroupOf_iff_le_normalizer hAB).mp hN)).trans
      (A.le_normalizer_map f))

private noncomputable def mapFactorEquiv {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Injective f) {A B : Subgroup G₁} (hAB : A ≤ B)
    [(A.subgroupOf B).Normal] [((A.map f).subgroupOf (B.map f)).Normal] :
    (B ⧸ A.subgroupOf B) ≃* (B.map f ⧸ (A.map f).subgroupOf (B.map f)) :=
  QuotientGroup.congr (A.subgroupOf B) ((A.map f).subgroupOf (B.map f))
    (Subgroup.equivMapOfInjective B f hf) (by
      ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      exact ⟨fun ⟨⟨a, _⟩, ha, hEq⟩ => ⟨a, ha, congrArg Subtype.val hEq⟩,
        fun ⟨a, ha, hEq⟩ => ⟨⟨a, hAB ha⟩, ha, Subtype.ext hEq⟩⟩)

private def mapSubnormalChain {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (s : SubnormalChain G₁) : SubnormalChain G₂ where
  series :=
    { length := s.series.length
      toFun := fun k => (s.series k).map e.toMonoidHom
      step := fun j =>
        ⟨Subgroup.map_mono (s.series.step j).1,
         subgroup_map_step_normal e.toMonoidHom (s.series.step j).1⟩ }
  head_eq_bot := by
    change (s.series 0).map e.toMonoidHom = ⊥
    have h0 : s.series 0 = ⊥ := s.head_eq_bot
    rw [h0, Subgroup.map_bot]
  last_eq_top := by
    change (s.series (Fin.last _)).map e.toMonoidHom = ⊤
    have hlast : s.series (Fin.last _) = ⊤ := s.last_eq_top
    rw [hlast, Subgroup.map_top_of_surjective _ e.surjective]

private theorem isCompFactor_of_mulEquiv_mp {S : Type u} {G₁ : Type v} {G₂ : Type w}
    [Group S] [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (h : IsCompFactor S G₁) :
    IsCompFactor S G₂ := by
  obtain ⟨s, i, hs, ⟨eS⟩⟩ := h
  let s' := mapSubnormalChain e s
  have hlen : s'.series.length = s.series.length := rfl
  have hfac : ∀ j : Fin s'.series.length,
      Nonempty (s.factor (j.cast hlen) ≃* s'.factor j) := fun j => by
    have hAB : s.series (j.cast hlen).castSucc ≤ s.series (j.cast hlen).succ :=
      (s.series.step (j.cast hlen)).1
    have : (((s.series (j.cast hlen).castSucc).map e.toMonoidHom).subgroupOf
        ((s.series (j.cast hlen).succ).map e.toMonoidHom)).Normal :=
      subgroup_map_step_normal e.toMonoidHom hAB
    exact ⟨mapFactorEquiv e.toMonoidHom e.injective hAB⟩
  refine ⟨s', i.cast hlen.symm, fun j => ?_, ⟨eS.trans (hfac (i.cast hlen.symm)).some⟩⟩
  have : IsSimpleGroup (s.factor (j.cast hlen)) := hs (j.cast hlen)
  exact (hfac j).some.symm.isSimpleGroup

/-- Composition-factor membership is invariant under group isomorphism `G₁ ≃* G₂`. -/
theorem isCompFactor_of_mulEquiv {S : Type u} {G₁ : Type v} {G₂ : Type w}
    [Group S] [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    IsCompFactor S G₁ ↔ IsCompFactor S G₂ :=
  ⟨isCompFactor_of_mulEquiv_mp e, isCompFactor_of_mulEquiv_mp e.symm⟩

/-- By Jordan–Hölder uniqueness (`jordan_holder_uniqueness`), `IsCompFactor S G` holds iff
every composition series of a finite group `G` has a factor isomorphic to `S`. -/
theorem isCompFactor_iff_forall_composition {S : Type u} {G : Type v}
    [Group S] [Group G] [Finite G] :
    IsCompFactor S G ↔
      ∀ s : SubnormalChain G, s.IsComposition →
        ∃ i : Fin s.series.length, Nonempty (S ≃* s.factor i) := by
  constructor
  · rintro ⟨s₀, i₀, hs₀, ⟨e₀⟩⟩ s hs
    obtain ⟨σ, hσ⟩ := jordan_holder_uniqueness s₀ s hs₀ hs
    exact ⟨σ i₀, ⟨e₀.trans (hσ i₀).some⟩⟩
  · intro hall
    obtain ⟨s₀, hs₀⟩ := exists_composition_subnormalChain G
    obtain ⟨i₀, he⟩ := hall s₀ hs₀
    exact ⟨s₀, i₀, hs₀, he⟩

/-- A trivial (subsingleton) group has no composition factors. -/
theorem IsCompFactor.not_subsingleton {S : Type u} {G : Type v}
    [Group S] [Group G] [Subsingleton G] (h : IsCompFactor S G) : False := by
  obtain ⟨s, i, hs, -⟩ := h
  exact Fin.elim0 (((SubnormalChain.length_eq_zero_iff_subsingleton hs).mpr inferInstance) ▸ i)

/-- The cardinality of every composition factor divides `Nat.card G`. -/
theorem IsCompFactor.card_dvd {S : Type u} {G : Type v} [Group S] [Group G]
    (h : IsCompFactor S G) : Nat.card S ∣ Nat.card G := by
  obtain ⟨s, i, -, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, ← subnormalChain_card_prod s]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

private def comapQuotientHom {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    {A B : Subgroup (G ⧸ N)} [(A.subgroupOf B).Normal] :
    ↥(B.comap (QuotientGroup.mk' N)) →* (B ⧸ A.subgroupOf B) where
  toFun x := QuotientGroup.mk (⟨QuotientGroup.mk' N x.val, x.property⟩ : B)
  map_one' := by
    have h1 : (⟨QuotientGroup.mk' N (1 : G), (B.comap (QuotientGroup.mk' N)).one_mem⟩ : B) = 1 :=
      Subtype.ext (map_one _)
    exact congrArg QuotientGroup.mk h1
  map_mul' x y := by
    have hm : (⟨QuotientGroup.mk' N (x * y).val, (x * y).property⟩ : B) =
      (⟨QuotientGroup.mk' N x.val, x.property⟩ : B) *
        (⟨QuotientGroup.mk' N y.val, y.property⟩ : B) := Subtype.ext (map_mul _ x.val y.val)
    exact congrArg QuotientGroup.mk hm

private theorem comapQuotient_step {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    {A B : Subgroup (G ⧸ N)} [(A.subgroupOf B).Normal] :
    ∃ (_ : ((A.comap (QuotientGroup.mk' N)).subgroupOf (B.comap (QuotientGroup.mk' N))).Normal),
      Nonempty ((B.comap (QuotientGroup.mk' N) ⧸
          (A.comap (QuotientGroup.mk' N)).subgroupOf (B.comap (QuotientGroup.mk' N))) ≃*
        (B ⧸ A.subgroupOf B)) := by
  let ψ := comapQuotientHom N (A := A) (B := B)
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N b
    exact ⟨⟨x, hb⟩, rfl⟩
  have hker : ψ.ker =
      (A.comap (QuotientGroup.mk' N)).subgroupOf (B.comap (QuotientGroup.mk' N)) := by
    ext ⟨x, hx⟩
    change QuotientGroup.mk (s := A.subgroupOf B) (⟨QuotientGroup.mk' N x, hx⟩ : B) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    rfl
  have : ((A.comap (QuotientGroup.mk' N)).subgroupOf (B.comap (QuotientGroup.mk' N))).Normal :=
    hker ▸ MonoidHom.normal_ker ψ
  exact ⟨inferInstance, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)⟩⟩

private def liftSubSeries {G : Type v} [Group G] (N : Subgroup G) (sN : SubnormalChain N) :
    RelSeries (subnormalRel G) where
  length := sN.series.length
  toFun k := (sN.series k).map N.subtype
  step j :=
    ⟨Subgroup.map_mono (sN.series.step j).1,
     subgroup_map_step_normal N.subtype (sN.series.step j).1⟩

private def pullSubSeries {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    (sQ : SubnormalChain (G ⧸ N)) : RelSeries (subnormalRel G) where
  length := sQ.series.length
  toFun k := (sQ.series k).comap (QuotientGroup.mk' N)
  step j := ⟨Subgroup.comap_mono (sQ.series.step j).1, (comapQuotient_step N).1⟩

private theorem liftPull_connect {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    (sN : SubnormalChain N) (sQ : SubnormalChain (G ⧸ N)) :
    (liftSubSeries N sN).last = (pullSubSeries N sQ).head := by
  change (sN.series (Fin.last _)).map N.subtype = (sQ.series 0).comap (QuotientGroup.mk' N)
  have h1 : sN.series (Fin.last _) = ⊤ := sN.last_eq_top
  have h2 : sQ.series 0 = ⊥ := sQ.head_eq_bot
  rw [h1, h2, Subgroup.map_top, Subgroup.range_subtype]
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]

private def smashNormalChain {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    (sN : SubnormalChain N) (sQ : SubnormalChain (G ⧸ N)) : SubnormalChain G where
  series := (liftSubSeries N sN).smash (pullSubSeries N sQ) (liftPull_connect N sN sQ)
  head_eq_bot := by
    rw [RelSeries.head_smash]
    change (sN.series 0).map N.subtype = ⊥
    have h0 : sN.series 0 = ⊥ := sN.head_eq_bot
    rw [h0, Subgroup.map_bot]
  last_eq_top := by
    rw [RelSeries.last_smash]
    change (sQ.series (Fin.last _)).comap (QuotientGroup.mk' N) = ⊤
    have hlast : sQ.series (Fin.last _) = ⊤ := sQ.last_eq_top
    rw [hlast, Subgroup.comap_top]

private theorem smashNormalChain_factors {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    (sN : SubnormalChain N) (sQ : SubnormalChain (G ⧸ N)) :
    let s := smashNormalChain N sN sQ
    have hlen : s.series.length = sN.series.length + sQ.series.length := rfl
    (∀ j : Fin sN.series.length,
      Nonempty (sN.factor j ≃* s.factor ((j.castAdd sQ.series.length).cast hlen.symm))) ∧
    (∀ j : Fin sQ.series.length,
      Nonempty (sQ.factor j ≃* s.factor ((j.natAdd sN.series.length).cast hlen.symm))) := by
  intro s hlen
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hAB : sN.series j.castSucc ≤ sN.series j.succ := (sN.series.step j).1
    have : ((sN.series j.castSucc).map N.subtype |>.subgroupOf
        ((sN.series j.succ).map N.subtype)).Normal :=
      subgroup_map_step_normal N.subtype hAB
    have h0 : (sN.series j.castSucc).map N.subtype =
        s.series ((j.castAdd sQ.series.length).cast hlen.symm).castSucc :=
      (RelSeries.smash_castAdd (p := liftSubSeries N sN) (q := pullSubSeries N sQ)
        (liftPull_connect N sN sQ) j).symm
    have h1 : (sN.series j.succ).map N.subtype =
        s.series ((j.castAdd sQ.series.length).cast hlen.symm).succ :=
      (RelSeries.smash_succ_castAdd (p := liftSubSeries N sN) (q := pullSubSeries N sQ)
        (liftPull_connect N sN sQ) j).symm
    exact ⟨(mapFactorEquiv N.subtype Subtype.coe_injective hAB).trans
      (QuotientGroup.equivQuotientSubgroupOfOfEq h0 h1)⟩
  · obtain ⟨_, ⟨eQ⟩⟩ := comapQuotient_step N
      (A := sQ.series j.castSucc) (B := sQ.series j.succ)
    have h0 : (sQ.series j.castSucc).comap (QuotientGroup.mk' N) =
        s.series ((j.natAdd sN.series.length).cast hlen.symm).castSucc :=
      (RelSeries.smash_natAdd (p := liftSubSeries N sN) (q := pullSubSeries N sQ)
        (liftPull_connect N sN sQ) j).symm
    have h1 : (sQ.series j.succ).comap (QuotientGroup.mk' N) =
        s.series ((j.natAdd sN.series.length).cast hlen.symm).succ :=
      (RelSeries.smash_succ_natAdd (p := liftSubSeries N sN) (q := pullSubSeries N sQ)
        (liftPull_connect N sN sQ) j).symm
    exact ⟨eQ.symm.trans (QuotientGroup.equivQuotientSubgroupOfOfEq h0 h1)⟩

/-- Extension closure of composition factors: for a normal subgroup `N` of a finite group `G`,
`S` is a composition factor of `G` iff `S` is a composition factor of `N` or of `G ⧸ N`. -/
theorem isCompFactor_of_normal_or_quotient {S : Type u} {G : Type v}
    [Group S] [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    IsCompFactor S G ↔ IsCompFactor S N ∨ IsCompFactor S (G ⧸ N) := by
  obtain ⟨sN, hsN⟩ := exists_composition_subnormalChain N
  obtain ⟨sQ, hsQ⟩ := exists_composition_subnormalChain (G ⧸ N)
  let s := smashNormalChain N sN sQ
  have hlen : s.series.length = sN.series.length + sQ.series.length := rfl
  obtain ⟨hL, hR⟩ := smashNormalChain_factors N sN sQ
  have hs : s.IsComposition := fun i => by
    have hi : i = (i.cast hlen).cast hlen.symm := by ext; rfl
    rw [hi]
    exact Fin.addCases (m := sN.series.length) (n := sQ.series.length)
      (motive := fun k => IsSimpleGroup (s.factor (k.cast hlen.symm)))
      (fun j => have := hsN j; (hL j).some.symm.isSimpleGroup)
      (fun j => have := hsQ j; (hR j).some.symm.isSimpleGroup) (i.cast hlen)
  constructor
  · intro hS
    obtain ⟨i, ⟨e⟩⟩ := (isCompFactor_iff_forall_composition.mp hS) s hs
    have hi : i = (i.cast hlen).cast hlen.symm := by ext; rfl
    rw [hi] at e
    exact Fin.addCases (m := sN.series.length) (n := sQ.series.length)
      (motive := fun k => (S ≃* s.factor (k.cast hlen.symm)) →
        IsCompFactor S N ∨ IsCompFactor S (G ⧸ N))
      (fun j e' => Or.inl ⟨sN, j, hsN, ⟨e'.trans (hL j).some.symm⟩⟩)
      (fun j e' => Or.inr ⟨sQ, j, hsQ, ⟨e'.trans (hR j).some.symm⟩⟩) (i.cast hlen) e
  · rintro (hN | hQ)
    · obtain ⟨j, ⟨e⟩⟩ := (isCompFactor_iff_forall_composition.mp hN) sN hsN
      exact ⟨s, (j.castAdd _).cast hlen.symm, hs, ⟨e.trans (hL j).some⟩⟩
    · obtain ⟨j, ⟨e⟩⟩ := (isCompFactor_iff_forall_composition.mp hQ) sQ hsQ
      exact ⟨s, (j.natAdd _).cast hlen.symm, hs, ⟨e.trans (hR j).some⟩⟩

/-- Exact composition-factor split along a surjective homomorphism `f : G →* Q`. -/
theorem isCompFactor_of_surjective_iff {S : Type u} {G : Type v} {Q : Type w}
    [Group S] [Group G] [Group Q] [Finite G] {f : G →* Q} (hf : Function.Surjective f) :
    IsCompFactor S G ↔ IsCompFactor S f.ker ∨ IsCompFactor S Q := by
  rw [isCompFactor_of_normal_or_quotient f.ker,
    isCompFactor_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)]

/-- Transfer of composition factors from `G ⧸ N` to `f.range` when `f.ker = N`. -/
theorem isCompFactor_range_of_ker_eq {S : Type u} {G : Type v} {Q : Type w}
    [Group S] [Group G] [Group Q] {f : G →* Q} {N : Subgroup G} [N.Normal]
    (hker : f.ker = N) (h : IsCompFactor S (G ⧸ N)) : IsCompFactor S f.range :=
  (isCompFactor_of_mulEquiv (QuotientGroup.quotientKerEquivRange f)).mp
    ((isCompFactor_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hker)).mpr h)

/-- Composition factors of `H ⧸ N.subgroupOf H` agree with those of
`H.map (QuotientGroup.mk' N)`. -/
theorem isCompFactor_map_quotient_equiv {S : Type u} {G : Type v} [Group S] [Group G]
    (H N : Subgroup G) [N.Normal] :
    IsCompFactor S (H ⧸ N.subgroupOf H) ↔ IsCompFactor S (H.map (QuotientGroup.mk' N)) := by
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker : φ.ker = N.subgroupOf H := by
    ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, φ]
  have hrange : φ.range = H.map (QuotientGroup.mk' N) := by
    ext q
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_map, Subtype.exists, exists_prop, φ]
  rw [← isCompFactor_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hker),
    isCompFactor_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ),
    isCompFactor_of_mulEquiv (MulEquiv.subgroupCongr hrange)]

/-- Third isomorphism theorem split for composition factors along nested normal subgroups
`M ≤ R`. -/
theorem isCompFactor_quotient_le_iff {S : Type u} {G : Type v}
    [Group S] [Group G] [Finite G] {M R : Subgroup G} [M.Normal] [hR : R.Normal] (hMR : M ≤ R) :
    IsCompFactor S (G ⧸ M) ↔ IsCompFactor S (R ⧸ M.subgroupOf R) ∨ IsCompFactor S (G ⧸ R) := by
  have : (R.map (QuotientGroup.mk' M)).Normal := hR.map _ (QuotientGroup.mk'_surjective M)
  rw [isCompFactor_of_normal_or_quotient (R.map (QuotientGroup.mk' M)),
    ← isCompFactor_map_quotient_equiv R M,
    isCompFactor_of_mulEquiv (QuotientGroup.quotientQuotientEquivQuotient M R hMR)]

end Cslib.GroupTheory
