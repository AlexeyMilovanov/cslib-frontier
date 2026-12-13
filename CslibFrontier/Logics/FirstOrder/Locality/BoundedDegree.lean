/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.Hanf
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Locality ranks and the bounded number of degrees property (BNDP)

This module develops Sections 4.1, 4.3, and 4.4 of [Libkin][Libkin2004]:

* **Hanf-locality and Gaifman-locality ranks** ([Libkin, Definitions 4.6 and 4.7 (§4.1,
  pp. 47–49), Theorem 4.11 (§4.3, p. 51)][Libkin2004]): `IsHanfLocalAt`, `IsHanfLocal`, `hanfRank`,
  `IsGaifmanLocalAt`, `IsGaifmanLocal`, and `gaifmanRank` formalize `k`-ary query locality and
  locality ranks on finite structures. `IsHanfLocalAt.isGaifmanLocalAt` and
  `gaifmanRank_le_of_isHanfLocal` prove Theorem 4.11: every Hanf-local query is Gaifman-local with
  `lr(Q) ≤ 3 · hlr(Q) + 1`.
* **Degree sets and bounded-degree structures** ([Libkin, Definition 4.14 and
  Lemma 4.15][Libkin2004]): `relDeg`, `degreeSet`, `structDegreeSet`, `HasBoundedRelDegree`, and
  `HasBoundedGaifmanDegree` formalize relation-position degrees and bounded-degree classes
  `STRUCT_l[σ]`. Over vocabularies with finitely many relation symbols, uniform relation-degree
  bounds and uniform Gaifman-graph-degree bounds are equivalent
  (`exists_hasBoundedGaifmanDegree_of_relDegree`, `exists_hasBoundedRelDegree_of_gaifmanDegree`).
* **Extending neighborhood isomorphism to tuple bijections** ([Libkin, Claim 4.18][Libkin2004]):
  `NbhdIso.exists_append_tupleEquiv` lifts a radius-`iterHanfRadius d m` neighborhood isomorphism
  between arbitrary `n`-tuples `a` and `b` to a bijection `π : (Fin m → M) ≃ (Fin m → M)` preserving
  radius-`d` neighborhood isomorphism of `Fin.append a c` and `Fin.append b (π c)`.
  `NbhdIso.exists_tupleEquiv` specializes this to singleton base tuples `![x], ![y] : Fin 1 → M`
  and reindexes onto `{t : Fin k → M // t i = x} ≃ {t' : Fin k → M // t' i = y}`.
* **The bounded number of degrees property (BNDP)** ([Libkin, Definition 4.16, Theorem 4.17, and
  Corollary 4.19][Libkin2004]): `HasBNDP` asserts that, on each bounded-degree class
  `STRUCT_l[σ]`, the cardinality of the query's output degree set is uniformly bounded. Every
  Gaifman-local query (`IsGaifmanLocalAt.hasBNDP`, `IsGaifmanLocal.hasBNDP`), and in particular
  every first-order formula over a finite relational language (`Formula.hasBNDP`), has the BNDP.

**Scope and conventions.** Following `CslibFrontier.Logics.FirstOrder.Locality.Hanf`, Hanf-locality
(`IsHanfLocalAt`) quantifies over finite nonempty structures (`[Finite M] [Nonempty M]`) to avoid
nullary-relation counterexamples on empty carriers; Gaifman-locality (`IsGaifmanLocalAt`) and
`HasBNDP` require `[Finite M]`. The degree definitions (`relDeg`, `degreeSet`, `structDegreeSet`,
`HasBoundedRelDegree`, `HasBoundedGaifmanDegree`) measure cardinalities in `ℕ∞` via `ENat.card`
(returning `⊤` on infinite neighborhoods rather than the `Nat.card = 0` junk value), and Lemma 4.15
(`exists_hasBoundedGaifmanDegree_of_relDegree`, `exists_hasBoundedRelDegree_of_gaifmanDegree`)
holds on arbitrary (possibly infinite) structures without `[Finite M]`. Several conventions differ
slightly from [Libkin][Libkin2004]:
* **Arity `k = 0`:** Libkin restricts Definitions 4.7 and 4.16, Theorems 4.11 and 4.17, and
  Corollary 4.13 to positive arities (`m > 0`). Here `k = 0` is permitted: `Fin 0 → M` has a unique
  empty tuple with empty neighborhood, so `IsGaifmanLocalAt L 0 Q` (`gaifmanRank = 0`) and
  `HasBNDP L Q` (`degreeSet = ∅`) hold vacuously for every `0`-ary Boolean query `Q`.
* **No `IsoClosed` assumption:** Unlike [Libkin, Definition 2.7][Libkin2004], queries `Q` are not
  assumed to be isomorphism-closed (`IsoClosed`), making Theorems 4.11 and 4.17 slightly stronger.
* **Loopless Gaifman graph:** `Cslib.Logic.FO.Locality.gaifmanGraph` is a loopless `SimpleGraph`,
  whereas [Libkin, Definition 4.1][Libkin2004] includes self-loops `(a, a)`. On nonempty structures
  this shifts Gaifman-graph vertex degrees by `1`, while Lemma 4.15 and `hasBNDP_iff_gaifman`
  remain equivalent.
* **Claim 4.18:** `NbhdIso.exists_append_tupleEquiv` states Claim 4.18 for arbitrary base tuples
  `a b : Fin n → M` and extension length `m : ℕ`; `NbhdIso.exists_tupleEquiv` specializes it to
  singleton base tuples `![x], ![y] : Fin 1 → M` fixing coordinate `i : Fin k` (`m = k - 1`), which
  yields `relDeg (Q M) i x = relDeg (Q M) i y` for Theorem 4.17.

## Main definitions

* `Cslib.Logic.FO.Locality.IsHanfLocalAt`, `Cslib.Logic.FO.Locality.IsHanfLocal`,
  `Cslib.Logic.FO.Locality.hanfRank`: Hanf-locality and Hanf-locality rank
  ([Libkin, Definition 4.6][Libkin2004]).
* `Cslib.Logic.FO.Locality.IsGaifmanLocalAt`, `Cslib.Logic.FO.Locality.IsGaifmanLocal`,
  `Cslib.Logic.FO.Locality.gaifmanRank`: Gaifman-locality and Gaifman-locality rank
  ([Libkin, Definition 4.7][Libkin2004]).
* `Cslib.Logic.FO.Locality.relDeg`, `Cslib.Logic.FO.Locality.degreeSet`,
  `Cslib.Logic.FO.Locality.structDegreeSet`, `Cslib.Logic.FO.Locality.HasBoundedRelDegree`,
  `Cslib.Logic.FO.Locality.HasBoundedGaifmanDegree`: degree sets and bounded-degree structures
  ([Libkin, Definition 4.14][Libkin2004]).
* `Cslib.Logic.FO.Locality.HasBNDP`: bounded number of degrees property
  ([Libkin, Definition 4.16][Libkin2004]).
* `Cslib.Logic.FO.Locality.iterHanfRadius`: radius recursion `d ↦ 3d + 1` used in Claim 4.18.

## Main results

* `Cslib.Logic.FO.Locality.IsHanfLocalAt.isGaifmanLocalAt`,
  `Cslib.Logic.FO.Locality.gaifmanRank_le_of_isHanfLocal`: Hanf-local implies Gaifman-local with
  `lr(Q) ≤ 3 · hlr(Q) + 1` ([Libkin, Theorem 4.11][Libkin2004]).
* `Cslib.Logic.FO.Locality.exists_hasBoundedGaifmanDegree_of_relDegree`,
  `Cslib.Logic.FO.Locality.exists_hasBoundedRelDegree_of_gaifmanDegree`: equivalence of
  relation-degree and Gaifman-graph-degree bounds ([Libkin, Lemma 4.15][Libkin2004]).
* `Cslib.Logic.FO.Locality.NbhdIso.exists_append_tupleEquiv`,
  `Cslib.Logic.FO.Locality.NbhdIso.exists_tupleEquiv`: extending neighborhood isomorphism to
  neighborhood-isomorphism-preserving tuple bijections ([Libkin, Claim 4.18][Libkin2004]).
* `Cslib.Logic.FO.Locality.IsGaifmanLocalAt.hasBNDP`,
  `Cslib.Logic.FO.Locality.IsGaifmanLocal.hasBNDP`: every Gaifman-local query has the BNDP
  ([Libkin, Theorem 4.17][Libkin2004]).
* `Cslib.Logic.FO.Locality.Formula.hasBNDP`: every first-order query over a finite relational
  language has the BNDP ([Libkin, Corollary 4.19][Libkin2004]).

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 4: Definitions 4.6 and 4.7
  (§4.1, pp. 47–49), Theorem 4.11 (§4.3, p. 51), Definitions 4.14 and 4.16 (§4.4, p. 55),
  Lemma 4.15 (§4.4, p. 55), Theorem 4.17 and Claim 4.18 (§4.4, p. 56), and Corollary 4.19
  (§4.4, p. 57).
-/

public section

open FirstOrder Language Structure

namespace Cslib.Logic.FO.Locality

universe u v w

variable {L : Language.{u, v}}

/-! ### Hanf-locality and Gaifman-locality ranks -/

section LocalityRank

/-- A `k`-ary query `Q` is **Hanf-local at radius `d`** ([Libkin, Definition 4.6][Libkin2004])
when Hanf-equivalent tuples across finite nonempty `L`-structures agree on `Q`. -/
@[expose] def IsHanfLocalAt (L : Language.{u, v}) {k : ℕ} (d : ℕ)
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Finite M] [Nonempty M]
    (a : Fin k → M) (b : Fin k → N), HanfEquiv L d a b → (Q M a ↔ Q N b)

/-- A `k`-ary query `Q` is **Hanf-local** ([Libkin, Definition 4.6][Libkin2004]) if it is
Hanf-local at some radius `d`. -/
@[expose] def IsHanfLocal (L : Language.{u, v}) {k : ℕ}
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∃ d, IsHanfLocalAt L d Q

/-- The **Hanf-locality rank** `hlr(Q)` of a Hanf-local query
([Libkin, Definition 4.6][Libkin2004]): the least radius `d` witnessing `IsHanfLocalAt L d Q`. -/
noncomputable def hanfRank (L : Language.{u, v}) {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocal L Q) : ℕ :=
  letI := Classical.propDecidable
  Nat.find h

theorem isHanfLocalAt_hanfRank {k : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsHanfLocal L Q) : IsHanfLocalAt L (hanfRank L h) Q :=
  letI := Classical.propDecidable
  Nat.find_spec h

theorem hanfRank_le {k d : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsHanfLocal L Q) (hd : IsHanfLocalAt L d Q) : hanfRank L h ≤ d :=
  letI := Classical.propDecidable
  Nat.find_min' h hd

theorem IsHanfLocalAt.mono {k d r : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsHanfLocalAt L d Q) (hdr : d ≤ r) : IsHanfLocalAt L r Q :=
  fun M N _ _ _ _ a b hab => h M N a b (hab.mono hdr)

/-- Every first-order formula over a relational language is Hanf-local at radius
`(3 ^ quantifierRank φ - 1) / 2` ([Libkin, Theorem 4.12][Libkin2004]). -/
theorem isHanfLocalAt_formula [L.IsRelational] {k : ℕ} (φ : L.Formula (Fin k)) :
    IsHanfLocalAt L ((3 ^ quantifierRank φ - 1) / 2)
      (fun (M : Type w) [L.Structure M] a => φ.Realize a) :=
  fun _ _ _ _ _ _ _ _ hab => hab.duplicatorWins.formula_realize_iff le_rfl

/-- A `k`-ary query `Q` is **Gaifman-local at radius `d`** ([Libkin, Definition 4.7][Libkin2004])
when tuples with isomorphic radius-`d` neighborhoods inside any finite `L`-structure agree on
`Q`. -/
@[expose] def IsGaifmanLocalAt (L : Language.{u, v}) {k : ℕ} (d : ℕ)
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Finite M] (a₁ a₂ : Fin k → M),
    NbhdIso L d a₁ a₂ → (Q M a₁ ↔ Q M a₂)

/-- A `k`-ary query `Q` is **Gaifman-local** ([Libkin, Definition 4.7][Libkin2004]) if it is
Gaifman-local at some radius `d`. -/
@[expose] def IsGaifmanLocal (L : Language.{u, v}) {k : ℕ}
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∃ d, IsGaifmanLocalAt L d Q

/-- The **Gaifman-locality rank** `lr(Q)` of a Gaifman-local query
([Libkin, Definition 4.7][Libkin2004]): the least radius `d` witnessing
`IsGaifmanLocalAt L d Q`. -/
noncomputable def gaifmanRank (L : Language.{u, v}) {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsGaifmanLocal L Q) : ℕ :=
  letI := Classical.propDecidable
  Nat.find h

theorem isGaifmanLocalAt_gaifmanRank {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsGaifmanLocal L Q) :
    IsGaifmanLocalAt L (gaifmanRank L h) Q :=
  letI := Classical.propDecidable
  Nat.find_spec h

theorem gaifmanRank_le {k d : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsGaifmanLocal L Q) (hd : IsGaifmanLocalAt L d Q) : gaifmanRank L h ≤ d :=
  letI := Classical.propDecidable
  Nat.find_min' h hd

theorem IsGaifmanLocalAt.mono {k d r : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsGaifmanLocalAt L d Q) (hdr : d ≤ r) : IsGaifmanLocalAt L r Q :=
  fun M _ _ a₁ a₂ hab => h M a₁ a₂ (hab.mono hdr)

/-- Every first-order formula over a relational language is Gaifman-local at radius
`(3 ^ (quantifierRank φ + 1) - 1) / 2` ([Libkin, Corollary 4.13][Libkin2004]). -/
theorem isGaifmanLocalAt_formula [L.IsRelational] {k : ℕ} (φ : L.Formula (Fin k)) :
    IsGaifmanLocalAt L ((3 ^ (quantifierRank φ + 1) - 1) / 2)
      (fun (M : Type w) [L.Structure M] a => φ.Realize a) :=
  fun _ _ _ _ _ hab => hab.formula_realize_iff le_rfl

/-- [Libkin, Theorem 4.11][Libkin2004]: a query that is Hanf-local at radius `d` is Gaifman-local
at radius `3 * d + 1`. -/
theorem IsHanfLocalAt.isGaifmanLocalAt {k d : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocalAt L d Q) :
    IsGaifmanLocalAt L (3 * d + 1) Q := by
  intro M _ _ a₁ a₂ hab
  rcases isEmpty_or_nonempty M with _ | _
  · obtain _ | k' := k
    · rw [Subsingleton.elim a₁ a₂]
    · exact isEmptyElim (a₁ 0)
  · exact h M M a₁ a₂ (hanfEquiv_of_nbhdIso (Equiv.refl M) (fun _ => NbhdIso.refl _ _) hab)

/-- Every Hanf-local query is Gaifman-local ([Libkin, Theorem 4.11][Libkin2004]). -/
theorem IsHanfLocal.isGaifmanLocal {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocal L Q) :
    IsGaifmanLocal L Q :=
  let ⟨d, hd⟩ := h; ⟨3 * d + 1, hd.isGaifmanLocalAt⟩

/-- **Locality rank inequality** ([Libkin, Theorem 4.11][Libkin2004]): `lr(Q) ≤ 3 · hlr(Q) + 1`. -/
theorem gaifmanRank_le_of_isHanfLocal {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocal L Q) :
    gaifmanRank L h.isGaifmanLocal ≤ 3 * hanfRank L h + 1 :=
  gaifmanRank_le h.isGaifmanLocal (isHanfLocalAt_hanfRank h).isGaifmanLocalAt

end LocalityRank

/-! ### Degree sets and bounded-degree structures -/

section DegreeSet

/-- The position-`i` degree of `a` in a `l`-ary relation `S`: the number of tuples `t` in `S`
having `t i = a` in `ℕ∞` (equal to `⊤` if infinitely many such tuples exist)
([Libkin, Definition 4.14][Libkin2004]). -/
@[expose] noncomputable def relDeg {M : Type*} {l : ℕ} (S : (Fin l → M) → Prop) (i : Fin l)
    (a : M) : ℕ∞ :=
  ENat.card {t : Fin l → M // S t ∧ t i = a}

/-- The **degree set** of an `l`-ary relation `S` on `M` ([Libkin, Definition 4.14][Libkin2004]):
all position degrees `relDeg S i a` achieved by elements of `M`. -/
@[expose] noncomputable def degreeSet {M : Type*} {l : ℕ} (S : (Fin l → M) → Prop) : Set ℕ∞ :=
  {d | ∃ (i : Fin l) (a : M), relDeg S i a = d}

/-- The **degree set** of an `L`-structure `M` ([Libkin, Definition 4.14][Libkin2004]): the union
of the degree sets of all relations in `L`. -/
@[expose] noncomputable def structDegreeSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set ℕ∞ :=
  {d | ∃ (l : ℕ) (R : L.Relations l), d ∈ degreeSet (M := M) (RelMap R)}

/-- `M ∈ STRUCT_l[σ]` ([Libkin, Definition 4.14][Libkin2004]): every relation-position degree of `M`
is at most `l` (false on structures with infinite relation-position degrees). -/
@[expose] def HasBoundedRelDegree (L : Language.{u, v}) (l : ℕ) (M : Type w) [L.Structure M] :
    Prop :=
  ∀ d ∈ structDegreeSet L M, d ≤ l

/-- Every element of `M` has at most `l` neighbors in the Gaifman graph `gaifmanGraph L M`
(false if any vertex has infinitely many neighbors). -/
@[expose] def HasBoundedGaifmanDegree (L : Language.{u, v}) (l : ℕ) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ x : M, ENat.card ((gaifmanGraph L M).neighborSet x) ≤ l

private structure WitnessIndex (L : Language.{u, v}) : Type v where
  arity : ℕ
  rel : L.Relations arity
  pos₁ : Fin arity
  pos₂ : Fin arity
  ne : pos₁ ≠ pos₂

private instance finite_witnessIndex [Finite (Σ m, L.Relations m)] : Finite (WitnessIndex L) := by
  let E : WitnessIndex L ≃
      Σ (p : Σ m : ℕ, L.Relations m), {q : Fin p.1 × Fin p.1 // q.1 ≠ q.2} :=
    { toFun := fun w => ⟨⟨w.arity, w.rel⟩, ⟨(w.pos₁, w.pos₂), w.ne⟩⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2.val.1, p.2.val.2, p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

private noncomputable def maxRelArity (L : Language.{u, v}) [Finite (Σ m, L.Relations m)] : ℕ :=
  letI := Fintype.ofFinite (Σ m : ℕ, L.Relations m)
  (Finset.univ : Finset (Σ m : ℕ, L.Relations m)).sup Sigma.fst

private theorem le_maxRelArity [Finite (Σ m, L.Relations m)] {m : ℕ}
    (R : L.Relations m) : m ≤ maxRelArity L :=
  letI := Fintype.ofFinite (Σ k : ℕ, L.Relations k)
  Finset.le_sup (f := Sigma.fst)
    (Finset.mem_univ (⟨m, R⟩ : Σ k : ℕ, L.Relations k))

private theorem finite_of_enatCard_le {α : Type*} {l : ℕ} (h : ENat.card α ≤ l) : Finite α :=
  not_infinite_iff_finite.1 fun _ =>
    ENat.natCast_ne_top l (top_unique (ENat.card_eq_top_of_infinite (α := α) ▸ h))

/-- Uniform relation-degree bounds imply uniform Gaifman-graph-degree bounds over a language with
finitely many relation symbols, on arbitrary (possibly infinite) structures
([Libkin, Lemma 4.15][Libkin2004]). -/
theorem exists_hasBoundedGaifmanDegree_of_relDegree [Finite (Σ m, L.Relations m)] (l : ℕ) :
    ∃ B : ℕ, ∀ (M : Type w) [L.Structure M],
      HasBoundedRelDegree L l M → HasBoundedGaifmanDegree L B M := by
  classical
  refine ⟨l * Nat.card (WitnessIndex L), fun M _ hdeg x => ?_⟩
  let fiber (idx : WitnessIndex L) :=
    {t : Fin idx.arity → M // RelMap idx.rel t ∧ t idx.pos₁ = x}
  let W := Σ idx : WitnessIndex L, fiber idx
  have hwit : ∀ y : (gaifmanGraph L M).neighborSet x,
      ∃ w : W, w.2.val w.1.pos₂ = y.val := by
    rintro ⟨y, hy⟩
    rw [SimpleGraph.mem_neighborSet, gaifmanGraph_adj] at hy
    obtain ⟨hxy, m, R, t, hR, ⟨i, rfl⟩, j, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (congrArg t h)
    exact ⟨⟨⟨m, R, i, j, hij⟩, ⟨t, hR, rfl⟩⟩, rfl⟩
  let inj : (gaifmanGraph L M).neighborSet x → W := fun y => Classical.choose (hwit y)
  have hinj : Function.Injective inj := fun y₁ y₂ heq => by
    apply Subtype.ext
    have h1 : (inj y₁).2.val (inj y₁).1.pos₂ = y₁.val := Classical.choose_spec (hwit y₁)
    have h2 : (inj y₂).2.val (inj y₂).1.pos₂ = y₂.val := Classical.choose_spec (hwit y₂)
    rw [← h1, ← h2]
    exact congrArg (fun w : W => w.2.val w.1.pos₂) heq
  have hfiber (idx : WitnessIndex L) : ENat.card (fiber idx) ≤ l :=
    hdeg _ ⟨idx.arity, idx.rel, idx.pos₁, x, rfl⟩
  have (idx : WitnessIndex L) : Finite (fiber idx) := finite_of_enatCard_le (hfiber idx)
  have : Finite ((gaifmanGraph L M).neighborSet x) := Finite.of_injective inj hinj
  have : Fintype ((gaifmanGraph L M).neighborSet x) := Fintype.ofFinite _
  have : Fintype (WitnessIndex L) := Fintype.ofFinite _
  have (idx : WitnessIndex L) : Fintype (fiber idx) := Fintype.ofFinite _
  have hbound (idx : WitnessIndex L) : Fintype.card (fiber idx) ≤ l := by
    have h := hfiber idx
    rwa [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
  rw [ENat.card_eq_coe_fintype_card, Nat.cast_le]
  calc Fintype.card ((gaifmanGraph L M).neighborSet x)
      ≤ ∑ idx : WitnessIndex L, Fintype.card (fiber idx) :=
        (Fintype.card_le_of_injective inj hinj).trans_eq Fintype.card_sigma
    _ ≤ ∑ _idx : WitnessIndex L, l := Finset.sum_le_sum fun idx _ => hbound idx
    _ = l * Nat.card (WitnessIndex L) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
          mul_comm]

private theorem ncard_insert_neighborSet_le {M : Type w} [L.Structure M] {l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) (a : M) :
    (insert a ((gaifmanGraph L M).neighborSet a)).ncard ≤ l + 1 := by
  have hg : Nat.card ((gaifmanGraph L M).neighborSet a) ≤ l :=
    ENat.toNat_le_of_le_natCast (hdeg a)
  rw [Nat.card_coe_set_eq] at hg
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hg 1)

/-- Uniform Gaifman-graph-degree bounds imply uniform relation-degree bounds over a language with
finitely many relation symbols, on arbitrary (possibly infinite) structures
([Libkin, Lemma 4.15][Libkin2004]). -/
theorem exists_hasBoundedRelDegree_of_gaifmanDegree [Finite (Σ m, L.Relations m)] (l : ℕ) :
    ∃ B : ℕ, ∀ (M : Type w) [L.Structure M],
      HasBoundedGaifmanDegree L l M → HasBoundedRelDegree L B M := by
  classical
  refine ⟨(l + 1) ^ maxRelArity L, fun M _ hdeg d ⟨m, R, i, a, hd⟩ => ?_⟩
  subst hd
  have : Finite ((gaifmanGraph L M).neighborSet a) := finite_of_enatCard_le (hdeg a)
  let Nb := {y : M // y ∈ insert a ((gaifmanGraph L M).neighborSet a)}
  have : Finite Nb := Set.Finite.to_subtype (Set.Finite.insert a (Set.toFinite _))
  let f : {t : Fin m → M // RelMap R t ∧ t i = a} → (Fin m → Nb) := fun t j =>
    ⟨t.val j, by
      rcases eq_or_ne (t.val j) a with hja | hja
      · exact Set.mem_insert_iff.2 (.inl hja)
      · rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, gaifmanGraph_adj]
        exact .inr ⟨hja.symm, m, R, t.val, t.property.1, ⟨i, t.property.2⟩, j, rfl⟩⟩
  have hinj : Function.Injective f := fun t₁ t₂ heq =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun heq j))
  have hnb : Nat.card Nb ≤ l + 1 := by
    rw [Nat.card_coe_set_eq]
    exact ncard_insert_neighborSet_le hdeg a
  have : Finite {t : Fin m → M // RelMap R t ∧ t i = a} := Finite.of_injective f hinj
  have : Fintype {t : Fin m → M // RelMap R t ∧ t i = a} := Fintype.ofFinite _
  rw [relDeg, ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, Nat.cast_le]
  calc Nat.card {t : Fin m → M // RelMap R t ∧ t i = a}
      ≤ Nat.card (Fin m → Nb) := Nat.card_le_card_of_injective f hinj
    _ = (Nat.card Nb) ^ m := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (l + 1) ^ m := Nat.pow_le_pow_left hnb m
    _ ≤ (l + 1) ^ maxRelArity L := Nat.pow_le_pow_right (by omega) (le_maxRelArity R)

/-- The **bounded number of degrees property (BNDP)** ([Libkin, Definition 4.16][Libkin2004]):
for every `l`, there is a bound `c` on the cardinality of `degreeSet (Q M)` across all finite
structures `M` with relation degrees at most `l` (`STRUCT_l[σ]`). -/
@[expose] def HasBNDP (L : Language.{u, v}) {k : ℕ}
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∀ l : ℕ, ∃ c : ℕ, ∀ (M : Type w) [L.Structure M] [Finite M],
    HasBoundedRelDegree L l M → (degreeSet (Q M)).ncard ≤ c

/-- Over a vocabulary with finitely many relation symbols, `HasBNDP` is equivalent to the same
condition stated with Gaifman-graph-degree bounds ([Libkin, Lemma 4.15][Libkin2004]). -/
theorem hasBNDP_iff_gaifman [Finite (Σ m, L.Relations m)] {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} :
    HasBNDP L Q ↔ ∀ l : ℕ, ∃ c : ℕ, ∀ (M : Type w) [L.Structure M] [Finite M],
      HasBoundedGaifmanDegree L l M → (degreeSet (Q M)).ncard ≤ c := by
  constructor
  · intro h l
    obtain ⟨B, hB⟩ := exists_hasBoundedRelDegree_of_gaifmanDegree.{u, v, w} (L := L) l
    obtain ⟨c, hc⟩ := h B
    exact ⟨c, fun M _ _ hdeg => hc M (hB M hdeg)⟩
  · intro h l
    obtain ⟨B, hB⟩ := exists_hasBoundedGaifmanDegree_of_relDegree.{u, v, w} (L := L) l
    obtain ⟨c, hc⟩ := h B
    exact ⟨c, fun M _ _ hdeg => hc M (hB M hdeg)⟩

end DegreeSet

/-! ### Claim 4.18, Theorem 4.17, and Corollary 4.19 -/

section BNDP

/-- Iterated neighborhood radius for `Claim 4.18`:
`iterHanfRadius d 0 = d` and `iterHanfRadius d (m + 1) = 3 * iterHanfRadius d m + 1`. -/
@[expose] def iterHanfRadius (d : ℕ) : ℕ → ℕ
  | 0 => d
  | m + 1 => 3 * iterHanfRadius d m + 1

private theorem nbhdIso_comp_equiv {M : Type*} {N : Type*} [L.Structure M] [L.Structure N]
    {d k k' : ℕ} (e : Fin k' ≃ Fin k) {a : Fin k → M} {b : Fin k → N} (H : NbhdIso L d a b) :
    NbhdIso L d (a ∘ e) (b ∘ e) := by
  obtain ⟨h, Hh⟩ := nbhdIso_iff.1 H
  have hba : ball L (a ∘ e) d = ball L a d := Set.ext fun z => by
    simp only [mem_ball]
    exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ =>
      ⟨e.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
  have hbb : ball L (b ∘ e) d = ball L b d := Set.ext fun z => by
    simp only [mem_ball]
    exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ =>
      ⟨e.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
  exact nbhdIso_iff.2 ⟨h, ⟨hba ▸ hbb ▸ Hh.bijOn, fun j => Hh.map_tuple (e j),
    fun R t ht => Hh.relMap_iff R t (fun i => hba ▸ ht i)⟩⟩

private theorem hanfEquiv_exists_tupleEquiv {M : Type*} {N : Type*} [L.Structure M]
    [L.Structure N] [Finite M] {d : ℕ} :
    ∀ (m : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      HanfEquiv L (iterHanfRadius d m) a b →
        ∃ π : (Fin (m + 1) → M) ≃ (Fin (m + 1) → N),
          ∀ c, NbhdIso L d (Fin.append a c) (Fin.append b (π c))
  | 0, n, a, b, H => by
    obtain ⟨f, hf⟩ := hanfEquiv_iff.1 H
    let π : (Fin 1 → M) ≃ (Fin 1 → N) :=
      { toFun := fun c _ => f (c 0)
        invFun := fun c' _ => f.symm (c' 0)
        left_inv := fun c => funext fun i => by rw [Fin.eq_zero i]; exact f.symm_apply_apply _
        right_inv := fun c' => funext fun i => by rw [Fin.eq_zero i]; exact f.apply_symm_apply _ }
    refine ⟨π, fun c => ?_⟩
    rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc]
    exact hf (c 0)
  | m + 1, n, a, b, H => by
    obtain ⟨f, hf⟩ := H.exists_equiv
    have ih := fun x : M => hanfEquiv_exists_tupleEquiv m (hf x)
    let π₁ := fun x : M => Classical.choose (ih x)
    have hπ₁ := fun x : M => Classical.choose_spec (ih x)
    let π : (Fin (m + 2) → M) ≃ (Fin (m + 2) → N) :=
      { toFun := fun c => Fin.cons (f (c 0)) (π₁ (c 0) (Fin.tail c))
        invFun := fun c' =>
          let x := f.symm (c' 0)
          Fin.cons x ((π₁ x).symm (Fin.tail c'))
        left_inv := fun c => by
          simp only [Fin.cons_zero, Equiv.symm_apply_apply, Fin.tail_cons]
          exact Fin.cons_self_tail c
        right_inv := fun c' => by
          simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply]
          exact Fin.cons_self_tail c' }
    refine ⟨π, fun c => ?_⟩
    have hc := nbhdIso_comp_equiv (finCongr (Nat.succ_add_eq_add_succ n (m + 1)).symm)
      (hπ₁ (c 0) (Fin.tail c))
    have ha : (Fin.append (Fin.snoc a (c 0)) (Fin.tail c) ∘
        finCongr (Nat.succ_add_eq_add_succ n (m + 1)).symm) = Fin.append a c := by
      rw [← Fin.cons_self_tail c, Fin.append_right_cons]; rfl
    have hb : (Fin.append (Fin.snoc b (f (c 0))) (π₁ (c 0) (Fin.tail c)) ∘
        finCongr (Nat.succ_add_eq_add_succ n (m + 1)).symm) = Fin.append b (π c) := by
      change _ = Fin.append b (Fin.cons (f (c 0)) (π₁ (c 0) (Fin.tail c)))
      rw [Fin.append_right_cons]; rfl
    rw [ha, hb] at hc
    exact hc

/-- Extending a neighborhood isomorphism to a bijection on appended tuples
([Libkin, Claim 4.18][Libkin2004]): if `n`-tuples `a` and `b` in a finite structure `M` have
isomorphic radius-`iterHanfRadius d m` neighborhoods, there is a bijection on `m`-tuples
preserving radius-`d` neighborhood isomorphism on the concatenated `(n + m)`-tuples. -/
theorem NbhdIso.exists_append_tupleEquiv {M : Type w} [L.Structure M] [Finite M] {n m d : ℕ}
    {a b : Fin n → M} (h : NbhdIso L (iterHanfRadius d m) a b) :
    ∃ π : (Fin m → M) ≃ (Fin m → M),
      ∀ c : Fin m → M, NbhdIso L d (Fin.append a c) (Fin.append b (π c)) := by
  cases m with
  | zero =>
    refine ⟨Equiv.refl _, fun c => ?_⟩
    have hc := nbhdIso_comp_equiv (finCongr (Nat.add_zero n)) h
    have ha : a ∘ finCongr (Nat.add_zero n) = Fin.append a c :=
      funext fun i => (Fin.append_left a c (Fin.cast (Nat.add_zero n) i)).symm
    have hb : b ∘ finCongr (Nat.add_zero n) = Fin.append b c :=
      funext fun i => (Fin.append_left b c (Fin.cast (Nat.add_zero n) i)).symm
    simpa only [Equiv.refl_apply, ha, hb, iterHanfRadius] using hc
  | succ m' =>
    exact hanfEquiv_exists_tupleEquiv m'
      (hanfEquiv_of_nbhdIso (Equiv.refl M) (fun _ => NbhdIso.refl _ _) h)

private def fixCoordEquiv {α : Type*} {m : ℕ} (i : Fin (m + 1)) (z : α) :
    {t : Fin (m + 1) → α // t i = z} ≃ (Fin m → α) where
  toFun t j := t.val (i.succAbove j)
  invFun c := ⟨Fin.insertNth (α := fun _ => α) i z c,
    Fin.insertNth_apply_same (α := fun _ => α) i z c⟩
  left_inv t := by
    apply Subtype.ext
    ext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp only [Fin.insertNth_apply_same (α := fun _ => α)]; exact t.property.symm
    · simp only [Fin.insertNth_apply_succAbove (α := fun _ => α)]
  right_inv c := funext fun j => by
    simp only [Fin.insertNth_apply_succAbove (α := fun _ => α)]

private def consToInsertEquiv {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) ≃ Fin (1 + m) :=
  ((finSuccEquiv' i).trans (finSuccEquiv m).symm).trans (finCongr (Nat.add_comm m 1))

private theorem append_consToInsertEquiv {α : Type*} {m : ℕ} (i : Fin (m + 1))
    (z : α) (u : Fin m → α) :
    Fin.append ![z] u ∘ consToInsertEquiv i = Fin.insertNth (α := fun _ => α) i z u := by
  ext j
  rw [Function.comp_apply, Fin.append_left_eq_cons]
  simp only [Function.comp_apply, consToInsertEquiv, Equiv.trans_apply, finCongr_apply,
    Fin.cast_cast, Fin.cast_refl, id_eq]
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp only [finSuccEquiv'_at, finSuccEquiv_symm_none, Fin.cons_zero, Fin.insertNth_apply_same,
      Matrix.cons_val_zero]
  · simp only [finSuccEquiv'_succAbove, finSuccEquiv_symm_some, Fin.cons_succ,
      Fin.insertNth_apply_succAbove]

/-- Coordinate-fiber specialization of `NbhdIso.exists_append_tupleEquiv` ([Libkin, Claim 4.18]
[Libkin2004]): if singleton points `![x]` and `![y]` in a finite structure `M` have isomorphic
radius-`iterHanfRadius d (k - 1)` neighborhoods, then for every coordinate `i : Fin k` there is a
bijection `{t : Fin k → M // t i = x} ≃ {t' : Fin k → M // t' i = y}` that preserves radius-`d`
neighborhood isomorphism on the full `k`-tuples. -/
theorem NbhdIso.exists_tupleEquiv {M : Type w} [L.Structure M] [Finite M] {k d : ℕ}
    (i : Fin k) {x y : M} (h : NbhdIso L (iterHanfRadius d (k - 1)) ![x] ![y]) :
    ∃ π : {t : Fin k → M // t i = x} ≃ {t' : Fin k → M // t' i = y},
      ∀ t : {t : Fin k → M // t i = x}, NbhdIso L d t.val (π t).val := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel i.pos).symm⟩
  obtain ⟨π, hπ⟩ := NbhdIso.exists_append_tupleEquiv (by simpa only [Nat.add_sub_cancel] using h)
  refine ⟨(fixCoordEquiv i x).trans (π.trans (fixCoordEquiv i y).symm), fun t => ?_⟩
  have hiso := nbhdIso_comp_equiv (consToInsertEquiv i) (hπ (fixCoordEquiv i x t))
  rw [append_consToInsertEquiv, append_consToInsertEquiv] at hiso
  have hx : Fin.insertNth i x (fixCoordEquiv i x t) = t.val :=
    congrArg Subtype.val ((fixCoordEquiv i x).symm_apply_apply t)
  have hy : Fin.insertNth i y (π (fixCoordEquiv i x t)) =
      ((fixCoordEquiv i y).symm (π (fixCoordEquiv i x t))).val := rfl
  rw [hx, hy] at hiso
  simpa only [Equiv.trans_apply] using hiso

private theorem isGaifmanLocal_relDeg_eq_of_nbhdIso {k d : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (hQ : IsGaifmanLocalAt L d Q)
    (M : Type w) [L.Structure M] [Finite M] (i : Fin k) {x y : M}
    (hxy : NbhdIso L (iterHanfRadius d (k - 1)) ![x] ![y]) :
    relDeg (Q M) i x = relDeg (Q M) i y := by
  obtain ⟨π, hπ⟩ := NbhdIso.exists_tupleEquiv i hxy
  refine ENat.card_congr
    { toFun := fun t => ⟨(π ⟨t.val, t.property.2⟩).val,
        (hQ M _ _ (hπ ⟨t.val, t.property.2⟩)).1 t.property.1, (π ⟨t.val, t.property.2⟩).property⟩
      invFun := fun t' => ⟨(π.symm ⟨t'.val, t'.property.2⟩).val,
        (hQ M _ _ (hπ _)).2 (by simpa only [Equiv.apply_symm_apply] using t'.property.1),
        (π.symm ⟨t'.val, t'.property.2⟩).property⟩
      left_inv := fun t => Subtype.ext <| by
        simpa only [Subtype.coe_eta] using congrArg Subtype.val (π.symm_apply_apply _)
      right_inv := fun t' => Subtype.ext <| by
        simpa only [Subtype.coe_eta] using congrArg Subtype.val (π.apply_symm_apply _) }

private theorem ncard_ball_const_le {M : Type w} [L.Structure M] [Finite M] {l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) (x : M) (r : ℕ) :
    (ball L ![x] r).ncard ≤ (l + 1) ^ r := by
  classical
  have : Fintype M := Fintype.ofFinite M
  have hD : ∀ v : M, (gaifmanGraph L M).degree v ≤ l := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact ENat.toNat_le_of_le_natCast (hdeg v)
  have hball : ball L ![x] r = ({v : M | (gaifmanGraph L M).edist x v ≤ r} : Finset M) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_ball,
      Fin.exists_fin_one, Matrix.cons_val_zero]
  rw [hball, Set.ncard_coe_finset]
  exact SimpleGraph.card_edist_le_le hD x r

private structure BoundedNbhdData (L : Language.{u, v}) (B : ℕ) : Type v where
  size : Fin (B + 1)
  center : Fin (B + 1)
  rels : ∀ (p : Σ m, L.Relations m), (Fin p.1 → Fin (B + 1)) → Prop

private instance finite_boundedNbhdData [Finite (Σ m, L.Relations m)] (B : ℕ) :
    Finite (BoundedNbhdData L B) := by
  let E : BoundedNbhdData L B ≃
      Σ (s : Fin (B + 1)),
        Fin (B + 1) × (∀ p : Σ m, L.Relations m, (Fin p.1 → Fin (B + 1)) → Prop) :=
    { toFun := fun d => ⟨d.size, d.center, d.rels⟩
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

private noncomputable def ballEquivFin {M : Type w} [L.Structure M] [Finite M] (r : ℕ) (x : M) :
    ball L ![x] r ≃ Fin (ball L ![x] r).ncard :=
  Finite.equivFinOfCardEq (by simp only [Nat.card_coe_set_eq])

private noncomputable def boundedNbhdCode {M : Type w} [L.Structure M] [Finite M] {r l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) (x : M) : BoundedNbhdData L ((l + 1) ^ r) :=
  letI := Classical.propDecidable
  let s : ℕ := (ball L ![x] r).ncard
  have hs : s ≤ (l + 1) ^ r := ncard_ball_const_le hdeg x r
  let e := ballEquivFin (L := L) r x
  { size := ⟨s, Nat.lt_succ_of_le hs⟩
    center := (e ⟨x, mem_ball_self ![x] r 0⟩).castLE (Nat.le_succ_of_le hs)
    rels := fun p t =>
      if h : ∀ j, (t j).val < s then RelMap p.2 (fun j => (e.symm ⟨(t j).val, h j⟩).val)
      else False }

private theorem nbhdIso_of_boundedNbhdCode_eq {M : Type w} [L.Structure M] [Finite M] {r l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) {x y : M}
    (heq : boundedNbhdCode hdeg (r := r) x = boundedNbhdCode hdeg (r := r) y) :
    NbhdIso L r ![x] ![y] := by
  classical
  let ex := ballEquivFin (L := L) r x
  let ey := ballEquivFin (L := L) r y
  have hsize : (ball L ![x] r).ncard = (ball L ![y] r).ncard := congrArg (fun d => d.size.val) heq
  let fwd : _ ≃ _ := (ex.trans (finCongr hsize)).trans ey.symm
  let h : M → M := fun u => if hu : u ∈ ball L ![x] r then (fwd ⟨u, hu⟩).val else y
  have h_apply (u) (hu : u ∈ ball L ![x] r) : h u = (fwd ⟨u, hu⟩).val := dite_eq_left hu
  refine nbhdIso_iff.2 ⟨h, ⟨⟨fun u hu => (h_apply u hu).symm ▸ (fwd ⟨u, hu⟩).property,
      fun u₁ hu₁ u₂ hu₂ huv => congrArg Subtype.val
        (fwd.injective (Subtype.ext ((h_apply u₁ hu₁).symm.trans (huv.trans (h_apply u₂ hu₂))))),
      fun v hv => ⟨(fwd.symm ⟨v, hv⟩).val, (fwd.symm ⟨v, hv⟩).property,
        (h_apply _ (fwd.symm ⟨v, hv⟩).property).trans
          (congrArg Subtype.val (fwd.apply_symm_apply ⟨v, hv⟩))⟩⟩,
      fun i =>
        (Fin.forall_fin_one (p := fun j => h (![x] j) = ![y] j)).2 ?_ i, fun {m} R t ht => ?_⟩⟩
  · have hcenter : (ex ⟨x, mem_ball_self ![x] r 0⟩).val = (ey ⟨y, mem_ball_self ![y] r 0⟩).val :=
      congrArg (fun d => d.center.val) heq
    have hpt : fwd ⟨x, mem_ball_self ![x] r 0⟩ = ⟨y, mem_ball_self ![y] r 0⟩ :=
      ey.injective (Fin.ext (by
        simpa only [fwd, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
          using hcenter))
    exact (h_apply x (mem_ball_self ![x] r 0)).trans (congrArg Subtype.val hpt)
  · have hcomp : h ∘ t = fun j => (fwd ⟨t j, ht j⟩).val := funext fun j => h_apply (t j) (ht j)
    let u : Fin m → Fin ((l + 1) ^ r + 1) :=
      fun j => (ex ⟨t j, ht j⟩).castLE (Nat.le_succ_of_le (ncard_ball_const_le hdeg x r))
    have hrel := congrArg (fun d => d.rels ⟨m, R⟩ u) heq
    have hu_x : ∀ j, (u j).val < (ball L ![x] r).ncard := fun j => (ex ⟨t j, ht j⟩).isLt
    have hu_y : ∀ j, (u j).val < (ball L ![y] r).ncard := fun j => hsize ▸ hu_x j
    dsimp only [boundedNbhdCode] at hrel
    rw [dite_eq_left hu_x, dite_eq_left hu_y] at hrel
    have hlhs : (fun j => (ex.symm ⟨(u j).val, hu_x j⟩).val) = t :=
      funext fun j => congrArg Subtype.val (ex.symm_apply_apply ⟨t j, ht j⟩)
    rw [hlhs] at hrel
    rw [hcomp]
    exact (Eq.to_iff hrel).symm

/-- **Bounded number of degrees property for Gaifman-local queries**
([Libkin, Theorem 4.17][Libkin2004]): every Gaifman-local query over a vocabulary with finitely
many relation symbols has the BNDP. -/
theorem IsGaifmanLocalAt.hasBNDP [Finite (Σ m, L.Relations m)] {k d : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (hQ : IsGaifmanLocalAt L d Q) :
    HasBNDP L Q := by
  intro l
  obtain ⟨B, hB⟩ := exists_hasBoundedGaifmanDegree_of_relDegree.{u, v, w} (L := L) l
  let r := iterHanfRadius d (k - 1)
  refine ⟨k * Nat.card (BoundedNbhdData L ((B + 1) ^ r)), fun M _ _ hdeg => ?_⟩
  have hG : HasBoundedGaifmanDegree L B M := hB M hdeg
  let code : M → BoundedNbhdData L ((B + 1) ^ r) := boundedNbhdCode hG
  let img := {b : BoundedNbhdData L ((B + 1) ^ r) // ∃ x : M, code x = b}
  let g : Fin k × img → ℕ∞ := fun p => relDeg (Q M) p.1 (Classical.choose p.2.property)
  have hsub : degreeSet (Q M) ⊆ Set.range g := by
    rintro _ ⟨i, x, rfl⟩
    have hx : ∃ x' : M, code x' = code x := ⟨x, rfl⟩
    refine ⟨⟨i, ⟨code x, hx⟩⟩, ?_⟩
    exact isGaifmanLocal_relDeg_eq_of_nbhdIso hQ M i
      (nbhdIso_of_boundedNbhdCode_eq hG (Classical.choose_spec hx))
  have himg : Nat.card img ≤ Nat.card (BoundedNbhdData L ((B + 1) ^ r)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hrange : (Set.range g).ncard ≤ Nat.card (Fin k × img) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization g)
      Set.rangeFactorization_surjective
  calc (degreeSet (Q M)).ncard
      ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub
    _ ≤ Nat.card (Fin k × img) := hrange
    _ = k * Nat.card img := by rw [Nat.card_prod, Nat.card_fin]
    _ ≤ k * Nat.card (BoundedNbhdData L ((B + 1) ^ r)) := Nat.mul_le_mul_left k himg

/-- Every Gaifman-local query over a vocabulary with finitely many relation symbols has the BNDP
([Libkin, Theorem 4.17][Libkin2004]). -/
theorem IsGaifmanLocal.hasBNDP [Finite (Σ m, L.Relations m)] {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (hQ : IsGaifmanLocal L Q) :
    HasBNDP L Q :=
  let ⟨_, hd⟩ := hQ; hd.hasBNDP

/-- Every first-order formula over a finite relational language defines a query having the BNDP
([Libkin, Corollary 4.19][Libkin2004]). -/
theorem Formula.hasBNDP [L.IsRelational] [Finite (Σ m, L.Relations m)] {k : ℕ}
    (φ : L.Formula (Fin k)) :
    HasBNDP L (fun (M : Type w) [L.Structure M] a => φ.Realize a) :=
  (isGaifmanLocalAt_formula φ).hasBNDP

end BNDP

end Cslib.Logic.FO.Locality
