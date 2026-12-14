/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.QuantifierRank
public import CslibFrontier.Logics.SecondOrder.Alternation
public import CslibFrontier.Logics.SecondOrder.Existential
import CslibFrontier.Foundations.ModelTheory.Basic
import CslibFrontier.Logics.FirstOrder.Basic
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Monadic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Spectra of first-order and second-order sentences

The **spectrum** of a first-order sentence `φ : L.Sentence` (`Cslib.Logic.FO.spectrum`) is the set
of positive cardinalities `n > 0` admitting a finite `L`-structure on `Fin n` that satisfies `φ`
[Asser][Asser1955], [Jones and Selman][JonesSelman1974], [Fagin][Fagin1974].

We define `Cslib.Logic.FO.IsFOSpectrum` over finite relational languages `L : Language.{0, 0}`
(equipped with `[L.IsRelational]` and `Nonempty (Vocabulary L)`), along with:

* `Cslib.Logic.FO.IsBoundedAritySpectrum d`: spectra of sentences over finite relational languages
  whose relation symbols all have arity at most `d`.
* `Cslib.Logic.FO.IsBoundedSpectrum d q`: spectra of sentences with relation arities at most `d`
  and first-order quantifier rank at most `q`.
* `Cslib.Logic.FO.IsESOBoundedSpectrum d q`: spectra of existential second-order (`Σ_1^1`)
  sentences over the empty language with relation-variable arities at most `d` and matrix quantifier
  rank at most `q`.
* `Cslib.Logic.FO.IsSigmaOneSpectrum k`, `Cslib.Logic.FO.IsPiOneSpectrum k`: generalized spectra
  for the second-order alternation hierarchy over the empty language [Stockmeyer][Stockmeyer1976].

Note on signature convention: `IsFOSpectrum` quantifies over finite *relational* languages (no
function symbols), matching `Cslib.Logic.Vocabulary` and `Cslib.Logic.ESO.Sentence`. Replacing each
`k`-ary function symbol by its `(k + 1)`-ary functional graph reduces any finite first-order
signature with functions to a finite relational one in the standard sense.

## Main definitions

* `Cslib.Logic.Vocabulary.empty`: the empty relational vocabulary on `Language.empty`.
* `Cslib.Logic.FO.spectrum`: the set of positive finite model cardinalities of a sentence.
* `Cslib.Logic.FO.IsFOSpectrum`: first-order relational spectra.
* `Cslib.Logic.FO.IsBoundedAritySpectrum`, `Cslib.Logic.FO.IsBoundedSpectrum`: arity-bounded and
  `(arity, quantifier-rank)`-bounded first-order relational spectra.
* `Cslib.Logic.FO.IsESOBoundedSpectrum`: `(arity, quantifier-rank)`-bounded `ESO` spectra over
  `Language.empty`.
* `Cslib.Logic.FO.IsSigmaOneSpectrum`, `Cslib.Logic.FO.IsPiOneSpectrum`: higher-order spectra
  over `Language.empty`.
* `Cslib.Logic.FO.evenPos`: the set `{n | 0 < n ∧ Even n}` of positive even naturals.

## Main results

* `Cslib.Logic.FO.isBoundedSpectrum_iff_isESOBoundedSpectrum`,
  `Cslib.Logic.FO.isFOSpectrum_iff_esoDefinable`,
  `Cslib.Logic.FO.isFOSpectrum_iff_isSigmaOneSpectrum_one`: equivalence between first-order
  relational spectra and `ESO` / `Σ_1^1` over `Language.empty` on nonempty finite structures.
* `Cslib.Logic.FO.IsFOSpectrum.union`, `Cslib.Logic.FO.IsFOSpectrum.inter`,
  `Cslib.Logic.FO.isBoundedAritySpectrum_zero_of_finite`,
  `Cslib.Logic.FO.isBoundedAritySpectrum_zero_of_cofinite`: closure properties and finite/cofinite
  spectra.
* `Cslib.Logic.FO.evenPos_isBoundedSpectrum`: `evenPos` is a spectrum of arity `2` and quantifier
  rank `3` (fixed-point-free involution).
* `Cslib.Logic.FO.spectrum_monadic_upward_closed`,
  `Cslib.Logic.FO.isBoundedAritySpectrum_one_iff_finite_or_cofinite`,
  `Cslib.Logic.FO.isBoundedAritySpectrum_zero_eq_one`: **monadic spectrum collapse**
  [Lowenheim1915] — every monadic relational spectrum (`arity ≤ 1`, unbounded quantifier rank) is
  finite or cofinite in `ℕ+`, so `Spec_0(FO) = Spec_1(FO)`.
* `Cslib.Logic.FO.evenPos_not_isBoundedAritySpectrum_one`,
  `Cslib.Logic.FO.boundedAritySpectrum_one_ssubset_two`: **unconditional `Spec_1(FO) ⊊ Spec_2(FO)`**
  with unbounded quantifier rank.

## References

* [G. Asser, *Das Repräsentantenproblem im Prädikatenkalkül der ersten Stufe mit
  Identität*][Asser1955]
* [R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*][Fagin1974]
* [N. D. Jones, A. L. Selman, *Turing Machines and the Spectra of First-Order
  Formulas*][JonesSelman1974]
* [L. Löwenheim, *Über Möglichkeiten im Relativkalkül*][Lowenheim1915]
* [L. Stockmeyer, *The polynomial-time hierarchy*][Stockmeyer1976]
-/

public section

universe u v u' v'

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

namespace Cslib.Logic

/-- The finite relational vocabulary of the empty language (`0` relation symbols). -/
@[expose] def Vocabulary.empty : Vocabulary FirstOrder.Language.empty where
  count := 0
  symbol := _root_.Equiv.equivOfIsEmpty _ _

@[simp]
theorem Vocabulary.empty_wellFormed_iff (a : EncodedStructure) :
    Vocabulary.empty.WellFormed a ↔ a.tables = [] := by
  constructor
  · rintro ⟨hlen, -⟩
    exact List.eq_nil_of_length_eq_zero hlen
  · intro h
    exact ⟨by simp [Vocabulary.empty, h], fun i => i.elim0⟩

namespace FO

/-! ### Core spectrum definitions -/

/-- The **spectrum** of a first-order sentence `φ`: the set of positive finite cardinalities
`n > 0` for which `Fin n` admits an `L`-structure satisfying `φ` [Asser1955]. -/
@[expose] def spectrum {L : Language.{u, v}} (φ : L.Sentence) : Set ℕ :=
  {n | 0 < n ∧ ∃ _ : L.Structure (Fin n), Fin n ⊨ φ}

@[simp]
theorem mem_spectrum {L : Language.{u, v}} {φ : L.Sentence} {n : ℕ} :
    n ∈ spectrum φ ↔ 0 < n ∧ ∃ _ : L.Structure (Fin n), Fin n ⊨ φ :=
  Iff.rfl

/-- `S` is a **first-order (relational) spectrum** if it is the spectrum of some sentence over a
finite relational language `L : Language.{0, 0}` (`[L.IsRelational]`, `Nonempty (Vocabulary L)`). -/
@[expose] def IsFOSpectrum (S : Set ℕ) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : L.IsRelational),
    Nonempty (Vocabulary L) ∧ ∃ φ : L.Sentence, spectrum φ = S

/-- `S` is a **first-order spectrum of arity at most `d`** if it is the spectrum of some sentence
over a finite relational language all of whose relation symbols have arity `≤ d` (with unbounded
quantifier rank). -/
@[expose] def IsBoundedAritySpectrum (d : ℕ) (S : Set ℕ) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : L.IsRelational),
    Nonempty (Vocabulary L) ∧ (∀ n, d < n → IsEmpty (L.Relations n)) ∧
      ∃ φ : L.Sentence, spectrum φ = S

/-- `S` is a **first-order spectrum of arity at most `d` and quantifier rank at most `q`**. -/
@[expose] def IsBoundedSpectrum (d q : ℕ) (S : Set ℕ) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : L.IsRelational),
    Nonempty (Vocabulary L) ∧ (∀ n, d < n → IsEmpty (L.Relations n)) ∧
      ∃ φ : L.Sentence, quantifierRank φ ≤ q ∧ spectrum φ = S

/-- The set of positive finite cardinalities satisfying an `ESO` sentence over `Language.empty`,
with relation-variable arities at most `d` and first-order matrix quantifier rank at most `q`. -/
@[expose] def IsESOBoundedSpectrum (d q : ℕ) (S : Set ℕ) : Prop :=
  ∃ Φ : ESO.Sentence FirstOrder.Language.empty,
    (∀ i, Φ.arity i ≤ d) ∧ quantifierRank Φ.matrix ≤ q ∧
      S = {n | 0 < n ∧ letI : FirstOrder.Language.empty.Structure (Fin n) := default;
        Φ.Realize (Fin n)}

/-- `S` is a **`Σ_k^1` spectrum** over the empty language: the positive cardinalities satisfying a
prenex `Σ_k^1` sentence over `Language.empty` [Stockmeyer1976]. -/
@[expose] def IsSigmaOneSpectrum (k : ℕ) (S : Set ℕ) : Prop :=
  ∃ Φ : SO.PrefixSentence FirstOrder.Language.empty true k,
    S = {n | 0 < n ∧ letI : FirstOrder.Language.empty.Structure (Fin n) := default;
      Φ.Realize (Fin n)}

/-- `S` is a **`Π_k^1` spectrum** over the empty language: the positive cardinalities satisfying a
prenex `Π_k^1` sentence over `Language.empty` [Stockmeyer1976]. -/
@[expose] def IsPiOneSpectrum (k : ℕ) (S : Set ℕ) : Prop :=
  ∃ Φ : SO.PrefixSentence FirstOrder.Language.empty false k,
    S = {n | 0 < n ∧ letI : FirstOrder.Language.empty.Structure (Fin n) := default;
      Φ.Realize (Fin n)}

/-- The set of positive even natural numbers `{2, 4, 6, …}`. -/
@[expose] def evenPos : Set ℕ := {n | 0 < n ∧ Even n}

/-! ### Monotonicity and positivity -/

theorem IsBoundedSpectrum.isBoundedAritySpectrum {d q : ℕ} {S : Set ℕ}
    (h : IsBoundedSpectrum d q S) : IsBoundedAritySpectrum d S :=
  let ⟨L, hrel, hv, har, φ, _, hφ⟩ := h
  ⟨L, hrel, hv, har, φ, hφ⟩

theorem IsBoundedAritySpectrum.isFOSpectrum {d : ℕ} {S : Set ℕ}
    (h : IsBoundedAritySpectrum d S) : IsFOSpectrum S :=
  let ⟨L, hrel, hv, _, φ, hφ⟩ := h
  ⟨L, hrel, hv, φ, hφ⟩

theorem IsBoundedSpectrum.isFOSpectrum {d q : ℕ} {S : Set ℕ}
    (h : IsBoundedSpectrum d q S) : IsFOSpectrum S :=
  h.isBoundedAritySpectrum.isFOSpectrum

theorem IsBoundedAritySpectrum.mono {d d' : ℕ} (hdd : d ≤ d') {S : Set ℕ}
    (h : IsBoundedAritySpectrum d S) : IsBoundedAritySpectrum d' S :=
  let ⟨L, hrel, hv, har, φ, hφ⟩ := h
  ⟨L, hrel, hv, fun n hn => har n (by omega), φ, hφ⟩

theorem IsBoundedSpectrum.mono {d d' q q' : ℕ} (hdd : d ≤ d') (hqq : q ≤ q') {S : Set ℕ}
    (h : IsBoundedSpectrum d q S) : IsBoundedSpectrum d' q' S :=
  let ⟨L, hrel, hv, har, φ, hqr, hφ⟩ := h
  ⟨L, hrel, hv, fun n hn => har n (by omega), φ, hqr.trans hqq, hφ⟩

/-- A set is a bounded-arity spectrum of arity at most `d` if and only if it has some bounded
quantifier-rank witness of arity at most `d`. -/
theorem isBoundedAritySpectrum_iff_exists_isBoundedSpectrum {d : ℕ} {S : Set ℕ} :
    IsBoundedAritySpectrum d S ↔ ∃ q, IsBoundedSpectrum d q S :=
  ⟨fun ⟨L, hrel, hv, har, φ, hφ⟩ => ⟨quantifierRank φ, L, hrel, hv, har, φ, le_rfl, hφ⟩,
   fun ⟨_, h⟩ => h.isBoundedAritySpectrum⟩

theorem IsFOSpectrum.exists_isBoundedSpectrum {S : Set ℕ} (h : IsFOSpectrum S) :
    ∃ d q, IsBoundedSpectrum d q S := by
  obtain ⟨L, hrel, ⟨v⟩, φ, rfl⟩ := h
  refine ⟨v.maxArity, quantifierRank φ, L, hrel, ⟨v⟩, fun n hn => ⟨fun r => ?_⟩, φ, le_rfl, rfl⟩
  have hle : v.arity (v.symbol.symm ⟨n, r⟩) ≤ v.maxArity :=
    v.arity_le_maxArity (v.symbol.symm ⟨n, r⟩)
  unfold Vocabulary.arity at hle
  rw [v.symbol.apply_symm_apply] at hle
  exact (not_lt_of_ge hle) hn

theorem pos_of_mem_isFOSpectrum {S : Set ℕ} (h : IsFOSpectrum S) {n : ℕ} (hn : n ∈ S) :
    0 < n := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact hn.1

/-! ### Equivalence with `ESO` (`Σ_1^1`) over `Language.empty` -/

private def varLanguageVocab {ι : Type} {arity : ι → ℕ} {m : ℕ} (e : Fin m ≃ ι) :
    Vocabulary (ESO.varLanguage arity) where
  count := m
  symbol :=
    { toFun := fun j => ⟨arity (e j), ⟨e j, rfl⟩⟩
      invFun := fun r => e.symm r.2.val
      left_inv := fun j => e.symm_apply_apply j
      right_inv := fun ⟨_, i, hi⟩ => by
        subst hi
        change (⟨arity (e (e.symm i)), ⟨e (e.symm i), rfl⟩⟩ :
          Σ n, (ESO.varLanguage arity).Relations n) = ⟨arity i, ⟨i, rfl⟩⟩
        have he : e (e.symm i) = i := e.apply_symm_apply i
        generalize e (e.symm i) = j at he ⊢
        subst he
        rfl }

private def toSumVarHom {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L) :
    L →ᴸ FirstOrder.Language.empty.sum (ESO.varLanguage v.arity) where
  onFunction _ f := isEmptyElim f
  onRelation n r := Sum.inr ⟨v.symbol.symm ⟨n, r⟩, by
    change (v.symbol (v.symbol.symm ⟨n, r⟩)).1 = n
    rw [v.symbol.apply_symm_apply]⟩

private theorem relMap_cast_sigma {L : Language.{0, 0}} {M : Type*} (s : L.Structure M)
    {a b : Σ n, L.Relations n} (h : a = b) (x : Fin b.1 → M) :
    s.RelMap a.2 (x ∘ Fin.cast (congrArg Sigma.fst h)) ↔ s.RelMap b.2 x := by
  subst h
  rfl

private def ofSumEmptyHom (L : Language.{0, 0}) :
    FirstOrder.Language.empty.sum L →ᴸ L where
  onFunction _
    | .inl f => isEmptyElim f
    | .inr f => f
  onRelation _
    | .inl r => isEmptyElim r
    | .inr r => r

private theorem ofSumEmptyHom_isExpansionOn (L : Language.{0, 0}) {M : Type*} [L.Structure M] :
    @LHom.IsExpansionOn _ _ (ofSumEmptyHom L) M
      (@sumStructure FirstOrder.Language.empty L M default inferInstance) inferInstance :=
  @LHom.IsExpansionOn.mk _ _ _ M
    (@sumStructure FirstOrder.Language.empty L M default inferInstance) inferInstance
    (fun {_} f _ => match f with | .inl f => isEmptyElim f | .inr _ => rfl)
    (fun {_} r _ => match r with | .inl r => isEmptyElim r | .inr _ => rfl)

/-- **Exact correspondence between bounded first-order spectra and bounded `ESO` sentences over
`Language.empty`**, preserving both relation arity bound `d` and matrix quantifier rank `q`. -/
theorem isBoundedSpectrum_iff_isESOBoundedSpectrum {d q : ℕ} {S : Set ℕ} :
    IsBoundedSpectrum d q S ↔ IsESOBoundedSpectrum d q S := by
  constructor
  · rintro ⟨L, hrel, ⟨v⟩, har, φ, hqr, rfl⟩
    let Φ : ESO.Sentence FirstOrder.Language.empty :=
      { Var := Fin v.count
        arity := v.arity
        matrix := (toSumVarHom v).onSentence φ }
    refine ⟨Φ, fun i => ?_, ?_, ?_⟩
    · by_contra hgt
      change ¬ v.arity i ≤ d at hgt
      exact (har (v.arity i) (by omega)).elim (v.symbol i).2
    · simpa only [Φ, quantifierRank_onSentence] using hqr
    · ext n
      simp only [mem_spectrum, Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ?_
      let _ : FirstOrder.Language.empty.Structure (Fin n) := default
      constructor
      · rintro ⟨s, hs⟩
        let R : ∀ i : Fin v.count, Set (Fin (v.arity i) → Fin n) :=
          fun i => {x | s.RelMap (v.symbol i).2 x}
        refine ⟨R, ?_⟩
        have hexp : @LHom.IsExpansionOn _ _ (toSumVarHom v) (Fin n) s
            (@sumStructure FirstOrder.Language.empty _ (Fin n) default
              (ESO.varLanguage.structure R)) :=
          @LHom.IsExpansionOn.mk _ _ _ (Fin n) s
            (@sumStructure FirstOrder.Language.empty _ (Fin n) default
              (ESO.varLanguage.structure R))
            (fun {_} f => isEmptyElim f)
            (fun {k} r x => propext (relMap_cast_sigma s (v.symbol.apply_symm_apply ⟨k, r⟩) x))
        exact (@LHom.realize_onSentence _ _ (Fin n) s
          (@sumStructure FirstOrder.Language.empty _ (Fin n) default
            (ESO.varLanguage.structure R))
          (toSumVarHom v) hexp φ).2 hs
      · rintro ⟨R, hR⟩
        let s : L.Structure (Fin n) :=
          { funMap := fun f => isEmptyElim f
            RelMap := fun {k} r x =>
              (x ∘ Fin.cast (by
                change (v.symbol (v.symbol.symm ⟨k, r⟩)).1 = k
                rw [v.symbol.apply_symm_apply])) ∈ R (v.symbol.symm ⟨k, r⟩) }
        refine ⟨s, ?_⟩
        have hexp : @LHom.IsExpansionOn _ _ (toSumVarHom v) (Fin n) s
            (@sumStructure FirstOrder.Language.empty _ (Fin n) default
              (ESO.varLanguage.structure R)) :=
          @LHom.IsExpansionOn.mk _ _ _ (Fin n) s
            (@sumStructure FirstOrder.Language.empty _ (Fin n) default
              (ESO.varLanguage.structure R))
            (fun {_} f => isEmptyElim f)
            (fun _ _ => rfl)
        exact (@LHom.realize_onSentence _ _ (Fin n) s
          (@sumStructure FirstOrder.Language.empty _ (Fin n) default
            (ESO.varLanguage.structure R))
          (toSumVarHom v) hexp φ).1 hR
  · rintro ⟨Φ, har, hqr, rfl⟩
    let L := ESO.varLanguage Φ.arity
    let e : Fin (Nat.card Φ.Var) ≃ Φ.Var := (Finite.equivFin Φ.Var).symm
    let φ : L.Sentence := (ofSumEmptyHom L).onSentence Φ.matrix
    refine ⟨L, inferInstance, ⟨varLanguageVocab e⟩, fun n hn => ⟨fun ⟨i, hi⟩ => ?_⟩,
      φ, ?_, ?_⟩
    · have := har i; omega
    · simpa only [φ, quantifierRank_onSentence] using hqr
    · ext n
      simp only [mem_spectrum, Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ?_
      let _ : FirstOrder.Language.empty.Structure (Fin n) := default
      constructor
      · rintro ⟨s, hs⟩
        let R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → Fin n) :=
          fun i => {x | s.RelMap ⟨i, rfl⟩ x}
        have hs_eq : ESO.varLanguage.structure R = s := by
          refine FirstOrder.Language.Structure.ext_of_isRelational fun {k} r x => ?_
          rcases r with ⟨i, rfl⟩
          rfl
        refine ⟨R, ?_⟩
        rw [hs_eq]
        exact (@LHom.realize_onSentence _ _ (Fin n)
          (@sumStructure FirstOrder.Language.empty L (Fin n) default s) s
          (ofSumEmptyHom L) (ofSumEmptyHom_isExpansionOn L) Φ.matrix).1 hs
      · rintro ⟨R, hR⟩
        let _ : L.Structure (Fin n) := ESO.varLanguage.structure R
        exact ⟨ESO.varLanguage.structure R,
          (@LHom.realize_onSentence _ _ (Fin n)
            (@sumStructure FirstOrder.Language.empty L (Fin n) default
              (ESO.varLanguage.structure R))
            (ESO.varLanguage.structure R)
            (ofSumEmptyHom L) (ofSumEmptyHom_isExpansionOn L) Φ.matrix).2 hR⟩

/-- First-order relational spectra are exactly the sets of positive cardinalities of finite models
of existential second-order (`ESO`) sentences over `Language.empty`. -/
private theorem isFOSpectrum_iff_exists_eso {S : Set ℕ} :
    IsFOSpectrum S ↔
      ∃ Φ : ESO.Sentence FirstOrder.Language.empty,
        S = {n | 0 < n ∧ letI : FirstOrder.Language.empty.Structure (Fin n) := default;
          Φ.Realize (Fin n)} := by
  constructor
  · intro h
    obtain ⟨d, q, hbq⟩ := h.exists_isBoundedSpectrum
    obtain ⟨Φ, _, _, hS⟩ := isBoundedSpectrum_iff_isESOBoundedSpectrum.1 hbq
    exact ⟨Φ, hS⟩
  · rintro ⟨Φ, hS⟩
    classical
    let _ := Fintype.ofFinite Φ.Var
    let d := Finset.univ.sup Φ.arity
    have hd : ∀ i, Φ.arity i ≤ d := fun i => Finset.le_sup (f := Φ.arity) (Finset.mem_univ i)
    exact (isBoundedSpectrum_iff_isESOBoundedSpectrum.2
      ⟨Φ, hd, le_rfl, hS⟩).isFOSpectrum

/-- First-order relational spectra coincide with `ESO.Definable` classes of finite structures over
`Language.empty` restricted to positive cardinalities. -/
theorem isFOSpectrum_iff_esoDefinable {S : Set ℕ} :
    IsFOSpectrum S ↔ (∀ n ∈ S, 0 < n) ∧
      ESO.Definable (L := FirstOrder.Language.empty)
        ({M : Bundled.{0} FirstOrder.Language.empty.Structure | Nat.card M ∈ S}) := by
  constructor
  · intro h
    have hpos : ∀ n ∈ S, 0 < n := fun _ hn => pos_of_mem_isFOSpectrum h hn
    obtain ⟨Φ, hS⟩ := isFOSpectrum_iff_exists_eso.1 h
    refine ⟨hpos, Φ ⊓ .ofSentence (Sentence.cardGe FirstOrder.Language.empty 1), ?_⟩
    intro M hfin
    rw [ESO.Sentence.realize_inf, ESO.Sentence.realize_ofSentence, realize_cardGe_iff_le_card]
    let _ : FirstOrder.Language.empty.Structure (Fin (Nat.card M)) := default
    let e : @FirstOrder.Language.Equiv FirstOrder.Language.empty M (Fin (Nat.card M))
        M.str default :=
      { toEquiv := Finite.equivFin M
        map_fun' := fun {_} f => isEmptyElim f
        map_rel' := fun {_} r => isEmptyElim r }
    change Nat.card M ∈ S ↔ _
    rw [hS]
    simp only [Set.mem_ofPred_eq]
    have hiff : Φ.Realize M ↔ Φ.Realize (Fin (Nat.card M)) :=
      @ESO.Sentence.realize_iff_of_equiv _ M M.str (Fin (Nat.card M)) default Φ e
    exact ⟨fun ⟨hp, hr⟩ => ⟨hiff.2 hr, hp⟩, fun ⟨hr, hp⟩ => ⟨hp, hiff.1 hr⟩⟩
  · rintro ⟨hpos, Φ, hΦ⟩
    refine isFOSpectrum_iff_exists_eso.2 ⟨Φ, ?_⟩
    ext n
    simp only [Set.mem_ofPred_eq]
    let M : Bundled.{0} FirstOrder.Language.empty.Structure := ⟨Fin n, default⟩
    have hM : n ∈ S ↔
        letI : FirstOrder.Language.empty.Structure (Fin n) := default
        Φ.Realize (Fin n) := by
      have h := hΦ M
      simpa only [M, Set.mem_ofPred_eq, Nat.card_eq_fintype_card, Fintype.card_fin] using h
    exact ⟨fun hn => ⟨hpos n hn, hM.1 hn⟩, fun ⟨_, hr⟩ => hM.2 hr⟩

/-- First-order relational spectra are exactly the `Σ_1^1` spectra over `Language.empty`. -/
theorem isFOSpectrum_iff_isSigmaOneSpectrum_one {S : Set ℕ} :
    IsFOSpectrum S ↔ IsSigmaOneSpectrum 1 S := by
  rw [isFOSpectrum_iff_exists_eso]
  constructor
  · rintro ⟨Φ, hS⟩
    refine ⟨SO.PrefixSentence.ofESO Φ, ?_⟩
    rw [hS]
    ext n
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    simp only [Set.mem_ofPred_eq, SO.PrefixSentence.realize_ofESO]
  · rintro ⟨Φ, hS⟩
    cases Φ with
    | cons hfin arity ψ =>
      cases ψ with
      | nil φ =>
        have := hfin
        exact ⟨⟨_, arity, φ⟩, hS⟩

/-- Quantifier duality for generalized spectra: `S` is a `Π_k^1` spectrum iff `S ⊆ ℕ+` and its
complement `{n | 0 < n} \ S` is a `Σ_k^1` spectrum. -/
theorem isPiOneSpectrum_iff_compl_isSigmaOneSpectrum {k : ℕ} {S : Set ℕ} :
    IsPiOneSpectrum k S ↔ (∀ n ∈ S, 0 < n) ∧ IsSigmaOneSpectrum k ({n | 0 < n} \ S) := by
  constructor
  · rintro ⟨Φ, rfl⟩
    refine ⟨fun _ h => h.1, Φ.neg, ?_⟩
    ext n
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, SO.PrefixSentence.realize_neg]
    tauto
  · rintro ⟨hpos, Φ, hS⟩
    refine ⟨Φ.neg, ?_⟩
    ext n
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    have hn : (0 < n ∧ n ∉ S) ↔ 0 < n ∧ Φ.Realize (Fin n) := by
      have := Set.ext_iff.1 hS n
      simpa only [Set.mem_sdiff, Set.mem_ofPred_eq] using this
    simp only [Set.mem_ofPred_eq, SO.PrefixSentence.realize_neg]
    by_cases h0 : 0 < n
    · tauto
    · exact ⟨fun h => absurd (hpos n h) h0, fun h => absurd h.1 h0⟩

/-! ### Closure properties and basic witnesses -/

/-- The empty set `∅` is a spectrum of arity `0` and quantifier rank `0`. -/
theorem empty_isBoundedSpectrum : IsBoundedSpectrum 0 0 ∅ := by
  refine ⟨FirstOrder.Language.empty, inferInstance, ⟨Vocabulary.empty⟩,
    fun _ _ => inferInstance, ⊥, by simp, ?_⟩
  ext n
  simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bot]

/-- The set `{n | 0 < n}` of all positive naturals is a spectrum of arity `0` and rank `0`. -/
theorem pos_isBoundedSpectrum : IsBoundedSpectrum 0 0 {n | 0 < n} := by
  refine ⟨FirstOrder.Language.empty, inferInstance, ⟨Vocabulary.empty⟩,
    fun _ _ => inferInstance, ⊤, by simp, ?_⟩
  ext n
  simp [Sentence.Realize, Formula.Realize, BoundedFormula.realize_top]

/-- Bounded spectra are closed under union, taking the max of both bounds. -/
theorem IsBoundedSpectrum.union {d₁ d₂ q₁ q₂ : ℕ} {S₁ S₂ : Set ℕ}
    (h₁ : IsBoundedSpectrum d₁ q₁ S₁) (h₂ : IsBoundedSpectrum d₂ q₂ S₂) :
    IsBoundedSpectrum (max d₁ d₂) (max q₁ q₂) (S₁ ∪ S₂) := by
  obtain ⟨Φ₁, hd₁, hq₁, rfl⟩ := isBoundedSpectrum_iff_isESOBoundedSpectrum.1 h₁
  obtain ⟨Φ₂, hd₂, hq₂, rfl⟩ := isBoundedSpectrum_iff_isESOBoundedSpectrum.1 h₂
  refine isBoundedSpectrum_iff_isESOBoundedSpectrum.2 ⟨Φ₁ ⊔ Φ₂, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact (hd₁ i).trans (le_max_left _ _)
    · exact (hd₂ i).trans (le_max_right _ _)
  · change quantifierRank ((LHom.sumMap _ _).onSentence Φ₁.matrix ⊔
      (LHom.sumMap _ _).onSentence Φ₂.matrix) ≤ max q₁ q₂
    simp only [quantifierRank_sup, quantifierRank_onSentence]
    exact max_le_max hq₁ hq₂
  · ext n
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    simp only [Set.mem_union, Set.mem_ofPred_eq, ESO.Sentence.realize_sup]
    tauto

/-- Bounded spectra are closed under intersection, taking the max of both bounds. -/
theorem IsBoundedSpectrum.inter {d₁ d₂ q₁ q₂ : ℕ} {S₁ S₂ : Set ℕ}
    (h₁ : IsBoundedSpectrum d₁ q₁ S₁) (h₂ : IsBoundedSpectrum d₂ q₂ S₂) :
    IsBoundedSpectrum (max d₁ d₂) (max q₁ q₂) (S₁ ∩ S₂) := by
  obtain ⟨Φ₁, hd₁, hq₁, rfl⟩ := isBoundedSpectrum_iff_isESOBoundedSpectrum.1 h₁
  obtain ⟨Φ₂, hd₂, hq₂, rfl⟩ := isBoundedSpectrum_iff_isESOBoundedSpectrum.1 h₂
  refine isBoundedSpectrum_iff_isESOBoundedSpectrum.2 ⟨Φ₁ ⊓ Φ₂, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact (hd₁ i).trans (le_max_left _ _)
    · exact (hd₂ i).trans (le_max_right _ _)
  · change quantifierRank ((LHom.sumMap _ _).onSentence Φ₁.matrix ⊓
      (LHom.sumMap _ _).onSentence Φ₂.matrix) ≤ max q₁ q₂
    simp only [quantifierRank_inf, quantifierRank_onSentence]
    exact max_le_max hq₁ hq₂
  · ext n
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ESO.Sentence.realize_inf]
    tauto

/-- First-order relational spectra are closed under union. -/
theorem IsFOSpectrum.union {S₁ S₂ : Set ℕ} (h₁ : IsFOSpectrum S₁) (h₂ : IsFOSpectrum S₂) :
    IsFOSpectrum (S₁ ∪ S₂) :=
  let ⟨_, _, hb₁⟩ := h₁.exists_isBoundedSpectrum
  let ⟨_, _, hb₂⟩ := h₂.exists_isBoundedSpectrum
  (hb₁.union hb₂).isFOSpectrum

/-- First-order relational spectra are closed under intersection. -/
theorem IsFOSpectrum.inter {S₁ S₂ : Set ℕ} (h₁ : IsFOSpectrum S₁) (h₂ : IsFOSpectrum S₂) :
    IsFOSpectrum (S₁ ∩ S₂) :=
  let ⟨_, _, hb₁⟩ := h₁.exists_isBoundedSpectrum
  let ⟨_, _, hb₂⟩ := h₂.exists_isBoundedSpectrum
  (hb₁.inter hb₂).isFOSpectrum

/-- Every singleton `{m}` with `0 < m` is an arity-`0` first-order spectrum (pure equality). -/
theorem singleton_isBoundedAritySpectrum_zero {m : ℕ} (hm : 0 < m) :
    IsBoundedAritySpectrum 0 {m} := by
  refine ⟨FirstOrder.Language.empty, inferInstance, ⟨Vocabulary.empty⟩,
    fun _ _ => inferInstance, cardEqSentence FirstOrder.Language.empty m, ?_⟩
  ext n
  simp only [mem_spectrum, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, s, hs⟩
    let _ := s
    rw [realize_cardEqSentence, Nat.card_eq_fintype_card, Fintype.card_fin] at hs
    exact hs
  · rintro rfl
    refine ⟨hm, default, ?_⟩
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    rw [realize_cardEqSentence, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The complement `{n | 0 < n} \ {m}` of any singleton is an arity-`0` first-order spectrum. -/
theorem compl_singleton_isBoundedAritySpectrum_zero (m : ℕ) :
    IsBoundedAritySpectrum 0 ({n | 0 < n} \ {m}) := by
  refine ⟨FirstOrder.Language.empty, inferInstance, ⟨Vocabulary.empty⟩,
    fun _ _ => inferInstance, ∼(cardEqSentence FirstOrder.Language.empty m), ?_⟩
  ext n
  simp only [mem_spectrum, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, s, hs⟩
    let _ := s
    rw [Sentence.realize_not, realize_cardEqSentence, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hs
    exact ⟨hpos, hs⟩
  · rintro ⟨hpos, hne⟩
    refine ⟨hpos, default, ?_⟩
    let _ : FirstOrder.Language.empty.Structure (Fin n) := default
    rw [Sentence.realize_not, realize_cardEqSentence, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hne

/-- Every finite set of positive naturals is an arity-`0` first-order spectrum. -/
theorem isBoundedAritySpectrum_zero_of_finite {S : Set ℕ} (hfin : S.Finite)
    (hpos : ∀ n ∈ S, 0 < n) : IsBoundedAritySpectrum 0 S := by
  have haux : ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n) → IsBoundedAritySpectrum 0 (T : Set ℕ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.coe_empty] using empty_isBoundedSpectrum.isBoundedAritySpectrum
    | @insert m T _ ih =>
      intro hpos'
      obtain ⟨_, hb₁⟩ := isBoundedAritySpectrum_iff_exists_isBoundedSpectrum.1
        (singleton_isBoundedAritySpectrum_zero (hpos' m (Finset.mem_insert_self m T)))
      obtain ⟨_, hb₂⟩ := isBoundedAritySpectrum_iff_exists_isBoundedSpectrum.1
        (ih fun n hn => hpos' n (Finset.mem_insert_of_mem hn))
      simpa only [Finset.coe_insert, Set.insert_eq, max_self] using
        (hb₁.union hb₂).isBoundedAritySpectrum
  have heq : (hfin.toFinset : Set ℕ) = S := Set.Finite.coe_toFinset hfin
  rw [← heq]
  exact haux hfin.toFinset fun n hn => hpos n (hfin.mem_toFinset.1 hn)

/-- Every cofinite subset of `{n | 0 < n}` is an arity-`0` first-order spectrum. -/
theorem isBoundedAritySpectrum_zero_of_cofinite {S : Set ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hcofin : ({n | 0 < n} \ S).Finite) : IsBoundedAritySpectrum 0 S := by
  have hdiff : ∀ T : Finset ℕ, IsBoundedAritySpectrum 0 ({n | 0 < n} \ (T : Set ℕ)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simpa only [Finset.coe_empty, Set.sdiff_empty] using
        pos_isBoundedSpectrum.isBoundedAritySpectrum
    | @insert m T _ ih =>
      obtain ⟨_, hb₁⟩ := isBoundedAritySpectrum_iff_exists_isBoundedSpectrum.1
        (compl_singleton_isBoundedAritySpectrum_zero m)
      obtain ⟨_, hb₂⟩ := isBoundedAritySpectrum_iff_exists_isBoundedSpectrum.1 ih
      have heq : ({n | 0 < n} \ {m}) ∩ ({n | 0 < n} \ (T : Set ℕ)) =
          {n | 0 < n} \ ((insert m T : Finset ℕ) : Set ℕ) := by
        ext n
        simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_insert_iff]
        tauto
      rw [← heq]
      simpa only [max_self] using (hb₁.inter hb₂).isBoundedAritySpectrum
  have hEq : {n | 0 < n} \ (hcofin.toFinset : Set ℕ) = S := by
    rw [Set.Finite.coe_toFinset]
    ext n
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, h⟩ => by by_contra hn; exact h ⟨hp, hn⟩,
      fun hn => ⟨hpos n hn, fun ⟨_, h⟩ => h hn⟩⟩
  rw [← hEq]
  exact hdiff hcofin.toFinset

/-! ### Binary witness: `evenPos` via a fixed-point-free involution -/

private abbrev singleBinaryLang : Language.{0, 0} :=
  ESO.varLanguage (fun _ : Unit => 2)

private noncomputable def singleBinarySym : singleBinaryLang.Relations 2 := ⟨(), rfl⟩

/-- First-order sentence expressing that `singleBinarySym` is the graph of a fixed-point-free
involution: irreflexive, symmetric, total, and functional (quantifier rank `3`). -/
private noncomputable def fpfInvolutionSentence : singleBinaryLang.Sentence :=
  (∀' ∼(Relations.boundedFormula₂ singleBinarySym &0 &0)) ⊓
  (∀' ∀' (Relations.boundedFormula₂ singleBinarySym &0 &1 ⟹
    Relations.boundedFormula₂ singleBinarySym &1 &0)) ⊓
  (∀' ∃' Relations.boundedFormula₂ singleBinarySym &0 &1) ⊓
  (∀' ∀' ∀' (Relations.boundedFormula₂ singleBinarySym &0 &1 ⟹
    Relations.boundedFormula₂ singleBinarySym &0 &2 ⟹ (&1 =' &2)))

private theorem even_of_fpf_involution {n : ℕ} (f : Fin n → Fin n)
    (hinv : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) : Even n := by
  classical
  let lo : Finset (Fin n) := Finset.univ.filter fun x => x < f x
  let hi : Finset (Fin n) := Finset.univ.filter fun x => f x < x
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact lt_asymm h1 h2
  have hunion : lo ∪ hi = Finset.univ := by
    ext x
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hne x).symm
  have hcard_eq : lo.card = hi.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and, hinv x] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      have := congrArg f h
      rwa [hinv, hinv] at this
    · intro y hy
      refine ⟨f y, ?_, hinv y⟩
      simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and, hinv y] at hy ⊢
      exact hy
  have htot : n = lo.card + lo.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (lo ∪ hi).card := by rw [hunion]
      _ = lo.card + hi.card := Finset.card_union_of_disjoint hdisj
      _ = lo.card + lo.card := by rw [hcard_eq]
  exact ⟨lo.card, htot⟩

private theorem realize_rel₂_fin {n k : ℕ} [singleBinaryLang.Structure (Fin n)]
    (t₁ t₂ : singleBinaryLang.Term (Empty ⊕ Fin k)) (xs : Fin k → Fin n) :
    (Relations.boundedFormula₂ singleBinarySym t₁ t₂).Realize default xs ↔
      RelMap singleBinarySym
        ![t₁.realize (Sum.elim default xs), t₂.realize (Sum.elim default xs)] := by
  simp only [Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize]
  refine iff_of_eq (congrArg (RelMap singleBinarySym) (funext fun i => ?_))
  fin_cases i <;> rfl

private theorem spectrum_fpfInvolutionSentence : spectrum fpfInvolutionSentence = evenPos := by
  ext n
  simp only [mem_spectrum, evenPos, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s, hs⟩
    let _ := s
    simp only [fpfInvolutionSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_rel₂_fin, Term.realize_var, Sum.elim_inr, Function.comp_apply] at hs
    rcases hs with ⟨⟨⟨hirr, hsym⟩, htot⟩, huniq⟩
    choose f hf using htot
    refine even_of_fpf_involution f (fun x => ?_) (fun x hfx => ?_)
    · exact huniq (f x) (f (f x)) x (hf (f x)) (hsym x (f x) (hf x))
    · have hfx' := hf x
      rw [hfx] at hfx'
      exact hirr x hfx'
  · rintro ⟨k, rfl⟩
    let R : ∀ _ : Unit, Set (Fin 2 → Fin (k + k)) := fun _ =>
      {t | ((t 0 : ℕ) % 2 = 0 ∧ (t 1 : ℕ) = (t 0 : ℕ) + 1) ∨
           ((t 0 : ℕ) % 2 = 1 ∧ (t 1 : ℕ) + 1 = (t 0 : ℕ))}
    refine ⟨ESO.varLanguage.structure R, ?_⟩
    let _ : singleBinaryLang.Structure (Fin (k + k)) := ESO.varLanguage.structure R
    simp only [fpfInvolutionSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_rel₂_fin, Term.realize_var, Sum.elim_inr, Function.comp_apply]
    refine ⟨⟨⟨fun x h => ?_, fun x y h => ?_⟩, fun x => ?_⟩, fun x y z hxy hxz => ?_⟩
    · change ((x : ℕ) % 2 = 0 ∧ (x : ℕ) = (x : ℕ) + 1) ∨
        ((x : ℕ) % 2 = 1 ∧ (x : ℕ) + 1 = (x : ℕ)) at h
      omega
    · change ((x : ℕ) % 2 = 0 ∧ (y : ℕ) = (x : ℕ) + 1) ∨
        ((x : ℕ) % 2 = 1 ∧ (y : ℕ) + 1 = (x : ℕ)) at h
      change ((y : ℕ) % 2 = 0 ∧ (x : ℕ) = (y : ℕ) + 1) ∨
        ((y : ℕ) % 2 = 1 ∧ (x : ℕ) + 1 = (y : ℕ))
      omega
    · have hxlt : (x : ℕ) < k + k := x.isLt
      by_cases hx : (x : ℕ) % 2 = 0
      · refine ⟨⟨(x : ℕ) + 1, by omega⟩, ?_⟩
        change ((x : ℕ) % 2 = 0 ∧ (x : ℕ) + 1 = (x : ℕ) + 1) ∨
          ((x : ℕ) % 2 = 1 ∧ (x : ℕ) + 1 + 1 = (x : ℕ))
        exact Or.inl ⟨hx, rfl⟩
      · refine ⟨⟨(x : ℕ) - 1, by omega⟩, ?_⟩
        change ((x : ℕ) % 2 = 0 ∧ (x : ℕ) - 1 = (x : ℕ) + 1) ∨
          ((x : ℕ) % 2 = 1 ∧ (x : ℕ) - 1 + 1 = (x : ℕ))
        exact Or.inr ⟨by omega, by omega⟩
    · change ((x : ℕ) % 2 = 0 ∧ (y : ℕ) = (x : ℕ) + 1) ∨
        ((x : ℕ) % 2 = 1 ∧ (y : ℕ) + 1 = (x : ℕ)) at hxy
      change ((x : ℕ) % 2 = 0 ∧ (z : ℕ) = (x : ℕ) + 1) ∨
        ((x : ℕ) % 2 = 1 ∧ (z : ℕ) + 1 = (x : ℕ)) at hxz
      change y = z
      exact Fin.ext (by omega)

/-- **Positive even integers form a first-order spectrum** of arity `2` and quantifier rank `3`. -/
theorem evenPos_isBoundedSpectrum : IsBoundedSpectrum 2 3 evenPos := by
  let e : Fin 1 ≃ Unit :=
    ⟨fun _ => (), fun _ => 0, fun i => Subsingleton.elim _ _, fun _ => rfl⟩
  refine ⟨singleBinaryLang, inferInstance, ⟨varLanguageVocab e⟩,
    fun n hn => ⟨fun ⟨_, hi⟩ => by dsimp only at hi; omega⟩,
    fpfInvolutionSentence, ?_, spectrum_fpfInvolutionSentence⟩
  simp [fpfInvolutionSentence]

/-! ### Monadic spectrum collapse (`Spec_0(FO) = Spec_1(FO) ⊊ Spec_2(FO)`) -/

private theorem spectrum_monadic_succ {L : Language.{0, 0}} [L.IsRelational]
    [Finite (L.Relations 1)] (hmon : ∀ l, 2 ≤ l → IsEmpty (L.Relations l))
    {φ : L.Sentence} {n : ℕ} (hn : n ∈ spectrum φ)
    (hbig : quantifierRank φ * 2 ^ Nat.card (L.Relations 1) ≤ n) :
    n + 1 ∈ spectrum φ := by
  classical
  obtain ⟨_, s, hs⟩ := hn
  let _ := Fintype.ofFinite (L.Relations 1)
  set q := quantifierRank φ
  -- By pigeonhole, some monadic color occurs at least `q` times in `(Fin n, s)`.
  have hex : ∃ C₀ : Set (L.Relations 1),
      (q : ℕ∞) ≤ {x : Fin n | @Monadic.color L (Fin n) s x = C₀}.encard := by
    by_cases hq : q = 0
    · exact ⟨∅, by simp [hq]⟩
    · by_contra hall
      push Not at hall
      have hcard_lt : ∀ C : Set (L.Relations 1),
          (Finset.univ.filter fun x : Fin n => @Monadic.color L (Fin n) s x = C).card ≤ q - 1 := by
        intro C
        have hlt := hall C
        have heq : {x : Fin n | @Monadic.color L (Fin n) s x = C}.encard =
            ((Finset.univ.filter fun x : Fin n => @Monadic.color L (Fin n) s x = C).card : ℕ∞) := by
          rw [← Set.encard_coe_eq_coe_finsetCard]
          congr 1
          ext x
          simp
        rw [heq, Nat.cast_lt] at hlt
        omega
      have hsum : n ≤ (q - 1) * 2 ^ Nat.card (L.Relations 1) := by
        calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
          _ = ∑ C : Set (L.Relations 1),
              (Finset.univ.filter fun x : Fin n => @Monadic.color L (Fin n) s x = C).card :=
            Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
          _ ≤ ∑ _C : Set (L.Relations 1), (q - 1) := Finset.sum_le_sum fun C _ => hcard_lt C
          _ = Fintype.card (Set (L.Relations 1)) * (q - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = (q - 1) * 2 ^ Nat.card (L.Relations 1) := by
            rw [Fintype.card_set, Nat.card_eq_fintype_card, mul_comm]
      have hpos2 : 0 < 2 ^ Nat.card (L.Relations 1) := Nat.two_pow_pos _
      have hstrict : (q - 1) * 2 ^ Nat.card (L.Relations 1) < q * 2 ^ Nat.card (L.Relations 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos2
      omega
  obtain ⟨C₀, hC₀⟩ := hex
  let s' : L.Structure (Fin (n + 1)) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {l} R x => match l, R with
        | 0, R => s.RelMap R default
        | 1, R => Fin.lastCases (R ∈ C₀) (fun i => s.RelMap R ![i]) (x 0)
        | l + 2, R => (hmon (l + 2) (by omega)).elim R }
  have hcol_cast (i : Fin n) :
      @Monadic.color L (Fin (n + 1)) s' (Fin.castSucc i) = @Monadic.color L (Fin n) s i := by
    ext R
    rw [Monadic.mem_color, Monadic.mem_color]
    exact iff_of_eq (Fin.lastCases_castSucc i)
  have hcol_last : @Monadic.color L (Fin (n + 1)) s' (Fin.last n) = C₀ := by
    ext R
    rw [Monadic.mem_color]
    exact iff_of_eq Fin.lastCases_last
  refine ⟨Nat.succ_pos n, s', ?_⟩
  refine (@Monadic.realize_iff_of_encard L (Fin n) (Fin (n + 1)) s s' _ hmon
    (fun _ => Iff.rfl) q (fun C => ?_) φ le_rfl).1 hs
  by_cases hC : C = C₀
  · subst hC
    refine Or.inr ⟨hC₀, hC₀.trans ?_⟩
    rw [← (Fin.castSucc_injective n).encard_image]
    refine Set.encard_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (hcol_cast i).trans hi
  · refine Or.inl ?_
    rw [← (Fin.castSucc_injective n).encard_image]
    congr 1
    ext y
    induction y using Fin.lastCases with
    | last =>
      simp only [Set.mem_image, Set.mem_ofPred_eq, hcol_last]
      exact ⟨fun ⟨i, _, hi⟩ => absurd hi (Fin.castSucc_ne_last i), fun h => absurd h.symm hC⟩
    | cast i =>
      simp only [Set.mem_image, Set.mem_ofPred_eq, hcol_cast]
      exact ⟨fun ⟨j, hj, hij⟩ => Fin.castSucc_injective n hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- **Upward closure of monadic spectra** [Lowenheim1915]: for any monadic relational sentence `φ`
with finitely many unary symbols, once `n ≥ quantifierRank φ * 2 ^ |L.Relations 1|` lies in
`spectrum φ`, every `m ≥ n` also lies in `spectrum φ`. -/
theorem spectrum_monadic_upward_closed {L : Language.{0, 0}} [L.IsRelational]
    [Finite (L.Relations 1)] (hmon : ∀ l, 2 ≤ l → IsEmpty (L.Relations l))
    {φ : L.Sentence} {n m : ℕ} (hn : n ∈ spectrum φ)
    (hbig : quantifierRank φ * 2 ^ Nat.card (L.Relations 1) ≤ n) (hnm : n ≤ m) :
    m ∈ spectrum φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact spectrum_monadic_succ hmon ih (hbig.trans (Nat.le_add_right n k))

/-- **Löwenheim monadic spectrum collapse** [Lowenheim1915]: a set `S : Set ℕ` is a monadic
relational first-order spectrum (`arity ≤ 1`, arbitrary quantifier rank) if and only if
`S ⊆ {n | 0 < n}` and `S` is either finite or cofinite in `{n | 0 < n}`. -/
theorem isBoundedAritySpectrum_one_iff_finite_or_cofinite {S : Set ℕ} :
    IsBoundedAritySpectrum 1 S ↔
      (∀ n ∈ S, 0 < n) ∧ (S.Finite ∨ ({n | 0 < n} \ S).Finite) := by
  constructor
  · intro h
    refine ⟨fun _ hn => pos_of_mem_isFOSpectrum h.isFOSpectrum hn, ?_⟩
    obtain ⟨L, hrel, ⟨v⟩, har, φ, rfl⟩ := h
    have hfin1 : Finite (L.Relations 1) :=
      Finite.of_injective (fun r : L.Relations 1 => v.symbol.symm ⟨1, r⟩) fun r₁ r₂ heq => by
        have := congrArg v.symbol heq
        simp only [v.symbol.apply_symm_apply, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        exact this
    have hmon : ∀ l, 2 ≤ l → IsEmpty (L.Relations l) := fun l hl => har l (by omega)
    set M := quantifierRank φ * 2 ^ Nat.card (L.Relations 1)
    by_cases hex : ∃ n ∈ spectrum φ, M ≤ n
    · obtain ⟨n₀, hn₀, hM⟩ := hex
      refine Or.inr ((Set.finite_lt_nat n₀).subset fun m hm => ?_)
      change m < n₀
      by_contra hge
      exact hm.2 (spectrum_monadic_upward_closed hmon hn₀ hM (Nat.le_of_not_lt hge))
    · push Not at hex
      exact Or.inl ((Set.finite_lt_nat M).subset fun n hn => hex n hn)
  · rintro ⟨hpos, hfin | hcofin⟩
    · exact (isBoundedAritySpectrum_zero_of_finite hfin hpos).mono (by omega)
    · exact (isBoundedAritySpectrum_zero_of_cofinite hpos hcofin).mono (by omega)

/-- **`Spec_0(FO) = Spec_1(FO)`**: unary relation symbols add no spectrum expressive power beyond
pure equality (both capture precisely the finite and cofinite subsets of `ℕ+`). -/
theorem isBoundedAritySpectrum_zero_eq_one :
    {S | IsBoundedAritySpectrum 0 S} = {S | IsBoundedAritySpectrum 1 S} := by
  ext S
  refine ⟨fun h => h.mono (by omega), fun h => ?_⟩
  obtain ⟨hpos, hfin | hcofin⟩ := isBoundedAritySpectrum_one_iff_finite_or_cofinite.1 h
  · exact isBoundedAritySpectrum_zero_of_finite hfin hpos
  · exact isBoundedAritySpectrum_zero_of_cofinite hpos hcofin

/-- `evenPos` is not a monadic relational first-order spectrum (for any quantifier rank). -/
theorem evenPos_not_isBoundedAritySpectrum_one : ¬ IsBoundedAritySpectrum 1 evenPos := by
  intro h
  obtain ⟨_, hfin | hcofin⟩ := isBoundedAritySpectrum_one_iff_finite_or_cofinite.1 h
  · obtain ⟨M, hM⟩ := hfin.bddAbove
    have hmem : 2 * (M + 1) ∈ evenPos := ⟨by omega, ⟨M + 1, by omega⟩⟩
    have hle : 2 * (M + 1) ≤ M := hM hmem
    omega
  · obtain ⟨M, hM⟩ := hcofin.bddAbove
    have hodd : ¬ Even (2 * M + 1) := by
      rintro ⟨k, hk⟩; omega
    have hmem : 2 * M + 1 ∈ {n | 0 < n} \ evenPos := ⟨Nat.succ_pos _, fun h => hodd h.2⟩
    have hle : 2 * M + 1 ≤ M := hM hmem
    omega

/-- **Unconditional separation `Spec_1(FO) ⊊ Spec_2(FO)`** (with unbounded quantifier rank):
monadic relational spectra are strictly contained in binary relational spectra, separated by
`evenPos`. -/
theorem boundedAritySpectrum_one_ssubset_two :
    {S | IsBoundedAritySpectrum 1 S} ⊂ {S | IsBoundedAritySpectrum 2 S} := by
  have hsub : {S | IsBoundedAritySpectrum 1 S} ⊆ {S | IsBoundedAritySpectrum 2 S} :=
    fun _ h => h.mono (by omega)
  exact (Set.ssubset_iff_of_subset hsub).2
    ⟨evenPos, evenPos_isBoundedSpectrum.isBoundedAritySpectrum,
      evenPos_not_isBoundedAritySpectrum_one⟩

end FO
end Cslib.Logic
