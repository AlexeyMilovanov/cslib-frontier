/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/OmegaRegularLanguage.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.DA.CoBuchi
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel
public import CslibFrontier.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Automata.DA.Buchi
import Cslib.Computability.Automata.NA.Pair
import Cslib.Computability.Languages.ExampleEventuallyZero
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.OmegaSequence.Temporal
import CslibFrontier.Computability.Automata.NA.Map
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Regular ω-languages: closure, deterministic hierarchy, quotients, and effective decisions

Extends `Cslib.ωLanguage.IsRegular` and `Cslib.Automata.NA.Buchi` to map and close core gaps of
Chapter 6 ("ω-Languages") of *Handbook of Formal Languages*, Vol. 3 [Staiger1997], alongside
[Buchi1962], [Landweber1969], [MiyanoHayashi1984], and [Thomas1990]:

1. **Effective Boolean closure and decidability for finite `NA.Buchi`:** computable `NA.Buchi.union`
   and `NA.Buchi.interBuchi` (via `NA.GenBuchi.toBuchi`), together with computable
   `NA.Buchi.kvComplement` and `NA.Buchi.decideNonempty`, give computable universality
   (`decideUniv`), inclusion (`decideSubset`), and equivalence (`decideEq`) decision procedures over
   finite alphabets `[Fintype Symbol]`, while union, intersection, complementation, and co-Büchi
   determinization require no alphabet finiteness or nonemptiness assumptions.
2. **Alphabet-general closure of `ωLanguage.IsRegular`:** letter-map preimage
   (`IsRegular.preimage`), left quotient (`IsRegular.leftQuot`), finite prefix language
   (`IsRegular.prefixes`), topological closure (`IsRegular.closure`), and topological interior
   (`IsRegular.interior`), complementing `IsRegular.map` from `NA.OmegaHierarchy`, all
   universe-polymorphic over arbitrary alphabets `Symbol : Type*` (including empty and infinite
   types).
3. **ω-Power characterizations and lasso extensionality:** connects `ωSequence.cycle` to CSLib's
   `omegaPow` (`omegaPow_singleton_eq_cycle`), refines `IsRegular.eq_fin_iSup_hmul_omegaPow` to
   Büchi's idempotent normal form `U_i * V_i ≤ U_i`, `V_i * V_i ≤ V_i`
   (`IsRegular.eq_fin_iSup_hmul_omegaPow_idem`), gives an `[Inhabited Symbol]`-free factorization
   characterization valid over empty alphabets (`IsRegular.iff_fin_iSup_factorization`), and lifts
   bounded-lasso emptiness and lasso extensionality to `ωLanguage.IsRegular`.
4. **Landweber / Miyano–Hayashi deterministic hierarchy:** unrestricted `DA.Buchi` coincides with
   `G_δ` sets (`isGδ_iff_exists_da_buchi`); finite `DA.Buchi` coincides with ω-limits of regular
   languages (`exists_da_buchi_iff_exists_regular_omegaLim`); finite `NA.CoBuchi` coincides with
   finite `DA.CoBuchi` (`exists_na_coBuchi_iff_exists_da_coBuchi`) and complements of finite
   `DA.Buchi` (`exists_na_coBuchi_iff_compl_da_buchi`); open ω-regular languages lie in finite
   `DA.Buchi` (`IsRegular.isOpen_exists_da_buchi`), while closed ω-regular languages lie in both
   finite `DA.Buchi` and finite `DA.CoBuchi` (`IsRegular.isClosed_exists_da_buchi_and_da_coBuchi`);
   and an explicit ω-regular language separates
   `NA.Buchi` from `DA.Buchi ∪ NA.CoBuchi` (`exists_isRegular_not_da_buchi_not_na_coBuchi`).
5. **Left quotients (Myhill–Nerode failure for ω-languages):** every ω-regular language has
   finitely many left quotients (`IsRegular.finite_range_leftQuot`), whereas the shift-invariant
   ω-language of non-ultimately-periodic words over `Bool` has a single left quotient yet is not
   ω-regular (`exists_finite_range_leftQuot_not_isRegular`).

## Main definitions

* `Cslib.Automata.NA.Buchi.union`, `Cslib.Automata.NA.Buchi.interBuchi`: computable union and
  intersection of nondeterministic Büchi automata.
* `Cslib.Automata.NA.Buchi.decideUniv`, `Cslib.Automata.NA.Buchi.decideSubset`,
  `Cslib.Automata.NA.Buchi.decideEq`: computable universality, inclusion, and equivalence decision
  procedures for finite NBAs over finite alphabets.

## Main results

* `Cslib.Automata.NA.Buchi.decideUniv_eq_true_iff`,
  `Cslib.Automata.NA.Buchi.decideSubset_eq_true_iff`,
  `Cslib.Automata.NA.Buchi.decideEq_eq_true_iff`: exact soundness and completeness of the NBA
  decision procedures [Buchi1962, Staiger1997].
* `Cslib.ωLanguage.IsRegular.preimage`, `Cslib.ωLanguage.IsRegular.leftQuot`,
  `Cslib.ωLanguage.IsRegular.prefixes`, `Cslib.ωLanguage.IsRegular.closure`,
  `Cslib.ωLanguage.IsRegular.interior`: closure of ω-regular languages over arbitrary alphabets
  [Staiger1997].
* `Cslib.ωLanguage.IsRegular.iff_fin_iSup_factorization`,
  `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow_idem`: inhabited-free and idempotent
  ω-power characterizations [Buchi1962, Staiger1997].
* `Cslib.ωLanguage.isGδ_iff_exists_da_buchi`,
  `Cslib.ωLanguage.exists_da_buchi_iff_exists_regular_omegaLim`,
  `Cslib.ωLanguage.exists_na_coBuchi_iff_exists_da_coBuchi`,
  `Cslib.ωLanguage.exists_isRegular_not_da_buchi_not_na_coBuchi`: topological and deterministic
  Büchi/co-Büchi hierarchy [Landweber1969, MiyanoHayashi1984, Staiger1997].
* `Cslib.ωLanguage.IsRegular.finite_range_leftQuot`,
  `Cslib.ωLanguage.exists_finite_range_leftQuot_not_isRegular`: finiteness of left quotients is
  necessary but not sufficient for ω-regularity [Staiger1997].

## References

* [J. R. Büchi, *On a Decision Method in Restricted Second Order Arithmetic*][Buchi1962]
* [L. H. Landweber, *Decision Problems for ω-Automata*][Landweber1969]
* [S. Miyano and T. Hayashi, *Alternating Finite Automata on ω-Words*][MiyanoHayashi1984]
* [L. Staiger, *ω-Languages*][Staiger1997]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
-/

public section

open Filter Set Finset

/-! ### Part 1: Computable Boolean operations and decision procedures for `NA.Buchi` -/

namespace Cslib.Automata.NA.Buchi

open ωSequence ωLanguage ωAcceptor

section EffectiveClosure

variable {Q₁ Q₂ Symbol : Type*}

/-- Computable disjoint-union NBA accepting `language A ⊔ language B` over any alphabet. -/
@[expose] def union (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    NA.Buchi (Q₁ ⊕ Q₂) Symbol where
  Tr s a t := match s, t with
    | .inl s₁, .inl t₁ => A.Tr s₁ a t₁
    | .inr s₂, .inr t₂ => B.Tr s₂ a t₂
    | _, _ => False
  start := {s | match s with | .inl s₁ => s₁ ∈ A.start | .inr s₂ => s₂ ∈ B.start}
  accept := {s | match s with | .inl s₁ => s₁ ∈ A.accept | .inr s₂ => s₂ ∈ B.accept}

instance instDecidableMemStartUnion (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.union B).start) := fun s =>
  match s with
  | .inl s₁ => decidable_of_iff (s₁ ∈ A.start) (by simp only [union, Set.mem_ofPred_eq])
  | .inr s₂ => decidable_of_iff (s₂ ∈ B.start) (by simp only [union, Set.mem_ofPred_eq])

instance instDecidableMemAcceptUnion (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] :
    DecidablePred (· ∈ (A.union B).accept) := fun s =>
  match s with
  | .inl s₁ => decidable_of_iff (s₁ ∈ A.accept) (by simp only [union, Set.mem_ofPred_eq])
  | .inr s₂ => decidable_of_iff (s₂ ∈ B.accept) (by simp only [union, Set.mem_ofPred_eq])

instance instDecidableTrUnion (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] [∀ s a t, Decidable (B.Tr s a t)]
    (s : Q₁ ⊕ Q₂) (a : Symbol) (t : Q₁ ⊕ Q₂) : Decidable ((A.union B).Tr s a t) :=
  match s, t with
  | .inl s₁, .inl t₁ => inferInstanceAs (Decidable (A.Tr s₁ a t₁))
  | .inr s₂, .inr t₂ => inferInstanceAs (Decidable (B.Tr s₂ a t₂))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id

private theorem union_proj_mem {Q₁ Q₂ Q Symbol : Type*}
    {A : NA.Buchi Q₁ Symbol} {B : NA.Buchi Q₂ Symbol} (C : NA.Buchi Q Symbol)
    (emb : Q → Q₁ ⊕ Q₂) {w : ωSequence Symbol} {ss : ωSequence (Q₁ ⊕ Q₂)}
    (h0 : ss 0 ∈ (A.union B).start) (htr : (A.union B).OmegaExecution ss w)
    (hinf : ∃ᶠ k in atTop, ss k ∈ (A.union B).accept)
    (hS : ∀ q, emb q ∈ (A.union B).start → q ∈ C.start)
    (hT : ∀ q a q', (A.union B).Tr (emb q) a (emb q') → C.Tr q a q')
    (hA : ∀ q, emb q ∈ (A.union B).accept → q ∈ C.accept)
    (hall : ∀ k, ∃ q, ss k = emb q) : w ∈ language C := by
  choose r hr using hall
  exact ⟨⟨r⟩, ⟨hS _ (hr 0 ▸ h0), fun k => hT _ _ _ (hr k ▸ hr (k + 1) ▸ htr k)⟩,
    hinf.mono fun k hk => hA _ (hr k ▸ hk)⟩

/-- `A.union B` accepts `language A ⊔ language B`. -/
@[simp]
theorem union_language_eq (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    language (A.union B) = language A ⊔ language B := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
    cases hs0 : ss 0 with
    | inl q₀ =>
      refine Or.inl (union_proj_mem A Sum.inl h0 htr hinf
        (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h) fun k => ?_)
      induction k with
      | zero => exact ⟨q₀, hs0⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        rcases hk1 : ss (k + 1) with q' | _
        · exact ⟨q', rfl⟩
        · have hs := htr k
          rw [hq, hk1] at hs
          exact False.elim hs
    | inr q₀ =>
      refine Or.inr (union_proj_mem B Sum.inr h0 htr hinf
        (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h) fun k => ?_)
      induction k with
      | zero => exact ⟨q₀, hs0⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        rcases hk1 : ss (k + 1) with _ | q'
        · have hs := htr k
          rw [hq, hk1] at hs
          exact False.elim hs
        · exact ⟨q', rfl⟩
  · rintro (⟨r, ⟨h0, htr⟩, hinf⟩ | ⟨r, ⟨h0, htr⟩, hinf⟩)
    · exact ⟨r.map Sum.inl, ⟨h0, htr⟩, hinf⟩
    · exact ⟨r.map Sum.inr, ⟨h0, htr⟩, hinf⟩

/-- Computable intersection NBA of `A` and `B`, compiled via `GenBuchi.toBuchi` on
`(Q₁ × Q₂) × Fin 3`, over any alphabet. -/
@[expose] def interBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    NA.Buchi ((Q₁ × Q₂) × Fin 3) Symbol :=
  NA.GenBuchi.toBuchi
    { Tr := fun s a t => A.Tr s.1 a t.1 ∧ B.Tr s.2 a t.2
      start := {s | s.1 ∈ A.start ∧ s.2 ∈ B.start}
      accept := fun
        | ⟨0, _⟩ => {s | s.1 ∈ A.accept}
        | ⟨1, _⟩ => {s | s.2 ∈ B.accept} }

instance instDecidableMemStartInterBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.interBuchi B).start)
  | ((s₁, s₂), c) =>
    decidable_of_iff ((s₁ ∈ A.start ∧ s₂ ∈ B.start) ∧ c.val = 0)
      (by simp only [interBuchi, GenBuchi.toBuchi, Set.mem_ofPred_eq])

instance instDecidableMemAcceptInterBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    DecidablePred (· ∈ (A.interBuchi B).accept)
  | (_, c) =>
    decidable_of_iff (c.val = 2)
      (by simp only [interBuchi, GenBuchi.toBuchi, Set.mem_ofPred_eq])

instance instDecidableTrInterBuchi (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [∀ s a t, Decidable (A.Tr s a t)] [∀ s a t, Decidable (B.Tr s a t)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] :
    (s : (Q₁ × Q₂) × Fin 3) → (a : Symbol) → (t : (Q₁ × Q₂) × Fin 3) →
      Decidable ((A.interBuchi B).Tr s a t)
  | ((s₁, s₂), ⟨0, _⟩), a, ((t₁, t₂), c') => decidable_of_iff
      ((A.Tr s₁ a t₁ ∧ B.Tr s₂ a t₂) ∧
        ((s₁ ∈ A.accept ∧ c'.val = 1) ∨ (s₁ ∉ A.accept ∧ c'.val = 0)))
      (by simp only [interBuchi, GenBuchi.toBuchi, Nat.reduceLT, ↓reduceDIte, Set.mem_ofPred_eq])
  | ((s₁, s₂), ⟨1, _⟩), a, ((t₁, t₂), c') => decidable_of_iff
      ((A.Tr s₁ a t₁ ∧ B.Tr s₂ a t₂) ∧
        ((s₂ ∈ B.accept ∧ c'.val = 2) ∨ (s₂ ∉ B.accept ∧ c'.val = 1)))
      (by simp only [interBuchi, GenBuchi.toBuchi, Nat.reduceLT, ↓reduceDIte, Set.mem_ofPred_eq])
  | ((s₁, s₂), ⟨2, _⟩), a, ((t₁, t₂), c') => decidable_of_iff
      ((A.Tr s₁ a t₁ ∧ B.Tr s₂ a t₂) ∧ c'.val = 0)
      (by simp only [interBuchi, GenBuchi.toBuchi, lt_self_iff_false, ↓reduceDIte])

/-- `A.interBuchi B` accepts `language A ⊓ language B`. -/
@[simp]
theorem interBuchi_language_eq (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol) :
    language (A.interBuchi B) = language A ⊓ language B := by
  rw [interBuchi, GenBuchi.toBuchi_language_eq]
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_inf]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
    exact ⟨⟨ss.map Prod.fst, ⟨h0.1, fun k => (htr k).1⟩, hinf ⟨0, by decide⟩⟩,
      ⟨ss.map Prod.snd, ⟨h0.2, fun k => (htr k).2⟩, hinf ⟨1, by decide⟩⟩⟩
  · rintro ⟨⟨s₁, ⟨h0₁, htr₁⟩, hinf₁⟩, ⟨s₂, ⟨h0₂, htr₂⟩, hinf₂⟩⟩
    refine ⟨⟨fun k => (s₁ k, s₂ k)⟩, ⟨⟨h0₁, h0₂⟩, fun k => ⟨htr₁ k, htr₂ k⟩⟩, fun i => ?_⟩
    fin_cases i
    · exact hinf₁
    · exact hinf₂

end EffectiveClosure

section Decidability

variable {Q₁ Q₂ Symbol : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Symbol]

/-- Computable universality decision procedure for a finite NBA over a finite alphabet
[Buchi1962, Staiger1997]. -/
@[expose] def decideUniv (A : NA.Buchi Q₁ Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] : Bool :=
  !A.kvComplement.decideNonempty

/-- Exact soundness and completeness of `NA.Buchi.decideUniv` [Buchi1962, Staiger1997]. -/
theorem decideUniv_eq_true_iff (A : NA.Buchi Q₁ Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] :
    A.decideUniv = true ↔ language A = ⊤ := by
  rw [decideUniv, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideNonempty_eq_true_iff,
    kvComplement_language_eq]
  constructor
  · intro h
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_top, iff_true]
    by_contra hw
    exact h ⟨w, hw⟩
  · rintro h ⟨w, hw⟩
    exact hw (h ▸ ωLanguage.mem_top w)

/-- Computable language-inclusion decision procedure for finite NBAs over a finite alphabet
[Buchi1962, Staiger1997]. -/
@[expose] def decideSubset [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    Bool :=
  !(A.interBuchi B.kvComplement).decideNonempty

/-- Exact soundness and completeness of `NA.Buchi.decideSubset` [Buchi1962, Staiger1997]. -/
theorem decideSubset_eq_true_iff [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    A.decideSubset B = true ↔ language A ≤ language B := by
  rw [decideSubset, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideNonempty_eq_true_iff,
    interBuchi_language_eq, kvComplement_language_eq]
  constructor
  · intro h w hwA
    by_contra hwB
    exact h ⟨w, hwA, hwB⟩
  · rintro h ⟨w, hwA, hwB⟩
    exact hwB (h hwA)

/-- Computable language-equivalence decision procedure for finite NBAs over a finite alphabet
[Buchi1962, Staiger1997]. -/
@[expose] def decideEq [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    Bool :=
  A.decideSubset B && B.decideSubset A

/-- Exact soundness and completeness of `NA.Buchi.decideEq` [Buchi1962, Staiger1997]. -/
theorem decideEq_eq_true_iff [Fintype Q₂] [DecidableEq Q₂]
    (A : NA.Buchi Q₁ Symbol) (B : NA.Buchi Q₂ Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)]
    [DecidablePred (· ∈ B.start)] [DecidablePred (· ∈ B.accept)] [∀ s a t, Decidable (B.Tr s a t)] :
    A.decideEq B = true ↔ language A = language B := by
  rw [decideEq, Bool.and_eq_true, decideSubset_eq_true_iff, decideSubset_eq_true_iff,
    le_antisymm_iff]

end Decidability

end Cslib.Automata.NA.Buchi

/-! ### Part 2: Alphabet-general closure, ω-power normal forms, and lasso extensionality -/

namespace Cslib.ωLanguage

open ωSequence Automata ωAcceptor
open scoped Computability

variable {Symbol Symbol' : Type*}

/-- Closure of ω-regular languages under letter-map preimages over arbitrary alphabets
[Staiger1997]. -/
theorem IsRegular.preimage (f : Symbol' → Symbol) {p : ωLanguage Symbol} (h : p.IsRegular) :
    (p.preimage f).IsRegular := by
  obtain ⟨State, hfin, nba, rfl⟩ := h
  exact ⟨State, hfin, nba.preimage f, nba.preimage_language_eq f⟩

private theorem omegaExecution_split {State : Type*} {lts : LTS State Symbol}
    {r : ωSequence State} {u : List Symbol} {s : ωSequence Symbol}
    (hrexec : lts.OmegaExecution r (u ++ω s)) :
    lts.MTr (r 0) u (r u.length) ∧ lts.OmegaExecution (r.drop u.length) s := by
  refine ⟨?_, fun k => ?_⟩
  · have h := LTS.OmegaExecution.extract_mTr hrexec (Nat.zero_le u.length)
    rwa [extract_eq_take, take_append_of_le_length u.length u s le_rfl, List.take_length] at h
  · have hs := hrexec (u.length + k)
    rw [get_append_right] at hs
    simpa only [get_drop, Nat.add_assoc] using hs

private def shiftStart {State : Type*} (A : NA.Buchi State Symbol) (u : List Symbol) :
    NA.Buchi State Symbol where
  Tr := A.Tr
  start := {q | ∃ q₀ ∈ A.start, A.MTr q₀ u q}
  accept := A.accept

private theorem shiftStart_language_eq {State : Type*} (A : NA.Buchi State Symbol)
    (u : List Symbol) : language (shiftStart A u) = (language A).leftQuot u := by
  apply mem_ext
  intro s
  rw [mem_leftQuot]
  constructor
  · rintro ⟨ss, ⟨⟨q₀, hq₀, hmtr⟩, hexec⟩, hinf⟩
    obtain ⟨r, hrstep, hr0, _, hrend⟩ := LTS.OmegaExecution.append hmtr hexec rfl
    refine ⟨r, ⟨hr0 ▸ hq₀, hrstep⟩, (drop_frequently_iff_frequently u.length).mp ?_⟩
    rwa [hrend]
  · rintro ⟨r, ⟨hr0, hrexec⟩, hinf⟩
    obtain ⟨hmtr, hdrop⟩ := omegaExecution_split hrexec
    refine ⟨r.drop u.length, ⟨⟨r 0, hr0, by simpa only [get_drop, Nat.add_zero] using hmtr⟩,
      hdrop⟩, (drop_frequently_iff_frequently u.length).mpr hinf⟩

/-- Closure of ω-regular languages under left quotients by finite words [Staiger1997]. -/
theorem IsRegular.leftQuot (u : List Symbol) {p : ωLanguage Symbol} (h : p.IsRegular) :
    (p.leftQuot u).IsRegular := by
  obtain ⟨State, hfin, A, rfl⟩ := h
  exact ⟨State, hfin, shiftStart A u, shiftStart_language_eq A u⟩

/-- The finite-word prefix language `p.prefixes` of an ω-regular language is regular, over any
alphabet [Staiger1997]. -/
theorem IsRegular.prefixes {p : ωLanguage Symbol} (h : p.IsRegular) :
    p.prefixes.IsRegular := by
  obtain ⟨State, hfin, A, rfl⟩ := h
  rw [Language.IsRegular.iff_nfa]
  let live : Set State :=
    {q | (language ({A with start := {q}} : NA.Buchi State Symbol)).toSet.Nonempty}
  refine ⟨State, hfin, ⟨A.toNA, live⟩, ?_⟩
  ext u
  rw [mem_prefixes]
  change (∃ s ∈ A.start, ∃ t ∈ live, A.MTr s u t) ↔ ∃ s, u ++ω s ∈ language A
  constructor
  · rintro ⟨q₀, hq₀, q, ⟨s, ss, ⟨hss0, hssexec⟩, hssinf⟩, hmtr⟩
    obtain rfl : ss 0 = q := hss0
    obtain ⟨r, hrstep, hr0, _, hrend⟩ := LTS.OmegaExecution.append hmtr hssexec rfl
    exact ⟨s, r, ⟨hr0 ▸ hq₀, hrstep⟩,
      (drop_frequently_iff_frequently u.length).mp (hrend.symm ▸ hssinf)⟩
  · rintro ⟨s, r, ⟨hr0, hrexec⟩, hinf⟩
    obtain ⟨hmtr, hdrop⟩ := omegaExecution_split hrexec
    exact ⟨r 0, hr0, r u.length, ⟨s, r.drop u.length,
      ⟨by simp only [get_drop, Nat.add_zero]; rfl, hdrop⟩,
      (drop_frequently_iff_frequently u.length).mpr hinf⟩, hmtr⟩

/-- Closure of ω-regular languages under topological closure in the Cantor topology
[Staiger1997]. -/
theorem IsRegular.closure {p : ωLanguage Symbol} (h : p.IsRegular) :
    p.closure.IsRegular := by
  rw [closure_eq_prefixes_omegaLim]
  exact IsRegular.regular_omegaLim h.prefixes

/-- Closure of ω-regular languages under topological interior in the Cantor topology
[Staiger1997]. -/
theorem IsRegular.interior {p : ωLanguage Symbol} (h : p.IsRegular) :
    (⟨_root_.interior p.toSet⟩ : ωLanguage Symbol).IsRegular := by
  have heq : (⟨_root_.interior p.toSet⟩ : ωLanguage Symbol) = (pᶜ.closure)ᶜ := by
    ext : 1
    change _root_.interior p.toSet = (_root_.closure p.toSetᶜ)ᶜ
    rw [closure_compl, compl_compl]
  rw [heq]
  exact h.compl_kv.closure.compl_kv

/-- The ω-power of a singleton nonempty word `{v}` is the singleton `{ωSequence.cycle v hv}`. -/
theorem omegaPow_singleton_eq_cycle [Inhabited Symbol] {v : List Symbol} (hv : v ≠ []) :
    ({v} : Language Symbol)^ω = ⟨{ωSequence.cycle v hv}⟩ := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  apply mem_ext
  intro s
  rw [omegaPow_seq_prop]
  simp only [mem_def, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, hf0, hmem⟩
    have hfk : ∀ k, f k = k * v.length := fun k => by
      induction k with
      | zero => simp only [hf0, Nat.zero_mul]
      | succ k ih =>
        have heq : s.extract (f k) (f (k + 1)) = v := hmem k
        have hlen := congrArg List.length heq
        simp only [length_extract] at hlen
        have hlt := hf (Nat.lt_succ_self k)
        rw [ih] at hlen hlt
        rw [Nat.add_mul, Nat.one_mul]
        omega
    ext i
    rw [ωSequence.get_cycle]
    let q := i / v.length
    let r := i % v.length
    have hdiv : q * v.length + r = i := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i v.length
    have hr : r < v.length := Nat.mod_lt i hvpos
    have hget := congrArg (fun l => l[r]?) (hmem q)
    have hltq : r < f (q + 1) - f q := by
      rw [hfk q, hfk (q + 1), Nat.add_mul, Nat.one_mul]
      omega
    rw [List.getElem?_eq_getElem (by simp only [length_extract]; exact hltq),
      List.getElem?_eq_getElem hr, get_extract hltq, hfk q, hdiv] at hget
    exact Option.some.inj hget
  · rintro rfl
    refine ⟨fun k => k * v.length, fun a b hab => Nat.mul_lt_mul_of_pos_right hab hvpos,
      Nat.zero_mul _, fun k => ?_⟩
    apply List.ext_getElem
    · simp only [length_extract, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    · intro i hi1 hi2
      rw [get_extract (by simp only [length_extract] at hi1; exact hi1), ωSequence.get_cycle]
      have hmod : (k * v.length + i) % v.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
      simp only [hmod]

/-- **Idempotent ω-power normal form:** an ω-language over an inhabited alphabet is ω-regular iff
it is a finite union `⨆ i, l i * (m i)^ω` of regular languages satisfying `l i * m i ≤ l i` and
`m i * m i ≤ m i` [Buchi1962, Staiger1997]. -/
theorem IsRegular.eq_fin_iSup_hmul_omegaPow_idem [Inhabited Symbol] (p : ωLanguage Symbol) :
    p.IsRegular ↔ ∃ n : ℕ, ∃ l m : Fin n → Language Symbol,
      (∀ i, (l i).IsRegular ∧ (m i).IsRegular ∧ l i * m i ≤ l i ∧ m i * m i ≤ m i) ∧
      p = ⨆ i, (l i) * (m i)^ω := by
  constructor
  · rintro ⟨State, _, na, rfl⟩
    rw [NA.Buchi.language_eq_fin_iSup_hmul_omegaPow na]
    have eq := ((Finite.equivFin ↑na.start).prodCongr (Finite.equivFin ↑na.accept) |>.trans
      finProdFinEquiv).symm
    refine ⟨Nat.card ↑na.start * Nat.card ↑na.accept,
      fun i => na.pairLang (eq i).1 (eq i).2, fun i => na.pairLang (eq i).2 (eq i).2,
      fun i => ⟨LTS.pairLang_regular, LTS.pairLang_regular, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact LTS.pairLang_append hu hv
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact LTS.pairLang_append hu hv
    · apply mem_ext
      intro xs
      simp only [mem_iSup]
      refine ⟨?_, fun ⟨i, hi⟩ =>
        ⟨(eq i).1.val, (eq i).1.property, (eq i).2.val, (eq i).2.property, hi⟩⟩
      rintro ⟨s, hs, t, ht, hmem⟩
      refine ⟨eq.symm (⟨s, hs⟩, ⟨t, ht⟩), ?_⟩
      simpa only [Equiv.apply_symm_apply] using hmem
  · rintro ⟨n, l, m, hreg, rfl⟩
    exact (IsRegular.eq_fin_iSup_hmul_omegaPow _).mpr
      ⟨n, l, m, fun i => ⟨(hreg i).1, (hreg i).2.1⟩, rfl⟩

/-- **Alphabet-unrestricted ω-power characterization:** removes `[Inhabited Symbol]` from CSLib's
`IsRegular.eq_fin_iSup_hmul_omegaPow` using the `StrictMono` factorization predicate, valid over
empty alphabets as well as arbitrary inhabited types [Buchi1962, Staiger1997]. -/
theorem IsRegular.iff_fin_iSup_factorization (p : ωLanguage Symbol) :
    p.IsRegular ↔ ∃ n : ℕ, ∃ l m : Fin n → Language Symbol,
      (∀ i, (l i).IsRegular ∧ (m i).IsRegular) ∧
      ∀ s : ωSequence Symbol, s ∈ p ↔
        ∃ (i : Fin n) (k : ℕ), s.take k ∈ l i ∧
          ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧
            ∀ j, (s.drop k).extract (f j) (f (j + 1)) ∈ m i := by
  rcases isEmpty_or_nonempty Symbol with hE | hN
  · rw [eq_bot_ofIsEmpty p]
    refine ⟨fun _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0,
        fun s => (IsEmpty.false s).elim⟩,
      fun _ => IsRegular.bot⟩
  · have : Inhabited Symbol := Classical.inhabited_of_nonempty hN
    rw [IsRegular.eq_fin_iSup_hmul_omegaPow]
    refine exists_congr fun n => exists_congr fun l => exists_congr fun m =>
      and_congr Iff.rfl ?_
    constructor
    · rintro rfl s
      rw [mem_iSup]
      refine exists_congr fun i => ?_
      simp only [hmul_seq_prop, omegaPow_seq_prop, mem_def, Set.mem_ofPred_eq]
    · intro h
      apply mem_ext
      intro s
      rw [h s, mem_iSup]
      refine exists_congr fun i => ?_
      simp only [hmul_seq_prop, omegaPow_seq_prop, mem_def, Set.mem_ofPred_eq]

/-- Every nonempty ω-regular language contains an ultimately periodic lasso word `u ++ω v^ω`,
over any alphabet (without `[Inhabited Symbol]`) [Buchi1962, Staiger1997]. -/
theorem IsRegular.nonempty_iff_exists_lasso {p : ωLanguage Symbol} (h : p.IsRegular) :
    p.toSet.Nonempty ↔
      ∃ (u v : List Symbol) (hv : v ≠ []), u ++ω ωSequence.cycle v hv ∈ p := by
  obtain ⟨State, _, A, rfl⟩ := h
  have : Fintype State := Fintype.ofFinite State
  constructor
  · intro hne
    obtain ⟨u, v, hv, _, _, hmem⟩ := (NA.Buchi.nonempty_iff_bounded_lasso A).mp hne
    exact ⟨u, v, hv, hmem⟩
  · rintro ⟨u, v, hv, hmem⟩
    exact ⟨u ++ω ωSequence.cycle v hv, hmem⟩

/-- **Büchi–McNaughton lasso extensionality:** two ω-regular languages coincide iff they contain
the same ultimately periodic words `u ++ω v^ω` [Buchi1962, Staiger1997]. -/
theorem IsRegular.eq_iff_lasso {p q : ωLanguage Symbol} (hp : p.IsRegular) (hq : q.IsRegular) :
    p = q ↔ ∀ (u v : List Symbol) (hv : v ≠ []),
      u ++ω ωSequence.cycle v hv ∈ p ↔ u ++ω ωSequence.cycle v hv ∈ q := by
  obtain ⟨Q₁, _, A₁, rfl⟩ := hp
  obtain ⟨Q₂, _, A₂, rfl⟩ := hq
  exact NA.Buchi.language_eq_iff_lasso A₁ A₂

/-! ### Part 3: Landweber and Miyano–Hayashi deterministic hierarchy -/

/-- **Unrestricted `DA.Buchi` = `G_δ`:** an ω-language is a `G_δ` set in the Cantor topology iff
it is accepted by some (not necessarily finite-state) deterministic Büchi automaton
[Landweber1969, Staiger1997]. -/
theorem isGδ_iff_exists_da_buchi.{u} {Symbol : Type u} (p : ωLanguage Symbol) :
    IsGδ p.toSet ↔ ∃ (State : Type u) (da : DA.Buchi State Symbol), language da = p := by
  rw [isGδ_iff_exists_omegaLim]
  constructor
  · rintro ⟨l, rfl⟩
    let da : DA.Buchi (List Symbol) Symbol :=
      { tr := fun u a => u ++ [a], start := [], accept := l }
    have hrun : ∀ (xs : ωSequence Symbol) (k : ℕ), da.run xs k = xs.extract 0 k := by
      intro xs k
      induction k with
      | zero => rfl
      | succ k ih => rw [DA.run_succ, ih, extract_succ_right (Nat.zero_le k)]
    refine ⟨List Symbol, da, mem_ext fun xs => ?_⟩
    change (∃ᶠ k in atTop, da.run xs k ∈ l) ↔ ∃ᶠ k in atTop, xs.extract 0 k ∈ l
    simp only [hrun]
  · rintro ⟨State, ⟨da, acc⟩, rfl⟩
    exact ⟨Acceptor.language (DA.FinAcc.mk da acc), DA.buchi_eq_finAcc_omegaLim⟩

/-- **Finite `DA.Buchi` = ω-limits of regular languages** [Landweber1969, Staiger1997]. -/
theorem exists_da_buchi_iff_exists_regular_omegaLim (p : ωLanguage Symbol) :
    (∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = p) ↔
      ∃ l : Language Symbol, l.IsRegular ∧ p = l↗ω := by
  constructor
  · rintro ⟨State, hfin, ⟨da, acc⟩, rfl⟩
    exact ⟨Acceptor.language (DA.FinAcc.mk da acc),
      Language.IsRegular.iff_dfa.mpr ⟨State, hfin, DA.FinAcc.mk da acc, rfl⟩,
      DA.buchi_eq_finAcc_omegaLim⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨State, hfin, ⟨da, acc⟩, rfl⟩ := Language.IsRegular.iff_dfa.mp hl
    exact ⟨State, hfin, DA.Buchi.mk da acc, DA.buchi_eq_finAcc_omegaLim⟩

/-- **Miyano–Hayashi determinization:** finite nondeterministic co-Büchi automata accept the exact
same ω-languages as finite deterministic co-Büchi automata, over any alphabet
[MiyanoHayashi1984, Staiger1997]. -/
theorem exists_na_coBuchi_iff_exists_da_coBuchi (p : ωLanguage Symbol) :
    (∃ (State : Type) (_ : Finite State) (na : NA.CoBuchi State Symbol), language na = p) ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.CoBuchi State Symbol), language da = p := by
  constructor
  · rintro ⟨State, _, na, rfl⟩
    classical
    have : Fintype State := Fintype.ofFinite State
    exact ⟨Finset State × Finset State, inferInstance, na.toDACoBuchi,
      NA.CoBuchi.toDACoBuchi_language_eq na⟩
  · rintro ⟨State, hfin, da, rfl⟩
    exact ⟨State, hfin, da.toNACoBuchi, DA.CoBuchi.toNACoBuchi_language_eq da⟩

/-- Finite nondeterministic co-Büchi languages are precisely the complements of finite
deterministic Büchi languages [Landweber1969, MiyanoHayashi1984, Staiger1997]. -/
theorem exists_na_coBuchi_iff_compl_da_buchi (p : ωLanguage Symbol) :
    (∃ (State : Type) (_ : Finite State) (na : NA.CoBuchi State Symbol), language na = p) ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = pᶜ := by
  rw [exists_na_coBuchi_iff_exists_da_coBuchi]
  constructor
  · rintro ⟨State, hfin, da, rfl⟩
    exact ⟨State, hfin, da.compl, DA.CoBuchi.compl_language_eq da⟩
  · rintro ⟨State, hfin, da, hda⟩
    refine ⟨State, hfin, da.compl, ?_⟩
    rw [DA.Buchi.compl_language_eq, hda, compl_compl]

/-- An ω-regular language is open in the Cantor topology iff it equals `l * ⊤` for a regular
finite-word language `l` [Staiger1997]. -/
theorem IsRegular.isOpen_iff_exists_regular_hmul_top {p : ωLanguage Symbol} (hp : p.IsRegular) :
    IsOpen p.toSet ↔ ∃ l : Language Symbol, l.IsRegular ∧ p = l * (⊤ : ωLanguage Symbol) := by
  constructor
  · intro hopen
    exact ⟨(pᶜ.prefixes)ᶜ, hp.compl_kv.prefixes.compl,
      isOpen_eq_compl_prefixes_compl_hmul_top hopen⟩
  · rintro ⟨l, -, rfl⟩
    exact isOpen_hmul_top l

/-- Every open ω-regular language is accepted by a finite deterministic Büchi automaton
[Landweber1969, Staiger1997]. -/
theorem IsRegular.isOpen_exists_da_buchi {p : ωLanguage Symbol}
    (hp : p.IsRegular) (hopen : IsOpen p.toSet) :
    ∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = p := by
  obtain ⟨l, hl, rfl⟩ := (IsRegular.isOpen_iff_exists_regular_hmul_top hp).mp hopen
  exact (exists_da_buchi_iff_exists_regular_omegaLim _).mpr
    ⟨l * (⊤ : Language Symbol), Language.IsRegular.mul hl Language.IsRegular.top,
      hmul_top_eq_mul_top_omegaLim l⟩

/-- Every closed (safety) ω-regular language is accepted by both a finite deterministic Büchi
automaton and a finite deterministic co-Büchi automaton [Landweber1969, Staiger1997]. -/
theorem IsRegular.isClosed_exists_da_buchi_and_da_coBuchi {p : ωLanguage Symbol}
    (hp : p.IsRegular) (hclosed : IsClosed p.toSet) :
    (∃ (State : Type) (_ : Finite State) (da : DA.Buchi State Symbol), language da = p) ∧
    (∃ (State : Type) (_ : Finite State) (da : DA.CoBuchi State Symbol), language da = p) := by
  constructor
  · rw [exists_da_buchi_iff_exists_regular_omegaLim]
    exact ⟨p.prefixes, hp.prefixes, (isClosed_iff_eq_prefixes_omegaLim p).mp hclosed⟩
  · obtain ⟨State, hfin, da, hda⟩ :=
      IsRegular.isOpen_exists_da_buchi hp.compl_kv hclosed.isOpen_compl
    refine ⟨State, hfin, da.compl, ?_⟩
    rw [DA.Buchi.compl_language_eq, hda, compl_compl]

/-- **Strict inclusion `DA.Buchi ∪ NA.CoBuchi ⊊ NA.Buchi`:** over `Bool`, the ω-regular language
`[false] · {infinitely many true} ⊔ [true] · {eventually always false}` is accepted by a finite
`NA.Buchi`, yet by neither any `DA.Buchi` (even infinite-state) nor any finite `NA.CoBuchi`
[Landweber1969, Staiger1997]. -/
theorem exists_isRegular_not_da_buchi_not_na_coBuchi :
    ∃ p : ωLanguage Bool, p.IsRegular ∧
      (¬ ∃ (State : Type) (da : DA.Buchi State Bool), language da = p) ∧
      (¬ ∃ (State : Type) (_ : Finite State) (na : NA.CoBuchi State Bool), language na = p) := by
  let evFalse : ωLanguage Bool := ⟨{xs | ∀ᶠ k in atTop, xs k = false}⟩
  let p : ωLanguage Bool :=
    ({[false]} : Language Bool) * evFalseᶜ ⊔ ({[true]} : Language Bool) * evFalse
  have hinfReg : evFalseᶜ.IsRegular := by
    obtain ⟨D, hD⟩ := coBuchi_strict_separation.{0}.1
    have heq : evFalseᶜ = language D := by
      rw [hD]
      apply mem_ext
      intro xs
      change (¬ ∀ᶠ k in atTop, xs k = false) ↔ ∃ᶠ k in atTop, xs k = true
      rw [Filter.not_eventually]
      exact frequently_congr (Eventually.of_forall fun k => by cases xs k <;> decide)
    exact heq ▸ IsRegular.of_da_buchi D
  have hpReg : p.IsRegular :=
    (IsRegular.hmul (Language.IsRegular.char false) hinfReg).sup
      (IsRegular.hmul (Language.IsRegular.char true) (compl_compl evFalse ▸ hinfReg.compl_kv))
  have hq : ∀ (b : Bool) (s : ωSequence Bool),
      [b] ++ω s ∈ p ↔ if b then s ∈ evFalse else s ∈ evFalseᶜ := by
    intro b s
    simp only [p, mem_sup, mem_hmul]
    constructor
    · rintro (⟨u, rfl, t, ht, heq⟩ | ⟨u, rfl, t, ht, heq⟩)
      · cases b
        · exact (append_right_injective [false] t s heq) ▸ ht
        · exact Bool.noConfusion (congrArg (fun w => w 0) heq)
      · cases b
        · exact Bool.noConfusion (congrArg (fun w => w 0) heq)
        · exact (append_right_injective [true] t s heq) ▸ ht
    · cases b
      · exact fun hs => Or.inl ⟨[false], rfl, s, hs, rfl⟩
      · exact fun hs => Or.inr ⟨[true], rfl, s, hs, rfl⟩
  have hno_da : ∀ (q : ωLanguage Bool) (b : Bool), q.leftQuot [b] = evFalse →
      ¬ ∃ (State : Type) (da : DA.Buchi State Bool), language da = q := by
    rintro q b hqb ⟨State, da, rfl⟩
    let l : Language Bool := Acceptor.language (DA.FinAcc.mk da.toDA da.accept)
    let f : Fin 2 → Bool := fun i => decide (i = 1)
    have hev : Example.eventuallyZero = evFalse.preimage f := mem_ext fun xs => by
      change (∀ᶠ k in atTop, xs k = 0) ↔ ∀ᶠ k in atTop, f (xs k) = false
      exact eventually_congr (Eventually.of_forall fun k => by
        generalize xs k = x
        fin_cases x <;> decide)
    refine Example.eventuallyZero_not_omegaLim
      ⟨Language.preimage (List.map f) (Language.preimage ([b] ++ ·) l), ?_⟩
    rw [hev, ← hqb, DA.buchi_eq_finAcc_omegaLim, leftQuot_omegaLim, preimage_omegaLim]
  refine ⟨p, hpReg, hno_da p true (mem_ext fun s => by
      simp only [mem_leftQuot, hq true s, ↓reduceIte]),
    fun h => ?_⟩
  obtain ⟨State, _, da, hda⟩ := (exists_na_coBuchi_iff_compl_da_buchi p).mp h
  exact hno_da pᶜ false (mem_ext fun s => by
    simp only [mem_leftQuot, mem_compl, hq false s, Bool.false_eq_true, ↓reduceIte, not_not])
    ⟨State, da, hda⟩

/-! ### Part 4: Finite left quotients and Myhill–Nerode failure for ω-languages -/

/-- Every ω-regular language has only finitely many left quotients `p.leftQuot u` [Staiger1997]. -/
theorem IsRegular.finite_range_leftQuot {p : ωLanguage Symbol} (h : p.IsRegular) :
    (Set.range fun u : List Symbol => p.leftQuot u).Finite := by
  obtain ⟨State, hfin, A, rfl⟩ := h
  let reach (u : List Symbol) : Set State := {q | ∃ q₀ ∈ A.start, A.MTr q₀ u q}
  let langOf (S : Set State) : ωLanguage Symbol :=
    language ({A with start := S} : NA.Buchi State Symbol)
  have hfactor : ∀ u : List Symbol, (language A).leftQuot u = langOf (reach u) := fun u =>
    (shiftStart_language_eq A u).symm
  have hsub : Set.range (fun u : List Symbol => (language A).leftQuot u) ⊆ Set.range langOf := by
    rintro _ ⟨u, rfl⟩
    exact ⟨reach u, (hfactor u).symm⟩
  exact (Set.finite_range langOf).subset hsub

/-- **Myhill–Nerode failure for ω-languages:** the shift-invariant ω-language of
non-ultimately-periodic words over `Bool` has only one left quotient yet is not ω-regular
[Staiger1997]. -/
theorem exists_finite_range_leftQuot_not_isRegular :
    ∃ p : ωLanguage Bool, (Set.range fun u : List Bool => p.leftQuot u).Finite ∧ ¬ p.IsRegular := by
  classical
  let p : ωLanguage Bool := ⟨{w | ¬ ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, w (n + d) = w n}⟩
  refine ⟨p, (Set.finite_singleton p).subset ?_, fun hpReg => ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine mem_ext fun w => not_congr ⟨fun ⟨N, d, hd, hper⟩ => ⟨N, d, hd, fun n hn => ?_⟩,
      fun ⟨N, d, hd, hper⟩ => ⟨u.length + N, d, hd, fun n hn => ?_⟩⟩
    · have h := hper (u.length + n) (by omega)
      rwa [Nat.add_assoc, get_append_right, get_append_right] at h
    · rw [get_append_right' (by omega), get_append_right' (by omega),
        show n + d - u.length = n - u.length + d by omega]
      exact hper (n - u.length) (by omega)
  · have hw : (⟨fun k => if ∃ m : ℕ, k = 2 ^ m then true else false⟩ : ωSequence Bool) ∈ p := by
      rintro ⟨N, d, hd, hper⟩
      have hlt : N + d < 2 ^ (N + d) := Nat.lt_two_pow_self
      have h1 := hper (2 ^ (N + d)) (by omega)
      have hpow : ∃ m : ℕ, 2 ^ (N + d) = 2 ^ m := ⟨N + d, rfl⟩
      simp only [ωSequence.get_fun, hpow, ↓reduceIte] at h1
      have hex : ∃ r : ℕ, 2 ^ (N + d) + d = 2 ^ r := by
        by_contra h
        exact Bool.false_ne_true (by simpa only [h, ↓reduceIte] using h1)
      obtain ⟨r, hr⟩ := hex
      have h1' : N + d < r := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (by omega)
      have h2' : r < N + d + 1 :=
        (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (by rw [Nat.pow_succ, ← hr]; omega)
      omega
    obtain ⟨u, v, hv, hlasso⟩ := hpReg.nonempty_iff_exists_lasso.mp ⟨_, hw⟩
    refine hlasso ⟨u.length, v.length, List.length_pos_iff.mpr hv, fun n hn => ?_⟩
    rw [get_append_right' (by omega), get_append_right' hn, ωSequence.get_cycle,
      ωSequence.get_cycle]
    congr 1
    rw [show n + v.length - u.length = (n - u.length) + v.length by omega, Nat.add_mod_right]

/-! ### Boundary and computable decision witnesses -/

private def emptyNBA : NA.Buchi Empty Bool where
  Tr s _ _ := s.elim
  start := ∅
  accept := ∅

private instance : DecidablePred (· ∈ emptyNBA.start) := fun s => s.elim
private instance : DecidablePred (· ∈ emptyNBA.accept) := fun s => s.elim
private instance (s : Empty) (a : Bool) (t : Empty) : Decidable (emptyNBA.Tr s a t) := s.elim

private def unitUnivNBA : NA.Buchi Unit Bool where
  Tr _ _ _ := True
  start := Set.univ
  accept := Set.univ

private instance : DecidablePred (· ∈ unitUnivNBA.start) := fun _ => isTrue trivial
private instance : DecidablePred (· ∈ unitUnivNBA.accept) := fun _ => isTrue trivial
private instance (s : Unit) (a : Bool) (t : Unit) : Decidable (unitUnivNBA.Tr s a t) :=
  isTrue trivial

private def unitAllTrueNBA : NA.Buchi Unit Bool where
  Tr _ a _ := a = true
  start := Set.univ
  accept := Set.univ

private instance : DecidablePred (· ∈ unitAllTrueNBA.start) := fun _ => isTrue trivial
private instance : DecidablePred (· ∈ unitAllTrueNBA.accept) := fun _ => isTrue trivial
private instance (s : Unit) (a : Bool) (t : Unit) : Decidable (unitAllTrueNBA.Tr s a t) :=
  inferInstanceAs (Decidable (a = true))

private example :
    emptyNBA.decideUniv = false ∧
    emptyNBA.decideSubset emptyNBA = true ∧
    emptyNBA.decideEq emptyNBA = true := by decide

private example : unitUnivNBA.decideUniv = true := by
  rw [NA.Buchi.decideUniv_eq_true_iff]
  apply mem_ext
  intro w
  simp only [mem_top, iff_true]
  exact ⟨⟨fun _ => ()⟩, ⟨trivial, fun _ => trivial⟩,
    Eventually.frequently (Eventually.of_forall fun _ => trivial)⟩

private example :
    unitAllTrueNBA.decideSubset unitUnivNBA = true ∧
    unitUnivNBA.decideSubset unitAllTrueNBA = false ∧
    unitAllTrueNBA.decideEq unitAllTrueNBA = true := by
  refine ⟨(NA.Buchi.decideSubset_eq_true_iff _ _).mpr fun w _ =>
      ⟨⟨fun _ => ()⟩, ⟨trivial, fun _ => trivial⟩,
        Eventually.frequently (Eventually.of_forall fun _ => trivial)⟩,
    Bool.eq_false_iff.mpr fun h => ?_,
    (NA.Buchi.decideEq_eq_true_iff _ _).mpr rfl⟩
  have hsub := (NA.Buchi.decideSubset_eq_true_iff _ _).mp h
  have hmem : (⟨fun _ => false⟩ : ωSequence Bool) ∈ language unitAllTrueNBA :=
    hsub ⟨⟨fun _ => ()⟩, ⟨trivial, fun _ => trivial⟩,
      Eventually.frequently (Eventually.of_forall fun _ => trivial)⟩
  obtain ⟨ss, ⟨_, htr⟩, _⟩ := hmem
  exact Bool.false_ne_true (htr 0)

private example : (⊥ : ωLanguage Empty).IsRegular :=
  (IsRegular.iff_fin_iSup_factorization ⊥).mpr
    ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun s => (IsEmpty.false s).elim⟩

end Cslib.ωLanguage
