/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Alternation
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Fagin.Ordered.Verifier
import CslibFrontier.Computability.Complexity.Fagin.Power
import CslibFrontier.Computability.Complexity.Fagin.Tableau
import CslibFrontier.Computability.Complexity.Fagin.Tableau.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Foundations.ModelTheory.Basic
import CslibFrontier.Logics.FirstOrder.Encoding.PowerBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FirstOrder.Simp
import CslibFrontier.Tactic.PolyTime

/-!
# Stockmeyer's theorem: second-order logic captures the polynomial hierarchy (`SO = PH`)

Stockmeyer's descriptive-complexity characterization of the polynomial hierarchy
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999], extending Fagin's theorem
(`k = 1`) level by level to every `k ≥ 1` and to full second-order logic:

* **Ordered queries (`Cslib.Logic.SO.Ordered`):** for every finite relational vocabulary `v` and
  every `k ≥ 1`, an ordered query `K : FO.Ordered.Query L` is `Σ_k^1`-definable (resp.
  `Π_k^1`-definable) if and only if `K.encodedLanguage v ∈ SigmaP k encStructure` (resp.
  `PiP k encStructure`). Consequently,
  `Ordered.SODefinable K ↔ K.encodedLanguage v ∈ PH encStructure`.
* **Unordered finite structures (`Cslib.Logic.SO`):** for every finite relational vocabulary `v`
  and every `k ≥ 1`, a class `K` of finite structures is `Σ_k^1`-definable (resp. `Π_k^1`-definable)
  if and only if `K` is isomorphism-closed and `v.queryLanguage K ∈ SigmaP k encStructure` (resp.
  `PiP k encStructure`). Consequently,
  `SO.Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ PH encStructure`.

## Proof architecture

1. **Verifier direction (`Σ_k^1 ⊆ Σ_k^P`, `Π_k^1 ⊆ Π_k^P` for all `k : ℕ`):** by recursion on
   `Φ : SO.PrefixSentence L q k`, each relation-quantifier block is serialized by a fixed
   polynomial-length certificate block (`ESO.Sentence.Layout`) using the original input length `N`.
   The alternating verifier slices the concatenated certificate string into `k` blocks in polynomial
   time, materializes the expanded `EncodedStructure`, and runs the native first-order logspace
   model checker (`Vocabulary.queryLanguage_mem_L` / `FO.Ordered.queryLanguage_mem_L`).
2. **Converse direction (`Σ_k^P ⊆ Σ_k^1`, `Π_k^P ⊆ Π_k^1` for all `k ≥ 1`, exact level
   preservation):** given `k ≥ 1` certificate polynomials `ps` and a deterministic polynomial-time
   verifier `V`, we pad all `k` certificate blocks uniformly to `L = uLen ^ D` (where
   `uLen = |frame (encStructure a)| = 2 * N + 1`), wrap `V` in a deterministic polynomial-time
   machine `tm` that extracts the `k` actual prefixes of lengths `ps[j].eval N`, and work on the
   power structure `(Fin B, v.powerStructure a B)` for `B = a.card ^ d`.
   Each certificate block `j < k` is quantified as an unconstrained unary relation `W_j` on `Fin B`.
   In the innermost block `k - 1`, we co-quantify `W_{k-1}` together with auxiliary relations for
   `v.layoutMatrix`, addition and multiplication graphs on `Fin B`, and the deterministic Cook–Levin
   tableau of `tm`. Because a valid layout, arithmetic graph, and computation tableau ALWAYS exist
   for every `(a, W_0, …, W_{k-1})` and uniquely determine `tm`'s final state/output, we assert
   `validMatrix ⊓ acceptMatrix` when the last block is existential and `validMatrix ⟹ acceptMatrix`
   when it is universal—preserving exact alternation depth `k` with zero `+1` loss.

## Main results

* `Cslib.Logic.SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP`,
  `Cslib.Logic.SO.Ordered.piOneDefinable_iff_encodedLanguage_mem_PiP`: level-by-level ordered
  Stockmeyer characterization for `k ≥ 1`.
* `Cslib.Logic.SO.Ordered.soDefinable_iff_encodedLanguage_mem_PH`: ordered `SO = PH`.
* `Cslib.Logic.SO.sigmaOneDefinable_iff_isoClosed_and_queryLanguage_mem_SigmaP`,
  `Cslib.Logic.SO.piOneDefinable_iff_isoClosed_and_queryLanguage_mem_PiP`: level-by-level unordered
  Stockmeyer characterization for `k ≥ 1`.
* `Cslib.Logic.SO.definable_iff_isoClosed_and_queryLanguage_mem_PH`: unordered
  `SO = PH ∩ IsoClosed`.

## References

* [L. Stockmeyer, *The polynomial-time hierarchy*][Stockmeyer1976]
* [N. Immerman, *Descriptive Complexity*, Chapter 7][Immerman1999]
* [R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*][Fagin1974]
-/

public section

universe u v

namespace Cslib.Logic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Feature
open Cslib.Complexity

/-! ### Section 1: Verifier direction (`Σ_k^1 ⊆ Σ_k^P`, `Π_k^1 ⊆ Π_k^P`) -/

section VerifierDirection

open ComputableInPolyTime

/-- Dummy ESO sentence carrying a finite relation-variable family `(ι, arity)` so we can reuse
`ESO.Sentence.Layout` for each block of a `SO.PrefixSentence`. -/
private def blockESO {ι : Type} [Finite ι] (arity : ι → ℕ) :
    ESO.Sentence FirstOrder.Language.empty where
  Var := ι
  arity := arity
  matrix := ⊤

/-- Materialize one relation table from a certificate block using an explicit input-length
parameter `N`. -/
private def witnessTableAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) (n N : ℕ) (w : List Bool) (i : ι) : List Bool :=
  (List.range (n ^ arity i)).map fun idx => w.getD (ℓ.position N i idx) false

/-- Append materialized witness tables for a relation block using an explicit input-length
parameter `N`. -/
private def witnessInputAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) : EncodedStructure :=
  ⟨a.card, a.tables ++ List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)⟩

private theorem length_witnessTableAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) (n N : ℕ) (w : List Bool) (i : ι) :
    (witnessTableAt ℓ n N w i).length = n ^ arity i := by
  simp [witnessTableAt]

private theorem getD_witnessTableAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) (n N : ℕ) (w : List Bool) (i : ι)
    (x : Fin (arity i) → Fin n) :
    (witnessTableAt ℓ n N w i).getD (tupleIndex x) false =
      w.getD (ℓ.position N i (tupleIndex x)) false := by
  rw [List.getD_eq_getElem _ _ (by rw [length_witnessTableAt]; exact tupleIndex_lt x)]
  simp [witnessTableAt]

private theorem wellFormed_witnessTablesAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) :
    (ESO.varLanguage.vocabulary arity e).WellFormed
      ⟨a.card, List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)⟩ := by
  refine ⟨List.length_ofFn, fun (j : Fin m) => ?_⟩
  change ((List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)).getD j []).length =
    a.card ^ arity (e j)
  simp [length_witnessTableAt]

private theorem wellFormed_witnessInputAt_iff {L : Language.{u, v}} (v : Vocabulary L)
    {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) :
    (v.sum (ESO.varLanguage.vocabulary arity e)).WellFormed (witnessInputAt ℓ e a N w) ↔
      v.WellFormed a :=
  (Vocabulary.wellFormed_sum_iff v (ESO.varLanguage.vocabulary arity e)
    a.card a.tables _ List.length_ofFn).trans (and_iff_left (wellFormed_witnessTablesAt ℓ e a N w))

private theorem decode_witnessInputAt {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L)
    {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) (ha : v.WellFormed a) :
    (v.sum (ESO.varLanguage.vocabulary arity e)).decode (witnessInputAt ℓ e a N w) =
      @sumStructure L (ESO.varLanguage arity) (Fin a.card) (v.decode a)
        (ESO.varLanguage.structure (ℓ.certRel a.card N w)) := by
  refine FirstOrder.Language.Structure.ext_of_isRelational fun {k} r x => ?_
  change Fin _ → Fin a.card at x
  cases r with
  | inl r =>
    change ((v.sum (ESO.varLanguage.vocabulary arity e)).table
      ⟨a.card, a.tables ++ List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)⟩
      ⟨k, Sum.inl r⟩).getD (tupleIndex x) false = true ↔ _
    erw [Vocabulary.table_sum_inl v (ESO.varLanguage.vocabulary arity e)
      a.card a.tables _ ha.1 ⟨k, r⟩]
    rfl
  | inr r =>
    obtain ⟨i, rfl⟩ := r
    change ((v.sum (ESO.varLanguage.vocabulary arity e)).table
      ⟨a.card, a.tables ++ List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)⟩
      ⟨arity i, Sum.inr ⟨i, rfl⟩⟩).getD (tupleIndex x) false = true ↔ _
    erw [Vocabulary.table_sum_inr v (ESO.varLanguage.vocabulary arity e)
      a.card a.tables _ ha.1 ⟨arity i, ⟨i, rfl⟩⟩]
    change ((List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)).getD
      (e.symm i : ℕ) []).getD (tupleIndex x) false = true ↔ _
    rw [List.getD_eq_getElem _ [] (by simp), List.getElem_ofFn, Equiv.apply_symm_apply]
    erw [getD_witnessTableAt ℓ a.card N w i x]
    rfl

@[local fun_prop]
private theorem computableInPolyTime_witnessTableAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) (i : ι)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n N : γ → ℕ} {w : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => witnessTableAt ℓ (n x) (N x) (w x) i) encIn encBits := by
  polytime [witnessTableAt, ESO.Sentence.Layout.position]

@[local fun_prop]
private theorem computableInPolyTime_witnessInputAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → EncodedStructure} {N : γ → ℕ} {w : γ → List Bool}
    (ha : ComputableInPolyTime a encIn encStructure)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => witnessInputAt ℓ e (a x) (N x) (w x)) encIn encStructure := by
  polytime [witnessInputAt]

/-- Slice the leading certificate block of length `ℓ.polynomial.eval N`, materialize the expanded
structure, and pass the remaining certificate tail to `V'`. -/
private noncomputable def sliceBlockVerifier {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (V' : (EncodedStructure × ℕ) × List Bool → Bool) :
    (EncodedStructure × ℕ) × List Bool → Bool := fun p =>
  let len := ℓ.polynomial.eval p.1.2
  V' ((witnessInputAt ℓ e p.1.1 p.1.2 (p.2.take len), p.1.2), p.2.drop len)

private theorem computableInPolyTime_sliceBlockVerifier {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    {V' : (EncodedStructure × ℕ) × List Bool → Bool}
    (hV'poly : ComputableInPolyTime V' (encProd (encProd encStructure encUnary) encBits) encBool) :
    ComputableInPolyTime (sliceBlockVerifier ℓ e V')
      (encProd (encProd encStructure encUnary) encBits) encBool := by
  polytime [sliceBlockVerifier]

/-- Lift a per-block slice equivalence through one existential or universal `Alternation` quantifier
while rejecting invalid inputs cleanly under both polarities. -/
private theorem alternation_cons_of_slice {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {q : Bool} {ps' : List (Polynomial ℕ)}
    {V : (EncodedStructure × ℕ) × List Bool → Bool} {a : EncodedStructure} {N : ℕ}
    (haN : a.card ≤ N) (hNpos : 0 < N) {Valid : Prop}
    {P : (∀ i, Set (Fin (arity i) → Fin a.card)) → Prop}
    (hslice : ∀ w₁, w₁.length = ℓ.polynomial.eval N →
      (Alternation (!q) (ps'.map fun p => p.eval N) (fun w₂ => V ((a, N), w₁ ++ w₂) = true) ↔
        Valid ∧ P (ℓ.certRel a.card N w₁))) :
    (Valid ∧ match q with | false => ∀ R, P R | true => ∃ R, P R) ↔
      Alternation q ((ℓ.polynomial :: ps').map fun p => p.eval N)
        (fun w => V ((a, N), w) = true) := by
  by_cases hval : Valid
  · simp only [hval, true_and] at hslice ⊢
    cases q
    · simp only [List.map_cons, alternation_false_cons]
      constructor
      · intro h w₁ hw₁
        exact (hslice w₁ hw₁).2 (h (ℓ.certRel a.card N w₁))
      · intro h R
        obtain ⟨w₁, hw₁, hrel⟩ := ℓ.exists_certificate haN hNpos R
        exact hrel ▸ (hslice w₁ hw₁).1 (h w₁ hw₁)
    · simp only [List.map_cons, alternation_true_cons]
      constructor
      · rintro ⟨R, hR⟩
        obtain ⟨w₁, hw₁, hrel⟩ := ℓ.exists_certificate haN hNpos R
        exact ⟨w₁, hw₁, (hslice w₁ hw₁).2 (hrel.symm ▸ hR)⟩
      · rintro ⟨w₁, hw₁, h⟩
        exact ⟨ℓ.certRel a.card N w₁, (hslice w₁ hw₁).1 h⟩
  · simp only [hval, false_and] at hslice ⊢
    cases q
    · simp only [List.map_cons, alternation_false_cons]
      exact ⟨False.elim, fun h =>
        (hslice (List.replicate (ℓ.polynomial.eval N) false) List.length_replicate).1
          (h _ List.length_replicate)⟩
    · simp only [List.map_cons, alternation_true_cons]
      exact ⟨False.elim, fun ⟨w₁, hw₁, h⟩ => (hslice w₁ hw₁).1 h⟩

/-- Recursive alternating verifier construction for an unordered `SO.PrefixSentence`. -/
private theorem exists_unordered_alternatingVerifier_aux :
    {L : Language.{u, v}} → [L.IsRelational] → {q : Bool} → {k : ℕ} →
    (Φ : SO.PrefixSentence L q k) → (v : Vocabulary L) →
    ∃ (ps : List (Polynomial ℕ)) (V : (EncodedStructure × ℕ) × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd (encProd encStructure encUnary) encBits) encBool ∧
      ∀ (a : EncodedStructure) (N : ℕ), a.card ≤ N → 0 < N →
        ((v.WellFormed a ∧ (letI := v.decode a; Φ.Realize (Fin a.card))) ↔
          Alternation q (ps.map fun p => p.eval N) fun w => V ((a, N), w) = true)
  | L, _, q, _, .nil φ, v => by
    obtain ⟨f, hf, hdec⟩ := L_subset_P (v.queryLanguage_mem_L φ)
    refine ⟨[], fun p => f p.1.1, rfl, by polytime, fun a N _ _ => ?_⟩
    simp only [List.map_nil, alternation_nil]
    rw [← hdec a, Vocabulary.mem_queryLanguage]
    rfl
  | L, _, q, _, .cons (ι := ι) hfin arity ψ, v => by
    classical
    have := hfin
    let ℓ : ESO.Sentence.Layout (blockESO arity) := Classical.choice inferInstance
    let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
    let v' : Vocabulary (L.sum (ESO.varLanguage arity)) :=
      v.sum (ESO.varLanguage.vocabulary arity e)
    obtain ⟨ps', V', hps', hV'poly, hV'⟩ := exists_unordered_alternatingVerifier_aux ψ v'
    let V := sliceBlockVerifier ℓ e V'
    refine ⟨ℓ.polynomial :: ps', V, by simp [hps'],
      computableInPolyTime_sliceBlockVerifier ℓ e hV'poly, fun a N haN hNpos => ?_⟩
    have hslice (w₁ : List Bool) (hw₁ : w₁.length = ℓ.polynomial.eval N) :
        Alternation (!q) (ps'.map fun p => p.eval N) (fun w₂ => V ((a, N), w₁ ++ w₂) = true) ↔
          (v.WellFormed a ∧
            (letI := v.decode a;
              letI := ESO.varLanguage.structure (arity := arity) (ℓ.certRel a.card N w₁);
              ψ.Realize (Fin a.card))) := by
      have heq (w₂ : List Bool) :
          V ((a, N), w₁ ++ w₂) = V' ((witnessInputAt ℓ e a N w₁, N), w₂) := by
        simp only [V, sliceBlockVerifier, List.take_left' hw₁, List.drop_left' hw₁]
      simp_rw [heq]
      rw [← hV' (witnessInputAt ℓ e a N w₁) N haN hNpos, wellFormed_witnessInputAt_iff]
      refine and_congr_right fun ha => ?_
      exact iff_of_eq (congrArg (@SO.PrefixSentence.Realize _ _ _ ψ (Fin a.card))
        (decode_witnessInputAt v ℓ e a N w₁ ha))
    have hstep := alternation_cons_of_slice ℓ haN hNpos
      (P := fun R =>
        letI := v.decode a
        letI := ESO.varLanguage.structure (arity := arity) R
        ψ.Realize (Fin a.card)) hslice
    cases q <;> exact hstep

private theorem queryLanguage_mem_of_prefixSentence {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {q : Bool} {k : ℕ} (Φ : SO.PrefixSentence L q k) :
    ∃ (ps : List (Polynomial ℕ)) (V : EncodedStructure × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd encStructure encBits) encBool ∧
      IsAlternatingVerifier encStructure q ps V (v.queryLanguage {M | Φ.Realize M}) := by
  obtain ⟨ps, V, hps, hVpoly, hV⟩ := exists_unordered_alternatingVerifier_aux Φ v
  refine ⟨ps, fun p => V ((p.1, (encStructure p.1).length), p.2), hps, by polytime, fun a => ?_⟩
  rw [Vocabulary.mem_queryLanguage]
  exact hV a (encStructure a).length (card_le_length_encStructure a)
    (by enc_len [encStructure_apply, encStructureFields])

/-- Every `Σ_k^1`-definable class of finite structures has its query language in `Σ_k^P`. -/
theorem SO.SigmaOneDefinable.queryLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} {K : Set (Bundled.{0} L.Structure)}
    (hK : SO.SigmaOneDefinable k K) :
    v.queryLanguage K ∈ SigmaP k encStructure := by
  obtain ⟨Φ, hΦ⟩ := hK
  have hEq : v.queryLanguage K = v.queryLanguage {M | Φ.Realize M} := by
    ext a
    have : Finite (v.decoded a) := inferInstanceAs (Finite (Fin a.card))
    simp only [Vocabulary.mem_queryLanguage]
    exact and_congr_right fun _ => hΦ (v.decoded a)
  rw [hEq]
  exact queryLanguage_mem_of_prefixSentence v Φ

/-- Every `Π_k^1`-definable class of finite structures has its query language in `Π_k^P`. -/
theorem SO.PiOneDefinable.queryLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} {K : Set (Bundled.{0} L.Structure)}
    (hK : SO.PiOneDefinable k K) :
    v.queryLanguage K ∈ PiP k encStructure := by
  obtain ⟨Φ, hΦ⟩ := hK
  have hEq : v.queryLanguage K = v.queryLanguage {M | Φ.Realize M} := by
    ext a
    have : Finite (v.decoded a) := inferInstanceAs (Finite (Fin a.card))
    simp only [Vocabulary.mem_queryLanguage]
    exact and_congr_right fun _ => hΦ (v.decoded a)
  rw [hEq]
  exact queryLanguage_mem_of_prefixSentence v Φ

/-- Every second-order definable class of finite structures has its query language in `PH`. -/
theorem SO.Definable.queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : SO.Definable K) :
    v.queryLanguage K ∈ PH encStructure := by
  obtain ⟨k, hk⟩ := (SO.definable_iff_exists_sigmaOneDefinable K).1 hK
  exact SigmaP_subset_PH k (hk.queryLanguage_mem_SigmaP v)

/-! #### Ordered verifier direction -/

/-- Reorder the witness and numeric vocabularies in the canonical ordered language. -/
private def orderedSwapMap (L : Language.{u, v}) (R : Language.{0, 0}) :
    (FO.Ordered.language L).sum R →ᴸ FO.Ordered.language (L.sum R) where
  onFunction _
    | .inl (.inl f) => .inl (.inl f)
    | .inl (.inr f) => .inr f
    | .inr f => .inl (.inr f)
  onRelation _
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr r) => .inr r
    | .inr r => .inl (.inr r)

private instance orderedSwapMap_isExpansionOn (L : Language.{u, v}) (R : Language.{0, 0})
    (M : Type*) [L.Structure M] [R.Structure M] [FO.Ordered.numericLanguage.Structure M] :
    (orderedSwapMap L R).IsExpansionOn M where
  map_onFunction f _ := by rcases f with (f | f) | f <;> rfl
  map_onRelation r _ := by rcases r with (r | r) | r <;> rfl

/-- Recursive alternating verifier construction for an ordered `SO.PrefixSentence`. -/
private theorem exists_ordered_alternatingVerifier_aux :
    {L : Language.{u, v}} → [L.IsRelational] → {q : Bool} → {k : ℕ} →
    (Φ : SO.PrefixSentence (FO.Ordered.language L) q k) → (v : Vocabulary L) →
    ∃ (ps : List (Polynomial ℕ)) (V : (EncodedStructure × ℕ) × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd (encProd encStructure encUnary) encBits) encBool ∧
      ∀ (a : EncodedStructure) (N : ℕ), a.card ≤ N → 0 < N →
        ((v.WellFormed a ∧ ∃ hn : 2 ≤ a.card,
            letI : Fact (2 ≤ a.card) := ⟨hn⟩
            letI := v.decode a
            Φ.Realize (Fin a.card)) ↔
          Alternation q (ps.map fun p => p.eval N) fun w => V ((a, N), w) = true)
  | L, _, q, _, .nil φ, v => by
    obtain ⟨f, hf, hdec⟩ := L_subset_P (FO.Ordered.queryLanguage_mem_L v φ)
    refine ⟨[], fun p => f p.1.1, rfl, by polytime, fun a N _ _ => ?_⟩
    simp only [List.map_nil, alternation_nil]
    rw [← hdec a, FO.Ordered.queryLanguage, Set.mem_ofPred_eq]
    rfl
  | L, _, q, _, .cons (ι := ι) hfin arity ψ, v => by
    classical
    have := hfin
    let ℓ : ESO.Sentence.Layout (blockESO arity) := Classical.choice inferInstance
    let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
    let v' : Vocabulary (L.sum (ESO.varLanguage arity)) :=
      v.sum (ESO.varLanguage.vocabulary arity e)
    let ψ' : SO.PrefixSentence (FO.Ordered.language (L.sum (ESO.varLanguage arity))) (!q) _ :=
      ψ.onLHom (orderedSwapMap L (ESO.varLanguage arity))
    obtain ⟨ps', V', hps', hV'poly, hV'⟩ := exists_ordered_alternatingVerifier_aux ψ' v'
    let V := sliceBlockVerifier ℓ e V'
    refine ⟨ℓ.polynomial :: ps', V, by simp [hps'],
      computableInPolyTime_sliceBlockVerifier ℓ e hV'poly, fun a N haN hNpos => ?_⟩
    have hslice (w₁ : List Bool) (hw₁ : w₁.length = ℓ.polynomial.eval N) :
        Alternation (!q) (ps'.map fun p => p.eval N) (fun w₂ => V ((a, N), w₁ ++ w₂) = true) ↔
          ((v.WellFormed a ∧ 2 ≤ a.card) ∧
            ∀ hn : 2 ≤ a.card,
              letI : Fact (2 ≤ a.card) := ⟨hn⟩
              letI := v.decode a
              letI := ESO.varLanguage.structure (arity := arity) (ℓ.certRel a.card N w₁)
              ψ.Realize (Fin a.card)) := by
      have heq (w₂ : List Bool) :
          V ((a, N), w₁ ++ w₂) = V' ((witnessInputAt ℓ e a N w₁, N), w₂) := by
        simp only [V, sliceBlockVerifier, List.take_left' hw₁, List.drop_left' hw₁]
      simp_rw [heq]
      rw [← hV' (witnessInputAt ℓ e a N w₁) N haN hNpos, wellFormed_witnessInputAt_iff]
      have hiff (ha : v.WellFormed a) (hn : 2 ≤ a.card) :
          (letI : Fact (2 ≤ a.card) := ⟨hn⟩;
            letI : (L.sum (ESO.varLanguage arity)).Structure (Fin a.card) :=
              v'.decode (witnessInputAt ℓ e a N w₁);
            ψ'.Realize (Fin a.card)) ↔
            (letI : Fact (2 ≤ a.card) := ⟨hn⟩;
              letI := v.decode a;
              letI := ESO.varLanguage.structure (arity := arity) (ℓ.certRel a.card N w₁);
              ψ.Realize (Fin a.card)) := by
        let _ : Fact (2 ≤ a.card) := ⟨hn⟩
        let _ := v.decode a
        let _ := ESO.varLanguage.structure (arity := arity) (ℓ.certRel a.card N w₁)
        have hdec := decode_witnessInputAt v ℓ e a N w₁ ha
        have hstr : @sumStructure _ _ (Fin a.card) (v'.decode (witnessInputAt ℓ e a N w₁))
            (inferInstance : FO.Ordered.numericLanguage.Structure (Fin a.card)) =
            @sumStructure _ _ (Fin a.card)
              (@sumStructure L (ESO.varLanguage arity) (Fin a.card) (v.decode a)
                (ESO.varLanguage.structure (arity := arity) (ℓ.certRel a.card N w₁)))
              (inferInstance : FO.Ordered.numericLanguage.Structure (Fin a.card)) :=
          congrArg (fun s => @sumStructure _ _ (Fin a.card) s _) hdec
        exact (iff_of_eq (congrArg (@SO.PrefixSentence.Realize _ _ _ ψ' (Fin a.card)) hstr)).trans
          (ψ.realize_onLHom (orderedSwapMap L (ESO.varLanguage arity)) (Fin a.card))
      exact ⟨fun ⟨ha, hn, hψ⟩ => ⟨⟨ha, hn⟩, fun hn' => (hiff ha hn').1 hψ⟩,
        fun ⟨⟨ha, hn⟩, hψ⟩ => ⟨ha, hn, (hiff ha hn).2 (hψ hn)⟩⟩
    have hstep := alternation_cons_of_slice ℓ haN hNpos
      (P := fun R =>
        ∀ hn : 2 ≤ a.card,
          letI : Fact (2 ≤ a.card) := ⟨hn⟩
          letI := v.decode a
          letI := ESO.varLanguage.structure (arity := arity) R
          ψ.Realize (Fin a.card)) hslice
    refine Iff.trans ?_ hstep
    cases q
    · exact ⟨fun ⟨ha, hn, h⟩ => ⟨⟨ha, hn⟩, fun R _ => h R⟩,
        fun ⟨⟨ha, hn⟩, h⟩ => ⟨ha, hn, fun R => h R hn⟩⟩
    · exact ⟨fun ⟨ha, hn, R, hR⟩ => ⟨⟨ha, hn⟩, R, fun _ => hR⟩,
        fun ⟨⟨ha, hn⟩, R, hR⟩ => ⟨ha, hn, R, hR hn⟩⟩

private theorem ordered_encodedLanguage_mem_of_prefixSentence {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {q : Bool} {k : ℕ}
    (Φ : SO.PrefixSentence (FO.Ordered.language L) q k) :
    ∃ (ps : List (Polynomial ℕ)) (V : EncodedStructure × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd encStructure encBits) encBool ∧
      IsAlternatingVerifier encStructure q ps V
        (FO.Ordered.Query.encodedLanguage {M : FO.Ordered.Structure L | Φ.Realize M} v) := by
  obtain ⟨ps, V, hps, hVpoly, hV⟩ := exists_ordered_alternatingVerifier_aux Φ v
  refine ⟨ps, fun p => V ((p.1, (encStructure p.1).length), p.2), hps, by polytime, fun a =>
    hV a (encStructure a).length (card_le_length_encStructure a)
      (by enc_len [encStructure_apply, encStructureFields])⟩

/-- Every ordered `Σ_k^1`-definable query has its encoded language in `Σ_k^P`. -/
theorem SO.Ordered.SigmaOneDefinable.encodedLanguage_mem_SigmaP {L : Language.{u, v}}
    [L.IsRelational] (v : Vocabulary L) {k : ℕ} {K : FO.Ordered.Query L}
    (hK : SO.Ordered.SigmaOneDefinable k K) :
    K.encodedLanguage v ∈ SigmaP k encStructure := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact (Set.ext hΦ : K = {M : FO.Ordered.Structure L | Φ.Realize M}) ▸
    ordered_encodedLanguage_mem_of_prefixSentence v Φ

/-- Every ordered `Π_k^1`-definable query has its encoded language in `Π_k^P`. -/
theorem SO.Ordered.PiOneDefinable.encodedLanguage_mem_PiP {L : Language.{u, v}}
    [L.IsRelational] (v : Vocabulary L) {k : ℕ} {K : FO.Ordered.Query L}
    (hK : SO.Ordered.PiOneDefinable k K) :
    K.encodedLanguage v ∈ PiP k encStructure := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact (Set.ext hΦ : K = {M : FO.Ordered.Structure L | Φ.Realize M}) ▸
    ordered_encodedLanguage_mem_of_prefixSentence v Φ

/-- Every ordered second-order definable query has its encoded language in `PH`. -/
theorem SO.Ordered.SODefinable.encodedLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : FO.Ordered.Query L} (hK : SO.Ordered.SODefinable K) :
    K.encodedLanguage v ∈ PH encStructure := by
  obtain ⟨k, hk⟩ := (SO.Ordered.soDefinable_iff_exists_sigmaOneDefinable K).1 hK
  exact SigmaP_subset_PH k (hk.encodedLanguage_mem_SigmaP v)

end VerifierDirection

/-! ### Section 2: Arithmetic, padding, and deterministic tableau formulas on `Fin B` -/

section ArithmeticAndTableau

/-- Application of a ternary relation symbol to three free variables. -/
private def rel₃ {L' : Language.{0, 0}} {V : Type*} (r : L'.Relations 3) (u v w : V) :
    L'.Formula V :=
  Relations.formula r fun i : Fin 3 => .var (match i with | 0 => u | 1 => v | 2 => w)

private theorem realize_rel₃ {L' : Language.{0, 0}} {M : Type*} [L'.Structure M]
    {V : Type*} (env : V → M) (r : L'.Relations 3) (u v w : V) :
    (rel₃ r u v w).Realize env ↔ RelMap r ![env u, env v, env w] := by
  simp only [rel₃, Formula.Realize]
  refine iff_of_eq (congrArg (RelMap r) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- First-order sentence uniquely characterizing the addition graph `x + y = z` on `Fin B`. -/
private noncomputable def addSentence {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (addRel : L'.Relations 3) : L'.Sentence :=
  FO.closeAll (Fin 3) (FO.isZero lt 1 ⟹ (rel₃ addRel 0 1 2 ⇔ FO.varEq 2 0)) ⊓
  FO.closeAll (Fin 4) (FO.succ lt 1 2 ⟹
    (rel₃ addRel 0 2 3 ⇔
      Formula.iExs (Fin 1) (FO.succ lt (.inr 0) (.inl 3) ⊓ rel₃ addRel (.inl 0) (.inl 1) (.inr 0))))

private theorem realize_addSentence_iff {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel : L'.Relations 3} :
    (Fin B ⊨ addSentence lt addRel) ↔
      ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ) := by
  fo_simp [addSentence, realize_rel₃, FO.realize_isZero hlt, FO.realize_succ hlt]
  constructor
  · rintro ⟨hbase, hstep⟩ x y z
    obtain ⟨yv, hyv⟩ := y
    induction yv generalizing z with
    | zero =>
      have h0 := hbase ![x, ⟨0, hyv⟩, z] rfl
      simpa [Fin.ext_iff, eq_comm] using h0
    | succ yv ih =>
      have h1 : RelMap addRel ![x, ⟨yv + 1, hyv⟩, z] ↔
          ∃ w : Fin 1 → Fin B, (z : ℕ) = (w 0 : ℕ) + 1 ∧
            RelMap addRel ![x, ⟨yv, by omega⟩, w 0] :=
        hstep ![x, ⟨yv, by omega⟩, ⟨yv + 1, hyv⟩, z] rfl
      rw [h1]
      constructor
      · rintro ⟨w, hsucc, hrel⟩
        have hprev := (ih (w 0) (by omega)).1 hrel
        dsimp only at hprev ⊢
        omega
      · intro hsum
        dsimp only at hsum
        refine ⟨![⟨(x : ℕ) + yv, by omega⟩], by dsimp; omega, (ih _ (by omega)).2 rfl⟩
  · intro h
    refine ⟨fun v hv => by rw [h, hv, Nat.add_zero, Fin.ext_iff, eq_comm],
      fun v hsucc => ?_⟩
    rw [h]
    constructor
    · intro hsum
      refine ⟨![⟨(v 0 : ℕ) + (v 1 : ℕ), by omega⟩], by dsimp; omega, (h _ _ _).2 rfl⟩
    · rintro ⟨w, hsw, hrel⟩
      have hprev := (h (v 0) (v 1) (w 0)).1 hrel
      omega

/-- First-order sentence uniquely characterizing the multiplication graph `x * y = z` on `Fin B`,
given `addRel` representing `x + y = z`. -/
private noncomputable def mulSentence {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (addRel mulRel : L'.Relations 3) : L'.Sentence :=
  FO.closeAll (Fin 3) (FO.isZero lt 1 ⟹ (rel₃ mulRel 0 1 2 ⇔ FO.isZero lt 2)) ⊓
  FO.closeAll (Fin 4) (FO.succ lt 1 2 ⟹
    (rel₃ mulRel 0 2 3 ⇔
      Formula.iExs (Fin 1)
        (rel₃ mulRel (.inl 0) (.inl 1) (.inr 0) ⊓ rel₃ addRel (.inr 0) (.inl 0) (.inl 3))))

private theorem realize_mulSentence_iff {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel mulRel : L'.Relations 3}
    (hadd : ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ)) :
    (Fin B ⊨ mulSentence lt addRel mulRel) ↔
      ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ) := by
  fo_simp [mulSentence, realize_rel₃, FO.realize_isZero hlt, FO.realize_succ hlt, hadd]
  constructor
  · rintro ⟨hbase, hstep⟩ x y z
    obtain ⟨yv, hyv⟩ := y
    induction yv generalizing z with
    | zero =>
      have h0 := hbase ![x, ⟨0, hyv⟩, z] rfl
      simpa [eq_comm] using h0
    | succ yv ih =>
      have h1 : RelMap mulRel ![x, ⟨yv + 1, hyv⟩, z] ↔
          ∃ w : Fin 1 → Fin B, RelMap mulRel ![x, ⟨yv, by omega⟩, w 0] ∧
            (w 0 : ℕ) + (x : ℕ) = (z : ℕ) :=
        hstep ![x, ⟨yv, by omega⟩, ⟨yv + 1, hyv⟩, z] rfl
      rw [h1]
      constructor
      · rintro ⟨w, hmul, hsum⟩
        have hprev := (ih (w 0) (by omega)).1 hmul
        dsimp only at hprev ⊢
        rw [Nat.mul_succ]; omega
      · intro hprod
        dsimp only at hprod
        have hle : (x : ℕ) * yv ≤ (x : ℕ) * (yv + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ yv)
        refine ⟨![⟨(x : ℕ) * yv, by omega⟩], (ih _ (by omega)).2 rfl, ?_⟩
        dsimp; rw [Nat.mul_succ] at hprod; omega
  · intro h
    refine ⟨fun v hv => by rw [h, hv, Nat.mul_zero, eq_comm], fun v hsucc => ?_⟩
    rw [h]
    constructor
    · intro hprod
      have hle : (v 0 : ℕ) * (v 1 : ℕ) ≤ (v 0 : ℕ) * (v 2 : ℕ) :=
        Nat.mul_le_mul_left _ (by omega)
      refine ⟨![⟨(v 0 : ℕ) * (v 1 : ℕ), by omega⟩], (h _ _ _).2 rfl, ?_⟩
      dsimp; rw [hsucc, Nat.mul_succ] at hprod; omega
    · rintro ⟨w, hmul, hsum⟩
      have hprev := (h (v 0) (v 1) (w 0)).1 hmul
      rw [hsucc, Nat.mul_succ]; omega

/-- First-order formula expressing `(vX : ℕ) = c` on `Fin B` for a fixed constant `c < B`. -/
private noncomputable def constEqFormula {L' : Language.{0, 0}} (lt : L'.Relations 2) :
    (c : ℕ) → {V : Type*} → V → L'.Formula V
  | 0, _, vX => FO.isZero lt vX
  | c + 1, _, vX =>
    Formula.iExs (Fin 1) (constEqFormula lt c (.inr 0) ⊓ FO.succ lt (.inr 0) (.inl vX))

private theorem realize_constEqFormula {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1) :
    ∀ {c : ℕ}, c < B → ∀ {V : Type*} (env : V → Fin B) (vX : V),
      (constEqFormula lt c vX).Realize env ↔ (env vX : ℕ) = c
  | 0, _, _, env, vX => FO.realize_isZero hlt env vX
  | c + 1, hc, _, env, vX => by
    fo_simp [constEqFormula, FO.realize_succ hlt]
    constructor
    · rintro ⟨w, hprev, hsucc⟩
      have hc' := (realize_constEqFormula hlt (by omega) (Sum.elim env w) (.inr 0)).1 hprev
      simp only [Sum.elim_inr] at hc'
      omega
    · intro hval
      refine ⟨![⟨c, by omega⟩],
        (realize_constEqFormula hlt (by omega) (Sum.elim env ![⟨c, by omega⟩]) (.inr 0)).2 rfl,
        by simpa using hval⟩

/-- First-order formula expressing `(vY : ℕ) = (vX : ℕ) ^ D` on `Fin B`. -/
private noncomputable def powFormula {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (mulRel : L'.Relations 3) :
    (D : ℕ) → {V : Type*} → V → V → L'.Formula V
  | 0, _, _, vY => constEqFormula lt 1 vY
  | D + 1, _, vX, vY =>
    Formula.iExs (Fin 1)
      (powFormula lt mulRel D (.inl vX) (.inr 0) ⊓ rel₃ mulRel (.inr 0) (.inl vX) (.inl vY))

private theorem realize_powFormula {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {mulRel : L'.Relations 3}
    (hmul : ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ))
    (hB1 : 1 < B) :
    ∀ {D : ℕ} {V : Type*} (env : V → Fin B) (vX vY : V),
      1 ≤ (env vX : ℕ) → (env vX : ℕ) ^ D < B →
      ((powFormula lt mulRel D vX vY).Realize env ↔ (env vY : ℕ) = (env vX : ℕ) ^ D)
  | 0, _, env, _, vY, _, _ => by
    simpa only [powFormula, pow_zero] using realize_constEqFormula hlt hB1 env vY
  | D + 1, _, env, vX, vY, hx1, hxpow => by
    have hxD : (env vX : ℕ) ^ D < B :=
      (Nat.pow_le_pow_right hx1 (Nat.le_succ D)).trans_lt hxpow
    fo_simp [powFormula, realize_rel₃, hmul]
    constructor
    · rintro ⟨w, hprev, hprod⟩
      have hw := (realize_powFormula hlt hmul hB1 (Sum.elim env w) (.inl vX) (.inr 0) hx1 hxD).1
        hprev
      simp only [Sum.elim_inl, Sum.elim_inr] at hw
      rw [pow_succ, ← hw, hprod]
    · intro hy
      refine ⟨![⟨(env vX : ℕ) ^ D, hxD⟩],
        (realize_powFormula hlt hmul hB1 (Sum.elim env ![⟨(env vX : ℕ) ^ D, hxD⟩])
          (.inl vX) (.inr 0) hx1 hxD).2 rfl, ?_⟩
      simp only [Matrix.cons_val_fin_one, ← pow_succ, hy]

/-- First-order sentence forcing `endPos` to hold solely of `uLen + k * uLen ^ D`. -/
private noncomputable def fixedEndPosSentence {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (addRel mulRel : L'.Relations 3)
    (uLen endPos : L'.Relations 1) (k D : ℕ) : L'.Sentence :=
  FO.closeAll (Fin 1) (
    FO.rel₁ endPos 0 ⇔
      Formula.iExs (Fin 4) (
        FO.rel₁ uLen (.inr 0) ⊓
        powFormula lt mulRel D (.inr 0) (.inr 1) ⊓
        constEqFormula lt k (.inr 2) ⊓
        rel₃ mulRel (.inr 2) (.inr 1) (.inr 3) ⊓
        rel₃ addRel (.inr 0) (.inr 3) (.inl 0)))

private theorem realize_fixedEndPosSentence_iff {L' : Language.{0, 0}} {B : ℕ}
    [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel mulRel : L'.Relations 3}
    (hadd : ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ))
    (hmul : ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ))
    {uLen endPos : L'.Relations 1} {uL k D : ℕ}
    (hB1 : 1 < B) (hu1 : 1 ≤ uL) (hk1 : 1 ≤ k) (hkB : k < B)
    (hbound : uL + k * uL ^ D < B)
    (huLen : ∀ z : Fin B, RelMap uLen ![z] ↔ (z : ℕ) = uL) :
    (Fin B ⊨ fixedEndPosSentence lt addRel mulRel uLen endPos k D) ↔
      ∀ z : Fin B, RelMap endPos ![z] ↔ (z : ℕ) = uL + k * uL ^ D := by
  have huL_pow_lt : uL ^ D < B := by
    have : uL ^ D ≤ k * uL ^ D := Nat.le_mul_of_pos_left _ (by omega)
    omega
  fo_simp [fixedEndPosSentence, realize_rel₃, hadd, hmul, huLen]
  have hrhs (z : Fin 1 → Fin B) :
      (∃ w : Fin 4 → Fin B,
        ((((w 0 : ℕ) = uL ∧
            (powFormula lt mulRel D (.inr 0) (.inr 1)).Realize (Sum.elim z w)) ∧
          (constEqFormula lt k (.inr 2)).Realize (Sum.elim z w)) ∧
          (w 2 : ℕ) * (w 1 : ℕ) = (w 3 : ℕ)) ∧
        (w 0 : ℕ) + (w 3 : ℕ) = (z 0 : ℕ)) ↔
        (z 0 : ℕ) = uL + k * uL ^ D := by
    constructor
    · rintro ⟨w, ⟨⟨⟨⟨hu, hpow⟩, hck⟩, hkl⟩, hsum⟩⟩
      have hpow' := (realize_powFormula hlt hmul hB1 (Sum.elim z w) (.inr 0) (.inr 1)
        (by simpa [hu] using hu1) (by simpa [hu] using huL_pow_lt)).1 hpow
      have hck' := (realize_constEqFormula hlt hkB (Sum.elim z w) (.inr 2)).1 hck
      simp only [Sum.elim_inr] at hpow' hck'
      rw [← hsum, hu, ← hkl, hck', hpow', hu]
    · intro hz
      let w : Fin 4 → Fin B :=
        ![⟨uL, by omega⟩, ⟨uL ^ D, huL_pow_lt⟩, ⟨k, hkB⟩, ⟨k * uL ^ D, by omega⟩]
      refine ⟨w, ⟨⟨⟨⟨rfl, ?_⟩, ?_⟩, rfl⟩, by simpa [w] using hz.symm⟩⟩
      · exact (realize_powFormula hlt hmul hB1 (Sum.elim z w) (.inr 0) (.inr 1)
          (by simpa [w] using hu1) (by simpa [w] using huL_pow_lt)).2 rfl
      · exact (realize_constEqFormula hlt hkB (Sum.elim z w) (.inr 2)).2 rfl
  exact ⟨fun h z => (h ![z]).trans (hrhs ![z]), fun h v => (h (v 0)).trans (hrhs v).symm⟩

/-- First-order sentence forcing `certBit` on `(uLen, uLen + k * uLen ^ D]` to hold the
concatenation of the `k` length-`uLen ^ D` bit strings read from `W 0, …, W (k - 1)`. -/
private noncomputable def certBitMatchSentence {L' : Language.{0, 0}} {k : ℕ}
    (lt : L'.Relations 2) (addRel mulRel : L'.Relations 3)
    (uLen certBit : L'.Relations 1) (W : Fin k → L'.Relations 1) (D : ℕ) : L'.Sentence :=
  Formula.iInf fun j : Fin k =>
    FO.closeAll (Fin 7) (
      (FO.rel₁ uLen 0 ⊓
        powFormula lt mulRel D 0 1 ⊓
        constEqFormula lt j.val 2 ⊓
        rel₃ mulRel 2 1 3 ⊓
        rel₃ addRel 0 3 4 ⊓
        FO.succ lt 4 5 ⊓
        FO.lt lt 6 1) ⟹
      Formula.iAlls (Fin 1) (
        rel₃ addRel (.inl 5) (.inl 6) (.inr 0) ⟹
          (FO.rel₁ certBit (.inr 0) ⇔ FO.rel₁ (W j) (.inl 6))))

/-! #### List-flattening helpers for uniform-width blocks -/

private theorem length_flatten_finRange {k L : ℕ} (f : Fin k → List Bool)
    (hf : ∀ i, (f i).length = L) :
    ((List.finRange k).map f).flatten.length = k * L := by
  rw [List.length_flatten, List.map_map]
  have hmap : ((List.finRange k).map (fun i => (f i).length)) = List.replicate k L := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [hf]
  rw [show (List.length ∘ f) = fun i => (f i).length from rfl, hmap, List.sum_replicate,
    smul_eq_mul]

private theorem getElem?_flatten_finRange {k L : ℕ} (f : Fin k → List Bool)
    (hf : ∀ i, (f i).length = L) (j : Fin k) {t : ℕ} (ht : t < L) :
    ((List.finRange k).map f).flatten[j.val * L + t]? = (f j)[t]? := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.map_map]
    have hpre_len : ((List.finRange k).map (f ∘ Fin.castSucc)).flatten.length = k * L :=
      length_flatten_finRange (f ∘ Fin.castSucc) (fun i => hf i.castSucc)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.val_last]
      rw [List.getElem?_append_right (by omega), hpre_len, Nat.add_sub_cancel_left]
    · simp only [Fin.val_castSucc]
      have hlt : i.val * L + t < k * L := by
        calc i.val * L + t < i.val * L + L := Nat.add_lt_add_left ht _
          _ = (i.val + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ k * L := Nat.mul_le_mul_right L i.isLt
      rw [List.getElem?_append_left (by omega)]
      exact ih (f ∘ Fin.castSucc) (fun m => hf m.castSucc) i

private theorem drop_take_flatten_finRange {k L : ℕ} (f : Fin k → List Bool)
    (hf : ∀ i, (f i).length = L) (j : Fin k) {m : ℕ} (hm : m ≤ L) :
    (((List.finRange k).map f).flatten.drop (j.val * L)).take m = (f j).take m := by
  have hlen_flat := length_flatten_finRange f hf
  have hbound : j.val * L + m ≤ k * L := by
    calc j.val * L + m ≤ j.val * L + L := Nat.add_le_add_left hm _
      _ = (j.val + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ k * L := Nat.mul_le_mul_right L j.isLt
  have hlen1 : ((((List.finRange k).map f).flatten.drop (j.val * L)).take m).length = m := by
    rw [List.length_take, List.length_drop, hlen_flat]
    omega
  have hlen2 : ((f j).take m).length = m := by
    rw [List.length_take, hf j]
    omega
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun t ht₁ ht₂ => ?_
  have ht_m : t < m := by omega
  have ht_L : t < L := ht_m.trans_le hm
  rw [← Option.some_inj, ← List.getElem?_eq_getElem ht₁, ← List.getElem?_eq_getElem ht₂,
    List.getElem?_take_of_lt ht_m, List.getElem?_drop,
    getElem?_flatten_finRange f hf j ht_L, List.getElem?_take_of_lt ht_m]

/-- Read a length-`m` bit string from a unary predicate on `Fin B`. -/
private noncomputable def wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) (m : ℕ) : List Bool :=
  (List.range m).map fun t => by
    classical
    exact decide (∃ h : t < B, ![⟨t, h⟩] ∈ S)

private theorem length_wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) (m : ℕ) :
    (wordOfUnary S m).length = m := by
  simp [wordOfUnary]

private theorem getElem?_wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) {m t : ℕ}
    (ht : t < m) (htB : t < B) :
    (wordOfUnary S m)[t]? = some true ↔ ![⟨t, htB⟩] ∈ S := by
  classical
  simp only [wordOfUnary, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.some.injEq, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨htB, h⟩⟩

private theorem take_wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) {m L : ℕ} (hm : m ≤ L) :
    (wordOfUnary S L).take m = wordOfUnary S m := by
  refine List.ext_getElem (by simp [wordOfUnary]; omega) fun t ht₁ _ => ?_
  simp [wordOfUnary, List.getElem_take]

private theorem exists_unary_of_word {B m : ℕ} (hmB : m ≤ B) (w : List Bool) (hw : w.length = m) :
    ∃ S : Set (Fin 1 → Fin B), wordOfUnary S m = w := by
  refine ⟨{x | w[(x 0 : ℕ)]? = some true}, ?_⟩
  refine List.ext_getElem (by rw [length_wordOfUnary, hw]) fun t ht₁ ht₂ => ?_
  have ht : t < m := by rwa [length_wordOfUnary] at ht₁
  have htB : t < B := ht.trans_le hmB
  refine Bool.eq_iff_iff.2 ?_
  rw [← Option.some_inj, ← List.getElem?_eq_getElem ht₁, getElem?_wordOfUnary _ ht htB]
  change w[t]? = some true ↔ w[t] = true
  rw [List.getElem?_eq_getElem ht₂, Option.some.injEq]

/-- Concatenation of `k` uniform length-`L` bit blocks read from unary predicates `W`. -/
private noncomputable def packedWord {B k : ℕ} (W : Fin k → Set (Fin 1 → Fin B)) (L : ℕ) :
    List Bool :=
  ((List.finRange k).map fun j => wordOfUnary (W j) L).flatten

private theorem length_packedWord {B k : ℕ} (W : Fin k → Set (Fin 1 → Fin B)) (L : ℕ) :
    (packedWord W L).length = k * L :=
  length_flatten_finRange _ fun j => length_wordOfUnary (W j) L

private theorem realize_certBitMatchSentence_iff {L' : Language.{0, 0}} {B k : ℕ}
    [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel mulRel : L'.Relations 3}
    (hadd : ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ))
    (hmul : ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ))
    {uLen certBit : L'.Relations 1} {W : Fin k → L'.Relations 1} {uL D : ℕ}
    (hB1 : 1 < B) (hu1 : 1 ≤ uL) (hk1 : 1 ≤ k) (hkB : k < B)
    (hbound : uL + k * uL ^ D + 1 < B)
    (huLen : ∀ z : Fin B, RelMap uLen ![z] ↔ (z : ℕ) = uL) :
    (Fin B ⊨ certBitMatchSentence lt addRel mulRel uLen certBit W D) ↔
      ∀ p : Fin B, uL < (p : ℕ) → (p : ℕ) ≤ uL + k * uL ^ D →
        (RelMap certBit ![p] ↔
          (packedWord (fun j => {x : Fin 1 → Fin B | RelMap (W j) x})
            (uL ^ D))[(p : ℕ) - 1 - uL]? = some true) := by
  let L := uL ^ D
  have hL : L = uL ^ D := rfl
  have hLpos : 0 < L := Nat.pow_pos (by omega)
  have hboundL : uL + k * L + 1 < B := hbound
  have hLB : L < B := by
    have : L ≤ k * L := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [certBitMatchSentence, Sentence.Realize, Formula.realize_iInf]
  change (∀ j : Fin k, Fin B ⊨ FO.closeAll (Fin 7) _) ↔ _
  fo_simp [realize_rel₃, hadd, hmul, huLen, FO.realize_succ hlt, FO.realize_lt hlt, Fin.lt_def]
  constructor
  · intro h p hlo hhi
    let idx := (p : ℕ) - 1 - uL
    have hidx_lt : idx < k * L := by rw [hL]; omega
    have hj_lt : idx / L < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let j : Fin k := ⟨idx / L, hj_lt⟩
    let t := idx % L
    have ht_lt : t < L := Nat.mod_lt idx hLpos
    have hidx_eq : j.val * L + t = idx := by
      simpa [j, t, Nat.mul_comm] using Nat.div_add_mod idx L
    have hp_eq : uL + j.val * L + 1 + t = (p : ℕ) := by omega
    have hjl_lt : j.val * L < B := by
      have : j.val * L ≤ k * L := Nat.mul_le_mul_right L (le_of_lt j.isLt)
      omega
    let v : Fin 7 → Fin B :=
      ![⟨uL, by omega⟩, ⟨L, hLB⟩, ⟨j.val, by omega⟩, ⟨j.val * L, hjl_lt⟩,
        ⟨uL + j.val * L, by omega⟩, ⟨uL + j.val * L + 1, by omega⟩, ⟨t, by omega⟩]
    have hpow : (powFormula lt mulRel D (0 : Fin 7) 1).Realize v :=
      (realize_powFormula hlt hmul hB1 v 0 1
        (by simpa [v] using hu1) (by simpa [v] using hLB)).2 rfl
    have hcj : (constEqFormula lt j.val (2 : Fin 7)).Realize v :=
      (realize_constEqFormula hlt (by omega) v 2).2 rfl
    have hmatch := h j v ⟨⟨⟨⟨⟨⟨rfl, hpow⟩, hcj⟩, rfl⟩, rfl⟩, rfl⟩, ht_lt⟩ ![p] hp_eq
    simp only [Matrix.cons_val_zero] at hmatch
    rw [hmatch]
    have hget := getElem?_flatten_finRange
      (fun m : Fin k => wordOfUnary {x : Fin 1 → Fin B | RelMap (W m) x} L)
      (fun m => length_wordOfUnary _ L) j ht_lt
    let xs := ((List.finRange k).map fun m =>
      wordOfUnary {x : Fin 1 → Fin B | RelMap (W m) x} L).flatten
    change RelMap (W j) ![(⟨t, by omega⟩ : Fin B)] ↔ xs[idx]? = some true
    rw [← hidx_eq, hget, getElem?_wordOfUnary _ ht_lt (by omega)]
    rfl
  · intro h j v ⟨⟨⟨⟨⟨⟨hu, hpow⟩, hcj⟩, hjl⟩, hu_jl⟩, hbase⟩, ht⟩ p hp
    have hpow' := (realize_powFormula hlt hmul hB1 v 0 1
      (by simpa [hu] using hu1) (by simpa [hu] using hLB)).1 hpow
    have hcj' := (realize_constEqFormula hlt (by omega) v 2).1 hcj
    have hv1 : (v 1 : ℕ) = L := by rw [hpow', hu]
    have hv3 : (v 3 : ℕ) = j.val * L := by rw [← hjl, hcj', hv1]
    have hv4 : (v 4 : ℕ) = uL + j.val * L := by rw [← hu_jl, hu, hv3]
    have hv5 : (v 5 : ℕ) = uL + j.val * L + 1 := by rw [hbase, hv4]
    have ht_lt : (v 6 : ℕ) < L := by omega
    have hp_val : (p 0 : ℕ) = uL + j.val * L + 1 + (v 6 : ℕ) := by rw [← hp, hv5]
    have hj_bound : j.val * L + (v 6 : ℕ) < k * L := by
      calc j.val * L + (v 6 : ℕ) < j.val * L + L := Nat.add_lt_add_left ht_lt _
        _ = (j.val + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ k * L := Nat.mul_le_mul_right L j.isLt
    rw [h (p 0) (by omega) (by rw [← hL]; omega)]
    have hsub : (p 0 : ℕ) - 1 - uL = j.val * L + (v 6 : ℕ) := by omega
    rw [hsub]
    have hget := getElem?_flatten_finRange
      (fun m : Fin k => wordOfUnary {x : Fin 1 → Fin B | RelMap (W m) x} L)
      (fun m => length_wordOfUnary _ L) j ht_lt
    let xs := ((List.finRange k).map fun m =>
      wordOfUnary {x : Fin 1 → Fin B | RelMap (W m) x} L).flatten
    change xs[j.val * L + (v 6 : ℕ)]? = some true ↔ RelMap (W j) ![v 6]
    rw [hget, getElem?_wordOfUnary _ ht_lt (v 6).isLt]
    rfl

end ArithmeticAndTableau

/-! ### Section 3: Exact-level `PH` power sentence and Stockmeyer converse -/

section ConverseDirection

open ComputableInPolyTime

/-- Language obtained by adjoining `r` unary witness relation symbols to `L₀`. -/
private def witnessStack (L₀ : Language.{0, 0}) : ℕ → Language.{0, 0}
  | 0 => L₀
  | r + 1 => (witnessStack L₀ r).sum (ESO.varLanguage (fun _ : Unit => 1))

private def liftWitnessStack (L₀ : Language.{0, 0}) : (r : ℕ) → L₀ →ᴸ witnessStack L₀ r
  | 0 => LHom.id L₀
  | r + 1 => LHom.sumInl.comp (liftWitnessStack L₀ r)

private def witnessStackSym (L₀ : Language.{0, 0}) :
    {r : ℕ} → Fin r → (witnessStack L₀ r).Relations 1
  | r + 1, j =>
    if h : j.val < r then Sum.inl (witnessStackSym L₀ ⟨j.val, h⟩) else Sum.inr ⟨(), rfl⟩

@[instance_reducible]
private def witnessStackStructure {L₀ : Language.{0, 0}} {M : Type} [s : L₀.Structure M] :
    {r : ℕ} → (Fin r → Set (Fin 1 → M)) → (witnessStack L₀ r).Structure M
  | 0, _ => s
  | r + 1, W =>
    @sumStructure _ _ M (witnessStackStructure (fun i => W i.castSucc))
      (ESO.varLanguage.structure (fun _ : Unit => W (Fin.last r)))

private theorem liftWitnessStack_isExpansionOn {L₀ : Language.{0, 0}} {M : Type}
    [s : L₀.Structure M] :
    ∀ {r : ℕ} (W : Fin r → Set (Fin 1 → M)),
      @LHom.IsExpansionOn _ _ (liftWitnessStack L₀ r) M s (witnessStackStructure W)
  | 0, _ => @LHom.id_isExpansionOn _ M s
  | _ + 1, W =>
    have ih := liftWitnessStack_isExpansionOn (L₀ := L₀) (fun i => W i.castSucc)
    @LHom.IsExpansionOn.mk _ _ _ M s (witnessStackStructure W)
      (fun f x => ih.map_onFunction f x)
      (fun r x => ih.map_onRelation r x)

private theorem relMap_witnessStackSym {L₀ : Language.{0, 0}} {M : Type} [L₀.Structure M] :
    ∀ {r : ℕ} (W : Fin r → Set (Fin 1 → M)) (j : Fin r) (x : Fin 1 → M),
      (witnessStackStructure W).RelMap (witnessStackSym L₀ j) x ↔ x ∈ W j
  | r + 1, W, j, x => by
    by_cases h : j.val < r
    · simp only [witnessStackSym, h, ↓reduceDIte]
      have hW : W j = W (⟨j.val, h⟩ : Fin r).castSucc := congrArg W (Fin.ext rfl)
      rw [hW]
      exact relMap_witnessStackSym (fun m => W m.castSucc) ⟨j.val, h⟩ x
    · simp only [witnessStackSym, h, ↓reduceDIte]
      have hj : j = Fin.last r := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      have hW : W j = W (Fin.last r) := congrArg W hj
      rw [hW]
      rfl

/-- Auxiliary relation variables co-quantified in the innermost block `k` together with the final
witness relation `W_k`. -/
private abbrev AuxVar (count m : ℕ) (State : Type) : Type :=
  Bool ⊕ Vocabulary.LayoutVar count ⊕ (Unit ⊕ Unit) ⊕ FO.TableauVar m State

private def auxArity (count m : ℕ) (State : Type) : AuxVar count m State → ℕ
  | .inl _ => 1
  | .inr (.inl l) => Vocabulary.layoutArity count l
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr t)) => FO.tableauArity m State t

/-- The variable family of the innermost block: the final unary witness `W_k` plus `AuxVar`. -/
private abbrev LastVar (count m : ℕ) (State : Type) : Type :=
  Unit ⊕ AuxVar count m State

private def lastArity (count m : ℕ) (State : Type) : LastVar count m State → ℕ :=
  Sum.elim (fun _ => 1) (auxArity count m State)

section PowerPHSentence

variable {L : Language.{u, v}} (v : Vocabulary L) {m : ℕ} {State : Type}

/-- Matrix language of the innermost block after `k` outer witness relations. -/
private abbrev phMatrixLanguage (k : ℕ) : Language.{0, 0} :=
  (witnessStack v.powerLanguage k).sum (ESO.varLanguage (lastArity v.count m State))

private def phLt (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 2 :=
  Sum.inl ((liftWitnessStack v.powerLanguage k).onRelation v.powerLt)

private def phULen (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 1 :=
  Sum.inr ⟨.inr (.inl true), rfl⟩

private def phUBit (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 1 :=
  Sum.inr ⟨.inr (.inl false), rfl⟩

private def phAdd (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 3 :=
  Sum.inr ⟨.inr (.inr (.inr (.inl (.inl ())))), rfl⟩

private def phMul (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 3 :=
  Sum.inr ⟨.inr (.inr (.inr (.inl (.inr ())))), rfl⟩

private def phWitnessSym (k : ℕ) (j : Fin (k + 1)) :
    (phMatrixLanguage v (m := m) (State := State) k).Relations 1 :=
  if h : j.val < k then Sum.inl (witnessStackSym v.powerLanguage ⟨j.val, h⟩)
  else Sum.inr ⟨.inl (), rfl⟩

/-- Homomorphism embedding `v.layoutMatrixLanguage` into `phMatrixLanguage`. -/
private def layoutToPH (k : ℕ) :
    v.layoutMatrixLanguage →ᴸ phMatrixLanguage v (m := m) (State := State) k where
  onFunction _ f := by rcases f with (f | f) | f <;> exact isEmptyElim f
  onRelation _ r := match r with
    | .inl (.inl r) => Sum.inl ((liftWitnessStack v.powerLanguage k).onRelation r)
    | .inl (.inr r) => Sum.inr ⟨.inr (.inl r.val), r.property⟩
    | .inr r => Sum.inr ⟨.inr (.inr (.inl r.val)), r.property⟩

/-- `FO.TableauRels` bundle inside `phMatrixLanguage`. -/
private def phTableauRels (k : ℕ) :
    FO.TableauRels (phMatrixLanguage v (m := m) (State := State) k) m State where
  lt := phLt v k
  uLen := phULen v k
  uBit := phUBit v k
  endPos := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inl ()))))), rfl⟩
  certBit := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inr (.inl ())))))), rfl⟩
  state q := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl q))))))), rfl⟩
  out o := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr o))))))), rfl⟩
  inPos := Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inl ()))))), rfl⟩
  headPos i := Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))), rfl⟩
  headNeg i := Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))), rfl⟩
  cellPos i s :=
    Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, s))))))))), rfl⟩
  cellNeg i s :=
    Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, s))))))))), rfl⟩

private theorem layoutToPH_isExpansionOn {a : EncodedStructure} {B k : ℕ}
    (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B)) :
    @LHom.IsExpansionOn _ _ (layoutToPH v (m := m) (State := State) k) (Fin B)
      (@sumStructure _ _ (Fin B)
        (@sumStructure _ _ (Fin B) (v.powerStructure a B)
          (ESO.varLanguage.structure (arity := fun _ : Bool => 1)
            (fun b => R_last (.inr (.inl b)))))
        (ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count)
          (fun l => R_last (.inr (.inr (.inl l))))))
      (@sumStructure _ _ (Fin B)
        (@witnessStackStructure _ _ (v.powerStructure a B) _ W_prev)
        (ESO.varLanguage.structure R_last)) := by
  have hexp := @liftWitnessStack_isExpansionOn _ _ (v.powerStructure a B) _ W_prev
  refine @LHom.IsExpansionOn.mk v.layoutMatrixLanguage (phMatrixLanguage v k)
    (layoutToPH v k) (Fin B)
    (@sumStructure _ _ (Fin B)
      (@sumStructure _ _ (Fin B) (v.powerStructure a B)
        (ESO.varLanguage.structure (arity := fun _ : Bool => 1)
          (fun b => R_last (.inr (.inl b)))))
      (ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count)
        (fun l => R_last (.inr (.inr (.inl l))))))
    (@sumStructure _ _ (Fin B)
      (@witnessStackStructure _ _ (v.powerStructure a B) _ W_prev)
      (ESO.varLanguage.structure R_last))
    (fun f _ => by rcases f with (f | f) | f <;> exact isEmptyElim f)
    (fun r x => ?_)
  rcases r with (r | r) | r
  · exact hexp.map_onRelation r x
  · rfl
  · rfl

/-- Relating `phWitnessSym` to `Fin.snoc W_prev (R_last (.inl ()))` across the witness stack. -/
private theorem relMap_phWitnessSym {B k : ℕ}
    (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B))
    [v.powerLanguage.Structure (Fin B)] (j : Fin (k + 1)) (x : Fin 1 → Fin B) :
    letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    letI := ESO.varLanguage.structure R_last
    RelMap (phWitnessSym v (m := m) (State := State) k j) x ↔
      x ∈ (Fin.snoc W_prev (R_last (.inl ())) : Fin (k + 1) → Set (Fin 1 → Fin B)) j := by
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev (R_last (.inl ()))
  by_cases h : j.val < k
  · simp only [phWitnessSym, h, ↓reduceDIte]
    have hW : W j = W_prev ⟨j.val, h⟩ := by simp [W, Fin.snoc, h]; rfl
    change RelMap _ x ↔ x ∈ W j
    rw [hW]
    exact relMap_witnessStackSym W_prev ⟨j.val, h⟩ x
  · simp only [phWitnessSym, h, ↓reduceDIte]
    have hW : W j = R_last (.inl ()) := by simp [W, Fin.snoc, h]; rfl
    change RelMap _ x ↔ x ∈ W j
    rw [hW]
    rfl

private theorem setOf_relMap_phWitnessSym {B k : ℕ}
    (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B))
    [v.powerLanguage.Structure (Fin B)] :
    letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    letI := ESO.varLanguage.structure R_last
    (fun j : Fin (k + 1) => {x : Fin 1 → Fin B |
      RelMap (phWitnessSym v (m := m) (State := State) k j) x}) =
      (Fin.snoc W_prev (R_last (.inl ())) : Fin (k + 1) → Set (Fin 1 → Fin B)) :=
  funext fun j => Set.ext fun x => relMap_phWitnessSym v W_prev R_last j x

variable [Fintype State] [DecidableEq State] (tm : MultiTapeTM m Bool State)

/-- First-order validity matrix asserting that the auxiliary relations form a valid layout of
`frame (encStructure a)`, exact `+` and `*` graphs on `Fin B`, the exact certificate end position
and bit match with `W_0, …, W_k`, and a valid deterministic computation tableau of `tm`. -/
private noncomputable def phValidMatrix (k D : ℕ) :
    (phMatrixLanguage v (m := m) (State := State) k).Sentence :=
  let r := phTableauRels v (m := m) (State := State) k
  (layoutToPH v k).onSentence v.layoutMatrix ⊓
  addSentence (phLt v k) (phAdd v k) ⊓
  mulSentence (phLt v k) (phAdd v k) (phMul v k) ⊓
  fixedEndPosSentence (phLt v k) (phAdd v k) (phMul v k) (phULen v k) r.endPos (k + 1) D ⊓
  certBitMatchSentence (phLt v k) (phAdd v k) (phMul v k) (phULen v k) r.certBit
    (phWitnessSym v k) D ⊓
  FO.initSentence r tm ⊓
  FO.stepSentence r tm

/-- First-order acceptance matrix checking halting with output `[true]` at time `B - 1`. -/
private noncomputable def phAcceptMatrix (k : ℕ) :
    (phMatrixLanguage v (m := m) (State := State) k).Sentence :=
  FO.acceptSentence (phTableauRels v (m := m) (State := State) k)

/-- Exact deterministic soundness of `phValidMatrix`: any auxiliary assignment satisfying
`phValidMatrix` makes `phAcceptMatrix` agree with `tm` accepting `u ++ packedWord W L` within
`B - 1` steps. -/
private theorem realize_phAccept_iff_of_valid {a : EncodedStructure} (ha : v.WellFormed a)
    {B k D : ℕ} (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B))
    (hkB : k + 1 < B)
    (hbound : (delimit (encStructure a)).length +
      (k + 1) * (delimit (encStructure a)).length ^ D + 1 < B)
    (hvalid :
      letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure R_last;
      Fin B ⊨ phValidMatrix v tm k D) :
    let u := delimit (encStructure a);
    let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev (R_last (.inl ()));
    let w := packedWord W (u.length ^ D);
    (letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure R_last;
      Fin B ⊨ phAcceptMatrix v (m := m) (State := State) k) ↔
      (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).state = none ∧
      (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).output = [true] := by
  let u := delimit (encStructure a)
  let L_len := u.length ^ D
  let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev (R_last (.inl ()))
  let w := packedWord W L_len
  let _ := v.powerStructure a B
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  have hu1 : 1 ≤ u.length := by enc_len [u]
  have hB1 : 1 < B := by omega
  have hlt : ∀ x : Fin 2 → Fin B, RelMap (phLt v (m := m) (State := State) k) x ↔ x 0 < x 1 := by
    intro x
    have hexp := liftWitnessStack_isExpansionOn (L₀ := v.powerLanguage) W_prev
    exact iff_of_eq (hexp.map_onRelation v.powerLt x)
  simp only [phValidMatrix, Sentence.realize_inf] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨hlay, hadd⟩, hmul⟩, hend⟩, hcert⟩, hinit⟩, hstep⟩
  -- 1. Extract layout soundness via `v.realize_layoutESOSentence`
  have ⟨huLen, huBit⟩ :
      (∀ z : Fin B, ![z] ∈ R_last (.inr (.inl true)) ↔ (z : ℕ) = u.length) ∧
      (∀ p : Fin B, (p : ℕ) < u.length →
        (![p] ∈ R_last (.inr (.inl false)) ↔ u[(p : ℕ)]? = some true)) := by
    let I_in : ∀ b : Bool, Set (Fin ((fun _ : Bool => 1) b) → Fin B) :=
      fun b => R_last (.inr (.inl b))
    let R_lay : ∀ l : Vocabulary.LayoutVar v.count,
        Set (Fin (Vocabulary.layoutArity v.count l) → Fin B) :=
      fun l => R_last (.inr (.inr (.inl l)))
    have hlay' :
        letI := ESO.varLanguage.structure (arity := fun _ : Bool => 1) I_in
        letI := ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count) R_lay
        v.layoutMatrix.Realize (Fin B) := by
      let _ := ESO.varLanguage.structure (arity := fun _ : Bool => 1) I_in
      let _ := ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count) R_lay
      exact (@LHom.realize_onSentence _ _ (Fin B) _ _ (layoutToPH v k)
        (layoutToPH_isExpansionOn v W_prev R_last) v.layoutMatrix).1 hlay
    exact (v.realize_layoutESOSentence ha (by omega) I_in).1 ⟨R_lay, hlay'⟩
  -- 2. Arithmetic soundness
  have hadd' := (realize_addSentence_iff hlt).1 hadd
  have hmul' := (realize_mulSentence_iff hlt hadd').1 hmul
  -- 3. End position and certBit soundness
  have hbound_u : u.length + (k + 1) * u.length ^ D + 1 < B := hbound
  have hend' := (realize_fixedEndPosSentence_iff hlt hadd' hmul' hB1 hu1 (by omega : 1 ≤ k + 1) hkB
    (by omega) huLen).1 hend
  have hcert' := (realize_certBitMatchSentence_iff hlt hadd' hmul' hB1 hu1 (by omega : 1 ≤ k + 1)
    hkB hbound_u huLen).1 hcert
  rw [setOf_relMap_phWitnessSym v W_prev R_last] at hcert'
  have hwlen : w.length = (k + 1) * L_len := length_packedWord W L_len
  let r := phTableauRels v (m := m) (State := State) k
  have hI : r.EncodesInput B u w :=
    ⟨by rw [hwlen]; exact hbound_u, huLen, huBit,
      fun z => by rw [hwlen]; exact hend' z,
      fun p hlo hhi => hcert' p hlo (by rwa [← hwlen])⟩
  -- 4. Step induction on `tm`
  have hAgrees (n : ℕ) (hn : n < B) :
      r.AgreesAt (tm.runFrom (tm.initCfg (u ++ w)) n) ⟨n, hn⟩ := by
    induction n with
    | zero => simpa [runFrom] using (FO.realize_initSentence hlt hB1).1 hinit
    | succ n ih => exact FO.agreesAt_step_of_realize_stepSentence tm hlt hI hstep hn (ih (by omega))
  exact FO.realize_acceptSentence_iff_of_agreesAt (by omega) hlt (hAgrees (B - 1) (by omega))

/-- Always-exists completeness of `phValidMatrix`: for every choice of witnesses `W`, there exists
an auxiliary assignment `R_aux` making `phValidMatrix` hold (regardless of acceptance). -/
private theorem exists_valid_phAux {a : EncodedStructure} (ha : v.WellFormed a)
    {B k D : ℕ} (W_prev : Fin k → Set (Fin 1 → Fin B)) (W_last : Set (Fin 1 → Fin B))
    (hkB : k + 1 < B)
    (hbound : (delimit (encStructure a)).length +
      (k + 1) * (delimit (encStructure a)).length ^ D + 1 < B) :
    ∃ R_aux : ∀ idx : AuxVar v.count m State, Set (Fin (auxArity v.count m State idx) → Fin B),
      letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure (arity := lastArity v.count m State)
        (Sum.rec (fun _ => W_last) R_aux);
      Fin B ⊨ phValidMatrix v tm k D := by
  let u := delimit (encStructure a)
  let L_len := u.length ^ D
  let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev W_last
  let w := packedWord W L_len
  let I_in : ∀ b : Bool, Set (Fin ((fun _ : Bool => 1) b) → Fin B) := fun b =>
    if b then {x | (x 0 : ℕ) = u.length}
    else {x | u[(x 0 : ℕ)]? = some true}
  obtain ⟨R_lay, hlay⟩ :=
    (v.realize_layoutESOSentence ha (by omega) I_in).2 ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  let R_add : Set (Fin 3 → Fin B) := {x | (x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ)}
  let R_mul : Set (Fin 3 → Fin B) := {x | (x 0 : ℕ) * (x 1 : ℕ) = (x 2 : ℕ)}
  let R_tab := FO.canonicalTableauR tm B u w
  let R_aux : ∀ idx : AuxVar v.count m State, Set (Fin (auxArity v.count m State idx) → Fin B)
    | .inl b => I_in b
    | .inr (.inl l) => R_lay l
    | .inr (.inr (.inl (.inl ()))) => R_add
    | .inr (.inr (.inl (.inr ()))) => R_mul
    | .inr (.inr (.inr t)) => R_tab t
  refine ⟨R_aux, ?_⟩
  let R_last : ∀ idx : LastVar v.count m State,
      Set (Fin (lastArity v.count m State idx) → Fin B) :=
    Sum.rec (fun _ => W_last) R_aux
  let _ := v.powerStructure a B
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  have hu1 : 1 ≤ u.length := by enc_len [u]
  have hB1 : 1 < B := by omega
  have hbound_u : u.length + (k + 1) * u.length ^ D + 1 < B := hbound
  have hlt : ∀ x : Fin 2 → Fin B, RelMap (phLt v (m := m) (State := State) k) x ↔ x 0 < x 1 := by
    intro x
    have hexp := liftWitnessStack_isExpansionOn (L₀ := v.powerLanguage) W_prev
    exact iff_of_eq (hexp.map_onRelation v.powerLt x)
  have huLen : ∀ z : Fin B,
      RelMap (phULen v (m := m) (State := State) k) ![z] ↔ (z : ℕ) = u.length :=
    fun _ => Iff.rfl
  have huBit : ∀ p : Fin B, (p : ℕ) < u.length →
      (RelMap (phUBit v (m := m) (State := State) k) ![p] ↔ u[(p : ℕ)]? = some true) :=
    fun _ _ => Iff.rfl
  have hadd : ∀ x y z : Fin B,
      RelMap (phAdd v (m := m) (State := State) k) ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ) :=
    fun _ _ _ => Iff.rfl
  have hmul : ∀ x y z : Fin B,
      RelMap (phMul v (m := m) (State := State) k) ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ) :=
    fun _ _ _ => Iff.rfl
  have hwlen : w.length = (k + 1) * L_len := length_packedWord W L_len
  let r := phTableauRels v (m := m) (State := State) k
  have hWeq : (fun j : Fin (k + 1) => {x : Fin 1 → Fin B |
      RelMap (phWitnessSym v (m := m) (State := State) k j) x}) = W :=
    setOf_relMap_phWitnessSym v W_prev R_last
  have hI : r.EncodesInput B u w :=
    ⟨by rw [hwlen]; exact hbound_u, huLen, huBit, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  have hAgrees : ∀ t : Fin B, r.AgreesAt (tm.runFrom (tm.initCfg (u ++ w)) (t : ℕ)) t := fun _ =>
    ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  simp only [phValidMatrix, Sentence.realize_inf]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · let _ := ESO.varLanguage.structure (arity := fun _ : Bool => 1) I_in
    let _ := ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count) R_lay
    exact (@LHom.realize_onSentence _ _ (Fin B) _ _ (layoutToPH v k)
      (layoutToPH_isExpansionOn v W_prev R_last) v.layoutMatrix).2 hlay
  · exact (realize_addSentence_iff hlt).2 hadd
  · exact (realize_mulSentence_iff hlt hadd).2 hmul
  · exact (realize_fixedEndPosSentence_iff hlt hadd hmul hB1 hu1 (by omega : 1 ≤ k + 1) hkB
      (by omega) huLen).2 (fun z => by rw [← hwlen]; rfl)
  · rw [realize_certBitMatchSentence_iff hlt hadd hmul hB1 hu1 (by omega : 1 ≤ k + 1) hkB
      hbound_u huLen, hWeq]
    exact fun _ _ _ => Iff.rfl
  · exact (FO.realize_initSentence hlt hB1).2 (hAgrees ⟨0, by omega⟩)
  · exact FO.realize_stepSentence_of_agreesAt tm hlt hI hAgrees

/-- Recursive builder of a `PrefixSentence` with `rem + 1` alternating blocks on
`witnessStack v.powerLanguage acc`, co-quantifying the auxiliary layout/arithmetic/tableau
relations inside the final block `rem = 0` with exact polarity matching. -/
private noncomputable def buildPHPrefix (D : ℕ) :
    (q : Bool) → (rem acc : ℕ) → SO.PrefixSentence (witnessStack v.powerLanguage acc) q (rem + 1)
  | true, 0, acc =>
    .cons inferInstance (lastArity v.count m State)
      (.nil (phValidMatrix v tm acc D ⊓ phAcceptMatrix v acc))
  | false, 0, acc =>
    .cons inferInstance (lastArity v.count m State)
      (.nil (phValidMatrix v tm acc D ⟹ phAcceptMatrix v acc))
  | q, rem + 1, acc =>
    .cons inferInstance (fun _ : Unit => 1) (buildPHPrefix D (!q) rem (acc + 1))

/-- List-based alternating quantification over `r` unary predicates on `Fin B`. -/
private def UnaryListAlt (B : ℕ) : Bool → ℕ → (List (Set (Fin 1 → Fin B)) → Prop) → Prop
  | _, 0, P => P []
  | true, r + 1, P => ∃ S : Set (Fin 1 → Fin B), UnaryListAlt B false r fun Ss => P (S :: Ss)
  | false, r + 1, P => ∀ S : Set (Fin 1 → Fin B), UnaryListAlt B true r fun Ss => P (S :: Ss)

private theorem unaryListAlt_congr {B : ℕ} {q : Bool} {r : ℕ}
    {P Q : List (Set (Fin 1 → Fin B)) → Prop}
    (h : ∀ Ss, Ss.length = r → (P Ss ↔ Q Ss)) :
    UnaryListAlt B q r P ↔ UnaryListAlt B q r Q := by
  induction r generalizing q P Q with
  | zero => exact h [] rfl
  | succ r ih =>
    cases q
    · exact forall_congr' fun S => ih fun Ss hSs => h (S :: Ss) (by simp [hSs])
    · exact exists_congr fun S => ih fun Ss hSs => h (S :: Ss) (by simp [hSs])

/-- Combine a prefix `Fin acc → α` and a list `Ss` of length `rem` into `Fin (acc + rem) → α`. -/
private def appendFinList {α : Type*} [Inhabited α] :
    {acc : ℕ} → (Fin acc → α) → (Ss : List α) → Fin (acc + Ss.length) → α
  | _, f, [], j => f j
  | acc, f, S :: Ss, j =>
    let f' : Fin (acc + 1) → α := Fin.snoc f S
    let hEq : acc + (Ss.length + 1) = (acc + 1) + Ss.length := by omega
    appendFinList f' Ss (Fin.cast hEq j)

private theorem realize_buildPHPrefix {a : EncodedStructure} (ha : v.WellFormed a)
    {B D : ℕ} (rem acc : ℕ) (q : Bool) (W_prev : Fin acc → Set (Fin 1 → Fin B))
    (hkB : acc + rem + 1 < B)
    (hbound : (delimit (encStructure a)).length +
      (acc + rem + 1) * (delimit (encStructure a)).length ^ D + 1 < B) :
    (letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      (buildPHPrefix v tm D q rem acc).Realize (Fin B)) ↔
      UnaryListAlt B q (rem + 1) fun Ss =>
        ∃ hlen : Ss.length = rem + 1,
          let u := delimit (encStructure a);
          let W : Fin (acc + rem + 1) → Set (Fin 1 → Fin B) :=
            fun j => appendFinList W_prev Ss (Fin.cast (by omega) j);
          let w := packedWord W (u.length ^ D);
          (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).state = none ∧
          (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).output = [true] := by
  induction rem generalizing acc q with
  | zero =>
    let _ := v.powerStructure a B
    let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    have hsnoc (S : Set (Fin 1 → Fin B)) :
        (fun j : Fin (acc + 0 + 1) =>
          appendFinList W_prev [S] (Fin.cast (by simp) j)) = Fin.snoc W_prev S :=
      funext fun _ => rfl
    cases q
    · simp only [buildPHPrefix, SO.PrefixSentence.Realize, UnaryListAlt]
      refine ⟨fun h S => ⟨rfl, ?_⟩, fun h R_last => ?_⟩
      · rw [hsnoc S]
        obtain ⟨R_aux, hvalid⟩ := exists_valid_phAux v tm ha W_prev S hkB hbound
        let R_last := Sum.rec (motive := fun idx : LastVar v.count m State =>
          Set (Fin (lastArity v.count m State idx) → Fin B)) (fun _ => S) R_aux
        let _ := ESO.varLanguage.structure R_last
        exact (realize_phAccept_iff_of_valid v tm ha W_prev R_last hkB hbound hvalid).1
          ((Sentence.realize_imp (Fin B)).1 (h R_last) hvalid)
      · let _ := ESO.varLanguage.structure R_last
        refine (Sentence.realize_imp (Fin B)).2 fun hvalid => ?_
        have hrun := (h (R_last (.inl ()))).2
        rw [hsnoc (R_last (.inl ()))] at hrun
        exact (realize_phAccept_iff_of_valid v tm ha W_prev R_last hkB hbound hvalid).2 hrun
    · simp only [buildPHPrefix, SO.PrefixSentence.Realize, UnaryListAlt]
      refine ⟨fun ⟨R_last, h⟩ => ?_, fun ⟨S, _, hrun⟩ => ?_⟩
      · let _ := ESO.varLanguage.structure R_last
        obtain ⟨hvalid, hacc⟩ := (Sentence.realize_inf (Fin B)).1 h
        refine ⟨R_last (.inl ()), rfl, ?_⟩
        rw [hsnoc (R_last (.inl ()))]
        exact (realize_phAccept_iff_of_valid v tm ha W_prev R_last hkB hbound hvalid).1 hacc
      · rw [hsnoc S] at hrun
        obtain ⟨R_aux, hvalid⟩ := exists_valid_phAux v tm ha W_prev S hkB hbound
        let R_last := Sum.rec (motive := fun idx : LastVar v.count m State =>
          Set (Fin (lastArity v.count m State idx) → Fin B)) (fun _ => S) R_aux
        let _ := ESO.varLanguage.structure R_last
        exact ⟨R_last, (Sentence.realize_inf (Fin B)).2 ⟨hvalid,
          (realize_phAccept_iff_of_valid v tm ha W_prev R_last hkB hbound hvalid).2 hrun⟩⟩
  | succ rem ih =>
    let _ := v.powerStructure a B
    let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    have hstep (S : Set (Fin 1 → Fin B)) :
        (@SO.PrefixSentence.Realize (witnessStack v.powerLanguage (acc + 1)) (!q) (rem + 1)
          (buildPHPrefix v tm D (!q) rem (acc + 1)) (Fin B)
          (@sumStructure (witnessStack v.powerLanguage acc) (ESO.varLanguage (fun _ : Unit => 1))
            (Fin B) (witnessStackStructure (L₀ := v.powerLanguage) W_prev)
            (ESO.varLanguage.structure (arity := fun _ : Unit => 1) (fun _ => S)))) ↔
          UnaryListAlt B (!q) (rem + 1) fun Ss =>
            ∃ hlen : (S :: Ss).length = rem + 1 + 1,
              let u := delimit (encStructure a);
              let W : Fin (acc + (rem + 1) + 1) → Set (Fin 1 → Fin B) :=
                fun j => appendFinList W_prev (S :: Ss) (Fin.cast (by omega) j);
              let w := packedWord W (u.length ^ D);
              (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).state = none ∧
              (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).output = [true] := by
      have hW_struct :
          @sumStructure (witnessStack v.powerLanguage acc) (ESO.varLanguage (fun _ : Unit => 1))
            (Fin B) (witnessStackStructure (L₀ := v.powerLanguage) W_prev)
            (ESO.varLanguage.structure (arity := fun _ : Unit => 1) (fun _ => S)) =
          witnessStackStructure (L₀ := v.powerLanguage) (Fin.snoc W_prev S) := by
        dsimp only [witnessStackStructure]
        have h1 : (fun i : Fin acc => Fin.snoc (α := fun _ => Set (Fin 1 → Fin B)) W_prev S
            i.castSucc) = W_prev := funext fun i => by simp [Fin.snoc]
        have h2 : Fin.snoc (α := fun _ => Set (Fin 1 → Fin B)) W_prev S (Fin.last acc) = S := by
          simp [Fin.snoc]
        rw [h1, h2]
      rw [hW_struct, ih (acc + 1) (!q) (Fin.snoc W_prev S) (by omega)
        (by rwa [show acc + 1 + rem + 1 = acc + (rem + 1) + 1 by omega])]
      refine unaryListAlt_congr fun Ss hSs => ?_
      have hlen_cons : (S :: Ss).length = rem + 1 + 1 := by simp [hSs]
      have hpack :
          packedWord (fun j : Fin (acc + 1 + rem + 1) =>
              appendFinList (Fin.snoc W_prev S) Ss (Fin.cast (by omega) j))
            ((delimit (encStructure a)).length ^ D) =
          packedWord (fun j : Fin (acc + (rem + 1) + 1) =>
              appendFinList W_prev (S :: Ss) (Fin.cast (by omega) j))
            ((delimit (encStructure a)).length ^ D) := by
        simp only [packedWord]
        exact congrArg List.flatten (List.ext_getElem (by simp; omega) fun idx hi₁ hi₂ => by
          simp only [List.getElem_map, List.getElem_finRange]; rfl)
      exact ⟨fun ⟨_, hrun⟩ => ⟨by simp [hSs], by dsimp only at hrun ⊢; rwa [← hpack]⟩,
        fun ⟨_, hrun⟩ => ⟨hSs, by dsimp only at hrun ⊢; rwa [hpack]⟩⟩
    cases q
    · simp only [buildPHPrefix, SO.PrefixSentence.Realize, UnaryListAlt]
      refine ⟨fun h S => (hstep S).1 (h fun _ => S), fun h R => ?_⟩
      rw [show R = fun _ => R () from funext fun ⟨⟩ => rfl]
      exact (hstep (R ())).2 (h (R ()))
    · simp only [buildPHPrefix, SO.PrefixSentence.Realize, UnaryListAlt]
      refine ⟨fun ⟨R, hR⟩ => ?_, fun ⟨S, hS⟩ => ⟨fun _ => S, (hstep S).2 hS⟩⟩
      rw [show R = fun _ => R () from funext fun ⟨⟩ => rfl] at hR
      exact ⟨R (), (hstep (R ())).1 hR⟩

/-- Convert a list of `r` unary predicates on `Fin B` to certificate words and equate
`UnaryListAlt` with `Alternation`. -/
private theorem unaryListAlt_iff_alternation {B : ℕ} (q : Bool) :
    ∀ (ns : List ℕ) (P : List Bool → Prop),
      (∀ n ∈ ns, n ≤ B) →
      ((UnaryListAlt B q ns.length fun Ss =>
          P ((List.zipWith (fun S n => wordOfUnary S n) Ss ns).flatten)) ↔
        Alternation q ns P)
  | [], P, _ => by cases q <;> rfl
  | n :: ns, P, hle => by
    have hn : n ≤ B := hle n (List.mem_cons_self ..)
    have hns : ∀ m ∈ ns, m ≤ B := fun m hm => hle m (List.mem_cons_of_mem _ hm)
    cases q
    · simp only [List.length_cons, UnaryListAlt, alternation_false_cons, List.zipWith_cons_cons,
        List.flatten_cons]
      constructor
      · intro h w hw
        obtain ⟨S, hS⟩ := exists_unary_of_word hn w hw
        exact (unaryListAlt_iff_alternation true ns (fun v => P (w ++ v)) hns).1
          (by simpa only [hS] using h S)
      · intro h S
        exact (unaryListAlt_iff_alternation true ns (fun v => P (wordOfUnary S n ++ v)) hns).2
          (h (wordOfUnary S n) (length_wordOfUnary S n))
    · simp only [List.length_cons, UnaryListAlt, alternation_true_cons, List.zipWith_cons_cons,
        List.flatten_cons]
      constructor
      · rintro ⟨S, hS⟩
        exact ⟨wordOfUnary S n, length_wordOfUnary S n,
          (unaryListAlt_iff_alternation false ns (fun v => P (wordOfUnary S n ++ v)) hns).1 hS⟩
      · rintro ⟨w, hw, h⟩
        obtain ⟨S, hS⟩ := exists_unary_of_word hn w hw
        exact ⟨S, by
          simpa only [hS] using
            (unaryListAlt_iff_alternation false ns (fun v => P (w ++ v)) hns).2 h⟩

/-! #### Padded verifier and uniform degree bound -/

private theorem exists_pow_bound_polys (ps : List (Polynomial ℕ)) :
    ∃ D : ℕ, ∀ (j : Fin ps.length) (N : ℕ), 1 ≤ N → ps[j].eval N ≤ (2 * N + 1) ^ D := by
  induction ps with
  | nil => exact ⟨0, fun j => j.elim0⟩
  | cons p ps ih =>
    obtain ⟨D', hD'⟩ := ih
    have hp_poly : PolynomiallyBounded p.eval := by fun_prop
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp_poly
    refine ⟨max (c + d) D', fun j N hN => ?_⟩
    rcases j with ⟨_ | i, hi⟩
    · change p.eval N ≤ _
      have h2 : 2 ≤ 2 * N + 1 := by omega
      have hc : c ≤ (2 * N + 1) ^ c :=
        (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left h2 c)
      have hN1 : N + 1 ≤ 2 * N + 1 := by omega
      calc p.eval N ≤ c * (N + 1) ^ d := hcd N
        _ ≤ (2 * N + 1) ^ c * (2 * N + 1) ^ d :=
            Nat.mul_le_mul hc (Nat.pow_le_pow_left hN1 d)
        _ = (2 * N + 1) ^ (c + d) := (pow_add _ _ _).symm
        _ ≤ (2 * N + 1) ^ max (c + d) D' :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    · change (ps[i]'(by simpa using hi)).eval N ≤ _
      exact (hD' ⟨i, by simpa using hi⟩ N hN).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- Deterministic polynomial-time padded verifier: extracts the `j`-th prefix of length
`ps[j].eval N` from block `j` of a uniformly padded certificate of block width `(2 * N + 1) ^ D`,
concatenates them, and invokes `V`. -/
private def padVerifier (ps : List (Polynomial ℕ)) (D : ℕ)
    (V : EncodedStructure × List Bool → Bool) (p : EncodedStructure × List Bool) : Bool :=
  let N := (encStructure p.1).length
  let L := (2 * N + 1) ^ D
  let w := ((List.finRange ps.length).map fun j =>
    (p.2.drop (j.val * L)).take (ps[j].eval N)).flatten
  V (p.1, w)

private theorem computableInPolyTime_padVerifier (ps : List (Polynomial ℕ)) (D : ℕ)
    {V : EncodedStructure × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encStructure encBits) encBool) :
    ComputableInPolyTime (padVerifier ps D V) (encProd encStructure encBits) encBool := by
  polytime [padVerifier]

private theorem padVerifier_packedWord {ps : List (Polynomial ℕ)} {D : ℕ}
    (hD : ∀ (j : Fin ps.length) (N : ℕ), 1 ≤ N → ps[j].eval N ≤ (2 * N + 1) ^ D)
    (V : EncodedStructure × List Bool → Bool) (a : EncodedStructure) {B : ℕ}
    (W : Fin ps.length → Set (Fin 1 → Fin B)) :
    let N := (encStructure a).length;
    let L := (2 * N + 1) ^ D;
    padVerifier ps D V (a, packedWord W L) =
      V (a, ((List.finRange ps.length).map fun j => wordOfUnary (W j) (ps[j].eval N)).flatten) := by
  have hN : 1 ≤ (encStructure a).length := by enc_len [encStructure_apply, encStructureFields]
  simp only [padVerifier, packedWord]
  refine congrArg (fun l => V (a, l.flatten)) (List.map_congr_left fun j _ => ?_)
  rw [drop_take_flatten_finRange _ (fun i => length_wordOfUnary (W i) _) j (hD j _ hN),
    take_wordOfUnary (W j) (hD j _ hN)]

private theorem list_appendFinList_zero {α : Type*} [Inhabited α] (Ss : List α)
    (j : Fin Ss.length) :
    appendFinList (Fin.elim0 : Fin 0 → α) Ss (Fin.cast (Nat.zero_add _).symm j) = Ss[j] := by
  suffices ∀ (acc : ℕ) (f : Fin acc → α) (Ts : List α) (i : Fin (acc + Ts.length)),
      appendFinList f Ts i =
        if h : i.val < acc then f ⟨i.val, h⟩ else Ts[i.val - acc]'(by omega) by
    simpa [Nat.zero_add] using this 0 Fin.elim0 Ss (Fin.cast (Nat.zero_add _).symm j)
  intro acc f Ts
  induction Ts generalizing acc with
  | nil =>
    intro i
    simp [appendFinList]
  | cons T Ts ih =>
    intro i
    simp only [appendFinList]
    rw [ih (acc + 1) (Fin.snoc f T)]
    by_cases h1 : i.val < acc
    · have h2 : i.val < acc + 1 := by omega
      simp only [Fin.val_cast, h1, h2, ↓reduceDIte]
      simp [Fin.snoc, h1]
    · by_cases h2 : i.val = acc
      · have h3 : i.val < acc + 1 := by omega
        simp only [Fin.val_cast, h1, h3, ↓reduceDIte]
        simp [Fin.snoc, h2]
      · have h3 : ¬ i.val < acc + 1 := by omega
        simp only [Fin.val_cast, h1, h3, ↓reduceDIte]
        have hsub : i.val - acc = (i.val - (acc + 1)) + 1 := by omega
        simp [hsub]

private theorem zipWith_eq_map_finRange {α β γ : Type*} (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) (h : l₁.length = l₂.length) :
    List.zipWith f l₁ l₂ =
      (List.finRange l₂.length).map fun j => f (l₁[j.val]'(by omega)) l₂[j] := by
  refine List.ext_getElem (by simp [h]) fun i hi₁ _ => ?_
  simp

/-- Core power-structure bridge for `PH`: any language of encoded structures verified by `k + 1`
alternating blocks of polarity `q` has a `PrefixSentence v.powerLanguage q (k + 1)` on sufficiently
large canonical power structures `Fin (a.card ^ d)`. -/
private theorem exists_powerPrefixSentence_of_alternatingVerifier {L : Language.{u, v}}
    (v : Vocabulary L) {q : Bool} {k : ℕ} {ps : List (Polynomial ℕ)}
    {V : EncodedStructure × List Bool → Bool} {A : Set EncodedStructure}
    (hps : ps.length = k + 1)
    (hVpoly : ComputableInPolyTime V (encProd encStructure encBits) encBool)
    (hV : IsAlternatingVerifier encStructure q ps V A) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ i : Fin v.count, v.arity i ≤ d) ∧
      ∃ Ψ : SO.PrefixSentence v.powerLanguage q (k + 1), ∀ a : EncodedStructure,
        v.WellFormed a → 2 ≤ a.card →
        (a ∈ A ↔ letI := v.powerStructure a (a.card ^ d); Ψ.Realize (Fin (a.card ^ d))) := by
  obtain ⟨D, hD⟩ := exists_pow_bound_polys ps
  obtain ⟨t₀, _, ht₀, -, m, State, hfin, tm, htm⟩ :=
    computableInPolyTime_padVerifier ps D hVpoly
  let _ := Fintype.ofFinite State
  classical
  obtain ⟨d, hd, har, hpow⟩ := v.exists_pow_bound
    (fun N => (2 * N + 1) + (k + 1) * (2 * N + 1) ^ D + 1 +
      t₀ ((2 * N + 1) + (k + 1) * (2 * N + 1) ^ D) + (k + 1) + 1) (by fun_prop)
  refine ⟨d, hd, har, buildPHPrefix v tm D q k 0, fun a ha h2 => ?_⟩
  have hB := hpow a ha h2
  have hbound : (delimit (encStructure a)).length +
      (0 + k + 1) * (delimit (encStructure a)).length ^ D + 1 < a.card ^ d := by
    enc_len [Nat.zero_add] at hB ⊢
  let _ := v.powerStructure a (a.card ^ d)
  change a ∈ A ↔
    (letI := witnessStackStructure (L₀ := v.powerLanguage)
      (Fin.elim0 : Fin 0 → Set (Fin 1 → Fin (a.card ^ d)));
      (buildPHPrefix v tm D q k 0).Realize (Fin (a.card ^ d)))
  rw [realize_buildPHPrefix v tm ha k 0 q Fin.elim0 (by omega) hbound, hV a]
  have hns_le : ∀ n ∈ ps.map fun p => p.eval (encStructure a).length, n ≤ a.card ^ d := by
    rintro _ hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hp
    have hN1 : 1 ≤ (encStructure a).length := by enc_len [encStructure_apply, encStructureFields]
    have h1 : ps[idx].eval (encStructure a).length ≤ (2 * (encStructure a).length + 1) ^ D :=
      hD ⟨idx, hidx⟩ (encStructure a).length hN1
    have h2' : (2 * (encStructure a).length + 1) ^ D ≤
        (k + 1) * (2 * (encStructure a).length + 1) ^ D :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  rw [← unaryListAlt_iff_alternation q (ps.map fun p => p.eval (encStructure a).length)
    (fun w => V (a, w) = true) hns_le, List.length_map, hps]
  refine (unaryListAlt_congr fun Ss hSs => ?_).symm
  let W0 : Fin (0 + k + 1) → Set (Fin 1 → Fin (a.card ^ d)) :=
    fun j => appendFinList Fin.elim0 Ss (Fin.cast (by omega) j)
  let Wp : Fin ps.length → Set (Fin 1 → Fin (a.card ^ d)) := fun j => W0 (Fin.cast (by omega) j)
  set wPad := packedWord Wp ((2 * (encStructure a).length + 1) ^ D)
  have hW_eq : packedWord W0 ((delimit (encStructure a)).length ^ D) = wPad := by
    simp only [wPad, packedWord, length_delimit]
    exact congrArg List.flatten (List.ext_getElem (by simp [hps]) fun i hi₁ hi₂ => by simp [Wp])
  have hzip : (List.zipWith (fun S n => wordOfUnary S n) Ss
        (ps.map fun p => p.eval (encStructure a).length)).flatten =
      ((List.finRange ps.length).map fun j =>
        wordOfUnary (Wp j) (ps[j].eval (encStructure a).length)).flatten := by
    rw [zipWith_eq_map_finRange _ Ss _ (by simp [hSs, hps])]
    refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_)
    simp only [List.length_map, List.length_finRange] at hi₁ hi₂
    simp only [List.getElem_map, List.getElem_finRange]
    exact congrArg₂ wordOfUnary
      (list_appendFinList_zero Ss ⟨i, by omega⟩).symm (List.getElem_map ..)
  refine ⟨fun ⟨_, hrun⟩ => ?_, fun hacc => ⟨hSs, ?_⟩⟩
  · have hcomp := (htm (a, wPad)).1
    rw [encProd_apply, encBits_apply] at hcomp
    dsimp only at hrun
    rw [hW_eq] at hrun
    have hout := hrun.2
    rw [hcomp.output_eq_of_halted hrun.1, encBool_apply, List.singleton_inj,
      padVerifier_packedWord hD V a Wp] at hout
    rwa [hzip]
  · have hlen_pair : (encProd encStructure encBits (a, wPad)).length =
        (2 * (encStructure a).length + 1) + (k + 1) * (2 * (encStructure a).length + 1) ^ D := by
      enc_len [wPad, length_packedWord, hps]
    obtain ⟨hhalt, hout⟩ := (htm (a, wPad)).runFrom_of_le (show t₀ (encProd encStructure encBits
        (a, wPad)).length ≤ a.card ^ d - 1 by rw [hlen_pair]; omega)
    rw [encProd_apply, encBits_apply] at hhalt hout
    rw [padVerifier_packedWord hD V a Wp, ← hzip, hacc, encBool_apply] at hout
    dsimp only
    rw [hW_eq]
    exact ⟨hhalt, hout⟩

end PowerPHSentence

end ConverseDirection

/-! ### Section 4: Headline Stockmeyer (1976) theorems — Ordered and Unordered -/

section PowerPullback

private theorem realize_onPrefixSentence_powerInterpretation {L : Language.{u, v}}
    (v : Vocabulary L) (d : ℕ) (hd : 1 ≤ d) (har : ∀ i : Fin v.count, v.arity i ≤ d)
    (M : Type) [L.Structure M] {n : ℕ} (e : M ≃ Fin n)
    {q : Bool} {k : ℕ} (Ψ : SO.PrefixSentence v.powerLanguage q k) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e);
      ((v.powerInterpretation d har).onPrefixSentence Ψ).Realize M) ↔
      (letI := v.powerStructure (v.encode M e) (n ^ d);
        Ψ.Realize (Fin (n ^ d))) := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e)
  let _ := v.powerStructure (v.encode M e) (n ^ d)
  rw [(v.powerInterpretation d har).realize_onPrefixSentence Ψ]
  exact Ψ.realize_iff_of_equiv (v.powerEquiv d hd har M e)

private theorem realize_onPrefixSentence_strictOrder {L : Language.{u, v}} [L.IsRelational]
    (M : FO.Ordered.Structure L) {q : Bool} {k : ℕ}
    (Φ : SO.PrefixSentence (L.sum ESO.orderLanguage) q k) :
    ((FO.Ordered.strictOrderInterpretation L).onPrefixSentence Φ).Realize M ↔
      letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2)
        (ESO.orderRelOfEquiv (Equiv.refl M))
      Φ.Realize M := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2)
    (ESO.orderRelOfEquiv (Equiv.refl M))
  rw [(FO.Ordered.strictOrderInterpretation L).realize_onPrefixSentence]
  exact Φ.realize_iff_of_equiv (FO.Ordered.strictOrderEquiv M)

end PowerPullback

/-! #### Ordered Stockmeyer (1976) -/

namespace SO.Ordered

/-- Ordered `Σ_1^1` coincides with ordered existential second-order logic
`FO.Ordered.ESODefinable`. -/
theorem sigmaOneDefinable_one_iff_eso {L : Language.{u, v}} {K : FO.Ordered.Query L} :
    SigmaOneDefinable 1 K ↔ FO.Ordered.ESODefinable K := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    cases Φ with
    | cons hfin arity ψ =>
      cases ψ with
      | nil φ => exact ⟨⟨_, arity, φ⟩, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨.ofESO Φ, fun M => (hΦ M).trans (PrefixSentence.realize_ofESO Φ M).symm⟩

private theorem of_alternatingVerifier {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {q : Bool} {k : ℕ} (hk : 1 ≤ k) {K : FO.Ordered.Query L}
    {ps : List (Polynomial ℕ)} {V : EncodedStructure × List Bool → Bool}
    (hps : ps.length = k)
    (hVpoly : ComputableInPolyTime V (encProd encStructure encBits) encBool)
    (hV : IsAlternatingVerifier encStructure q ps V (K.encodedLanguage v)) :
    ∃ Φ : PrefixSentence (FO.Ordered.language L) q k,
      ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨d, hd, har, Ψ, hΨ⟩ :=
    exists_powerPrefixSentence_of_alternatingVerifier v hps hVpoly hV
  refine ⟨(FO.Ordered.strictOrderInterpretation L).onPrefixSentence
    ((v.powerInterpretation d har).onPrefixSentence Ψ), fun M => ?_⟩
  rw [realize_onPrefixSentence_strictOrder,
    realize_onPrefixSentence_powerInterpretation v d hd har M (Equiv.refl M) Ψ]
  exact (FO.Ordered.mem_encodedLanguage_encode v K M).symm.trans
    (hΨ (FO.Ordered.encode v M) (v.wellFormed_encode M (Equiv.refl M)) M.size_ge_two)

/-- Every ordered query in `Σ_k^P` (`k ≥ 1`) is `Σ_k^1`-definable over the canonical ordered
language. -/
theorem SigmaOneDefinable.of_encodedLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : FO.Ordered.Query L}
    (hK : K.encodedLanguage v ∈ SigmaP k encStructure) :
    SigmaOneDefinable k K := by
  rcases hK with ⟨ps, V, hps, hVpoly, hV⟩
  exact of_alternatingVerifier v hk hps hVpoly hV

/-- Every ordered query in `Π_k^P` (`k ≥ 1`) is `Π_k^1`-definable over the canonical ordered
language. -/
theorem PiOneDefinable.of_encodedLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : FO.Ordered.Query L}
    (hK : K.encodedLanguage v ∈ PiP k encStructure) :
    PiOneDefinable k K := by
  rcases hK with ⟨ps, V, hps, hVpoly, hV⟩
  exact of_alternatingVerifier v hk hps hVpoly hV

/-- **Stockmeyer's Theorem (Ordered Queries, Level-by-Level `Σ_k^1 = Σ_k^P`, `k ≥ 1`)**:
for every finite relational vocabulary `v` and every `k ≥ 1`, an ordered query is
`Σ_k^1`-definable if and only if its source-only encoded language lies in `Σ_k^P`
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) (K : FO.Ordered.Query L) :
    SigmaOneDefinable k K ↔ K.encodedLanguage v ∈ SigmaP k encStructure :=
  ⟨SigmaOneDefinable.encodedLanguage_mem_SigmaP v,
    SigmaOneDefinable.of_encodedLanguage_mem_SigmaP v hk⟩

/-- **Stockmeyer's Theorem (Ordered Queries, Level-by-Level `Π_k^1 = Π_k^P`, `k ≥ 1`)**:
for every finite relational vocabulary `v` and every `k ≥ 1`, an ordered query is
`Π_k^1`-definable if and only if its source-only encoded language lies in `Π_k^P`
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem piOneDefinable_iff_encodedLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) (K : FO.Ordered.Query L) :
    PiOneDefinable k K ↔ K.encodedLanguage v ∈ PiP k encStructure :=
  ⟨PiOneDefinable.encodedLanguage_mem_PiP v,
    PiOneDefinable.of_encodedLanguage_mem_PiP v hk⟩

/-- **Stockmeyer's Theorem (Ordered Queries, `SO = PH`)**: an ordered query over a finite
relational vocabulary is second-order definable if and only if its source-only encoded language
belongs to the polynomial hierarchy `PH` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem soDefinable_iff_encodedLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (K : FO.Ordered.Query L) :
    SODefinable K ↔ K.encodedLanguage v ∈ PH encStructure := by
  constructor
  · exact SODefinable.encodedLanguage_mem_PH v
  · intro hPH
    obtain ⟨k, hk⟩ := mem_PH.1 hPH
    have hk1 : K.encodedLanguage v ∈ SigmaP (k + 1) encStructure :=
      SigmaP_subset_SigmaP_succ k hk
    exact (SigmaOneDefinable.of_encodedLanguage_mem_SigmaP v (Nat.succ_pos k) hk1).toSODefinable

end SO.Ordered

/-! #### Unordered Stockmeyer (1976) -/

namespace SO

private theorem of_powerPrefixSentence {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K)
    {q : Bool} {k d : ℕ} (hd : 1 ≤ d) (har : ∀ i : Fin v.count, v.arity i ≤ d)
    (Ψ : PrefixSentence v.powerLanguage q (k + 1))
    (hΨ : ∀ a : EncodedStructure, v.WellFormed a → 2 ≤ a.card →
      (a ∈ v.queryLanguage K ↔
        letI := v.powerStructure a (a.card ^ d)
        Ψ.Realize (Fin (a.card ^ d)))) :
    ∃ Φ : PrefixSentence L q (k + 1),
      ∀ (M : Bundled.{0} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M := by
  obtain ⟨φ_small, hsmall⟩ := FO.Definable.inter_card_le_one v hK
  let Φ_ord : PrefixSentence (L.sum ESO.orderLanguage) q (k + 1) :=
    (v.powerInterpretation d har).onPrefixSentence Ψ
  let Φ : PrefixSentence L q (k + 1) :=
    (Φ_ord.withLinearOrder.andFO (Sentence.cardGe L 2)).orFO φ_small
  refine ⟨Φ, fun M _ => ?_⟩
  rw [PrefixSentence.realize_orFO, PrefixSentence.realize_andFO, FO.realize_cardGe_iff_le_card,
    ← hsmall M]
  change M ∈ K ↔ (M ∈ K ∧ Nat.card M ≤ 1) ∨ (2 ≤ Nat.card M ∧ Φ_ord.withLinearOrder.Realize M)
  have hge2 (h2 : 2 ≤ Nat.card M) : M ∈ K ↔ Φ_ord.withLinearOrder.Realize M := by
    have heq (e : M ≃ Fin (Nat.card M)) :
        M ∈ K ↔
          letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e)
          Φ_ord.Realize M := by
      rw [realize_onPrefixSentence_powerInterpretation v d hd har M e Ψ]
      have hΨ' := hΨ (v.encode M e) (v.wellFormed_encode M e) h2
      rwa [v.mem_queryLanguage_encode hK M e] at hΨ'
    cases q
    · rw [PrefixSentence.realize_withLinearOrder_false]
      exact ⟨fun hM e => (heq e).1 hM, fun h => (heq (Finite.equivFin M)).2 (h (Finite.equivFin M))⟩
    · rw [PrefixSentence.realize_withLinearOrder_true]
      exact ⟨fun hM => ⟨Finite.equivFin M, (heq (Finite.equivFin M)).1 hM⟩,
        fun ⟨e, h⟩ => (heq e).2 h⟩
  by_cases h2 : 2 ≤ Nat.card M
  · simp [hge2 h2, h2, show ¬ Nat.card M ≤ 1 by omega]
  · simp [h2, show Nat.card M ≤ 1 by omega]

/-- Every isomorphism-closed class of finite structures whose query language belongs to `Σ_k^P`
(`k ≥ 1`) is `Σ_k^1`-definable. -/
theorem SigmaOneDefinable.of_queryLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) (hMem : v.queryLanguage K ∈ SigmaP k encStructure) :
    SigmaOneDefinable k K := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases hMem with ⟨ps, V, hps, hVpoly, hV⟩
  obtain ⟨d, hd, har, Ψ, hΨ⟩ :=
    exists_powerPrefixSentence_of_alternatingVerifier v hps hVpoly hV
  exact of_powerPrefixSentence v hK hd har Ψ hΨ

/-- Every isomorphism-closed class of finite structures whose query language belongs to `Π_k^P`
(`k ≥ 1`) is `Π_k^1`-definable. -/
theorem PiOneDefinable.of_queryLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) (hMem : v.queryLanguage K ∈ PiP k encStructure) :
    PiOneDefinable k K := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases hMem with ⟨ps, V, hps, hVpoly, hV⟩
  obtain ⟨d, hd, har, Ψ, hΨ⟩ :=
    exists_powerPrefixSentence_of_alternatingVerifier v hps hVpoly hV
  exact of_powerPrefixSentence v hK hd har Ψ hΨ

/-- **Stockmeyer's Theorem (1976, Finite Unordered Structures, `Σ_k^1 = Σ_k^P` for `k ≥ 1`)**:
an isomorphism-closed class of finite structures over a finite relational vocabulary `v` is
`Σ_k^1`-definable if and only if `v.queryLanguage K ∈ Σ_k^P` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem sigmaOneDefinable_iff_queryLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) :
    SigmaOneDefinable k K ↔ v.queryLanguage K ∈ SigmaP k encStructure :=
  ⟨SigmaOneDefinable.queryLanguage_mem_SigmaP v,
    SigmaOneDefinable.of_queryLanguage_mem_SigmaP v hk hK⟩

/-- **Stockmeyer's Theorem (1976, Finite Unordered Structures, `Π_k^1 = Π_k^P` for `k ≥ 1`)**:
an isomorphism-closed class of finite structures over a finite relational vocabulary `v` is
`Π_k^1`-definable if and only if `v.queryLanguage K ∈ Π_k^P` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem piOneDefinable_iff_queryLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) :
    PiOneDefinable k K ↔ v.queryLanguage K ∈ PiP k encStructure :=
  ⟨PiOneDefinable.queryLanguage_mem_PiP v,
    PiOneDefinable.of_queryLanguage_mem_PiP v hk hK⟩

/-- **Stockmeyer's Theorem (1976, Hypothesis-Free Level `Σ_k^1`)**: a class of finite structures
is `Σ_k^1`-definable (`k ≥ 1`) if and only if it is isomorphism-closed and its query language
belongs to `Σ_k^P` [Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem sigmaOneDefinable_iff_isoClosed_and_queryLanguage_mem_SigmaP
    {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k)
    (K : Set (Bundled.{0} L.Structure)) :
    SigmaOneDefinable k K ↔ IsoClosed K ∧ v.queryLanguage K ∈ SigmaP k encStructure :=
  ⟨fun h => ⟨h.isoClosed, h.queryLanguage_mem_SigmaP v⟩,
    fun ⟨hK, hMem⟩ => SigmaOneDefinable.of_queryLanguage_mem_SigmaP v hk hK hMem⟩

/-- **Stockmeyer's Theorem (1976, Hypothesis-Free Level `Π_k^1`)**: a class of finite structures
is `Π_k^1`-definable (`k ≥ 1`) if and only if it is isomorphism-closed and its query language
belongs to `Π_k^P` [Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem piOneDefinable_iff_isoClosed_and_queryLanguage_mem_PiP
    {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k)
    (K : Set (Bundled.{0} L.Structure)) :
    PiOneDefinable k K ↔ IsoClosed K ∧ v.queryLanguage K ∈ PiP k encStructure :=
  ⟨fun h => ⟨h.isoClosed, h.queryLanguage_mem_PiP v⟩,
    fun ⟨hK, hMem⟩ => PiOneDefinable.of_queryLanguage_mem_PiP v hk hK hMem⟩

/-- **Stockmeyer's Theorem (1976, `SO = PH` on Isomorphism-Closed Classes)**: an
isomorphism-closed class of finite structures is second-order definable if and only if its query
language belongs to the polynomial hierarchy `PH` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem definable_iff_queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    Definable K ↔ v.queryLanguage K ∈ PH encStructure := by
  constructor
  · exact Definable.queryLanguage_mem_PH v
  · intro hPH
    obtain ⟨k, hk⟩ := mem_PH.1 hPH
    have hk1 : v.queryLanguage K ∈ SigmaP (k + 1) encStructure :=
      SigmaP_subset_SigmaP_succ k hk
    exact (SigmaOneDefinable.of_queryLanguage_mem_SigmaP v (Nat.succ_pos k) hK hk1).toDefinable

/-- **Stockmeyer's Theorem (1976, Hypothesis-Free `SO = PH ∩ IsoClosed`)**: a class of finite
structures over a finite relational vocabulary is second-order definable if and only if it is
isomorphism-closed and its query language belongs to the polynomial hierarchy `PH`
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem definable_iff_isoClosed_and_queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ PH encStructure :=
  ⟨fun h => ⟨h.isoClosed, h.queryLanguage_mem_PH v⟩,
    fun ⟨hK, hPH⟩ => (definable_iff_queryLanguage_mem_PH v hK).2 hPH⟩

end SO

end Cslib.Logic
