/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Logics.Propositional.CSP.Boolean

/-!
# Definitions for Håstad's folded Long Code reduction from Label Cover to MAX-E3LIN-2

This module provides the core data structures, variable numbering, folding/noise maps, explicit
equation builder `reduce`, and Long Code table encoding/decoding bridges for Håstad's folded Long
Code reduction from Label Cover (`Graph (β → γ)`) to unweighted three-variable parity equations
(`CSP Bool ℕ` under `Cslib.Logic.PL.CSP.paritySem`) [Håstad, Section 5, proof of Theorem 5.4,
author PDF pp. 27–28 / JACM pp. 821–822][Hastad2001].

Separating these pure definitions and structural distinct-variable / decoding lemmas from the
counting, soundness/completeness transfer, and polynomial-time proofs keeps clients that only need
the reduction definitions independent of Fourier analysis, noise weights, and complexity tactics.

## Main definitions

* `Cslib.PCP.Hastad.Reduction.Tables`, `Cslib.PCP.Hastad.Reduction.Tables.Valid`: explicit
  folding pivot, variable indexers, and complete duplicate-free query/noise enumerations.
* `Cslib.PCP.Hastad.Reduction.foldArg`, `Cslib.PCP.Hastad.Reduction.noiseMask`: folding
  representative and `1 / m`-rate noise mask.
* `Cslib.PCP.Hastad.Reduction.rightVar`, `Cslib.PCP.Hastad.Reduction.leftVar`: disjoint variable
  numbering for right and left Long Code tables.
* `Cslib.PCP.Hastad.Reduction.tripleConstraint`, `Cslib.PCP.Hastad.Reduction.edgeEquations`,
  `Cslib.PCP.Hastad.Reduction.trivialEq`, `Cslib.PCP.Hastad.Reduction.reduce`: the reduction from
  Label Cover to distinct three-variable parity equations.
* `Cslib.PCP.Hastad.Reduction.decodeRight`, `Cslib.PCP.Hastad.Reduction.decodeLeft`,
  `Cslib.PCP.Hastad.Reduction.encodeTables`: decoding and encoding Long Code tables.

## Main results

* `Cslib.PCP.Hastad.Reduction.scopes_reduce`: every emitted equation has three distinct variables.
* `Cslib.PCP.Hastad.Reduction.isOdd_decodeRight`: decoded right tables are odd (folded).
* `Cslib.PCP.Hastad.Reduction.decodeRight_encodeTables`,
  `Cslib.PCP.Hastad.Reduction.decodeLeft_encodeTables`: round-trip decoding from encoded tables.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 5, proof of
  Theorem 5.4 (author PDF pp. 27–28 / JACM pp. 821–822).
-/

public section

namespace Cslib.PCP.Hastad.Reduction

open Cslib.BitString Cslib.Logic.PL Cslib.PCP.Encoded

/-- Explicit finite tables parameterizing Håstad's folded Long Code reduction at noise rate
`1 / m`: a folding coordinate in `γ`, injective variable indexers on right and left Long Code
queries, and duplicate-free enumerations of right queries, left queries, and noise digits. -/
structure Tables (β γ : Type) (m : ℕ) where
  /-- Designated right-label coordinate around which right tables are folded. -/
  pivot : γ
  /-- Variable index assigned to each right-table query `f : γ → Bool`. -/
  rightIdx : (γ → Bool) → ℕ
  /-- Variable index assigned to each left-table query `g : β → Bool`. -/
  leftIdx : (β → Bool) → ℕ
  /-- Complete duplicate-free enumeration of right-table queries `γ → Bool`. -/
  rightQueries : List (γ → Bool)
  /-- Complete duplicate-free enumeration of left-table queries `β → Bool`. -/
  leftQueries : List (β → Bool)
  /-- Complete duplicate-free enumeration of noise digits `β → Fin m`. -/
  noiseDigits : List (β → Fin m)

/-- Validity of `Tables`: both variable indexers are injective, and all three enumerations are
duplicate-free and complete. -/
structure Tables.Valid {β γ : Type} {m : ℕ} (T : Tables β γ m) : Prop where
  /-- Distinct right queries receive distinct indices. -/
  rightIdx_injective : Function.Injective T.rightIdx
  /-- Distinct left queries receive distinct indices. -/
  leftIdx_injective : Function.Injective T.leftIdx
  /-- Right queries are listed without duplicates. -/
  rightQueries_nodup : T.rightQueries.Nodup
  /-- Every right query appears in `rightQueries`. -/
  mem_rightQueries : ∀ f, f ∈ T.rightQueries
  /-- Left queries are listed without duplicates. -/
  leftQueries_nodup : T.leftQueries.Nodup
  /-- Every left query appears in `leftQueries`. -/
  mem_leftQueries : ∀ g, g ∈ T.leftQueries
  /-- Noise digit vectors are listed without duplicates. -/
  noiseDigits_nodup : T.noiseDigits.Nodup
  /-- Every noise digit vector appears in `noiseDigits`. -/
  mem_noiseDigits : ∀ r, r ∈ T.noiseDigits

/-- Canonical `Tables` built from `Fintype` instances and a chosen folding pivot `y₀ : γ`. -/
@[expose] noncomputable def Tables.ofFintype {β γ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (m : ℕ) (y₀ : γ) : Tables β γ m where
  pivot := y₀
  rightIdx f := (Fintype.equivFin (γ → Bool) f).val
  leftIdx g := (Fintype.equivFin (β → Bool) g).val
  rightQueries := (Finset.univ : Finset (γ → Bool)).toList
  leftQueries := (Finset.univ : Finset (β → Bool)).toList
  noiseDigits := (Finset.univ : Finset (β → Fin m)).toList

/-- `Tables.ofFintype` satisfies `Tables.Valid`. -/
theorem Tables.valid_ofFintype {β γ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (m : ℕ) (y₀ : γ) :
    (Tables.ofFintype (β := β) m y₀).Valid where
  rightIdx_injective := Fin.val_injective.comp (Fintype.equivFin (γ → Bool)).injective
  leftIdx_injective := Fin.val_injective.comp (Fintype.equivFin (β → Bool)).injective
  rightQueries_nodup := Finset.nodup_toList _
  mem_rightQueries _ := Finset.mem_toList.2 (Finset.mem_univ _)
  leftQueries_nodup := Finset.nodup_toList _
  mem_leftQueries _ := Finset.mem_toList.2 (Finset.mem_univ _)
  noiseDigits_nodup := Finset.nodup_toList _
  mem_noiseDigits _ := Finset.mem_toList.2 (Finset.mem_univ _)

/-! ### Folding, noise masks, and variable numbering -/

/-- Canonical representative of `{f, f + 1}` whose value at `y₀` is `false`. -/
@[expose] def foldArg {γ : Type} (y₀ : γ) (f : γ → Bool) : γ → Bool :=
  if f y₀ then f + fun _ => true else f

/-- Boolean noise mask selecting coordinates whose `Fin m` digit is zero (rate `1 / m`). -/
@[expose] def noiseMask {β : Type} {m : ℕ} (r : β → Fin m) : β → Bool :=
  fun x => decide ((r x : ℕ) = 0)

/-- Variable number for the right Long Code entry at right vertex `w` and query index `i` (even). -/
@[expose] def rightVar (w i : ℕ) : ℕ :=
  2 * Nat.pair w i

/-- Variable number for the left Long Code entry at left vertex `u` and query index `i` (odd). -/
@[expose] def leftVar (u i : ℕ) : ℕ :=
  2 * Nat.pair u i + 1

/-- Right variable numbers (even) and left variable numbers (odd) are always distinct. -/
theorem rightVar_ne_leftVar (w i u j : ℕ) : rightVar w i ≠ leftVar u j := by
  simp only [rightVar, leftVar]
  omega

/-- `leftVar` is injective in both the left vertex and query index. -/
theorem leftVar_inj {u₁ i₁ u₂ i₂ : ℕ} (h : leftVar u₁ i₁ = leftVar u₂ i₂) :
    u₁ = u₂ ∧ i₁ = i₂ := by
  simp only [leftVar] at h
  exact Nat.pair_eq_pair.1 (by omega)

/-! ### The reduction from Label Cover to distinct three-variable parity equations -/

/-- Folded three-variable parity constraint emitted for Label Cover edge `d`, right query `f`,
noise digit vector `r`, and left query `g`. -/
@[expose] def tripleConstraint {β γ : Type} {m : ℕ} (T : Tables β γ m) (d : Edge (β → γ))
    (f : γ → Bool) (r : β → Fin m) (g : β → Bool) : Constraint Bool ℕ :=
  ⟨f T.pivot,
    [rightVar d.dst (T.rightIdx (foldArg T.pivot f)),
      leftVar d.src (T.leftIdx g),
      leftVar d.src (T.leftIdx ((f ∘ d.constraint) + g + noiseMask r))]⟩

/-- Parity equations emitted for a single Label Cover edge `d`: for every `(f, r, g)` with
`f ∘ d.constraint ≠ noiseMask r`, emits the folded 3-bit test equation on three distinct
variables. -/
@[expose] def edgeEquations {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) (d : Edge (β → γ)) : CSP Bool ℕ :=
  T.rightQueries.flatMap fun f =>
    (T.noiseDigits.filter fun r => decide (f ∘ d.constraint ≠ noiseMask r)).flatMap fun r =>
      T.leftQueries.map fun g => tripleConstraint T d f r g

/-- Fixed satisfiable parity equation on three distinct variables, emitted for edgeless graphs. -/
@[expose] def trivialEq : Constraint Bool ℕ :=
  ⟨false, [0, 1, 2]⟩

/-- **Håstad's folded Long Code reduction** from Label Cover to three-variable parity equations
over distinct variables (`CSP Bool ℕ`). Edgeless graphs map to `[trivialEq]` so that the output
system is always nonempty. -/
@[expose] def reduce {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) (g : Graph (β → γ)) : CSP Bool ℕ :=
  if g.edges.isEmpty then [trivialEq] else g.edges.flatMap (edgeEquations T)

/-- On an edgeless graph, `reduce` returns `[trivialEq]`. -/
theorem reduce_of_edges_nil {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) {g : Graph (β → γ)} (hg : g.edges = []) :
    reduce T g = [trivialEq] := by
  simp [reduce, hg]

/-- On a graph with at least one edge, `reduce` flattens `edgeEquations` over `g.edges`. -/
theorem reduce_of_edges_ne_nil {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) {g : Graph (β → γ)} (hg : g.edges ≠ []) :
    reduce T g = g.edges.flatMap (edgeEquations T) := by
  have he : g.edges.isEmpty = false := by
    cases h : g.edges with
    | nil => exact (hg h).elim
    | cons _ _ => rfl
  simp [reduce, he]

/-- Every equation emitted by `reduce` has three distinct variables. -/
theorem scopes_reduce {β γ : Type} [Fintype β] {m : ℕ}
    {T : Tables β γ m} (hT : T.Valid) (g : Graph (β → γ)) :
    ∀ c ∈ reduce T g, c.scope.length = 3 ∧ c.scope.Nodup := by
  intro c hc
  by_cases hg : g.edges = []
  · rw [reduce_of_edges_nil T hg] at hc
    rw [List.mem_singleton.1 hc]
    decide
  · rw [reduce_of_edges_ne_nil T hg] at hc
    obtain ⟨d, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨f, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨r, hr, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨g', _, rfl⟩ := List.mem_map.1 hc
    have hne : f ∘ d.constraint ≠ noiseMask r := of_decide_eq_true (List.mem_filter.1 hr).2
    refine ⟨rfl, ?_⟩
    simp only [tripleConstraint, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨rightVar_ne_leftVar _ _ _ _, rightVar_ne_leftVar _ _ _ _⟩, fun heq => hne ?_⟩
    have hidx : g' = (f ∘ d.constraint) + g' + noiseMask r :=
      hT.leftIdx_injective (leftVar_inj heq).2
    funext x
    have hx := congrFun hidx x
    simp only [Pi.add_apply] at hx
    cases h1 : g' x <;> cases h2 : f (d.constraint x) <;> cases h3 : noiseMask r x <;>
      simp [h1, h2, h3, Bool.add_eq_xor] at hx ⊢

/-! ### Decoding and encoding Long Code tables -/

/-- Decode folded (odd) right Long Code tables from an assignment `σ : ℕ → Bool`. -/
@[expose] def decodeRight {β γ : Type} {m : ℕ} (T : Tables β γ m) (σ : ℕ → Bool) (w : ℕ) :
    (γ → Bool) → Bool :=
  BitString.foldTable T.pivot fun f => σ (rightVar w (T.rightIdx f))

/-- Decode left Long Code tables from an assignment `σ : ℕ → Bool`. -/
@[expose] def decodeLeft {β γ : Type} {m : ℕ} (T : Tables β γ m) (σ : ℕ → Bool) (u : ℕ) :
    (β → Bool) → Bool :=
  fun g => σ (leftVar u (T.leftIdx g))

/-- Every decoded right table is folded (odd). -/
theorem isOdd_decodeRight {β γ : Type} {m : ℕ} (T : Tables β γ m) (σ : ℕ → Bool) (w : ℕ) :
    IsOdd (decodeRight T σ w) :=
  isOdd_foldTable T.pivot _

/-- Encode folded right tables `B` and left tables `A` into a single assignment `ℕ → Bool`. -/
noncomputable def encodeTables {β γ : Type} {m : ℕ} (T : Tables β γ m)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) (v : ℕ) : Bool :=
  if v % 2 = 0 then
    let p := Nat.unpair (v / 2)
    B p.1 (Function.invFun T.rightIdx p.2)
  else
    let p := Nat.unpair (v / 2)
    A p.1 (Function.invFun T.leftIdx p.2)

/-- Decoding right tables from `encodeTables T B A` recovers `B` whenever `B` is folded (odd). -/
theorem decodeRight_encodeTables {β γ : Type} {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w))
    (A : ℕ → (β → Bool) → Bool) (w : ℕ) :
    decodeRight T (encodeTables T B A) w = B w := by
  have hraw : (fun f => encodeTables T B A (rightVar w (T.rightIdx f))) = B w := by
    funext f
    simp only [encodeTables, rightVar, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by norm_num : 0 < 2), Nat.unpair_pair,
      Function.leftInverse_invFun hT.rightIdx_injective f]
  simpa only [decodeRight, hraw] using (hB w).foldTable_eq T.pivot

/-- Decoding left tables from `encodeTables T B A` recovers `A`. -/
theorem decodeLeft_encodeTables {β γ : Type} {m : ℕ} {T : Tables β γ m}
    (hT : T.Valid) (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) (u : ℕ) :
    decodeLeft T (encodeTables T B A) u = A u := by
  funext g
  have hmod : (2 * Nat.pair u (T.leftIdx g) + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * Nat.pair u (T.leftIdx g) + 1) / 2 = Nat.pair u (T.leftIdx g) := by omega
  simp only [decodeLeft, encodeTables, leftVar, hmod, ↓reduceIte, hdiv, Nat.unpair_pair,
    Function.leftInverse_invFun hT.leftIdx_injective g]

end Cslib.PCP.Hastad.Reduction
