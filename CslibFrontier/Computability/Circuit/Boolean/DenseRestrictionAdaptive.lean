/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AuxiliaryFormula
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Communication.DenseRestriction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Combinatorics.HalvingCover
import CslibFrontier.Foundations.Combinatorics.Janson
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Adaptive row summaries and strengthened restrictions for `U_m ⋄ KW_g`

This module formalizes five **original** structural and quantitative results motivated by
Question 7.3 of [ChukhinKulikovMihajlinSmal2026] (see Section 7, p. 23 of `arXiv:2611.36230v1`,
PDF p. 24). Specifically, Question 7.3 asks for the composition lower bound for **every**
sufficiently dense subset `X` of a suitable core `S^m`, whereas our main theorem
`le_ecomplexity_of_adaptive_summary` requires `X` (`X_fin`) to be a **union of adaptive
row-summary cells** (`(T, gᵐ)`-cells), so Question 7.3 itself remains open in full generality.
These results extend `CslibFrontier.Computability.Circuit.Boolean.AuxiliaryFormula` and
`CslibFrontier.Computability.Communication.DenseRestriction`.

1. **Monotone auxiliary selector-to-protocol converse (`exists_protocol_of_auxPositive`).**
   Converse to Lemma 6.1 (`exists_auxFormula`) of [ChukhinKulikovMihajlinSmal2026]: any
   De Morgan formula `φ(Z, p)` whose auxiliary variables `p_c` occur positively (`AuxSigned`)
   and which computes `p_{gᵐ(Z)}` on `X` converts back to a protocol solving `composeKW g` on
   `X × X` of depth at most `φ.depthWith binaryCost`.
2. **Two-label codeword slice reductions.** Comparable complete label fibers `c₀ < c₁` embed
   `KW_g` into `R_g(X)` with zero depth loss (`formulaDepth_le_ecomplexity_comparable_slice`), and
   incomparable fibers `c₀ ≠ c₁` reduce with at most `⌈log₂ n⌉` depth loss via a halving cover
   (`formulaDepth_le_ecomplexity_incomparable_slice`).
3. **Pointwise row-fiber bound (`card_rowFiber_le_of_hard`).** Under `(d, α)`-hardness on `S`
   (`HardSet`), any depth-`d` protocol forces every single-row fiber to size at most
   `(1/2 + α) |S|`.
4. **Adaptive row-summary density bound (`density_highCells_adaptive_le`).** For any adaptive
   row-query tree `T` making at most `b` queries per row whose leaf row conjunctions have
   `binaryCost` depth at most `d`, and any protocol of depth at most `d` under
   `HardSet g S (d + 1) α`, the union `adaptiveHighCells` of leaf cells `(R, c)` with conditional
   `X`-density at least `3/5` covers at most `(1/2 + 16 m α 2^b)^m` of `S^m`.
5. **Communication lower bound for adaptive cell unions
   (`le_ecomplexity_of_adaptive_summary`).** When `X_fin ⊆ S^m` is a union of `(T, gᵐ)`-cells with
   `|X_fin| / |S|^m ≥ 2 / 2^m` and `16 m^2 α 2^b ≤ 1/8`, every protocol for `R_g(X_fin)` has
   depth at least `d + 1` (distinct from full Question 7.3, which quantifies over arbitrary dense
   subsets of `S^m`).

## Main definitions

* `Cslib.Circuits.Boolean.AuxSigned`: syntactic sign invariant for auxiliary variables in
  `φ(Z, p)`.
* `Cslib.Circuits.Boolean.HardSet`: `(t, α)`-hard core `S ⊆ {0, 1}ⁿ` against depth-`t` formulas.
* `Cslib.Circuits.Boolean.boxSet`: axis-aligned row-filtered label cell inside `S^m`.
* `Cslib.Circuits.Boolean.RowQueryTree`: adaptive decision tree querying shallow row predicates.
* `Cslib.Circuits.Boolean.adaptiveHighCells`: union of heavy `(R, c)` leaf cells.

## Main results

* `Cslib.Circuits.Boolean.exists_protocol_of_auxPositive`: original converse to Lemma 6.1.
* `Cslib.Circuits.Boolean.formulaDepth_le_ecomplexity_comparable_slice`: lossless comparable-slice
  reduction.
* `Cslib.Circuits.Boolean.formulaDepth_le_ecomplexity_incomparable_slice`: incomparable-slice
  reduction with `Nat.clog 2 n` loss.
* `Cslib.Circuits.Boolean.card_rowFiber_le_of_hard`: pointwise row-fiber bound under `HardSet`.
* `Cslib.Circuits.Boolean.RowQueryTree.rowFormula_depth_le_of_predDepthLe`: `d₀ + ⌈log₂ b⌉`
  depth bound on leaf row conjunctions.
* `Cslib.Circuits.Boolean.density_highCells_adaptive_le`: adaptive-tree heavy-cell density bound.
* `Cslib.Circuits.Boolean.le_ecomplexity_of_adaptive_summary`: protocol depth lower bound on
  adaptive cell unions.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin, and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026], Question 7.3
  (`arXiv:2611.36230v1`, Section 7, p. 23; STOC submission 865).
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Communication Cslib.BitString Formula

variable {m n : ℕ}

/-! ### 1. Exact monotone selector-to-protocol converse -/

/-- Auxiliary variables `v ≥ m * n` appear with sign `sign` along a path from the root
(`sign = true` means positive / even number of negations). Matrix variables `v < m * n` may
appear with either sign. -/
@[expose] def AuxSigned (m n : ℕ) : Formula signature (m * n + 2 ^ m) → Bool → Prop
  | .input v, sign => sign = true ∨ (v : ℕ) < m * n
  | .gate op args, sign =>
    match op, args with
    | .const _, _ => True
    | .not, args => AuxSigned m n (args 0) (!sign)
    | .and, args => AuxSigned m n (args 0) sign ∧ AuxSigned m n (args 1) sign
    | .or, args => AuxSigned m n (args 0) sign ∧ AuxSigned m n (args 1) sign

private theorem run_kwProtocol_auxSigned [NeZero (m * n + 2 ^ m)]
    (φ : Formula signature (m * n + 2 ^ m)) (onAlice : Bool)
    {x y : BitString (m * n + 2 ^ m)} (hs : AuxSigned m n φ (!onAlice))
    (hx : φ.eval interpretation x = onAlice) (hy : φ.eval interpretation y = !onAlice) :
    x ((φ.kwProtocol onAlice).run x y) ≠ y ((φ.kwProtocol onAlice).run x y) ∧
      ((((φ.kwProtocol onAlice).run x y : ℕ) < m * n) ∨
        (x ((φ.kwProtocol onAlice).run x y) = false ∧
          y ((φ.kwProtocol onAlice).run x y) = true)) := by
  induction φ generalizing onAlice with
  | input v =>
    simp only [eval_input] at hx hy
    refine ⟨by simp [Formula.kwProtocol, hx, hy], ?_⟩
    by_cases hv : (v : ℕ) < m * n
    · exact Or.inl hv
    · have htrue : !onAlice = true := hs.resolve_right hv
      have hfalse : onAlice = false := by cases onAlice <;> simp_all
      subst hfalse
      exact Or.inr ⟨hx, hy⟩
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [eval_gate, interpretation] at hx hy
      cases onAlice <;> simp_all
    | not =>
      exact ih 0 (!onAlice) (by simpa [AuxSigned] using hs)
        (by simpa [interpretation] using hx) (by simpa [interpretation] using hy)
    | and =>
      rcases hs with ⟨hs0, hs1⟩
      simp only [eval_gate, interpretation] at hx hy
      cases onAlice
      · simp only [Bool.and_eq_false_iff, Bool.not_false, Bool.and_eq_true] at hx hy
        cases h : (args 0).eval interpretation x
        · simpa [Formula.kwProtocol, h] using ih 0 false hs0 h hy.1
        · simpa [Formula.kwProtocol, h] using ih 1 false hs1 (hx.resolve_left (by simp [h])) hy.2
      · simp only [Bool.and_eq_true, Bool.not_true, Bool.and_eq_false_iff] at hx hy
        cases h : (args 0).eval interpretation y
        · simpa [Formula.kwProtocol, h] using ih 0 true hs0 hx.1 h
        · simpa [Formula.kwProtocol, h] using ih 1 true hs1 hx.2 (hy.resolve_left (by simp [h]))
    | or =>
      rcases hs with ⟨hs0, hs1⟩
      simp only [eval_gate, interpretation] at hx hy
      cases onAlice
      · simp only [Bool.or_eq_false_iff, Bool.not_false, Bool.or_eq_true] at hx hy
        cases h : (args 0).eval interpretation y
        · simpa [Formula.kwProtocol, h] using ih 1 false hs1 hx.2 (hy.resolve_left (by simp [h]))
        · simpa [Formula.kwProtocol, h] using ih 0 false hs0 hx.1 h
      · simp only [Bool.or_eq_true, Bool.not_true, Bool.or_eq_false_iff] at hx hy
        cases h : (args 0).eval interpretation x
        · simpa [Formula.kwProtocol, h] using ih 1 true hs1 (hx.resolve_left (by simp [h])) hy.2
        · simpa [Formula.kwProtocol, h] using ih 0 true hs0 h hy.1

/-- **Converse to Lemma 6.1 (`exists_auxFormula` in [ChukhinKulikovMihajlinSmal2026]).** Any
formula `φ(Z, p)` whose auxiliary variables occur positively and which evaluates to `p_{gᵐ(Z)}` on
every `Z ∈ X` gives a protocol solving `composeKW g` on `X × X` of depth at most
`φ.depthWith binaryCost`. -/
theorem exists_protocol_of_auxPositive {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {φ : Formula signature (m * n + 2 ^ m)}
    (hpos : AuxSigned m n φ true)
    (hφ : ∀ Z ∈ X, ∀ q : BitString m → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z)) :
    ∃ p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)),
      p.Solves (composeKW g) X X ∧ p.depth ≤ φ.depthWith binaryCost := by
  have : NeZero (m * n + 2 ^ m) := ⟨by positivity⟩
  let qA (A : Fin m → BitString n) : BitString m → Bool := fun c => decide (c ≠ rowValues g A)
  let qB (B : Fin m → BitString n) : BitString m → Bool := fun c => decide (c = rowValues g B)
  let proj : Fin (m * n + 2 ^ m) → Option (Fin m × Fin n) := fun v =>
    if h : (v : ℕ) < m * n then some (finProdFinEquiv.symm ⟨v, h⟩) else none
  let p := ((φ.kwProtocol false).comap (fun A => auxInput A (qA A))
    (fun B => auxInput B (qB B))).map proj
  refine ⟨p, fun A hA B hB => ?_, ?_⟩
  · have hstep := run_kwProtocol_auxSigned φ false hpos
      (by simpa [qA] using hφ A hA (qA A)) (by simpa [qB] using hφ B hB (qB B))
    dsimp [p, proj]
    rw [Protocol.run_map, Protocol.run_comap]
    set v := (φ.kwProtocol false).run (auxInput A (qA A)) (auxInput B (qB B))
    change auxInput A (qA A) v ≠ auxInput B (qB B) v ∧
      ((v : ℕ) < m * n ∨ (auxInput A (qA A) v = false ∧ auxInput B (qB B) v = true)) at hstep
    by_cases hv : (v : ℕ) < m * n
    · simp only [hv, ↓reduceDIte, composeKW]
      have hmat : v = matrixVar (finProdFinEquiv.symm ⟨v, hv⟩).fst
          (finProdFinEquiv.symm ⟨v, hv⟩).snd := by
        apply Fin.ext
        dsimp [matrixVar]
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      have hne := hstep.1
      rw [hmat, auxInput_matrixVar, auxInput_matrixVar] at hne
      exact hne
    · simp only [hv, ↓reduceDIte, composeKW]
      obtain ⟨hx0, hy1⟩ := hstep.2.resolve_left hv
      have haux : v = auxVar (n := n) ((equivFin m).symm ⟨v - m * n, by omega⟩) := by
        apply Fin.ext
        dsimp [auxVar]
        rw [Equiv.apply_symm_apply]
        exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hv)).symm
      rw [haux] at hx0 hy1
      rw [auxInput_auxVar] at hx0
      rw [auxInput_auxVar] at hy1
      simp only [qA, qB, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hx0 hy1
      intro i
      exact congrFun (hx0.symm.trans hy1) i
  · dsimp [p]
    rw [Protocol.depth_map, Protocol.depth_comap]
    exact Formula.depth_kwProtocol_le φ false

/-! ### 2. Comparable and incomparable two-label codeword slices -/

private theorem formulaDepth_eq_zero_of_const {g : BitString n → Bool}
    (hconst : (¬∃ x₀, g x₀ = false) ∨ ¬∃ x₁, g x₁ = true) : formulaDepth g = 0 := by
  have hc : ∃ b : Bool, ∀ x, g x = b := by
    rcases hconst with h | h
    · exact ⟨true, fun x => Bool.eq_true_of_not_eq_false fun hx => h ⟨x, hx⟩⟩
    · exact ⟨false, fun x => Bool.eq_false_of_not_eq_true fun hx => h ⟨x, hx⟩⟩
  rcases hc with ⟨b, hb⟩
  exact Nat.eq_zero_of_le_zero
    ((formulaDepth_le (F := .const b) fun x => by simp [hb x]).trans (by simp))

private def compSliceEmbed (c₀ c₁ : BitString m) (x₀ x₁ x : BitString n) : Fin m → BitString n :=
  fun i => if c₀ i = c₁ i then (if c₀ i then x₁ else x₀) else x

private theorem rowValues_compSliceEmbed {g : BitString n → Bool} {c₀ c₁ : BitString m}
    (hcomp : ∀ i, c₀ i = true → c₁ i = true) {x₀ x₁ : BitString n}
    (hx₀ : g x₀ = false) (hx₁ : g x₁ = true) (x : BitString n) :
    rowValues g (compSliceEmbed c₀ c₁ x₀ x₁ x) = if g x then c₁ else c₀ := by
  funext i
  dsimp only [rowValues, compSliceEmbed]
  have h := hcomp i
  cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> cases hgx : g x <;> simp_all

/-- **Lossless comparable codeword slice.** If `c₀ < c₁` (componentwise `c₀ ≤ c₁` with `c₀ ≠ c₁`)
and `X` contains both complete label fibers `gᵐ = c₀` and `gᵐ = c₁`, then `D(g) ≤ CC(R_g(X))`
with zero depth loss (because `composeKW g` allows repeated rows). -/
theorem formulaDepth_le_ecomplexity_comparable_slice {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {c₀ c₁ : BitString m} (hne : c₀ ≠ c₁)
    (hcomp : ∀ i, c₀ i = true → c₁ i = true)
    (hsub : {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ⊆ X) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) X X := by
  by_cases h01 : (∃ x₀, g x₀ = false) ∧ ∃ x₁, g x₁ = true
  · rcases h01 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
    have hn_pos : 0 < n := by
      by_contra hle
      have hn0 : n = 0 := by omega
      subst hn0
      have : x₀ = x₁ := funext fun j => Fin.elim0 j
      exact Bool.false_ne_true (hx₀.symm.trans (this ▸ hx₁))
    let fallback : Fin n := ⟨0, hn_pos⟩
    let emb := compSliceEmbed c₀ c₁ x₀ x₁
    refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
    let qKW : KWProtocol (Fin n) := (p.comap emb emb).map fun o => Option.elim o fallback Prod.snd
    have hsol : qKW.Solves DiffersAt {x | g x = true} {y | g y = false} := by
      intro x hx y hy
      have hrx : rowValues g (emb x) = c₁ := by
        rw [rowValues_compSliceEmbed hcomp hx₀ hx₁ x, hx]
        rfl
      have hry : rowValues g (emb y) = c₀ := by
        rw [rowValues_compSliceEmbed hcomp hx₀ hx₁ y, hy]
        rfl
      have hcompXY := hp (emb x) (hsub (Or.inr hrx)) (emb y) (hsub (Or.inl hry))
      dsimp [qKW]
      rw [Protocol.run_map, Protocol.run_comap]
      cases hrun : p.run (emb x) (emb y) with
      | none =>
        rw [hrun] at hcompXY
        have hrv : rowValues g (emb x) = rowValues g (emb y) := funext fun i => hcompXY i
        rw [hrx, hry] at hrv
        exact absurd hrv.symm hne
      | some ij =>
        rw [hrun] at hcompXY
        change emb x ij.1 ij.2 ≠ emb y ij.1 ij.2 at hcompXY
        change x ij.2 ≠ y ij.2
        dsimp only [emb, compSliceEmbed] at hcompXY
        by_cases hci : c₀ ij.1 = c₁ ij.1
        · simp only [hci, ↓reduceIte] at hcompXY
          exact absurd rfl hcompXY
        · simp only [hci, ↓reduceIte] at hcompXY
          exact hcompXY
    obtain ⟨F, hF, hFd⟩ := exists_formula_of_solves hsol
    have hqd : qKW.depth ≤ p.depth := by
      dsimp [qKW]
      rw [Protocol.depth_map, Protocol.depth_comap]
    exact_mod_cast (formulaDepth_le hF).trans (hFd.trans hqd)
  · rw [not_and_or] at h01
    rw [formulaDepth_eq_zero_of_const h01]
    simp

private def pairSliceEmbed (c₀ c₁ : BitString m) (x₀ x₁ u v : BitString n) :
    Fin m → BitString n :=
  fun i => if c₀ i = c₁ i then (if c₀ i then x₁ else x₀)
    else if c₀ i = false then u else v

private theorem rowValues_pairSliceEmbed {g : BitString n → Bool} {c₀ c₁ : BitString m}
    {x₀ x₁ u v : BitString n} (hx₀ : g x₀ = false) (hx₁ : g x₁ = true) (b : Bool)
    (hu : g u = b) (hv : g v = !b) :
    rowValues g (pairSliceEmbed c₀ c₁ x₀ x₁ u v) = if b then c₁ else c₀ := by
  funext i
  dsimp only [rowValues, pairSliceEmbed]
  cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> cases b <;> simp_all

private noncomputable def twoBlockFormula (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ : BitString n) : Formula signature (2 * n) :=
  φ.bind (Fin.addCases
    (fun a =>
      if c₀ (finProdFinEquiv.symm a).fst = c₁ (finProdFinEquiv.symm a).fst then
        .const (if c₀ (finProdFinEquiv.symm a).fst then x₁ (finProdFinEquiv.symm a).snd
          else x₀ (finProdFinEquiv.symm a).snd)
      else if c₀ (finProdFinEquiv.symm a).fst = false then
        .input (finProdFinEquiv (0, (finProdFinEquiv.symm a).snd))
      else .input (finProdFinEquiv (1, (finProdFinEquiv.symm a).snd)))
    (fun c => .const (decide ((equivFin m).symm c = c₁))))

private theorem depthWith_twoBlockFormula_le (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ : BitString n) :
    (twoBlockFormula φ c₀ c₁ x₀ x₁).depthWith binaryCost ≤ φ.depthWith binaryCost := by
  refine (depthWith_bind_le (c := 0) (fun v => ?_) φ).trans (by simp)
  cases v using Fin.addCases with
  | left a =>
    simp only [Fin.addCases_left]
    split_ifs <;> simp
  | right c => simp

private def placePair (u v : BitString n) : BitString (2 * n) :=
  blocksEquiv.symm fun k : Fin 2 => if k = 0 then u else v

private theorem placePair_apply (u v : BitString n) (k : Fin 2) (j : Fin n) :
    placePair u v (finProdFinEquiv (k, j)) = if k = 0 then u j else v j := by
  have h := congrFun
    (congrFun (block_blocksEquiv_symm fun k : Fin 2 => if k = 0 then u else v) k) j
  change block (placePair u v) k j = _ at h
  rw [block_apply] at h
  fin_cases k <;> exact h

private theorem eval_twoBlockFormula (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ u v : BitString n) :
    (twoBlockFormula φ c₀ c₁ x₀ x₁).eval interpretation (placePair u v) =
      φ.eval interpretation (auxInput (pairSliceEmbed c₀ c₁ x₀ x₁ u v) fun c =>
        decide (c = c₁)) := by
  rw [twoBlockFormula, eval_bind]
  congr 1
  funext v
  refine Fin.addCases (fun a => ?_) (fun c => ?_) v
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [Fin.addCases_left, Equiv.symm_apply_apply]
    change _ = auxInput _ _ (matrixVar i j)
    rw [auxInput_matrixVar]
    dsimp [pairSliceEmbed]
    split_ifs <;> simp [placePair_apply]
  · simp [auxInput]

private noncomputable def specializePair (F : Formula signature (2 * n)) (side : Fin 2)
    (w : BitString n) : Formula signature n :=
  F.bind fun p => if (finProdFinEquiv.symm p).fst = side then
    .input (finProdFinEquiv.symm p).snd else .const (w (finProdFinEquiv.symm p).snd)

private theorem eval_specializePair (F : Formula signature (2 * n)) (side : Fin 2)
    (w x : BitString n) :
    (specializePair F side w).eval interpretation x =
      F.eval interpretation (if side = 0 then placePair x w else placePair w x) := by
  rw [specializePair, eval_bind]
  congr 1
  funext p
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Equiv.symm_apply_apply]
  fin_cases side <;> fin_cases k <;> simp [placePair_apply]

private theorem depthWith_specializePair_le (F : Formula signature (2 * n)) (side : Fin 2)
    (w : BitString n) :
    (specializePair F side w).depthWith binaryCost ≤ F.depthWith binaryCost := by
  refine (depthWith_bind_le (c := 0) (fun p => ?_) F).trans (by simp)
  split_ifs <;> simp

/-- **Incomparable codeword slice (`O(log n)` loss).** If `c₀ ≠ c₁` and `X` contains both
complete label fibers `gᵐ = c₀` and `gᵐ = c₁`, then `D(g) ≤ CC(R_g(X)) + ⌈log₂ n⌉`. -/
theorem formulaDepth_le_ecomplexity_incomparable_slice {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {c₀ c₁ : BitString m} (hne : c₀ ≠ c₁)
    (hsub : {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ⊆ X) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) X X + Nat.clog 2 n := by
  by_cases h01 : (∃ x₀, g x₀ = false) ∧ ∃ x₁, g x₁ = true
  · rcases h01 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
    have hnat : ((formulaDepth g - Nat.clog 2 n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (composeKW g) X X := by
      refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
      obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
      let F := twoBlockFormula φ c₀ c₁ x₀ x₁
      have hFd : F.depthWith binaryCost ≤ p.depth := (depthWith_twoBlockFormula_le ..).trans hφd
      let F₀ : Finset (BitString n) := Finset.univ.filter fun x => g x = false
      have hF0_card : F₀.card + 1 ≤ 2 ^ n := by
        have hx₁_not : x₁ ∉ F₀ := by simp [F₀, hx₁]
        have hlt : F₀.card < (Finset.univ : Finset (BitString n)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq =>
            hx₁_not (heq ▸ Finset.mem_univ x₁)⟩)
        simpa [BitString] using hlt
      have hF01 (u v : BitString n) (b : Bool) (hu : g u = b) (hv : g v = !b) :
          F.eval interpretation (placePair u v) = b := by
        have hmem : pairSliceEmbed c₀ c₁ x₀ x₁ u v ∈ X := by
          refine hsub ?_
          simp only [Set.mem_ofPred_eq, rowValues_pairSliceEmbed hx₀ hx₁ b hu hv]
          cases b <;> simp
        rw [eval_twoBlockFormula, hφ _ hmem, rowValues_pairSliceEmbed hx₀ hx₁ b hu hv]
        cases b <;> simp [hne]
      let M : BitString n → BitString n → Bool := fun u v => F.eval interpretation (placePair u v)
      have hcov_spec : ∃ (b : Bool) (ws : List (BitString n)),
          (∀ w ∈ ws, w ∈ F₀) ∧ ws.length ≤ Nat.clog 2 (F₀.card + 1) ∧
            ∀ y ∈ F₀, ∃ w ∈ ws, (if b then !(M y w) else M w y) = true := by
        rcases Finset.exists_cover_zero_or_one M F₀ F₀ with
          ⟨cs, hcs, hlen, hcov⟩ | ⟨rs, hrs, hlen, hcov⟩
        · exact ⟨true, cs, hcs, hlen, fun y hy => by
            obtain ⟨c, hc, hMc⟩ := hcov y hy
            exact ⟨c, hc, by simp [hMc]⟩⟩
        · exact ⟨false, rs, hrs, hlen, fun y hy => by
            obtain ⟨r, hr, hMr⟩ := hcov y hy
            exact ⟨r, hr, by simp [hMr]⟩⟩
      obtain ⟨b, ws, hws, hlen, hcov⟩ := hcov_spec
      let item : BitString n → Formula signature n := fun w =>
        if b then (specializePair F 0 w).not else specializePair F 1 w
      let G : Formula signature n := (Formula.orList (ws.map item)).not
      have hGc : G.Computes interpretation g := by
        intro y
        have hitem (w : BitString n) :
            (item w).eval interpretation y = if b then !(M y w) else M w y := by
          cases b <;> simp [item, M, eval_specializePair]
        dsimp only [G]
        rw [eval_not, eval_orList, List.any_map]
        cases hy : g y
        · obtain ⟨w, hw, hMw⟩ := hcov y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
          have htrue : ws.any ((fun H => H.eval interpretation y) ∘ item) = true :=
            List.any_eq_true.2 ⟨w, hw, by simp [hitem, hMw]⟩
          rw [htrue]
          rfl
        · have hfalse : ws.any ((fun H => H.eval interpretation y) ∘ item) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
            rintro ⟨w, hw, hMw⟩
            simp only [Function.comp_def, hitem] at hMw
            have hwg := (Finset.mem_filter.1 (hws w hw)).2
            cases b
            · simp [M, hF01 w y false hwg hy] at hMw
            · simp [M, hF01 y w true hy hwg] at hMw
          rw [hfalse]
          rfl
      have hGd : G.depthWith binaryCost ≤ F.depthWith binaryCost + Nat.clog 2 n := by
        dsimp only [G]
        rw [depthWith_not, binaryCost_not, add_zero]
        refine (depthWith_binaryCost_orList_le (d := F.depthWith binaryCost) fun H hH =>
          ?_).trans ?_
        · rcases List.mem_map.1 hH with ⟨w, -, rfl⟩
          cases b <;> simp [item, depthWith_specializePair_le]
        · rw [List.length_map]
          exact Nat.add_le_add_left (Nat.clog_mono_right 2 (hlen.trans (Nat.clog_le_of_le_pow
            hF0_card))) _
      have hsub_le : formulaDepth g - Nat.clog 2 n ≤ p.depth :=
        Nat.sub_le_of_le_add ((formulaDepth_le hGc).trans (hGd.trans (Nat.add_le_add_right hFd _)))
      exact_mod_cast hsub_le
    have hcast : (formulaDepth g : ℕ∞) ≤
        ((formulaDepth g - Nat.clog 2 n : ℕ) : ℕ∞) + (Nat.clog 2 n : ℕ∞) := by
      exact_mod_cast (by omega : formulaDepth g ≤ (formulaDepth g - Nat.clog 2 n) + Nat.clog 2 n)
    exact hcast.trans (add_le_add hnat le_rfl)
  · rw [not_and_or] at h01
    rw [formulaDepth_eq_zero_of_const h01]
    simp

/-! ### 3. Pointwise row-fiber bound and single-row conditioning -/

/-- A nonempty core `S ⊆ {0, 1}ⁿ` is `(t, α)`-hard for `g` when every De Morgan formula of
`binaryCost` depth at most `t` agrees with `g` on at most `(1/2 + α) |S|` points of `S`. -/
@[expose] def HardSet (g : BitString n → Bool) (S : Finset (BitString n))
    (t : ℕ) (α : ℝ) : Prop :=
  S.Nonempty ∧ ∀ h : Formula signature n, h.depthWith binaryCost ≤ t →
    ((S.filter fun x => h.eval interpretation x = g x).card : ℝ) ≤ (1 / 2 + α) * S.card

private theorem card_filter_g_not (S : Finset (BitString n)) (g : BitString n → Bool) (b : Bool) :
    ((S.filter fun x => g x = b).card : ℝ) +
      ((S.filter fun x => g x = !b).card : ℝ) = S.card := by
  have hc := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => g x = b)
  have hsub : S.filter (fun x => ¬(g x = b)) = S.filter fun x => g x = !b := by
    ext x; cases g x <;> cases b <;> simp
  rw [hsub] at hc; exact_mod_cast hc

private theorem HardSet.nonneg {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} {α : ℝ} (hhard : HardSet g S t α) : 0 ≤ α := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have h0 := hhard.2 (.const false) (by simp)
  have h1 := hhard.2 (.const true) (by simp)
  have heq (b : Bool) : (S.filter fun x =>
      (Formula.const b : Formula signature n).eval interpretation x = g x) =
      S.filter fun x => g x = b := by ext x; cases g x <;> cases b <;> simp
  rw [heq false] at h0; rw [heq true] at h1
  have hsum := card_filter_g_not S g false
  simp only [Bool.not_false] at hsum
  nlinarith

/-- **Pointwise row-fiber bound.** Under `(d, α)`-hardness on `S`, if `R_g(X)` has a protocol of
depth at most `d`, then every single-row fiber `{x ∈ S | Z[i ← x] ∈ X}` has size at most
`(1/2 + α) |S|`. -/
theorem card_rowFiber_le_of_hard {g : BitString n → Bool} {S : Finset (BitString n)}
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)] {d : ℕ} {α : ℝ}
    (hhard : HardSet g S d α)
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d)
    (Z : Fin m → BitString n) (i : Fin m) :
    ((S.filter fun x => Function.update Z i x ∈ X).card : ℝ) ≤ (1 / 2 + α) * S.card := by
  classical
  obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
  let q : BitString m → Bool := fun c => c i
  let h := specializeRow φ Z i q
  have hhd : h.depthWith binaryCost ≤ d :=
    (depthWith_specializeRow_le φ Z i q).trans (hφd.trans hpd)
  have hsub : (S.filter fun x => Function.update Z i x ∈ X) ⊆
      S.filter fun x => h.eval interpretation x = g x := by
    intro x hx
    rcases Finset.mem_filter.1 hx with ⟨hxS, hxX⟩
    refine Finset.mem_filter.2 ⟨hxS, ?_⟩
    rw [eval_specializeRow, hφ _ hxX]
    simp [q, rowValues]
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hhard.2 h hhd)

private theorem card_filter_g_bounds {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} {α : ℝ} (hhard : HardSet g S t α) {A : Formula signature n}
    (hAd : A.depthWith binaryCost ≤ t) (b : Bool) :
    ((S.filter fun x => A.eval interpretation x = true).card : ℝ) / 2 - α * S.card ≤
      (((S.filter fun x => A.eval interpretation x = true).filter fun x => g x = b).card : ℝ) ∧
    (((S.filter fun x => A.eval interpretation x = true).filter fun x => g x = b).card : ℝ) ≤
      ((S.filter fun x => A.eval interpretation x = true).card : ℝ) / 2 + α * S.card := by
  let SA := S.filter fun x => A.eval interpretation x = true
  let SC := S.filter fun x => ¬(A.eval interpretation x = true)
  have hsplit_S : (SA.card : ℝ) + SC.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := S) (p := fun x => A.eval interpretation x = true)
  have h_upper (b' : Bool) :
      ((SA.filter fun x => g x = b').card : ℝ) ≤ (SA.card : ℝ) / 2 + α * S.card := by
    let F : Formula signature n := if b' then A else A.not
    have hsplit (H : Formula signature n) (hH : H.depthWith binaryCost ≤ t) :
        ((SA.filter fun x => H.eval interpretation x = g x).card : ℝ) +
          ((SC.filter fun x => H.eval interpretation x = g x).card : ℝ) ≤ (1 / 2 + α) * S.card := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := S.filter fun x => H.eval interpretation x = g x)
        (p := fun x => A.eval interpretation x = true)
      rw [Finset.filter_comm (p := fun x => H.eval interpretation x = g x)
            (q := fun x => A.eval interpretation x = true),
          Finset.filter_comm (p := fun x => H.eval interpretation x = g x)
            (q := fun x => ¬(A.eval interpretation x = true))] at hc
      rw [← Nat.cast_add]
      exact (Nat.cast_le (α := ℝ).2 hc.le).trans (hhard.2 H hH)
    have h1 := hsplit F (by cases b' <;> simp [F, hAd])
    have h2 := hsplit (.const b') (by simp)
    have heqA : (SA.filter fun x => F.eval interpretation x = g x) =
        SA.filter fun x => g x = b' := by
      ext x; cases hAx : A.eval interpretation x <;> cases g x <;> cases b' <;> simp [SA, F, hAx]
    have heqC : (SC.filter fun x => F.eval interpretation x = g x) =
        SC.filter fun x => g x = !b' := by
      ext x; cases hAx : A.eval interpretation x <;> cases g x <;> cases b' <;> simp [SC, F, hAx]
    have heqc (U : Finset (BitString n)) : (U.filter fun x =>
        (Formula.const b' : Formula signature n).eval interpretation x = g x) =
        U.filter fun x => g x = b' := by ext x; cases g x <;> cases b' <;> simp
    rw [heqA, heqC] at h1; rw [heqc SA, heqc SC] at h2
    linarith [card_filter_g_not SC g b']
  exact ⟨by linarith [card_filter_g_not SA g b, h_upper (!b)], h_upper b⟩

private theorem two_mul_alpha_lt {m : ℕ} (hm : 1 ≤ m) {α β : ℝ}
    (hα : 0 ≤ α) (hβ_pos : 0 < β) (hβ_lb : 32 * m * α ≤ β) : 2 * α < β := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hα0 : α = 0
  · simpa [hα0] using hβ_pos
  · nlinarith [lt_of_le_of_ne hα (Ne.symm hα0)]

private theorem abs_cond_sub_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {d : ℕ} (hm : 1 ≤ m) {α : ℝ} (hhard : HardSet g S (d + 1) α)
    {B H : Formula signature n} (hBd : B.depthWith binaryCost ≤ d)
    (hHd : H.depthWith binaryCost ≤ d)
    (hβ_pos : 0 < ((S.filter fun x => B.eval interpretation x = true).card : ℝ) / S.card)
    (hβ_lb : 32 * m * α ≤ ((S.filter fun x => B.eval interpretation x = true).card : ℝ) / S.card)
    (b₀ b₁ : Bool) :
    let SB := S.filter fun x => B.eval interpretation x = true
    (((SB.filter fun x => g x = b₀).filter fun x => H.eval interpretation x = true).card : ℝ) /
        ((SB.filter fun x => g x = b₀).card : ℝ) -
      (((SB.filter fun x => g x = b₁).filter fun x => H.eval interpretation x = true).card : ℝ) /
        ((SB.filter fun x => g x = b₁).card : ℝ) ≤ 2 / (16 * m - 1 : ℝ) := by
  intro SB
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hα_nonneg : 0 ≤ α := hhard.nonneg
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set β : ℝ := (SB.card : ℝ) / S.card
  have h2α : 2 * α < β := two_mul_alpha_lt hm hα_nonneg hβ_pos hβ_lb
  have hBpos : (0 : ℝ) < SB.card := (div_pos_iff_of_pos_right hSpos).1 hβ_pos
  set SE := SB.filter fun x => H.eval interpretation x = true
  set SBE := SB.filter fun x => ¬(H.eval interpretation x = true)
  set p : ℝ := (SE.card : ℝ) / SB.card
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hBpos.le
  have hp1 : p ≤ 1 :=
    (div_le_one hBpos).2 (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _)))
  have hsplitE : (SE.card : ℝ) + SBE.card = SB.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := SB)
      (p := fun x => H.eval interpretation x = true)
  have hpSE : p * SB.card = SE.card := div_mul_cancel₀ _ hBpos.ne'
  have hpSBE : (1 - p) * SB.card = SBE.card := by linarith
  have hpt (b : Bool) :
      |((SE.filter fun x => g x = b).card : ℝ) /
          ((SB.filter fun x => g x = b).card : ℝ) - p| ≤ α / (β / 2 - α) := by
    have hB_b := card_filter_g_bounds hhard (hBd.trans (Nat.le_succ d)) b
    have hE_b := card_filter_g_bounds hhard (A := B.and H) (by
      simp only [depthWith_and, binaryCost_and]; exact Nat.add_le_add_right (max_le hBd hHd) 1) b
    have hBE_b := card_filter_g_bounds hhard (A := B.and H.not) (by
      simp only [depthWith_and, depthWith_not, binaryCost_and, binaryCost_not, add_zero]
      exact Nat.add_le_add_right (max_le hBd hHd) 1) b
    rw [show (S.filter fun x => (B.and H).eval interpretation x = true) = SE by
      ext x; simp [SE, SB, Finset.mem_filter, and_assoc]] at hE_b
    rw [show (S.filter fun x => (B.and H.not).eval interpretation x = true) = SBE by
      ext x; simp [SBE, SB, Finset.mem_filter, and_assoc]] at hBE_b
    have hsplitEg :
        ((SE.filter fun x => g x = b).card : ℝ) + ((SBE.filter fun x => g x = b).card : ℝ) =
          ((SB.filter fun x => g x = b).card : ℝ) := by
      have hc := Finset.card_filter_add_card_filter_not (s := SB.filter fun x => g x = b)
        (p := fun x => H.eval interpretation x = true)
      rw [Finset.filter_comm (p := fun x => g x = b) (q := fun x => H.eval interpretation x = true),
        Finset.filter_comm (p := fun x => g x = b)
          (q := fun x => ¬(H.eval interpretation x = true))] at hc
      exact_mod_cast hc
    have hnum_abs :
        |((SE.filter fun x => g x = b).card : ℝ) -
          p * (SB.filter fun x => g x = b).card| ≤ α * S.card := by
      rw [abs_le]
      constructor <;> nlinarith [hE_b.1, hE_b.2, hBE_b.1, hBE_b.2, hB_b.1, hB_b.2]
    have hBg_lb : (β / 2 - α) * S.card ≤ (SB.filter fun x => g x = b).card := by
      have : β * S.card = SB.card := div_mul_cancel₀ _ hSpos.ne'
      linarith [hB_b.1]
    have hden_pos : 0 < (β / 2 - α) * S.card := mul_pos (by linarith) hSpos
    have hBg_pos : (0 : ℝ) < (SB.filter fun x => g x = b).card := lt_of_lt_of_le hden_pos hBg_lb
    rw [show ((SE.filter fun x => g x = b).card : ℝ) / (SB.filter fun x => g x = b).card - p =
        (((SE.filter fun x => g x = b).card : ℝ) - p * (SB.filter fun x => g x = b).card) /
          (SB.filter fun x => g x = b).card by field_simp, abs_div, abs_of_pos hBg_pos]
    calc _ ≤ (α * S.card) / ((β / 2 - α) * S.card) :=
          div_le_div₀ (by positivity) hnum_abs hden_pos hBg_lb
      _ = α / (β / 2 - α) := mul_div_mul_right _ _ hSpos.ne'
  have hb0 := (abs_le.1 (hpt b₀)).2
  have hb1 := (abs_le.1 (hpt b₁)).1
  rw [Finset.filter_comm (s := SB) (p := fun x => g x = b₀)
      (q := fun x => H.eval interpretation x = true),
    Finset.filter_comm (s := SB) (p := fun x => g x = b₁)
      (q := fun x => H.eval interpretation x = true)]
  have hden : (0 : ℝ) < β / 2 - α := by linarith
  have hbound : 2 * α / (β / 2 - α) ≤ 2 / (16 * m - 1 : ℝ) := by
    rw [div_le_div_iff₀ hden (by linarith : (0 : ℝ) < 16 * m - 1)]
    nlinarith
  linarith [show 2 * α / (β / 2 - α) = α / (β / 2 - α) + α / (β / 2 - α) by ring]

/-! ### 4. Axis-aligned cells and hybrid uniqueness -/

/-- Axis-aligned `(B, gᵐ = c)` cell in `S^m`. -/
@[expose] def boxSet (S : Finset (BitString n)) (B : Fin m → Formula signature n)
    (g : BitString n → Bool) (c : BitString m) : Finset (Fin m → BitString n) :=
  Fintype.piFinset fun i => (S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
    g x = c i

private theorem card_boxSet (S : Finset (BitString n)) (B : Fin m → Formula signature n)
    (g : BitString n → Bool) (c : BitString m) :
    (boxSet S B g c).card =
      ∏ i : Fin m, ((S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
        g x = c i).card :=
  Fintype.card_piFinset _

private theorem prob_boxSet_eq_avg_row (S : Finset (BitString n))
    (B : Fin m → Formula signature n) (g : BitString n → Bool) (c : BitString m) (i : Fin m)
    (P : (Fin m → BitString n) → Bool) :
    let RowPart := (S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
      g x = c i
    let BoxRest := Fintype.piFinset fun j : {j : Fin m // j ≠ i} =>
      (S.filter fun x => (B j.val).eval interpretation x = true).filter fun x => g x = c j.val
    (((boxSet S B g c).filter fun Z => P Z = true).card : ℝ) / (boxSet S B g c).card =
      (∑ y ∈ BoxRest, ((RowPart.filter fun x =>
        P ((Equiv.piSplitAt i fun _ : Fin m => BitString n).symm (x, y)) = true).card : ℝ) /
        RowPart.card) / BoxRest.card := by
  intro RowPart BoxRest
  let e := Equiv.piSplitAt i fun _ : Fin m => BitString n
  have hcount (Q : (Fin m → BitString n) → Bool) :
      ((boxSet S B g c).filter fun Z => Q Z = true).card =
        ∑ y ∈ BoxRest, (RowPart.filter fun x => Q (e.symm (x, y)) = true).card := by
    have hmem_rest : ∀ Z ∈ (boxSet S B g c).filter fun Z => Q Z = true, (e Z).2 ∈ BoxRest :=
      fun Z hZ => Fintype.mem_piFinset.2 fun j =>
        Fintype.mem_piFinset.1 (Finset.mem_filter.1 hZ).1 j.val
    rw [Finset.card_eq_sum_card_fiberwise (f := fun Z => (e Z).2) (t := BoxRest) hmem_rest]
    refine Finset.sum_congr rfl fun y hy => Finset.card_bij (fun Z _ => Z i) ?_ ?_ ?_
    · intro Z hZ
      rcases Finset.mem_filter.1 hZ with ⟨hZf, hZy⟩
      rcases Finset.mem_filter.1 hZf with ⟨hZb, hQ⟩
      exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hZb i, by
        rwa [show e.symm (Z i, y) = Z by rw [← hZy]; exact e.symm_apply_apply Z]⟩
    · intro Z₁ hZ₁ Z₂ hZ₂ hZi
      exact e.injective (Prod.ext hZi ((Finset.mem_filter.1 hZ₁).2.trans
        (Finset.mem_filter.1 hZ₂).2.symm))
    · intro x hx
      rcases Finset.mem_filter.1 hx with ⟨hxR, hQ⟩
      refine ⟨e.symm (x, y), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, hQ⟩, ?_⟩, ?_⟩
      · refine Fintype.mem_piFinset.2 fun j => ?_
        rw [Equiv.piSplitAt_symm_apply]
        split_ifs with hj
        · subst hj
          exact hxR
        · exact Fintype.mem_piFinset.1 hy ⟨j, hj⟩
      · funext j
        simp [e]
      · simp [e]
  have hfilt := hcount P
  have htot := hcount (fun _ => true)
  simp only [Finset.filter_true, Finset.sum_const, smul_eq_mul] at htot
  rw [hfilt, htot, Nat.cast_mul, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_inv_rev, mul_assoc]

private theorem hybrid_boxSet_uniqueness {g : BitString n → Bool} {S : Finset (BitString n)}
    {d : ℕ} (hm : 1 ≤ m) {α : ℝ} (hhard : HardSet g S (d + 1) α)
    {B : Fin m → Formula signature n} (hBd : ∀ i, (B i).depthWith binaryCost ≤ d)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d)
    {c₀ c₁ : BitString m} (hc₀_ne : (boxSet S B g c₀).Nonempty)
    (hc₀_heavy : (3 / 5 : ℝ) * (boxSet S B g c₀).card ≤ ((boxSet S B g c₀).filter fun Z =>
      Z ∈ X).card)
    (hc₁_heavy : (3 / 5 : ℝ) * (boxSet S B g c₁).card ≤ ((boxSet S B g c₁).filter fun Z =>
      Z ∈ X).card)
    (hsmall : ∀ i : Fin m,
      ((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card < 32 * m * α →
        c₀ i = c₁ i) :
    c₀ = c₁ := by
  by_contra hne
  obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
  obtain ⟨Z₀, hZ₀⟩ := hc₀_ne
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  let q : BitString m → Bool := fun c => decide (c = c₀)
  let ψ : (Fin m → BitString n) → Bool := fun Z => φ.eval interpretation (auxInput Z q)
  let hyb : ℕ → BitString m := fun r i => if (i : ℕ) < r then c₁ i else c₀ i
  have hhyb0 : hyb 0 = c₀ := funext fun i => by simp [hyb]
  have hhybm : hyb m = c₁ := funext fun i => by simp [hyb, i.isLt]
  let RowSet (i : Fin m) := S.filter fun x => (B i).eval interpretation x = true
  let RowPart (i : Fin m) (b : Bool) := (RowSet i).filter fun x => g x = b
  have hrow_pos (i : Fin m) : 0 < ((RowSet i).card : ℝ) / S.card := div_pos (Nat.cast_pos.2
    (Finset.card_pos.2 ⟨Z₀ i, (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZ₀ i)).1⟩)) hSpos
  have hrow_ne (r : ℕ) (i : Fin m) : (RowPart i (hyb r i)).Nonempty := by
    by_cases hci : c₀ i = c₁ i
    · exact ⟨Z₀ i, (by simp [hyb, hci] : hyb r i = c₀ i) ▸ Fintype.mem_piFinset.1 hZ₀ i⟩
    · have h2α : 2 * α * S.card < (S.filter fun x => (B i).eval interpretation x = true).card :=
        (lt_div_iff₀ hSpos).1
          (two_mul_alpha_lt hm hhard.nonneg (hrow_pos i) (not_lt.1 fun h => hci (hsmall i h)))
      have hb := (card_filter_g_bounds hhard ((hBd i).trans (Nat.le_succ d)) (hyb r i)).1
      exact Finset.card_pos.1 ((Nat.cast_pos (α := ℝ)).1 (lt_of_lt_of_le (by linarith) hb))
  have hbox_pos (r : ℕ) : (0 : ℝ) < (boxSet S B g (hyb r)).card :=
    (card_boxSet S B g (hyb r)).symm ▸ Nat.cast_pos.2
      (Finset.prod_pos fun i _ => (hrow_ne r i).card_pos)
  let prob (r : ℕ) : ℝ :=
    (((boxSet S B g (hyb r)).filter fun Z => ψ Z = true).card : ℝ) / (boxSet S B g (hyb r)).card
  have hrv {c : BitString m} {Z : Fin m → BitString n} (hZ : Z ∈ boxSet S B g c) :
      rowValues g Z = c := funext fun i => (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZ i)).2
  have hprob0 : (3 / 5 : ℝ) ≤ prob 0 := by
    dsimp [prob]
    rw [hhyb0, le_div_iff₀ (hhyb0 ▸ hbox_pos 0)]
    exact hc₀_heavy.trans (Nat.cast_le.2 (Finset.card_le_card fun Z hZ =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hZ).1, by
        simp [ψ, hφ Z (Finset.mem_filter.1 hZ).2, q, hrv (Finset.mem_filter.1 hZ).1]⟩))
  have hprobm : prob m ≤ 2 / 5 := by
    have hsub : ((boxSet S B g c₁).filter fun Z => Z ∈ X).card ≤
        ((boxSet S B g c₁).filter fun Z => ¬(ψ Z = true)).card := Finset.card_le_card fun Z hZ =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hZ).1, by
        simp [ψ, hφ Z (Finset.mem_filter.1 hZ).2, q, Ne.symm hne,
          hrv (Finset.mem_filter.1 hZ).1]⟩
    have hsplit : (((boxSet S B g c₁).filter fun Z => ψ Z = true).card : ℝ) +
        ((boxSet S B g c₁).filter fun Z => ¬(ψ Z = true)).card = (boxSet S B g c₁).card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := boxSet S B g c₁)
        (p := fun Z => ψ Z = true)
    dsimp [prob]
    rw [hhybm, div_le_iff₀ (hhybm ▸ hbox_pos m)]
    linarith [hc₁_heavy, hsplit, (Nat.cast_le (α := ℝ).2 hsub)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hstep : ∀ r < m, prob r - prob (r + 1) ≤ 2 / (16 * m - 1 : ℝ) := by
    intro r hr
    let i : Fin m := ⟨r, hr⟩
    by_cases hci : c₀ i = c₁ i
    · have heq : hyb r = hyb (r + 1) := funext fun j => by
        by_cases hj : (j : ℕ) = r
        · exact (Fin.ext hj : j = i) ▸ by simp [hyb, i, hci]
        · simp [hyb, show (j : ℕ) < r ↔ (j : ℕ) < r + 1 by omega]
      simp only [prob, heq, sub_self]
      exact div_nonneg (by norm_num) (by linarith)
    · have hβ : 32 * m * α ≤ ((RowSet i).card : ℝ) / S.card := not_lt.1 fun h => hci (hsmall i h)
      let e := Equiv.piSplitAt i fun _ : Fin m => BitString n
      let BoxRest := Fintype.piFinset fun j : {j : Fin m // j ≠ i} => RowPart j.val (hyb r j.val)
      have hBox_eq : (Fintype.piFinset fun j : {j : Fin m // j ≠ i} =>
          RowPart j.val (hyb (r + 1) j.val)) = BoxRest :=
        congrArg Fintype.piFinset (funext fun j => by
          have : (j.val : ℕ) ≠ r := fun h => j.property (Fin.ext h)
          simp only [hyb, show (j.val : ℕ) < r + 1 ↔ (j.val : ℕ) < r by omega])
      have hp0 := prob_boxSet_eq_avg_row S B g (hyb r) i ψ
      have hp1 := prob_boxSet_eq_avg_row S B g (hyb (r + 1)) i ψ
      rw [show hyb r i = c₀ i by simp [hyb, i]] at hp0
      rw [show hyb (r + 1) i = c₁ i by simp [hyb, i], hBox_eq] at hp1
      dsimp [prob]
      rw [hp0, hp1, ← sub_div,
        div_le_iff₀ (by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          exact Finset.prod_pos fun j _ => Nat.cast_pos.2 (hrow_ne r j.val).card_pos),
        ← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun y _ => ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      let Z' := e.symm (hhard.1.choose, y)
      have hHy_eval (x : BitString n) :
          (specializeRow φ Z' i q).eval interpretation x = ψ (e.symm (x, y)) := by
        rw [eval_specializeRow]
        congr 2
        funext j
        by_cases hj : j = i
        · subst hj
          simp [e, Equiv.piSplitAt_symm_apply]
        · simp [Z', e, Equiv.piSplitAt_symm_apply, hj]
      have hsub := abs_cond_sub_le hm hhard (hBd i)
        ((depthWith_specializeRow_le φ Z' i q).trans (hφd.trans hpd)) (hrow_pos i) hβ (c₀ i) (c₁ i)
      simpa only [hHy_eval] using hsub
  have htele : prob 0 - prob m ≤ 2 / 15 :=
    (by simpa using (Finset.sum_range_sub' prob m).symm :
        prob 0 - prob m = ∑ r ∈ Finset.range m, (prob r - prob (r + 1))).trans_le
      (((Finset.sum_le_sum fun r hr => hstep r (Finset.mem_range.1 hr)).trans_eq (by simp)).trans
        ((mul_div_assoc' (m : ℝ) 2 (16 * (m : ℝ) - 1)).trans_le
          ((div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith))))
  linarith

private theorem leaf_highCells_mass_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {d : ℕ} (hm : 1 ≤ m) {α : ℝ} (hhard : HardSet g S (d + 1) α)
    (B : Fin m → Formula signature n) (hBd : ∀ i, (B i).depthWith binaryCost ≤ d)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d) :
    let heavy : Finset (BitString m) := Finset.univ.filter fun c =>
      (boxSet S B g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S B g c).card ≤ ((boxSet S B g c).filter fun Z => Z ∈ X).card
    ∑ c ∈ heavy, ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m ≤
      ∏ i : Fin m, (((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card / 2 +
        16 * m * α) := by
  classical
  intro heavy
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hα_nonneg : 0 ≤ α := hhard.nonneg
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let RowSet (i : Fin m) := S.filter fun x => (B i).eval interpretation x = true
  let β (i : Fin m) : ℝ := (RowSet i).card / S.card
  let W (i : Fin m) (b : Bool) : ℝ := ((RowSet i).filter fun x => g x = b).card / S.card
  have hW_nonneg (i : Fin m) (b : Bool) : 0 ≤ W i b := by positivity
  have hW_sum (i : Fin m) : W i true + W i false = β i := by
    have hs := card_filter_g_not (RowSet i) g true
    simp only [Bool.not_true] at hs
    dsimp [W, β]; rw [← add_div, hs]
  let Ismall : Finset (Fin m) := Finset.univ.filter fun i => β i < 32 * m * α
  have hbox_eq (c : BitString m) :
      ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m = ∏ i : Fin m, W i (c i) := by
    rw [card_boxSet, Nat.cast_prod, show (S.card : ℝ) ^ m = ∏ _i : Fin m, (S.card : ℝ) by simp,
      ← Finset.prod_div_distrib]
  have hlarge_le (i : Fin m) (b : Bool) : W i b ≤ β i / 2 + 16 * m * α := by
    have hb := (card_filter_g_bounds hhard ((hBd i).trans (Nat.le_succ d)) b).2
    have hSdiv := div_le_div_of_nonneg_right hb hSpos.le
    have hdiv : ((RowSet i).card / 2 + α * S.card) / S.card = (RowSet i).card / S.card / 2 + α := by
      field_simp
    have h1m : α ≤ m * α := by simpa [one_mul] using mul_le_mul_of_nonneg_right hm1 hα_nonneg
    dsimp [W, β]; linarith
  let restrictSmall (c : BitString m) : {i : Fin m // i ∈ Ismall} → Bool := fun i => c i.val
  have hinj : Set.InjOn restrictSmall (heavy : Set (BitString m)) := by
    intro c₀ hc₀ c₁ hc₁ hEq
    rcases Finset.mem_filter.1 hc₀ with ⟨-, hc₀_ne, hc₀_heavy⟩
    rcases Finset.mem_filter.1 hc₁ with ⟨-, hc₁_ne, hc₁_heavy⟩
    exact hybrid_boxSet_uniqueness hm hhard hBd hp hpd hc₀_ne hc₀_heavy hc₁_heavy
      fun i hi => congrFun hEq ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hsum_small_le : ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i) ≤ ∏ i ∈ Ismall, β i := by
    have hsub : ∀ c ∈ heavy, ∏ i ∈ Ismall, W i (c i) =
        ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (restrictSmall c i) := fun c _ =>
      Finset.prod_subtype Ismall (fun _ => Iff.rfl) (fun i => W i (c i))
    have himg : ∑ f ∈ heavy.image restrictSmall,
          ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) =
        ∑ c ∈ heavy, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (restrictSmall c i) :=
      Finset.sum_image fun c₀ hc₀ c₁ hc₁ hEq => hinj hc₀ hc₁ hEq
    calc ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i)
        = ∑ c ∈ heavy, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (restrictSmall c i) :=
          Finset.sum_congr rfl hsub
      _ = ∑ f ∈ heavy.image restrictSmall, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) :=
          himg.symm
      _ ≤ ∑ f : {i : Fin m // i ∈ Ismall} → Bool,
            ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) :=
          Finset.sum_le_univ_sum_of_nonneg fun f =>
            Finset.prod_nonneg fun i _ => hW_nonneg i.val (f i)
      _ = ∏ i ∈ Ismall, β i := by
          rw [← Fintype.prod_sum]; simp_rw [Fintype.sum_bool, hW_sum]
          exact (Finset.prod_subtype Ismall (fun _ => Iff.rfl) β).symm
  calc ∑ c ∈ heavy, ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m
      = ∑ c ∈ heavy, ∏ i : Fin m, W i (c i) := Finset.sum_congr rfl fun c _ => hbox_eq c
    _ ≤ ∑ c ∈ heavy, (∏ i ∈ Ismallᶜ, (β i / 2 + 16 * m * α)) * (∏ i ∈ Ismall, W i (c i)) :=
        Finset.sum_le_sum fun c _ => by
          rw [← Finset.prod_compl_mul_prod Ismall (f := fun i => W i (c i))]
          exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ => hW_nonneg i (c i)) fun i _ =>
            hlarge_le i (c i)) le_rfl (Finset.prod_nonneg fun i _ => hW_nonneg i (c i))
            (by positivity)
    _ ≤ (∏ i ∈ Ismallᶜ, (β i / 2 + 16 * m * α)) * ∏ i ∈ Ismall, β i := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum_small_le (Finset.prod_nonneg fun i _ => by positivity)
    _ ≤ (∏ i ∈ Ismallᶜ, (β i / 2 + 16 * m * α)) * ∏ i ∈ Ismall, (β i / 2 + 16 * m * α) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => by
            have := (Finset.mem_filter.1 hi).2; linarith)
          (Finset.prod_nonneg fun i _ => by positivity)
    _ = ∏ i : Fin m, (β i / 2 + 16 * m * α) := Finset.prod_compl_mul_prod Ismall _

/-! ### 5. Adaptive row-query trees and Question 7.3 density / depth bounds -/

/-- Adaptive decision tree making Boolean formula queries to individual rows `row : Fin m`. -/
inductive RowQueryTree (m n : ℕ) : Type
  | leaf
  | branch (row : Fin m) (pred : Formula signature n) (lo hi : RowQueryTree m n)

namespace RowQueryTree

/-- `T.QueriesBounded cap` asserts that along every root-to-leaf path, row `i` is queried at
most `cap i` times. -/
@[expose] def QueriesBounded : RowQueryTree m n → (Fin m → ℕ) → Prop
  | .leaf, _ => True
  | .branch row _ lo hi, cap =>
    1 ≤ cap row ∧ lo.QueriesBounded (Function.update cap row (cap row - 1)) ∧
      hi.QueriesBounded (Function.update cap row (cap row - 1))

/-- Every predicate queried in `T` has `binaryCost` depth at most `d₀`. -/
@[expose] def PredDepthLe : RowQueryTree m n → ℕ → Prop
  | .leaf, _ => True
  | .branch _ pred lo hi, d₀ =>
    pred.depthWith binaryCost ≤ d₀ ∧ lo.PredDepthLe d₀ ∧ hi.PredDepthLe d₀

/-- The list of per-row predicate lists accumulated along each root-to-leaf path of `T`. -/
@[expose] def leafPreds :
    RowQueryTree m n → (Fin m → List (Formula signature n)) →
      List (Fin m → List (Formula signature n))
  | .leaf, acc => [acc]
  | .branch row pred lo hi, acc =>
    lo.leafPreds (Function.update acc row (pred.not :: acc row)) ++
      hi.leafPreds (Function.update acc row (pred :: acc row))

/-- The conjunction formula for row `i` at a leaf predicate assignment `R`. -/
@[expose] def rowFormula (R : Fin m → List (Formula signature n)) (i : Fin m) :
    Formula signature n :=
  Formula.andList (R i)

/-- If `T` queries each row at most `b` times with predicates of depth at most `d₀`, then every
leaf row conjunction has `binaryCost` depth at most `d₀ + ⌈log₂ b⌉`. -/
theorem rowFormula_depth_le_of_predDepthLe (T : RowQueryTree m n) {b d₀ : ℕ}
    (hb : T.QueriesBounded (fun _ => b)) (hd : T.PredDepthLe d₀) :
    ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (rowFormula R i).depthWith binaryCost ≤ d₀ + Nat.clog 2 b := by
  have aux : ∀ (T : RowQueryTree m n) (cap : Fin m → ℕ) (acc : Fin m → List (Formula signature n)),
      T.QueriesBounded cap → T.PredDepthLe d₀ →
      (∀ i, (acc i).length + cap i ≤ b) →
      (∀ i, ∀ F ∈ acc i, F.depthWith binaryCost ≤ d₀) →
      ∀ R ∈ T.leafPreds acc, ∀ i, (rowFormula R i).depthWith binaryCost ≤ d₀ + Nat.clog 2 b := by
    intro T
    induction T with
    | leaf =>
      intro cap acc _ _ hlen hacc R hR i
      simp only [leafPreds, List.mem_singleton] at hR
      subst hR
      exact (depthWith_binaryCost_andList_le (d := d₀) (hacc i)).trans
        (Nat.add_le_add_left (Nat.clog_mono_right 2 (by have := hlen i; omega)) _)
    | branch row pred lo hi ih0 ih1 =>
      intro cap acc ⟨hcap, hlo, hhi⟩ ⟨hpd, hd0, hd1⟩ hlen hacc R hR i
      simp only [leafPreds, List.mem_append] at hR
      have hlen' (s : Bool) (j : Fin m) :
          (Function.update acc row ((if s then pred else pred.not) :: acc row) j).length +
            Function.update cap row (cap row - 1) j ≤ b := by
        by_cases hj : j = row
        · subst hj; have := hlen j; simp; omega
        · simpa [Function.update_of_ne hj] using hlen j
      have hacc' (s : Bool) (j : Fin m) :
          ∀ F ∈ Function.update acc row ((if s then pred else pred.not) :: acc row) j,
            F.depthWith binaryCost ≤ d₀ := by
        intro F hF
        by_cases hj : j = row
        · subst hj
          simp only [Function.update_self, List.mem_cons] at hF
          rcases hF with rfl | hF
          · cases s <;> simpa using hpd
          · exact hacc j F hF
        · rw [Function.update_of_ne hj] at hF
          exact hacc j F hF
      rcases hR with hR | hR
      · exact ih0 _ _ hlo hd0 (hlen' false) (hacc' false) R hR i
      · exact ih1 _ _ hhi hd1 (hlen' true) (hacc' true) R hR i
  exact aux T (fun _ => b) (fun _ => []) hb hd (fun _ => by simp) (fun _ _ h => by cases h)

private theorem exists_leaf_of_mem_pi (T : RowQueryTree m n) :
    ∀ (acc : Fin m → List (Formula signature n)) (Z : Fin m → BitString n),
      (∀ i, (rowFormula acc i).eval interpretation (Z i) = true) →
      ∃ R ∈ T.leafPreds acc, ∀ i, (rowFormula R i).eval interpretation (Z i) = true := by
  induction T with
  | leaf => intro acc Z hacc; exact ⟨acc, by simp [leafPreds], hacc⟩
  | branch row pred lo hi ih0 ih1 =>
    intro acc Z hacc
    have hnext (s : Bool) (hp : pred.eval interpretation (Z row) = s) (i : Fin m) :
        (rowFormula (Function.update acc row ((if s then pred else pred.not) :: acc row)) i).eval
          interpretation (Z i) = true := by
      by_cases hi : i = row
      · subst hi
        cases s <;> simpa [rowFormula, eval_andList, hp] using hacc i
      · simpa [rowFormula, Function.update_of_ne hi] using hacc i
    cases hp : pred.eval interpretation (Z row)
    · obtain ⟨R, hR, hRZ⟩ := ih0 _ Z (hnext false hp)
      exact ⟨R, List.mem_append_left _ hR, hRZ⟩
    · obtain ⟨R, hR, hRZ⟩ := ih1 _ Z (hnext true hp)
      exact ⟨R, List.mem_append_right _ hR, hRZ⟩

private theorem sum_leaves_prod_outside_le (T : RowQueryTree m n) (S : Finset (BitString n))
    (J : Finset (Fin m)) :
    ∀ (cap : Fin m → ℕ) (acc : Fin m → List (Formula signature n)),
      T.QueriesBounded cap →
      ((T.leafPreds acc).map fun R =>
        ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (rowFormula R i).eval interpretation x = true).card : ℝ) / S.card).sum ≤
      (2 : ℝ) ^ (∑ i ∈ J, cap i) *
        ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (rowFormula acc i).eval interpretation x = true).card : ℝ) / S.card := by
  let β (R : Fin m → List (Formula signature n)) (i : Fin m) : ℝ :=
    ((S.filter fun x => (rowFormula R i).eval interpretation x = true).card : ℝ) / S.card
  induction T with
  | leaf =>
    intro cap acc _
    simp only [leafPreds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => by positivity)
      (one_le_pow₀ (by norm_num))
  | branch row pred lo hi ih0 ih1 =>
    intro cap acc ⟨hcap, hlo, hhi⟩
    simp only [leafPreds, List.map_append, List.sum_append]
    let acc' (s : Bool) := Function.update acc row ((if s then pred else pred.not) :: acc row)
    let cap' := Function.update cap row (cap row - 1)
    have hsum_le := add_le_add (ih0 cap' (acc' false) hlo) (ih1 cap' (acc' true) hhi)
    have hcongr (s : Bool) {T' : Finset (Fin m)} (hne : row ∉ T') :
        ∏ i ∈ T', β (acc' s) i = ∏ i ∈ T', β acc i :=
      Finset.prod_congr rfl fun i hi => by
        have hir : i ≠ row := fun h => hne (h ▸ hi)
        dsimp [β]
        rw [show (S.filter fun x => (rowFormula (acc' s) i).eval interpretation x = true) =
            S.filter fun x => (rowFormula acc i).eval interpretation x = true by
          ext x; simp [rowFormula, acc', Function.update_of_ne hir]]
    by_cases hrow : row ∈ J
    · have hsum_cap : ∑ i ∈ J, cap' i + 1 = ∑ i ∈ J, cap i := by
        rw [← Finset.add_sum_erase J cap' hrow, ← Finset.add_sum_erase J cap hrow]
        have hrest : ∑ i ∈ J.erase row, cap' i = ∑ i ∈ J.erase row, cap i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        simp only [cap', Function.update_self, hrest]
        omega
      have hne : row ∉ Jᶜ := fun h => (Finset.mem_compl.1 h) hrow
      rw [hcongr false hne, hcongr true hne, ← two_mul, ← mul_assoc, ← pow_succ',
        hsum_cap] at hsum_le
      exact hsum_le
    · have hrow' : row ∈ Jᶜ := Finset.mem_compl.2 hrow
      have hsum_cap : ∑ i ∈ J, cap' i = ∑ i ∈ J, cap i :=
        Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (fun h => by subst h; exact hrow hi) _ _
      have hsplit_row : β (acc' false) row + β (acc' true) row = β acc row := by
        dsimp [β]
        rw [← add_div, ← Nat.cast_add]
        congr 1
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := S.filter fun x => (rowFormula acc row).eval interpretation x = true)
          (p := fun x => pred.eval interpretation x = true)
        have hf (s : Bool) :
            S.filter (fun x => (rowFormula (acc' s) row).eval interpretation x = true) =
            (S.filter fun x => (rowFormula acc row).eval interpretation x = true).filter
              fun x => pred.eval interpretation x = s := by
          ext x; cases hpx : pred.eval interpretation x <;> cases s <;>
            simp [rowFormula, acc', eval_andList, hpx]
        rw [hf false, hf true, add_comm]
        exact_mod_cast (by simpa [Bool.not_eq_true] using hsplit)
      have hprod' (s : Bool) :
          ∏ i ∈ Jᶜ, β (acc' s) i = β (acc' s) row * ∏ i ∈ Jᶜ.erase row, β acc i := by
        rw [← Finset.mul_prod_erase Jᶜ (fun i => β (acc' s) i) hrow',
          hcongr s (Finset.notMem_erase row Jᶜ)]
      have hprod : ∏ i ∈ Jᶜ, β acc i = β acc row * ∏ i ∈ Jᶜ.erase row, β acc i :=
        (Finset.mul_prod_erase Jᶜ (fun i => β acc i) hrow').symm
      rw [hsum_cap, hprod' false, hprod' true, ← mul_add, ← add_mul, hsplit_row,
        ← hprod] at hsum_le
      exact hsum_le

end RowQueryTree

/-- The union of all leaf cells `(R, c)` in which `X` has conditional density at least `3/5`. -/
@[expose] noncomputable def adaptiveHighCells (T : RowQueryTree m n) (g : BitString n → Bool)
    (S : Finset (BitString n)) (X : Set (Fin m → BitString n)) [DecidablePred (· ∈ X)] :
    Finset (Fin m → BitString n) :=
  (T.leafPreds (fun _ => [])).toFinset.biUnion fun R =>
    (Finset.univ.filter fun c : BitString m =>
      (boxSet S (RowQueryTree.rowFormula R) g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
        ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X).card).biUnion
      fun c => boxSet S (RowQueryTree.rowFormula R) g c

private theorem sum_toFinset_le_list_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : l.toFinset.sum f ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
      linarith [hf a]
    · rw [Finset.sum_insert (fun h => ha (List.mem_toFinset.1 h))]
      linarith

private theorem list_sum_finset_sum {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    (l.map fun a => ∑ j ∈ s, f a j).sum = ∑ j ∈ s, (l.map fun a => f a j).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Finset.sum_add_distrib]

/-- **Adaptive row-summary density bound.** Under `(d + 1, α)`-hardness on `S` and protocol
depth `p.depth ≤ d`, for any adaptive row-query tree `T` making at most `b` queries per row whose
leaf row formulas have `binaryCost` depth at most `d`, the high-density cells (`≥ 3/5`) cover at
most `(1/2 + 16 m α 2^b)^m` of `S^m`. -/
theorem density_highCells_adaptive_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {d b : ℕ} {α : ℝ} (hhard : HardSet g S (d + 1) α)
    (T : RowQueryTree m n) (hb : T.QueriesBounded (fun _ => b))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ d)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d) :
    ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ m ≤
      (1 / 2 + 16 * m * α * (2 : ℝ) ^ b) ^ m := by
  cases m with
  | zero =>
    have hcard : (adaptiveHighCells T g S X).card ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp)
    simpa using (Nat.cast_le (α := ℝ).2 hcard)
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    have hα_nonneg : 0 ≤ α := hhard.nonneg
    let β (R : Fin (m' + 1) → List (Formula signature n)) (i : Fin (m' + 1)) : ℝ :=
      ((S.filter fun x =>
        (RowQueryTree.rowFormula R i).eval interpretation x = true).card : ℝ) / S.card
    let heavy (R : Fin (m' + 1) → List (Formula signature n)) : Finset (BitString (m' + 1)) :=
      Finset.univ.filter fun c =>
        (boxSet S (RowQueryTree.rowFormula R) g c).Nonempty ∧
        (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
          ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X).card
    have hcard_le : ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ (m' + 1) ≤
        ((T.leafPreds (fun _ => [])).map fun R =>
          ∑ c ∈ heavy R,
            ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) /
              (S.card : ℝ) ^ (m' + 1)).sum := by
      have h1 : (adaptiveHighCells T g S X).card ≤
          ∑ R ∈ (T.leafPreds (fun _ => [])).toFinset,
            ∑ c ∈ heavy R, (boxSet S (RowQueryTree.rowFormula R) g c).card := by
        unfold adaptiveHighCells
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      have h1R : ((adaptiveHighCells T g S X).card : ℝ) ≤
          ∑ R ∈ (T.leafPreds (fun _ => [])).toFinset,
            ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) := by
        exact_mod_cast h1
      have h2 := sum_toFinset_le_list_sum (T.leafPreds (fun _ => [])) (fun R =>
        ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ)) fun _ =>
        Finset.sum_nonneg fun _ _ => by positivity
      have hdiv := div_le_div_of_nonneg_right (h1R.trans h2)
        (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ (m' + 1))
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, ← List.sum_map_mul_right]
      exact congrArg List.sum
        (List.map_congr_left fun R _ => by simp [Finset.sum_mul, div_eq_mul_inv])
    have hleaves_le :
        ((T.leafPreds (fun _ => [])).map fun R =>
          ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) /
            (S.card : ℝ) ^ (m' + 1)).sum ≤
        ((T.leafPreds (fun _ => [])).map fun R =>
          ∏ i : Fin (m' + 1), (β R i / 2 + 16 * (m' + 1 : ℕ) * α)).sum :=
      List.sum_le_sum fun R hR =>
        leaf_highCells_mass_le hm hhard (RowQueryTree.rowFormula R) (hTd R hR) hp hpd
    let ε₀ : ℝ := 16 * (m' + 1 : ℕ) * α
    have hexp (R : Fin (m' + 1) → List (Formula signature n)) :
        ∏ i : Fin (m' + 1), (β R i / 2 + ε₀) =
          ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset,
            ε₀ ^ J.card * (1 / 2) ^ Jᶜ.card * ∏ i ∈ Jᶜ, β R i := by
      simp_rw [add_comm (β R _ / 2) ε₀]
      rw [Finset.prod_add (s := Finset.univ) (f := fun _ => ε₀) (g := fun i => β R i / 2)]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, show (∏ i ∈ Jᶜ, β R i / 2) =
        (1 / 2 : ℝ) ^ Jᶜ.card * ∏ i ∈ Jᶜ, β R i by
        simp_rw [div_eq_mul_inv]; rw [Finset.prod_mul_distrib, Finset.prod_const]; ring]
      ring
    have hJ (J : Finset (Fin (m' + 1))) :
        ((T.leafPreds (fun _ => [])).map fun R => ∏ i ∈ Jᶜ, β R i).sum ≤
          (2 : ℝ) ^ (J.card * b) := by
      have hs := RowQueryTree.sum_leaves_prod_outside_le T S J (fun _ => b) (fun _ => []) hb
      have hinit : ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (RowQueryTree.rowFormula (fun _ => []) i).eval interpretation x = true).card : ℝ) /
          S.card ≤ 1 := Finset.prod_le_one₀ (fun i _ => by positivity) fun i _ =>
        (div_le_one (Nat.cast_pos.2 hhard.1.card_pos)).2 (Nat.cast_le.2 (Finset.card_filter_le _ _))
      refine hs.trans ?_
      rw [show (∑ _i ∈ J, b) = J.card * b by rw [Finset.sum_const, smul_eq_mul]]
      exact mul_le_of_le_one_right (by positivity) hinit
    calc ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ (m' + 1)
        ≤ ((T.leafPreds (fun _ => [])).map fun R => ∏ i : Fin (m' + 1), (β R i / 2 + ε₀)).sum :=
          hcard_le.trans hleaves_le
      _ = ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset,
            ε₀ ^ J.card * (1 / 2) ^ Jᶜ.card *
              ((T.leafPreds (fun _ => [])).map fun R => ∏ i ∈ Jᶜ, β R i).sum := by
          simp_rw [hexp, list_sum_finset_sum, ← List.sum_map_mul_left]
      _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset,
            ε₀ ^ J.card * (1 / 2) ^ Jᶜ.card * (2 : ℝ) ^ (J.card * b) :=
          Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hJ J) (by positivity)
      _ = ∏ _i : Fin (m' + 1), (ε₀ * (2 : ℝ) ^ b + (1 / 2 : ℝ)) := by
          rw [Finset.prod_add (s := Finset.univ) (f := fun _ => ε₀ * (2 : ℝ) ^ b)
            (g := fun _ => (1 / 2 : ℝ))]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.prod_const, mul_pow, pow_mul]
          ring
      _ = (1 / 2 + 16 * (m' + 1 : ℕ) * α * (2 : ℝ) ^ b) ^ (m' + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm]

/-- **Lower bound for unions of adaptive row-summary cells.** If `X_fin ⊆ S^m` is a union of
`(T, gᵐ)`-cells for an adaptive tree making at most `b` queries per row whose leaf row formulas
have depth at most `d`, `16 m² α 2^b ≤ 1/8`, and `|X_fin| / |S|^m ≥ 2 / 2^m`, then
`CC(R_g(X_fin)) ≥ d + 1`. Unlike open Question 7.3 of [ChukhinKulikovMihajlinSmal2026], this
assumes `X_fin` is a union of adaptive row-summary cells rather than an arbitrary dense subset
of `S^m`. -/
theorem le_ecomplexity_of_adaptive_summary {g : BitString n → Bool} {S : Finset (BitString n)}
    {d b : ℕ} {α : ℝ} (hhard : HardSet g S (d + 1) α)
    (T : RowQueryTree m n) (hb : T.QueriesBounded (fun _ => b))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ d)
    (hα_small : 16 * (m : ℝ) ^ 2 * α * (2 : ℝ) ^ b ≤ 1 / 8)
    (X_fin : Finset (Fin m → BitString n)) (hXS : ∀ Z ∈ X_fin, ∀ i, Z i ∈ S)
    (hunion : ∀ R ∈ T.leafPreds (fun _ => []), ∀ c : BitString m,
      ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X_fin).Nonempty →
        boxSet S (RowQueryTree.rowFormula R) g c ⊆ X_fin)
    (hdens : 2 / (2 : ℝ) ^ m ≤ (X_fin.card : ℝ) / (S.card : ℝ) ^ m) :
    ((d + 1 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) (X_fin : Set (Fin m → BitString n))
      (X_fin : Set (Fin m → BitString n)) := by
  have hα_nonneg : 0 ≤ α := hhard.nonneg
  cases m with
  | zero =>
    have h1 : (X_fin.card : ℝ) ≤ 1 :=
      Nat.cast_le_one.2 ((Finset.card_le_univ X_fin).trans (by simp))
    simp only [pow_zero, div_one] at hdens
    linarith
  | succ m' =>
    refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
    by_contra hlt
    have hpd : p.depth ≤ d := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (not_le.1 hlt))
    have hsub : X_fin ⊆ adaptiveHighCells T g S (X_fin : Set (Fin (m' + 1) → BitString n)) := by
      intro Z hZ
      obtain ⟨R, hR, hRZ⟩ := RowQueryTree.exists_leaf_of_mem_pi T (fun _ => []) Z fun _ => by
        simp [RowQueryTree.rowFormula]
      let c := rowValues g Z
      have hZ_box : Z ∈ boxSet S (RowQueryTree.rowFormula R) g c :=
        Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨hXS Z hZ i, hRZ i⟩, rfl⟩
      have hbox_sub : boxSet S (RowQueryTree.rowFormula R) g c ⊆ X_fin :=
        hunion R hR c ⟨Z, Finset.mem_filter.2 ⟨hZ_box, hZ⟩⟩
      have hheavy : (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
          ((boxSet S (RowQueryTree.rowFormula R) g c).filter
            fun W => W ∈ (X_fin : Set (Fin (m' + 1) → BitString n))).card := by
        rw [Finset.filter_true_of_mem fun W hW => Finset.mem_coe.2 (hbox_sub hW)]
        linarith [show (0 : ℝ) ≤ (boxSet S (RowQueryTree.rowFormula R) g c).card from
          Nat.cast_nonneg _]
      exact Finset.mem_biUnion.2 ⟨R, List.mem_toFinset.2 hR, Finset.mem_biUnion.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Z, hZ_box⟩, hheavy⟩, hZ_box⟩⟩
    have hX_le := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub))
      (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ (m' + 1))
    have hbound := hX_le.trans (density_highCells_adaptive_le hhard T hb hTd
      (X := (X_fin : Set (Fin (m' + 1) → BitString n))) hp hpd)
    let ε : ℝ := 16 * (m' + 1 : ℕ) * α * (2 : ℝ) ^ b
    have hmε : (2 * ε) * (m' + 1 : ℕ) ≤ 1 / 2 := by
      have : (2 * ε) * (m' + 1 : ℕ) = 2 * (16 * ((m' + 1 : ℕ) : ℝ) ^ 2 * α * (2 : ℝ) ^ b) := by
        dsimp [ε]; ring
      linarith
    have hpow := Cslib.one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ 2 * ε) hmε
    have hmε_4 : 2 * (2 * ε) * (m' + 1 : ℕ) ≤ 1 / 2 := by
      have : 2 * (2 * ε) * (m' + 1 : ℕ) = 4 * (16 * ((m' + 1 : ℕ) : ℝ) ^ 2 * α * (2 : ℝ) ^ b) := by
        dsimp [ε]; ring
      linarith
    have hfac : 1 / 2 + ε = (1 / 2 : ℝ) * (1 + 2 * ε) := by ring
    rw [hfac, mul_pow, one_div_pow] at hbound
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) := by positivity
    have hdiv_le : (1 / (2 : ℝ) ^ (m' + 1)) * (1 + 2 * ε) ^ (m' + 1) ≤
        (3 / 2 : ℝ) / (2 : ℝ) ^ (m' + 1) := by
      rw [mul_comm, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    have hlt2 : (3 / 2 : ℝ) / (2 : ℝ) ^ (m' + 1) < 2 / (2 : ℝ) ^ (m' + 1) :=
      div_lt_div_of_pos_right (by norm_num) hpow_pos
    linarith

/-! ### Non-vacuity and concrete regime witnesses -/

private def formulaVars : Formula signature n → Finset (Fin n)
  | .input i => {i}
  | .gate op args =>
    match op, args with
    | .const _, _ => ∅
    | .not, args => formulaVars (args 0)
    | .and, args | .or, args => formulaVars (args 0) ∪ formulaVars (args 1)

private theorem card_formulaVars_le (F : Formula signature n) :
    (formulaVars F).card ≤ 2 ^ F.depthWith binaryCost := by
  induction F with
  | input i => simp [formulaVars]
  | gate op args ih =>
    cases op with
    | const c => simp [formulaVars]
    | not => simpa [formulaVars, binaryCost] using ih 0
    | and | or =>
      have hle (j : Fin 2) : (args j).depthWith binaryCost + 1 ≤
          (Formula.gate _ args).depthWith binaryCost := by
        simp only [depthWith_gate, binaryCost, Nat.add_le_add_iff_right]
        exact Finset.le_sup (f := fun k => (args k).depthWith binaryCost) (Finset.mem_univ j)
      have h0 := hle 0
      have h1 := hle 1
      have hpos : 1 ≤ (Formula.gate _ args).depthWith binaryCost := by omega
      calc (formulaVars (args 0) ∪ formulaVars (args 1)).card
          ≤ (formulaVars (args 0)).card + (formulaVars (args 1)).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (args 0).depthWith binaryCost + 2 ^ (args 1).depthWith binaryCost :=
            Nat.add_le_add (ih 0) (ih 1)
        _ ≤ 2 ^ ((Formula.gate _ args).depthWith binaryCost - 1) +
            2 ^ ((Formula.gate _ args).depthWith binaryCost - 1) :=
            Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ (Formula.gate _ args).depthWith binaryCost := by
            conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring

private theorem eval_eq_of_eqOn_formulaVars (F : Formula signature n) {x y : BitString n}
    (hxy : ∀ i ∈ formulaVars F, x i = y i) :
    F.eval interpretation x = F.eval interpretation y := by
  induction F with
  | input i => exact hxy i (by simp [formulaVars])
  | gate op args ih =>
    cases op with
    | const c => rfl
    | not => exact congrArg Bool.not (ih 0 hxy)
    | and =>
      exact congrArg₂ Bool.and (ih 0 fun i hi => hxy i (Finset.mem_union_left _ hi))
        (ih 1 fun i hi => hxy i (Finset.mem_union_right _ hi))
    | or =>
      exact congrArg₂ Bool.or (ih 0 fun i hi => hxy i (Finset.mem_union_left _ hi))
        (ih 1 fun i hi => hxy i (Finset.mem_union_right _ hi))

private theorem hardSet_parity_three :
    HardSet (fun x : BitString 3 => xor (xor (x 0) (x 1)) (x 2)) Finset.univ 1 (1 / 1024) := by
  refine ⟨Finset.univ_nonempty, fun h hd => ?_⟩
  have hcard : (formulaVars h).card ≤ 2 :=
    (card_formulaVars_le h).trans (Nat.pow_le_pow_right (by norm_num) hd)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (formulaVars h).card < (Finset.univ : Finset (Fin 3)).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  let g : BitString 3 → Bool := fun x => xor (xor (x 0) (x 1)) (x 2)
  let flip : BitString 3 → BitString 3 := fun x => Function.update x k (!x k)
  have hflip_invol (x : BitString 3) : flip (flip x) = x := by
    funext i; by_cases hi : i = k <;> simp [flip, hi]
  have hflip_h (x : BitString 3) : h.eval interpretation (flip x) = h.eval interpretation x :=
    eval_eq_of_eqOn_formulaVars h fun i hi => by
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [flip, Function.update_of_ne hik]
  have hflip_g (x : BitString 3) : g (flip x) = !(g x) := by
    dsimp [g, flip]
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [Function.update, h0, h1, h2]
  let agree := (Finset.univ : Finset (BitString 3)).filter fun x => h.eval interpretation x = g x
  let disagree := (Finset.univ : Finset (BitString 3)).filter fun x =>
    ¬(h.eval interpretation x = g x)
  have hle : agree.card ≤ disagree.card := by
    refine Finset.card_le_card_of_injOn flip (fun x hx => ?_) (fun x _ y _ hxy => ?_)
    · simp only [agree, disagree, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      rw [hflip_h x, hflip_g x, hx]
      cases g x <;> simp
    · simpa [hflip_invol] using congrArg flip hxy
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString 3)))
    (p := fun x => h.eval interpretation x = g x)
  have h8 : (agree.card : ℝ) ≤ 4 := by
    have : agree.card + disagree.card = 8 := by simpa using htot
    exact_mod_cast (by omega : agree.card ≤ 4)
  calc (agree.card : ℝ) ≤ 4 := h8
    _ ≤ (1 / 2 + 1 / 1024 : ℝ) * ((Finset.univ : Finset (BitString 3)).card : ℝ) := by norm_num

/-- Non-vacuity witness for `exists_protocol_of_auxPositive`: a positive auxiliary selector of
depth 2 for `g x = x 0` (`m = 1, n = 1`) converts to a protocol solving `composeKW g` on
`Set.univ × Set.univ` with depth at most 2. -/
private example :
    let g : BitString 1 → Bool := fun x => x 0
    ∃ p : Protocol (Fin 1 → BitString 1) (Fin 1 → BitString 1) (Option (Fin 1 × Fin 1)),
      p.Solves (composeKW g) Set.univ Set.univ ∧ p.depth ≤ 2 := by
  intro g
  let z0 : Formula signature (1 * 1 + 2 ^ 1) := .input (matrixVar (0 : Fin 1) 0)
  let p0 : Formula signature (1 * 1 + 2 ^ 1) := .input (auxVar (n := 1) fun _ => false)
  let p1 : Formula signature (1 * 1 + 2 ^ 1) := .input (auxVar (n := 1) fun _ => true)
  let φ : Formula signature (1 * 1 + 2 ^ 1) :=
    .gate .or ![.gate .and ![.gate .not ![z0], p0], .gate .and ![z0, p1]]
  have hpos : AuxSigned 1 1 φ true := by simp [φ, AuxSigned, z0, p0, p1, matrixVar, auxVar]
  have hφ : ∀ Z ∈ (Set.univ : Set (Fin 1 → BitString 1)), ∀ q : BitString 1 → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z) := fun Z _ q => by
    have hrv : rowValues g Z = fun _ => Z 0 0 := funext fun i => by fin_cases i; rfl
    rw [hrv]
    cases hZ : Z 0 0 <;> simp [φ, z0, p0, p1, eval_gate, interpretation, auxInput_matrixVar,
      auxInput_auxVar, hZ]
  obtain ⟨p, hp, hpd⟩ := exists_protocol_of_auxPositive hpos hφ
  have hφd : φ.depthWith binaryCost ≤ 2 := by
    simp [φ, z0, p0, p1, depthWith_gate, binaryCost]
  exact ⟨p, hp, hpd.trans hφd⟩

private def evalZeroFin2 (c : Fin 6) (x : BitString 2) : Bool :=
  match c with
  | 0 => false | 1 => true | 2 => x 0 | 3 => !(x 0) | 4 => x 1 | _ => !(x 1)

private theorem eval_depthZero_fin2 (F : Formula signature 2) (hFd : F.depthWith binaryCost = 0) :
    ∃ c : Fin 6, ∀ x, F.eval interpretation x = evalZeroFin2 c x := by
  induction F with
  | input i =>
    fin_cases i
    · exact ⟨2, fun _ => rfl⟩
    · exact ⟨4, fun _ => rfl⟩
  | gate op args ih =>
    cases op with
    | const b => cases b <;> [exact ⟨0, fun _ => rfl⟩; exact ⟨1, fun _ => rfl⟩]
    | not =>
      obtain ⟨c, hc⟩ := ih 0 (by simpa [binaryCost] using hFd)
      fin_cases c
      · exact ⟨1, fun x => by simp [eval_gate, interpretation, hc x, evalZeroFin2]⟩
      · exact ⟨0, fun x => by simp [eval_gate, interpretation, hc x, evalZeroFin2]⟩
      · exact ⟨3, fun x => by simp [eval_gate, interpretation, hc x, evalZeroFin2]⟩
      · exact ⟨2, fun x => by simp [eval_gate, interpretation, hc x, evalZeroFin2]⟩
      · exact ⟨5, fun x => by simp [eval_gate, interpretation, hc x, evalZeroFin2]⟩
      · exact ⟨4, fun x => by simp [eval_gate, interpretation, hc x, evalZeroFin2]⟩
    | and =>
      simp only [depthWith_gate, binaryCost] at hFd; omega
    | or =>
      simp only [depthWith_gate, binaryCost] at hFd; omega

private theorem eval_depthLeOne_fin2 (F : Formula signature 2) (hFd : F.depthWith binaryCost ≤ 1) :
    ∃ (neg isOr : Bool) (c₀ c₁ : Fin 6), ∀ x : BitString 2,
      F.eval interpretation x =
        let v := if isOr then evalZeroFin2 c₀ x || evalZeroFin2 c₁ x
          else evalZeroFin2 c₀ x && evalZeroFin2 c₁ x
        if neg then !v else v := by
  induction F with
  | input i =>
    obtain ⟨c, hc⟩ := eval_depthZero_fin2 (.input i) (by simp)
    exact ⟨false, false, c, c, fun x => by simp [hc x]⟩
  | gate op args ih =>
    cases op with
    | const b =>
      obtain ⟨c, hc⟩ := eval_depthZero_fin2 (.gate (.const b) args) (by simp)
      exact ⟨false, false, c, c, fun x => by simp [hc x]⟩
    | not =>
      obtain ⟨neg, isOr, c₀, c₁, hc⟩ := ih 0 (by simpa [binaryCost] using hFd)
      exact ⟨!neg, isOr, c₀, c₁, fun x => by cases neg <;> simp [eval_gate, interpretation, hc x]⟩
    | and =>
      have h01 : (args 0).depthWith binaryCost = 0 ∧ (args 1).depthWith binaryCost = 0 := by
        simpa [depthWith_gate, binaryCost] using hFd
      obtain ⟨c₀, hc₀⟩ := eval_depthZero_fin2 (args 0) h01.1
      obtain ⟨c₁, hc₁⟩ := eval_depthZero_fin2 (args 1) h01.2
      exact ⟨false, false, c₀, c₁, fun x => by simp [eval_gate, interpretation, hc₀ x, hc₁ x]⟩
    | or =>
      have h01 : (args 0).depthWith binaryCost = 0 ∧ (args 1).depthWith binaryCost = 0 := by
        simpa [depthWith_gate, binaryCost] using hFd
      obtain ⟨c₀, hc₀⟩ := eval_depthZero_fin2 (args 0) h01.1
      obtain ⟨c₁, hc₁⟩ := eval_depthZero_fin2 (args 1) h01.2
      exact ⟨false, true, c₀, c₁, fun x => by simp [eval_gate, interpretation, hc₀ x, hc₁ x]⟩

/-- Non-vacuity witness for both codeword slice reductions on 2-bit parity (`2 ≤ formulaDepth g`):
comparable fibers (`00`, `01`) and incomparable fibers (`01`, `10`) both lower-bound `R_g`. -/
private example :
    let g : BitString 2 → Bool := fun x => xor (x 0) (x 1)
    let c₀ : BitString 2 := fun _ => false
    let c₁ : BitString 2 := fun i => i = 1
    let c₂ : BitString 2 := fun i => i = 0
    2 ≤ Protocol.ecomplexity (composeKW g)
        {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁}
        {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ∧
      2 ≤ Protocol.ecomplexity (composeKW g)
        {Z | rowValues g Z = c₁ ∨ rowValues g Z = c₂}
        {Z | rowValues g Z = c₁ ∨ rowValues g Z = c₂} + Nat.clog 2 2 := by
  intro g c₀ c₁ c₂
  have hgd : 2 ≤ formulaDepth g := by
    by_contra hlt
    obtain ⟨F, hFc, hFd⟩ := exists_computes_depthWith_eq_formulaDepth g
    obtain ⟨neg, isOr, a, b, hF⟩ := eval_depthLeOne_fin2 F (hFd.le.trans (by omega))
    have hbot : ∀ (neg isOr : Bool) (a b : Fin 6), ¬∀ x : BitString 2,
        (if neg then !(if isOr then evalZeroFin2 a x || evalZeroFin2 b x
          else evalZeroFin2 a x && evalZeroFin2 b x)
         else (if isOr then evalZeroFin2 a x || evalZeroFin2 b x
          else evalZeroFin2 a x && evalZeroFin2 b x)) = xor (x 0) (x 1) := by decide
    exact hbot neg isOr a b fun x => by simpa [← hFc x, g] using (hF x).symm
  have h1 := formulaDepth_le_ecomplexity_comparable_slice (m := 2) (g := g)
    (X := {Z : Fin 2 → BitString 2 | rowValues g Z = c₀ ∨ rowValues g Z = c₁})
    (c₀ := c₀) (c₁ := c₁)
    (fun h => by have := congrFun h 1; simp [c₀, c₁] at this)
    (fun i hi => by simp [c₀] at hi) Set.Subset.rfl
  have h2 := formulaDepth_le_ecomplexity_incomparable_slice (m := 2) (g := g)
    (X := {Z : Fin 2 → BitString 2 | rowValues g Z = c₁ ∨ rowValues g Z = c₂})
    (c₀ := c₁) (c₁ := c₂)
    (fun h => by have := congrFun h 0; simp [c₁, c₂] at this) Set.Subset.rfl
  have hgd' : (2 : ℕ∞) ≤ formulaDepth g := by exact_mod_cast hgd
  exact ⟨hgd'.trans h1, hgd'.trans h2⟩

/-- Non-vacuity witness for `density_highCells_adaptive_le` and
`le_ecomplexity_of_adaptive_summary` on 3-bit parity (`S = Finset.univ`, `m = 2`, `b = 1`, `d = 0`,
`α = 1 / 1024`), checking the exact density RHS `(9 / 16)^2 < 1 / 2` and `CC(R_g(X_fin)) ≥ 1`. -/
private example :
    let g : BitString 3 → Bool := fun x => xor (xor (x 0) (x 1)) (x 2)
    let X_fin : Finset (Fin 2 → BitString 3) := Finset.univ.filter fun Z => g (Z 0) = g (Z 1)
    (1 / 2 + 16 * (2 : ℝ) * (1 / 1024 : ℝ) * (2 : ℝ) ^ 1 : ℝ) ^ 2 < 1 / 2 ∧
      (1 : ℕ∞) ≤ Protocol.ecomplexity (composeKW g)
        (X_fin : Set (Fin 2 → BitString 3)) (X_fin : Set (Fin 2 → BitString 3)) := by
  intro g X_fin
  let T : RowQueryTree 2 3 := .branch 0 (.input 0) .leaf .leaf
  have hq : T.QueriesBounded (fun _ => 1) := by simp [T, RowQueryTree.QueriesBounded]
  have hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ 0 := fun R hR i =>
    (RowQueryTree.rowFormula_depth_le_of_predDepthLe T (b := 1) (d₀ := 0) hq
      (by simp [T, RowQueryTree.PredDepthLe]) R hR i).trans (by decide)
  have hcard : X_fin.card = 32 := by decide
  have hunion : ∀ R ∈ T.leafPreds (fun _ => []), ∀ c : BitString 2,
      ((boxSet Finset.univ (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X_fin).Nonempty →
        boxSet Finset.univ (RowQueryTree.rowFormula R) g c ⊆ X_fin := by
    intro R _ c ⟨Z, hZ⟩ W hW
    rcases Finset.mem_filter.1 hZ with ⟨hZb, hZX⟩
    have hgZ0 : g (Z 0) = c 0 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZb 0)).2
    have hgZ1 : g (Z 1) = c 1 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZb 1)).2
    have hgW0 : g (W 0) = c 0 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hW 0)).2
    have hgW1 : g (W 1) = c 1 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hW 1)).2
    have hgZ : g (Z 0) = g (Z 1) := (Finset.mem_filter.1 hZX).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hgW0, hgW1, ← hgZ0, ← hgZ1, hgZ]⟩
  have hhard : HardSet g Finset.univ 1 (1 / 1024) := hardSet_parity_three
  have hbound := le_ecomplexity_of_adaptive_summary (g := g) hhard T hq hTd
    (by norm_num) X_fin (fun _ _ _ => Finset.mem_univ _) hunion
    (by rw [hcard]; norm_num)
  exact ⟨by norm_num, by simpa using hbound⟩

end Cslib.Circuits.Boolean
