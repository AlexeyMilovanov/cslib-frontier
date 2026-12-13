/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.SumRing

/-!
# Monotone Span Programs for Monotone Threshold Formulas

This module constructs a recursive Shamir/Vandermonde monotone-span-program compiler
(`ThresholdFormula.toMonotoneSpanProgram`) as an intermediate step toward [BonehShoup2023],
Theorem 22.16 (Section 22.5.2.4, pp. 982–983; tracked in #5684). Given a valid monotone
threshold formula `φ` over `Party` (whose leaves are labeled by parties `p : Party` and whose
internal gates `threshold k args` satisfy `1 ≤ k ≤ args.length`, generalizing `n`-ary AND
`k = args.length` and `n`-ary OR `k = 1`) and a field `F` admitting enough distinct nonzero
evaluation points (`φ.maxFanin < Fintype.card F` when `F` is finite, any `F` when `Infinite F`,
or an explicit injective nonzero map `pts : Fin n → F` with `φ.maxFanin ≤ n`), it builds a
monotone span program `P : MonotoneSpanProgram F Party` such that:

* each party `p` holds `P.rowDim p = φ.leafCountOf p` rows, so the total row count equals
  `φ.leafCount` (`∑ p, P.rowDim p = φ.leafCount` when `[Fintype Party]`);
* the auxiliary randomness dimension satisfies `P.tailDim + 1 ≤ φ.leafCount`;
* `P.Accepts S ↔ φ.eval S = true` for every coalition `S : Finset Party`
  (`P.accessStructure = φ.accessStructure`).

## Scope

* `[BonehShoup2023]`, Theorem 22.16 (Section 22.5.2.4, pp. 982–983) is stated for monotone
  formulas with `N` inputs over a finite prime field `ℤ_q` with `q > |φ|`, yielding an MSP and
  derived LSSS with share dimension `|φ|_i`. Here `[Field F]` and `[Fintype Party]` generalize
  `ℤ_q` and `{1, ..., N}`, `φ.maxFanin < Fintype.card F` strictly weakens `q > |φ|` (since
  `φ.maxFanin ≤ φ.leafCount` for valid `φ`), and `exists_monotoneSpanProgram_of_infinite` is an
  infinite-field extension beyond the finite-field theorem.
* This module is an intermediate compilation step toward Theorem 22.16 rather than a
  registered endpoint, leaving #5684 open. Combining `exists_monotoneSpanProgram_of_lt_card`
  with `linearUniformAccessScheme`
  (`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`) yields an
  information-theoretic LSSS using `Classical.choose` reconstruction without computational
  efficiency certificates (#5293).
* The gate-validity condition `ThresholdFormula.IsValid` (`1 ≤ k ≤ args.length` at every gate) is
  necessary for exact `MonotoneSpanProgram` realization: `k = 0` accepts `∅`, whereas every
  `MonotoneSpanProgram` rejects `∅` (`MonotoneSpanProgram.not_accepts_empty`), and `k > args.length`
  represents a constant-false gate whose row count in an empty program would be `0 ≠ leafCount`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula`: inductive monotone threshold formulas.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.IsValid`: validity (`1 ≤ k ≤ args.length`
  at every threshold gate).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.leafCount`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.leafCountOf`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.maxFanin`: leaf counts and maximum gate
  fan-in.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.eval`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accessStructure`: Boolean evaluation and
  monotone access structure.
* `Cslib.Circuits.MonotoneSpanProgram.ofParty`,
  `Cslib.Circuits.MonotoneSpanProgram.thresholdCompose`: single-party and `k`-of-`m` threshold MSP
  combinators.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toMonotoneSpanProgram`: recursive
  Vandermonde/Shamir row-substitution compiler.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.accepts_ofParty_iff`,
  `Cslib.Circuits.MonotoneSpanProgram.accepts_thresholdCompose_iff`: acceptance semantics of the
  leaf and `k`-of-`m` threshold MSP combinators.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.sum_leafCountOf`: sum of per-party leaf
  counts equals `φ.leafCount`.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.eval_mono`: monotonicity of formula
  evaluation.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.rowDim_toMonotoneSpanProgram`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.sum_rowDim_toMonotoneSpanProgram`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.tailDim_toMonotoneSpanProgram_add_one_le`:
  exact per-party row count, total row count `φ.leafCount`, and column bound.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accepts_toMonotoneSpanProgram_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accessStructure_toMonotoneSpanProgram`:
  exact acceptance and access-structure equivalence (`P.accessStructure = φ.accessStructure`).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.exists_monotoneSpanProgram_of_lt_card`:
  finite-field MSP realization step toward [BonehShoup2023], Theorem 22.16 (tracked in #5684).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.exists_monotoneSpanProgram_of_infinite`:
  infinite-field MSP extension beyond [BonehShoup2023], Theorem 22.16.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5.2.4, Theorem 22.16 (pp. 982–983) and Construction 22.2 (pp. 979–980).
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

open Cslib.Crypto.Protocols.SecretSharing

section Combinators

/-- Single-party monotone span program accepting coalitions containing `p`
(leaf base case toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16, pp. 982–983).
Party `p` holds the single `1 × 1` matrix `!![1]`, and every other party holds `0` rows. -/
@[expose] def ofParty (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p : Party) :
    MonotoneSpanProgram F Party where
  tailDim := 0
  rowDim q := if q = p then 1 else 0
  matrix _ _ _ := 1

@[simp]
theorem ofParty_rowDim (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p q : Party) :
    (ofParty F p).rowDim q = if q = p then 1 else 0 :=
  rfl

/-- `ofParty F p` accepts a coalition `S` iff `p ∈ S`. -/
theorem accepts_ofParty_iff {F Party : Type*} [Field F] [DecidableEq Party]
    (p : Party) (S : Finset Party) :
    (ofParty F p).Accepts S ↔ p ∈ S := by
  constructor
  · intro hacc
    by_contra hp
    refine (ofParty F p).not_accepts_of_exists_nullVector (fun _ => 1) rfl (fun q hq => ?_) hacc
    ext r
    exact False.elim (Nat.not_lt_zero r.val
      (by simpa [ofParty, show q ≠ p from fun h => hp (h ▸ hq)] using r.isLt))
  · intro hp
    rw [accepts_iff_exists_vecMul]
    refine ⟨fun _ _ => 1, ?_⟩
    ext c; fin_cases c
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem ⟨p, hp⟩ (Finset.mem_univ _)]
    · rw [Matrix.vecMul, dotProduct,
        Finset.sum_eq_single_of_mem (⟨0, by simp [ofParty]⟩ : Fin ((ofParty F p).rowDim p))
          (Finset.mem_univ _)]
      · simp [ofParty]
      · intro r _ hne
        have hr : r.val < 1 := by simpa [ofParty] using r.isLt
        exact False.elim (hne (Fin.ext (Nat.lt_one_iff.mp hr)))
    · intro q _ hne
      have hne' : q.val ≠ p := fun h => hne (Subtype.ext h)
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun r _ => ?_
      exact False.elim (Nat.not_lt_zero r.val (by simpa [ofParty, hne'] using r.isLt))

/-- `k`-out-of-`m` Shamir/Vandermonde row-substitution combinator on monotone span programs
(inductive gate step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16, pp. 982–983).
Given evaluation points `pts : Fin m → F` and child programs `sub`, each row `(a, b)` of
`sub i` is expanded to `(a, a * pts i, …, a * pts i ^ (k - 1), 0, …, b, …, 0)` with `b` placed
in child `i`'s disjoint auxiliary block. -/
@[expose] def thresholdCompose {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    MonotoneSpanProgram F Party where
  tailDim := (k - 1) + ∑ i : Fin m, (sub i).tailDim
  rowDim p := ∑ i : Fin m, (sub i).rowDim p
  matrix p r c :=
    (fun pr : (i : Fin m) × Fin ((sub i).rowDim p) =>
      Fin.cases
        ((sub pr.fst).matrix p pr.snd 0)
        (fun ct =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub pr.fst).matrix p pr.snd 0 * pts pr.fst ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = pr.fst then
                (sub pr.fst).matrix p pr.snd
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c) (finSigmaFinEquiv.symm r)

@[simp]
theorem thresholdCompose_tailDim {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    (thresholdCompose k pts sub).tailDim = (k - 1) + ∑ i : Fin m, (sub i).tailDim :=
  rfl

@[simp]
theorem thresholdCompose_rowDim {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) (p : Party) :
    (thresholdCompose k pts sub).rowDim p = ∑ i : Fin m, (sub i).rowDim p :=
  rfl

private def composeRowEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) (p : Party) :
    ((i : Fin m) × Fin ((sub i).rowDim p)) ≃ Fin ((thresholdCompose k pts sub).rowDim p) :=
  finSigmaFinEquiv

private def composeTailEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    (Fin (k - 1) ⊕ ((i : Fin m) × Fin ((sub i).tailDim))) ≃
      Fin (thresholdCompose k pts sub).tailDim :=
  (Equiv.sumCongr (Equiv.refl (Fin (k - 1))) finSigmaFinEquiv).trans finSumFinEquiv

private theorem thresholdCompose_matrix_composeRowEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (c : Fin (((k - 1) + ∑ x : Fin m, (sub x).tailDim) + 1)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩) c =
      Fin.cases (motive := fun _ => F)
        ((sub i).matrix p ri 0)
        (fun ct : Fin ((k - 1) + ∑ x : Fin m, (sub x).tailDim) =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub i).matrix p ri 0 * pts i ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = i then
                (sub i).matrix p ri
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c :=
  congrArg
    (fun pr : (x : Fin m) × Fin ((sub x).rowDim p) =>
      Fin.cases (motive := fun _ => F)
        ((sub pr.fst).matrix p pr.snd 0)
        (fun ct : Fin ((k - 1) + ∑ x : Fin m, (sub x).tailDim) =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub pr.fst).matrix p pr.snd 0 * pts pr.fst ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = pr.fst then
                (sub pr.fst).matrix p pr.snd
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c)
    (Equiv.symm_apply_apply
      (finSigmaFinEquiv : ((x : Fin m) × Fin ((sub x).rowDim p)) ≃ _) ⟨i, ri⟩)

private theorem thresholdCompose_matrix_zero {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩) 0 =
      (sub i).matrix p ri 0 :=
  (thresholdCompose_matrix_composeRowEquiv k pts sub p i ri 0).trans Fin.cases_zero

private theorem thresholdCompose_matrix_succ_inl {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p)) (j : Fin (k - 1)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩)
        (Fin.succ (composeTailEquiv k pts sub (Sum.inl j))) =
      (sub i).matrix p ri 0 * pts i ^ (j.val + 1) := by
  refine (thresholdCompose_matrix_composeRowEquiv k pts sub p i ri
    (Fin.succ (finSumFinEquiv
      (Sum.inl j : Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim))))).trans ?_
  rw [Fin.cases_succ, Equiv.symm_apply_apply]

private theorem thresholdCompose_matrix_succ_inr {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (i' : Fin m) (ci' : Fin ((sub i').tailDim)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩)
        (Fin.succ (composeTailEquiv k pts sub (Sum.inr ⟨i', ci'⟩))) =
      if h : i' = i then
        (sub i).matrix p ri
          (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) ci'))
      else 0 := by
  refine (thresholdCompose_matrix_composeRowEquiv k pts sub p i ri
    (Fin.succ (finSumFinEquiv
      (Sum.inr (finSigmaFinEquiv (⟨i', ci'⟩ : (x : Fin m) × Fin ((sub x).tailDim))) :
        Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim))))).trans ?_
  rw [Fin.cases_succ, Equiv.symm_apply_apply]
  dsimp only []
  rw [Equiv.symm_apply_apply]

private def packComposeVec {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F) :
    Fin ((thresholdCompose k pts sub).tailDim + 1) → F :=
  Fin.cases s₀ (fun ct =>
    match (composeTailEquiv k pts sub).symm ct with
    | Sum.inl j => g j
    | Sum.inr pc => t pc.fst pc.snd)

private theorem packComposeVec_zero {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F) :
    packComposeVec k pts sub s₀ g t 0 = s₀ :=
  rfl

private theorem packComposeVec_succ_inl {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F)
    (j : Fin (k - 1)) :
    packComposeVec k pts sub s₀ g t (Fin.succ (composeTailEquiv k pts sub (Sum.inl j))) = g j := by
  dsimp only [packComposeVec]
  rw [Fin.cases_succ, Equiv.symm_apply_apply]

private theorem packComposeVec_succ_inr {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F)
    (i : Fin m) (ci : Fin ((sub i).tailDim)) :
    packComposeVec k pts sub s₀ g t
        (Fin.succ (composeTailEquiv k pts sub (Sum.inr ⟨i, ci⟩))) =
      t i ci := by
  dsimp only [packComposeVec]
  rw [Fin.cases_succ, Equiv.symm_apply_apply]

private theorem share_eq_add_sum_pow {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (g : Shamir.Randomness params) (s₀ : F) (i : Fin m) :
    Shamir.share params g s₀ i =
      s₀ + ∑ j : Fin params.threshold, g j * params.point i ^ (j.val + 1) := by
  sum_ring [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
    Shamir.Polynomial.eval_tailPolynomial, pow_succ']

private theorem thresholdCompose_mulVec_packComposeVec {F Party : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin params.threshold → F)
    (t : (i : Fin m) → Fin ((sub i).tailDim) → F) (p : Party) (i : Fin m)
    (ri : Fin ((sub i).rowDim p)) :
    ((thresholdCompose (params.threshold + 1) params.point sub).matrix p *ᵥ
        packComposeVec (params.threshold + 1) params.point sub s₀ g t)
        (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩) =
      ((sub i).matrix p *ᵥ Fin.cons (Shamir.share params g s₀ i) (t i)) ri := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, thresholdCompose_matrix_zero,
    packComposeVec_zero]
  have htail :
      (∑ ct : Fin (thresholdCompose (params.threshold + 1) params.point sub).tailDim,
          (thresholdCompose (params.threshold + 1) params.point sub).matrix p
              (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩) ct.succ *
            packComposeVec (params.threshold + 1) params.point sub s₀ g t ct.succ) =
        (sub i).matrix p ri 0 *
          (∑ j : Fin params.threshold, g j * params.point i ^ (j.val + 1)) +
          ∑ ci : Fin ((sub i).tailDim), (sub i).matrix p ri ci.succ * t i ci := by
    rw [← Equiv.sum_comp (composeTailEquiv (params.threshold + 1) params.point sub),
      Fintype.sum_sum_type]
    congr 1
    · change ∑ j : Fin params.threshold, _ = _
      sum_ring [thresholdCompose_matrix_succ_inl, packComposeVec_succ_inl]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · refine Finset.sum_congr rfl fun ci _ => ?_
        rw [thresholdCompose_matrix_succ_inr, packComposeVec_succ_inr, dite_eq_left rfl]
        rfl
      · intro i' _ hne
        refine Finset.sum_eq_zero fun ci' _ => ?_
        rw [thresholdCompose_matrix_succ_inr, dite_eq_right hne, zero_mul]
  rw [htail, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, share_eq_add_sum_pow]
  ring

private theorem sum_vecMul_thresholdCompose {F Party : Type*} [Field F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (S : Finset Party) (u : (i : Fin m) → (p : S) → Fin ((sub i).rowDim p.val) → F) :
    (∑ p : S,
        (fun r =>
          u ((composeRowEquiv k pts sub p.val).symm r).fst p
            ((composeRowEquiv k pts sub p.val).symm r).snd) ᵥ*
          (thresholdCompose k pts sub).matrix p.val) =
      fun c =>
        Fin.cases
          (∑ i : Fin m, (∑ p : S, u i p ᵥ* (sub i).matrix p.val) 0)
          (fun ct =>
            match (composeTailEquiv k pts sub).symm ct with
            | Sum.inl j => ∑ i : Fin m, (∑ p : S, u i p ᵥ* (sub i).matrix p.val) 0 *
                pts i ^ (j.val + 1)
            | Sum.inr pc =>
              (∑ p : S, u pc.fst p ᵥ* (sub pc.fst).matrix p.val) pc.snd.succ)
          c := by
  ext c
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  trans ∑ i : Fin m, ∑ p : S, ∑ r : Fin ((sub i).rowDim p.val),
      u i p r * (thresholdCompose k pts sub).matrix p.val
        (composeRowEquiv k pts sub p.val ⟨i, r⟩) c
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (composeRowEquiv k pts sub p.val), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    exact congrArg (fun pr : (x : Fin m) × Fin ((sub x).rowDim p.val) =>
      u pr.fst p pr.snd * _) (Equiv.symm_apply_apply _ _)
  cases c using Fin.cases with
  | zero => simp only [thresholdCompose_matrix_zero, Fin.cases_zero]
  | succ ct =>
    obtain ⟨j | ⟨i', ci'⟩, rfl⟩ := (composeTailEquiv k pts sub).surjective ct
    · simp only [Fin.cases_succ, Equiv.symm_apply_apply, thresholdCompose_matrix_succ_inl]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    · simp only [Fin.cases_succ, Equiv.symm_apply_apply, thresholdCompose_matrix_succ_inr]
      rw [Finset.sum_eq_single_of_mem i' (Finset.mem_univ i')]
      · simp only [↓reduceDIte, Fin.cast_refl, id_eq]
      · intro i _ hne
        simp [hne.symm]

private theorem sum_lagrange_basis_eval_zero {F : Type*} [Field F] {m : ℕ}
    {pts : Fin m → F} (hpts : Function.Injective pts) {K : Finset (Fin m)} (hK : 1 ≤ K.card) :
    ∑ i ∈ K, (Lagrange.basis K pts i).eval 0 = 1 := by
  have hdeg : (1 : Polynomial F).degree < K.card :=
    Polynomial.degree_one_le.trans_lt (Nat.cast_pos.mpr hK)
  simpa using (Lagrange.eval_eq_sum_eval_basis_mul_eval hpts.injOn hdeg 0).symm

private theorem sum_lagrange_basis_eval_zero_mul_pow {F : Type*} [Field F] {m : ℕ}
    {pts : Fin m → F} (hpts : Function.Injective pts) {K : Finset (Fin m)}
    {d : ℕ} (hd : d + 1 < K.card) :
    ∑ i ∈ K, (Lagrange.basis K pts i).eval 0 * pts i ^ (d + 1) = 0 := by
  have hdeg : (Polynomial.X ^ (d + 1) : Polynomial F).degree < K.card :=
    (Polynomial.degree_X_pow_le (d + 1)).trans_lt (by exact_mod_cast hd)
  simpa [zero_pow (Nat.succ_ne_zero d)] using
    (Lagrange.eval_eq_sum_eval_basis_mul_eval hpts.injOn hdeg 0).symm

private theorem not_accepts_thresholdCompose_of_lt {F Party : Type*} [Field F] {m t : ℕ}
    (hkm : t + 1 ≤ m) {pts : Fin m → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (sub : Fin m → MonotoneSpanProgram F Party) (S : Finset Party)
    (hlt : (Finset.univ.filter fun i : Fin m => (sub i).Accepts S).card < t + 1) :
    open Classical in
    ¬ (thresholdCompose (t + 1) pts sub).Accepts S := by
  classical
  let accSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (sub i).Accepts S
  have hle : accSet.card ≤ t := Nat.lt_succ_iff.mp hlt
  let params : Shamir.Params F (Fin m) :=
    ⟨t, by simpa [Fintype.card_fin] using hkm, pts, hpts_inj, hpts_nz⟩
  let g : Fin t → F := Shamir.interpCoeffs params accSet hle 1 0
  let tVec : (i : Fin m) → Fin ((sub i).tailDim) → F := fun i =>
    if hi : (sub i).Accepts S then 0
    else Shamir.share params g 1 i •
      Fin.tail (Classical.choose ((sub i).exists_nullVector_of_not_accepts hi))
  refine not_accepts_of_exists_nullVector (thresholdCompose (t + 1) pts sub)
    (packComposeVec (t + 1) pts sub 1 g tVec) (packComposeVec_zero _ _ _ _ _ _)
    (fun p hp => funext fun r => ?_)
  obtain ⟨⟨i, ri⟩, rfl⟩ := (composeRowEquiv (t + 1) pts sub p).surjective r
  rw [thresholdCompose_mulVec_packComposeVec params sub 1 g tVec p i ri]
  by_cases hi : (sub i).Accepts S
  · have hzero : Shamir.share params g 1 i = 0 :=
      Shamir.share_interpCoeffs params accSet hle 1 0
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hcons : Fin.cons (α := fun _ => F) (Shamir.share params g 1 i) (tVec i) = 0 := by
      simp only [tVec, dite_eq_left hi, hzero]
      ext c; cases c using Fin.cases <;> rfl
    rw [hcons, Matrix.mulVec_zero]
    rfl
  · obtain ⟨hv0, hvnull⟩ := Classical.choose_spec ((sub i).exists_nullVector_of_not_accepts hi)
    have hcons : Fin.cons (α := fun _ => F) (Shamir.share params g 1 i) (tVec i) =
        Shamir.share params g 1 i •
          Classical.choose ((sub i).exists_nullVector_of_not_accepts hi) := by
      ext k
      cases k using Fin.cases with
      | zero => simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hv0, mul_one]
      | succ j => simp only [Fin.cons_succ, tVec, dite_eq_right hi, Pi.smul_apply, Fin.tail]
    rw [hcons, Matrix.mulVec_smul, hvnull p hp, smul_zero]
    rfl

/-- Exact acceptance characterization of `thresholdCompose` when `1 ≤ k ≤ m` and `pts` are
distinct and nonzero: `thresholdCompose k pts sub` accepts `S` iff at least `k` child programs
`sub i` accept `S`. -/
theorem accepts_thresholdCompose_iff {F Party : Type*} [Field F] {m : ℕ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {pts : Fin m → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (sub : Fin m → MonotoneSpanProgram F Party) (S : Finset Party) :
    open Classical in
    (thresholdCompose k pts sub).Accepts S ↔
      k ≤ (Finset.univ.filter fun i : Fin m => (sub i).Accepts S).card := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
  constructor
  · intro hacc
    by_contra hlt
    exact not_accepts_thresholdCompose_of_lt hkm hpts_inj hpts_nz sub S (Nat.not_le.mp hlt) hacc
  · intro hcard
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcard
    let lam : Fin m → F := fun i => (Lagrange.basis K pts i).eval 0
    let w : (i : Fin m) → (p : S) → Fin ((sub i).rowDim p.val) → F := fun i p =>
      if hi : i ∈ K then
        lam i • Classical.choose
          (((sub i).accepts_iff_exists_vecMul S).mp (Finset.mem_filter.mp (hKsub hi)).2) p
      else 0
    rw [accepts_iff_exists_vecMul]
    refine ⟨fun p r =>
      w ((composeRowEquiv (t + 1) pts sub p.val).symm r).fst p
        ((composeRowEquiv (t + 1) pts sub p.val).symm r).snd, ?_⟩
    rw [sum_vecMul_thresholdCompose]
    have hrow : ∀ i : Fin m, (∑ p : S, w i p ᵥ* (sub i).matrix p.val) =
        if i ∈ K then lam i • (sub i).target else 0 := fun i => by
      by_cases hi : i ∈ K
      · simp_rw [w, dite_eq_left hi, Matrix.smul_vecMul, ← Finset.smul_sum]
        rw [ite_eq_left hi, Classical.choose_spec
          (((sub i).accepts_iff_exists_vecMul S).mp (Finset.mem_filter.mp (hKsub hi)).2)]
      · simp [w, hi]
    ext c
    cases c using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, hrow, target_zero, ite_apply, Pi.smul_apply, smul_eq_mul, mul_one,
        Pi.zero_apply, Finset.sum_ite_mem, Finset.univ_inter]
      exact sum_lagrange_basis_eval_zero hpts_inj (hKcard ▸ Nat.le_add_left 1 t)
    | succ ct =>
      obtain ⟨j | pc, rfl⟩ := (composeTailEquiv (t + 1) pts sub).surjective ct
      · rw [Fin.cases_succ, Equiv.symm_apply_apply, target, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
        simp only [hrow, ite_apply, Pi.smul_apply, target_zero, smul_eq_mul, mul_one, Pi.zero_apply,
          ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        exact sum_lagrange_basis_eval_zero_mul_pow hpts_inj
          (by rw [hKcard]; exact Nat.succ_lt_succ j.isLt)
      · rw [Fin.cases_succ, Equiv.symm_apply_apply]
        dsimp only []
        rw [hrow]
        simp only [target, ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.single_eq_of_ne (Fin.succ_ne_zero _),
          mul_zero, ite_self]

end Combinators

end Cslib.Circuits.MonotoneSpanProgram

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits
open Cslib.Circuits.MonotoneSpanProgram

universe u v

/-- A monotone threshold formula over `Party` (step toward [BonehShoup2023], Section 22.5.2.4,
Theorem 22.16, pp. 982–983): leaves are labeled by parties `p : Party`, and internal nodes
`threshold k args` compute the `k`-out-of-`args.length` threshold function on their child
subformulas (generalizing `n`-ary AND `k = args.length` and `n`-ary OR `k = 1`). -/
inductive ThresholdFormula (Party : Type*) : Type _ where
  /-- A leaf labeled by party `p`. -/
  | leaf (p : Party)
  /-- A `k`-out-of-`args.length` threshold gate over child formulas `args`. -/
  | threshold (k : ℕ) (args : List (ThresholdFormula Party))

namespace ThresholdFormula

section Operations

variable {Party : Type*}

/-- Strong structural induction principle on `ThresholdFormula Party` resolving the nested
`List (ThresholdFormula Party)` recursion once for all theorems. -/
@[elab_as_elim]
theorem recOn' {P : ThresholdFormula Party → Prop} (φ : ThresholdFormula Party)
    (leaf : ∀ p, P (.leaf p))
    (threshold : ∀ k args, (∀ c ∈ args, P c) → P (.threshold k args)) : P φ :=
  match φ with
  | .leaf p => leaf p
  | .threshold k args => threshold k args fun c _ => recOn' c leaf threshold
termination_by sizeOf φ

mutual

/-- Boolean validity checker: every threshold gate satisfies `1 ≤ k ≤ args.length`. -/
@[expose] def isValidBool : ThresholdFormula Party → Bool
  | .leaf _ => true
  | .threshold k args => decide (1 ≤ k ∧ k ≤ args.length) && isValidList args

/-- Helper checking `isValidBool` across a list of child formulas. -/
@[expose] def isValidList : List (ThresholdFormula Party) → Bool
  | [] => true
  | c :: cs => c.isValidBool && isValidList cs

end

private theorem isValidList_eq_true_iff (args : List (ThresholdFormula Party)) :
    isValidList args = true ↔ ∀ c ∈ args, c.isValidBool = true := by
  induction args with
  | nil => simp [isValidList]
  | cons c cs ih =>
    simp [isValidList, Bool.and_eq_true, ih]

/-- Every threshold gate satisfies `1 ≤ k ≤ args.length`. Necessary for exact `MonotoneSpanProgram`
realization since `k = 0` accepts `∅`, whereas every `MonotoneSpanProgram` rejects `∅`
(`MonotoneSpanProgram.not_accepts_empty`), and `k > m` yields constant `false`. -/
@[expose] def IsValid (φ : ThresholdFormula Party) : Prop :=
  φ.isValidBool = true

@[simp]
theorem isValid_threshold_iff (k : ℕ) (args : List (ThresholdFormula Party)) :
    (threshold k args).IsValid ↔ 1 ≤ k ∧ k ≤ args.length ∧ ∀ c ∈ args, c.IsValid := by
  simp [IsValid, isValidBool, Bool.and_eq_true, isValidList_eq_true_iff, and_assoc]

instance decidableIsValid (φ : ThresholdFormula Party) : Decidable φ.IsValid :=
  inferInstanceAs (Decidable (φ.isValidBool = true))

mutual

/-- Total number of leaves in `φ` ([BonehShoup2023], Section 22.5.2.4, Theorem 22.16 formula size,
pp. 982–983). -/
@[expose] def leafCount : ThresholdFormula Party → ℕ
  | .leaf _ => 1
  | .threshold _ args => leafCountList args

/-- Helper summing `leafCount` across a list of child formulas. -/
@[expose] def leafCountList : List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => c.leafCount + leafCountList cs

end

private theorem leafCountList_eq_sum (args : List (ThresholdFormula Party)) :
    leafCountList args = (args.map leafCount).sum := by
  induction args with
  | nil => rfl
  | cons c cs ih => simp [leafCountList, ih]

@[simp]
theorem leafCount_leaf (p : Party) : (leaf p).leafCount = 1 :=
  rfl

@[simp]
theorem leafCount_threshold (k : ℕ) (args : List (ThresholdFormula Party)) :
    (threshold k args).leafCount = (args.map leafCount).sum :=
  leafCountList_eq_sum args

mutual

/-- Number of leaves labeled by party `p` in `φ`. -/
@[expose] def leafCountOf [DecidableEq Party] (p : Party) : ThresholdFormula Party → ℕ
  | .leaf q => if q = p then 1 else 0
  | .threshold _ args => leafCountOfList p args

/-- Helper summing `leafCountOf p` across child formulas. -/
@[expose] def leafCountOfList [DecidableEq Party] (p : Party) :
    List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => c.leafCountOf p + leafCountOfList p cs

end

private theorem leafCountOfList_eq_sum [DecidableEq Party] (p : Party)
    (args : List (ThresholdFormula Party)) :
    leafCountOfList p args = (args.map (leafCountOf p)).sum := by
  induction args with
  | nil => rfl
  | cons c cs ih => simp [leafCountOfList, ih]

@[simp]
theorem leafCountOf_leaf [DecidableEq Party] (p q : Party) :
    (leaf q).leafCountOf p = if q = p then 1 else 0 :=
  rfl

@[simp]
theorem leafCountOf_threshold [DecidableEq Party] (p : Party) (k : ℕ)
    (args : List (ThresholdFormula Party)) :
    (threshold k args).leafCountOf p = (args.map (leafCountOf p)).sum :=
  leafCountOfList_eq_sum p args

/-- Sum of `φ.leafCountOf p` over all parties `p` equals `φ.leafCount`. -/
theorem sum_leafCountOf [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party) :
    ∑ p : Party, φ.leafCountOf p = φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp
  | threshold k args ih =>
    simp only [leafCountOf_threshold, leafCount_threshold]
    induction args with
    | nil => simp
    | cons c cs ihcs =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih c (by simp), ihcs (fun x hx => ih x (by simp [hx]))]

mutual

/-- Maximum gate fan-in (`args.length`) occurring anywhere in `φ` (`0` for a leaf). -/
@[expose] def maxFanin : ThresholdFormula Party → ℕ
  | .leaf _ => 0
  | .threshold _ args => max args.length (maxFaninList args)

/-- Helper computing the maximum `maxFanin` across child formulas. -/
@[expose] def maxFaninList : List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => max c.maxFanin (maxFaninList cs)

end

private theorem length_le_maxFanin (k : ℕ) (args : List (ThresholdFormula Party)) :
    args.length ≤ (threshold k args).maxFanin :=
  le_max_left _ _

private theorem maxFanin_le_of_mem_maxFaninList {c : ThresholdFormula Party}
    {args : List (ThresholdFormula Party)} (hc : c ∈ args) :
    c.maxFanin ≤ maxFaninList args := by
  induction args with
  | nil => simp at hc
  | cons a as ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hcs
    · exact le_max_left _ _
    · exact (ih hcs).trans (le_max_right _ _)

mutual

/-- Boolean evaluation of a monotone threshold formula on coalition `S : Finset Party`. -/
@[expose] def eval [DecidableEq Party] (S : Finset Party) : ThresholdFormula Party → Bool
  | .leaf p => decide (p ∈ S)
  | .threshold k args => decide (k ≤ countTrue S args)

/-- Helper counting how many child formulas evaluate to `true` on `S`. -/
@[expose] def countTrue [DecidableEq Party] (S : Finset Party) :
    List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => (if c.eval S then 1 else 0) + countTrue S cs

end

private theorem countTrue_eq_countP [DecidableEq Party] (S : Finset Party)
    (args : List (ThresholdFormula Party)) :
    countTrue S args = args.countP (eval S) := by
  induction args with
  | nil => rfl
  | cons c cs ih =>
    simp only [countTrue, List.countP_cons, ih]
    cases c.eval S <;> simp [Nat.add_comm]

@[simp]
theorem eval_leaf [DecidableEq Party] (S : Finset Party) (p : Party) :
    (leaf p).eval S = decide (p ∈ S) :=
  rfl

@[simp]
theorem eval_threshold [DecidableEq Party] (S : Finset Party) (k : ℕ)
    (args : List (ThresholdFormula Party)) :
    (threshold k args).eval S = decide (k ≤ args.countP (eval S)) := by
  simp [eval, countTrue_eq_countP]

/-- Evaluating a monotone threshold formula is monotone in the coalition `S`. -/
theorem eval_mono [DecidableEq Party] (φ : ThresholdFormula Party) :
    Monotone (fun S : Finset Party => φ.eval S = true) := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    intro S T hST hS
    simp only [eval_leaf, decide_eq_true_eq] at hS ⊢
    exact hST hS
  | threshold k args ih =>
    intro S T hST hS
    simp only [eval_threshold, decide_eq_true_eq] at hS ⊢
    exact hS.trans (List.countP_mono_left fun c hc hcS => ih c hc hST hcS)

/-- The monotone `AccessStructure` recognized by a threshold formula `φ`. -/
@[expose] def accessStructure [DecidableEq Party] (φ : ThresholdFormula Party) :
    AccessStructure Party where
  authorized S := φ.eval S = true
  mono _ _ hST hS := eval_mono φ hST hS

@[simp]
theorem accessStructure_authorized_iff [DecidableEq Party] (φ : ThresholdFormula Party)
    (S : Finset Party) :
    φ.accessStructure.authorized S ↔ φ.eval S = true :=
  Iff.rfl

instance [DecidableEq Party] (φ : ThresholdFormula Party) (S : Finset Party) :
    Decidable (φ.accessStructure.authorized S) :=
  inferInstanceAs (Decidable (φ.eval S = true))

end Operations

section Compilation

mutual

/-- Recursive Shamir/Vandermonde row-substitution compiler converting a monotone threshold formula
`φ` into a `MonotoneSpanProgram F Party`, using evaluation points `pts : Fin n → F` with
`hφ : φ.maxFanin ≤ n` (intermediate step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16,
pp. 982–983). -/
@[expose] def toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) :
    (φ : ThresholdFormula Party) → φ.maxFanin ≤ n → MonotoneSpanProgram F Party
  | .leaf p, _ => MonotoneSpanProgram.ofParty F p
  | .threshold k args, hφ =>
    let hlen : args.length ≤ n := (le_max_left _ _).trans hφ
    MonotoneSpanProgram.thresholdCompose k
      (fun i : Fin args.length => pts (Fin.castLE hlen i))
      (compileList pts args ((le_max_right _ _).trans hφ))

/-- Helper compiling a list of child formulas into `Fin args.length → MonotoneSpanProgram`. -/
@[expose] def compileList {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) :
    (args : List (ThresholdFormula Party)) → maxFaninList args ≤ n →
      Fin args.length → MonotoneSpanProgram F Party
  | [], _ => Fin.elim0
  | c :: cs, h =>
    Fin.cons (toMonotoneSpanProgram pts c ((le_max_left _ _).trans h))
      (compileList pts cs ((le_max_right _ _).trans h))

end

private theorem compileList_apply {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F)
    (args : List (ThresholdFormula Party))
    (h : maxFaninList args ≤ n) (i : Fin args.length) :
    compileList pts args h i =
      toMonotoneSpanProgram pts args[i.val]
        ((maxFanin_le_of_mem_maxFaninList (List.getElem_mem i.isLt)).trans h) := by
  induction args with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [compileList, Fin.cons_succ]
      exact ih ((le_max_right _ _).trans h) j

/-- Each party `p` receives exactly `φ.leafCountOf p` rows in `φ.toMonotoneSpanProgram pts hφ`. -/
theorem rowDim_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (φ : ThresholdFormula Party) (hφ : φ.maxFanin ≤ n) (p : Party) :
    (toMonotoneSpanProgram pts φ hφ).rowDim p = φ.leafCountOf p := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q =>
    simp [toMonotoneSpanProgram, eq_comm]
  | threshold k args ih =>
    rw [toMonotoneSpanProgram, thresholdCompose_rowDim, leafCountOf_threshold]
    have hcongr :
        (fun i : Fin args.length =>
          (compileList pts args ((le_max_right _ _).trans hφ) i).rowDim p) =
          fun i : Fin args.length => args[i.val].leafCountOf p := by
      ext i
      rw [compileList_apply]
      exact ih args[i.val] (List.getElem_mem i.isLt) _
    rw [hcongr, ← Fin.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)

/-- Total row count of `φ.toMonotoneSpanProgram pts hφ` equals `φ.leafCount`
(step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16, p. 983). -/
theorem sum_rowDim_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [Fintype Party] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (φ : ThresholdFormula Party) (hφ : φ.maxFanin ≤ n) :
    ∑ p : Party, (toMonotoneSpanProgram pts φ hφ).rowDim p = φ.leafCount := by
  simp_rw [rowDim_toMonotoneSpanProgram]
  exact φ.sum_leafCountOf

/-- For every valid formula, the column count `tailDim + 1` of `φ.toMonotoneSpanProgram pts hφ`
is at most `φ.leafCount`. -/
theorem tailDim_toMonotoneSpanProgram_add_one_le {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n) :
    (toMonotoneSpanProgram pts φ hφ).tailDim + 1 ≤ φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp [toMonotoneSpanProgram, ofParty]
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hvalid
    rw [toMonotoneSpanProgram, thresholdCompose_tailDim, leafCount_threshold]
    have hsum :
        (∑ i : Fin args.length,
          (compileList pts args ((le_max_right _ _).trans hφ) i).tailDim) + args.length ≤
          (args.map leafCount).sum := by
      have hterm :
          ∀ i : Fin args.length,
            (compileList pts args ((le_max_right _ _).trans hφ) i).tailDim + 1 ≤
              args[i.val].leafCount := by
        intro i
        rw [compileList_apply]
        exact ih args[i.val] (List.getElem_mem i.isLt)
          (hvalid.right.right args[i.val] (List.getElem_mem i.isLt)) _
      have hsum_le :
          ∑ i : Fin args.length,
            ((compileList pts args ((le_max_right _ _).trans hφ) i).tailDim + 1) ≤
            ∑ i : Fin args.length, args[i.val].leafCount :=
        Finset.sum_le_sum fun i _ => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum_le
      have hmap : (args.map leafCount).sum = ∑ i : Fin args.length, args[i.val].leafCount := by
        rw [← Fin.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (by simp)
      omega
    omega

/-- **Acceptance Equivalence** (step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16,
pp. 982–983): for any valid monotone threshold formula `φ` and any injective nonzero
evaluation-point assignment `pts : Fin n → F` with `φ.maxFanin ≤ n`,
`φ.toMonotoneSpanProgram pts hφ` accepts coalition `S` iff `φ.eval S = true`. -/
theorem accepts_toMonotoneSpanProgram_iff {F : Type u} {Party : Type v}
    [Field F] [DecidableEq Party] {n : ℕ} {pts : Fin n → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n)
    (S : Finset Party) :
    (toMonotoneSpanProgram pts φ hφ).Accepts S ↔ φ.eval S = true := by
  classical
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    rw [toMonotoneSpanProgram, accepts_ofParty_iff, eval_leaf, decide_eq_true_eq]
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hvalid
    have hlen : args.length ≤ n := (length_le_maxFanin k args).trans hφ
    have hsub_inj : Function.Injective (fun i : Fin args.length => pts (Fin.castLE hlen i)) :=
      fun _ _ h => Fin.ext (Fin.val_eq_of_eq (Fin.castLE_injective hlen (hpts_inj h)))
    have hsub_nz : ∀ i : Fin args.length, pts (Fin.castLE hlen i) ≠ 0 :=
      fun i => hpts_nz (Fin.castLE hlen i)
    rw [toMonotoneSpanProgram,
      accepts_thresholdCompose_iff hvalid.left hvalid.right.left hsub_inj hsub_nz,
      eval_threshold, decide_eq_true_eq]
    have hchild :
        ∀ i : Fin args.length,
          (compileList pts args ((le_max_right _ _).trans hφ) i).Accepts S ↔
            args[i.val].eval S = true := by
      intro i
      rw [compileList_apply]
      exact ih args[i.val] (List.getElem_mem i.isLt)
        (hvalid.right.right args[i.val] (List.getElem_mem i.isLt)) _
    have hfilt :
        (Finset.univ.filter fun i : Fin args.length =>
          (compileList pts args ((le_max_right _ _).trans hφ) i).Accepts S) =
          Finset.univ.filter fun i : Fin args.length => args[i.val].eval S = true := by
      ext i
      simp [hchild i]
    rw [hfilt, List.countP_eq_card_filter_getElem]
    rfl

/-- The access structure recognized by `φ.toMonotoneSpanProgram pts hφ` equals
`φ.accessStructure`. -/
theorem accessStructure_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Field F] [DecidableEq Party] {n : ℕ} {pts : Fin n → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n) :
    (toMonotoneSpanProgram pts φ hφ).accessStructure = φ.accessStructure := by
  ext S
  exact accepts_toMonotoneSpanProgram_iff hpts_inj hpts_nz φ hvalid hφ S

private theorem exists_injective_nonzero_of_lt_card {F : Type u} [Field F] [Fintype F]
    {n : ℕ} (hn : n < Fintype.card F) :
    ∃ pts : Fin n → F, Function.Injective pts ∧ ∀ i, pts i ≠ 0 := by
  classical
  let nz := (Finset.univ : Finset F).erase 0
  have hcard : nz.card = Fintype.card F - 1 := Finset.card_erase_of_mem (Finset.mem_univ (0 : F))
  have hle : n ≤ Fintype.card { x : F // x ∈ nz } := by
    rw [Fintype.card_coe, hcard]
    omega
  obtain ⟨e⟩ := Fintype.truncEquivFin { x : F // x ∈ nz }
  refine ⟨fun i => (e.symm (Fin.castLE hle i)).val, ?_, ?_⟩
  · intro i j hij
    exact Fin.castLE_injective hle (e.symm.injective (Subtype.ext hij))
  · intro i
    exact (Finset.mem_erase.mp (e.symm (Fin.castLE hle i)).property).left

private theorem exists_injective_nonzero_of_infinite {F : Type u} [Field F] [Infinite F]
    (n : ℕ) : ∃ pts : Fin n → F, Function.Injective pts ∧ ∀ i, pts i ≠ 0 := by
  have hinf : ({ x : F | x ≠ 0 } : Set F).Infinite :=
    @Set.Infinite.mono F (Set.univ \ {(0 : F)}) { x : F | x ≠ 0 }
      (fun _ hx h0 => hx.right (Set.mem_singleton_iff.mpr h0))
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F)))
  let emb : ℕ ↪ { x : F // x ≠ 0 } := hinf.natEmbedding
  refine ⟨fun i => (emb i.val).val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (emb.injective (Subtype.ext hij))
  · intro i
    exact (emb i.val).property

/-- Intermediate finite-field MSP step toward [BonehShoup2023], Theorem 22.16
(Section 22.5.2.4, pp. 982–983; tracked in #5684): for every valid monotone threshold formula `φ`
and finite field `F` with `φ.maxFanin < Fintype.card F`, there exists a
`MonotoneSpanProgram F Party` recognizing `φ.accessStructure` with per-party row counts
`φ.leafCountOf`, total row count `φ.leafCount`, and column count at most `φ.leafCount`.
Generalizes Theorem 22.16's prime field `ℤ_q`, party set `{1, ..., N}`, and `q > |φ|` hypothesis,
without the derived LSSS efficiency claims (#5293). -/
theorem exists_monotoneSpanProgram_of_lt_card {F : Type u} {Party : Type v}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hcard : φ.maxFanin < Fintype.card F) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount := by
  obtain ⟨pts, hinj, hnz⟩ := exists_injective_nonzero_of_lt_card hcard
  refine ⟨toMonotoneSpanProgram pts φ le_rfl,
    accessStructure_toMonotoneSpanProgram hinj hnz φ hvalid le_rfl,
    rowDim_toMonotoneSpanProgram pts φ le_rfl,
    sum_rowDim_toMonotoneSpanProgram pts φ le_rfl,
    tailDim_toMonotoneSpanProgram_add_one_le pts φ hvalid le_rfl⟩

/-- Infinite-field MSP extension (beyond [BonehShoup2023], Theorem 22.16, Section 22.5.2.4,
pp. 982–983, which is stated for finite prime fields `ℤ_q`): every valid monotone threshold formula
`φ` over an infinite field `F` has a `MonotoneSpanProgram F Party` recognizing `φ.accessStructure`
with total row count `φ.leafCount` and column count at most `φ.leafCount`. -/
theorem exists_monotoneSpanProgram_of_infinite {F : Type u} {Party : Type v}
    [Field F] [Infinite F] [Fintype Party] [DecidableEq Party]
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount := by
  obtain ⟨pts, hinj, hnz⟩ := exists_injective_nonzero_of_infinite (F := F) φ.maxFanin
  refine ⟨toMonotoneSpanProgram pts φ le_rfl,
    accessStructure_toMonotoneSpanProgram hinj hnz φ hvalid le_rfl,
    rowDim_toMonotoneSpanProgram pts φ le_rfl,
    sum_rowDim_toMonotoneSpanProgram pts φ le_rfl,
    tailDim_toMonotoneSpanProgram_add_one_le pts φ hvalid le_rfl⟩

end Compilation

end ThresholdFormula

end Cslib.Crypto.Protocols.SecretSharing
