/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.Potential
import CslibFrontier.Foundations.Data.List.SumIndicator
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Symmetric `≤ 1`-leaf slack and pointwise binary-gate composition bounds

Defines the one-step potential sum `muSum1` and symmetric `≤ 1`-leaf slack `kLe1` for the
clean-room rational two-weight twig potential `μ = 7 * L + 2 * tw` (`Γ = 25 / 16`, after
[Paterson and Zwick, Section 2][PatersonZwick1993]), and proves pointwise `fixAnd`/`fixOr`
potential-plus-slack composition inequalities together with the literal-child attachment steps
(`one_leaf_step_L`, `one_leaf_step_R`).

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.muSum1`: sum of `μ` over all single-variable clean
  restrictions in `V × Bool`.
* `Cslib.Circuits.Boolean.PatersonZwick.isLe1`, `Cslib.Circuits.Boolean.PatersonZwick.kLe1`:
  indicator and count of single-variable restrictions collapsing to at most one leaf.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.fixAnd_theta_base`,
  `Cslib.Circuits.Boolean.PatersonZwick.fixOr_theta_base`: pointwise potential-plus-slack
  composition bounds at binary gates.
* `Cslib.Circuits.Boolean.PatersonZwick.one_leaf_step_L`,
  `Cslib.Circuits.Boolean.PatersonZwick.one_leaf_step_R`: inductive step when one child is a
  literal leaf and its sibling has at least two leaves.

## Implementation notes

The pointwise composition weight `8 * muExt E + 16 * isLe1 E` combines the potential `μ` with the
`≤ 1`-leaf collapse indicator so that whenever either child of a binary gate collapses to `≤ 1`
leaf, the gate yields at least a `16`-unit surplus (`fixAnd_theta_base`), and when a literal child
triggers sibling cleaning (`occurs a sib = true`), it yields a `72`-unit surplus
(`fixAnd_theta_litL_occurs`, `fixAnd_theta_litR_occurs`, `fixAnd_theta_same_litVar`).

All disjunction bounds (`fixOr_*` and the `.or` half of `one_leaf_step_L`/`one_leaf_step_R`) are
derived from their conjunction counterparts by De Morgan duality (`extDual`,
`fixOr_clCore_extDual`).

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

variable {n : Nat}

/-- Sum of `μ_ext(cleanRestrict1 i b E)` over `(i, b) ∈ V × Bool`. -/
@[expose] def muSum1 (V : List (Fin n)) (E : ExtFormula n) : Nat :=
  (V.map fun i => muExt (cleanRestrict1 i false E) + muExt (cleanRestrict1 i true E)).sum

/-- Indicator `1` iff `E.leafCount ≤ 1` (collapsed to `.const` or single literal). -/
def isLe1 (E : ExtFormula n) : Nat :=
  if E.leafCount ≤ 1 then 1 else 0

/-- Count of restrictions `(i, b) ∈ V × Bool` with `L(cleanRestrict1 i b E) ≤ 1`. -/
@[expose] def kLe1 (V : List (Fin n)) (E : ExtFormula n) : Nat :=
  (V.map fun i => isLe1 (cleanRestrict1 i false E) + isLe1 (cleanRestrict1 i true E)).sum

theorem isLe1_const (b : Bool) : isLe1 (.const b : ExtFormula n) = 1 := by rfl

theorem isLe1_of_leaf {F : NnfFormula n} (h : isLeaf F = true) :
    isLe1 (.core F) = 1 := by
  have hL : F.leafCount = 1 := (leafCount_eq_one_iff_isLeaf F).mpr h
  simp [isLe1, ExtFormula.leafCount, hL]

theorem isLe1_of_two_le {F : NnfFormula n} (h : 2 ≤ F.leafCount) :
    isLe1 (.core F) = 0 := by
  unfold isLe1
  by_cases h1 : (ExtFormula.core F).leafCount ≤ 1
  · simp only [ExtFormula.leafCount] at h1
    omega
  · rw [ite_eq_right h1]

theorem isLe1_le_one (E : ExtFormula n) : isLe1 E ≤ 1 := by
  unfold isLe1
  split <;> omega

theorem muExt_core_add_of_two_le {l r : NnfFormula n}
    (hl : 2 ≤ l.leafCount) (hr : 2 ≤ r.leafCount) :
    mu (.and l r) = mu l + mu r ∧ mu (.or l r) = mu l + mu r := by
  have hlf : isLeaf l = false := (two_le_leafCount_iff_not_isLeaf l).mp hl
  have hrf : isLeaf r = false := (two_le_leafCount_iff_not_isLeaf r).mp hr
  simp only [mu, tw, NnfFormula.leafCount, hlf, hrf, Bool.and_self, Bool.false_eq_true, ite_false]
  omega

/-- Conjunction attaching literal `lit` on the left (`isLeft = true`) or right (`false`). -/
private def attachAnd (isLeft : Bool) (lit sib : NnfFormula n) : NnfFormula n :=
  if isLeft then .and lit sib else .and sib lit

/-- Disjunction attaching literal `lit` on the left (`isLeft = true`) or right (`false`). -/
private def attachOr (isLeft : Bool) (lit sib : NnfFormula n) : NnfFormula n :=
  if isLeft then .or lit sib else .or sib lit

/-- Extended conjunction attaching literal `lit` on the left or right of `E`. -/
private def mkAndLit (isLeft : Bool) (lit : NnfFormula n) (E : ExtFormula n) : ExtFormula n :=
  if isLeft then mkAnd (.core lit) E else mkAnd E (.core lit)

private theorem muExt_core_add_lit (isLeft : Bool) {lit sib : NnfFormula n}
    (hlit : isLeaf lit = true) (hsib : 2 ≤ sib.leafCount) :
    mu (attachAnd isLeft lit sib) = 7 + mu sib ∧ mu (attachOr isLeft lit sib) = 7 + mu sib := by
  have hL := (leafCount_eq_one_iff_isLeaf lit).mpr hlit
  have htw := tw_eq_zero_of_isLeaf hlit
  have hsf := (two_le_leafCount_iff_not_isLeaf sib).mp hsib
  cases isLeft <;>
    (simp only [attachAnd, attachOr, mu, Bool.false_eq_true, ↓reduceIte]
     simp only [tw, NnfFormula.leafCount, hlit, hsf, Bool.true_and, Bool.false_and,
       Bool.false_eq_true, ↓reduceIte, hL, htw]
     omega)

theorem cleanRestrict1_of_not_occurs (i : Fin n) (b : Bool) (G : NnfFormula n)
    (hc : IsClean G) (hocc : occurs i G = false) :
    cleanRestrict1 i b (.core G) = .core G := by
  unfold cleanRestrict1 restrictExt
  dsimp only
  rw [restrict1_of_not_occurs i b G hocc]
  exact cleanExt_of_isClean G hc

/-! ### Duality invariance for `isLe1`, `muSum1`, and `kLe1` -/

private theorem isLe1_extDual (E : ExtFormula n) : isLe1 (extDual E) = isLe1 E := by
  simp [isLe1, leafCount_extDual]

private theorem muSum1_extDual (V : List (Fin n)) (E : ExtFormula n) :
    muSum1 V (extDual E) = muSum1 V E := by
  simp only [muSum1, cleanRestrict1_extDual, muExt_extDual]

private theorem kLe1_extDual (V : List (Fin n)) (E : ExtFormula n) :
    kLe1 V (extDual E) = kLe1 V E := by
  simp only [kLe1, cleanRestrict1_extDual, isLe1_extDual]

private theorem isLe1_core_nnfDual (F : NnfFormula n) :
    isLe1 (.core (nnfDual F)) = isLe1 (.core F) := isLe1_extDual (.core F)

private theorem muSum1_core_nnfDual (V : List (Fin n)) (F : NnfFormula n) :
    muSum1 V (.core (nnfDual F)) = muSum1 V (.core F) := muSum1_extDual V (.core F)

private theorem kLe1_core_nnfDual (V : List (Fin n)) (F : NnfFormula n) :
    kLe1 V (.core (nnfDual F)) = kLe1 V (.core F) := kLe1_extDual V (.core F)

/-! ### Pointwise binary-gate composition bounds -/

private theorem isLe1_core_and (l r : NnfFormula n) :
    isLe1 (.core (.and l r)) = 0 := by
  apply isLe1_of_two_le
  have hl := nnfFormula_leafCount_pos l
  have hr := nnfFormula_leafCount_pos r
  simp only [NnfFormula.leafCount]
  omega

private theorem muExt_cleanExt_restrict1_lt (a : Fin n) (v : Bool) (G : NnfFormula n)
    (hocc : occurs a G = true) :
    muExt (cleanExt (restrict1 a v G)) + 7 ≤ mu G := by
  have hlt := restrict1_leafCount_lt_of_occurs a v G hocc
  have hL := (cleanExt_spec (restrict1 a v G)).leafCount_le
  have htw : twExt (cleanExt (restrict1 a v G)) ≤ tw G :=
    Nat.le_trans (twExt_cleanExt_le (restrict1 a v G)) (twExt_restrict1_le a v G)
  rw [muExt_eq_seven_add_two_tw]
  unfold mu
  omega

/-- Shared case analysis when a literal leaf `lit` restricts variable `a` inside an occurring
sibling `sib` under `mkAnd` (either left-child or right-child orientation). -/
private theorem mkAnd_lit_cleanRestrict_theta (isLeft : Bool)
    (lit sib : NnfFormula n) (a : Fin n) (v : Bool)
    (hlit : isLeaf lit = true) (hocc : occurs a sib = true) :
    (2 ≤ sib.leafCount →
      8 * muExt (mkAndLit isLeft lit (cleanExt (restrict1 a v sib))) +
        16 * isLe1 (mkAndLit isLeft lit (cleanExt (restrict1 a v sib))) + 72 ≤
        8 * (mu lit + mu sib) + 16 * isLe1 (.core lit) + 16 * isLe1 (.core sib)) ∧
    (8 * muExt (mkAndLit isLeft lit (cleanExt (restrict1 a v sib))) +
      16 * isLe1 (mkAndLit isLeft lit (cleanExt (restrict1 a v sib))) + 16 ≤
      8 * (mu lit + mu sib) + 16 * isLe1 (.core lit) + 16 * isLe1 (.core sib)) := by
  have hmulit : mu lit = 7 := mu_leaf hlit
  have hle1lit : isLe1 (.core lit) = 1 := isLe1_of_leaf hlit
  have hred := muExt_cleanExt_restrict1_lt a v sib hocc
  have hmu_ge7 : 7 ≤ mu sib := seven_le_mu sib
  cases hE : cleanExt (restrict1 a v sib) with
  -- Cleaned restricted sibling collapsed to a constant
  | const cb =>
    have hconst : 8 * muExt (mkAndLit isLeft lit (.const cb)) +
        16 * isLe1 (mkAndLit isLeft lit (.const cb)) ≤ 72 := by
      cases isLeft <;> cases cb <;>
        simp [mkAndLit, mkAnd, muExt, isLe1_const, hmulit, hle1lit]
    refine ⟨fun hs2 => ?_, by omega⟩
    have := mu_ge_16_of_two_le hs2
    omega
  -- Cleaned restricted sibling remains a core formula `s''`
  | core s'' =>
    rw [hE] at hred
    simp only [muExt] at hred
    have hEf_core : mkAndLit isLeft lit (.core s'') = .core (attachAnd isLeft lit s'') := by
      cases isLeft <;> simp [mkAndLit, attachAnd, mkAnd]
    have hle1g : isLe1 (mkAndLit isLeft lit (.core s'')) = 0 := by
      rw [hEf_core]
      cases isLeft
      · exact isLe1_core_and s'' lit
      · exact isLe1_core_and lit s''
    by_cases hs''leaf : isLeaf s'' = true
    -- Output forms a twig (`μ = 16`); `sib` strictly shrank so `2 ≤ sib.leafCount`
    · have hmu_Ef : muExt (mkAndLit isLeft lit (.core s'')) = 16 := by
        rw [hEf_core]
        simp only [muExt]
        cases isLeft
        · exact (mu_twig hs''leaf hlit).1
        · exact (mu_twig hlit hs''leaf).1
      have h1 : s''.leafCount ≤ (restrict1 a v sib).leafCount := by
        simpa only [hE, ExtFormula.leafCount] using (cleanExt_spec (restrict1 a v sib)).leafCount_le
      have h2 := restrict1_leafCount_lt_of_occurs a v sib hocc
      have h3 := (leafCount_eq_one_iff_isLeaf s'').mpr hs''leaf
      have hs2_of_core : 2 ≤ sib.leafCount := by omega
      have h16 := mu_ge_16_of_two_le hs2_of_core
      rw [hmu_Ef, hle1g, hmulit, hle1lit, isLe1_of_two_le hs2_of_core]
      exact ⟨fun _ => by omega, by omega⟩
    -- Output is non-twig (`2 ≤ s''.leafCount`), so `μ` splits additively as `7 + μ(s'')`
    · have hs''f : isLeaf s'' = false := by cases h : isLeaf s'' <;> simp_all
      have hs''2 : 2 ≤ s''.leafCount := (two_le_leafCount_iff_not_isLeaf s'').mpr hs''f
      have hmu_Ef : muExt (mkAndLit isLeft lit (.core s'')) = 7 + mu s'' := by
        rw [hEf_core]
        exact (muExt_core_add_lit isLeft hlit hs''2).1
      rw [hmu_Ef, hle1g, hmulit, hle1lit]
      refine ⟨fun hs2 => ?_, by omega⟩
      rw [isLe1_of_two_le hs2]
      omega

/-- Branch expression of `fixAndCore` when one child is a literal `lit` on `(a, v)`. -/
private def fixAndLitBranch (isLeft : Bool) (lit sib : NnfFormula n) (a : Fin n) (v : Bool) :
    ExtFormula n :=
  if occurs a sib then mkAndLit isLeft lit (extApply clCore (restrict1 a v sib))
  else .core (attachAnd isLeft lit sib)

private theorem fixAndCore_theta_lit (isLeft : Bool) (lit sib : NnfFormula n)
    (a : Fin n) (v : Bool) (hsl : leafSat? lit = some (a, v)) :
    8 * muExt (fixAndLitBranch isLeft lit sib a v) +
      16 * isLe1 (fixAndLitBranch isLeft lit sib a v) + 16 ≤
      8 * (mu lit + mu sib) + 16 * isLe1 (.core lit) + 16 * isLe1 (.core sib) := by
  have hlitleaf : isLeaf lit = true := isLeaf_of_leafVar? (leafVar?_of_leafSat? hsl)
  have hmulit : mu lit = 7 := mu_leaf hlitleaf
  have hle1lit : isLe1 (.core lit) = 1 := isLe1_of_leaf hlitleaf
  cases hocc : occurs a sib with
  | true =>
    simpa only [fixAndLitBranch, hocc, ↓reduceIte, extApply_clCore] using
      (mkAnd_lit_cleanRestrict_theta isLeft lit sib a v hlitleaf hocc).2
  | false =>
    have hEf : fixAndLitBranch isLeft lit sib a v = .core (attachAnd isLeft lit sib) := by
      simp [fixAndLitBranch, hocc]
    have hle1g : isLe1 (fixAndLitBranch isLeft lit sib a v) = 0 := by
      rw [hEf]
      cases isLeft
      · exact isLe1_core_and sib lit
      · exact isLe1_core_and lit sib
    by_cases hsleaf : isLeaf sib = true
    · have hmuEf : muExt (fixAndLitBranch isLeft lit sib a v) = 16 := by
        rw [hEf]
        cases isLeft
        · exact (mu_twig hsleaf hlitleaf).1
        · exact (mu_twig hlitleaf hsleaf).1
      rw [hmuEf, hle1g, hmulit, mu_leaf hsleaf, hle1lit, isLe1_of_leaf hsleaf]
    · have hsf : isLeaf sib = false := by cases hs : isLeaf sib <;> simp_all
      have hs2 : 2 ≤ sib.leafCount := (two_le_leafCount_iff_not_isLeaf sib).mpr hsf
      have hmuEf : muExt (fixAndLitBranch isLeft lit sib a v) = 7 + mu sib := by
        rw [hEf]
        exact (muExt_core_add_lit isLeft hlitleaf hs2).1
      rw [hmuEf, hle1g, hmulit, hle1lit, isLe1_of_two_le hs2]

private theorem fixAndCore_theta_base (l r : NnfFormula n) :
    8 * muExt (fixAndCore clCore l r) + 16 * isLe1 (fixAndCore clCore l r) +
      (if isLe1 (.core l) = 1 ∨ isLe1 (.core r) = 1 then 16 else 0) ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have hle1_some {F : NnfFormula n} {p} (h : leafSat? F = some p) : isLe1 (.core F) = 1 :=
    isLe1_of_leaf (isLeaf_of_leafVar? (leafVar?_of_leafSat? h))
  have htwo_none {F : NnfFormula n} (h : leafSat? F = none) :
      2 ≤ F.leafCount ∧ isLe1 (.core F) = 0 := by
    have h2 : 2 ≤ F.leafCount := (two_le_leafCount_iff_not_isLeaf F).mpr <| by
      rw [isLeaf_iff_leafVar?, leafVar?_eq_none_of_leafSat? h]
      rfl
    exact ⟨h2, isLe1_of_two_le h2⟩
  dsimp only [fixAndCore]
  cases hsl : leafSat? l with
  | some p =>
    simpa only [fixAndLitBranch, mkAndLit, attachAnd, ↓reduceIte, hle1_some hsl, true_or] using
      fixAndCore_theta_lit true l r p.1 p.2 hsl
  | none =>
    obtain ⟨hl2, hle1l⟩ := htwo_none hsl
    cases hsr : leafSat? r with
    | some p =>
      have h := fixAndCore_theta_lit false r l p.1 p.2 hsr
      simp only [fixAndLitBranch, mkAndLit, attachAnd, Bool.false_eq_true, ↓reduceIte,
        hle1_some hsr, or_true] at h ⊢
      omega
    | none =>
      obtain ⟨hr2, hle1r⟩ := htwo_none hsr
      have hadd := muExt_core_add_of_two_le hl2 hr2
      simp only [muExt, hadd.1, isLe1_core_and, hle1l, hle1r]
      rw [ite_eq_right (by omega)]

/-- Key single-gate `theta` bound for `fixAnd`:
`8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er`,
plus automatic `+16` surplus whenever either child has `L ≤ 1`. -/
theorem fixAnd_theta_base (El Er : ExtFormula n) :
    8 * muExt (fixAnd clCore El Er) + 16 * isLe1 (fixAnd clCore El Er) +
      (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er := by
  cases El with
  -- Left child is a constant
  | const ca =>
    cases ca with
    | false =>
      have hEf : fixAnd clCore (.const false) Er = .const false := rfl
      rw [hEf]
      simp only [isLe1_const, true_or, ite_true]
      cases Er with
      | const _ => simp [muExt, isLe1_const]
      | core F =>
        have := seven_le_mu F
        simp only [muExt]
        omega
    | true =>
      have hEf : fixAnd clCore (.const true) Er = Er := by simp [fixAnd, mkAnd]
      rw [hEf]
      simp only [isLe1_const, true_or, ite_true]
      omega
  -- Left child is a core formula
  | core l =>
    cases Er with
    | const cb =>
      cases cb with
      | false =>
        have hEf : fixAnd clCore (.core l) (.const false) = .const false := by simp [fixAnd, mkAnd]
        rw [hEf]
        by_cases hl : isLeaf l = true
        · simp [muExt, isLe1_const, isLe1_of_leaf hl, mu_leaf hl]
        · have hlf : isLeaf l = false := by cases h : isLeaf l <;> simp_all
          have := mu_ge_16_of_two_le ((two_le_leafCount_iff_not_isLeaf l).mpr hlf)
          simp only [muExt, isLe1_const, or_true, ite_true]
          omega
      | true =>
        have hEf : fixAnd clCore (.core l) (.const true) = .core l := by simp [fixAnd, mkAnd]
        rw [hEf]
        simp [muExt, isLe1_const]
    | core r => exact fixAndCore_theta_base l r

theorem fixOr_theta_base (El Er : ExtFormula n) :
    8 * muExt (fixOr clCore El Er) + 16 * isLe1 (fixOr clCore El Er) +
      (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er := by
  have h := fixAnd_theta_base (extDual El) (extDual Er)
  rw [← extDual_involutive El, ← extDual_involutive Er, fixOr_clCore_extDual,
    muExt_extDual, isLe1_extDual]
  simpa only [muExt_extDual, isLe1_extDual] using h

private theorem theta_le_side_of_base (keepRight : Bool) {Ef El Er : ExtFormula n}
    (h : 8 * muExt Ef + 16 * isLe1 Ef +
        (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
        8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er) :
    8 * muExt Ef + 16 * isLe1 Ef ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 (if keepRight then Er else El) := by
  have h1 := isLe1_le_one El
  have h2 := isLe1_le_one Er
  rcases (by omega : isLe1 El = 0 ∨ isLe1 El = 1) with hEl | hEl <;>
    rcases (by omega : isLe1 Er = 0 ∨ isLe1 Er = 1) with hEr | hEr <;>
    cases keepRight <;> simp_all <;> omega

theorem fixAnd_theta_le_R (El Er : ExtFormula n) :
    8 * muExt (fixAnd clCore El Er) + 16 * isLe1 (fixAnd clCore El Er) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 Er :=
  theta_le_side_of_base true (fixAnd_theta_base El Er)

theorem fixAnd_theta_le_L (El Er : ExtFormula n) :
    8 * muExt (fixAnd clCore El Er) + 16 * isLe1 (fixAnd clCore El Er) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El :=
  theta_le_side_of_base false (fixAnd_theta_base El Er)

theorem fixOr_theta_le_R (El Er : ExtFormula n) :
    8 * muExt (fixOr clCore El Er) + 16 * isLe1 (fixOr clCore El Er) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 Er :=
  theta_le_side_of_base true (fixOr_theta_base El Er)

theorem fixOr_theta_le_L (El Er : ExtFormula n) :
    8 * muExt (fixOr clCore El Er) + 16 * isLe1 (fixOr clCore El Er) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El :=
  theta_le_side_of_base false (fixOr_theta_base El Er)

private theorem fixOr_theta_of_fixAnd {l r : NnfFormula n} {c : Nat}
    (h : 8 * muExt (fixAnd clCore (.core (nnfDual l)) (.core (nnfDual r))) +
        16 * isLe1 (fixAnd clCore (.core (nnfDual l)) (.core (nnfDual r))) + c ≤
        8 * (mu (nnfDual l) + mu (nnfDual r)) +
        16 * isLe1 (.core (nnfDual l)) + 16 * isLe1 (.core (nnfDual r))) :
    8 * muExt (fixOr clCore (.core l) (.core r)) +
      16 * isLe1 (fixOr clCore (.core l) (.core r)) + c ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  rw [← nnfDual_involutive l, ← nnfDual_involutive r]
  change 8 * muExt (fixOr clCore (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) +
      16 * isLe1 (fixOr clCore (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) + c ≤ _
  rw [fixOr_clCore_extDual, muExt_extDual, isLe1_extDual]
  simpa only [mu_nnfDual, isLe1_core_nnfDual] using h

theorem fixAnd_theta_litL_occurs (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : 2 ≤ r.leafCount) (hocc : occurs a r = true) :
    8 * muExt (fixAnd clCore (.core l) (.core r)) +
      16 * isLe1 (fixAnd clCore (.core l) (.core r)) + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have hlleaf : isLeaf l = true := isLeaf_of_leafVar? hl
  obtain ⟨v, hsl⟩ : ∃ v, leafSat? l = some (a, v) := by
    rcases leafVar?_some hl with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  dsimp only [fixAnd, fixAndCore]
  rw [hsl]
  dsimp only
  rw [ite_eq_left hocc, extApply_clCore]
  exact (mkAnd_lit_cleanRestrict_theta true l r a v hlleaf hocc).1 hr

theorem fixOr_theta_litL_occurs (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : 2 ≤ r.leafCount) (hocc : occurs a r = true) :
    8 * muExt (fixOr clCore (.core l) (.core r)) +
      16 * isLe1 (fixOr clCore (.core l) (.core r)) + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) :=
  fixOr_theta_of_fixAnd <| fixAnd_theta_litL_occurs (nnfDual l) (nnfDual r) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafCount_nnfDual]) (by rwa [occurs_nnfDual])

theorem fixAnd_theta_litR_occurs (l r : NnfFormula n) (a : Fin n)
    (hl : 2 ≤ l.leafCount) (hr : leafVar? r = some a) (hocc : occurs a l = true) :
    8 * muExt (fixAnd clCore (.core l) (.core r)) +
      16 * isLe1 (fixAnd clCore (.core l) (.core r)) + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have hlnone : leafSat? l = none := by
    have hlf : isLeaf l = false := (two_le_leafCount_iff_not_isLeaf l).mp hl
    cases l <;> simp [isLeaf] at hlf <;> rfl
  have hrleaf : isLeaf r = true := isLeaf_of_leafVar? hr
  obtain ⟨v, hsr⟩ : ∃ v, leafSat? r = some (a, v) := by
    rcases leafVar?_some hr with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  dsimp only [fixAnd, fixAndCore]
  rw [hlnone]
  dsimp only
  rw [hsr]
  dsimp only
  rw [ite_eq_left hocc, extApply_clCore]
  have h := (mkAnd_lit_cleanRestrict_theta false r l a v hrleaf hocc).1 hl
  simp only [mkAndLit, Bool.false_eq_true, ↓reduceIte] at h
  omega

theorem fixOr_theta_litR_occurs (l r : NnfFormula n) (a : Fin n)
    (hl : 2 ≤ l.leafCount) (hr : leafVar? r = some a) (hocc : occurs a l = true) :
    8 * muExt (fixOr clCore (.core l) (.core r)) +
      16 * isLe1 (fixOr clCore (.core l) (.core r)) + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) :=
  fixOr_theta_of_fixAnd <| fixAnd_theta_litR_occurs (nnfDual l) (nnfDual r) a
    (by rwa [leafCount_nnfDual]) (by rwa [leafVar?_nnfDual]) (by rwa [occurs_nnfDual])

theorem fixAnd_theta_same_litVar (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : leafVar? r = some a) :
    8 * muExt (fixAnd clCore (.core l) (.core r)) +
      16 * isLe1 (fixAnd clCore (.core l) (.core r)) + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have hlleaf : isLeaf l = true := isLeaf_of_leafVar? hl
  have hrleaf : isLeaf r = true := isLeaf_of_leafVar? hr
  have hmul : mu l = 7 := mu_leaf hlleaf
  have hmur : mu r = 7 := mu_leaf hrleaf
  have hle1l : isLe1 (.core l) = 1 := isLe1_of_leaf hlleaf
  have hle1r : isLe1 (.core r) = 1 := isLe1_of_leaf hrleaf
  rcases leafVar?_some hl with rfl | rfl <;> rcases leafVar?_some hr with rfl | rfl <;>
    simp [fixAnd, fixAndCore, leafSat?, occurs, extApply_clCore, restrict1_var_self,
      restrict1_nvar_self, cleanExt, mkAnd, muExt, isLe1_const, hmul, hmur, hle1l, hle1r]

theorem fixOr_theta_same_litVar (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : leafVar? r = some a) :
    8 * muExt (fixOr clCore (.core l) (.core r)) +
      16 * isLe1 (fixOr clCore (.core l) (.core r)) + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) :=
  fixOr_theta_of_fixAnd <| fixAnd_theta_same_litVar (nnfDual l) (nnfDual r) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafVar?_nnfDual])

/-! ### Literal-child attachment steps -/

/-- Shared conjunction literal-child attachment step for left (`isLeft = true`) and right
(`isLeft = false`) literal children. -/
private theorem one_leaf_step_and_aux (V : List (Fin n)) (hnd : V.Nodup)
    (isLeft : Bool) (lit sib : NnfFormula n) (a : Fin n)
    (hlit : leafVar? lit = some a) (hsib2 : 2 ≤ sib.leafCount)
    (hcs : IsClean sib) (hsib : occurs a sib = false) (haV : a ∈ V) (neg_s : Nat)
    (hOms : 8 * muSum1 V (.core sib) + 25 * mu sib + 16 * kLe1 V (.core sib) ≤
      16 * V.length * mu sib + neg_s) :
    8 * muSum1 V (.core (attachAnd isLeft lit sib)) +
      25 * mu (attachAnd isLeft lit sib) +
      16 * kLe1 V (.core (attachAnd isLeft lit sib)) + 8 * mu sib ≤
      16 * V.length * mu (attachAnd isLeft lit sib) + neg_s + 79 := by
  set F := attachAnd isLeft lit sib
  have hlitleaf : isLeaf lit = true := isLeaf_of_leafVar? hlit
  have hmulit : mu lit = 7 := mu_leaf hlitleaf
  have hmuF : mu F = 7 + mu sib := (muExt_core_add_lit isLeft hlitleaf hsib2).1
  have hle1s : isLe1 (.core sib) = 0 := isLe1_of_two_le hsib2
  have hsa : ∀ b : Bool, cleanRestrict1 a b (.core sib) = .core sib :=
    fun b => cleanRestrict1_of_not_occurs a b sib hcs hsib
  -- Restricting the literal's variable `a` kills `F` for one value and exposes `sib` for the other
  have hcollapse : ∃ b0 : Bool,
      cleanRestrict1 a b0 (.core F) = .const false ∧
      cleanRestrict1 a (!b0) (.core F) = .core sib := by
    obtain ⟨b0, hb0⟩ : ∃ b0 : Bool, (lit = .var a ∧ b0 = false) ∨ (lit = .nvar a ∧ b0 = true) :=
      (leafVar?_some hlit).elim (fun h => ⟨false, Or.inl ⟨h, rfl⟩⟩)
        (fun h => ⟨true, Or.inr ⟨h, rfl⟩⟩)
    refine ⟨b0, ?_, ?_⟩ <;> rcases hb0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases isLeft <;>
      (simp only [F, attachAnd, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
       rw [cleanRestrict1_and, hsa]
       simp [cleanRestrict1, restrictExt, restrict1_var_self, restrict1_nvar_self, cleanExt,
         fixAnd, mkAnd])
  -- Pointwise potential-plus-slack bound over `i ∈ V`, gaining `8 * mu sib + 96` at `i = a`
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
      16 * (isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F))) +
      (if i = a then 8 * mu sib + 96 else 0) ≤
      112 +
      8 * (muExt (cleanRestrict1 i false (.core sib)) + muExt (cleanRestrict1 i true (.core sib))) +
      16 * (isLe1 (cleanRestrict1 i false (.core sib)) +
        isLe1 (cleanRestrict1 i true (.core sib))) := by
    intro i _
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left rfl, hsa false, hsa true, hle1s]
      obtain ⟨b0, hb0, hb1⟩ := hcollapse
      cases b0 <;> simp only [Bool.not_false, Bool.not_true] at hb1 <;>
        rw [hb0, hb1, muExt, isLe1_const, hle1s] <;> simp only [muExt] <;> omega
    · rw [ite_eq_right hia, Nat.add_zero]
      have hne : occurs i lit = false := by
        rw [leafVar?_occurs hlit i]
        simp only [decide_eq_false_iff_not]
        exact fun h => hia h.symm
      have hl_eq : ∀ b, cleanRestrict1 i b (.core lit) = .core lit :=
        fun b => cleanRestrict1_of_not_occurs i b lit (isClean_of_leafVar? hlit) hne
      have hmul0 : muExt (.core lit) = 7 := hmulit
      cases isLeft
      · have h0 := fixAnd_theta_le_L (cleanRestrict1 i false (.core sib)) (.core lit)
        have h1 := fixAnd_theta_le_L (cleanRestrict1 i true (.core sib)) (.core lit)
        simp only [F, attachAnd, Bool.false_eq_true, ↓reduceIte, cleanRestrict1_and, hl_eq]
        rw [hmul0] at h0 h1
        omega
      · have h0 := fixAnd_theta_le_R (.core lit) (cleanRestrict1 i false (.core sib))
        have h1 := fixAnd_theta_le_R (.core lit) (cleanRestrict1 i true (.core sib))
        simp only [F, attachAnd, ↓reduceIte, cleanRestrict1_and, hl_eq]
        rw [hmul0] at h0 h1
        omega
  -- Sum over `V` and combine with the inductive hypothesis on `sib`
  have hsum := List.sum_le_sum hpt
  have hLHS : (V.map fun i =>
        8 * (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
        16 * (isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F))) +
        (if i = a then 8 * mu sib + 96 else 0)).sum =
      8 * muSum1 V (.core F) + 16 * kLe1 V (.core F) + (8 * mu sib + 96) := by
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
      List.sum_map_ite_eq_of_nodup hnd, ite_eq_left haV]
    rfl
  have hRHS : (V.map fun i =>
        112 +
        8 * (muExt (cleanRestrict1 i false (.core sib)) +
          muExt (cleanRestrict1 i true (.core sib))) +
        16 * (isLe1 (cleanRestrict1 i false (.core sib)) +
          isLe1 (cleanRestrict1 i true (.core sib)))).sum =
      V.length * 112 + 8 * muSum1 V (.core sib) + 16 * kLe1 V (.core sib) := by
    rw [List.sum_map_add, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
      List.sum_map_mul_left, List.sum_map_mul_left]
    rfl
  have hdist : 16 * V.length * (7 + mu sib) = V.length * 112 + 16 * V.length * mu sib := by
    rw [Nat.mul_add]
    have e : 16 * V.length * 7 = V.length * 112 := by ac_rfl
    omega
  rw [hLHS, hRHS] at hsum
  rw [hmuF, hdist]
  omega

private theorem one_leaf_step_aux (V : List (Fin n)) (hnd : V.Nodup) (isLeft : Bool)
    (lit sib : NnfFormula n) (a : Fin n) (hlit : leafVar? lit = some a) (hsib2 : 2 ≤ sib.leafCount)
    (hcs : IsClean sib) (hsib : occurs a sib = false) (haV : a ∈ V) (neg_s : Nat)
    (hOms : 8 * muSum1 V (.core sib) + 25 * mu sib + 16 * kLe1 V (.core sib) ≤
      16 * V.length * mu sib + neg_s) :
    (8 * muSum1 V (.core (attachAnd isLeft lit sib)) +
      25 * mu (attachAnd isLeft lit sib) +
      16 * kLe1 V (.core (attachAnd isLeft lit sib)) + 8 * mu sib ≤
      16 * V.length * mu (attachAnd isLeft lit sib) + neg_s + 79) ∧
    (8 * muSum1 V (.core (attachOr isLeft lit sib)) +
      25 * mu (attachOr isLeft lit sib) +
      16 * kLe1 V (.core (attachOr isLeft lit sib)) + 8 * mu sib ≤
      16 * V.length * mu (attachOr isLeft lit sib) + neg_s + 79) := by
  refine ⟨one_leaf_step_and_aux V hnd isLeft lit sib a hlit hsib2 hcs hsib haV neg_s hOms, ?_⟩
  have h := one_leaf_step_and_aux V hnd isLeft (nnfDual lit) (nnfDual sib) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafCount_nnfDual]) ((isClean_nnfDual sib).2 hcs)
    (by rwa [occurs_nnfDual]) haV neg_s
    (by simpa only [mu_nnfDual, muSum1_core_nnfDual, kLe1_core_nnfDual] using hOms)
  have hdual : nnfDual (attachOr isLeft lit sib) =
      attachAnd isLeft (nnfDual lit) (nnfDual sib) := by
    cases isLeft <;> rfl
  simpa only [← hdual, mu_nnfDual, muSum1_core_nnfDual, kLe1_core_nnfDual] using h

/-- **Left literal-child attachment step**: when `l` is a literal leaf on variable `a ∈ V` absent
from a clean sibling `r` with `2 ≤ r.leafCount`, attaching `l` shifts the one-step
potential-plus-slack budget by at most `79 - 8 * mu r` (stated without subtraction). -/
theorem one_leaf_step_L (V : List (Fin n)) (hnd : V.Nodup)
    (l r : NnfFormula n) (a : Fin n) (hl : leafVar? l = some a) (hr : 2 ≤ r.leafCount)
    (hcr : IsClean r) (hsib : occurs a r = false) (haV : a ∈ V) (neg_r : Nat)
    (hOmr : 8 * muSum1 V (.core r) + 25 * mu r + 16 * kLe1 V (.core r) ≤
      16 * V.length * mu r + neg_r) :
    (8 * muSum1 V (.core (.and l r)) + 25 * mu (.and l r) + 16 * kLe1 V (.core (.and l r)) +
      8 * mu r ≤
      16 * V.length * mu (.and l r) + neg_r + 79) ∧
    (8 * muSum1 V (.core (.or l r)) + 25 * mu (.or l r) + 16 * kLe1 V (.core (.or l r)) + 8 * mu r ≤
      16 * V.length * mu (.or l r) + neg_r + 79) :=
  one_leaf_step_aux V hnd true l r a hl hr hcr hsib haV neg_r hOmr

/-- **Right literal-child attachment step**: symmetric counterpart of `one_leaf_step_L` when `r` is
a literal leaf on variable `a ∈ V` absent from a clean sibling `l` with `2 ≤ l.leafCount`. -/
theorem one_leaf_step_R (V : List (Fin n)) (hnd : V.Nodup)
    (l r : NnfFormula n) (a : Fin n) (hl : 2 ≤ l.leafCount) (hr : leafVar? r = some a)
    (hcl : IsClean l) (hsib : occurs a l = false) (haV : a ∈ V) (neg_l : Nat)
    (hOml : 8 * muSum1 V (.core l) + 25 * mu l + 16 * kLe1 V (.core l) ≤
      16 * V.length * mu l + neg_l) :
    (8 * muSum1 V (.core (.and l r)) + 25 * mu (.and l r) + 16 * kLe1 V (.core (.and l r)) +
      8 * mu l ≤
      16 * V.length * mu (.and l r) + neg_l + 79) ∧
    (8 * muSum1 V (.core (.or l r)) + 25 * mu (.or l r) + 16 * kLe1 V (.core (.or l r)) + 8 * mu l ≤
      16 * V.length * mu (.or l r) + neg_l + 79) :=
  one_leaf_step_aux V hnd false r l a hr hl hcl hsib haV neg_l hOml

end Cslib.Circuits.Boolean.PatersonZwick
