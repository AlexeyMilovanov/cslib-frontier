/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Basis.Connectives
public import CslibFrontier.Logics.Propositional.Frege.Basis.Context
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite propositional connective bases and Spira–Reckhow balanced translation

This module formalizes the **Spira–Reckhow balanced formula translation** ([Spira][Spira1971];
[Cook and Reckhow][CookReckhow1979]) (`BasisFormula.bal0`, `BasisFormula.bal1`,
`BasisFormula.balancedTranslate`) on top of the connective-basis and 1-hole context layers
re-exported from `Frege.Basis.Connectives` and `Frege.Basis.Context`. This provides the formula-
balancing component used to translate arbitrary formulas between functionally complete finite
connective bases with logarithmic depth and explicit polynomial size blowup (avoiding the
exponential blowup of naive connective-by-connective translation on unbalanced trees).

## Scope

This module formalizes finite connective bases, functional completeness, and balanced cross-basis
formula translation (`bal0`, `bal1`, `balancedTranslate`); it does not formalize Frege proof
systems over arbitrary bases or proof-level Cook–Reckhow simulation.

## Main definitions

* `Cslib.Logic.PL.Frege.ConnectiveBasis`, `Cslib.Logic.PL.Frege.BasisFormula`,
  `Cslib.Logic.PL.Frege.stdBasis`, `Cslib.Logic.PL.Frege.nandBasis`,
  `Cslib.Logic.PL.Frege.nandBotBasis`, `Cslib.Logic.PL.Frege.BasisTranslation`: connective bases,
  completeness, and naive translation (in `Frege.Basis.Connectives`).
* `Cslib.Logic.PL.Frege.CtxFrame`, `Cslib.Logic.PL.Frege.plugCtx`, `Cslib.Logic.PL.Frege.ctxSize`:
  1-hole formula contexts and split primitives (in `Frege.Basis.Context`).
* `Cslib.Logic.PL.Frege.BasisFormula.bal0`, `Cslib.Logic.PL.Frege.BasisFormula.bal1`: Spira–Reckhow
  balanced translation into `Cslib.Logic.PL.Proposition` with logarithmic depth and polynomial size.
* `Cslib.Logic.PL.Frege.BasisFormula.balancedTranslate`: semantics-preserving polynomial-size,
  logarithmic-depth translation between any two functionally complete finite connective bases.

## Main results

* `Cslib.Logic.PL.Frege.stdBasis_isFunctionallyComplete`,
  `Cslib.Logic.PL.Frege.nandBasis_expresses_pos`,
  `Cslib.Logic.PL.Frege.nandBotBasis_isFunctionallyComplete`: functional completeness of the
  standard and Sheffer-stroke bases (in `Frege.Basis.Connectives`).
* `Cslib.Logic.PL.Frege.BasisFormula.eval_bal0`, `Cslib.Logic.PL.Frege.BasisFormula.eval_bal1`:
  semantic preservation of the Spira–Reckhow balanced translation.
* `Cslib.Logic.PL.Frege.BasisFormula.depth_bal0_le`,
  `Cslib.Logic.PL.Frege.BasisFormula.depth_bal1_le`: explicit logarithmic depth bounds.
* `Cslib.Logic.PL.Frege.BasisFormula.eval_balancedTranslate`,
  `Cslib.Logic.PL.Frege.BasisFormula.depth_balancedTranslate_le`,
  `Cslib.Logic.PL.Frege.BasisFormula.size_balancedTranslate_le`: semantics-preserving logarithmic
  depth and explicit polynomial size translation between arbitrary functionally complete bases.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
-/

public section

namespace Cslib.Logic.PL.Frege

/-! ### 1. Spira–Reckhow balanced translation `bal0` and `bal1` -/

private def boolConst {V : Type*} (b : Bool) : Proposition V :=
  if b then ⊤ else ⊥

private theorem eval_boolConst {V : Type*} (σ : V → Bool) (b : Bool) :
    (boolConst b : Proposition V).eval σ = b := by
  cases b <;> rfl

private theorem propDepth_boolConst_le {V : Type*} (b : Bool) :
    propDepth (boolConst b : Proposition V) ≤ 1 := by
  cases b <;> simp [boolConst, propDepth, Top.top, Proposition.verum]

private theorem two_mul_ctxSize_heavySplit_lt {B : ConnectiveBasis} {V : Type*}
    (φ : BasisFormula B V) :
    2 * ctxSize (heavySplit φ.size φ).1 + 1 < 2 * φ.size := by
  have hplug := plugCtx_heavySplit φ.size φ
  have hsz := size_plugCtx (heavySplit φ.size φ).1 (heavySplit φ.size φ).2
  rw [hplug] at hsz
  have hpos : 1 ≤ φ.size := φ.size_pos
  have hgt : φ.size < 2 * (heavySplit φ.size φ).2.size := heavySplit_size_gt (by omega)
  omega

private theorem ctxSize_take_midSplitIdx_lt {B : ConnectiveBasis} {V : Type*}
    (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V)) :
    let C := F₁ :: F₂ :: rest
    2 * ctxSize (C.take (midSplitIdx C)) + 1 < 2 * ctxSize C + 1 := by
  intro C
  have hP := (midSplitIdx_spec (C := C) (by simp [C])).2.1
  have hge2 : 2 ≤ ctxSize C := by
    have := length_le_ctxSize C
    simp only [C, List.length_cons] at this
    dsimp only [C]
    omega
  omega

/-- Combined tagged argument for the mutual Spira–Reckhow recursion (`bal0` on `.inl φ`, `bal1` on
`.inr (C, b)`), ordered by `2 * φ.size` vs `2 * ctxSize C + 1`. -/
private def balMeasure {B : ConnectiveBasis} {V : Type*} :
    BasisFormula B V ⊕ (List (CtxFrame B V) × Bool) → ℕ
  | .inl φ => 2 * φ.size
  | .inr (C, _) => 2 * ctxSize C + 1

private def balRec {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis) :
    BasisFormula B V ⊕ (List (CtxFrame B V) × Bool) → Proposition V
  | .inl (.atom v) => .atom v
  | .inl (.app c args) =>
    let φ : BasisFormula B V := .app c args
    let sp := heavySplit φ.size φ
    match hsp : sp.2 with
    | .atom v => .atom v
    | .app cu argsu =>
      let valU := applyStdConn T cu fun i => balRec T (.inl (argsu i))
      propMux valU (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  | .inr ([], b) => boolConst b
  | .inr ([F], b) =>
    applyStdConn T F.conn fun i =>
      if i = F.hole then boolConst b else balRec T (.inl (F.args i))
  | .inr (F₁ :: F₂ :: rest, b) =>
    let C := F₁ :: F₂ :: rest
    let p := midSplitIdx C
    let P := C.take p
    let Q := C.drop (p + 1)
    let F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
    let qVal := balRec T (.inr (Q, b))
    let fVal := applyStdConn T F.conn fun i =>
      if i = F.hole then qVal else balRec T (.inl (F.args i))
    propMux fVal (balRec T (.inr (P, true))) (balRec T (.inr (P, false)))
termination_by x => balMeasure x
decreasing_by
  · simp only [balMeasure]
    have hch := heavySplit_children_le φ.size φ
    dsimp only [sp] at hsp
    rw [hsp] at hch
    have hle := hch i
    have hpos : 1 ≤ φ.size := φ.size_pos
    dsimp only [φ] at hle hpos
    omega
  · exact two_mul_ctxSize_heavySplit_lt φ
  · exact two_mul_ctxSize_heavySplit_lt φ
  · simp only [balMeasure, ctxSize_cons, ctxSize_nil, add_zero]
    have hlt := size_sibling_lt_frameSize F (by assumption)
    omega
  · simp only [balMeasure]
    have hQ := ctxSize_drop_midSplitIdx_lt (C := C) (by simp [C])
    dsimp only [C] at hQ
    omega
  · simp only [balMeasure]
    have hlt := size_sibling_lt_frameSize F (by assumption)
    have hF_le : frameSize F ≤ ctxSize C :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem C _))
    dsimp only [C, F, p] at hlt hF_le
    omega
  · exact ctxSize_take_midSplitIdx_lt F₁ F₂ rest
  · exact ctxSize_take_midSplitIdx_lt F₁ F₂ rest

/-- Spira–Reckhow balanced translation of a formula `φ : BasisFormula B V` into `Proposition V`. -/
def BasisFormula.bal0 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (φ : BasisFormula B V) : Proposition V :=
  balRec T (.inl φ)

/-- Spira–Reckhow balanced translation of a 1-hole context `C` (evaluated at Boolean hole value `b`)
into `Proposition V`. -/
def BasisFormula.bal1 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (C : List (CtxFrame B V)) (b : Bool) : Proposition V :=
  balRec T (.inr (C, b))

/-- Unfolding equation for `bal0 (.atom v)`. -/
@[simp] theorem BasisFormula.bal0_atom {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (v : V) : bal0 T (.atom v) = .atom v := by
  simp [bal0, balRec]

/-- Unfolding equation for `bal1 [] b`. -/
@[simp] theorem BasisFormula.bal1_nil {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (b : Bool) :
    bal1 T ([] : List (CtxFrame B V)) b = if b then ⊤ else ⊥ := by
  simp [bal1, balRec, boolConst]

/-- Unfolding equation for `bal1 [F] b`. -/
theorem BasisFormula.bal1_singleton {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F : CtxFrame B V) (b : Bool) :
    bal1 T [F] b = applyStdConn T F.conn fun i =>
      if i = F.hole then (if b then ⊤ else ⊥) else bal0 T (F.args i) := by
  simp [bal1, bal0, balRec, boolConst]

/-- Unfolding equation for `bal1` on a context of length at least `2`. -/
theorem BasisFormula.bal1_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V))
    (b : Bool) :
    let C := F₁ :: F₂ :: rest
    let p := midSplitIdx C
    let P := C.take p
    let Q := C.drop (p + 1)
    let F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
    bal1 T C b = propMux
      (applyStdConn T F.conn fun i => if i = F.hole then bal1 T Q b else bal0 T (F.args i))
      (bal1 T P true) (bal1 T P false) := by
  simp [bal1, bal0, balRec]

/-- Unfolding equation for `bal0 (.app c args)`. -/
theorem BasisFormula.bal0_app {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    let φ : BasisFormula B V := .app c args
    let sp := heavySplit φ.size φ
    bal0 T φ = match sp.2 with
      | .atom v => .atom v
      | .app cu argsu =>
        propMux (applyStdConn T cu fun i => bal0 T (argsu i))
          (bal1 T sp.1 true) (bal1 T sp.1 false) := by
  simp only [bal0, bal1]
  conv_lhs => rw [balRec]
  dsimp only
  cases (heavySplit (BasisFormula.app c args).size (.app c args)).2 <;> rfl

private theorem balRec_inl_app_eq {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn} {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu) :
    let sp := heavySplit (BasisFormula.app c args).size (.app c args)
    balRec T (.inl (.app c args)) =
      propMux (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
        (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false))) := by
  intro sp
  conv_lhs => rw [balRec]
  dsimp only [sp]
  rw [hsp]

private theorem eval_balRec_app {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu)
    (ihArgs : ∀ i, (balRec T (.inl (argsu i))).eval σ = (argsu i).eval σ)
    (ihT : (balRec T
        (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, true))).eval σ =
        evalCtx σ (heavySplit (BasisFormula.app c args).size (.app c args)).1 true)
    (ihF : (balRec T
        (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, false))).eval σ =
        evalCtx σ (heavySplit (BasisFormula.app c args).size (.app c args)).1 false) :
    (balRec T (.inl (.app c args))).eval σ = (BasisFormula.app c args).eval σ := by
  set φ : BasisFormula B V := .app c args
  set sp := heavySplit φ.size φ
  rw [balRec_inl_app_eq T hsp]
  simp only [eval_propMux, eval_applyStdConn]
  dsimp only [φ, sp] at hsp ihT ihF ⊢
  rw [ihT, ihF]
  have hplug := plugCtx_heavySplit φ.size φ
  dsimp only [φ] at hplug hsp ⊢
  conv_rhs => rw [← hplug, eval_plugCtx, hsp, BasisFormula.eval_app]
  have hval : (B.evalConn cu fun i => (balRec T (.inl (argsu i))).eval σ) =
      B.evalConn cu fun i => (argsu i).eval σ := by
    congr 1
    funext i
    exact ihArgs i
  rw [hval]
  cases B.evalConn cu fun i => (argsu i).eval σ <;> rfl

private theorem eval_balRec_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (F₁ F₂ : CtxFrame B V)
    (rest : List (CtxFrame B V)) (b : Bool)
    (ihQ : (balRec T
        (.inr ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1), b))).eval σ =
        evalCtx σ ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1)) b)
    (ihArgs : ∀ i, i ≠ ((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).hole →
        (balRec T (.inl (((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i))).eval σ =
          (((F₁ :: F₂ :: rest).get
            ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i).eval σ)
    (ihPT : (balRec T
        (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), true))).eval σ =
        evalCtx σ ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest))) true)
    (ihPF : (balRec T (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), false))).eval
        σ = evalCtx σ ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest))) false) :
    (balRec T (.inr (F₁ :: F₂ :: rest, b))).eval σ = evalCtx σ (F₁ :: F₂ :: rest) b := by
  set C := F₁ :: F₂ :: rest
  set p := midSplitIdx C
  set P := C.take p
  set Q := C.drop (p + 1)
  set F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
  conv_lhs => rw [balRec]
  simp only [eval_propMux, eval_applyStdConn]
  dsimp only [C, p, P, Q, F] at ihQ ihArgs ihPT ihPF ⊢
  rw [ihPT, ihPF]
  have hC_split : C = P ++ F :: Q := by
    have hlt : p < C.length := (midSplitIdx_spec (C := C) (by simp [C])).1
    have h1 : C.take p ++ C.drop p = C := List.take_append_drop p C
    have h2 : C.drop p = F :: C.drop (p + 1) := List.drop_eq_getElem_cons hlt
    exact (h2 ▸ h1).symm
  dsimp only [C, p, P, Q, F] at hC_split
  conv_rhs => rw [hC_split, evalCtx_append, evalCtx_cons]
  have harg : (B.evalConn F.conn fun i =>
      (if i = F.hole then balRec T (.inr (Q, b)) else balRec T (.inl (F.args i))).eval σ) =
      evalFrame σ F (evalCtx σ Q b) := by
    simp only [evalFrame]
    congr 1
    funext i
    split_ifs with h
    · subst h
      rw [Function.update_self]
      exact ihQ
    · rw [Function.update_of_ne h]
      exact ihArgs i h
  dsimp only [C, p, P, Q, F] at harg ⊢
  rw [harg]
  cases evalFrame σ (C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩) (evalCtx σ Q b) <;> rfl

/-- Semantic soundness of `bal0` and `bal1` simultaneously. -/
private theorem eval_balRec {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (σ : V → Bool) : ∀ x : BasisFormula B V ⊕ (List (CtxFrame B V) × Bool),
    match x with
    | .inl φ => (balRec T (.inl φ)).eval σ = φ.eval σ
    | .inr (C, b) => (balRec T (.inr (C, b))).eval σ = evalCtx σ C b := by
  intro x
  fun_induction balRec T x with
  | case1 v => simp [balRec]
  | case2 c args φ sp v hsp =>
    have hplug := plugCtx_heavySplit φ.size φ
    have hpos := φ.size_pos
    have hgt : φ.size < 2 * sp.2.size := heavySplit_size_gt (by omega)
    rw [hsp, BasisFormula.size_atom] at hgt
    have hsz := size_plugCtx sp.1 sp.2
    rw [hplug, hsp, BasisFormula.size_atom] at hsz
    have hnil : sp.1 = [] := List.eq_nil_of_length_eq_zero (by
      have := length_le_ctxSize sp.1
      omega)
    rw [hnil, plugCtx_nil, hsp] at hplug
    exact absurd hplug (by simp [φ])
  | case3 c args _ _ cu argsu hsp _ ihArgs ihT ihF =>
    exact eval_balRec_app T σ hsp ihArgs ihT ihF
  | case4 b => simp [balRec, eval_boolConst]
  | case5 F b ih =>
    change (balRec T (.inr ([F], b))).eval σ = evalCtx σ [F] b
    conv_lhs => rw [balRec]
    simp only [eval_applyStdConn, evalCtx_cons, evalCtx_nil, evalFrame]
    congr 1
    funext i
    split_ifs with h
    · subst h
      simp [eval_boolConst]
    · simp [h, show (balRec T (.inl (F.args i))).eval σ = (F.args i).eval σ from ih i h]
  | case6 F₁ F₂ rest b _ _ _ _ _ _ _ ihQ ihArgs ihPT ihPF =>
    exact eval_balRec_cons_cons T σ F₁ F₂ rest b ihQ ihArgs ihPT ihPF

/-- `bal0` preserves Boolean semantics. -/
theorem BasisFormula.eval_bal0 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (φ : BasisFormula B V) :
    (bal0 T φ).eval σ = φ.eval σ :=
  eval_balRec T σ (.inl φ)

/-- `bal1` preserves Boolean semantics. -/
theorem BasisFormula.eval_bal1 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (C : List (CtxFrame B V)) (b : Bool) :
    (bal1 T C b).eval σ = evalCtx σ C b :=
  eval_balRec T σ (.inr (C, b))

/-- Helper: halving shrinks `Nat.clog 2` by at least `1`. -/
private theorem clog_le_pred_of_two_mul_le {m n : ℕ} (hn : 2 ≤ n) (h : 2 * m ≤ n) :
    Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  by_cases hm : m ≤ 1
  · have hm0 : Nat.clog 2 m = 0 := by
      cases m with
      | zero => simp
      | succ m' =>
        have : m' = 0 := by omega
        subst this
        simp
    omega
  · have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    have h2m : 2 * m ≤ 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
    have hm_le : m ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
    have hclog : Nat.clog 2 m ≤ Nat.clog 2 n - 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).2 hm_le
    omega

private theorem propDepth_balRec_app_small {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu)
    (hφ1 : (BasisFormula.app c args).size ≤ 1) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inl (.app c args))) ≤
      3 * K * Nat.clog 2 (BasisFormula.app c args).size + K := by
  intro K
  set φ : BasisFormula B V := .app c args
  set sp := heavySplit φ.size φ
  rw [balRec_inl_app_eq T hsp]
  have hplug := plugCtx_heavySplit φ.size φ
  have hsz := size_plugCtx sp.1 sp.2
  rw [hplug] at hsz
  have hsp2 : 1 ≤ sp.2.size := sp.2.size_pos
  have hC0 : ctxSize sp.1 = 0 := by omega
  have harg_empty : ∀ i : Fin (B.arity cu), False := fun i => by
    have hlt := BasisFormula.size_arg_lt cu argsu i
    have hpos := (argsu i).size_pos
    rw [← hsp] at hlt
    omega
  have hvalU : propDepth (applyStdConn T cu fun i => balRec T (.inl (argsu i))) ≤
      stdTrMaxDepth T + 0 :=
    propDepth_applyStdConn_le T cu _ fun i => (harg_empty i).elim
  have hnil : sp.1 = [] := List.eq_nil_of_length_eq_zero (by
    have := length_le_ctxSize sp.1
    omega)
  have hTd : propDepth (balRec T (.inr (sp.1, true))) ≤ 1 := by
    rw [hnil, balRec]
    exact propDepth_boolConst_le true
  have hFd : propDepth (balRec T (.inr (sp.1, false))) ≤ 1 := by
    rw [hnil, balRec]
    exact propDepth_boolConst_le false
  have hmux := propDepth_propMux_le (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
    (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  dsimp only [K, φ, sp] at hvalU hTd hFd hmux ⊢
  omega

private theorem propDepth_balRec_app_ge_two {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu)
    (hφ2 : 2 ≤ (BasisFormula.app c args).size)
    (ihArgs : ∀ i, propDepth (balRec T (.inl (argsu i))) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (argsu i).size + (stdTrMaxDepth T + 5))
    (ihT : propDepth
        (balRec T (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, true))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize (heavySplit (BasisFormula.app c args).size (.app c args)).1) +
        2 * (stdTrMaxDepth T + 5))
    (ihF : propDepth
        (balRec T (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, false))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize (heavySplit (BasisFormula.app c args).size (.app c args)).1) +
        2 * (stdTrMaxDepth T + 5)) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inl (.app c args))) ≤
      3 * K * Nat.clog 2 (BasisFormula.app c args).size + K := by
  intro K
  set φ : BasisFormula B V := .app c args
  set sp := heavySplit φ.size φ
  rw [balRec_inl_app_eq T hsp]
  have hplug := plugCtx_heavySplit φ.size φ
  have hsz := size_plugCtx sp.1 sp.2
  rw [hplug] at hsz
  have hgt : φ.size < 2 * sp.2.size := heavySplit_size_gt (by omega)
  have hC_clog : Nat.clog 2 (ctxSize sp.1) + 1 ≤ Nat.clog 2 φ.size :=
    clog_le_pred_of_two_mul_le hφ2 (by omega)
  have hch := heavySplit_children_le φ.size φ
  rw [hsp] at hch
  have hArgs_d : ∀ i, propDepth (balRec T (.inl (argsu i))) ≤
      3 * K * (Nat.clog 2 φ.size - 1) + K := fun i => by
    have hclog := clog_le_pred_of_two_mul_le hφ2 (hch i)
    have h1 := ihArgs i
    have h3 : 3 * K * Nat.clog 2 (argsu i).size ≤ 3 * K * (Nat.clog 2 φ.size - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [K] at h3 ⊢
    omega
  have hvalU := propDepth_applyStdConn_le T cu _ hArgs_d
  have hC_mul : 3 * K * Nat.clog 2 (ctxSize sp.1) ≤ 3 * K * (Nat.clog 2 φ.size - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmux := propDepth_propMux_le (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
    (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  have hc1 : 1 ≤ Nat.clog 2 φ.size := by omega
  have hmul_sub : 3 * K * (Nat.clog 2 φ.size - 1) + 3 * K = 3 * K * Nat.clog 2 φ.size := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hc1]
  dsimp only [K, φ, sp] at hmul_sub ihT ihF hvalU hmux hC_mul ⊢
  omega

private theorem propDepth_balRec_singleton {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F : CtxFrame B V) (b : Bool)
    (ih : ∀ i, i ≠ F.hole → propDepth (balRec T (.inl (F.args i))) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (F.args i).size + (stdTrMaxDepth T + 5)) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inr ([F], b))) ≤ 3 * K * Nat.clog 2 (ctxSize [F]) + 2 * K := by
  intro K
  conv_lhs => rw [balRec]
  have hD : ∀ i : Fin (B.arity F.conn),
      propDepth (if i = F.hole then boolConst b else balRec T (.inl (F.args i))) ≤
        3 * K * Nat.clog 2 (ctxSize [F]) + K := fun i => by
    split_ifs with h
    · have := propDepth_boolConst_le (V := V) b
      dsimp only [K]
      omega
    · have hlt := size_sibling_lt_frameSize F h
      have hle_ctx : (F.args i).size ≤ ctxSize [F] := by
        simp only [ctxSize_cons, ctxSize_nil, add_zero]
        omega
      have hclog : Nat.clog 2 (F.args i).size ≤ Nat.clog 2 (ctxSize [F]) :=
        Nat.clog_mono_right 2 hle_ctx
      have h1 := ih i h
      have h2 : 3 * K * Nat.clog 2 (F.args i).size ≤ 3 * K * Nat.clog 2 (ctxSize [F]) :=
        Nat.mul_le_mul_left _ hclog
      dsimp only [K] at h2 ⊢
      omega
  have hres := propDepth_applyStdConn_le T F.conn _ hD
  dsimp only [K] at hres ⊢
  omega

private theorem propDepth_balRec_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V))
    (b : Bool)
    (ihQ : propDepth
        (balRec T (.inr ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1), b))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1))) +
        2 * (stdTrMaxDepth T + 5))
    (ihArgs : ∀ i, i ≠ ((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).hole →
      propDepth (balRec T (.inl (((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i))) ≤
        3 * (stdTrMaxDepth T + 5) * Nat.clog 2 ((((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i).size) +
          (stdTrMaxDepth T + 5))
    (ihPT : propDepth
        (balRec T (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), true))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)))) +
        2 * (stdTrMaxDepth T + 5))
    (ihPF : propDepth
        (balRec T (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), false))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)))) +
        2 * (stdTrMaxDepth T + 5)) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inr (F₁ :: F₂ :: rest, b))) ≤
      3 * K * Nat.clog 2 (ctxSize (F₁ :: F₂ :: rest)) + 2 * K := by
  intro K
  set C := F₁ :: F₂ :: rest
  set p := midSplitIdx C
  set P := C.take p
  set Q := C.drop (p + 1)
  set F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
  conv_lhs => rw [balRec]
  have hC2 : 2 ≤ ctxSize C := by
    have := length_le_ctxSize C
    simp only [C, List.length_cons] at this
    dsimp only [C]
    omega
  have hP_clog : Nat.clog 2 (ctxSize P) + 1 ≤ Nat.clog 2 (ctxSize C) :=
    clog_le_pred_of_two_mul_le hC2 (midSplitIdx_spec (C := C) (by simp [C])).2.1
  have hQ_clog : Nat.clog 2 (ctxSize Q) + 1 ≤ Nat.clog 2 (ctxSize C) :=
    clog_le_pred_of_two_mul_le hC2
      (Nat.le_of_lt (ctxSize_drop_midSplitIdx_lt (C := C) (by simp [C])))
  have hc1 : 1 ≤ Nat.clog 2 (ctxSize C) := by omega
  have hmul_sub : 3 * K * (Nat.clog 2 (ctxSize C) - 1) + 3 * K =
      3 * K * Nat.clog 2 (ctxSize C) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hc1]
  have hP_mul : 3 * K * Nat.clog 2 (ctxSize P) ≤ 3 * K * (Nat.clog 2 (ctxSize C) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hQ_mul : 3 * K * Nat.clog 2 (ctxSize Q) ≤ 3 * K * (Nat.clog 2 (ctxSize C) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hD : ∀ i : Fin (B.arity F.conn),
      propDepth (if i = F.hole then balRec T (.inr (Q, b)) else balRec T (.inl (F.args i))) ≤
        3 * K * Nat.clog 2 (ctxSize C) + K := fun i => by
    split_ifs with h
    · dsimp only [K, C, p, P, Q, F] at hmul_sub hQ_mul ihQ ⊢
      omega
    · have hlt := size_sibling_lt_frameSize F h
      have hF_le : frameSize F ≤ ctxSize C :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem C _))
      have hclog : Nat.clog 2 (F.args i).size ≤ Nat.clog 2 (ctxSize C) :=
        Nat.clog_mono_right 2 (by omega)
      have h1 := ihArgs i h
      have h2 : 3 * K * Nat.clog 2 (F.args i).size ≤ 3 * K * Nat.clog 2 (ctxSize C) :=
        Nat.mul_le_mul_left _ hclog
      dsimp only [K, C, p, P, Q, F] at h1 h2 ⊢
      omega
  have hfVal := propDepth_applyStdConn_le T F.conn _ hD
  refine (propDepth_propMux_le _ _ _).trans ?_
  dsimp only [K, C, p, P, Q, F] at hmul_sub ihPT ihPF hfVal hP_mul ⊢
  omega

/-- Simultaneous logarithmic depth bound for `bal0` and `bal1`. -/
private theorem propDepth_balRec_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) :
    let K := stdTrMaxDepth T + 5
    ∀ x : BasisFormula B V ⊕ (List (CtxFrame B V) × Bool),
    match x with
    | .inl φ => propDepth (balRec T (.inl φ)) ≤ 3 * K * Nat.clog 2 φ.size + K
    | .inr (C, b) =>
        propDepth (balRec T (.inr (C, b))) ≤ 3 * K * Nat.clog 2 (ctxSize C) + 2 * K := by
  intro K x
  fun_induction balRec T x with
  | case1 v =>
    change propDepth (balRec T (.inl (.atom v))) ≤ _
    simp [balRec, propDepth]
  | case2 c args φ sp v hsp =>
    change propDepth (balRec T (.inl φ)) ≤ _
    rw [show balRec T (.inl φ) = .atom v by
      conv_lhs => rw [balRec]
      dsimp only [φ, sp] at hsp ⊢
      rw [hsp]]
    simp [propDepth]
  | case3 c args φ _ cu argsu hsp _ ihArgs ihT ihF =>
    by_cases hφ1 : (BasisFormula.app c args).size ≤ 1
    · exact propDepth_balRec_app_small T hsp hφ1
    · exact propDepth_balRec_app_ge_two T hsp (by omega) ihArgs ihT ihF
  | case4 b =>
    change propDepth (balRec T (.inr ([], b))) ≤ _
    rw [balRec]
    have := propDepth_boolConst_le (V := V) b
    dsimp only [K]
    omega
  | case5 F b ih =>
    exact propDepth_balRec_singleton T F b ih
  | case6 F₁ F₂ rest b _ _ _ _ _ _ _ ihQ ihArgs ihPT ihPF =>
    exact propDepth_balRec_cons_cons T F₁ F₂ rest b ihQ ihArgs ihPT ihPF

/-- Logarithmic depth bound for `bal0`:
`propDepth (bal0 T φ) ≤ 3 * (stdTrMaxDepth T + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T + 5)`. -/
theorem BasisFormula.depth_bal0_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (φ : BasisFormula B V) :
    propDepth (bal0 T φ) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T + 5) := by
  simpa [bal0] using propDepth_balRec_le T (.inl φ)

/-- Logarithmic depth bound for `bal1`:
`propDepth (bal1 T C b) ≤ 3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize C) +`
`2 * (stdTrMaxDepth T + 5)`. -/
theorem BasisFormula.depth_bal1_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (C : List (CtxFrame B V)) (b : Bool) :
    propDepth (bal1 T C b) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize C) + 2 * (stdTrMaxDepth T + 5) := by
  simpa [bal1] using propDepth_balRec_le T (.inr (C, b))

/-! ### 2. Cross-basis balanced translation (polynomial size and logarithmic depth) -/

/-- Semantics-preserving, logarithmic-depth, polynomial-size translation from `BasisFormula B₁ V`
to `BasisFormula B₂ V` via `T₁ : B₁ → stdBasis` and `T₂ : stdBasis → B₂`. -/
@[expose] def BasisFormula.balancedTranslate {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) : BasisFormula B₂ V :=
  translateProp T₂ (bal0 T₁ φ)

/-- `balancedTranslate` preserves Boolean semantics. -/
theorem BasisFormula.eval_balancedTranslate {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (σ : V → Bool) (φ : BasisFormula B₁ V) :
    (balancedTranslate T₁ T₂ φ).eval σ = φ.eval σ := by
  rw [balancedTranslate, eval_translateProp, eval_bal0]

/-- Logarithmic depth bound for `balancedTranslate`. -/
theorem BasisFormula.depth_balancedTranslate_le {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) :
    (balancedTranslate T₁ T₂ φ).depth ≤
      T₂.maxDepth * (3 * (stdTrMaxDepth T₁ + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T₁ + 6)) := by
  have h1 := depth_translateProp_le T₂ (bal0 T₁ φ)
  have h2 := depth_bal0_le T₁ φ
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

/-- Explicit polynomial bound for powers with affine `Nat.clog 2` exponents:
`c ^ (a * Nat.clog 2 n + b) ≤ c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c)`. -/
private theorem pow_linear_clog_le_poly {c a b n : ℕ} :
    c ^ (a * Nat.clog 2 n + b) ≤ c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
  have hc2 : c ≤ 2 ^ Nat.clog 2 c := Nat.le_pow_clog (by omega) c
  have h1 : c ^ (a * Nat.clog 2 n) ≤ ((2 ^ Nat.clog 2 c) ^ Nat.clog 2 n) ^ a := by
    rw [mul_comm a, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc2 _) a
  have h2 : (2 ^ Nat.clog 2 c) ^ Nat.clog 2 n = (2 ^ Nat.clog 2 n) ^ Nat.clog 2 c := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h3 : (2 ^ Nat.clog 2 n) ^ Nat.clog 2 c ≤ (2 * (n + 1)) ^ Nat.clog 2 c :=
    Nat.pow_le_pow_left (Nat.two_pow_clog_two_le n) _
  have h4 : (2 * (n + 1)) ^ Nat.clog 2 c ≤ (2 * (c + 1)) * (n + 1) ^ Nat.clog 2 c := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.two_pow_clog_two_le c)
  have h5 : c ^ (a * Nat.clog 2 n) ≤ (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
    calc c ^ (a * Nat.clog 2 n)
        ≤ ((2 ^ Nat.clog 2 n) ^ Nat.clog 2 c) ^ a := by rwa [← h2]
      _ ≤ ((2 * (c + 1)) * (n + 1) ^ Nat.clog 2 c) ^ a := Nat.pow_le_pow_left (h3.trans h4) a
      _ = (2 * (c + 1)) ^ a * ((n + 1) ^ Nat.clog 2 c) ^ a := Nat.mul_pow _ _ a
      _ = (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
          rw [← pow_mul, mul_comm (Nat.clog 2 c) a]
  calc c ^ (a * Nat.clog 2 n + b)
      = c ^ b * c ^ (a * Nat.clog 2 n) := by rw [pow_add, mul_comm]
    _ ≤ c ^ b * ((2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c)) := Nat.mul_le_mul_left _ h5
    _ = c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := (mul_assoc _ _ _).symm

/-- Polynomial size bound for `balancedTranslate`: `(balancedTranslate T₁ T₂ φ).size` is bounded by
an explicit polynomial `C * (φ.size + 1) ^ e` whose constants depend only on `T₁` and `T₂`. -/
theorem BasisFormula.size_balancedTranslate_le {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) :
    let K := stdTrMaxDepth T₁ + 5
    let S := T₂.maxSize
    (balancedTranslate T₁ T₂ φ).size ≤
      S ^ (K + 2) * (2 * (S + 1)) ^ (3 * K) * (φ.size + 1) ^ (3 * K * Nat.clog 2 S) := by
  intro K S
  have h1S : 1 ≤ S := le_trans (by decide) (le_max_left 2 _)
  have h1 : (balancedTranslate T₁ T₂ φ).size ≤ S ^ (propDepth (bal0 T₁ φ) + 2) :=
    size_translateProp_le T₂ (bal0 T₁ φ)
  have h2 : propDepth (bal0 T₁ φ) + 2 ≤ 3 * K * Nat.clog 2 φ.size + (K + 2) := by
    have := depth_bal0_le T₁ φ
    dsimp only [K]
    omega
  exact (h1.trans (Nat.pow_le_pow_right h1S h2)).trans pow_linear_clog_le_poly

end Cslib.Logic.PL.Frege
