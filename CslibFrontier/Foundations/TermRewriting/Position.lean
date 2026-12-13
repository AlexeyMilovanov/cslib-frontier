/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Syntax.Context
public import Mathlib.ModelTheory.Syntax
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positions, Contexts, and Substitutions for First-Order Terms

This module provides reusable position, single-hole context, and substitution infrastructure on
Mathlib's `FirstOrder.Language.Term` for term rewriting and unification [Jantzen1997, Baader1998].

## Main definitions

* `Cslib.TermRewriting.Position`: Dewey-style path (`List ℕ`) addressing a subterm from the root.
* `Cslib.TermRewriting.DisjointPos`: parallel (prefix-incomparable) positions.
* `Cslib.TermRewriting.atPos?`, `Cslib.TermRewriting.replaceAt?`: total `Option`-valued subterm
  extraction and replacement at a position.
* `Cslib.TermRewriting.IsNonVarPos`, `Cslib.TermRewriting.nonVarPositions`: non-variable positions
  of a term and their computable enumeration.
* `Cslib.TermRewriting.Context`: single-hole first-order term contexts, instantiating
  `Cslib.HasContext (L.Term α)`.
* `Cslib.TermRewriting.substComp`: composition of first-order term substitutions.
* `Cslib.TermRewriting.root`, `Cslib.TermRewriting.children`: the symbol at a term's root and
  its ordered list of immediate arguments.
* `Cslib.TermRewriting.termSize`, `Cslib.TermRewriting.termVars`: term node count and variable set.

## Main results

* `Cslib.TermRewriting.prefix_or_prefix_or_disjointPos`: position trichotomy.
* `Cslib.TermRewriting.eq_of_root_eq_of_children_eq`: the root and ordered children determine
  a term.
* `Cslib.TermRewriting.getElem?_children`: looking up child `i` is extraction at position `[i]`.
* `Cslib.TermRewriting.atPos?_replaceAt?_of_disjointPos`,
  `Cslib.TermRewriting.replaceAt?_comm_of_disjointPos`: independence and commutation of
  replacements at disjoint positions.
* `Cslib.TermRewriting.exists_var_prefix_of_atPos?_subst_not_isNonVarPos`: any position of
  `t.subst σ` that is not a non-variable position of `t` enters a variable occurrence of `t`.
* `Cslib.TermRewriting.termSize_lt_termSize_subst_of_mem_termVars_of_not_isVar`: strict size growth
  under substitution for non-variable terms containing a variable (the occurs-check obstruction).
* `Cslib.TermRewriting.exists_context_of_atPos?`: correspondence between positions and single-hole
  contexts.

## References

* [F. Baader, T. Nipkow, *Term Rewriting and All That*][Baader1998]
* [M. Jantzen, *Basics of Term Rewriting*][Jantzen1997]
-/

public section

namespace Cslib.TermRewriting

open FirstOrder FirstOrder.Language

universe u v w w' w''

variable {L : FirstOrder.Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type w''}

/-! ### Positions -/

/-- A position in a term is a path of child indices starting from the root `[]`. -/
abbrev Position : Type := List ℕ

/-- Two positions are disjoint (parallel) when neither is a prefix of the other. -/
@[expose] def DisjointPos (p q : Position) : Prop :=
  ¬ p <+: q ∧ ¬ q <+: p

theorem DisjointPos.symm {p q : Position} (h : DisjointPos p q) : DisjointPos q p :=
  ⟨h.2, h.1⟩

theorem not_disjointPos_nil_left (q : Position) : ¬ DisjointPos [] q :=
  fun h => h.1 (List.nil_prefix)

theorem not_disjointPos_nil_right (p : Position) : ¬ DisjointPos p [] :=
  fun h => h.2 (List.nil_prefix)

theorem disjointPos_cons_same_iff (i : ℕ) (p q : Position) :
    DisjointPos (i :: p) (i :: q) ↔ DisjointPos p q := by
  simp [DisjointPos]

theorem disjointPos_cons_of_ne {i j : ℕ} (hij : i ≠ j) (p q : Position) :
    DisjointPos (i :: p) (j :: q) :=
  ⟨fun ⟨_, h⟩ => hij (List.cons.inj h).1, fun ⟨_, h⟩ => hij.symm (List.cons.inj h).1⟩

/-- Position trichotomy: any two positions are comparable by prefix or disjoint. -/
theorem prefix_or_prefix_or_disjointPos (p q : Position) :
    p <+: q ∨ q <+: p ∨ DisjointPos p q := by
  by_cases hpq : p <+: q
  · exact Or.inl hpq
  · by_cases hqp : q <+: p
    · exact Or.inr (Or.inl hqp)
    · exact Or.inr (Or.inr ⟨hpq, hqp⟩)

/-! ### Term Predicates, Size, and Variables -/

/-- Whether a term is a variable. -/
@[expose] def isVar : L.Term α → Bool
  | .var _ => true
  | .func _ _ => false

@[simp] theorem isVar_var (x : α) : isVar (L := L) (.var x) = true := rfl

@[simp] theorem isVar_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    isVar (.func f ts) = false := rfl

/-- The root symbol, distinguishing a variable from a nullary function. -/
@[expose] def root : L.Term α → α ⊕ (Σ n, L.Functions n)
  | .var x => .inl x
  | .func f _ => .inr ⟨_, f⟩

@[simp] theorem root_var (x : α) : root (L := L) (.var x) = .inl x := rfl

@[simp] theorem root_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    root (.func f ts) = .inr ⟨n, f⟩ := rfl

/-- The arguments of an application in order. Variables have no arguments. -/
@[expose] def children : L.Term α → List (L.Term α)
  | .var _ => []
  | .func _ ts => List.ofFn ts

@[simp] theorem children_var (x : α) : children (L := L) (.var x) = [] := rfl

@[simp] theorem children_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    children (.func f ts) = List.ofFn ts := rfl

/-- The root and ordered list of children determine the term. -/
theorem eq_of_root_eq_of_children_eq {t u : L.Term α} (hr : root t = root u)
    (hc : children t = children u) : t = u := by
  cases t <;> cases u <;> simp only [root_var, root_func, Sum.inl.injEq, Sum.inr.injEq,
    Sigma.mk.inj_iff, reduceCtorEq] at hr
  · rw [hr]
  · obtain ⟨rfl, rfl⟩ := hr
    congr 1
    exact List.ofFn_injective hc

/-- Total number of nodes (variables and function symbols) in a term. -/
@[expose] def termSize : L.Term α → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)

@[simp] theorem termSize_var (x : α) : termSize (L := L) (.var x) = 1 := rfl

@[simp] theorem termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    termSize (.func f ts) = 1 + ∑ i, termSize (ts i) := rfl

private theorem termSize_lt_termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (i : Fin n) : termSize (ts i) < termSize (.func f ts) := by
  rw [termSize_func, Nat.add_comm]
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => termSize (ts j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Each child is strictly smaller than its parent. -/
theorem termSize_lt_of_mem_children {t u : L.Term α} (h : u ∈ children t) :
    termSize u < termSize t := by
  cases t with
  | var => simp at h
  | func f ts =>
    simp only [children_func, List.mem_ofFn] at h
    obtain ⟨i, rfl⟩ := h
    exact termSize_lt_termSize_func f ts i

/-- Every term has positive size. -/
theorem termSize_pos (t : L.Term α) : 1 ≤ termSize t := by
  cases t <;> simp

/-- The set of variables occurring in a term (requiring no `DecidableEq`). -/
@[expose] def termVars : L.Term α → Set α
  | .var x => {x}
  | .func _ ts => ⋃ i, termVars (ts i)

@[simp] theorem termVars_var (x : α) : termVars (L := L) (.var x) = {x} := rfl

@[simp] theorem termVars_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    termVars (.func f ts) = ⋃ i, termVars (ts i) := rfl

/-- `termVars` agrees with Mathlib's `Term.varFinset` whenever variables have decidable equality. -/
theorem mem_termVars_iff_mem_varFinset [DecidableEq α] (t : L.Term α) (x : α) :
    x ∈ termVars t ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp
  | func _ _ ih => simp [ih]

/-- `termVars` commutes with `Term.relabel`. -/
theorem termVars_relabel (f : α → β) (t : L.Term α) :
    termVars (t.relabel f) = f '' termVars t := by
  induction t with
  | var y => simp
  | func _ _ ih =>
    ext z
    simp only [Term.relabel, termVars_func, Set.mem_iUnion, ih, Set.mem_image]
    exact ⟨fun ⟨i, a, ha, hz⟩ => ⟨a, ⟨i, ha⟩, hz⟩, fun ⟨a, ⟨i, ha⟩, hz⟩ => ⟨i, a, ha, hz⟩⟩

/-! ### Substitution Algebra -/

/-- Composition of term substitutions: applying `substComp τ σ` applies `σ` then `τ`. -/
@[expose] def substComp (τ : β → L.Term γ) (σ : α → L.Term β) : α → L.Term γ :=
  fun x => (σ x).subst τ

@[simp] theorem substComp_apply (τ : β → L.Term γ) (σ : α → L.Term β) (x : α) :
    substComp τ σ x = (σ x).subst τ := rfl

/-- Substituting each variable by itself leaves every term unchanged. -/
@[simp] theorem subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Successive substitutions compose via `substComp`. -/
theorem subst_subst (t : L.Term α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (substComp τ σ) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Relabelling followed by substitution composes the relabelling into the substitution. -/
theorem subst_relabel (t : L.Term α) (f : α → β) (σ : β → L.Term γ) :
    (t.relabel f).subst σ = t.subst (σ ∘ f) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Substitution followed by relabelling relabels each substituted term. -/
theorem relabel_subst (t : L.Term α) (σ : α → L.Term β) (f : β → γ) :
    (t.subst σ).relabel f = t.subst (fun x => (σ x).relabel f) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Relabelling is a special case of substitution. -/
theorem relabel_eq_subst (f : α → β) (t : L.Term α) :
    t.relabel f = t.subst (fun x => .var (f x)) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Substitutions agreeing on all variables occurring in `t` produce equal results on `t`. -/
theorem subst_eq_of_eq_on_termVars {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : ∀ x ∈ termVars t, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var x => exact h x rfl
  | func _ ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i fun x hx => h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

/-- Relabellings agreeing on all variables occurring in `t` produce equal results on `t`. -/
theorem relabel_eq_of_eq_on_termVars {t : L.Term α} {f g : α → β}
    (h : ∀ x ∈ termVars t, f x = g x) : t.relabel f = t.relabel g := by
  rw [relabel_eq_subst, relabel_eq_subst]
  exact subst_eq_of_eq_on_termVars fun x hx => congrArg Term.var (h x hx)

/-- Equal substituted instances of the same pattern must agree on all variables of the pattern. -/
theorem eq_on_termVars_of_subst_eq {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : t.subst σ₁ = t.subst σ₂) : ∀ x ∈ termVars t, σ₁ x = σ₂ x := by
  induction t with
  | var x =>
    intro y hy
    cases hy
    exact h
  | func _ ts ih =>
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at h
    exact ih i (congrFun h i) x hi

/-- Variables occurring in a substituted term are those occurring in the images of its variables. -/
theorem termVars_subst (t : L.Term α) (σ : α → L.Term β) :
    termVars (t.subst σ) = ⋃ x ∈ termVars t, termVars (σ x) := by
  induction t with
  | var x => simp
  | func _ ts ih =>
    ext y
    simp only [Term.subst, termVars_func, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, x, hx, hy⟩ => ⟨x, ⟨i, hx⟩, hy⟩, fun ⟨x, ⟨i, hx⟩, hy⟩ => ⟨i, x, hx, hy⟩⟩

/-- Every substituted variable contributes at least its own size to the substituted term. -/
theorem termSize_le_termSize_subst_of_mem_termVars {t : L.Term α} {σ : α → L.Term β} {x : α}
    (hx : x ∈ termVars t) : termSize (σ x) ≤ termSize (t.subst σ) := by
  induction t with
  | var y =>
    cases hx
    exact le_rfl
  | func f ts ih =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (ih i hi).trans (termSize_lt_termSize_func f (fun j => (ts j).subst σ) i).le

/-- Substituting into a non-variable term containing `x` strictly increases the size of `σ x`. -/
theorem termSize_lt_termSize_subst_of_mem_termVars_of_not_isVar {t : L.Term α} {σ : α → L.Term β}
    {x : α} (hx : x ∈ termVars t) (hnv : isVar t = false) :
    termSize (σ x) < termSize (t.subst σ) := by
  cases t with
  | var _ => simp at hnv
  | func f ts =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact lt_of_le_of_lt (termSize_le_termSize_subst_of_mem_termVars hi)
      (termSize_lt_termSize_func f (fun j => (ts j).subst σ) i)

/-! ### Subterm Extraction and Replacement -/

/-- Extract the subterm of `t` at position `p`, returning `none` if `p` is out of bounds. -/
@[expose] def atPos? (t : L.Term α) (p : Position) : Option (L.Term α) :=
  match p with
  | [] => some t
  | i :: p =>
    match t with
    | .var _ => none
    | @Term.func _ _ n _ ts => if h : i < n then atPos? (ts ⟨i, h⟩) p else none
termination_by structural p

@[simp] theorem atPos?_nil (t : L.Term α) : atPos? t [] = some t := rfl

@[simp] theorem atPos?_var_cons (x : α) (i : ℕ) (p : Position) :
    atPos? (L := L) (.var x) (i :: p) = none := rfl

theorem atPos?_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (i : ℕ) (p : Position) :
    atPos? (.func f ts) (i :: p) = if h : i < n then atPos? (ts ⟨i, h⟩) p else none := rfl

/-- Child indices agree with one-step positions, including out-of-bounds indices. -/
theorem getElem?_children (t : L.Term α) (i : ℕ) :
    (children t)[i]? = atPos? t [i] := by
  cases t with
  | var => simp
  | @func n f ts =>
    by_cases hi : i < n <;> simp [atPos?_func_cons, hi]

/-- The children of a term are precisely its subterms at one-step positions. -/
theorem mem_children_iff_atPos? {t u : L.Term α} :
    u ∈ children t ↔ ∃ i, atPos? t [i] = some u := by
  simp only [List.mem_iff_getElem?, getElem?_children]

/-- Replace the subterm of `t` at position `p` with `u`, returning `none` if out of bounds. -/
@[expose] def replaceAt? (t : L.Term α) (p : Position) (u : L.Term α) : Option (L.Term α) :=
  match p with
  | [] => some u
  | i :: p =>
    match t with
    | .var _ => none
    | @Term.func _ _ n f ts =>
      if h : i < n then
        (replaceAt? (ts ⟨i, h⟩) p u).map fun t' => .func f (Function.update ts ⟨i, h⟩ t')
      else
        none
termination_by structural p

@[simp] theorem replaceAt?_nil (t u : L.Term α) : replaceAt? t [] u = some u := rfl

@[simp] theorem replaceAt?_var_cons (x : α) (i : ℕ) (p : Position) (u : L.Term α) :
    replaceAt? (L := L) (.var x) (i :: p) u = none := rfl

theorem replaceAt?_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (i : ℕ) (p : Position) (u : L.Term α) :
    replaceAt? (.func f ts) (i :: p) u =
      if h : i < n then
        (replaceAt? (ts ⟨i, h⟩) p u).map fun t' => .func f (Function.update ts ⟨i, h⟩ t')
      else
        none := rfl

/-- Every variable in `termVars t` occurs at some position of `t`. -/
theorem exists_atPos?_of_mem_termVars {t : L.Term α} {x : α} (hx : x ∈ termVars t) :
    ∃ p, atPos? t p = some (.var x) := by
  induction t with
  | var y =>
    cases hx
    exact ⟨[], rfl⟩
  | func f ts ih =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨p, hp⟩ := ih i hi
    exact ⟨i.val :: p, by simp [atPos?_func_cons, i.isLt, hp]⟩

/-- Concatenating positions composes subterm extraction. -/
theorem atPos?_append (t : L.Term α) (p q : Position) :
    atPos? t (p ++ q) = (atPos? t p).bind (atPos? · q) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | var _ => rfl
    | func f ts =>
      simp only [List.cons_append, atPos?_func_cons]
      split_ifs with h
      · exact ih (ts ⟨i, h⟩)
      · rfl

/-- Replacement succeeds at `p` iff `p` is a valid position of `t`. -/
theorem exists_replaceAt?_iff (t u : L.Term α) (p : Position) :
    (∃ t', replaceAt? t p u = some t') ↔ ∃ s, atPos? t p = some s := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var _ => simp
    | func f ts =>
      simp only [replaceAt?_func_cons, atPos?_func_cons]
      split_ifs with h
      · constructor
        · rintro ⟨t', ht'⟩
          obtain ⟨s', hs', _⟩ := Option.map_eq_some_iff.mp ht'
          exact (ih (ts ⟨i, h⟩)).mp ⟨s', hs'⟩
        · intro hs
          obtain ⟨s', hs'⟩ := (ih (ts ⟨i, h⟩)).mpr hs
          exact ⟨_, Option.map_eq_some_iff.mpr ⟨s', hs', rfl⟩⟩
      · simp

/-- Extracting at the replaced position recovers the inserted subterm. -/
theorem atPos?_replaceAt?_self {t u t' : L.Term α} {p : Position}
    (h : replaceAt? t p u = some t') : atPos? t' p = some u := by
  induction p generalizing t t' with
  | nil =>
    cases h
    rfl
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [replaceAt?_func_cons] at h
      split_ifs at h with hi
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [atPos?_func_cons, hi, ↓reduceDIte, Function.update_self]
      exact ih hs'

/-- Replacing a subterm by itself leaves the term unchanged. -/
theorem replaceAt?_self {t s : L.Term α} {p : Position} (h : atPos? t p = some s) :
    replaceAt? t p s = some t := by
  induction p generalizing t with
  | nil =>
    cases h
    rfl
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [atPos?_func_cons] at h
      split_ifs at h with hi
      simp only [replaceAt?_func_cons, hi, ↓reduceDIte, ih h, Option.map_some,
        Function.update_eq_self]

/-- Nested replacement at `p ++ q` equals replacing the subterm at `p` by its `q`-replacement. -/
theorem replaceAt?_append {t s s' u : L.Term α} {p q : Position}
    (hp : atPos? t p = some s) (hq : replaceAt? s q u = some s') :
    replaceAt? t (p ++ q) u = replaceAt? t p s' := by
  induction p generalizing t with
  | nil =>
    cases hp
    exact hq
  | cons i p ih =>
    cases t with
    | var _ => cases hp
    | func f ts =>
      simp only [atPos?_func_cons] at hp
      split_ifs at hp with hi
      simp only [List.cons_append, replaceAt?_func_cons, hi, ↓reduceDIte, ih hp]

/-- Replacing twice at the same position keeps only the second replacement. -/
theorem replaceAt?_replaceAt?_self {t u v t' : L.Term α} {p : Position}
    (h : replaceAt? t p u = some t') : replaceAt? t' p v = replaceAt? t p v := by
  induction p generalizing t t' with
  | nil =>
    cases h
    rfl
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [replaceAt?_func_cons] at h
      split_ifs at h with hi
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [replaceAt?_func_cons, hi, ↓reduceDIte, Function.update_self, ih hs']
      cases hrep : replaceAt? (ts ⟨i, hi⟩) p v <;> simp

/-- Replacement at `p` preserves the subterm at any position `q` disjoint from `p`. -/
theorem atPos?_replaceAt?_of_disjointPos {t u t' : L.Term α} {p q : Position}
    (hd : DisjointPos p q) (h : replaceAt? t p u = some t') :
    atPos? t' q = atPos? t q := by
  induction p generalizing t q t' with
  | nil => exact (not_disjointPos_nil_left q hd).elim
  | cons i p ih =>
    cases q with
    | nil => exact (not_disjointPos_nil_right (i :: p) hd).elim
    | cons j q =>
      cases t with
      | var _ => cases h
      | func f ts =>
        simp only [replaceAt?_func_cons] at h
        split_ifs at h with hi
        obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [atPos?_func_cons]
        split_ifs with hj
        · by_cases hij : j = i
          · subst hij
            rw [Function.update_self]
            exact ih ((disjointPos_cons_same_iff j p q).mp hd) hs'
          · have hne : (⟨j, hj⟩ : Fin _) ≠ ⟨i, hi⟩ := fun heq => hij (congrArg Fin.val heq)
            rw [Function.update_of_ne hne]
        · rfl

/-- Replacements at disjoint positions commute. -/
theorem replaceAt?_comm_of_disjointPos {t u v t₁ t₂ : L.Term α} {p q : Position}
    (hd : DisjointPos p q) (hp : replaceAt? t p u = some t₁) (hq : replaceAt? t q v = some t₂) :
    ∃ t₃, replaceAt? t₁ q v = some t₃ ∧ replaceAt? t₂ p u = some t₃ := by
  induction p generalizing t q t₁ t₂ with
  | nil => exact (not_disjointPos_nil_left q hd).elim
  | cons i p ih =>
    cases q with
    | nil => exact (not_disjointPos_nil_right (i :: p) hd).elim
    | cons j q =>
      cases t with
      | var _ => cases hp
      | func f ts =>
        simp only [replaceAt?_func_cons] at hp hq
        split_ifs at hp with hi
        split_ifs at hq with hj
        obtain ⟨s₁, hs₁, rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨s₂, hs₂, rfl⟩ := Option.map_eq_some_iff.mp hq
        by_cases hij : i = j
        · subst hij
          obtain ⟨s₃, h13, h23⟩ := ih ((disjointPos_cons_same_iff i p q).mp hd) hs₁ hs₂
          refine ⟨.func f (Function.update ts ⟨i, hi⟩ s₃), ?_, ?_⟩
          · simp [replaceAt?_func_cons, hi, h13]
          · simp [replaceAt?_func_cons, hi, h23]
        · have hne : (⟨j, hj⟩ : Fin _) ≠ ⟨i, hi⟩ := fun heq => hij (congrArg Fin.val heq).symm
          refine ⟨.func f (Function.update (Function.update ts ⟨i, hi⟩ s₁) ⟨j, hj⟩ s₂), ?_, ?_⟩
          · simp [replaceAt?_func_cons, hj, Function.update_of_ne hne, hs₂]
          · simp only [replaceAt?_func_cons, hi, ↓reduceDIte, Function.update_of_ne hne.symm, hs₁,
              Option.map_some, Option.some.injEq]
            congr 1
            exact Function.update_comm hne s₂ s₁ ts

/-- Substitution commutes with valid subterm extraction. -/
theorem atPos?_subst_of_atPos? {t u : L.Term α} {p : Position} (σ : α → L.Term β)
    (h : atPos? t p = some u) : atPos? (t.subst σ) p = some (u.subst σ) := by
  induction p generalizing t with
  | nil =>
    cases h
    rfl
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [atPos?_func_cons] at h
      split_ifs at h with hi
      simp only [Term.subst, atPos?_func_cons, hi, ↓reduceDIte]
      exact ih h

/-- Substitution commutes with valid replacement. -/
theorem replaceAt?_subst {t u t' : L.Term α} {p : Position} (σ : α → L.Term β)
    (h : replaceAt? t p u = some t') :
    replaceAt? (t.subst σ) p (u.subst σ) = some (t'.subst σ) := by
  induction p generalizing t t' with
  | nil =>
    cases h
    rfl
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [replaceAt?_func_cons] at h
      split_ifs at h with hi
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Term.subst, replaceAt?_func_cons, hi, ↓reduceDIte, ih hs', Option.map_some,
        Option.some.injEq]
      congr 1
      funext j
      by_cases hji : j = ⟨i, hi⟩
      · subst hji
        simp
      · simp [Function.update_of_ne hji]

/-- Relabelling commutes with valid subterm extraction. -/
theorem atPos?_relabel_of_atPos? {t u : L.Term α} {p : Position} (f : α → β)
    (h : atPos? t p = some u) : atPos? (t.relabel f) p = some (u.relabel f) := by
  simpa only [relabel_eq_subst] using atPos?_subst_of_atPos? (fun x => .var (f x)) h

/-- Relabelling commutes with valid replacement. -/
theorem replaceAt?_relabel {t u t' : L.Term α} {p : Position} (f : α → β)
    (h : replaceAt? t p u = some t') :
    replaceAt? (t.relabel f) p (u.relabel f) = some (t'.relabel f) := by
  simpa only [relabel_eq_subst] using replaceAt?_subst (fun x => .var (f x)) h

/-- Variables of a replaced subterm are bounded by the variables of the original term and
replacement term. -/
theorem termVars_replaceAt?_subset {t u t' : L.Term α} {p : Position}
    (h : replaceAt? t p u = some t') : termVars t' ⊆ termVars t ∪ termVars u := by
  induction p generalizing t t' with
  | nil =>
    cases h
    exact Set.subset_union_right
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [replaceAt?_func_cons] at h
      split_ifs at h with hi
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      by_cases hji : j = ⟨i, hi⟩
      · subst hji
        rw [Function.update_self] at hj
        rcases ih hs' hj with h1 | h2
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h1⟩)
        · exact Or.inr h2
      · rw [Function.update_of_ne hji] at hj
        exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩)

/-! ### Non-Variable Positions -/

/-- Position `p` is a non-variable position of `t` when `t` has a function application at `p`. -/
@[expose] def IsNonVarPos (t : L.Term α) (p : Position) : Prop :=
  ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term α), atPos? t p = some (.func f ts)

theorem isNonVarPos_iff_atPos? (t : L.Term α) (p : Position) :
    IsNonVarPos t p ↔ ∃ u, atPos? t p = some u ∧ isVar u = false := by
  constructor
  · rintro ⟨n, f, ts, h⟩
    exact ⟨.func f ts, h, rfl⟩
  · rintro ⟨u, hu, hnv⟩
    cases u with
    | var _ => simp at hnv
    | func f ts => exact ⟨_, f, ts, hu⟩

@[simp] theorem not_isNonVarPos_var (x : α) (p : Position) :
    ¬ IsNonVarPos (L := L) (.var x) p := by
  cases p <;> rintro ⟨_, _, _, h⟩ <;> cases h

@[simp] theorem isNonVarPos_func_nil {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    IsNonVarPos (.func f ts) [] :=
  ⟨n, f, ts, rfl⟩

theorem isNonVarPos_func_cons_iff {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (i : ℕ) (p : Position) :
    IsNonVarPos (.func f ts) (i :: p) ↔ ∃ h : i < n, IsNonVarPos (ts ⟨i, h⟩) p := by
  constructor
  · rintro ⟨m, g, us, h⟩
    simp only [atPos?_func_cons] at h
    split_ifs at h with hi
    exact ⟨hi, m, g, us, h⟩
  · rintro ⟨hi, m, g, us, h⟩
    exact ⟨m, g, us, by simp [atPos?_func_cons, hi, h]⟩

/-- Any valid position of `t.subst σ` that is not a non-variable position of `t` splits as a
variable position of `t` followed by a position inside the substituted term for that variable. -/
theorem exists_var_prefix_of_atPos?_subst_not_isNonVarPos {t : L.Term α} {σ : α → L.Term β}
    {q : Position} {w : L.Term β} (hq : atPos? (t.subst σ) q = some w)
    (hnv : ¬ IsNonVarPos t q) :
    ∃ q₁ q₂ x, q = q₁ ++ q₂ ∧ atPos? t q₁ = some (.var x) ∧ atPos? (σ x) q₂ = some w := by
  induction t generalizing q with
  | var x => exact ⟨[], q, x, rfl, rfl, hq⟩
  | func f ts ih =>
    cases q with
    | nil => exact (hnv (isNonVarPos_func_nil f ts)).elim
    | cons i q =>
      simp only [Term.subst, atPos?_func_cons] at hq
      split_ifs at hq with hi
      have hnv' : ¬ IsNonVarPos (ts ⟨i, hi⟩) q := fun h =>
        hnv ((isNonVarPos_func_cons_iff f ts i q).mpr ⟨hi, h⟩)
      obtain ⟨q₁, q₂, x, hqq, hvar, hσ⟩ := ih ⟨i, hi⟩ hq hnv'
      refine ⟨i :: q₁, q₂, x, by simp [hqq], ?_, hσ⟩
      simp [atPos?_func_cons, hi, hvar]

/-- Computable list of all non-variable positions of a term. -/
@[expose] def nonVarPositions : L.Term α → List Position
  | .var _ => []
  | @Term.func _ _ n _ ts =>
    [] :: (List.finRange n).flatMap fun i =>
      (nonVarPositions (ts i)).map (i.val :: ·)

/-- `nonVarPositions t` enumerates exactly the non-variable positions of `t`. -/
theorem mem_nonVarPositions_iff (t : L.Term α) (p : Position) :
    p ∈ nonVarPositions t ↔ IsNonVarPos t p := by
  induction t generalizing p with
  | var x => simp [nonVarPositions]
  | func f ts ih =>
    cases p with
    | nil => simp [nonVarPositions]
    | cons i p =>
      simp only [nonVarPositions, List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_finRange,
        List.mem_map, true_and, false_or, isNonVarPos_func_cons_iff]
      constructor
      · rintro ⟨j, p', hp', heq⟩
        cases heq
        exact ⟨j.isLt, (ih j p).mp hp'⟩
      · rintro ⟨hi, hp⟩
        exact ⟨⟨i, hi⟩, p, (ih ⟨i, hi⟩ p).mpr hp, rfl⟩

/-! ### Single-Hole Term Contexts -/

/-- A single-hole first-order term context over `L` with variables in `α`. -/
inductive Context (L : FirstOrder.Language.{u, v}) (α : Type w) : Type max u w where
  /-- The empty context consisting solely of the hole. -/
  | hole : Context L α
  /-- A function application with the hole in child `i` and sibling terms `args` at all other
  indices. -/
  | func {n : ℕ} (f : L.Functions n) (i : Fin n) (ctx : Context L α)
      (args : Fin n → L.Term α) : Context L α

/-- Fill the hole of a context with a term `t`. -/
@[expose] def Context.fill : Context L α → L.Term α → L.Term α
  | .hole, t => t
  | .func f i ctx args, t => .func f (Function.update args i (ctx.fill t))

@[simp] theorem Context.fill_hole (t : L.Term α) : Context.hole.fill t = t := rfl

@[simp] theorem Context.fill_func {n : ℕ} (f : L.Functions n) (i : Fin n)
    (ctx : Context L α) (args : Fin n → L.Term α) (t : L.Term α) :
    (Context.func f i ctx args).fill t = .func f (Function.update args i (ctx.fill t)) := rfl

/-- First-order terms instantiate CSLib's `HasContext` typeclass via `Context`. -/
instance instHasContextTerm : Cslib.HasContext (L.Term α) where
  Context := Context L α
  fill := Context.fill

/-- The position of the hole in a single-hole context. -/
@[expose] def Context.holePos : Context L α → Position
  | .hole => []
  | .func _ i ctx _ => i.val :: ctx.holePos

/-- Extracting at the hole position of `c<[t]` returns `t`. -/
theorem atPos?_fill_holePos (c : Context L α) (t : L.Term α) :
    atPos? (c.fill t) c.holePos = some t := by
  induction c with
  | hole => rfl
  | func f i ctx args ih =>
    simp [Context.holePos, atPos?_func_cons, i.isLt, ih]

/-- Replacing at the hole position of `c<[t]` with `u` yields `c<[u]`. -/
theorem replaceAt?_fill_holePos (c : Context L α) (t u : L.Term α) :
    replaceAt? (c.fill t) c.holePos u = some (c.fill u) := by
  induction c with
  | hole => rfl
  | func f i ctx args ih =>
    simp [Context.holePos, replaceAt?_func_cons, i.isLt, ih]

/-- Every valid position `p` of `t` decomposes `t` into a single-hole context `c` at `p` and
its subterm `s`. -/
theorem exists_context_of_atPos? {t s : L.Term α} {p : Position} (h : atPos? t p = some s) :
    ∃ c : Context L α, c.holePos = p ∧ c.fill s = t ∧
      ∀ u, replaceAt? t p u = some (c.fill u) := by
  induction p generalizing t with
  | nil =>
    cases h
    exact ⟨.hole, rfl, rfl, fun _ => rfl⟩
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | func f ts =>
      simp only [atPos?_func_cons] at h
      split_ifs at h with hi
      obtain ⟨c, hcpos, hcfill, hcrep⟩ := ih h
      refine ⟨.func f ⟨i, hi⟩ c ts, by simp [Context.holePos, hcpos], ?_, fun u => ?_⟩
      · simp [hcfill]
      · simp [replaceAt?_func_cons, hi, hcrep u]

end Cslib.TermRewriting
