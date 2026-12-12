/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian-Path Inner Product (`hamPathIP`) and Semantic Read-Once `NBP` Upper Bound

Defines the Hamiltonian-path inner product `hamPathIP m` on `(2 * m) × (2 * m)` directed edge bits
and `2 * m` vertex payload bits, together with a polynomial-size (`wireCount ≤ 96 * m ^ 4 + 7`)
semantic read-once nondeterministic branching program (`NBP.IsSemanticReadK 1`) computing it.

## Main definitions

* `Cslib.BranchingPrograms.hamPathIP`: Boolean predicate checking that rows `0 .. 2m - 2` trace a
  Hamiltonian path `0 = v₀ → v₁ → ⋯ → v_{2m-1} = 2m - 1`, row `2m - 1` is all-`0`, and
  `⨁_{t < m} (y(v_{2t}) && y(v_{2t+1})) = true`.
* `Cslib.BranchingPrograms.hamRowUnique`: returns the unique outgoing neighbor in row `u`, if any.
* `Cslib.BranchingPrograms.hamStepState`: one-step transition of the fold defining `hamPathIP`.

## Main results

* `Cslib.BranchingPrograms.hamPathIP_eq_stepState`: unfolds `hamPathIP m` in terms of
  `hamStepState` and `pmCell`.
* `Cslib.BranchingPrograms.hamPathIP_upper_bound`: polynomial-size semantic read-once `NBP`
  computing `hamPathIP m`.

## Implementation notes

* The upper-bound machine is constructed as a ranked deterministic `BranchingProgram.Graph` on
  `HamNode m` (tracing the path step-by-step, scanning each visited row once, and finishing with
  vertex `2m - 1` and its all-zero row), then compiled via
  `BranchingProgram.Graph.exists_branchingProgram_stepOf` and converted to an `NBP` via
  `BranchingProgram.toNBP`.
* Because any repeated vertex along the `2m - 1` steps would trap the deterministic successor map
  in a cycle and prevent reaching vertex `2m - 1` on step `2m - 1` (`hamPath_vis_nodup`), every
  accepting execution visits `2m` distinct vertices and therefore queries every coordinate at most
  once (`BranchingProgram.IsAcceptSemanticReadK.toNBP`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Predicate definition and fold characterization -/

/-- **Hamiltonian-path inner product (`hamPathIP m`)** on `(2 * m) × (2 * m)` directed edge bits
and `2 * m` vertex payload bits: evaluates to `true` iff rows `0 .. 2m - 2` each have a unique `1`
tracing a Hamiltonian path `0 = v₀ → v₁ → ⋯ → v_{2m-1} = 2m - 1`, row `2m - 1` is all-`0`, and
`⨁_{t < m} (y(v_{2t}) && y(v_{2t+1})) = true`. -/
@[expose]
def hamPathIP (m : ℕ) (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) : Bool :=
  if hm : m = 0 then false
  else
    let n := 2 * m
    let cell (u v : Fin n) : Fin (n * n) :=
      ⟨u.val * n + v.val,
        lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (u.val * n))
          ((Nat.succ_mul u.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt))⟩
    let lastNode : Fin n := ⟨n - 1, by omega⟩
    let rowUnique (u : Fin n) : Option (Fin n) :=
      match (List.finRange n).filter (fun v => w (Sum.inl (cell u v))) with
      | [v] => some v
      | _ => none
    let zeroLast := (List.finRange n).all fun v => !w (Sum.inl (cell lastNode v))
    let init : Option (Fin n × Bool × Bool) := some (⟨0, by omega⟩, false, false)
    let fin := (List.range (n - 1)).foldl (fun st step =>
      match st with
      | none => none
      | some (cur, acc, prev) =>
        let yc := w (Sum.inr cur)
        let acc' := if step % 2 == 1 && prev && yc then !acc else acc
        let prev' := if step % 2 == 0 then yc else prev
        match rowUnique cur with
        | none => none
        | some nxt =>
          if step + 1 < n - 1 then
            if nxt.val == n - 1 then none else some (nxt, acc', prev')
          else
            if nxt.val == n - 1 then some (nxt, acc', prev') else none) init
    match fin with
    | none => false
    | some (last, acc, prev) =>
      zeroLast && (if prev && w (Sum.inr last) then !acc else acc)

/-- Returns `some v` when `v` is the unique column with a `1`-entry in row `u`, else `none`. -/
@[expose]
def hamRowUnique {m : ℕ} (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) : Option (Fin (2 * m)) :=
  match (List.finRange (2 * m)).filter fun v => w (Sum.inl (pmCell (2 * m) u v)) with
  | [v] => some v
  | _ => none

/-- Single-step state transition of the path-tracing fold in `hamPathIP m`. -/
@[expose]
def hamStepState {m : ℕ} (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st : Option (Fin (2 * m) × Bool × Bool)) (step : ℕ) :
    Option (Fin (2 * m) × Bool × Bool) :=
  match st with
  | none => none
  | some (cur, acc, prev) =>
    let yc := w (Sum.inr cur)
    let acc' := if step % 2 == 1 && prev && yc then !acc else acc
    let prev' := if step % 2 == 0 then yc else prev
    match hamRowUnique w cur with
    | none => none
    | some nxt =>
      if step + 1 < 2 * m - 1 then
        if nxt.val == 2 * m - 1 then none else some (nxt, acc', prev')
      else
        if nxt.val == 2 * m - 1 then some (nxt, acc', prev') else none

/-- Unfolds `hamPathIP m` (for `m ≠ 0`) into a `List.foldl` over `hamStepState` using `pmCell`. -/
theorem hamPathIP_eq_stepState {m : ℕ} (hm : m ≠ 0)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) :
    hamPathIP m w =
      match (List.range (2 * m - 1)).foldl (hamStepState w)
          (some (⟨0, by omega⟩, false, false)) with
      | none => false
      | some (last, acc, prev) =>
        ((List.finRange (2 * m)).all fun v =>
          !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))) &&
          (if prev && w (Sum.inr last) then !acc else acc) := by
  dsimp only [hamPathIP]
  rw [dite_eq_right hm]
  have hfold_eq : ∀ (f : Option (Fin (2 * m) × Bool × Bool) → ℕ →
        Option (Fin (2 * m) × Bool × Bool)) (r : Option (Fin (2 * m) × Bool × Bool)),
      (∀ st step, f st step = hamStepState w st step) →
      (List.range (2 * m - 1)).foldl f (some (⟨0, by omega⟩, false, false)) = r →
      (List.range (2 * m - 1)).foldl (hamStepState w)
        (some (⟨0, by omega⟩, false, false)) = r := by
    intro f r hfeq hr
    have hfun : f = hamStepState w := funext fun st => funext fun step => hfeq st step
    rwa [hfun] at hr
  split
  all_goals
    rename_i heq
    have hR := hfold_eq _ _ (fun st step => by
      cases st with
      | none => rfl
      | some p =>
        rcases p with ⟨cur, acc, prev⟩
        dsimp only [hamStepState, hamRowUnique, pmCell]
        set fl := (List.finRange (2 * m)).filter fun v =>
          w (Sum.inl ⟨cur.val * (2 * m) + v.val,
            lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (cur.val * (2 * m)))
              ((Nat.succ_mul cur.val (2 * m)).symm ▸
                Nat.mul_le_mul_right (2 * m) (Nat.succ_le_of_lt cur.isLt))⟩)
        cases fl with
        | nil => rfl
        | cons v t => cases t <;> rfl) heq
    rw [hR]
  rfl

/-! ### Ranked graph construction and upper bound -/

section HamGraph

private inductive HamNode (m : ℕ) : Type
  | sink (b : Bool)
  | scanLast (v : Fin (2 * m)) (acc : Bool)
  | readYLast (acc prev : Bool)
  | readY (step : Fin (2 * m - 1)) (cur : Fin (2 * m - 1)) (acc prev : Bool)
  | scanRow (step : Fin (2 * m - 1)) (cur : Fin (2 * m - 1))
      (vf : Σ v : Fin (2 * m), Option (Fin v.val)) (acc prev : Bool)

private def hamNodeEquiv (m : ℕ) :
    HamNode m ≃
      Bool ⊕
      (Fin (2 * m) × Bool) ⊕
      (Bool × Bool) ⊕
      (Fin (2 * m - 1) × Fin (2 * m - 1) × Bool × Bool) ⊕
      (Fin (2 * m - 1) × Fin (2 * m - 1) ×
        (Σ v : Fin (2 * m), Option (Fin v.val)) × Bool × Bool) where
  toFun
    | .sink b => .inl b
    | .scanLast v acc => .inr (.inl (v, acc))
    | .readYLast acc prev => .inr (.inr (.inl (acc, prev)))
    | .readY st cur acc prev => .inr (.inr (.inr (.inl (st, cur, acc, prev))))
    | .scanRow st cur vf acc prev => .inr (.inr (.inr (.inr (st, cur, vf, acc, prev))))
  invFun
    | .inl b => .sink b
    | .inr (.inl (v, acc)) => .scanLast v acc
    | .inr (.inr (.inl (acc, prev))) => .readYLast acc prev
    | .inr (.inr (.inr (.inl (st, cur, acc, prev)))) => .readY st cur acc prev
    | .inr (.inr (.inr (.inr (st, cur, vf, acc, prev)))) => .scanRow st cur vf acc prev
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl

private theorem sum_fin_succ (n : ℕ) :
    2 * ∑ v : Fin n, (v.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private def hamRank {m : ℕ} : HamNode m → ℕ
  | .sink _ => 0
  | .scanLast v _ => 2 * m - v.val
  | .readYLast _ _ => 2 * m + 1
  | .scanRow st _ vf _ _ =>
    (2 * m + 2) + (2 * m - 2 - st.val) * (2 * m + 1) + (2 * m - 1 - vf.fst.val)
  | .readY st _ _ _ =>
    (2 * m + 2) + (2 * m - 2 - st.val) * (2 * m + 1) + 2 * m

private def hamStepFn {m : ℕ} (hm : 1 ≤ m) :
    HamNode m →
      BranchingProgram.Step (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool (HamNode m)
  | .sink b => .sink b
  | .scanLast v acc =>
    .branch (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v)) fun b =>
      if b then .sink false
      else if hv : v.val + 1 < 2 * m then .scanLast ⟨v.val + 1, hv⟩ acc
      else .sink acc
  | .readYLast acc prev =>
    .branch (Sum.inr ⟨2 * m - 1, by omega⟩) fun yl =>
      .scanLast ⟨0, by omega⟩ (if prev && yl then !acc else acc)
  | .readY st cur acc prev =>
    .branch (Sum.inr ⟨cur.val, by omega⟩) fun yc =>
      let acc' := if st.val % 2 == 1 && prev && yc then !acc else acc
      let prev' := if st.val % 2 == 0 then yc else prev
      .scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc' prev'
  | .scanRow st cur ⟨v, found⟩ acc prev =>
    .branch (Sum.inl (pmCell (2 * m) ⟨cur.val, by omega⟩ v)) fun b =>
      if b && found.isSome then .sink false
      else
        let found' : Option (Fin (v.val + 1)) :=
          if b then some ⟨v.val, Nat.lt_succ_self v.val⟩
          else found.map Fin.castSucc
        if hv : v.val + 1 < 2 * m then
          .scanRow st cur ⟨⟨v.val + 1, hv⟩, found'⟩ acc prev
        else
          match found' with
          | none => .sink false
          | some nxt =>
            if hst : st.val + 1 < 2 * m - 1 then
              if hnxt : nxt.val < 2 * m - 1 then
                .readY ⟨st.val + 1, hst⟩ ⟨nxt.val, hnxt⟩ acc prev
              else .sink false
            else if nxt.val == 2 * m - 1 then .readYLast acc prev
            else .sink false

private def hamGraph {m : ℕ} (hm : 1 ≤ m) :
    BranchingProgram.Graph (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool (HamNode m) where
  start := .readY ⟨0, by omega⟩ ⟨0, by omega⟩ false false
  node := hamStepFn hm
  rank := hamRank
  rank_lt := fun v i next a hv => by
    cases v with
    | sink b => simp [hamStepFn] at hv
    | scanLast v acc =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      by_cases ha : a = true
      · rw [ite_eq_left ha]
        dsimp only [hamRank]
        have := v.isLt
        omega
      · rw [ite_eq_right ha]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          dsimp only [hamRank]
          have := v.isLt
          omega
        · rw [dite_eq_right hv']
          dsimp only [hamRank]
          have := v.isLt
          omega
    | readYLast acc prev =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only [hamRank]
      omega
    | readY st cur acc prev =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only [hamRank]
      omega
    | scanRow st cur vf acc prev =>
      rcases vf with ⟨v, found⟩
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      by_cases h1 : (a && found.isSome) = true
      · rw [ite_eq_left h1]
        dsimp only [hamRank]
        omega
      · rw [ite_eq_right h1]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          dsimp only [hamRank]
          have := v.isLt
          omega
        · rw [dite_eq_right hv']
          cases (if a = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
              else found.map Fin.castSucc) with
          | none =>
            dsimp only [hamRank]
            omega
          | some nxt =>
            dsimp only
            by_cases hst : st.val + 1 < 2 * m - 1
            · rw [dite_eq_left hst]
              by_cases hnxt : nxt.val < 2 * m - 1
              · rw [dite_eq_left hnxt]
                dsimp only [hamRank]
                have hst_le : st.val + 1 ≤ 2 * m - 2 := by omega
                have hsub : 2 * m - 2 - st.val = (2 * m - 2 - (st.val + 1)) + 1 := by omega
                rw [hsub, Nat.add_mul, one_mul]
                omega
              · rw [dite_eq_right hnxt]
                dsimp only [hamRank]
                omega
            · rw [dite_eq_right hst]
              by_cases hlast : (nxt.val == 2 * m - 1) = true
              · rw [ite_eq_left hlast]
                dsimp only [hamRank]
                omega
              · rw [ite_eq_right hlast]
                dsimp only [hamRank]
                omega

/-! ### Row-scan, last-row-scan, and loop evaluation/trace invariants -/

private def hamRowWires {m : ℕ} (u : Fin (2 * m)) :
    List (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) :=
  (List.finRange (2 * m)).map fun v => Sum.inl (pmCell (2 * m) u v)

private def hamNodeBlock {m : ℕ} (u : Fin (2 * m)) :
    List (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) :=
  Sum.inr u :: hamRowWires u

private def hamZeroLast {m : ℕ} (hm : 1 ≤ m)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) : Bool :=
  (List.finRange (2 * m)).all fun v => !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))

private def hamScanRowTarget {m : ℕ}
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st cur : Fin (2 * m - 1)) (acc prev : Bool) : HamNode m :=
  match hamRowUnique w ⟨cur.val, by omega⟩ with
  | none => .sink false
  | some nxt =>
    if hst : st.val + 1 < 2 * m - 1 then
      if hnxt : nxt.val < 2 * m - 1 then
        .readY ⟨st.val + 1, hst⟩ ⟨nxt.val, hnxt⟩ acc prev
      else .sink false
    else if nxt.val == 2 * m - 1 then .readYLast acc prev
    else .sink false

private theorem hamScanRow_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st cur : Fin (2 * m - 1)) (acc prev : Bool) :
    B.nodes.eval w (idx (.scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc prev)) =
      B.nodes.eval w (idx (hamScanRowTarget w st cur acc prev)) ∧
    (hamRowUnique w ⟨cur.val, by omega⟩ ≠ none →
      BranchingProgram.Nodes.queryTrace w B.nodes
        (idx (.scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc prev)) =
        hamRowWires ⟨cur.val, by omega⟩ ++
          BranchingProgram.Nodes.queryTrace w B.nodes
            (idx (hamScanRowTarget w st cur acc prev))) := by
  let curF : Fin (2 * m) := ⟨cur.val, by omega⟩
  -- Induct on the remaining columns `rem = 2 * m - v.val` in row `curF`.
  have hrec : ∀ (rem : ℕ) (v : Fin (2 * m)), 2 * m - v.val = rem →
      ∀ (found : Option (Fin v.val)),
        (found = none ∧
          ((List.finRange (2 * m)).take v.val).filter
            (fun j => w (Sum.inl (pmCell (2 * m) curF j))) = []) ∨
        (∃ (j₀ : Fin v.val), found = some j₀ ∧
          ((List.finRange (2 * m)).take v.val).filter
            (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
            [⟨j₀.val, lt_trans j₀.isLt v.isLt⟩]) →
        B.nodes.eval w (idx (.scanRow st cur ⟨v, found⟩ acc prev)) =
          B.nodes.eval w (idx (hamScanRowTarget w st cur acc prev)) ∧
        (hamRowUnique w curF ≠ none →
          BranchingProgram.Nodes.queryTrace w B.nodes
            (idx (.scanRow st cur ⟨v, found⟩ acc prev)) =
            (((List.finRange (2 * m)).drop v.val).map fun j => Sum.inl (pmCell (2 * m) curF j)) ++
              BranchingProgram.Nodes.queryTrace w B.nodes
                (idx (hamScanRowTarget w st cur acc prev))) := by
    intro rem
    induction rem with
    | zero =>
      intro v hv
      have := v.isLt
      omega
    | succ rem ih =>
      intro v hrem found hpref
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanRow st cur ⟨v, found⟩ acc prev) _ _ rfl),
        BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanRow st cur ⟨v, found⟩ acc prev) _ _ rfl)]
      have htake_succ : ((List.finRange (2 * m)).take (v.val + 1)).filter
          (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
          (((List.finRange (2 * m)).take v.val).filter
            (fun j => w (Sum.inl (pmCell (2 * m) curF j)))) ++
          if w (Sum.inl (pmCell (2 * m) curF v)) then [v] else [] := by
        rw [List.take_succ_eq_append_getElem (by simp [v.isLt]), List.filter_append]
        have hget : (List.finRange (2 * m))[v.val]'(by simp [v.isLt]) = v := by simp
        rw [hget, List.filter_cons, List.filter_nil]
      set b := w (Sum.inl (pmCell (2 * m) curF v))
      have hdrop_v : (List.finRange (2 * m)).drop v.val =
          v :: (List.finRange (2 * m)).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [v.isLt])]
        simp
      by_cases htwo : (b && found.isSome) = true
      · -- A second `1` in row `curF` immediately aborts to `.sink false`.
        rw [ite_eq_left htwo]
        have hbt : b = true := ((Bool.and_eq_true _ _).mp htwo).left
        have hfs : found.isSome = true := ((Bool.and_eq_true _ _).mp htwo).right
        rcases hpref with ⟨rfl, _⟩ | ⟨j₀, rfl, hpf⟩
        · simp at hfs
        · have huniq_none : hamRowUnique w curF = none := by
            dsimp only [hamRowUnique]
            have hsplit : (List.finRange (2 * m)).filter
                (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
                (((List.finRange (2 * m)).take (v.val + 1)).filter
                  (fun j => w (Sum.inl (pmCell (2 * m) curF j)))) ++
                (((List.finRange (2 * m)).drop (v.val + 1)).filter
                  (fun j => w (Sum.inl (pmCell (2 * m) curF j)))) := by
              rw [← List.filter_append, List.take_append_drop]
            rw [hsplit, htake_succ, hpf, hbt]
            simp
          refine ⟨?_, fun hne => absurd huniq_none hne⟩
          have htarg : hamScanRowTarget w st cur acc prev = .sink false := by
            simp [hamScanRowTarget, curF, huniq_none]
          rw [htarg]
      · -- At most one `1` seen so far; update `found'` and either continue or dispatch.
        rw [ite_eq_right htwo]
        let found' : Option (Fin (v.val + 1)) :=
          if b then some ⟨v.val, Nat.lt_succ_self v.val⟩ else found.map Fin.castSucc
        have hpref' : (found' = none ∧
              ((List.finRange (2 * m)).take (v.val + 1)).filter
                (fun j => w (Sum.inl (pmCell (2 * m) curF j))) = []) ∨
            (∃ j₁ : Fin (v.val + 1), found' = some j₁ ∧
              ((List.finRange (2 * m)).take (v.val + 1)).filter
                (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
                [⟨j₁.val, by omega⟩]) := by
          rw [htake_succ]
          rcases hpref with ⟨rfl, hpf⟩ | ⟨j₀, rfl, hpf⟩
          · rw [hpf]
            cases hb : b
            · exact Or.inl ⟨by simp [found', hb], by simp⟩
            · exact Or.inr ⟨⟨v.val, Nat.lt_succ_self _⟩, by simp [found', hb], by simp⟩
          · have hbf : b = false := Bool.eq_false_iff.mpr fun h => htwo (by simp [h])
            rw [hpf, hbf]
            exact Or.inr ⟨j₀.castSucc, by simp [found', hbf], by simp⟩
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          obtain ⟨hev, htr⟩ := ih ⟨v.val + 1, hv'⟩ (by
            dsimp only
            omega) found' hpref'
          refine ⟨hev, fun hne => ?_⟩
          rw [hdrop_v, List.map_cons, List.cons_append]
          exact congrArg (_ :: ·) (htr hne)
        · rw [dite_eq_right hv']
          have hveq : v.val + 1 = 2 * m := by omega
          have htake_all : (List.finRange (2 * m)).take (v.val + 1) = List.finRange (2 * m) :=
            List.take_of_length_le ((List.length_finRange).trans_le hveq.symm.le)
          have hdrop_nil : (List.finRange (2 * m)).drop (v.val + 1) = [] :=
            List.drop_eq_nil_of_le ((List.length_finRange).trans_le hveq.symm.le)
          rw [htake_all] at hpref'
          rcases hpref' with ⟨hfn, hfilt⟩ | ⟨j₁, hfs, hfilt⟩
          · have huniq_none : hamRowUnique w curF = none := by simp [hamRowUnique, hfilt]
            have htarg : hamScanRowTarget w st cur acc prev = .sink false := by
              simp [hamScanRowTarget, curF, huniq_none]
            have hfn' : (if b = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
                else found.map Fin.castSucc) = none := hfn
            rw [hfn']
            dsimp only
            rw [htarg]
            exact ⟨rfl, fun hne => absurd huniq_none hne⟩
          · have huniq_some : hamRowUnique w curF = some ⟨j₁.val, by omega⟩ := by
              simp [hamRowUnique, hfilt]
            have htarg_eq : hamScanRowTarget w st cur acc prev =
                if hst : st.val + 1 < 2 * m - 1 then
                  if hnxt : j₁.val < 2 * m - 1 then
                    .readY ⟨st.val + 1, hst⟩ ⟨j₁.val, hnxt⟩ acc prev
                  else .sink false
                else if j₁.val == 2 * m - 1 then .readYLast acc prev
                else .sink false := by
              simp [hamScanRowTarget, curF, huniq_some]
            have hfs' : (if b = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
                else found.map Fin.castSucc) = some j₁ := hfs
            rw [hfs']
            dsimp only
            rw [← htarg_eq]
            refine ⟨rfl, fun _ => ?_⟩
            rw [hdrop_v, hdrop_nil, List.map_cons, List.map_nil, List.singleton_append]
  have h0 := hrec (2 * m) ⟨0, by omega⟩ (by simp) none (Or.inl ⟨rfl, by simp⟩)
  simpa only [List.drop_zero, hamRowWires] using h0

private theorem hamScanLast_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBsink : ∀ v b, (hamGraph hm).node v = .sink b → B.stepOf (idx v) = .sink b)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) (acc : Bool) :
    B.nodes.eval w (idx (.scanLast ⟨0, by omega⟩ acc)) = (hamZeroLast hm w && acc) ∧
    (hamZeroLast hm w = true →
      BranchingProgram.Nodes.queryTrace w B.nodes (idx (.scanLast ⟨0, by omega⟩ acc)) =
        hamRowWires ⟨2 * m - 1, by omega⟩) := by
  let lastF : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hrec : ∀ (rem : ℕ) (v : Fin (2 * m)), 2 * m - v.val = rem →
      let tailZero := ((List.finRange (2 * m)).drop v.val).all fun j =>
        !w (Sum.inl (pmCell (2 * m) lastF j))
      B.nodes.eval w (idx (.scanLast v acc)) = (tailZero && acc) ∧
      (tailZero = true →
        BranchingProgram.Nodes.queryTrace w B.nodes (idx (.scanLast v acc)) =
          ((List.finRange (2 * m)).drop v.val).map fun j => Sum.inl (pmCell (2 * m) lastF j)) := by
    intro rem
    induction rem with
    | zero =>
      intro v hv
      have := v.isLt
      omega
    | succ rem ih =>
      intro v hrem
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanLast v acc) _ _ rfl),
        BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanLast v acc) _ _ rfl)]
      have hdrop_v : (List.finRange (2 * m)).drop v.val =
          v :: (List.finRange (2 * m)).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [v.isLt])]
        simp
      by_cases hb : w (Sum.inl (pmCell (2 * m) lastF v)) = true
      · rw [ite_eq_left hb,
          BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w (hBsink (.sink false) false rfl)]
        simp [hdrop_v, hb]
      · have hbf : w (Sum.inl (pmCell (2 * m) lastF v)) = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          obtain ⟨hev, htr⟩ := ih ⟨v.val + 1, hv'⟩ (by
            dsimp only
            omega)
          refine ⟨?_, fun hz => ?_⟩
          · rw [hev, hdrop_v, List.all_cons, hbf]
            simp
          · rw [hdrop_v, List.all_cons, hbf] at hz
            simp only [Bool.not_false, Bool.true_and] at hz
            rw [hdrop_v, List.map_cons]
            exact congrArg (_ :: ·) (htr hz)
        · rw [dite_eq_right hv',
            BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w (hBsink (.sink acc) acc rfl),
            BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink B.nodes w
              (hBsink (.sink acc) acc rfl)]
          have hdrop_nil : (List.finRange (2 * m)).drop (v.val + 1) = [] :=
            List.drop_eq_nil_of_le (by
              simp only [List.length_finRange]
              have := v.isLt
              omega)
          refine ⟨by simp [hdrop_v, hdrop_nil, hbf], fun _ => by simp [hdrop_v, hdrop_nil, lastF]⟩
  have h0 := hrec (2 * m) ⟨0, by omega⟩ (by simp)
  simpa only [List.drop_zero, hamZeroLast, hamRowWires] using h0

/-- Step-by-step evaluation and query-trace invariant for the compiled `hamGraph` program. -/
private theorem hamGraph_loop_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBsink : ∀ v b, (hamGraph hm).node v = .sink b → B.stepOf (idx v) = .sink b)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (rem : ℕ) (st : Fin (2 * m - 1)) (hrem : 2 * m - 1 - st.val = rem)
    (cur : Fin (2 * m - 1)) (acc prev : Bool) :
    B.nodes.eval w (idx (.readY st cur acc prev)) =
      (match ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
          (some (⟨cur.val, by omega⟩, acc, prev)) with
       | none => false
       | some (last, accf, prevf) =>
         hamZeroLast hm w && (if prevf && w (Sum.inr last) then !accf else accf)) ∧
    (∀ (last : Fin (2 * m)) (accf prevf : Bool),
      ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
          (some (⟨cur.val, by omega⟩, acc, prev)) =
        some (last, accf, prevf) →
      hamZeroLast hm w = true →
      ∃ (vis : List (Fin (2 * m))) (hlen : vis.length = rem + 1),
        vis[0]'(by omega) = ⟨cur.val, by omega⟩ ∧
        (∀ i : Fin rem,
          hamRowUnique w (vis[i.val]'(by omega)) = some (vis[i.val + 1]'(by omega))) ∧
        (∀ i : Fin rem, (vis[i.val]'(by omega)).val < 2 * m - 1) ∧
        vis[rem]'(by omega) = ⟨2 * m - 1, by omega⟩ ∧
        BranchingProgram.Nodes.queryTrace w B.nodes (idx (.readY st cur acc prev)) =
          vis.flatMap hamNodeBlock) := by
  induction rem generalizing st cur acc prev with
  | zero =>
    have := st.isLt
    omega
  | succ rem ih =>
    let curF : Fin (2 * m) := ⟨cur.val, by omega⟩
    have hdrop_st : (List.range (2 * m - 1)).drop st.val =
        st.val :: (List.range (2 * m - 1)).drop (st.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [st.isLt])]
      simp
    rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
      (hBbranch (.readY st cur acc prev) _ _ rfl),
      BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
      (hBbranch (.readY st cur acc prev) _ _ rfl)]
    set yc := w (Sum.inr curF)
    set acc' := if st.val % 2 == 1 && prev && yc then !acc else acc
    set prev' := if st.val % 2 == 0 then yc else prev
    obtain ⟨hscan_ev, hscan_tr⟩ := hamScanRow_eval_trace hm B idx hBbranch w st cur acc' prev'
    rw [hscan_ev]
    have hfold_none : ∀ l : List ℕ, l.foldl (hamStepState w) none = none := fun l => by
      induction l with
      | nil => rfl
      | cons _ t ih' => exact ih'
    -- Helper closing any branch where the fold returns `none` and the scan hits `.sink false`.
    have hnone_end : ∀ {Q : Fin (2 * m) → Bool → Bool → Prop},
        ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
          (some (curF, acc, prev)) = none →
        hamScanRowTarget w st cur acc' prev' = .sink false →
        B.nodes.eval w (idx (hamScanRowTarget w st cur acc' prev')) =
          (match ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
              (some (curF, acc, prev)) with
           | none => false
           | some (last, accf, prevf) =>
             hamZeroLast hm w && (if prevf && w (Sum.inr last) then !accf else accf)) ∧
        (∀ (last : Fin (2 * m)) (accf prevf : Bool),
          ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
            (some (curF, acc, prev)) = some (last, accf, prevf) → Q last accf prevf) :=
      fun fin_eq htarg => by
        rw [fin_eq, htarg]
        exact ⟨BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w
            (hBsink (.sink false) false rfl),
          fun _ _ _ hfin => by cases hfin⟩
    cases hru : hamRowUnique w curF with
    | none =>
      refine hnone_end ?_ (by simp [hamScanRowTarget, curF, hru])
      rw [hdrop_st, List.foldl_cons]
      simp only [hamStepState, curF, hru]
      exact hfold_none _
    | some nxt =>
      have hru_ne : hamRowUnique w curF ≠ none :=
        fun h => Option.some_ne_none nxt (hru.symm.trans h)
      by_cases hst' : st.val + 1 < 2 * m - 1
      · -- Intermediate step: successor must lie in `{0, …, 2m - 2}`.
        by_cases hnxt : nxt.val < 2 * m - 1
        · have hnxt_ne : (nxt.val == 2 * m - 1) = false := beq_false_of_ne (by omega)
          have hfin_eq : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
              (some (curF, acc, prev)) =
              ((List.range (2 * m - 1)).drop (st.val + 1)).foldl (hamStepState w)
                (some (nxt, acc', prev')) := by
            rw [hdrop_st, List.foldl_cons]
            simp [hamStepState, curF, hru, hst', hnxt_ne, yc, acc', prev']
          have htarg_eq : hamScanRowTarget w st cur acc' prev' =
              .readY ⟨st.val + 1, hst'⟩ ⟨nxt.val, hnxt⟩ acc' prev' := by
            simp [hamScanRowTarget, curF, hru, hst', hnxt]
          obtain ⟨hev_ih, htr_ih⟩ := ih ⟨st.val + 1, hst'⟩ (by
            dsimp only
            omega) ⟨nxt.val, hnxt⟩ acc' prev'
          refine ⟨?_, fun last accf prevf hfin hzl => ?_⟩
          · rw [hfin_eq, htarg_eq]
            exact hev_ih
          · rw [hfin_eq] at hfin
            obtain ⟨vis', hlen', hv0', hstep', hlt', hlast', htr'⟩ :=
              htr_ih last accf prevf hfin hzl
            refine ⟨curF :: vis', by simp [hlen'], rfl, fun i => ?_, fun i => ?_, ?_, ?_⟩
            · cases i using Fin.cases with
              | zero =>
                simp only [Fin.val_zero, zero_add, List.getElem_cons_zero,
                  List.getElem_cons_succ, hru, hv0']
              | succ j => exact hstep' j
            · cases i using Fin.cases with
              | zero => exact cur.isLt
              | succ j => exact hlt' j
            · simpa using hlast'
            · have htr1 := hscan_tr hru_ne
              rw [htarg_eq] at htr1
              rw [htr1, htr']
              simp [hamNodeBlock, curF]
        · have hnxt_eq : nxt.val = 2 * m - 1 := by
            have := nxt.isLt
            omega
          refine hnone_end ?_ (by simp [hamScanRowTarget, curF, hru, hst', hnxt])
          rw [hdrop_st, List.foldl_cons]
          simp only [hamStepState, curF, hru, hst', ↓reduceIte, hnxt_eq, beq_self_eq_true]
          exact hfold_none _
      · -- Final step `st = 2m - 2`: successor must be the sink vertex `2m - 1`.
        have hdrop_nil : (List.range (2 * m - 1)).drop (st.val + 1) = [] :=
          List.drop_eq_nil_of_le (by
            simp only [List.length_range]
            have := st.isLt
            omega)
        by_cases hlast_eq : (nxt.val == 2 * m - 1) = true
        · have hnxt_eq : nxt = ⟨2 * m - 1, by omega⟩ := Fin.ext (beq_iff_eq.mp hlast_eq)
          have hfin_some : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
              (some (curF, acc, prev)) = some (nxt, acc', prev') := by
            rw [hdrop_st, hdrop_nil, List.foldl_cons, List.foldl_nil]
            simp [hamStepState, curF, hru, hst', hlast_eq, yc, acc', prev']
          have htarg_eq : hamScanRowTarget w st cur acc' prev' = .readYLast acc' prev' := by
            simp [hamScanRowTarget, curF, hru, hst', hlast_eq]
          have hrem0 : rem = 0 := by
            have := st.isLt
            omega
          obtain ⟨hsl_ev, hsl_tr⟩ := hamScanLast_eval_trace hm B idx hBsink hBbranch w
            (if prev' && w (Sum.inr ⟨2 * m - 1, by omega⟩) then !acc' else acc')
          refine ⟨?_, fun last accf prevf hfin hzl => ?_⟩
          · rw [hfin_some, htarg_eq,
              BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
                (hBbranch (.readYLast acc' prev') _ _ rfl),
              hsl_ev, hnxt_eq]
          · rw [hfin_some] at hfin
            cases hfin
            refine ⟨[curF, ⟨2 * m - 1, by omega⟩], by simp [hrem0], rfl, fun i => ?_,
              fun i => ?_, by simp [hrem0], ?_⟩
            · have hi0 : i.val = 0 := by omega
              simp only [hi0, List.getElem_cons_zero, List.getElem_cons_succ, hru, hnxt_eq]
            · have hi0 : i.val = 0 := by omega
              simp only [hi0, List.getElem_cons_zero]
              exact cur.isLt
            · have htr1 := hscan_tr hru_ne
              rw [htarg_eq] at htr1
              rw [htr1, BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
                (hBbranch (.readYLast acc' prev') _ _ rfl), hsl_tr hzl]
              simp [hamNodeBlock, curF]
        · refine hnone_end ?_ (by simp [hamScanRowTarget, curF, hru, hst', hlast_eq])
          rw [hdrop_st, hdrop_nil, List.foldl_cons, List.foldl_nil]
          simp [hamStepState, curF, hru, hst', hlast_eq]

/-- A functional-graph walk that visits only vertices `< 2 * m - 1` before its last step and ends
at `2 * m - 1` must be duplicate-free (any repeat would trap the walk in a cycle). -/
private theorem hamPath_vis_nodup {m : ℕ} (hm : 1 ≤ m)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (vis : List (Fin (2 * m))) (hlen : vis.length = 2 * m)
    (hstep : ∀ i : Fin (2 * m - 1),
      hamRowUnique w (vis[i.val]'(by omega)) = some (vis[i.val + 1]'(by omega)))
    (hlt : ∀ i : Fin (2 * m - 1), (vis[i.val]'(by omega)).val < 2 * m - 1)
    (hlast : vis[2 * m - 1]'(by omega) = ⟨2 * m - 1, by omega⟩) :
    vis.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hno_rep : ∀ (a b : ℕ) (ha : a < vis.length) (hb : b < vis.length),
      a < b → vis[a]'ha = vis[b]'hb → False := by
    intro a b ha hb hab heq
    have hblt : b < 2 * m - 1 := by
      by_contra hge
      have hbeq : b = 2 * m - 1 := by omega
      subst hbeq
      have hval_a := hlt ⟨a, by omega⟩
      rw [heq, hlast] at hval_a
      dsimp only at hval_a
      omega
    have hshift : ∀ (k : ℕ) (hk : b + k ≤ 2 * m - 1),
        vis[a + k]'(by omega) = vis[b + k]'(by omega) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact heq
      | succ k ihk =>
        intro hle
        have heq_prev := ihk (by omega)
        have h1 := hstep ⟨a + k, by omega⟩
        have h2 := hstep ⟨b + k, by omega⟩
        rw [heq_prev] at h1
        exact Option.some.inj (h1.symm.trans h2)
    have hfinal := hshift (2 * m - 1 - b) (by omega)
    have hidx_b : b + (2 * m - 1 - b) = 2 * m - 1 := by omega
    have hval_r : (vis[b + (2 * m - 1 - b)]'(by omega)).val = 2 * m - 1 := by
      simp only [hidx_b, hlast]
    have hval_l := hlt ⟨a + (2 * m - 1 - b), by omega⟩
    rw [hfinal, hval_r] at hval_l
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
  · exact hno_rep i.val j.val i.isLt j.isLt h1 hij
  · exact hno_rep j.val i.val j.isLt i.isLt h2 hij.symm

/-- Flattening `hamNodeBlock` over a nodup vertex list yields a nodup wire list. -/
private theorem hamPath_trace_nodup {m : ℕ} {vis : List (Fin (2 * m))} (hvis_nd : vis.Nodup) :
    (vis.flatMap hamNodeBlock).Nodup := by
  have hblock_nd : ∀ u : Fin (2 * m), (hamNodeBlock u).Nodup := fun u => by
    dsimp only [hamNodeBlock, hamRowWires]
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, (List.nodup_finRange _).map fun v₁ v₂ h =>
      (pmCell_injective (2 * m) u v₁ u v₂ (Sum.inl.inj h)).right⟩
    rcases List.mem_map.mp h with ⟨_, _, h'⟩
    cases h'
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => hblock_nd u, hvis_nd.imp_of_mem fun {u₁ u₂} _ _ hne c hc₁ hc₂ => ?_⟩
  rcases List.mem_cons.mp hc₁ with rfl | hc₁'
  · rcases List.mem_cons.mp hc₂ with h' | hc₂'
    · exact hne (Sum.inr.inj h')
    · rcases List.mem_map.mp hc₂' with ⟨_, _, h'⟩
      cases h'
  · rcases List.mem_map.mp hc₁' with ⟨v₁, _, rfl⟩
    rcases List.mem_cons.mp hc₂ with h' | hc₂'
    · cases h'
    · rcases List.mem_map.mp hc₂' with ⟨v₂, _, h'⟩
      exact hne (pmCell_injective (2 * m) u₂ v₂ u₁ v₁ (Sum.inl.inj h')).left.symm

/-- Polynomial-size (`wireCount ≤ 96 * m ^ 4 + 7`) semantic read-once `NBP` computing
`hamPathIP m`. -/
theorem hamPathIP_upper_bound (m : ℕ) :
    ∃ (W : ℕ) (Q : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool W),
      Q.IsSemanticReadK 1 ∧ Q.wireCount ≤ 96 * m ^ 4 + 7 ∧
      ∀ w, Q.Accepts w ↔ hamPathIP m w = true := by
  cases m with
  | zero =>
    refine ⟨2, NBP.node .target [], ?_, by decide, fun w => ?_⟩
    · intro _ _ hl
      simp [NBP.routes] at hl
    · simp [NBP.Accepts, NBP.pathCount, NBP.paths, hamPathIP]
  | succ m' =>
    set m := m' + 1
    have hm : 1 ≤ m := Nat.succ_pos m'
    let : Fintype (HamNode m) := Fintype.ofEquiv _ (hamNodeEquiv m).symm
    obtain ⟨B, idx, hBstart, hBsink, hBbranch⟩ := (hamGraph hm).exists_branchingProgram_stepOf
    -- Step 1: bound the compiled program size.
    have hB_card : B.size ≤ 32 * m ^ 4 + 2 := by
      rw [← Fintype.card_fin B.size, Fintype.card_congr (idx.symm.trans (hamNodeEquiv m))]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_sigma, Fintype.card_option]
      have hsum : ∑ v : Fin (2 * m), (v.val + 1) = m * (2 * m + 1) := by
        have := sum_fin_succ (2 * m)
        nlinarith
      have h2m_sub : 2 * m - 1 = 2 * m' + 1 := by omega
      have hm_eq : m = m' + 1 := rfl
      rw [hsum, h2m_sub, hm_eq]
      nlinarith [sq_nonneg m']
    -- Step 2: prove exact evaluation equivalence with `hamPathIP m`.
    have hB_eval : ∀ w, B.eval w = hamPathIP m w := fun w => by
      obtain ⟨hev, _⟩ := hamGraph_loop_eval_trace hm B idx (fun _ _ => hBsink)
        (fun _ _ _ => hBbranch) w (2 * m - 1) ⟨0, by omega⟩ (by simp) ⟨0, by omega⟩ false false
      rw [BranchingProgram.eval, hBstart]
      dsimp only [hamGraph]
      rw [hev, hamPathIP_eq_stepState (by omega : m ≠ 0)]
      simp only [List.drop_zero, hamZeroLast]
    -- Step 3: prove every accepting execution queries each coordinate at most once.
    have hB_acc : B.IsAcceptSemanticReadK 1 := by
      intro w hacc coord
      rw [← B.count_queryTrace w coord]
      obtain ⟨hev, htr⟩ := hamGraph_loop_eval_trace hm B idx (fun _ _ => hBsink)
        (fun _ _ _ => hBbranch) w (2 * m - 1) ⟨0, by omega⟩ (by simp) ⟨0, by omega⟩ false false
      rw [BranchingProgram.eval, hBstart] at hacc
      dsimp only [hamGraph] at hacc
      rw [hev] at hacc
      cases hfin : ((List.range (2 * m - 1)).drop 0).foldl (hamStepState w)
          (some (⟨0, by omega⟩, false, false)) with
      | none =>
        rw [hfin] at hacc
        cases hacc
      | some triple =>
        rcases triple with ⟨last, accf, prevf⟩
        rw [hfin] at hacc
        have hzl : hamZeroLast hm w = true := ((Bool.and_eq_true _ _).mp hacc).left
        obtain ⟨vis, hlen, _, hstep, hlt, hlast, htrace⟩ := htr last accf prevf hfin hzl
        have hlen' : vis.length = 2 * m := by omega
        have hvis_nd := hamPath_vis_nodup hm w vis hlen' hstep hlt hlast
        have htr_nd := hamPath_trace_nodup hvis_nd
        have htr_eq : B.queryTrace w = vis.flatMap hamNodeBlock := by
          rw [BranchingProgram.queryTrace, hBstart]
          dsimp only [hamGraph]
          exact htrace
        rw [htr_eq]
        convert List.nodup_iff_count_le_one.mp htr_nd coord
    refine ⟨_, B.toNBP, hB_acc.toNBP, ?_, fun w => ?_⟩
    · have hw := BranchingProgram.wireCount_toNBP_le_card_add_one B
      simp only [Fintype.card_bool] at hw
      omega
    · rw [BranchingProgram.accepts_toNBP_iff, hB_eval]

end HamGraph

end Cslib.BranchingPrograms
