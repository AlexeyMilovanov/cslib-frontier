/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.TimeSpace

/-!
# Computable Semantic Read-`k` Traces and Deterministic `k = 1` Collapse

Defines the computable query trace `BranchingProgram.queryTrace`, proves the unconditional
deterministic read-once collapse (`P.IsSemanticReadK 1 ↔ P.IsReadK 1`, after Wegener 2000) and
sharpness at `k = 2`, and defines the universal consistent-route semantic read-`k` predicate
`NBP.IsSemanticReadK` with compilation lifts from `BranchingProgram`.

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.queryTrace`,
  `Cslib.BranchingPrograms.BranchingProgram.queryTrace`: computable query trace bridging to
  `BranchingProgram.queryCount` and yielding a `Decidable` instance for
  `BranchingProgram.IsSemanticReadK` on finite types.
* `Cslib.BranchingPrograms.NBP.IsSemanticReadK`: universal consistent-route semantic read-`k`
  predicate for `NBP`.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.isSemanticReadK_one_iff_isReadK_one`:
  unconditional deterministic read-once collapse over arbitrary `ι, α`.
* `Cslib.BranchingPrograms.BranchingProgram.exists_isSemanticReadK_two_not_isReadK_two`:
  `5`-node Boolean sharpness witness separating `IsSemanticReadK 2` from `IsReadK 2`.
* `Cslib.BranchingPrograms.NBP.IsReadK.isSemanticReadK`,
  `Cslib.BranchingPrograms.BranchingProgram.IsAcceptSemanticReadK.toNBP`,
  `Cslib.BranchingPrograms.BranchingProgram.IsSemanticReadK.toNBP`:
  semantic read-`k` lifts into `NBP`.

## Implementation notes

* `Nodes.queryTrace` mirrors `Nodes.evalTime` by structural recursion over `Nodes`, exposing exact
  `stepOf` equations (`Nodes.queryTrace_eq_of_stepOf_sink`, `Nodes.queryTrace_eq_of_stepOf_branch`)
  so upper-bound constructions can reason directly on ranked-graph state transitions compiled via
  `BranchingProgram.Graph.exists_branchingProgram_stepOf`.
* The deterministic `k = 1` collapse factors prefix-walk realizability into a private induction
  (`HasPrefixWalk.nodup_and_exists_input`) over `List.reverseRecOn`, updating each newly queried
  coordinate without disturbing earlier queries on the same prefix.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Computable `queryTrace` and `IsSemanticReadK` API -/

namespace BranchingProgram

variable {ι α : Type*}

/-- Exact ordered list of coordinates queried from node `v` to the reached sink on input `x`. -/
@[expose]
def Nodes.queryTrace (x : ι → α) : {n : ℕ} → Nodes ι α n → Fin n → List ι
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v =>
      Fin.lastCases
        (match step with
          | .sink _ => []
          | .branch i next => i :: Nodes.queryTrace x Q (next (x i)))
        (Nodes.queryTrace x Q) v

/-- Exact ordered list of coordinates queried along the execution path of `P` on input `x`. -/
@[expose]
def queryTrace (P : BranchingProgram ι α) (x : ι → α) : List ι :=
  Nodes.queryTrace x P.nodes P.start

@[simp]
private theorem Nodes.queryTrace_node_castSucc (x : ι → α) {n : ℕ} (Q : Nodes ι α n)
    (step : Step ι α (Fin n)) (u : Fin n) :
    Nodes.queryTrace x (.node Q step) u.castSucc = Nodes.queryTrace x Q u := by
  rw [Nodes.queryTrace.eq_def]
  exact Fin.lastCases_castSucc u

@[simp]
private theorem Nodes.queryTrace_node_last_sink (x : ι → α) {n : ℕ} (Q : Nodes ι α n) (b : Bool) :
    Nodes.queryTrace x (.node Q (.sink b)) (Fin.last n) = [] := by
  simp [Nodes.queryTrace]

@[simp]
private theorem Nodes.queryTrace_node_last_branch (x : ι → α) {n : ℕ} (Q : Nodes ι α n)
    (i : ι) (next : α → Fin n) :
    Nodes.queryTrace x (.node Q (.branch i next)) (Fin.last n) =
      i :: Nodes.queryTrace x Q (next (x i)) := by
  simp [Nodes.queryTrace]

/-- The length of `Nodes.queryTrace x Q v` equals `Q.evalTime x v`. -/
private theorem Nodes.length_queryTrace (x : ι → α) :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n),
      (Nodes.queryTrace x Q v).length = Q.evalTime x v
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.evalTime]
      | branch i next =>
        rw [Nodes.queryTrace_node_last_branch, Nodes.evalTime_node_last_branch, List.length_cons]
        exact congrArg (· + 1) (Nodes.length_queryTrace x Q (next (x i)))
    | cast u =>
      rw [Nodes.queryTrace_node_castSucc, Nodes.evalTime_node_castSucc]
      exact Nodes.length_queryTrace x Q u

@[simp]
theorem length_queryTrace (P : BranchingProgram ι α) (x : ι → α) :
    (P.queryTrace x).length = P.evalTime x :=
  Nodes.length_queryTrace x P.nodes P.start

/-- At a sink node `v`, the query trace is empty. -/
theorem Nodes.queryTrace_eq_of_stepOf_sink {n : ℕ} (Q : Nodes ι α n) (x : ι → α)
    {v : Fin n} {b : Bool} (h : Q.stepOf v = .sink b) : Nodes.queryTrace x Q v = [] := by
  induction Q with
  | empty => exact v.elim0
  | node Q step ih =>
    induction v using Fin.lastCases with
    | last =>
      simp only [Nodes.stepOf, Fin.lastCases_last] at h
      cases step with
      | sink b' => simp
      | branch i next => cases h
    | cast u =>
      simp only [Nodes.stepOf, Fin.lastCases_castSucc] at h
      cases hsu : Q.stepOf u with
      | sink b' =>
        rw [hsu] at h
        cases h
        rw [Nodes.queryTrace_node_castSucc]
        exact ih hsu
      | branch i next =>
        rw [hsu] at h
        cases h

/-- At a branch node `v`, the query trace prepends the queried coordinate and recurses. -/
theorem Nodes.queryTrace_eq_of_stepOf_branch {n : ℕ} (Q : Nodes ι α n) (x : ι → α)
    {v : Fin n} {i : ι} {next : α → Fin n} (h : Q.stepOf v = .branch i next) :
    Nodes.queryTrace x Q v = i :: Nodes.queryTrace x Q (next (x i)) := by
  induction Q with
  | empty => exact v.elim0
  | node Q step ih =>
    induction v using Fin.lastCases with
    | last =>
      simp only [Nodes.stepOf, Fin.lastCases_last] at h
      cases step with
      | sink b => cases h
      | branch i' next' =>
        cases h
        rw [Nodes.queryTrace_node_last_branch, Nodes.queryTrace_node_castSucc]
    | cast u =>
      simp only [Nodes.stepOf, Fin.lastCases_castSucc] at h
      cases hsu : Q.stepOf u with
      | sink b =>
        rw [hsu] at h
        cases h
      | branch i' next' =>
        rw [hsu] at h
        cases h
        rw [Nodes.queryTrace_node_castSucc, Nodes.queryTrace_node_castSucc]
        exact ih hsu

open scoped Classical in
private theorem Nodes.count_queryTrace_eq_card_filter [DecidableEq ι]
    (P : BranchingProgram ι α) (x : ι → α) (i : ι) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.evalTime x v = t →
      (Nodes.queryTrace x P.nodes v).count i =
        ((range t).filter fun s =>
          match P.stepOf (P.iterStep x s v) with
          | .branch j _ => j = i
          | .sink _ => False).card := by
  intro t
  induction t with
  | zero =>
    intro v ht
    cases hst : P.stepOf v with
    | sink b =>
      rw [Nodes.queryTrace_eq_of_stepOf_sink P.nodes x hst]
      simp
    | branch j next =>
      have hbr := Nodes.evalTime_eq_of_stepOf_branch P.nodes x hst
      omega
  | succ t ih =>
    intro v ht
    cases hst : P.stepOf v with
    | sink b =>
      have h0 := Nodes.evalTime_eq_of_stepOf_sink P.nodes x hst
      omega
    | branch j next =>
      -- Decompose `range (t + 1)` into step `0` and the shifted tail `range t`.
      have hbr := Nodes.evalTime_eq_of_stepOf_branch P.nodes x hst
      have ht' : P.nodes.evalTime x (next (x j)) = t := by omega
      rw [Nodes.queryTrace_eq_of_stepOf_branch P.nodes x hst, List.count_cons,
        ih (next (x j)) ht']
      have hrange : range (t + 1) = insert 0 ((range t).image Nat.succ) := by
        ext s
        simp only [mem_range, mem_insert, mem_image]
        cases s with
        | zero => simp
        | succ k => simp
      have h0_not : (0 : ℕ) ∉ (range t).image Nat.succ := by simp
      rw [hrange, filter_insert]
      have h0_step : P.iterStep x 0 v = v := P.iterStep_zero x v
      have himg : ((range t).image Nat.succ).filter (fun s =>
          match P.stepOf (P.iterStep x s v) with
          | .branch j' _ => j' = i
          | .sink _ => False) =
          ((range t).filter fun s =>
            match P.stepOf (P.iterStep x s (next (x j))) with
            | .branch j' _ => j' = i
            | .sink _ => False).image Nat.succ := by
        ext s
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hs⟩
          refine ⟨k, ⟨hk, ?_⟩, rfl⟩
          simpa only [P.iterStep_succ, BranchingProgram.oneStep, hst] using hs
        · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
          refine ⟨⟨k, hk, rfl⟩, ?_⟩
          simpa only [P.iterStep_succ, BranchingProgram.oneStep, hst] using hs
      -- Combine the indicator at step `0` with the inductive tail count.
      rw [himg]
      simp only [h0_step, hst]
      by_cases hji : j = i
      · subst hji
        have hnot : (0 : ℕ) ∉ ((range t).filter fun s =>
            match P.stepOf (P.iterStep x s (next (x j))) with
            | .branch j' _ => j' = j
            | .sink _ => False).image Nat.succ := by
          intro h
          rcases mem_image.mp h with ⟨k, _, hk⟩
          exact absurd hk (Nat.succ_ne_zero k)
        rw [ite_eq_left rfl, card_insert_of_notMem hnot,
          card_image_of_injective _ Nat.succ_injective]
        simp [add_comm]
      · have hbeq : (j == i) = false := beq_false_of_ne hji
        rw [ite_eq_right hji, hbeq, card_image_of_injective _ Nat.succ_injective]
        simp

/-- Multiplicity of coordinate `i` in the computable query trace equals `P.queryCount x i`. -/
@[simp]
theorem count_queryTrace [DecidableEq ι] (P : BranchingProgram ι α) (x : ι → α) (i : ι) :
    (P.queryTrace x).count i = P.queryCount x i :=
  Nodes.count_queryTrace_eq_card_filter P x i (P.evalTime x) P.start rfl

/-- Computable characterization of `BranchingProgram.IsSemanticReadK` via `queryTrace`. -/
theorem isSemanticReadK_iff_count_queryTrace [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) :
    P.IsSemanticReadK k ↔ ∀ (x : ι → α) (i : ι), (P.queryTrace x).count i ≤ k := by
  simp only [IsSemanticReadK, count_queryTrace]

instance [DecidableEq ι] [Fintype ι] [Fintype α] {k : ℕ} (P : BranchingProgram ι α) :
    Decidable (P.IsSemanticReadK k) :=
  decidable_of_iff (∀ (x : ι → α) (i : ι), (P.queryTrace x).count i ≤ k)
    (isSemanticReadK_iff_count_queryTrace k P).symm

theorem IsSemanticReadK.mono {k₁ k₂ : ℕ} {P : BranchingProgram ι α}
    (hk : k₁ ≤ k₂) (h : P.IsSemanticReadK k₁) : P.IsSemanticReadK k₂ :=
  fun x i => (h x i).trans hk

private theorem Nodes.queryTrace_compl (x : ι → α) :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n),
      Nodes.queryTrace x Q.compl v = Nodes.queryTrace x Q v
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.compl, Step.compl]
      | branch i next =>
        simp only [Nodes.compl, Step.compl, Nodes.queryTrace, Fin.lastCases_last]
        exact congrArg (i :: ·) (Nodes.queryTrace_compl x Q (next (x i)))
    | cast u =>
      rw [Nodes.compl, Nodes.queryTrace_node_castSucc, Nodes.queryTrace_node_castSucc]
      exact Nodes.queryTrace_compl x Q u

@[simp]
theorem isSemanticReadK_compl_iff (k : ℕ) (P : BranchingProgram ι α) :
    P.compl.IsSemanticReadK k ↔ P.IsSemanticReadK k := by
  classical
  simp only [isSemanticReadK_iff_count_queryTrace, queryTrace, compl, Nodes.queryTrace_compl]

/-- The query trace on input `x` lifts to a syntactic sink walk from `v`. -/
theorem Nodes.hasSinkWalk_queryTrace (x : ι → α) :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n),
      Nodes.HasSinkWalk Q v ((Nodes.queryTrace x Q v).map fun i => (i, x i))
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.HasSinkWalk]
      | branch i next =>
        simp only [Nodes.queryTrace, Nodes.HasSinkWalk, Fin.lastCases_last, List.map_cons]
        exact ⟨x i, _, rfl, Nodes.hasSinkWalk_queryTrace x Q (next (x i))⟩
    | cast u =>
      cases step <;>
        simpa [Nodes.queryTrace, Nodes.HasSinkWalk] using Nodes.hasSinkWalk_queryTrace x Q u

/-- Every syntactic read-`k` deterministic program is semantically read-`k`. -/
theorem IsReadK.isSemanticReadK [DecidableEq ι] {k : ℕ} {P : BranchingProgram ι α}
    (h : P.IsReadK k) : P.IsSemanticReadK k := by
  rw [isSemanticReadK_iff_count_queryTrace]
  intro x i
  have hw := Nodes.hasSinkWalk_queryTrace x P.nodes P.start
  have hc := h _ hw i
  have hmap : (((Nodes.queryTrace x P.nodes P.start).map fun j => (j, x j)).map Prod.fst) =
      Nodes.queryTrace x P.nodes P.start := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at hc
  exact hc

private theorem list_length_eq_sum_count [DecidableEq ι] [Fintype ι] (l : List ι) :
    l.length = ∑ i : ι, l.count i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, ih]
    have hstep : ∀ i : ι, (a :: t).count i = t.count i + if a = i then 1 else 0 := fun i => by
      by_cases h : a = i
      · subst h
        simp [List.count_cons_self]
      · simp [h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Evaluation time on input `x` equals the sum of per-coordinate multiplicities in
`P.queryTrace x`. -/
theorem evalTime_eq_sum_count_queryTrace [DecidableEq ι] [Fintype ι]
    (P : BranchingProgram ι α) (x : ι → α) :
    P.evalTime x = ∑ i : ι, (P.queryTrace x).count i := by
  rw [← length_queryTrace, list_length_eq_sum_count]

/-- Every semantic read-`k` program on a finite index set `ι` runs in time `≤ k * |ι|`. -/
theorem IsSemanticReadK.runsInTime [Fintype ι] {k : ℕ}
    {P : BranchingProgram ι α} (h : P.IsSemanticReadK k) :
    P.RunsInTime (k * Fintype.card ι) := by
  classical
  have h' := (isSemanticReadK_iff_count_queryTrace k P).mp h
  intro x
  rw [evalTime_eq_sum_count_queryTrace]
  calc ∑ i : ι, (P.queryTrace x).count i
      ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => h' x i
    _ = k * Fintype.card ι := by simp [Nat.mul_comm]

/-! ### Unconditional deterministic read-once collapse and `k = 2` sharpness -/

/-- Step-based characterization of `Nodes.HasSinkWalk`. -/
theorem Nodes.hasSinkWalk_iff_stepOf :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n) (l : List (ι × α)),
      Nodes.HasSinkWalk Q v l ↔
        match Q.stepOf v with
        | .sink _ => l = []
        | .branch i next => ∃ a l', l = (i, a) :: l' ∧ Nodes.HasSinkWalk Q (next a) l'
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node Q step, v, l => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;> simp [Nodes.HasSinkWalk, Nodes.stepOf]
    | cast u =>
      have ih := Nodes.hasSinkWalk_iff_stepOf Q u l
      cases step with
      | sink b =>
        simp only [Nodes.HasSinkWalk, Nodes.stepOf, Fin.lastCases_castSucc]
        rw [ih]
        cases Q.stepOf u <;> simp
      | branch i next =>
        simp only [Nodes.HasSinkWalk, Nodes.stepOf, Fin.lastCases_castSucc]
        rw [ih]
        cases Q.stepOf u <;> simp

private inductive HasPrefixWalk (P : BranchingProgram ι α) :
    Fin P.size → Fin P.size → List (ι × α) → Prop
  | nil (u : Fin P.size) : HasPrefixWalk P u u []
  | cons {u w v : Fin P.size} {i : ι} {next : α → Fin P.size} (a : α) {l : List (ι × α)} :
      P.stepOf u = .branch i next → next a = w → HasPrefixWalk P w v l →
        HasPrefixWalk P u v ((i, a) :: l)

private theorem HasPrefixWalk.snoc {P : BranchingProgram ι α} {u v w : Fin P.size}
    {l : List (ι × α)} {i : ι} {next : α → Fin P.size} (a : α)
    (hpref : HasPrefixWalk P u v l) (hstep : P.stepOf v = .branch i next) (hnext : next a = w) :
    HasPrefixWalk P u w (l ++ [(i, a)]) := by
  induction hpref with
  | nil u =>
    exact HasPrefixWalk.cons a hstep hnext (HasPrefixWalk.nil w)
  | cons b hst hnx _ ih =>
    exact HasPrefixWalk.cons b hst hnx (ih hstep)

private theorem exists_prefixWalk_of_hasSinkWalk (P : BranchingProgram ι α) :
    ∀ {l : List (ι × α)} {u : Fin P.size},
      Nodes.HasSinkWalk P.nodes u l → ∃ v, HasPrefixWalk P u v l
  | [], u, _ => ⟨u, HasPrefixWalk.nil u⟩
  | (i, a) :: l', u, h => by
    have hst := (Nodes.hasSinkWalk_iff_stepOf P.nodes u ((i, a) :: l')).mp h
    cases hu : P.nodes.stepOf u with
    | sink b =>
      rw [hu] at hst
      cases hst
    | branch i' next =>
      rw [hu] at hst
      rcases hst with ⟨a', l'', heq, hrest⟩
      cases heq
      obtain ⟨v, hv⟩ := exists_prefixWalk_of_hasSinkWalk P hrest
      exact ⟨v, HasPrefixWalk.cons a hu rfl hv⟩

private theorem hasPrefixWalk_append_iff {P : BranchingProgram ι α} {u w : Fin P.size}
    {l : List (ι × α)} {p : ι × α} :
    HasPrefixWalk P u w (l ++ [p]) ↔
      ∃ (v : Fin P.size) (next : α → Fin P.size),
        HasPrefixWalk P u v l ∧ P.stepOf v = .branch p.fst next ∧ next p.snd = w := by
  constructor
  · intro h
    induction l generalizing u with
    | nil =>
      cases h with
      | cons a hst hnx hrest =>
        cases hrest
        exact ⟨u, _, HasPrefixWalk.nil u, hst, hnx⟩
    | cons q l ih =>
      cases h with
      | cons a hst hnx hrest =>
        obtain ⟨v, next, hpref, hstv, hnxv⟩ := ih hrest
        exact ⟨v, next, HasPrefixWalk.cons a hst hnx hpref, hstv, hnxv⟩
  · rintro ⟨v, next, hpref, hstv, hnxv⟩
    exact hpref.snoc p.snd hstv hnxv

private theorem queryTrace_eq_prefix_append {P : BranchingProgram ι α} {u v : Fin P.size}
    {l : List (ι × α)} (x : ι → α) (hpref : HasPrefixWalk P u v l)
    (hmatch : ∀ p ∈ l, x p.fst = p.snd) :
    Nodes.queryTrace x P.nodes u = l.map Prod.fst ++ Nodes.queryTrace x P.nodes v := by
  induction hpref with
  | nil u => simp
  | @cons u w v i next a l hst hnx _ ih =>
    have hxi : x i = a := hmatch (i, a) (List.mem_cons_self ..)
    have htr := Nodes.queryTrace_eq_of_stepOf_branch P.nodes x hst
    rw [htr, hxi, hnx, List.map_cons, List.cons_append]
    exact congrArg (i :: ·) (ih fun p hp => hmatch p (List.mem_cons_of_mem _ hp))

/-- Every prefix walk from `P.start` in a semantically read-once deterministic program queries
pairwise distinct coordinates and is realized by some input `x : ι → α`. -/
private theorem HasPrefixWalk.nodup_and_exists_input
    {P : BranchingProgram ι α} (a₀ : α) (hsem : P.IsSemanticReadK 1)
    {pref : List (ι × α)} {v : Fin P.size} (hwalk : HasPrefixWalk P P.start v pref) :
    (pref.map Prod.fst).Nodup ∧ ∃ x : ι → α, ∀ p ∈ pref, x p.fst = p.snd := by
  classical
  have hnodup_tr : ∀ x : ι → α, (P.queryTrace x).Nodup := fun x =>
    List.nodup_iff_count_le_one.mpr ((isSemanticReadK_iff_count_queryTrace 1 P).mp hsem x)
  induction pref using List.reverseRecOn generalizing v with
  | nil =>
    exact ⟨List.nodup_nil, fun _ => a₀, fun _ hp => (List.not_mem_nil hp).elim⟩
  | append_singleton pref' q ih =>
    obtain ⟨u, next, hpref', hstu, hnxu⟩ := hasPrefixWalk_append_iff.mp hwalk
    obtain ⟨_, x, hx⟩ := ih hpref'
    -- The realizing input `x` for `pref'` reaches `u`, so `q.fst` is appended to its query trace.
    have htr : P.queryTrace x = pref'.map Prod.fst ++ Nodes.queryTrace x P.nodes u :=
      queryTrace_eq_prefix_append x hpref' hx
    have htru : Nodes.queryTrace x P.nodes u =
        q.fst :: Nodes.queryTrace x P.nodes (next (x q.fst)) :=
      Nodes.queryTrace_eq_of_stepOf_branch P.nodes x hstu
    have hsub : pref'.map Prod.fst ++ [q.fst] <+: P.queryTrace x := by
      rw [htr, htru]
      exact ⟨Nodes.queryTrace x P.nodes (next (x q.fst)), by simp⟩
    have hnd : (pref'.map Prod.fst ++ [q.fst]).Nodup :=
      (hnodup_tr x).sublist hsub.sublist
    have hnotmem : q.fst ∉ pref'.map Prod.fst := by
      rw [List.nodup_append] at hnd
      intro hmem
      exact hnd.right.right q.fst hmem q.fst (List.mem_singleton_self _) rfl
    -- Update `x` at the fresh coordinate `q.fst` to realize the extended prefix walk.
    refine ⟨by simpa [List.map_append] using hnd, Function.update x q.fst q.snd, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp' | hq
    · have hne : p.fst ≠ q.fst := fun heq =>
        hnotmem (heq ▸ List.mem_map_of_mem (f := Prod.fst) hp')
      rw [Function.update_of_ne hne]
      exact hx p hp'
    · rw [List.mem_singleton.mp hq, Function.update_self]

/-- **Unconditional deterministic read-once collapse** (after Wegener 2000): for arbitrary index
type `ι` (`[DecidableEq ι]`) and arbitrary alphabet `α`, a deterministic branching program is
semantically read-once on all inputs if and only if it is syntactically read-once on every
directed walk from `P.start` to any sink. -/
theorem isSemanticReadK_one_iff_isReadK_one [DecidableEq ι] (P : BranchingProgram ι α) :
    P.IsSemanticReadK 1 ↔ P.IsReadK 1 := by
  refine ⟨fun hsem => ?_, fun hread => hread.isSemanticReadK⟩
  intro l hl
  cases l with
  | nil =>
    intro i
    simp
  | cons p₀ l₀ =>
    obtain ⟨v, hwalk⟩ := exists_prefixWalk_of_hasSinkWalk P hl
    have hnd := (HasPrefixWalk.nodup_and_exists_input p₀.snd hsem hwalk).left
    exact fun i => List.nodup_iff_count_le_one.mp hnd i

/-- Sharpness of `k = 1` in `isSemanticReadK_one_iff_isReadK_one`: a `5`-node Boolean program on
`Fin 1` is semantically read-twice on all inputs yet violates syntactic `IsReadK 2`. -/
theorem exists_isSemanticReadK_two_not_isReadK_two :
    ∃ P : BranchingProgram (Fin 1) Bool,
      P.size = 5 ∧ P.IsSemanticReadK 2 ∧ ¬ P.IsReadK 2 ∧ P.IsReadK 3 := by
  let q0 : Nodes (Fin 1) Bool 0 := .empty
  let q1 : Nodes (Fin 1) Bool 1 := .node q0 (.sink false)
  let q2 : Nodes (Fin 1) Bool 2 := .node q1 (.sink true)
  let q3 : Nodes (Fin 1) Bool 3 :=
    .node q2 (.branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  let q4 : Nodes (Fin 1) Bool 4 :=
    .node q3 (.branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨2, by omega⟩)
  let q5 : Nodes (Fin 1) Bool 5 :=
    .node q4 (.branch 0 fun b => if b then ⟨3, by omega⟩ else ⟨0, by omega⟩)
  let P : BranchingProgram (Fin 1) Bool := ⟨q5, ⟨4, by omega⟩⟩
  refine ⟨P, rfl, ?_, ?_, ?_⟩
  · -- On `x 0 = false`, `P` queries `0` once; on `x 0 = true`, `P` queries `0` twice.
    rw [isSemanticReadK_iff_count_queryTrace]
    intro x i
    fin_cases i
    cases hx : x 0
    · have htr : P.queryTrace x = [0] := by
        change 0 :: Nodes.queryTrace x q4 (if x 0 then ⟨3, by omega⟩ else ⟨0, by omega⟩) = [0]
        rw [hx]
        rfl
      rw [htr]
      decide
    · have htr : P.queryTrace x = [0, 0] := by
        change 0 :: Nodes.queryTrace x q4 (if x 0 then ⟨3, by omega⟩ else ⟨0, by omega⟩) = [0, 0]
        rw [hx]
        change 0 :: 0 :: Nodes.queryTrace x q3 (if x 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩) =
          [0, 0]
        rw [hx]
        rfl
      rw [htr]
      decide
  · -- The inconsistent syntactic walk `(0, true), (0, false), (0, false)` queries `0` three times.
    intro hread
    have hw : P.HasSinkWalk [(0, true), (0, false), (0, false)] := by
      refine ⟨true, [(0, false), (0, false)], rfl, ?_⟩
      refine ⟨false, [(0, false)], rfl, ?_⟩
      refine ⟨false, [], rfl, rfl⟩
    have hc := hread _ hw 0
    simp at hc
  · -- Every syntactic walk has length at most `3`, so `P` is syntactically read-`3`.
    intro l hl i
    fin_cases i
    rcases hl with ⟨a1, l1, rfl, h1⟩
    cases a1
    · change l1 = [] at h1
      subst h1
      simp
    · rcases h1 with ⟨a2, l2, rfl, h2⟩
      cases a2
      · rcases h2 with ⟨a3, l3, rfl, h3⟩
        cases a3
        · change l3 = [] at h3
          subst h3
          simp
        · change l3 = [] at h3
          subst h3
          simp
      · change l2 = [] at h2
        subst h2
        simp

end BranchingProgram

/-! ### Nondeterministic semantic read-`k` and compilation lifts -/

section NBPSemanticReadK

variable {ι α : Type*}

/-- A nondeterministic branching program is *semantically read-`k`-times* when every consistent
source-to-target route queries each coordinate at most `k` times (after Jukna 1995, 2012). -/
@[expose]
def NBP.IsSemanticReadK [DecidableEq ι] (k : ℕ) {n : ℕ}
    (P : NBP ι α n) : Prop :=
  ∀ (x : ι → α) (l : List (ι × α)), l ∈ P.routes →
    (∀ p ∈ l, x p.fst = p.snd) → ∀ i : ι, (l.map Prod.fst).count i ≤ k

theorem NBP.IsReadK.isSemanticReadK [DecidableEq ι] {k n : ℕ}
    {P : NBP ι α n} (h : P.IsReadK k) : P.IsSemanticReadK k :=
  fun _ l hl _ => h l hl

/-- An active walk stays active on any input agreeing with `x` on the walk's tested coordinates. -/
theorem NBP.Walk.active_of_eq_on [DecidableEq α] {n : ℕ}
    {P : NBP ι α n} {u v : Fin n} (π : NBP.Walk P u v) {x y : ι → α}
    (heq : ∀ i ∈ π.tests.map Prod.fst, x i = y i) (hact : π.Active x) : π.Active y := by
  rw [NBP.Walk.active_iff_all_tests] at hact ⊢
  rw [List.all_eq_true] at hact ⊢
  intro p hp
  have hpx := hact p hp
  have hmem : p.fst ∈ π.tests.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
  rw [← heq p.fst hmem]
  exact hpx

private theorem eval_and_eq_queryTrace_of_mem_tests_toNBP [Fintype α] :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι α n) (x : ι → α) (v : Fin n)
      {l : List (ι × α)}, l ∈ Q.toNBP.tests v.succ → (∀ p ∈ l, x p.fst = p.snd) →
        Q.eval x v = true ∧
          l = (BranchingProgram.Nodes.queryTrace x Q v).map fun i => (i, x i)
  | 0, .empty, _, v, _, _, _ => v.elim0
  | n + 1, .node Q step, x, v, l, hl, hcons => by
    induction v using Fin.lastCases with
    | last =>
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
      rw [BranchingProgram.Nodes.toNBP, hlast, NBP.tests_node_last, List.mem_flatMap] at hl
      rcases hl with ⟨w, hw_mem, hl_mem⟩
      cases step with
      | sink b =>
        cases b with
        | false => simp [BranchingProgram.Step.wires] at hw_mem
        | true =>
          simp only [BranchingProgram.Step.wires, List.mem_singleton] at hw_mem
          subst hw_mem
          have hzero : ∀ {m : ℕ} (R : BranchingProgram.Nodes ι α m), R.toNBP.tests 0 = [[]] := by
            intro m R
            induction R with
            | empty => rfl
            | node R _ ih => exact (NBP.tests_node_castSucc R.toNBP _ 0).trans ih
          rw [hzero Q] at hl_mem
          simp only [Option.toList, List.nil_append, List.map_cons, List.map_nil,
            List.mem_singleton] at hl_mem
          subst hl_mem
          simp [BranchingProgram.Nodes.eval]
      | branch i next =>
        simp only [BranchingProgram.Step.wires, List.mem_map] at hw_mem
        rcases hw_mem with ⟨a, _, rfl⟩
        simp only [Option.toList, List.singleton_append, List.mem_map] at hl_mem
        rcases hl_mem with ⟨t, ht_mem, rfl⟩
        have hax : x i = a := hcons (i, a) (List.mem_cons_self ..)
        subst hax
        have hcons_t : ∀ p ∈ t, x p.fst = p.snd := fun p hp =>
          hcons p (List.mem_cons_of_mem _ hp)
        obtain ⟨hev, ht_eq⟩ :=
          eval_and_eq_queryTrace_of_mem_tests_toNBP Q x (next (x i)) ht_mem hcons_t
        simp only [BranchingProgram.Nodes.eval, Fin.lastCases_last]
        rw [BranchingProgram.Nodes.queryTrace_node_last_branch, List.map_cons]
        exact ⟨hev, congrArg ((i, x i) :: ·) ht_eq⟩
    | cast u =>
      rw [BranchingProgram.Nodes.toNBP, Fin.succ_castSucc, NBP.tests_node_castSucc] at hl
      obtain ⟨hev, hl_eq⟩ := eval_and_eq_queryTrace_of_mem_tests_toNBP Q x u hl hcons
      simp only [BranchingProgram.Nodes.eval, Fin.lastCases_castSucc]
      rw [BranchingProgram.Nodes.queryTrace_node_castSucc]
      exact ⟨hev, hl_eq⟩

private theorem toNBP_isSemanticReadK_of_accepting [DecidableEq ι] [Fintype α]
    {k : ℕ} {P : BranchingProgram ι α}
    (h : ∀ x : ι → α, P.eval x = true → ∀ i : ι, (P.queryTrace x).count i ≤ k) :
    P.toNBP.IsSemanticReadK k := by
  intro x l hl hcons i
  rw [BranchingProgram.toNBP, NBP.routes] at hl
  simp only [List.flatMap_singleton, Option.toList, List.nil_append, List.map_id'] at hl
  obtain ⟨hev, rfl⟩ := eval_and_eq_queryTrace_of_mem_tests_toNBP P.nodes x P.start hl hcons
  have hmap : (((BranchingProgram.Nodes.queryTrace x P.nodes P.start).map
      fun j => (j, x j)).map Prod.fst) = P.queryTrace x := by
    simp [BranchingProgram.queryTrace, List.map_map, Function.comp_def]
  rw [hmap]
  exact h x hev i

theorem BranchingProgram.IsAcceptSemanticReadK.toNBP [DecidableEq ι] [Fintype α]
    {k : ℕ} {P : BranchingProgram ι α} (h : P.IsAcceptSemanticReadK k) :
    P.toNBP.IsSemanticReadK k :=
  toNBP_isSemanticReadK_of_accepting fun x hx i => by
    rw [P.count_queryTrace x i]
    exact h x hx i

theorem BranchingProgram.IsSemanticReadK.toNBP [DecidableEq ι] [Fintype α]
    {k : ℕ} {P : BranchingProgram ι α} (h : P.IsSemanticReadK k) :
    P.toNBP.IsSemanticReadK k :=
  toNBP_isSemanticReadK_of_accepting fun x _ i =>
    (BranchingProgram.isSemanticReadK_iff_count_queryTrace k P).mp h x i

end NBPSemanticReadK

end Cslib.BranchingPrograms
