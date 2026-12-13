/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages
public import CslibFrontier.Computability.Distributed.ByzantineGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Purified `OM(t)` consensus over internally vertex-disjoint paths

Given a routing table `routes : DisjointPaths G (2 * t + 1)` of `2t + 1` simple paths with
pairwise disjoint internal vertices between every pair of distinct processes in `G : SimpleGraph P`,
`purifiedOM t routes` simulates `t + 1` virtual rounds of `Cslib.Distributed.Byzantine.om` across
epochs of `epochLen P = max 1 (|P| - 1)` physical synchronous rounds (after [Dolev][Dolev1982], §2
Theorem 1, p. 19; [Lamport, Shostak and Pease][LamportShostakPease1982], §3 Theorem 1, p. 390),
solving Boolean Byzantine agreement whenever `3t < |P|` (`solvesByzantineAgreement_purifiedOM`).

## Main definitions

* `Cslib.Distributed.ByzantineGraph.DisjointPaths`: routing system of `k` simple paths with
  pairwise disjoint internal vertices between every pair of distinct processes in `G`.
* `Cslib.Distributed.ByzantineGraph.epochLen`: physical round length `max 1 (|P| - 1)` of one
  multi-hop relay epoch.
* `Cslib.Distributed.ByzantineGraph.PurifiedOMState`: process state in `purifiedOM` (`omTree` and
  walk-forwarding buffer `buf`).
* `Cslib.Distributed.ByzantineGraph.purifiedOM`: synchronous `OM(t)` over `2t + 1` internally
  vertex-disjoint paths.

## Main results

* `Cslib.Distributed.ByzantineGraph.epochLen_pos`: `0 < epochLen P`.
* `Cslib.Distributed.ByzantineGraph.solvesByzantineAgreement_purifiedOM`: `purifiedOM t routes`
  solves Boolean Byzantine agreement against `t` faults among `|P| > 3t` processes in any
  `R ≥ (t + 1) * epochLen P` rounds.

## References

* [D. Dolev, *The Byzantine generals strike again*][Dolev1982], §2 (Theorem 1, p. 19)
* [L. Lamport, R. Shostak, M. Pease, *The Byzantine generals problem*][LamportShostakPease1982], §3
  (Theorem 1, p. 390)
-/

public section

namespace Cslib.Distributed.ByzantineGraph

open Cslib.BitString

/-! ### Purified `OM(t)` along `2t + 1` internally vertex-disjoint paths -/

/-- A routing system of `k` simple paths in `G` with pairwise disjoint internal vertices between
every ordered pair of distinct vertices. Because `SimpleGraph.InternallyDisjoint` constrains only
vertices strictly outside `{u, v}`, non-adjacent pairs have `k` distinct paths
(`SimpleGraph.injective_of_internallyDisjoint_of_not_adj`), whereas adjacent pairs `u — v` may
repeat the direct edge `[u, v]` (which has no internal vertices to corrupt, and why
`k < Fintype.card P` appears explicitly alongside `Nonempty (DisjointPaths G k)` in
`isVertexConnected_iff_card_gt_and_nonempty_disjointPaths`). -/
structure DisjointPaths {P : Type*} (G : SimpleGraph P) (k : ℕ) where
  /-- `path u v huv m`: the `m`-th path from `u` to `v`. -/
  path : ∀ u v : P, u ≠ v → Fin k → G.Walk u v
  /-- Every routed walk is a simple path. -/
  isPath : ∀ u v (huv : u ≠ v) m, (path u v huv m).IsPath
  /-- For each distinct pair `u ≠ v`, the `k` paths share no internal vertices. -/
  internallyDisjoint : ∀ u v (huv : u ≠ v), SimpleGraph.InternallyDisjoint (path u v huv)

/-- Number of physical synchronous rounds in one multi-hop forwarding epoch on `P`:
`max 1 (Fintype.card P - 1)`, which is positive and bounds the length of every simple path in `G`.
-/
@[expose] def epochLen (P : Type*) [Fintype P] : ℕ :=
  max 1 (Fintype.card P - 1)

theorem epochLen_pos (P : Type*) [Fintype P] : 0 < epochLen P :=
  lt_max_of_lt_left Nat.zero_lt_one

private theorem walk_length_le_epochLen {P : Type*} [Fintype P] {G : SimpleGraph P} {u v : P}
    {w : G.Walk u v} (hw : w.IsPath) : w.length ≤ epochLen P := by
  have hnd := hw.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support] at hnd
  unfold epochLen
  omega

/-- Local state of a process in `purifiedOM`: its simulated complete-graph `OM(t)` relay tree
`omTree`, paired with the current epoch's multi-hop walk-forwarding buffer `buf`. -/
structure PurifiedOMState (P : Type*) where
  /-- Simulated `OM(t)` tree (`List P → Bool`). -/
  omTree : List P → Bool
  /-- Current epoch's forwarding buffer (`List P → List P → Bool`), indexed by `w.support.tail`. -/
  buf : List P → List P → Bool

/-- Forwarding buffer exposed by `s` at physical epoch step `step`: at `step = 0`, processes
broadcast `s.omTree` rather than `s.buf`. -/
@[expose] def PurifiedOMState.activeBuf {P : Type*} (s : PurifiedOMState P) (step : ℕ) :
    List P → List P → Bool :=
  if step = 0 then fun _ => s.omTree else s.buf

/-- Synchronous `OM(t)` simulated on `G` along `2t + 1` pairwise internally vertex-disjoint paths
([Dolev1982]; [LamportShostakPease1982]).

Each virtual round `v` of `Cslib.Distributed.Byzantine.om` runs across an epoch of
`L = epochLen P` physical rounds:
* During steps `0, …, L - 1` of epoch `v`, processes forward tree snapshots along simple walks of
  `G`, writing `j :: w` at step `w.length` from neighbour `j`.
* At the final physical step (`step + 1 = L`) of epoch `v`, each process `i` reconstructs the tree
  of every other process `u ≠ i` by pointwise `strictMajorityOn` across the `2t + 1` paths
  `routes.path i u`, and updates the depth-`(v + 1)` entries `u :: τ` (`τ.length = v`) of `omTree`.
* The decision is the strict majority over all commanders `c` of
  `Byzantine.omResolve i s.omTree t [c]`.
-/
@[expose] def purifiedOM {P : Type*} [Fintype P] [DecidableEq P] {G : SimpleGraph P}
    [DecidableRel G.Adj] (t : ℕ) (routes : DisjointPaths G (2 * t + 1)) :
    GraphProtocol G (PurifiedOMState P) (List P → List P → Bool) where
  init _ b := { omTree := fun _ => b, buf := fun _ _ => b }
  send r _ s _ _ := s.activeBuf (r % epochLen P)
  update r i s msg :=
    let L := epochLen P
    let v := r / L
    let step := r % L
    let cur : List P → List P → Bool := s.activeBuf step
    let nextBuf : List P → List P → Bool := fun
      | [], τ => cur [] τ
      | j :: w, τ =>
        if w.length = step then
          if hji : G.Adj j i then msg j hji w τ else cur (j :: w) τ
        else cur (j :: w) τ
    let nextTree : List P → Bool :=
      if step + 1 = L then fun
        | [] => s.omTree []
        | u :: τ =>
          if τ.length = v then
            if hu : u = i then s.omTree τ
            else strictMajorityOn Finset.univ fun m =>
              nextBuf (routes.path i u (Ne.symm hu) m).support.tail τ
          else s.omTree (u :: τ)
      else s.omTree
    { omTree := nextTree, buf := nextBuf }
  output i s := strictMajorityOn Finset.univ fun c => Byzantine.omResolve i s.omTree t [c]

private theorem epoch_add_mod {P : Type*} [Fintype P] {v s : ℕ} (hs : s < epochLen P) :
    (v * epochLen P + s) % epochLen P = s := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

private theorem epoch_add_div {P : Type*} [Fintype P] {v s : ℕ} (hs : s < epochLen P) :
    (v * epochLen P + s) / epochLen P = v := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (epochLen_pos P), Nat.div_eq_of_lt hs, zero_add]

section PurifiedOMProof

variable {P : Type*} [Fintype P] [DecidableEq P] {G : SimpleGraph P} [DecidableRel G.Adj]
  {t : ℕ} (routes : DisjointPaths G (2 * t + 1)) (F : Finset P)
  (adv : ℕ → ∀ j i : P, G.Adj j i → List P → List P → Bool) (x : P → Bool)

private theorem purifiedOM_state_succ_omTree (r : ℕ) (i : P) :
    ((purifiedOM t routes).state F adv x (r + 1) i).omTree =
      if r % epochLen P + 1 = epochLen P then fun
        | [] => ((purifiedOM t routes).state F adv x r i).omTree []
        | u :: τ =>
          if τ.length = r / epochLen P then
            if hu : u = i then ((purifiedOM t routes).state F adv x r i).omTree τ
            else strictMajorityOn Finset.univ fun m =>
              ((purifiedOM t routes).state F adv x (r + 1) i).buf
                (routes.path i u (Ne.symm hu) m).support.tail τ
          else ((purifiedOM t routes).state F adv x r i).omTree (u :: τ)
      else ((purifiedOM t routes).state F adv x r i).omTree := rfl

private theorem purifiedOM_state_succ_buf_nil (r : ℕ) (i : P) :
    ((purifiedOM t routes).state F adv x (r + 1) i).buf [] =
      (((purifiedOM t routes).state F adv x r i).activeBuf (r % epochLen P)) [] := rfl

private theorem purifiedOM_state_succ_buf_cons (r : ℕ) (i j : P) (w τ : List P) :
    ((purifiedOM t routes).state F adv x (r + 1) i).buf (j :: w) τ =
      let cur := ((purifiedOM t routes).state F adv x r i).activeBuf (r % epochLen P)
      if w.length = r % epochLen P then
        if hji : G.Adj j i then
          (if j ∈ F then adv r j i hji
           else ((purifiedOM t routes).state F adv x r j).activeBuf (r % epochLen P)) w τ
        else cur (j :: w) τ
      else cur (j :: w) τ := rfl

private theorem purifiedOM_omTree_nil (i : P) :
    ∀ r, ((purifiedOM t routes).state F adv x r i).omTree [] = x i
  | 0 => rfl
  | r + 1 => by
    rw [purifiedOM_state_succ_omTree]
    split_ifs <;> exact purifiedOM_omTree_nil i r

private theorem purifiedOM_omTree_epoch_offset (v : ℕ) (i : P) :
    ∀ {s : ℕ}, s < epochLen P →
      ((purifiedOM t routes).state F adv x (v * epochLen P + s) i).omTree =
        ((purifiedOM t routes).state F adv x (v * epochLen P) i).omTree
  | 0, _ => rfl
  | s + 1, hs => by
    have hs' : s < epochLen P := by omega
    rw [← Nat.add_assoc, purifiedOM_state_succ_omTree,
      ite_eq_right (by rw [epoch_add_mod hs']; omega)]
    exact purifiedOM_omTree_epoch_offset v i hs'

private def curBuf (v s : ℕ) (i : P) : List P → List P → Bool :=
  ((purifiedOM t routes).state F adv x (v * epochLen P + s) i).activeBuf s

private theorem curBuf_succ {v s : ℕ} (i : P) :
    curBuf routes F adv x v (s + 1) i =
      ((purifiedOM t routes).state F adv x ((v * epochLen P + s) + 1) i).buf := by
  unfold curBuf PurifiedOMState.activeBuf
  rw [ite_eq_right (Nat.succ_ne_zero s), ← Nat.add_assoc]

/-- The buffer `purifiedOM` reads at step `s < epochLen P` of epoch `v` is `curBuf v s`. -/
private theorem cur_eq_curBuf {v s : ℕ} (hs : s < epochLen P) (i : P) :
    ((purifiedOM t routes).state F adv x (v * epochLen P + s) i).activeBuf
        ((v * epochLen P + s) % epochLen P) =
      curBuf routes F adv x v s i := by
  rw [curBuf, epoch_add_mod hs]

private theorem curBuf_succ_nil {v s : ℕ} (hs : s < epochLen P) (i : P) :
    curBuf routes F adv x v (s + 1) i [] = curBuf routes F adv x v s i [] := by
  rw [curBuf_succ, purifiedOM_state_succ_buf_nil, cur_eq_curBuf routes F adv x hs]

private theorem curBuf_succ_cons_ne {v s : ℕ} (hs : s < epochLen P) (i j : P) {w : List P}
    (hw : w.length ≠ s) (τ : List P) :
    curBuf routes F adv x v (s + 1) i (j :: w) τ =
      curBuf routes F adv x v s i (j :: w) τ := by
  rw [curBuf_succ, purifiedOM_state_succ_buf_cons]
  dsimp only
  rw [cur_eq_curBuf routes F adv x hs i, epoch_add_mod hs, ite_eq_right hw]

private theorem curBuf_succ_cons_eq {v s : ℕ} (hs : s < epochLen P) (i : P) {j : P}
    (hji : G.Adj j i) (hj : j ∉ F) {w : List P} (hw : w.length = s) (τ : List P) :
    curBuf routes F adv x v (s + 1) i (j :: w) τ = curBuf routes F adv x v s j w τ := by
  rw [curBuf_succ, purifiedOM_state_succ_buf_cons]
  dsimp only
  rw [cur_eq_curBuf routes F adv x hs j, epoch_add_mod hs, ite_eq_left hw,
    dite_eq_left_of_eq_true (eq_true hji), ite_eq_right hj]

private theorem curBuf_freeze (v : ℕ) (i : P) (w : List P) :
    ∀ {s d : ℕ}, w.length ≤ s → s + d ≤ epochLen P →
      curBuf routes F adv x v (s + d) i w = curBuf routes F adv x v s i w
  | s, 0, _, _ => rfl
  | s, d + 1, hws, hsd => by
    rw [← Nat.add_assoc]
    have hstep : curBuf routes F adv x v ((s + d) + 1) i w =
        curBuf routes F adv x v (s + d) i w := match w with
      | [] => curBuf_succ_nil routes F adv x (by omega) i
      | j :: w' => funext (curBuf_succ_cons_ne routes F adv x (by omega) i j
          (by simp only [List.length_cons] at hws; omega))
    exact hstep.trans (curBuf_freeze v i w hws (by omega))

private theorem curBuf_walk (v : ℕ) :
    ∀ {i u : P} (W : G.Walk i u), W.length ≤ epochLen P → (∀ z ∈ W.support, z ∉ F) →
      curBuf routes F adv x v W.length i W.support.tail =
        ((purifiedOM t routes).state F adv x (v * epochLen P) u).omTree
  | _, _, .nil, _, _ => rfl
  | i, u, @SimpleGraph.Walk.cons _ _ _ j _ hij W', hlen, hsupp => by
    have hlen' : W'.length < epochLen P := Nat.lt_of_succ_le hlen
    have htail : (SimpleGraph.Walk.cons hij W').support.tail = j :: W'.support.tail := by
      cases W' <;> rfl
    rw [htail, SimpleGraph.Walk.length_cons]
    funext τ
    exact (curBuf_succ_cons_eq routes F adv x hlen' i hij.symm
      (hsupp j (List.mem_cons_of_mem _ W'.start_mem_support))
      (by simp [SimpleGraph.Walk.length_support]) τ).trans
      (congrFun (curBuf_walk v W' hlen'.le fun z hz => hsupp z (List.mem_cons_of_mem _ hz)) τ)

private theorem curBuf_epochLen_walk (v : ℕ) {i u : P} {W : G.Walk i u} (hW : W.IsPath)
    (hsupp : ∀ z ∈ W.support, z ∉ F) :
    curBuf routes F adv x v (epochLen P) i W.support.tail =
      ((purifiedOM t routes).state F adv x (v * epochLen P) u).omTree := by
  have hlen := walk_length_le_epochLen hW
  have htail_le : W.support.tail.length ≤ W.length := by simp [SimpleGraph.Walk.length_support]
  have hfr := curBuf_freeze routes F adv x v i W.support.tail htail_le (Nat.add_sub_of_le hlen).le
  rw [Nat.add_sub_of_le hlen] at hfr
  exact hfr.trans (curBuf_walk routes F adv x v W hlen hsupp)

private theorem purifiedOM_omTree_epoch_succ (hF : F.card ≤ t) (v : ℕ) {i u : P}
    (hi : i ∉ F) (hu : u ∉ F) {τ : List P} (hτ : τ.length = v) :
    ((purifiedOM t routes).state F adv x ((v + 1) * epochLen P) i).omTree (u :: τ) =
      ((purifiedOM t routes).state F adv x (v * epochLen P) u).omTree τ := by
  have hL := epochLen_pos P
  have hpred_lt : epochLen P - 1 < epochLen P := by omega
  have hr_eq : (v + 1) * epochLen P = (v * epochLen P + (epochLen P - 1)) + 1 := by
    rw [Nat.add_mul, one_mul]
    omega
  have hmod := epoch_add_mod (v := v) hpred_lt
  have hdiv := epoch_add_div (v := v) hpred_lt
  have hbuf : curBuf routes F adv x v (epochLen P) i =
      ((purifiedOM t routes).state F adv x ((v + 1) * epochLen P) i).buf := by
    rw [curBuf, PurifiedOMState.activeBuf, ite_eq_right (by omega), Nat.add_mul, one_mul]
  conv_lhs => rw [hr_eq]
  rw [purifiedOM_state_succ_omTree, hmod, hdiv, ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_left hτ, ← hr_eq]
  split_ifs with hu_eq
  · subst hu_eq
    rw [purifiedOM_omTree_epoch_offset routes F adv x v u hpred_lt]
  · rw [← hbuf]
    let W := routes.path i u (Ne.symm hu_eq)
    let bad : Finset (Fin (2 * t + 1)) :=
      Finset.univ.filter fun m => ∃ z ∈ (W m).support, z ∈ F
    have hbad_le : bad.card ≤ F.card := by
      let pick : Fin (2 * t + 1) → P := fun m =>
        if hm : ∃ z ∈ (W m).support, z ∈ F then Classical.choose hm else u
      have hpick : ∀ m ∈ bad, pick m ∈ (W m).support ∧ pick m ∈ F := fun m hm => by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simp only [pick, dite_eq_left_of_eq_true (eq_true hm)]
        exact Classical.choose_spec hm
      refine Finset.card_le_card_of_injOn pick (fun m hm => (hpick m hm).2)
        fun m₁ hm₁ m₂ hm₂ heq => Classical.byContradiction fun hne => ?_
      have h₁ := hpick m₁ hm₁
      rcases routes.internallyDisjoint i u (Ne.symm hu_eq) hne _ h₁.1
          (heq ▸ (hpick m₂ hm₂).1) with h_end | h_end
      exacts [hi (h_end ▸ h₁.2), hu (h_end ▸ h₁.2)]
    refine strictMajorityOn_eq_of_forall_notMem (F := bad) (fun m _ hm => ?_)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact congrFun (curBuf_epochLen_walk routes F adv x v (routes.isPath i u (Ne.symm hu_eq) m)
      fun z hz hzF => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, z, hz, hzF⟩)) τ

private theorem purifiedOM_omTree_freeze (i : P) (σ : List P) :
    ∀ d, ((purifiedOM t routes).state F adv x (σ.length * epochLen P + d) i).omTree σ =
      ((purifiedOM t routes).state F adv x (σ.length * epochLen P) i).omTree σ
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc]
    cases σ with
    | nil => rw [purifiedOM_omTree_nil, purifiedOM_omTree_nil]
    | cons u τ =>
      have hne : τ.length ≠ ((u :: τ).length * epochLen P + d) / epochLen P := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (epochLen_pos P), List.length_cons]
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _))
      rw [purifiedOM_state_succ_omTree]
      split_ifs <;> simp only [hne, ↓reduceIte, purifiedOM_omTree_freeze i (u :: τ) d]

private def frozenTree (i : P) (σ : List P) : Bool :=
  ((purifiedOM t routes).state F adv x (σ.length * epochLen P) i).omTree σ

private theorem frozenTree_cons (hF : F.card ≤ t) {p : P} (hp : p ∉ F) {q : P} (hq : q ∉ F)
    (τ : List P) :
    frozenTree routes F adv x p (q :: τ) = frozenTree routes F adv x q τ := by
  simp only [frozenTree, List.length_cons]
  exact purifiedOM_omTree_epoch_succ routes F adv x hF τ.length hp hq rfl

private theorem omResolve_purifiedOM_eq_frozenTree {R : ℕ}
    (hR : (t + 1) * epochLen P ≤ R) (i c : P) :
    Byzantine.omResolve i ((purifiedOM t routes).state F adv x R i).omTree t [c] =
      Byzantine.omResolve i (frozenTree routes F adv x i) t [c] := by
  refine Byzantine.omResolve_congr i t [c] fun τ hτ => ?_
  have hle : τ.length * epochLen P ≤ R :=
    (Nat.mul_le_mul_right _ (by simp only [List.length_singleton] at hτ; omega)).trans hR
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, purifiedOM_omTree_freeze]
  rfl

end PurifiedOMProof

/-- **Synchronous Boolean consensus via disjoint-path oral messages** (consensus adaptation
combining path purification after [Dolev][Dolev1982], §2 Theorem 1, p. 19, with recursive oral
messages `Byzantine.om` of [Lamport, Shostak and Pease][LamportShostakPease1982], §3 Theorem 1,
p. 390; not Dolev's designated-sender broadcast theorem, §5 Corollary 10, p. 29): given a routing
table `routes : DisjointPaths G (2 * t + 1)`, `purifiedOM t routes` solves synchronous Boolean
Byzantine agreement on `G` against `t` faults among `|P| > 3t` processes in any
`R ≥ (t + 1) * epochLen P` rounds. -/
theorem solvesByzantineAgreement_purifiedOM {P : Type*} [Fintype P] [DecidableEq P]
    {G : SimpleGraph P} [DecidableRel G.Adj] (t : ℕ) (routes : DisjointPaths G (2 * t + 1))
    (hn : 3 * t < Fintype.card P) {R : ℕ} (hR : (t + 1) * epochLen P ≤ R) :
    (purifiedOM t routes).SolvesByzantineAgreement t R where
  agreement F hF adv x i hi j hj := by
    refine congrArg (strictMajorityOn Finset.univ) (funext fun c => ?_)
    rw [omResolve_purifiedOM_eq_frozenTree routes F adv x hR i c,
      omResolve_purifiedOM_eq_frozenTree routes F adv x hR j c]
    exact Byzantine.omResolve_eq_omResolve
      (fun _ hp _ hq τ => frozenTree_cons routes F adv x hF hp hq τ) t c [] List.not_mem_nil
      (by simpa using hF) (by simpa using hn) i hi j hj
  validity F hF adv x v hv i hi := by
    refine strictMajorityOn_eq_of_forall_notMem (F := F) (fun c _ hc => ?_) ?_
    · rw [omResolve_purifiedOM_eq_frozenTree routes F adv x hR i c,
        Byzantine.omResolve_eq_of_notMem
          (fun _ hp _ hq τ => frozenTree_cons routes F adv x hF hp hq τ) t c [] hc
          (by simpa using hF)
          (by simp only [List.toFinset_nil, Finset.compl_empty, Finset.card_univ]; omega) i hi]
      simp only [frozenTree, List.length_nil, Nat.zero_mul, purifiedOM_omTree_nil, hv c hc]
    · rw [Finset.card_univ]
      omega

end Cslib.Distributed.ByzantineGraph
