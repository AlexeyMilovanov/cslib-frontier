/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.DijkstraScholten.Invariants
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Distributed.DijkstraScholten.Safety
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Drain liveness of the Dijkstra–Scholten overlay

This module proves drain liveness for the asynchronous single-parent Dijkstra–Scholten overlay, as
a milestone step toward `#7286` after [DijkstraScholten1980] (`EWD687a - 3`, Theorem 1, PDF p. 6):
once the underlying diffusing computation ceases (`ComputationIdle`), every enabled step is a
`recvSignal` or `detach` step reducing `drainMeasure = 2 * engagedCount + inFlightSignals` by `1`,
no configuration is terminal until `Terminated root`, and every schedule reaches `Terminated root`
within `2 * Fintype.card P + inFlightSignals` steps.

## Main results

* `Cslib.Distributed.DijkstraScholten.State.GlobalQuiescent.drainMeasure_eq_zero`: globally
  quiescent states have zero drain potential.
* `Cslib.Distributed.DijkstraScholten.State.ComputationIdle.step_drainMeasure`,
  `Cslib.Distributed.DijkstraScholten.State.ComputationIdle.mtr_drainMeasure`: unit-drop drain
  potential accounting across single and multi-step executions.
* `Cslib.Distributed.DijkstraScholten.Reachable.isTerminal_iff_terminated_of_computationIdle`:
  deadlock-freedom during draining until `Terminated root`.
* `Cslib.Distributed.DijkstraScholten.Reachable.quiescent_drains_to_terminated`: guaranteed
  bounded detection within `2 * Fintype.card P + inFlightSignals` steps under every schedule once
  basic activity ceases.

## References

* [E. W. Dijkstra, C. S. Scholten,
  *Termination Detection for Diffusing Computations*][DijkstraScholten1980]
-/

public section

namespace Cslib.Distributed.DijkstraScholten

private theorem engagedCount_lt_card {P : Type*} [Fintype P] [DecidableEq P] (s : State P)
    (root : P) : s.engagedCount root < Fintype.card P := by
  rw [State.engagedCount, ← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => ?_)
  exact (Finset.mem_filter.mp (h.symm ▸ Finset.mem_univ root)).2.1 rfl

private theorem drainMeasure_le {P : Type*} [Fintype P] [DecidableEq P] (s : State P)
    (root : P) : s.drainMeasure root ≤ 2 * Fintype.card P + s.inFlightSignals := by
  have h := engagedCount_lt_card s root
  simp only [State.drainMeasure]
  omega

/-- Every globally quiescent configuration has zero drain potential. -/
theorem State.GlobalQuiescent.drainMeasure_eq_zero {P : Type*} [Fintype P] [DecidableEq P]
    {s : State P} (hq : s.GlobalQuiescent) (root : P) : s.drainMeasure root = 0 := by
  have hpar (p : P) : (s.proc p).parent = none := (hq.1 p).2.2
  simp [State.drainMeasure, State.engagedCount, State.engagedNodes, State.inFlightSignals,
    hpar, hq.2.2]

/-- From any `ComputationIdle` configuration, every enabled transition in `lts root` is either a
`recvSignal` or `detach` control step, preserves `ComputationIdle`, and decreases `drainMeasure` by
`1`. -/
theorem State.ComputationIdle.step_drainMeasure {P : Type*} [Fintype P] [DecidableEq P] {root : P}
    {s s' : State P} {a : Action P} (hidle : s.ComputationIdle) (htr : (lts root).Tr s a s') :
    ((∃ p, a = .recvSignal p) ∨ (∃ p q, a = .detach p q)) ∧
      s'.ComputationIdle ∧ s'.drainMeasure root + 1 = s.drainMeasure root := by
  cases a with
  | sendBasic src _ => exact absurd (tr_sendBasic_iff.mp htr).1 (by simp [hidle.1 src])
  | recvBasic _ _ => exact absurd (tr_recvBasic_iff.mp htr).1 (by simp [hidle.2])
  | becomeIdle p => exact absurd (tr_becomeIdle_iff.mp htr).1 (by simp [hidle.1 p])
  | recvSignal p =>
    obtain ⟨hmem, rfl⟩ := tr_recvSignal_iff.mp htr
    refine ⟨Or.inl ⟨p, rfl⟩,
      ⟨fun q => by by_cases hq : q = p <;> simp [State.recvSignalState, hq, hidle.1], hidle.2⟩, ?_⟩
    have heng : (s.recvSignalState p).engagedNodes root = s.engagedNodes root := by
      ext q
      simp only [State.engagedNodes, Finset.mem_filter, Finset.mem_univ, true_and,
        s.recvSignalState_parent p q]
    have hcard : (s.recvSignalState p).inFlightSignals + 1 = s.inFlightSignals := by
      simpa [State.inFlightSignals, State.recvSignalState] using Multiset.card_erase_add_one hmem
    simp only [State.drainMeasure, State.engagedCount, heng]
    omega
  | detach p q =>
    obtain ⟨⟨hp_ne, _, _, hpar⟩, rfl⟩ := tr_detach_iff.mp htr
    refine ⟨Or.inr ⟨p, q, rfl⟩,
      ⟨fun x => by by_cases hx : x = p <;> simp [State.detachState, hx, hidle.1], hidle.2⟩, ?_⟩
    have heng : (s.detachState p q).engagedNodes root = (s.engagedNodes root).erase p := by
      ext x
      rcases eq_or_ne x p with rfl | hx <;> simp [State.engagedNodes, State.detachState, *]
    have hcard_eng : ((s.detachState p q).engagedNodes root).card + 1 =
        (s.engagedNodes root).card := by
      rw [heng, Finset.card_erase_add_one (by simp [State.engagedNodes, hp_ne, hpar])]
    have hsig : (s.detachState p q).inFlightSignals = s.inFlightSignals + 1 := by
      simp [State.inFlightSignals, State.detachState]
    simp only [State.drainMeasure, State.engagedCount]
    omega

/-- Multi-step drain accounting: every trace from a `ComputationIdle` configuration preserves
`ComputationIdle` and satisfies `s'.drainMeasure root + tr.length = s.drainMeasure root`. -/
theorem State.ComputationIdle.mtr_drainMeasure {P : Type*} [Fintype P] [DecidableEq P] {root : P}
    {s s' : State P} {tr : List (Action P)} (hidle : s.ComputationIdle)
    (hmtr : (lts root).MTr s tr s') :
    s'.ComputationIdle ∧ s'.drainMeasure root + tr.length = s.drainMeasure root := by
  induction hmtr with
  | refl => exact ⟨hidle, Nat.add_zero _⟩
  | stepL htr _ ih =>
    obtain ⟨_, hidle₁, hstep⟩ := hidle.step_drainMeasure htr
    obtain ⟨hidle₂, hrest⟩ := ih hidle₁
    exact ⟨hidle₂, by simp only [List.length_cons]; omega⟩

/-- Deadlock-freedom during draining: a reachable `ComputationIdle` configuration has no enabled
transitions in `lts root` iff `root` has already detected `Terminated`. -/
theorem Reachable.isTerminal_iff_terminated_of_computationIdle {P : Type*} [Finite P]
    [DecidableEq P] {root : P} {s : State P} (hr : Reachable root s)
    (hidle : s.ComputationIdle) :
    (lts root).IsTerminal s ↔ s.Terminated root := by
  cases nonempty_fintype P
  constructor
  · intro hterm
    by_contra hnotTerm
    by_cases hsig : s.signals = 0
    · have hroot_def : 0 < (s.proc root).deficit :=
        Nat.pos_of_ne_zero fun h0 => hnotTerm ⟨hidle.1 root, h0⟩
      have hdef_eq (x : P) : (s.proc x).deficit = (s.children root x).card := by
        simpa [State.inFlightBasicFrom, State.inFlightSignalTo, hidle.2, hsig] using
          hr.deficit_eq_inFlight_add_children x
      have hchild_eng {x c : P} (hc : c ∈ s.children root x) : c ∈ s.engagedNodes root := by
        simp only [State.children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [State.engagedNodes, hc.1, hc.2]
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (hroot_def.trans_eq (hdef_eq root))
      have hex (x : P) (hx : x ∈ s.engagedNodes root) : ∃ k, s.ancestor? k x = some root := by
        simp only [State.engagedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact (hr.engaged_reaches_root hx.1 hx.2).imp fun _ h => h.2.2
      let dist : P → ℕ := fun x => if hx : x ∈ s.engagedNodes root then Nat.find (hex x hx) else 0
      have hdist (x : P) (hx : x ∈ s.engagedNodes root) : s.ancestor? (dist x) x = some root := by
        simpa [dist, hx] using Nat.find_spec (hex x hx)
      obtain ⟨p, hp_mem, hp_max⟩ :=
        (s.engagedNodes root).exists_max_image dist ⟨c₀, hchild_eng hc₀⟩
      have hp_eng := hp_mem
      simp only [State.engagedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hp_eng
      have hp_leaf : s.children root p = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc => ?_
        have hc_mem := hchild_eng hc
        have hc_anc := hdist c hc_mem
        have hp_anc := hdist p hp_mem
        simp only [State.children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hc_step : s.ancestor? (dist p + 1) c = some root := by
          simp [State.ancestor?, hc.2, hp_anc]
        have heq := State.ancestor?_eq_root_unique hr.root_parent_eq_none hc_anc hc_step
        have hle := hp_max c hc_mem
        omega
      cases hq : (s.proc p).parent with
      | none => exact hp_eng.2 hq
      | some q =>
        exact hterm (.detach p q) _
          (tr_detach_iff.mpr ⟨⟨hp_eng.1, hidle.1 p, by simp [hdef_eq p, hp_leaf], hq⟩, rfl⟩)
    · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hsig
      exact hterm (.recvSignal p) _ (tr_recvSignal_iff.mpr ⟨hp, rfl⟩)
  · intro ht a s' htr
    have hq := hr.terminated_implies_quiescent ht
    have hdec := (hq.computationIdle.step_drainMeasure htr).2.2
    have hzero := hq.drainMeasure_eq_zero root
    omega

private theorem exists_drain_mtr {P : Type*} [Fintype P] [DecidableEq P] {root : P} :
    ∀ m : ℕ, ∀ {s : State P}, Reachable root s → s.ComputationIdle → s.drainMeasure root = m →
      ∃ tr s', (lts root).MTr s tr s' ∧ s'.Terminated root ∧ tr.length = m := by
  intro m
  induction m with
  | zero =>
    intro s hr hidle hm
    by_cases ht : s.Terminated root
    · exact ⟨[], s, .refl, ht, rfl⟩
    · obtain ⟨a, s₁, hstep⟩ : ∃ a s₁, (lts root).Tr s a s₁ := by
        simpa [LTS.IsTerminal] using
          mt (hr.isTerminal_iff_terminated_of_computationIdle hidle).mp ht
      have hdec := (hidle.step_drainMeasure hstep).2.2
      omega
  | succ m ih =>
    intro s hr hidle hm
    by_cases ht : s.Terminated root
    · have hzero := (hr.terminated_implies_quiescent ht).drainMeasure_eq_zero root
      omega
    · obtain ⟨a, s₁, hstep⟩ : ∃ a s₁, (lts root).Tr s a s₁ := by
        simpa [LTS.IsTerminal] using
          mt (hr.isTerminal_iff_terminated_of_computationIdle hidle).mp ht
      obtain ⟨_, hidle₁, hdec⟩ := hidle.step_drainMeasure hstep
      obtain ⟨tr, s', hmtr, ht', hlen⟩ := ih (hr.step hstep) hidle₁ (by omega)
      exact ⟨a :: tr, s', .stepL hstep hmtr, ht', by simp [hlen]⟩

/-- Drain liveness for the single-parent asynchronous overlay after [DijkstraScholten1980]
(counterpart of Theorem 1 in `EWD687a - 3`, PDF p. 6) toward `#7286`: from any reachable
`ComputationIdle` configuration, a terminating control drain exists within
`2 * Fintype.card P + s.inFlightSignals` steps, AND every execution schedule is bounded by
`2 * Fintype.card P + s.inFlightSignals` steps and stops only at `Terminated root`. -/
theorem Reachable.quiescent_drains_to_terminated {P : Type*} [Fintype P] [DecidableEq P]
    {root : P} {s : State P} (hr : Reachable root s) (hidle : s.ComputationIdle) :
    (∃ tr s', (lts root).MTr s tr s' ∧ s'.Terminated root ∧
        tr.length ≤ 2 * Fintype.card P + s.inFlightSignals) ∧
      (∀ tr s', (lts root).MTr s tr s' →
        tr.length ≤ 2 * Fintype.card P + s.inFlightSignals ∧
          ((lts root).IsTerminal s' → s'.Terminated root)) := by
  have hbound := drainMeasure_le s root
  obtain ⟨tr₀, s₀', hmtr₀, ht₀, hlen₀⟩ := exists_drain_mtr (s.drainMeasure root) hr hidle rfl
  refine ⟨⟨tr₀, s₀', hmtr₀, ht₀, by omega⟩, fun tr s' hmtr => ?_⟩
  obtain ⟨hidle', hlen⟩ := hidle.mtr_drainMeasure hmtr
  exact ⟨by omega, ((hr.mtr hmtr).isTerminal_iff_terminated_of_computationIdle hidle').mp⟩

end Cslib.Distributed.DijkstraScholten
