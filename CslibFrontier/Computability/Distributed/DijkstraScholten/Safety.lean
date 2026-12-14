/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.DijkstraScholten.Invariants
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Engagement-tree acyclicity and termination soundness of Dijkstra–Scholten

This module proves engagement-tree reachability to `root`, acyclicity of `parent` pointers,
termination soundness (`Terminated root ↔ GlobalQuiescent`), and the sequential-polling
phantom-termination counterexample for the single-parent Dijkstra–Scholten overlay, as a milestone
step toward `#7286` after [DijkstraScholten1980] (`EWD687a - 4`–`5`, PDF pp. 7–8).

## Main results

* `Cslib.Distributed.DijkstraScholten.State.ancestor?_eq_root_unique`: hop distance along `parent`
  pointers to a root with `parent = none` is unique.
* `Cslib.Distributed.DijkstraScholten.Reachable.engaged_reaches_root`: every engaged non-root
  process follows `parent` pointers to `root` in fewer than `Fintype.card P` steps.
* `Cslib.Distributed.DijkstraScholten.Reachable.ancestor?_ne_self_of_pos`: `parent` pointers form
  no cycles in any reachable configuration.
* `Cslib.Distributed.DijkstraScholten.Reachable.terminated_implies_quiescent`,
  `Cslib.Distributed.DijkstraScholten.Reachable.terminated_iff_globalQuiescence`: root termination
  implies (and is equivalent to) full network quiescence.
* `Cslib.Distributed.DijkstraScholten.exists_phantom_termination_naive_poll`: sequential local
  `active = false` polling admits phantom termination across an in-flight basic message.

## References

* [E. W. Dijkstra, C. S. Scholten,
  *Termination Detection for Diffusing Computations*][DijkstraScholten1980]
-/

public section

namespace Cslib.Distributed.DijkstraScholten

/-! ### Engagement-tree reachability to `root` and acyclicity (P4) -/

private theorem ancestor?_add {P : Type*} (s : State P) (a b : ℕ) (p : P) :
    s.ancestor? (a + b) p = (s.ancestor? a p).bind (s.ancestor? b) := by
  induction a generalizing p with
  | zero => simp [State.ancestor?, Option.bind]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [State.ancestor?]
    cases (s.proc p).parent <;> simp [ih]

private theorem ancestor?_pos_of_parent_none {P : Type*} {s : State P} {p : P}
    (hp : (s.proc p).parent = none) {k : ℕ} (hk : 0 < k) : s.ancestor? k p = none := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [State.ancestor?, hp]

/-- Hop distance along `parent` pointers to a root with `parent = none` is unique. -/
theorem State.ancestor?_eq_root_unique {P : Type*} {s : State P} {root p : P}
    (hroot : (s.proc root).parent = none) {k₁ k₂ : ℕ}
    (h₁ : s.ancestor? k₁ p = some root) (h₂ : s.ancestor? k₂ p = some root) : k₁ = k₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this (k₁ := k₂) (k₂ := k₁) h₂ h₁ (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  · rw [ancestor?_add, h₁] at h₂
    simp [Option.bind, ancestor?_pos_of_parent_none hroot hd] at h₂

private theorem lt_card_of_ancestor?_eq_root {P : Type*} [Fintype P] {s : State P} {root p : P}
    (hroot : (s.proc root).parent = none) {k : ℕ} (hk : s.ancestor? k p = some root) :
    k < Fintype.card P := by
  have hbind (i : Fin (k + 1)) :
      some root = (s.ancestor? i.val p).bind (s.ancestor? (k - i.val)) := by
    rw [← ancestor?_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.isLt), hk]
  have hsome (i : Fin (k + 1)) : (s.ancestor? i.val p).isSome := by
    have := hbind i
    cases hval : s.ancestor? i.val p <;> simp [hval] at this ⊢
  let f : Fin (k + 1) → P := fun i => (s.ancestor? i.val p).get (hsome i)
  have hrest (i : Fin (k + 1)) : s.ancestor? (k - i.val) (f i) = some root := by
    have := (hbind i).symm
    rwa [← Option.some_get (hsome i)] at this
  have hinj : Function.Injective f := fun i j hij => by
    have := State.ancestor?_eq_root_unique hroot (hrest i)
      ((congrArg (s.ancestor? (k - j.val)) hij).trans (hrest j))
    ext
    omega
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

private theorem ancestor?_preserve {P : Type*} {s s' : State P} {Q : P → Prop}
    (hpar : ∀ x, Q x → (s.proc x).parent ≠ none → (s'.proc x).parent = (s.proc x).parent)
    (hstep : ∀ x y, Q x → (s.proc x).parent = some y → Q y) :
    ∀ k p r, Q p → s.ancestor? k p = some r → s'.ancestor? k p = some r := by
  intro k
  induction k with
  | zero => exact fun _ _ _ h => h
  | succ k ih =>
    intro p r hp h
    cases hq : (s.proc p).parent with
    | none => simp [State.ancestor?, hq] at h
    | some q =>
      have hpar_p : (s'.proc p).parent = some q :=
        (hpar p hp (by simp [hq])).trans hq
      simp only [State.ancestor?, hq, hpar_p] at h ⊢
      exact ih q r (hstep p q hp hq) h

private theorem mtr_reaches_root {P : Type*} [Finite P] [DecidableEq P] (root : P)
    {tr : List (Action P)} {s : State P} (hmtr : (lts root).MTr (initState root) tr s) :
    ∀ p, p = root ∨ (s.proc p).parent ≠ none → ∃ k, s.ancestor? k p = some root := by
  cases nonempty_fintype P
  induction tr using List.reverseRecOn generalizing s with
  | nil =>
    obtain rfl := LTS.MTr.nil_eq (lts root) hmtr
    rintro p (rfl | hpar)
    · exact ⟨0, rfl⟩
    · simp [initState] at hpar
  | append_singleton tr a ih =>
    obtain ⟨s₀, hmtr₀, htr⟩ := (LTS.MTr.append_iff (lts root)).mp hmtr
    have hstep : (lts root).Tr s₀ a s := (LTS.MTr.singleton_iff (lts root) s₀ a s).mp htr
    have hr₀ : Reachable root s₀ := ⟨tr, hmtr₀⟩
    have ih₀ := ih hmtr₀
    have of_same_parent : ∀ {s' : State P},
        (∀ x, (s'.proc x).parent = (s₀.proc x).parent) →
        ∀ p, p = root ∨ (s'.proc p).parent ≠ none → ∃ k, s'.ancestor? k p = some root := by
      intro s' hpar p hp
      obtain ⟨k, hk⟩ := ih₀ p (hpar p ▸ hp)
      exact ⟨k, ancestor?_preserve (Q := fun _ => True)
        (fun x _ _ => hpar x) (fun _ _ _ _ => trivial) k p root trivial hk⟩
    cases a with
    | sendBasic src dst =>
      obtain ⟨_, rfl⟩ := tr_sendBasic_iff.mp hstep
      exact of_same_parent (s₀.sendBasicState_parent src dst)
    | recvBasic src dst =>
      obtain ⟨hmem, rfl⟩ := tr_recvBasic_iff.mp hstep
      by_cases hatt : dst ≠ root ∧ (s₀.proc dst).parent = none
      · have hpar_ne : ∀ x, x ≠ dst →
            ((s₀.recvBasicState root src dst).proc x).parent = (s₀.proc x).parent := fun x hx => by
          simp [State.recvBasicState, hatt, Function.update_of_ne hx]
        have hpres : ∀ k x, s₀.ancestor? k x = some root →
            (s₀.recvBasicState root src dst).ancestor? k x = some root := fun k x =>
          ancestor?_preserve (Q := fun _ => True)
            (fun y _ hne => hpar_ne y (by rintro rfl; exact hne hatt.2))
            (fun _ _ _ _ => trivial) k x root trivial
        have hsrc_eng : src = root ∨ (s₀.proc src).parent ≠ none :=
          or_iff_not_imp_left.mpr fun hsr hnone => by
            have hd0 := (hr₀.neutral_of_parent_none hsr hnone).2
            have hpos : 0 < s₀.inFlightBasicFrom src :=
              Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hmem, rfl⟩⟩
            have hcons := hr₀.deficit_eq_inFlight_add_children src
            omega
        obtain ⟨k_src, hk_src⟩ := ih₀ src hsrc_eng
        intro p hp
        rcases eq_or_ne p dst with rfl | hpd
        · have hpar_dst : ((s₀.recvBasicState root src p).proc p).parent = some src := by
            simp [State.recvBasicState, hatt]
          exact ⟨k_src + 1, by simp only [State.ancestor?, hpar_dst, hpres k_src src hk_src]⟩
        · obtain ⟨k, hk⟩ := ih₀ p (hp.imp id fun hpar' => hpar_ne p hpd ▸ hpar')
          exact ⟨k, hpres k p hk⟩
      · exact of_same_parent (s₀.recvBasicState_parent_of_not_attach hatt)
    | becomeIdle q =>
      obtain ⟨_, rfl⟩ := tr_becomeIdle_iff.mp hstep
      exact of_same_parent (s₀.becomeIdleState_parent q)
    | recvSignal q =>
      obtain ⟨_, rfl⟩ := tr_recvSignal_iff.mp hstep
      exact of_same_parent (s₀.recvSignalState_parent q)
    | detach q r =>
      obtain ⟨⟨hq_ne, _, hdef0, _⟩, rfl⟩ := tr_detach_iff.mp hstep
      have hleaf := hr₀.parent_ne_of_deficit_eq_zero hdef0
      have hpar_ne : ∀ x, x ≠ q → ((s₀.detachState q r).proc x).parent = (s₀.proc x).parent :=
        fun x hx => by simp [State.detachState, Function.update_of_ne hx]
      intro p hp
      have hpq : p ≠ q := by
        rintro rfl
        rcases hp with rfl | hpar'
        exacts [hq_ne rfl, hpar' (by simp [State.detachState])]
      obtain ⟨k, hk⟩ := ih₀ p (hp.imp id fun hpar' => hpar_ne p hpq ▸ hpar')
      exact ⟨k, ancestor?_preserve (Q := (· ≠ q)) (fun x hx _ => hpar_ne x hx)
        (fun x y _ hxy => by rintro rfl; exact hleaf x hxy) k p root hpq hk⟩

/-- Engagement-tree invariant for the single-parent asynchronous overlay after
[DijkstraScholten1980] (`EWD687a - 4`–`5`, observations a)–c), PDF pp. 7–8) toward `#7286`: in
every reachable configuration, every engaged non-root process follows `parent` pointers to `root`
in `0 < k < Fintype.card P` hops. -/
theorem Reachable.engaged_reaches_root {P : Type*} [Fintype P] [DecidableEq P] {root : P}
    {s : State P} (hr : Reachable root s) {p : P} (hp : p ≠ root)
    (hpar : (s.proc p).parent ≠ none) :
    ∃ k < Fintype.card P, 0 < k ∧ s.ancestor? k p = some root := by
  obtain ⟨tr, hmtr⟩ := hr
  obtain ⟨k, hk⟩ := mtr_reaches_root root hmtr p (Or.inr hpar)
  exact ⟨k, lt_card_of_ancestor?_eq_root (Reachable.root_parent_eq_none ⟨tr, hmtr⟩) hk,
    Nat.pos_of_ne_zero fun h => hp (by simpa [h] using hk), hk⟩

/-- Acyclicity of `parent` pointers across the entire network after [DijkstraScholten1980]
(`EWD687a - 5`, observation b), PDF p. 8) toward `#7286`: no process returns to itself along any
positive number of `parent` hops in a reachable configuration. -/
theorem Reachable.ancestor?_ne_self_of_pos {P : Type*} [Finite P] [DecidableEq P] {root : P}
    {s : State P} (hr : Reachable root s) (p : P) {m : ℕ} (hm : 0 < m) :
    s.ancestor? m p ≠ some p := by
  cases nonempty_fintype P
  intro hcyc
  have hpar : (s.proc p).parent ≠ none := fun hnone => by
    simp [ancestor?_pos_of_parent_none hnone hm] at hcyc
  obtain ⟨k, _, _, hk⟩ := hr.engaged_reaches_root
    (by rintro rfl; exact hpar hr.root_parent_eq_none) hpar
  have hmk : s.ancestor? (m + k) p = some root := by
    rw [ancestor?_add, hcyc]
    exact hk
  have := State.ancestor?_eq_root_unique hr.root_parent_eq_none hmk hk
  omega

/-! ### Termination soundness: zero false positives (`Terminated ↔ GlobalQuiescent`) -/

/-- Termination soundness for the single-parent asynchronous overlay after [DijkstraScholten1980]
(counterpart of Theorem 2 in `EWD687a - 5`, PDF p. 8) toward `#7286`: in any reachable
configuration, if `root` is idle with `deficit = 0`, then every process is idle with zero deficit
and `parent = none`, and all basic and signal channels are empty. -/
theorem Reachable.terminated_implies_quiescent {P : Type*} [Finite P] [DecidableEq P] {root : P}
    {s : State P} (hr : Reachable root s) (ht : s.Terminated root) :
    s.GlobalQuiescent := by
  cases nonempty_fintype P
  have hpar_all (p : P) : (s.proc p).parent = none := by
    rcases eq_or_ne p root with rfl | hpr
    · exact hr.root_parent_eq_none
    · by_contra hpar
      obtain ⟨k, _, hk_pos, hk⟩ := hr.engaged_reaches_root hpr hpar
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, ancestor?_add, Option.bind_eq_some_iff] at hk
      obtain ⟨c, -, hstep_c⟩ := hk
      cases hcp : (s.proc c).parent with
      | none => simp [State.ancestor?, hcp] at hstep_c
      | some q =>
        simp only [State.ancestor?, hcp, Option.some.injEq] at hstep_c
        subst q
        exact hr.parent_ne_of_deficit_eq_zero ht.2 c hcp
  have hproc (p : P) :
      (s.proc p).active = false ∧ (s.proc p).deficit = 0 ∧ (s.proc p).parent = none := by
    rcases eq_or_ne p root with rfl | hpr
    · exact ⟨ht.1, ht.2, hr.root_parent_eq_none⟩
    · obtain ⟨ha, hd⟩ := hr.neutral_of_parent_none hpr (hpar_all p)
      exact ⟨ha, hd, hpar_all p⟩
  have hbasic : s.basicMsgs = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun m hm => ?_
    have hpos : 0 < s.inFlightBasicFrom m.src :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨m, Multiset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have := hr.deficit_eq_inFlight_add_children m.src
    have := (hproc m.src).2.1
    omega
  have hsig : s.signals = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
    have hpos : 0 < s.inFlightSignalTo q := Multiset.count_pos.mpr hq
    have := hr.deficit_eq_inFlight_add_children q
    have := (hproc q).2.1
    omega
  exact ⟨hproc, hbasic, hsig⟩

/-- In any reachable configuration of the single-parent asynchronous overlay after
[DijkstraScholten1980] (`EWD687a - 5`, Theorem 2, PDF p. 8) toward `#7286`, local root termination
coincides with global network quiescence. -/
theorem Reachable.terminated_iff_globalQuiescence {P : Type*} [Finite P] [DecidableEq P]
    {root : P} {s : State P} (hr : Reachable root s) :
    s.Terminated root ↔ s.GlobalQuiescent :=
  ⟨hr.terminated_implies_quiescent, fun hq => hq.terminated root⟩

/-! ### Sequential-polling phantom termination counterexample -/

/-- Original counterexample showing why sequential local `active = false` polling without channel
or deficit accounting suffers phantom termination: for any process type `P` with `r ≠ root` and
`q ≠ r`, there is a reachable diffusing execution `initState root →* s₁ →* s₂ →* s₃ → s₄` where:
1. `root` is polled idle at `s₁`;
2. every `p ≠ r` (including `q`) is polled idle at `s₂` while `r` is actively computing;
3. `r` sends basic message `⟨r, q⟩` to already-polled `q`, turns idle, and is polled idle at `s₃`
   (completing an all-`false` sequential poll across the entire system);
4. `⟨r, q⟩` arrives at `s₄` to re-activate `q`, while Dijkstra–Scholten's `Terminated root`
   remains `false` throughout `s₁, s₂, s₃, s₄`. -/
theorem exists_phantom_termination_naive_poll {P : Type*} [DecidableEq P] (root q r : P)
    (hr : r ≠ root) (hqr : q ≠ r) :
    ∃ (tr₁ tr₂ tr₃ : List (Action P)) (s₁ s₂ s₃ s₄ : State P),
      (lts root).MTr (initState root) tr₁ s₁ ∧
      (lts root).MTr s₁ tr₂ s₂ ∧
      (lts root).MTr s₂ tr₃ s₃ ∧
      (lts root).Tr s₃ (.recvBasic r q) s₄ ∧
      (s₁.proc root).active = false ∧
      (s₂.proc q).active = false ∧
      (∀ p : P, p ≠ r → (s₂.proc p).active = false) ∧
      (s₂.proc r).active = true ∧
      (s₃.proc r).active = false ∧
      ⟨r, q⟩ ∈ s₃.basicMsgs ∧
      (s₄.proc q).active = true ∧
      ¬ s₁.Terminated root ∧ ¬ s₂.Terminated root ∧
      ¬ s₃.Terminated root ∧ ¬ s₄.Terminated root := by
  let s₀ := initState root
  let s₀₁ := s₀.sendBasicState root r
  let s₁ := s₀₁.becomeIdleState root
  let s₂ := s₁.recvBasicState root root r
  let s₂₁ := s₂.sendBasicState r q
  let s₃ := s₂₁.becomeIdleState r
  let s₄ := s₃.recvBasicState root r q
  have htr₀₁ : (lts root).Tr s₀ (.sendBasic root r) s₀₁ :=
    tr_sendBasic_iff.mpr ⟨by simp [s₀, initState], rfl⟩
  have htr₁ : (lts root).Tr s₀₁ (.becomeIdle root) s₁ :=
    tr_becomeIdle_iff.mpr ⟨by simp [s₀₁, State.sendBasicState, s₀, initState], rfl⟩
  have hmtr₁ : (lts root).MTr s₀ [.sendBasic root r, .becomeIdle root] s₁ :=
    .stepL htr₀₁ (.stepL htr₁ .refl)
  have htr₂ : (lts root).Tr s₁ (.recvBasic root r) s₂ :=
    tr_recvBasic_iff.mpr ⟨by simp [s₁, s₀₁, State.becomeIdleState, State.sendBasicState], rfl⟩
  have hmtr₂ : (lts root).MTr s₁ [.recvBasic root r] s₂ := .single (lts root) htr₂
  have hs₁_par_r : (s₁.proc r).parent = none := by
    simp [s₁, s₀₁, s₀, State.becomeIdleState, hr, State.sendBasicState, initState]
  have hs₂_r_act : (s₂.proc r).active = true := by
    simp [s₂, State.recvBasicState, hr, hs₁_par_r]
  have htr₂₁ : (lts root).Tr s₂ (.sendBasic r q) s₂₁ :=
    tr_sendBasic_iff.mpr ⟨hs₂_r_act, rfl⟩
  have htr₃ : (lts root).Tr s₂₁ (.becomeIdle r) s₃ :=
    tr_becomeIdle_iff.mpr ⟨by simp [s₂₁, State.sendBasicState, hs₂_r_act], rfl⟩
  have hmtr₃ : (lts root).MTr s₂ [.sendBasic r q, .becomeIdle r] s₃ :=
    .stepL htr₂₁ (.stepL htr₃ .refl)
  have hmem₃ : ⟨r, q⟩ ∈ s₃.basicMsgs := by
    simp [s₃, s₂₁, State.becomeIdleState, State.sendBasicState]
  have htr₄ : (lts root).Tr s₃ (.recvBasic r q) s₄ :=
    tr_recvBasic_iff.mpr ⟨hmem₃, rfl⟩
  have hs₁_root_idle : (s₁.proc root).active = false := by
    simp [s₁, State.becomeIdleState]
  have hs₂_idle : ∀ p : P, p ≠ r → (s₂.proc p).active = false := by
    intro p hpr
    have hs₁_p : (s₁.proc p).active = false := by
      by_cases hproot : p = root
      · subst hproot; exact hs₁_root_idle
      · simp [s₁, s₀₁, s₀, State.becomeIdleState, hproot, State.sendBasicState, initState]
    simp [s₂, State.recvBasicState, hr, hs₁_par_r, Function.update_of_ne hpr, hs₁_p]
  have hs₃_r_idle : (s₃.proc r).active = false := by
    simp [s₃, State.becomeIdleState]
  have hs₄_q_act : (s₄.proc q).active = true := by
    simp only [s₄, State.recvBasicState]
    split_ifs <;> simp
  have hd₁ : (s₁.proc root).deficit = 1 := by
    simp [s₁, s₀₁, s₀, State.becomeIdleState, State.sendBasicState, initState]
  have hd₂ : (s₂.proc root).deficit = 1 := (s₁.recvBasicState_deficit root root r root).trans hd₁
  have hd₃ : (s₃.proc root).deficit = 1 := by
    simp [s₃, s₂₁, State.becomeIdleState, Ne.symm hr, State.sendBasicState, hd₂]
  have hd₄ : (s₄.proc root).deficit = 1 := (s₃.recvBasicState_deficit root r q root).trans hd₃
  refine ⟨[.sendBasic root r, .becomeIdle root], [.recvBasic root r],
    [.sendBasic r q, .becomeIdle r], s₁, s₂, s₃, s₄, hmtr₁, hmtr₂, hmtr₃, htr₄,
    hs₁_root_idle, hs₂_idle q hqr, hs₂_idle, hs₂_r_act, hs₃_r_idle, hmem₃, hs₄_q_act,
    ?_, ?_, ?_, ?_⟩ <;> (intro ht; have := ht.2; omega)

end Cslib.Distributed.DijkstraScholten
