/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.MPDA.Basic
public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.Automata.MPDA.WellNested
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Regularity of pushdown store languages

A pushdown store language of a single-stack pushdown automaton (`MPDA 1 State Symbol Γ`) is the
set of stack contents occurring in configurations that are both accessible from an initial
configuration and co-accessible to an accepting configuration. Theorem 5.3 in Section 5.3
(`1997CFLPDA.pdf`, p. 42) of [AutebertBerstelBoasson1997] states that for every finite pushdown
automaton and standard mode of acceptance, this language of stacks is regular.

Following the existing convention of `MPDA` and `DPDA`, stacks are lists `s : List Γ` with the
stack top at the head. Reversing stack order preserves regularity (`Language.IsRegular.reverse`),
so this is equivalent to the bottom-first presentation of [AutebertBerstelBoasson1997].

The proof works for an arbitrary finite control state type `State` (without finiteness hypotheses on
`Symbol` or `Γ`) and arbitrary per-state families `init final : State → Language Γ` of regular
initial and accepting stack languages:

1. **Empty-stack accessibility**: a stack `s` is reachable from `⟨p, []⟩` to `⟨q, s⟩` iff
   `s.reverse` is accepted by a finite-state NFA on `State` whose transitions pair a `push` with a
   well-nested loop (`MPDA.WellNestedReach`). Reversal of finite automata yields regularity of
   empty-stack accessibility.
2. **Minimum-height decomposition**: every run from `⟨q₀, s₀⟩` to `⟨q, s⟩` factors at a minimum
   stack height `u` into a popping run `⟨q₀, v⟩ →* ⟨p, []⟩` and a pushing run `⟨p, []⟩ →* ⟨q, w⟩`
   with `s₀ = v ++ u` and `s = w ++ u`. Hence `reachableStacks M init q` is a finite union of
   concatenations of empty-stack accessible languages with left quotients of `init q₀`, each of
   which is regular.
3. **Co-accessibility via reversal**: reversing every transition and swapping `push` with `pop`
   (`MPDA.reverse`) identifies co-accessible stacks in `M` with accessible stacks in `M.reverse`.
4. **Intersection and union**: intersecting accessible and co-accessible stacks per state and taking
   the finite union over control states gives regularity of `acceptingRunStacks`.

All four acceptance modes of [AutebertBerstelBoasson1997, §5.1] (final states, empty store, final
states with empty store, and topmost stack symbols) are bundled in `MPDA.AcceptanceMode`, each
yielding a regular accepting stack set per control state.

## Main definitions

* `MPDA.Op.reverse`, `MPDA.reverse`: reversal of stack operations and multistack pushdown automata.
* `MPDA.reachableStacks`, `MPDA.coaccessibleStacks`: per-state accessible and co-accessible stacks.
* `MPDA.acceptingRunStacksOn`, `MPDA.acceptingRunStacks`: stacks occurring on accepting runs.
* `MPDA.AcceptanceMode`, `MPDA.AcceptanceMode.stacks`: the four standard acceptance modes.

## Main results

* `MPDA.isRegular_reachableStacks`: accessible stacks from regular initial stack sets are regular.
* `MPDA.isRegular_coaccessibleStacks`: co-accessible stacks to regular accepting stack sets are
  regular.
* `MPDA.isRegular_acceptingRunStacksOn`, `MPDA.isRegular_acceptingRunStacks`: Theorem 5.3 of
  [AutebertBerstelBoasson1997] for arbitrary regular initial and accepting stack families.
* `MPDA.isRegular_acceptingRunStacks_of_mode`, `MPDA.isRegular_acceptingRunStacks_acceptor`:
  specializations to the standard acceptance modes and `MPDA`'s `Acceptor` convention.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
-/

public section

namespace Cslib.Automata.MPDA

open Cslib.Language Acceptor

variable {n : ℕ} {State Symbol Γ : Type*}

/-! ### Reversal of multistack pushdown automata -/

/-- Reverse a stack operation by swapping pushes and pops while keeping `nop` fixed. -/
@[expose] def Op.reverse : Op n Γ → Op n Γ
  | .nop => .nop
  | .push i γ => .pop i γ
  | .pop i γ => .push i γ

@[simp]
theorem Op.reverse_nop : (Op.nop : Op n Γ).reverse = .nop := rfl

@[simp]
theorem Op.reverse_push (i : Fin n) (γ : Γ) : (Op.push i γ).reverse = .pop i γ := rfl

@[simp]
theorem Op.reverse_pop (i : Fin n) (γ : Γ) : (Op.pop i γ).reverse = .push i γ := rfl

/-- Reversing a stack operation twice returns the original operation. -/
@[simp]
theorem Op.reverse_reverse (op : Op n Γ) : op.reverse.reverse = op := by
  cases op <;> rfl

/-- Applying the reversed operation runs the stack effect backwards. -/
@[simp]
theorem Op.apply_reverse {op : Op n Γ} {σ σ' : Stacks n Γ} :
    op.reverse.Apply σ' σ ↔ op.Apply σ σ' := by
  cases op <;> simp [eq_comm]

/-- Reverse an MPDA by reversing every control transition, inverting its stack operation, and
swapping initial and accepting control states. -/
@[expose] def reverse (M : MPDA n State Symbol Γ) : MPDA n State Symbol Γ where
  Tr s' μ s := M.Tr s (μ.1, μ.2.reverse) s'
  start := M.accept
  accept := M.start

/-- The transitions of `M.reverse` are the reversed transitions of `M` with inverted stack
operations. -/
@[simp]
theorem reverse_tr {M : MPDA n State Symbol Γ} {s s' : State} {μ : Symbol × Op n Γ} :
    M.reverse.Tr s' μ s ↔ M.Tr s (μ.1, μ.2.reverse) s' :=
  Iff.rfl

/-- The start states of `M.reverse` are the accepting states of `M`. -/
@[simp]
theorem reverse_start (M : MPDA n State Symbol Γ) : M.reverse.start = M.accept := rfl

/-- The accepting states of `M.reverse` are the start states of `M`. -/
@[simp]
theorem reverse_accept (M : MPDA n State Symbol Γ) : M.reverse.accept = M.start := rfl

/-- Reversing an MPDA twice recovers the original automaton. -/
@[simp]
theorem reverse_reverse (M : MPDA n State Symbol Γ) : M.reverse.reverse = M := by
  cases M with
  | mk lts s a =>
    cases lts
    simp [reverse]

/-- One step in `M.reverse.configLTS` is a backwards step in `M.configLTS` with inverted stack
operation. -/
theorem reverse_configLTS_tr {M : MPDA n State Symbol Γ} {c c' : Config n State Γ}
    {μ : Symbol × Op n Γ} :
    M.reverse.configLTS.Tr c' μ c ↔ M.configLTS.Tr c (μ.1, μ.2.reverse) c' := by
  simp [configLTS_tr, Op.apply_reverse]

private theorem reverse_configLTS_mTr_mp {M : MPDA n State Symbol Γ} {c c' : Config n State Γ}
    {μs : List (Symbol × Op n Γ)} (h : M.reverse.configLTS.MTr c' μs c) :
    M.configLTS.MTr c (μs.reverse.map fun μ => (μ.1, μ.2.reverse)) c' := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact ih.stepR _ (reverse_configLTS_tr.mp htr)

private theorem reverse_map_revOp_involutive (μs : List (Symbol × Op n Γ)) :
    ((μs.reverse.map fun μ => (μ.1, μ.2.reverse)).reverse.map fun μ => (μ.1, μ.2.reverse)) =
      μs := by
  rw [List.map_reverse, List.map_map]
  simp [Function.comp_def]

/-- Multistep runs in `M.reverse.configLTS` correspond exactly to reversed multistep runs in
`M.configLTS` with inverted stack operations. -/
@[simp]
theorem reverse_configLTS_mTr {M : MPDA n State Symbol Γ} {c c' : Config n State Γ}
    {μs : List (Symbol × Op n Γ)} :
    M.reverse.configLTS.MTr c' μs c ↔
      M.configLTS.MTr c (μs.reverse.map fun μ => (μ.1, μ.2.reverse)) c' := by
  constructor
  · exact reverse_configLTS_mTr_mp
  · intro h
    have h' : M.reverse.reverse.configLTS.MTr c
        (μs.reverse.map fun μ => (μ.1, μ.2.reverse)) c' := by
      rwa [reverse_reverse]
    have h'' := reverse_configLTS_mTr_mp h'
    rwa [reverse_map_revOp_involutive] at h''

/-! ### Single-stack configurations and run decomposition -/

private theorem Op.apply_single_append_right {op : Op 1 Γ} {s s' : List Γ}
    (h : op.Apply (Stacks.single s) (Stacks.single s')) (u : List Γ) :
    op.Apply (Stacks.single (s ++ u)) (Stacks.single (s' ++ u)) := by
  cases op with
  | nop =>
    have hs : s' = s := Stacks.eq_single_iff.mp (Op.apply_nop.mp h)
    exact Op.apply_nop.mpr (congrArg Stacks.single (congrArg (· ++ u) hs))
  | push i γ =>
    have hs : s' = γ :: s := Stacks.eq_single_iff.mp (Op.apply_push_single.mp h)
    exact Op.apply_push_single.mpr (by rw [hs, List.cons_append])
  | pop i γ =>
    obtain ⟨t, hs, ht⟩ := Op.apply_pop_single.mp h
    obtain rfl : s' = t := Stacks.eq_single_iff.mp ht
    exact Op.apply_pop_single.mpr ⟨s' ++ u, by rw [hs, List.cons_append], rfl⟩

/-- Appending an untouched bottom suffix `u` to the stack preserves runs of a `1`-stack MPDA. -/
theorem configLTS_mTr_append_right {M : MPDA 1 State Symbol Γ} {q q' : State}
    {s s' u : List Γ} {μs : List (Symbol × Op 1 Γ)}
    (h : M.configLTS.MTr ⟨q, Stacks.single s⟩ μs ⟨q', Stacks.single s'⟩) :
    M.configLTS.MTr ⟨q, Stacks.single (s ++ u)⟩ μs ⟨q', Stacks.single (s' ++ u)⟩ := by
  induction μs generalizing q s with
  | nil =>
    have hq : q = q' := congrArg Config.state (LTS.MTr.nil_eq _ h)
    have hs : s = s' := Stacks.eq_single_iff.mp (congrArg Config.contents (LTS.MTr.nil_eq _ h))
    subst hq
    subst hs
    exact .refl
  | cons μ μs ih =>
    obtain ⟨⟨q₂, σ₂⟩, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    rw [(Stacks.eq_single_iff (σ := σ₂)).mpr rfl] at htr hrest
    obtain ⟨hctrl, hop⟩ := configLTS_tr.mp htr
    exact .stepL (s2 := ⟨q₂, Stacks.single (σ₂ 0 ++ u)⟩)
      (configLTS_tr.mpr ⟨hctrl, Op.apply_single_append_right hop u⟩) (ih hrest)

/-- Every run of a `1`-stack MPDA factors at a minimum-height stack `u` into a popping run to the
empty stack followed by a pushing run from the empty stack. -/
theorem configLTS_mTr_decomp {M : MPDA 1 State Symbol Γ} {q₀ q : State}
    {s₀ s : List Γ} {μs : List (Symbol × Op 1 Γ)}
    (h : M.configLTS.MTr ⟨q₀, Stacks.single s₀⟩ μs ⟨q, Stacks.single s⟩) :
    ∃ p v w u μs₁ μs₂, s₀ = v ++ u ∧ s = w ++ u ∧ μs = μs₁ ++ μs₂ ∧
      M.configLTS.MTr ⟨q₀, Stacks.single v⟩ μs₁ ⟨p, Stacks.empty⟩ ∧
      M.configLTS.MTr ⟨p, Stacks.empty⟩ μs₂ ⟨q, Stacks.single w⟩ := by
  generalize hc₁ : (⟨q₀, Stacks.single s₀⟩ : Config 1 State Γ) = c₁ at h
  generalize hc₂ : (⟨q, Stacks.single s⟩ : Config 1 State Γ) = c₂ at h
  induction h generalizing q₀ s₀ with
  | refl =>
    have hq : q₀ = q := congrArg Config.state (hc₁.trans hc₂.symm)
    have hs : s₀ = s := Stacks.eq_single_iff.mp (congrArg Config.contents (hc₁.trans hc₂.symm))
    subst hq
    subst hs
    exact ⟨q₀, [], [], s₀, [], [], rfl, rfl, rfl, .refl, .refl⟩
  | @stepL c₁ μ c₂ μs' c₃ htr hrest ih =>
    subst hc₁
    obtain ⟨q₁, σ₁⟩ := c₂
    have hσ₁ : σ₁ = Stacks.single (σ₁ 0) := Stacks.eq_single_iff.mpr rfl
    obtain ⟨p, v, w, u, μs₁, μs₂, hs₁, hs, hμs, h₁, h₂⟩ := ih (congrArg (Config.mk q₁) hσ₁.symm) hc₂
    obtain ⟨a, op⟩ := μ
    obtain ⟨hctrl, hop⟩ := configLTS_tr.mp htr
    cases op with
    | nop =>
      have hseq : σ₁ 0 = s₀ := Stacks.eq_single_iff.mp (Op.apply_nop.mp hop)
      refine ⟨p, v, w, u, (a, .nop) :: μs₁, μs₂, hseq ▸ hs₁, hs, by simp [hμs], ?_, h₂⟩
      exact .stepL (s2 := ⟨q₁, Stacks.single v⟩)
        (configLTS_tr.mpr ⟨hctrl, Op.apply_nop.mpr rfl⟩) h₁
    | pop i γ =>
      obtain ⟨t, hseq, ht⟩ := Op.apply_pop_single.mp hop
      obtain rfl : σ₁ 0 = t := Stacks.eq_single_iff.mp ht
      refine ⟨p, γ :: v, w, u, (a, .pop i γ) :: μs₁, μs₂, by rw [hseq, hs₁, List.cons_append], hs,
        by simp [hμs], ?_, h₂⟩
      exact .stepL (s2 := ⟨q₁, Stacks.single v⟩)
        (configLTS_tr.mpr ⟨hctrl, Op.apply_pop_single.mpr ⟨v, rfl, rfl⟩⟩) h₁
    | push i γ =>
      have hseq : σ₁ 0 = γ :: s₀ := Stacks.eq_single_iff.mp (Op.apply_push_single.mp hop)
      cases v with
      | nil =>
        have hu : u = γ :: s₀ := by simpa [hseq] using hs₁.symm
        rw [Stacks.empty_eq_single] at h₁ h₂
        have h₁' : M.configLTS.MTr ⟨q₁, Stacks.single [γ]⟩ μs₁ ⟨p, Stacks.single [γ]⟩ := by
          simpa using configLTS_mTr_append_right (u := [γ]) h₁
        have h₂' : M.configLTS.MTr ⟨p, Stacks.single [γ]⟩ μs₂ ⟨q, Stacks.single (w ++ [γ])⟩ := by
          simpa using configLTS_mTr_append_right (u := [γ]) h₂
        refine ⟨q₀, [], w ++ [γ], s₀, [], (a, .push i γ) :: (μs₁ ++ μs₂), rfl, ?_,
          by simp [hμs], .refl, ?_⟩
        · rw [hs, hu, List.append_assoc, List.singleton_append]
        · exact .stepL (s2 := ⟨q₁, Stacks.single [γ]⟩)
            (configLTS_tr.mpr ⟨hctrl, Stacks.empty_eq_single ▸ Op.apply_push_single.mpr rfl⟩)
            (h₁'.comp _ h₂')
      | cons γ' v' =>
        have hcons : γ :: s₀ = γ' :: (v' ++ u) := by simpa [hseq] using hs₁
        obtain ⟨rfl, hs₀⟩ := List.cons.inj hcons
        refine ⟨p, v', w, u, (a, .push i γ) :: μs₁, μs₂, hs₀, hs, by simp [hμs], ?_, h₂⟩
        exact .stepL (s2 := ⟨q₁, Stacks.single (γ :: v')⟩)
          (configLTS_tr.mpr ⟨hctrl, Op.apply_push_single.mpr rfl⟩) h₁

/-! ### Finite-automaton characterization of empty-stack reachability -/

private theorem WellNestedReach.trans {M : MPDA n State Symbol Γ} {s₁ s₂ s₃ : State}
    (h₁ : M.WellNestedReach s₁ s₂) (h₂ : M.WellNestedReach s₂ s₃) :
    M.WellNestedReach s₁ s₃ := by
  obtain ⟨w₁, hw₁, hr₁⟩ := wellNestedReach_iff.mp h₁
  obtain ⟨w₂, hw₂, hr₂⟩ := wellNestedReach_iff.mp h₂
  exact wellNestedReach_iff.mpr ⟨w₁ ++ w₂, hw₁.append hw₂, hr₁.comp _ hr₂⟩

private theorem WellNestedReach.configLTS_mTr_single {M : MPDA 1 State Symbol Γ}
    {s₁ s₂ : State} (h : M.WellNestedReach s₁ s₂) (u : List Γ) :
    ∃ μs, M.configLTS.MTr ⟨s₁, Stacks.single u⟩ μs ⟨s₂, Stacks.single u⟩ := by
  obtain ⟨w, hw, hr⟩ := wellNestedReach_iff.mp h
  exact ⟨w, hw.configLTS_mTr hr (Stacks.single u)⟩

/-- The stack-symbol LTS whose transitions perform a push of `γ` followed by a well-nested loop. -/
private def pushLTS (M : MPDA 1 State Symbol Γ) : LTS State Γ where
  Tr r₁ γ r₂ := ∃ r' a, M.Tr r₁ (a, .push 0 γ) r' ∧ M.WellNestedReach r' r₂

/-- Finite-state NFA over `State` accepting the reversals of stacks reachable from `⟨p, []⟩` to
state `q`. -/
private def pushNA (M : MPDA 1 State Symbol Γ) (p q : State) : NA.FinAcc State Γ where
  toLTS := pushLTS M
  start := {r | M.WellNestedReach p r}
  accept := {q}

private theorem pushNA_accepts_append_wellNestedReach {M : MPDA 1 State Symbol Γ}
    {p q₁ q₂ : State} {w : List Γ}
    (hacc : Accepts (pushNA M p q₁) w) (hwn : M.WellNestedReach q₁ q₂) :
    Accepts (pushNA M p q₂) w := by
  obtain ⟨r₀, hr₀, _, rfl, hmtr⟩ := hacc
  cases w using List.reverseRecOn with
  | nil =>
    obtain rfl := LTS.MTr.nil_eq _ hmtr
    exact ⟨q₂, hr₀.trans hwn, q₂, rfl, .refl⟩
  | append_singleton w' γ =>
    obtain ⟨r₁, h₁, h₂⟩ := LTS.MTr.split hmtr
    obtain ⟨r', a, hpush, hwn'⟩ := (LTS.MTr.singleton_iff _ _ _ _).mp h₂
    exact ⟨r₀, hr₀, q₂, rfl, h₁.stepR _ ⟨r', a, hpush, hwn'.trans hwn⟩⟩

private theorem accepts_pushNA_reverse_of_mTr {M : MPDA 1 State Symbol Γ}
    {p q : State} {s : List Γ} {μs : List (Symbol × Op 1 Γ)}
    (h : M.configLTS.MTr ⟨p, Stacks.empty⟩ μs ⟨q, Stacks.single s⟩) :
    Accepts (pushNA M p q) s.reverse := by
  induction μs using List.reverseRecOn generalizing q s with
  | nil =>
    obtain ⟨rfl, hs⟩ := Config.mk.inj (LTS.MTr.nil_eq _ h)
    obtain rfl : ([] : List Γ) = s := Stacks.eq_single_iff.mp (Stacks.empty_eq_single.symm.trans hs)
    exact ⟨p, .refl p, p, rfl, .refl⟩
  | append_singleton μs μ ih =>
    obtain ⟨⟨q₁, σ₁⟩, h₁, h₂⟩ := LTS.MTr.split h
    rw [(Stacks.eq_single_iff (σ := σ₁)).mpr rfl] at h₁ h₂
    have ih₁ := ih h₁
    obtain ⟨a, op⟩ := μ
    obtain ⟨hctrl, hop⟩ := configLTS_tr.mp ((LTS.MTr.singleton_iff _ _ _ _).mp h₂)
    cases op with
    | nop =>
      obtain rfl : s = σ₁ 0 := Stacks.eq_single_iff.mp (Op.apply_nop.mp hop)
      exact pushNA_accepts_append_wellNestedReach ih₁ (.nop hctrl (.refl q))
    | push i γ =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : s = γ :: σ₁ 0 := Stacks.eq_single_iff.mp (Op.apply_push_single.mp hop)
      obtain ⟨r₀, hr₀, _, rfl, hmtr⟩ := ih₁
      rw [List.reverse_cons]
      exact ⟨r₀, hr₀, q, rfl, hmtr.stepR _ ⟨q, a, hctrl, .refl q⟩⟩
    | pop i γ =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain ⟨t, hpop, ht⟩ := Op.apply_pop_single.mp hop
      obtain rfl : s = t := Stacks.eq_single_iff.mp ht
      rw [hpop, List.reverse_cons] at ih₁
      obtain ⟨r₀, hr₀, _, rfl, hmtr⟩ := ih₁
      obtain ⟨r₁, hm₁, hm₂⟩ := LTS.MTr.split hmtr
      obtain ⟨r', b, hpush, hwn⟩ := (LTS.MTr.singleton_iff _ _ _ _).mp hm₂
      exact pushNA_accepts_append_wellNestedReach (q₁ := r₁) ⟨r₀, hr₀, r₁, rfl, hm₁⟩
        (.pushPop hpush hwn hctrl (.refl q))

private theorem exists_mTr_of_accepts_pushNA_reverse {M : MPDA 1 State Symbol Γ}
    {p q : State} {s : List Γ} (h : Accepts (pushNA M p q) s.reverse) :
    ∃ μs, M.configLTS.MTr ⟨p, Stacks.empty⟩ μs ⟨q, Stacks.single s⟩ := by
  induction s generalizing q with
  | nil =>
    obtain ⟨r₀, hr₀, _, rfl, hmtr⟩ := h
    obtain rfl := LTS.MTr.nil_eq _ hmtr
    simpa [Stacks.empty_eq_single] using hr₀.configLTS_mTr_single []
  | cons γ t ih =>
    rw [List.reverse_cons] at h
    obtain ⟨r₀, hr₀, _, rfl, hmtr⟩ := h
    obtain ⟨r₁, h₁, h₂⟩ := LTS.MTr.split hmtr
    obtain ⟨r', a, hpush, hwn⟩ := (LTS.MTr.singleton_iff _ _ _ _).mp h₂
    obtain ⟨μs₁, hrun₁⟩ := ih (q := r₁) ⟨r₀, hr₀, r₁, rfl, h₁⟩
    obtain ⟨μs₂, hrun₂⟩ := hwn.configLTS_mTr_single (γ :: t)
    exact ⟨μs₁ ++ (a, .push 0 γ) :: μs₂,
      hrun₁.comp _ (.stepL (configLTS_tr.mpr ⟨hpush, Op.apply_push_single.mpr rfl⟩) hrun₂)⟩

private def emptyReachStacks (M : MPDA 1 State Symbol Γ) (p q : State) : Language Γ :=
  {w | ∃ μs, M.configLTS.MTr ⟨p, Stacks.empty⟩ μs ⟨q, Stacks.single w⟩}

private theorem isRegular_emptyReachStacks [Finite State] (M : MPDA 1 State Symbol Γ)
    (p q : State) :
    (emptyReachStacks M p q).IsRegular := by
  rw [← IsRegular.reverse_iff]
  have heq : (emptyReachStacks M p q).reverse = language (pushNA M p q) :=
    Set.ext fun w =>
      ⟨fun ⟨_, h⟩ =>
          (Acceptor.mem_language _ w).mpr (by simpa using accepts_pushNA_reverse_of_mTr h),
        fun h =>
          exists_mTr_of_accepts_pushNA_reverse (by simpa using (Acceptor.mem_language _ w).mp h)⟩
  rw [heq]
  exact IsRegular.of_nfa (pushNA M p q)

/-! ### Accessible, co-accessible, and accepting-run stack languages -/

/-- The language of stack contents reachable in control state `q` from configurations whose initial
stack belongs to `init q₀`. -/
def reachableStacks (M : MPDA 1 State Symbol Γ) (init : State → Language Γ)
    (q : State) : Language Γ :=
  {s | ∃ q₀ s₀ μs, s₀ ∈ init q₀ ∧
    M.configLTS.MTr ⟨q₀, Stacks.single s₀⟩ μs ⟨q, Stacks.single s⟩}

@[simp]
theorem mem_reachableStacks {M : MPDA 1 State Symbol Γ} {init : State → Language Γ}
    {q : State} {s : List Γ} :
    s ∈ M.reachableStacks init q ↔ ∃ q₀ s₀ μs, s₀ ∈ init q₀ ∧
      M.configLTS.MTr ⟨q₀, Stacks.single s₀⟩ μs ⟨q, Stacks.single s⟩ :=
  Iff.rfl

/-- The language of stack contents in control state `q` that can reach an accepting configuration
with stack in `final qf`. -/
def coaccessibleStacks (M : MPDA 1 State Symbol Γ) (final : State → Language Γ)
    (q : State) : Language Γ :=
  {s | ∃ qf sf μs, sf ∈ final qf ∧
    M.configLTS.MTr ⟨q, Stacks.single s⟩ μs ⟨qf, Stacks.single sf⟩}

@[simp]
theorem mem_coaccessibleStacks {M : MPDA 1 State Symbol Γ} {final : State → Language Γ}
    {q : State} {s : List Γ} :
    s ∈ M.coaccessibleStacks final q ↔ ∃ qf sf μs, sf ∈ final qf ∧
      M.configLTS.MTr ⟨q, Stacks.single s⟩ μs ⟨qf, Stacks.single sf⟩ :=
  Iff.rfl

/-- Co-accessible stacks in `M` coincide with accessible stacks in `M.reverse`. -/
theorem coaccessibleStacks_eq_reverse_reachableStacks (M : MPDA 1 State Symbol Γ)
    (final : State → Language Γ) (q : State) :
    M.coaccessibleStacks final q = M.reverse.reachableStacks final q := by
  ext s
  simp only [mem_coaccessibleStacks, mem_reachableStacks, reverse_configLTS_mTr]
  constructor
  · rintro ⟨qf, sf, μs, hsf, h⟩
    refine ⟨qf, sf, μs.reverse.map fun μ => (μ.1, μ.2.reverse), hsf, ?_⟩
    rwa [reverse_map_revOp_involutive]
  · rintro ⟨qf, sf, μs, hsf, h⟩
    exact ⟨qf, sf, _, hsf, h⟩

/-- The language of stack contents occurring at control states in `S` along runs from `init` to
`final`. -/
def acceptingRunStacksOn (M : MPDA 1 State Symbol Γ) (init final : State → Language Γ)
    (S : Set State) : Language Γ :=
  {s | ∃ q ∈ S, s ∈ M.reachableStacks init q ∧ s ∈ M.coaccessibleStacks final q}

@[simp]
theorem mem_acceptingRunStacksOn {M : MPDA 1 State Symbol Γ} {init final : State → Language Γ}
    {S : Set State} {s : List Γ} :
    s ∈ M.acceptingRunStacksOn init final S ↔
      ∃ q ∈ S, s ∈ M.reachableStacks init q ∧ s ∈ M.coaccessibleStacks final q :=
  Iff.rfl

/-- The pushdown store language of `M`: all stack contents occurring on accepting runs from `init`
to `final`. -/
def acceptingRunStacks (M : MPDA 1 State Symbol Γ) (init final : State → Language Γ) :
    Language Γ :=
  M.acceptingRunStacksOn init final Set.univ

theorem mem_acceptingRunStacks_iff {M : MPDA 1 State Symbol Γ} {init final : State → Language Γ}
    {s : List Γ} :
    s ∈ M.acceptingRunStacks init final ↔
      ∃ q₀ s₀ q qf sf μs₁ μs₂, s₀ ∈ init q₀ ∧ sf ∈ final qf ∧
        M.configLTS.MTr ⟨q₀, Stacks.single s₀⟩ μs₁ ⟨q, Stacks.single s⟩ ∧
        M.configLTS.MTr ⟨q, Stacks.single s⟩ μs₂ ⟨qf, Stacks.single sf⟩ := by
  simp only [acceptingRunStacks, mem_acceptingRunStacksOn, Set.mem_univ, true_and,
    mem_reachableStacks, mem_coaccessibleStacks]
  constructor
  · rintro ⟨q, ⟨q₀, s₀, μs₁, hs₀, h₁⟩, ⟨qf, sf, μs₂, hsf, h₂⟩⟩
    exact ⟨q₀, s₀, q, qf, sf, μs₁, μs₂, hs₀, hsf, h₁, h₂⟩
  · rintro ⟨q₀, s₀, q, qf, sf, μs₁, μs₂, hs₀, hsf, h₁, h₂⟩
    exact ⟨q, ⟨q₀, s₀, μs₁, hs₀, h₁⟩, ⟨qf, sf, μs₂, hsf, h₂⟩⟩

/-- For a finite-control `1`-stack pushdown automaton and a regular family of initial stack
languages per control state, the accessible stack contents in each control state form a regular
language. -/
theorem isRegular_reachableStacks [Finite State] (M : MPDA 1 State Symbol Γ)
    {init : State → Language Γ} (hinit : ∀ q₀, (init q₀).IsRegular) (q : State) :
    (M.reachableStacks init q).IsRegular := by
  let popReach : State → State → Language Γ := fun q₀ p =>
    {v | ∃ μs, M.configLTS.MTr ⟨q₀, Stacks.single v⟩ μs ⟨p, Stacks.empty⟩}
  let quot : State → State → Language Γ := fun q₀ p =>
    {u | ∃ v ∈ popReach q₀ p, v ++ u ∈ init q₀}
  have heq : M.reachableStacks init q =
      ⨆ x ∈ (Set.univ : Set (State × State)), emptyReachStacks M x.2 q * quot x.1 x.2 := by
    ext s
    rw [mem_reachableStacks, Language.mem_biSup]
    constructor
    · rintro ⟨q₀, s₀, μs, hs₀, h⟩
      obtain ⟨p, v, w, u, μs₁, μs₂, rfl, rfl, _, h₁, h₂⟩ := configLTS_mTr_decomp h
      refine ⟨(q₀, p), Set.mem_univ _, w, ⟨μs₂, h₂⟩, u, ⟨v, ⟨μs₁, h₁⟩, hs₀⟩, rfl⟩
    · rintro ⟨⟨q₀, p⟩, -, w, ⟨μs₂, h₂⟩, u, ⟨v, ⟨μs₁, h₁⟩, hs₀⟩, rfl⟩
      rw [Stacks.empty_eq_single] at h₁ h₂
      have h₁' : M.configLTS.MTr ⟨q₀, Stacks.single (v ++ u)⟩ μs₁ ⟨p, Stacks.single u⟩ := by
        simpa using configLTS_mTr_append_right (u := u) h₁
      have h₂' : M.configLTS.MTr ⟨p, Stacks.single u⟩ μs₂ ⟨q, Stacks.single (w ++ u)⟩ := by
        simpa using configLTS_mTr_append_right (u := u) h₂
      exact ⟨q₀, v ++ u, μs₁ ++ μs₂, hs₀, h₁'.comp _ h₂'⟩
  rw [heq]
  exact Cslib.Language.IsRegular.iSup fun x _ =>
    Cslib.Language.IsRegular.mul (isRegular_emptyReachStacks M x.2 q)
      (Cslib.Language.IsRegular.leftQuotient (popReach x.1 x.2) (hinit x.1))

/-- For a finite-control `1`-stack pushdown automaton and a regular family of accepting stack
languages per control state, the co-accessible stack contents in each control state form a regular
language. -/
theorem isRegular_coaccessibleStacks [Finite State] (M : MPDA 1 State Symbol Γ)
    {final : State → Language Γ} (hfinal : ∀ qf, (final qf).IsRegular) (q : State) :
    (M.coaccessibleStacks final q).IsRegular := by
  rw [coaccessibleStacks_eq_reverse_reachableStacks]
  exact M.reverse.isRegular_reachableStacks hfinal q

/-- For a finite-control `1`-stack pushdown automaton with regular initial and accepting stack sets
per control state, the stack contents occurring at control states in `S` on accepting runs form a
regular language. -/
theorem isRegular_acceptingRunStacksOn [Finite State] (M : MPDA 1 State Symbol Γ)
    {init final : State → Language Γ}
    (hinit : ∀ q₀, (init q₀).IsRegular) (hfinal : ∀ qf, (final qf).IsRegular)
    (S : Set State) :
    (M.acceptingRunStacksOn init final S).IsRegular := by
  have heq : M.acceptingRunStacksOn init final S =
      ⨆ q ∈ S, M.reachableStacks init q ⊓ M.coaccessibleStacks final q := by
    ext s
    simp [Language.mem_biSup, Language.mem_inf]
  rw [heq]
  exact IsRegular.iSup fun q _ =>
    (M.isRegular_reachableStacks hinit q).inf (M.isRegular_coaccessibleStacks hfinal q)

/-- Theorem 5.3 in Section 5.3 (`1997CFLPDA.pdf`, p. 42) of [AutebertBerstelBoasson1997]: for a
finite-control `1`-stack pushdown automaton with regular initial and accepting stack sets per
control state, the pushdown store language of stacks occurring on accepting runs is regular. -/
theorem isRegular_acceptingRunStacks [Finite State] (M : MPDA 1 State Symbol Γ)
    {init final : State → Language Γ}
    (hinit : ∀ q₀, (init q₀).IsRegular) (hfinal : ∀ qf, (final qf).IsRegular) :
    (M.acceptingRunStacks init final).IsRegular :=
  M.isRegular_acceptingRunStacksOn hinit hfinal Set.univ

/-! ### Standard acceptance modes -/

/-- The four standard pushdown acceptance modes of [AutebertBerstelBoasson1997, §5.1]: final
states, empty store, final states with empty store, and topmost stack symbols. -/
inductive AcceptanceMode (State Γ : Type*) where
  /-- Acceptance by reaching a control state in `accept`, with arbitrary stack contents. -/
  | finalState (accept : Set State)
  /-- Acceptance by emptying the pushdown store, in any control state. -/
  | emptyStore
  /-- Acceptance by reaching a control state in `accept` with an empty pushdown store. -/
  | emptyStoreAndFinalState (accept : Set State)
  /-- Acceptance by having a topmost stack symbol in `top`, in any control state. -/
  | topSymbol (top : Set Γ)

/-- The accepting stack language per control state for each standard acceptance mode. -/
@[expose] def AcceptanceMode.stacks : AcceptanceMode State Γ → State → Language Γ
  | .finalState F, q => { _s | q ∈ F }
  | .emptyStore, _ => 1
  | .emptyStoreAndFinalState F, q => { s | q ∈ F ∧ s = [] }
  | .topSymbol Z₀, _ => { s | ∃ γ ∈ Z₀, ∃ t, s = γ :: t }

/-- Every standard acceptance mode assigns a regular accepting stack language to every state. -/
theorem AcceptanceMode.isRegular_stacks (mode : AcceptanceMode State Γ) (q : State) :
    (mode.stacks q).IsRegular := by
  cases mode with
  | finalState F =>
    by_cases hq : q ∈ F
    · have heq : (AcceptanceMode.finalState F : AcceptanceMode State Γ).stacks q = ⊤ :=
        Set.ext fun _ => iff_of_true hq trivial
      rw [heq]
      exact IsRegular.top
    · have heq : (AcceptanceMode.finalState F : AcceptanceMode State Γ).stacks q = 0 :=
        Set.ext fun _ => iff_of_false hq id
      rw [heq]
      exact IsRegular.zero
  | emptyStore => exact IsRegular.one
  | emptyStoreAndFinalState F =>
    by_cases hq : q ∈ F
    · have heq :
          (AcceptanceMode.emptyStoreAndFinalState F : AcceptanceMode State Γ).stacks q = 1 :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
      rw [heq]
      exact IsRegular.one
    · have heq :
          (AcceptanceMode.emptyStoreAndFinalState F : AcceptanceMode State Γ).stacks q = 0 :=
        Set.ext fun _ => iff_of_false (fun h => hq h.1) id
      rw [heq]
      exact IsRegular.zero
  | topSymbol Z₀ =>
    have heq : (AcceptanceMode.topSymbol Z₀ : AcceptanceMode State Γ).stacks q =
        {w : List Γ | ∃ γ t, w = γ :: t ∧ γ ∈ Z₀} := by
      ext w
      simp [AcceptanceMode.stacks, and_comm]
    rw [heq]
    exact IsRegular.setOf_head (· ∈ Z₀)

/-- Theorem 5.3 of [AutebertBerstelBoasson1997] for any of the four standard acceptance modes. -/
theorem isRegular_acceptingRunStacks_of_mode [Finite State] (M : MPDA 1 State Symbol Γ)
    {init : State → Language Γ} (hinit : ∀ q₀, (init q₀).IsRegular)
    (mode : AcceptanceMode State Γ) :
    (M.acceptingRunStacks init mode.stacks).IsRegular :=
  M.isRegular_acceptingRunStacks hinit mode.isRegular_stacks

/-- Regularity of the stack contents occurring on accepting runs under `MPDA`'s `Acceptor`
convention (starting in `M.start` with empty stack and ending in `M.accept` with empty stack). -/
theorem isRegular_acceptingRunStacks_acceptor [Finite State] (M : MPDA 1 State Symbol Γ) :
    Language.IsRegular ({s : List Γ |
      ∃ q₀ ∈ M.start, ∃ qf ∈ M.accept, ∃ q μs₁ μs₂,
        M.configLTS.MTr ⟨q₀, Stacks.empty⟩ μs₁ ⟨q, Stacks.single s⟩ ∧
        M.configLTS.MTr ⟨q, Stacks.single s⟩ μs₂ ⟨qf, Stacks.empty⟩} : Language Γ) := by
  let init : State → Language Γ := (AcceptanceMode.emptyStoreAndFinalState M.start).stacks
  let final : State → Language Γ := (AcceptanceMode.emptyStoreAndFinalState M.accept).stacks
  have heq : ({s : List Γ |
      ∃ q₀ ∈ M.start, ∃ qf ∈ M.accept, ∃ q μs₁ μs₂,
        M.configLTS.MTr ⟨q₀, Stacks.empty⟩ μs₁ ⟨q, Stacks.single s⟩ ∧
        M.configLTS.MTr ⟨q, Stacks.single s⟩ μs₂ ⟨qf, Stacks.empty⟩} : Language Γ) =
      M.acceptingRunStacks init final := by
    ext s
    change (∃ q₀ ∈ M.start, ∃ qf ∈ M.accept, ∃ q μs₁ μs₂,
        M.configLTS.MTr ⟨q₀, Stacks.empty⟩ μs₁ ⟨q, Stacks.single s⟩ ∧
        M.configLTS.MTr ⟨q, Stacks.single s⟩ μs₂ ⟨qf, Stacks.empty⟩) ↔
      s ∈ M.acceptingRunStacks init final
    rw [mem_acceptingRunStacks_iff]
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, q, μs₁, μs₂, h₁, h₂⟩
      exact ⟨q₀, [], q, qf, [], μs₁, μs₂, ⟨hq₀, rfl⟩, ⟨hqf, rfl⟩, h₁, h₂⟩
    · rintro ⟨q₀, s₀, q, qf, sf, μs₁, μs₂, ⟨hq₀, rfl⟩, ⟨hqf, rfl⟩, h₁, h₂⟩
      exact ⟨q₀, hq₀, qf, hqf, q, μs₁, μs₂, h₁, h₂⟩
  rw [heq]
  exact M.isRegular_acceptingRunStacks
    (AcceptanceMode.emptyStoreAndFinalState M.start).isRegular_stacks
    (AcceptanceMode.emptyStoreAndFinalState M.accept).isRegular_stacks

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity: a two-state `MPDA 1` pushing and popping `false` visits arbitrarily deep stacks
`List.replicate k false` on accepting runs, and its pushdown store language is regular. -/
private example :
    ∃ M : MPDA 1 Bool Unit Bool,
      (∀ k : ℕ, List.replicate k false ∈ M.acceptingRunStacks
        (AcceptanceMode.emptyStoreAndFinalState M.start).stacks
        (AcceptanceMode.emptyStoreAndFinalState M.accept).stacks) ∧
      (M.acceptingRunStacks
        (AcceptanceMode.emptyStoreAndFinalState M.start).stacks
        (AcceptanceMode.emptyStoreAndFinalState M.accept).stacks).IsRegular := by
  let M : MPDA 1 Bool Unit Bool :=
    { Tr := fun s μ s' =>
        (s = false ∧ μ = ((), .push 0 false) ∧ s' = false) ∨
        (s = false ∧ μ = ((), .nop) ∧ s' = true) ∨
        (s = true ∧ μ = ((), .pop 0 false) ∧ s' = true)
      start := {false}
      accept := {true} }
  have hpush : M.Tr false ((), .push 0 false) false := Or.inl ⟨rfl, rfl, rfl⟩
  have hnop : M.Tr false ((), .nop) true := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hpop : M.Tr true ((), .pop 0 false) true := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  refine ⟨M, fun k => ?_, M.isRegular_acceptingRunStacks
    (AcceptanceMode.emptyStoreAndFinalState M.start).isRegular_stacks
    (AcceptanceMode.emptyStoreAndFinalState M.accept).isRegular_stacks⟩
  rw [mem_acceptingRunStacks_iff]
  have h₁ : M.configLTS.MTr ⟨false, Stacks.empty⟩ (List.replicate k ((), .push 0 false))
      ⟨false, Stacks.single (List.replicate k false)⟩ := by
    convert configLTS_mTr_replicate_push hpush k Stacks.empty using 2
    symm
    exact Stacks.eq_single_iff.mpr (by simp [Stacks.empty])
  have h₂ : M.configLTS.MTr ⟨false, Stacks.single (List.replicate k false)⟩
      (((), .nop) :: List.replicate k ((), .pop 0 false)) ⟨true, Stacks.empty⟩ := by
    refine .stepL (s2 := ⟨true, Stacks.single (List.replicate k false)⟩)
      (configLTS_tr.mpr ⟨hnop, Op.apply_nop.mpr rfl⟩) ?_
    convert configLTS_mTr_replicate_pop hpop k Stacks.empty using 2
    symm
    exact Stacks.eq_single_iff.mpr (by simp [Stacks.empty])
  exact ⟨false, [], false, true, [], _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h₁, h₂⟩

/-- Sharpness of the regularity hypothesis on accepting stack predicates: without requiring
`final q` to be regular, even a one-state `MPDA 1` starting from the empty stack can have a
non-regular pushdown store language. -/
private example :
    ∃ (M : MPDA 1 Unit Unit Bool) (final : Unit → Language Bool),
      ¬ (M.acceptingRunStacks
        (AcceptanceMode.emptyStoreAndFinalState M.start).stacks final).IsRegular := by
  let M : MPDA 1 Unit Unit Bool :=
    { Tr := fun _ μ _ => ∃ γ, μ = ((), .push 0 γ), start := {()}, accept := {()} }
  let L : Language Bool := {w | ∃ m n, m ≤ n ∧ w = List.replicate m false ++ List.replicate n true}
  have hreach : ∀ w : List Bool,
      ∃ μs, M.configLTS.MTr ⟨(), Stacks.empty⟩ μs ⟨(), Stacks.single w⟩ := by
    intro w
    induction w with
    | nil => exact ⟨[], .refl⟩
    | cons γ t ih =>
      obtain ⟨μs, hμs⟩ := ih
      exact ⟨μs ++ [((), .push 0 γ)],
        hμs.stepR _ (configLTS_tr.mpr ⟨⟨γ, rfl⟩, Op.apply_push_single.mpr rfl⟩)⟩
  have hpush_suffix : ∀ {s s' : List Bool} {μs : List (Unit × Op 1 Bool)},
      M.configLTS.MTr ⟨(), Stacks.single s⟩ μs ⟨(), Stacks.single s'⟩ → ∃ u, s' = u ++ s := by
    intro s s' μs h
    induction μs generalizing s with
    | nil =>
      exact ⟨[], (Stacks.eq_single_iff.mp (congrArg Config.contents (LTS.MTr.nil_eq _ h))).symm⟩
    | cons μ μs' ih =>
      obtain ⟨⟨⟨⟩, σ₁⟩, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
      obtain ⟨⟨γ, rfl⟩, hop⟩ := configLTS_tr.mp htr
      obtain rfl := Op.apply_push_single.mp hop
      obtain ⟨u, hu⟩ := ih hrest
      exact ⟨u ++ [γ], by rw [hu, List.append_assoc, List.singleton_append]⟩
  have heq : M.acceptingRunStacks
      (AcceptanceMode.emptyStoreAndFinalState M.start).stacks (fun _ => L) = L := by
    refine Set.ext fun s => (mem_acceptingRunStacks_iff).trans ⟨?_, fun hs => ?_⟩
    · rintro ⟨_, _, ⟨⟩, ⟨⟩, sf, _, _, _, ⟨m, n, hmn, hsf⟩, _, h₂⟩
      obtain ⟨u, hu⟩ := hpush_suffix h₂
      rcases List.append_eq_append_iff.mp (hsf ▸ hu).symm with ⟨a, ha_u, ha_s⟩ | ⟨_, _, ha_s⟩
      · have ha_eq : a = List.replicate a.length false := List.eq_replicate_iff.mpr
          ⟨rfl, fun _ hx => List.eq_of_mem_replicate (ha_u ▸ List.mem_append_right _ hx)⟩
        have hlen : a.length ≤ m :=
          Nat.le_of_add_left_le (by simpa using (congrArg List.length ha_u).symm.le)
        exact ⟨a.length, n, hlen.trans hmn, by rw [ha_s, ha_eq, List.length_replicate]⟩
      · exact ⟨0, s.length, Nat.zero_le _, by
          simpa using List.eq_replicate_iff.mpr
            ⟨rfl, fun _ hx => List.eq_of_mem_replicate (ha_s ▸ List.mem_append_right _ hx)⟩⟩
    · obtain ⟨μs, hμs⟩ := hreach s
      exact ⟨(), [], (), (), s, μs, [], ⟨rfl, rfl⟩, hs, hμs, .refl⟩
  refine ⟨M, fun _ => L, fun ⟨Q, hfin, dfa, hacc⟩ => ?_⟩
  rw [heq] at hacc
  have : Finite Q := Fintype.finite hfin
  obtain ⟨i, j, hij, heval⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => dfa.eval (List.replicate k false))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heval.symm (by omega)
  have hev : dfa.eval (List.replicate j false ++ List.replicate i true) =
      dfa.eval (List.replicate i false ++ List.replicate i true) := by
    simp only [DFA.eval, DFA.evalFrom_of_append]
    exact congrArg (dfa.evalFrom · (List.replicate i true)) heval.symm
  obtain ⟨m, n, hmn, hword⟩ : List.replicate j false ++ List.replicate i true ∈ L := by
    rw [← hacc, DFA.mem_accepts, hev, ← DFA.mem_accepts, hacc]
    exact ⟨i, i, le_rfl, rfl⟩
  have hcf := congrArg (List.count false) hword
  have hct := congrArg (List.count true) hword
  simp [List.count_replicate] at hcf hct
  omega

end Cslib.Automata.MPDA
