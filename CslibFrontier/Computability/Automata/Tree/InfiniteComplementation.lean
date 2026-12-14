/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import CslibFrontier.Computability.Automata.Tree.Infinite
public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
import CslibFrontier.Computability.Automata.Omega.InfiniteParityGameDeterminacy
import CslibFrontier.Computability.Automata.Omega.LAR
import CslibFrontier.Computability.Automata.Omega.PitermanDeterminization
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Basic.Finite.Sum

/-!
# Complementation of Parity, Rabin, and Muller Infinite-Tree Automata

Builds directly on `Cslib.Automata.Tree.InfTree`, `Cslib.Automata.Tree.ParityTreeAutomaton`, and
`Cslib.Automata.DA.Parity` / `DA.Muller.toParity` (`CslibFrontier.Computability.Automata.Omega.LAR`)
to prove **Rabin's Complementation Theorem** for parity, Rabin, and Muller automata on infinite
binary trees ([Rabin1969], [Thomas1997] §6.2, Theorem 6.3), together with effective closure under
complementation, union, intersection, and letter projection.

## Construction

Given a finite parity tree automaton `A : ParityTreeAutomaton (Fin n) α` with decidable `start` and
`Tr` over an arbitrary alphabet `α : Type u`, membership `t ∈ A.language` is equivalent to Player
Even winning the countably infinite bounded-priority **acceptance parity game** `acceptGame A t`
from `.init`. By uniform positional determinacy of bounded-priority parity games on arbitrary arenas
(`ParityGame.positional_determinacy_of_prio_le`), `t ∉ A.language` holds iff Player Odd has a
positional winning strategy in `acceptGame A t` from `.init`.

A positional Odd strategy on `t` assigns to each tree node `u : List Bool` a local direction choice
`f : Choice n := Fin n × Fin n × Fin n → Bool`. Such a choice tree `c : InfTree (Choice n)` is
Odd-winning iff every branch word `k ↦ (t (branchPrefix π k), c (branchPrefix π k), π k)` is
rejected by the computable path Büchi automaton `pathBuchi A`. Applying computable Piterman
determinization (`pitermanDetParity`) and deterministic parity complementation (`DA.Parity.compl`)
yields `D := (pitermanDetParity (pathBuchi A)).compl`, whose deterministic transitions lifted by
existential guessing of `f : Choice n` define the computable complement automaton `A.compl`.

## Main definitions

* `Cslib.Automata.Tree.ParityTreeAutomaton.reindex`, `bot`, `top`, `forallNode`, `interSafety`:
  basic combinators and computable decidability instances for `ParityTreeAutomaton`.
* `Cslib.Automata.Tree.ParityTreeAutomaton.compl`, `ParityTreeAutomaton.inter`: computable
  complementation and intersection on `ParityTreeAutomaton (Fin n) α`.
* `Cslib.Automata.Tree.RabinTreeAutomaton`, `Cslib.Automata.Tree.MullerTreeAutomaton`: top-down
  nondeterministic Rabin and Muller automata on infinite binary trees `InfTree α`.
* `Cslib.Automata.Tree.IsParityTreeRegular`, `Cslib.Automata.Tree.IsRabinTreeRegular`,
  `Cslib.Automata.Tree.IsMullerTreeRegular`: infinite-tree regularity predicates.

## Main results

* `Cslib.Automata.Tree.ParityTreeAutomaton.language_compl`: `A.compl.language = A.languageᶜ`
  ([Rabin1969], [Thomas1997] Theorem 6.3).
* `Cslib.Automata.Tree.ParityTreeAutomaton.language_inter`:
  `(A.inter B).language = A.language ∩ B.language`.
* `Cslib.Automata.Tree.isParityTreeRegular_iff_isRabinTreeRegular`,
  `Cslib.Automata.Tree.isParityTreeRegular_iff_isMullerTreeRegular`: equivalence of finite parity,
  Rabin, and Muller infinite-tree automata, reusing `DA.Muller.toParity_language_eq`
  ([GurevichHarrington1982], [Thomas1997] §6.1).
* `Cslib.Automata.Tree.IsParityTreeRegular.compl`, `IsRabinTreeRegular.compl`, and full Boolean and
  projection closure (`IsParityTreeRegular.{union, inter, map, empty, univ}`).

## References

* [Rabin1969]
* [GurevichHarrington1982]
* [Piterman2006]
* [Thomas1997]
-/

assert_not_exists Complex

public section

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.Omega
open Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Tree

universe u

/-! ### Part 1: Basic combinators and computable `Decidable` instances on `ParityTreeAutomaton` -/

namespace ParityTreeAutomaton

/-- Reindex the state space of a parity tree automaton along an equivalence `e : Q₁ ≃ Q₂`. -/
@[expose] def reindex {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂) (A : ParityTreeAutomaton Q₁ α) :
    ParityTreeAutomaton Q₂ α where
  start := {q | e.symm q ∈ A.start}
  Tr q a qL qR := A.Tr (e.symm q) a (e.symm qL) (e.symm qR)
  prio q := A.prio (e.symm q)

instance instDecidablePredReindexStart {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂)
    (A : ParityTreeAutomaton Q₁ α) [DecidablePred (· ∈ A.start)] :
    DecidablePred (· ∈ (A.reindex e).start) := fun q =>
  inferInstanceAs (Decidable (e.symm q ∈ A.start))

instance instDecidableReindexTr {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂)
    (A : ParityTreeAutomaton Q₁ α) [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable ((A.reindex e).Tr q a qL qR) := fun q a qL qR =>
  inferInstanceAs (Decidable (A.Tr (e.symm q) a (e.symm qL) (e.symm qR)))

/-- Reindexing states preserves the recognized infinite-tree language. -/
@[simp] theorem language_reindex {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂) (A : ParityTreeAutomaton Q₁ α) :
    (A.reindex e).language = A.language := by
  ext t
  constructor
  · rintro ⟨ρ, ⟨h0, htr⟩, hacc⟩
    exact ⟨fun u => e.symm (ρ u), ⟨h0, htr⟩, hacc⟩
  · rintro ⟨ρ, ⟨h0, htr⟩, hacc⟩
    refine ⟨fun u => e (ρ u), ⟨?_, fun u => ?_⟩, fun π => ?_⟩
    · simpa only [reindex, Set.mem_ofPred_eq, Equiv.symm_apply_apply] using h0
    · simpa only [reindex, Equiv.symm_apply_apply] using htr u
    · simpa only [AcceptsBranch, reindex, Equiv.symm_apply_apply] using hacc π

instance instDecidablePredUnionStart {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.union B).start) := fun s =>
  match s with
  | .inl q => decidable_of_iff (q ∈ A.start) (by simp [ParityTreeAutomaton.union])
  | .inr q => decidable_of_iff (q ∈ B.start) (by simp [ParityTreeAutomaton.union])

instance instDecidableUnionTr {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ∀ s a sL sR, Decidable ((A.union B).Tr s a sL sR)
  | .inl q, a, .inl qL, .inl qR => inferInstanceAs (Decidable (A.Tr q a qL qR))
  | .inr q, a, .inr qL, .inr qR => inferInstanceAs (Decidable (B.Tr q a qL qR))
  | .inl _, _, .inl _, .inr _ => isFalse id
  | .inl _, _, .inr _, _ => isFalse id
  | .inr _, _, .inl _, _ => isFalse id
  | .inr _, _, .inr _, .inl _ => isFalse id

/-- Empty 0-state parity tree automaton accepting no infinite binary trees. -/
@[expose] def bot {α : Type*} : ParityTreeAutomaton (Fin 0) α where
  start := ∅
  Tr q := q.elim0
  prio := Fin.elim0

instance instDecidablePredBotStart {α : Type*} : DecidablePred (· ∈ (bot (α := α)).start) :=
  fun q => q.elim0

instance instDecidableBotTr {α : Type*} : ∀ q a qL qR, Decidable ((bot (α := α)).Tr q a qL qR) :=
  fun q => q.elim0

/-- `ParityTreeAutomaton.bot` recognizes the empty infinite-tree language. -/
@[simp] theorem language_bot {α : Type*} : (bot (α := α)).language = ∅ := by
  ext t
  simp only [language, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ρ, _, _⟩
  exact (ρ []).elim0

/-- Universal 1-state parity tree automaton accepting every infinite binary tree. -/
@[expose] def top {α : Type*} : ParityTreeAutomaton (Fin 1) α where
  start := Set.univ
  Tr _ _ _ _ := True
  prio _ := 0

instance instDecidablePredTopStart {α : Type*} : DecidablePred (· ∈ (top (α := α)).start) :=
  fun _ => isTrue trivial

instance instDecidableTopTr {α : Type*} : ∀ q a qL qR, Decidable ((top (α := α)).Tr q a qL qR) :=
  fun _ _ _ _ => isTrue trivial

/-- `ParityTreeAutomaton.top` recognizes the universal infinite-tree language. -/
@[simp] theorem language_top {α : Type*} : (top (α := α)).language = Set.univ := by
  ext t
  simp only [language, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ⟨trivial, fun _ => trivial⟩, fun _ =>
    ⟨0, Even.zero, Frequently.of_forall fun _ => rfl, Eventually.of_forall fun _ => le_rfl⟩⟩

/-- 1-state safety parity tree automaton accepting trees whose every node satisfies `p`. -/
@[expose] def forallNode {α : Type*} (p : α → Bool) : ParityTreeAutomaton (Fin 1) α where
  start := Set.univ
  Tr _ a _ _ := p a = true
  prio _ := 0

instance instDecidablePredForallNodeStart {α : Type*} (p : α → Bool) :
    DecidablePred (· ∈ (forallNode p).start) := fun _ => isTrue trivial

instance instDecidableForallNodeTr {α : Type*} (p : α → Bool) :
    ∀ q a qL qR, Decidable ((forallNode p).Tr q a qL qR) := fun _ a _ _ =>
  inferInstanceAs (Decidable (p a = true))

/-- `forallNode p` recognizes `{t : InfTree α | ∀ u, p (t u) = true}`. -/
@[simp] theorem language_forallNode {α : Type*} (p : α → Bool) :
    (forallNode p).language = {t : InfTree α | ∀ u : List Bool, p (t u) = true} := by
  ext t
  simp only [language, IsAcceptingRun, IsRun, forallNode, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨_, htr⟩, _⟩ u => htr u, fun h =>
    ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ⟨trivial, h⟩, fun _ =>
      ⟨0, Even.zero, Frequently.of_forall fun _ => rfl,
        Eventually.of_forall fun _ => le_rfl⟩⟩⟩

/-- Product intersection of `A` with a safety parity tree automaton `B` (all priorities `0`). -/
@[expose] def interSafety {Q₁ Q₂ α : Type*} (A : ParityTreeAutomaton Q₁ α)
    (B : ParityTreeAutomaton Q₂ α) : ParityTreeAutomaton (Q₁ × Q₂) α where
  start := A.start ×ˢ B.start
  Tr s a sL sR := A.Tr s.1 a sL.1 sR.1 ∧ B.Tr s.2 a sL.2 sR.2
  prio s := A.prio s.1

instance instDecidablePredInterSafetyStart {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.interSafety B).start) := fun s =>
  inferInstanceAs (Decidable (s.1 ∈ A.start ∧ s.2 ∈ B.start))

instance instDecidableInterSafetyTr {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ∀ s a sL sR, Decidable ((A.interSafety B).Tr s a sL sR) := fun s a sL sR =>
  inferInstanceAs (Decidable (A.Tr s.1 a sL.1 sR.1 ∧ B.Tr s.2 a sL.2 sR.2))

/-- When every state of `B` has priority `0`, `A.interSafety B` accepts
`A.language ∩ B.language`. -/
theorem language_interSafety {Q₁ Q₂ α : Type*} (A : ParityTreeAutomaton Q₁ α)
    (B : ParityTreeAutomaton Q₂ α) (hB : ∀ q, B.prio q = 0) :
    (A.interSafety B).language = A.language ∩ B.language := by
  ext t
  simp only [language, IsAcceptingRun, IsRun, interSafety, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, ⟨⟨h0A, h0B⟩, htr⟩, hacc⟩
    refine ⟨⟨fun u => (ρ u).1, ⟨h0A, fun u => (htr u).1⟩, hacc⟩,
      ⟨fun u => (ρ u).2, ⟨h0B, fun u => (htr u).2⟩, fun _ =>
        ⟨0, Even.zero, Frequently.of_forall fun _ => hB _,
          Eventually.of_forall fun _ => le_of_eq (hB _)⟩⟩⟩
  · rintro ⟨⟨ρ₁, ⟨h0A, htrA⟩, haccA⟩, ⟨ρ₂, ⟨h0B, htrB⟩, _⟩⟩
    exact ⟨fun u => (ρ₁ u, ρ₂ u), ⟨⟨h0A, h0B⟩, fun u => ⟨htrA u, htrB u⟩⟩, haccA⟩

end ParityTreeAutomaton

/-! ### Part 2: Prefix-tracking tree walks, path Büchi automaton, and `ParityTreeAutomaton.compl` -/

private def stepWalkFrom {S : Type*} (step : List Bool → S → Bool → S) :
    List Bool → S → List Bool → S
  | _, q, [] => q
  | pref, q, b :: bs => stepWalkFrom step (pref ++ [b]) (step pref q b) bs

private theorem stepWalkFrom_append_singleton {S : Type*} (step : List Bool → S → Bool → S)
    (pref : List Bool) (q : S) (u : List Bool) (b : Bool) :
    stepWalkFrom step pref q (u ++ [b]) = step (pref ++ u) (stepWalkFrom step pref q u) b := by
  induction u generalizing pref q with
  | nil => simp only [List.nil_append, List.append_nil, stepWalkFrom]
  | cons a u ih =>
    simp only [List.cons_append, stepWalkFrom, ih, List.append_assoc, List.nil_append]

private theorem stepWalkFrom_branchPrefix_eq_run {S β : Type*} (D : DA S β)
    (sym : List Bool → Bool → β) (d : ℕ → Bool) (k : ℕ) :
    stepWalkFrom (fun u s b => D.tr s (sym u b)) [] D.start (branchPrefix d k) =
      D.run ⟨fun i => sym (branchPrefix d i) (d i)⟩ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [branchPrefix_succ, stepWalkFrom_append_singleton, List.nil_append, ih, DA.run_succ]
    rfl

/-- Local Pathfinder (Player Odd) choice function at a single tree node for an `n`-state tree
automaton: given `(q, qL, qR)`, returns `false` for left child or `true` for right child. -/
private abbrev Choice (n : ℕ) : Type := Fin n × Fin n × Fin n → Bool

private def choiceEquivFin (n : ℕ) : Choice n ≃ Fin (2 ^ (n * (n * n))) :=
  (Equiv.arrowCongr
    ((Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv)
    (Equiv.refl Bool)).trans (BitString.equivFin (n * (n * n)))

private def maxPrio {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) : ℕ :=
  ((List.finRange n).map A.prio).foldl max 0

private theorem le_maxPrio {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) (q : Fin n) :
    A.prio q ≤ maxPrio A :=
  List.mem_le_foldl_max (List.mem_map_of_mem (List.mem_finRange q))

private theorem acceptsBranch_of_twoStep {Q V α : Type*} {A : ParityTreeAutomaton Q α}
    {G : ParityGame V} {f : ℕ → V} {g : ℕ → Q}
    (h1 : ∀ k, G.prio (f (2 * k + 1)) = A.prio (g k))
    (h2 : ∀ k, G.prio (f (2 * k + 2)) = A.prio (g k)) :
    A.AcceptsBranch g ↔ G.EvenWinsPlay f := by
  rw [← G.evenWinsPlay_shift_iff f 1]
  refine A.acceptsBranch_iff_evenWins_double fun k => ?_
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simpa only [Nat.add_comm 1, Nat.mul_div_right _ Nat.two_pos] using h1 m
  · simpa only [show 1 + (2 * m + 1) = 2 * m + 2 by omega,
      show (2 * m + 1) / 2 = m by omega] using h2 m

private def pathStep {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (q : Fin n)
    (sym : α × Choice n × Bool) (q' : Fin n) : Bool :=
  (List.finRange n).any fun qL =>
    (List.finRange n).any fun qR =>
      decide (A.Tr q sym.1 qL qR) && (sym.2.1 (q, qL, qR) == sym.2.2) &&
        ((if sym.2.2 then qR else qL) == q')

private theorem pathStep_eq_true_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (q : Fin n)
    (sym : α × Choice n × Bool) (q' : Fin n) :
    pathStep A q sym q' = true ↔
      ∃ qL qR : Fin n,
        A.Tr q sym.1 qL qR ∧ sym.2.1 (q, qL, qR) = sym.2.2 ∧
          (if sym.2.2 then qR else qL) = q' := by
  simp only [pathStep, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨qL, qR, ⟨hst, hch⟩, hq'⟩ => ⟨qL, qR, hst, hch, hq'⟩,
    fun ⟨qL, qR, hst, hch, hq'⟩ => ⟨qL, qR, ⟨hst, hch⟩, hq'⟩⟩

private def pathBuchiEquiv {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) :
    Fin n ⊕ (Fin n × Fin (maxPrio A / 2 + 1)) ≃ Fin (n + n * (maxPrio A / 2 + 1)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

private def pathBuchiProj {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (s : Fin (n + n * (maxPrio A / 2 + 1))) : Fin n :=
  match (pathBuchiEquiv A).symm s with
  | .inl q => q
  | .inr (q, _) => q

private def pathBuchiStepBool {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (s : Fin (n + n * (maxPrio A / 2 + 1)))
    (sym : α × Choice n × Bool) (s' : Fin (n + n * (maxPrio A / 2 + 1))) : Bool :=
  match (pathBuchiEquiv A).symm s, (pathBuchiEquiv A).symm s' with
  | .inl q, .inl q' => pathStep A q sym q'
  | .inl q, .inr (q', e) => pathStep A q sym q' && decide (A.prio q' ≤ 2 * e.val)
  | .inr (q, e), .inr (q', e') =>
    (e == e') && pathStep A q sym q' && decide (A.prio q' ≤ 2 * e.val)
  | .inr _, .inl _ => false

/-- Computable Büchi ω-word automaton over `α × Choice n × Bool` accepting exactly those branch
words along which Player Even has an accepting parity run consistent with the local Odd choices. -/
private def pathBuchi {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    NA.Buchi (Fin (n + n * (maxPrio A / 2 + 1))) (α × Choice n × Bool) where
  start := {s | (match (pathBuchiEquiv A).symm s with
    | .inl q => decide (q ∈ A.start) | .inr _ => false) = true}
  accept := {s | (match (pathBuchiEquiv A).symm s with
    | .inl _ => false | .inr (q, e) => A.prio q == 2 * e.val) = true}
  Tr s sym s' := pathBuchiStepBool A s sym s' = true

private local instance instDecidablePathBuchiStart {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DecidablePred (· ∈ (pathBuchi A).start) := fun _ => inferInstanceAs (Decidable (_ = true))

private local instance instDecidablePathBuchiAccept {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DecidablePred (· ∈ (pathBuchi A).accept) := fun _ => inferInstanceAs (Decidable (_ = true))

private local instance instDecidablePathBuchiTr {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ s sym, DecidablePred ((pathBuchi A).Tr s sym) := fun _ _ _ =>
  inferInstanceAs (Decidable (_ = true))

private theorem pathBuchi_start_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (s : Fin (n + n * (maxPrio A / 2 + 1))) :
    s ∈ (pathBuchi A).start ↔ ∃ q ∈ A.start, (pathBuchiEquiv A).symm s = .inl q := by
  change (match (pathBuchiEquiv A).symm s with
    | .inl q => decide (q ∈ A.start) | .inr _ => false) = true ↔ _
  cases h : (pathBuchiEquiv A).symm s with
  | inl q =>
    simp only [decide_eq_true_eq, Sum.inl.injEq]
    exact ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨_, hq, heq⟩ => heq ▸ hq⟩
  | inr _ => simp

private theorem pathBuchi_accept_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (s : Fin (n + n * (maxPrio A / 2 + 1))) :
    s ∈ (pathBuchi A).accept ↔
      ∃ q e, (pathBuchiEquiv A).symm s = .inr (q, e) ∧ A.prio q = 2 * e.val := by
  change (match (pathBuchiEquiv A).symm s with
    | .inl _ => false | .inr (q, e) => A.prio q == 2 * e.val) = true ↔ _
  cases h : (pathBuchiEquiv A).symm s with
  | inl _ => simp
  | inr p =>
    simp only [beq_iff_eq, Sum.inr.injEq]
    exact ⟨fun hp => ⟨p.1, p.2, rfl, hp⟩, fun ⟨_, _, hp, hq⟩ => hp ▸ hq⟩

private theorem pathBuchi_tr_proj {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    {s s' : Fin (n + n * (maxPrio A / 2 + 1))} {sym : α × Choice n × Bool}
    (h : (pathBuchi A).Tr s sym s') :
    pathStep A (pathBuchiProj A s) sym (pathBuchiProj A s') = true := by
  change pathBuchiStepBool A s sym s' = true at h
  unfold pathBuchiStepBool at h
  unfold pathBuchiProj
  cases h1 : (pathBuchiEquiv A).symm s <;> cases h2 : (pathBuchiEquiv A).symm s'
  · rw [h1, h2] at h
    exact h
  · rw [h1, h2] at h
    exact (Bool.and_eq_true _ _ |>.mp h).1
  · rw [h1, h2] at h
    exact Bool.noConfusion h
  · rw [h1, h2] at h
    exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2

private theorem pathBuchi_tr_inr {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    {s s' : Fin (n + n * (maxPrio A / 2 + 1))} {sym : α × Choice n × Bool}
    {q : Fin n} {e : Fin (maxPrio A / 2 + 1)} (hs : (pathBuchiEquiv A).symm s = .inr (q, e))
    (h : (pathBuchi A).Tr s sym s') :
    (pathBuchiEquiv A).symm s' = .inr (pathBuchiProj A s', e) ∧
      A.prio (pathBuchiProj A s') ≤ 2 * e.val := by
  change pathBuchiStepBool A s sym s' = true at h
  unfold pathBuchiStepBool at h
  rw [hs] at h
  unfold pathBuchiProj
  cases h2 : (pathBuchiEquiv A).symm s' with
  | inl _ =>
    rw [h2] at h
    exact Bool.noConfusion h
  | inr p =>
    rw [h2] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨by rw [h.1.1], h.1.1 ▸ h.2⟩

private theorem mem_pathBuchi_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (w : ωSequence (α × Choice n × Bool)) :
    w ∈ ωAcceptor.language (pathBuchi A) ↔
      ∃ r : ℕ → Fin n,
        r 0 ∈ A.start ∧
        (∀ k, pathStep A (r k) (w k) (r (k + 1)) = true) ∧
        A.AcceptsBranch r := by
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, ParityTreeAutomaton.AcceptsBranch,
    Filter.frequently_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
    let r : ℕ → Fin n := fun k => pathBuchiProj A (ss k)
    obtain ⟨q₀, hq₀, hss0⟩ := (pathBuchi_start_iff A (ss 0)).mp h0
    have hr0 : r 0 ∈ A.start := by simpa only [r, pathBuchiProj, hss0] using hq₀
    obtain ⟨k₀, _, hk₀_acc⟩ := hinf 0
    obtain ⟨q₀', e₀, hk₀_eq, hq₀_prio⟩ := (pathBuchi_accept_iff A (ss k₀)).mp hk₀_acc
    have hstay : ∀ k ≥ k₀,
        (pathBuchiEquiv A).symm (ss k) = .inr (r k, e₀) ∧ A.prio (r k) ≤ 2 * e₀.val := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hrk0 : r k₀ = q₀' := by simp only [r, pathBuchiProj, hk₀_eq]
        exact ⟨hrk0.symm ▸ hk₀_eq, le_of_eq (hrk0 ▸ hq₀_prio)⟩
      | succ k _ ih => exact pathBuchi_tr_inr A ih.1 (htr k)
    refine ⟨r, hr0, fun k => pathBuchi_tr_proj A (htr k), 2 * e₀.val, ⟨e₀.val, by omega⟩,
      fun M => ?_, k₀, fun k hk => (hstay k hk).2⟩
    obtain ⟨k, hk, hk_acc⟩ := hinf (max M k₀)
    obtain ⟨q, e, hkeq, hqp⟩ := (pathBuchi_accept_iff A (ss k)).mp hk_acc
    have hst := (hstay k (le_trans (le_max_right _ _) hk)).1
    rw [hkeq] at hst
    have hpair := Sum.inr.inj hst
    exact ⟨k, le_trans (le_max_left _ _) hk, by
      rw [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2]
      exact hqp⟩
  · rintro ⟨r, hr0, hrtr, p, ⟨e, he⟩, hinf, N, hbd⟩
    have hp : p = 2 * e := by omega
    subst hp
    obtain ⟨k₀, _, hk₀⟩ := hinf 0
    have hle₀ := le_maxPrio A (r k₀)
    let eFin : Fin (maxPrio A / 2 + 1) := ⟨e, by omega⟩
    let ss : ωSequence (Fin (n + n * (maxPrio A / 2 + 1))) :=
      ⟨fun k => if k ≤ N then (pathBuchiEquiv A) (.inl (r k))
        else (pathBuchiEquiv A) (.inr (r k, eFin))⟩
    have hss : ∀ m, (pathBuchiEquiv A).symm (ss m) =
        if m ≤ N then .inl (r m) else .inr (r m, eFin) := fun m => by
      change (pathBuchiEquiv A).symm (if m ≤ N then _ else _) = _
      split_ifs <;> exact Equiv.symm_apply_apply _ _
    refine ⟨ss, ⟨?_, fun k => ?_⟩, fun M => ?_⟩
    · exact (pathBuchi_start_iff A (ss 0)).mpr ⟨r 0, hr0, by
        simpa only [Nat.zero_le, ↓reduceIte] using hss 0⟩
    · change pathBuchiStepBool A (ss k) (w k) (ss (k + 1)) = true
      unfold pathBuchiStepBool
      rw [hss k, hss (k + 1)]
      by_cases h1 : k + 1 ≤ N
      · rw [ite_eq_left (by omega : k ≤ N), ite_eq_left h1]
        exact hrtr k
      · by_cases h0 : k ≤ N
        · rw [ite_eq_left h0, ite_eq_right h1]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hrtr k, hbd (k + 1) (by omega)⟩
        · rw [ite_eq_right h0, ite_eq_right h1]
          simp only [Bool.and_eq_true, beq_self_eq_true, true_and, decide_eq_true_eq]
          exact ⟨hrtr k, hbd (k + 1) (by omega)⟩
    · obtain ⟨k, hk, hpk⟩ := hinf (max M (N + 1))
      refine ⟨k, le_trans (le_max_left _ _) hk,
        (pathBuchi_accept_iff A (ss k)).mpr ⟨r k, eFin, ?_, hpk⟩⟩
      simpa only [show ¬ k ≤ N by omega, ↓reduceIte] using hss k

namespace ParityTreeAutomaton

/-- Explicit state count for `ParityTreeAutomaton.compl A`. -/
def complNumStates {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) : ℕ :=
  pitermanNumStates (n + n * (maxPrio A / 2 + 1))

/-- Deterministic parity ω-word automaton accepting the complement of `pathBuchi A`, reusing
`pitermanDetParity` and `DA.Parity.compl`. -/
@[nospecialize, noinline]
private def complDet {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DA.Parity (Fin (complNumStates A)) (α × Choice n × Bool) :=
  (pitermanDetParity (pathBuchi A)).compl

/-- **Computable complementation of a parity tree automaton** ([Rabin1969], [Thomas1997]
Theorem 6.3): runs `(pitermanDetParity (pathBuchi A)).compl` deterministically along every branch
after guessing a local Pathfinder choice function `f : Choice n` at each tree node. -/
@[nospecialize]
def compl {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ParityTreeAutomaton (Fin (complNumStates A)) α :=
  let D := complDet A
  { start := {q | q = D.start}
    Tr := fun q a qL qR =>
      ∃ f : Choice n, D.tr q (a, f, false) = qL ∧ D.tr q (a, f, true) = qR
    prio := D.prio }

/-- Computable decidability of `A.compl.start`. -/
@[instance_reducible, nospecialize, noinline]
def instDecidablePredComplStart {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DecidablePred (· ∈ A.compl.start) := fun q =>
  inferInstanceAs (Decidable (q = (complDet A).start))

/-- Computable decidability of `A.compl.Tr`. -/
@[instance_reducible, nospecialize, noinline]
def instDecidableComplTr {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable (A.compl.Tr q a qL qR) := fun q a qL qR =>
  decidable_of_iff
    (∃ idx : Fin (2 ^ (n * (n * n))),
      (complDet A).tr q (a, (choiceEquivFin n).symm idx, false) = qL ∧
      (complDet A).tr q (a, (choiceEquivFin n).symm idx, true) = qR)
    ⟨fun ⟨idx, h⟩ => ⟨(choiceEquivFin n).symm idx, h⟩,
     fun ⟨f, h⟩ => ⟨choiceEquivFin n f, by simpa only [Equiv.symm_apply_apply] using h⟩⟩

attribute [instance] instDecidablePredComplStart instDecidableComplTr

private def branchWord {α : Type u} {n : ℕ} (t : InfTree α) (c : InfTree (Choice n))
    (π : ℕ → Bool) : ωSequence (α × Choice n × Bool) :=
  ⟨fun k => (t (branchPrefix π k), c (branchPrefix π k), π k)⟩

private theorem branchWord_apply {α : Type u} {n : ℕ} (t : InfTree α)
    (c : InfTree (Choice n)) (π : ℕ → Bool) (k : ℕ) :
    branchWord t c π k = (t (branchPrefix π k), c (branchPrefix π k), π k) := rfl

/-! ### Part 3: Countably infinite acceptance parity game -/

/-- Vertices of the countably infinite acceptance parity game for `A` on an input tree `t`. -/
private inductive AcceptVert (n : ℕ) : Type where
  | init : AcceptVert n
  | state (u : List Bool) (q : Fin n) : AcceptVert n
  | trans (u : List Bool) (q qL qR : Fin n) : AcceptVert n
  | oddSink : AcceptVert n
  deriving DecidableEq

/-- Countably infinite, finitely branching acceptance parity game for `A` on an arbitrary input tree
`t : InfTree α` ([Thomas1997] §6.2). -/
private def acceptGame {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) : ParityGame (AcceptVert n) where
  adj v w := match v with
    | .init =>
      (∃ q, q ∈ A.start ∧ w = .state [] q) ∨
      ((∀ q, q ∉ A.start) ∧ w = .oddSink)
    | .state u q =>
      (∃ qL qR, A.Tr q (t u) qL qR ∧ w = .trans u q qL qR) ∨
      ((∀ qL qR, ¬ A.Tr q (t u) qL qR) ∧ w = .oddSink)
    | .trans u _ qL qR =>
      w = .state (u ++ [false]) qL ∨ w = .state (u ++ [true]) qR
    | .oddSink => w = .oddSink
  sinkFree v := by
    classical
    cases v with
    | init =>
      by_cases h : ∃ q, q ∈ A.start
      · obtain ⟨q, hq⟩ := h
        exact ⟨.state [] q, Or.inl ⟨q, hq, rfl⟩⟩
      · exact ⟨.oddSink, Or.inr ⟨fun q hq => h ⟨q, hq⟩, rfl⟩⟩
    | state u q =>
      by_cases h : ∃ qL qR, A.Tr q (t u) qL qR
      · obtain ⟨qL, qR, htr⟩ := h
        exact ⟨.trans u q qL qR, Or.inl ⟨qL, qR, htr, rfl⟩⟩
      · exact ⟨.oddSink, Or.inr ⟨fun qL qR htr => h ⟨qL, qR, htr⟩, rfl⟩⟩
    | trans u q qL qR => exact ⟨.state (u ++ [false]) qL, Or.inl rfl⟩
    | oddSink => exact ⟨.oddSink, rfl⟩
  owner v := match v with
    | .init => true
    | .state _ _ => true
    | .trans _ _ _ _ => false
    | .oddSink => false
  prio v := match v with
    | .init => 0
    | .state _ q => A.prio q
    | .trans _ q _ _ => A.prio q
    | .oddSink => 1

private theorem acceptGame_prio_le {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (v : AcceptVert n) :
    (acceptGame A t).prio v ≤ max 1 (maxPrio A) := by
  cases v with
  | init => exact Nat.zero_le _
  | state _ q => exact le_trans (le_maxPrio A q) (le_max_right _ _)
  | trans _ q _ _ => exact le_trans (le_maxPrio A q) (le_max_right _ _)
  | oddSink => exact le_max_left _ _

private theorem acceptGame_oddSink_oddWins {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) {play : ℕ → AcceptVert n}
    (hadj : ∀ k, (acceptGame A t).adj (play k) (play (k + 1))) {k₀ : ℕ}
    (hk₀ : play k₀ = .oddSink) : (acceptGame A t).OddWinsPlay play := by
  have hstay : ∀ j ≥ k₀, play j = .oddSink := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact hk₀
    | succ j _ ih =>
      have h := hadj j
      rw [ih] at h
      exact h
  exact ⟨1, ⟨0, by omega⟩, fun M => ⟨max M k₀, le_max_left _ _,
    by rw [hstay _ (le_max_right _ _)]; rfl⟩, k₀, fun j hj => by rw [hstay j hj]; exact le_rfl⟩

private noncomputable def evenDefaultMove {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) (u : List Bool) (q : Fin n) :
    AcceptVert n :=
  open scoped Classical in
  if htr : ∃ qL qR, A.Tr q (t u) qL qR then
    .trans u q (Classical.choose htr) (Classical.choose (Classical.choose_spec htr))
  else .oddSink

private theorem evenDefaultMove_adj {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (u : List Bool) (q : Fin n) :
    (acceptGame A t).adj (.state u q) (evenDefaultMove A t u q) := by
  classical
  unfold evenDefaultMove
  by_cases htr : ∃ qL qR, A.Tr q (t u) qL qR
  · rw [dite_eq_left htr]
    exact Or.inl ⟨_, _, Classical.choose_spec (Classical.choose_spec htr), rfl⟩
  · rw [dite_eq_right htr]
    exact Or.inr ⟨fun qL qR hs => htr ⟨qL, qR, hs⟩, rfl⟩

private def oddChoicePos {n : ℕ} (dir : List Bool → Fin n → Fin n → Fin n → Bool) :
    PosStrategy (AcceptVert n) := fun v =>
  match v with
  | .trans u q qL qR =>
    if dir u q qL qR then .state (u ++ [true]) qR else .state (u ++ [false]) qL
  | v => v

private theorem oddChoicePos_leg {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (dir : List Bool → Fin n → Fin n → Fin n → Bool) :
    (acceptGame A t).IsLegalPos false (oddChoicePos dir) := by
  intro v ho
  cases v with
  | init => exact Bool.noConfusion ho
  | state _ _ => exact Bool.noConfusion ho
  | trans u q qL qR =>
    dsimp only [oddChoicePos]
    cases dir u q qL qR
    · exact Or.inl rfl
    · exact Or.inr rfl
  | oddSink => exact rfl

private theorem acceptGame_playOf_state {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (σ : PosStrategy (AcceptVert n)) (τ : HistStrategy (AcceptVert n))
    {v : AcceptVert n} {k : ℕ} {u : List Bool} {q : Fin n}
    (h : (acceptGame A t).playOf σ.toHist τ v k = .state u q) :
    (acceptGame A t).playOf σ.toHist τ v (k + 1) = σ (.state u q) := by
  rw [(acceptGame A t).playOf_succ]
  change (if (acceptGame A t).owner ((acceptGame A t).playOf σ.toHist τ v k) = true then
    σ ((acceptGame A t).playOf σ.toHist τ v k) else _) = _
  rw [h]
  simp only [acceptGame, ↓reduceIte]

private theorem acceptGame_playOf_trans {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (σ : HistStrategy (AcceptVert n)) (τ : PosStrategy (AcceptVert n))
    {v : AcceptVert n} {k : ℕ} {u : List Bool} {q qL qR : Fin n}
    (h : (acceptGame A t).playOf σ τ.toHist v k = .trans u q qL qR) :
    (acceptGame A t).playOf σ τ.toHist v (k + 1) = τ (.trans u q qL qR) := by
  rw [(acceptGame A t).playOf_succ]
  change (if (acceptGame A t).owner ((acceptGame A t).playOf σ τ.toHist v k) = true then _ else
    τ ((acceptGame A t).playOf σ τ.toHist v k)) = _
  rw [h]
  simp only [acceptGame, Bool.false_eq_true, ↓reduceIte]

/-- Extract an infinite tree branch and transition trace from any `.oddSink`-free play of
`acceptGame A t` preserving a node-state invariant `P`. -/
private theorem acceptGame_trace {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) {play : ℕ → AcceptVert n}
    (hadj : ∀ k, (acceptGame A t).adj (play k) (play (k + 1)))
    (P : List Bool → Fin n → Prop)
    (h1 : ∃ q, play 1 = .state [] q ∧ P [] q)
    (hstep : ∀ u q, play (2 * u.length + 1) = .state u q → P u q →
      ∃ qL qR, A.Tr q (t u) qL qR ∧ play (2 * u.length + 2) = .trans u q qL qR ∧
        P (u ++ [false]) qL ∧ P (u ++ [true]) qR) :
    ∃ (d : ℕ → Bool) (r qL qR : ℕ → Fin n),
      ∀ k, P (branchPrefix d k) (r k) ∧
        play (2 * k + 1) = .state (branchPrefix d k) (r k) ∧
        play (2 * k + 2) = .trans (branchPrefix d k) (r k) (qL k) (qR k) ∧
        A.Tr (r k) (t (branchPrefix d k)) (qL k) (qR k) ∧
        r (k + 1) = if d k then qR k else qL k := by
  classical
  have hstep_b : ∀ u : List Bool, (∃ q, play (2 * u.length + 1) = .state u q ∧ P u q) →
      ∃ b : Bool,
        (∃ q', play (2 * (u ++ [b]).length + 1) = .state (u ++ [b]) q' ∧ P (u ++ [b]) q') ∧
        ∃ q qL qR, P u q ∧ play (2 * u.length + 1) = .state u q ∧
          play (2 * u.length + 2) = .trans u q qL qR ∧ A.Tr q (t u) qL qR ∧
          play (2 * (u ++ [b]).length + 1) = .state (u ++ [b]) (if b then qR else qL) := by
    rintro u ⟨q, hst, hPu⟩
    obtain ⟨qL, qR, htr, h2, hPL, hPR⟩ := hstep u q hst hPu
    have h3adj := hadj (2 * u.length + 2)
    rw [h2] at h3adj
    have hlen (b : Bool) : 2 * (u ++ [b]).length + 1 = 2 * u.length + 2 + 1 := by
      simp only [List.length_append, List.length_singleton]
      omega
    have ⟨b, hb, hPb⟩ : ∃ b : Bool,
        play (2 * (u ++ [b]).length + 1) = .state (u ++ [b]) (if b then qR else qL) ∧
        P (u ++ [b]) (if b then qR else qL) := by
      rcases h3adj with h3 | h3
      · exact ⟨false, by rwa [hlen], hPL⟩
      · exact ⟨true, by rwa [hlen], hPR⟩
    exact ⟨b, ⟨_, hb, hPb⟩, q, qL, qR, hPu, hst, h2, htr, hb⟩
  obtain ⟨d, hbr⟩ := exists_branch_of_step
    (P := fun u => ∃ q, play (2 * u.length + 1) = .state u q ∧ P u q)
    (R := fun u b => ∃ q qL qR, P u q ∧ play (2 * u.length + 1) = .state u q ∧
      play (2 * u.length + 2) = .trans u q qL qR ∧ A.Tr q (t u) qL qR ∧
      play (2 * (u ++ [b]).length + 1) = .state (u ++ [b]) (if b then qR else qL))
    h1 hstep_b
  choose r qL qR hP hst h2 htr hnext using fun k => by
    simpa only [length_branchPrefix, List.length_append, List.length_singleton] using (hbr k).2
  refine ⟨d, r, qL, qR, fun k => ⟨hP k, hst k, h2 k, htr k, ?_⟩⟩
  have hn := hnext k
  rw [← branchPrefix_succ, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega] at hn
  exact (AcceptVert.state.inj
    ((hst (k + 1)).symm.trans
      (by simpa only [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega] using hn))).2

private theorem acceptGame_winEven_of_mem_language {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) (hmem : t ∈ A.language) :
    .init ∈ (acceptGame A t).winEven := by
  classical
  let G := acceptGame A t
  rcases hmem with ⟨ρ, ⟨hstart, hstep⟩, hpar⟩
  let σ : PosStrategy (AcceptVert n) := fun v =>
    match v with
    | .init => .state [] (ρ [])
    | .state u q =>
      if q = ρ u then .trans u q (ρ (u ++ [false])) (ρ (u ++ [true]))
      else evenDefaultMove A t u q
    | v => v
  have hσ_leg : G.IsLegalPos true σ := by
    intro v ho
    cases v with
    | init => exact Or.inl ⟨ρ [], hstart, rfl⟩
    | state u q =>
      dsimp only [σ]
      by_cases h : q = ρ u
      · subst h
        simp only [↓reduceIte]
        exact Or.inl ⟨ρ (u ++ [false]), ρ (u ++ [true]), hstep u, rfl⟩
      · simpa only [h, ↓reduceIte] using evenDefaultMove_adj A t u q
    | trans _ _ _ _ => exact Bool.noConfusion ho
    | oddSink => exact Bool.noConfusion ho
  refine ⟨σ.toHist, fun _ ho => hσ_leg _ ho, fun τ hτ => ?_⟩
  let play := G.playOf σ.toHist τ .init
  have hadj := G.playOf_adj (σ := σ.toHist) (fun _ ho => hσ_leg _ ho) hτ .init
  obtain ⟨d, r, qL, qR, htr⟩ := acceptGame_trace A t hadj (fun u q => q = ρ u)
    ⟨ρ [], G.playOf_succ _ _ _ 0, rfl⟩
    (by
      rintro u q h1 rfl
      exact ⟨ρ (u ++ [false]), ρ (u ++ [true]), hstep u,
        by simpa only [σ, ↓reduceIte] using acceptGame_playOf_state A t σ τ h1, rfl, rfl⟩)
  exact (acceptsBranch_of_twoStep (A := A) (G := G)
    (fun k => by rw [(htr k).2.1, (htr k).1]; rfl)
    (fun k => by rw [(htr k).2.2.1, (htr k).1]; rfl)).mp (hpar d)

private theorem mem_language_of_acceptGame_winEven {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α)
    (hwin : .init ∈ (acceptGame A t).winEven) : t ∈ A.language := by
  classical
  let G := acceptGame A t
  obtain ⟨_, _, ⟨σ, hσ_all⟩, _⟩ := G.positional_determinacy_of_prio_le (acceptGame_prio_le A t)
  obtain ⟨hσ_leg, hσ_win⟩ := hσ_all .init hwin
  have hnot_sink : ∀ (τ : PosStrategy (AcceptVert n)), G.IsLegalPos false τ →
      ∀ k, G.playOf σ.toHist τ.toHist .init k ≠ .oddSink := fun τ hτ k hsink =>
    G.not_evenWinsPlay_and_oddWinsPlay _ ⟨hσ_win τ.toHist (fun _ ho => hτ _ ho),
      acceptGame_oddSink_oddWins A t
        (G.playOf_adj (fun _ ho => hσ_leg _ ho) (fun _ ho => hτ _ ho) .init) hsink⟩
  rcases hσ_leg .init rfl with ⟨q₀, hq₀_start, hσ_init⟩ | ⟨_, hσ_sink⟩
  · let nextState (u : List Bool) (q : Fin n) (b : Bool) : Fin n :=
      match σ (.state u q) with | .trans _ _ qL qR => if b then qR else qL | _ => q
    let ρ : InfTree (Fin n) := fun u => stepWalkFrom nextState [] q₀ u
    have hbranch_play : ∀ d : ℕ → Bool,
        let τ := oddChoicePos (n := n) (fun u _ _ _ => d u.length)
        ∀ k, G.playOf σ.toHist τ.toHist .init (2 * k + 1) =
            .state (branchPrefix d k) (ρ (branchPrefix d k)) ∧
          ∃ qL qR, σ (.state (branchPrefix d k) (ρ (branchPrefix d k))) =
            .trans (branchPrefix d k) (ρ (branchPrefix d k)) qL qR ∧
            A.Tr (ρ (branchPrefix d k)) (t (branchPrefix d k)) qL qR ∧
            G.playOf σ.toHist τ.toHist .init (2 * k + 2) =
              .trans (branchPrefix d k) (ρ (branchPrefix d k)) qL qR := by
      intro d τ k
      have hτ_leg := oddChoicePos_leg A t (fun u _ _ _ => d u.length)
      have hstep_from : ∀ m u q, G.playOf σ.toHist τ.toHist .init (2 * m + 1) = .state u q →
          ∃ qL qR, σ (.state u q) = .trans u q qL qR ∧ A.Tr q (t u) qL qR ∧
            G.playOf σ.toHist τ.toHist .init (2 * m + 2) = .trans u q qL qR := by
        intro m u q h1
        have h2 := acceptGame_playOf_state A t σ τ.toHist h1
        rcases hσ_leg (.state u q) rfl with ⟨qL, qR, hst, hEq⟩ | ⟨_, hEq⟩
        · exact ⟨qL, qR, hEq, hst, h2.trans hEq⟩
        · exact absurd (h2.trans hEq) (hnot_sink τ hτ_leg (2 * m + 2))
      induction k with
      | zero =>
        have h1 : G.playOf σ.toHist τ.toHist .init 1 = .state [] q₀ := by
          rw [G.playOf_succ]
          exact hσ_init
        exact ⟨h1, hstep_from 0 [] q₀ h1⟩
      | succ k ih =>
        obtain ⟨_, qL, qR, hσ_eq, _, h2⟩ := ih
        have hρ_succ : ρ (branchPrefix d (k + 1)) = if d k then qR else qL := by
          dsimp only [ρ]
          rw [branchPrefix_succ, stepWalkFrom_append_singleton, List.nil_append]
          dsimp only [nextState]
          rw [hσ_eq]
        have h3 : G.playOf σ.toHist τ.toHist .init (2 * (k + 1) + 1) =
            .state (branchPrefix d (k + 1)) (ρ (branchPrefix d (k + 1))) := by
          have h3' := acceptGame_playOf_trans A t σ.toHist τ h2
          rw [show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by omega] at h3'
          rw [h3', hρ_succ]
          simp only [τ, oddChoicePos, length_branchPrefix, branchPrefix_succ]
          cases d k <;> rfl
        exact ⟨h3, hstep_from (k + 1) _ _ h3⟩
    refine ⟨ρ, ⟨hq₀_start, fun u => ?_⟩, fun d => ?_⟩
    · obtain ⟨_, qL, qR, hσ_eq, hst, _⟩ := hbranch_play (branchOf u) u.length
      rw [branchPrefix_branchOf u] at hσ_eq hst
      have hρc : ∀ b : Bool, ρ (u ++ [b]) = if b then qR else qL := fun b => by
        dsimp only [ρ]
        rw [stepWalkFrom_append_singleton, List.nil_append]
        dsimp only [nextState]
        rw [hσ_eq]
      rw [hρc false, hρc true]
      exact hst
    · let τ := oddChoicePos (n := n) (fun u _ _ _ => d u.length)
      have hplay := hbranch_play d
      exact (acceptsBranch_of_twoStep (A := A) (G := G)
        (fun k => congrArg G.prio (hplay k).1)
        (fun k => congrArg G.prio (hplay k).2.choose_spec.choose_spec.2.2)).mpr
        (hσ_win τ.toHist (fun _ ho => oddChoicePos_leg A t _ _ ho))
  · exact absurd (by
        rw [G.playOf_succ]
        exact hσ_sink)
      (hnot_sink (oddChoicePos fun _ _ _ _ => false) (oddChoicePos_leg A t _) 1)

private theorem mem_compl_of_acceptGame_winOdd {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (t : InfTree α)
    (hwin : .init ∈ (acceptGame A t).winOdd) : t ∈ A.compl.language := by
  classical
  let G := acceptGame A t
  let D := complDet A
  obtain ⟨_, _, _, ⟨τ, hτ_all⟩⟩ := G.positional_determinacy_of_prio_le (acceptGame_prio_le A t)
  obtain ⟨hτ_leg, hτ_win⟩ := hτ_all .init hwin
  let c : InfTree (Choice n) := fun u triple =>
    decide (τ (.trans u triple.1 triple.2.1 triple.2.2) = .state (u ++ [true]) triple.2.2)
  have hτ_eq : ∀ u q qL qR, τ (.trans u q qL qR) =
      if c u (q, qL, qR) then .state (u ++ [true]) qR else .state (u ++ [false]) qL := by
    intro u q qL qR
    rcases hτ_leg (.trans u q qL qR) rfl with hL | hR
    · have hne : τ (.trans u q qL qR) ≠ .state (u ++ [true]) qR := fun heq => by
        have hlast := List.append_cancel_left (AcceptVert.state.inj (hL.symm.trans heq)).1
        exact Bool.noConfusion (List.cons.inj hlast).1
      simp only [c, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, hL]
    · simp only [c, decide_eq_true hR, ↓reduceIte, hR]
  let stepD : List Bool → Fin (complNumStates A) → Bool → Fin (complNumStates A) :=
    fun u q b => D.tr q (t u, c u, b)
  let ρ : InfTree (Fin (complNumStates A)) := fun u => stepWalkFrom stepD [] D.start u
  refine ⟨ρ, ⟨rfl, fun u => ⟨c u,
    (stepWalkFrom_append_singleton stepD [] D.start u false).symm,
    (stepWalkFrom_append_singleton stepD [] D.start u true).symm⟩⟩, fun d => ?_⟩
  have hρ_branch : ∀ k, ρ (branchPrefix d k) = D.run (branchWord t c d) k :=
    stepWalkFrom_branchPrefix_eq_run D.toDA (fun u b => (t u, c u, b)) d
  have hD_acc : branchWord t c d ∈ ωAcceptor.language D := by
    change branchWord t c d ∈ ωAcceptor.language (pitermanDetParity (pathBuchi A)).compl
    rw [DA.Parity.compl_language_eq, pitermanDetParity_language_eq, ωLanguage.mem_compl]
    intro hmem
    obtain ⟨r, hr0, hrtr, hpar⟩ := (mem_pathBuchi_iff A (branchWord t c d)).mp hmem
    choose qL qR hqLR using fun k =>
      (pathStep_eq_true_iff A (r k) (branchWord t c d k) (r (k + 1))).mp (hrtr k)
    let σ : PosStrategy (AcceptVert n) := fun v =>
      match v with
      | .init => .state [] (r 0)
      | .state u q =>
        if u = branchPrefix d u.length ∧ q = r u.length then
          .trans u q (qL u.length) (qR u.length)
        else evenDefaultMove A t u q
      | v => v
    have hσ_leg : G.IsLegalPos true σ := by
      intro v ho
      cases v with
      | init => exact Or.inl ⟨r 0, hr0, rfl⟩
      | state u q =>
        dsimp only [σ]
        by_cases h : u = branchPrefix d u.length ∧ q = r u.length
        · rw [ite_eq_left h]
          have htr := (hqLR u.length).1
          rw [branchWord_apply, ← h.1, ← h.2] at htr
          exact Or.inl ⟨qL u.length, qR u.length, htr, rfl⟩
        · rw [ite_eq_right h]
          exact evenDefaultMove_adj A t u q
      | trans _ _ _ _ => exact Bool.noConfusion ho
      | oddSink => exact Bool.noConfusion ho
    let play := G.playOf σ.toHist τ.toHist .init
    have hplay : ∀ k, play (2 * k + 1) = .state (branchPrefix d k) (r k) ∧
        play (2 * k + 2) = .trans (branchPrefix d k) (r k) (qL k) (qR k) := by
      have hto_trans : ∀ k, play (2 * k + 1) = .state (branchPrefix d k) (r k) →
          play (2 * k + 2) = .trans (branchPrefix d k) (r k) (qL k) (qR k) := fun k h1 => by
        have h2 := acceptGame_playOf_state A t σ τ.toHist h1
        simpa only [σ, length_branchPrefix, and_self, ↓reduceIte] using h2
      intro k
      induction k with
      | zero =>
        have h1 : play 1 = .state [] (r 0) := G.playOf_succ _ _ _ 0
        exact ⟨h1, hto_trans 0 h1⟩
      | succ k ih =>
        have h3 : play (2 * (k + 1) + 1) = .state (branchPrefix d (k + 1)) (r (k + 1)) := by
          have h3' : play (2 * k + 2 + 1) = τ (.trans (branchPrefix d k) (r k) (qL k) (qR k)) :=
            acceptGame_playOf_trans A t σ.toHist τ ih.2
          rw [show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by omega] at h3'
          have hq := hqLR k
          rw [branchWord_apply] at hq
          dsimp only at hq
          rw [h3', hτ_eq, hq.2.1, branchPrefix_succ, ← hq.2.2]
          cases d k <;> rfl
        exact ⟨h3, hto_trans (k + 1) h3⟩
    exact G.not_evenWinsPlay_and_oddWinsPlay play
      ⟨(acceptsBranch_of_twoStep (A := A) (G := G)
        (fun k => congrArg G.prio (hplay k).1)
        (fun k => congrArg G.prio (hplay k).2)).mp hpar,
       hτ_win σ.toHist (fun _ ho => hσ_leg _ ho)⟩
  rw [ωAcceptor.mem_language] at hD_acc
  simpa only [ωAcceptor.Accepts, AcceptsBranch, compl, hρ_branch] using hD_acc

private theorem acceptGame_winOdd_of_mem_compl {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (t : InfTree α)
    (hmem : t ∈ A.compl.language) : .init ∈ (acceptGame A t).winOdd := by
  classical
  let G := acceptGame A t
  let D := complDet A
  rcases hmem with ⟨ρ, ⟨hroot, hstep⟩, hpar⟩
  choose c hc_spec using hstep
  have hρ_run : ∀ d k, ρ (branchPrefix d k) = D.run (branchWord t c d) k := fun d k => by
    induction k with
    | zero => exact hroot
    | succ k ih =>
      rw [branchPrefix_succ, DA.run_succ, ← ih, branchWord_apply]
      cases d k
      · exact (hc_spec (branchPrefix d k)).1.symm
      · exact (hc_spec (branchPrefix d k)).2.symm
  let τ := oddChoicePos (n := n) (fun u q qL qR => c u (q, qL, qR))
  have hτ_leg := oddChoicePos_leg A t (fun u q qL qR => c u (q, qL, qR))
  refine ⟨τ.toHist, fun _ ho => hτ_leg _ ho, fun σ hσ => ?_⟩
  let play := G.playOf σ τ.toHist .init
  have hadj := G.playOf_adj hσ (fun _ ho => hτ_leg _ ho) .init
  by_cases hsinks : ∃ k, play k = .oddSink
  · obtain ⟨k₀, hk₀⟩ := hsinks
    exact acceptGame_oddSink_oddWins A t hadj hk₀
  · push Not at hsinks
    by_contra hnot_odd
    have heven := (G.evenWinsPlay_iff_not_odd_of_prio_le (acceptGame_prio_le A t) play).mpr hnot_odd
    obtain ⟨d, r, qL, qR, htr⟩ := acceptGame_trace A t hadj (fun u q => u = [] → q ∈ A.start)
      (by
        rcases hadj 0 with ⟨q, hq, h1⟩ | ⟨_, h1⟩
        · exact ⟨q, h1, fun _ => hq⟩
        · exact absurd h1 (hsinks 1))
      (fun u q h1 _ => by
        have h2adj := hadj (2 * u.length + 1)
        rw [h1] at h2adj
        rcases h2adj with ⟨qL, qR, hstep_tr, h2⟩ | ⟨_, h2⟩
        · exact ⟨qL, qR, hstep_tr, h2, fun h => by simp at h, fun h => by simp at h⟩
        · exact absurd h2 (hsinks (2 * u.length + 2)))
    have hmem_path : branchWord t c d ∈ ωAcceptor.language (pathBuchi A) := by
      rw [mem_pathBuchi_iff]
      refine ⟨r, (htr 0).1 rfl, fun k => ?_,
        (acceptsBranch_of_twoStep (A := A) (G := G)
          (fun k => congrArg G.prio (htr k).2.1)
          (fun k => congrArg G.prio (htr k).2.2.1)).mpr heven⟩
      rw [pathStep_eq_true_iff, branchWord_apply]
      have hd_eq : c (branchPrefix d k) (r k, qL k, qR k) = d k := by
        have h3 := acceptGame_playOf_trans A t σ τ (htr k).2.2.1
        have h3' := (htr (k + 1)).2.1
        rw [branchPrefix_succ, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega] at h3'
        have heq := h3'.symm.trans h3
        dsimp only [τ, oddChoicePos] at heq
        have hif : (if c (branchPrefix d k) (r k, qL k, qR k) then
            AcceptVert.state (branchPrefix d k ++ [true]) (qR k)
          else AcceptVert.state (branchPrefix d k ++ [false]) (qL k)) =
            .state (branchPrefix d k ++ [c (branchPrefix d k) (r k, qL k, qR k)])
              (if c (branchPrefix d k) (r k, qL k, qR k) then qR k else qL k) := by
          cases c (branchPrefix d k) (r k, qL k, qR k) <;> rfl
        rw [hif] at heq
        have hu := (AcceptVert.state.inj heq).1
        simpa only [List.append_cancel_left_eq, List.cons.injEq, and_true] using hu.symm
      exact ⟨qL k, qR k, (htr k).2.2.2.1, hd_eq, (htr k).2.2.2.2.symm⟩
    have hD_acc : branchWord t c d ∈ ωAcceptor.language D := by
      rw [ωAcceptor.mem_language]
      simpa only [ωAcceptor.Accepts, AcceptsBranch, compl, hρ_run] using hpar d
    change branchWord t c d ∈ ωAcceptor.language (pitermanDetParity (pathBuchi A)).compl at hD_acc
    rw [DA.Parity.compl_language_eq, pitermanDetParity_language_eq, ωLanguage.mem_compl] at hD_acc
    exact hD_acc hmem_path

/-- **Rabin's Complementation Theorem for computable parity tree automata** ([Rabin1969],
[Thomas1997] §6.2, Theorem 6.3): `A.compl` recognizes `A.languageᶜ`, for an arbitrary alphabet
`α : Type u`. -/
theorem language_compl {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    A.compl.language = A.languageᶜ := by
  ext t
  rw [Set.mem_compl_iff]
  obtain ⟨hdisj, hunion, _, _⟩ :=
    (acceptGame A t).positional_determinacy_of_prio_le (acceptGame_prio_le A t)
  constructor
  · intro hc hm
    exact Set.disjoint_left.mp hdisj
      (acceptGame_winEven_of_mem_language A t hm) (acceptGame_winOdd_of_mem_compl A t hc)
  · intro hnot
    have hmem : AcceptVert.init ∈ (acceptGame A t).winEven ∪ (acceptGame A t).winOdd :=
      hunion.symm ▸ trivial
    exact mem_compl_of_acceptGame_winOdd A t
      (hmem.resolve_left fun hE => hnot (mem_language_of_acceptGame_winEven A t hE))

/-- Explicit state count for `ParityTreeAutomaton.inter A B`. -/
abbrev interNumStates {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] : ℕ :=
  complNumStates ((A.compl.union B.compl).reindex finSumFinEquiv)

/-- Computable intersection of two finite parity tree automata via De Morgan's law, reusing
`ParityTreeAutomaton.union` and `ParityTreeAutomaton.compl`. -/
@[expose] def inter {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ParityTreeAutomaton (Fin (interNumStates A B)) α :=
  ((A.compl.union B.compl).reindex finSumFinEquiv).compl

instance instDecidablePredInterStart {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    DecidablePred (· ∈ (A.inter B).start) :=
  inferInstanceAs (DecidablePred (· ∈ ((A.compl.union B.compl).reindex finSumFinEquiv).compl.start))

instance instDecidableInterTr {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable ((A.inter B).Tr q a qL qR) :=
  inferInstanceAs
    (∀ q a qL qR, Decidable (((A.compl.union B.compl).reindex finSumFinEquiv).compl.Tr q a qL qR))

/-- `A.inter B` recognizes `A.language ∩ B.language`. -/
theorem language_inter {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    (A.inter B).language = A.language ∩ B.language := by
  dsimp only [inter]
  rw [language_compl, language_reindex, language_union, language_compl, language_compl,
    Set.compl_union, compl_compl, compl_compl]

end ParityTreeAutomaton

/-! ### Part 4: Rabin & Muller infinite-tree automata, LAR equivalence, and closure (Theorem 6.3) -/

/-- Top-down nondeterministic Rabin automaton on infinite binary trees `InfTree α`, with Rabin
pairs `(accept, reject)` matching `Cslib.Automata.DA.Rabin` ([Rabin1969], [Thomas1997] §6.1). -/
structure RabinTreeAutomaton (Q α : Type*) where
  /-- Initial state set at the root `[]`. -/
  start : Set Q
  /-- Top-down transition relation `Tr q a qL qR`. -/
  Tr : Q → α → Q → Q → Prop
  /-- Rabin acceptance pairs `(accept, reject)`: a branch accepts iff some pair visits `accept`
  infinitely often and avoids `reject` eventually. -/
  pairs : Set (Set Q × Set Q)

namespace RabinTreeAutomaton

/-- An accepting run of a Rabin tree automaton `R` on `t : InfTree α`. -/
@[expose] def IsAcceptingRun {Q α : Type*} (R : RabinTreeAutomaton Q α) (t : InfTree α)
    (ρ : List Bool → Q) : Prop :=
  (ρ [] ∈ R.start ∧ ∀ u : List Bool, R.Tr (ρ u) (t u) (ρ (u ++ [false])) (ρ (u ++ [true]))) ∧
  ∀ π : ℕ → Bool, ∃ p ∈ R.pairs,
    (∃ᶠ k in atTop, ρ (branchPrefix π k) ∈ p.1) ∧ (∀ᶠ k in atTop, ρ (branchPrefix π k) ∉ p.2)

/-- The language of infinite binary trees recognized by `R`. -/
@[expose] def language {Q α : Type*} (R : RabinTreeAutomaton Q α) : Set (InfTree α) :=
  {t | ∃ ρ, R.IsAcceptingRun t ρ}

end RabinTreeAutomaton

/-- Top-down nondeterministic Muller automaton on infinite binary trees `InfTree α`, matching
`Cslib.Automata.NA.Muller` ([Thomas1997] §6.1). -/
structure MullerTreeAutomaton (Q α : Type*) where
  /-- Initial state set at the root `[]`. -/
  start : Set Q
  /-- Top-down transition relation `Tr q a qL qR`. -/
  Tr : Q → α → Q → Q → Prop
  /-- Acceptance family: a branch accepts iff its `ωSequence.infOcc` set belongs to `accept`. -/
  accept : Set (Set Q)

namespace MullerTreeAutomaton

/-- An accepting run of a Muller tree automaton `M` on `t : InfTree α`. -/
@[expose] def IsAcceptingRun {Q α : Type*} (M : MullerTreeAutomaton Q α) (t : InfTree α)
    (ρ : List Bool → Q) : Prop :=
  (ρ [] ∈ M.start ∧ ∀ u : List Bool, M.Tr (ρ u) (t u) (ρ (u ++ [false])) (ρ (u ++ [true]))) ∧
  ∀ π : ℕ → Bool, (⟨fun k => ρ (branchPrefix π k)⟩ : ωSequence Q).infOcc ∈ M.accept

/-- The language of infinite binary trees recognized by `M`. -/
@[expose] def language {Q α : Type*} (M : MullerTreeAutomaton Q α) : Set (InfTree α) :=
  {t | ∃ ρ, M.IsAcceptingRun t ρ}

end MullerTreeAutomaton

/-- An infinite-tree language is **parity-tree regular** if it is recognized by some finite-state
nondeterministic parity tree automaton `ParityTreeAutomaton Q α`. -/
@[expose] def IsParityTreeRegular {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : ParityTreeAutomaton Q α), A.language = L

/-- An infinite-tree language is **Rabin-tree regular** if it is recognized by some finite-state
nondeterministic Rabin tree automaton `RabinTreeAutomaton Q α`. -/
@[expose] def IsRabinTreeRegular {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (R : RabinTreeAutomaton Q α), R.language = L

/-- An infinite-tree language is **Muller-tree regular** if it is recognized by some finite-state
nondeterministic Muller tree automaton `MullerTreeAutomaton Q α`. -/
@[expose] def IsMullerTreeRegular {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : MullerTreeAutomaton Q α), M.language = L

/-- Every parity-tree regular language is Rabin-tree regular. -/
private theorem IsParityTreeRegular.toRabin {α : Type u} {L : Set (InfTree α)}
    (h : IsParityTreeRegular L) : IsRabinTreeRegular L := by
  obtain ⟨Q, hfin, A, rfl⟩ := h
  let R : RabinTreeAutomaton Q α :=
    { start := A.start
      Tr := A.Tr
      pairs := Set.range fun e : ℕ => ({q | A.prio q = 2 * e}, {q | 2 * e < A.prio q}) }
  refine ⟨Q, hfin, R, Set.ext fun t => exists_congr fun ρ => and_congr Iff.rfl
    (forall_congr' fun π => ?_)⟩
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hinf, hnot⟩
    exact ⟨2 * e, ⟨e, by omega⟩, hinf, hnot.mono fun k hk => not_lt.mp hk⟩
  · rintro ⟨p, ⟨e, he⟩, hinf, hbd⟩
    have hp : p = 2 * e := by omega
    subst hp
    exact ⟨_, ⟨e, rfl⟩, hinf, hbd.mono fun k hk => not_lt.mpr hk⟩

/-- Every Rabin-tree regular language is Muller-tree regular. -/
private theorem IsRabinTreeRegular.toMuller {α : Type u} {L : Set (InfTree α)}
    (h : IsRabinTreeRegular L) : IsMullerTreeRegular L := by
  obtain ⟨Q, hfin, R, rfl⟩ := h
  let M : MullerTreeAutomaton Q α :=
    { start := R.start
      Tr := R.Tr
      accept := {S | ∃ p ∈ R.pairs, (S ∩ p.1).Nonempty ∧ Disjoint S p.2} }
  refine ⟨Q, hfin, M, Set.ext fun t => exists_congr fun ρ => and_congr Iff.rfl
    (forall_congr' fun π => ?_)⟩
  let w : ωSequence Q := ⟨fun k => ρ (branchPrefix π k)⟩
  change (∃ p ∈ R.pairs, (w.infOcc ∩ p.1).Nonempty ∧ Disjoint w.infOcc p.2) ↔
    ∃ p ∈ R.pairs, (∃ᶠ k in atTop, w k ∈ p.1) ∧ ∀ᶠ k in atTop, w k ∉ p.2
  simp only [← Filter.not_frequently, ωSequence.frequently_mem_iff_infOcc_inter,
    Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]

/-- Every Muller-tree regular language is parity-tree regular, by running the Gurevich–Harrington
Latest Appearance Record automaton `DA.Muller.toParity`
(`CslibFrontier.Computability.Automata.Omega.LAR`) deterministically along every branch
([GurevichHarrington1982], [Thomas1997] §6.1). -/
private theorem IsMullerTreeRegular.toParity {α : Type u} {L : Set (InfTree α)}
    (h : IsMullerTreeRegular L) : IsParityTreeRegular L := by
  classical
  obtain ⟨Q, hfin, M, rfl⟩ := h
  rcases isEmpty_or_nonempty Q with hE | hN
  · refine ⟨Empty, inferInstance, ⟨∅, fun q => q.elim, fun q => q.elim⟩, Set.ext fun t => ?_⟩
    exact ⟨fun ⟨ρ, _, _⟩ => (ρ []).elim, fun ⟨ρ, _, _⟩ => (hE.false (ρ [])).elim⟩
  · obtain ⟨q₀⟩ := hN
    have : Fintype Q := Fintype.ofFinite Q
    let Mword : DA.Muller Q Q := { tr := fun _ q => q, start := q₀, accept := M.accept }
    let P : DA.Parity (DA.LARState Q) Q := Mword.toParity
    have hMword_lang : ∀ w : ωSequence Q, w ∈ ωAcceptor.language Mword ↔ w.infOcc ∈ M.accept := by
      intro w
      have hinf : (Mword.run w).infOcc = w.infOcc := by
        ext q
        simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
        exact ⟨fun h N =>
            let ⟨k, hk, hkq⟩ := h (N + 1)
            ⟨k - 1, by omega, by rwa [show k = (k - 1) + 1 by omega] at hkq⟩,
          fun h N => let ⟨k, hk, hkq⟩ := h N; ⟨k + 1, by omega, hkq⟩⟩
      change (Mword.run w).infOcc ∈ M.accept ↔ w.infOcc ∈ M.accept
      rw [hinf]
    let A : ParityTreeAutomaton (Q × DA.LARState Q) α :=
      { start := {s | s.1 ∈ M.start ∧ s.2 = P.start}
        Tr := fun s a sL sR =>
          M.Tr s.1 a sL.1 sR.1 ∧ sL.2 = P.tr s.2 s.1 ∧ sR.2 = P.tr s.2 s.1
        prio := fun s => P.prio s.2 }
    refine ⟨Q × DA.LARState Q, inferInstance, A, Set.ext fun t => ⟨?_, ?_⟩⟩
    · rintro ⟨ρ, ⟨⟨h0, hstartP⟩, htr⟩, hacc⟩
      refine ⟨fun u => (ρ u).1, ⟨h0, fun u => (htr u).1⟩, fun π => ?_⟩
      let w : ωSequence Q := ⟨fun k => (ρ (branchPrefix π k)).1⟩
      have hrun : ∀ k, (ρ (branchPrefix π k)).2 = P.run w k := fun k => by
        induction k with
        | zero => exact hstartP
        | succ k ih =>
          rw [branchPrefix_succ, DA.run_succ, ← ih]
          cases π k
          · exact (htr (branchPrefix π k)).2.1
          · exact (htr (branchPrefix π k)).2.2
      have hwP : w ∈ ωAcceptor.language P := by
        rw [ωAcceptor.mem_language]
        simpa only [ωAcceptor.Accepts, ParityTreeAutomaton.AcceptsBranch, A, hrun] using hacc π
      rwa [show ωAcceptor.language P = ωAcceptor.language Mword from Mword.toParity_language_eq,
        hMword_lang] at hwP
    · rintro ⟨ρ, ⟨h0, htr⟩, hmul⟩
      let stepP : List Bool → DA.LARState Q → Bool → DA.LARState Q := fun u s _ => P.tr s (ρ u)
      let ρ' : List Bool → Q × DA.LARState Q := fun u => (ρ u, stepWalkFrom stepP [] P.start u)
      refine ⟨ρ', ⟨⟨h0, rfl⟩, fun u => ⟨htr u, ?_, ?_⟩⟩, fun π => ?_⟩
      · simpa only [ρ', List.nil_append] using
          stepWalkFrom_append_singleton stepP [] P.start u false
      · simpa only [ρ', List.nil_append] using
          stepWalkFrom_append_singleton stepP [] P.start u true
      · let w : ωSequence Q := ⟨fun k => ρ (branchPrefix π k)⟩
        have hrun : ∀ k, (ρ' (branchPrefix π k)).2 = P.run w k :=
          stepWalkFrom_branchPrefix_eq_run P.toDA (fun u _ => ρ u) π
        have hwP : w ∈ ωAcceptor.language P := by
          rw [show ωAcceptor.language P = ωAcceptor.language Mword from Mword.toParity_language_eq,
            hMword_lang]
          exact hmul π
        rw [ωAcceptor.mem_language] at hwP
        simpa only [ωAcceptor.Accepts, ParityTreeAutomaton.AcceptsBranch, A, hrun] using hwP

/-- Exact equivalence of finite parity and finite Rabin infinite-tree automata ([Thomas1997]
§6.1). -/
theorem isParityTreeRegular_iff_isRabinTreeRegular {α : Type u} {L : Set (InfTree α)} :
    IsParityTreeRegular L ↔ IsRabinTreeRegular L :=
  ⟨IsParityTreeRegular.toRabin, fun h => h.toMuller.toParity⟩

/-- Exact equivalence of finite parity and finite Muller infinite-tree automata ([Thomas1997]
§6.1). -/
theorem isParityTreeRegular_iff_isMullerTreeRegular {α : Type u} {L : Set (InfTree α)} :
    IsParityTreeRegular L ↔ IsMullerTreeRegular L :=
  ⟨fun h => h.toRabin.toMuller, IsMullerTreeRegular.toParity⟩

/-- **Rabin's Complementation Theorem for parity tree automata** ([Rabin1969], [Thomas1997] §6.2,
Theorem 6.3): parity-tree regular languages are closed under complementation over any alphabet. -/
theorem IsParityTreeRegular.compl {α : Type u} {L : Set (InfTree α)}
    (hL : IsParityTreeRegular L) : IsParityTreeRegular Lᶜ := by
  classical
  obtain ⟨Q, _, A, rfl⟩ := hL
  have : Fintype Q := Fintype.ofFinite Q
  let A' := A.reindex (Fintype.equivFin Q)
  refine ⟨Fin (A'.complNumStates), inferInstance, A'.compl, ?_⟩
  rw [ParityTreeAutomaton.language_compl, ParityTreeAutomaton.language_reindex]

/-- **Rabin's Complementation Theorem for Rabin tree automata** ([Rabin1969], [Thomas1997] §6.2,
Theorem 6.3). -/
theorem IsRabinTreeRegular.compl {α : Type u} {L : Set (InfTree α)}
    (hL : IsRabinTreeRegular L) : IsRabinTreeRegular Lᶜ :=
  isParityTreeRegular_iff_isRabinTreeRegular.mp
    (isParityTreeRegular_iff_isRabinTreeRegular.mpr hL).compl

/-- Closure of parity-tree regular languages under union. -/
theorem IsParityTreeRegular.union {α : Type u} {L₁ L₂ : Set (InfTree α)}
    (h₁ : IsParityTreeRegular L₁) (h₂ : IsParityTreeRegular L₂) :
    IsParityTreeRegular (L₁ ∪ L₂) := by
  obtain ⟨Q₁, _, A, rfl⟩ := h₁
  obtain ⟨Q₂, _, B, rfl⟩ := h₂
  exact ⟨Q₁ ⊕ Q₂, inferInstance, A.union B, A.language_union B⟩

/-- Closure of parity-tree regular languages under intersection. -/
theorem IsParityTreeRegular.inter {α : Type u} {L₁ L₂ : Set (InfTree α)}
    (h₁ : IsParityTreeRegular L₁) (h₂ : IsParityTreeRegular L₂) :
    IsParityTreeRegular (L₁ ∩ L₂) := by
  rw [← compl_compl (L₁ ∩ L₂), Set.compl_inter]
  exact (h₁.compl.union h₂.compl).compl

/-- Closure of parity-tree regular languages under letter relabeling / projection. -/
theorem IsParityTreeRegular.map {α β : Type u} (f : α → β) {L : Set (InfTree α)}
    (hL : IsParityTreeRegular L) :
    IsParityTreeRegular ((fun t : InfTree α => fun u => f (t u)) '' L) := by
  obtain ⟨Q, hfin, A, rfl⟩ := hL
  exact ⟨Q, hfin, A.map f, A.language_map f⟩

/-- The empty language of infinite binary trees is parity-tree regular. -/
theorem IsParityTreeRegular.empty {α : Type u} : IsParityTreeRegular (∅ : Set (InfTree α)) :=
  ⟨Fin 0, inferInstance, ParityTreeAutomaton.bot, ParityTreeAutomaton.language_bot⟩

/-- The universal language of infinite binary trees is parity-tree regular. -/
theorem IsParityTreeRegular.univ {α : Type u} :
    IsParityTreeRegular (Set.univ : Set (InfTree α)) :=
  ⟨Fin 1, inferInstance, ParityTreeAutomaton.top, ParityTreeAutomaton.language_top⟩

/-- Every nonempty parity-tree regular language contains a regular infinite binary tree
(corollary of `ParityTreeAutomaton.exists_regularTree_of_nonempty`, [Rabin1969], [Thomas1997]
Theorem 6.6). -/
theorem IsParityTreeRegular.nonempty_iff_exists_regularTree {α : Type u}
    {L : Set (InfTree α)} (hL : IsParityTreeRegular L) :
    L.Nonempty ↔ ∃ t ∈ L, t.IsRegularTree := by
  obtain ⟨Q, _, A, rfl⟩ := hL
  constructor
  · intro hne
    obtain ⟨q₀, label, left, right, hmem, hreg⟩ := A.exists_regularTree_of_nonempty hne
    exact ⟨InfTree.ofGenerator q₀ label left right, hmem, hreg⟩
  · rintro ⟨t, ht, _⟩
    exact ⟨t, ht⟩

/-- Every nonempty Rabin-tree regular language contains a regular infinite binary tree. -/
theorem IsRabinTreeRegular.nonempty_iff_exists_regularTree {α : Type u}
    {L : Set (InfTree α)} (hL : IsRabinTreeRegular L) :
    L.Nonempty ↔ ∃ t ∈ L, t.IsRegularTree :=
  (isParityTreeRegular_iff_isRabinTreeRegular.mpr hL).nonempty_iff_exists_regularTree

end Cslib.Automata.Tree
