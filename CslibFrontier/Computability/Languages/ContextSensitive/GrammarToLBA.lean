/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
import CslibFrontier.Computability.Languages.PhraseStructure.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

/-!
# Translating noncontracting grammars to linear-bounded automata

Every noncontracting (and in particular every context-sensitive) grammar `G` over a finite
terminal alphabet `T` is simulated by a linear-bounded automaton `M : LinearBoundedAutomaton T`
with the exact same language and explicit linear work-tape bound `1 * w.length + 2` (equivalently
`w.length + 2`, the length of the endmarked input `¢ w $`)
[Mateescu and Salomaa][MateescuSalomaa1997].

On the framed input `leftEnd :: w.map embed ++ [rightEnd]`:
1. If `w = []`, the machine checks `⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules` immediately
   and halts with `[acceptSymbol]` if present, using only cell `0` of the work tape.
2. Otherwise (`w.length = n ≥ 1`), it initializes work-tape cells `0 .. n + 1` to
   `[leftEnd, S, pad, ..., pad, rightEnd]`, nondeterministically applies length-nondecreasing rules
   of `G` inside the endmarked segment `1 .. n` (overwriting `d.top` with the prefix of `d.bottom`
   and inserting any extra symbols by shifting right into `pad` cells, never crossing or
   overwriting `leftEnd` at `0` or `rightEnd` at `n + 1`), and finally rewinds and compares cells
   `1 .. n` against the read-only input tape.

## Main results

* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.exists_linearBoundedAutomaton`: every
  noncontracting grammar over a finite alphabet has an equivalent linear-bounded automaton with
  `spaceCoeff = 1` and `spaceConst = 2`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Handbook of Formal Languages, Vol. 1, Ch. 4][MateescuSalomaa1997]
-/

public section

namespace Cslib.Language.PhraseStructureGrammar

open _root_.Turing Cslib.PostCorrespondence Relation

section GrammarToLBA

variable {T : Type}

/-- Tape alphabet of the LBA simulating a grammar `G`. -/
private inductive SimSym (T N : Type) where
  | leftEnd
  | rightEnd
  | pad
  | sym (s : Symbol T N)
  | marked (s : Symbol T N)

private theorem finite_simSym {N : Type} [Finite T] [Finite N] : Finite (SimSym T N) := by
  have : Finite (Symbol T N) :=
    Finite.of_injective (fun s : Symbol T N => match s with
      | .terminal a => Sum.inl a
      | .nonterminal n => Sum.inr n)
      (fun x y h => by cases x <;> cases y <;> simp_all)
  exact Finite.of_injective
    (fun s : SimSym T N => match s with
      | .leftEnd => Sum.inl (0 : Fin 3)
      | .rightEnd => Sum.inl (1 : Fin 3)
      | .pad => Sum.inl (2 : Fin 3)
      | .sym x => Sum.inr (Sum.inl x)
      | .marked x => Sum.inr (Sum.inr x))
    (fun x y h => by cases x <;> cases y <;> simp_all)

/-- Control states of the LBA simulating `G`. -/
private inductive SimState (T : Type) (G : PhraseStructureGrammar T) where
  | initStart
  | initCheckEmpty
  | initWriteStart
  | initPad
  | seek
  | matchRule (r : Fin G.rules.card) (i : Fin (ruleOf G r).top.length)
  | insertSym (r : Fin G.rules.card)
      (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length))
  | shiftRight (r : Fin G.rules.card)
      (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length))
      (carry : Symbol T G.NT)
  | shiftRewind (r : Fin G.rules.card)
      (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length))
  | verifyRewind
  | verifyScan

private theorem finite_simState [Finite T] (G : PhraseStructureGrammar T) [Finite G.NT] :
    Finite (SimState T G) := by
  have : Finite (Symbol T G.NT) :=
    Finite.of_injective (fun s : Symbol T G.NT => match s with
      | .terminal a => Sum.inl a
      | .nonterminal n => Sum.inr n)
      (fun x y h => by cases x <;> cases y <;> simp_all)
  let f : SimState T G →
      Fin 7 ⊕
      (Σ r : Fin G.rules.card, Fin (ruleOf G r).top.length) ⊕
      (Σ r : Fin G.rules.card, Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)) ⊕
      (Σ r : Fin G.rules.card,
        Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length) × Symbol T G.NT) ⊕
      (Σ r : Fin G.rules.card, Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length))
    | .initStart => .inl 0
    | .initCheckEmpty => .inl 1
    | .initWriteStart => .inl 2
    | .initPad => .inl 3
    | .seek => .inl 4
    | .verifyRewind => .inl 5
    | .verifyScan => .inl 6
    | .matchRule r i => .inr (.inl ⟨r, i⟩)
    | .insertSym r j => .inr (.inr (.inl ⟨r, j⟩))
    | .shiftRight r j c => .inr (.inr (.inr (.inl ⟨r, j, c⟩)))
    | .shiftRewind r j => .inr (.inr (.inr (.inr ⟨r, j⟩)))
  exact Finite.of_injective f (fun x y h => by
    cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq] at h <;>
      try contradiction
    all_goals try rfl
    · obtain ⟨rfl, hi⟩ := h; exact congrArg _ (eq_of_heq hi)
    · obtain ⟨rfl, hj⟩ := h; exact congrArg _ (eq_of_heq hj)
    · obtain ⟨rfl, hj⟩ := h
      have h' := eq_of_heq hj
      injection h' with hj' hc'
      subst hj' hc'
      rfl
    · obtain ⟨rfl, hj⟩ := h; exact congrArg _ (eq_of_heq hj))

private def mkAct {G : PhraseStructureGrammar T}
    (inMove : SignType) (wWrite : Option (Option (SimSym T G.NT))) (wMove : SignType)
    (out : Option (SimSym T G.NT)) (next : Option (SimState T G)) :
    Action 1 (SimSym T G.NT) (SimState T G) :=
  ⟨inMove, fun _ => (wWrite, wMove), out, next⟩

private noncomputable def nextAfterInsert (G : PhraseStructureGrammar T) (r : Fin G.rules.card)
    (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)) : SimState T G :=
  if hj : j.val + 1 < (ruleOf G r).bottom.length - (ruleOf G r).top.length then
    .insertSym r ⟨j.val + 1, hj⟩
  else .seek

private noncomputable def nextAfterMatch (G : PhraseStructureGrammar T) (r : Fin G.rules.card)
    (i : Fin (ruleOf G r).top.length) : SimState T G :=
  if hi : i.val + 1 < (ruleOf G r).top.length then
    .matchRule r ⟨i.val + 1, hi⟩
  else if hδ : 0 < (ruleOf G r).bottom.length - (ruleOf G r).top.length then
    .insertSym r ⟨0, hδ⟩
  else .seek

private def simTr (G : PhraseStructureGrammar T) (q : SimState T G)
    (inp : Option (SimSym T G.NT)) (work : Fin 1 → Option (SimSym T G.NT))
    (act : Action 1 (SimSym T G.NT) (SimState T G)) : Prop :=
  let w := work 0
  match q with
  | .initStart =>
    inp = some .leftEnd ∧ act = mkAct 1 (some (some .leftEnd)) .zero none (some .initCheckEmpty)
  | .initCheckEmpty =>
    (inp = some .rightEnd ∧ ⟨[.nonterminal G.initial], []⟩ ∈ G.rules ∧
      act = mkAct 0 none .zero (some .leftEnd) none) ∨
    ((∃ a : T, inp = some (.sym (.terminal a))) ∧
      act = mkAct 1 none .pos none (some .initWriteStart))
  | .initWriteStart =>
    act = mkAct 0 (some (some (.sym (.nonterminal G.initial)))) .pos none (some .initPad)
  | .initPad =>
    ((∃ a : T, inp = some (.sym (.terminal a))) ∧
      act = mkAct 1 (some (some .pad)) .pos none (some .initPad)) ∨
    (inp = some .rightEnd ∧
      act = mkAct 0 (some (some .rightEnd)) .neg none (some .seek))
  | .seek =>
    (w = some .leftEnd ∧ act = mkAct 0 none .pos none (some .seek)) ∨
    (w = some .rightEnd ∧ act = mkAct 0 none .neg none (some .seek)) ∨
    (((∃ s, w = some (.sym s)) ∨ w = some .pad) ∧
      (act = mkAct 0 none .neg none (some .seek) ∨
       act = mkAct 0 none .pos none (some .seek))) ∨
    ((∃ s, w = some (.sym s)) ∧
      ∃ (r : Fin G.rules.card) (h0 : 0 < (ruleOf G r).top.length),
        (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length ∧
        act = mkAct 0 none .zero none (some (.matchRule r ⟨0, h0⟩))) ∨
    act = mkAct 0 none .zero none (some .verifyRewind)
  | .matchRule r i =>
    ∃ hlen : (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length,
      w = some (.sym ((ruleOf G r).top[i])) ∧
      act = mkAct 0
        (some (some (.sym ((ruleOf G r).bottom[i.val]'(lt_of_lt_of_le i.isLt hlen)))))
        .pos none (some (nextAfterMatch G r i))
  | .insertSym r j =>
    have hidx : (ruleOf G r).top.length + j.val < (ruleOf G r).bottom.length := by
      have := j.isLt
      omega
    let b := (ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx
    (w = some .pad ∧ act = mkAct 0 (some (some (.sym b))) .pos none
      (some (nextAfterInsert G r j))) ∨
    (∃ old, w = some (.sym old) ∧
      act = mkAct 0 (some (some (.marked b))) .pos none (some (.shiftRight r j old)))
  | .shiftRight r j carry =>
    (∃ next, w = some (.sym next) ∧
      act = mkAct 0 (some (some (.sym carry))) .pos none (some (.shiftRight r j next))) ∨
    (w = some .pad ∧
      act = mkAct 0 (some (some (.sym carry))) .neg none (some (.shiftRewind r j)))
  | .shiftRewind r j =>
    (((∃ s, w = some (.sym s)) ∨ w = some .pad) ∧
      act = mkAct 0 none .neg none (some (.shiftRewind r j))) ∨
    (∃ b, w = some (.marked b) ∧
      act = mkAct 0 (some (some (.sym b))) .pos none (some (nextAfterInsert G r j)))
  | .verifyRewind =>
    (inp = some .leftEnd ∧ w = some .leftEnd ∧
      act = mkAct 1 none .pos none (some .verifyScan)) ∨
    (inp ≠ some .leftEnd ∧ w ≠ some .leftEnd ∧ w ≠ none ∧
      act = mkAct (-1) none .neg none (some .verifyRewind)) ∨
    (inp ≠ some .leftEnd ∧ w = some .leftEnd ∧
      act = mkAct (-1) none .zero none (some .verifyRewind)) ∨
    (inp = some .leftEnd ∧ w ≠ some .leftEnd ∧ w ≠ none ∧
      act = mkAct 0 none .neg none (some .verifyRewind))
  | .verifyScan =>
    (∃ a : T, inp = some (.sym (.terminal a)) ∧ w = some (.sym (.terminal a)) ∧
      act = mkAct 1 none .pos none (some .verifyScan)) ∨
    (inp = some .rightEnd ∧ w = some .rightEnd ∧
      act = mkAct 0 none .zero (some .leftEnd) none)

private def simNTM (G : PhraseStructureGrammar T) :
    MultiTapeNTM 1 (SimSym T G.NT) (SimState T G) where
  q₀ := .initStart
  Tr := simTr G

private def simEmbed (G : PhraseStructureGrammar T) : T ↪ SimSym T G.NT :=
  ⟨fun a => .sym (.terminal a), fun _ _ h => by cases h; rfl⟩

private def simFramed (G : PhraseStructureGrammar T) (w : List T) : List (SimSym T G.NT) :=
  .leftEnd :: w.map (simEmbed G) ++ [.rightEnd]

/-! ### Tape-word helpers -/

private def TapeWord {α : Type*} (tape : ℤ → Option α) (n : ℕ) (xs : List α) : Prop :=
  xs.length = n ∧ ∀ i : ℕ, (hi : i < xs.length) → tape (1 + (i : ℤ)) = some xs[i]

private def Endmarked {N : Type} (tape : ℤ → Option (SimSym T N)) (n : ℕ) : Prop :=
  tape 0 = some .leftEnd ∧ tape (n + 1 : ℤ) = some .rightEnd

private theorem tapeWord_get {α : Type*} {tape : ℤ → Option α} {n : ℕ} {xs : List α}
    (h : TapeWord tape n xs) {i : ℕ} (hi : i < n) :
    tape (1 + (i : ℤ)) = some (xs[i]'(by rw [h.1]; exact hi)) :=
  h.2 i (by rw [h.1]; exact hi)

private theorem tapeWord_set {α : Type*} {tape : ℤ → Option α} {n : ℕ} {xs : List α}
    (h : TapeWord tape n xs) {i : ℕ} (hi : i < n) (a : α) :
    TapeWord (Function.update tape (1 + (i : ℤ)) (some a)) n (xs.set i a) := by
  refine ⟨by rw [List.length_set, h.1], fun j hj => ?_⟩
  have hj' : j < xs.length := by rwa [List.length_set] at hj
  by_cases hji : j = i
  · subst hji
    simp [List.getElem_set_self]
  · have hne : (1 + (j : ℤ)) ≠ (1 + (i : ℤ)) := by omega
    rw [Function.update_of_ne hne, h.2 j hj', List.getElem_set_ne (Ne.symm hji)]

private theorem endmarked_update_inner {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    (he : Endmarked tape n) {i : ℕ} (hi : i < n) (v : Option (SimSym T N)) :
    Endmarked (Function.update tape (1 + (i : ℤ)) v) n := by
  refine ⟨?_, ?_⟩
  · update_simp using he.1
  · update_simp using he.2

private theorem tapeWord_get_mid {α : Type*} {tape : ℤ → Option α} {n : ℕ}
    {pref suf : List α} {a : α} (h : TapeWord tape n (pref ++ a :: suf)) :
    tape (1 + (pref.length : ℤ)) = some a := by
  have hlt : pref.length < n := by
    have := h.1
    simp only [List.length_append, List.length_cons] at this
    omega
  simpa using tapeWord_get h hlt

private theorem tapeWord_set_mid {α : Type*} {tape : ℤ → Option α} {n : ℕ}
    {pref suf : List α} {a b : α} (h : TapeWord tape n (pref ++ a :: suf)) :
    TapeWord (Function.update tape (1 + (pref.length : ℤ)) (some b)) n (pref ++ b :: suf) := by
  have hlt : pref.length < n := by
    have := h.1
    simp only [List.length_append, List.length_cons] at this
    omega
  simpa [List.set_append_right] using tapeWord_set h hlt b

private theorem tapeWord_sym_or_pad {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    {u : List (Symbol T N)}
    (htw : TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad))
    {i : ℕ} (hi : i < n) :
    (∃ s, tape (1 + (i : ℤ)) = some (.sym s)) ∨ tape (1 + (i : ℤ)) = some .pad := by
  have hread := tapeWord_get htw hi
  have hmem : (u.map SimSym.sym ++ List.replicate (n - u.length) .pad)[i]'(by
      rw [htw.1]
      exact hi) ∈ u.map SimSym.sym ++ List.replicate (n - u.length) .pad :=
    List.getElem_mem _
  simp only [List.mem_append, List.mem_map, List.mem_replicate] at hmem
  rcases hmem with ⟨s, -, hs⟩ | ⟨-, hs⟩
  · exact Or.inl ⟨s, hread.trans (congrArg some hs.symm)⟩
  · exact Or.inr (hread.trans (congrArg some hs))

private theorem lt_of_tape_ne_rightEnd {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    (hend : Endmarked tape n) {k : ℕ} (hk : k ≤ n) (hne : tape (1 + (k : ℤ)) ≠ some .rightEnd) :
    k < n := by
  by_contra hge
  have heq : (1 + (k : ℤ)) = (n + 1 : ℤ) := by omega
  exact hne (heq ▸ hend.2)

private theorem rule_insert_lt_bottom {G : PhraseStructureGrammar T} {r : Fin G.rules.card}
    (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)) :
    (ruleOf G r).top.length + j.val < (ruleOf G r).bottom.length := by
  have := j.isLt
  omega

private noncomputable def insertPref {G : PhraseStructureGrammar T} (p : List (Symbol T G.NT))
    (r : Fin G.rules.card) (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)) :
    List (SimSym T G.NT) :=
  (p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map SimSym.sym

private theorem insertPref_length {G : PhraseStructureGrammar T} (p : List (Symbol T G.NT))
    (r : Fin G.rules.card) (j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)) :
    (insertPref p r j).length = p.length + (ruleOf G r).top.length + j.val := by
  simp only [insertPref, List.length_map, List.length_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt (rule_insert_lt_bottom j)), Nat.add_assoc]

private theorem simFramed_getElem (G : PhraseStructureGrammar T) (w : List T) :
    (simFramed G w).length = w.length + 2 := by
  simp [simFramed]

private theorem inputSymbol_simFramed_zero {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)} (h : c.inputPos.val = 1) :
    c.inputSymbol = some .leftEnd := by
  rw [inputSymbolInner 0 (by omega) (by rw [simFramed_getElem]; omega)]
  rfl

private theorem inputSymbol_simFramed_inner {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)} {i : ℕ} (hi : i < w.length)
    (h : c.inputPos.val = 2 + i) :
    c.inputSymbol = some (.sym (.terminal w[i])) := by
  rw [inputSymbolInner (i + 1) (by omega) (by rw [simFramed_getElem]; omega)]
  simp only [simFramed, simEmbed, List.cons_append, List.getElem_cons_succ,
    List.getElem_append_left (List.length_map _ ▸ hi), List.getElem_map]
  rfl

private theorem inputSymbol_simFramed_right {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (h : c.inputPos.val = w.length + 2) :
    c.inputSymbol = some .rightEnd := by
  rw [inputSymbolInner (w.length + 1) (by omega) (by rw [simFramed_getElem]; omega)]
  simp [simFramed, List.getElem_append_right]

private theorem moveInputPos_fin_succ {n a : ℕ} (ha : a + 1 < n + 2) :
    moveInputPos (⟨a, by omega⟩ : Fin (n + 2)) 1 = ⟨a + 1, ha⟩ :=
  Fin.ext (by rw [MultiTapeTM.val_moveInputPos_pos]; dsimp only; omega)

/-! ### Reachability invariant (simultaneously proving space `≤ |w| + 2` and soundness) -/

private def ReachInv (G : PhraseStructureGrammar T) (w : List T)
    (c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)) : Prop :=
  let n := w.length
  let tape := c.workTapes 0
  let pos := c.workTapePos 0
  match c.state with
  | none =>
    0 ≤ pos ∧ pos ≤ n + 1 ∧ (c.output = [.leftEnd] → w ∈ G.language)
  | some .initStart =>
    pos = 0 ∧ c.inputPos.val = 1 ∧ c.output = []
  | some .initCheckEmpty =>
    pos = 0 ∧ tape 0 = some .leftEnd ∧ c.inputPos.val = 2 ∧ c.output = []
  | some .initWriteStart =>
    1 ≤ n ∧ pos = 1 ∧ tape 0 = some .leftEnd ∧ c.inputPos.val = 3 ∧ c.output = []
  | some .initPad =>
    1 ≤ n ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ n + 1 ∧ pos = k ∧ c.inputPos.val = k + 1 ∧
      tape 0 = some .leftEnd ∧ tape 1 = some (.sym (.nonterminal G.initial)) ∧
      (∀ i : ℕ, 2 ≤ i → i < k → tape i = some .pad) ∧ c.output = []
  | some .seek =>
    1 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n + 1 ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      ∃ u, G.Derives [.nonterminal G.initial] u ∧
        TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad)
  | some (.matchRule r i) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length ∧
      ∃ p rest k, G.Derives [.nonterminal G.initial] (p ++ (ruleOf G r).top.take i.val ++ rest) ∧
        pos = 1 + (p.length + i.val : ℤ) ∧
        TapeWord tape n ((p ++ (ruleOf G r).bottom.take i.val ++ rest).map .sym ++
          List.replicate k .pad)
  | some (.insertSym r j) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length ∧
      ∃ p s k, G.Derives [.nonterminal G.initial] (p ++ (ruleOf G r).bottom ++ s) ∧
        pos = 1 + (p.length + (ruleOf G r).top.length + j.val : ℤ) ∧
        TapeWord tape n
          ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val) ++ s).map .sym ++
            List.replicate k .pad)
  | some (.shiftRight r j carry) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length ∧
      ∃ p s₁ s₂ k, G.Derives [.nonterminal G.initial]
          (p ++ (ruleOf G r).bottom ++ s₁ ++ carry :: s₂) ∧
        pos = 1 + (p.length + (ruleOf G r).top.length + j.val + 1 + s₁.length : ℤ) ∧
        TapeWord tape n
          ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map .sym ++
            [.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(by
              have := j.isLt; omega))] ++
            (s₁ ++ s₂).map .sym ++ List.replicate k .pad)
  | some (.shiftRewind r j) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length ∧
      ∃ p s k, G.Derives [.nonterminal G.initial] (p ++ (ruleOf G r).bottom ++ s) ∧
        1 + (p.length + (ruleOf G r).top.length + j.val : ℤ) ≤ pos ∧ pos ≤ n ∧
        TapeWord tape n
          ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map .sym ++
            [.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(by
              have := j.isLt; omega))] ++
            s.map .sym ++ List.replicate k .pad)
  | some .verifyRewind =>
    1 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n + 1 ∧ Endmarked tape n ∧
      1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ n + 2 ∧ c.output = [] ∧
      ∃ u, G.Derives [.nonterminal G.initial] u ∧
        TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad)
  | some .verifyScan =>
    1 ≤ n ∧ Endmarked tape n ∧ c.output = [] ∧
      ∃ m u, ∃ _ : m ≤ n, pos = 1 + (m : ℤ) ∧ c.inputPos.val = 2 + m ∧
        G.Derives [.nonterminal G.initial] u ∧
        TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad) ∧
        ∀ i : ℕ, (hi : i < m) →
          (u.map SimSym.sym ++ List.replicate (n - u.length) SimSym.pad)[i]? =
            some (.sym (.terminal (w[i]'(by omega))))

private theorem reachInv_pos_mem_Icc {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)} (h : ReachInv G w c) :
    c.workTapePos 0 ∈ Finset.Icc (0 : ℤ) (w.length + 1) := by
  rw [Finset.mem_Icc]
  rcases hq : c.state with _ | q
  · rw [ReachInv, hq] at h
    exact ⟨h.1, h.2.1⟩
  · rw [ReachInv, hq] at h
    cases q with
    | initStart | initCheckEmpty | initWriteStart => omega
    | initPad =>
      obtain ⟨_, _, _, _, _, _⟩ := h
      omega
    | seek | verifyRewind => exact ⟨h.2.1, h.2.2.1⟩
    | matchRule r i =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, htw⟩ := h
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate] at h1
      have := i.isLt
      omega
    | insertSym r j =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, htw⟩ := h
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate] at h1
      have := rule_insert_lt_bottom j
      omega
    | shiftRight r j carry =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw⟩ := h
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_singleton,
        List.length_replicate] at h1
      have := rule_insert_lt_bottom j
      omega
    | shiftRewind r j =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := h
      omega
    | verifyScan =>
      obtain ⟨_, _, _, _, _, _, _, _⟩ := h
      omega

private theorem reachInv_init (G : PhraseStructureGrammar T) (w : List T) :
    ReachInv G w ((simNTM G).initCfg (simFramed G w)) := by
  simp only [ReachInv, MultiTapeNTM.initCfg, Cfg.init, simNTM, Fin.val_one']
  refine ⟨trivial, Nat.mod_eq_of_lt ?_, trivial⟩
  rw [simFramed_getElem]
  omega

private theorem tapeWord_read_of_pos {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    {xs : List (SimSym T N)} (htw : TapeWord tape n xs) (hend : Endmarked tape n)
    {pos : ℤ} (hlo : 0 ≤ pos) (hhi : pos ≤ n + 1) :
    (pos = 0 ∧ tape pos = some .leftEnd) ∨
    (pos = n + 1 ∧ tape pos = some .rightEnd) ∨
    (∃ idx : ℕ, ∃ hidx : idx < n,
      pos = 1 + (idx : ℤ) ∧ tape pos = some (xs[idx]'(by rw [htw.1]; exact hidx))) := by
  by_cases h0 : pos = 0
  · exact Or.inl ⟨h0, h0 ▸ hend.1⟩
  · by_cases h1 : pos = n + 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ hend.2⟩)
    · right; right
      have hidx : (pos - 1).toNat < n := by omega
      refine ⟨(pos - 1).toNat, hidx, by omega, ?_⟩
      have heq : (1 + ((pos - 1).toNat : ℤ)) = pos := by omega
      have h := tapeWord_get htw hidx
      rwa [heq] at h

private theorem pos_eq_zero_of_leftEnd {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    {u : List (Symbol T N)} {pos : ℤ}
    (htw : TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad))
    (hend : Endmarked tape n) (hlo : 0 ≤ pos) (hhi : pos ≤ n + 1)
    (hw : tape pos = some .leftEnd) : pos = 0 := by
  rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨h0, _⟩ | ⟨_, hR⟩ | ⟨_, _, _, hget⟩
  · exact h0
  · rw [hR] at hw
    cases hw
  · rw [hget] at hw
    have hmem : SimSym.leftEnd ∈ u.map SimSym.sym ++ List.replicate (n - u.length) .pad := by
      rw [← Option.some.inj hw]
      exact List.getElem_mem _
    simp at hmem

private theorem pos_eq_end_of_rightEnd {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    {u : List (Symbol T N)} {pos : ℤ}
    (htw : TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad))
    (hend : Endmarked tape n) (hlo : 0 ≤ pos) (hhi : pos ≤ n + 1)
    (hw : tape pos = some .rightEnd) : pos = n + 1 := by
  rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨hN, _⟩ | ⟨_, _, _, hget⟩
  · rw [hL] at hw
    cases hw
  · exact hN
  · rw [hget] at hw
    have hmem : SimSym.rightEnd ∈ u.map SimSym.sym ++ List.replicate (n - u.length) .pad := by
      rw [← Option.some.inj hw]
      exact List.getElem_mem _
    simp at hmem

private theorem reachInv_step_init {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some .initStart ∨ c.state = some .initCheckEmpty ∨
      c.state = some .initWriteStart ∨ c.state = some .initPad) :
    ReachInv G w c' := by
  rcases hq with hq | hq | hq | hq
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    obtain ⟨act, ⟨-, rfl⟩, rfl⟩ := hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hpos, hinp, hout⟩
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, Option.toList_none,
      List.append_nil]
    refine ⟨hpos, by rw [hpos, Function.update_self], ?_, hout⟩
    rw [MultiTapeTM.val_moveInputPos_pos, hinp]
    have := simFramed_getElem G w
    omega
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    obtain ⟨act, ⟨hinp, hrule, rfl⟩ | ⟨⟨a, hinp⟩, rfl⟩, rfl⟩ := hstep
    · rw [ReachInv, hq] at hinv
      rcases hinv with ⟨hpos, -, hinpos, hout⟩
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, Option.toList_some, hout,
        List.nil_append]
      refine ⟨by omega, by omega, fun _ => ?_⟩
      have hnil : w = [] := by
        by_contra hne
        have hpos0 : 0 < w.length := List.length_pos_iff.mpr hne
        rw [inputSymbol_simFramed_inner hpos0 hinpos] at hinp
        cases hinp
      subst hnil
      exact ReflTransGen.single ⟨[], ⟨[.nonterminal G.initial], []⟩, [], hrule, rfl, rfl⟩
    · rw [ReachInv, hq] at hinv
      rcases hinv with ⟨hpos, hleft, hinpos, hout⟩
      have hne : 1 ≤ w.length := by
        by_contra hlt
        rw [inputSymbol_simFramed_right (G := G) (w := w) (c := c) (by omega)] at hinp
        cases hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, by omega, hleft, ?_, hout⟩
      rw [MultiTapeTM.val_moveInputPos_pos, hinpos]
      have := simFramed_getElem G w
      omega
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    obtain ⟨act, rfl, rfl⟩ := hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hne, hpos, hleft, hinpos, hout⟩
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    refine ⟨hne, 2, le_rfl, by omega, by omega, hinpos,
      by update_simp using hleft,
      by rw [hpos, Function.update_self], fun _ _ _ => by omega, hout⟩
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hne, k, hk1, hk2, hpos, hinpos, hleft, hS, hpads, hout⟩
    obtain ⟨act, ⟨⟨a, hinp⟩, rfl⟩ | ⟨hinp, rfl⟩, rfl⟩ := hstep
    · have hklt : k < w.length + 1 := by
        by_contra hge
        rw [inputSymbol_simFramed_right (G := G) (w := w) (c := c) (by omega)] at hinp
        cases hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, k + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hout⟩
      · rw [MultiTapeTM.val_moveInputPos_pos]
        have := simFramed_getElem G w
        omega
      · rw [Function.update_of_ne (by omega)]
        exact hleft
      · rw [Function.update_of_ne (by omega)]
        exact hS
      · intro i hi1 hi2
        by_cases hik : i = k
        · subst hik
          rw [hpos, Function.update_self]
        · rw [Function.update_of_ne (by omega)]
          exact hpads i hi1 (by omega)
    · have hkeq : k = w.length + 1 := by
        by_contra hne'
        rw [inputSymbol_simFramed_inner (G := G) (w := w) (c := c) (i := k - 1) (by omega)
          (by omega)] at hinp
        cases hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
        Option.toList_none, List.append_nil]
      refine ⟨hne, by omega, by omega, ⟨?_, ?_⟩, by omega, hout, [.nonterminal G.initial],
        ReflTransGen.refl, by simp; omega, fun i hi => ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hleft
      · rw [hpos, hkeq, Nat.cast_add, Nat.cast_one, Function.update_self]
      · have hi' : i < w.length := by
          simp at hi
          omega
        rw [Function.update_of_ne (by omega)]
        cases i with
        | zero => simpa using hS
        | succ i' =>
          have : (1 + ((i' + 1 : ℕ) : ℤ)) = ((i' + 2 : ℕ) : ℤ) := by omega
          rw [this, hpads (i' + 2) (by omega) (by omega)]
          simp [List.getElem_cons_succ]

private theorem reachInv_step_seek {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c) (hq : c.state = some .seek) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hlo, hhi, hend, hinpos, hout, u, hder, htw⟩
  obtain ⟨act, htr, rfl⟩ := hstep
  rcases htr with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, hact⟩ | ⟨⟨s, hw⟩, r, h0, hlen, rfl⟩ | rfl
  · have hpos0 := pos_eq_zero_of_leftEnd htw hend hlo hhi hw
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · have hposN := pos_eq_end_of_rightEnd htw hend hlo hhi hw
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · have hinner : 1 ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ w.length := by
      rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨_, hR⟩ | ⟨_, _, _, _⟩
      · simp only [Cfg.workTapeSymbols] at hw
        rw [hL] at hw
        rcases hw with ⟨_, h⟩ | h <;> cases h
      · simp only [Cfg.workTapeSymbols] at hw
        rw [hR] at hw
        rcases hw with ⟨_, h⟩ | h <;> cases h
      · omega
    rcases hact with rfl | rfl <;>
      · simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
          Option.toList_none, List.append_nil]
        exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨_, hR⟩ | ⟨idx, hidx, hpos, hget⟩
    · change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hL] at hw
      cases hw
    · change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hR] at hw
      cases hw
    · change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hget] at hw
      have hidx_lt : idx < u.length := by
        by_contra hge
        have hpad : (u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad)[idx]'(by
            rw [htw.1]
            exact hidx) = .pad := by
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [hpad] at hw
        cases hw
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, moveInputPos_zero,
        Option.toList_none, List.append_nil]
      refine ⟨hne, hend, hinpos, hout, hlen, u.take idx, u.drop idx, w.length - u.length,
        by simpa using hder, by simp [hpos, Nat.min_eq_left (Nat.le_of_lt hidx_lt)],
        by simpa using htw⟩
  · simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, hlo, hhi, hend, by omega, by omega, hout, u, hder, htw⟩

private theorem reachInv_step_matchRule {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.card} {i : Fin (ruleOf G r).top.length}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.matchRule r i)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, rest, k, hder, hpos, htw⟩
  obtain ⟨act, ⟨_, hw, rfl⟩, rfl⟩ := hstep
  have hiBot : i.val < (ruleOf G r).bottom.length := lt_of_lt_of_le i.isLt hlen
  have hmin : min i.val (ruleOf G r).bottom.length = i.val := Nat.min_eq_left (Nat.le_of_lt hiBot)
  have hprefLen : ((p ++ (ruleOf G r).bottom.take i.val).map SimSym.sym).length =
      p.length + i.val := by
    simp only [List.length_map, List.length_append, List.length_take, hmin]
  have hlt_n : p.length + i.val < w.length := by
    refine lt_of_tape_ne_rightEnd hend (by
      have := htw.1
      simp only [List.length_append, List.length_map, List.length_take,
        List.length_replicate, hmin] at this
      omega) ?_
    change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rw [hpos, ← Nat.cast_add] at hw
    rw [hw]
    simp
  change c.workTapes 0 (c.workTapePos 0) = _ at hw
  rcases rest with _ | ⟨x, rest'⟩
  · have hkPos : 0 < k := by
      have := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_nil,
        List.length_replicate, hmin] at this
      omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
    have htw' : TapeWord (c.workTapes 0) w.length
        ((p ++ (ruleOf G r).bottom.take i.val).map SimSym.sym ++
          .pad :: List.replicate k' SimSym.pad) := by
      simpa [List.replicate_succ] using htw
    have hread := tapeWord_get_mid htw'
    rw [hprefLen, Nat.cast_add, ← hpos, hw] at hread
    cases hread
  · have htw' : TapeWord (c.workTapes 0) w.length
        ((p ++ (ruleOf G r).bottom.take i.val).map SimSym.sym ++
          .sym x :: (rest'.map SimSym.sym ++ List.replicate k SimSym.pad)) := by
      simpa [List.append_assoc] using htw
    have hread := tapeWord_get_mid htw'
    rw [hprefLen, Nat.cast_add, ← hpos, hw] at hread
    have hx : x = (ruleOf G r).top[i] := by
      injection hread with h1
      injection h1 with h2
      exact h2.symm
    subst x
    have hset := tapeWord_set_mid (b := .sym ((ruleOf G r).bottom[i.val]'hiBot)) htw'
    rw [hprefLen, Nat.cast_add] at hset
    have htwNext : TapeWord (Function.update (c.workTapes 0) (1 + ((p.length : ℤ) + (i.val : ℤ)))
          (some (.sym ((ruleOf G r).bottom[i.val]'hiBot)))) w.length
        ((p ++ (ruleOf G r).bottom.take (i.val + 1) ++ rest').map SimSym.sym ++
          List.replicate k SimSym.pad) := by
      rw [← List.take_append_getElem (l := (ruleOf G r).bottom) (i := i.val)]
      simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] using hset
    have hderNext : G.Derives [.nonterminal G.initial]
        (p ++ (ruleOf G r).top.take (i.val + 1) ++ rest') := by
      rw [← List.take_append_getElem (l := (ruleOf G r).top) (i := i.val) i.isLt]
      simpa only [Fin.getElem_fin, List.append_assoc, List.cons_append, List.nil_append] using hder
    have hend' := endmarked_update_inner hend hlt_n (some (.sym ((ruleOf G r).bottom[i.val]'hiBot)))
    rw [Nat.cast_add] at hend'
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
      Option.toList_none, List.append_nil, hpos]
    unfold nextAfterMatch
    split_ifs with hi hδ
    · exact ⟨hne, hend', hinpos, hout, hlen, p, rest', k, hderNext, by dsimp only; omega, htwNext⟩
    · have hiEq : i.val + 1 = (ruleOf G r).top.length := by
        have := i.isLt
        omega
      rw [hiEq, List.take_length] at hderNext
      have hderBot := hderNext.tail ⟨p, ruleOf G r, rest', ruleOf_mem G r, rfl, rfl⟩
      rw [hiEq] at htwNext
      exact ⟨hne, hend', hinpos, hout, hlen, p, rest', k, hderBot, by dsimp only; omega,
        by simpa using htwNext⟩
    · have hiEq : i.val + 1 = (ruleOf G r).top.length := by
        have := i.isLt
        omega
      have hlenEq : (ruleOf G r).bottom.length = (ruleOf G r).top.length := by omega
      rw [hiEq, List.take_length] at hderNext
      have hderBot := hderNext.tail ⟨p, ruleOf G r, rest', ruleOf_mem G r, rfl, rfl⟩
      rw [show (ruleOf G r).bottom.take (i.val + 1) = (ruleOf G r).bottom by
        rw [hiEq, ← hlenEq, List.take_length]] at htwNext
      have hk : k = w.length - (p ++ (ruleOf G r).bottom ++ rest').length := by
        have := htwNext.1
        simp only [List.length_append, List.length_map, List.length_replicate] at this ⊢
        omega
      rw [hk] at htwNext
      exact ⟨hne, by omega, by omega, hend', hinpos, hout,
        p ++ (ruleOf G r).bottom ++ rest', hderBot, htwNext⟩

private theorem reachInv_of_nextAfterInsert {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.card}
    {j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)}
    {p s : List (Symbol T G.NT)} {k : ℕ}
    (hne : 1 ≤ w.length) (hend : Endmarked (c.workTapes 0) w.length)
    (hinpos : c.inputPos.val = w.length + 2) (hout : c.output = [])
    (hlen : (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length)
    (hder : G.Derives [.nonterminal G.initial] (p ++ (ruleOf G r).bottom ++ s))
    (hpos : c.workTapePos 0 = 1 + ((p.length + (ruleOf G r).top.length + j.val : ℕ) : ℤ))
    (hlt : p.length + (ruleOf G r).top.length + j.val < w.length)
    (htw : TapeWord (Function.update (c.workTapes 0)
        (1 + ((p.length + (ruleOf G r).top.length + j.val : ℕ) : ℤ))
        (some (.sym
          ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(rule_insert_lt_bottom j)))))
      w.length ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val + 1) ++
        s).map SimSym.sym ++ List.replicate k SimSym.pad)) :
    ReachInv G w
      ((mkAct 0 (some (some (.sym
          ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(rule_insert_lt_bottom j)))))
        .pos none (some (nextAfterInsert G r j))).apply c) := by
  have hend' := endmarked_update_inner hend hlt
    (some (.sym ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(rule_insert_lt_bottom j))))
  simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
    Option.toList_none, List.append_nil, hpos]
  unfold nextAfterInsert
  split_ifs with hj
  · refine ⟨hne, hend', hinpos, hout, hlen, p, s, k, hder, by dsimp only; omega, ?_⟩
    dsimp only
    rw [← Nat.add_assoc]
    exact htw
  · have hjEq : (ruleOf G r).top.length + j.val + 1 = (ruleOf G r).bottom.length := by
      have := j.isLt
      omega
    rw [show (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val + 1) =
      (ruleOf G r).bottom by rw [hjEq, List.take_length]] at htw
    have hk : k = w.length - (p ++ (ruleOf G r).bottom ++ s).length := by
      have := htw.1
      simp only [List.length_append, List.length_map, List.length_replicate] at this ⊢
      omega
    rw [hk] at htw
    exact ⟨hne, by omega, by omega, hend', hinpos, hout, p ++ (ruleOf G r).bottom ++ s, hder, htw⟩

private theorem reachInv_step_insert {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.card}
    {j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.insertSym r j)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, s, k, hder, hpos, htw⟩
  have hidx := rule_insert_lt_bottom j
  let b := (ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx
  have hprefLen := insertPref_length p r j
  have hposP : c.workTapePos 0 = 1 + ((insertPref p r j).length : ℤ) := by omega
  have hlt_n : (insertPref p r j).length < w.length := by
    refine lt_of_tape_ne_rightEnd hend (by
      have := htw.1
      simp only [List.length_append, List.length_map, List.length_take,
        List.length_replicate, Nat.min_eq_left (Nat.le_of_lt hidx)] at this
      omega) ?_
    obtain ⟨act, ⟨hw, _⟩ | ⟨_, hw, _⟩, _⟩ := hstep <;>
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw
        rw [hposP] at hw
        rw [hw]
        simp
  obtain ⟨act, ⟨hw, rfl⟩ | ⟨old, hw, rfl⟩, rfl⟩ := hstep
  · change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rcases s with _ | ⟨x, xs⟩
    · have hkPos : 0 < k := by
        have := htw.1
        simp only [List.length_append, List.length_map, List.length_take, List.length_nil,
          List.length_replicate, Nat.min_eq_left (Nat.le_of_lt hidx)] at this
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
      have htw' : TapeWord (c.workTapes 0) w.length
          (insertPref p r j ++ .pad :: List.replicate k' .pad) := by
        simpa [insertPref, List.replicate_succ] using htw
      have htwNext : TapeWord (Function.update (c.workTapes 0) (1 + ((insertPref p r j).length : ℤ))
          (some (.sym b))) w.length ((p ++ (ruleOf G r).bottom.take
            ((ruleOf G r).top.length + j.val + 1) ++ []).map SimSym.sym ++
              List.replicate k' SimSym.pad) := by
        rw [← List.take_append_getElem (l := (ruleOf G r).bottom)
          (i := (ruleOf G r).top.length + j.val)]
        simpa only [insertPref, b, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append] using
          tapeWord_set_mid (b := .sym b) htw'
      exact reachInv_of_nextAfterInsert hne hend hinpos hout hlen hder
        (hprefLen ▸ hposP) (hprefLen ▸ hlt_n) (hprefLen ▸ htwNext)
    · have htw' : TapeWord (c.workTapes 0) w.length
          (insertPref p r j ++ .sym x :: (xs.map SimSym.sym ++ List.replicate k SimSym.pad)) := by
        simpa [insertPref, List.append_assoc] using htw
      have hread := tapeWord_get_mid htw'
      rw [← hposP, hw] at hread
      cases hread
  · change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rcases s with _ | ⟨x, s'⟩
    · have hkPos : 0 < k := by
        have := htw.1
        simp only [List.length_append, List.length_map, List.length_take, List.length_nil,
          List.length_replicate, Nat.min_eq_left (Nat.le_of_lt hidx)] at this
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
      have htw' : TapeWord (c.workTapes 0) w.length
          (insertPref p r j ++ .pad :: List.replicate k' .pad) := by
        simpa [insertPref, List.replicate_succ] using htw
      have hread := tapeWord_get_mid htw'
      rw [← hposP, hw] at hread
      cases hread
    · have htw' : TapeWord (c.workTapes 0) w.length
          (insertPref p r j ++ .sym x :: (s'.map SimSym.sym ++ List.replicate k SimSym.pad)) := by
        simpa [insertPref, List.append_assoc] using htw
      have hread := tapeWord_get_mid htw'
      rw [← hposP, hw] at hread
      have hx : x = old := by
        injection hread with h1
        injection h1 with h2
        exact h2.symm
      subst x
      have hset := tapeWord_set_mid (b := .marked b) htw'
      have hend' := endmarked_update_inner hend hlt_n (some (.marked b))
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
        Option.toList_none, List.append_nil, hposP]
      exact ⟨hne, hend', hinpos, hout, hlen, p, [], s', k, by simpa using hder,
        by simp only [List.length_nil]; omega,
        by simpa [insertPref, b, List.append_assoc] using hset⟩

private theorem reachInv_step_shiftRight {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.card}
    {j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)}
    {carry : Symbol T G.NT}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.shiftRight r j carry)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, s₁, s₂, k, hder, hpos, htw⟩
  have hidx := rule_insert_lt_bottom j
  let b := (ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx
  let pref := (p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map SimSym.sym ++
    [SimSym.marked b] ++ s₁.map SimSym.sym
  have hprefLen : pref.length =
      p.length + (ruleOf G r).top.length + j.val + 1 + s₁.length := by
    simp only [pref, List.length_append, List.length_map, List.length_take,
      List.length_singleton, Nat.min_eq_left (Nat.le_of_lt hidx)]
    omega
  have hposP : c.workTapePos 0 = 1 + (pref.length : ℤ) := by omega
  have htw' : TapeWord (c.workTapes 0) w.length
      (pref ++ s₂.map SimSym.sym ++ List.replicate k SimSym.pad) := by
    simpa [pref, b, List.append_assoc] using htw
  have hlt_n : pref.length < w.length := by
    refine lt_of_tape_ne_rightEnd hend (by have := htw'.1; simp at this; omega) ?_
    obtain ⟨act, ⟨_, hw, _⟩ | ⟨hw, _⟩, _⟩ := hstep <;>
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw
        rw [hposP] at hw
        rw [hw]
        simp
  obtain ⟨act, ⟨next, hw, rfl⟩ | ⟨hw, rfl⟩, rfl⟩ := hstep
  · change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rcases s₂ with _ | ⟨x, s₂'⟩
    · have hkPos : 0 < k := by
        have := htw'.1
        simp at this
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
      have htwP : TapeWord (c.workTapes 0) w.length (pref ++ .pad :: List.replicate k' .pad) := by
        simpa [List.replicate_succ] using htw'
      have hread := tapeWord_get_mid htwP
      rw [← hposP, hw] at hread
      cases hread
    · have htwS : TapeWord (c.workTapes 0) w.length
          (pref ++ .sym x :: (s₂'.map SimSym.sym ++ List.replicate k SimSym.pad)) := by
        simpa [List.append_assoc] using htw'
      have hread := tapeWord_get_mid htwS
      rw [← hposP, hw] at hread
      have hx : x = next := by
        injection hread with h1
        injection h1 with h2
        exact h2.symm
      subst x
      have hset := tapeWord_set_mid (b := .sym carry) htwS
      have hend' := endmarked_update_inner hend hlt_n (some (.sym carry))
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
        Option.toList_none, List.append_nil, hposP]
      refine ⟨hne, hend', hinpos, hout, hlen, p, s₁ ++ [carry], s₂', k,
        by simpa [List.append_assoc] using hder, by simp [hprefLen]; omega,
        by simpa [pref, b, List.append_assoc] using hset⟩
  · change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rcases s₂ with _ | ⟨x, s₂'⟩
    · have hkPos : 0 < k := by
        have := htw'.1
        simp at this
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
      have htwP : TapeWord (c.workTapes 0) w.length (pref ++ .pad :: List.replicate k' .pad) := by
        simpa [List.replicate_succ] using htw'
      have hset := tapeWord_set_mid (b := .sym carry) htwP
      have hend' := endmarked_update_inner hend hlt_n (some (.sym carry))
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
        Option.toList_none, List.append_nil, hposP]
      exact ⟨hne, hend', hinpos, hout, hlen, p, s₁ ++ [carry], k',
        by simpa [List.append_assoc] using hder, by omega, by omega,
        by simpa [pref, b, List.append_assoc] using hset⟩
    · have htwS : TapeWord (c.workTapes 0) w.length
          (pref ++ .sym x :: (s₂'.map SimSym.sym ++ List.replicate k SimSym.pad)) := by
        simpa [List.append_assoc] using htw'
      have hread := tapeWord_get_mid htwS
      rw [← hposP, hw] at hread
      cases hread

private theorem reachInv_step_shiftRewind {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.card}
    {j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.shiftRewind r j)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, s, k, hder, hlo, hhi, htw⟩
  have hidx := rule_insert_lt_bottom j
  let b := (ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx
  have hprefLen := insertPref_length p r j
  have htw' : TapeWord (c.workTapes 0) w.length
      (insertPref p r j ++ .marked b :: (s.map SimSym.sym ++ List.replicate k SimSym.pad)) := by
    simpa [insertPref, b, List.append_assoc] using htw
  have hcurIdx : (c.workTapePos 0 - 1).toNat < w.length := by omega
  have hposEq : c.workTapePos 0 = 1 + ((c.workTapePos 0 - 1).toNat : ℤ) := by omega
  obtain ⟨act, ⟨hw, rfl⟩ | ⟨b', hw, rfl⟩, rfl⟩ := hstep
  · have hneMark : c.workTapePos 0 ≠ 1 + ((insertPref p r j).length : ℤ) := by
      intro heq
      have hread := tapeWord_get_mid htw'
      simp only [Cfg.workTapeSymbols] at hw
      rw [heq, hread] at hw
      rcases hw with ⟨_, h⟩ | h <;> cases h
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, hend, hinpos, hout, hlen, p, s, k, hder, by omega, by omega, htw⟩
  · have hposM : c.workTapePos 0 = 1 + ((insertPref p r j).length : ℤ) := by
      by_contra hne'
      have hgt : (insertPref p r j).length < (c.workTapePos 0 - 1).toNat := by omega
      have hread := tapeWord_get htw' hcurIdx
      rw [← hposEq] at hread
      change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hread] at hw
      have hmem : SimSym.marked b' ∈ s.map SimSym.sym ++ List.replicate k SimSym.pad := by
        have h1 : (insertPref p r j ++ SimSym.marked b ::
            (s.map SimSym.sym ++ List.replicate k SimSym.pad))[(c.workTapePos 0 - 1).toNat]? =
            some (SimSym.marked b') := by
          rw [List.getElem?_eq_getElem (htw'.1.symm ▸ hcurIdx)]
          exact hw
        rw [List.getElem?_append_right (by omega),
          show (c.workTapePos 0 - 1).toNat - (insertPref p r j).length =
            ((c.workTapePos 0 - 1).toNat - (insertPref p r j).length - 1) + 1 by omega,
          List.getElem?_cons_succ] at h1
        exact List.mem_of_getElem? h1
      simp at hmem
    have hb' : b' = b := by
      have hread := tapeWord_get_mid htw'
      change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hposM, hread] at hw
      injection hw with h1
      injection h1 with h2
      exact h2.symm
    subst b'
    have hmarkLt : (insertPref p r j).length < w.length := by omega
    have htwNext : TapeWord (Function.update (c.workTapes 0) (1 + ((insertPref p r j).length : ℤ))
        (some (.sym b))) w.length ((p ++ (ruleOf G r).bottom.take
          ((ruleOf G r).top.length + j.val + 1) ++ s).map SimSym.sym ++
            List.replicate k SimSym.pad) := by
      rw [← List.take_append_getElem (l := (ruleOf G r).bottom)
        (i := (ruleOf G r).top.length + j.val)]
      simpa only [insertPref, b, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using
        tapeWord_set_mid (b := .sym b) htw'
    exact reachInv_of_nextAfterInsert hne hend hinpos hout hlen hder
      (hprefLen ▸ hposM) (hprefLen ▸ hmarkLt) (hprefLen ▸ htwNext)

private theorem reachInv_step_verifyRewind {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some .verifyRewind) : ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hlo, hhi, hend, hinLo, hinHi, hout, u, hder, htw⟩
  obtain ⟨act, htr, rfl⟩ := hstep
  have hinOneOfLeft : c.inputSymbol = some .leftEnd → c.inputPos.val = 1 := by
    intro hinp
    by_contra hne1
    by_cases hR : c.inputPos.val = w.length + 2
    · rw [inputSymbol_simFramed_right hR] at hinp; cases hinp
    · rw [inputSymbol_simFramed_inner (i := c.inputPos.val - 2) (by omega) (by omega)] at hinp
      cases hinp
  have hposPosOfNe : c.workTapeSymbols 0 ≠ some .leftEnd → 0 < c.workTapePos 0 := fun hw => by
    by_contra hle
    exact hw (show c.workTapes 0 (c.workTapePos 0) = _ by
      rw [show c.workTapePos 0 = 0 by omega, hend.1])
  have hinGtOfNe : c.inputSymbol ≠ some .leftEnd → 1 < c.inputPos.val := fun hinp => by
    by_contra hle; exact hinp (inputSymbol_simFramed_zero (by omega))
  rcases htr with ⟨hinp, hw, rfl⟩ | ⟨hinp, hw, _, rfl⟩ | ⟨hinp, hw, rfl⟩ | ⟨hinp, hw, _, rfl⟩
  · have h0 := pos_eq_zero_of_leftEnd htw hend hlo hhi hw
    have h1 := hinOneOfLeft hinp
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
    refine ⟨hne, hend, hout, 0, u, Nat.zero_le _, by omega, ?_, hder, htw, fun _ hi => by omega⟩
    rw [MultiTapeTM.val_moveInputPos_pos, h1]
    have := simFramed_getElem G w
    omega
  · have hposPos := hposPosOfNe hw
    have hinGt := hinGtOfNe hinp
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, MultiTapeTM.val_moveInputPos_neg,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, by omega, by omega, hout, u, hder, htw⟩
  · have h0 := pos_eq_zero_of_leftEnd htw hend hlo hhi hw
    have hinGt := hinGtOfNe hinp
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, MultiTapeTM.val_moveInputPos_neg,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, by omega, by omega, hout, u, hder, htw⟩
  · have hposPos := hposPosOfNe hw
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinLo, hinHi, hout, u, hder, htw⟩

private theorem reachInv_step_verifyScan {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some .verifyScan) : ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hout, m, u, hm, hpos, hinpos, hder, htw, hmatch⟩
  obtain ⟨act, ⟨a, hinp, hw, rfl⟩ | ⟨hinp, hw, rfl⟩, rfl⟩ := hstep
  · have hmlt : m < w.length := by
      by_contra hge
      rw [inputSymbol_simFramed_right (by omega)] at hinp
      cases hinp
    have ha : a = w[m]'hmlt := by
      simpa [inputSymbol_simFramed_inner hmlt hinpos] using hinp.symm
    subst ha
    have hread := tapeWord_get htw hmlt
    change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rw [hpos, hread] at hw
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
    refine ⟨hne, hend, hout, m + 1, u, by omega, by omega, ?_, hder, htw, fun i hi => ?_⟩
    · rw [MultiTapeTM.val_moveInputPos_pos]
      have := simFramed_getElem G w
      omega
    · by_cases him : i = m
      · subst him
        rw [List.getElem?_eq_getElem (by rw [htw.1]; exact hmlt)]
        exact hw
      · exact hmatch i (by omega)
  · have hmeq : m = w.length := by
      by_contra hne'
      rw [inputSymbol_simFramed_inner (i := m) (by omega) hinpos] at hinp
      cases hinp
    subst hmeq
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, moveInputPos_zero,
      Option.toList_some, hout, List.nil_append]
    refine ⟨by omega, by omega, fun _ => ?_⟩
    have hxsEq : u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad =
        (w.map Symbol.terminal).map SimSym.sym := by
      apply List.ext_getElem (by rw [htw.1]; simp)
      intro i hi1 hi2
      have hmi := hmatch i (by simpa using hi2)
      rw [List.getElem?_eq_getElem hi1] at hmi
      simpa using Option.some.inj hmi
    have hulen : u.length = w.length := by
      by_contra hne'
      have hlt : u.length < w.length := by
        have := htw.1
        simp at this
        omega
      have h1 := congrArg (·[u.length]?) hxsEq
      rw [List.getElem?_append_right (by simp), List.getElem?_replicate,
        List.getElem?_eq_getElem (by simp only [List.map_map, List.length_map]; exact hlt)] at h1
      simp [show 0 < w.length - u.length by omega] at h1
    rw [hulen, Nat.sub_self, List.replicate_zero, List.append_nil] at hxsEq
    have huEq : u = w.map Symbol.terminal :=
      List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) hxsEq
    change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
    exact huEq ▸ hder

private theorem reachInv_step {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c) :
    ReachInv G w c' := by
  rcases hq : c.state with _ | q
  · rw [(MultiTapeNTM.step_of_halt hq).mp hstep]; exact hinv
  · cases q with
    | initStart => exact reachInv_step_init hstep hinv (Or.inl hq)
    | initCheckEmpty => exact reachInv_step_init hstep hinv (Or.inr (Or.inl hq))
    | initWriteStart => exact reachInv_step_init hstep hinv (Or.inr (Or.inr (Or.inl hq)))
    | initPad => exact reachInv_step_init hstep hinv (Or.inr (Or.inr (Or.inr hq)))
    | seek => exact reachInv_step_seek hstep hinv hq
    | matchRule r i => exact reachInv_step_matchRule hstep hinv hq
    | insertSym r j => exact reachInv_step_insert hstep hinv hq
    | shiftRight r j carry => exact reachInv_step_shiftRight hstep hinv hq
    | shiftRewind r j => exact reachInv_step_shiftRewind hstep hinv hq
    | verifyRewind => exact reachInv_step_verifyRewind hstep hinv hq
    | verifyScan => exact reachInv_step_verifyScan hstep hinv hq

private theorem reachInv_of_computationPath {G : PhraseStructureGrammar T} {w : List T}
    (p : (simNTM G).ComputationPath (simFramed G w)) :
    ∀ c ∈ p.toRunPath, ReachInv G w c := by
  rintro c ⟨i, rfl⟩
  induction i using Fin.induction with
  | zero =>
    change ReachInv G w p.toRunPath.head
    rw [p.head_eq]
    exact reachInv_init G w
  | succ i ih => exact reachInv_step (p.toRunPath.step i) ih

private theorem simNTM_runsInSpace (G : PhraseStructureGrammar T) (w : List T) :
    (simNTM G).RunsInSpace (simFramed G w) (1 * w.length + 2) := by
  intro p
  have hcard := MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
    (S := fun _ => Finset.Icc (0 : ℤ) (w.length + 1))
    (fun c hc i => by fin_cases i; exact reachInv_pos_mem_Icc (reachInv_of_computationPath p c hc))
  have hIcc : (Finset.Icc (0 : ℤ) (w.length + 1)).card = 1 * w.length + 2 := by
    rw [Int.card_Icc]
    omega
  simpa [MultiTapeNTM.ComputationPath.space, hIcc] using hcard

private theorem simNTM_sound {G : PhraseStructureGrammar T} {w : List T}
    (hacc : ∃ p : (simNTM G).ComputationPath (simFramed G w),
      p.last.Halted ∧ p.last.output = [.leftEnd]) :
    w ∈ G.language := by
  obtain ⟨p, hhalt, hout⟩ := hacc
  have hinv := reachInv_of_computationPath p p.last p.toRunPath.last_mem
  rw [ReachInv, hhalt] at hinv
  exact hinv.2.2 hout

/-! ### Completeness: every grammar derivation is simulated by `simNTM G` -/

private theorem exists_computationPath_of_reflTransGen {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {input : List Symbol} {c : Cfg k Symbol State input}
    (h : ReflTransGen ntm.Step (ntm.initCfg input) c) :
    ∃ p : ntm.ComputationPath input, p.last = c := by
  induction h with
  | refl => exact ⟨⟨RelSeries.singleton _ _, rfl⟩, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, rfl⟩ := ih
    exact ⟨⟨p.toRunPath.snoc _ hstep, (RelSeries.head_snoc _ _ _).trans p.head_eq⟩,
      RelSeries.last_snoc p.toRunPath _ hstep⟩

private def mkCfg (G : PhraseStructureGrammar T) (w : List T) (q : Option (SimState T G))
    (inPos : Fin ((simFramed G w).length + 2)) (tape : ℤ → Option (SimSym T G.NT))
    (wPos : ℤ) (out : List (SimSym T G.NT)) :
    Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w) :=
  ⟨q, inPos, fun _ => tape, fun _ => wPos, out⟩

private theorem step_mkCfg {G : PhraseStructureGrammar T} {w : List T}
    {q : SimState T G} {q' : Option (SimState T G)}
    {inPos inPos' : Fin ((simFramed G w).length + 2)}
    {tape tape' : ℤ → Option (SimSym T G.NT)} {wPos wPos' : ℤ}
    {out out' : List (SimSym T G.NT)}
    {inMove wMove : SignType} {wWrite : Option (Option (SimSym T G.NT))}
    {outSym : Option (SimSym T G.NT)}
    (htr : simTr G q (mkCfg G w (some q) inPos tape wPos out).inputSymbol
      (fun _ => tape wPos) (mkAct inMove wWrite wMove outSym q'))
    (hin : moveInputPos inPos inMove = inPos')
    (htape : wWrite.elim tape (Function.update tape wPos) = tape')
    (hwpos : wPos + wMove = wPos')
    (hout : out ++ outSym.toList = out') :
    (simNTM G).Step (mkCfg G w (some q) inPos tape wPos out)
      (mkCfg G w q' inPos' tape' wPos' out') :=
  ⟨mkAct inMove wWrite wMove outSym q', htr,
    Cfg.ext rfl hin.symm
      (funext fun i => by
        fin_cases i
        cases wWrite <;> simpa [Action.apply, mkAct, mkCfg] using htape.symm)
      (funext fun i => by fin_cases i; simpa [Action.apply, mkAct, mkCfg] using hwpos.symm)
      hout.symm⟩

private theorem step_mkCfg_work {G : PhraseStructureGrammar T} {w : List T}
    {q : SimState T G} {q' : Option (SimState T G)}
    {inPos : Fin ((simFramed G w).length + 2)}
    {tape tape' : ℤ → Option (SimSym T G.NT)} {wPos wPos' : ℤ}
    {wMove : SignType} {wWrite : Option (Option (SimSym T G.NT))}
    (htr : simTr G q (mkCfg G w (some q) inPos tape wPos []).inputSymbol
      (fun _ => tape wPos) (mkAct 0 wWrite wMove none q'))
    (htape : wWrite.elim tape (Function.update tape wPos) = tape')
    (hwpos : wPos + wMove = wPos') :
    (simNTM G).Step (mkCfg G w (some q) inPos tape wPos [])
      (mkCfg G w q' inPos tape' wPos' []) :=
  step_mkCfg htr (moveInputPos_zero inPos) htape hwpos rfl

private theorem step_initStart (G : PhraseStructureGrammar T) (w : List T) :
    (simNTM G).Step ((simNTM G).initCfg (simFramed G w))
      (mkCfg G w (some .initCheckEmpty) ⟨2, by rw [simFramed_getElem]; omega⟩
        (Function.update (fun _ => none) 0 (some .leftEnd)) 0 []) := by
  have hxlen := simFramed_getElem G w
  have hinit : (simNTM G).initCfg (simFramed G w) =
      mkCfg G w (some .initStart) ⟨1, by omega⟩ (fun _ => none) 0 [] :=
    Cfg.ext rfl (Fin.ext (Nat.mod_eq_of_lt (show 1 < (simFramed G w).length + 2 by omega)))
      (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl) rfl
  rw [hinit]
  exact step_mkCfg ⟨inputSymbol_simFramed_zero rfl, rfl⟩
    (moveInputPos_fin_succ _) rfl (by simp) rfl

private theorem reaches_init_to_seek {G : PhraseStructureGrammar T} {w : List T}
    (hne : 1 ≤ w.length) :
    ∃ tape : ℤ → Option (SimSym T G.NT),
      Endmarked tape w.length ∧
      TapeWord tape w.length
        ([.sym (.nonterminal G.initial)] ++ List.replicate (w.length - 1) .pad) ∧
      ReflTransGen (simNTM G).Step ((simNTM G).initCfg (simFramed G w))
        (mkCfg G w (some .seek) ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩
          tape w.length []) := by
  have hxlen := simFramed_getElem G w
  let p2 : Fin ((simFramed G w).length + 2) := ⟨2, by omega⟩
  let p3 : Fin ((simFramed G w).length + 2) := ⟨3, by omega⟩
  let t1 : ℤ → Option (SimSym T G.NT) := Function.update (fun _ => none) 0 (some .leftEnd)
  let t2 : ℤ → Option (SimSym T G.NT) :=
    Function.update t1 1 (some (.sym (.nonterminal G.initial)))
  have hstep1 := step_initStart G w
  have hstep2 : (simNTM G).Step (mkCfg G w (some .initCheckEmpty) p2 t1 0 [])
      (mkCfg G w (some .initWriteStart) p3 t1 1 []) :=
    step_mkCfg (Or.inr ⟨⟨w[0]'hne, inputSymbol_simFramed_inner hne rfl⟩, rfl⟩)
      (moveInputPos_fin_succ _) rfl (by simp) rfl
  have hstep3 : (simNTM G).Step (mkCfg G w (some .initWriteStart) p3 t1 1 [])
      (mkCfg G w (some .initPad) p3 t2 2 []) :=
    step_mkCfg_work rfl rfl (by simp)
  have hpadLoop : ∀ m : ℕ, (hm : m ≤ w.length - 1) →
      ∃ tape : ℤ → Option (SimSym T G.NT),
        tape 0 = some .leftEnd ∧ tape 1 = some (.sym (.nonterminal G.initial)) ∧
        (∀ i : ℕ, 2 ≤ i → i < 2 + m → tape i = some .pad) ∧
        ReflTransGen (simNTM G).Step (mkCfg G w (some .initPad) p3 t2 2 [])
          (mkCfg G w (some .initPad) ⟨3 + m, by omega⟩ tape (2 + m : ℕ) []) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨t2, by simp [t2, t1], by simp [t2], fun _ _ _ => by omega, ReflTransGen.refl⟩
    | succ m ih =>
      intro hm
      obtain ⟨tape, h0, h1, hpads, hreach⟩ := ih (by omega)
      let tape' := Function.update tape (2 + m : ℕ) (some .pad)
      refine ⟨tape', ?_, ?_, ?_, hreach.tail (step_mkCfg
        (Or.inl ⟨⟨w[1 + m]'(by omega),
          inputSymbol_simFramed_inner (by omega) (by simp [mkCfg]; omega)⟩, rfl⟩)
        (moveInputPos_fin_succ _) rfl (by simp; omega) rfl)⟩
      · dsimp only [tape']
        rw [Function.update_of_ne (by omega)]
        exact h0
      · dsimp only [tape']
        rw [Function.update_of_ne (by omega)]
        exact h1
      · intro i hi1 hi2
        by_cases him : i = 2 + m
        · subst him
          simp [tape']
        · dsimp only [tape']
          rw [Function.update_of_ne (by omega)]
          exact hpads i hi1 (by omega)
  obtain ⟨tape, h0, h1, hpads, hloop⟩ := hpadLoop (w.length - 1) le_rfl
  let tapeF := Function.update tape (w.length + 1 : ℤ) (some .rightEnd)
  have hfin : (simNTM G).Step
      (mkCfg G w (some .initPad) ⟨3 + (w.length - 1), by omega⟩ tape (2 + (w.length - 1) : ℕ) [])
      (mkCfg G w (some .seek) ⟨w.length + 2, by omega⟩ tapeF w.length []) :=
    step_mkCfg (Or.inr ⟨inputSymbol_simFramed_right (by simp [mkCfg]; omega), rfl⟩)
      ((moveInputPos_zero _).trans (Fin.ext (by change 3 + (w.length - 1) = w.length + 2; omega)))
      (by
        have hpos : ((2 + (w.length - 1) : ℕ) : ℤ) = (w.length + 1 : ℤ) := by omega
        simp only [tapeF, hpos, Option.elim_some])
      (by simp only [SignType.cast]; omega) rfl
  refine ⟨tapeF, ⟨?_, by simp [tapeF]⟩, ⟨by simp; omega, fun i hi => ?_⟩,
    (ReflTransGen.head hstep1 (ReflTransGen.head hstep2 (ReflTransGen.head hstep3 hloop))).tail
      hfin⟩
  · dsimp only [tapeF]
    rw [Function.update_of_ne (by omega)]
    exact h0
  · have hi' : i < w.length := by
      simp at hi
      omega
    dsimp only [tapeF]
    rw [Function.update_of_ne (by omega)]
    cases i with
    | zero => simpa using h1
    | succ i' =>
      have : (1 + ((i' + 1 : ℕ) : ℤ)) = ((i' + 2 : ℕ) : ℤ) := by omega
      rw [this, hpads (i' + 2) (by omega) (by omega)]
      simp [List.getElem_cons_succ]

private theorem reaches_seek_move {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} {u : List (Symbol T G.NT)}
    (htw : TapeWord tape w.length (u.map .sym ++ List.replicate (w.length - u.length) .pad))
    (hend : Endmarked tape w.length)
    {inPos : Fin ((simFramed G w).length + 2)} {a b : ℕ} (ha : a ≤ w.length + 1)
    (hb : b ≤ w.length + 1) :
    ReflTransGen (simNTM G).Step (mkCfg G w (some .seek) inPos tape a [])
      (mkCfg G w (some .seek) inPos tape b []) := by
  have hstepRight : ∀ k : ℕ, k ≤ w.length →
      (simNTM G).Step (mkCfg G w (some .seek) inPos tape k [])
        (mkCfg G w (some .seek) inPos tape (k + 1 : ℕ) []) := by
    intro k hk
    refine step_mkCfg_work (wWrite := none) (wMove := .pos) ?_ rfl (by simp)
    cases k with
    | zero => exact Or.inl ⟨by simpa using hend.1, rfl⟩
    | succ k' =>
      refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inr rfl⟩))
      simpa [add_comm] using tapeWord_sym_or_pad htw (show k' < w.length by omega)
  have hstepLeft : ∀ k : ℕ, 1 ≤ k → k ≤ w.length + 1 →
      (simNTM G).Step (mkCfg G w (some .seek) inPos tape k [])
        (mkCfg G w (some .seek) inPos tape (k - 1 : ℕ) []) := by
    intro k hk1 hk2
    refine step_mkCfg_work (wWrite := none) (wMove := .neg) ?_ rfl (by simp; omega)
    by_cases hkEnd : k = w.length + 1
    · subst hkEnd
      exact Or.inr (Or.inl ⟨by simpa using hend.2, rfl⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inl rfl⟩))
      have heq : (1 + ((k - 1 : ℕ) : ℤ)) = (k : ℤ) := by omega
      simpa [heq] using tapeWord_sym_or_pad htw (show k - 1 < w.length by omega)
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact ReflTransGen.refl
    | succ d ih => exact (ih (by omega)).tail (hstepRight (a + d) (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    clear hba
    induction d with
    | zero => exact ReflTransGen.refl
    | succ d ih =>
      refine ReflTransGen.head (hstepLeft (b + d + 1) (by omega) (by omega)) ?_
      simpa using ih (by omega)

private theorem reaches_matchLoop {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} {p s : List (Symbol T G.NT)}
    {r : Fin G.rules.card} (htopPos : 0 < (ruleOf G r).top.length)
    (hlen : (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length)
    (hfit : (p ++ (ruleOf G r).bottom ++ s).length ≤ w.length)
    (htw : TapeWord tape w.length
      ((p ++ (ruleOf G r).top ++ s).map .sym ++
        List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) .pad))
    (hend : Endmarked tape w.length)
    {inPos : Fin ((simFramed G w).length + 2)} :
    ∀ i : ℕ, i ≤ (ruleOf G r).top.length →
      ∃ tape₁ : ℤ → Option (SimSym T G.NT),
        Endmarked tape₁ w.length ∧
        TapeWord tape₁ w.length
          ((p ++ (ruleOf G r).bottom.take i ++ (ruleOf G r).top.drop i ++ s).map .sym ++
            List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) .pad) ∧
        ReflTransGen (simNTM G).Step
          (mkCfg G w (some (.matchRule r ⟨0, htopPos⟩)) inPos tape (1 + p.length : ℕ) [])
          (mkCfg G w (some (if h : i < (ruleOf G r).top.length then .matchRule r ⟨i, h⟩
            else if hδ : 0 < (ruleOf G r).bottom.length - (ruleOf G r).top.length then
              .insertSym r ⟨0, hδ⟩ else .seek))
            inPos tape₁ (1 + (p.length + i) : ℕ) []) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨tape, hend, by simpa using htw, ?_⟩
    simp only [htopPos, ↓reduceDIte]
    exact ReflTransGen.refl
  | succ i ih =>
    intro hi
    have hilt : i < (ruleOf G r).top.length := by omega
    obtain ⟨tape₁, hend₁, htw₁, hreach₁⟩ := ih (by omega)
    simp only [hilt, ↓reduceDIte] at hreach₁
    have hidxLt : p.length + i < w.length := by
      simp only [List.length_append] at hfit
      omega
    have hiBot : i < (ruleOf G r).bottom.length := lt_of_lt_of_le hilt hlen
    have hmin : min i (ruleOf G r).bottom.length = i := Nat.min_eq_left (Nat.le_of_lt hiBot)
    have hdrop : (ruleOf G r).top.drop i = (ruleOf G r).top[i] :: (ruleOf G r).top.drop (i + 1) :=
      List.drop_eq_getElem_cons hilt
    have hprefLen : ((p ++ (ruleOf G r).bottom.take i).map SimSym.sym).length = p.length + i := by
      simp only [List.length_map, List.length_append, List.length_take, hmin]
    have htw₁' : TapeWord tape₁ w.length
        ((p ++ (ruleOf G r).bottom.take i).map SimSym.sym ++
          .sym (ruleOf G r).top[i] :: (((ruleOf G r).top.drop (i + 1) ++ s).map SimSym.sym ++
            List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) SimSym.pad)) := by
      rw [hdrop] at htw₁
      simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] using htw₁
    have hread := tapeWord_get_mid htw₁'
    rw [hprefLen] at hread
    let tape₂ := Function.update tape₁ (1 + (p.length + i : ℤ))
      (some (.sym ((ruleOf G r).bottom[i]'hiBot)))
    have hstep : (simNTM G).Step
        (mkCfg G w (some (.matchRule r ⟨i, hilt⟩)) inPos tape₁ (1 + (p.length + i) : ℕ) [])
        (mkCfg G w (some (nextAfterMatch G r ⟨i, hilt⟩)) inPos tape₂
          (1 + (p.length + (i + 1)) : ℕ) []) :=
      step_mkCfg_work
        ⟨hlen, by simpa [Nat.cast_add, Nat.cast_one] using hread, rfl⟩
        (by simp [tape₂, Nat.cast_add]) (by simp only [SignType.cast]; omega)
    have hset := tapeWord_set_mid (b := .sym ((ruleOf G r).bottom[i]'hiBot)) htw₁'
    rw [hprefLen] at hset
    have htw₂ : TapeWord tape₂ w.length
        ((p ++ (ruleOf G r).bottom.take (i + 1) ++ (ruleOf G r).top.drop (i + 1) ++
            s).map SimSym.sym ++
          List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) SimSym.pad) := by
      rw [← List.take_append_getElem (l := (ruleOf G r).bottom) (i := i)]
      simpa only [tape₂, Nat.cast_add, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using hset
    refine ⟨tape₂, ?_, htw₂, hreach₁.tail hstep⟩
    simpa [tape₂, Nat.cast_add] using
      endmarked_update_inner hend₁ hidxLt (some (.sym ((ruleOf G r).bottom[i]'hiBot)))

private theorem reaches_shiftRightLoop {G : PhraseStructureGrammar T} {w : List T}
    {p : List (Symbol T G.NT)} {r : Fin G.rules.card}
    {j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)}
    {k' : ℕ} {inPos : Fin ((simFramed G w).length + 2)} :
    ∀ (s₂ s₁ : List (Symbol T G.NT)) (carry : Symbol T G.NT)
      (tapeS : ℤ → Option (SimSym T G.NT)),
      Endmarked tapeS w.length →
      TapeWord tapeS w.length
        ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map .sym ++
          [.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(rule_insert_lt_bottom j))]
          ++ (s₁ ++ s₂).map .sym ++ List.replicate (k' + 1) .pad) →
      ∃ tapeE : ℤ → Option (SimSym T G.NT),
        Endmarked tapeE w.length ∧
        TapeWord tapeE w.length
          ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map .sym ++
            [.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'
              (rule_insert_lt_bottom j))] ++
            (s₁ ++ carry :: s₂).map .sym ++ List.replicate k' .pad) ∧
        ReflTransGen (simNTM G).Step
          (mkCfg G w (some (.shiftRight r j carry)) inPos tapeS
            (1 + (p.length + (ruleOf G r).top.length + j.val + 1 + s₁.length) : ℕ) [])
          (mkCfg G w (some (.shiftRewind r j)) inPos tapeE
            (1 + (p.length + (ruleOf G r).top.length + j.val + s₁.length + s₂.length) : ℕ) []) := by
  have hidx := rule_insert_lt_bottom j
  intro s₂
  induction s₂ with
  | nil =>
    intro s₁ carry tapeS hendS htwS
    let pref := insertPref p r j ++
      [SimSym.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx)] ++
      s₁.map SimSym.sym
    have hprefLen : pref.length =
        p.length + (ruleOf G r).top.length + j.val + 1 + s₁.length := by
      simp only [pref, List.length_append, insertPref_length, List.length_singleton,
        List.length_map]
    have htwP : TapeWord tapeS w.length (pref ++ .pad :: List.replicate k' .pad) := by
      simpa only [pref, insertPref, List.append_nil, List.replicate_succ, List.append_assoc] using
        htwS
    have hidxLt : pref.length < w.length := by
      have := htwP.1
      simp only [List.length_append, List.length_cons, List.length_replicate] at this
      omega
    let tapeE := Function.update tapeS (1 + pref.length : ℕ) (some (.sym carry))
    have hstepE : (simNTM G).Step
        (mkCfg G w (some (.shiftRight r j carry)) inPos tapeS (1 + pref.length : ℕ) [])
        (mkCfg G w (some (.shiftRewind r j)) inPos tapeE
          (1 + (p.length + (ruleOf G r).top.length + j.val + s₁.length +
            ([] : List (Symbol T G.NT)).length) : ℕ) []) :=
      step_mkCfg_work
        (Or.inr ⟨by simpa [Nat.cast_add, Nat.cast_one] using tapeWord_get_mid htwP, rfl⟩)
        rfl (by
          simp only [List.length_nil, hprefLen, SignType.cast]
          omega)
    rw [← hprefLen]
    exact ⟨tapeE, by simpa [tapeE, Nat.cast_add, Nat.cast_one] using
        endmarked_update_inner hendS hidxLt (some (.sym carry)),
      by simpa [tapeE, pref, insertPref, Nat.cast_add, Nat.cast_one, List.append_assoc] using
        tapeWord_set_mid (b := .sym carry) htwP,
      ReflTransGen.single hstepE⟩
  | cons next s₂' ihS =>
    intro s₁ carry tapeS hendS htwS
    let pref := insertPref p r j ++
      [SimSym.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx)] ++
      s₁.map SimSym.sym
    have hprefLen : pref.length =
        p.length + (ruleOf G r).top.length + j.val + 1 + s₁.length := by
      simp only [pref, List.length_append, insertPref_length, List.length_singleton,
        List.length_map]
    have htwS' : TapeWord tapeS w.length
        (pref ++ .sym next :: (s₂'.map SimSym.sym ++ List.replicate (k' + 1) .pad)) := by
      simpa only [pref, insertPref, List.map_append, List.map_cons, List.cons_append,
        List.append_assoc] using htwS
    have hidxLt : pref.length < w.length := by
      have := htwS'.1
      simp only [List.length_append, List.length_cons, List.length_map,
        List.length_replicate] at this
      omega
    let tapeN := Function.update tapeS (1 + pref.length : ℕ) (some (.sym carry))
    have hstepN : (simNTM G).Step
        (mkCfg G w (some (.shiftRight r j carry)) inPos tapeS (1 + pref.length : ℕ) [])
        (mkCfg G w (some (.shiftRight r j next)) inPos tapeN
          (1 + (p.length + (ruleOf G r).top.length + j.val + 1 + (s₁ ++ [carry]).length) : ℕ)
          []) :=
      step_mkCfg_work
        (Or.inl ⟨next, by simpa [Nat.cast_add, Nat.cast_one] using tapeWord_get_mid htwS', rfl⟩)
        rfl (by
          simp only [List.length_append, List.length_singleton, hprefLen, SignType.cast]
          omega)
    obtain ⟨tapeE, hendE, htwE, hreachE⟩ :=
      ihS (s₁ ++ [carry]) next tapeN
        (by simpa [tapeN, Nat.cast_add, Nat.cast_one] using
          endmarked_update_inner hendS hidxLt (some (.sym carry)))
        (by simpa only [tapeN, pref, insertPref, Nat.cast_add, Nat.cast_one, List.map_append,
          List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using
          tapeWord_set_mid (b := .sym carry) htwS')
    rw [← hprefLen]
    refine ⟨tapeE, hendE, by simpa [List.append_assoc] using htwE, ReflTransGen.head hstepN ?_⟩
    convert hreachE using 2
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem reaches_shiftRewindLoop {G : PhraseStructureGrammar T} {w : List T}
    {p s : List (Symbol T G.NT)} {r : Fin G.rules.card}
    {j : Fin ((ruleOf G r).bottom.length - (ruleOf G r).top.length)}
    {k' : ℕ} {tapeE : ℤ → Option (SimSym T G.NT)}
    {inPos : Fin ((simFramed G w).length + 2)}
    (htwE : TapeWord tapeE w.length
      ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map .sym ++
        [.marked
          ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'(rule_insert_lt_bottom j))] ++
        s.map .sym ++ List.replicate k' .pad)) :
    ∀ m : ℕ, m ≤ s.length →
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some (.shiftRewind r j)) inPos tapeE
          (1 + (p.length + (ruleOf G r).top.length + j.val + m) : ℕ) [])
        (mkCfg G w (some (.shiftRewind r j)) inPos tapeE
          (1 + (p.length + (ruleOf G r).top.length + j.val) : ℕ) []) := by
  have hidx := rule_insert_lt_bottom j
  have hmin : min ((ruleOf G r).top.length + j.val) (ruleOf G r).bottom.length =
      (ruleOf G r).top.length + j.val :=
    Nat.min_eq_left (Nat.le_of_lt hidx)
  intro m
  induction m with
  | zero =>
    intro _
    exact ReflTransGen.refl
  | succ m ihR =>
    intro hm
    set idx := p.length + (ruleOf G r).top.length + j.val + (m + 1)
    have hidxLt : idx < w.length := by
      have := htwE.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_singleton,
        List.length_replicate, hmin] at this
      omega
    have hreadR := tapeWord_get htwE hidxLt
    have hgetR : ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j.val)).map
          SimSym.sym ++
        [SimSym.marked ((ruleOf G r).bottom[(ruleOf G r).top.length + j.val]'hidx)] ++
        s.map SimSym.sym ++ List.replicate k' SimSym.pad)[idx]'(by rw [htwE.1]; exact hidxLt) =
        .sym (s[m]'(by omega)) := by
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map,
          List.length_take, List.length_singleton, hmin, idx]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_map,
          List.length_take, List.length_singleton, hmin, idx]; omega), List.getElem_map]
      congr 2
      simp only [List.length_append, List.length_map, List.length_take,
        List.length_singleton, hmin, idx]
      omega
    rw [hgetR] at hreadR
    have hstepR : (simNTM G).Step
        (mkCfg G w (some (.shiftRewind r j)) inPos tapeE (1 + idx : ℕ) [])
        (mkCfg G w (some (.shiftRewind r j)) inPos tapeE
          (1 + (p.length + (ruleOf G r).top.length + j.val + m) : ℕ) []) :=
      step_mkCfg_work
        (Or.inl ⟨Or.inl ⟨s[m]'(by omega), by simpa [Nat.cast_add, Nat.cast_one] using hreadR⟩, rfl⟩)
        rfl (by simp [idx]; omega)
    exact ReflTransGen.head hstepR (ihR (by omega))

private theorem reaches_insertLoop {G : PhraseStructureGrammar T} {w : List T}
    {tape₁ : ℤ → Option (SimSym T G.NT)} {p s : List (Symbol T G.NT)}
    {r : Fin G.rules.card}
    (hδ : 0 < (ruleOf G r).bottom.length - (ruleOf G r).top.length)
    (hfit : (p ++ (ruleOf G r).bottom ++ s).length ≤ w.length)
    (htw₁ : TapeWord tape₁ w.length
      ((p ++ (ruleOf G r).bottom.take (ruleOf G r).top.length ++ s).map .sym ++
        List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) .pad))
    (hend₁ : Endmarked tape₁ w.length)
    {inPos : Fin ((simFramed G w).length + 2)} :
    ∀ j : ℕ, j ≤ (ruleOf G r).bottom.length - (ruleOf G r).top.length →
      ∃ tape₂ : ℤ → Option (SimSym T G.NT),
        Endmarked tape₂ w.length ∧
        TapeWord tape₂ w.length
          ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j) ++ s).map .sym ++
            List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length - j) .pad) ∧
        ReflTransGen (simNTM G).Step
          (mkCfg G w (some (.insertSym r ⟨0, hδ⟩)) inPos tape₁
            (1 + (p.length + (ruleOf G r).top.length) : ℕ) [])
          (mkCfg G w (some (if hj' : j < (ruleOf G r).bottom.length - (ruleOf G r).top.length then
            .insertSym r ⟨j, hj'⟩ else .seek))
            inPos tape₂ (1 + (p.length + (ruleOf G r).top.length + j) : ℕ) []) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨tape₁, hend₁, by simpa using htw₁, by simp only [hδ, ↓reduceDIte]; exact .refl⟩
  | succ j ih =>
    intro hj
    have hjlt : j < (ruleOf G r).bottom.length - (ruleOf G r).top.length := by omega
    obtain ⟨tape₂, hend₂, htw₂, hreach₂⟩ := ih (by omega)
    simp only [hjlt, ↓reduceDIte] at hreach₂
    have hidx : (ruleOf G r).top.length + j < (ruleOf G r).bottom.length := by omega
    let b := (ruleOf G r).bottom[(ruleOf G r).top.length + j]'hidx
    let pref := insertPref p r ⟨j, hjlt⟩
    have hprefLen : pref.length = p.length + (ruleOf G r).top.length + j :=
      insertPref_length p r ⟨j, hjlt⟩
    have hkPos : 0 < w.length - (p ++ (ruleOf G r).top ++ s).length - j := by
      simp only [List.length_append] at hfit ⊢; omega
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
    have hsub : w.length - (p ++ (ruleOf G r).top ++ s).length - (j + 1) = k' := by omega
    have hposLt : pref.length < w.length := by simp only [List.length_append] at hfit; omega
    let c0 := mkCfg G w (some (.insertSym r ⟨0, hδ⟩)) inPos tape₁
      (1 + (p.length + (ruleOf G r).top.length) : ℕ) []
    suffices ∃ (st : SimState T G) (tapeX : ℤ → Option (SimSym T G.NT)) (a : SimSym T G.NT),
        Endmarked tapeX w.length ∧
        TapeWord tapeX w.length (pref ++ a :: (s.map SimSym.sym ++ List.replicate k' .pad)) ∧
        ReflTransGen (simNTM G).Step c0 (mkCfg G w (some st) inPos tapeX (1 + pref.length : ℕ) []) ∧
        simTr G st (mkCfg G w (some st) inPos tapeX (1 + pref.length : ℕ) []).inputSymbol
          (fun _ => tapeX (1 + pref.length : ℕ))
          (mkAct 0 (some (some (.sym b))) .pos none (some (nextAfterInsert G r ⟨j, hjlt⟩))) by
      obtain ⟨st, tapeX, a, hendX, htwX, hreachX, htrX⟩ := this
      let tape₃ := Function.update tapeX (1 + pref.length : ℕ) (some (.sym b))
      refine ⟨tape₃, by simpa [tape₃, Nat.cast_add, Nat.cast_one] using
          endmarked_update_inner hendX hposLt (some (.sym b)), ?_,
        hreachX.tail (step_mkCfg_work htrX rfl (by simp only [hprefLen, SignType.cast]; omega))⟩
      rw [show (ruleOf G r).top.length + (j + 1) = (ruleOf G r).top.length + j + 1 by omega,
        ← List.take_append_getElem (l := (ruleOf G r).bottom) (i := (ruleOf G r).top.length + j),
        hsub]
      simpa only [tape₃, pref, insertPref, b, Nat.cast_add, Nat.cast_one, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using
        tapeWord_set_mid (b := .sym b) htwX
    rw [hk'] at htw₂
    cases hs : s with
    | nil =>
      rw [hs] at htw₂
      have htwP : TapeWord tape₂ w.length
          (pref ++ .pad :: (([] : List _).map SimSym.sym ++ List.replicate k' .pad)) := by
        simpa [pref, insertPref, List.replicate_succ] using htw₂
      exact ⟨.insertSym r ⟨j, hjlt⟩, tape₂, .pad, hend₂, htwP, hprefLen ▸ hreach₂,
        Or.inl ⟨by simpa [Nat.cast_add, Nat.cast_one] using tapeWord_get_mid htwP, rfl⟩⟩
    | cons old s' =>
      rw [hs] at htw₂
      have htwS : TapeWord tape₂ w.length
          (pref ++ .sym old :: (s'.map SimSym.sym ++ List.replicate (k' + 1) .pad)) := by
        simpa [pref, insertPref, List.append_assoc] using htw₂
      let tapeM := Function.update tape₂ (1 + pref.length : ℕ) (some (.marked b))
      have hStepMark : (simNTM G).Step
          (mkCfg G w (some (.insertSym r ⟨j, hjlt⟩)) inPos tape₂ (1 + pref.length : ℕ) [])
          (mkCfg G w (some (.shiftRight r ⟨j, hjlt⟩ old)) inPos tapeM
            (1 + (p.length + (ruleOf G r).top.length + j + 1) : ℕ) []) :=
        step_mkCfg_work
          (Or.inr ⟨old, by simpa [Nat.cast_add, Nat.cast_one] using tapeWord_get_mid htwS, rfl⟩)
          rfl (by simp only [hprefLen, SignType.cast]; omega)
      have htwM : TapeWord tapeM w.length
          ((p ++ (ruleOf G r).bottom.take ((ruleOf G r).top.length + j)).map SimSym.sym ++
            [.marked b] ++ ([] ++ s').map SimSym.sym ++ List.replicate (k' + 1) .pad) := by
        simpa [tapeM, pref, insertPref, Nat.cast_add, Nat.cast_one, List.append_assoc] using
          tapeWord_set_mid (b := .marked b) htwS
      obtain ⟨tapeE, hendE, htwE, hreachShift⟩ :=
        reaches_shiftRightLoop (r := r) (j := ⟨j, hjlt⟩) (k' := k') (inPos := inPos)
          s' [] old tapeM
          (by simpa [tapeM, Nat.cast_add, Nat.cast_one] using
            endmarked_update_inner hend₂ hposLt (some (.marked b))) htwM
      simp only [List.nil_append, List.length_nil, Nat.add_zero] at htwE hreachShift
      have hRew : ReflTransGen (simNTM G).Step
          (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
            (1 + (p.length + (ruleOf G r).top.length + j + s'.length) : ℕ) [])
          (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE (1 + pref.length : ℕ) []) := by
        simpa only [hprefLen] using reaches_shiftRewindLoop (r := r) (j := ⟨j, hjlt⟩)
          (s := old :: s') (inPos := inPos) htwE s'.length (Nat.le_succ _)
      have htwE' : TapeWord tapeE w.length
          (pref ++ .marked b :: ((old :: s').map SimSym.sym ++ List.replicate k' .pad)) := by
        simpa [pref, insertPref, b, List.append_assoc] using htwE
      exact ⟨.shiftRewind r ⟨j, hjlt⟩, tapeE, .marked b, hendE, htwE',
        (((hprefLen ▸ hreach₂).tail hStepMark).trans hreachShift).trans hRew,
        Or.inr ⟨b, by simpa [Nat.cast_add, Nat.cast_one] using tapeWord_get_mid htwE', rfl⟩⟩

private theorem reaches_applyRule {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} {p s : List (Symbol T G.NT)}
    {r : Fin G.rules.card} (hlen : (ruleOf G r).top.length ≤ (ruleOf G r).bottom.length)
    (hfit : (p ++ (ruleOf G r).bottom ++ s).length ≤ w.length)
    (htw : TapeWord tape w.length
      ((p ++ (ruleOf G r).top ++ s).map .sym ++
        List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) .pad))
    (hend : Endmarked tape w.length)
    {inPos : Fin ((simFramed G w).length + 2)} :
    ∃ tape' : ℤ → Option (SimSym T G.NT),
      Endmarked tape' w.length ∧
      TapeWord tape' w.length
        ((p ++ (ruleOf G r).bottom ++ s).map .sym ++
          List.replicate (w.length - (p ++ (ruleOf G r).bottom ++ s).length) .pad) ∧
      ∃ pos' : ℕ, pos' ≤ w.length + 1 ∧
        ReflTransGen (simNTM G).Step (mkCfg G w (some .seek) inPos tape (1 + p.length : ℕ) [])
          (mkCfg G w (some .seek) inPos tape' pos' []) := by
  have htopPos : 0 < (ruleOf G r).top.length := by
    obtain ⟨_, hn⟩ := G.hasNonterminal (ruleOf G r) (ruleOf_mem G r)
    exact List.length_pos_of_mem hn
  have htw0 : TapeWord tape w.length
      (p.map SimSym.sym ++ .sym ((ruleOf G r).top[0]'htopPos) ::
        (((ruleOf G r).top.tail ++ s).map SimSym.sym ++
          List.replicate (w.length - (p ++ (ruleOf G r).top ++ s).length) .pad)) := by
    have hcons : (ruleOf G r).top = (ruleOf G r).top[0]'htopPos :: (ruleOf G r).top.tail := by
      rw [← List.head_eq_getElem_zero]
      exact (List.cons_head_tail (List.ne_nil_of_length_pos htopPos)).symm
    have hmap : (p ++ (ruleOf G r).top ++ s).map SimSym.sym =
        p.map SimSym.sym ++ .sym ((ruleOf G r).top[0]'htopPos) ::
          ((ruleOf G r).top.tail ++ s).map SimSym.sym := by
      conv_lhs => rw [hcons]
      simp [List.append_assoc]
    have htw' := htw
    rw [hmap, List.append_assoc] at htw'
    exact htw'
  have hread0 := tapeWord_get_mid htw0
  simp only [List.length_map] at hread0
  have hEnter : (simNTM G).Step (mkCfg G w (some .seek) inPos tape (1 + p.length : ℕ) [])
      (mkCfg G w (some (.matchRule r ⟨0, htopPos⟩)) inPos tape (1 + p.length : ℕ) []) :=
    step_mkCfg_work
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(ruleOf G r).top[0]'htopPos,
        by simpa [Nat.cast_add, Nat.cast_one] using hread0⟩, r, htopPos, hlen, rfl⟩))))
      rfl (by simp)
  obtain ⟨tape₁, hend₁, htw₁, hreach₁⟩ :=
    reaches_matchLoop htopPos hlen hfit htw hend (ruleOf G r).top.length le_rfl
  simp only [lt_irrefl, ↓reduceDIte, List.drop_length, List.append_nil] at hreach₁ htw₁
  by_cases hδ : 0 < (ruleOf G r).bottom.length - (ruleOf G r).top.length
  · simp only [hδ, ↓reduceDIte] at hreach₁
    obtain ⟨tape₂, hend₂, htw₂, hreach₂⟩ :=
      reaches_insertLoop hδ hfit htw₁ hend₁ ((ruleOf G r).bottom.length - (ruleOf G r).top.length)
        le_rfl
    simp only [lt_irrefl, ↓reduceDIte] at hreach₂
    have hsum : (ruleOf G r).top.length + ((ruleOf G r).bottom.length - (ruleOf G r).top.length) =
        (ruleOf G r).bottom.length := by omega
    have hk : w.length - (p ++ (ruleOf G r).top ++ s).length -
        ((ruleOf G r).bottom.length - (ruleOf G r).top.length) =
        w.length - (p ++ (ruleOf G r).bottom ++ s).length := by
      simp only [List.length_append]
      omega
    rw [hsum, List.take_length, hk] at htw₂
    refine ⟨tape₂, hend₂, htw₂,
      1 + (p.length + (ruleOf G r).top.length +
        ((ruleOf G r).bottom.length - (ruleOf G r).top.length)),
      by simp only [List.length_append] at hfit; omega,
      (ReflTransGen.head hEnter hreach₁).trans hreach₂⟩
  · simp only [hδ, ↓reduceDIte] at hreach₁
    have hlenEq : (ruleOf G r).bottom.length = (ruleOf G r).top.length := by omega
    rw [← hlenEq, List.take_length] at htw₁
    have hk : w.length - (p ++ (ruleOf G r).top ++ s).length =
        w.length - (p ++ (ruleOf G r).bottom ++ s).length := by
      simp only [List.length_append, hlenEq]
    rw [hk] at htw₁
    exact ⟨tape₁, hend₁, htw₁, 1 + (p.length + (ruleOf G r).top.length),
      by simp only [List.length_append] at hfit; omega, ReflTransGen.head hEnter hreach₁⟩

private theorem reaches_verify {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} (hne : 1 ≤ w.length)
    (htw : TapeWord tape w.length ((w.map Symbol.terminal).map .sym ++ List.replicate 0 .pad))
    (hend : Endmarked tape w.length) {pos : ℕ} (hpos : pos ≤ w.length + 1) :
    ∃ c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w),
      c'.Halted ∧ c'.output = [.leftEnd] ∧
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some .seek) ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩ tape pos [])
        c' := by
  have hxlen := simFramed_getElem G w
  have hEnter : (simNTM G).Step
      (mkCfg G w (some .seek) ⟨w.length + 2, by omega⟩ tape pos [])
      (mkCfg G w (some .verifyRewind) ⟨w.length + 2, by omega⟩ tape pos []) :=
    step_mkCfg_work (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rfl (by simp)
  have hneL : ∀ j : ℕ, 1 ≤ j → j ≤ w.length + 1 →
      tape (j : ℤ) ≠ some .leftEnd ∧ tape (j : ℤ) ≠ none := fun j hj1 hj2 => by
    by_cases hEnd : j = w.length + 1
    · subst hEnd; rw [Nat.cast_add, Nat.cast_one, hend.2]; simp
    · have hr := tapeWord_get htw (show j - 1 < w.length by omega)
      rw [show (j : ℤ) = 1 + ((j - 1 : ℕ) : ℤ) by omega, hr]; simp
  have hinNeL : ∀ b : ℕ, 2 ≤ b → (hb2 : b ≤ w.length + 2) → ∀ k : ℕ,
      (mkCfg G w (some .verifyRewind) ⟨b, by omega⟩ tape k []).inputSymbol ≠ some .leftEnd :=
    fun b hb1 hb2 k => by
      by_cases hR : b = w.length + 2
      · rw [inputSymbol_simFramed_right (by simpa [mkCfg] using hR)]; simp
      · rw [inputSymbol_simFramed_inner (i := b - 2) (by omega) (by simp [mkCfg]; omega)]; simp
  have hRew : ∀ (fuel a k : ℕ), (a - 1) + k = fuel → 1 ≤ a → (ha2 : a ≤ w.length + 2) →
      k ≤ w.length + 1 →
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some .verifyRewind) ⟨a, by omega⟩ tape k [])
        (mkCfg G w (some .verifyRewind) ⟨1, by omega⟩ tape 0 []) := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | _ fuel ih =>
      intro a k hfuel ha1 ha2 hk
      by_cases ha : a = 1
      · subst ha
        by_cases hk0 : k = 0
        · subst hk0; exact .refl
        · exact ReflTransGen.head
            (step_mkCfg_work (Or.inr (Or.inr (Or.inr ⟨inputSymbol_simFramed_zero rfl,
              (hneL k (by omega) hk).1, (hneL k (by omega) hk).2, rfl⟩))) rfl (by simp; omega))
            (ih (k - 1) (by omega) 1 (k - 1) (by omega) le_rfl (by omega) (by omega))
      · by_cases hk0 : k = 0
        · subst hk0
          exact ReflTransGen.head
            (step_mkCfg (Or.inr (Or.inr (Or.inl ⟨hinNeL a (by omega) ha2 0,
                by simpa using hend.1, rfl⟩)))
              (Fin.ext (MultiTapeTM.val_moveInputPos_neg _)) rfl (by simp) rfl)
            (ih ((a - 1) - 1) (by omega) (a - 1) 0 (by omega) (by omega) (by omega) (Nat.zero_le _))
        · exact ReflTransGen.head
            (step_mkCfg (Or.inr (Or.inl ⟨hinNeL a (by omega) ha2 k,
                (hneL k (by omega) hk).1, (hneL k (by omega) hk).2, rfl⟩))
              (Fin.ext (MultiTapeTM.val_moveInputPos_neg _)) rfl (by simp; omega) rfl)
            (ih (((a - 1) - 1) + (k - 1)) (by omega) (a - 1) (k - 1) rfl
              (by omega) (by omega) (by omega))
  have hStartScan : (simNTM G).Step
      (mkCfg G w (some .verifyRewind) ⟨1, by omega⟩ tape 0 [])
      (mkCfg G w (some .verifyScan) ⟨2, by omega⟩ tape 1 []) :=
    step_mkCfg (Or.inl ⟨inputSymbol_simFramed_zero rfl, by simpa using hend.1, rfl⟩)
      (moveInputPos_fin_succ _) rfl (by simp) rfl
  have hScanLoop : ∀ m : ℕ, (hm : m ≤ w.length) →
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some .verifyScan) ⟨2, by omega⟩ tape 1 [])
        (mkCfg G w (some .verifyScan) ⟨2 + m, by omega⟩ tape (1 + m : ℕ) []) := by
    intro m
    induction m with
    | zero => intro _; exact .refl
    | succ m ih =>
      intro hm
      have hmlt : m < w.length := by omega
      exact (ih (by omega)).tail (step_mkCfg
        (Or.inl ⟨w[m]'hmlt, inputSymbol_simFramed_inner hmlt rfl,
          by simpa [Nat.cast_add, Nat.cast_one, List.getElem_append_left, hmlt] using
            tapeWord_get htw hmlt, rfl⟩)
        (moveInputPos_fin_succ _) rfl (by simp; omega) rfl)
  have hAccept : (simNTM G).Step
      (mkCfg G w (some .verifyScan) ⟨2 + w.length, by omega⟩ tape (1 + w.length : ℕ) [])
      (mkCfg G w none ⟨2 + w.length, by omega⟩ tape (1 + w.length : ℕ) [.leftEnd]) :=
    step_mkCfg
      (Or.inr ⟨inputSymbol_simFramed_right (by simp [mkCfg]; omega),
        by simpa [Nat.cast_add, Nat.cast_one, add_comm] using hend.2, rfl⟩)
      (moveInputPos_zero _) rfl (by simp) rfl
  exact ⟨mkCfg G w none ⟨2 + w.length, by omega⟩ tape (1 + w.length : ℕ) [.leftEnd], rfl, rfl,
    (((ReflTransGen.head hEnter (hRew _ _ _ rfl (by omega) le_rfl hpos)).tail hStartScan).trans
      (hScanLoop w.length le_rfl)).tail hAccept⟩

private theorem simNTM_complete {G : PhraseStructureGrammar T} (hG : G.IsNoncontracting)
    {w : List T} (hw : w ∈ G.language) :
    ∃ p : (simNTM G).ComputationPath (simFramed G w),
      p.last.Halted ∧ p.last.output = [.leftEnd] := by
  cases w with
  | nil =>
    have hrule := hG.mem_language_nil_iff.mp hw
    let p2 : Fin ((simFramed G []).length + 2) := ⟨2, by simp [simFramed]⟩
    let t1 : ℤ → Option (SimSym T G.NT) := Function.update (fun _ => none) 0 (some .leftEnd)
    have h1 := step_initStart G []
    have h2 : (simNTM G).Step (mkCfg G [] (some .initCheckEmpty) p2 t1 0 [])
        (mkCfg G [] none p2 t1 0 [.leftEnd]) :=
      step_mkCfg (Or.inl ⟨inputSymbol_simFramed_right rfl, hrule, rfl⟩)
        (moveInputPos_zero _) rfl (by simp) rfl
    obtain ⟨p, hp⟩ := exists_computationPath_of_reflTransGen
      (ReflTransGen.head h1 (ReflTransGen.single h2))
    exact ⟨p, by rw [hp]; rfl, by rw [hp]; rfl⟩
  | cons a rest =>
    set w := a :: rest
    have hne : 1 ≤ w.length := by simp [w]
    have hnc := hG.derives_noncontracting_of_ne_nil (by simp [w]) hw
    obtain ⟨tape₀, hend₀, htw₀, hinit⟩ := reaches_init_to_seek (G := G) hne
    have hSim : ∀ u, ReflTransGen G.ProducesNoncontracting [.nonterminal G.initial] u →
        u.length ≤ w.length →
        ∃ tape : ℤ → Option (SimSym T G.NT),
          Endmarked tape w.length ∧
          TapeWord tape w.length (u.map .sym ++ List.replicate (w.length - u.length) .pad) ∧
          ∃ pos : ℕ, pos ≤ w.length + 1 ∧
            ReflTransGen (simNTM G).Step ((simNTM G).initCfg (simFramed G w))
              (mkCfg G w (some .seek) ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩
                tape pos []) := by
      intro u hder huLen
      induction hder with
      | refl => exact ⟨tape₀, hend₀, htw₀, w.length, by omega, hinit⟩
      | @tail b c hprev hstep ih =>
        have hbLen : b.length ≤ w.length := hstep.length_le.trans huLen
        obtain ⟨tape, hend, htw, pos, hpos, hreach⟩ := ih hbLen
        obtain ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩ := hstep
        let r : Fin G.rules.card := G.rules.equivFin ⟨d, hd⟩
        have hrEq : ruleOf G r = d := by simp [ruleOf, r]
        have hmove := reaches_seek_move htw hend
          (inPos := ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩)
          hpos (show 1 + p.length ≤ w.length + 1 by simp at hbLen; omega)
        obtain ⟨tape', hend', htw', pos', hpos', happly⟩ :=
          reaches_applyRule (r := r) (hrEq.symm ▸ hlen) (hrEq.symm ▸ huLen)
            (hrEq.symm ▸ htw) hend
        exact ⟨tape', hend', hrEq ▸ htw', pos', hpos', (hreach.trans hmove).trans happly⟩
    obtain ⟨tapeF, hendF, htwF, posF, hposF, hreachF⟩ :=
      hSim (w.map Symbol.terminal) hnc (by simp)
    obtain ⟨c', hhalt, hout, hver⟩ := reaches_verify hne (by simpa using htwF) hendF hposF
    obtain ⟨p, hp⟩ := exists_computationPath_of_reflTransGen (hreachF.trans hver)
    exact ⟨p, hp ▸ hhalt, hp ▸ hout⟩

private theorem exists_linearBoundedAutomaton_type [Finite T] {G : PhraseStructureGrammar T}
    [Finite G.NT] (hG : G.IsNoncontracting) :
    ∃ M : LinearBoundedAutomaton T,
      M.language = G.language ∧ M.spaceCoeff = 1 ∧ M.spaceConst = 2 := by
  let M : LinearBoundedAutomaton T := {
    Symbol := SimSym T G.NT
    finiteSymbol := finite_simSym
    State := SimState T G
    finiteState := finite_simState G
    embed := simEmbed G
    leftEnd := .leftEnd
    rightEnd := .rightEnd
    leftEnd_ne_rightEnd := by intro h; cases h
    leftEnd_notMem_range := by rintro ⟨a, ha⟩; cases ha
    rightEnd_notMem_range := by rintro ⟨a, ha⟩; cases ha
    acceptSymbol := .leftEnd
    ntm := simNTM G
    spaceCoeff := 1
    spaceConst := 2
    runsInLinearSpace := simNTM_runsInSpace G
  }
  refine ⟨M, ?_, rfl, rfl⟩
  ext w
  simp only [LinearBoundedAutomaton.mem_language_iff, LinearBoundedAutomaton.Accepts]
  exact ⟨simNTM_sound, simNTM_complete hG⟩

end GrammarToLBA

section UniverseLift

/-- **Grammar-to-LBA translation** [Mateescu and Salomaa][MateescuSalomaa1997]: every
noncontracting (and in particular every context-sensitive) grammar `G` over a finite terminal
alphabet `T` is recognized by a linear-bounded automaton `M` with matching language and explicit
linear work-tape bound `1 * w.length + 2` (`w.length + 2`, the length of the endmarked input
`¢ w $`). -/
theorem IsNoncontracting.exists_linearBoundedAutomaton {T : Type*} [Finite T]
    {G : PhraseStructureGrammar T} (hG : G.IsNoncontracting) :
    ∃ M : LinearBoundedAutomaton T,
      M.language = G.language ∧ M.spaceCoeff = 1 ∧ M.spaceConst = 2 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  obtain ⟨G₁, hfin, hlang₁, hnc₁⟩ := G.exists_finiteNT_equiv
  have : Finite G₁.NT := hfin
  obtain ⟨M₀, hlang₀, hcoeff, hconst⟩ := exists_linearBoundedAutomaton_type
    ((hnc₁ hG).mapTerminals e.injective)
  refine ⟨M₀.reindex e.toEmbedding, ?_, hcoeff, hconst⟩
  ext w
  rw [LinearBoundedAutomaton.mem_reindex_language_iff, Equiv.coe_toEmbedding, hlang₀,
    G₁.mem_mapTerminals_language_iff e.injective, hlang₁]

end UniverseLift

end Cslib.Language.PhraseStructureGrammar
