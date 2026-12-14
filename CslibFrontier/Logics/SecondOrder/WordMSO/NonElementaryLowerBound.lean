/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
import Cslib.Computability.Automata.DA.ToNA
import Cslib.Computability.Automata.EpsilonNA.ToNA
import Cslib.Computability.Languages.Language
import CslibFrontier.Foundations.Data.List.Extract
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.FinIndex

/-!
# Non-elementary `tower(k)` lower bound for `FO[<]` and star-free expressions

Translating first-order logic over finite words (`FO[<]`) or star-free expressions into
nondeterministic finite automata (`NA.FinAcc`) or deterministic finite automata (`DA.FinAcc`)
cannot be bounded by any elementary function of the formula or expression size
[Stockmeyer–Meyer][StockmeyerMeyer1973], [Reinhardt][Reinhardt2002],
[Frick–Grohe][FrickGrohe2004].

Over a fixed five-letter alphabet `CounterSym` (`0`, `1`, `|`, `a`, `#`), we construct explicit
families of counter-tree encodings `encWord k x` of `x : Fin (Nat.twoTower (k + 1))` together with
an `O(k²)`-size star-free expression `sfCounterExpr k` and an `O(k²)`-size `FO[<]` sentence
`foCounterSentence k` whose languages separate diagonal pairs `encWord k u # encWord k u` from
off-diagonal pairs `encWord k u # encWord k v` (`u ≠ v`).

By the general NFA fooling-set lemma ([Glaister–Shallit][GlaisterShallit1996]), every NFA (and hence
every ε-NFA and DFA) recognizing the resulting language has at least `Nat.twoTower (k + 1)` states.
Since every elementary bound `(2 ^ ·)^[H] (C * (n + 1) ^ d)` is eventually beaten by
`Nat.twoTower (k + 1)` when `n = O(k²)`, no elementary function bounds the NFA or DFA state
complexity of `FO[<]` sentences or star-free expressions.

## Main definitions

* `Cslib.Logic.WordMSO.Formula.size`: AST size of a `WordMSO` formula.
* `Cslib.Language.StarFreeExpression.size`: AST size of a star-free expression.
* `Cslib.Logic.WordMSO.CounterSym`: the fixed five-letter counter alphabet.
* `Cslib.Logic.WordMSO.encWord`, `counterLeft`, `counterRight`: canonical counter words of height
  `k` (`Nat.twoTower (k + 1)` distinct values) and fooling pairs.
* `Cslib.Logic.WordMSO.sfMismatch`, `sfCounterExpr`: explicit `O(k²)`-size star-free expressions.
* `Cslib.Logic.WordMSO.foCounterSentence`: explicit `O(k²)`-size `FO[<]` sentences.
* `Cslib.Logic.WordMSO.IsElementaryBounded`: upper bound by a fixed-height iterated exponential of
  a polynomial.

## Main results

* `Cslib.Automata.NA.FinAcc.card_le_of_foolingSet`, `εNA.FinAcc.card_le_of_foolingSet`,
  `DA.FinAcc.card_le_of_foolingSet`, `dfa_card_le_of_foolingSet`: general NFA/ε-NFA/DFA fooling-set
  state lower bounds ([Glaister–Shallit][GlaisterShallit1996]).
* `Cslib.Logic.WordMSO.sfCounterExpr_size_le`, `mem_sfCounterExpr_iff`,
  `sfCounterExpr_nfa_card_ge`, `sfCounterExpr_dfa_card_ge`: `O(k²)` star-free expression with
  `Nat.twoTower (k + 1)` state lower bound.
* `Cslib.Logic.WordMSO.isFO_foCounterSentence`, `foCounterSentence_size_le`,
  `mem_foCounterSentence_iff`, `foDefinable_foCounter`, `wordFO_foCounter_language`,
  `foCounterSentence_nfa_card_ge`, `foCounterSentence_dfa_card_ge`:
  `O(k²)` `FO[<]` sentence with `Nat.twoTower (k + 1)` state lower bound and Mathlib `wordLanguage`
  bridge.
* `Cslib.Logic.WordMSO.not_isElementaryBounded_foCounter`,
  `not_isElementaryBounded_sfCounter`: non-elementary state-complexity lower bounds for `FO[<]` and
  star-free expressions.

## References

* [L. J. Stockmeyer and A. R. Meyer, *Word Problems Requiring Exponential
  Time*][StockmeyerMeyer1973]
* [K. Reinhardt, *The Complexity of Translating Logic to Finite Automata*][Reinhardt2002]
* [M. Frick and M. Grohe, *The complexity of first-order and monadic second-order logic
  revisited*][FrickGrohe2004]
* [I. Glaister and J. Shallit, *A lower bound technique for the size of nondeterministic finite
  automata*][GlaisterShallit1996]
* [R. McNaughton and S. Papert, *Counter-Free Automata*][McNaughtonPapert1971]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
-/

public section

/-! ### General NFA, ε-NFA, and DFA fooling-set state lower bounds -/

namespace Cslib.Automata

open Acceptor

/-- **Fooling-set lower bound for NFAs** ([Glaister–Shallit][GlaisterShallit1996]): if pairs
`(u i, v i)` satisfy `u i ++ v i ∈ Acceptor.language na` for every `i : ι`, and for every `i ≠ j`
at least one of `u i ++ v j` or `u j ++ v i` is rejected, then every finite-state NFA recognizing
the language has at least `Fintype.card ι` states. -/
theorem NA.FinAcc.card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (na : NA.FinAcc Q Sym) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ language na)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ language na ∨ u j ++ v i ∉ language na) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hmid : ∀ i, ∃ q : Q, (∃ s ∈ na.start, na.MTr s (u i) q) ∧
      (∃ s' ∈ na.accept, na.MTr q (v i) s') := by
    intro i
    obtain ⟨s, hs, s', hs', hm⟩ := hdiag i
    obtain ⟨q, h1, h2⟩ := LTS.MTr.split hm
    exact ⟨q, ⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩
  choose mid hmid_left hmid_right using hmid
  refine Fintype.card_le_of_injective mid fun i j hij => ?_
  by_contra hne
  obtain ⟨s₁, hs₁, hm₁⟩ := hmid_left i
  obtain ⟨t₂, ht₂, hn₂⟩ := hmid_right j
  obtain ⟨s₂, hs₂, hm₂⟩ := hmid_left j
  obtain ⟨t₁, ht₁, hn₁⟩ := hmid_right i
  rcases hoff i j hne with hbad | hbad
  · exact hbad ⟨s₁, hs₁, t₂, ht₂, hm₁.comp _ (hij ▸ hn₂)⟩
  · exact hbad ⟨s₂, hs₂, t₁, ht₁, hm₂.comp _ (hij.symm ▸ hn₁)⟩

/-- **Fooling-set lower bound for ε-NFAs**: transferred to `NA.FinAcc` with the same state
type via `εNA.FinAcc.toNAFinAcc`. -/
theorem εNA.FinAcc.card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (enfa : εNA.FinAcc Q Sym) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ language enfa)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ language enfa ∨ u j ++ v i ∉ language enfa) :
    Fintype.card ι ≤ Fintype.card Q := by
  rw [← εNA.FinAcc.toNAFinAcc_language_eq (a := enfa)] at hdiag hoff
  exact NA.FinAcc.card_le_of_foolingSet enfa.toNAFinAcc u v hdiag hoff

/-- **Fooling-set lower bound for DFAs** (`DA.FinAcc`): transferred to `NA.FinAcc` via
`DA.FinAcc.toNAFinAcc`. -/
theorem DA.FinAcc.card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (dfa : DA.FinAcc Q Sym) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ language dfa)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ language dfa ∨ u j ++ v i ∉ language dfa) :
    Fintype.card ι ≤ Fintype.card Q := by
  rw [← DA.FinAcc.toNAFinAcc_language_eq (a := dfa)] at hdiag hoff
  exact NA.FinAcc.card_le_of_foolingSet dfa.toNAFinAcc u v hdiag hoff

/-- **Fooling-set lower bound for Mathlib `DFA`s.** -/
theorem dfa_card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (dfa : DFA Sym Q) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ dfa.accepts)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ dfa.accepts ∨ u j ++ v i ∉ dfa.accepts) :
    Fintype.card ι ≤ Fintype.card Q :=
  DA.FinAcc.card_le_of_foolingSet ⟨⟨⟨dfa.step⟩, dfa.start⟩, dfa.accept⟩ u v hdiag hoff

end Cslib.Automata

/-! ### Formula and expression sizes -/

namespace Cslib.Language

/-- Structural AST size of a star-free expression. -/
@[expose] def StarFreeExpression.size {α : Type*} : StarFreeExpression α → ℕ
  | .zero => 1
  | .char _ => 1
  | .plus e f => e.size + f.size + 1
  | .compl e => e.size + 1
  | .comp e f => e.size + f.size + 1

end Cslib.Language

namespace Cslib.Logic.WordMSO

universe u

/-- Structural AST size of a `WordMSO` formula. -/
@[expose] def Formula.size {α : Type u} : {m n : ℕ} → Formula α m n → ℕ
  | _, _, .letter _ _ => 1
  | _, _, .lt _ _ => 1
  | _, _, .mem _ _ => 1
  | _, _, .falsum => 1
  | _, _, .imp φ ψ => φ.size + ψ.size + 1
  | _, _, .ex φ => φ.size + 1
  | _, _, .exSet φ => φ.size + 1

/-! ### Fixed alphabet and counter encodings -/

/-- Fixed five-letter alphabet for the Stockmeyer–Meyer / Reinhardt counter languages: binary
digits `0` and `1`, chunk separator `|`, unary level-tag `a`, and outer/middle delimiter `#`. -/
inductive CounterSym : Type
  | bit0 : CounterSym
  | bit1 : CounterSym
  | bar  : CounterSym
  | mark : CounterSym
  | hash : CounterSym
  deriving DecidableEq

instance : Fintype CounterSym where
  elems := {.bit0, .bit1, .bar, .mark, .hash}
  complete x := by cases x <;> decide

/-- Binary digit symbol for a Boolean. -/
@[expose] def bitSym : Bool → CounterSym
  | false => .bit0
  | true  => .bit1

theorem bitSym_inj {b₁ b₂ : Bool} (h : bitSym b₁ = bitSym b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> first | rfl | cases h

theorem bitSym_ne_mark (b : Bool) : bitSym b ≠ .mark := by cases b <;> decide
theorem bitSym_ne_bar (b : Bool) : bitSym b ≠ .bar := by cases b <;> decide
theorem bitSym_ne_hash (b : Bool) : bitSym b ≠ .hash := by cases b <;> decide

/-- Canonical word encoding of `x : Fin (Nat.twoTower (k + 1))` at level `k`. At `k = 0` it is a
single bit; at `k + 1` it lists all `Nat.twoTower (k + 1)` addresses `i` in order, each prefixed
by the level-`(k + 1)` header `[bar] ++ replicate (k + 1) mark ++ [bitSym (x.testBit i)]`. -/
@[expose] def encWord : (k : ℕ) → Fin (Nat.twoTower (k + 1)) → List CounterSym
  | 0, x => [bitSym (x.val.testBit 0)]
  | k + 1, x => (List.finRange (Nat.twoTower (k + 1))).flatMap fun i =>
      [.bar] ++ List.replicate (k + 1) .mark ++ [bitSym (x.val.testBit i.val)] ++ encWord k i

/-- Concatenation of level-`(k + 1)` chunks for a list of addresses `xs`. -/
private def encChunks (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) : List CounterSym :=
  xs.flatMap fun i =>
    [.bar] ++ List.replicate (k + 1) .mark ++ [bitSym (x.val.testBit i.val)] ++ encWord k i

private theorem encWord_succ (k : ℕ) (x : Fin (Nat.twoTower (k + 2))) :
    encWord (k + 1) x = encChunks k x (List.finRange (Nat.twoTower (k + 1))) :=
  rfl

/-- Left fooling word `[#] ++ encWord k u ++ [#]`. -/
@[expose] def counterLeft (k : ℕ) (u : Fin (Nat.twoTower (k + 1))) : List CounterSym :=
  [.hash] ++ encWord k u ++ [.hash]

/-- Right fooling word `encWord k v ++ [#]`. -/
@[expose] def counterRight (k : ℕ) (v : Fin (Nat.twoTower (k + 1))) : List CounterSym :=
  encWord k v ++ [.hash]

/-! ### Structural properties of `encWord` and `encChunks` -/

private theorem split_append_cons {α : Type*} {A B l r : List α} {x : α}
    (h : A ++ B = l ++ x :: r) :
    (∃ t, l.length < A.length ∧ A = l ++ x :: t ∧ r = t ++ B) ∨
      (∃ l', A.length ≤ l.length ∧ l = A ++ l' ∧ B = l' ++ x :: r) := by
  rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, hA, hc⟩
  · exact .inr ⟨c, by simp, rfl, hc⟩
  · rcases c with _ | ⟨y, t⟩
    · simp only [List.append_nil, List.nil_append] at hA hc
      exact .inr ⟨[], by simp [hA], by simp [hA], hc.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .inl ⟨t, by simp [hA], hA, rfl⟩

private theorem hash_notMem_encWord :
    ∀ (k : ℕ) (x : Fin (Nat.twoTower (k + 1))), CounterSym.hash ∉ encWord k x
  | 0, x => by
    simp only [encWord, List.mem_singleton]
    exact (bitSym_ne_hash _).symm
  | k + 1, x => by
    simp only [encWord, List.mem_flatMap, not_exists, not_and]
    intro i _ hmem
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
    rcases hmem with ((h | h) | h) | h
    · cases h
    · exact absurd h.2 (by decide)
    · exact (bitSym_ne_hash _).symm h
    · exact hash_notMem_encWord k i h

private theorem hash_notMem_encChunks (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) : CounterSym.hash ∉ encChunks k x xs := by
  simp only [encChunks, List.mem_flatMap, not_exists, not_and]
  intro i _ hmem
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
  rcases hmem with ((h | h) | h) | h
  · cases h
  · exact absurd h.2 (by decide)
  · exact (bitSym_ne_hash _).symm h
  · exact hash_notMem_encWord k i h

private theorem bar_notMem_marks_bit (r : ℕ) (b : Bool) :
    CounterSym.bar ∉ List.replicate r .mark ++ [bitSym b] := by
  intro h
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at h
  rcases h with ⟨_, h⟩ | h
  · cases h
  · exact bitSym_ne_bar b h.symm

private theorem header_split_bar_eq_nil {r : ℕ} {b : Bool} {l t : List CounterSym}
    (h : [CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b] = l ++ .bar :: t) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons c lc =>
    have h0 : CounterSym.bar :: (List.replicate r .mark ++ [bitSym b]) =
        c :: (lc ++ .bar :: t) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have h1 : List.replicate r .mark ++ [bitSym b] = lc ++ .bar :: t := (List.cons.inj h0).2
    exact absurd (h1 ▸ by simp) (bar_notMem_marks_bit r b)

private theorem getElem?_header_ne_bar {r : ℕ} {b : Bool} {i : ℕ} (hi0 : 0 < i)
    (h : ([CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b])[i]? = some .bar) : False := by
  cases i with
  | zero => omega
  | succ j =>
    rw [List.append_assoc, List.singleton_append, List.getElem?_cons_succ] at h
    exact bar_notMem_marks_bit r b (List.mem_of_getElem? h)

private theorem append_split_of_le_length {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) :
    ∃ s, c = a ++ s ∧ b = s ++ d := by
  rcases List.append_eq_append_iff.1 h with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · exact ⟨s, hs1, hs2⟩
  · have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by
      have hl := congrArg List.length hs1; simp at hl; omega)
    subst hs0
    exact ⟨[], by simpa using hs1.symm, by simpa using hs2.symm⟩

private theorem encChunks_split_bar_aux (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (ihk : ∀ (i : Fin (Nat.twoTower (k + 1))) {l r : List CounterSym},
      l ++ [.bar] ++ r = encWord k i →
      ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r')
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l r : List CounterSym}
    (h : l ++ [.bar] ++ r = encChunks k x xs) :
    ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k + 1 ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r' := by
  induction xs generalizing l with
  | nil => simp [encChunks] at h
  | cons i xs ih =>
    let P : List CounterSym :=
      [.bar] ++ List.replicate (k + 1) .mark ++ [bitSym (x.val.testBit i.val)]
    have hP : P ++ (encWord k i ++ encChunks k x xs) = l ++ .bar :: r := by
      simpa only [P, encChunks, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append] using h.symm
    rcases split_append_cons hP with ⟨t, _, hPt, rfl⟩ | ⟨l', _, rfl, hrest⟩
    · obtain rfl := header_split_bar_eq_nil hPt
      simp only [List.nil_append, P, List.cons_append, List.cons.injEq, true_and] at hPt
      exact ⟨k + 1, x.val.testBit i.val, encWord k i ++ encChunks k x xs, by omega, le_rfl,
        by rw [← hPt, List.append_assoc]⟩
    · rcases split_append_cons hrest with ⟨t, _, henc, rfl⟩ | ⟨l'', _, rfl, htail⟩
      · obtain ⟨r₀, b, r', hr1, hrk, hr⟩ := ihk i (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using henc.symm)
        exact ⟨r₀, b, r' ++ encChunks k x xs, hr1, by omega, by rw [hr, List.append_assoc]⟩
      · exact ih (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          htail.symm)

/-- Every `.bar` in `encWord k x` is followed immediately by `r` marks (`1 ≤ r ≤ k`) and a bit. -/
private theorem encWord_split_bar :
    ∀ (k : ℕ) (x : Fin (Nat.twoTower (k + 1))) {l r : List CounterSym},
      l ++ [.bar] ++ r = encWord k x →
      ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r'
  | 0, x, l, r, h => by
    have hlen := congrArg List.length h
    simp only [encWord, List.length_append, List.length_singleton] at hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    simp only [encWord, List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (bitSym_ne_bar _)
  | k + 1, x, l, r, h =>
    encChunks_split_bar_aux k x (encWord_split_bar k) (List.finRange _) (encWord_succ k x ▸ h)

private theorem encChunks_split_bar (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l r : List CounterSym}
    (h : l ++ [.bar] ++ r = encChunks k x xs) :
    ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k + 1 ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r' :=
  encChunks_split_bar_aux k x (encWord_split_bar k) xs h

/-- Absence of `.hash` and any `[.bar] ++ replicate (h + 1) .mark` factor. -/
private def NoDelim (h : ℕ) (w : List CounterSym) : Prop :=
  CounterSym.hash ∉ w ∧ ¬ ∃ l r, l ++ [.bar] ++ List.replicate (h + 1) .mark ++ r = w

private theorem noDelim_of_split_bar {d h : ℕ} (hd : d ≤ h) {w : List CounterSym}
    (hhash : CounterSym.hash ∉ w)
    (hbar : ∀ l r, l ++ [.bar] ++ r = w →
      ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ d ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r') :
    NoDelim h w := by
  refine ⟨hhash, fun ⟨l, r, heq⟩ => ?_⟩
  have heq' : l ++ [.bar] ++ (List.replicate (h + 1) .mark ++ r) = w := by
    simpa only [List.append_assoc] using heq
  obtain ⟨r₀, b, r', _, hrk, hr⟩ := hbar l _ heq'
  have hrlt : r₀ < h + 1 := by omega
  have hget := congrArg (fun ls : List CounterSym => ls[r₀]?) hr
  rw [List.getElem?_append_left (by simp [hrlt]), List.getElem?_replicate] at hget
  simp only [hrlt, ↓reduceIte] at hget
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
    Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hget
  exact absurd hget.symm (bitSym_ne_mark b)

private theorem noDelim_encWord {d h : ℕ} (hd : d ≤ h) (x : Fin (Nat.twoTower (d + 1))) :
    NoDelim h (encWord d x) :=
  noDelim_of_split_bar hd (hash_notMem_encWord d x) fun _ _ => encWord_split_bar d x

private theorem noDelim_encChunks {d h : ℕ} (hd : d + 1 ≤ h) (x : Fin (Nat.twoTower (d + 2)))
    (xs : List (Fin (Nat.twoTower (d + 1)))) : NoDelim h (encChunks d x xs) :=
  noDelim_of_split_bar hd (hash_notMem_encChunks d x xs) fun _ _ => encChunks_split_bar d x xs

private theorem encChunks_head_bar (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    {xs : List (Fin (Nat.twoTower (k + 1)))} (hxs : xs ≠ []) :
    ∃ r', ([CounterSym.bar] ++ List.replicate (k + 1) .mark) ++ r' = encChunks k x xs := by
  rcases xs with _ | ⟨i, xs⟩
  · exact absurd rfl hxs
  · exact ⟨[bitSym (x.val.testBit i.val)] ++ encWord k i ++ encChunks k x xs, by
      simp only [encChunks, List.flatMap_cons, List.append_assoc]⟩

private theorem encChunks_split (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l r : List CounterSym}
    (h : l ++ [.bar] ++ List.replicate (k + 1) .mark ++ r = encChunks k x xs) :
    ∃ xs₁ i xs₂, xs = xs₁ ++ [i] ++ xs₂ ∧ l = encChunks k x xs₁ ∧
      r = [bitSym (x.val.testBit i.val)] ++ encWord k i ++ encChunks k x xs₂ := by
  induction xs generalizing l with
  | nil => simp [encChunks] at h
  | cons i xs ih =>
    let P : List CounterSym :=
      [.bar] ++ List.replicate (k + 1) .mark ++ [bitSym (x.val.testBit i.val)]
    have hP : P ++ (encWord k i ++ encChunks k x xs) =
        l ++ .bar :: (List.replicate (k + 1) .mark ++ r) := by
      simpa only [P, encChunks, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append] using h.symm
    rcases split_append_cons hP with ⟨t, _, hPt, hrem⟩ | ⟨l', _, hl', hrest⟩
    · obtain rfl := header_split_bar_eq_nil hPt
      simp only [List.nil_append, P, List.cons_append, List.cons.injEq, true_and] at hPt
      refine ⟨[], i, xs, rfl, rfl, ?_⟩
      rw [← hPt, List.append_assoc] at hrem
      exact List.append_cancel_left hrem
    · rcases split_append_cons hrest with ⟨t, _, henc, hrem⟩ | ⟨l'', _, hl'', htail⟩
      · obtain ⟨r₀, b, r', _, hrk, hr⟩ := encWord_split_bar k i (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using henc.symm)
        have hjoin : List.replicate (k + 1) .mark ++ r =
            (List.replicate r₀ .mark ++ [bitSym b] ++ r') ++ encChunks k x xs := by
          rw [hrem, hr]
        have hrlt : r₀ < k + 1 := by omega
        have hget := congrArg (fun ls : List CounterSym => ls[r₀]?) hjoin
        rw [List.getElem?_append_left (by simp [hrlt]), List.getElem?_replicate] at hget
        simp only [hrlt, ↓reduceIte] at hget
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        exact absurd hget.symm (bitSym_ne_mark b)
      · obtain ⟨xs₁, j, xs₂, rfl, hxs₁, hxs₂⟩ := ih (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using htail.symm)
        refine ⟨i :: xs₁, j, xs₂, rfl, ?_, hxs₂⟩
        rw [hl', hl'', hxs₁]
        simp only [P, encChunks, List.flatMap_cons, List.append_assoc]

private theorem noDelim_split_delim_prefix {k : ℕ} {a s t r' : List CounterSym}
    (hw : NoDelim k (a ++ s)) (hs : s ≠ [])
    (ht : t = [] ∨ ∃ t', CounterSym.bar :: t' = t)
    (heq : s ++ t = ([CounterSym.bar] ++ List.replicate (k + 1) .mark) ++ r') : False := by
  rcases List.append_eq_append_iff.1 heq with ⟨d, hd1, hd2⟩ | ⟨d, hd1, _⟩
  · cases d with
    | nil =>
      rw [List.append_nil] at hd1
      exact hw.2 ⟨a, [], by rw [← hd1]; simp only [List.append_assoc, List.append_nil]⟩
    | cons d₀ ds =>
      have hspos : 0 < s.length := List.length_pos_of_ne_nil hs
      have hslt : s.length < k + 2 := by
        have h1 := congrArg List.length hd1
        simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at h1
        omega
      have hget := congrArg (fun ls : List CounterSym => ls[s.length]?) hd1
      rw [List.getElem?_append_right (by simp; omega), List.length_singleton,
        List.getElem?_replicate] at hget
      simp only [show s.length - 1 < k + 1 by omega, ↓reduceIte] at hget
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hget
      subst hget
      rcases ht with rfl | ⟨t', ht'⟩
      · cases hd2
      · rw [← ht'] at hd2; cases hd2
  · exact hw.2 ⟨a, d, by rw [hd1]; simp only [List.append_assoc]⟩

private theorem encChunks_split_exact (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l t r : List CounterSym} {c : Bool}
    (ht : NoDelim k t)
    (hr : r = [] ∨ ∃ r', ([CounterSym.bar] ++ List.replicate (k + 1) .mark) ++ r' = r)
    (h : l ++ ([CounterSym.bar] ++ List.replicate (k + 1) .mark ++ [bitSym c]) ++ t ++ r =
      encChunks k x xs) :
    ∃ xs₁ i xs₂, xs = xs₁ ++ [i] ++ xs₂ ∧ c = x.val.testBit i.val ∧
      l = encChunks k x xs₁ ∧ t = encWord k i ∧ r = encChunks k x xs₂ := by
  have h1 : l ++ [.bar] ++ List.replicate (k + 1) .mark ++ ([bitSym c] ++ t ++ r) =
      encChunks k x xs := by
    simpa only [List.append_assoc] using h
  obtain ⟨xs₁, i, xs₂, rfl, rfl, hrest⟩ := encChunks_split k x xs h1
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
  obtain ⟨hc, htr⟩ := hrest
  obtain rfl : c = x.val.testBit i.val := bitSym_inj hc
  refine ⟨xs₁, i, xs₂, rfl, rfl, rfl, ?_⟩
  rcases Nat.lt_trichotomy t.length (encWord k i).length with hlt | heq | hgt
  · obtain ⟨s, henc, hreq⟩ := append_split_of_le_length htr hlt.le
    have hsne : s ≠ [] := fun h0 => by
      have hl := congrArg List.length henc; simp [h0] at hl; omega
    rcases hr with rfl | ⟨r', hr'⟩
    · exact absurd hreq.symm (List.append_ne_nil_of_left_ne_nil hsne _)
    · exfalso
      refine noDelim_split_delim_prefix (henc ▸ noDelim_encWord le_rfl i) hsne ?_
        (by simpa only [List.append_assoc] using hreq.symm.trans hr'.symm)
      by_cases hxs₂ : xs₂ = []
      · exact .inl (by simp [hxs₂, encChunks])
      · obtain ⟨r'', hr''⟩ := encChunks_head_bar k x hxs₂
        exact .inr ⟨List.replicate (k + 1) .mark ++ r'',
          by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr''⟩
  · exact List.append_inj htr heq
  · obtain ⟨u, hteq, hueq⟩ := append_split_of_le_length htr.symm hgt.le
    have hune : u ≠ [] := fun h0 => by
      have hl := congrArg List.length hteq; simp [h0] at hl; omega
    have hxs₂ : xs₂ ≠ [] := fun h0 => by
      rw [h0, encChunks, List.flatMap_nil] at hueq
      exact absurd hueq.symm (List.append_ne_nil_of_left_ne_nil hune _)
    obtain ⟨r'', hr''⟩ := encChunks_head_bar k x hxs₂
    exfalso
    refine noDelim_split_delim_prefix (hteq ▸ ht) hune ?_
      (by simpa only [List.append_assoc] using hueq.symm.trans hr''.symm)
    exact hr.imp_right fun ⟨r', hr'⟩ =>
      ⟨List.replicate (k + 1) .mark ++ r',
        by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr'⟩

/-! ### Part A: Explicit `O(k²)` star-free expression with `Nat.twoTower (k + 1)` state bound -/

section StarFree

open Cslib.Language
open StarFreeExpression (zero char plus compl comp)

/-- Union of all five letters of `CounterSym`. -/
@[expose] def sfSigma : StarFreeExpression CounterSym :=
  plus (char .bit0) (plus (char .bit1) (plus (char .bar) (plus (char .mark) (char .hash))))

/-- Star-free expression matching every finite word over `CounterSym`. -/
@[expose] def sfTop : StarFreeExpression CounterSym := compl zero

/-- Star-free expression matching only the empty word `[]`. -/
@[expose] def sfOne : StarFreeExpression CounterSym := compl (comp sfTop sfSigma)

/-- Intersection of two star-free expressions via De Morgan duality. -/
@[expose] def sfInter (e f : StarFreeExpression CounterSym) : StarFreeExpression CounterSym :=
  compl (plus (compl e) (compl f))

/-- Star-free expression matching `r` consecutive `.mark` symbols. -/
@[expose] def sfRepMark (r : ℕ) : StarFreeExpression CounterSym :=
  Nat.rec sfOne (fun _ e => comp (char .mark) e) r

/-- Star-free expression matching a level-`r` header `[.bar] ++ replicate r .mark ++ [bitSym b]`.
-/
@[expose] def sfHeader (r : ℕ) (b : Bool) : StarFreeExpression CounterSym :=
  comp (char .bar) (comp (sfRepMark r) (char (bitSym b)))

/-- Star-free expression matching words containing no `.hash` and no level-`≥ (h + 1)`
`.bar`-marker delimiter. -/
@[expose] def sfNoDelim (h : ℕ) : StarFreeExpression CounterSym :=
  compl (comp sfTop (comp (plus (char .hash) (comp (char .bar) (sfRepMark (h + 1)))) sfTop))

/-- Star-free expression asserting that two `encWord (h + 1)`-level chunks disagree on the bit of
some level-`h` subblock. -/
@[expose] def sfBitsDiff (h : ℕ) : StarFreeExpression CounterSym :=
  plus
    (sfInter (comp (char .bit0) sfTop) (comp sfTop (comp (sfHeader (h + 1) true) (sfNoDelim h))))
    (sfInter (comp (char .bit1) sfTop) (comp sfTop (comp (sfHeader (h + 1) false) (sfNoDelim h))))

/-- Star-free subexpression detecting a mismatch between two `encWord h` blocks separated by a
level-`≥ (h + 1)` delimiter. -/
@[expose] def sfMismatch : ℕ → StarFreeExpression CounterSym
  | 0 =>
    plus (comp (char .bit0) (comp sfTop (char .bit1))) (comp (char .bit1) (comp sfTop (char .bit0)))
  | h + 1 =>
    let A := comp (sfNoDelim (h + 1)) (comp (char .bar) (sfRepMark (h + 1)))
    let C := sfInter (plus sfOne (comp (comp (char .bar) (sfRepMark (h + 1))) sfTop))
      (sfNoDelim (h + 1))
    let sameTail := comp (plus (char .bit0) (char .bit1)) (compl (sfMismatch h))
    comp A (comp (sfInter (sfBitsDiff h) sameTail) C)

/-- Base case of `sfMismatch` at level `0`. -/
theorem sfMismatch_zero :
    sfMismatch 0 =
      plus (comp (char .bit0) (comp sfTop (char .bit1)))
        (comp (char .bit1) (comp sfTop (char .bit0))) := rfl

/-- Recursive step of `sfMismatch` at level `h + 1`. -/
theorem sfMismatch_succ (h : ℕ) :
    sfMismatch (h + 1) =
      let A := comp (sfNoDelim (h + 1)) (comp (char .bar) (sfRepMark (h + 1)))
      let C := sfInter (plus sfOne (comp (comp (char .bar) (sfRepMark (h + 1))) sfTop))
        (sfNoDelim (h + 1))
      let sameTail := comp (plus (char .bit0) (char .bit1)) (compl (sfMismatch h))
      comp A (comp (sfInter (sfBitsDiff h) sameTail) C) := rfl

private theorem sfRepMark_zero : sfRepMark 0 = sfOne := rfl

private theorem sfRepMark_succ (r : ℕ) :
    sfRepMark (r + 1) = comp (char .mark) (sfRepMark r) := rfl

/-- **Explicit `O(k²)` star-free expression** recognizing equal level-`k` counter words
`[#] ++ encWord k u ++ [#] ++ encWord k u ++ [#]` (and rejecting off-diagonals `u ≠ v`). -/
@[expose] def sfCounterExpr (k : ℕ) : StarFreeExpression CounterSym :=
  comp (char .hash) (comp (compl (sfMismatch k)) (char .hash))

private theorem mem_sfTop (w : List CounterSym) : w ∈ sfTop.matches' := by
  change w ∉ (0 : _root_.Language CounterSym)
  exact _root_.Language.notMem_zero w

private theorem mem_sfSigma (w : List CounterSym) :
    w ∈ sfSigma.matches' ↔ w.length = 1 := by
  simp only [sfSigma, StarFreeExpression.matches'_plus, StarFreeExpression.matches'_char,
    _root_.Language.mem_add]
  constructor
  · rintro (h | h | h | h | h) <;>
      · obtain rfl := (_root_.Language.mem_singleton _ _).1 h; rfl
  · intro hw
    rcases w with _ | ⟨c, _ | _⟩ <;> simp at hw
    cases c <;> simp [Or.inl, Or.inr]

private theorem mem_sfOne (w : List CounterSym) : w ∈ sfOne.matches' ↔ w = [] := by
  change ¬ w ∈ sfTop.matches' * sfSigma.matches' ↔ w = []
  rw [_root_.Language.mem_mul]
  constructor
  · intro h
    rcases w.eq_nil_or_concat with rfl | ⟨u, c, hw⟩
    · rfl
    · exact absurd ⟨u, mem_sfTop u, [c], (mem_sfSigma [c]).2 rfl,
        hw ▸ List.concat_eq_append.symm⟩ h
  · rintro rfl ⟨x, _, y, hy, hxy⟩
    rw [mem_sfSigma] at hy
    simp [(List.append_eq_nil_iff.1 hxy).2] at hy

private theorem mem_sfInter {e f : StarFreeExpression CounterSym} {w : List CounterSym} :
    w ∈ (sfInter e f).matches' ↔ w ∈ e.matches' ∧ w ∈ f.matches' := by
  change ¬ (w ∉ e.matches' ∨ w ∉ f.matches') ↔ w ∈ e.matches' ∧ w ∈ f.matches'
  tauto

private theorem mem_sfRepMark : ∀ (r : ℕ) (w : List CounterSym),
    w ∈ (sfRepMark r).matches' ↔ w = List.replicate r .mark
  | 0, w => by simpa [sfRepMark_zero] using mem_sfOne w
  | r + 1, w => by
    change w ∈ ({[CounterSym.mark]} : _root_.Language CounterSym) * (sfRepMark r).matches' ↔ _
    rw [_root_.Language.mem_mul]
    constructor
    · rintro ⟨_, h₁, _, h₂, rfl⟩
      obtain rfl : _ = [CounterSym.mark] := (_root_.Language.mem_singleton _ _).1 h₁
      rw [(mem_sfRepMark r _).1 h₂, List.singleton_append, List.replicate_succ]
    · rintro rfl
      exact ⟨[.mark], rfl, List.replicate r .mark, (mem_sfRepMark r _).2 rfl,
        by rw [List.singleton_append, List.replicate_succ]⟩

private theorem mem_sfHeader (r : ℕ) (b : Bool) (w : List CounterSym) :
    w ∈ (sfHeader r b).matches' ↔ w = [.bar] ++ List.replicate r .mark ++ [bitSym b] := by
  change w ∈ ({[CounterSym.bar]} : _root_.Language CounterSym) *
    ((sfRepMark r).matches' * {[bitSym b]}) ↔ _
  rw [_root_.Language.mem_mul]
  constructor
  · rintro ⟨_, h1, _, ⟨m, hm, _, hb, rfl⟩, rfl⟩
    obtain rfl : _ = [CounterSym.bar] := (_root_.Language.mem_singleton _ _).1 h1
    obtain rfl : _ = [bitSym b] := (_root_.Language.mem_singleton _ _).1 hb
    rw [(mem_sfRepMark r m).1 hm, List.append_assoc]
  · rintro rfl
    refine ⟨[.bar], rfl, List.replicate r .mark ++ [bitSym b],
      ⟨List.replicate r .mark, (mem_sfRepMark r _).2 rfl, [bitSym b], rfl, rfl⟩,
      by simp only [List.append_assoc]⟩

private theorem mem_sfNoDelim (h : ℕ) (w : List CounterSym) :
    w ∈ (sfNoDelim h).matches' ↔ NoDelim h w := by
  change ¬ w ∈ sfTop.matches' *
    (({[CounterSym.hash]} + {[CounterSym.bar]} * (sfRepMark (h + 1)).matches') *
      sfTop.matches') ↔ NoDelim h w
  rw [_root_.Language.mem_mul]
  constructor
  · intro hw
    refine ⟨fun hmem => ?_, fun ⟨l, r, heq⟩ => ?_⟩
    · obtain ⟨l, r, rfl⟩ := List.mem_iff_append.1 hmem
      exact hw ⟨l, mem_sfTop l, [.hash] ++ r,
        ⟨[.hash], .inl rfl, r, mem_sfTop r, rfl⟩,
          by simp only [List.singleton_append]⟩
    · exact hw ⟨l, mem_sfTop l, [.bar] ++ List.replicate (h + 1) .mark ++ r,
        ⟨[.bar] ++ List.replicate (h + 1) .mark,
          .inr ⟨[.bar], rfl, List.replicate (h + 1) .mark, (mem_sfRepMark (h + 1) _).2 rfl, rfl⟩,
          r, mem_sfTop r, by simp only [List.append_assoc]⟩,
        by simpa only [List.append_assoc] using heq⟩
  · rintro ⟨hh, hbar⟩ ⟨l, _, _, ⟨m, hm, r, _, rfl⟩, rfl⟩
    rcases hm with hm | ⟨_, h1, rep, hrep, rfl⟩
    · obtain rfl : _ = [CounterSym.hash] := (_root_.Language.mem_singleton _ _).1 hm
      exact hh (by simp)
    · obtain rfl : _ = [CounterSym.bar] := (_root_.Language.mem_singleton _ _).1 h1
      rw [(mem_sfRepMark (h + 1) rep).1 hrep] at hbar
      exact hbar ⟨l, r, by simp only [List.append_assoc]⟩

private theorem mem_sfBitsDiff (h : ℕ) (w : List CounterSym) :
    w ∈ (sfBitsDiff h).matches' ↔
      ∃ (c₁ c₂ : Bool) (u p t : List CounterSym), c₁ ≠ c₂ ∧ w = [bitSym c₁] ++ u ∧
        w = p ++ ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₂]) ++ t ∧
          NoDelim h t := by
  simp only [sfBitsDiff, StarFreeExpression.matches'_plus, _root_.Language.mem_add, mem_sfInter,
    StarFreeExpression.matches'_comp, _root_.Language.mem_mul]
  constructor
  · rintro (⟨⟨_, h0, u, _, rfl⟩, ⟨p, _, _, ⟨_, hc, t, ht, rfl⟩, heq⟩⟩ |
        ⟨⟨_, h1, u, _, rfl⟩, ⟨p, _, _, ⟨_, hc, t, ht, rfl⟩, heq⟩⟩)
    · obtain rfl : _ = [CounterSym.bit0] := (_root_.Language.mem_singleton _ _).1 h0
      rw [mem_sfHeader] at hc
      rw [mem_sfNoDelim] at ht
      exact ⟨false, true, u, p, t, by decide, rfl,
        by rw [hc] at heq; simpa only [List.append_assoc] using heq.symm, ht⟩
    · obtain rfl : _ = [CounterSym.bit1] := (_root_.Language.mem_singleton _ _).1 h1
      rw [mem_sfHeader] at hc
      rw [mem_sfNoDelim] at ht
      exact ⟨true, false, u, p, t, by decide, rfl,
        by rw [hc] at heq; simpa only [List.append_assoc] using heq.symm, ht⟩
  · rintro ⟨c₁, c₂, u, p, t, hne, rfl, heq, ht⟩
    cases c₁ <;> cases c₂
    · exact absurd rfl hne
    · refine .inl ⟨⟨[.bit0], rfl, u, mem_sfTop u, rfl⟩, ⟨p, mem_sfTop p, _,
        ⟨_, (mem_sfHeader (h + 1) true _).2 rfl, t, (mem_sfNoDelim h t).2 ht, rfl⟩, ?_⟩⟩
      simpa only [List.append_assoc] using heq.symm
    · refine .inr ⟨⟨[.bit1], rfl, u, mem_sfTop u, rfl⟩, ⟨p, mem_sfTop p, _,
        ⟨_, (mem_sfHeader (h + 1) false _).2 rfl, t, (mem_sfNoDelim h t).2 ht, rfl⟩, ?_⟩⟩
      simpa only [List.append_assoc] using heq.symm
    · exact absurd rfl hne

private theorem exists_testBit_ne_of_ne {n : ℕ} {u v : Fin (2 ^ n)} (h : u ≠ v) :
    ∃ i : Fin n, u.val.testBit i.val ≠ v.val.testBit i.val := by
  by_contra hall
  push Not at hall
  apply h
  ext
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < n
  · exact hall ⟨k, hk⟩
  · have h1 := Nat.testBit_lt_two_pow (u.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos
      (not_lt.1 hk)))
    have h2 := Nat.testBit_lt_two_pow (v.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos
      (not_lt.1 hk)))
    exact h1.trans h2.symm

private theorem sfRepMark_size (r : ℕ) : (sfRepMark r).size = 13 + 2 * r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [sfRepMark_succ, StarFreeExpression.size, StarFreeExpression.size, ih]; omega

private theorem sfHeader_size (r : ℕ) (b : Bool) : (sfHeader r b).size = 17 + 2 * r := by
  rw [sfHeader, StarFreeExpression.size, StarFreeExpression.size, StarFreeExpression.size,
    StarFreeExpression.size, sfRepMark_size]
  omega

private theorem sfNoDelim_size (h : ℕ) : (sfNoDelim h).size = 26 + 2 * h := by
  simp only [sfNoDelim, sfTop, StarFreeExpression.size, sfRepMark_size]
  omega

private theorem sfBitsDiff_size (h : ℕ) : (sfBitsDiff h).size = 115 + 8 * h := by
  simp only [sfBitsDiff, sfInter, sfTop, StarFreeExpression.size, sfHeader_size, sfNoDelim_size]
  omega

/-- The star-free mismatch expression `sfMismatch k` has quadratic AST size `O(k²)`. -/
theorem sfMismatch_size_le (k : ℕ) : (sfMismatch k).size ≤ 250 * (k + 1) ^ 2 := by
  induction k with
  | zero => rw [sfMismatch]; decide
  | succ h ih =>
    have hstep : (sfMismatch (h + 1)).size ≤ (sfMismatch h).size + 250 + 16 * h := by
      rw [sfMismatch]
      dsimp only
      simp only [sfInter, sfOne, sfSigma, sfTop, StarFreeExpression.size,
        sfNoDelim_size, sfRepMark_size, sfBitsDiff_size]
      omega
    calc (sfMismatch (h + 1)).size
        ≤ 250 * (h + 1) ^ 2 + 250 + 16 * h := by omega
      _ ≤ 250 * (h + 2) ^ 2 := by nlinarith

/-- The star-free expression `sfCounterExpr k` has quadratic AST size `O(k²)`. -/
theorem sfCounterExpr_size_le (k : ℕ) : (sfCounterExpr k).size ≤ 255 * (k + 1) ^ 2 := by
  have h := sfMismatch_size_le k
  simp only [sfCounterExpr, StarFreeExpression.size]
  have hsq : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
  omega

private def HasLeftSep (h : ℕ) (w : List CounterSym) : Prop :=
  ([.hash] <+: w) ∨ (∃ r, h + 1 ≤ r ∧ ([CounterSym.bar] ++ List.replicate r .mark) <+: w)

private def HasRightSep (h : ℕ) (w : List CounterSym) : Prop :=
  ([.hash] <:+ w) ∨
    (∃ r b, h + 1 ≤ r ∧ ([CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b]) <:+ w)

private theorem hasLeftSep_mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {w : List CounterSym}
    (hw : HasLeftSep h₂ w) : HasLeftSep h₁ w :=
  hw.elim Or.inl fun ⟨r, hr, hp⟩ => .inr ⟨r, by omega, hp⟩

private theorem hasLeftSep_append_of_empty {h : ℕ} {a b : List CounterSym}
    (ha : a = [] → HasLeftSep h b) (hne : a ≠ [] → HasLeftSep h a) : HasLeftSep h (a ++ b) := by
  by_cases h0 : a = []
  · simpa [h0] using ha h0
  · rcases hne h0 with ⟨p, hp⟩ | ⟨r, hr, p, hp⟩
    · exact .inl ⟨p ++ b, by rw [← List.append_assoc, hp]⟩
    · exact .inr ⟨r, hr, p ++ b, by rw [← List.append_assoc, hp]⟩

private theorem not_split_prefix_cross_left {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {A₀ mid rest : List CounterSym} {c : Bool}
    (hA : NoDelim (h + 1) A₀) (hmid : HasLeftSep (h + 1) mid)
    (heq : A₀ ++ ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c]) ++ rest =
      encWord (h + 1) u ++ mid ++ encWord (h + 1) v) :
    (A₀ ++ [CounterSym.bar] ++ List.replicate (h + 1) CounterSym.mark ++ [bitSym c]).length ≤
      (encWord (h + 1) u).length := by
  by_contra hgt
  have hgt' : (encWord (h + 1) u).length <
      (A₀ ++ [CounterSym.bar] ++ List.replicate (h + 1) CounterSym.mark ++ [bitSym c]).length :=
    Nat.lt_of_not_le hgt
  set P := [CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c]
  have hheq : (A₀ ++ P) ++ rest = encWord (h + 1) u ++ (mid ++ encWord (h + 1) v) := by
    simpa only [P, List.append_assoc] using heq
  rcases hmid with ⟨p, hp⟩ | ⟨r, hr, p, hp⟩
  · have hidx : (encWord (h + 1) u).length < (A₀ ++ P).length := by
      simpa only [P, List.append_assoc, List.length_append] using hgt'
    have hget := congrArg (fun ls : List CounterSym => ls[(encWord (h + 1) u).length]?) hheq
    rw [List.getElem?_append_left hidx, List.getElem?_append_right le_rfl, Nat.sub_self,
      ← hp, List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at hget
    have hmem : CounterSym.hash ∈ A₀ ++ P := List.mem_of_getElem? hget
    simp only [List.mem_append, P, List.mem_singleton, List.mem_replicate] at hmem
    rcases hmem with h1 | ((h1 | h1) | h1)
    · exact hA.1 h1
    · cases h1
    · exact absurd h1.2 (by decide)
    · exact absurd h1.symm (bitSym_ne_hash c)
  · by_cases hA_gt : (encWord (h + 1) u).length + h + 3 ≤ A₀.length
    · have hrep : List.replicate r CounterSym.mark =
          List.replicate (h + 2) CounterSym.mark ++
            List.replicate (r - (h + 2)) CounterSym.mark := by
        rw [← List.replicate_add]; congr 1; omega
      have hlen_pre : (encWord (h + 1) u ++ [CounterSym.bar] ++
          List.replicate (h + 2) CounterSym.mark).length ≤ A₀.length := by
        simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
      have htake := congrArg (List.take A₀.length) hheq
      rw [List.append_assoc A₀ P rest, List.take_left' rfl] at htake
      have h1 : encWord (h + 1) u ++ (mid ++ encWord (h + 1) v) =
          (encWord (h + 1) u ++ [CounterSym.bar] ++ List.replicate (h + 2) .mark) ++
          (List.replicate (r - (h + 2)) .mark ++ p ++ encWord (h + 1) v) := by
        rw [← hp, hrep]; simp only [List.append_assoc]
      rw [h1, List.take_append, List.take_of_length_le hlen_pre] at htake
      exact hA.2 ⟨encWord (h + 1) u, _, by simpa only [List.append_assoc] using htake.symm⟩
    · rcases le_or_gt (encWord (h + 1) u).length A₀.length with hle | hlt
      · rcases eq_or_ne (A₀.length - (encWord (h + 1) u).length) 0 with h0 | hpos
        · have hP_pos := congrArg (fun ls : List CounterSym =>
            ls[(encWord (h + 1) u).length + h + 2]?) hheq
          have h1 : (A₀ ++ P ++ rest)[(encWord (h + 1) u).length + h + 2]? = some (bitSym c) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              show (encWord (h + 1) u).length + h + 2 - A₀.length = h + 2 by omega,
              List.getElem?_append_left (by simp [P]), List.getElem?_append_right (by simp),
              List.length_append, List.length_singleton, List.length_replicate,
              show h + 2 - (1 + (h + 1)) = 0 by omega, List.getElem?_cons_zero]
          have h2 : (encWord (h + 1) u ++ (mid ++ encWord (h + 1) v))[
              (encWord (h + 1) u).length + h + 2]? = some .mark := by
            rw [List.getElem?_append_right (by omega),
              show (encWord (h + 1) u).length + h + 2 - (encWord (h + 1) u).length = h + 2 by omega,
              ← hp, List.append_assoc, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp), List.length_singleton, List.getElem?_replicate]
            simp only [show h + 2 - 1 < r by omega, ↓reduceIte]
          rw [h1, h2, Option.some.injEq] at hP_pos
          exact absurd hP_pos (bitSym_ne_mark c)
        · have hget2 := congrArg (fun ls : List CounterSym => ls[A₀.length]?) hheq
          have hbar_lhs : (A₀ ++ P ++ rest)[A₀.length]? = some .bar := by
            rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; simp [P]
          have hmark_rhs : (encWord (h + 1) u ++ (mid ++ encWord (h + 1) v))[A₀.length]? =
              some .mark := by
            rw [List.getElem?_append_right hle, ← hp, List.append_assoc,
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega), List.length_singleton,
              List.getElem?_replicate]
            simp only [show A₀.length - (encWord (h + 1) u).length - 1 < r by omega, ↓reduceIte]
          rw [hbar_lhs, hmark_rhs, Option.some.injEq] at hget2
          cases hget2
      · have hget := congrArg (fun ls : List CounterSym => ls[(encWord (h + 1) u).length]?) hheq
        rw [List.append_assoc, List.getElem?_append_right hlt.le,
          List.getElem?_append_left (by simp [P] at hgt' ⊢; omega),
          List.getElem?_append_right le_rfl, Nat.sub_self, ← hp, List.append_assoc,
          List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at hget
        exact getElem?_header_ne_bar (by omega) hget

private theorem not_split_suffix_cross_right {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {pref tail C mid : List CounterSym} {c : Bool}
    (ht : NoDelim h tail) (hC : NoDelim (h + 1) C)
    (hC_start : C = [] ∨ ∃ C', ([CounterSym.bar] ++ List.replicate (h + 1) .mark) ++ C' = C)
    (hmid : HasRightSep (h + 1) mid)
    (heq : pref ++ ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c]) ++ tail ++ C =
      encWord (h + 1) u ++ mid ++ encWord (h + 1) v) :
    (encWord (h + 1) u ++ mid).length ≤ pref.length := by
  by_contra hlt
  have hlt' : pref.length < (encWord (h + 1) u ++ mid).length := Nat.lt_of_not_le hlt
  set P := [.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c]
  have hheq : pref ++ (P ++ tail ++ C) = (encWord (h + 1) u ++ mid) ++ encWord (h + 1) v := by
    simpa only [P, List.append_assoc] using heq
  rcases hmid with ⟨p, hp⟩ | ⟨r, b, hr, p, hp⟩
  · have hm : 0 < mid.length := by rw [← hp]; simp
    have hget := congrArg (fun ls : List CounterSym =>
      ls[(encWord (h + 1) u ++ mid).length - 1]?) hheq
    have hleft : ((encWord (h + 1) u ++ mid) ++ encWord (h + 1) v)[
        (encWord (h + 1) u ++ mid).length - 1]? = some .hash := by
      rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_right (by simp only [List.length_append]; omega),
        show (encWord (h + 1) u ++ mid).length - 1 - (encWord (h + 1) u).length =
          mid.length - 1 by simp only [List.length_append]; omega,
        ← hp, List.getElem?_append_right (by simp),
        show (p ++ [CounterSym.hash]).length - 1 - p.length = 0 by simp,
        List.getElem?_cons_zero]
    rw [hleft, List.getElem?_append_right (by omega)] at hget
    have hmem : CounterSym.hash ∈ P ++ tail ++ C := List.mem_of_getElem? hget
    simp only [List.mem_append, P, List.mem_singleton, List.mem_replicate] at hmem
    rcases hmem with (((h1 | h1) | h1) | h1) | h1
    · cases h1
    · exact absurd h1.2 (by decide)
    · exact absurd h1.symm (bitSym_ne_hash c)
    · exact ht.1 h1
    · exact hC.1 h1
  · set M := encWord (h + 1) u ++ p
    have hrep : List.replicate r CounterSym.mark =
        List.replicate (h + 2) CounterSym.mark ++
          List.replicate (r - (h + 2)) CounterSym.mark := by
      rw [← List.replicate_add]; congr 1; omega
    have hsplit : M ++
        ([CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b] ++ encWord (h + 1) v) =
        pref ++ (P ++ tail ++ C) := by
      have h1 := hheq.symm
      rw [← hp] at h1
      simpa only [M, List.append_assoc] using h1
    rcases le_or_gt pref.length M.length with hle | hgt
    · obtain ⟨d, _, hd_eq⟩ := append_split_of_le_length hsplit.symm hle
      have hd_eq' : P ++ (tail ++ C) =
          d ++ .bar :: (List.replicate r .mark ++ [bitSym b] ++ encWord (h + 1) v) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd_eq
      rcases split_append_cons hd_eq' with ⟨t, _, hPt, _⟩ | ⟨d', _, _, htc⟩
      · obtain rfl := header_split_bar_eq_nil hPt
        have hmain := congrArg (fun ls : List CounterSym => ls[h + 2]?)
          (by simpa only [List.nil_append] using hd_eq)
        have hP_idx : (P ++ tail ++ C)[h + 2]? = some (bitSym c) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [P]),
            List.getElem?_append_right (by simp), List.length_append, List.length_singleton,
            List.length_replicate, show h + 2 - (1 + (h + 1)) = 0 by omega,
            List.getElem?_cons_zero]
        have hR_idx : ([CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b] ++
            encWord (h + 1) v)[h + 2]? = some .mark := by
          rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
            List.getElem?_append_left (by simp; omega), List.length_singleton,
            List.getElem?_replicate]
          simp only [show h + 2 - 1 < r by omega, ↓reduceIte]
        rw [hP_idx, hR_idx, Option.some.injEq] at hmain
        exact absurd hmain (bitSym_ne_mark c)
      · have htc' : tail ++ C = d' ++ .bar ::
            (List.replicate (h + 2) .mark ++ List.replicate (r - (h + 2)) .mark ++
              [bitSym b] ++ encWord (h + 1) v) := by
          rw [← hrep]; simpa only [List.append_assoc] using htc
        rcases split_append_cons htc' with ⟨t', _, htail, hCeq⟩ | ⟨d'', _, _, hCeq⟩
        · have hrep2 : List.replicate (h + 2) CounterSym.mark =
              List.replicate (h + 1) CounterSym.mark ++ [CounterSym.mark] := List.replicate_succ'
          refine noDelim_split_delim_prefix (a := d') (s := .bar :: t')
            (r' := [CounterSym.mark] ++ List.replicate (r - (h + 2)) .mark ++ [bitSym b] ++
              encWord (h + 1) v)
            (by simpa [htail] using ht) (List.cons_ne_nil _ _)
            (hC_start.imp_right fun ⟨C', hC'⟩ =>
              ⟨List.replicate (h + 1) .mark ++ C',
                by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hC'⟩) ?_
          rw [hrep2] at hCeq
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using
            congrArg (CounterSym.bar :: ·) hCeq.symm
        · exact hC.2 ⟨d'', List.replicate (r - (h + 2)) .mark ++ [bitSym b] ++
            encWord (h + 1) v, by simpa only [List.append_assoc, List.cons_append,
              List.nil_append] using hCeq.symm⟩
    · have hsub : pref.length - M.length < r + 2 := by
        have hm := congrArg List.length hp
        simp only [List.length_append, List.length_singleton, List.length_replicate] at hm
        simp only [M, List.length_append] at hlt' hgt ⊢; omega
      have hget := congrArg (fun ls : List CounterSym => ls[pref.length]?) hsplit
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_append_right hgt.le,
        List.getElem?_append_left (by simp; omega)] at hget
      simp only [P, List.append_assoc, List.cons_append, List.getElem?_cons_zero] at hget
      exact getElem?_header_ne_bar (by omega) hget

private theorem hasLeftSep_childMid {h : ℕ} {u : Fin (Nat.twoTower (h + 2))}
    {xs₂ : List (Fin (Nat.twoTower (h + 1)))} {mid rest : List CounterSym}
    (hl : HasLeftSep (h + 1) mid) :
    HasLeftSep h (encChunks h u xs₂ ++ mid ++ rest) := by
  have hmid_ne : mid ≠ [] := by
    rcases hl with ⟨p, hp⟩ | ⟨r, _, p, hp⟩ <;> intro h0 <;> simp [h0] at hp
  have hrest : HasLeftSep h (mid ++ rest) :=
    hasLeftSep_append_of_empty (fun h0 => absurd h0 hmid_ne)
      (fun _ => hasLeftSep_mono (by omega : h ≤ h + 1) hl)
  simpa only [List.append_assoc] using hasLeftSep_append_of_empty (fun _ => hrest) fun hne => by
    have hxs₂ : xs₂ ≠ [] := fun h0 => by simp [h0, encChunks] at hne
    obtain ⟨r', hr'⟩ := encChunks_head_bar h u hxs₂
    exact .inr ⟨h + 1, le_rfl, r', hr'⟩

private theorem mem_sfMismatch_succ (h : ℕ) (w : List CounterSym) :
    w ∈ (sfMismatch (h + 1)).matches' ↔
      ∃ (A₀ B_inner pB tailB C : List CounterSym) (c₁ c₂ : Bool),
        NoDelim (h + 1) A₀ ∧ NoDelim (h + 1) C ∧ NoDelim h tailB ∧ c₁ ≠ c₂ ∧
        B_inner ∉ (sfMismatch h).matches' ∧
        (C = [] ∨ ∃ C', ([CounterSym.bar] ++ List.replicate (h + 1) .mark) ++ C' = C) ∧
        w = A₀ ++ ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₁]) ++
          B_inner ++ C ∧
        [bitSym c₁] ++ B_inner =
          pB ++ ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₂]) ++ tailB := by
  rw [sfMismatch]
  dsimp only
  constructor
  · intro hm
    obtain ⟨A, hA, z, hz, rfl⟩ := _root_.Language.mem_mul.1 hm
    obtain ⟨A₀, hA₀, _, hbarrep, rfl⟩ := _root_.Language.mem_mul.1 hA
    obtain ⟨_, hbarA, repA, hrepA, rfl⟩ := _root_.Language.mem_mul.1 hbarrep
    obtain ⟨B, hB, C, hC, rfl⟩ := _root_.Language.mem_mul.1 hz
    obtain ⟨hBbits, hBsame⟩ := mem_sfInter.1 hB
    obtain ⟨hCstart, hCno⟩ := mem_sfInter.1 hC
    rw [mem_sfNoDelim] at hA₀ hCno
    obtain rfl : _ = [CounterSym.bar] := (_root_.Language.mem_singleton _ _).1 hbarA
    rw [mem_sfRepMark] at hrepA; subst hrepA
    obtain ⟨c₁, c₂, B_tail, pB, tailB, hcne, hB1, hB2, htailB⟩ := (mem_sfBitsDiff h B).1 hBbits
    obtain ⟨b₁, hb₁, B_inner, hBinner, hBeq⟩ := _root_.Language.mem_mul.1 hBsame
    have hb₁_len : b₁.length = 1 := by
      rcases (_root_.Language.mem_add _ _ _).1 hb₁ with hb₁ | hb₁ <;>
        · obtain rfl := (_root_.Language.mem_singleton _ _).1 hb₁; rfl
    have hBeq' : b₁ ++ B_inner = bitSym c₁ :: B_tail := hBeq.trans hB1
    rcases b₁ with _ | ⟨x, _ | _⟩ <;> simp at hb₁_len
    simp only [List.singleton_append, List.cons.injEq] at hBeq'
    obtain ⟨_, rfl⟩ := hBeq'
    have hCstart' :
        C = [] ∨ ∃ C', ([CounterSym.bar] ++ List.replicate (h + 1) .mark) ++ C' = C := by
      rcases (_root_.Language.mem_add _ _ _).1 hCstart with hC1 | hC2
      · exact .inl ((mem_sfOne C).1 hC1)
      · obtain ⟨_, hbarrepC, C', _, rfl⟩ := _root_.Language.mem_mul.1 hC2
        obtain ⟨_, hbarC, repC, hrepC, rfl⟩ := _root_.Language.mem_mul.1 hbarrepC
        obtain rfl : _ = [CounterSym.bar] := (_root_.Language.mem_singleton _ _).1 hbarC
        rw [mem_sfRepMark] at hrepC; subst hrepC
        exact .inr ⟨C', by simp only [List.append_assoc]⟩
    exact ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart',
      by rw [hB1]; simp only [List.append_assoc], hB1 ▸ hB2⟩
  · rintro ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart, rfl, hB2⟩
    have hA : (A₀ ++ [.bar] ++ List.replicate (h + 1) .mark) ∈
        ((sfNoDelim (h + 1)).comp
          ((StarFreeExpression.char .bar).comp (sfRepMark (h + 1)))).matches' :=
      _root_.Language.mem_mul.2 ⟨A₀, (mem_sfNoDelim (h + 1) A₀).2 hA₀,
        [.bar] ++ List.replicate (h + 1) .mark,
        _root_.Language.mem_mul.2 ⟨[.bar], rfl, List.replicate (h + 1) .mark,
          (mem_sfRepMark (h + 1) _).2 rfl, rfl⟩,
        by simp only [List.append_assoc]⟩
    have hB : ([bitSym c₁] ++ B_inner) ∈
        (sfInter (sfBitsDiff h)
          ((StarFreeExpression.plus (.char .bit0) (.char .bit1)).comp
            (.compl (sfMismatch h)))).matches' := by
      refine mem_sfInter.2 ⟨(mem_sfBitsDiff h _).2
        ⟨c₁, c₂, B_inner, pB, tailB, hcne, rfl, hB2, htailB⟩,
        _root_.Language.mem_mul.2 ⟨[bitSym c₁], ?_, B_inner, hBinner, rfl⟩⟩
      cases c₁
      · exact (_root_.Language.mem_add _ _ _).2 (.inl rfl)
      · exact (_root_.Language.mem_add _ _ _).2 (.inr rfl)
    have hC : C ∈ (sfInter (.plus sfOne
        (((StarFreeExpression.char .bar).comp (sfRepMark (h + 1))).comp sfTop))
        (sfNoDelim (h + 1))).matches' := by
      refine mem_sfInter.2 ⟨?_, (mem_sfNoDelim (h + 1) C).2 hCno⟩
      rcases hCstart with rfl | ⟨C', hC'⟩
      · exact (_root_.Language.mem_add _ _ _).2 (.inl ((mem_sfOne []).2 rfl))
      · exact (_root_.Language.mem_add _ _ _).2 (.inr (_root_.Language.mem_mul.2
          ⟨[.bar] ++ List.replicate (h + 1) .mark,
            _root_.Language.mem_mul.2 ⟨[.bar], rfl, List.replicate (h + 1) .mark,
              (mem_sfRepMark (h + 1) _).2 rfl, rfl⟩,
            C', mem_sfTop C', hC'⟩))
    exact _root_.Language.mem_mul.2 ⟨A₀ ++ [.bar] ++ List.replicate (h + 1) .mark, hA,
      ([bitSym c₁] ++ B_inner) ++ C, _root_.Language.mem_mul.2 ⟨_, hB, C, hC, rfl⟩,
      by simp only [List.append_assoc]⟩

private theorem mem_sfMismatch_zero (u v : Fin (Nat.twoTower 1)) (mid : List CounterSym) :
    (encWord 0 u ++ mid ++ encWord 0 v) ∈ (sfMismatch 0).matches' ↔ u ≠ v := by
  rw [sfMismatch]
  simp only [StarFreeExpression.matches'_plus, StarFreeExpression.matches'_comp,
    StarFreeExpression.matches'_char, _root_.Language.mem_add, _root_.Language.mem_mul]
  have hu : encWord 0 u = [bitSym (u.val.testBit 0)] := rfl
  have hv : encWord 0 v = [bitSym (v.val.testBit 0)] := rfl
  rw [hu, hv]
  constructor
  · intro hmem huv
    subst huv
    have hcontra : ∀ {a b : CounterSym} {m : List CounterSym}, a ≠ b →
        ([a] ++ (m ++ [b]) = [bitSym (u.val.testBit 0)] ++ mid ++ [bitSym (u.val.testBit 0)] →
          False) := fun {a b m} hab heq => by
      have hhead := congrArg List.head? heq
      have hlast := congrArg List.getLast? heq
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      simp only [← List.append_assoc, List.getLast?_concat, Option.some.injEq] at hlast
      exact hab (hhead.trans hlast.symm)
    rcases hmem with ⟨_, h1, _, ⟨m, _, _, h2, rfl⟩, heq⟩ |
        ⟨_, h1, _, ⟨m, _, _, h2, rfl⟩, heq⟩
    · obtain rfl : _ = [CounterSym.bit0] := (_root_.Language.mem_singleton _ _).1 h1
      obtain rfl : _ = [CounterSym.bit1] := (_root_.Language.mem_singleton _ _).1 h2
      exact hcontra (by decide) heq
    · obtain rfl : _ = [CounterSym.bit1] := (_root_.Language.mem_singleton _ _).1 h1
      obtain rfl : _ = [CounterSym.bit0] := (_root_.Language.mem_singleton _ _).1 h2
      exact hcontra (by decide) heq
  · intro hne
    have hbit : u.val.testBit 0 ≠ v.val.testBit 0 := fun hb => by
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne (n := 1) (u := ⟨u.val, u.isLt⟩)
        (v := ⟨v.val, v.isLt⟩) (by simpa [Fin.ext_iff] using hne)
      fin_cases i; exact hi hb
    cases hu0 : u.val.testBit 0 <;> cases hv0 : v.val.testBit 0
    · exact absurd (hu0.trans hv0.symm) hbit
    · exact .inl ⟨[.bit0], rfl, mid ++ [.bit1], ⟨mid, mem_sfTop mid, [.bit1], rfl, rfl⟩,
        by simp [bitSym]⟩
    · exact .inr ⟨[.bit1], rfl, mid ++ [.bit0], ⟨mid, mem_sfTop mid, [.bit0], rfl, rfl⟩,
        by simp [bitSym]⟩
    · exact absurd (hu0.trans hv0.symm) hbit

private theorem mem_sfMismatch_sep :
    ∀ (h : ℕ) (u v : Fin (Nat.twoTower (h + 1))) {mid : List CounterSym},
      HasLeftSep h mid → HasRightSep h mid →
      ((encWord h u ++ mid ++ encWord h v) ∈ (sfMismatch h).matches' ↔ u ≠ v)
  | 0, u, v, mid, _, _ => mem_sfMismatch_zero u v mid
  | h + 1, u, v, mid, hl, hr => by
    rw [mem_sfMismatch_succ]
    constructor
    · rintro ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart,
        heq, hB2⟩
      have hleft_le := not_split_prefix_cross_left (v := v) (rest := B_inner ++ C) hA₀ hl
        (by simpa only [List.append_assoc] using heq.symm)
      obtain ⟨u_suf, hu_eq, hu_rem⟩ := append_split_of_le_length
        (a := A₀ ++ [.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₁])
        (b := B_inner ++ C) (c := encWord (h + 1) u) (d := mid ++ encWord (h + 1) v)
        (by simpa only [List.append_assoc] using heq.symm) hleft_le
      obtain ⟨_, i, xs₂, _, _, hu_suf_eq⟩ := encChunks_split h u (List.finRange _)
        (by rw [← encWord_succ]; simpa only [List.append_assoc] using hu_eq.symm)
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu_suf_eq
      obtain ⟨hc₁, rfl⟩ := hu_suf_eq
      have hheq2 : (A₀ ++ [.bar] ++ List.replicate (h + 1) .mark ++ pB) ++
          (([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₂]) ++ tailB ++ C) =
          (encWord (h + 1) u ++ mid) ++ encWord (h + 1) v := by
        have h1 : A₀ ++ ([.bar] ++ List.replicate (h + 1) .mark) ++
            ([bitSym c₁] ++ B_inner) ++ C = encWord (h + 1) u ++ mid ++ encWord (h + 1) v := by
          simpa only [List.append_assoc] using heq.symm
        rw [hB2] at h1; simpa only [List.append_assoc] using h1
      have hright_ge := not_split_suffix_cross_right (u := u) (v := v)
        (pref := A₀ ++ [.bar] ++ List.replicate (h + 1) .mark ++ pB) (c := c₂)
        htailB hCno hCstart hr (by simpa only [List.append_assoc] using hheq2)
      obtain ⟨pref_v, _, hv_eq⟩ := append_split_of_le_length hheq2.symm hright_ge
      have hv_eq' : pref_v ++ ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₂]) ++
          tailB ++ C = encChunks h v (List.finRange _) := by
        rw [← encWord_succ]; simpa only [List.append_assoc] using hv_eq.symm
      obtain ⟨ys₁, j, ys₂, _, hc₂, rfl, rfl, rfl⟩ :=
        encChunks_split_exact h v (List.finRange _) htailB hCstart hv_eq'
      set mid' := encChunks h u xs₂ ++ mid ++ encChunks h v ys₁ ++
        [.bar] ++ List.replicate (h + 1) .mark ++ [bitSym c₂]
      have hB_mid : B_inner = encWord h i ++ mid' ++ encWord h j := by
        have h3 : B_inner ++ encChunks h v ys₂ =
            (encWord h i ++ mid' ++ encWord h j) ++ encChunks h v ys₂ := by
          have h2 : B_inner ++ encChunks h v ys₂ =
              (encWord h i ++ encChunks h u xs₂) ++ (mid ++ encWord (h + 1) v) := hu_rem
          rw [hv_eq] at h2
          simpa only [mid', List.append_assoc] using h2
        exact List.append_cancel_right h3
      have hl' : HasLeftSep h mid' := by
        simpa only [mid', List.append_assoc] using hasLeftSep_childMid (u := u) (xs₂ := xs₂) hl
      have hr' : HasRightSep h mid' :=
        .inr ⟨h + 1, c₂, le_rfl, encChunks h u xs₂ ++ mid ++ encChunks h v ys₁,
          by simp only [mid', List.append_assoc]⟩
      rw [hB_mid, mem_sfMismatch_sep h i j hl' hr', not_not] at hBinner
      subst hBinner
      rintro rfl
      exact hcne ((bitSym_inj hc₁).trans hc₂.symm)
    · intro huv
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne
        (u := (⟨u.val, u.isLt⟩ : Fin (2 ^ Nat.twoTower (h + 1))))
        (v := ⟨v.val, v.isLt⟩) (by simpa [Fin.ext_iff] using huv)
      obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem (List.mem_finRange i)
      let B_mid := encChunks h u xs₂ ++ mid ++ encChunks h v xs₁ ++
        [.bar] ++ List.replicate (h + 1) .mark ++ [bitSym (v.val.testBit i.val)]
      have hl' : HasLeftSep h B_mid := by
        simpa only [B_mid, List.append_assoc] using hasLeftSep_childMid (u := u) (xs₂ := xs₂) hl
      have hr' : HasRightSep h B_mid :=
        .inr ⟨h + 1, v.val.testBit i.val, le_rfl, encChunks h u xs₂ ++ mid ++ encChunks h v xs₁,
          by simp only [B_mid, List.append_assoc]⟩
      have hnot : (encWord h i ++ B_mid ++ encWord h i) ∉ (sfMismatch h).matches' := by
        rw [mem_sfMismatch_sep h i i hl' hr']; exact not_not.2 rfl
      have hsplit : ∀ w : Fin (Nat.twoTower (h + 2)), encWord (h + 1) w =
          encChunks h w xs₁ ++ [.bar] ++ List.replicate (h + 1) .mark ++
            [bitSym (w.val.testBit i.val)] ++ encWord h i ++ encChunks h w xs₂ := fun w => by
        rw [encWord_succ, hfr, encChunks, List.flatMap_append, List.flatMap_cons]
        simp only [encChunks, List.append_assoc]
      refine ⟨encChunks h u xs₁, encWord h i ++ B_mid ++ encWord h i,
        [bitSym (u.val.testBit i.val)] ++ encWord h i ++ encChunks h u xs₂ ++ mid ++
          encChunks h v xs₁,
        encWord h i, encChunks h v xs₂, u.val.testBit i.val, v.val.testBit i.val,
        noDelim_encChunks le_rfl u xs₁, noDelim_encChunks le_rfl v xs₂, noDelim_encWord le_rfl i,
        hi, hnot, ?_, ?_, by simp only [B_mid, List.append_assoc]⟩
      · by_cases h0 : xs₂ = []
        · exact .inl (by simp [h0, encChunks])
        · exact .inr (encChunks_head_bar h v h0)
      · rw [hsplit u, hsplit v]; simp only [B_mid, List.append_assoc]

/-- The explicit `O(k²)` star-free expression `sfCounterExpr k` accepts
`counterLeft k u ++ counterRight k v` if and only if `u = v`. -/
theorem mem_sfCounterExpr_iff (k : ℕ) (u v : Fin (Nat.twoTower (k + 1))) :
    (counterLeft k u ++ counterRight k v) ∈ (sfCounterExpr k).matches' ↔ u = v := by
  change (counterLeft k u ++ counterRight k v) ∈
    ({[CounterSym.hash]} : _root_.Language CounterSym) * ((sfMismatch k).matches'ᶜ * {[.hash]}) ↔ _
  rw [_root_.Language.mem_mul]
  constructor
  · rintro ⟨a, ha, z, ⟨b, hb, c, hc, rfl⟩, hab⟩
    obtain rfl : a = [.hash] := ha
    obtain rfl : c = [.hash] := hc
    have hmid : b = encWord k u ++ [.hash] ++ encWord k v := by
      have h1 : [.hash] ++ (b ++ [.hash]) =
          [.hash] ++ ((encWord k u ++ [.hash] ++ encWord k v) ++ [.hash]) := by
        simpa only [counterLeft, counterRight, List.append_assoc] using hab
      exact List.append_cancel_right (List.append_cancel_left h1)
    have hb' : b ∉ (sfMismatch k).matches' := hb
    rw [hmid, mem_sfMismatch_sep k u v (mid := [.hash]) (.inl ⟨[], rfl⟩) (.inl ⟨[], rfl⟩),
      not_not] at hb'
    exact hb'
  · rintro rfl
    refine ⟨[.hash], rfl, (encWord k u ++ [.hash] ++ encWord k u) ++ [.hash], ?_, ?_⟩
    · refine ⟨encWord k u ++ [.hash] ++ encWord k u, ?_, [.hash], rfl, rfl⟩
      change (encWord k u ++ [.hash] ++ encWord k u) ∉ (sfMismatch k).matches'
      rw [mem_sfMismatch_sep k u u (mid := [.hash]) (.inl ⟨[], rfl⟩) (.inl ⟨[], rfl⟩)]
      exact not_not.2 rfl
    · simp only [counterLeft, counterRight, List.append_assoc]

/-- **Star-free-to-NFA non-elementary lower bound:** every finite-state NFA recognizing
`(sfCounterExpr k).matches'` has at least `Nat.twoTower (k + 1)` states. -/
theorem sfCounterExpr_nfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (na : Cslib.Automata.NA.FinAcc Q CounterSym)
    (hna : Cslib.Automata.Acceptor.language na = (sfCounterExpr k).matches') :
    Nat.twoTower (k + 1) ≤ Fintype.card Q := by
  have h := Cslib.Automata.NA.FinAcc.card_le_of_foolingSet na (counterLeft k) (counterRight k)
    (fun i => hna ▸ (mem_sfCounterExpr_iff k i i).2 rfl)
    (fun i j hij => .inl fun hm => hij ((mem_sfCounterExpr_iff k i j).1 (hna ▸ hm)))
  simpa only [Fintype.card_fin] using h

/-- **Star-free-to-DFA non-elementary lower bound:** every finite-state DFA recognizing
`(sfCounterExpr k).matches'` has at least `Nat.twoTower (k + 1)` states. -/
theorem sfCounterExpr_dfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (dfa : Cslib.Automata.DA.FinAcc Q CounterSym)
    (hdfa : Cslib.Automata.Acceptor.language dfa = (sfCounterExpr k).matches') :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  sfCounterExpr_nfa_card_ge dfa.toNAFinAcc
    ((Cslib.Automata.DA.FinAcc.toNAFinAcc_language_eq).trans hdfa)

end StarFree

/-! ### Part B: Explicit `O(k²)` `FO[<]` sentence with `Nat.twoTower (k + 1)` state bound -/

section FirstOrder

/-- `FO[<]` formula asserting that position `x` ends `r` `.mark` symbols immediately preceded by
`.bar`. -/
@[expose] def endsWithBarMarks (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  @Nat.rec (fun _ => ∀ {m : ℕ}, Fin m → Formula CounterSym m 0)
    (fun x => .letter .bar x)
    (fun _ rec m x => Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ (Fin.last m) x.castSucc) (rec (Fin.last m))))) r m x

private theorem endsWithBarMarks_zero {m : ℕ} (x : Fin m) :
    endsWithBarMarks 0 x = .letter .bar x := rfl

private theorem endsWithBarMarks_succ (r : ℕ) {m : ℕ} (x : Fin m) :
    endsWithBarMarks (r + 1) x = Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ (Fin.last m) x.castSucc)
        (endsWithBarMarks r (Fin.last m)))) := rfl

/-- `FO[<]` formula asserting that position `x` is the header bit of a level-`r` chunk. -/
@[expose] def isHeaderBit (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  Formula.and (Formula.or (.letter .bit0 x) (.letter .bit1 x))
    (.ex (Formula.and (Formula.succ (Fin.last m) x.castSucc) (endsWithBarMarks r (Fin.last m))))

/-- `FO[<]` formula asserting that position `x` starts `r` `.mark` symbols followed by a bit. -/
@[expose] def startsBarMarksBit (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  @Nat.rec (fun _ => ∀ {m : ℕ}, Fin m → Formula CounterSym m 0)
    (fun x => Formula.or (.letter .bit0 x) (.letter .bit1 x))
    (fun _ rec m x => Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ x.castSucc (Fin.last m)) (rec (Fin.last m))))) r m x

private theorem startsBarMarksBit_zero {m : ℕ} (x : Fin m) :
    startsBarMarksBit 0 x = Formula.or (.letter .bit0 x) (.letter .bit1 x) := rfl

private theorem startsBarMarksBit_succ (r : ℕ) {m : ℕ} (x : Fin m) :
    startsBarMarksBit (r + 1) x = Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ x.castSucc (Fin.last m))
        (startsBarMarksBit r (Fin.last m)))) := rfl

/-- `FO[<]` formula asserting that position `x` is the leading `.bar` of a level-`r` header. -/
@[expose] def isHeaderBar (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  Formula.and (.letter .bar x)
    (.ex (Formula.and (Formula.succ x.castSucc (Fin.last m)) (startsBarMarksBit r (Fin.last m))))

/-- `FO[<]` formula asserting that `(p, q]` is a level-`r` child chunk span inside `(lo, hi]`. -/
@[expose] def isChildSpan (r : ℕ) {m : ℕ} (lo hi p q : Fin m) : Formula CounterSym m 0 :=
  Formula.and (.lt lo p) (Formula.and (.lt p q) (Formula.and (Formula.not (.lt hi q))
    (Formula.and (isHeaderBit r p)
      (Formula.and (Formula.or (Formula.eq q hi) (Formula.and (.lt q hi) (isHeaderBar r q)))
        (Formula.all (.imp (Formula.and (.lt p.castSucc (Fin.last m)) (.lt (Fin.last m) q.castSucc))
          (Formula.not (isHeaderBar r (Fin.last m)))))))))

/-- `FO[<]` formula asserting that the open span `(lo, hi)` contains a `.bit1` position. -/
@[expose] def hasBitOne {m : ℕ} (lo hi : Fin m) : Formula CounterSym m 0 :=
  .ex (Formula.and (.lt lo.castSucc (Fin.last m))
    (Formula.and (.lt (Fin.last m) hi.castSucc) (.letter .bit1 (Fin.last m))))

/-- `FO[<]` formula checking equality of level-`k` counter words occupying `(lo₁, hi₁)` and
`(lo₂, hi₂)`. -/
@[expose] def eqFO (k : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) : Formula CounterSym m 0 :=
  @Nat.rec (fun _ => ∀ {m : ℕ}, Fin m → Fin m → Fin m → Fin m → Formula CounterSym m 0)
    (fun lo₁ hi₁ lo₂ hi₂ =>
      Formula.and (.imp (hasBitOne lo₁ hi₁) (hasBitOne lo₂ hi₂))
        (.imp (hasBitOne lo₂ hi₂) (hasBitOne lo₁ hi₁)))
    (fun h rec m lo₁ hi₁ lo₂ hi₂ =>
      let lo₁' : Fin (m + 4) := lo₁.castSucc.castSucc.castSucc.castSucc
      let hi₁' : Fin (m + 4) := hi₁.castSucc.castSucc.castSucc.castSucc
      let lo₂' : Fin (m + 4) := lo₂.castSucc.castSucc.castSucc.castSucc
      let hi₂' : Fin (m + 4) := hi₂.castSucc.castSucc.castSucc.castSucc
      let p₁ : Fin (m + 4) := (Fin.last m).castSucc.castSucc.castSucc
      let q₁ : Fin (m + 4) := (Fin.last (m + 1)).castSucc.castSucc
      let p₂ : Fin (m + 4) := (Fin.last (m + 2)).castSucc
      let q₂ : Fin (m + 4) := Fin.last (m + 3)
      Formula.not (.ex (.ex (.ex (.ex
        (Formula.and (isChildSpan (h + 1) lo₁' hi₁' p₁ q₁)
          (Formula.and (isChildSpan (h + 1) lo₂' hi₂' p₂ q₂)
            (Formula.and (Formula.or (Formula.and (.letter .bit1 p₁) (.letter .bit0 p₂))
                    (Formula.and (.letter .bit0 p₁) (.letter .bit1 p₂)))
              (rec p₁ q₁ p₂ q₂))))))))) k m lo₁ hi₁ lo₂ hi₂

/-- Base case of `eqFO` at level `0`. -/
theorem eqFO_zero {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) :
    eqFO 0 lo₁ hi₁ lo₂ hi₂ =
      Formula.and (.imp (hasBitOne lo₁ hi₁) (hasBitOne lo₂ hi₂))
        (.imp (hasBitOne lo₂ hi₂) (hasBitOne lo₁ hi₁)) := rfl

/-- Recursive step of `eqFO` at level `h + 1`. -/
theorem eqFO_succ (h : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) :
    eqFO (h + 1) lo₁ hi₁ lo₂ hi₂ =
      let lo₁' : Fin (m + 4) := lo₁.castSucc.castSucc.castSucc.castSucc
      let hi₁' : Fin (m + 4) := hi₁.castSucc.castSucc.castSucc.castSucc
      let lo₂' : Fin (m + 4) := lo₂.castSucc.castSucc.castSucc.castSucc
      let hi₂' : Fin (m + 4) := hi₂.castSucc.castSucc.castSucc.castSucc
      let p₁ : Fin (m + 4) := (Fin.last m).castSucc.castSucc.castSucc
      let q₁ : Fin (m + 4) := (Fin.last (m + 1)).castSucc.castSucc
      let p₂ : Fin (m + 4) := (Fin.last (m + 2)).castSucc
      let q₂ : Fin (m + 4) := Fin.last (m + 3)
      Formula.not (.ex (.ex (.ex (.ex
        (Formula.and (isChildSpan (h + 1) lo₁' hi₁' p₁ q₁)
          (Formula.and (isChildSpan (h + 1) lo₂' hi₂' p₂ q₂)
            (Formula.and (Formula.or (Formula.and (.letter .bit1 p₁) (.letter .bit0 p₂))
                    (Formula.and (.letter .bit0 p₁) (.letter .bit1 p₂)))
              (eqFO h p₁ q₁ p₂ q₂)))))))) := rfl

/-- **Explicit `O(k²)` `FO[<]` sentence** accepting
`[#] ++ encWord k u ++ [#] ++ encWord k v ++ [#]`
if and only if `u = v`. -/
@[expose] def foCounterSentence (k : ℕ) : Sentence CounterSym :=
  let p₀ : Fin 3 := (Fin.last 0).castSucc.castSucc
  let p₁ : Fin 3 := (Fin.last 1).castSucc
  let p₂ : Fin 3 := Fin.last 2
  .ex (.ex (.ex
    (Formula.and (Formula.first p₀) (Formula.and (Formula.last p₂) (Formula.and (.lt p₀ p₁)
      (Formula.and (.lt p₁ p₂) (Formula.and (.letter .hash p₀) (Formula.and (.letter .hash p₁)
        (Formula.and (.letter .hash p₂)
          (Formula.and (Formula.all (.imp (.letter .hash (Fin.last 3))
            (Formula.or (Formula.eq (Fin.last 3) p₀.castSucc)
              (Formula.or (Formula.eq (Fin.last 3) p₁.castSucc)
                (Formula.eq (Fin.last 3) p₂.castSucc)))))
            (eqFO k p₀ p₁ p₁ p₂)))))))))))

private theorem isFO_endsWithBarMarks :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (endsWithBarMarks r x).IsFO
  | 0, _, x => by rw [endsWithBarMarks_zero]; simp
  | r + 1, _, x => by
    rw [endsWithBarMarks_succ]
    simp [isFO_endsWithBarMarks r]

private theorem isFO_isHeaderBit (r : ℕ) {m : ℕ} (x : Fin m) : (isHeaderBit r x).IsFO := by
  simp [isHeaderBit, isFO_endsWithBarMarks]

private theorem isFO_startsBarMarksBit :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (startsBarMarksBit r x).IsFO
  | 0, _, x => by rw [startsBarMarksBit_zero]; simp
  | r + 1, _, x => by
    rw [startsBarMarksBit_succ]
    simp [isFO_startsBarMarksBit r]

private theorem isFO_isHeaderBar (r : ℕ) {m : ℕ} (x : Fin m) : (isHeaderBar r x).IsFO := by
  simp [isHeaderBar, isFO_startsBarMarksBit]

private theorem isFO_isChildSpan (r : ℕ) {m : ℕ} (lo hi p q : Fin m) :
    (isChildSpan r lo hi p q).IsFO := by
  simp [isChildSpan, isFO_isHeaderBit, isFO_isHeaderBar]

private theorem isFO_hasBitOne {m : ℕ} (lo hi : Fin m) : (hasBitOne lo hi).IsFO := by
  simp [hasBitOne]

private theorem isFO_eqFO :
    ∀ (k : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m), (eqFO k lo₁ hi₁ lo₂ hi₂).IsFO
  | 0, _, _, _, _, _ => by rw [eqFO_zero]; simp [isFO_hasBitOne]
  | h + 1, _, _, _, _, _ => by
    rw [eqFO_succ]
    simp [isFO_isChildSpan, isFO_eqFO h]

/-- `foCounterSentence k` lies in the first-order fragment `FO[<]`. -/
theorem isFO_foCounterSentence (k : ℕ) : (foCounterSentence k).IsFO := by
  simp [foCounterSentence, isFO_eqFO]

private theorem size_not {α : Type*} {m n : ℕ} (φ : Formula α m n) :
    (Formula.not φ).size = φ.size + 2 := rfl

private theorem size_and {α : Type*} {m n : ℕ} (φ ψ : Formula α m n) :
    (Formula.and φ ψ).size = φ.size + ψ.size + 5 := rfl

private theorem size_or {α : Type*} {m n : ℕ} (φ ψ : Formula α m n) :
    (Formula.or φ ψ).size = φ.size + ψ.size + 3 := by
  simp only [Formula.or, Formula.not, Formula.size]
  omega

private theorem size_all {α : Type*} {m n : ℕ} (φ : Formula α (m + 1) n) :
    (Formula.all φ).size = φ.size + 5 := rfl

private theorem size_eq {α : Type*} {m n : ℕ} (x y : Fin m) :
    (Formula.eq (α := α) (n := n) x y).size = 11 := rfl

private theorem size_first {α : Type*} {m n : ℕ} (x : Fin m) :
    (Formula.first (α := α) (n := n) x).size = 8 := rfl

private theorem size_last {α : Type*} {m n : ℕ} (x : Fin m) :
    (Formula.last (α := α) (n := n) x).size = 8 := rfl

private theorem size_succ {α : Type*} {m n : ℕ} (x y : Fin m) :
    (Formula.succ (α := α) (n := n) x y).size = 20 := rfl

private theorem size_endsWithBarMarks :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (endsWithBarMarks r x).size = 1 + 32 * r
  | 0, _, _ => rfl
  | r + 1, _, x => by
    rw [endsWithBarMarks_succ]
    simp only [size_and, Formula.size, size_succ, size_endsWithBarMarks r]
    omega

private theorem size_isHeaderBit (r : ℕ) {m : ℕ} (x : Fin m) :
    (isHeaderBit r x).size = 37 + 32 * r := by
  simp only [isHeaderBit, size_and, size_or, Formula.size, size_succ, size_endsWithBarMarks]
  omega

private theorem size_startsBarMarksBit :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (startsBarMarksBit r x).size = 5 + 32 * r
  | 0, _, _ => rfl
  | r + 1, _, x => by
    rw [startsBarMarksBit_succ]
    simp only [size_and, Formula.size, size_succ, size_startsBarMarksBit r]
    omega

private theorem size_isHeaderBar (r : ℕ) {m : ℕ} (x : Fin m) :
    (isHeaderBar r x).size = 37 + 32 * r := by
  simp only [isHeaderBar, size_and, Formula.size, size_succ, size_startsBarMarksBit]
  omega

private theorem size_isChildSpan (r : ℕ) {m : ℕ} (lo hi p q : Fin m) :
    (isChildSpan r lo hi p q).size = 176 + 96 * r := by
  simp only [isChildSpan, size_and, size_not, size_or, size_all, size_eq, Formula.size,
    size_isHeaderBit, size_isHeaderBar]
  omega

private theorem size_eqFO_le :
    ∀ (k : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m), (eqFO k lo₁ hi₁ lo₂ hi₂).size ≤ 350 * (k + 1) ^ 2
  | 0, _, _, _, _, _ => by
    have h0 : ∀ {m : ℕ} (a b : Fin m), (hasBitOne a b).size = 14 := fun _ _ => rfl
    rw [eqFO_zero]
    simp only [size_and, Formula.size, h0]
    decide
  | h + 1, m, lo₁, hi₁, lo₂, hi₂ => by
    have ih := size_eqFO_le h (m := m + 4) (Fin.last m).castSucc.castSucc.castSucc
      (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 2)).castSucc (Fin.last (m + 3))
    rw [eqFO_succ]
    simp only [size_not, Formula.size, size_and, size_or, size_isChildSpan]
    nlinarith

/-- The `FO[<]` sentence `foCounterSentence k` has quadratic AST size `O(k²)`. -/
theorem foCounterSentence_size_le (k : ℕ) :
    (foCounterSentence k).size ≤ 350 * (k + 1) ^ 2 + 200 := by
  have h := size_eqFO_le k ((Fin.last 0).castSucc.castSucc) ((Fin.last 1).castSucc)
    ((Fin.last 1).castSucc) (Fin.last 2)
  simp only [foCounterSentence, Formula.size, size_and, size_all, size_or, size_eq,
    size_first, size_last]
  omega

private theorem getElem_eq_of_getElem?_eq {α : Type*} {w : List α} {i : Fin w.length} {a : α}
    {k : ℕ} (hk : (i : ℕ) = k) (h : w[k]? = some a) : w[i] = a := by
  subst hk
  have h1 : w[(i : ℕ)]? = some w[i] := List.getElem?_eq_getElem i.isLt
  rw [h1, Option.some.injEq] at h
  exact h

private theorem getElem?_eq_of_getElem_eq {α : Type*} {w : List α} {i : Fin w.length} {a : α}
    {k : ℕ} (hk : (i : ℕ) = k) (h : w[i] = a) : w[k]? = some a := by
  subst hk
  simpa [List.getElem?_eq_getElem i.isLt] using congrArg some h

private theorem getElem_congr_val {α : Type*} {w : List α} {i j : Fin w.length}
    (h : (i : ℕ) = j) : w[i] = w[j] := by
  obtain rfl : i = j := Fin.ext h
  rfl

private theorem extract_append_left_zero {α : Type*} (l l' : List α) (b : ℕ) :
    (l ++ l').extract l.length (l.length + b) = l'.extract 0 b := by
  simpa only [Nat.add_zero] using List.extract_append_left l l' 0 b

private theorem encWord_length_pos :
    ∀ (k : ℕ) (x : Fin (Nat.twoTower (k + 1))), 0 < (encWord k x).length
  | 0, _ => by simp [encWord]
  | k + 1, x => by
    have hpos : 0 < Nat.twoTower (k + 1) := Nat.twoTower_pos (k + 1)
    obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem (List.mem_finRange (⟨0, hpos⟩ : Fin _))
    rw [encWord_succ, hfr, encChunks, List.flatMap_append, List.flatMap_cons]
    simp

private theorem extract_eq_barMarksBit_iff (w : List CounterSym) (r : ℕ) (b : Bool)
    {a e : ℕ} (ha : a + (r + 1) = e) (he : e < w.length) :
    w.extract a (e + 1) = [CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b] ↔
      w[a]? = some .bar ∧ (∀ j < r, w[a + 1 + j]? = some .mark) ∧ w[e]? = some (bitSym b) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hg := congrArg (fun ls : List CounterSym => ls[0]?) h
      rw [List.getElem?_extract w (by omega)] at hg
      simpa using hg
    · intro j hj
      have hg := congrArg (fun ls : List CounterSym => ls[1 + j]?) h
      rw [List.getElem?_extract w (by omega), List.append_assoc,
        List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [hj]), List.getElem?_replicate] at hg
      simpa [hj, Nat.add_assoc] using hg
    · have hg := congrArg (fun ls : List CounterSym => ls[r + 1]?) h
      rw [List.getElem?_extract w (by omega), List.append_assoc,
        List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel,
        List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hg
      simpa [ha] using hg
  · rintro ⟨hbar, hmark, hbit⟩
    refine List.ext_getElem? fun k => ?_
    have hlen : (w.extract a (e + 1)).length = r + 2 := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    by_cases hk : k < r + 2
    · rw [List.getElem?_extract w (by omega)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hbar
      · by_cases hkr : k ≤ r
        · have hk1 : k - 1 < r := by omega
          have ha1 : a + k = a + 1 + (k - 1) := by omega
          rw [ha1, hmark _ hk1, List.append_assoc, List.getElem?_append_right (by simp; omega),
            List.length_singleton, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
          simp [hk1]
        · have hke : k = r + 1 := by omega
          subst hke
          rw [ha, hbit, List.append_assoc, List.getElem?_append_right (by simp),
            List.length_singleton, Nat.add_sub_cancel,
            List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
          rfl
    · have hge1 : (w.extract a (e + 1)).length ≤ k := by omega
      have hge2 :
          ([CounterSym.bar] ++ List.replicate r CounterSym.mark ++ [bitSym b]).length ≤ k := by
        simp; omega
      rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private theorem realize_endsWithBarMarks (w : List CounterSym) :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m) (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)),
      (endsWithBarMarks r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
        ∃ s : ℕ, s + r = (xs x : ℕ) ∧ w[s]? = some .bar ∧
          ∀ j < r, w[s + 1 + j]? = some .mark
  | 0, m, x, xs, V => by
    rw [endsWithBarMarks_zero]
    simp only [Formula.realize_letter, Nat.add_zero]
    constructor
    · intro hx
      exact ⟨xs x, rfl, getElem?_eq_of_getElem_eq rfl hx,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · rintro ⟨s, hs, hbar, _⟩
      exact getElem_eq_of_getElem?_eq hs.symm hbar
  | r + 1, m, x, xs, V => by
    rw [endsWithBarMarks_succ]
    simp only [Formula.realize_and, Formula.realize_letter, Formula.realize_ex,
      Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, realize_endsWithBarMarks w r]
    constructor
    · rintro ⟨hx, y, hy, s, hs, hbar, hmarks⟩
      refine ⟨s, by omega, hbar, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjr | hjr
      · exact hmarks j hjr
      · exact getElem?_eq_of_getElem_eq (by omega) hx
    · rintro ⟨s, hs, hbar, hmarks⟩
      have hxr := hmarks r (Nat.lt_succ_self r)
      have hx : w[xs x] = .mark := getElem_eq_of_getElem?_eq (by omega) hxr
      refine ⟨hx, ⟨s + r, by omega⟩, by simp; omega, s, rfl, hbar, fun j hj => ?_⟩
      exact hmarks j (Nat.lt_succ_of_lt hj)

private theorem realize_isHeaderBit (w : List CounterSym) (r : ℕ) {m : ℕ} (x : Fin m)
    (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)) :
    (isHeaderBit r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
      ∃ (s : ℕ) (b : Bool), s + (r + 1) = (xs x : ℕ) ∧
        w.extract s ((xs x : ℕ) + 1) =
          [CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b] := by
  simp only [isHeaderBit, Formula.realize_and, Formula.realize_or, Formula.realize_letter,
    Formula.realize_ex, Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc,
    realize_endsWithBarMarks]
  constructor
  · rintro ⟨hbit, y, hy, s, hs, hbar, hmarks⟩
    have hb : ∃ b : Bool, w[xs x] = bitSym b := by
      rcases hbit with h0 | h1
      · exact ⟨false, h0⟩
      · exact ⟨true, h1⟩
    obtain ⟨b, hb⟩ := hb
    refine ⟨s, b, by omega, (extract_eq_barMarksBit_iff w r b (by omega) (xs x).isLt).2
      ⟨hbar, hmarks, getElem?_eq_of_getElem_eq rfl hb⟩⟩
  · rintro ⟨s, b, hs, hex⟩
    obtain ⟨hbar, hmarks, hbit⟩ := (extract_eq_barMarksBit_iff w r b hs (xs x).isLt).1 hex
    have hx : w[xs x] = bitSym b := getElem_eq_of_getElem?_eq rfl hbit
    refine ⟨?_, ⟨s + r, by omega⟩, by simp; omega, s, rfl, hbar, hmarks⟩
    cases b <;> simp [bitSym] at hx <;> simp [hx]

private theorem realize_startsBarMarksBit (w : List CounterSym) :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m) (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)),
      (startsBarMarksBit r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
        ∃ e : Fin w.length, (xs x : ℕ) + r = (e : ℕ) ∧ (∃ b : Bool, w[e] = bitSym b) ∧
          ∀ j < r, w[(xs x : ℕ) + j]? = some .mark
  | 0, m, x, xs, V => by
    rw [startsBarMarksBit_zero]
    simp only [Formula.realize_or, Formula.realize_letter, Nat.add_zero]
    constructor
    · rintro (h0 | h1)
      · exact ⟨xs x, rfl, ⟨false, h0⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · exact ⟨xs x, rfl, ⟨true, h1⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · rintro ⟨e, he, ⟨b, hb⟩, _⟩
      have he' : e = xs x := Fin.ext he.symm
      subst he'
      cases b <;> simp [bitSym] at hb <;> simp [hb]
  | r + 1, m, x, xs, V => by
    rw [startsBarMarksBit_succ]
    simp only [Formula.realize_and, Formula.realize_letter, Formula.realize_ex,
      Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, realize_startsBarMarksBit w r]
    constructor
    · rintro ⟨hx, y, hy, e, he, hb, hmarks⟩
      refine ⟨e, by omega, hb, fun j hj => ?_⟩
      cases j with
      | zero => exact getElem?_eq_of_getElem_eq (Nat.add_zero _).symm hx
      | succ j' =>
        rw [show (xs x : ℕ) + (j' + 1) = (y : ℕ) + j' by omega]
        exact hmarks j' (Nat.lt_of_succ_lt_succ hj)
    · rintro ⟨e, he, hb, hmarks⟩
      have hx0 := hmarks 0 (Nat.succ_pos r)
      have hx : w[xs x] = .mark := getElem_eq_of_getElem?_eq (Nat.add_zero _).symm hx0
      refine ⟨hx, ⟨(xs x : ℕ) + 1, by omega⟩, by simp, e, by simp; omega, hb, fun j hj => ?_⟩
      rw [show (xs x : ℕ) + 1 + j = (xs x : ℕ) + (j + 1) by omega]
      exact hmarks (j + 1) (Nat.succ_lt_succ hj)

private theorem realize_isHeaderBar (w : List CounterSym) (r : ℕ) {m : ℕ} (x : Fin m)
    (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)) :
    (isHeaderBar r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
      ∃ (e : Fin w.length) (b : Bool), (xs x : ℕ) + (r + 1) = (e : ℕ) ∧
        w.extract (xs x) ((e : ℕ) + 1) =
          [CounterSym.bar] ++ List.replicate r .mark ++ [bitSym b] := by
  simp only [isHeaderBar, Formula.realize_and, Formula.realize_letter, Formula.realize_ex,
    Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, realize_startsBarMarksBit]
  constructor
  · rintro ⟨hbar, y, hy, e, he, ⟨b, hb⟩, hmarks⟩
    refine ⟨e, b, by omega, (extract_eq_barMarksBit_iff w r b (by omega) e.isLt).2 ⟨?_, ?_, ?_⟩⟩
    · exact getElem?_eq_of_getElem_eq rfl hbar
    · intro j hj
      rw [show (xs x : ℕ) + 1 + j = (y : ℕ) + j by omega]
      exact hmarks j hj
    · exact getElem?_eq_of_getElem_eq rfl hb
  · rintro ⟨e, b, hs, hex⟩
    obtain ⟨hbar, hmarks, hbit⟩ := (extract_eq_barMarksBit_iff w r b hs e.isLt).1 hex
    have hx : w[xs x] = .bar := getElem_eq_of_getElem?_eq rfl hbar
    have he' : w[e] = bitSym b := getElem_eq_of_getElem?_eq rfl hbit
    refine ⟨hx, ⟨(xs x : ℕ) + 1, by omega⟩, by simp, e, by simp; omega, ⟨b, he'⟩, fun j hj => ?_⟩
    simpa [Nat.add_assoc] using hmarks j hj

private theorem not_header_at_boundary {w : List CounterSym} {r a e z : ℕ}
    (ha : a + (r + 1) = e)
    (hmarks : ∀ j < r, w[a + 1 + j]? = some .mark)
    (hbar : w[a]? = some .bar)
    (hz1 : a ≤ z) (hz2 : z ≤ e) :
    ¬ (w[z]? = some .hash ∨ ∃ b, w[z]? = some (bitSym b)) ∨ z = e := by
  by_cases hze : z = e
  · exact .inr hze
  · refine .inl ?_
    rcases eq_or_lt_of_le hz1 with rfl | haz
    · rintro (h | ⟨b, h⟩)
      · rw [hbar] at h; cases h
      · rw [hbar, Option.some.injEq] at h; exact bitSym_ne_bar b h.symm
    · have hj : z - (a + 1) < r := by omega
      have hzm := hmarks (z - (a + 1)) hj
      rw [show a + 1 + (z - (a + 1)) = z by omega] at hzm
      rintro (h | ⟨b, h⟩)
      · rw [hzm] at h; cases h
      · rw [hzm, Option.some.injEq] at h; exact bitSym_ne_mark b h.symm

/-- Right boundary of a child `encWord h i` inside
`w.extract a hi = encWord h i ++ encChunks h u xs₂`: either `xs₂ = []` and `q₀ = hi`,
or `xs₂ = j :: _` and `q₀` starts the next level-`(h + 1)` header. -/
private theorem extract_after_encWord_boundary {h : ℕ} {w : List CounterSym}
    {u : Fin (Nat.twoTower (h + 2))} {i : Fin (Nat.twoTower (h + 1))}
    {xs₂ : List (Fin (Nat.twoTower (h + 1)))} {a hi : ℕ}
    (hhi : hi < w.length) (hrem : w.extract a hi = encWord h i ++ encChunks h u xs₂) :
    let q₀ := a + (encWord h i).length
    q₀ ≤ hi ∧ w.extract a q₀ = encWord h i ∧
    ((xs₂ = [] ∧ q₀ = hi) ∨
      ∃ j : Fin (Nat.twoTower (h + 1)), q₀ + (h + 2) < hi ∧ w[q₀]? = some .bar ∧
        w.extract q₀ (q₀ + (h + 2) + 1) =
          [CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym (u.val.testBit j.val)]) := by
  intro q₀
  have hlen : (w.extract a hi).length = hi - a := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have htot := congrArg List.length hrem
  rw [hlen, List.length_append] at htot
  have ha_le : a ≤ hi := by have := encWord_length_pos h i; omega
  have hq₀_le : q₀ ≤ hi := by omega
  have hex_enc : w.extract a q₀ = encWord h i := by
    have h1 := congrArg (List.take (encWord h i).length) hrem
    rw [show (encWord h i).length = q₀ - a by omega,
      List.take_extract w (by omega : a ≤ q₀) hq₀_le,
      show q₀ - a = (encWord h i).length by omega, List.take_left' rfl] at h1
    exact h1
  refine ⟨hq₀_le, hex_enc, ?_⟩
  cases xs₂ with
  | nil =>
    simp only [encChunks, List.flatMap_nil, List.length_nil, add_zero] at htot
    exact .inl ⟨rfl, by omega⟩
  | cons j xs₂' =>
    have hchunk : w.extract q₀ hi =
        ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym (u.val.testBit j.val)]) ++
          (encWord h j ++ encChunks h u xs₂') := by
      have h1 := List.extract_append_extract w (a := a) (b := q₀) (c := hi) (by omega) hq₀_le
      rw [← h1, hex_enc] at hrem
      simpa only [encChunks, List.flatMap_cons, List.append_assoc] using
        List.append_cancel_left hrem
    have hlt : q₀ + (h + 2) < hi := by
      have hc := congrArg List.length hchunk
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
        List.length_append, List.length_singleton, List.length_replicate] at hc
      have := encWord_length_pos h j; omega
    have hbar : w[q₀]? = some .bar := by
      have hg := congrArg (fun ls : List CounterSym => ls[0]?) hchunk
      rw [List.getElem?_extract w (by omega), Nat.add_zero] at hg
      simpa only [List.append_assoc, List.cons_append, List.getElem?_cons_zero] using hg
    have hex_hb : w.extract q₀ (q₀ + (h + 2) + 1) =
        [CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym (u.val.testBit j.val)] := by
      have h1 := congrArg (List.take (h + 3)) hchunk
      rw [show h + 3 = (q₀ + (h + 2) + 1) - q₀ by omega,
        List.take_extract w (by omega) (by omega),
        show q₀ + (h + 2) + 1 - q₀ = h + 3 by omega,
        List.take_left' (by simp only [List.length_append, List.length_singleton,
          List.length_replicate]; omega)] at h1
      exact h1
    exact .inr ⟨j, hlt, hbar, hex_hb⟩

/-- No level-`(h + 1)` header can start inside a level-`h` subword `w.extract a b = encWord h i`
whose right boundary `b` carries `.hash` or `.bar`. -/
private theorem no_headerBar_in_encWord {h : ℕ} {w : List CounterSym}
    {i : Fin (Nat.twoTower (h + 1))} {a b z e : ℕ} {b' : Bool}
    (hb_lt : b < w.length) (he_lt : e < w.length)
    (hb_sym : w[b] = .hash ∨ w[b] = .bar)
    (hex : w.extract a b = encWord h i)
    (haz : a ≤ z) (hzb : z < b) (hze : z + (h + 1 + 1) = e)
    (hex_z : w.extract z (e + 1) =
      [CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym b']) : False := by
  obtain ⟨hbar_z, hmarks_z, hbit_e⟩ :=
    (extract_eq_barMarksBit_iff w (h + 1) b' hze he_lt).1 hex_z
  have he_lt_b : e < b := by
    by_contra hge
    have hbe : b ≤ e := by omega
    by_cases hbeq : b = e
    · have h1 : w[e]? = some w[b] := hbeq ▸ List.getElem?_eq_getElem hb_lt
      rw [hbit_e, Option.some.injEq] at h1
      exact hb_sym.elim (fun hh => bitSym_ne_hash b' (hh ▸ h1))
        (fun hb => bitSym_ne_bar b' (hb ▸ h1))
    · have hj : b - (z + 1) < h + 1 := by omega
      have hm := hmarks_z (b - (z + 1)) hj
      rw [show z + 1 + (b - (z + 1)) = b by omega, List.getElem?_eq_getElem hb_lt,
        Option.some.injEq] at hm
      rcases hb_sym with hh | hh <;> rw [hh] at hm <;> cases hm
  have hbar_rep : w.extract z (z + (h + 2)) = [CounterSym.bar] ++ List.replicate (h + 1) .mark := by
    have h1 := congrArg (List.take (h + 2)) hex_z
    rw [show h + 2 = (z + (h + 2)) - z by omega, List.take_extract w (by omega) (by omega),
      show z + (h + 2) - z = h + 2 by omega,
      List.take_left' (by simp only [List.length_append, List.length_singleton,
        List.length_replicate]; omega)] at h1
    exact h1
  have hsplit : w.extract a b = w.extract a z ++
      ([CounterSym.bar] ++ List.replicate (h + 1) .mark) ++ w.extract (z + (h + 2)) b := by
    have h1 := List.extract_append_extract w (a := z) (b := z + (h + 2)) (c := b)
      (by omega) (by omega)
    have h2 := List.extract_append_extract w (a := a) (b := z) (c := b) haz hzb.le
    rw [← h2, ← h1, hbar_rep]; simp only [List.append_assoc]
  exact (noDelim_encWord le_rfl i).2 ⟨w.extract a z, w.extract (z + (h + 2)) b,
    by rw [← hex, hsplit]; simp only [List.append_assoc]⟩

private theorem isChildSpan_sound {h : ℕ} {w : List CounterSym} {u : Fin (Nat.twoTower (h + 2))}
    {m : ℕ} {lo hi p q : Fin m} {xs : Fin m → Fin w.length} {V : Fin 0 → Set (Fin w.length)}
    (hlo : w[xs lo] = .hash ∨ ∃ b, w[xs lo] = bitSym b)
    (hhi : w[xs hi] = .hash ∨ w[xs hi] = .bar)
    (hex : w.extract ((xs lo : ℕ) + 1) (xs hi) = encWord (h + 1) u)
    (hspan : (isChildSpan (h + 1) lo hi p q).Realize (fun i : Fin w.length => w[i]) xs V) :
    ∃ i : Fin (Nat.twoTower (h + 1)),
      w[xs p] = bitSym (u.val.testBit i.val) ∧ (∃ b, w[xs p] = bitSym b) ∧
      (w[xs q] = .hash ∨ w[xs q] = .bar) ∧
      w.extract ((xs p : ℕ) + 1) (xs q) = encWord h i := by
  simp only [isChildSpan, Formula.realize_and, Formula.realize_lt, Formula.realize_not,
    Formula.realize_or, Formula.realize_eq, Formula.realize_all, Formula.realize_imp,
    Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def, realize_isHeaderBit, realize_isHeaderBar]
    at hspan
  rcases hspan with ⟨hlop, hpq, hqhi, ⟨s, b, hsp, hex_p⟩, hqend, hno⟩
  obtain ⟨hbar_s, hmarks_s, hbit_p⟩ :=
    (extract_eq_barMarksBit_iff w (h + 1) b hsp (xs p).isLt).1 hex_p
  have hsl : (xs lo : ℕ) + 1 ≤ s := by
    by_contra hlt
    have hnot : w[xs lo]? = some .hash ∨ ∃ c, w[xs lo]? = some (bitSym c) :=
      hlo.imp (getElem?_eq_of_getElem_eq rfl) fun ⟨c, hc⟩ => ⟨c, getElem?_eq_of_getElem_eq rfl hc⟩
    rcases not_header_at_boundary hsp hmarks_s hbar_s (z := xs lo) (by omega) (by omega) with
      hbad | hbad
    · exact hbad hnot
    · omega
  have hsplit' : w.extract ((xs lo : ℕ) + 1) s ++ [CounterSym.bar] ++
      List.replicate (h + 1) .mark ++ ([bitSym b] ++ w.extract ((xs p : ℕ) + 1) (xs hi)) =
      encChunks h u (List.finRange _) := by
    have h1 : encChunks h u (List.finRange _) =
        w.extract ((xs lo : ℕ) + 1) s ++
          ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym b]) ++
          w.extract ((xs p : ℕ) + 1) (xs hi) := by
      rw [← encWord_succ, ← hex, ← hex_p, List.append_assoc,
        List.extract_append_extract w (by omega) (by omega),
        List.extract_append_extract w hsl (by omega)]
    simpa only [List.append_assoc] using h1.symm
  obtain ⟨_, i, xs₂, _, _, hrem⟩ := encChunks_split h u (List.finRange _) hsplit'
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrem
  obtain ⟨hbit_eq, hrem_eq⟩ := hrem
  have hwp : w[xs p] = bitSym (u.val.testBit i.val) :=
    (getElem_eq_of_getElem?_eq rfl hbit_p).trans hbit_eq
  let q₀ : ℕ := (xs p : ℕ) + 1 + (encWord h i).length
  obtain ⟨hq₀_le, hex_pq₀, hbd⟩ := extract_after_encWord_boundary (xs hi).isLt hrem_eq
  have hq₀_lt : q₀ < w.length := lt_of_le_of_lt hq₀_le (xs hi).isLt
  let q₀_fin : Fin w.length := ⟨q₀, hq₀_lt⟩
  have hwq₀ : w[q₀_fin] = .hash ∨ w[q₀_fin] = .bar := hbd.elim
    (fun ⟨_, hqhi'⟩ => by rw [getElem_congr_val (i := q₀_fin) hqhi']; exact hhi)
    (fun ⟨_, _, hbar, _⟩ => .inr (getElem_eq_of_getElem?_eq rfl hbar))
  have hq_eq : (xs q : ℕ) = q₀ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      rcases hbd with ⟨_, hqhi'⟩ | ⟨j, hlt_j, _, hex_hb⟩
      · omega
      · exact hno q₀_fin
          ⟨by dsimp only [q₀_fin, q₀]; have := encWord_length_pos h i; omega,
           by dsimp only [q₀_fin]; omega⟩
          ⟨⟨q₀ + (h + 2), by omega⟩, u.val.testBit j.val, rfl, hex_hb⟩
    · by_contra hlt
      rcases hqend with hq_hi | ⟨_, ⟨e, b', he_eq, hex_q⟩⟩
      · exact absurd (congrArg Fin.val hq_hi) (by omega)
      · exact no_headerBar_in_encWord hq₀_lt e.isLt hwq₀ hex_pq₀ (by omega) (by omega) he_eq hex_q
  refine ⟨i, hwp, ⟨u.val.testBit i.val, hwp⟩, ?_, by rw [hq_eq, hex_pq₀]⟩
  rw [getElem_congr_val (j := q₀_fin) hq_eq]
  exact hwq₀

private theorem isChildSpan_complete {h : ℕ} {w : List CounterSym} {u : Fin (Nat.twoTower (h + 2))}
    {m : ℕ} {lo hi : Fin m} {xs : Fin m → Fin w.length} {V : Fin 0 → Set (Fin w.length)}
    (hhi : w[xs hi] = .hash ∨ w[xs hi] = .bar)
    (hex : w.extract ((xs lo : ℕ) + 1) (xs hi) = encWord (h + 1) u)
    (i : Fin (Nat.twoTower (h + 1))) :
    ∃ p q : Fin w.length,
      (∀ {m' : ℕ} (lo' hi' p' q' : Fin m') (xs' : Fin m' → Fin w.length),
        xs' lo' = xs lo → xs' hi' = xs hi → xs' p' = p → xs' q' = q →
        (isChildSpan (h + 1) lo' hi' p' q').Realize (fun j : Fin w.length => w[j]) xs' V) ∧
      w[p] = bitSym (u.val.testBit i.val) ∧ (∃ b, w[p] = bitSym b) ∧
      (w[q] = .hash ∨ w[q] = .bar) ∧ w.extract ((p : ℕ) + 1) q = encWord h i := by
  obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem (List.mem_finRange i)
  have hex' : w.extract ((xs lo : ℕ) + 1) (xs hi) =
      encChunks h u xs₁ ++
        ([CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym (u.val.testBit i.val)]) ++
        (encWord h i ++ encChunks h u xs₂) := by
    rw [hex, encWord_succ, hfr, encChunks, List.flatMap_append, List.flatMap_cons]
    simp only [encChunks, List.append_assoc]
  have hlen_w : (w.extract ((xs lo : ℕ) + 1) (xs hi)).length =
      (xs hi : ℕ) - ((xs lo : ℕ) + 1) := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  have hlo_hi : (xs lo : ℕ) + 1 ≤ xs hi := by
    have := encWord_length_pos (h + 1) u
    have h1 := congrArg List.length hex
    rw [hlen_w] at h1
    omega
  have htot := congrArg List.length hex'
  rw [hlen_w] at htot
  simp only [List.length_append, List.length_singleton, List.length_replicate] at htot
  let s : ℕ := (xs lo : ℕ) + 1 + (encChunks h u xs₁).length
  let p_nat : ℕ := s + (h + 2)
  let q_nat : ℕ := p_nat + 1 + (encWord h i).length
  have hq_le_hi : q_nat ≤ xs hi := by omega
  have hp_lt_q : p_nat < q_nat := by have := encWord_length_pos h i; omega
  have hp_lt_w : p_nat < w.length :=
    lt_of_lt_of_le (lt_of_lt_of_le hp_lt_q hq_le_hi) (xs hi).isLt.le
  have hq_lt_w : q_nat < w.length := lt_of_le_of_lt hq_le_hi (xs hi).isLt
  let p : Fin w.length := ⟨p_nat, hp_lt_w⟩
  let q : Fin w.length := ⟨q_nat, hq_lt_w⟩
  have hex_hdr : w.extract s (p_nat + 1) =
      [CounterSym.bar] ++ List.replicate (h + 1) .mark ++ [bitSym (u.val.testBit i.val)] := by
    have h1 := List.extract_extract w (a := (xs lo : ℕ) + 1) (b := xs hi)
      (c := (encChunks h u xs₁).length) (d := (encChunks h u xs₁).length + (h + 3)) (by omega)
    rw [hex', List.append_assoc, extract_append_left_zero, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero, List.take_left' (by simp)] at h1
    simpa only [s, p_nat, Nat.add_assoc] using h1.symm
  have hrem_eq : w.extract (p_nat + 1) (xs hi) = encWord h i ++ encChunks h u xs₂ := by
    have h1 := List.extract_extract w (a := (xs lo : ℕ) + 1) (b := xs hi)
      (c := (encChunks h u xs₁).length + (h + 3)) (d := (xs hi : ℕ) - ((xs lo : ℕ) + 1)) (by omega)
    have hplen : (encChunks h u xs₁ ++ ([CounterSym.bar] ++
        List.replicate (h + 1) CounterSym.mark ++
        [bitSym (u.val.testBit i.val)])).length = (encChunks h u xs₁).length + (h + 3) := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    have hd_eq : (xs hi : ℕ) - ((xs lo : ℕ) + 1) =
        (encChunks h u xs₁ ++ ([CounterSym.bar] ++ List.replicate (h + 1) CounterSym.mark ++
          [bitSym (u.val.testBit i.val)])).length + (encWord h i ++ encChunks h u xs₂).length := by
      rw [hplen, List.length_append]; omega
    rw [hex', hd_eq, ← hplen, extract_append_left_zero, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero, List.take_length] at h1
    rw [show (xs lo : ℕ) + 1 + (encChunks h u xs₁ ++ ([CounterSym.bar] ++
          List.replicate (h + 1) CounterSym.mark ++ [bitSym (u.val.testBit i.val)])).length =
        p_nat + 1 by rw [hplen]; omega,
      show (xs lo : ℕ) + 1 + ((encChunks h u xs₁ ++ ([CounterSym.bar] ++
          List.replicate (h + 1) CounterSym.mark ++ [bitSym (u.val.testBit i.val)])).length +
          (encWord h i ++ encChunks h u xs₂).length) = xs hi by rw [← hd_eq]; omega] at h1
    exact h1.symm
  obtain ⟨_, hex_enc, hbd⟩ := extract_after_encWord_boundary (xs hi).isLt hrem_eq
  have hwp : w[p] = bitSym (u.val.testBit i.val) := by
    have hg := congrArg (fun ls : List CounterSym => ls[h + 2]?) hex_hdr
    rw [List.getElem?_extract w (by omega), List.getElem?_append_right (by simp),
      List.length_append, List.length_singleton, List.length_replicate,
      show h + 2 - (1 + (h + 1)) = 0 by omega, List.getElem?_cons_zero] at hg
    exact getElem_eq_of_getElem?_eq rfl hg
  have hwq : w[q] = .hash ∨ w[q] = .bar := hbd.elim
    (fun ⟨_, hqi⟩ => by simpa [getElem_congr_val (i := q) hqi] using hhi)
    (fun ⟨_, _, hbar, _⟩ => .inr (getElem_eq_of_getElem?_eq rfl hbar))
  refine ⟨p, q, ?_, hwp, ⟨u.val.testBit i.val, hwp⟩, hwq, hex_enc⟩
  intro m' lo' hi' p' q' xs' hlo' hhi' hp' hq'
  simp only [isChildSpan, Formula.realize_and, Formula.realize_lt, Formula.realize_not,
    Formula.realize_or, Formula.realize_eq, Formula.realize_all, Formula.realize_imp,
    Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def, realize_isHeaderBit, realize_isHeaderBar,
    hlo', hhi', hp', hq']
  refine ⟨by dsimp only [p, p_nat, s]; omega, hp_lt_q, not_lt.2 hq_le_hi,
    ⟨s, u.val.testBit i.val, rfl, hex_hdr⟩, ?_, ?_⟩
  · rcases hbd with ⟨_, hqi⟩ | ⟨j, hlt_j, _, hex_hb⟩
    · exact .inl (Fin.ext hqi)
    · exact .inr ⟨by dsimp only [q]; omega,
        ⟨⟨q_nat + (h + 2), by omega⟩, u.val.testBit j.val, rfl, hex_hb⟩⟩
  · intro z ⟨hpz, hzq⟩ ⟨e, b', he_eq, hex_z⟩
    dsimp only [p, q] at hpz hzq
    exact no_headerBar_in_encWord hq_lt_w e.isLt hwq hex_enc (by omega) hzq he_eq hex_z

private theorem realize_hasBitOne (w : List CounterSym) {m : ℕ} (lo hi : Fin m)
    (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)) :
    (hasBitOne lo hi).Realize (fun i : Fin w.length => w[i]) xs V ↔
      ∃ k : Fin w.length, (xs lo : ℕ) < k ∧ (k : ℕ) < xs hi ∧ w[k] = .bit1 := by
  simp only [hasBitOne, Formula.realize_ex, Formula.realize_and, Formula.realize_lt,
    Formula.realize_letter, Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def]

private theorem exists_bit1_in_encWord_zero {w : List CounterSym} {u : Fin (Nat.twoTower 1)}
    {lo hi : Fin w.length} (hex : w.extract ((lo : ℕ) + 1) hi = encWord 0 u) :
    (∃ k : Fin w.length, (lo : ℕ) < k ∧ (k : ℕ) < hi ∧ w[k] = .bit1) ↔
      u.val.testBit 0 = true := by
  have hlen := congrArg List.length hex
  simp only [encWord, List.length_singleton, List.extract_eq_take_drop, List.length_take,
    List.length_drop] at hlen
  have hlt : (lo : ℕ) + 1 < hi := by omega
  have hpos : (lo : ℕ) + 1 < w.length := lt_of_lt_of_le hlt hi.isLt.le
  have hg := congrArg (fun ls : List CounterSym => ls[0]?) hex
  rw [List.getElem?_extract w (by omega), Nat.add_zero, encWord,
    List.getElem?_eq_getElem hpos, List.getElem?_cons_zero, Option.some.injEq] at hg
  constructor
  · rintro ⟨k, hk1, hk2, hwk⟩
    have hk' := getElem?_eq_of_getElem_eq (by omega : (k : ℕ) = (lo : ℕ) + 1) hwk
    rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at hk'
    rw [hk'] at hg
    cases hb : u.val.testBit 0 <;> simp [hb, bitSym] at hg ⊢
  · intro hu
    exact ⟨⟨(lo : ℕ) + 1, hpos⟩, by simp, by simp; omega, hg.trans (by rw [hu]; rfl)⟩

private theorem realize_eqFO :
    ∀ (k : ℕ) {w : List CounterSym} (u v : Fin (Nat.twoTower (k + 1)))
      {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) (xs : Fin m → Fin w.length)
      (V : Fin 0 → Set (Fin w.length)),
      (w[xs lo₁] = .hash ∨ ∃ b, w[xs lo₁] = bitSym b) →
      (w[xs hi₁] = .hash ∨ w[xs hi₁] = .bar) →
      (w[xs lo₂] = .hash ∨ ∃ b, w[xs lo₂] = bitSym b) →
      (w[xs hi₂] = .hash ∨ w[xs hi₂] = .bar) →
      w.extract ((xs lo₁ : ℕ) + 1) (xs hi₁) = encWord k u →
      w.extract ((xs lo₂ : ℕ) + 1) (xs hi₂) = encWord k v →
      ((eqFO k lo₁ hi₁ lo₂ hi₂).Realize (fun i : Fin w.length => w[i]) xs V ↔ u = v)
  | 0, w, u, v, m, lo₁, hi₁, lo₂, hi₂, xs, V, _, _, _, _, hex₁, hex₂ => by
    rw [eqFO_zero]
    simp only [Formula.realize_and, Formula.realize_imp, realize_hasBitOne,
      exists_bit1_in_encWord_zero hex₁, exists_bit1_in_encWord_zero hex₂]
    constructor
    · intro ⟨hf, hb⟩
      have heq : u.val.testBit 0 = v.val.testBit 0 := by
        cases hu : u.val.testBit 0 <;> cases hv : v.val.testBit 0 <;> simp_all
      by_contra hne
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne (n := 1) (u := ⟨u.val, u.isLt⟩)
        (v := ⟨v.val, v.isLt⟩) (by simpa [Fin.ext_iff] using hne)
      fin_cases i; exact hi heq
    · rintro rfl; exact ⟨id, id⟩
  | h + 1, w, u, v, m, lo₁, hi₁, lo₂, hi₂, xs, V, hlo₁, hhi₁, hlo₂, hhi₂, hex₁, hex₂ => by
    rw [eqFO_succ]
    simp only [Formula.realize_not, Formula.realize_ex, Formula.realize_and, Formula.realize_or,
      Formula.realize_letter]
    constructor
    · intro hnot
      by_contra hne
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne
        (u := (⟨u.val, u.isLt⟩ : Fin (2 ^ Nat.twoTower (h + 1))))
        (v := ⟨v.val, v.isLt⟩) (by simpa [Fin.ext_iff] using hne)
      obtain ⟨p₁, q₁, hsp₁, hwp₁, hp₁b, hwq₁, hexp₁⟩ := isChildSpan_complete hhi₁ hex₁ i (V := V)
      obtain ⟨p₂, q₂, hsp₂, hwp₂, hp₂b, hwq₂, hexp₂⟩ := isChildSpan_complete hhi₂ hex₂ i (V := V)
      let xs' : Fin (m + 4) → Fin w.length :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p₁) q₁) p₂) q₂
      have hp₁x : xs' (Fin.last m).castSucc.castSucc.castSucc = p₁ := by
        simp [xs', Fin.snoc_castSucc, Fin.snoc_last]
      have hq₁x : xs' (Fin.last (m + 1)).castSucc.castSucc = q₁ := by
        simp [xs', Fin.snoc_castSucc, Fin.snoc_last]
      have hp₂x : xs' (Fin.last (m + 2)).castSucc = p₂ := by
        simp [xs', Fin.snoc_castSucc, Fin.snoc_last]
      have hq₂x : xs' (Fin.last (m + 3)) = q₂ := by simp [xs', Fin.snoc_last]
      apply hnot
      refine ⟨p₁, q₁, p₂, q₂,
        hsp₁ _ _ _ _ xs' (by simp [xs', Fin.snoc_castSucc]) (by simp [xs', Fin.snoc_castSucc])
          hp₁x hq₁x,
        hsp₂ _ _ _ _ xs' (by simp [xs', Fin.snoc_castSucc]) (by simp [xs', Fin.snoc_castSucc])
          hp₂x hq₂x, ?_,
        (realize_eqFO h i i _ _ _ _ xs' V
          (.inr (by simpa [hp₁x] using hp₁b)) (by simpa [hq₁x] using hwq₁)
          (.inr (by simpa [hp₂x] using hp₂b)) (by simpa [hq₂x] using hwq₂)
          (by simpa [hp₁x, hq₁x] using hexp₁) (by simpa [hp₂x, hq₂x] using hexp₂)).2 rfl⟩
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hwp₁, hwp₂]
      cases hu : u.val.testBit i.val <;> cases hv : v.val.testBit i.val
      · exact absurd (hu.trans hv.symm) hi
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact absurd (hu.trans hv.symm) hi
    · rintro rfl ⟨p₁, q₁, p₂, q₂, hsp₁, hsp₂, hdiff, heq_sub⟩
      let xs' : Fin (m + 4) → Fin w.length :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p₁) q₁) p₂) q₂
      obtain ⟨i, hwp₁, hp₁b, hwq₁, hexp₁⟩ := isChildSpan_sound
        (by simpa [xs', Fin.snoc_castSucc] using hlo₁)
        (by simpa [xs', Fin.snoc_castSucc] using hhi₁)
        (by simpa [xs', Fin.snoc_castSucc] using hex₁) hsp₁
      obtain ⟨j, hwp₂, hp₂b, hwq₂, hexp₂⟩ := isChildSpan_sound
        (by simpa [xs', Fin.snoc_castSucc] using hlo₂)
        (by simpa [xs', Fin.snoc_castSucc] using hhi₂)
        (by simpa [xs', Fin.snoc_castSucc] using hex₂) hsp₂
      have hij : i = j :=
        (realize_eqFO h i j _ _ _ _ xs' V
          (.inr hp₁b) hwq₁ (.inr hp₂b) hwq₂ hexp₁ hexp₂).1 heq_sub
      subst hij
      have hwp₁' : w[p₁] = bitSym (u.val.testBit i.val) := by
        simpa [xs', Fin.snoc_castSucc, Fin.snoc_last] using hwp₁
      have hwp₂' : w[p₂] = bitSym (u.val.testBit i.val) := by
        simpa [xs', Fin.snoc_castSucc, Fin.snoc_last] using hwp₂
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hwp₁', hwp₂'] at hdiff
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)

/-- The explicit `O(k²)` `FO[<]` sentence `foCounterSentence k` accepts
`counterLeft k u ++ counterRight k v` if and only if `u = v`. -/
theorem mem_foCounterSentence_iff (k : ℕ) (u v : Fin (Nat.twoTower (k + 1))) :
    (counterLeft k u ++ counterRight k v) ∈ (foCounterSentence k).language ↔ u = v := by
  let w := counterLeft k u ++ counterRight k v
  have hw : w = [CounterSym.hash] ++ encWord k u ++ [CounterSym.hash] ++ encWord k v ++
      [CounterSym.hash] := by
    simp only [w, counterLeft, counterRight, List.append_assoc]
  have hlen : w.length = 3 + (encWord k u).length + (encWord k v).length := by
    rw [hw]; simp only [List.length_append, List.length_singleton]; omega
  let q₀ : Fin w.length := ⟨0, by omega⟩
  let q₁ : Fin w.length := ⟨1 + (encWord k u).length, by omega⟩
  let q₂ : Fin w.length := ⟨2 + (encWord k u).length + (encWord k v).length, by omega⟩
  have hwq₀ : w[q₀] = .hash := by
    have h1 : w[0]? = some .hash := by rw [hw]; simp
    exact getElem_eq_of_getElem?_eq (rfl : (q₀ : ℕ) = 0) h1
  have hwq₁ : w[q₁] = .hash := by
    have h1 : w[1 + (encWord k u).length]? = some .hash := by
      rw [hw, List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
        List.length_append, List.length_singleton, Nat.sub_self, List.cons_append,
        List.getElem?_cons_zero]
    exact getElem_eq_of_getElem?_eq (rfl : (q₁ : ℕ) = 1 + (encWord k u).length) h1
  have hwq₂ : w[q₂] = .hash := by
    have h1 : w[2 + (encWord k u).length + (encWord k v).length]? = some .hash := by
      have hlp : ([CounterSym.hash] ++ encWord k u ++ [CounterSym.hash] ++ encWord k v).length =
          2 + (encWord k u).length + (encWord k v).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [hw, List.getElem?_append_right (by omega), hlp, Nat.sub_self, List.getElem?_cons_zero]
    exact getElem_eq_of_getElem?_eq
      (rfl : (q₂ : ℕ) = 2 + (encWord k u).length + (encWord k v).length) h1
  have hex₁ : w.extract ((q₀ : ℕ) + 1) q₁ = encWord k u := by
    change w.extract 1 (1 + (encWord k u).length) = encWord k u
    rw [hw, List.append_assoc, List.append_assoc, List.append_assoc,
      show (1 : ℕ) = ([CounterSym.hash] : List CounterSym).length by rfl,
      extract_append_left_zero, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
      List.take_append_of_le_length le_rfl, List.take_length]
  have hex₂ : w.extract ((q₁ : ℕ) + 1) q₂ = encWord k v := by
    change w.extract (1 + (encWord k u).length + 1)
      (2 + (encWord k u).length + (encWord k v).length) = encWord k v
    have hpre : ([CounterSym.hash] ++ encWord k u ++ [CounterSym.hash]).length =
        1 + (encWord k u).length + 1 := by simp; omega
    rw [hw, show 1 + (encWord k u).length + 1 = ([CounterSym.hash] ++ encWord k u ++
        [CounterSym.hash]).length from hpre.symm,
      show 2 + (encWord k u).length + (encWord k v).length = ([CounterSym.hash] ++ encWord k u ++
        [CounterSym.hash]).length + (encWord k v).length by simp; omega,
      List.append_assoc, extract_append_left_zero, List.extract_eq_take_drop, List.drop_zero,
      Nat.sub_zero, List.take_append_of_le_length le_rfl, List.take_length]
  unfold foCounterSentence
  change (Formula.ex _ : Sentence CounterSym).Realize (fun i : Fin w.length => w[i])
    Fin.elim0 Fin.elim0 ↔ u = v
  simp only [Formula.realize_ex, Formula.realize_and, Formula.realize_first, Formula.realize_last,
    Formula.realize_lt, Formula.realize_letter, Formula.realize_all, Formula.realize_imp,
    Formula.realize_or, Formula.realize_eq, Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def]
  constructor
  · rintro ⟨p₀, p₁, p₂, hp₀, hp₂, -, -, hwp₀, hwp₁, hwp₂, hall, heq⟩
    have h0 : p₀ = q₀ := Fin.ext hp₀
    have h2 : p₂ = q₂ := Fin.ext (by dsimp only [q₂]; omega)
    have h1 : p₁ = q₁ := by
      rcases hall q₁ hwq₁ with hm | hm | hm
      · exact absurd (congrArg Fin.val hm) (by have := encWord_length_pos k u; simp [q₁]; omega)
      · exact hm.symm
      · exact absurd (congrArg Fin.val hm) (by have := encWord_length_pos k v; simp [q₁]; omega)
    subst h0 h1 h2
    exact (realize_eqFO k u v _ _ _ _ _ Fin.elim0
      (.inl hwp₀) (.inl hwp₁) (.inl hwp₁) (.inl hwp₂) hex₁ hex₂).1 heq
  · rintro rfl
    refine ⟨q₀, q₁, q₂, rfl, by simp [q₂]; omega, by simp [q₀, q₁],
      by have := encWord_length_pos k u; simp [q₁, q₂]; omega, hwq₀, hwq₁, hwq₂, ?_,
      (realize_eqFO k u u _ _ _ _ _ Fin.elim0
        (.inl hwq₀) (.inl hwq₁) (.inl hwq₁) (.inl hwq₂) hex₁ hex₂).2 rfl⟩
    intro z hzw
    rcases eq_or_ne (z : ℕ) 0 with hz0 | hz0
    · exact .inl (Fin.ext hz0)
    · rcases eq_or_ne (z : ℕ) (q₁ : ℕ) with hz1 | hz1
      · exact .inr (.inl (Fin.ext hz1))
      · rcases eq_or_ne (z : ℕ) (q₂ : ℕ) with hz2 | hz2
        · exact .inr (.inr (Fin.ext hz2))
        · exfalso
          have hzmem : CounterSym.hash ∈ w.extract z (z + 1) := by
            rw [List.extract_eq_singleton (getElem?_eq_of_getElem_eq rfl hzw)]; simp
          have hz_lt := z.isLt
          have hin : ∀ {a b : ℕ}, a ≤ z → (z : ℕ) < b → b ≤ w.length →
              w.extract a b = encWord k u → False := fun {a b} haz hzb _ hab => by
            have he := List.extract_extract w (a := a) (b := b) (c := (z : ℕ) - a)
              (d := (z : ℕ) - a + 1) (by omega)
            rw [show a + ((z : ℕ) - a) = z by omega,
              show a + ((z : ℕ) - a + 1) = z + 1 by omega, hab] at he
            exact hash_notMem_encWord k u ((List.extract_isInfix _ _ _).subset (he ▸ hzmem))
          by_cases hzu : (z : ℕ) < q₁
          · exact hin (by simp [q₀]; omega) hzu q₁.isLt.le hex₁
          · exact hin (by omega) (by dsimp only [q₂] at hz2 ⊢; omega) q₂.isLt.le hex₂

/-- The language of `foCounterSentence k` is `FO[<]`-definable. -/
theorem foDefinable_foCounter (k : ℕ) : FODefinable (foCounterSentence k).language :=
  ⟨foCounterSentence k, isFO_foCounterSentence k, rfl⟩

/-- Mathlib `wordLanguage` sentence whose language equals `(foCounterSentence k).language`. -/
theorem wordFO_foCounter_language (k : ℕ) :
    WordFO.language (foCounterSentence k).toWordFO = (foCounterSentence k).language :=
  Formula.language_toWordFO (isFO_foCounterSentence k)

/-- **First-order-to-NFA non-elementary lower bound:** every finite-state NFA recognizing
`(foCounterSentence k).language` has at least `Nat.twoTower (k + 1)` states. -/
theorem foCounterSentence_nfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (na : Cslib.Automata.NA.FinAcc Q CounterSym)
    (hna : Cslib.Automata.Acceptor.language na = (foCounterSentence k).language) :
    Nat.twoTower (k + 1) ≤ Fintype.card Q := by
  have h := Cslib.Automata.NA.FinAcc.card_le_of_foolingSet na (counterLeft k) (counterRight k)
    (fun i => hna ▸ (mem_foCounterSentence_iff k i i).2 rfl)
    (fun i j hij => .inl fun hm => hij ((mem_foCounterSentence_iff k i j).1 (hna ▸ hm)))
  simpa only [Fintype.card_fin] using h

/-- **First-order-to-DFA non-elementary lower bound:** every finite-state DFA recognizing
`(foCounterSentence k).language` has at least `Nat.twoTower (k + 1)` states. -/
theorem foCounterSentence_dfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (dfa : Cslib.Automata.DA.FinAcc Q CounterSym)
    (hdfa : Cslib.Automata.Acceptor.language dfa = (foCounterSentence k).language) :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  foCounterSentence_nfa_card_ge dfa.toNAFinAcc
    ((Cslib.Automata.DA.FinAcc.toNAFinAcc_language_eq).trans hdfa)

end FirstOrder

/-! ### Part C: Non-elementary state-complexity separation -/

section NonElementary

/-- A bounding function `f : ℕ → ℕ` is **elementary** (`IsElementaryBounded f`) if it is bounded
everywhere by a fixed-height iterated exponential `(2 ^ ·)^[H]` of a polynomial `C * (n + 1) ^ d`.
-/
@[expose] def IsElementaryBounded (f : ℕ → ℕ) : Prop :=
  ∃ H C d : ℕ, ∀ n : ℕ, f n ≤ (2 ^ ·)^[H] (C * (n + 1) ^ d)

private theorem two_mul_le_twoTower_of_two_le : ∀ {m : ℕ}, 2 ≤ m → 2 * m ≤ Nat.twoTower m
  | 2, _ => by decide
  | m + 1, hm => by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h]; decide
    · have ih := two_mul_le_twoTower_of_two_le (by omega : 2 ≤ m)
      have hpow : Nat.twoTower m + 2 ≤ 2 ^ Nat.twoTower m := by
        have hlt := Nat.lt_two_pow_self (n := Nat.twoTower m)
        have h2 : 4 ≤ Nat.twoTower m := by
          calc 4 = 2 * 2 := by decide
            _ ≤ 2 * m := by omega
            _ ≤ Nat.twoTower m := ih
        have h3 : 2 ^ Nat.twoTower m ≥ 2 ^ 4 := Nat.pow_le_pow_right Nat.two_pos h2
        have h4 : ∀ n, 4 ≤ n → n + 2 ≤ 2 ^ n := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => decide
          | succ n hn ihn => rw [pow_succ]; omega
        exact h4 _ h2
      rw [Nat.twoTower_succ]
      omega

private theorem iterate_two_pow_strictMono (H : ℕ) : StrictMono (2 ^ · : ℕ → ℕ)^[H] := by
  induction H with
  | zero => exact strictMono_id
  | succ H ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Nat.pow_lt_pow_right one_lt_two (ih hab)

private theorem exists_elem_lt_twoTower {f : ℕ → ℕ} (hf : IsElementaryBounded f)
    {size : ℕ → ℕ} {B : ℕ} (hsize : ∀ k, size k ≤ B * (k + 1) ^ 2) :
    ∃ k : ℕ, f (size k) < Nat.twoTower (k + 1) := by
  obtain ⟨H, C, d, hfH⟩ := hf
  let g : ℕ → ℕ := fun k => C * (B * (k + 1) ^ 2 + 1) ^ d
  have hpoly : Cslib.PolynomiallyBounded g := by
    refine Cslib.polynomiallyBounded_iff_le.mpr ⟨C * (B + 1) ^ d, 2 * d, fun k => ?_⟩
    have hsq : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    have hbase : B * (k + 1) ^ 2 + 1 ≤ (B + 1) * (k + 1) ^ 2 := by nlinarith
    calc C * (B * (k + 1) ^ 2 + 1) ^ d
        ≤ C * ((B + 1) * (k + 1) ^ 2) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d)
      _ = C * (B + 1) ^ d * (k + 1) ^ (2 * d) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (Cslib.PolynomiallyBounded.eventually_lt_two_pow hpoly)
  let M : ℕ := H + K₀ + 2
  let k : ℕ := Nat.twoTower M
  have hk_ge : K₀ ≤ k := le_trans (by omega : K₀ ≤ M) (Nat.lt_twoTower M).le
  have hgk : g k < 2 ^ k := hK₀ k hk_ge
  have hbound : C * (size k + 1) ^ d ≤ g k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (hsize k) 1) d)
  have hlt1 : f (size k) < (2 ^ ·)^[H + 1] k := by
    calc f (size k)
        ≤ (2 ^ ·)^[H] (C * (size k + 1) ^ d) := hfH (size k)
      _ ≤ (2 ^ ·)^[H] (g k) := (iterate_two_pow_strictMono H).monotone hbound
      _ < (2 ^ ·)^[H] (2 ^ k) := iterate_two_pow_strictMono H hgk
      _ = (2 ^ ·)^[H + 1] k := by rw [Function.iterate_succ_apply]
  have htower : (2 ^ ·)^[H + 1] k ≤ Nat.twoTower k := by
    have h1 := Nat.iterate_two_pow_le_twoTower (H + 1) k
    have hlog : Nat.logStar k = M := Nat.logStar_twoTower M
    have hle : H + 1 + Nat.logStar k ≤ k := by
      have hm2 : 2 * M ≤ Nat.twoTower M := two_mul_le_twoTower_of_two_le (by omega)
      omega
    exact h1.trans (Nat.twoTower_monotone hle)
  exact ⟨k, hlt1.trans_le (htower.trans (Nat.twoTower_lt_twoTower_succ k).le)⟩

/-- **Non-elementary `FO[<]`-to-automaton lower bound** ([Stockmeyer–Meyer][StockmeyerMeyer1973],
[Reinhardt][Reinhardt2002], [Frick–Grohe][FrickGrohe2004]): no elementary function of sentence size
bounds the minimum state count of NFAs (or DFAs) recognizing `FO[<]` sentences over `CounterSym`.
Both non-vacuity (a finite DFA recognizes `(foCounterSentence k).language`) and the lower bound for
every recognizing NFA hold unconditionally. -/
theorem not_isElementaryBounded_foCounter {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    ∃ k : ℕ, (foCounterSentence k).IsFO ∧
      (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : Cslib.Automata.DA.FinAcc Q₀ CounterSym),
        Cslib.Automata.Acceptor.language d = (foCounterSentence k).language) ∧
      ∀ (Q : Type*) [Fintype Q] (na : Cslib.Automata.NA.FinAcc Q CounterSym),
        Cslib.Automata.Acceptor.language na = (foCounterSentence k).language →
          f (foCounterSentence k).size < Fintype.card Q := by
  have hquad : ∀ k, (foCounterSentence k).size ≤ 550 * (k + 1) ^ 2 := fun k => by
    have hsq : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    exact (foCounterSentence_size_le k).trans (by nlinarith)
  obtain ⟨k, hk⟩ := exists_elem_lt_twoTower hf hquad
  have hreg : (foCounterSentence k).language.IsRegular :=
    (foDefinable_foCounter k).isStarFree.isRegular
  obtain ⟨Q₀, _, d, hd⟩ := Cslib.Language.IsRegular.iff_dfa.1 hreg
  have hfin : Fintype Q₀ := Fintype.ofFinite Q₀
  exact ⟨k, isFO_foCounterSentence k, ⟨Q₀, hfin, d, hd⟩, fun Q _ na hna =>
    lt_of_lt_of_le hk (foCounterSentence_nfa_card_ge na hna)⟩

/-- **Non-elementary star-free-to-automaton lower bound**: no elementary function of expression AST
size bounds the minimum state count of NFAs (or DFAs) recognizing star-free expressions over
`CounterSym`. -/
theorem not_isElementaryBounded_sfCounter {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    ∃ k : ℕ,
      (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : Cslib.Automata.DA.FinAcc Q₀ CounterSym),
        Cslib.Automata.Acceptor.language d = (sfCounterExpr k).matches') ∧
      ∀ (Q : Type*) [Fintype Q] (na : Cslib.Automata.NA.FinAcc Q CounterSym),
        Cslib.Automata.Acceptor.language na = (sfCounterExpr k).matches' →
          f (sfCounterExpr k).size < Fintype.card Q := by
  obtain ⟨k, hk⟩ := exists_elem_lt_twoTower hf sfCounterExpr_size_le
  obtain ⟨Q₀, _, d, hd⟩ :=
    Cslib.Language.IsRegular.iff_dfa.1 (sfCounterExpr k).isRegular_matches'
  have hfin : Fintype Q₀ := Fintype.ofFinite Q₀
  exact ⟨k, ⟨Q₀, hfin, d, hd⟩, fun Q _ na hna =>
    lt_of_lt_of_le hk (sfCounterExpr_nfa_card_ge na hna)⟩

end NonElementary

end Cslib.Logic.WordMSO
