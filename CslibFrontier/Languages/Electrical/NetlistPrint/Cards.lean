/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistPrint.Value

/-!
# Card-level netlist printing and reader round-trip

Formats individual netlist cards (`Cslib.Electrical.Text.cardWords`) and sequences of cards
(`Cslib.Electrical.Text.printCards`), characterizes valid printed words
(`Cslib.Electrical.Text.Card.Printable`, `Cslib.Electrical.Text.isWord_printValue`,
`Cslib.Electrical.Text.isWord_cardWords`), and proves that the reader parses printed cards back into
`Card` values (`Cslib.Electrical.Text.parse_printCards`) before name resolution.

## Main definitions

* `Cslib.Electrical.Text.cardWords`, `Cslib.Electrical.Text.printCards`.
* `Cslib.Electrical.Text.Card.Printable`.

## Main statements

* `Cslib.Electrical.Text.printValue_chars`, `Cslib.Electrical.Text.isWord_printValue`.
* `Cslib.Electrical.Text.isWord_cardWords`.
* `Cslib.Electrical.Text.parse_printCards`: the reader reads back printed cards before resolving
  their names.
-/

public section

namespace Cslib.Electrical.Text

/-- The words of a card. -/
@[expose] def cardWords : Card → List (List Char)
  | .element name nodes v ac => name :: nodes ++
      (if isSource (name.headD 'x').toLower then [['d', 'c']] else []) ++
      printValue v :: if ac then [['a', 'c']] else []
  | .probeV p q => [".probe".toList, ['v'], p, q]
  | .probeI n => [".probe".toList, ['i'], n]

/-- The text of a list of cards: a title line, a line per card, and `.end`. -/
@[expose] def printCards (cs : List Card) : List Char :=
  line [".title".toList, "netlist".toList] ++ cs.flatMap (fun c => line (cardWords c)) ++
    line [".end".toList]

section RoundTrip

/-! ### Cards -/

/-- Whether the printer writes a card in a form that the reader reads back: well-formed names
and nodes, a supported element letter with its number of nodes, an input port only on a
source, and a decimal value. -/
@[expose] def Card.Printable : Card → Prop
  | .element name nodes v ac => ∃ c rest, name = c :: rest ∧ isName name = true ∧
      arity c.toLower = nodes.length ∧ nodes.length ≠ 0 ∧ (∀ n ∈ nodes, isNodeName n = true) ∧
      isDecimal v = true ∧ (ac = true → isSource c.toLower = true)
  | .probeV p q => isNodeName p = true ∧ isNodeName q = true
  | .probeI n => isName n = true


/-- Every node name is a valid netlist word. -/
theorem isWord_of_isNodeName {w : List Char} (h : isNodeName w = true) : IsWord w :=
  isWord_of_name (Bool.and_eq_true _ _ ▸ h).1

/-- The text of a value consists of digits, `-` and `e`. -/
theorem printValue_chars {q : ℚ} :
    ∀ c ∈ printValue q, c.isDigit = true ∨ c = '-' ∨ c = 'e' := by
  intro c hc
  unfold printValue at hc
  have hint : ∀ a : ℤ, ∀ c ∈ Int.toDecimal a, c.isDigit = true ∨ c = '-' ∨ c = 'e' := by
    intro a c hc
    unfold Int.toDecimal at hc
    split_ifs at hc
    · simp only [List.mem_cons] at hc
      rcases hc with h | hc
      · exact .inr (.inl h)
      · exact .inl (Nat.isDigit_of_mem_toDecimal hc)
    · exact .inl (Nat.isDigit_of_mem_toDecimal hc)
  split_ifs at hc
  · exact hint _ c hc
  · split at hc
    · rw [List.mem_append, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact hint _ c hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h
        · exact .inr (.inr h)
        · exact .inr (.inl h)
      · exact .inl (Nat.isDigit_of_mem_toDecimal hc)
    · simp at hc

private theorem printValue_ne_nil {q : ℚ} (hq : isDecimal q = true) : printValue q ≠ [] := by
  intro h
  have := value?_printValue hq
  rw [h] at this
  simp [value?, sign, digits] at this

/-- The text of a decimal value is a word. -/
theorem isWord_printValue {q : ℚ} (hq : isDecimal q = true) : IsWord (printValue q) := by
  refine ⟨printValue_ne_nil hq, fun c hc => ?_⟩
  rcases printValue_chars c hc with h | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [isBlank, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro rfl <;> simp_all
    · rintro rfl; simp at h
  · decide
  · decide

/-- Every word emitted by `cardWords` for a printable card is a valid netlist word. -/
theorem isWord_cardWords {c : Card} (hc : c.Printable) : ∀ w ∈ cardWords c, IsWord w := by
  cases c with
  | element name nodes v ac =>
    obtain ⟨c, rest, rfl, hn, -, -, hnodes, hv, -⟩ := hc
    intro w hw
    simp only [cardWords, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | ((hw | hw) | rfl | hw)
    · exact isWord_of_name hn
    · exact isWord_of_isNodeName (hnodes w hw)
    · split_ifs at hw
      · simp only [List.mem_singleton] at hw; subst hw
        exact isWord_lit (by simp) (by decide)
      · simp at hw
    · exact isWord_printValue hv
    · split_ifs at hw
      · simp only [List.mem_singleton] at hw; subst hw
        exact isWord_lit (by simp) (by decide)
      · simp at hw
  | probeV p q =>
    intro w hw
    simp only [cardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact isWord_lit (by simp) (by decide)
    · exact isWord_lit (by simp) (by decide)
    · exact isWord_of_isNodeName hc.1
    · exact isWord_of_isNodeName hc.2
  | probeI n =>
    intro w hw
    simp only [cardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact isWord_lit (by simp) (by decide)
    · exact isWord_lit (by simp) (by decide)
    · exact isWord_of_name hc

/-- Element letters with nonzero arity are neither comment `*` nor directive `.`. -/
theorem arity_ne_zero {c : Char} (h : arity c ≠ 0) :
    c ≠ '*' ∧ c ≠ '.' := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact h (by decide)

private theorem elementCard_cardWords {name : List Char} {nodes : List (List Char)} {v : ℚ}
    {ac : Bool}
    (h : (Card.element name nodes v ac).Printable) :
    elementCard name ((cardWords (.element name nodes v ac)).tail) =
      .ok (.element name nodes v ac) := by
  obtain ⟨c, rest, rfl, hn, har, hne, hnodes, hv, hac⟩ := h
  have hnodes' : nodes.all isNodeName = true := List.all_eq_true.2 hnodes
  simp only [cardWords, List.cons_append, List.tail_cons, List.headD_cons, elementCard, har,
    List.append_assoc, List.take_left' rfl, List.drop_left' rfl, hne, hn, hnodes',
    bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hs : isSource c.toLower = true
  · have hdc : (List.map Char.toLower ['d', 'c'] == "dc".toList) = true := by decide
    simp only [hs, ↓reduceIte, List.singleton_append, sourceSpec, sourceValue, lower, hdc,
      value?_printValue hv]
    cases ac <;> rfl
  · have hac' : ac = false := by cases ac <;> simp_all
    subst hac'
    simp only [hs, Bool.false_eq_true, ↓reduceIte, List.nil_append, value?_printValue hv]

private theorem cards_cardWords {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    cards ((cs.map fun c => [' '].intercalate (cardWords c)) ++
      [' '].intercalate [".end".toList] :: [[]]) = .ok cs :=
  readCards_print fun c hc => by
    have hw := isWord_cardWords (hcs c hc)
    replace hc := hcs c hc
    cases c with
    | element name nodes v ac =>
      have hcard := elementCard_cardWords hc
      obtain ⟨d, rest, rfl, -, har, hne, -⟩ := hc
      have ha : arity d.toLower ≠ 0 := har ▸ hne
      have hdot : d.toLower ≠ '.' := (arity_ne_zero ha).2
      have hd : d ≠ '.' := by rintro rfl; exact ha (by decide)
      refine ⟨d :: rest, _, rfl, hw, ?_, ?_, ?_⟩
      · rintro ⟨⟩; exact ha (by decide)
      · intro h; exact hdot (List.cons.inj h).1
      · have hp : (lower (d :: rest) == ".probe".toList) = false := by simp [lower, hdot]
        simp only [cardOf, hp, List.head?_cons, beq_iff_eq, Option.some.injEq, hd,
          Bool.false_eq_true, ↓reduceIte]
        exact hcard
    | probeV p q =>
      refine ⟨".probe".toList, _, rfl, hw, by decide, by decide, ?_⟩
      simp +decide [cardOf, probeCard, hc.1, hc.2]
    | probeI n =>
      have hn : isName n = true := hc
      refine ⟨".probe".toList, _, rfl, hw, by decide, by decide, ?_⟩
      simp +decide [cardOf, probeCard, hn]

private theorem lines_printCards {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    lines (printCards cs) = [' '].intercalate [".title".toList, "netlist".toList] ::
      ((cs.map fun c => [' '].intercalate (cardWords c)) ++
        [' '].intercalate [".end".toList] :: [[]]) := by
  simpa [printCards, List.flatMap_map, Function.comp_def] using
    lines_netlistText (rows := cs.map cardWords)
      (by simpa using fun c hc => isWord_cardWords (hcs c hc))

/-- **The reader reads back the printed cards**, before resolving their names. -/
theorem parse_printCards {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    parse (String.ofList (printCards cs)) = resolve cs := by
  rw [parse, String.toList_ofList, lines_printCards hcs, List.tail_cons]
  simp only [cards_cardWords hcs]

end RoundTrip

end Cslib.Electrical.Text
