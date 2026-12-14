/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Data.List.Append

/-!
# Cross-serial dependencies as an internal contextual grammar

Cross-serial dependencies of the form `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}` are a standard
non-context-free syntactic benchmark in the literature on Marcus contextual grammars and natural
languages ([Marcus][Marcus1997]; [Ehrenfeucht, Păun and
Rozenberg][EhrenfeuchtPaunRozenberg1997]).

Working directly in the contextual-grammar framework of `ContextualGrammar` (without claiming a
specific numbered grammar or theorem locator from the paywalled Handbook chapters), this module
defines a two-rule regular-selector contextual grammar `Cslib.ContextualGrammar.crossSerial` over
an arbitrary alphabet `T` and four symbols `a, b, c, d : T`:

* **Axiom:** `[a, b, c, d]`.
* **Rule 1:** selector `{[a]} * ({[b]} * {[b]}∗) * {[c]}` (`a b⁺ c`) with context `(a, c)`.
* **Rule 2:** selector `{[b]} * ({[c]} * {[c]}∗) * {[d]}` (`b c⁺ d`) with context `(b, d)`.

Both selectors are regular (`hasSelectorFamily_crossSerial_isRegular`), and in internal mode the
grammar generates `Cslib.Language.crossSerial a b c d` unconditionally—without any distinctness
assumption on `a, b, c, d` (`language_crossSerial_internal`). By contrast, its external language
collapses to `{[a, b, c, d]}` whenever `b ≠ c ∨ (a ≠ b ∧ c ≠ d)`
(`language_crossSerial_external_eq_singleton_iff`), and is strictly smaller than its internal
language exactly when the four symbols are not all equal
(`language_crossSerial_external_lt_internal_iff`). Finally, the language is regular if and
only if all four symbols coincide (`Cslib.Language.isRegular_crossSerial_iff`), showing that
internal contextual grammars with regular selectors strictly go beyond regular languages.

## Main definitions

* `Cslib.Language.crossSerial`: the cross-serial dependency language
  `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}`.
* `Cslib.ContextualGrammar.crossSerial`: the two-rule regular-selector contextual grammar
  generating `Cslib.Language.crossSerial` in internal mode.

## Main results

* `Cslib.Language.reverse_crossSerial`: reversing `crossSerial a b c d` yields
  `crossSerial d c b a`.
* `Cslib.ContextualGrammar.hasSelectorFamily_crossSerial_isRegular`: every selector of
  `ContextualGrammar.crossSerial` is regular.
* `Cslib.ContextualGrammar.language_crossSerial_internal`: the internal language of
  `ContextualGrammar.crossSerial a b c d` equals `Language.crossSerial a b c d`.
* `Cslib.ContextualGrammar.isContextualLanguage_crossSerial`: `Language.crossSerial a b c d` is an
  internal contextual language with regular selectors.
* `Cslib.ContextualGrammar.language_crossSerial_reverse`: reversing the language of
  `ContextualGrammar.crossSerial a b c d` equals the language of `crossSerial d c b a` in either
  mode.
* `Cslib.ContextualGrammar.language_crossSerial_external_eq_singleton_iff`: exact characterization
  of when the external language collapses to the single axiom `[a, b, c, d]`.
* `Cslib.ContextualGrammar.language_crossSerial_external_lt_internal_iff`: exact
  characterization of strict separation between external and internal modes on `crossSerial`.
* `Cslib.Language.isRegular_crossSerial_iff`: `Language.crossSerial a b c d` is regular iff
  `a = b ∧ b = c ∧ c = d`.

## References

* [S. Marcus, *Contextual Grammars and Natural Languages*][Marcus1997]
* [A. Ehrenfeucht, G. Păun and G. Rozenberg, *Contextual Grammars and Formal
  Languages*][EhrenfeuchtPaunRozenberg1997]
-/

public section

namespace Cslib

open scoped Computability

private theorem mem_kstar_replicate_iff {T : Type*} (m : ℕ) (x : T) (w : List T) :
    w ∈ ({List.replicate m x}∗ : _root_.Language T) ↔ ∃ k : ℕ, w = List.replicate (m * k) x := by
  rw [_root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => simp
    | cons u us ih =>
      rw [List.flatten_cons, hL u List.mem_cons_self,
        ih fun v hv => hL v (List.mem_cons_of_mem _ hv), List.length_cons, Nat.mul_succ,
        Nat.add_comm, List.replicate_add]
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k (List.replicate m x), ?_, fun _ hu => (List.mem_replicate.mp hu).2⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, Nat.mul_succ, Nat.add_comm,
        List.replicate_add]

namespace Language

variable {T : Type*}

/-- The cross-serial dependency language `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}`. -/
@[expose] def crossSerial (a b c d : T) : _root_.Language T :=
  {w | ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧
    w = List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d}

/-- Reversing `crossSerial a b c d` reverses the four symbols. -/
theorem reverse_crossSerial (a b c d : T) :
    (crossSerial a b c d).reverse = crossSerial d c b a := by
  ext w
  constructor
  · rintro ⟨n, m, hn, hm, hrev⟩
    refine ⟨m, n, hm, hn, ?_⟩
    have h := congrArg List.reverse hrev
    simpa [List.append_assoc] using h
  · rintro ⟨m, n, hm, hn, rfl⟩
    refine ⟨n, m, hn, hm, ?_⟩
    simp [List.append_assoc]

private theorem not_isRegular_crossSerial_of_ne_left {a b c d : T} (hab : a ≠ b) :
    ¬ (crossSerial a b c d).IsRegular :=
  IsRegular.not_of_distinguishing
    (fun n => List.replicate (n + 1) a) (fun n => [b] ++ List.replicate (n + 1) c ++ [d])
    (fun k => ⟨k + 1, 1, by omega, by omega, by simp [List.append_assoc]⟩)
    (fun k j hkj ⟨n, m, _, hm, hword⟩ => by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [List.replicate_succ (n := m') (a := b)] at hword
      have hsplit :
          List.replicate (j + 1) a ++ b :: (List.replicate (k + 1) c ++ [d]) =
            List.replicate n a ++
              b :: (List.replicate m' b ++ List.replicate n c ++ List.replicate (m' + 1) d) := by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using hword
      obtain ⟨hx, hz⟩ := (List.append_cons_inj_of_notMem_prefix
        (by simp [hab.symm]) (by simp [hab.symm])).mp hsplit
      have h1 := congrArg List.length hx
      have h2 := congrArg List.length hz
      simp only [List.length_append, List.length_replicate, List.length_singleton] at h1 h2
      omega)

private theorem not_isRegular_crossSerial_two {a c : T} (hac : a ≠ c) :
    ¬ (crossSerial a a c c).IsRegular :=
  IsRegular.not_of_distinguishing
    (fun n => List.replicate (n + 2) a) (fun n => List.replicate (n + 2) c)
    (fun k => ⟨k + 1, 1, by omega, by omega, by simp [List.replicate_succ', List.append_assoc]⟩)
    (fun k j hkj ⟨n, m, hn, hm, hword⟩ => by
      have hword' : List.replicate (j + 2) a ++ List.replicate (k + 2) c =
          List.replicate (n + m) a ++ List.replicate (n + m) c := by
        simpa [← List.replicate_add, List.append_assoc] using hword
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n + m by omega)
      rw [List.replicate_succ (n := k + 1) (a := c),
        show List.replicate (n + m) c = c :: List.replicate r c by rw [hr, List.replicate_succ]]
        at hword'
      obtain ⟨hx, hz⟩ := (List.append_cons_inj_of_notMem_prefix
        (by simp [hac.symm]) (by simp [hac.symm])).mp hword'
      have h1 := congrArg List.length hx
      have h2 := congrArg List.length hz
      simp only [List.length_replicate] at h1 h2
      omega)

/-- The cross-serial dependency language `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}` is regular if and only if
all four symbols are equal. -/
theorem isRegular_crossSerial_iff (a b c d : T) :
    (crossSerial a b c d).IsRegular ↔ a = b ∧ b = c ∧ c = d := by
  constructor
  · intro hreg
    by_cases hab : a = b
    · by_cases hcd : c = d
      · by_cases hbc : b = c
        · exact ⟨hab, hbc, hcd⟩
        · subst hab hcd
          exact absurd hreg (not_isRegular_crossSerial_two hbc)
      · have hrev : (crossSerial d c b a).IsRegular := by
          rw [← reverse_crossSerial]
          exact Cslib.Language.IsRegular.reverse hreg
        exact absurd hrev (not_isRegular_crossSerial_of_ne_left (Ne.symm hcd))
    · exact absurd hreg (not_isRegular_crossSerial_of_ne_left hab)
  · rintro ⟨rfl, rfl, rfl⟩
    have heq : crossSerial a a a a = {[a, a, a, a]} * {[a, a]}∗ := by
      ext w
      rw [_root_.Language.mem_mul]
      constructor
      · rintro ⟨n, m, hn, hm, rfl⟩
        refine ⟨[a, a, a, a], rfl, List.replicate (2 * (n + m - 2)) a,
          (mem_kstar_replicate_iff 2 a _).mpr ⟨n + m - 2, rfl⟩, ?_⟩
        change List.replicate 4 a ++ List.replicate (2 * (n + m - 2)) a = _
        simp only [← List.replicate_add, show 4 + 2 * (n + m - 2) = n + m + n + m by omega]
      · rintro ⟨_, hu, v, hv, rfl⟩
        have hu' : _ = [a, a, a, a] := hu
        subst hu'
        obtain ⟨k, rfl⟩ := (mem_kstar_replicate_iff 2 a v).mp hv
        refine ⟨k + 1, 1, by omega, by omega, ?_⟩
        change List.replicate 4 a ++ List.replicate (2 * k) a = _
        simp only [← List.replicate_add, show 4 + 2 * k = k + 1 + 1 + (k + 1) + 1 by omega]
    rw [heq]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.singleton _)
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _))

end Language

namespace ContextualGrammar

variable {T : Type*}

/-- A two-rule regular-selector contextual grammar for cross-serial dependencies, formalized
directly in the framework of [Marcus][Marcus1997] and [Ehrenfeucht, Păun and
Rozenberg][EhrenfeuchtPaunRozenberg1997] (without claiming a specific numbered grammar from the
paywalled chapters): axiom `[a, b, c, d]`, rule 1 with selector `a b⁺ c` and context `(a, c)`,
and rule 2 with selector `b c⁺ d` and context `(b, d)`. -/
@[expose] def crossSerial (a b c d : T) : ContextualGrammar T where
  axioms := [[a, b, c, d]]
  rules :=
    [ ⟨{[a]} * ({[b]} * {[b]}∗) * {[c]}, ⟨[a], [c]⟩⟩,
      ⟨{[b]} * ({[c]} * {[c]}∗) * {[d]}, ⟨[b], [d]⟩⟩ ]

/-- Every rule selector of `ContextualGrammar.crossSerial` is regular. -/
theorem hasSelectorFamily_crossSerial_isRegular (a b c d : T) :
    (crossSerial a b c d).HasSelectorFamily _root_.Language.IsRegular := by
  intro r hr
  simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char _)
        (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char _)
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))))
      (Cslib.Language.IsRegular.char _)

private theorem mem_selector_iff (x y z : T) (w : List T) :
    w ∈ ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T) ↔
      ∃ k : ℕ, w = [x] ++ List.replicate (k + 1) y ++ [z] := by
  constructor
  · rintro ⟨_, ⟨_, hx, _, ⟨_, hy, w₂, hw₂, rfl⟩, rfl⟩, _, hz, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_kstar_replicate_iff 1 y w₂).mp hw₂
    refine ⟨k, ?_⟩
    rw [show _ = [x] from hx, show _ = [y] from hy, show _ = [z] from hz]
    simp [List.replicate_succ]
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨[x], rfl, _, ⟨[y], rfl, List.replicate k y,
      (mem_kstar_replicate_iff 1 y _).mpr ⟨k, by simp⟩, rfl⟩, rfl⟩, [z], rfl, by
        simp [List.replicate_succ]⟩

private theorem dupAt_eq_of_le {w : List T} {i j : ℕ} {x : T} (hij : i ≤ j) (hj : j ≤ w.length)
    (h : ∀ t (ht : t < w.length), i ≤ t → t < j → w[t] = x) :
    w.take i ++ [x] ++ w.drop i = w.take j ++ [x] ++ w.drop j := by
  have hmid : (w.drop i).take (j - i) = List.replicate (j - i) x := by
    refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
    simp only [List.length_take, List.length_drop] at ht
    simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    exact h (i + t) (by omega) (by omega) (by omega)
  have h1 : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    conv_lhs => rw [← List.take_append_drop i w]
    rw [List.take_append, List.take_of_length_le (by simp; omega),
      List.length_take, Nat.min_eq_left (by omega)]
  have h2 : w.drop i = (w.drop i).take (j - i) ++ w.drop j := by
    conv_lhs => rw [← List.take_append_drop (j - i) (w.drop i)]
    rw [List.drop_drop, Nat.add_sub_cancel' hij]
  rw [h1, h2, hmid]
  simp [List.append_assoc, List.replicate_succ, ← List.replicate_succ']

private theorem getElem_four_blocks (a b c d : T) (n₁ m₁ n₂ m₂ t : ℕ)
    (ht : t < (List.replicate n₁ a ++ List.replicate m₁ b ++ List.replicate n₂ c ++
      List.replicate m₂ d).length) :
    (List.replicate n₁ a ++ List.replicate m₁ b ++ List.replicate n₂ c ++
      List.replicate m₂ d)[t] =
      if t < n₁ then a else if t < n₁ + m₁ then b else if t < n₁ + m₁ + n₂ then c else d := by
  simp only [List.getElem_append, List.length_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> first | rfl | omega

private theorem crossSerial_rule1_closed {a b c d : T} {p s : List T} {k n m : ℕ}
    (heq : p ++ [a] ++ List.replicate (k + 1) b ++ [c] ++ s =
      List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d) :
    p ++ [a, a] ++ List.replicate (k + 1) b ++ [c, c] ++ s =
      List.replicate (n + 1) a ++ List.replicate m b ++ List.replicate (n + 1) c ++
        List.replicate m d := by
  let w := List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d
  let w' := List.replicate n a ++ List.replicate m b ++ List.replicate (n + 1) c ++
    List.replicate m d
  let i := p.length
  let j := p.length + 1 + (k + 1)
  have hlen : i + 1 + (k + 1) + 1 + s.length = n + m + n + m := by
    have h := congrArg List.length heq
    simpa only [i, List.length_append, List.length_singleton, List.length_replicate] using h
  have hwl : w.length = n + m + n + m := by simp only [w, List.length_append, List.length_replicate]
  have hat (t : ℕ) (ht : t < w.length) (hi : i ≤ t) (hj' : t ≤ j) :
      (if t < n then a else if t < n + m then b else if t < n + m + n then c else d) =
        if t = i then a else if t < j then b else c := by
    rw [← getElem_four_blocks a b c d n m n m t ht, List.getElem_of_eq heq.symm]
    simp only [i, j, List.getElem_append, List.length_append, List.length_singleton,
      List.length_replicate, List.getElem_singleton, List.getElem_replicate]
    split_ifs <;> first | rfl | omega
  have hwi := hat i (by omega) le_rfl (by omega)
  have hwi1 := hat (i + 1) (by omega) (by omega) (by omega)
  have hwj1 := hat (j - 1) (by omega) (by omega) (by omega)
  have hwj := hat j (by omega) (by omega) le_rfl
  simp only [↓reduceIte, show i + 1 ≠ i by omega, show i + 1 < j by omega,
    show j - 1 ≠ i by omega, show j - 1 < j by omega, show j ≠ i by omega, lt_irrefl]
    at hwi hwi1 hwj1 hwj
  have hstep_c : w.take j ++ [c] ++ w.drop j = w' := by
    have hbase : w.take (n + m) ++ [c] ++ w.drop (n + m) = w' := by
      simp [w, w', List.append_assoc, List.take_append, List.drop_append, List.replicate_succ]
    rw [← hbase]
    rcases le_total j (n + m) with hle | hle
    · refine dupAt_eq_of_le hle (by omega) fun t ht ht1 ht2 => ?_
      rw [getElem_four_blocks]
      grind
    · refine (dupAt_eq_of_le hle (by omega) fun t ht ht1 ht2 => ?_).symm
      rw [getElem_four_blocks]
      grind
  have hstep_a : w'.take i ++ [a] ++ w'.drop i =
      List.replicate (n + 1) a ++ List.replicate m b ++ List.replicate (n + 1) c ++
        List.replicate m d := by
    rw [← dupAt_eq_of_le (Nat.zero_le i) (by simp [w']; omega) fun t ht _ ht2 => ?_]
    · simp [w', List.replicate_succ]
    · rw [getElem_four_blocks]
      grind
  have h_ins_c : w.take j ++ [c] ++ w.drop j =
      p ++ [a] ++ List.replicate (k + 1) b ++ [c, c] ++ s := by
    have hlj : (p ++ [a] ++ List.replicate (k + 1) b).length = j := by
      simp only [j, List.length_append, List.length_singleton, List.length_replicate]
    rw [show w = (p ++ [a] ++ List.replicate (k + 1) b) ++ ([c] ++ s) by
        simpa [w, List.append_assoc] using heq.symm,
      List.take_left' hlj, List.drop_left' hlj]
    simp [List.append_assoc]
  rw [← hstep_a, ← hstep_c, h_ins_c,
    show p ++ [a] ++ List.replicate (k + 1) b ++ [c, c] ++ s =
      p ++ ([a] ++ List.replicate (k + 1) b ++ [c, c] ++ s) by simp [List.append_assoc],
    List.take_left, List.drop_left]
  simp [List.append_assoc]

/-- The internal language of `ContextualGrammar.crossSerial a b c d` equals
`Language.crossSerial a b c d`, with no distinctness hypotheses on `a, b, c, d`. -/
theorem language_crossSerial_internal (a b c d : T) :
    (crossSerial a b c d).language .internal = Cslib.Language.crossSerial a b c d := by
  ext w
  constructor
  · intro hw
    refine (crossSerial a b c d).language_ind (fun ax hax => ?_) (fun u v _ hstep ih => ?_) hw
    · simp only [crossSerial, List.mem_singleton] at hax
      exact ⟨1, 1, Nat.le_refl 1, Nat.le_refl 1, by simp [hax]⟩
    · obtain ⟨n, m, hn, hm, rfl⟩ := ih
      obtain ⟨p, x, s, hu, r, hr, hsel, rfl⟩ := (crossSerial a b c d).internalStep_iff.mp hstep
      simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨k, rfl⟩ := (mem_selector_iff a b c x).mp hsel
        refine ⟨n + 1, m, by omega, hm, ?_⟩
        have hstep1 := crossSerial_rule1_closed (by simpa [List.append_assoc] using hu.symm)
        simpa [WordContext.adjoin, List.append_assoc] using hstep1
      · obtain ⟨k, rfl⟩ := (mem_selector_iff b c d x).mp hsel
        refine ⟨n, m + 1, hn, by omega, ?_⟩
        have hrev : s.reverse ++ [d] ++ List.replicate (k + 1) c ++ [b] ++ p.reverse =
            List.replicate m d ++ List.replicate n c ++ List.replicate m b ++
              List.replicate n a := by
          have h := congrArg List.reverse hu.symm
          simpa [List.append_assoc] using h
        have hclosed := crossSerial_rule1_closed hrev
        have hback := congrArg List.reverse hclosed
        simpa [WordContext.adjoin, List.append_assoc] using hback
  · rintro ⟨n, m, hn, hm, rfl⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hn hm
    have hstepN : ∀ r : ℕ,
        List.replicate (r + 1) a ++ [b] ++ List.replicate (r + 1) c ++ [d] ∈
          (crossSerial a b c d).language .internal := by
      intro r
      induction r with
      | zero => exact mem_language_of_mem_axioms (crossSerial a b c d) (by simp [crossSerial])
      | succ r ih =>
        refine mem_language_of_step (crossSerial a b c d) ih
          ((crossSerial a b c d).internalStep_iff.mpr
            ⟨List.replicate r a, [a, b, c], List.replicate r c ++ [d], ?_,
              ⟨{[a]} * ({[b]} * {[b]}∗) * {[c]}, ⟨[a], [c]⟩⟩, by simp [crossSerial],
              (mem_selector_iff a b c _).mpr ⟨0, rfl⟩, ?_⟩)
        · rw [List.replicate_succ' (a := a), List.replicate_succ (a := c)]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
        · rw [List.replicate_succ' (n := r + 1) (a := a), List.replicate_succ' (n := r) (a := a),
            List.replicate_succ (n := r + 1) (a := c), List.replicate_succ (n := r) (a := c)]
          simp only [WordContext.adjoin, List.cons_append, List.nil_append, List.append_assoc]
    induction m' with
    | zero => simpa using hstepN n'
    | succ r ih =>
      refine mem_language_of_step (crossSerial a b c d) ih
        ((crossSerial a b c d).internalStep_iff.mpr
          ⟨List.replicate (n' + 1) a ++ List.replicate r b,
            [b] ++ List.replicate (n' + 1) c ++ [d], List.replicate r d, ?_,
            ⟨{[b]} * ({[c]} * {[c]}∗) * {[d]}, ⟨[b], [d]⟩⟩, by simp [crossSerial],
            (mem_selector_iff b c d _).mpr ⟨n', rfl⟩, ?_⟩)
      · rw [List.replicate_succ' (a := b), List.replicate_succ (a := d)]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      · rw [List.replicate_succ' (n := r + 1) (a := b), List.replicate_succ' (n := r) (a := b),
          List.replicate_succ (n := r + 1) (a := d), List.replicate_succ (n := r) (a := d)]
        simp only [WordContext.adjoin, List.cons_append, List.nil_append, List.append_assoc]

/-- Reversing the language of `ContextualGrammar.crossSerial a b c d` yields the language of
`ContextualGrammar.crossSerial d c b a`, in either derivation mode. -/
theorem language_crossSerial_reverse (a b c d : T) (m : ContextualMode) :
    ((crossSerial a b c d).language m).reverse = (crossSerial d c b a).language m := by
  rw [← language_reverse]
  have hsing (u : T) : ({[u]} : _root_.Language T).reverse = {[u]} := by
    ext w
    simp
  have hrev_sel (x y z : T) :
      ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T).reverse =
        {[z]} * ({[y]} * {[y]}∗) * {[x]} := by
    simp only [_root_.Language.reverse_mul, _root_.Language.reverse_kstar, hsing,
      _root_.Language.mul_self_kstar_comm, mul_assoc]
  have hrules (r : ContextualRule T) :
      r ∈ (crossSerial a b c d).reverse.rules ↔ r ∈ (crossSerial d c b a).rules := by
    simp [ContextualGrammar.reverse, crossSerial, ContextualRule.reverse, WordContext.reverse,
      hrev_sel, or_comm]
  have hstep_ext :
      (crossSerial a b c d).reverse.ExternalStep = (crossSerial d c b a).ExternalStep := by
    funext u v
    exact propext (exists_congr fun r => and_congr (hrules r) Iff.rfl)
  have hstep : (crossSerial a b c d).reverse.Step m = (crossSerial d c b a).Step m := by
    cases m with
    | external => exact hstep_ext
    | internal =>
      funext u v
      simp only [Step, InternalStep, hstep_ext]
  ext w
  simp only [language, Derives, hstep]
  simp [ContextualGrammar.reverse, crossSerial]

/-- `Language.crossSerial a b c d` is an internal contextual language with regular selectors. -/
theorem isContextualLanguage_crossSerial (a b c d : T) :
    IsContextualLanguage .internal _root_.Language.IsRegular (Cslib.Language.crossSerial a b c d) :=
  ⟨crossSerial a b c d, hasSelectorFamily_crossSerial_isRegular a b c d,
    language_crossSerial_internal a b c d⟩

private theorem crossSerial_axiom_externalStep_iff (a b c d : T) :
    (∃ v, (crossSerial a b c d).ExternalStep [a, b, c, d] v) ↔ b = c ∧ (a = b ∨ c = d) := by
  constructor
  · rintro ⟨v, r, hr, hsel, -⟩
    simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      · obtain ⟨k, hk⟩ := (mem_selector_iff _ _ _ [a, b, c, d]).mp hsel
        have hk1 : k = 1 := by
          have hlen := congrArg List.length hk
          simp only [List.length_cons, List.length_nil, List.length_append,
            List.length_replicate] at hlen
          omega
        subst hk1
        simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
          List.cons.injEq, and_true, true_and] at hk
        tauto
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨[a, a, a, a, d, d], ⟨{[a]} * ({[a]} * {[a]}∗) * {[d]}, ⟨[a], [d]⟩⟩,
        by simp [crossSerial], (mem_selector_iff a a d _).mpr ⟨1, rfl⟩, rfl⟩
    · refine ⟨[a, a, b, b, b, b], ⟨{[a]} * ({[b]} * {[b]}∗) * {[b]}, ⟨[a], [b]⟩⟩,
        by simp [crossSerial], (mem_selector_iff a b b _).mpr ⟨1, rfl⟩, rfl⟩

/-- The external language of `ContextualGrammar.crossSerial a b c d` collapses to the single axiom
`{[a, b, c, d]}` if and only if `b ≠ c ∨ (a ≠ b ∧ c ≠ d)`. -/
theorem language_crossSerial_external_eq_singleton_iff (a b c d : T) :
    (crossSerial a b c d).language .external = {[a, b, c, d]} ↔ b ≠ c ∨ (a ≠ b ∧ c ≠ d) := by
  have hnot : (b ≠ c ∨ (a ≠ b ∧ c ≠ d)) ↔ ¬ (b = c ∧ (a = b ∨ c = d)) := by tauto
  rw [hnot, ← crossSerial_axiom_externalStep_iff]
  constructor
  · rintro heq ⟨v, hstep⟩
    have hv : v ∈ ({[a, b, c, d]} : _root_.Language T) := by
      rw [← heq]
      exact mem_language_of_step (crossSerial a b c d)
        (mem_language_of_mem_axioms (crossSerial a b c d) (by simp [crossSerial])) hstep
    have hveq : v = [a, b, c, d] := hv
    obtain ⟨r, hr, -, hvr⟩ := hstep
    simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      · have hlen := congrArg List.length (hveq.symm.trans hvr)
        simp [WordContext.adjoin] at hlen
  · intro hno
    ext w
    constructor
    · intro hw
      refine (crossSerial a b c d).language_ind (fun ax hax => ?_) (fun u v _ hstep ih => ?_) hw
      · simpa [crossSerial] using hax
      · have hu : u = [a, b, c, d] := ih
        subst hu
        exact absurd ⟨v, hstep⟩ hno
    · intro hw
      have hweq : w = [a, b, c, d] := hw
      subst hweq
      exact mem_language_of_mem_axioms (crossSerial a b c d) (by simp [crossSerial])

/-- On `ContextualGrammar.crossSerial a b c d`, external mode generates a strictly smaller
language than internal mode if and only if the four symbols are not all equal. -/
theorem language_crossSerial_external_lt_internal_iff (a b c d : T) :
    (crossSerial a b c d).language .external < (crossSerial a b c d).language .internal ↔
      ¬ (a = b ∧ b = c ∧ c = d) := by
  classical
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨_, hnot⟩ ⟨rfl, rfl, rfl⟩
    apply hnot
    rw [language_crossSerial_internal]
    rintro w ⟨n, m, hn, hm, rfl⟩
    have hpow (k) : List.replicate (2 * k + 4) a ∈ (crossSerial a a a a).language .external := by
      induction k with
      | zero => exact mem_language_of_mem_axioms (crossSerial a a a a) (by simp [crossSerial])
      | succ k ih =>
        refine mem_language_of_step (crossSerial a a a a) ih
          ⟨⟨{[a]} * ({[a]} * {[a]}∗) * {[a]}, ⟨[a], [a]⟩⟩, by simp [crossSerial],
            (mem_selector_iff a a a _).mpr ⟨2 * k + 1, by
              rw [show 2 * k + 4 = 1 + (2 * k + 1 + 1) + 1 by omega]
              simp only [List.replicate_add, List.replicate_one]⟩,
            by rw [show 2 * (k + 1) + 4 = 1 + (2 * k + 4) + 1 by omega]
               simp only [WordContext.adjoin, List.replicate_add, List.replicate_one]⟩
    have hw_eq : List.replicate n a ++ List.replicate m a ++
        List.replicate n a ++ List.replicate m a = List.replicate (2 * (n + m - 2) + 4) a := by
      simp only [← List.replicate_add, show n + m + n + m = 2 * (n + m - 2) + 4 by omega]
    exact hw_eq ▸ hpow (n + m - 2)
  · intro hne
    refine ⟨external_language_le_internal (crossSerial a b c d), fun hsub => ?_⟩
    by_cases hsing : b ≠ c ∨ (a ≠ b ∧ c ≠ d)
    · have hbad : [a, a, b, c, c, d] ∈ ({[a, b, c, d]} : _root_.Language T) := by
        rw [← (language_crossSerial_external_eq_singleton_iff a b c d).mpr hsing]
        exact hsub ((language_crossSerial_internal a b c d).symm ▸ ⟨2, 1, by omega, by omega, rfl⟩)
      exact absurd (show [a, a, b, c, c, d] = [a, b, c, d] from hbad) (by simp)
    · have hnot_aaad {x y : T} (hxy : x ≠ y) :
          ¬ (crossSerial x x x y).language .internal ≤
              (crossSerial x x x y).language .external := by
        intro hle
        have hmem : [x, x, x, x, x, y] ∈ (crossSerial x x x y).language .external :=
          hle ((language_crossSerial_internal x x x y).symm ▸ ⟨2, 1, by omega, by omega, rfl⟩)
        have hinv := (crossSerial x x x y).language_ind
          (P := fun w => (w.count y = 1 ∧ w = [x, x, x, y]) ∨ 2 ≤ w.count y)
          (fun ax hax => Or.inl ⟨by simp [show ax = [x, x, x, y] by simpa [crossSerial] using hax,
            hxy], by simpa [crossSerial] using hax⟩)
          (fun u v _ hstep ih => by
            obtain ⟨r, hr, hsel, rfl⟩ := hstep
            simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · obtain ⟨k, rfl⟩ := (mem_selector_iff x x x u).mp hsel
              simp only [List.count_append, List.count_singleton, List.count_replicate,
                beq_iff_eq, hxy, ↓reduceIte] at ih
              omega
            · simp only [WordContext.adjoin, List.count_append, List.count_singleton,
                beq_self_eq_true, ↓reduceIte]
              omega) hmem
        simp [hxy] at hinv
      obtain ⟨rfl, rfl | rfl⟩ : b = c ∧ (a = b ∨ c = d) := by tauto
      · exact hnot_aaad (fun h => hne ⟨rfl, rfl, h⟩) hsub
      · refine hnot_aaad (fun h => hne ⟨h.symm, rfl, rfl⟩) fun w hw => ?_
        rw [← language_crossSerial_reverse a b b b] at hw ⊢
        exact hsub hw

end ContextualGrammar

end Cslib
