/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.Circuit.Boolean.Comparison
import CslibFrontier.Computability.Circuit.Boolean.Equality
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Complexity.Composition
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFnPositions

/-!
# Sorted-list membership by binary search

Lexicographic order on bit strings, with index `0` most significant, and the circuit cost of
testing membership in a monotone table by binary search. The table is addressed by the binary
digits of its index. One step reads the candidate row once and compares it with the query, so `b`
steps on a table of length `2 ^ b` cost `b` row-reads plus `b` linear comparisons, not one read
per table entry.

This is the circuit half of the warm-up magnification argument in
[Atserias and Müller, Theorem 12][AtseriasMuller2025]: a small circuit for the bits of a
lex-sorted list yields a small circuit for membership, by binary search. The source counts
`⌈log t⌉ · n` calls to the bit circuit. Here the index is the string number in a power-of-two
table (sentinel rows fill the unused addresses), which is the same search with the index wired
from the comparison bits.

## Main definitions

* `Cslib.Circuits.Boolean.lexLE`: lexicographic order, index `0` most significant.
* `Cslib.Circuits.Boolean.lexMono`: a table is sorted by the unsigned index.
* `Cslib.Circuits.Boolean.search`: binary search on a monotone table.
* `Cslib.Circuits.Boolean.sortedMem`: the bit that says the query equals the row found.
* `Cslib.Circuits.Boolean.augment`: a real string with a leading `false`, below the sentinel.
* `Cslib.Circuits.Boolean.paddingEntry`: a power-of-two monotone extension of a finite set,
  real strings first and a strict sentinel after them.
* `Cslib.Circuits.Boolean.rowCost`: the gate cost of one binary-search step.

## Main results

* `Cslib.Circuits.Boolean.lexLE_iff`: `lexLE` is lexicographic order with index `0` most
  significant. `lexLE_refl`, `lexLE_trans`, `lexLE_total` and `lexLE_antisymm` say it is a total
  order. `lexLE_iff_binaryValue_ofFn_le` compares the rows' binary values, most significant bit
  first.
* `Cslib.Circuits.Boolean.complexity_lexLE_le`: one comparison costs `5 n + 1` gates.
* `Cslib.Circuits.Boolean.search_mem_iff`: binary search finds a row if and only if the query
  occurs.
* `Cslib.Circuits.Boolean.sortedMem_iff`: the membership bit is that same fact.
* `Cslib.Circuits.Boolean.complexity_sortedMem_le`: membership costs
  `(b + 2) * (complexity(entry) + 10 w + 8)` gates.
* `Cslib.Circuits.Boolean.paddingEntry_mono`, `Cslib.Circuits.Boolean.paddingEntry_mem_iff`:
  the padded table is monotone and its rows are the augmented members of the set.
* The interface of the definitions above: `augment_zero`, `augment_succ`, `paddingEntry_of_lt`
  and `paddingEntry_of_ge`.


## References

* [A. Atserias, M. Müller, *Simple general magnification of circuit lower bounds*,
  Theorem 12][AtseriasMuller2025]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {b n w : ℕ}

/-! ### Lexicographic order -/

/-- Reverse the bit order. `BitString.equivFin` reads index `0` as least significant, so the
reverse reads index `0` as most significant. -/
private def reverse {n : ℕ} (x : BitString n) : BitString n :=
  fun i => x (Fin.rev i)

/-- The lexicographic key: index `0` is the most significant bit. -/
private def lexKey {n : ℕ} (x : BitString n) : ℕ :=
  BitString.equivFin n (reverse x)

/-- The numeric key of a row is the most-significant-first value of its bits. -/
private lemma binaryValue_ofFn_eq_lexKey {n : ℕ} (x : BitString n) :
    BitString.binaryValue (List.ofFn x) = lexKey x := by
  change _ = (BitString.equivFin n (fun i => x i.rev)).val
  rw [← BitString.binaryValue_reverse_ofFn, ← Cslib.ForMathlib.List.reverse_ofFn,
    List.reverse_reverse]

/-- Lexicographic order on bit strings, index `0` most significant. -/
def lexLE {n : ℕ} (x y : BitString n) : Prop :=
  lexKey x ≤ lexKey y

@[no_expose] instance (n : ℕ) : DecidableRel (lexLE (n := n)) :=
  fun x y => inferInstanceAs (Decidable (lexKey x ≤ lexKey y))

/-- `lexLE` compares the most-significant-first binary values of two rows. -/
theorem lexLE_iff_binaryValue_ofFn_le {n : ℕ} {x y : BitString n} :
    lexLE x y ↔ BitString.binaryValue (List.ofFn x) ≤ BitString.binaryValue (List.ofFn y) := by
  rw [binaryValue_ofFn_eq_lexKey, binaryValue_ofFn_eq_lexKey]
  exact Iff.rfl

private lemma reverse_reverse {n : ℕ} (x : BitString n) : reverse (reverse x) = x := by
  funext i
  simp [reverse, Fin.rev_rev]

private lemma lexKey_injective {n : ℕ} : Function.Injective (lexKey (n := n)) := by
  intro x y h
  have hrev : reverse x = reverse y := (BitString.equivFin n).injective (Fin.ext h)
  simpa [reverse_reverse] using congrArg reverse hrev

private lemma lexKey_lt {n : ℕ} (x : BitString n) : lexKey x < 2 ^ n :=
  (BitString.equivFin n (reverse x)).isLt

private lemma lexKey_cons {n : ℕ} (a : Bool) (x : BitString n) :
    lexKey (Fin.cons a x : BitString (n + 1)) = a.toNat * 2 ^ n + lexKey x := by
  have hinit : Fin.init (reverse (Fin.cons a x : BitString (n + 1))) = reverse x := by
    funext i
    simp [Fin.init, reverse, Fin.rev_castSucc]
  simp [lexKey, BitString.val_equivFin_succ, hinit, reverse, add_comm]

/-- `lexLE` is lexicographic order on `n`-bit strings with index `0` most significant. -/
theorem lexLE_iff {n : ℕ} {x y : BitString n} :
    lexLE x y ↔ x = y ∨ ∃ i : Fin n, (∀ j < i, x j = y j) ∧ x i = false ∧ y i = true := by
  induction n with
  | zero => simp [lexLE, Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨a, x, rfl⟩ : ∃ (a : Bool) (x' : BitString n), x = Fin.cons a x' :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    obtain ⟨b, y, rfl⟩ : ∃ (b : Bool) (y' : BitString n), y = Fin.cons b y' :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    have hx := lexKey_lt x
    have hy := lexKey_lt y
    simp only [lexLE, lexKey_cons] at ih ⊢
    cases a <;> cases b <;>
      simp [ih, Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.cons_inj] <;>
      omega

/-- Lexicographic order is reflexive. -/
lemma lexLE_refl {n : ℕ} (x : BitString n) : lexLE x x :=
  le_rfl

/-- Lexicographic order is transitive. -/
lemma lexLE_trans {n : ℕ} {x y z : BitString n} (hxy : lexLE x y) (hyz : lexLE y z) : lexLE x z :=
  le_trans hxy hyz

/-- Lexicographic order is total. -/
lemma lexLE_total {n : ℕ} (x y : BitString n) : lexLE x y ∨ lexLE y x :=
  le_total (lexKey x) (lexKey y)

/-- Lexicographic order is antisymmetric. -/
lemma lexLE_antisymm {n : ℕ} {x y : BitString n} (hxy : lexLE x y) (hyx : lexLE y x) : x = y :=
  lexKey_injective (le_antisymm hxy hyx)

instance (n : ℕ) : IsTrans (BitString n) lexLE :=
  ⟨fun _ _ _ => lexLE_trans⟩

instance (n : ℕ) : Std.Antisymm (lexLE (n := n)) :=
  ⟨fun _ _ => lexLE_antisymm⟩

instance (n : ℕ) : Std.Total (lexLE (n := n)) :=
  ⟨lexLE_total⟩

private lemma val_update_true {b : ℕ} {j : BitString b} {k : Fin b} (hj : j k = false) :
    (BitString.equivFin b (Function.update j k true) : ℕ) =
      BitString.equivFin b j + 2 ^ (k : ℕ) := by
  simp only [BitString.val_equivFin_eq_sum]
  rw [show (2 : ℕ) ^ (k : ℕ) = ∑ i : Fin b, if i = k then 2 ^ (i : ℕ) else 0 by simp,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = k <;> simp [hi, hj]


/-- A real string, with a leading `false` so that it precedes the all-`true` sentinel. -/
@[expose] def augment {n : ℕ} (x : BitString n) : BitString (n + 1) :=
  Fin.cons false x

/-- The leading bit of an augmented string is `false`. -/
lemma augment_zero {n : ℕ} (x : BitString n) : augment x 0 = false :=
  Fin.cons_zero _ _

/-- The remaining bits of an augmented string are the original string. -/
lemma augment_succ {n : ℕ} (x : BitString n) (i : Fin n) :
    augment x i.succ = x i :=
  Fin.cons_succ _ _ _

private lemma lexKey_augment {n : ℕ} (x : BitString n) : lexKey (augment x) = lexKey x := by
  simp [augment, lexKey_cons]

private lemma lexLE_augment {n : ℕ} {x y : BitString n} :
    lexLE (augment x) (augment y) ↔ lexLE x y := by
  simp [lexLE, lexKey_augment]

private lemma augment_injective {n : ℕ} : Function.Injective (augment (n := n)) :=
  fun _ _ h => (Fin.cons_inj.mp h).2

private lemma augment_ne_sentinel {n : ℕ} (x : BitString n) : augment x ≠ fun _ => true := by
  intro h
  simpa [augment_zero] using congrFun h 0

/-- The all-`true` sentinel is strictly above every augmented real string. -/
private lemma lexLT_augment_sentinel {n : ℕ} (x : BitString n) :
    lexKey (augment x) < lexKey (fun _ : Fin (n + 1) => true) := by
  have hsent : (fun _ : Fin (n + 1) => true) = Fin.cons true (fun _ : Fin n => true) :=
    (Fin.cons_self_tail _).symm
  have hreal := lexKey_lt x
  rw [lexKey_augment, hsent, lexKey_cons]
  simp only [Bool.toNat_true, one_mul]
  omega

/-! ### Comparison circuits -/

/-- Feed `leCircuit` the bit-reversal of each half, so its numeric order is lexicographic order. -/
private def lexSelect (n : ℕ) : Fin (n + n) → Fin (n + n) :=
  Fin.append (fun i => Fin.castAdd n (Fin.rev i)) (fun i => Fin.natAdd n (Fin.rev i))

private lemma append_comp_lexSelect {n : ℕ} (x y : BitString n) :
    Fin.append x y ∘ lexSelect n = Fin.append (reverse x) (reverse y) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Function.comp_apply, lexSelect, Fin.append_left, Fin.append_right, reverse]


/-- One lexicographic comparison of two `n`-bit strings. -/
private def lexLeCircuit (n : ℕ) : Circuit signature (n + n) 1 :=
  (leCircuit n).comp (Circuit.wiring signature (lexSelect n))

@[simp] private theorem size_lexLeCircuit (n : ℕ) : (lexLeCircuit n).size = 5 * n + 1 := by
  simp [lexLeCircuit, size_leCircuit]

private theorem eval_lexLeCircuit {n : ℕ} (x y : BitString n) :
    (lexLeCircuit n).eval interpretation (Fin.append x y) =
      fun _ => decide (lexLE x y) := by
  simp only [lexLeCircuit, circuit_simps, append_comp_lexSelect, eval_leCircuit]
  funext i
  simp [lexLE, lexKey]

/-- Comparing the two halves of a `2 n`-bit input, lexicographically, costs `5 n + 1` gates. -/
theorem complexity_lexLE_le (n : ℕ) :
    complexity interpretation (single fun xy : BitString (n + n) =>
      decide (lexLE (BitString.fstBits xy) (BitString.sndBits xy))) ≤ 5 * n + 1 := by
  have hcomp : (lexLeCircuit n).Computes interpretation
      (single fun xy : BitString (n + n) =>
        decide (lexLE (BitString.fstBits xy) (BitString.sndBits xy))) := by
    rw [Circuit.computes_single_iff]
    intro xy
    have h := eval_lexLeCircuit (BitString.fstBits xy) (BitString.sndBits xy)
    simpa [BitString.append_fstBits_sndBits] using congrFun h 0
  exact (complexity_le_of_computes _ hcomp).trans (by simp [size_lexLeCircuit])

/-- `6 n + 1` gates test whether the two halves of a `2 n`-bit input are equal. -/
private lemma complexity_eqBits_le (n : ℕ) :
    complexity interpretation (single fun xy : BitString (n + n) =>
      decide (BitString.fstBits xy = BitString.sndBits xy)) ≤ 6 * n + 1 := by
  refine (complexity_le_of_computes (Formula.equalBits (Fin.castAdd n) (Fin.natAdd n)).toCircuit
    (Circuit.computes_single_iff.2 fun xy => ?_)).trans (by simp)
  rw [Formula.eval_toCircuit, Bool.eq_iff_iff, Formula.eval_equalBits_iff, decide_eq_true_iff]
  rfl


/-! ### Binary search on a monotone table -/

/-- A table is monotone when a larger unsigned index holds a lexicographically larger row. -/
@[expose] def lexMono {b w : ℕ} (entry : BitString b → BitString w) : Prop :=
  ∀ j j' : BitString b, (BitString.equivFin b j : ℕ) ≤ (BitString.equivFin b j' : ℕ) →
    lexLE (entry j) (entry j')

/-- Indices whose row is lexicographically at most the query. -/
private def feasible {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) :
    Finset (BitString b) :=
  Finset.univ.filter fun j => lexLE (entry j) x

private lemma mem_feasible {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    {j : BitString b} : j ∈ feasible entry x ↔ lexLE (entry j) x := by
  simp [feasible]

/-- Greatest unsigned index of a feasible row, or `0` when no row is at most the query. -/
private def searchTarget {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) : ℕ :=
  (feasible entry x).sup fun j => (BitString.equivFin b j : ℕ)

private lemma le_searchTarget {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    {j : BitString b} (h : lexLE (entry j) x) :
    (BitString.equivFin b j : ℕ) ≤ searchTarget entry x :=
  Finset.le_sup (f := fun j => (BitString.equivFin b j : ℕ)) (mem_feasible.2 h)

private lemma searchTarget_lt {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) :
    searchTarget entry x < 2 ^ b :=
  (Finset.sup_lt_iff (Nat.two_pow_pos b)).2 fun j _ => (BitString.equivFin b j).isLt

/-- A row above the query sits above the greatest feasible index, when its index is positive. -/
private lemma searchTarget_lt_val {b w : ℕ} {entry : BitString b → BitString w}
    (hmono : lexMono entry) {x : BitString w} {j : BitString b}
    (hj : 0 < (BitString.equivFin b j : ℕ)) (hp : ¬ lexLE (entry j) x) :
    searchTarget entry x < (BitString.equivFin b j : ℕ) :=
  (Finset.sup_lt_iff hj).2 fun j' hj' =>
    Nat.lt_of_not_le fun h => hp (lexLE_trans (hmono j j' h) (mem_feasible.1 hj'))

/-- Write the decision bit at position `k`. When that bit was clear, this keeps the candidate
whose row is at most the query and otherwise leaves the index unchanged. -/
private def stepBit {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b) (idx : BitString b)
    (x : BitString w) : BitString b :=
  Function.update idx k (decide (lexLE (entry (Function.update idx k true)) x))

/-- Decide bits `k - 1, …, 0`, high bit first. Bits already fixed stay fixed. -/
private def searchGo {b w : ℕ} (entry : BitString b → BitString w) : ℕ → BitString b →
    BitString w → BitString b
  | 0, idx, _ => idx
  | k + 1, idx, x =>
    if h : k < b then searchGo entry k (stepBit entry ⟨k, h⟩ idx x) x
    else searchGo entry k idx x

/-- One binary-search step replaces the index by the next prefix of the greatest feasible value. -/
private lemma stepBit_prefix {b w : ℕ} {entry : BitString b → BitString w}
    (hmono : lexMono entry) (x : BitString w) {k : ℕ} (hk : k < b) {idx : BitString b}
    (hidx : (BitString.equivFin b idx : ℕ) = searchTarget entry x / 2 ^ (k + 1) * 2 ^ (k + 1)) :
    (BitString.equivFin b (stepBit entry ⟨k, hk⟩ idx x) : ℕ) =
      searchTarget entry x / 2 ^ k * 2 ^ k := by
  have hbit : idx ⟨k, hk⟩ = false := by
    rw [← BitString.testBit_equivFin idx ⟨k, hk⟩, hidx]
    simp [Nat.testBit_mul_two_pow]
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  obtain ⟨m, hm⟩ : ∃ m, searchTarget entry x / 2 ^ k = m := ⟨_, rfl⟩
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hm] at hidx
  have hc : (BitString.equivFin b (Function.update idx ⟨k, hk⟩ true) : ℕ) =
      (2 * (m / 2) + 1) * 2 ^ k := by
    rw [val_update_true hbit, hidx]
    ring
  rw [hm]
  unfold stepBit
  by_cases hp : lexLE (entry (Function.update idx ⟨k, hk⟩ true)) x
  · have h := le_searchTarget hp
    rw [hc, ← Nat.le_div_iff_mul_le hP, hm] at h
    rw [decide_eq_true hp, hc, show 2 * (m / 2) + 1 = m by omega]
  · have h := searchTarget_lt_val hmono (by rw [hc]; positivity) hp
    rw [hc, ← Nat.div_lt_iff_lt_mul hP, hm] at h
    rw [decide_eq_false hp, Function.update_eq_self_iff.mpr hbit.symm, hidx, mul_comm (2 ^ k) 2,
      ← mul_assoc, Nat.div_mul_cancel (by omega : 2 ∣ m)]

private lemma searchGo_val {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) (k : ℕ) (hk : k ≤ b) (idx : BitString b)
    (hidx : (BitString.equivFin b idx : ℕ) = searchTarget entry x / 2 ^ k * 2 ^ k) :
    (BitString.equivFin b (searchGo entry k idx x) : ℕ) = searchTarget entry x := by
  induction k generalizing idx with
  | zero => simpa [searchGo] using hidx
  | succ k ih =>
    simpa [searchGo, show k < b from hk] using
      ih (Nat.le_of_succ_le hk) _ (stepBit_prefix hmono x hk hidx)

/-- Binary search from the zero index, high bit first. -/
def search {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) : BitString b :=
  searchGo entry b (fun _ => false) x

/-- On a monotone table, the row found equals the query if and only if the query occurs. -/
theorem search_mem_iff {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) : entry (search entry x) = x ↔ ∃ j, entry j = x := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨j, hj⟩ => ?_⟩
  have hf : lexLE (entry j) x := by rw [hj]; exact lexLE_refl x
  obtain ⟨jT, hjT, hT⟩ := Finset.exists_mem_eq_sup (feasible entry x) ⟨j, mem_feasible.2 hf⟩
    fun j => (BitString.equivFin b j : ℕ)
  have hs : (BitString.equivFin b (search entry x) : ℕ) = searchTarget entry x :=
    searchGo_val hmono x b le_rfl _ (by simp [Nat.div_eq_of_lt (searchTarget_lt entry x)])
  have hle : (BitString.equivFin b j : ℕ) ≤ BitString.equivFin b jT :=
    (le_searchTarget hf).trans_eq hT
  rw [(BitString.equivFin b).injective (Fin.ext (hs.trans hT) : _ = _)]
  exact lexLE_antisymm (mem_feasible.1 hjT) (by simpa [hj] using hmono j jT hle)

/-- Whether the row found by binary search equals the query. -/
def sortedMem {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) : Bool :=
  decide (entry (search entry x) = x)

/-- The membership bit is true exactly on rows of a monotone table. -/
theorem sortedMem_iff {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) : sortedMem entry x = true ↔ ∃ j, entry j = x := by
  rw [sortedMem, decide_eq_true_iff, search_mem_iff hmono]


/-! ### Power-of-two padding -/

/-- The sorted list of `s`, placed at the first addresses as augmented strings, and the all-`true`
sentinel afterwards. Augmentation keeps every real row strictly below the sentinel, so the table
stays monotone. -/
def paddingEntry {n b : ℕ} (s : Finset (BitString n)) (j : BitString b) : BitString (n + 1) :=
  if h : (BitString.equivFin b j : ℕ) < s.card then
    augment ((s.sort lexLE).get ⟨(BitString.equivFin b j : ℕ), by rw [Finset.length_sort]; exact h⟩)
  else
    fun _ => true

/-- Below the cardinality, the row is the augmented sorted element at that index. -/
theorem paddingEntry_of_lt {n b : ℕ} {s : Finset (BitString n)} {j : BitString b}
    (hj : (BitString.equivFin b j : ℕ) < s.card) :
    paddingEntry s j =
      augment ((s.sort lexLE).get
        ⟨(BitString.equivFin b j : ℕ), by rw [Finset.length_sort]; exact hj⟩) := by
  simp [paddingEntry, hj]

/-- At or past the cardinality, the row is the all-`true` sentinel. -/
theorem paddingEntry_of_ge {n b : ℕ} {s : Finset (BitString n)} {j : BitString b}
    (hj : s.card ≤ (BitString.equivFin b j : ℕ)) : paddingEntry s j = fun _ => true := by
  simp only [paddingEntry]
  rw [dite_eq_right (Nat.not_lt_of_ge hj)]

/-- Padding is monotone whether or not every element fits in `b` bits. -/
theorem paddingEntry_mono {n b : ℕ} (s : Finset (BitString n)) :
    lexMono (paddingEntry (b := b) s) := by
  intro j j' hle
  by_cases hj : (BitString.equivFin b j : ℕ) < s.card
  · by_cases hj' : (BitString.equivFin b j' : ℕ) < s.card
    · rw [paddingEntry_of_lt hj, paddingEntry_of_lt hj', lexLE_augment]
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact List.Pairwise.rel_get_of_lt (Finset.pairwise_sort s lexLE) (by
          rw [Fin.lt_def]
          exact hlt)
      · simp only [heq]
        exact lexLE_refl _
    · rw [paddingEntry_of_lt hj, paddingEntry_of_ge (Nat.le_of_not_lt hj')]
      exact le_of_lt (lexLT_augment_sentinel _)
  · rw [paddingEntry_of_ge (Nat.le_of_not_lt hj),
      paddingEntry_of_ge (le_trans (Nat.le_of_not_lt hj) hle)]
    exact lexLE_refl _

/-- A string occurs in `s` exactly when its augmentation is a row, once `s` fits in the table. -/
theorem paddingEntry_mem_iff {n b : ℕ} {s : Finset (BitString n)} (hcard : s.card ≤ 2 ^ b)
    (x : BitString n) : (∃ j, paddingEntry (b := b) s j = augment x) ↔ x ∈ s := by
  constructor
  · intro ⟨j, hj⟩
    have hlt : (BitString.equivFin b j : ℕ) < s.card := by
      by_contra hge
      exact augment_ne_sentinel x (hj.symm.trans (paddingEntry_of_ge (Nat.le_of_not_lt hge)))
    have hrow := paddingEntry_of_lt hlt
    have hx : (s.sort lexLE).get
        ⟨(BitString.equivFin b j : ℕ), by rw [Finset.length_sort]; exact hlt⟩ = x :=
      augment_injective (by rw [← hrow, hj])
    exact (Finset.mem_sort lexLE).mp (List.mem_iff_get.mpr ⟨_, hx⟩)
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_sort lexLE).mpr hx)
    have hlen : (i : ℕ) < s.card := by simpa [Finset.length_sort] using i.isLt
    refine ⟨(BitString.equivFin b).symm ⟨i, hlen.trans_le hcard⟩, ?_⟩
    rw [paddingEntry_of_lt (by simpa using hlen)]
    exact congrArg augment (by simpa using hi)


/-! ### Circuit cost -/

/-- One binary-search step, charged loosely enough for the exponent in Theorem 12: one row, one
comparison, and the constant gates that hardwire a bit. -/
@[expose] def rowCost (entryCost w : ℕ) : ℕ :=
  entryCost + 10 * w + 8

/-- Appending a wiring of the input to a function costs no more than the function. -/
private lemma complexity_append_wiring_le {n m p : ℕ} (f : BitString n → BitString m)
    (s : Fin p → Fin n) :
    complexity interpretation (fun z => Fin.append (f z) (z ∘ s)) ≤ complexity interpretation f :=
  (complexity_append_le _ _).trans_eq (by rw [complexity_wiring, add_zero])

/-- Prepending a wiring of the input to a function costs no more than the function. -/
private lemma complexity_wiring_append_le {n m p : ℕ} (s : Fin p → Fin n)
    (f : BitString n → BitString m) :
    complexity interpretation (fun z => Fin.append (z ∘ s) (f z)) ≤ complexity interpretation f :=
  (complexity_append_le _ _).trans_eq (by rw [complexity_wiring, zero_add])

/-- Feed bit `k` as the constant `true` and every other index bit from the low half of a word
whose first `w` bits are the query. -/
private def candSubst {b w : ℕ} (k : Fin b) : Fin b → Fin (w + b) ⊕ Bool :=
  fun i => if i = k then .inr true else .inl (Fin.natAdd w i)

private lemma substitute_candSubst {b w : ℕ} (k : Fin b) (z : BitString (w + b)) :
    substitute (candSubst (w := w) k) z = Function.update (BitString.sndBits z) k true := by
  funext i
  by_cases hi : i = k <;> simp [substitute, candSubst, hi]

/-- The decision bit of step `k`: the candidate row with bit `k` set is at most the query. -/
private def decBit {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b) :
    BitString (w + b) → BitString 1 :=
  (single fun xy : BitString (w + w) =>
      decide (lexLE (BitString.fstBits xy) (BitString.sndBits xy))) ∘
    fun z => Fin.append (entry (substitute (candSubst (w := w) k) z)) (z ∘ Fin.castAdd b)

/-- Binary-search step `k` on a word holding the query and the current index. -/
private def stepOn {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b)
    (z : BitString (w + b)) : BitString b :=
  Fin.append (z ∘ Fin.natAdd w) (decBit entry k z) ∘
    fun i => if i = k then Fin.natAdd b 0 else Fin.castAdd 1 i

private lemma stepOn_stepBit {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b)
    (z : BitString (w + b)) :
    stepOn entry k z = stepBit entry k (BitString.sndBits z) (BitString.fstBits z) := by
  funext i
  by_cases hi : i = k <;> simp [stepOn, stepBit, decBit, single, substitute_candSubst, hi]
  rfl

private lemma complexity_stepOn_le {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b) :
    complexity interpretation (stepOn entry k) ≤ rowCost (complexity interpretation entry) w := by
  have := complexity_substitute_le_two (candSubst (w := w) k)
  refine (complexity_wiring_comp_le _ _).trans ((complexity_wiring_append_le _ _).trans
    ((complexity_comp_le _ _).trans ((add_le_add
      ((complexity_append_wiring_le _ _).trans (complexity_comp_le _ _))
      (complexity_lexLE_le w)).trans ?_)))
  unfold rowCost
  omega

private lemma complexity_constFalse_le (w b : ℕ) :
    complexity interpretation (fun (_ : BitString w) (_ : Fin b) => false) ≤ 2 := by
  convert complexity_substitute_le_two (fun _ : Fin b => (Sum.inr false : Fin w ⊕ Bool)) using 2
  funext x i
  exact (substitute_inr rfl).symm

private lemma complexity_searchGo_le {b w : ℕ} (entry : BitString b → BitString w) (k : ℕ)
    (hk : k ≤ b) (idxF : BitString w → BitString b) :
    complexity interpretation (fun x => searchGo entry k (idxF x) x) ≤
      complexity interpretation idxF + k * rowCost (complexity interpretation entry) w := by
  induction k generalizing idxF with
  | zero => simp [searchGo]
  | succ k ih =>
    have hk' : k < b := hk
    have hc := complexity_comp_append_le (I := interpretation) idxF (stepOn entry ⟨k, hk'⟩)
    simp only [stepOn_stepBit, BitString.fstBits_append, BitString.sndBits_append] at hc
    have := complexity_stepOn_le entry ⟨k, hk'⟩
    simp only [searchGo, hk', ↓reduceDIte, Nat.succ_mul]
    refine (ih (Nat.le_of_succ_le hk) _).trans ((Nat.add_le_add_right hc _).trans ?_)
    omega

/-- The membership test on a word holding the query and the index: the row at the index equals
the query. -/
private def memCheck {b w : ℕ} (entry : BitString b → BitString w) :
    BitString (w + b) → BitString 1 :=
  (single fun xy : BitString (w + w) => decide (BitString.fstBits xy = BitString.sndBits xy)) ∘
    fun z => Fin.append (entry (z ∘ Fin.natAdd w)) (z ∘ Fin.castAdd b)

private lemma complexity_memCheck_le {b w : ℕ} (entry : BitString b → BitString w) :
    complexity interpretation (memCheck entry) ≤ complexity interpretation entry + (6 * w + 1) :=
  (complexity_comp_le _ _).trans (add_le_add
    ((complexity_append_wiring_le _ _).trans (complexity_comp_wiring_le _ _))
    (complexity_eqBits_le w))

/-- Membership in a table of length `2 ^ b` and width `w` costs `(b + 2)` times one row plus a
linear comparison. The index circuit is shared across the `b` steps. -/
theorem complexity_sortedMem_le {b w : ℕ} (entry : BitString b → BitString w) :
    complexity interpretation (single (sortedMem entry)) ≤
      (b + 2) * rowCost (complexity interpretation entry) w := by
  have h : complexity interpretation (single (sortedMem entry)) ≤
      complexity interpretation (fun x => search entry x) +
        complexity interpretation (memCheck entry) := by
    convert complexity_comp_append_le (I := interpretation) (fun x => search entry x)
      (memCheck entry) using 2
    funext x i
    simp [memCheck, sortedMem, single, Function.comp_def, eq_comm]
  refine h.trans ((add_le_add ((complexity_searchGo_le entry b le_rfl fun _ _ => false).trans
    (Nat.add_le_add_right (complexity_constFalse_le w b) _))
    (complexity_memCheck_le entry)).trans ?_)
  rw [Nat.add_mul]
  unfold rowCost
  omega

end Cslib.Circuits.Boolean
