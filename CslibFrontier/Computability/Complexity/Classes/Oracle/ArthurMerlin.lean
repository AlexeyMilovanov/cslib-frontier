/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# Relativized Arthur–Merlin games and `coNP^A ⊄ AM^A`

This module relativizes two-message public-coin Arthur–Merlin proof systems (`Cslib.Complexity.AM`
[Babai1985] [BabaiMoran1988]) on the canonical oracle multi-tape Turing machine model by replacing
`ComputableInPolyTime` with `ComputableInPolyTimeWithOracle A` while keeping the exact two-thirds
public-coin verifier predicate `Cslib.Complexity.IsArthurMerlinVerifier`
(`Cslib.Complexity.AMWithOracle`). Every `NP^A` language (zero random bits) and every `BPP^A`
language (zero witness bits) belongs to `AM^A`
(`Cslib.Complexity.NPWithOracle_subset_AMWithOracle`,
`Cslib.Complexity.BPPWithOracle_subset_AMWithOracle`).

It also constructs an oracle `A` relative to which `coNP^A` is not contained in two-message
public-coin `AM^A` (`Cslib.Complexity.exists_coNPWithOracle_not_subset_AMWithOracle`), by
diagonalizing `(unaryLengthLanguage A)ᶜ ∈ coNP^A` against all clocked polynomial-time oracle
verifiers (`Cslib.Complexity.ClockedOracleMachine`) with coin and reply length polynomials via
`Cslib.Complexity.exists_forall_of_blocks`:
* Choose a fresh stage length `n` with `4 * T < 2 ^ n`, where `T` is the verifier's clock on
  `(1ⁿ, r ++ y)` and the partial oracle `S` has no words of length `n`.
* If fewer than `2 / 3` of the `2 ^ R` coin strings `r` admit an accepting reply `y` against `S`,
  keep `S` unchanged and freeze blocks up to `max n T`; then `1ⁿ ∈ (unaryLengthLanguage A)ᶜ` yet
  completeness `< 2 / 3` fails.
* Otherwise at least `2 / 3` of the coin strings `r` lie in `Good`, admitting an accepting reply
  `wit r` against `S`. Each `(r, wit r)` makes at most `T` queries, so double-counting pairs
  `(r ∈ Good, u ∈ {0, 1}ⁿ)` finds an `n`-bit word `w₀` queried by fewer than `1 / 4` of all
  `2 ^ R` coin strings. Inserting `w₀` into `A` and freezing up to `max n T` puts
  `1ⁿ ∉ (unaryLengthLanguage A)ᶜ`, while at least `2 / 3 - 1 / 4 = 5 / 12 > 1 / 3` of the coin
  strings still accept via `wit r`, defeating soundness.

This separation applies to two-message public-coin `AM^A`; unbounded-round `coNP^A ⊄ IP^A` is not
formalized here.

## Main definitions

* `Cslib.Complexity.AMWithOracle`: two-message public-coin Arthur–Merlin proof systems relative to
  an oracle language.

## Main results

* `Cslib.Complexity.AM_subset_AMWithOracle`, `Cslib.Complexity.AMWithOracle_eq_AM`,
  `Cslib.Complexity.AMWithOracle_empty`: unrelativized inclusion, polynomial-time oracle lowness,
  and empty-oracle recovery.
* `Cslib.Complexity.NPWithOracle_subset_AMWithOracle`,
  `Cslib.Complexity.BPPWithOracle_subset_AMWithOracle`: `NP^A ⊆ AM^A` and `BPP^A ⊆ AM^A`.
* `Cslib.Complexity.exists_compl_unaryLengthLanguage_notMem_AMWithOracle`,
  `Cslib.Complexity.exists_coNPWithOracle_not_subset_AMWithOracle`: for some oracle `A`,
  `(unaryLengthLanguage A)ᶜ ∉ AM^A` and hence `coNP^A ⊄ AM^A`.

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### `AM` relative to an oracle -/

/-- The Arthur–Merlin class `AM` relative to an oracle language `A`, with respect to the instance
encoding `enc`: Arthur flips `p(|enc a|)` public random bits `r`, Merlin replies with `q(|enc a|)`
witness bits `y`, and a deterministic polynomial-time oracle verifier `V^A(a, r ++ y)` accepts with
completeness `≥ 2 / 3` and soundness `≤ 1 / 3` [Babai1985] [BabaiMoran1988]. -/
@[expose]
def AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      IsArthurMerlinVerifier enc p q V L}

/-- Unrelativized `AM` lies inside `AM` relative to every oracle. -/
theorem AM_subset_AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    AM enc ⊆ AMWithOracle A enc := fun _ ⟨p, q, V, hV, hL⟩ =>
  ⟨p, q, V, hV.computableInPolyTimeWithOracle A, hL⟩

/-- An oracle in `P` adds nothing to `AM`. -/
theorem AMWithOracle_eq_AM (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    AMWithOracle A enc = AM enc :=
  Set.Subset.antisymm
    (fun _ ⟨p, q, V, hV, hL⟩ => ⟨p, q, V, hV.computableInPolyTime hA, hL⟩)
    (AM_subset_AMWithOracle A enc)

/-- `AM` relative to the empty oracle is `AM`. -/
@[simp]
theorem AMWithOracle_empty (enc : α ↪ List Bool) :
    AMWithOracle ∅ enc = AM enc :=
  AMWithOracle_eq_AM empty_mem_P enc

/-- **`NP^A ⊆ AM^A`**: an `NP^A` verifier is an Arthur–Merlin verifier that flips zero coins. -/
theorem NPWithOracle_subset_AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NPWithOracle A enc ⊆ AMWithOracle A enc := by
  intro L hL
  obtain ⟨q, V, hV, hL⟩ := mem_NPWithOracle.1 hL
  refine ⟨0, q, V, hV, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨w, hwl, hVw⟩ := (hL a).mp ha
    have hg : ∀ r : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool,
        ∃ y : Fin (q.eval (enc a).length) → Bool,
          V (a, List.ofFn r ++ List.ofFn y) = true := fun r => by
      refine ⟨BitString.ofList _ w, ?_⟩
      rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn r).length = 0),
        List.nil_append, BitString.ofFn_ofList hwl, hVw]
    rw [filter_true_of_mem fun r _ => hg r]
    simp
  · have hg : ∀ r : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool,
        ∀ y : Fin (q.eval (enc a).length) → Bool,
          V (a, List.ofFn r ++ List.ofFn y) = false := fun r y => by
      rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn r).length = 0), List.nil_append]
      by_contra hVy
      exact ha ((hL a).mpr ⟨List.ofFn y, List.length_ofFn, Bool.eq_true_of_not_eq_false hVy⟩)
    rw [filter_true_of_mem fun r _ => hg r]
    simp

/-- **`BPP^A ⊆ AM^A`**: a bounded-error oracle decider is an Arthur–Merlin verifier reading an
empty Merlin reply. -/
theorem BPPWithOracle_subset_AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPPWithOracle A enc ⊆ AMWithOracle A enc := by
  rintro L ⟨p, V, hV, hL⟩
  have hnil (a : α) (y : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool) :
      List.ofFn y = [] :=
    List.eq_nil_of_length_eq_zero (by simp)
  refine ⟨p, 0, V, hV, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 := (hL a).1 ha
    dsimp only [BoundedErrorAt] at h1
    refine h1.trans (Nat.mul_le_mul_left 3 (card_le_card fun r hr => ?_))
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨fun _ => false, by simpa only [hnil, List.append_nil] using hr⟩
  · have h2 := (hL a).2 ha
    dsimp only [BoundedErrorAt] at h2
    refine h2.trans (Nat.mul_le_mul_left 3 (card_le_card fun r hr => ?_))
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    intro y
    simpa only [hnil, List.append_nil] using hr

/-! ### Stage diagonalization separating `coNP^A` from `AM^A` -/

/-- The clocked verifier run of `(M, p, q)` on `(1ⁿ, r ++ y)`. -/
private def amRun (i : ClockedOracleMachine × Polynomial ℕ × Polynomial ℕ) (n : ℕ)
    (r : Fin (i.2.1.eval n) → Bool) (y : Fin (i.2.2.eval n) → Bool) : WordQueryComp Unit Bool :=
  i.1.accept (encProd encBits encBits (List.replicate n true, List.ofFn r ++ List.ofFn y))

/-- Double-counting lemma: if each `r ∈ Good` queries at most `K` words and `4 * K < 2 ^ n`,
some `n`-bit word `List.ofFn u₀` is queried by fewer than `(2 ^ R) / 4` members of `Good`. -/
private theorem exists_unpopular_word {R n K : ℕ} (Good : Finset (Fin R → Bool))
    (qList : (Fin R → Bool) → List (List Bool))
    (hq_len : ∀ r ∈ Good, (qList r).length ≤ K)
    (hK : 4 * K < 2 ^ n) :
    ∃ u₀ : Fin n → Bool,
      4 * (Good.filter (fun r => List.ofFn u₀ ∈ qList r)).card < 2 ^ R := by
  classical
  have hcard_r (r : Fin R → Bool) (hr : r ∈ Good) :
      (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card ≤ K :=
    (card_le_card_of_injOn List.ofFn (fun _ hu => List.mem_toFinset.mpr (mem_filter.mp hu).2)
      (fun _ _ _ _ h => List.ofFn_injective h)).trans
      ((List.toFinset_card_le _).trans (hq_len r hr))
  refine (exists_lt_of_sum_lt (s := univ) ?_).imp fun _ h => h.2
  calc ∑ u : Fin n → Bool, 4 * (Good.filter (fun r => List.ofFn u ∈ qList r)).card
      = 4 * ∑ r ∈ Good, (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card := by
        simp only [← mul_sum, card_filter]
        rw [sum_comm]
    _ ≤ 4 * (Good.card * K) := Nat.mul_le_mul_left 4 ((sum_le_sum hcard_r).trans_eq (by simp))
    _ ≤ 4 * K * 2 ^ R := by
        rw [Nat.mul_right_comm, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right K (by simpa using card_le_univ Good))
    _ < 2 ^ n * 2 ^ R := Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos R)
    _ = ∑ _u : Fin n → Bool, 2 ^ R := by simp

open Classical in
/-- One stage defeats a clocked oracle verifier `(M, p, q)` claiming to decide
`(unaryLengthLanguage B)ᶜ` on `1ⁿ`. The oracle keeps from block `n` the words of length `n`. -/
private theorem exists_am_stage (i : ClockedOracleMachine × Polynomial ℕ × Polynomial ℕ)
    (b : ℕ → Set (List Bool)) (m : ℕ) (hb : ∀ k, m < k → b k = ∅) :
    ∃ (m' : ℕ) (b' : ℕ → Set (List Bool)), (∀ k, m' < k → b' k = ∅) ∧
      (∀ k ≤ m, b' k = b k) ∧
      ∀ c : ℕ → Set (List Bool), (∀ k ≤ m', c k = b' k) → ∃ n,
        ¬(((¬∃ v ∈ {v : List Bool | v ∈ c v.length}, v.length = n) →
            2 * 2 ^ i.2.1.eval n ≤
              3 * (univ.filter fun r : Fin (i.2.1.eval n) → Bool =>
                ∃ y : Fin (i.2.2.eval n) → Bool,
                  OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length})
                    (amRun i n r y) = true).card) ∧
          ((∃ v ∈ {v : List Bool | v ∈ c v.length}, v.length = n) →
            2 * 2 ^ i.2.1.eval n ≤
              3 * (univ.filter fun r : Fin (i.2.1.eval n) → Bool =>
                ∀ y : Fin (i.2.2.eval n) → Bool,
                  OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length})
                    (amRun i n r y) = false).card)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => 4 * i.1.clock (2 * n + 1 + (i.2.1.eval n + i.2.2.eval n))) (by fun_prop))
  set n := max N (m + 1)
  let R := i.2.1.eval n
  let Q := i.2.2.eval n
  let T := i.1.clock (2 * n + 1 + (R + Q))
  set S : Set (List Bool) := {v | v ∈ b v.length}
  have hlen (r : Fin R → Bool) (y : Fin Q → Bool) :
      (encProd encBits encBits (List.replicate n true, List.ofFn r ++ List.ofFn y)).length =
        2 * n + 1 + (R + Q) := by
    simp
  have hreq (r : Fin R → Bool) (y : Fin Q → Bool) (q : Unit × List Bool)
      (hq : q ∈ OracleComp.queriesWith (languageOracle S) (amRun i n r y)) :
      q.2.length ≤ max n T :=
    ((i.1.length_le_of_mem_queriesWith_run _ _ q
      (by simpa only [amRun, ClockedOracleMachine.queriesWith_accept] using hq)).trans_eq
      (congrArg i.1.clock (hlen r y))).trans (le_max_right _ _)
  let Good := univ.filter fun r : Fin R → Bool =>
    ∃ y : Fin Q → Bool, OracleComp.interpret (m := Id) (languageOracle S) (amRun i n r y) = true
  by_cases hgood : 2 * 2 ^ R ≤ 3 * Good.card
  · let wit (r : Fin R → Bool) : Fin Q → Bool :=
      if hr : r ∈ Good then (mem_filter.mp hr).2.choose else fun _ => false
    let qList (r : Fin R → Bool) : List (List Bool) :=
      (OracleComp.queriesWith (languageOracle S) (amRun i n r (wit r))).map Prod.snd
    obtain ⟨u₀, hu₀⟩ := exists_unpopular_word Good qList (fun r _ => by
      simpa only [qList, amRun, List.length_map, ClockedOracleMachine.queriesWith_accept, hlen]
        using i.1.length_queriesWith_run_le
          (encProd encBits encBits (List.replicate n true, List.ofFn r ++ List.ofFn (wit r)))
          (languageOracle S)) (hN n (le_max_left _ _))
    refine ⟨max n T, Function.update b n {List.ofFn u₀},
      fun k hk => by rw [Function.update_of_ne (by omega), hb k (by omega)],
      fun k hk => Function.update_of_ne (by omega) _ _, fun c hc => ⟨n, fun ⟨_, hsound⟩ => ?_⟩⟩
    let Surv := Good.filter (fun r => List.ofFn u₀ ∉ qList r)
    let RejB := univ.filter fun r : Fin R → Bool => ∀ y : Fin Q → Bool,
      OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length}) (amRun i n r y) = false
    have hrej : 2 * 2 ^ R ≤ 3 * RejB.card :=
      hsound ⟨List.ofFn u₀, by simp [hc n (le_max_left _ _)], List.length_ofFn⟩
    have hdisj : Disjoint Surv RejB := disjoint_left.mpr fun r hrS hrR => by
      obtain ⟨hrG, hnotq⟩ := mem_filter.mp hrS
      have hacc := (interpret_languageOracle_congr (A := S) (B := {v | v ∈ c v.length})
        (amRun i n r (wit r)) fun q hq => by
          change q.2 ∈ c q.2.length ↔ q.2 ∈ b q.2.length
          rw [hc _ (hreq r (wit r) q hq)]
          rcases eq_or_ne q.2.length n with hl | hl
          · rw [hl, Function.update_self, hb n (by omega)]
            simp [show q.2 ≠ List.ofFn u₀ from fun h => hnotq (h ▸ List.mem_map_of_mem hq)]
          · rw [Function.update_of_ne hl]).1.trans
        (by simpa only [wit, hrG, ↓reduceDIte] using (mem_filter.mp hrG).2.choose_spec)
      exact Bool.noConfusion (hacc.symm.trans ((mem_filter.mp hrR).2 (wit r)))
    have hunion : Surv.card + RejB.card ≤ 2 ^ R := by
      rw [← card_union_of_disjoint hdisj]
      simpa using card_le_univ (Surv ∪ RejB)
    have hpart : (Good.filter (fun r => List.ofFn u₀ ∈ qList r)).card + Surv.card = Good.card :=
      card_filter_add_card_filter_not (s := Good) (p := fun r => List.ofFn u₀ ∈ qList r)
    omega
  · refine ⟨max n T, b, fun k hk => hb k (by omega), fun _ _ => rfl,
      fun c hc => ⟨n, fun ⟨hcomp, _⟩ => hgood ?_⟩⟩
    have hsame (r : Fin R → Bool) (y : Fin Q → Bool) :
        OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length}) (amRun i n r y) =
          OracleComp.interpret (m := Id) (languageOracle S) (amRun i n r y) :=
      (interpret_languageOracle_congr (amRun i n r y) fun q hq => by
        change q.2 ∈ c q.2.length ↔ q.2 ∈ b q.2.length
        rw [hc _ (hreq r y q hq)]).1
    simpa only [hsame] using hcomp fun ⟨v, hvB, hvn⟩ => by
      simp [hvn, hc n (le_max_left _ _), hb n (by omega)] at hvB

open Classical in
/-- For some oracle language `A`, `(unaryLengthLanguage A)ᶜ` does not belong to two-message
public-coin `AM` relative to `A`. -/
theorem exists_compl_unaryLengthLanguage_notMem_AMWithOracle :
    ∃ A : Set (List Bool), (unaryLengthLanguage A)ᶜ ∉ AMWithOracle A encBits := by
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (Block := fun _ => Set (List Bool)) (fun _ => ∅) _
    exists_am_stage
  refine ⟨{v | v ∈ b v.length}, fun ⟨p, q, V, hV_pt, hV⟩ => ?_⟩
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV_pt
  obtain ⟨n, hn⟩ := hb (M, p, q)
  have hspec := hV (List.replicate n true)
  rw [show (encBits (List.replicate n true)).length = n from List.length_replicate,
    Set.mem_compl_iff, not_not, replicate_mem_unaryLengthLanguage] at hspec
  exact hn (by simpa only [amRun, hM] using hspec)

/-- Relative to some oracle language `A`, `coNP` is not contained in two-message public-coin `AM`.
-/
theorem exists_coNPWithOracle_not_subset_AMWithOracle :
    ∃ A : Set (List Bool), ¬coNPWithOracle A encBits ⊆ AMWithOracle A encBits := by
  obtain ⟨A, hA⟩ := exists_compl_unaryLengthLanguage_notMem_AMWithOracle
  refine ⟨A, fun hsub => hA (hsub ?_)⟩
  rw [compl_mem_coNPWithOracle]
  exact unaryLengthLanguage_mem_NPWithOracle A

end Cslib.Complexity
