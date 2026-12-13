/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Counting
public import CslibFrontier.Computability.Circuit.Boolean.Oracle.ModGates
public import CslibFrontier.Computability.Circuit.MapOp
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.FullCounting
import CslibFrontier.Computability.DecisionTree.IndependentRestriction
import CslibFrontier.Computability.DecisionTree.SwitchingIndependence
import CslibFrontier.Computability.MCSP.PolynomialRestriction
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.TwoStage
import CslibFrontier.Probability.KWiseIndependent.VarianceTail
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.NNRat.BigOperators

/-!
# `GapMCSP` against constant-depth circuits with oracle gates

**Theorem 52** of Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: there is a constant `c` such that circuits of
constant depth over the unbounded fan-in basis with oracle gates, whose oracle gates on level `i`
have at most `O i` arguments with `∏ O i ≤ N / (log N) ^ ω(1)`, need more than `N ^ log N / 8`
gates to solve `GapMCSP[n ^ c, n ^ (2 c)]` on truth tables of length `N = 2 ^ n`
(`Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size`). Every oracle gate computes an
arbitrary function of its arguments, two gates of one circuit possibly different ones
(`modGatewiseOracleSignature`), as Section 5.2.1 of the source extends circuits with arbitrary
oracles. The circuits whose oracle gates all answer one language, as in Definition 11 of the source,
are the special case `Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle`. The
modular gates of both bases are read as `MOD_1` gates, which are constantly false, so circuits
without modular gates are covered.

The source counts the size of the truth table's own circuits in gates of fan-in two (Section 2.1).
The theorems ask of a circuit only what both that measure and the De Morgan one demand: it accepts
the truth tables of the functions with De Morgan circuits of at most `n ^ c` gates
(`Cslib.GapMCSP.yesSet`) and rejects those of the functions with no circuit of at most
`n ^ (2 * c)` gates over all gates of fan-in two (`Cslib.Circuits.fullInterpretation` at arity
two). A De Morgan circuit is turned into a circuit over that basis gate for gate, so a circuit that
solves `GapMCSP[n ^ c, n ^ (2 c)]` with both sizes counted in either way meets both demands.

The proof applies, level by level, rounds of the polynomial restrictions
(`MCSP.polynomialRestrictions`) of polylogarithmic independence, each leaving a variable free with
probability about `n ^ (-5)`; level `i` gets enough rounds to free a variable with probability at
most `1 / (O i · n ^ 4)`. After the rounds of the first `i` levels, every gate on level at most
`i` has decision tree complexity below `n ^ 2`: an oracle gate by the shrinking lemma for
functions of shallow trees (`DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`,
Lemma 56 of the source), and a conjunction or disjunction by the switching lemma under words of
bounded independence (`Logic.PL.DNF.dens_filter_exists_le_pathLength_comp_hash_le`). A circuit of
fewer than `2 ^ (n ^ 2) / 8` gates is then shallow under some restriction leaving at least
`n ^ (4 c)` variables free. Setting the free variables to zero gives the truth table of a function
with a circuit of size `n ^ c`, so the shallow tree accepts every table that agrees with it on the
variables the tree reads: too many to all have circuits of `n ^ (2 c)` gates of fan-in two.

This differs from the source in the switching step for conjunctions and disjunctions. The source
uses the pseudorandom switching lemma of Trevisan and Xue combined with the fooling theorem for
formulas in conjunctive normal form (Lemmas 54 and 55); here Braverman's theorem on the event
that the canonical decision tree is deep takes its place. It needs more independence, which only
makes the constant `c` larger: here `c = 1720`, independent of the depth, the oracle bounds, the
level cost and the circuit.

## Main results

* `Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size`: Theorem 52.
* `Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle`: Theorem 52 for
  circuits whose oracle gates answer one language.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
-/

public section

namespace Cslib.GapMCSP

open Cslib.BitString Cslib.BitString.PartialAssignment Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.DecisionTree Cslib.Logic.PL Cslib.MCSP Cslib.Probability Filter Finset
open scoped BigOperators

variable {n K : ℕ}

/-! ### Rounds of polynomial restrictions -/

/-- The restriction after a list of rounds, read as a decoding of the hash words of all rounds. -/
private theorem polynomialRestrictions_ofFn_eq (hn : n ≠ 0) (b : Fin n) {τ : ℕ}
    (cs : Fin τ → Fin K → BinaryField n) :
    polynomialRestrictions hn b (List.ofFn cs) = fun i =>
      (List.ofFn fun r => polynomialHashWord hn (cs r) ((equivFin n).symm i)).findSome?
        (decodeRestrictionWord b) := by
  funext i
  rw [polynomialRestrictions_apply, show (List.ofFn fun r => polynomialHashWord hn (cs r)
      ((equivFin n).symm i)) = (List.ofFn cs).map fun c => polynomialHashWord hn c
      ((equivFin n).symm i) from
      List.ofFn_comp' cs fun c => polynomialHashWord hn c ((equivFin n).symm i), List.findSome?_map]
  rfl

private theorem dens_decodeRestrictionWord_none (b : Fin n) :
    (dens {w : BitString n | decodeRestrictionWord b w = none} : ℝ) = (2 ^ (b : ℕ))⁻¹ := by
  have h := expect_decodeRestrictionWord_none b
  rw [Fintype.expect_boole, NNRat.cast_id] at h
  rw [h]
  push_cast
  rfl

private theorem card_decodeRestrictionWord_some (b : Fin n) :
    #{w : BitString n | decodeRestrictionWord b w = some false} =
      #{w : BitString n | decodeRestrictionWord b w = some true} := by
  have h := expect_decodeRestrictionWord_some_eq b true
  rw [Fintype.expect_boole, Fintype.expect_boole, NNRat.cast_id, NNRat.cast_id,
    dens_eq_card_div_card, dens_eq_card_div_card,
    div_left_inj₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at h
  exact h.symm

/-! ### One gate -/

/-- At most `(|α| + 1) ^ s` distinct lists have length at most `s`. -/
private theorem length_le_pow_of_nodup {α : Type*} [Fintype α] {l : List (List α)} (hl : l.Nodup)
    {s : ℕ} (h : ∀ t ∈ l, t.length ≤ s) : l.length ≤ (Fintype.card α + 1) ^ s := by
  classical
  rw [← List.toFinset_card_of_nodup hl]
  refine (card_le_card_of_injOn (t := univ) (fun t (i : Fin s) => t[(i : ℕ)]?)
    (fun _ _ => mem_univ _) fun t ht u hu htu => ?_).trans_eq (by simp)
  rw [mem_coe, List.mem_toFinset] at ht hu
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i s with hi | hi
  · exact congrFun htu ⟨i, hi⟩
  · rw [List.getElem?_eq_none ((h t ht).trans hi), List.getElem?_eq_none ((h u hu).trans hi)]

/-- The size bound of the switching step fits below `2 ^ (n ^ 6)`. -/
private theorem switching_size_lt (hn : 4 ≤ n) :
    (2 * 2 ^ n + 1) ^ (n ^ 2 * n ^ 2) *
          ((n ^ 2 + 1) * ((2 * 2 ^ n + 1) ^ n ^ 2 + 1) ^ 2 * (n ^ 2 + 1) * (2 ^ n + 3)) +
        2 * (2 ^ n * n) + 1 < 2 ^ n ^ 6 := by
  have h1 : n ^ 2 + 1 ≤ 2 ^ (2 * n) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) 2
    rw [← pow_mul, mul_comm] at this; nlinarith
  have hB : 2 * 2 ^ n + 1 ≤ 2 ^ (n + 2) := by nat_log
  have h2 : (2 * 2 ^ n + 1) ^ (n ^ 2 * n ^ 2) *
        ((n ^ 2 + 1) * ((2 * 2 ^ n + 1) ^ n ^ 2 + 1) ^ 2 * (n ^ 2 + 1) * (2 ^ n + 3)) ≤
      2 ^ (n ^ 5 + 2 * n ^ 4 + 2 * n ^ 3 + 4 * n ^ 2 + 5 * n + 4) := by
    have : (n + 2) * (n ^ 2 * n ^ 2) +
        (2 * n + ((n + 2) * n ^ 2 + 1) * 2 + 2 * n + (n + 1)) =
        n ^ 5 + 2 * n ^ 4 + 2 * n ^ 3 + 4 * n ^ 2 + 5 * n + 3 := by ring
    nat_log
  have hE6 : n ^ 5 + 2 * n ^ 4 + 2 * n ^ 3 + 4 * n ^ 2 + 5 * n + 6 < n ^ 6 := by
    have e1 : 4 * n ^ 5 ≤ n ^ 6 := by rw [pow_succ' n 5]; exact Nat.mul_le_mul_right _ hn
    have e2 : 4 * n ^ 4 ≤ n ^ 5 := by rw [pow_succ' n 4]; exact Nat.mul_le_mul_right _ hn
    have e3 : 4 * n ^ 3 ≤ n ^ 4 := by rw [pow_succ' n 3]; exact Nat.mul_le_mul_right _ hn
    have e4 : 4 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ' n 2]; exact Nat.mul_le_mul_right _ hn
    have e5 : 4 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    omega
  nat_log

/-- The number of coefficients of a round suffices for the independence that Lemma 56 needs. -/
private theorem sq_mul_sq_le (hn : n ≠ 0) (hK : (64 * n ^ 6) ^ 286 ≤ K) : n ^ 2 * n ^ 2 ≤ K := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  refine le_trans ?_ ((le_self_pow₀ (M₀ := ℕ) (a := 64 * n ^ 6) (by
    have := Nat.one_le_pow 6 n hn1
    omega) (by decide : (286 : ℕ) ≠ 0)).trans hK)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right hn1 (by omega : 2 + 2 ≤ 6)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

/-- **The switching step for a disjunctive normal form** of width below `n ^ 2`: under one round,
its canonical decision tree has a path of length at least `n ^ 2` with probability at most
`3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_exists_le_pathLength_round_le (hn : 4 ≤ n) (hn0 : n ≠ 0) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n) (F : DNF (Fin (2 ^ n)))
    (hF : ∀ t ∈ F, t.length < n ^ 2 ∧ (t.map Prod.fst).Nodup)
    (hlen : F.length ≤ (2 * 2 ^ n + 1) ^ n ^ 2) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {c : Fin K → BinaryField n |
        ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction hn0 c b) x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  have hq : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hbraverman := DNF.dens_filter_exists_le_pathLength_comp_hash_le
    (isKWiseIndependentHash_polynomialRestriction_words (d := K) hn0)
    (decodeRestrictionWord b) F (k := n ^ 2) (s := n ^ 2) (q := n ^ 6)
    (fun t ht => (hF t ht).1.le) (fun t ht => (hF t ht).2) hq hK <| by
      rw [Fintype.card_fin]
      refine lt_of_le_of_lt ?_ (switching_size_lt hn)
      gcongr
  have huniform := DNF.dens_filter_exists_le_pathLength_comp_le (decodeRestrictionWord b)
    (card_decodeRestrictionWord_some b) F (k := n ^ 2) (s := n ^ 2)
    (fun t ht => (hF t ht).1.le) (fun t ht => (hF t ht).2)
    (by
      rw [dens_decodeRestrictionWord_none, mul_inv_le_iff₀ (by positivity), one_mul]
      have : 2 * (16 * n ^ 2 + 1) ≤ n ^ 5 := by
        have h2 : 16 ≤ n ^ 2 := by nlinarith
        have h3 : 64 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
        rw [show n ^ 5 = n ^ 3 * n ^ 2 by ring]
        nlinarith [Nat.mul_le_mul_right (n ^ 2) h3]
      exact_mod_cast this.trans hb)
    (by
      rw [dens_decodeRestrictionWord_none, Fintype.card_fin, inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      exact_mod_cast hb')
  have herr : ((2 : ℝ) ^ n ^ 6)⁻¹ ≤ 1 / 2 ^ n ^ 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two
      (Nat.pow_le_pow_right (by omega) (by omega)))
  refine (show _ ≤ _ from hbraverman).trans ((add_le_add huniform herr).trans_eq ?_)
  ring

/-- **The switching step for a conjunction or disjunction of shallow functions**: the first round
already leaves the gate shallow, except with probability `3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_not_shallow_unbounded_le (hn : 4 ≤ n) (hn0 : n ≠ 0) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n) {op : Unbounded.Op}
    (hop : op ≠ .not) (g : Fin op.arity → BitString (2 ^ n) → Bool)
    (hg : ∀ j, DecisionTree.complexity (g j) < n ^ 2) (τ : ℕ) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions hn0 b (List.ofFn cs))
          fun x => Unbounded.interpretation op fun j => g j x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  obtain ⟨D, flag, hD, heval⟩ := Unbounded.exists_dnf_of_shallow (ρ := PartialAssignment.empty)
    (s := n ^ 2) hop (args := g) fun j => by simpa [Shallow] using hg j
  simp only [fill_empty] at heval
  set F : DNF (Fin (2 ^ n)) := List.dedup D with hFD
  have hF (t) (ht : t ∈ F) : t.length < n ^ 2 ∧ (t.map Prod.fst).Nodup := hD t (List.mem_dedup.1 ht)
  have hlen : F.length ≤ (2 * 2 ^ n + 1) ^ n ^ 2 := by
    refine (length_le_pow_of_nodup (List.nodup_dedup D) fun t ht => (hF t ht).1.le).trans_eq ?_
    simp [Literal, mul_comm]
  -- short query paths after the first round leave the gate shallow
  have hsub : ({cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions hn0 b (List.ofFn cs))
          fun x => Unbounded.interpretation op fun j => g j x} : Finset _) ⊆
      ({cs : Fin (τ + 1) → Fin K → BinaryField n |
        ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction hn0 (cs 0) b) x} : Finset _) := by
    intro cs hcs
    simp only [mem_filter, mem_univ, true_and] at hcs ⊢
    by_contra! h
    refine hcs (Shallow.mono (ρ := polynomialRestriction hn0 (cs 0) b) ?_ ?_)
    · have hshallow := DNF.complexity_lt_of_forall_pathLength_lt h
      have heq : (fun x => DNF.eval ((polynomialRestriction hn0 (cs 0) b).fill x) F) =
          (· != flag) ∘ fun x => Unbounded.interpretation op fun j =>
            g j ((polynomialRestriction hn0 (cs 0) b).fill x) := by
        funext x
        rw [Function.comp_apply, ← heval, hFD, Bool.eq_iff_iff]
        simp only [DNF.eval_eq_true_iff, List.mem_dedup]
      rw [heq, complexity_comp_of_injective (by cases flag <;> decide)] at hshallow
      exact hshallow
    · rw [List.ofFn_succ, ← polynomialRestrictions_singleton]
      exact extends_polynomialRestrictions_append hn0 b [cs 0] _
  have hfirst : (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction hn0 (cs 0) b) x} : ℝ) =
      dens {c : Fin K → BinaryField n |
        ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction hn0 c b) x} := by
    have h := (isKWiseIndependentHash_id (X := Fin (τ + 1))
      (Y := Fin K → BinaryField n) 1).expect_prod (𝕜 := ℝ) (T := {0}) le_rfl
      fun _ c => if ∃ x, n ^ 2 ≤ F.pathLength (polynomialRestriction hn0 c b) x then 1 else 0
    simpa only [prod_singleton, id_eq, Fintype.expect_boole] using h
  exact (NNRat.cast_le.2 (dens_le_dens hsub)).trans (hfirst.trans_le
    (dens_filter_exists_le_pathLength_round_le hn hn0 b hb hb' F hF hlen hK))

/-- **Oracle gates of shallow functions**, by Lemma 56: rounds that leave a variable free with
probability at most `1 / (q n ^ 4)` leave an oracle gate of `q` arguments shallow, except with
probability `3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_not_shallow_query_le (hn : 4 ≤ n) (hn0 : n ≠ 0) (b : Fin n)
    {q τ : ℕ} (f : (Fin q → Bool) → Bool) (g : Fin q → BitString (2 ^ n) → Bool)
    (hg : ∀ j, DecisionTree.complexity (g j) < n ^ 2)
    (hq : q * (n ^ 2) ^ 2 ≤ 2 ^ ((b : ℕ) * τ)) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {cs : Fin τ → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions hn0 b (List.ofFn cs))
          fun x => f fun j => g j x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  classical
  have hs : 16 ≤ n ^ 2 := by nlinarith
  have hsucc : n ^ 2 - 1 + 1 = n ^ 2 := by omega
  have hK4 : n ^ 2 * n ^ 2 ≤ K := sq_mul_sq_le hn0 hK
  choose t ht hd using fun j => DecisionTree.complexity_le_iff.1 (hg j).le
  set μ := (PMF.uniformOfFintype (Fin τ → Fin K → BinaryField n)).map
    fun cs => polynomialRestrictions hn0 b (List.ofFn cs) with hμdef
  have hμ : PMF.IsKWiseIndependentCoords (n ^ 2 * (n ^ 2 - 1 + 1)) μ := by
    have h := ((isKWiseIndependentHash_polynomialRestriction_words
      (d := K) hn0).pi (J := Fin τ)).isKWiseIndependentCoords_map
      fun _ w => (List.ofFn w).findSome? (decodeRestrictionWord b)
    rw [hμdef, funext (polynomialRestrictions_ofFn_eq hn0 b), hsucc]
    exact h.mono hK4
  have hfree (i : Fin (2 ^ n)) :
      (μ.toOuterMeasure {ρ | ρ i = none}).toReal = ((2 ^ (b : ℕ))⁻¹) ^ τ := by
    have h := dens_filter_polynomialRestrictions_eq_none (d := K) hn0
      ((Nat.mul_pos (by omega) (by omega) : 0 < n ^ 2 * n ^ 2).trans_le hK4) b τ i
    rw [hμdef, _root_.PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
      ← nnratCast_dens]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [h]
    push_cast
    rfl
  have h56 := toReal_toOuterMeasure_lt_complexity_comp_fill_le (k := n ^ 2) (s := n ^ 2 - 1)
    (by omega) hμ t hd f fun i => by
      rw [hfree, inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), mul_one]
      exact_mod_cast hq
  rw [hμdef, _root_.PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
    ← nnratCast_dens, ← Nat.cast_add_one, hsucc] at h56
  refine le_trans (le_of_eq ?_) (h56.trans ?_)
  · congr 2
    ext cs
    have heq (x : BitString (2 ^ n)) : (fun j => (t j).eval
          ((polynomialRestrictions hn0 b (List.ofFn cs)).fill x)) =
        fun j => g j ((polynomialRestrictions hn0 b (List.ofFn cs)).fill x) :=
      funext fun j => ht j _
    simp only [mem_filter, mem_univ, true_and]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Shallow, heq]
    omega
  have hbase : 2 * Real.exp 1 ^ 2 / ((n ^ 2 : ℕ) * (n ^ 2 : ℕ)) ≤ 1 / 2 := by
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    rw [div_le_iff₀ (by positivity)]
    cast_nlinarith
  refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
  rw [div_pow, one_pow]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- **One gate**: let the arguments of an operation other than negation have decision tree
complexity below `n ^ 2`, and let an oracle gate have at most `Q` arguments. Then rounds leaving a
variable free with probability at most `1 / (Q n ^ 4)` leave the gate deep with probability at
most `3 / 2 ^ (n ^ 2)`. -/
private theorem dens_filter_not_shallow_gate_le (hn : 4 ≤ n) (hn0 : n ≠ 0) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n) {Q τ : ℕ}
    (hQ : Q * (n ^ 2) ^ 2 ≤ 2 ^ ((b : ℕ) * (τ + 1))) (op : ModGatewiseOracleOp)
    (hop : op ≠ .base (.ac .not)) (hq : ∀ q f, op = .query q f → q ≤ Q)
    (g : Fin op.arity → BitString (2 ^ n) → Bool)
    (hg : ∀ j, DecisionTree.complexity (g j) < n ^ 2) (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬Shallow (n ^ 2) (polynomialRestrictions hn0 b (List.ofFn cs))
          fun x => modGatewiseOracleInterpretation 1 op fun j => g j x} : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
  cases op with
  | base op =>
    cases op with
    | ac o =>
      exact dens_filter_not_shallow_unbounded_le hn hn0 b hb hb' (fun h => hop (h ▸ rfl)) g hg τ hK
    | gate m =>
      rw [filter_false_of_mem fun cs _ => not_not.2 ?_]
      · rw [dens_empty, NNRat.cast_zero]
        positivity
      refine lt_of_le_of_lt (DecisionTree.complexity_le_iff.2 ⟨.leaf false, fun x => ?_, le_rfl⟩)
        (show 0 < n ^ 2 by positivity)
      simp [modGatewiseOracleInterpretation, Unbounded.extInterpretation, modGate, Nat.mod_one]
  | query q f =>
    exact dens_filter_not_shallow_query_le hn hn0 b f g hg
      ((Nat.mul_le_mul_right _ (hq q f rfl)).trans hQ) hK

/-! ### Circuits -/

/-- Two blocks of independent rounds: if the rounds of the first block are not good with density at
most `δ`, and after every good first block all rounds are bad with density at most `p`, then all
rounds are bad with density at most `δ + p`. -/
private theorem dens_filter_ofFn_add_le {C : Type*} [Fintype C] [Nonempty C]
    (good bad : List C → Prop) [DecidablePred good] [DecidablePred bad] {T m : ℕ} {δ p : ℝ}
    (hp : 0 ≤ p) (h₁ : (dens {as : Fin T → C | ¬good (List.ofFn as)} : ℝ) ≤ δ)
    (h₂ : ∀ as, good as → (dens {cs : Fin m → C | bad (as ++ List.ofFn cs)} : ℝ) ≤ p) :
    (dens {cs : Fin (T + m) → C | bad (List.ofFn cs)} : ℝ) ≤ δ + p := by
  have happend (q : (Fin T → C) × (Fin m → C)) :
      List.ofFn (Fin.appendEquiv T m q) = List.ofFn q.1 ++ List.ofFn q.2 :=
    List.ofFn_fin_append q.1 q.2
  have h : (dens {q : (Fin T → C) × (Fin m → C) | bad (List.ofFn q.1 ++ List.ofFn q.2)} : ℝ) ≤
      δ + p :=
    dens_prod_le_add_of_good (fun as : Fin T → C => good (List.ofFn as))
      (fun q => bad (List.ofFn q.1 ++ List.ofFn q.2)) h₁ hp fun as has => h₂ (List.ofFn as) has
  rw [← Fintype.dens_filter_comp_equiv (Fin.appendEquiv T m),
    filter_congr (q := fun q => bad (List.ofFn q.1 ++ List.ofFn q.2)) fun q _ => by rw [happend]]
  exact h

section Program

variable {N g s : ℕ} {P : Program modGatewiseOracleSignature N g}
  {cost : ModGatewiseOracleOp → ℕ} {ρ : PartialAssignment (Fin N)}

/-- If every gate up to level `j` is shallow, so is every wire up to level `j`. -/
private theorem shallow_wire (hs : 2 ≤ s) {j : ℕ}
    (h : ∀ k, P.depthsWith cost k ≤ j →
      Shallow s ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k)
    (w : Wire N g) (hw : P.wireDepthsWith cost w ≤ j) :
    Shallow s ρ fun x => P.trace (modGatewiseOracleInterpretation 1) x w := by
  cases w with
  | input i => exact shallow_proj hs ρ i
  | gate k =>
    rw [Program.wireDepthsWith_gateWire] at hw
    exact h k hw

/-- **Negations and constants need no restriction**: if every gate up to level `j` that has an
argument and is not a negation is shallow, so is every gate up to level `j`. -/
private theorem shallow_of_level_le (hs : 2 ≤ s) {j : ℕ}
    (h : ∀ k, P.depthsWith cost k ≤ j → (P.lines k).op ≠ .base (.ac .not) →
      (P.lines k).op.arity ≠ 0 →
        Shallow s ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k)
    (k : Fin g) (hk : P.depthsWith cost k ≤ j) :
    Shallow s ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k := by
  have hnot (op : ModGatewiseOracleOp) (f : Fin op.arity → BitString N → Bool)
      (hop : op = .base (.ac .not)) (hf : ∀ a, Shallow s ρ (f a)) :
      Shallow s ρ fun x => modGatewiseOracleInterpretation 1 op fun a => f a x := by
    subst hop
    exact (hf (0 : Fin 1)).not
  have hconst (op : ModGatewiseOracleOp) (f : Fin op.arity → BitString N → Bool)
      (hop : op.arity = 0) :
      Shallow s ρ fun x => modGatewiseOracleInterpretation 1 op fun a => f a x := by
    refine lt_of_le_of_lt (DecisionTree.complexity_le_iff.2
      ⟨.leaf (modGatewiseOracleInterpretation 1 op fun a => f a fun _ => false), fun x => ?_,
        le_rfl⟩) (show 0 < s by omega)
    exact congrArg _ (funext fun a => (Fin.cast hop a).elim0)
  have H (w : Wire N g) : P.wireDepthsWith cost w ≤ j →
      Shallow s ρ fun x => P.trace (modGatewiseOracleInterpretation 1) x w := by
    induction w using P.wire_induction with
    | input i => exact fun _ => shallow_proj hs ρ i
    | gate k ih =>
      intro hk
      rw [Program.wireDepthsWith_gateWire] at hk
      have htr : (fun x => P.trace (modGatewiseOracleInterpretation 1) x (.gate k)) = fun x =>
          modGatewiseOracleInterpretation 1 (P.lines k).op fun a =>
            P.trace (modGatewiseOracleInterpretation 1) x ((P.lines k).wires a) :=
        funext fun x => P.trace_gate _ x k
      by_cases h1 : (P.lines k).op = .base (.ac .not)
      · rw [htr]
        refine hnot _ (fun a x => P.trace _ x ((P.lines k).wires a)) h1 fun a => ih a ?_
        have := P.wireDepthsWith_lines_add_le cost k a
        omega
      by_cases h0 : (P.lines k).op.arity = 0
      · rw [htr]
        exact hconst _ (fun a x => P.trace _ x ((P.lines k).wires a)) h0
      exact h k hk h1 h0
  exact H (.gate k) (by rwa [Program.wireDepthsWith_gateWire])

end Program

section Circuit

variable {g : ℕ} {P : Program modGatewiseOracleSignature (2 ^ n) g}
  {cost : ModGatewiseOracleOp → ℕ} {O : ℕ → ℕ}

/-- Under `ρ`, every gate of `P` on a level at most `j` has decision tree complexity below
`n ^ 2`. -/
private def ShallowUpTo (cost : ModGatewiseOracleOp → ℕ)
    (P : Program modGatewiseOracleSignature (2 ^ n) g) (j : ℕ)
    (ρ : PartialAssignment (Fin (2 ^ n))) : Prop :=
  ∀ k, P.depthsWith cost k ≤ j →
    Shallow (n ^ 2) ρ fun x => P.eval (modGatewiseOracleInterpretation 1) x k

private noncomputable instance (j : ℕ) (ρ : PartialAssignment (Fin (2 ^ n))) :
    Decidable (ShallowUpTo cost P j ρ) :=
  Classical.propDecidable _

/-- **The rounds of one level**: if the gates up to level `j` are shallow after the rounds `as`,
then after further rounds that leave a variable free with probability at most
`1 / (O (j + 1) n ^ 4)`, a gate up to level `j + 1` is deep with probability at most
`3 / 2 ^ (n ^ 2)` times the number of gates on level `j + 1`. -/
private theorem dens_filter_not_shallowUpTo_succ_le (hn : 4 ≤ n) (hn0 : n ≠ 0) (b : Fin n)
    (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n)
    (hcost : ∀ op : ModGatewiseOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op)
    (hO : ∀ k q f, (P.lines k).op = .query q f → q ≤ O (P.depthsWith cost k)) {j τ : ℕ}
    (hτ : O (j + 1) * (n ^ 2) ^ 2 ≤ 2 ^ ((b : ℕ) * (τ + 1)))
    (hK : (64 * n ^ 6) ^ 286 ≤ K) (as : List (Fin K → BinaryField n))
    (hgood : ShallowUpTo cost P j (polynomialRestrictions hn0 b as)) :
    (dens {cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬ShallowUpTo cost P (j + 1) (polynomialRestrictions hn0 b (as ++ List.ofFn cs))} : ℝ) ≤
      #{k | P.depthsWith cost k = j + 1} * (3 / 2 ^ n ^ 2) := by
  have : DecidableEq ModGatewiseOracleOp := Classical.decEq _
  have hs : 2 ≤ n ^ 2 := by nlinarith
  set ρ := polynomialRestrictions hn0 b as
  let bad (k : Fin g) : Finset (Fin (τ + 1) → Fin K → BinaryField n) :=
    {cs | (P.lines k).op ≠ .base (.ac .not) ∧ ¬Shallow (n ^ 2)
      (polynomialRestrictions hn0 b (List.ofFn cs)) fun x =>
        modGatewiseOracleInterpretation 1 (P.lines k).op fun a =>
          P.trace (modGatewiseOracleInterpretation 1) (ρ.fill x) ((P.lines k).wires a)}
  have hbad (k : Fin g) (hk : P.depthsWith cost k = j + 1) :
      (dens (bad k) : ℝ) ≤ 3 / 2 ^ n ^ 2 := by
    by_cases hop : (P.lines k).op = .base (.ac .not)
    · rw [show bad k = ∅ from filter_false_of_mem fun _ _ h => h.1 hop, dens_empty]
      simp only [NNRat.cast_zero]
      positivity
    refine (NNRat.cast_le.2 (dens_le_dens (monotone_filter_right _ fun _ _ h => h.2))).trans
      (dens_filter_not_shallow_gate_le hn hn0 b hb hb' hτ _ hop (fun q f h => hk ▸ hO k q f h)
        (fun a x => P.trace _ (ρ.fill x) ((P.lines k).wires a)) (fun a => ?_) hK)
    have := P.wireDepthsWith_lines_lt cost k (hcost _ hop a.pos.ne') a
    exact shallow_wire hs hgood ((P.lines k).wires a) (by omega)
  have hsub : ({cs : Fin (τ + 1) → Fin K → BinaryField n |
        ¬ShallowUpTo cost P (j + 1) (polynomialRestrictions hn0 b (as ++ List.ofFn cs))} :
        Finset _) ⊆ (univ.filter fun k => P.depthsWith cost k = j + 1).biUnion bad := by
    intro cs hcs
    rw [mem_filter] at hcs
    by_contra h
    refine hcs.2 (shallow_of_level_le hs fun k hk hop _ => ?_)
    rcases hk.lt_or_eq with hlt | heq
    · exact (hgood k (by omega)).mono (extends_polynomialRestrictions_append hn0 b as _)
    have hk' : cs ∉ bad k := fun hc =>
      h (mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, heq⟩, hc⟩)
    replace hk' := not_not.1 fun hc => hk' (mem_filter.2 ⟨mem_univ _, hop, hc⟩)
    have hfill : (fun x => P.eval (modGatewiseOracleInterpretation 1)
          ((polynomialRestrictions hn0 b (as ++ List.ofFn cs)).fill x) k) =
        fun x => modGatewiseOracleInterpretation 1 (P.lines k).op fun a =>
          P.trace (modGatewiseOracleInterpretation 1)
            (ρ.fill ((polynomialRestrictions hn0 b (List.ofFn cs)).fill x))
            ((P.lines k).wires a) := by
      funext x
      rw [fill_polynomialRestrictions_append]
      exact P.trace_gate _ _ k
    rw [Shallow, hfill]
    exact hk'
  refine (NNRat.cast_le.2 ((dens_le_dens hsub).trans dens_biUnion_le)).trans ?_
  rw [NNRat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun k hk => hbad k (mem_filter.1 hk).2

/-- The number of rounds for a level whose oracle gates have at most `Q` arguments: enough to
leave a variable free with probability at most `1 / (Q n ^ 4)`, and not many more. -/
private theorem exists_level_rounds {b Q : ℕ} (hb0 : b ≠ 0) (hb : (n ^ 2) ^ 2 ≤ 2 ^ b)
    (hQ : 1 ≤ Q) :
    ∃ τ, Q * (n ^ 2) ^ 2 ≤ 2 ^ (b * (τ + 1)) ∧ 2 ^ (b * (τ + 1)) ≤ Q * 2 ^ (2 * b) := by
  have h2b : 1 < 2 ^ b := Nat.one_lt_pow hb0 one_lt_two
  set τ := Nat.clog (2 ^ b) Q with hτ
  have hlow : Q ≤ (2 ^ b) ^ τ := Nat.le_pow_clog h2b _
  have hhigh : (2 ^ b) ^ τ ≤ 2 ^ b * Q := by
    rcases hQ.eq_or_lt with h | h
    · rw [hτ, ← h, Nat.clog_one_right, pow_zero, mul_one]
      exact h2b.le
    have hlt : (2 ^ b) ^ τ.pred < Q := Nat.pow_pred_clog_lt_self (2 ^ b) h
    have hτ0 : τ ≠ 0 := (Nat.clog_pos h2b h).ne'
    rw [← Nat.succ_pred_eq_of_ne_zero hτ0, pow_succ']
    exact Nat.mul_le_mul_left _ hlt.le
  have hround : 2 ^ (b * (τ + 1)) = (2 ^ b) ^ τ * 2 ^ b := by rw [pow_mul, pow_succ]
  refine ⟨τ, hround ▸ Nat.mul_le_mul hlow hb, ?_⟩
  rw [hround, two_mul, pow_add, ← mul_assoc, mul_comm Q]
  exact Nat.mul_le_mul_right _ hhigh

/-- **The rounds of the first `j` levels**: there is a number `T` of rounds, leaving a variable
free with probability at least `1 / (∏_{i ≤ j} O i · 4 ^ (b j))`, after which a gate up to level
`j` is deep with probability at most `3 / 2 ^ (n ^ 2)` times the number of those gates. -/
private theorem exists_rounds_dens_filter_not_shallowUpTo_le (hn : 4 ≤ n) (hn0 : n ≠ 0)
    (b : Fin n) (hb : n ^ 5 ≤ 2 ^ (b : ℕ)) (hb' : 2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n)
    (hcost : ∀ op : ModGatewiseOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op)
    (hO : ∀ k q f, (P.lines k).op = .query q f → q ≤ O (P.depthsWith cost k)) (d : ℕ)
    (hpos : ∀ i ∈ Icc 1 d, 1 ≤ O i) (hK : (64 * n ^ 6) ^ 286 ≤ K) (j : ℕ) (hj : j ≤ d) :
    ∃ T : ℕ, 2 ^ ((b : ℕ) * T) ≤ (∏ i ∈ Icc 1 j, O i) * (2 ^ (2 * (b : ℕ))) ^ j ∧
      (dens {cs : Fin T → Fin K → BinaryField n |
        ¬ShallowUpTo cost P j (polynomialRestrictions hn0 b (List.ofFn cs))} : ℝ) ≤
        #{k | P.depthsWith cost k ≤ j} * (3 / 2 ^ n ^ 2) := by
  have hs : 2 ≤ n ^ 2 := by nlinarith
  have hb5 : (n ^ 2) ^ 2 ≤ 2 ^ (b : ℕ) :=
    (le_of_eq (pow_mul n 2 2).symm).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hb)
  have hb0 : (b : ℕ) ≠ 0 := fun h => by
    rw [h, pow_zero] at hb
    exact absurd ((Nat.one_lt_pow (by omega) (by omega : 1 < n)).trans_le hb) (lt_irrefl _)
  induction j with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    have h0 (cs : Fin 0 → Fin K → BinaryField n) :
        ShallowUpTo cost P 0 (polynomialRestrictions hn0 b (List.ofFn cs)) :=
      shallow_of_level_le hs fun k hk hop h0 => by
        have := (hcost _ hop h0).trans (P.cost_le_depthsWith cost k)
        omega
    rw [filter_false_of_mem fun cs _ => not_not.2 (h0 cs), dens_empty, NNRat.cast_zero]
    positivity
  | succ j ih =>
    obtain ⟨T, hT, hdens⟩ := ih (by omega)
    obtain ⟨τ, hτ, hτ'⟩ := exists_level_rounds hb0 hb5 (hpos (j + 1) (mem_Icc.2 ⟨by omega, hj⟩))
    refine ⟨T + (τ + 1), ?_, ?_⟩
    · rw [Nat.mul_add, pow_add, prod_Icc_succ_top (by omega), pow_succ]
      exact (Nat.mul_le_mul hT hτ').trans_eq (by ring)
    rw [card_filter_eq_add univ (p := fun k => P.depthsWith cost k ≤ j)
        (q := fun k => P.depthsWith cost k = j + 1) (fun _ _ => by omega) (fun _ _ _ => by omega),
      Nat.cast_add, add_mul]
    exact dens_filter_ofFn_add_le
      (fun as => ShallowUpTo cost P j (polynomialRestrictions hn0 b as))
      (fun as => ¬ShallowUpTo cost P (j + 1) (polynomialRestrictions hn0 b as))
      (by positivity) hdens fun as has =>
        dens_filter_not_shallowUpTo_succ_le hn hn0 b hb hb' hcost hO hτ hK as has

end Circuit

/-! ### Counting -/

/-- Rounds of pairwise independent words leave at least half of the expected number of variables
free with probability at least one half, if that number is at least eight. -/
private theorem dens_filter_card_free_lt_le (hn0 : n ≠ 0) (b : Fin n) (hK : 2 ≤ K) {τ : ℕ}
    (hμ : 8 ≤ (2 : ℝ) ^ n * ((2 ^ (b : ℕ))⁻¹) ^ τ) :
    (dens {cs : Fin τ → Fin K → BinaryField n |
        (#(polynomialRestrictions hn0 b (List.ofFn cs)).free : ℝ) <
          2 ^ n * ((2 ^ (b : ℕ))⁻¹) ^ τ / 2} : ℝ) ≤ 1 / 2 := by
  set p : ℝ := ((2 ^ (b : ℕ))⁻¹) ^ τ with hp
  have hh := ((isKWiseIndependentHash_polynomialRestriction_words (d := K) hn0).pi
    (J := Fin τ)).mono hK
  set h := fun (cs : Fin τ → Fin K → BinaryField n) (i : Fin (2 ^ n)) (r : Fin τ) =>
    polynomialHashWord hn0 (cs r) ((equivFin n).symm i)
  let f (_ : Fin (2 ^ n)) (y : Fin τ → BitString n) : ℝ :=
    if (List.ofFn y).findSome? (decodeRestrictionWord b) = none then 1 else 0
  have hf (cs) (i : Fin (2 ^ n)) :
      f i (h cs i) = if polynomialRestrictions hn0 b (List.ofFn cs) i = none then 1 else 0 := by
    rw [polynomialRestrictions_ofFn_eq]
  have hmean (i : Fin (2 ^ n)) : 𝔼 y, f i y = p := by
    have h1 := hh.expect_prod (𝕜 := ℝ) (T := {i}) (by simp) f
    simp only [prod_singleton] at h1
    rw [← h1]
    simp only [hf, Fintype.expect_boole]
    rw [dens_filter_polynomialRestrictions_eq_none hn0 (by omega) b τ i, hp]
    push_cast
    rfl
  have hsum (cs) : ∑ i, f i (h cs i) = #(polynomialRestrictions hn0 b (List.ofFn cs)).free := by
    simp only [hf, sum_boole]
    exact congrArg _ (congrArg card (by ext; simp))
  have htail := hh.dens_filter_le_abs_sum_sub_expect_of_Icc le_rfl univ f
    (fun i _ y => by dsimp only [f]; split_ifs <;> simp) (a := 2 ^ n * p / 2) (by linarith)
  have htotal : ∑ i : Fin (2 ^ n), 𝔼 y, f i y = 2 ^ n * p := by
    simp [hmean]
  refine (NNRat.cast_le.2 (dens_le_dens (monotone_filter_right _ fun cs _ hcs => ?_))).trans
    (htail.trans ?_)
  · rw [sum_sub_distrib, hsum, htotal]
    exact le_trans (by linarith) (neg_le_abs _)
  rw [htotal, max_eq_left (by linarith), Nat.cast_one, one_pow, one_mul, one_mul, pow_one,
    div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- **A shallow function cannot solve `GapMCSP` when many variables are free**: suppose `F` has
decision tree complexity below `s` under `ρ`, accepts the truth tables of the yes-instances,
rejects those of the functions with no circuit of `s₂ n` gates of fan-in two, and completing `ρ` by
zeros gives a yes-instance. Then `ρ` leaves fewer than `s` plus the description length of the
functions with such circuits variables free. -/
private theorem card_free_lt_of_gap {s : ℕ} {s₁ s₂ : ℕ → ℕ} {ρ : PartialAssignment (Fin (2 ^ n))}
    {F : BitString (2 ^ n) → Bool} (hF : DecisionTree.complexity (fun x => F (ρ.fill x)) < s)
    (hyes : ∀ T, List.ofFn T ∈ yesSet s₁ → F T = true)
    (hno : ∀ T, (truthTable n).symm T ∉
      Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (s₂ n) → F T = false)
    (hzero : List.ofFn (ρ.fill fun _ => false) ∈ yesSet s₁) :
    #ρ.free < s + (s₂ n + 1) * (2 * Nat.clog 2 (n + s₂ n + 1) + 5) := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.complexity_le_iff.1
    (le_refl (DecisionTree.complexity fun x => F (ρ.fill x)))
  set Q := t.queries fun _ => false
  set V := ρ.free \ Q
  let table (S : Finset (Fin (2 ^ n))) : BooleanFunction n :=
    (truthTable n).symm (ρ.fill fun i => decide (i ∈ S))
  have hmem (S) (hS : S ∈ V.powerset) :
      table S ∈ Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (s₂ n) := by
    have hacc : F (ρ.fill fun i => decide (i ∈ S)) = true := by
      have heq : t.eval (fun i => decide (i ∈ S)) = t.eval fun _ => false :=
        t.eval_eq_of_forall_mem_queries fun i hi =>
          decide_eq_false fun h => (mem_sdiff.1 (mem_powerset.1 hS h)).2 hi
      exact (ht _).symm.trans (heq.trans ((ht _).trans (hyes _ hzero)))
    refine not_not.1 fun h => ?_
    rw [hno (ρ.fill fun i => decide (i ∈ S)) h] at hacc
    exact Bool.false_ne_true hacc
  have hinj : Set.InjOn table V.powerset := by
    intro S hS S' hS' h
    have h' := (truthTable n).symm.injective h
    ext i
    by_cases hi : i ∈ V
    · have hfree : ρ i = none := mem_free.1 (mem_sdiff.1 hi).1
      simpa [fill_of_eq_none hfree] using congrFun h' i
    · exact iff_of_false (fun h => hi (mem_powerset.1 hS h)) fun h => hi (mem_powerset.1 hS' h)
  have hcount : 2 ^ #V ≤ 2 ^ ((s₂ n + 1) * (2 * Nat.clog 2 (n + s₂ n + 1) + 5)) := by
    refine le_trans ?_ (ncard_computableFunctions_full_two_le n (s₂ n))
    rw [← card_powerset, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn table hmem hinj (Set.toFinite _)
  have hV := (Nat.pow_le_pow_iff_right one_lt_two).1 hcount
  have := card_le_card_sdiff_add_card (s := ρ.free) (t := Q)
  have : #Q ≤ t.depth := t.card_queries_le_depth _
  change #V ≤ _ at hV
  change #ρ.free ≤ #V + #Q at *
  omega

/-! ### Theorem 52 -/

/-- A power of the number of coefficients, for a general constant. -/
private theorem mul_pow_pow (a n : ℕ) : (a * n ^ 6) ^ 286 = a ^ 286 * n ^ 1716 := by
  rw [mul_pow, ← pow_mul]

/-- The zero completion of at most `n` rounds has a circuit of size at most `n ^ 1720`. -/
private theorem complexity_rounds_le (hn : 55 * 64 ^ 286 ≤ n) (hn0 : n ≠ 0) (b : Fin n)
    (hK : K ≤ 64 ^ 286 * n ^ 1716) (cs : List (Fin K → BinaryField n)) (hcs : cs.length ≤ n) :
    List.ofFn ((polynomialRestrictions hn0 b cs).fill fun _ => false) ∈
      yesSet (· ^ 1720) := by
  refine ofFn_mem_yesSet_iff.2 ((complexity_polynomialRestrictions_fill_false_le hn0 b cs).trans ?_)
  have hb : (b : ℕ) ≤ n := b.isLt.le
  refine le_trans (b := n ^ 1719 * n) ?_ (le_of_eq (by ring))
  have hM1 : 1 ≤ 64 ^ 286 := one_le_pow₀ (by decide)
  generalize 64 ^ 286 = M at hn hK hM1
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have hround : 2 * (n + K * (13 * n ^ 2 + 8 * n)) + 4 * (b : ℕ) + 6 ≤
      54 * M * n ^ 1718 := by
    have hpoly : K * (13 * n ^ 2 + 8 * n) ≤ 21 * (M * n ^ 1718) := by
      have : 13 * n ^ 2 + 8 * n ≤ 21 * n ^ 2 := by nlinarith
      refine (Nat.mul_le_mul hK this).trans_eq ?_
      ring
    have hlin : n ≤ M * n ^ 1718 :=
      (le_self_pow₀ hn1 (by decide : (1718 : ℕ) ≠ 0)).trans (Nat.le_mul_of_pos_left _ hM1)
    have h1 : 1 ≤ M * n ^ 1718 := hn1.trans hlin
    have : 54 * M * n ^ 1718 = 54 * (M * n ^ 1718) := mul_assoc _ _ _
    omega
  have htotal : cs.length * (2 * (n + K * (13 * n ^ 2 + 8 * n)) + 4 * (b : ℕ) + 6) ≤
      54 * M * n ^ 1719 := by
    refine (Nat.mul_le_mul hcs hround).trans_eq ?_
    ring
  have h1 : 1 ≤ M * n ^ 1719 := Nat.mul_pos hM1 (pow_pos hn1 _)
  refine (Nat.add_le_add_left htotal 1).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left (n ^ 1719) hn)
  have : 54 * M * n ^ 1719 = 54 * (M * n ^ 1719) := mul_assoc _ _ _
  have : n ^ 1719 * (55 * M) = 55 * (M * n ^ 1719) := by ring
  omega

/-- The number of free variables left exceeds the description length of the functions with
`n ^ 3440` gates of fan-in two. -/
private theorem description_lt (hn : 8 ≤ n) {m : ℕ} (hm : n ^ 6888 ≤ m) :
    n ^ 2 + (n ^ 3440 + 1) * (2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5) < m / 2 := by
  have hlog : Nat.clog 2 (n + n ^ 3440 + 1) ≤ n + n ^ 3440 + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h1 : n ≤ n ^ 3440 := le_self_pow₀ (by omega) (by decide)
  have h2 : n ^ 2 ≤ n ^ 6880 := pow_le_pow_right₀ (by omega) (by omega)
  have h3 : n ^ 6880 = n ^ 3440 * n ^ 3440 := by ring
  have h4 : n ^ 6888 = n ^ 6880 * n ^ 8 := by ring
  have h5 : 64 ≤ n ^ 8 := (show 64 ≤ 8 ^ 8 by norm_num).trans (Nat.pow_le_pow_left hn 8)
  have h6 : 1 ≤ n ^ 3440 := one_le_pow₀ (by omega)
  have hbound : (n ^ 3440 + 1) * (2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5) ≤ 22 * n ^ 6880 := by
    rw [h3]
    refine (Nat.mul_le_mul (show n ^ 3440 + 1 ≤ 2 * n ^ 3440 by omega)
      (show 2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5 ≤ 11 * n ^ 3440 by omega)).trans_eq ?_
    ring
  have h7 : 1 ≤ n ^ 6880 := one_le_pow₀ (by omega)
  have h8 : n ^ 6880 * 64 ≤ m := (Nat.mul_le_mul_left _ h5).trans (h4 ▸ hm)
  omega

/-- A number of fair bits per round for which a round leaves a variable free with probability
between `n ^ (-5) / 2` and `n ^ (-5)`. -/
private theorem exists_bits_per_round (hn : 8 ≤ n) (h8 : n ^ 8 ≤ 2 ^ n) :
    ∃ b : Fin n, (b : ℕ) ≠ 0 ∧ n ^ 5 ≤ 2 ^ (b : ℕ) ∧ 2 ^ (b : ℕ) ≤ 2 * n ^ 5 ∧
      2 * n ^ 2 * 2 ^ (b : ℕ) ≤ 2 ^ n := by
  set b := Nat.clog 2 (n ^ 5) with hb
  have hn5 : 1 < n ^ 5 := Nat.one_lt_pow (by omega) (by omega)
  have hb0 : b ≠ 0 := (Nat.clog_pos one_lt_two hn5).ne'
  have hlow : n ^ 5 ≤ 2 ^ b := Nat.le_pow_clog one_lt_two _
  have hhigh : 2 ^ b ≤ 2 * n ^ 5 := by
    have hlt : 2 ^ b.pred < n ^ 5 := Nat.pow_pred_clog_lt_self 2 hn5
    rw [← Nat.succ_pred_eq_of_ne_zero hb0, pow_succ']
    exact Nat.mul_le_mul_left _ hlt.le
  have hsmall : 2 * n ^ 2 * 2 ^ b ≤ 2 ^ n := by
    refine (Nat.mul_le_mul_left _ hhigh).trans (le_trans ?_ h8)
    rw [show n ^ 8 = n * n ^ 7 by ring, show 2 * n ^ 2 * (2 * n ^ 5) = 4 * n ^ 7 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hbn : b < n := (Nat.pow_lt_pow_iff_right one_lt_two).1
    ((lt_mul_of_one_lt_left (Nat.two_pow_pos b)
      (by nlinarith [Nat.one_le_pow 2 n (by omega)])).trans_le hsmall)
  exact ⟨⟨b, hbn⟩, hb0, hlow, hhigh, hsmall⟩

/-- The rounds of all `d` levels leave at least `n ^ 6888` variables free in expectation, and
there are at most `n` of them. -/
private theorem pow_rounds_mul_le {b d T Q : ℕ} (hn : 8 ≤ n) (hb0 : b ≠ 0)
    (hb : 2 ^ b ≤ 2 * n ^ 5) (hT : 2 ^ (b * T) ≤ Q * (2 ^ (2 * b)) ^ d)
    (hQ : Q * n ^ (11 * d + 6888) ≤ 2 ^ n) : 2 ^ (b * T) * n ^ 6888 ≤ 2 ^ n ∧ T ≤ n := by
  have h2b : 2 ^ (2 * b) ≤ n ^ 11 := by
    rw [mul_comm, pow_mul]
    refine (Nat.pow_le_pow_left hb 2).trans ?_
    rw [show (2 * n ^ 5) ^ 2 = 4 * n ^ 10 by ring, show n ^ 11 = n * n ^ 10 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hfree : 2 ^ (b * T) * n ^ 6888 ≤ 2 ^ n := by
    refine le_trans ?_ hQ
    rw [pow_add, ← mul_assoc, pow_mul n 11]
    exact Nat.mul_le_mul_right _ (hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2b d)))
  refine ⟨hfree, (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_ hfree)⟩
  exact (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left T (Nat.pos_of_ne_zero hb0))).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))

/-- **Rounds that make a circuit shallow**: for a circuit of fewer than `2 ^ (n ^ 2) / 8` gates,
some at most `n` rounds leave every gate up to level `d` shallow and at least about
`n ^ 6888 / 2` variables free. -/
private theorem exists_rounds_shallowUpTo {g d : ℕ}
    {P : Program modGatewiseOracleSignature (2 ^ n) g} {cost : ModGatewiseOracleOp → ℕ} {O : ℕ → ℕ}
    (hn : 8 ≤ n) (hn0 : n ≠ 0)
    (hcost : ∀ op : ModGatewiseOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op)
    (hO : ∀ k q f, (P.lines k).op = .query q f → q ≤ O (P.depthsWith cost k))
    (hpos : ∀ i ∈ Icc 1 d, 1 ≤ O i)
    (hprod : (∏ i ∈ Icc 1 d, O i) * n ^ (11 * d + 6888) ≤ 2 ^ n) (hsize : 8 * g ≤ 2 ^ n ^ 2)
    (hK : (64 * n ^ 6) ^ 286 ≤ K) :
    ∃ (b : Fin n) (cs : List (Fin K → BinaryField n)), cs.length ≤ n ∧
      ShallowUpTo cost P d (polynomialRestrictions hn0 b cs) ∧
      n ^ 6888 ≤ 2 * #(polynomialRestrictions hn0 b cs).free + 1 := by
  have h8 : n ^ 8 ≤ 2 ^ n := (Nat.pow_le_pow_right (by omega) (by omega)).trans
    ((Nat.le_mul_of_pos_left _ (Finset.one_le_prod hpos)).trans hprod)
  obtain ⟨b, hb0, hlow, hhigh, hsmall⟩ := exists_bits_per_round hn h8
  obtain ⟨T, hT, hdeep⟩ := exists_rounds_dens_filter_not_shallowUpTo_le (by omega) hn0 b
    hlow hsmall hcost hO d hpos hK d le_rfl
  obtain ⟨hfree, hTn⟩ := pow_rounds_mul_le hn hb0 hhigh hT hprod
  set μ : ℝ := 2 ^ n * ((2 ^ (b : ℕ))⁻¹) ^ T with hμ
  have hμbig : (n ^ 6888 : ℕ) ≤ μ := by
    rw [hμ, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hfree
  have hK2 : 2 ≤ K := by
    have h4 : 2 ≤ n ^ 2 := le_trans (by omega : 2 ≤ n) (le_self_pow₀ (by omega) two_ne_zero)
    exact h4.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans (sq_mul_sq_le hn0 hK))
  have hfew := dens_filter_card_free_lt_le hn0 b hK2 (τ := T)
    (le_trans (by exact_mod_cast hn.trans (le_self_pow₀ (by omega) (by decide : (6888 : ℕ) ≠ 0)))
      hμbig)
  -- few gates are deep with probability at most `3 / 8`
  have hdeep' : (#{k | P.depthsWith cost k ≤ d} : ℝ) * (3 / 2 ^ n ^ 2) ≤ 3 / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith [show 8 * #{k | P.depthsWith cost k ≤ d} ≤ 2 ^ n ^ 2 from
      (Nat.mul_le_mul_left 8 ((card_le_univ _).trans_eq (Fintype.card_fin _))).trans hsize]
  -- some choice of rounds avoids both events
  obtain ⟨cs, hgood, hmany⟩ : ∃ cs : Fin T → Fin K → BinaryField n,
      ShallowUpTo cost P d (polynomialRestrictions hn0 b (List.ofFn cs)) ∧
      μ / 2 ≤ #(polynomialRestrictions hn0 b (List.ofFn cs)).free := by
    by_contra! h
    have hcover : (univ : Finset (Fin T → Fin K → BinaryField n)) ⊆
        ({cs | ¬ShallowUpTo cost P d (polynomialRestrictions hn0 b (List.ofFn cs))} :
          Finset _) ∪
        ({cs | (#(polynomialRestrictions hn0 b (List.ofFn cs)).free : ℝ) < μ / 2} :
          Finset _) := by
      intro cs _
      rw [mem_union, mem_filter, mem_filter]
      by_cases hg : ShallowUpTo cost P d (polynomialRestrictions hn0 b (List.ofFn cs))
      · exact Or.inr ⟨mem_univ _, h cs hg⟩
      · exact Or.inl ⟨mem_univ _, hg⟩
    cast_linarith [dens_univ.symm.le.trans ((dens_le_dens hcover).trans (dens_union_le _ _)),
      hdeep.trans hdeep']
  refine ⟨b, List.ofFn cs, by simpa using hTn, hgood, ?_⟩
  have : ((n ^ 6888 : ℕ) : ℝ) ≤ 2 * #(polynomialRestrictions hn0 b (List.ofFn cs)).free := by
    linarith
  exact (by exact_mod_cast this :
    n ^ 6888 ≤ 2 * #(polynomialRestrictions hn0 b (List.ofFn cs)).free).trans (Nat.le_succ _)

/-- **Theorem 52** [Chen et al., Theorem 52][ChenHiraharaOliveiraPichRajgopalSanthanam2020]. There
is a constant `c` such that the following holds for every depth bound `d` and all bounds
`O n i ≥ 1` on the number of arguments of the oracle gates on level `i` with
`(∏_{i = 1}^{d} O n i) n ^ k ≤ 2 ^ n` eventually, for every `k`, that is,
`∏ O i ≤ N / (log N) ^ ω(1)` for `N = 2 ^ n`. Measure levels by a cost `cost` charging every
operation with arguments other than negation. Then for every large `n`, a circuit of depth at most
`d` on `2 ^ n` inputs over the unbounded fan-in basis with oracle gates, each computing its own
function, whose oracle gates on level `i` have at most `O n i` arguments, and which accepts the
truth tables in `GapMCSP.yesSet (· ^ c)` and rejects those of the functions with no circuit of at
most `n ^ (2 * c)` gates over all gates of fan-in two (`Cslib.Circuits.fullInterpretation`), has
more than `2 ^ (n ^ 2) / 8` gates. Every circuit solving `GapMCSP[n ^ c, n ^ (2 c)]`, with both
sizes counted in gates of fan-in two as in Section 2.1 of the source or both over the De Morgan
basis (`GapMCSP.noSet`), accepts and rejects these tables. Depth and fan-in are measured on the
shape of the circuit over `modOracleSignature` (`ModGatewiseOracleOp.forget`). The modular gates
are read as `MOD_1` gates, which are constantly false. -/
theorem exists_eventually_two_pow_sq_lt_eight_mul_size :
    ∃ c : ℕ, ∀ (d : ℕ) (O : ℕ → ℕ → ℕ), (∀ n, ∀ i ∈ Finset.Icc 1 d, 1 ≤ O n i) →
      (∀ k, ∀ᶠ n in atTop, (∏ i ∈ Finset.Icc 1 d, O n i) * n ^ k ≤ 2 ^ n) →
      ∀ cost, ModOracleOp.IsLevelCost cost →
      ∀ᶠ n in atTop, ∀ C : Circuit modGatewiseOracleSignature (2 ^ n) 1,
        (C.mapOp ModGatewiseOracleOp.forget).depthWith cost ≤ d →
        OracleFanInByLevel (C.mapOp ModGatewiseOracleOp.forget).program cost (O n) →
        (∀ T, List.ofFn T ∈ yesSet (· ^ c) →
          C.eval (modGatewiseOracleInterpretation 1) T 0 = true) →
        (∀ T, (truthTable n).symm T ∉
            Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (n ^ (2 * c)) →
          C.eval (modGatewiseOracleInterpretation 1) T 0 = false) →
        2 ^ n ^ 2 < 8 * C.size := by
  refine ⟨1720, fun d O hpos hsmall cost hcost => ?_⟩
  filter_upwards [hsmall (11 * d + 6888), eventually_ge_atTop (55 * 64 ^ 286),
    eventually_ge_atTop 8] with n hprod hn hbig C hdepth hfan hyes hno
  by_contra! hsize
  have hn0 : n ≠ 0 := by omega
  -- the level cost and the fan-in bounds, read on the circuit itself
  have hcost' (op : ModGatewiseOracleOp) (h1 : op ≠ .base (.ac .not)) (h0 : op.arity ≠ 0) :
      1 ≤ cost (ModGatewiseOracleOp.forget op) := by
    refine hcost _ ?_ ((ModGatewiseOracleOp.forget.arity_eq op).trans_ne h0)
    cases op with
    | base o => exact fun h => h1 (congrArg _ (ModOracleOp.base.inj h))
    | query q f => exact fun h => ModOracleOp.noConfusion h
  change OracleFanInByLevel (C.program.mapOp ModGatewiseOracleOp.forget) cost (O n) at hfan
  have hfan' (k) (q) (f) (h : (C.program.lines k).op = .query q f) :
      q ≤ O n (C.program.depthsWith (cost ∘ ModGatewiseOracleOp.forget) k) := by
    rw [← C.program.depthsWith_mapOp (φ := ModGatewiseOracleOp.forget) cost]
    refine hfan k q ?_
    rw [Program.lines_mapOp, Line.mapOp_op, h]
    rfl
  rw [Circuit.depthWith_mapOp] at hdepth
  obtain ⟨K, hK, hK'⟩ : ∃ K, (64 * n ^ 6) ^ 286 ≤ K ∧ K ≤ 64 ^ 286 * n ^ 1716 :=
    ⟨_, le_rfl, (mul_pow_pow 64 n).le⟩
  obtain ⟨b, cs, hlen, hshallow, hfree⟩ :=
    exists_rounds_shallowUpTo hbig hn0 hcost' hfan' (hpos n) hprod hsize hK
  have hout : Shallow (n ^ 2) (polynomialRestrictions hn0 b cs)
      fun x => C.eval (modGatewiseOracleInterpretation 1) x 0 :=
    shallow_wire (le_trans (by decide : 2 ≤ 8 ^ 2) (Nat.pow_le_pow_left hbig 2)) hshallow
      (C.outputs 0) ((C.wireDepthsWith_outputs_le_depthWith _ 0).trans hdepth)
  rw [show (2 * 1720 : ℕ) = 3440 from rfl] at hno
  have hlt : #(polynomialRestrictions hn0 b cs).free <
      n ^ 2 + (n ^ 3440 + 1) * (2 * Nat.clog 2 (n + n ^ 3440 + 1) + 5) :=
    card_free_lt_of_gap (s₁ := fun m => m ^ 1720) (s₂ := fun m => m ^ 3440)
      (F := fun x => C.eval (modGatewiseOracleInterpretation 1) x 0) hout hyes hno
      (complexity_rounds_le hn hn0 b hK' cs hlen)
  have hdesc := description_lt hbig hfree
  omega

/-- **Theorem 52 for one oracle language**: the bound of
`exists_eventually_two_pow_sq_lt_eight_mul_size` for the circuits over `modOracleSignature`, whose
oracle gates all answer one language `A`, as in Definition 11 of the source. The language may be
chosen separately for every circuit. -/
theorem exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle :
    ∃ c : ℕ, ∀ (d : ℕ) (O : ℕ → ℕ → ℕ), (∀ n, ∀ i ∈ Finset.Icc 1 d, 1 ≤ O n i) →
      (∀ k, ∀ᶠ n in atTop, (∏ i ∈ Finset.Icc 1 d, O n i) * n ^ k ≤ 2 ^ n) →
      ∀ cost, ModOracleOp.IsLevelCost cost →
      ∀ᶠ n in atTop, ∀ (A : Language Bool) (C : Circuit modOracleSignature (2 ^ n) 1),
        C.depthWith cost ≤ d → OracleFanInByLevel C.program cost (O n) →
        (∀ T, List.ofFn T ∈ yesSet (· ^ c) → C.eval (modOracleInterpretation 1 A) T 0 = true) →
        (∀ T, (truthTable n).symm T ∉
            Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (n ^ (2 * c)) →
          C.eval (modOracleInterpretation 1 A) T 0 = false) →
        2 ^ n ^ 2 < 8 * C.size := by
  obtain ⟨c, h⟩ := exists_eventually_two_pow_sq_lt_eight_mul_size
  refine ⟨c, fun d O hpos hsmall cost hcost => ?_⟩
  filter_upwards [h d O hpos hsmall cost hcost] with n hn A C hdepth hfan hyes hno
  have hshape : (C.mapOp (ModOracleOp.toGatewise A)).mapOp ModGatewiseOracleOp.forget = C := by
    rw [← Circuit.mapOp_comp, ModGatewiseOracleOp.forget_comp_toGatewise, Circuit.mapOp_id]
  have heval (T : Fin (2 ^ n) → Bool) :
      (C.mapOp (ModOracleOp.toGatewise A)).eval (modGatewiseOracleInterpretation 1) T 0 =
        C.eval (modOracleInterpretation 1 A) T 0 :=
    congrFun (C.eval_mapOp (I := modOracleInterpretation 1 A) T) 0
  have hbound := hn (C.mapOp (ModOracleOp.toGatewise A)) (by rwa [hshape]) (by rwa [hshape])
    (fun T hT => (heval T).trans (hyes T hT)) fun T hT => (heval T).trans (hno T hT)
  rwa [Circuit.size_mapOp] at hbound

end Cslib.GapMCSP
