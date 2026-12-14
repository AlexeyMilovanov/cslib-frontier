/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BinaryField
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import Mathlib.Algebra.BigOperators.Expect
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Sampling

/-!
# Polynomial restrictions with small circuit completions

A polynomial over the binary field hashes each address of a truth table. A prefix of the hash
determines whether its entry remains free. The next bit supplies the value of a fixed entry.

## Main results

* `Cslib.MCSP.complexity_polynomialRestriction_fill_false_le`: assigning zero to the free bits
  gives a truth table of a circuit of size at most `m + d * (13 * m ^ 2 + 8 * m) + 2 * b + 3`,
  where `m` is the arity, `d` the number of coefficients, and `b` the prefix length.
* `Cslib.MCSP.complexity_polynomialRestrictions_fill_false_le` gives the corresponding bound
  for a list of rounds, linear in the number of rounds.
* `Cslib.MCSP.polynomialRestrictions_apply`, `Cslib.MCSP.fill_polynomialRestrictions_append`: how
  rounds compose.
* `Cslib.MCSP.dens_filter_polynomialRestrictions_eq_none`: the probability that independent
  rounds leave an address free.
-/

public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean BitString
open scoped BigOperators Finset

variable {m d : ℕ}

/-- Bits of the polynomial hash at a binary-field input point in power-basis coordinates. -/
noncomputable def polynomialHashWord (hm : m ≠ 0) (coeff : Fin d → BinaryField m)
    (x : BitString m) : BitString m :=
  BinaryField.equivBits hm (Probability.polynomialHash coeff ((BinaryField.equivBits hm).symm x))

/-- At up to `d` distinct addresses the polynomial hash words are independent and uniform. -/
theorem isKWiseIndependentHash_polynomialRestriction_words (hm : m ≠ 0) :
    Probability.IsKWiseIndependentHash d
      (fun (coeff : Fin d → BinaryField m) (i : Fin (2 ^ m)) =>
        polynomialHashWord hm coeff ((BitString.equivFin m).symm i)) :=
  Probability.IsKWiseIndependentHash.map_equiv
    ((Probability.isKWiseIndependentHash_polynomialHash d).comp
      ((BinaryField.equivBits hm).symm.injective.comp (BitString.equivFin m).symm.injective))
    (BinaryField.equivBits hm).toEquiv

private def keep (b : Fin m) (word : BitString m) : Bool :=
  decide (∀ i : Fin b.val, word (i.castLE (Nat.le_of_lt b.isLt)) = false)

/-- Decode a hash word. The first `b.val` bits must all be zero to leave the entry free.
Otherwise use the next bit as the fixed value. -/
def decodeRestrictionWord (b : Fin m) (word : BitString m) : Option Bool :=
  if keep b word then none else some (word b)

/-- A polynomial restriction uses the hash of each address in `MCSP.truthTable` order. -/
@[expose] noncomputable def polynomialRestriction (hm : m ≠ 0) (coeff : Fin d → BinaryField m)
    (b : Fin m) : PartialAssignment (Fin (2 ^ m)) := fun i =>
  decodeRestrictionWord b (polynomialHashWord hm coeff ((BitString.equivFin m).symm i))

private theorem complexity_keep_and_fixedValue_le (hm : m ≠ 0)
    (coeff : Fin d → BinaryField m) (b : Fin m) :
    complexity interpretation (single fun x => keep b (polynomialHashWord hm coeff x)) ≤
      m + d * (13 * m ^ 2 + 8 * m) + 2 * b.val + 1 ∧
    complexity interpretation (single fun x =>
      !keep b (polynomialHashWord hm coeff x) && polynomialHashWord hm coeff x b) ≤
      m + d * (13 * m ^ 2 + 8 * m) + 2 * b.val + 3 := by
  let w := polynomialHashWord hm coeff
  let available := Set.range fun j x => w x j
  obtain ⟨q, hq, hsize⟩ := exists_binaryFieldPolynomial_circuit hm coeff
  have hEval (j : Fin m) : (fun x => q.eval interpretation x j) = fun x => w x j := by
    funext x
    exact congrFun (hq x) j
  have hpoly : Synthesis interpretation (inputs m) available
      (m + d * (13 * m ^ 2 + 8 * m)) := by
    refine (Synthesis.circuit (s := inputs m) q (fun i x => x i) (fun i => ⟨i, rfl⟩)).mono
      Set.Subset.rfl ?_ hsize
    rintro _ ⟨j, rfl⟩
    exact ⟨j, hEval j⟩
  let bit (i : Fin b.val) (x : BitString m) := w x (i.castLE (Nat.le_of_lt b.isLt))
  have hliteral (i : Fin b.val) :
      Synthesis interpretation available {fun x => decide (bit i x = false)} 1 :=
    have hi : bit i ∈ available := ⟨i.castLE (Nat.le_of_lt b.isLt), rfl⟩
    Synthesis.literal hi false
  have hkeep : Synthesis interpretation available {fun x => keep b (w x)} (2 * b.val + 1) := by
    have H := Synthesis.forall_mem Finset.univ (fun i x => decide (bit i x = false))
      (fun _ => 1) (fun i _ => hliteral i)
    refine (H.congr_iff fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · simp [bit, keep]
    · simp [Nat.mul_comm]
  have hvalue : Synthesis interpretation available {fun x => w x b} 0 :=
    .of_mem ⟨b, rfl⟩
  have derive {f : BooleanFunction m} {k : ℕ} (H : Synthesis interpretation available {f} k) :
      complexity interpretation (single f) ≤ (m + d * (13 * m ^ 2 + 8 * m)) + k :=
    ((hpoly.comp (H.mono Set.subset_union_right Set.Subset.rfl le_rfl)).mono
      Set.Subset.rfl Set.subset_union_right le_rfl).complexity_le
  exact ⟨(derive hkeep).trans (by omega), (derive (hkeep.not.and hvalue)).trans (by omega)⟩

/-- Filling the free entries with zero gives a truth table with a small De Morgan circuit.
The polynomial evaluation is shared by the prefix test and the bit at index `b`. -/
theorem complexity_polynomialRestriction_fill_false_le (hm : m ≠ 0)
    (coeff : Fin d → BinaryField m) (b : Fin m) :
    complexity interpretation (single ((truthTable m).symm
      ((polynomialRestriction hm coeff b).fill (fun _ => false)))) ≤
        m + d * (13 * m ^ 2 + 8 * m) + 2 * b.val + 3 := by
  let w := polynomialHashWord hm coeff
  have hcompletion : (truthTable m).symm ((polynomialRestriction hm coeff b).fill (fun _ => false))
      = (fun x => !keep b (w x) && w x b) := by
    funext x
    simp only [truthTable_symm_apply, PartialAssignment.fill, polynomialRestriction,
      Equiv.symm_apply_apply, decodeRestrictionWord]
    change (ite (keep b (w x) = true) none (some (w x b))).getD false = _
    cases keep b (w x) <;> simp
  rw [hcompletion]
  exact (complexity_keep_and_fixedValue_le hm coeff b).2


/-- Apply the rounds in list order. A bit fixed by an earlier round stays fixed. -/
noncomputable def polynomialRestrictions (hm : m ≠ 0) (b : Fin m) :
    List (Fin d → BinaryField m) → PartialAssignment (Fin (2 ^ m))
  | [] => PartialAssignment.empty
  | c :: cs => fun i =>
    match polynomialRestriction hm c b i with
    | none => polynomialRestrictions hm b cs i
    | some v => some v

@[simp] theorem polynomialRestrictions_nil (hm : m ≠ 0) (b : Fin m) :
    polynomialRestrictions (d := d) hm b [] = PartialAssignment.empty := by
  rw [polynomialRestrictions]

/-- A list of rounds fixes a position as the first round that fixes it. -/
theorem polynomialRestrictions_apply (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (i : Fin (2 ^ m)) :
    polynomialRestrictions hm b cs i = cs.findSome? fun c => polynomialRestriction hm c b i := by
  induction cs with
  | nil => rw [polynomialRestrictions]; rfl
  | cons c cs ih =>
    rw [polynomialRestrictions, List.findSome?_cons, ← ih]
    dsimp only
    cases polynomialRestriction hm c b i <;> rfl

/-- A single round is its polynomial restriction. -/
@[simp] theorem polynomialRestrictions_singleton (hm : m ≠ 0) (b : Fin m)
    (c : Fin d → BinaryField m) :
    polynomialRestrictions hm b [c] = polynomialRestriction hm c b := by
  funext i
  rw [polynomialRestrictions_apply, List.findSome?_cons]
  cases polynomialRestriction hm c b i <;> rfl

/-- Later rounds only fix positions that the earlier rounds leave free. -/
theorem extends_polynomialRestrictions_append (hm : m ≠ 0) (b : Fin m)
    (cs cs' : List (Fin d → BinaryField m)) :
    (polynomialRestrictions hm b (cs ++ cs')).Extends (polynomialRestrictions hm b cs) := by
  intro i v h
  rw [polynomialRestrictions_apply] at h ⊢
  rw [List.findSome?_append, h, Option.some_or]

/-- Completion of a composed restriction equals successive completion by its individual rounds,
with an earlier round taking precedence. -/
theorem fill_polynomialRestrictions (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (x : BitString (2 ^ m)) :
    (polynomialRestrictions hm b cs).fill x =
      cs.foldr (fun c z => (polynomialRestriction hm c b).fill z) x := by
  induction cs with
  | nil => simp [polynomialRestrictions]
  | cons c cs ih =>
    rw [List.foldr_cons, ← ih]
    funext i
    simp only [PartialAssignment.fill, polynomialRestrictions]
    cases polynomialRestriction hm c b i <;> rfl

/-- Completion after concatenated rounds is completion by the later rounds and then by the earlier
ones. -/
theorem fill_polynomialRestrictions_append (hm : m ≠ 0) (b : Fin m)
    (cs cs' : List (Fin d → BinaryField m)) (x : BitString (2 ^ m)) :
    (polynomialRestrictions hm b (cs ++ cs')).fill x =
      (polynomialRestrictions hm b cs).fill ((polynomialRestrictions hm b cs').fill x) := by
  simp only [fill_polynomialRestrictions, List.foldr_append]

/-- A list of rounds has a zero completion with circuit size at most linear in the number of
rounds, with an explicit bound accounting for the field evaluations and Boolean selectors. -/
theorem complexity_polynomialRestrictions_fill_false_le (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) :
    complexity interpretation (single ((truthTable m).symm
      ((polynomialRestrictions hm b cs).fill (fun _ => false)))) ≤
        1 + cs.length * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) := by
  induction cs with
  | nil =>
    change complexity interpretation (single fun _ => false) ≤ _
    exact (Synthesis.const (s := inputs m) false).complexity_le.trans (by simp)
  | cons c cs ih =>
    let w := polynomialHashWord hm c
    let tail := (truthTable m).symm ((polynomialRestrictions hm b cs).fill (fun _ => false))
    have hcomp : (truthTable m).symm ((polynomialRestrictions hm b (c :: cs)).fill
        (fun _ => false)) = fun x => (keep b (w x) && tail x) || (!keep b (w x) && w x b) := by
      funext x
      simp only [fill_polynomialRestrictions, List.foldr_cons, truthTable_symm_apply]
      rw [← fill_polynomialRestrictions hm b cs]
      simp only [PartialAssignment.fill, polynomialRestriction, Equiv.symm_apply_apply,
        decodeRestrictionWord]
      change (ite (keep b (w x) = true) none (some (w x b))).getD (tail x) = _
      cases keep b (w x) <;> simp
    rw [hcomp]
    obtain ⟨hKeep, hValue⟩ := complexity_keep_and_fixedValue_le hm c b
    change complexity interpretation (single fun x => keep b (w x)) ≤ _ at hKeep
    change complexity interpretation (single fun x => !keep b (w x) && w x b) ≤ _ at hValue
    have hAnd := complexity_and_le (fun x => keep b (w x)) tail
    have hOr := complexity_or_le (fun x => keep b (w x) && tail x)
      (fun x => !keep b (w x) && w x b)
    change complexity interpretation (single tail) ≤ _ at ih
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    refine hOr.trans ((Nat.add_le_add_right
      (Nat.add_le_add
        (hAnd.trans (Nat.add_le_add_right (Nat.add_le_add hKeep ih) 1))
        hValue) 1).trans ?_)
    omega


private theorem expect_keep (b : Fin m) :
    (𝔼 w : BitString m, if keep b w then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ b.val)⁻¹ := by
  classical
  let e : Fin b.val ↪ Fin m := Fin.castLEEmb (Nat.le_of_lt b.isLt)
  let T := (Finset.univ : Finset (Fin b.val)).map e
  have hc : #T = b.val := by simp [T]
  have hh := Probability.isKWiseIndependentHash_id (X := Fin m) (Y := Bool) b.val
  have h := hh.dens_filter_restrict_eq (T := T) hc.le (fun _ => false)
  rw [hc, Fintype.card_bool, Nat.cast_ofNat] at h
  have hfilter : ({w : BitString m | keep b w = true} : Finset (BitString m)) =
      Finset.univ.filter (fun w : BitString m => T.restrict w = fun _ : T => false) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, keep, decide_eq_true_eq]
    constructor
    · intro hw
      funext j
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
      change w j.val = false
      rw [← hi]
      exact hw i
    · intro hw i
      exact congrFun hw ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩
  rw [Fintype.expect_boole, hfilter]
  simpa using h

/-- The probability that an independently uniform hash word leaves its position free. -/
theorem expect_decodeRestrictionWord_none (b : Fin m) :
    (𝔼 w : BitString m, if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0) =
      ((2 : ℚ≥0) ^ b.val)⁻¹ := by
  simpa only [decodeRestrictionWord, ite_eq_left_iff, Option.some_ne_none, imp_false, not_not]
    using expect_keep b

/-- Among fixed positions the two Boolean values have equal mass, by flipping the sign bit. -/
theorem expect_decodeRestrictionWord_some_eq (b : Fin m) (v : Bool) :
    (𝔼 w : BitString m, if decodeRestrictionWord b w = some v then (1 : ℚ≥0) else 0) =
      𝔼 w : BitString m, if decodeRestrictionWord b w = some false then (1 : ℚ≥0) else 0 := by
  cases v
  · rfl
  · let flip (w : BitString m) := Function.update w b (!(w b))
    have hinv : Function.Involutive flip := by
      intro w
      funext j
      by_cases hj : j = b
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne hj]
    have hkeep (w : BitString m) : keep b (flip w) = keep b w := by
      unfold keep
      congr 1
      apply propext
      refine forall_congr' fun i => ?_
      have hne : i.castLE (Nat.le_of_lt b.isLt) ≠ b :=
        fun h => (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)
      rw [show flip w (i.castLE (Nat.le_of_lt b.isLt)) = w (i.castLE (Nat.le_of_lt b.isLt))
        from Function.update_of_ne hne _ _]
    refine Fintype.expect_equiv hinv.toPerm _ _ fun w => ?_
    change (if decodeRestrictionWord b w = some true then (1 : ℚ≥0) else 0) =
      if decodeRestrictionWord b (flip w) = some false then 1 else 0
    simp only [decodeRestrictionWord, hkeep]
    by_cases hk : keep b w = true
    · simp [hk]
    · by_cases hw : w b = true
      · simp [hk, flip, hw]
      · simp [hk, flip, Bool.eq_false_of_not_eq_true hw]

private theorem expect_keep_polynomial (hm : m ≠ 0) (hd : 1 ≤ d) (b : Fin m)
    (i : Fin (2 ^ m)) :
    (𝔼 c : Fin d → BinaryField m,
      if keep b (polynomialHashWord hm c ((BitString.equivFin m).symm i))
        then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ b.val)⁻¹ := by
  have h := (isKWiseIndependentHash_polynomialRestriction_words (d := d) hm).expect_prod
    (T := {i}) (by simpa using hd) (fun _ w => if keep b w then (1 : ℚ≥0) else 0)
  simpa only [Finset.prod_singleton, expect_keep] using h

private theorem polynomialRestrictions_eq_none_iff (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (i : Fin (2 ^ m)) :
    polynomialRestrictions hm b cs i = none ↔
      ∀ c ∈ cs, keep b (polynomialHashWord hm c ((BitString.equivFin m).symm i)) = true := by
  induction cs with
  | nil => simp [polynomialRestrictions]
  | cons c cs ih =>
    rw [polynomialRestrictions]
    simp only [polynomialRestriction, decodeRestrictionWord, List.forall_mem_cons]
    cases keep b (polynomialHashWord hm c ((BitString.equivFin m).symm i)) <;> simp [ih]

/-- With independently sampled seed vectors, `r` rounds all leave a given address free with
probability `2 ^ (-b.val r)`. -/
theorem dens_filter_polynomialRestrictions_eq_none (hm : m ≠ 0) (hd : 1 ≤ d) (b : Fin m)
    (r : ℕ) (i : Fin (2 ^ m)) :
    Finset.dens {cs : Fin r → Fin d → BinaryField m |
        polynomialRestrictions hm b (List.ofFn cs) i = none} =
      (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r := by
  classical
  have h : ({cs : Fin r → Fin d → BinaryField m |
        polynomialRestrictions hm b (List.ofFn cs) i = none} : Finset _) =
      Fintype.piFinset fun _ : Fin r =>
        {c | keep b (polynomialHashWord hm c ((BitString.equivFin m).symm i)) = true} := by
    ext cs
    simp [polynomialRestrictions_eq_none_iff, List.mem_ofFn]
  have hone : Finset.dens
      {c : Fin d → BinaryField m |
        keep b (polynomialHashWord hm c ((BitString.equivFin m).symm i)) = true} =
      ((2 : ℚ≥0) ^ b.val)⁻¹ := by
    rw [← expect_keep_polynomial hm hd b i, Fintype.expect_boole, NNRat.cast_id]
  rw [h, Fintype.dens_piFinset_const, hone, Fintype.card_fin]

/-- With independently sampled seed vectors, each round keeps a given address with probability
`2 ^ (-b.val)`. Summing the survival probabilities over the addresses gives the mean free count. -/
theorem expect_card_free_polynomialRestrictions_eq (hm : m ≠ 0) (hd : 1 ≤ d)
    (b : Fin m) (r : ℕ) :
    (𝔼 cs : Fin r → Fin d → BinaryField m,
      (#(polynomialRestrictions hm b (List.ofFn cs)).free : ℚ≥0)) =
      (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r := by
  classical
  let live (i : Fin (2 ^ m)) (c : Fin d → BinaryField m) : ℚ≥0 :=
    if keep b (polynomialHashWord hm c ((BitString.equivFin m).symm i)) then 1 else 0
  have hprod (cs : Fin r → Fin d → BinaryField m) (i : Fin (2 ^ m)) :
      (if i ∈ (polynomialRestrictions hm b (List.ofFn cs)).free then (1 : ℚ≥0) else 0) =
        ∏ j, live i (cs j) := by
    have H : i ∈ (polynomialRestrictions hm b (List.ofFn cs)).free ↔
        ∀ j, keep b (polynomialHashWord hm (cs j) ((BitString.equivFin m).symm i)) = true := by
      rw [PartialAssignment.mem_free, polynomialRestrictions_eq_none_iff]
      simp [List.mem_ofFn]
    simp only [H]
    by_cases h : ∀ j, keep b (polynomialHashWord hm (cs j) ((BitString.equivFin m).symm i)) = true
    · simp [live, h]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      simp only [show ¬ (∀ k,
        keep b (polynomialHashWord hm (cs k) ((BitString.equivFin m).symm i)) = true)
          from fun hall => hj (hall j), ite_false]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [live, hj])
  have hcard (cs : Fin r → Fin d → BinaryField m) :
      (#(polynomialRestrictions hm b (List.ofFn cs)).free : ℚ≥0) =
        ∑ i, ∏ j, live i (cs j) := by
    simp_rw [← hprod]
    simp [Finset.sum_boole, PartialAssignment.free]
  simp_rw [hcard]
  rw [Finset.expect_sum_comm]
  have hmean (i : Fin (2 ^ m)) : (𝔼 cs : Fin r → Fin d → BinaryField m, ∏ j, live i (cs j)) =
      (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r := by
    have h := (Probability.isKWiseIndependentHash_id
      (X := Fin r) (Y := Fin d → BinaryField m) r).expect_prod
        (T := Finset.univ) (by simp) (fun _ => live i)
    simp only [id_eq] at h
    rw [h]
    simp [live, expect_keep_polynomial hm hd b i]
  simp [hmean]

end Cslib.MCSP
