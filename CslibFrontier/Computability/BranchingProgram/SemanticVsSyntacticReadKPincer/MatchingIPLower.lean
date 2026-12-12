/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPGraph
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.BalancedRectangleCover
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingCrossEdges
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixLower
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`ℤ` Lindsey Bound and All-`k` Syntactic Read-`k` Lower Bounds for `matchingIP`

Proves the pure-`ℤ` two-sided inner-product Lindsey bound (`boolIP_mono_rect_bound`), the
matching-induced `permIP` balanced-rectangle density bound
(`two_pow_sub_one_le_feet_of_permIP_cover`), and the all-`k` exponential lower bounds for
`matchingIP m` against syntactic read-`k` `NBP ∪ coNBP`
(`matchingIP_readK_nbp_coNbp_lower_bound` and `matchingIP_readK_nbp_coNbp_log_lower_bound`,
after Borodin–Razborov–Smolensky 1993, Jukna 1995, and Savický–Žák 2000).

## Main definitions

* `Cslib.BranchingPrograms.permIP`: `𝔽₂` inner product of a vertex payload `y : Fin (2 * m) → Bool`
  across the unordered edges of a permutation `μ : Equiv.Perm (Fin (2 * m))`.

## Main results

* `Cslib.BranchingPrograms.two_pow_sub_one_le_feet_of_permIP_cover`: reusable cover-size lower
  bound (`2 ^ (q - 1) ≤ feet.length`) whenever a left slice equals `permIP μP.val` and every
  balanced-rectangle foot contains at least `r ≥ q + 1` cross-edges of `μP`.
* `Cslib.BranchingPrograms.matchingIP_readK_nbp_coNbp_lower_bound`: for all `k ≥ 1`,
  `m ≥ 2176 * 4 ^ k`, and `b : Bool`, every syntactic read-`k` `NBP` computing
  `matchingIP m · = b` satisfies
  `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`.
* `Cslib.BranchingPrograms.matchingIP_readK_nbp_coNbp_log_lower_bound`: logarithmic form
  `Nat.log 2 (m / (S + 1)) ≤ 2 * k + 2 * Nat.log 2 k + 15`.

## Implementation notes

* The Lindsey bound `boolIP_mono_rect_bound` works entirely in `ℤ` via `boolChi : Bool → ℤ`
  (`±1` characters), Mathlib's Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`), and character
  orthogonality (`sum_boolChi_boolIP`), avoiding `Real` or `Matrix` imports.
* Both `matchingIP` and `hamPathIP` share `permIP`, `two_pow_sub_one_le_feet_of_permIP_cover`,
  and the parameter-arithmetic lemmas (`two_pow_mul_sub_pow_le`, `feet_mul_sub_pow_lt`,
  `div_sixteen_mul_two_pow`, `readK_two_pow_setup`, `readK_matching_params`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Pure-`ℤ` Lindsey bound for shifted Boolean inner product -/

section BoolIPLindsey

private def boolChi (b : Bool) : ℤ := if b then -1 else 1

private theorem boolChi_xor (a b : Bool) : boolChi (xor a b) = boolChi a * boolChi b := by
  cases a <;> cases b <;> rfl

private theorem boolChi_sq (b : Bool) : boolChi b ^ 2 = 1 := by
  cases b <;> rfl

private theorem foldl_xor_add {α : Type*} (l : List α) (t₁ t₂ : α → Bool) :
    l.foldl (fun a p => if xor (t₁ p) (t₂ p) then !a else a) false =
      xor (l.foldl (fun a p => if t₁ p then !a else a) false)
        (l.foldl (fun a p => if t₂ p then !a else a) false) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [foldl_xor_bool rest (fun q => xor (t₁ q) (t₂ q)),
      foldl_xor_bool rest t₁, foldl_xor_bool rest t₂, ih]
    cases t₁ p <;> cases t₂ p <;>
      cases rest.foldl (fun a q => if t₁ q then !a else a) false <;>
      cases rest.foldl (fun a q => if t₂ q then !a else a) false <;> rfl

private def boolIP {r : ℕ} (x y : Fin r → Bool) : Bool :=
  (List.finRange r).foldl (fun a i => if x i && y i then !a else a) false

private theorem boolIP_xor_right {r : ℕ} (x y₁ y₂ : Fin r → Bool) :
    boolIP x (fun i => xor (y₁ i) (y₂ i)) = xor (boolIP x y₁) (boolIP x y₂) := by
  dsimp only [boolIP]
  have hfun : (fun i : Fin r => x i && xor (y₁ i) (y₂ i)) =
      fun i => xor (x i && y₁ i) (x i && y₂ i) := by
    funext i
    cases x i <;> cases y₁ i <;> cases y₂ i <;> rfl
  have hcongr : (List.finRange r).foldl (fun a i => if x i && xor (y₁ i) (y₂ i) then !a else a)
      false =
      (List.finRange r).foldl (fun a i => if xor (x i && y₁ i) (x i && y₂ i) then !a else a)
        false := by
    congr 1
    funext a i
    rw [congrFun hfun i]
  rw [hcongr]
  exact foldl_xor_add (List.finRange r) (fun i => x i && y₁ i) (fun i => x i && y₂ i)

private theorem boolIP_update_true {r : ℕ} (x y : Fin r → Bool) (i₀ : Fin r) (hy : y i₀ = true) :
    boolIP (Function.update x i₀ (!x i₀)) y = !(boolIP x y) := by
  have hrec : ∀ l : List (Fin r), l.Nodup →
      l.foldl (fun a i => if Function.update x i₀ (!x i₀) i && y i then !a else a) false =
        if i₀ ∈ l then !(l.foldl (fun a i => if x i && y i then !a else a) false)
        else l.foldl (fun a i => if x i && y i then !a else a) false := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons i t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      rw [foldl_xor_bool t (fun j => Function.update x i₀ (!x i₀) j && y j),
        foldl_xor_bool t (fun j => x j && y j), ih hnd.right]
      by_cases hi : i = i₀
      · subst hi
        have hnot : i ∉ t := hnd.left
        simp only [true_or, hnot, ↓reduceIte, Function.update_self, hy, Bool.and_true]
        cases x i <;> cases t.foldl (fun a j => if x j && y j then !a else a) false <;> rfl
      · have hne : i₀ ≠ i := Ne.symm hi
        simp only [hne, false_or, Function.update_of_ne hi]
        by_cases hmem : i₀ ∈ t
        · simp only [hmem, ↓reduceIte]
          cases x i <;> cases y i <;>
            cases t.foldl (fun a j => if x j && y j then !a else a) false <;> rfl
        · simp only [hmem, ↓reduceIte]
  simpa only [boolIP, List.mem_finRange, ↓reduceIte] using
    hrec (List.finRange r) (List.nodup_finRange r)

private theorem sum_boolChi_boolIP {r : ℕ} (d : Fin r → Bool) :
    (∑ x : Fin r → Bool, boolChi (boolIP x d)) = if d = fun _ => false then (2 ^ r : ℤ) else 0 := by
  by_cases hd : d = fun _ => false
  · subst hd
    rw [ite_eq_left rfl]
    have h0 : ∀ x : Fin r → Bool, boolIP x (fun _ => false) = false := fun x => by
      dsimp only [boolIP]
      generalize List.finRange r = l
      induction l with
      | nil => rfl
      | cons _ t ih =>
        simpa only [List.foldl_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using ih
    simp [h0, boolChi]
  · rw [ite_eq_right hd]
    have hex : ∃ i₀ : Fin r, d i₀ = true := by
      by_contra hall
      push Not at hall
      exact hd (funext fun i => Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    let flip (x : Fin r → Bool) : Fin r → Bool := Function.update x i₀ (!x i₀)
    have hflip_invol : Function.Involutive flip := fun x => by
      funext i
      by_cases h : i = i₀ <;> simp [flip, h]
    have hneg : ∑ x : Fin r → Bool, boolChi (boolIP x d) =
        -(∑ x : Fin r → Bool, boolChi (boolIP x d)) := by
      calc ∑ x : Fin r → Bool, boolChi (boolIP x d)
          = ∑ x : Fin r → Bool, boolChi (boolIP (flip x) d) :=
            (Equiv.sum_comp (hflip_invol.toPerm flip) fun x => boolChi (boolIP x d)).symm
        _ = ∑ x : Fin r → Bool, -boolChi (boolIP x d) :=
            Finset.sum_congr rfl fun x _ => by
              rw [boolIP_update_true x d i₀ hi₀]
              cases boolIP x d <;> rfl
        _ = -(∑ x : Fin r → Bool, boolChi (boolIP x d)) :=
            Finset.sum_neg_distrib (f := fun x => boolChi (boolIP x d))
    omega

/-- Pure-`ℤ` Lindsey lemma: any monochromatic rectangle `P × Q` for a shifted Boolean inner product
`xor (f x) (xor (g y) (boolIP x y))` satisfies `P.card * Q.card ≤ 2 ^ r`. -/
private theorem boolIP_mono_rect_bound {r : ℕ} (P Q : Finset (Fin r → Bool))
    (f g : (Fin r → Bool) → Bool) (b : Bool)
    (hmono : ∀ x ∈ P, ∀ y ∈ Q, xor (f x) (xor (g y) (boolIP x y)) = b) :
    P.card * Q.card ≤ 2 ^ r := by
  let S : ℤ := ∑ x ∈ P, ∑ y ∈ Q, boolChi (f x) * (boolChi (g y) * boolChi (boolIP x y))
  -- Monochromaticity gives `S^2 = (|P| * |Q|)^2`.
  have hS_eq : S = boolChi b * ((P.card : ℤ) * (Q.card : ℤ)) := by
    calc S = ∑ _x ∈ P, ∑ _y ∈ Q, boolChi b :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [← boolChi_xor, ← boolChi_xor, hmono x hx y hy]
      _ = boolChi b * ((P.card : ℤ) * (Q.card : ℤ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hS_sq : S ^ 2 = ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 := by
    rw [hS_eq, mul_pow, boolChi_sq, one_mul]
  -- Apply Cauchy–Schwarz over `x ∈ P` and Parseval over all `x : Fin r → Bool`.
  have hcs : S ^ 2 ≤ (P.card : ℤ) * ∑ x ∈ P,
      (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun x => ∑ y ∈ Q, boolChi (f x) * (boolChi (g y) * boolChi (boolIP x y)))
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _))
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, mul_pow, boolChi_sq, one_mul]
  have hsum_all : ∑ x ∈ P, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 ≤
      ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hparseval : ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 =
      (Q.card : ℤ) * (2 ^ r : ℤ) := by
    have hexpand :
        (∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2) =
        ∑ y₁ ∈ Q, ∑ y₂ ∈ Q, boolChi (g y₁) * boolChi (g y₂) *
          ∑ x : Fin r → Bool, boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i))) := by
      sum_ring [boolIP_xor_right, boolChi_xor]
    rw [hexpand]
    have hdiag : ∀ y₁ ∈ Q, ∑ y₂ ∈ Q, boolChi (g y₁) * boolChi (g y₂) *
        (∑ x : Fin r → Bool, boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i)))) = (2 ^ r : ℤ) := by
      intro y₁ hy₁
      rw [Finset.sum_eq_single y₁]
      · have h0 : (fun i => xor (y₁ i) (y₁ i)) = fun _ => false := funext fun i => Bool.xor_self _
        rw [h0, sum_boolChi_boolIP, ite_eq_left rfl, ← sq, boolChi_sq, one_mul]
      · intro y₂ _ hne
        have hne0 : (fun i => xor (y₁ i) (y₂ i)) ≠ fun _ => false := fun h =>
          hne (funext fun i => by
            have hi := congrFun h i
            revert hi
            cases y₁ i <;> cases y₂ i <;> decide)
        rw [sum_boolChi_boolIP, ite_eq_right hne0, mul_zero]
      · intro hnot
        exact absurd hy₁ hnot
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  have hsq_le : ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 ≤
      ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by
    calc ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 = S ^ 2 := hS_sq.symm
      _ ≤ (P.card : ℤ) * ∑ x ∈ P, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 := hcs
      _ ≤ (P.card : ℤ) * ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
      _ = ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by
          rw [hparseval]
          ring
  rcases Nat.eq_zero_or_pos (P.card * Q.card) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hposZ : (0 : ℤ) < (P.card : ℤ) * (Q.card : ℤ) := by exact_mod_cast hpos
    have hleZ : (P.card : ℤ) * (Q.card : ℤ) ≤ (2 ^ r : ℤ) := by
      have hsq' : ((P.card : ℤ) * (Q.card : ℤ)) * ((P.card : ℤ) * (Q.card : ℤ)) ≤
          ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by rwa [← sq]
      exact le_of_mul_le_mul_left hsq' hposZ
    exact_mod_cast hleZ

end BoolIPLindsey

/-! ### Involution inner product `permIP` and balanced-rectangle cover bound -/

/-- `𝔽₂` inner product of a vertex payload `y` summed over all ordered pairs `u < v` with
`μ u = v`. -/
@[expose]
def permIP {m : ℕ} (μ : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → Bool) : Bool :=
  (List.finRange (2 * m)).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if u < v then
        if decide (μ u = v) && y u && y v then !a else a
      else a) acc) false

/-- The Cartesian product list of all ordered pairs `(u, v)` in `Fin n × Fin n` is nodup. -/
theorem nodup_finRange_pairs (n : ℕ) :
    ((List.finRange n).flatMap fun v => (List.finRange n).map fun u => (u, v)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).left), ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun {_ _} _ _ hne p hp1 hp2 => ?_
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).right.symm

section PermIPDensity

variable {m : ℕ}

/-- Flipping `y (μ 0)` while `y 0 = true` flips `permIP μ y`. -/
private theorem permIP_update_partner_zero (hm : 1 ≤ m) (μ : PerfMatch m)
    (y : Fin (2 * m) → Bool) (hya : y ⟨0, by omega⟩ = true) :
    permIP μ.val (Function.update y (μ.val ⟨0, by omega⟩) (!y (μ.val ⟨0, by omega⟩))) =
      !(permIP μ.val y) := by
  let a₀ : Fin (2 * m) := ⟨0, by omega⟩
  let b₀ : Fin (2 * m) := μ.val a₀
  have hab_ne : a₀ ≠ b₀ := (μ.property a₀).right.symm
  have hab_lt : a₀ < b₀ := Fin.lt_def.mpr (lt_of_le_of_ne (Nat.zero_le _) (Fin.val_ne_of_ne hab_ne))
  let flip (y' : Fin (2 * m) → Bool) : Fin (2 * m) → Bool := Function.update y' b₀ (!y' b₀)
  -- Inner fold: only the pair `(a₀, b₀)` toggles among all `u < v` with `μ u = v`.
  have hinner : ∀ (v : Fin (2 * m)) (l : List (Fin (2 * m))), l.Nodup →
      l.foldl (fun a u => if u < v then
        if decide (μ.val u = v) && flip y u && flip y v then !a else a else a) false =
      if v = b₀ ∧ a₀ ∈ l then
        !(l.foldl (fun a u => if u < v then
          if decide (μ.val u = v) && y u && y v then !a else a else a) false)
      else l.foldl (fun a u => if u < v then
        if decide (μ.val u = v) && y u && y v then !a else a else a) false := by
    intro v l hnd
    induction l with
    | nil => simp
    | cons u t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      have hfn : ∀ (y' : Fin (2 * m) → Bool),
          (fun a u' => if u' < v then
            if decide (μ.val u' = v) && y' u' && y' v then !a else a else a) =
          fun a u' => if (if u' < v then decide (μ.val u' = v) && y' u' && y' v
            else false) then !a else a := by
        intro y'
        funext a u'
        by_cases h : u' < v <;> simp [h]
      rw [hfn (flip y), hfn y,
        foldl_xor_bool t _ (if u < v then
          if decide (μ.val u = v) && flip y u && flip y v then !false else false else false),
        foldl_xor_bool t _ (if u < v then
          if decide (μ.val u = v) && y u && y v then !false else false else false),
        ← hfn (flip y), ← hfn y, ih hnd.right]
      by_cases hvb : v = b₀
      · subst hvb
        by_cases hua : u = a₀
        · subst hua
          have hnot : a₀ ∉ t := hnd.left
          have hmu_eq : μ.val a₀ = b₀ := rfl
          have hfa : flip y a₀ = true := (Function.update_of_ne hab_ne _ _).trans hya
          have hya' : y a₀ = true := hya
          rw [ite_eq_left (⟨rfl, Or.inl rfl⟩ : b₀ = b₀ ∧ _),
            ite_eq_right (fun h : b₀ = b₀ ∧ a₀ ∈ t => hnot h.right)]
          simp only [hab_lt, ↓reduceIte, hmu_eq, decide_true, Bool.true_and, hfa, hya', flip,
            Function.update_self]
          generalize t.foldl (fun a u' => if u' < b₀ then
            if decide (μ.val u' = b₀) && y u' && y b₀ then !a else a else a) false = rest
          cases y b₀ <;> cases rest <;> rfl
        · have hmu_ne : μ.val u ≠ b₀ := fun heq => hua (μ.val.injective heq)
          have hdec : decide (μ.val u = b₀) = false := decide_eq_false hmu_ne
          rw [hdec]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_xor,
            true_and, Ne.symm hua, false_or]
      · have huv_same : ∀ u' : Fin (2 * m), u' < v →
            (decide (μ.val u' = v) && flip y u' && flip y v) =
              (decide (μ.val u' = v) && y u' && y v) := fun u' hlt' => by
          by_cases hmu : μ.val u' = v
          · have hu'ne : u' ≠ b₀ := fun h => by
              have hveq : v = a₀ := hmu.symm.trans (h ▸ (μ.property a₀).left)
              exact absurd (hveq ▸ hlt') (Nat.not_lt_zero _)
            simp [hmu, flip, Function.update_of_ne hu'ne, Function.update_of_ne hvb]
          · simp [hmu]
        simp only [hvb, false_and, ↓reduceIte]
        by_cases hlt : u < v
        · simp only [hlt, ↓reduceIte, huv_same u hlt]
        · simp only [hlt, ↓reduceIte, Bool.false_xor]
  -- Outer fold over `v ∈ l`: flip toggles once when `v = b₀`.
  have houter : ∀ (l : List (Fin (2 * m))), l.Nodup →
      l.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
        if u < v then if decide (μ.val u = v) && flip y u && flip y v then !a else a
        else a) acc) false =
      if b₀ ∈ l then
        !(l.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
          if u < v then if decide (μ.val u = v) && y u && y v then !a else a
          else a) acc) false)
      else
        l.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
          if u < v then if decide (μ.val u = v) && y u && y v then !a else a
          else a) acc) false := by
    intro l hnd
    have hshift : ∀ (y' : Fin (2 * m) → Bool) (l' : List (Fin (2 * m))) (init : Bool),
        l'.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
          if u < v then if decide (μ.val u = v) && y' u && y' v then !a else a
          else a) acc) init =
        xor init (l'.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
          if u < v then if decide (μ.val u = v) && y' u && y' v then !a else a
          else a) acc) false) := by
      intro y' l'
      induction l' with
      | nil =>
        intro init
        simp
      | cons v t ih' =>
        intro init
        simp only [List.foldl_cons]
        have hfn : (fun a u => if u < v then
            if decide (μ.val u = v) && y' u && y' v then !a else a else a) =
          fun a u => if (if u < v then decide (μ.val u = v) && y' u && y' v
            else false) then !a else a := by
          funext a u
          by_cases h : u < v <;> simp [h]
        rw [ih', ih' (List.foldl _ false _), hfn, foldl_xor_bool _ _ init, Bool.xor_assoc]
    induction l with
    | nil => simp
    | cons v t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      rw [hshift (flip y) t, hshift y t, ih hnd.right,
        hinner v (List.finRange (2 * m)) (List.nodup_finRange _)]
      simp only [List.mem_finRange, and_true]
      by_cases hvb : v = b₀
      · subst hvb
        have hnot : b₀ ∉ t := hnd.left
        simp only [true_or, hnot, ↓reduceIte]
        cases (List.finRange (2 * m)).foldl (fun a u => if u < b₀ then
            if decide (μ.val u = b₀) && y u && y b₀ then !a else a else a) false <;>
          cases t.foldl (fun acc v' => (List.finRange (2 * m)).foldl (fun a u =>
            if u < v' then if decide (μ.val u = v') && y u && y v' then !a else a
            else a) acc) false <;> simp
      · have hne : b₀ ≠ v := Ne.symm hvb
        simp only [hvb, hne, false_or, ↓reduceIte]
        by_cases hmem : b₀ ∈ t
        · simp only [hmem, ↓reduceIte]
          cases (List.finRange (2 * m)).foldl (fun a u => if u < v then
              if decide (μ.val u = v) && y u && y v then !a else a else a) false <;>
            cases t.foldl (fun acc v' => (List.finRange (2 * m)).foldl (fun a u =>
              if u < v' then if decide (μ.val u = v') && y u && y v' then !a else a
              else a) acc) false <;> simp
        · simp only [hmem, ↓reduceIte]
  simpa only [permIP, List.mem_finRange, ↓reduceIte] using
    houter (List.finRange (2 * m)) (List.nodup_finRange _)

private theorem card_permIP_eq_ge (hm : 1 ≤ m) (μ : PerfMatch m) (b : Bool) :
    2 ^ (2 * m - 2) ≤ #{y : Fin (2 * m) → Bool | permIP μ.val y = b} := by
  classical
  let a₀ : Fin (2 * m) := ⟨0, by omega⟩
  let b₀ : Fin (2 * m) := μ.val a₀
  have hab_ne : a₀ ≠ b₀ := (μ.property a₀).right.symm
  let H : Finset (Fin (2 * m) → Bool) := univ.filter fun y => y a₀ = true
  have hH_card : H.card = 2 ^ (2 * m - 1) := by
    let eH : {y : Fin (2 * m) → Bool // y ∈ H} ≃ ({i : Fin (2 * m) // i ≠ a₀} → Bool) :=
      { toFun := fun y i => y.val i.val
        invFun := fun g => ⟨fun i => if h : i = a₀ then true else g ⟨i, h⟩,
          mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
        left_inv := fun y => Subtype.ext (funext fun i => by
          by_cases h : i = a₀
          · subst h
            simp [(mem_filter.mp y.property).right]
          · simp [h])
        right_inv := fun g => funext fun i => by simp [i.property] }
    rw [← Fintype.card_coe, Fintype.card_congr eH, Fintype.card_fun, Fintype.card_bool]
    have hc : Fintype.card {i : Fin (2 * m) // i ≠ a₀} = 2 * m - 1 := by
      have h1 : Fintype.card {i : Fin (2 * m) // i ≠ a₀} = #(univ.erase a₀) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      rw [h1, Finset.card_erase_of_mem (mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    rw [hc]
  -- Pair up `y ∈ H` with `Function.update y b₀ (!y b₀)` to split `H` evenly between `b` and `!b`.
  let flip (y : Fin (2 * m) → Bool) : Fin (2 * m) → Bool := Function.update y b₀ (!y b₀)
  have hflip_invol : Function.Involutive flip := fun y => by
    funext i
    by_cases h : i = b₀ <;> simp [flip, h]
  have hflip_H : ∀ y ∈ H, flip y ∈ H := fun y hy =>
    mem_filter.mpr ⟨mem_univ _, by simp [flip, hab_ne, (mem_filter.mp hy).right]⟩
  have hflip_ip : ∀ y ∈ H, permIP μ.val (flip y) = !(permIP μ.val y) := fun y hy =>
    permIP_update_partner_zero hm μ y (mem_filter.mp hy).right
  let Hb := H.filter fun y => permIP μ.val y = b
  let Hnb := H.filter fun y => permIP μ.val y = !b
  have hbij : Hb.card = Hnb.card := by
    refine Finset.card_bij (fun y _ => flip y) (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => by rw [← hflip_invol y₁, ← hflip_invol y₂, h])
      (fun y hy => ⟨flip y, ?_, hflip_invol y⟩)
    · rcases mem_filter.mp hy with ⟨hyH, hyb⟩
      exact mem_filter.mpr ⟨hflip_H y hyH, by rw [hflip_ip y hyH, hyb]⟩
    · rcases mem_filter.mp hy with ⟨hyH, hynb⟩
      exact mem_filter.mpr ⟨hflip_H y hyH, by rw [hflip_ip y hyH, hynb, Bool.not_not]⟩
  have hsum : Hb.card + Hnb.card = H.card := by
    have hdisj : Disjoint Hb Hnb := Finset.disjoint_left.mpr fun y h1 h2 => by
      have e1 := (mem_filter.mp h1).right
      have e2 := (mem_filter.mp h2).right
      rw [e1] at e2
      cases b <;> cases e2
    have hunion : Hb ∪ Hnb = H := by
      ext y
      simp only [Finset.mem_union, Hb, Hnb, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hyH
        cases h : permIP μ.val y <;> cases b <;> simp [hyH]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsub : Hb ⊆ univ.filter fun y : Fin (2 * m) → Bool => permIP μ.val y = b :=
    fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).right⟩
  have hpow : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
    have hsub1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    rw [hsub1, pow_succ']
  have hle := Finset.card_le_card hsub
  omega

private def glueSplit {r : ℕ} {U V : Finset (Fin (2 * m))} (eU : Fin r ≃ U) (eV : Fin r ≃ V)
    (z : ↥((U ∪ V)ᶜ : Finset (Fin (2 * m))) → Bool) (x y : Fin r → Bool) :
    Fin (2 * m) → Bool := fun i =>
  if hU : i ∈ U then x (eU.symm ⟨i, hU⟩)
  else if hV : i ∈ V then y (eV.symm ⟨i, hV⟩)
  else z ⟨i, Finset.mem_compl.mpr (not_or.mpr ⟨hU, hV⟩ ∘ Finset.mem_union.mp)⟩

/-- Restricting `permIP μ` to `r` matched cross-pairs `(U, V)` while fixing `(U ∪ V)ᶜ` to `z`
decomposes as a shifted `r`-bit Boolean inner product `xor (fz x) (xor (gz y) (boolIP x y))`. -/
private theorem permIP_glueSplit {r : ℕ} (μ : PerfMatch m)
    {U V : Finset (Fin (2 * m))} (hUV : Disjoint U V) (eU : Fin r ≃ U) (eV : Fin r ≃ V)
    (heV : ∀ i : Fin r, (eV i).val = μ.val (eU i).val)
    (hVeq : V = U.image μ.val)
    (z : ↥((U ∪ V)ᶜ : Finset (Fin (2 * m))) → Bool) :
    ∃ (fz gz : (Fin r → Bool) → Bool),
      ∀ x y : Fin r → Bool,
        permIP μ.val (glueSplit eU eV z x y) = xor (fz x) (xor (gz y) (boolIP x y)) := by
  classical
  let fz (x : Fin r → Bool) : Bool := permIP μ.val (glueSplit eU eV z x (fun _ => false))
  let gz (y : Fin r → Bool) : Bool :=
    xor (permIP μ.val (glueSplit eU eV z (fun _ => false) y))
      (permIP μ.val (glueSplit eU eV z (fun _ => false) (fun _ => false)))
  refine ⟨fz, gz, fun x y => ?_⟩
  have heV_symm : ∀ (u : Fin (2 * m)) (hU : u ∈ U) (hV : μ.val u ∈ V),
      eV.symm ⟨μ.val u, hV⟩ = eU.symm ⟨u, hU⟩ := fun u hU hV => by
    apply eV.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [heV]
    simp [Equiv.apply_symm_apply]
  have heU_symm : ∀ (v : Fin (2 * m)) (hV : v ∈ V) (hU : μ.val v ∈ U),
      eU.symm ⟨μ.val v, hU⟩ = eV.symm ⟨v, hV⟩ := fun v hV hU => by
    have h1 := heV_symm (μ.val v) hU (by rwa [(μ.property v).left])
    simpa [(μ.property v).left] using h1.symm
  -- Pointwise XOR identity on each matched pair `(u, μ u)`.
  have hpair_xor : ∀ u v : Fin (2 * m), μ.val u = v →
      (glueSplit eU eV z x y u && glueSplit eU eV z x y v) =
        xor (glueSplit eU eV z x (fun _ => false) u && glueSplit eU eV z x (fun _ => false) v)
          (xor (xor (glueSplit eU eV z (fun _ => false) y u &&
                  glueSplit eU eV z (fun _ => false) y v)
                (glueSplit eU eV z (fun _ => false) (fun _ => false) u &&
                  glueSplit eU eV z (fun _ => false) (fun _ => false) v))
            (if hU : u ∈ U then x (eU.symm ⟨u, hU⟩) && y (eU.symm ⟨u, hU⟩)
             else if hV : u ∈ V then x (eV.symm ⟨u, hV⟩) && y (eV.symm ⟨u, hV⟩)
             else false)) := by
    intro u v huv
    by_cases huU : u ∈ U
    · have hvV : v ∈ V := by
        rw [hVeq, ← huv]
        exact Finset.mem_image_of_mem μ.val huU
      have hvnotU : v ∉ U := Finset.disjoint_right.mp hUV hvV
      have heq_idx : eV.symm ⟨v, hvV⟩ = eU.symm ⟨u, huU⟩ := by
        subst huv
        exact heV_symm u huU hvV
      simp [glueSplit, huU, hvnotU, hvV, heq_idx]
    · by_cases huV : u ∈ V
      · have hvU : v ∈ U := by
          rw [hVeq] at huV
          rcases Finset.mem_image.mp huV with ⟨u', hu'U, hequ⟩
          have hvu : v = u' := huv.symm.trans (hequ ▸ (μ.property u').left)
          rwa [hvu]
        have heq_idx : eU.symm ⟨v, hvU⟩ = eV.symm ⟨u, huV⟩ := by
          subst huv
          exact heU_symm u huV hvU
        simp [glueSplit, huU, huV, hvU, heq_idx, Bool.and_comm]
      · have hvnotU : v ∉ U := fun hvU => huV (by
          have hu_eq : u = μ.val v := by
            rw [← huv]
            exact (μ.property u).left.symm
          rw [hVeq, hu_eq]
          exact Finset.mem_image_of_mem μ.val hvU)
        have hvnotV : v ∉ V := fun hvV => huU (by
          rw [hVeq] at hvV
          rcases Finset.mem_image.mp hvV with ⟨u', hu'U, heqv⟩
          have hu_eq : u = u' := μ.val.injective (huv.trans heqv.symm)
          rwa [hu_eq])
        simp [glueSplit, huU, huV, hvnotU, hvnotV]
  let term (y' : Fin (2 * m) → Bool) (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.fst < p.snd then decide (μ.val p.fst = p.snd) && y' p.fst && y' p.snd else false
  let crossTerm (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.fst < p.snd then
      decide (μ.val p.fst = p.snd) &&
        (if hU : p.fst ∈ U then x (eU.symm ⟨p.fst, hU⟩) && y (eU.symm ⟨p.fst, hU⟩)
         else if hV : p.fst ∈ V then x (eV.symm ⟨p.fst, hV⟩) && y (eV.symm ⟨p.fst, hV⟩)
         else false)
    else false
  let allPairs : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange (2 * m)).flatMap fun v => (List.finRange (2 * m)).map fun u => (u, v)
  have hperm_eq_flat : ∀ y', permIP μ.val y' =
      allPairs.foldl (fun a p => if term y' p then !a else a) false := by
    intro y'
    dsimp only [permIP, allPairs]
    rw [List.foldl_flatMap]
    congr 1
    funext acc v
    rw [List.foldl_map]
    congr 1
    funext a u
    dsimp only [term]
    by_cases h : u < v <;> simp [h]
  have hterm_eq : ∀ p : Fin (2 * m) × Fin (2 * m),
      term (glueSplit eU eV z x y) p =
        xor (term (glueSplit eU eV z x (fun _ => false)) p)
          (xor (xor (term (glueSplit eU eV z (fun _ => false) y) p)
                (term (glueSplit eU eV z (fun _ => false) (fun _ => false)) p))
            (crossTerm p)) := by
    rintro ⟨u, v⟩
    dsimp only [term, crossTerm]
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      by_cases huv : μ.val u = v
      · simp only [huv, decide_true, Bool.true_and]
        exact hpair_xor u v huv
      · simp [huv]
    · simp [hlt]
  -- Match the cross-term fold with `boolIP x y` via `i ↦ (min (eU i) (eV i), max (eU i) (eV i))`.
  have hcross_eq_ip : allPairs.foldl (fun a p => if crossTerm p then !a else a) false =
      boolIP x y := by
    rw [foldl_xor_eq_decide_countP allPairs crossTerm, boolIP,
      foldl_xor_eq_decide_countP (List.finRange r) (fun i => x i && y i)]
    congr 3
    have hnd1 : allPairs.Nodup := nodup_finRange_pairs (2 * m)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnd1.filter _),
      ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    let pairOf (i : Fin r) : Fin (2 * m) × Fin (2 * m) :=
      if (eU i).val < (eV i).val then ((eU i).val, (eV i).val) else ((eV i).val, (eU i).val)
    refine (Finset.card_bij (fun i _ => pairOf i) (fun i hi => ?_)
      (fun i₁ _ i₂ _ heq => ?_) (fun p hp => ?_)).symm
    · have hxy := (List.mem_filter.mp (List.mem_toFinset.mp hi)).right
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨by simp [allPairs], ?_⟩
      have hne : (eU i).val ≠ (eV i).val := by
        rw [heV]
        exact (μ.property (eU i).val).right.symm
      dsimp only [pairOf, crossTerm]
      by_cases hlt : (eU i).val < (eV i).val
      · rw [ite_eq_left hlt]
        dsimp only
        rw [ite_eq_left hlt, dite_eq_left (eU i).property, Subtype.eta, Equiv.symm_apply_apply,
          (heV i).symm]
        simp [hxy]
      · have hgt : (eV i).val < (eU i).val := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hnotU : (eV i).val ∉ U := Finset.disjoint_right.mp hUV (eV i).property
        have hmu : μ.val (eV i).val = (eU i).val := by
          rw [heV]
          exact (μ.property _).left
        rw [ite_eq_right hlt]
        dsimp only
        rw [ite_eq_left hgt, dite_eq_right hnotU, dite_eq_left (eV i).property, Subtype.eta,
          Equiv.symm_apply_apply, hmu]
        simp [hxy]
    · have hinj_pair : ∀ (i₁ i₂ : Fin r), pairOf i₁ = pairOf i₂ → i₁ = i₂ := fun i₁ i₂ h => by
        dsimp only [pairOf] at h
        split_ifs at h with h1 h2 h2
        · exact eU.injective (Subtype.ext (Prod.mk.inj h).left)
        · exact absurd ((Prod.mk.inj h).left ▸ (eU i₁).property)
            (Finset.disjoint_right.mp hUV (eV i₂).property)
        · exact absurd ((Prod.mk.inj h).left.symm ▸ (eU i₂).property)
            (Finset.disjoint_right.mp hUV (eV i₁).property)
        · exact eV.injective (Subtype.ext (Prod.mk.inj h).left)
      exact hinj_pair i₁ i₂ heq
    · have hc := (List.mem_filter.mp (List.mem_toFinset.mp hp)).right
      dsimp only [crossTerm] at hc
      by_cases hlt : p.fst < p.snd
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨huv, hrest⟩
        by_cases hU : p.fst ∈ U
        · simp only [hU, ↓reduceDIte] at hrest
          refine ⟨eU.symm ⟨p.fst, hU⟩,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hrest⟩), ?_⟩
          have heV_eq : (eV (eU.symm ⟨p.fst, hU⟩)).val = p.snd := by
            rw [heV, Equiv.apply_symm_apply]
            exact huv
          dsimp only [pairOf]
          rw [Equiv.apply_symm_apply, heV_eq, ite_eq_left hlt]
        · by_cases hV : p.fst ∈ V
          · simp only [hU, hV, ↓reduceDIte] at hrest
            refine ⟨eV.symm ⟨p.fst, hV⟩,
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hrest⟩), ?_⟩
            have heU_eq : (eU (eV.symm ⟨p.fst, hV⟩)).val = p.snd := by
              have h1 := heV (eV.symm ⟨p.fst, hV⟩)
              rw [Equiv.apply_symm_apply] at h1
              have h2 := congrArg μ.val h1
              rw [(μ.property _).left, huv] at h2
              exact h2.symm
            have hnotlt : ¬ (eU (eV.symm ⟨p.fst, hV⟩)).val < (eV (eV.symm ⟨p.fst, hV⟩)).val := by
              rw [heU_eq, Equiv.apply_symm_apply]
              exact not_lt.mpr hlt.le
            dsimp only [pairOf]
            rw [ite_eq_right hnotlt, heU_eq, Equiv.apply_symm_apply]
          · simp [hU, hV] at hrest
      · simp [hlt] at hc
  rw [hperm_eq_flat (glueSplit eU eV z x y)]
  dsimp only [fz, gz]
  rw [hperm_eq_flat, hperm_eq_flat, hperm_eq_flat]
  have hcongr : allPairs.foldl (fun a p => if term (glueSplit eU eV z x y) p then !a else a) false =
      allPairs.foldl (fun a p => if xor (term (glueSplit eU eV z x (fun _ => false)) p)
        (xor (xor (term (glueSplit eU eV z (fun _ => false) y) p)
              (term (glueSplit eU eV z (fun _ => false) (fun _ => false)) p))
          (crossTerm p)) then !a else a) false := by
    congr 1
    funext a p
    rw [hterm_eq p]
  rw [hcongr, foldl_xor_add, foldl_xor_add, foldl_xor_add, hcross_eq_ip]

private theorem balancedRectangle_card_mul_two_pow_le_of_permIP {s r : ℕ}
    (R : BalancedRectangle (2 * m) Bool s) [DecidablePred (· ∈ R.toSet)]
    (μ : PerfMatch m) (b : Bool)
    (hcross : r ≤ #(R.left.filter fun u => μ.val u ∈ R.right))
    (hsub : R.toSet ⊆ {y | permIP μ.val y = b}) :
    #(univ.filter fun y => y ∈ R.toSet) * 2 ^ r ≤ 2 ^ (2 * m) := by
  classical
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcross
  let V : Finset (Fin (2 * m)) := U.image μ.val
  have hU_sub_L : U ⊆ R.left := fun u hu => (mem_filter.mp (hUsub hu)).left
  have hV_sub_R : V ⊆ R.right := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact (mem_filter.mp (hUsub hu)).right
  have hUV_disj : Disjoint U V :=
    Finset.disjoint_of_subset_left hU_sub_L (Finset.disjoint_of_subset_right hV_sub_R R.disjoint)
  have hVcard : V.card = r := by
    rw [Finset.card_image_of_injective U μ.val.injective, hUcard]
  let eU : Fin r ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
  let eV : Fin r ≃ V :=
    { toFun := fun i => ⟨μ.val (eU i).val, Finset.mem_image_of_mem μ.val (eU i).property⟩
      invFun := fun v => eU.symm ⟨μ.val v.val, by
        rcases Finset.mem_image.mp v.property with ⟨u, hu, heq⟩
        have hmu : μ.val v.val = u := by
          rw [← heq]
          exact (μ.property u).left
        rwa [hmu]⟩
      left_inv := fun i => by
        apply eU.injective
        apply Subtype.ext
        change (eU (eU.symm ⟨μ.val (μ.val (eU i).val), _⟩)).val = (eU i).val
        rw [Equiv.apply_symm_apply]
        exact (μ.property _).left
      right_inv := fun v => by
        apply Subtype.ext
        change μ.val (eU (eU.symm ⟨μ.val v.val, _⟩)).val = v.val
        rw [Equiv.apply_symm_apply]
        exact (μ.property v.val).left }
  let Z : Finset (Fin (2 * m)) := (U ∪ V)ᶜ
  have hZcard : Z.card + r + r = 2 * m := by
    have h1 := Finset.card_compl_add_card (U ∪ V)
    rw [Finset.card_union_of_disjoint hUV_disj, hUcard, hVcard, Fintype.card_fin] at h1
    change Z.card + (r + r) = 2 * m at h1
    omega
  -- Split `Fin (2 * m) → Bool` into outside coordinates `z`, left cross-bits `x`, right `y`.
  let splitEquiv : (Fin (2 * m) → Bool) ≃ (Z → Bool) × (Fin r → Bool) × (Fin r → Bool) :=
    { toFun := fun w => (fun k => w k.val, fun i => w (eU i).val, fun i => w (eV i).val)
      invFun := fun p => glueSplit eU eV p.fst p.snd.fst p.snd.snd
      left_inv := fun w => funext fun i => by
        dsimp only [glueSplit]
        by_cases hU : i ∈ U
        · simp [hU]
        · by_cases hV : i ∈ V
          · simp [hU, hV]
          · simp [hU, hV]
      right_inv := fun ⟨z, x, y⟩ => by
        refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · have hk := Finset.mem_compl.mp k.property
          rw [Finset.mem_union, not_or] at hk
          simp [glueSplit, hk.left, hk.right]
        · simp [glueSplit, (eU i).property]
        · have hnotU : (eV i).val ∉ U := Finset.disjoint_right.mp hUV_disj (eV i).property
          simp [glueSplit, hnotU, (eV i).property] }
  let Pz (z : Z → Bool) : Finset (Fin r → Bool) :=
    univ.filter fun x => R.predLeft (glueSplit eU eV z x (fun _ => false))
  let Qz (z : Z → Bool) : Finset (Fin r → Bool) :=
    univ.filter fun y => R.predRight (glueSplit eU eV z (fun _ => false) y)
  have hmem_slice : ∀ z x y,
      glueSplit eU eV z x y ∈ R.toSet ↔ x ∈ Pz z ∧ y ∈ Qz z := fun z x y => by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Pz, Qz, mem_filter, mem_univ, true_and]
    refine and_congr ?_ ?_
    · exact R.indepLeft _ _ fun i hiR => by
        have hiV : i ∉ V := fun h => hiR (hV_sub_R h)
        dsimp only [glueSplit]
        by_cases hU : i ∈ U
        · simp [hU]
        · simp [hU, hiV]
    · exact R.indepRight _ _ fun i hiL => by
        have hiU : i ∉ U := fun h => hiL (hU_sub_L h)
        dsimp only [glueSplit]
        simp [hiU]
  have hcard_R : #(univ.filter fun y => y ∈ R.toSet) =
      ∑ z : Z → Bool, (Pz z).card * (Qz z).card := by
    let T := univ.filter fun p : (Z → Bool) × (Fin r → Bool) × (Fin r → Bool) =>
      p.snd.fst ∈ Pz p.fst ∧ p.snd.snd ∈ Qz p.fst
    have h1 : #(univ.filter fun y => y ∈ R.toSet) = #T := by
      refine Finset.card_bij (fun w _ => splitEquiv w) (fun w hw => ?_)
        (fun w₁ _ w₂ _ h => splitEquiv.injective h)
        (fun p hp => ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩)
      · have hwR : w ∈ R.toSet := (mem_filter.mp hw).right
        have hgl : glueSplit eU eV (splitEquiv w).fst (splitEquiv w).snd.fst
            (splitEquiv w).snd.snd = w := splitEquiv.symm_apply_apply w
        exact mem_filter.mpr ⟨mem_univ _, (hmem_slice _ _ _).mp (hgl.symm ▸ hwR)⟩
      · exact mem_filter.mpr ⟨mem_univ _, (hmem_slice _ _ _).mpr (mem_filter.mp hp).right⟩
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    calc ∑ x : Fin r → Bool, ∑ y : Fin r → Bool, (if x ∈ Pz z ∧ y ∈ Qz z then 1 else 0)
        = ∑ x : Fin r → Bool, if x ∈ Pz z then (Qz z).card else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ Pz z
          · simp [hx]
          · simp [hx]
      _ = (Pz z).card * (Qz z).card := by simp
  -- Bound each fiber `Pz z × Qz z` by `2 ^ r` via `boolIP_mono_rect_bound`.
  have hslice_le : ∀ z : Z → Bool, (Pz z).card * (Qz z).card ≤ 2 ^ r := fun z => by
    obtain ⟨fz, gz, hsp⟩ := permIP_glueSplit μ hUV_disj eU eV (fun _ => rfl) rfl z
    refine boolIP_mono_rect_bound (Pz z) (Qz z) fz gz b fun x hx y hy => ?_
    rw [← hsp x y]
    exact hsub ((hmem_slice z x y).mpr ⟨hx, hy⟩)
  calc #(univ.filter fun y => y ∈ R.toSet) * 2 ^ r
      = (∑ z : Z → Bool, (Pz z).card * (Qz z).card) * 2 ^ r := by rw [hcard_R]
    _ ≤ (∑ _z : Z → Bool, 2 ^ r) * 2 ^ r :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum fun z _ => hslice_le z)
    _ = 2 ^ Z.card * 2 ^ r * 2 ^ r := by simp
    _ = 2 ^ (Z.card + r + r) := by rw [pow_add, pow_add]
    _ = 2 ^ (2 * m) := by rw [hZcard]

end PermIPDensity

/-! ### Reusable cover-size and parameter-arithmetic lemmas -/

/-- If a balanced-rectangle cover on `feet` covers a left slice agreeing with `permIP μP.val` and
each foot contains at least `r ≥ q + 1` cross-edges of `μP`, then `2 ^ (q - 1) ≤ feet.length`. -/
theorem two_pow_sub_one_le_feet_of_permIP_cover {κ : Type*} {m V s r q : ℕ}
    (hm1 : 1 ≤ m) (hqr : q + 1 ≤ r) (b : Bool)
    (f : (κ ⊕ Fin (2 * m) → Bool) → Bool)
    (P : NBP (κ ⊕ Fin (2 * m)) Bool V) (hcomp : ∀ w, P.Accepts w ↔ f w = b)
    (feet : List (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (μP : PerfMatch m) (xL : κ → Bool) (hxL : ∀ y, f (Sum.elim xL y) = permIP μP.val y)
    (hcross : ∀ idx (h : idx < feet.length),
      r ≤ #((feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd))
    (cover : List (BalancedRectangle (2 * m) Bool s))
    (hcov_len : cover.length = feet.length)
    (hcov_left : ∀ idx (h : idx < cover.length) (h' : idx < feet.length),
      (cover[idx]).left = (feet[idx]).fst)
    (hcov_right : ∀ idx (h : idx < cover.length) (h' : idx < feet.length),
      (cover[idx]).right = (feet[idx]).snd)
    (hcov_sub : ∀ R ∈ cover, R.toSet ⊆ {xR | P.Accepts (Sum.elim xL xR)})
    (hcov_all : ∀ xR, P.Accepts (Sum.elim xL xR) → ∃ R ∈ cover, xR ∈ R.toSet) :
    2 ^ (q - 1) ≤ feet.length := by
  classical
  have hcard_target : 2 ^ (2 * m - 2) ≤ #{y : Fin (2 * m) → Bool | permIP μP.val y = b} :=
    card_permIP_eq_ge hm1 μP b
  have hcov_card : #{y : Fin (2 * m) → Bool | permIP μP.val y = b} ≤
      ∑ idx : Fin cover.length,
        #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) := by
    have hsub_u : (univ.filter fun y : Fin (2 * m) → Bool => permIP μP.val y = b) ⊆
        univ.biUnion fun idx : Fin cover.length =>
          univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet := by
      intro y hy
      have hy_ip : f (Sum.elim xL y) = b := by
        rw [hxL y]
        exact (mem_filter.mp hy).right
      obtain ⟨R, hRmem, hyR⟩ := hcov_all y ((hcomp _).mpr hy_ip)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hRmem
      exact Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hyR⟩⟩
    exact (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
  have hrect_le : ∀ idx : Fin cover.length,
      #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) * 2 ^ r ≤ 2 ^ (2 * m) := by
    intro idx
    have hidx' : idx.val < feet.length := hcov_len ▸ idx.isLt
    have hL := hcov_left idx.val idx.isLt hidx'
    have hR := hcov_right idx.val idx.isLt hidx'
    have hcr : r ≤ #((cover[idx.val]'idx.isLt).left.filter fun u =>
        μP.val u ∈ (cover[idx.val]'idx.isLt).right) := by
      rw [hL, hR]
      exact hcross idx.val hidx'
    have hsub_R : (cover[idx.val]'idx.isLt).toSet ⊆ {y | permIP μP.val y = b} := fun y hy => by
      have hacc := hcov_sub _ (List.getElem_mem idx.isLt) hy
      change permIP μP.val y = b
      rw [← hxL y]
      exact (hcomp _).mp hacc
    exact balancedRectangle_card_mul_two_pow_le_of_permIP _ μP b hcr hsub_R
  have hmul_le : 2 ^ (2 * m - 2) * 2 ^ r ≤ feet.length * 2 ^ (2 * m) := by
    calc 2 ^ (2 * m - 2) * 2 ^ r
        ≤ #{y : Fin (2 * m) → Bool | permIP μP.val y = b} * 2 ^ r :=
          Nat.mul_le_mul_right _ hcard_target
      _ ≤ (∑ idx : Fin cover.length,
            #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet)) * 2 ^ r :=
          Nat.mul_le_mul_right _ hcov_card
      _ = ∑ idx : Fin cover.length,
            #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) * 2 ^ r :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _idx : Fin cover.length, 2 ^ (2 * m) :=
          Finset.sum_le_sum fun idx _ => hrect_le idx
      _ = cover.length * 2 ^ (2 * m) := by simp
      _ = feet.length * 2 ^ (2 * m) := by rw [hcov_len]
  have h4 : 2 ^ (2 * m) = 2 ^ (2 * m - 2) * 4 := by
    have hsub : 2 * m = (2 * m - 2) + 2 := by omega
    rw [hsub, pow_add]
    rfl
  rw [h4, ← mul_assoc, mul_comm feet.length, mul_assoc] at hmul_le
  have h2r : 2 ^ r ≤ 4 * feet.length := by
    have := Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos two_pos)
    linarith
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · have h2 : 2 ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hqr
    simp only [Nat.zero_sub, pow_zero]
    omega
  have h1 : 4 * 2 ^ (q - 1) ≤ 4 * feet.length := by
    calc 4 * 2 ^ (q - 1) = 2 ^ (q + 1) := by
          have hsub : q + 1 = (q - 1) + 2 := by omega
          rw [hsub, pow_add]
          ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hqr
      _ ≤ 4 * feet.length := h2r
  omega

/-- Pure-`ℕ` exponential decay `(1 - s / (8m))^T ≤ 2^(-g)` when `8m ≤ K * s` and `g * K ≤ T`. -/
theorem two_pow_mul_sub_pow_le {m s K g T : ℕ} (hK : 1 ≤ K)
    (hKs : 8 * m ≤ K * s) (hgK : g * K ≤ T) :
    2 ^ g * (8 * m - s) ^ T ≤ (8 * m) ^ T := by
  rcases Nat.eq_or_lt_of_le hK with rfl | hK2
  · cases T with
    | zero =>
      have hg0 : g = 0 := by omega
      subst hg0
      simp
    | succ T' =>
      have hsub0 : 8 * m - s = 0 := by omega
      simp [hsub0]
  have hstep : 2 * (8 * m - s) ^ K ≤ (8 * m) ^ K := by
    have hlin : K * (8 * m - s) ≤ (K - 1) * (8 * m) := by
      by_cases hs : s ≤ 8 * m
      · have h1 : K * (8 * m - s) + K * s = K * (8 * m) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hs]
        have h2 : (K - 1) * (8 * m) + 8 * m = K * (8 * m) :=
          calc (K - 1) * (8 * m) + 8 * m = (K - 1 + 1) * (8 * m) := by ring
            _ = K * (8 * m) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
        exact Nat.zero_le _
    have h2K_base : 2 * (K - 1) ^ K ≤ K ^ K := by
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      have hbin : ∑ i ∈ Finset.range (k + 2), k ^ i * 1 ^ (k + 1 - i) * (k + 1).choose i =
          (k + 1) ^ (k + 1) := by
        simpa using (add_pow k 1 (k + 1)).symm
      have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]
        omega
      have hsum := Finset.sum_le_sum_of_subset
        (f := fun i => k ^ i * 1 ^ (k + 1 - i) * (k + 1).choose i) hpair
      rw [Finset.sum_pair (by omega), hbin] at hsum
      simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_succ_self_right] at hsum
      have hpow_eq : k ^ k * k = k ^ (k + 1) := (pow_succ k k).symm
      have hle : k ^ k * k ≤ k ^ k * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
      simp only [Nat.add_sub_cancel]
      omega
    have hpow := Nat.pow_le_pow_left hlin K
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have h2K : 2 * (K ^ K * (8 * m - s) ^ K) ≤ K ^ K * (8 * m) ^ K := by
      calc 2 * (K ^ K * (8 * m - s) ^ K)
          ≤ 2 * ((K - 1) ^ K * (8 * m) ^ K) := Nat.mul_le_mul_left 2 hpow
        _ = (2 * (K - 1) ^ K) * (8 * m) ^ K := by ring
        _ ≤ K ^ K * (8 * m) ^ K := Nat.mul_le_mul_right _ h2K_base
    have hKpos : 0 < K ^ K := Nat.pow_pos (by omega)
    exact Nat.le_of_mul_le_mul_left (by linarith) hKpos
  have hpowg : 2 ^ g * (8 * m - s) ^ (g * K) ≤ (8 * m) ^ (g * K) := by
    calc 2 ^ g * (8 * m - s) ^ (g * K)
        = (2 * (8 * m - s) ^ K) ^ g := by rw [Nat.mul_pow, ← pow_mul, mul_comm K g]
      _ ≤ ((8 * m) ^ K) ^ g := Nat.pow_le_pow_left hstep g
      _ = (8 * m) ^ (g * K) := by rw [← pow_mul, mul_comm K g]
  calc 2 ^ g * (8 * m - s) ^ T
      = (2 ^ g * (8 * m - s) ^ (g * K)) * (8 * m - s) ^ (T - g * K) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hgK]
    _ ≤ (8 * m) ^ (g * K) * (8 * m) ^ (T - g * K) :=
        Nat.mul_le_mul hpowg (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = (8 * m) ^ T := by rw [← pow_add, Nat.add_sub_of_le hgK]

private theorem sq_le_two_mul_two_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases le_or_gt k 2 with hk | hk
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    · have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
        _ ≤ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (k + 1) := by rw [pow_succ']

/-- Union-bound arithmetic step linking `L < 2 ^ (g / 2)` and `2 ^ g * (8M - s)^T ≤ (8M)^T`. -/
theorem feet_mul_sub_pow_lt {L g M s T : ℕ} (hsm : s < 8 * M)
    (hL : L < 2 ^ (g / 2)) (h2g : 2 ^ g * (8 * M - s) ^ T ≤ (8 * M) ^ T) :
    L * 2 ^ (g / 2 + 1 - 1) * (8 * M - s) ^ T < (8 * M) ^ T := by
  have hsub1 : g / 2 + 1 - 1 = g / 2 := Nat.add_sub_cancel _ 1
  have hpos : 0 < (8 * M - s) ^ T := Nat.pow_pos (by omega)
  calc L * 2 ^ (g / 2 + 1 - 1) * (8 * M - s) ^ T
      < 2 ^ (g / 2) * 2 ^ (g / 2) * (8 * M - s) ^ T := by
        rw [hsub1]
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos two_pos)) hpos
    _ = 2 ^ (g / 2 + g / 2) * (8 * M - s) ^ T := by rw [← pow_add]
    _ ≤ 2 ^ g * (8 * M - s) ^ T :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ (8 * M) ^ T := h2g

theorem div_sixteen_mul_two_pow (m k : ℕ) :
    2 * m / (16 * 2 ^ k) = m / (8 * 2 ^ k) := by
  have h16 : 16 * 2 ^ k = 2 * (8 * 2 ^ k) := by ring
  rw [h16]
  exact Nat.mul_div_mul_left m (8 * 2 ^ k) two_pos

/-- Common parameter setup for base-`2^k` balanced-rectangle covers on `2 * m` right variables. -/
theorem readK_two_pow_setup {m k c : ℕ} (hk : 1 ≤ k) (hc : 8 ≤ c)
    (hm : 8 * c * 4 ^ k ≤ m) :
    2 ≤ 2 ^ k ∧ 4 ^ k = 2 ^ k * 2 ^ k ∧ 64 * k ^ 2 * 2 ^ k ≤ 2 * m ∧
      c * 2 ^ k ≤ 2 * m / (16 * 2 ^ k) := by
  have h2k : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    simpa using this
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k :=
    calc (4 : ℕ) ^ k = (2 * 2) ^ k := rfl
      _ = 2 ^ k * 2 ^ k := Nat.mul_pow 2 2 k
  have h2m : 64 * k ^ 2 * 2 ^ k ≤ 2 * m := by
    have hsq := sq_le_two_mul_two_pow k
    calc 64 * k ^ 2 * 2 ^ k ≤ 64 * (2 * 2 ^ k) * 2 ^ k := by gcongr
      _ = 128 * 4 ^ k := by
          rw [h4k]
          ring
      _ ≤ 2 * (8 * c * 4 ^ k) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right (4 ^ k) (by omega)
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm
  have hs : c * 2 ^ k ≤ 2 * m / (16 * 2 ^ k) := by
    rw [div_sixteen_mul_two_pow]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc c * 2 ^ k * (8 * 2 ^ k) = 8 * c * 4 ^ k := by
          rw [h4k]
          ring
      _ ≤ m := hm
  exact ⟨h2k, h4k, h2m, hs⟩

/-- Common threshold relations for `q ≤ (T / K) / 2` and `(T / K) / 2 + 1 ≤ T`. -/
theorem readK_matching_params {K T q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hTK : 2 * K * q ≤ T) :
    q ≤ (T / K) / 2 ∧ (T / K) / 2 + 1 ≤ T := by
  have hgq : 2 * q ≤ T / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hg_le : T / K ≤ T := Nat.div_le_self T K
  have hT_ge : 2 ≤ T := by nlinarith
  exact ⟨by omega, by omega⟩

/-! ### All-`k` exponential lower bounds for `matchingIP` -/

private noncomputable def perfMatchEdgeBits {m : ℕ} (μ : PerfMatch m) :
    Fin (m * (2 * m - 1)) → Bool := by
  classical
  exact fun e =>
    decide (∃ u : Fin (2 * m), matchingEdgeIdx u (μ.val u) (μ.property u).right.symm = e)

private theorem matchingIP_of_perfMatch {m : ℕ} (μ : PerfMatch m) (y : Fin (2 * m) → Bool) :
    matchingIP m (Sum.elim (perfMatchEdgeBits μ) y) = permIP μ.val y := by
  classical
  have hxL_edge : ∀ (u v : Fin (2 * m)) (hne : u ≠ v),
      perfMatchEdgeBits μ (matchingEdgeIdx u v hne) = decide (μ.val u = v) := by
    intro u v hne
    dsimp only [perfMatchEdgeBits]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨w, hw⟩
      rcases (matchingEdgeIdx_eq_iff (μ.property w).right.symm hne).mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · rw [← h2, ← h1]
        exact (μ.property w).left
    · rintro rfl
      exact ⟨u, rfl⟩
  have honeReg : ((List.finRange (2 * m)).all fun u =>
      (((List.finRange (2 * m)).filter fun v =>
        if h : u ≠ v then Sum.elim (perfMatchEdgeBits μ) y (Sum.inl (matchingEdgeIdx u v h))
        else false).length) == 1) = true := by
    rw [List.all_eq_true]
    intro u _
    rw [beq_iff_eq]
    have hfilt : (List.finRange (2 * m)).filter (fun v =>
        if h : u ≠ v then Sum.elim (perfMatchEdgeBits μ) y (Sum.inl (matchingEdgeIdx u v h))
        else false) = [μ.val u] := by
      have hfn : (fun v =>
          if h : u ≠ v then Sum.elim (perfMatchEdgeBits μ) y (Sum.inl (matchingEdgeIdx u v h))
          else false) =
          fun v => decide (v = μ.val u) := funext fun v => by
        by_cases h : u ≠ v
        · rw [dite_eq_left h, Sum.elim_inl, hxL_edge u v h, decide_eq_decide, eq_comm]
        · rw [dite_eq_right h]
          push Not at h
          subst h
          simp [Ne.symm (μ.property u).right]
      rw [hfn, filter_finRange_eq_singleton]
    rw [hfilt]
    rfl
  dsimp only [matchingIP, permIP]
  rw [honeReg, Bool.true_and]
  congr 1
  funext acc v
  congr 1
  funext a u
  by_cases h : u < v
  · rw [dite_eq_left h, ite_eq_left h]
    simp only [Sum.elim_inl, Sum.elim_inr, hxL_edge u v (Fin.ne_of_lt h)]
  · rw [dite_eq_right h, ite_eq_right h]

/-- **All-`k` exponential separation between linear-size deterministic semantic read-`2` and
syntactic read-`k` `NBP ∪ coNBP`** (after Borodin, Razborov, and Smolensky 1993; Jukna 1995;
Savický and Žák 2000): for every `k ≥ 1`, every `m ≥ 2176 * 4 ^ k`, and both output
polarities `b : Bool`, every syntactic read-`k` `NBP` recognizing `{w | matchingIP m w = b}`
satisfies `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem matchingIP_readK_nbp_coNbp_lower_bound {m V k : ℕ} (hk : 1 ≤ k)
    (hm : 2176 * 4 ^ k ≤ m) (b : Bool)
    (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V) (hread : P.IsReadK k)
    (hcomp : ∀ w, P.Accepts w ↔ matchingIP m w = b) :
    2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := by
  classical
  -- Step 1: obtain an `xL`-independent balanced-rectangle cover on the `2 * m` payload bits.
  obtain ⟨h2k_pos, h4k_eq, h2m_ge, hs_ge⟩ :=
    readK_two_pow_setup (c := 272) hk (by decide) hm
  obtain ⟨feet, hfeet_len, hfeet_spec, hcover⟩ :=
    NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow P hk
      (fun l hl i => by convert hread l hl (Sum.inr i)) h2m_ge
  set s := (2 * m) / (16 * 2 ^ k)
  have hs_eq : s = m / (8 * 2 ^ k) := div_sixteen_mul_two_pow m k
  have hsm : s ≤ m := by
    rw [hs_eq]
    exact Nat.div_le_self m _
  set T := (s + 1) / 2
  set K := 68 * 2 ^ k
  set g := T / K
  have hK2 : 2 ≤ K := by omega
  have hKs : 8 * m ≤ K * s := by
    have hlt : m < 8 * 2 ^ k * (s + 1) := by
      rw [hs_eq]
      exact Nat.lt_mul_div_succ m (by positivity)
    have h1 : 8 * m < 64 * 2 ^ k * (s + 1) := by
      have : 8 * (8 * 2 ^ k * (s + 1)) = 64 * 2 ^ k * (s + 1) := by ring
      omega
    have h2 : 64 * 2 ^ k * (s + 1) ≤ 68 * 2 ^ k * s := by
      have : 64 * 2 ^ k ≤ 4 * 2 ^ k * s := by
        calc 64 * 2 ^ k = 4 * 2 ^ k * 16 := by ring
          _ ≤ 4 * 2 ^ k * s := Nat.mul_le_mul_left _ (by omega)
      linarith
    dsimp only [K]
    omega
  have h2g : 2 ^ g * (8 * m - s) ^ T ≤ (8 * m) ^ T :=
    two_pow_mul_sub_pow_le (by omega) hKs (Nat.div_mul_le_self T K)
  set q := m / (2176 * 4 ^ k)
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hm)
  have hTq : 2 * K * q ≤ T := by
    have hmq : 2176 * 4 ^ k * q ≤ m := Nat.mul_div_le m _
    have hsq : 272 * 2 ^ k * q ≤ s := by
      rw [hs_eq]
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      calc 272 * 2 ^ k * q * (8 * 2 ^ k) = 2176 * 4 ^ k * q := by
            rw [h4k_eq]
            ring
        _ ≤ m := hmq
    have h2K : 2 * (2 * K * q) = 272 * 2 ^ k * q := by
      dsimp only [K]
      ring
    dsimp only [T]
    omega
  obtain ⟨hq_le_g2, hrs⟩ := readK_matching_params (by omega) hq_ge1 hTq
  -- Step 2: either `feet` is already large, or a matching hits every foot `≥ r` times.
  by_cases hbig : 2 ^ (g / 2) ≤ feet.length
  · calc 2 ^ (q - 1) ≤ 2 ^ (g / 2) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ feet.length := hbig
      _ ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := hfeet_len
  · push Not at hbig
    set r := g / 2 + 1
    have hlen : feet.length * 2 ^ (r - 1) * (8 * m - s) ^ T < (8 * m) ^ T :=
      feet_mul_sub_pow_lt (by omega) hbig h2g
    obtain ⟨μ, hμ_prop, hμ_cross⟩ :=
      exists_perfectMatching_crossEdges_ge hsm (Nat.succ_pos _) hrs feet
        (fun p hp => (hfeet_spec p hp).left)
        (fun p hp => (hfeet_spec p hp).right.left)
        (fun p hp => (hfeet_spec p hp).right.right)
        hlen
    let μP : PerfMatch m := ⟨μ, hμ_prop⟩
    obtain ⟨cover, hcov_len, hcov_feet, hcov_sub, hcov_all⟩ := hcover (perfMatchEdgeBits μP)
    have hm1 : 1 ≤ m := by
      have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    exact (two_pow_sub_one_le_feet_of_permIP_cover hm1 (by omega) b (matchingIP m) P hcomp
      feet μP (perfMatchEdgeBits μP) (matchingIP_of_perfMatch μP)
      (fun idx hidx => hμ_cross _ (List.getElem_mem hidx))
      cover hcov_len
      (fun idx h h' => (hcov_feet idx h h').left)
      (fun idx h h' => (hcov_feet idx h h').right)
      hcov_sub hcov_all).trans hfeet_len

/-- Fixed-family logarithmic form of `matchingIP_readK_nbp_coNbp_lower_bound`, remaining
superpolynomial for every growing `k ≤ (1 / 2 - ε) * log₂ m`. -/
theorem matchingIP_readK_nbp_coNbp_log_lower_bound {m V k S : ℕ} (hk : 1 ≤ k) (b : Bool)
    (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V) (hread : P.IsReadK k)
    (hS : P.wireCount + 1 ≤ 2 ^ S)
    (hcomp : ∀ w, P.Accepts w ↔ matchingIP m w = b) :
    Nat.log 2 (m / (S + 1)) ≤ 2 * k + 2 * Nat.log 2 k + 15 := by
  by_contra hgt
  push Not at hgt
  set ℓ := Nat.log 2 k
  have hge16 : 2 * k + 2 * ℓ + 16 ≤ Nat.log 2 (m / (S + 1)) := hgt
  have hdiv_ne : m / (S + 1) ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at hge16
    omega
  have hpow_le_div : 2 ^ (2 * k + 2 * ℓ + 16) ≤ m / (S + 1) :=
    (Nat.pow_le_pow_right two_pos hge16).trans (Nat.pow_log_le_self 2 hdiv_ne)
  have hmul_le_m : (S + 1) * 2 ^ (2 * k + 2 * ℓ + 16) ≤ m := by
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos S)).mp hpow_le_div
    linarith
  have hk_lt : k < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  have hk_sq : k ^ 2 ≤ 2 ^ (2 * ℓ + 2) := by
    calc k ^ 2 ≤ (2 ^ (ℓ + 1)) ^ 2 := Nat.pow_le_pow_left hk_lt.le 2
      _ = 2 ^ (2 * ℓ + 2) := by
          rw [← pow_mul]
          congr 1
          ring
  have h4k : 4 ^ k = 2 ^ (2 * k) :=
    calc (4 : ℕ) ^ k = (2 ^ 2) ^ k := rfl
      _ = 2 ^ (2 * k) := by rw [← pow_mul]
  have hbig_pow : 16384 * k ^ 2 * 4 ^ k ≤ 2 ^ (2 * k + 2 * ℓ + 16) := by
    calc 16384 * k ^ 2 * 4 ^ k
        = 2 ^ 14 * k ^ 2 * 2 ^ (2 * k) := by
            rw [h4k]
            rfl
      _ ≤ 2 ^ 14 * 2 ^ (2 * ℓ + 2) * 2 ^ (2 * k) := by gcongr
      _ = 2 ^ (2 * k + 2 * ℓ + 16) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
  have hm_ge_big : (S + 1) * (16384 * k ^ 2 * 4 ^ k) ≤ m :=
    (Nat.mul_le_mul_left (S + 1) hbig_pow).trans hmul_le_m
  have hm_ge : 2176 * 4 ^ k ≤ m := by
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have h1 : 2176 * 4 ^ k ≤ 16384 * k ^ 2 * 4 ^ k := by
      have : 2176 ≤ 16384 * k ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right _ this
    calc 2176 * 4 ^ k ≤ 1 * (16384 * k ^ 2 * 4 ^ k) := by simpa using h1
      _ ≤ (S + 1) * (16384 * k ^ 2 * 4 ^ k) := Nat.mul_le_mul_right _ (Nat.succ_pos S)
      _ ≤ m := hm_ge_big
  -- Compare `matchingIP_readK_nbp_coNbp_lower_bound` with `(P.wireCount + 1)^(4k^2) ≤ 2^(4k^2 S)`.
  have hlb := matchingIP_readK_nbp_coNbp_lower_bound hk hm_ge b P hread hcomp
  have hpow_ub : 2 ^ (m / (2176 * 4 ^ k) - 1) ≤ 2 ^ (4 * k ^ 2 * S) := by
    calc 2 ^ (m / (2176 * 4 ^ k) - 1)
        ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := hlb
      _ ≤ (2 ^ S) ^ (4 * k ^ 2) := Nat.pow_le_pow_left hS _
      _ = 2 ^ (4 * k ^ 2 * S) := by rw [← pow_mul, mul_comm]
  have hexp_le : m / (2176 * 4 ^ k) - 1 ≤ 4 * k ^ 2 * S :=
    (Nat.pow_le_pow_iff_right one_lt_two).mp hpow_ub
  have hdiv_le : m / (2176 * 4 ^ k) ≤ 4 * k ^ 2 * S + 1 := by omega
  have hm_lt : m < (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k) := by
    have h1 := Nat.lt_mul_div_succ m (by positivity : 0 < 2176 * 4 ^ k)
    have h2 : 2176 * 4 ^ k * (m / (2176 * 4 ^ k) + 1) ≤
        2176 * 4 ^ k * (4 * k ^ 2 * S + 2) := Nat.mul_le_mul_left _ (by omega)
    linarith
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have hcontra : (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k) ≤ (S + 1) * (16384 * k ^ 2 * 4 ^ k) := by
    have h4k_pos : 0 < 4 ^ k := by positivity
    have hcoef : (4 * k ^ 2 * S + 2) * 2176 ≤ (S + 1) * (16384 * k ^ 2) := by nlinarith
    calc (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k)
        = ((4 * k ^ 2 * S + 2) * 2176) * 4 ^ k := by ring
      _ ≤ ((S + 1) * (16384 * k ^ 2)) * 4 ^ k := Nat.mul_le_mul_right _ hcoef
      _ = (S + 1) * (16384 * k ^ 2 * 4 ^ k) := by ring
  omega

end Cslib.BranchingPrograms
