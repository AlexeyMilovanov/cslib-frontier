/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choquet sums over the upper sets of a finite poset

Let `Ω` be a finite poset and `w` a real function on the finsets of `Ω` that is *supermodular on
upper sets*: `w S + w T ≤ w (S ∪ T) + w (S ∩ T)` for upper sets `S, T`
(`Cslib.Order.SupermodularOn`). An enumeration `e` of `Ω` *lists larger elements first*
(`Cslib.Order.IsLinExt`) when all its initial segments (`Cslib.Order.initSeg`) are upper sets. Its
*increments* `Cslib.Order.incr w e p` are the jumps of `w` along these initial segments.

For an upper set `U`, the increments over `U` add up to at least `w U - w ∅`, with equality when
`U` is an initial segment of `e` (`Cslib.Order.sum_incr_ge`, `Cslib.Order.sum_incr_initSeg`); for a
modular `w` there is always equality (`Cslib.Order.sum_incr_eq`).
A *chain* of upper sets
`Ω = S 0 ⊇ S 1 ⊇ ⋯` with increasing levels `h 0 ≤ h 1 ≤ ⋯` represents the function
`Σ_j Δh_j 1_{S j}` (`Cslib.Order.chainFun`) and has the *Choquet sum* `Σ_j Δh_j (w (S j) - w ∅)`
(`Cslib.Order.choquet`). The Choquet sum is at most the sum of the represented function against
the increments of any enumeration listing larger elements first, with equality when the chain
consists of initial segments (`Cslib.Order.choquet_le_sum`, `Cslib.Order.choquet_eq_sum`).
Consequently Choquet sums are *concave*: if the function of a chain of initial segments is
`α f₁ + β f₂` with `α, β ≥ 0`, its Choquet sum is at least `α` and `β` times those of `f₁` and `f₂`
(`Cslib.Order.choquet_combo_le`). Every monotone `f` has an enumeration listing larger elements
first along which it decreases (`Cslib.Order.exists_isLinExt_antitone`), whose initial segments
form a chain representing `f` (`Cslib.Order.chainFun_enum`).

This is the comparison step in the proof of [OpenAI2026HamiltonianPermanent, Proposition 9.3], for
`w(S) = dim_*(A ∩ U_S)` on the grid of two flags.

## Main definitions

* `Cslib.Order.IsLinExt`, `Cslib.Order.initSeg`, `Cslib.Order.incr`.
* `Cslib.Order.SupermodularOn`, `Cslib.Order.IsUpperFamily`, `Cslib.Order.chainFun`,
  `Cslib.Order.choquet`.

## Main results

* `Cslib.Order.sum_incr_ge`, `Cslib.Order.sum_incr_eq`.
* `Cslib.Order.choquet_le_sum`, `Cslib.Order.choquet_combo_le`.
* `Cslib.Order.exists_isLinExt_antitone`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Proposition 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Order

variable {Ω : Type*} [Fintype Ω]

/-- The first `i` elements of an enumeration. -/
@[expose] def initSeg (e : Fin (Fintype.card Ω) ≃ Ω) (i : ℕ) : Finset Ω :=
  univ.filter fun p => ((e.symm p : Fin _) : ℕ) < i

variable {e : Fin (Fintype.card Ω) ≃ Ω}

theorem mem_initSeg {i : ℕ} {p : Ω} : p ∈ initSeg e i ↔ ((e.symm p : Fin _) : ℕ) < i := by
  simp [initSeg]

theorem initSeg_zero (e : Fin (Fintype.card Ω) ≃ Ω) : initSeg e 0 = ∅ := by
  ext p
  simp [mem_initSeg]

theorem initSeg_of_le (e : Fin (Fintype.card Ω) ≃ Ω) {i : ℕ} (hi : Fintype.card Ω ≤ i) :
    initSeg e i = univ := by
  ext p
  simp only [mem_initSeg, mem_univ, iff_true]
  exact lt_of_lt_of_le (e.symm p).isLt hi

private theorem initSeg_min (e : Fin (Fintype.card Ω) ≃ Ω) (i : ℕ) :
    initSeg e (min i (Fintype.card Ω)) = initSeg e i := by
  ext p
  simp only [mem_initSeg, lt_min_iff, (e.symm p).isLt, and_true]

theorem initSeg_mono (e : Fin (Fintype.card Ω) ≃ Ω) {i j : ℕ} (hij : i ≤ j) :
    initSeg e i ⊆ initSeg e j := fun _ hp =>
  mem_initSeg.mpr (lt_of_lt_of_le (mem_initSeg.mp hp) hij)

variable [PartialOrder Ω]

/-- An enumeration of `Ω` *lists larger elements first*. -/
@[expose] def IsLinExt (e : Fin (Fintype.card Ω) ≃ Ω) : Prop := ∀ i j, e i ≤ e j → j ≤ i

theorem isUpperSet_initSeg (he : IsLinExt e) (i : ℕ) : IsUpperSet (initSeg e i : Set Ω) := by
  intro p q hpq hp
  simp only [mem_coe, mem_initSeg] at *
  have := he (e.symm p) (e.symm q) (by simpa using hpq)
  exact lt_of_le_of_lt (Fin.le_def.mp this) hp

variable [DecidableEq Ω]

/-- `w` is *supermodular on upper sets*. -/
@[expose] def SupermodularOn (w : Finset Ω → ℝ) : Prop :=
  ∀ S T : Finset Ω, IsUpperSet (S : Set Ω) → IsUpperSet (T : Set Ω) →
    w S + w T ≤ w (S ∪ T) + w (S ∩ T)

/-- The increment of `w` when the enumeration `e` reaches `p`. -/
@[expose] noncomputable def incr (w : Finset Ω → ℝ) (e : Fin (Fintype.card Ω) ≃ Ω) (p : Ω) : ℝ :=
  w (initSeg e ((e.symm p : ℕ) + 1)) - w (initSeg e (e.symm p : ℕ))

omit [PartialOrder Ω] in
private theorem sum_incr_eq_fin (w : Finset Ω → ℝ) (U : Finset Ω) :
    ∑ p ∈ U, incr w e p = ∑ i : Fin (Fintype.card Ω),
      if e i ∈ U then w (initSeg e ((i : ℕ) + 1)) - w (initSeg e (i : ℕ)) else 0 := by
  rw [← sum_ite_mem_eq U (incr w e), ← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  simp [incr]

/-- **Increments over an upper set** add up to at least its value. -/
theorem sum_incr_ge {w : Finset Ω → ℝ} (hw : SupermodularOn w) (he : IsLinExt e) {U : Finset Ω}
    (hU : IsUpperSet (U : Set Ω)) : w U - w ∅ ≤ ∑ p ∈ U, incr w e p := by
  have hsum := Finset.sum_range_sub (fun i => w (initSeg e i ∩ U)) (Fintype.card Ω)
  simp only [initSeg_of_le e le_rfl, initSeg_zero, univ_inter, empty_inter] at hsum
  rw [← hsum, Finset.sum_range, sum_incr_eq_fin]
  refine sum_le_sum fun i _ => ?_
  have key : ∀ p, ((e.symm p : Fin _) : ℕ) = i ↔ p = e i := fun p =>
    ⟨fun h => by rw [← e.apply_symm_apply p]; exact congrArg e (Fin.ext h),
      fun h => by simp [h]⟩
  by_cases hi : e i ∈ U
  · rw [ite_eq_left hi]
    have h1 : initSeg e i ∪ (initSeg e (i + 1) ∩ U) = initSeg e (i + 1) := by
      ext p
      simp only [mem_union, mem_inter, mem_initSeg]
      constructor
      · rintro (h | ⟨h, -⟩) <;> omega
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, (key p).mp h ▸ hi⟩
    have h2 : initSeg e i ∩ (initSeg e (i + 1) ∩ U) = initSeg e i ∩ U := by
      ext p
      simp only [mem_inter, mem_initSeg]
      constructor
      · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by omega, h'⟩
    have := hw (initSeg e i) (initSeg e (i + 1) ∩ U) (isUpperSet_initSeg he _)
      (by rw [coe_inter]; exact (isUpperSet_initSeg he _).inter hU)
    rw [h1, h2] at this
    linarith
  · rw [ite_eq_right hi]
    have : initSeg e (i + 1) ∩ U = initSeg e i ∩ U := by
      ext p
      simp only [mem_inter, mem_initSeg]
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact h
        · exact absurd ((key p).mp h ▸ h') hi
      · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
    rw [this, sub_self]

omit [PartialOrder Ω] [DecidableEq Ω] in
/-- Over an initial segment, the increments add up to its value. -/
theorem sum_incr_initSeg (w : Finset Ω → ℝ) (e : Fin (Fintype.card Ω) ≃ Ω) (j : ℕ) :
    ∑ p ∈ initSeg e j, incr w e p = w (initSeg e j) - w ∅ := by
  classical
  have hsum := Finset.sum_range_sub (fun i => w (initSeg e (min i j))) (Fintype.card Ω)
  simp only [min_comm _ j, initSeg_min] at hsum
  rw [show min j 0 = 0 by simp, initSeg_zero] at hsum
  rw [← hsum, Finset.sum_range, sum_incr_eq_fin]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < j
  · rw [ite_eq_left (mem_initSeg.mpr (by simpa using hi)), min_eq_right (by omega),
      min_eq_right hi.le]
  · rw [ite_eq_right (by simpa [mem_initSeg] using hi), min_eq_left (by omega),
      min_eq_left (by omega), sub_self]

/-- For a *modular* `w`, the increments over every upper set add up to its value. -/
theorem sum_incr_eq {W : Finset Ω → ℝ}
    (hW : ∀ S T : Finset Ω, IsUpperSet (S : Set Ω) → IsUpperSet (T : Set Ω) →
      W S + W T = W (S ∪ T) + W (S ∩ T))
    (he : IsLinExt e) {U : Finset Ω} (hU : IsUpperSet (U : Set Ω)) :
    ∑ p ∈ U, incr W e p = W U - W ∅ := by
  refine le_antisymm ?_ (sum_incr_ge (fun S T hS hT => (hW S T hS hT).le) he hU)
  have h := sum_incr_ge (w := fun S => -W S) (fun S T hS hT => by
    have := hW S T hS hT; simp only; linarith) he hU
  have hneg : ∀ p, incr (fun S => -W S) e p = -incr W e p := fun p => by
    simp only [incr]; ring
  simp only [hneg, sum_neg_distrib] at h
  linarith

/-! ### Chains and Choquet sums -/

/-- The increments `h 0, h 1 - h 0, h 2 - h 1, …` of a sequence of levels. -/
@[expose] def delta (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => h 0
  | j + 1 => h (j + 1) - h j

theorem sum_range_delta (h : ℕ → ℝ) (k : ℕ) : ∑ j ∈ range (k + 1), delta h j = h k := by
  induction k with
  | zero => simp [delta]
  | succ k ih => rw [sum_range_succ, ih, delta]; ring

/-- A family of upper sets starting at the whole poset, with nondecreasing levels.
The comparison applies even when the sets are not nested. -/
structure IsUpperFamily (r : ℕ) (h : ℕ → ℝ) (S : ℕ → Finset Ω) : Prop where
  upper : ∀ j < r, IsUpperSet (S j : Set Ω)
  zero : 0 < r → S 0 = univ
  delta_nonneg : ∀ j, 0 < j → j < r → 0 ≤ delta h j

/-- The function `Σ_{j < r} Δh_j 1_{S j}` represented by a chain. -/
@[expose] noncomputable def chainFun (r : ℕ) (h : ℕ → ℝ) (S : ℕ → Finset Ω) (p : Ω) : ℝ :=
  ∑ j ∈ range r, delta h j * if p ∈ S j then 1 else 0

/-- The Choquet sum `Σ_{j < r} Δh_j (w (S j) - w ∅)` of a chain. -/
@[expose] noncomputable def choquet (w : Finset Ω → ℝ) (r : ℕ) (h : ℕ → ℝ) (S : ℕ → Finset Ω) :
    ℝ :=
  ∑ j ∈ range r, delta h j * (w (S j) - w ∅)

omit [PartialOrder Ω] in
private theorem sum_chainFun_mul (r : ℕ) (h : ℕ → ℝ) (S : ℕ → Finset Ω) (ν : Ω → ℝ) :
    ∑ p, chainFun r h S p * ν p = ∑ j ∈ range r, delta h j * ∑ p ∈ S j, ν p := by
  simp only [chainFun, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_ite_mem_eq (S j) ν, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- **The Choquet sum is at most the sum against increments.** -/
theorem choquet_le_sum {w : Finset Ω → ℝ} (hw : SupermodularOn w) (he : IsLinExt e) {r : ℕ}
    {h : ℕ → ℝ} {S : ℕ → Finset Ω} (hS : IsUpperFamily r h S) :
    choquet w r h S ≤ ∑ p, chainFun r h S p * incr w e p := by
  rw [sum_chainFun_mul, choquet]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hS.zero hj, ← initSeg_of_le e le_rfl, sum_incr_initSeg]
  · exact mul_le_mul_of_nonneg_left (sum_incr_ge hw he (hS.upper j hj))
      (hS.delta_nonneg j hj0 hj)

omit [PartialOrder Ω] in
/-- For a chain of initial segments, the Choquet sum is the sum against increments. -/
theorem choquet_eq_sum (w : Finset Ω → ℝ) {r : ℕ} {h : ℕ → ℝ} {S : ℕ → Finset Ω}
    (hS : ∀ j < r, ∃ i, S j = initSeg e i) :
    choquet w r h S = ∑ p, chainFun r h S p * incr w e p := by
  rw [sum_chainFun_mul, choquet]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨i, hi⟩ := hS j (mem_range.mp hj)
  rw [hi, sum_incr_initSeg]

/-- For a *modular* `W`, the Choquet sum of every chain of upper sets is the sum against
increments. -/
theorem choquet_eq_sum_of_modular {W : Finset Ω → ℝ}
    (hW : ∀ S T : Finset Ω, IsUpperSet (S : Set Ω) → IsUpperSet (T : Set Ω) →
      W S + W T = W (S ∪ T) + W (S ∩ T))
    (he : IsLinExt e) {r : ℕ} {h : ℕ → ℝ} {S : ℕ → Finset Ω}
    (hS : ∀ j < r, IsUpperSet (S j : Set Ω)) :
    choquet W r h S = ∑ p, chainFun r h S p * incr W e p := by
  rw [sum_chainFun_mul, choquet]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_incr_eq hW he (hS j (mem_range.mp hj))]

private theorem delta_congr {h₁ h₂ : ℕ → ℝ} {r : ℕ} (h : ∀ j < r, h₁ j = h₂ j)
    {j : ℕ} (hj : j < r) :
    delta h₁ j = delta h₂ j := by
  cases j with
  | zero => exact h 0 hj
  | succ j => rw [delta, delta, h _ hj, h j (by omega)]

omit [Fintype Ω] [PartialOrder Ω] in
theorem chainFun_congr {h₁ h₂ : ℕ → ℝ} {r : ℕ} (h : ∀ j < r, h₁ j = h₂ j) (S : ℕ → Finset Ω) :
    chainFun r h₁ S = chainFun r h₂ S := by
  funext p
  exact sum_congr rfl fun j hj => by rw [delta_congr h (mem_range.mp hj)]

/-- `Σ_{j < r} Δh_j [j ≤ i] = h i` for `i < r`. -/
theorem sum_delta_mul_ite_le (h : ℕ → ℝ) {r i : ℕ} (hi : i < r) :
    ∑ j ∈ range r, delta h j * (if j ≤ i then 1 else 0) = h i := by
  rw [← sum_range_add_sum_Ico _ (show i + 1 ≤ r by omega)]
  have h1 : ∑ j ∈ range (i + 1), delta h j * (if j ≤ i then (1 : ℝ) else 0) =
      ∑ j ∈ range (i + 1), delta h j :=
    sum_congr rfl fun j hj => by rw [ite_eq_left (by rw [mem_range] at hj; omega), mul_one]
  have h2 : ∑ j ∈ Ico (i + 1) r, delta h j * (if j ≤ i then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun j hj => by rw [ite_eq_right (by rw [mem_Ico] at hj; omega), mul_zero]
  rw [h1, h2, add_zero, sum_range_delta]

/-- **Choquet sums are concave.** -/
theorem choquet_combo_le {w : Finset Ω → ℝ} (hw : SupermodularOn w) (he : IsLinExt e)
    {r₁ r₂ r₃ : ℕ} {h₁ h₂ h₃ : ℕ → ℝ} {S₁ S₂ S₃ : ℕ → Finset Ω} (hS₁ : IsUpperFamily r₁ h₁ S₁)
    (hS₂ : IsUpperFamily r₂ h₂ S₂) (hS₃ : ∀ j < r₃, ∃ i, S₃ j = initSeg e i) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf : ∀ p, chainFun r₃ h₃ S₃ p = α * chainFun r₁ h₁ S₁ p + β * chainFun r₂ h₂ S₂ p) :
    α * choquet w r₁ h₁ S₁ + β * choquet w r₂ h₂ S₂ ≤ choquet w r₃ h₃ S₃ := by
  rw [choquet_eq_sum w hS₃]
  simp only [hf, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (choquet_le_sum hw he hS₁) hα)
    (mul_le_mul_of_nonneg_left (choquet_le_sum hw he hS₂) hβ)

/-! ### Sorted enumerations -/

omit [DecidableEq Ω] [PartialOrder Ω] in
/-- Every injective map to a linear order has an increasing enumeration. -/
private theorem exists_equiv_strictMono {β : Type*} [LinearOrder β] (κ : Ω → β)
    (hκ : Function.Injective κ) : ∃ e : Fin (Fintype.card Ω) ≃ Ω, StrictMono (κ ∘ e) := by
  classical
  have hs : (univ.image κ).card = Fintype.card Ω := by
    rw [card_image_of_injective _ hκ, card_univ]
  let o := (univ.image κ).orderIsoOfFin hs
  have hmem : ∀ i, ∃ p, κ p = (o i : β) := fun i => by
    obtain ⟨p, -, hp⟩ := mem_image.mp (o i).property
    exact ⟨p, hp⟩
  choose g hg using hmem
  have hmono : StrictMono (κ ∘ g) := fun i j hij => by
    simp only [Function.comp, hg]
    exact o.strictMono hij
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hmono.injective.of_comp, by simp⟩
  exact ⟨Equiv.ofBijective g hb, hmono⟩

open scoped Classical in
/-- The number of elements below `p`, a strictly monotone height. -/
private noncomputable def height (p : Ω) : ℕ := (univ.filter (· < p)).card

omit [DecidableEq Ω] in
private theorem height_lt {p q : Ω} (h : p < q) : height p < height q := by
  classical
  unfold height
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans h
  · have := hsub (by simpa using h : p ∈ univ.filter (· < q))
    simp at this

omit [DecidableEq Ω] in
/-- **A monotone function has a decreasing enumeration listing larger elements first.** -/
theorem exists_isLinExt_antitone (f : Ω → ℝ) (hf : Monotone f) :
    ∃ e : Fin (Fintype.card Ω) ≃ Ω, IsLinExt e ∧ Antitone (f ∘ e) := by
  let κ : Ω → Lex (ℝ × Lex (ℤ × ℕ)) := fun p =>
    toLex (-f p, toLex (-(height p : ℤ), (Fintype.equivFin Ω p : ℕ)))
  have hκ : Function.Injective κ := fun p q hpq => by
    simp only [κ, toLex_inj, Prod.mk.injEq] at hpq
    exact (Fintype.equivFin Ω).injective (Fin.ext hpq.2.2)
  have key : ∀ {p q : Ω}, p < q → κ q < κ p := fun {p q} h => by
    simp only [κ, Prod.Lex.toLex_lt_toLex]
    rcases (hf h.le).lt_or_eq with h' | h'
    · exact Or.inl (by linarith)
    · refine Or.inr ⟨by rw [h'], Or.inl ?_⟩
      have := height_lt h
      omega
  obtain ⟨e, he⟩ := exists_equiv_strictMono κ hκ
  refine ⟨e, fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hlt
    push Not at hlt
    rcases hij.eq_or_lt with h | h
    · exact hlt.ne (e.injective h)
    · exact lt_asymm (he hlt) (key h)
  · have := he.monotone hij
    simp only [Function.comp, κ, Prod.Lex.toLex_le_toLex] at this
    simp only [Function.comp]
    rcases this with h | ⟨h, -⟩ <;> linarith

/-! ### The chain of an enumeration -/

/-- The levels of the chain of an enumeration: `f` at the elements, last element first. -/
@[expose] noncomputable def enumLevel (e : Fin (Fintype.card Ω) ≃ Ω) (f : Ω → ℝ) (j : ℕ) : ℝ :=
  if h : Fintype.card Ω - 1 - j < Fintype.card Ω then f (e ⟨_, h⟩) else 0

/-- The sets of the chain of an enumeration: its initial segments, longest first. -/
@[expose] def enumSet (e : Fin (Fintype.card Ω) ≃ Ω) (j : ℕ) : Finset Ω :=
  initSeg e (Fintype.card Ω - j)

omit [DecidableEq Ω] in
theorem isUpperFamily_enum (he : IsLinExt e) {f : Ω → ℝ} (hf : Antitone (f ∘ e)) :
    IsUpperFamily (Fintype.card Ω) (enumLevel e f) (enumSet e) where
  upper j _ := isUpperSet_initSeg he _
  zero _ := by rw [enumSet, Nat.sub_zero, initSeg_of_le e le_rfl]
  delta_nonneg j hj0 hj := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj0
    simp only [zero_add] at *
    rw [delta, sub_nonneg, enumLevel, enumLevel, dite_eq_left (by omega), dite_eq_left (by omega)]
    exact hf (Fin.mk_le_mk.mpr (by omega))

omit [PartialOrder Ω] in
theorem chainFun_enum {f : Ω → ℝ} (p : Ω) :
    chainFun (Fintype.card Ω) (enumLevel e f) (enumSet e) p = f p := by
  have hi := (e.symm p).isLt
  have hk : Fintype.card Ω - (e.symm p : ℕ) ≤ Fintype.card Ω := Nat.sub_le _ _
  have hmem : ∀ j, p ∈ enumSet e j ↔ j < Fintype.card Ω - (e.symm p : ℕ) := fun j => by
    rw [enumSet, mem_initSeg]
    omega
  rw [chainFun, ← sum_range_add_sum_Ico _ hk]
  have h1 : ∑ j ∈ range (Fintype.card Ω - (e.symm p : ℕ)), delta (enumLevel e f) j *
      (if p ∈ enumSet e j then (1 : ℝ) else 0) =
        ∑ j ∈ range (Fintype.card Ω - (e.symm p : ℕ)), delta (enumLevel e f) j := by
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left ((hmem j).mpr (mem_range.mp hj)), mul_one]
  have h2 : ∑ j ∈ Ico (Fintype.card Ω - (e.symm p : ℕ)) (Fintype.card Ω),
      delta (enumLevel e f) j * (if p ∈ enumSet e j then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [ite_eq_right (fun h => by rw [mem_Ico] at hj; have := (hmem j).mp h; omega), mul_zero]
  rw [h1, h2, add_zero,
    show Fintype.card Ω - (e.symm p : ℕ) = (Fintype.card Ω - 1 - (e.symm p : ℕ)) + 1 by omega,
    sum_range_delta, enumLevel, dite_eq_left (by omega)]
  congr 1
  calc e ⟨_, _⟩ = e (e.symm p) := congrArg e (Fin.ext (by simp only; omega))
    _ = p := e.apply_symm_apply p

end Cslib.Order
