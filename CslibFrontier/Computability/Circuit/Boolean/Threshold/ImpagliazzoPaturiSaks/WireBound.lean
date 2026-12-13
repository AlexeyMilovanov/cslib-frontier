/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LeveledCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.MainLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1 and Corollary 2 of Impagliazzo, Paturi and Saks

This module proves Theorem 1 and Corollary 2 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] for leveled threshold circuits
(`LeveledCircuit`).

* **Theorem 1** (`LeveledCircuit.exists_constOn_output`). A leveled circuit of depth `d` with at
  most `|F| · k` wires relative to the free variables `F` becomes constant on a refinement
  `(ρ', F')` of `(ρ, F)` with `|F| ≤ depthFactor d k · (2 |F'| + 1)`. The proof applies Lemma 3.1
  (`main_lemma_rel`) to the gates of level one, absorbs them (`LeveledCircuit.collapse`) and
  recurses with `k' = (4k² + 2) k`.
* **Corollary 2** (`parity_wire_bound`). If the circuit computes parity, then
  `n² ≤ (6k²)^(3^(d-1) - 1)`. Since `k` is an integer, a circuit with `E` wires gives only
  `E > n^(1 + 1/(3^(d-1) - 1)) / √6 - n` (take `k = ⌈E / n⌉`); the original states at least
  `n^(1 + 1/(3^(d-1) - 1)) / (3√2)` edges.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.depthFactor`: the bound of Theorem 1.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.exists_constOn_output`: Theorem 1.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound`: Corollary 2.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 3, Theorem 1 and Corollary 2][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
/-! ### Theorem 1 -/

/-- The bound of Theorem 1: `depthFactor 1 k = 1` and
`depthFactor (d + 2) k = (4k² + 2) · depthFactor (d + 1) ((4k² + 2) k)`. -/
@[expose] def depthFactor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | d + 2, k => (4 * k * k + 2) * depthFactor (d + 1) ((4 * k * k + 2) * k)

@[simp] theorem depthFactor_zero (k : ℕ) : depthFactor 0 k = 1 := rfl

@[simp] theorem depthFactor_one (k : ℕ) : depthFactor 1 k = 1 := rfl

@[simp] theorem depthFactor_add_two (d k : ℕ) :
    depthFactor (d + 2) k = (4 * k * k + 2) * depthFactor (d + 1) ((4 * k * k + 2) * k) := rfl

/-- The bound of Theorem 1 is positive. -/
theorem one_le_depthFactor : ∀ d k, 1 ≤ depthFactor d k
  | 0, _ => le_refl _
  | 1, _ => le_refl _
  | d + 2, k => by
    simp only [depthFactor]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
        (Nat.one_le_iff_ne_zero.1 (one_le_depthFactor _ _)))

/-- Constancy on a refined subcube passes to a function that agrees on the original subcube. -/
theorem ConstOn.congr_agreesOff
    {f g : BitString n → Bool} {z z' : BitString n} {F F' : Finset (Fin n)}
    (hk : ConstOn f z' F') (h : Refines z F z' F') (hfg : ∀ x, AgreesOff F z x → f x = g x) :
    ConstOn g z' F' := fun x y hx hy =>
  (hfg x (h.agreesOff hx)).symm.trans ((hk x y hx hy).trans (hfg y (h.agreesOff hy)))

namespace LeveledCircuit

/-- A gate of level one is monotone once the inputs of negative weight are flipped. -/
private theorem monotone_eval_add_orientation {C : LeveledCircuit n R} {i : Fin C.N}
    (hi : C.level i = 1) : Monotone fun x => C.eval (x + orientation (C.w i)) i := by
  simp only [C.eval_of_level_one _ hi]
  exact monotone_gateValue_add _ _ _ _

/-- An output gate of level one: Corollary 1. -/
theorem exists_constOn_of_level_one (C : LeveledCircuit n R) (out : Fin C.N) (ho : C.level out = 1)
    (ρ : BitString n) (F : Finset (Fin n)) :
    ∃ ρ' F', Refines ρ F ρ' F' ∧ F.card ≤ 2 * F'.card + 1 ∧
      ConstOn (fun α => C.eval α out) ρ' F' := by
  obtain ⟨ρ', F', hv, hc, hk⟩ := exists_refines_constOn (f := fun α => C.eval α out) ρ F
    (monotone_eval_add_orientation ho)
  exact ⟨ρ', F', hv, by omega, hk⟩

/-! ### Absorbing the first level -/

/-- The gates of level one as functions of the inputs, with every other gate replaced by the
constant `false`: the functions to which the main lemmas are applied. -/
@[expose] def levelOneGate (C : LeveledCircuit n R) (i : Fin C.N) : BitString n → Bool :=
  if C.level i = 1 then fun α => C.eval α i else fun _ => false

/-- `levelOneGate C i` is monotone once the inputs of negative weight of gate `i` are flipped. -/
theorem monotone_levelOneGate (C : LeveledCircuit n R) (i : Fin C.N) :
    Monotone fun x => C.levelOneGate i (x + orientation (C.w i)) := by
  by_cases hi : C.level i = 1
  · simpa only [levelOneGate, hi, ite_true] using monotone_eval_add_orientation hi
  · simp only [levelOneGate, hi, ite_false]
    exact monotone_const

/-- `levelOneGate C i` reads only the inputs of nonzero weight in gate `i`. -/
theorem levelOneGate_congr (C : LeveledCircuit n R) (i : Fin C.N) {α α' : BitString n}
    (h : ∀ x ∈ univ.filter (fun x => C.w i x ≠ 0), α x = α' x) :
    C.levelOneGate i α = C.levelOneGate i α' := by
  by_cases hi : C.level i = 1
  · simp only [levelOneGate, hi, ite_true]
    rw [C.eval_of_level_one α hi, C.eval_of_level_one α' hi]
    exact gateValue_congr_inputs _ _ _ _ fun x hx => h x (mem_filter.2 ⟨mem_univ x, hx⟩)
  · simp [levelOneGate, hi]

/-- A choice `T` of free variables for the gates of level one on the subcube `(ρ1, F1)`, in the
form `collapse` and `collapseLayered` need. -/
structure IsFreeVarChoice (C : LeveledCircuit n R) (ρ1 : BitString n) (F1 : Finset (Fin n))
    (T : Fin C.N → Finset (Fin n)) : Prop where
  /-- On the subcube, each gate of level one is determined by the at most one variable in
  `T i`. -/
  determines : ∀ i, C.level i = 1 → (T i).card ≤ 1 ∧ ∀ α α', AgreesOff F1 ρ1 α →
    AgreesOff F1 ρ1 α' → (∀ x ∈ T i, α x = α' x) → C.eval α i = C.eval α' i
  /-- A gate whose `levelOneGate` is constant on the subcube gets no free variable. -/
  eq_empty_of_constOn : ∀ i, ConstOn (C.levelOneGate i) ρ1 F1 → T i = ∅

/-- The conclusion of the main lemmas for the functions `levelOneGate C` yields a choice of free
variables. -/
theorem exists_isFreeVarChoice {C : LeveledCircuit n R} {ρ1 : BitString n} {F1 : Finset (Fin n)}
    (h : ∀ i, AtMostOneFree (C.levelOneGate i) ρ1 F1) : ∃ T, IsFreeVarChoice C ρ1 F1 T := by
  classical
  choose T0 hT0 using h
  refine ⟨fun i => if ConstOn (C.levelOneGate i) ρ1 F1 then ∅ else T0 i, ⟨fun i hi => ?_,
    fun i hc => ite_eq_left hc⟩⟩
  have e : ∀ α, C.levelOneGate i α = C.eval α i := fun α => by simp [levelOneGate, hi]
  by_cases hc : ConstOn (C.levelOneGate i) ρ1 F1
  · refine ⟨by simp [hc], fun α α' h1 h2 _ => ?_⟩
    rw [← e, ← e]
    exact hc α α' h1 h2
  · refine ⟨by simpa [hc] using (hT0 i).1, fun α α' h1 h2 h3 => ?_⟩
    rw [← e, ← e]
    exact (hT0 i).2 α α' h1 h2 (by simpa [hc] using h3)

/-- **Theorem 1** [Impagliazzo, Paturi and Saks, Theorem 1], relative to a subcube: a leveled
circuit of depth `d` with at most `|F| · k` wires becomes constant on a refinement `(ρ', F')` with
`|F| ≤ depthFactor d k · (2 |F'| + 1)`. -/
theorem exists_constOn_output : ∀ d (C : LeveledCircuit n R) (out : Fin C.N), (∀ j, C.level j ≤ d) →
    ∀ (ρ : BitString n) (F : Finset (Fin n)) (k : ℕ), 1 ≤ k → C.wires F ≤ F.card * k →
    ∃ ρ' F', Refines ρ F ρ' F' ∧ F.card ≤ depthFactor d k * (2 * F'.card + 1) ∧
      ConstOn (fun α => C.eval α out) ρ' F' := by
  intro d
  induction d with
  | zero =>
    intro C out hd
    exact absurd ((C.one_le_level out).trans (hd out)) (by norm_num)
  | succ d ih =>
    intro C out hd ρ F k hk hw
    by_cases ho : C.level out = 1
    · obtain ⟨ρ', F', hv, hc, hkk⟩ := exists_constOn_of_level_one C out ho ρ F
      exact ⟨ρ', F', hv, hc.trans (Nat.le_mul_of_pos_left _ (one_le_depthFactor _ _)), hkk⟩
    rcases d with _ | d
    · exact absurd (le_antisymm (hd out) (C.one_le_level out)) ho
    -- absorb the first level
    have hsum : ∑ i, (univ.filter (fun x => C.w i x ≠ 0) ∩ F).card ≤ C.wires F := by
      simp only [filter_inter, univ_inter, wires]
      exact sum_le_sum fun i _ => Nat.le_add_right _ _
    obtain ⟨ρ1, F1, hv1, hc1, hfree⟩ := main_lemma_rel ρ F C.levelOneGate
      (fun i => orientation (C.w i)) C.monotone_levelOneGate
      (fun i => univ.filter (fun x => C.w i x ≠ 0)) (fun i _ _ => C.levelOneGate_congr i) k hk
      (hsum.trans hw)
    obtain ⟨T, hT⟩ := exists_isFreeVarChoice hfree
    have hdK : ∀ j, (collapse C ρ1 T).level j ≤ d + 1 := fun j => by
      have := hd j
      rw [level_collapse]
      split_ifs <;> omega
    set k' := (4 * k * k + 2) * k with hk'
    have hwK : (collapse C ρ1 T).wires F1 ≤ F1.card * k' :=
      calc (collapse C ρ1 T).wires F1 ≤ C.wires F := wires_collapse hv1.subset
        _ ≤ F.card * k := hw
        _ ≤ ((4 * k * k + 2) * F1.card) * k := Nat.mul_le_mul_right _ hc1
        _ = F1.card * k' := by
          rw [hk']
          ring
    obtain ⟨ρ2, F2, hv2, hc2, hk2⟩ :=
      ih (collapse C ρ1 T) out hdK ρ1 F1 k' (Nat.mul_pos (by positivity) hk) hwK
    refine ⟨ρ2, F2, hv1.trans hv2, ?_,
      hk2.congr_agreesOff hv2 fun α hα => eval_collapse hT.determines hα _ out rfl⟩
    calc F.card ≤ (4 * k * k + 2) * F1.card := hc1
      _ ≤ (4 * k * k + 2) * (depthFactor (d + 1) k' * (2 * F2.card + 1)) :=
          Nat.mul_le_mul_left _ hc2
      _ = depthFactor (d + 1 + 1) k * (2 * F2.card + 1) := by
        simp only [depthFactor, hk']
        ring

/-- **Corollary 2**, counting form: a leveled circuit of depth `d` with at most `n · k` wires that
computes parity has `n ≤ depthFactor d k`. -/
private theorem le_depthFactor_of_parity (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d)
    (k : ℕ) (hk : 1 ≤ k) (hw : C.wires univ ≤ n * k) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ depthFactor d k := by
  obtain ⟨ρ', F', -, hc, hkk⟩ := exists_constOn_output d C out hd (fun _ => false) univ k hk
    (by rwa [card_univ, Fintype.card_fin])
  rw [card_univ, Fintype.card_fin] at hc
  rcases F'.eq_empty_or_nonempty with he | hne
  · rw [he] at hc
    simpa using hc
  · exfalso
    apply not_constOn_parity ρ' hne
    intro α α' h1 h2
    rw [← hpar, ← hpar]
    exact hkk α α' h1 h2

end LeveledCircuit

/-! ### Estimating `depthFactor` -/

/-- The square of the bound of Theorem 1 is at most `(6k²)^(3^d - 1)`. -/
theorem depthFactor_sq_le : ∀ d k, 1 ≤ k → depthFactor (d + 1) k ^ 2 ≤ (6 * k * k) ^ (3 ^ d - 1)
  | 0, k, _ => by simp [depthFactor]
  | d + 1, k, hk => by
    have ih := depthFactor_sq_le d ((4 * k * k + 2) * k) (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by omega)))
    simp only [depthFactor]
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have he : 3 ^ (d + 1) - 1 = 2 + 3 * (3 ^ d - 1) := by
      rw [pow_succ]
      omega
    have hb1 : (4 * k * k + 2) ^ 2 ≤ (6 * k * k) ^ 2 := by
      apply Nat.pow_le_pow_left
      nlinarith
    have hb2 : 6 * ((4 * k * k + 2) * k) * ((4 * k * k + 2) * k) ≤ (6 * k * k) ^ 3 := by
      have : 4 * k * k + 2 ≤ 6 * k * k := by nlinarith
      have h6 : (4 * k * k + 2) * k ≤ 6 * k * k * k := Nat.mul_le_mul_right _ this
      calc 6 * ((4 * k * k + 2) * k) * ((4 * k * k + 2) * k)
          ≤ 6 * (6 * k * k * k) * (6 * k * k * k) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h6
        _ = (6 * k * k) ^ 3 := by ring
    rw [mul_pow, he, pow_add, pow_mul]
    apply Nat.mul_le_mul hb1
    exact ih.trans (Nat.pow_le_pow_left hb2 _)

/-- **Corollary 2** [Impagliazzo, Paturi and Saks, Corollary 2]: a leveled circuit with all levels
at most `d` and at most `n · k` wires (`k ≥ 1`) computing parity has
`n² ≤ (6k²)^(3^(d-1) - 1)`. -/
theorem parity_wire_bound (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d)
    (k : ℕ) (hk : 1 ≤ k) (hw : C.wires univ ≤ n * k) (hpar : ∀ α, C.eval α out = parity n α) :
    n ^ 2 ≤ (6 * k * k) ^ (3 ^ (d - 1) - 1) := by
  have hd1 : 1 ≤ d := (C.one_le_level out).trans (hd out)
  have h1 := LeveledCircuit.le_depthFactor_of_parity C out d hd k hk hw hpar
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  calc n ^ 2 ≤ depthFactor (d' + 1) k ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ _ := by simpa using depthFactor_sq_le d' k hk


end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
