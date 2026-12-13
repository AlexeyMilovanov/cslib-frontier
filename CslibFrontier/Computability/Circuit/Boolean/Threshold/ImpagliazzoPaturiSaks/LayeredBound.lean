/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LayeredCircuit
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.WeightedMainLemma
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.WireBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The recursion of Theorem 3 and a variant of Corollary 4 of Impagliazzo, Paturi and Saks

This module proves the recursion behind Theorem 3 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] for layered threshold circuits
(`LeveledCircuit.IsLayered`), and a variant of Corollary 4, not the cited result.

* **The recursion of Theorem 3** (`LeveledCircuit.exists_constOn_output_of_isLayered`), a step of
  Theorem 3; its closed form `⌊n / 4 (11k)^(ν_d - 1)⌋` is not stated. The proof applies the
  variant of Lemma 6.1 (`main_lemma_weighted_rel`) to the gates of level one, with the fan-outs as
  weights, and absorbs them (`LeveledCircuit.collapseLayered`). With at most `|F| k` input wires,
  at most `n K` gate-to-gate wires and `n ≤ X |F|`, one step leads to the pair
  `(6 K k X, 2 (4k² + 2) X)` (`layerStep`).
* **A variant of Corollary 4** (`parity_wire_bound_of_isLayered`). A layered circuit of depth
  `d ≥ 1` with at most `n K` wires (`K` an integer) computing parity has `n ≤ c_d · K^(ν_d - 1)`,
  with `ν₁ = 1`, `ν₂ = 3` and `ν (i + 2) = 2 ν (i + 1) + ν i` (`depthExponent`). The exponent
  `ν_d - 1` is the original's. The original states at least `(n / 11)^(1 + 1/(ν_d - 1))` edges for
  `d ≥ 2`; here the explicit constant `c_d` (`layerConst`) is not compared with the original's,
  and since `K` is an integer the bound gives only `E > n (n / c_d)^(1 / (ν_d - 1)) - n` for `E`
  wires. This is not Corollary 4 as stated.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.depthExponent`: the exponents `ν_d`.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.layerConst`: the constants `c_d`.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.exists_constOn_output_of_isLayered`:
  the recursion of Theorem 3.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound_of_isLayered`: a variant of
  Corollary 4, not the cited result.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 6, Theorem 3 and Corollary 4][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ### Theorem 3 -/

/-- One step `(k, X) ↦ (6 K k X, 2 (4k² + 2) X)` of the recursion of Theorem 3: input wires at
most `|F| k` and `n ≤ X |F|` before, the same with the new pair after collapsing one level. -/
@[expose] def layerStep (K : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (6 * K * p.1 * p.2, 2 * (4 * p.1 * p.1 + 2) * p.2)

/-- `i` steps of the recursion of Theorem 3. -/
@[expose] def layerIter (K : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | i + 1, p => layerIter K i (layerStep K p)

@[simp] theorem layerIter_zero (K : ℕ) (p : ℕ × ℕ) : layerIter K 0 p = p := rfl

@[simp] theorem layerIter_succ (K i : ℕ) (p : ℕ × ℕ) :
    layerIter K (i + 1) p = layerIter K i (layerStep K p) := rfl

/-- The second component only grows along the recursion. -/
private theorem le_layerIter_snd (K : ℕ) : ∀ i (p : ℕ × ℕ), p.2 ≤ (layerIter K i p).2
  | 0, _ => le_refl _
  | i + 1, p => by
    refine le_trans ?_ (le_layerIter_snd K i (layerStep K p))
    change p.2 ≤ 2 * (4 * p.1 * p.1 + 2) * p.2
    exact Nat.le_mul_of_pos_left _ (by positivity)

namespace LeveledCircuit

/-- A step of Theorem 3 of [Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997], not its
closed form: the recursion relative to a subcube. A layered circuit of depth `i + 1` with at
most `|F| k` input wires, at most `n K` gate-to-gate wires and `n ≤ X |F|` becomes constant on a
refinement `(ρ', F')` with `n ≤ X' (2 |F'| + 1)`, where `X'` is the second component of
`layerIter K i (k, X)`. -/
theorem exists_constOn_output_of_isLayered (K : ℕ) (hK : 1 ≤ K) :
    ∀ i (C : LeveledCircuit n R) (out : Fin C.N), C.IsLayered →
    C.level out ≤ i + 1 → ∀ (ρ : BitString n) (F : Finset (Fin n)) (k X : ℕ), 1 ≤ k → 1 ≤ X →
    C.inputWires F ≤ F.card * k → C.gateWires ≤ n * K → n ≤ X * F.card →
    ∃ ρ' F', Refines ρ F ρ' F' ∧ n ≤ (layerIter K i (k, X)).2 * (2 * F'.card + 1) ∧
      ConstOn (fun α => C.eval α out) ρ' F' := by
  intro i
  induction i with
  | zero =>
    intro C out _ hd ρ F k X _ _ _ _ hn
    obtain ⟨ρ', F', hv, hc, hk⟩ :=
      exists_constOn_of_level_one C out (le_antisymm hd (C.one_le_level out)) ρ F
    exact ⟨ρ', F', hv, hn.trans (Nat.mul_le_mul_left _ hc), hk⟩
  | succ i ih =>
    intro C out hC hd ρ F k X hk1 hX1 hein hgat hn
    by_cases ho : C.level out = 1
    · obtain ⟨ρ', F', hv, hc, hk⟩ := exists_constOn_of_level_one C out ho ρ F
      exact ⟨ρ', F', hv, hn.trans (Nat.mul_le_mul (le_layerIter_snd K _ (k, X)) hc), hk⟩
    classical
    let g : Fin C.N → ℕ := fun i => if C.level i = 1 then C.fanout i else 0
    have hsum : ∑ i, (univ.filter (fun x => C.w i x ≠ 0) ∩ F).card ≤ F.card * k := by
      simp only [filter_inter, univ_inter]
      exact hein
    obtain ⟨ρ1, F1, hv1, hc1, hfree, hXg⟩ := main_lemma_weighted_rel ρ F C.levelOneGate
      (fun i => orientation (C.w i)) C.monotone_levelOneGate
      (fun i => univ.filter (fun x => C.w i x ≠ 0)) (fun i _ _ => C.levelOneGate_congr i) k hk1
      hsum g
    obtain ⟨T, hT⟩ := exists_isFreeVarChoice hfree
    have hdK : (collapseLayered C ρ1 T).level out ≤ i + 1 := by
      change (if C.level out = 1 then 1 else C.level out - 1) ≤ i + 1
      rw [ite_eq_right ho]
      omega
    have hnK : n ≤ (2 * (4 * k * k + 2) * X) * F1.card :=
      hn.trans ((Nat.mul_le_mul_left X hc1).trans_eq (by ring))
    have hE : (collapseLayered C ρ1 T).inputWires F1 ≤ F1.card * (6 * K * k * X) := by
      rcases Nat.eq_zero_or_pos F.card with h0 | hpos
      · have hF1 : F1 = ∅ := card_eq_zero.1 (Nat.le_zero.1 (h0 ▸ card_le_card hv1.subset))
        simp [hF1, inputWires]
      have h2 : ∑ i ∈ univ.filter (fun i => (freeVar C T i).isSome), g i
          ≤ ∑ i ∈ univ.filter (fun i => ¬ ConstOn (C.levelOneGate i) ρ1 F1), g i := by
        refine sum_le_sum_of_subset fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        intro hkon
        simp [freeVar, hT.eq_empty_of_constOn i hkon] at hi
      have hg : ∑ i, g i ≤ n * K := by
        refine le_trans (sum_le_sum fun i _ => ?_) ((sum_fanout C).le.trans hgat)
        change (if C.level i = 1 then C.fanout i else 0) ≤ C.fanout i
        split_ifs <;> simp
      refine (inputWires_collapseLayered_le hC F1).trans (h2.trans ?_)
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hk1 hpos)
      calc k * F.card * _ ≤ (4 * k * k + 2) * (∑ i, g i) * F1.card := hXg
        _ ≤ (6 * k * k) * (X * F.card * K) * F1.card := by
            gcongr
            · nlinarith
            · exact hg.trans (Nat.mul_le_mul_right _ hn)
        _ = k * F.card * (F1.card * (6 * K * k * X)) := by ring
    obtain ⟨ρ2, F2, hv2, hc2, hk2⟩ := ih (collapseLayered C ρ1 T) out
      (IsLayered.collapseLayered (ρ1 := ρ1) (T := T) hC) hdK ρ1 F1 (6 * K * k * X)
      (2 * (4 * k * k + 2) * X) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hK) hk1) hX1)
      (Nat.mul_pos (by positivity) hX1) hE (gateWires_collapseLayered_le.trans hgat) hnK
    exact ⟨ρ2, F2, hv1.trans hv2, hc2,
      hk2.congr_agreesOff hv2 fun α hα => eval_collapseLayered hT.determines hα out ho⟩

/-- The bound of `parity_wire_bound_of_isLayered`, recursion form. -/
private theorem le_layerIter_of_parity (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d) (hC : C.IsLayered) (K : ℕ) (hK : 1 ≤ K)
    (hw : C.wires univ ≤ n * K) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ (layerIter K (d - 1) (K, 1)).2 := by
  rw [wires_eq_add] at hw
  have hout := hd out
  have hcard : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
  have hw' : C.inputWires univ + C.gateWires ≤ (univ : Finset (Fin n)).card * K := by
    rwa [hcard]
  obtain ⟨ρ', F', -, hc, hkk⟩ := exists_constOn_output_of_isLayered K hK (d - 1) C out hC
    (by omega) (fun _ => false) univ K 1 hK le_rfl (by omega) (by omega) (by omega)
  rcases F'.eq_empty_or_nonempty with he | hne
  · rw [he] at hc
    simpa using hc
  · exfalso
    apply not_constOn_parity ρ' hne
    intro α α' h1 h2
    rw [← hpar, ← hpar]
    exact hkk α α' h1 h2

end LeveledCircuit

/-! ### Estimating the recursion -/

/-- The pairs `(k, X)` met by the recursion of Theorem 3 from `(K, 1)`. -/
private def layerSeq (K : ℕ) : ℕ → ℕ × ℕ
  | 0 => (K, 1)
  | i + 1 => layerStep K (layerSeq K i)

/-- Iterating from a member of `layerSeq` moves along `layerSeq`. -/
private theorem layerIter_layerSeq (K : ℕ) :
    ∀ i j, layerIter K i (layerSeq K j) = layerSeq K (i + j)
  | 0, j => by simp [layerIter]
  | i + 1, j => by
    change layerIter K i (layerSeq K (j + 1)) = layerSeq K (i + 1 + j)
    rw [layerIter_layerSeq K i (j + 1)]
    congr 1
    omega

/-- The exponents `(a, b)` with `k ≤ c K^a` and `X ≤ c' K^b` along `layerSeq`. -/
private def layerExp : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i + 1 => ((layerExp i).1 + (layerExp i).2 + 1, 2 * (layerExp i).1 + (layerExp i).2)

/-- The constants `(c, c')` with `k ≤ c K^a` and `X ≤ c' K^b` along `layerSeq`. -/
@[expose] def layerConst : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | i + 1 =>
    (6 * (layerConst i).1 * (layerConst i).2,
      12 * (layerConst i).1 * (layerConst i).1 * (layerConst i).2)

/-- The constants of `layerConst` are positive. -/
theorem one_le_layerConst : ∀ i, 1 ≤ (layerConst i).1 ∧ 1 ≤ (layerConst i).2
  | 0 => by simp [layerConst]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := one_le_layerConst i
    exact ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h1) h2⟩

/-- The exponents `ν₀ = ν₁ = 1` and `ν (i + 2) = 2 ν (i + 1) + ν i`, so `ν` runs through
`1, 1, 3, 7, 17, 41, …` and grows like `(1 + √2)^d`. -/
@[expose] def depthExponent : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i + 2 => 2 * depthExponent (i + 1) + depthExponent i

/-- The exponents of `layerExp` in terms of `depthExponent`. -/
private theorem layerExp_spec : ∀ i, (layerExp i).2 + 1 = depthExponent (i + 1) ∧
    2 * (layerExp i).1 = depthExponent (i + 1) + depthExponent i
  | 0 => by simp [layerExp, depthExponent]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := layerExp_spec i
    change 2 * (layerExp i).1 + (layerExp i).2 + 1 = 2 * depthExponent (i + 1) + depthExponent i ∧
      2 * ((layerExp i).1 + (layerExp i).2 + 1) =
        (2 * depthExponent (i + 1) + depthExponent i) + depthExponent (i + 1)
    constructor <;> omega

/-- The bounds on the pairs of `layerSeq`. -/
private structure LayerSeqBound (K i : ℕ) : Prop where
  one_le_fst : 1 ≤ (layerSeq K i).1
  one_le_snd : 1 ≤ (layerSeq K i).2
  fst_le : (layerSeq K i).1 ≤ (layerConst i).1 * K ^ (layerExp i).1
  snd_le : (layerSeq K i).2 ≤ (layerConst i).2 * K ^ (layerExp i).2

private theorem layerSeqBound (K : ℕ) (hK : 1 ≤ K) : ∀ i, LayerSeqBound K i
  | 0 => ⟨hK, le_rfl, by simp [layerSeq, layerConst, layerExp],
      by simp [layerSeq, layerConst, layerExp]⟩
  | i + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := layerSeqBound K hK i
    set k := (layerSeq K i).1
    set X := (layerSeq K i).2
    set c := (layerConst i).1
    set c' := (layerConst i).2
    set a := (layerExp i).1
    set b := (layerExp i).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 ≤ 6 * K * k * X
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hK) h1) h2
    · change 1 ≤ 2 * (4 * k * k + 2) * X
      exact Nat.mul_pos (by positivity) h2
    · change 6 * K * k * X ≤ (6 * c * c') * K ^ (a + b + 1)
      calc 6 * K * k * X ≤ 6 * K * (c * K ^ a) * (c' * K ^ b) := by gcongr
        _ = (6 * c * c') * K ^ (a + b + 1) := by ring
    · change 2 * (4 * k * k + 2) * X ≤ (12 * c * c * c') * K ^ (2 * a + b)
      have hc : 2 * (4 * k * k + 2) ≤ 12 * k * k := by nlinarith
      calc 2 * (4 * k * k + 2) * X ≤ 12 * k * k * X := Nat.mul_le_mul_right _ hc
        _ ≤ 12 * (c * K ^ a) * (c * K ^ a) * (c' * K ^ b) := by gcongr
        _ = _ := by ring

/-- A variant of Corollary 4 of [Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997], not the
cited result: a layered threshold circuit with all levels at most `d` and at most `n K` wires
(`K ≥ 1` an integer) computing parity has `n ≤ c_d · K^(ν_d - 1)` with
`c_d = (layerConst (d - 1)).2`. The exponent is the original's. The original states at least
`(n / 11)^(1 + 1/(ν_d - 1))` edges for `d ≥ 2`; the constant `c_d` is not compared with the
original's in Lean, and since `K` is an integer the bound gives only
`E > n (n / c_d)^(1 / (ν_d - 1)) - n` for `E` wires. The faithful Corollary 4 remains open,
tracked in [#16265](https://github.com/cslib-community/cslib-frontier/issues/16265). -/
theorem parity_wire_bound_of_isLayered (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d) (hC : C.IsLayered) (K : ℕ) (hK : 1 ≤ K)
    (hw : C.wires univ ≤ n * K) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ (layerConst (d - 1)).2 * K ^ (depthExponent d - 1) := by
  have hd1 : 1 ≤ d := (C.one_le_level out).trans (hd out)
  have h := LeveledCircuit.le_layerIter_of_parity C out d hd hC K hK hw hpar
  have he : layerIter K (d - 1) (K, 1) = layerSeq K (d - 1) := by
    simpa [layerSeq] using layerIter_layerSeq K (d - 1) 0
  rw [he] at h
  obtain ⟨hnu, -⟩ := layerExp_spec (d - 1)
  rw [show d - 1 + 1 = d by omega] at hnu
  rw [show depthExponent d - 1 = (layerExp (d - 1)).2 by omega]
  exact h.trans (layerSeqBound K hK (d - 1)).snd_le

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
