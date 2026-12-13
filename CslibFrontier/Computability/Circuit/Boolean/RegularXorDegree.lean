/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RegularSyndrome
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Tactic.Linarith

/-!
# Regular XOR separation modulo low-degree polynomials

Use half of each list for a hard random instance. Fill the remaining entries with zero and
the coordinate vectors. The augmented sumset contains the Hamming ball of radius `2m` around
zero. On that ball the separator must accept, so the truth table of any circuit that differs
from it by a polynomial of degree at most `2m` determines the polynomial. Möbius reconstruction
recovers it without describing its coefficients. The discrepancy estimate applies to this
fixed transformation of the circuit's truth table, regardless of its computational cost.

This original argument forces any separator to retain high circuit complexity after an
arbitrary additive correction of low degree over the two-element field. The correction may
depend on the lists, matrix, shift and circuit. It is added at the output.

## Main results

* `Cslib.Code.exists_hard_regularXor_translate_lowDegree` gives the quartic gate lower bound
  with a free output correction, at the same dimensions as the uncorrected bound.
-/

public section

namespace Cslib.Code

open Finset Circuits BitString

variable {b n m : ℕ}

private theorem sum_units (hn : n < b) (T : Finset (Fin n)) (ht : #T ≤ m) :
    ∃ s : Fin m → Fin b, (∑ i, fun j : Fin n => decide (j.val = (s i).val)) =
      fun j => decide (j ∈ T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin m) by simpa)
  let a := fun j : T => Fin.castLE hn.le j.val
  let s := Function.extend e a (fun _ => (⟨n, hn⟩ : Fin b))
  refine ⟨s, ?_⟩
  funext j
  simp only [Finset.sum_apply]
  have h := Fintype.sum_of_injective e e.injective
    (fun i : T => if j = i.val then (1 : Bool) else 0)
    (fun i => decide (j.val = (s i).val)) (by
      intro i hi
      simp only [s, Function.extend_apply' _ _ _ hi, j.isLt.ne]
      rfl) (by
      intro i
      rw [show s (e i) = a i from e.injective.extend_apply _ _ _]
      simp [a, Fin.ext_iff, Bool.one_eq_true, Bool.zero_eq_false])
  rw [← h, ← attach_eq_univ, sum_attach T (fun i => if j = i then (1 : Bool) else 0)]
  rw [sum_ite_eq T j (fun _ => (1 : Bool))]
  simp [Bool.one_eq_true, Bool.zero_eq_false]

private theorem extend_regularXorSums (hn : n < b)
    (g : Fin m → Fin b → Fin n → Bool) (H : Matrix (Fin n) (Fin m × Fin b) Bool) :
    ∃ (G : Fin m → Fin (b + b) → Fin n → Bool)
      (K : Matrix (Fin n) (Fin m × Fin (b + b)) Bool),
      regularXorSums g H ⊆ regularXorSums G K ∧
      ∀ T : Finset (Fin n), #T ≤ m + m → (fun j => decide (j ∈ T)) ∈ regularXorSums G K := by
  let unit := fun i : Fin b => fun j : Fin n => decide (j.val = i.val)
  let G := fun i => Fin.append (g i) unit
  let col := fun i => Fin.append (fun j => H.col (i, j)) unit
  let K := Matrix.of fun j (p : Fin m × Fin (b + b)) => col p.1 p.2 j
  have mem (s t : Fin m → Fin (b + b)) :
      (∑ i, col i (s i)) + (∑ i, G i (t i)) ∈ regularXorSums G K :=
    ⟨regularWord s, isRegular_regularWord s, t, by rw [syndrome_regularWord]; rfl⟩
  refine ⟨G, K, ?_, ?_⟩
  · rintro _ ⟨x, hx, t, rfl⟩
    obtain ⟨s, rfl⟩ := (isRegularWord_iff_exists_positions x).mp hx
    rw [syndrome_regularWord]
    simpa only [col, G, Fin.append_left] using
      mem (fun i => Fin.castAdd b (s i)) (fun i => Fin.castAdd b (t i))
  · intro T ht
    obtain ⟨s, hs⟩ := sum_units hn T ht
    rw [← hs, Fin.sum_univ_add]
    simpa only [col, G, unit, Fin.append_right] using
      mem (fun i => Fin.natAdd b (s (Fin.castAdd m i)))
        (fun i => Fin.natAdd b (s (Fin.natAdd m i)))

private theorem recover_correction (d n : ℕ) :
    ∃ F : ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool,
      ∀ f P, P ∈ lowDegree Bool (Fin n) d →
        (∀ T : Finset (Fin n), #T ≤ d →
          f (fun j => decide (j ∈ T)) + P (fun j => decide (j ∈ T)) = true) →
        F f = f + P := by
  classical
  let recover := fun f : (Fin n → Bool) → Bool =>
    ∑ S : Finset (Fin n), if #S ≤ d then
      subsetMobius (fun T => true - f (fun i => decide (i ∈ T))) S • monomial Bool S
    else 0
  refine ⟨fun f => f + recover f, ?_⟩
  intro f P hP ha
  apply congrArg (f + ·)
  conv_rhs => rw [eq_sum_subsetMobius_smul_monomial P]
  refine sum_congr rfl fun S _ => ?_
  split
  · rename_i hS
    congr 1
    unfold subsetMobius
    refine sum_congr rfl fun T hT => ?_
    have h := ha T ((card_le_card (mem_powerset.mp hT)).trans hS)
    dsimp only
    rw [← h, add_sub_cancel_left]
  · rename_i hS
    rw [subsetMobius_eq_zero_of_mem_lowDegree hP (lt_of_not_ge hS), zero_smul]

/-- At the original dimensions there is a disjoint translate such that every separator,
even after XOR with an arbitrary degree-`2m` polynomial, requires more than `4m^4` gates.
Only the residual circuit is charged. -/
theorem exists_hard_regularXor_translate_lowDegree (hm : 2 ^ 16 ≤ m) :
    let b := 4096 * m ^ 2
    let n := m * (16 * Nat.log 2 m)
    ∃ (g : Fin m → Fin b → Fin n → Bool) (H : Matrix (Fin n) (Fin m × Fin b) Bool)
      (z : Fin n → Bool),
      (regularXorSums g H).Nonempty ∧
      (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g H, u ≠ v + z) ∧
      ∀ (C : Circuit (fullSignature 2 Bool) n 1) (P : (Fin n → Bool) → Bool),
        P ∈ lowDegree Bool (Fin n) (m + m) →
        (∀ u ∈ regularXorSums g H, C.eval fullInterpretation u 0 + P u = true) →
        (∀ v ∈ regularXorSums g H, C.eval fullInterpretation (v + z) 0 + P (v + z) = false) →
        4 * m ^ 4 < C.size := by
  intro b n
  let r := 2048 * m ^ 2
  have hb : b = r + r := by unfold b r; ring
  obtain ⟨hn, ht⟩ := regularXor_dimensions hm
  have hr : n < r := by
    have hu := Nat.mul_le_mul_left m (Nat.log_le_self 2 m)
    unfold n r
    nlinarith
  obtain ⟨F, hF⟩ := recover_correction (m + m) n
  obtain ⟨bad, hdens, good⟩ :=
    exists_small_exceptional_set_regularXor_transform hm hn (b := r) le_rfl F
  have ht' : r ^ (4 * m) < 2 ^ n := (Nat.pow_le_pow_left (show r ≤ b by omega) _).trans_lt ht
  obtain ⟨g, H, _, hp, hne, _⟩ :=
    exists_disjoint_regularXorSums_outside (by omega) ht' bad hdens
  obtain ⟨G, K, hsub, hball⟩ := extend_regularXorSums hr g H
  change b ^ (4 * m) < 2 ^ n at ht
  rw [hb] at ht ⊢
  obtain ⟨z, hz⟩ := exists_disjoint_regularXorSums G G K K ht
  refine ⟨G, K, z, hne.mono hsub, hz, ?_⟩
  intro C P hP hyes hno
  by_contra! hsize
  let f := fun u => C.eval fullInterpretation u 0
  have he := hF f P hP (fun T hT => hyes _ (hball T hT))
  exact not_separates_regularXor_of_discrepancy (by omega) (by omega)
    (f := F f) (g := g) (H := H) (g' := g) (H' := H) (z := z)
    (good _ hp C hsize 0) (good _ hp C hsize z)
    (fun u hu => by rw [he]; exact hyes u (hsub hu))
    (fun v hv => by rw [he]; exact hno v (hsub hv))

end Cslib.Code
