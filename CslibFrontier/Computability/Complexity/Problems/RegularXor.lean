/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RegularSyndrome
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Problems.XorChoice
import CslibFrontier.Computability.Circuit.Boolean.PippengerFischer
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular XOR sumsets and nonuniform circuits

The hypothesis needed for the separation below is open. The quartic lower bound in
`Cslib.Code.exists_hard_regularXor_translate` supplies just one exponent. Here we show
that proving the same lower bound for arbitrarily large exponents would separate P and NP.

Represent the two groups of lists by a prefix of an XOR choice instance and leave the
target bits as input. If NP has polynomial-size circuits, the decision problem has such
circuits with a common polynomial for every instance. Hardwiring the prefix gives a
membership circuit for the first sumset, hence a separator against any disjoint set.
This argument needs no uniform procedure for constructing hard arrays. It is an original
application of the library's nonuniform closure and substitution results.

## Main results

* `Cslib.Complexity.XorChoice.mem_regularXorSums_iff` identifies the XOR choice instances.
* `Cslib.Complexity.XorChoice.exists_regularXorSums_membership_circuits`
  gives the conditional circuit upper bound.
* `Cslib.Complexity.not_NP_subset_PPoly_of_hard_regularXor_separators`
  permits any disjoint negative set.
* `Cslib.Complexity.not_NP_subset_PPoly_of_hard_regularXor_translate` and
  `Cslib.Complexity.P_ne_NP_of_hard_regularXor_translate` use the quartic theorem's dimensions.
-/

public section

namespace Cslib.Complexity

open Cslib.Code Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

namespace XorChoice

variable {b n m : ℕ}

/-- The first block of lists contains the matrix columns grouped by chunk.
The second block contains the given lists. -/
theorem mem_regularXorSums_iff (g : Fin m → Fin b → BitString n)
    (H : Matrix (Fin n) (Fin m × Fin b) Bool) (u : BitString n) :
    u ∈ regularXorSums g H ↔
      (⟨rows (Fin.append (fun i j => H.col (i, j)) g), List.ofFn u⟩ : XorChoiceInstance) ∈
        XorChoice := by
  rw [mem_rows_iff]
  constructor
  · rintro ⟨x, hx, s, rfl⟩
    obtain ⟨t, rfl⟩ := (isRegularWord_iff_exists_positions x).mp hx
    refine ⟨Fin.append t s, ?_⟩
    rw [Fin.sum_univ_add, syndrome_regularWord]
    simp only [Fin.append_left, Fin.append_right]
  · rintro ⟨w, rfl⟩
    let t := fun i : Fin m => w (Fin.castAdd m i)
    refine ⟨regularWord t, isRegular_regularWord t, fun i => w (Fin.natAdd m i), ?_⟩
    rw [syndrome_regularWord, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, t]

private theorem prefix_length_le (g : Fin (m + m) → Fin b → BitString n) :
    (Encoding.delimit (encXorLists (rows g))).length + n + 1 ≤ (m + b + n + 4) ^ 4 := by
  have hrows : (encXorLists (rows g)).length =
      2 * ((m + m) * (2 * (b * n) + b)) + (m + m) := by
    simp [encXorLists, rows, List.map_ofFn, List.sum_ofFn]
  rw [length_delimit, hrows]
  ring_nf
  omega

/-- If NP over bit strings has polynomial-size circuits, every regular XOR sumset
has a full binary membership circuit. One exponent works for all input lengths, all
list sizes, and every choice of list entries and matrix. -/
theorem exists_regularXorSums_membership_circuits (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c : ℕ, ∀ m b n : ℕ, ∀ (g : Fin m → Fin b → BitString n)
      (H : Matrix (Fin n) (Fin m × Fin b) Bool),
      ∃ C : Circuit (fullSignature 2 Bool) n 1, C.size ≤ (m + b + n + 4) ^ c ∧
        ∀ x, C.eval fullInterpretation x 0 = true ↔ x ∈ regularXorSums g H := by
  classical
  have hu : XorChoice ∈ PPolyOn encXorChoice :=
    SigmaP_subset_PPolyOn_of_NP_subset_PPoly hNP 1 (by rw [SigmaP_one]; exact mem_NP)
  obtain ⟨L, hL, hmem⟩ := hu
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨5 * c + 1, ?_⟩
  intro m b n g H
  let table := rows (Fin.append (fun i j => H.col (i, j)) g)
  let pre := Encoding.delimit (encXorLists table)
  let f : BooleanFunction n := fun x => decide (x ∈ regularXorSums g H)
  have he (x : BitString n) : f x = true ↔ pre ++ (List.ofFn x).take n ∈ L := by
    rw [List.take_of_length_le (by simp)]
    simp only [f, decide_eq_true_eq, mem_regularXorSums_iff, hmem, encXorChoice_apply,
      encXorChoiceFields, encProd_apply, encBits_apply]
    rfl
  obtain ⟨C, hC, hsize⟩ := exists_computes_size_eq_complexity
    (I := fullInterpretation (k := 2)) (f := single f)
  refine ⟨C, ?_, fun x => ?_⟩
  case refine_2 =>
    rw [hC, single_apply]
    simp only [f, decide_eq_true_eq]
  rw [hsize]
  refine (PippengerFischer.complexity_fullInterpretation_le_deMorgan _).trans ?_
  refine (complexity_le_of_append_take L pre (le_refl n) he).trans ?_
  let q := m + b + n + 4
  have hq : 4 ≤ q := by unfold q; omega
  have hp : pre.length + n + 1 ≤ q ^ 4 := prefix_length_le _
  have hcoeff : c ≤ q ^ c :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hpoly : c * (pre.length + n + 1) ^ c ≤ q ^ (5 * c) := by
    rw [show 5 * c = c + 4 * c by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left hp _)
  refine (Nat.add_le_add_right ((hc _).trans hpoly) 2).trans ?_
  change q ^ (5 * c) + 2 ≤ q ^ (5 * c + 1)
  rw [pow_succ]
  nlinarith [Nat.one_le_pow (5 * c) q (by omega)]

end XorChoice

/-- Superpolynomial hardness of separating a regular XOR sumset from any disjoint
negative set would place NP outside P/poly. The negative set needs no representation. -/
theorem not_NP_subset_PPoly_of_hard_regularXor_separators
    (hard : ∀ c : ℕ, ∃ (m b n : ℕ) (g : Fin m → Fin b → BitString n)
        (H : Matrix (Fin n) (Fin m × Fin b) Bool) (T : Set (BitString n)),
      Disjoint (regularXorSums g H) T ∧
      ∀ C : Circuit (fullSignature 2 Bool) n 1,
        (∀ u ∈ regularXorSums g H, C.eval fullInterpretation u 0 = true) →
        (∀ v ∈ T, C.eval fullInterpretation v 0 = false) →
        (m + b + n + 4) ^ c < C.size) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := by
  intro hNP
  obtain ⟨c, hc⟩ := XorChoice.exists_regularXorSums_membership_circuits hNP
  obtain ⟨m, b, n, g, H, T, hdisj, hlower⟩ := hard c
  obtain ⟨C, hsize, hC⟩ := hc m b n g H
  exact hsize.not_gt (hlower C (fun u hu => (hC u).2 hu) fun v hv =>
    Bool.eq_false_iff.mpr fun h => Set.disjoint_left.mp hdisj ((hC v).1 h) hv)

/-- A disjoint translate at the dimensions of the quartic theorem that requires
more than `m^d` gates to separate over the full binary basis. -/
@[expose] def RegularXorTranslateHard (d : ℕ) : Prop :=
  ∃ m : ℕ,
    let b := 4096 * m ^ 2
    let n := m * (16 * Nat.log 2 m)
    ∃ (g : Fin m → Fin b → BitString n) (H : Matrix (Fin n) (Fin m × Fin b) Bool)
      (z : BitString n),
      (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g H, u ≠ v + z) ∧
      ∀ C : Circuit (fullSignature 2 Bool) n 1,
        (∀ u ∈ regularXorSums g H, C.eval fullInterpretation u 0 = true) →
        (∀ v ∈ regularXorSums g H, C.eval fullInterpretation (v + z) 0 = false) →
        m ^ d < C.size

private example : RegularXorTranslateHard 4 := by
  obtain ⟨g, H, z, -, hd, hl⟩ := exists_hard_regularXor_translate (m := 2 ^ 16) le_rfl
  exact ⟨_, g, H, z, hd, fun C hyes hno =>
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans_lt (hl C hyes hno)⟩

/-- Extending the quartic translate bound to arbitrarily large exponents at the
same dimensions would rule out polynomial-size circuits for NP. -/
theorem not_NP_subset_PPoly_of_hard_regularXor_translate
    (hard : ∀ d, RegularXorTranslateHard d) : ¬ (NP encBits ⊆ PPolyOn encBits) := by
  apply not_NP_subset_PPoly_of_hard_regularXor_separators
  intro c
  obtain ⟨m, g, H, z, hdisj, hlower⟩ := hard (15 * c)
  refine ⟨m, 4096 * m ^ 2, m * (16 * Nat.log 2 m), g, H, (· + z) '' regularXorSums g H,
    Set.disjoint_left.mpr ?_, ?_⟩
  · rintro u hu ⟨v, hv, rfl⟩
    exact hdisj _ hu v hv rfl
  intro C hyes hno
  refine lt_of_le_of_lt ?_ (hlower C hyes fun v hv => hno _ ⟨v, hv, rfl⟩)
  have hm : 2 ≤ m := by
    by_contra! h
    let s : Fin m → Fin (4096 * m ^ 2) := fun i =>
      ⟨0, by
        have : 0 < m := Nat.zero_lt_of_lt i.isLt
        positivity⟩
    have hu : (syndrome H (regularWord s) + ∑ i, g i (s i)) ∈ regularXorSums g H :=
      ⟨_, isRegular_regularWord s, s, rfl⟩
    apply hdisj _ hu _ hu
    funext j
    have hj := j.isLt
    simp [Nat.log_eq_zero_iff.mpr (Or.inl h)] at hj
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hlog := Nat.mul_le_mul_left m (Nat.log_le_self 2 m)
  have hc := Nat.mul_le_mul_right (m ^ 2) (Nat.pow_le_pow_left hm 13)
  rw [show 15 = 13 + 2 from rfl, pow_add]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]

/-- The nonuniform separation for hard translates also separates P from NP. -/
theorem P_ne_NP_of_hard_regularXor_translate
    (hard : ∀ d, RegularXorTranslateHard d) : P encBits ≠ NP encBits :=
  fun heq => not_NP_subset_PPoly_of_hard_regularXor_translate hard (heq ▸ P_subset_PPolyOn)

end Cslib.Complexity
