/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Foundations.Data.Code.RegularSyndrome
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.FullCounting
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Probability.SmallBias.SyndromeDiscrepancy
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full binary circuit lower bounds for XOR sums of regular syndromes

For a fixed list array `g` and binary matrix `H`, take one entry per list and add the
syndrome of one regular word. The regular word chooses one column from every matrix
block. The support therefore consists of sums of one choice from each of `2m` lists.
Each list has `b` entries of `n` bits. In the probability statement, all entries of
the array and matrix are independently uniform.

For `m ≥ 2^16`, `n^2 ≤ m^3` and `2048 m^2 ≤ b`, all but a `2⁻ⁿ` fraction of
samples fool every full binary circuit with at most `4m^4` gates, simultaneously on all
XOR translates. Count one test per circuit function and shift. The discrepancy bound
for regular syndromes controls this entire family because we can extract independent
tuples of length `256 m^3` and use list bias `2^(-⌊log₂ m / 4⌋)`.

Small circuits cannot separate two such good samples. For an unconditional existence
result we use two disjoint translates of a single sumset. The proof is probabilistic
and does not construct an explicit hard sequence. This is an original application of
the counting and discrepancy estimates. It makes no claim for a compact seed distribution.

## Main definitions

* `Cslib.Code.regularXorSums`: support of list sums with a regular syndrome.

## Main results

* `Cslib.Code.exists_disjoint_regularXorSums` gives a disjoint translate by counting pairs.
* `Cslib.Code.exists_small_exceptional_set_regularXor_tests` allows list-dependent test families.
* `Cslib.Code.exists_small_exceptional_set_regularXor_transform` permits a fixed map on
  the truth tables of the small circuits before measuring discrepancy.
* `Cslib.Code.exists_small_exceptional_set_regularXor` bounds discrepancy for every shift.
* `Cslib.Code.exists_small_exceptional_set_regularXor_separators` gives the gate bound
  simultaneously for pairs of samples outside the exceptional set.
* `Cslib.Code.exists_hard_regularXor_translate` gives a disjoint hard pair on
  `16 m ⌊log₂ m⌋` input bits for every `m ≥ 2^16`.
-/

public section

namespace Cslib.Code

open Finset Circuits
open scoped BigOperators

variable {m b n r : ℕ}

private theorem list_tail (hm : 1 ≤ m) (hn : n ^ 2 ≤ m ^ 3)
    (hb : 2048 * m ^ 2 ≤ b) (hr : 2 ^ (4 * r) ≤ m) :
    (m : ℝ) * 2 ^ n * (2 * Real.exp (-(((2 : ℝ) ^ r)⁻¹ ^ 2 * b / 2))) ≤
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hn' : n * 2 ^ (r * 2) ≤ m ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, show r * 2 * 2 = 4 * r by ring]
    exact (Nat.mul_le_mul hn hr).trans_eq (by ring)
  have hr' : 2 ^ (r * 2) ≤ m := by nat_log
  have he : ((m + 2 * n + 2 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ ^ 2 * b / 2 := by
    rw [inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      le_div_iff₀ (by positivity)]
    exact_mod_cast (show (m + 2 * n + 2) * 2 * 2 ^ (r * 2) ≤ b by
      nlinarith [Nat.mul_le_mul_left m hr'])
  have hexp := Real.exp_le_half_pow _ (neg_le_neg he)
  have hm' : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  real_log [hexp, hm']

private theorem test_budget (hm : 2 ^ 16 ≤ m) (hn : n ^ 2 ≤ m ^ 3) :
    (4 * m ^ 4 + 1) * (2 * Nat.clog 2 (n + 4 * m ^ 4 + 1) + 5) ≤
      40 * Nat.log 2 m * m ^ 4 := by
  let l := Nat.log 2 m
  have hl : 16 ≤ l := Nat.le_log_of_pow_le (by decide) hm
  have hnm : n ≤ m ^ 4 := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
    (hn.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hp : 16 ≤ m ^ 4 := (show 16 ≤ m by omega).trans (Nat.le_self_pow (by decide) _)
  have hc : Nat.clog 2 (n + 4 * m ^ 4 + 1) ≤ (l + 1) * 4 + 3 := by
    have hsum : n + 4 * m ^ 4 + 1 ≤ 8 * m ^ 4 := by omega
    have hu : m ≤ 2 ^ (l + 1) := by nat_log
    nat_log
  have h := Nat.mul_le_mul (show 16 * (4 * m ^ 4 + 1) ≤ 65 * m ^ 4 by omega)
    (show 2 * Nat.clog 2 (n + 4 * m ^ 4 + 1) + 5 ≤ 8 * l + 19 by omega)
  change _ ≤ 40 * l * m ^ 4
  have hcost : 65 * (8 * l + 19) ≤ 640 * l := by omega
  nlinarith only [h, Nat.mul_le_mul_right (m ^ 4) hcost]

private theorem matrix_tail (hm : 2 ≤ m) (hr : 4 ≤ r) {M : ℕ}
    (hM : M + (n + 1) ≤ r * m * (256 * m ^ 3)) :
    (2 : ℝ) ^ M * (4 * (((2 : ℝ) ^ r)⁻¹ ^ m) ^ 2 / ((2 : ℝ) ^ m)⁻¹ ^ 3) ^ (256 * m ^ 3) ≤
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hex : 2 + m * 3 ≤ r * m := by nlinarith
  have ht : 4 * (((2 : ℝ) ^ r)⁻¹ ^ m) ^ 2 / ((2 : ℝ) ^ m)⁻¹ ^ 3 ≤
      ((2 : ℝ) ^ (r * m))⁻¹ := by
    real_log [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hex]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _)
    (by positivity)).trans ?_
  real_log [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hM]

/-- All XOR sums of one choice per list and the syndrome of one regular word. -/
@[expose] def regularXorSums (g : Fin m → Fin b → Fin n → Bool)
    (H : Matrix (Fin n) (Fin m × Fin b) Bool) : Set (Fin n → Bool) :=
  {u | ∃ x, IsRegularWord x ∧ ∃ s : Fin m → Fin b, syndrome H x + ∑ i, g i (s i) = u}

/-- Two sets of sums admit a disjoint translate whenever there are fewer pairs of
index tuples than possible translations. Repeated entries are allowed. -/
theorem exists_disjoint_regularXorSums
    (g g' : Fin m → Fin b → Fin n → Bool)
    (H H' : Matrix (Fin n) (Fin m × Fin b) Bool) (hs : b ^ (4 * m) < 2 ^ n) :
    ∃ z, ∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g' H', u ≠ v + z := by
  let value := fun (G : Fin m → Fin b → Fin n → Bool)
      (M : Matrix (Fin n) (Fin m × Fin b) Bool) (s t : Fin m → Fin b) =>
    syndrome M (regularWord s) + ∑ i, G i (t i)
  let pair : ((Fin m → Fin b) × (Fin m → Fin b)) ×
      ((Fin m → Fin b) × (Fin m → Fin b)) → Fin n → Bool :=
    fun ((s, t), (s', t')) => value g H s t - value g' H' s' t'
  have hn : ¬ Function.Surjective pair := by
    intro h
    have hc := Fintype.card_le_of_surjective pair h
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod,
      ← pow_add] at hc
    exact hs.not_ge (by convert hc using 2; ring)
  obtain ⟨z, hz⟩ := not_forall.mp hn
  refine ⟨z, ?_⟩
  rintro _ ⟨x, hx, t, rfl⟩ _ ⟨y, hy, t', rfl⟩ he
  obtain ⟨s, rfl⟩ := (isRegularWord_iff_exists_positions x).mp hx
  obtain ⟨s', rfl⟩ := (isRegularWord_iff_exists_positions y).mp hy
  exact hz ⟨((s, t), (s', t')), sub_eq_iff_eq_add'.mpr he⟩

private theorem regular_parameters (hm : 2 ≤ m) (hb : 2048 * m ^ 2 ≤ b) :
    (∀ i < 256 * m ^ 3, (i + m) ^ m < ((512 * m ^ 2) ^ m + 1) * m ^ m) ∧
    4 * (((512 * m ^ 2) ^ m : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ * (↑(b ^ m) : ℝ) := by
  constructor
  · intro i hi
    have him : i + m ≤ 512 * m ^ 2 * m := by
      nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) m]
    refine (Nat.pow_le_pow_left him m).trans_lt ?_
    rw [mul_pow (512 * m ^ 2)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_assoc]
    have h : 4 * ((512 * m ^ 2) ^ m * 2 ^ m) ≤ b ^ m := by
      calc
        _ ≤ 2 ^ m * ((512 * m ^ 2) ^ m * 2 ^ m) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
        _ ≤ _ := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) m
    exact_mod_cast h

private theorem card_regular_words (m b : ℕ) :
    #{x : Fin m × Fin b → Bool | IsRegularWord x} = b ^ m := by
  have heq : univ.filter (fun x : Fin m × Fin b → Bool => IsRegularWord x) =
      univ.image (regularWord (chunks := m) (chunkSize := b)) := by
    ext x
    simp [isRegularWord_iff_exists_positions, eq_comm]
  rw [heq, card_image_of_injective _ regularWord_injective]
  simp

/-- A family chosen after seeing all lists but before seeing the independent matrix
can use up to `40 ⌊log₂ m⌋ m⁴` bits to index tests. The same exceptional set works for all
tests in the family and all translations, including choices made after seeing the matrix. -/
theorem exists_small_exceptional_set_regularXor_tests
    (hm : 2 ^ 16 ≤ m) (hn : n ^ 2 ≤ m ^ 3) (hb : 2048 * m ^ 2 ≤ b)
    (fs : (Fin m → Fin b → Fin n → Bool) → Finset ((Fin n → Bool) → Bool))
    (hfs : ∀ g, #(fs g) ≤ 2 ^ (40 * Nat.log 2 m * m ^ 4)) :
    let A := univ.filter (fun x : Fin m × Fin b → Bool => IsRegularWord x)
    ∃ bad : Finset ((Fin m → Fin b → Fin n → Bool) × Matrix (Fin n) (Fin m × Fin b) Bool),
      (bad.dens : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      ∀ p ∉ bad, ∀ f ∈ fs p.1,
        ∀ z : Fin n → Bool,
          |(𝔼 x : A, (dens {s : Fin m → Fin b |
            f (syndrome p.2 x.val + (∑ i, p.1 i (s i)) + z) = true} : ℝ)) -
            (dens {x | f x = true} : ℝ)| < ((2 : ℝ) ^ m)⁻¹ := by
  classical
  intro A
  have hm' : 2 ≤ m := by omega
  have hb' : 0 < b := by nlinarith
  have : NeZero b := ⟨hb'.ne'⟩
  -- The dyadic bias bound is between m^(-1/4) and twice that quantity.
  let r := Nat.log 2 m / 4
  have hr : 4 ≤ r := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by nat_log)
  have hlo : 2 ^ (4 * r) ≤ m := by nat_log
  let tests := fun g => ((univ : Finset (Fin n → Bool)) ×ˢ fs g).image
    fun (z, f) => univ.filter fun u => f (u + z) = true
  let M := n + 40 * Nat.log 2 m * m ^ 4
  have hc (g) : #(tests g) ≤ 2 ^ M := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      show M = n + 40 * Nat.log 2 m * m ^ 4 from rfl, pow_add]
    exact Nat.mul_le_mul_left _ (hfs g)
  have hM : M + (n + 1) ≤ r * m * (256 * m ^ 3) := by
    have hnm := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
      (hn.trans (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 3 ≤ 4)))
    have h1 : 0 < m ^ 4 := by positivity
    have hlog : 40 * Nat.log 2 m + 3 ≤ 256 * r := by
      unfold r at *
      omega
    unfold M
    nlinarith only [Nat.mul_le_mul_right (m ^ 4) hlog, hnm, h1]
  have hA : #A = b ^ m := card_regular_words m b
  obtain ⟨hcap, hsize⟩ := regular_parameters hm' hb
  rw [← hA] at hsize
  have hbound := dens_exists_xor_syndrome_discrepancy_le A
    (card_pos.mp (by rw [hA]; positivity))
    (fun _ hx => (mem_filter.mp hx).2) hcap (by positivity) hsize
    (τ := ((2 : ℝ) ^ r)⁻¹) tests hc
  refine ⟨_, hbound.trans ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat]
    refine (add_le_add (list_tail (by omega) hn hb hlo)
      (matrix_tail hm' hr hM)).trans ?_
    rw [pow_succ]
    field_simp
    linarith
  · intro p hp f hf z
    have hshift := Fintype.dens_filter_comp_equiv (Equiv.addRight z) (fun u => f u = true)
    by_contra! h
    apply hp
    refine mem_filter.mpr ⟨mem_univ _, univ.filter (fun u => f (u + z) = true),
      mem_image.mpr ⟨(z, f), mem_product.mpr ⟨mem_univ z, hf⟩, rfl⟩, ?_⟩
    rw [← hshift] at h
    simp only [mem_filter, mem_univ, true_and]
    exact h

/-- A fixed transformation of an entire truth table can be applied to every small
circuit before measuring discrepancy. The transformation need not be efficient. -/
theorem exists_small_exceptional_set_regularXor_transform
    (hm : 2 ^ 16 ≤ m) (hn : n ^ 2 ≤ m ^ 3) (hb : 2048 * m ^ 2 ≤ b)
    (F : ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool) :
    let A := univ.filter (fun x : Fin m × Fin b → Bool => IsRegularWord x)
    ∃ bad : Finset ((Fin m → Fin b → Fin n → Bool) × Matrix (Fin n) (Fin m × Fin b) Bool),
      (bad.dens : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      ∀ p ∉ bad, ∀ C : Circuit (fullSignature 2 Bool) n 1, C.size ≤ 4 * m ^ 4 →
        ∀ z : Fin n → Bool,
          |(𝔼 x : A, (dens {s : Fin m → Fin b |
            F (fun v => C.eval fullInterpretation v 0)
              (syndrome p.2 x.val + (∑ i, p.1 i (s i)) + z) = true} : ℝ)) -
            (dens {x | F (fun v => C.eval fullInterpretation v 0) x = true} : ℝ)| <
            ((2 : ℝ) ^ m)⁻¹ := by
  classical
  let fs := computableFunctions (fullInterpretation (k := 2) (Carrier := Bool)) n (4 * m ^ 4)
  have hc : #fs.toFinset ≤ 2 ^ (40 * Nat.log 2 m * m ^ 4) := by
    rw [← Set.ncard_eq_toFinset_card']
    exact (ncard_computableFunctions_full_two_le n _).trans
      (Nat.pow_le_pow_right (by decide) (test_budget hm hn))
  obtain ⟨bad, hdens, good⟩ :=
    exists_small_exceptional_set_regularXor_tests hm hn hb (fun _ => fs.toFinset.image F)
      (fun _ => card_image_le.trans hc)
  refine ⟨bad, hdens, ?_⟩
  intro p hp C hC
  refine good p hp _ (mem_image_of_mem F (Set.mem_toFinset.mpr ?_))
  refine mem_computableFunctions.mpr ⟨C, ?_, hC⟩
  intro u
  funext i
  rw [Subsingleton.elim i 0, single_apply]

/-- With the indicated parameters, except on a fraction at most `2⁻ⁿ` of the list and matrix
pairs, every circuit over the full binary basis of size at most `4m^4` has discrepancy below
`2⁻ᵐ` on every translate of the sum distribution. The circuit and shift can depend on the pair.
The average is over choices, so collisions retain their multiplicities. -/
theorem exists_small_exceptional_set_regularXor
    (hm : 2 ^ 16 ≤ m) (hn : n ^ 2 ≤ m ^ 3) (hb : 2048 * m ^ 2 ≤ b) :
    let A := univ.filter (fun x : Fin m × Fin b → Bool => IsRegularWord x)
    ∃ bad : Finset ((Fin m → Fin b → Fin n → Bool) × Matrix (Fin n) (Fin m × Fin b) Bool),
      (bad.dens : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      ∀ p ∉ bad, ∀ C : Circuit (fullSignature 2 Bool) n 1, C.size ≤ 4 * m ^ 4 →
        ∀ z : Fin n → Bool,
          |(𝔼 x : A, (dens {s : Fin m → Fin b |
            C.eval fullInterpretation
              (syndrome p.2 x.val + (∑ i, p.1 i (s i)) + z) 0 = true} : ℝ)) -
            (dens {x | C.eval fullInterpretation x 0 = true} : ℝ)| < ((2 : ℝ) ^ m)⁻¹ := by
  exact exists_small_exceptional_set_regularXor_transform hm hn hb id

/-- A test with small discrepancy on two translated sum distributions cannot separate
their supports. The distributions may come from the same sample. -/
theorem not_separates_regularXor_of_discrepancy (hm : 0 < m) (hb : 0 < b)
    {g g' : Fin m → Fin b → Fin n → Bool} {H H' : Matrix (Fin n) (Fin m × Fin b) Bool}
    {f : (Fin n → Bool) → Bool} {z : Fin n → Bool} :
    let A := univ.filter (fun x : Fin m × Fin b → Bool => IsRegularWord x)
    let close := fun (G : Fin m → Fin b → Fin n → Bool)
        (M : Matrix (Fin n) (Fin m × Fin b) Bool) (w : Fin n → Bool) =>
      |(𝔼 x : A, (dens {s : Fin m → Fin b |
        f (syndrome M x.val + (∑ i, G i (s i)) + w) = true} : ℝ)) -
        (dens {x | f x = true} : ℝ)| < ((2 : ℝ) ^ m)⁻¹
    close g H 0 → close g' H' z →
    (∀ u ∈ regularXorSums g H, f u = true) →
    (∀ v ∈ regularXorSums g' H', f (v + z) = false) → False := by
  intro A close h₁ h₀ hyes hno
  unfold close at h₁ h₀
  have : Nonempty A := (card_pos.mp (show 0 < #A by
    rw [show #A = b ^ m from card_regular_words m b]
    positivity)).to_subtype
  have yes (x : A) (s : Fin m → Fin b) :
      f (syndrome H x.val + ∑ i, g i (s i)) = true :=
    hyes _ ⟨x.val, (mem_filter.mp x.property).2, s, rfl⟩
  have no (x : A) (s : Fin m → Fin b) :
      f (syndrome H' x.val + (∑ i, g' i (s i)) + z) = false :=
    hno _ ⟨x.val, (mem_filter.mp x.property).2, s, rfl⟩
  have : NeZero b := ⟨hb.ne'⟩
  simp only [add_zero, yes, filter_true, dens_univ, NNRat.cast_one, Fintype.expect_const] at h₁
  simp only [no, Bool.false_eq_true, filter_false, dens_empty, NNRat.cast_zero,
    Fintype.expect_const] at h₀
  have hhalf : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₀).1]

/-- **Quartic separator lower bound.** Outside a single exceptional set of density at most
`2⁻ⁿ`, any two sumsets, one translated arbitrarily, require more than `4m^4` gates to separate.
The basis includes every binary Boolean function and both constants. Gates may be shared.
When `b^(4*m) < 2^n`, the disjoint-translation lemma guarantees such promises exist. -/
theorem exists_small_exceptional_set_regularXor_separators
    (hm : 2 ^ 16 ≤ m) (hn : n ^ 2 ≤ m ^ 3) (hb : 2048 * m ^ 2 ≤ b) :
    ∃ bad : Finset ((Fin m → Fin b → Fin n → Bool) × Matrix (Fin n) (Fin m × Fin b) Bool),
      (bad.dens : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ ∧
      ∀ p ∉ bad, ∀ q ∉ bad, ∀ z : Fin n → Bool, ∀ C : Circuit (fullSignature 2 Bool) n 1,
        (∀ u ∈ regularXorSums p.1 p.2, C.eval fullInterpretation u 0 = true) →
        (∀ v ∈ regularXorSums q.1 q.2, C.eval fullInterpretation (v + z) 0 = false) →
        4 * m ^ 4 < C.size := by
  obtain ⟨bad, hdens, hgood⟩ := exists_small_exceptional_set_regularXor hm hn hb
  refine ⟨bad, hdens, ?_⟩
  intro p hp q hq z C hyes hno
  by_contra! hsize
  exact not_separates_regularXor_of_discrepancy (by omega) (by nlinarith)
    (f := fun u => C.eval fullInterpretation u 0) (g := p.1) (H := p.2)
    (g' := q.1) (H' := q.2) (z := z)
    (hgood p hp C hsize 0) (hgood q hq C hsize z) hyes hno

/-- The standard list width and digest length meet the discrepancy hypotheses and
allow a disjoint translate of every sumset. -/
theorem regularXor_dimensions (hm : 2 ^ 16 ≤ m) :
    let b := 4096 * m ^ 2
    let n := m * (16 * Nat.log 2 m)
    n ^ 2 ≤ m ^ 3 ∧ b ^ (4 * m) < 2 ^ n := by
  intro b n
  let l := Nat.log 2 m
  have hl : 16 ≤ l := Nat.le_log_of_pow_le (by decide) hm
  have hn : n ^ 2 ≤ m ^ 3 := by
    have hs (j : ℕ) (hj : 16 ≤ j) : (16 * j) ^ 2 ≤ 2 ^ j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [pow_succ 2 j]
        nlinarith [Nat.mul_le_mul_right j hj]
    change (m * (16 * l)) ^ 2 ≤ _
    rw [mul_pow, pow_succ m 2]
    exact Nat.mul_le_mul_left _ ((hs l hl).trans (Nat.pow_log_le_self _ (by omega)))
  have ht : b ^ (4 * m) < 2 ^ n := by
    have hlt : m < 2 ^ (l + 1) := by nat_log
    have he : (12 + (l + 1) * 2) * (4 * m) < m * (16 * l) := by nlinarith
    have hb : b ≤ 2 ^ (12 + (l + 1) * 2) := by
      unfold b
      nat_log
    exact (Nat.pow_le_pow_left hb _).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) he)
  exact ⟨hn, ht⟩

/-- Outside any exceptional set of density at most `2⁻ⁿ`, one can choose a nonempty
sumset and a disjoint translate whenever there are fewer index pairs than shifts. -/
theorem exists_disjoint_regularXorSums_outside (hb : 0 < b) (ht : b ^ (4 * m) < 2 ^ n)
    (bad : Finset ((Fin m → Fin b → Fin n → Bool) × Matrix (Fin n) (Fin m × Fin b) Bool))
    (hdens : (bad.dens : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹) :
    ∃ (g : Fin m → Fin b → Fin n → Bool) (H : Matrix (Fin n) (Fin m × Fin b) Bool)
      (z : Fin n → Bool), (g, H) ∉ bad ∧ (regularXorSums g H).Nonempty ∧
      (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g H, u ≠ v + z) := by
  have hn : n ≠ 0 := by
    intro he
    rw [he, pow_zero] at ht
    exact ht.not_ge (Nat.one_le_pow _ _ hb)
  have good : ∃ p, p ∉ bad := by
    by_contra! h
    rw [show bad = univ from eq_univ_of_forall h, dens_univ, NNRat.cast_one] at hdens
    exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2)
      hn)).not_ge hdens
  obtain ⟨⟨g, H⟩, hp⟩ := good
  obtain ⟨z, hz⟩ := exists_disjoint_regularXorSums g g H H ht
  refine ⟨g, H, z, hp, ?_, hz⟩
  let s : Fin m → Fin b := fun _ => ⟨0, hb⟩
  exact ⟨_, regularWord s, isRegular_regularWord s, s, rfl⟩

/-- For every `m ≥ 2^16`, there is a nonempty regular XOR sumset on `16 m ⌊log₂ m⌋` bits
and a disjoint translate such that any full binary circuit separating the pair has
more than `4m^4` gates. The circuit may depend on the sumset and the translation. -/
theorem exists_hard_regularXor_translate (hm : 2 ^ 16 ≤ m) :
    let b := 4096 * m ^ 2
    let n := m * (16 * Nat.log 2 m)
    ∃ (g : Fin m → Fin b → Fin n → Bool) (H : Matrix (Fin n) (Fin m × Fin b) Bool)
      (z : Fin n → Bool),
      (regularXorSums g H).Nonempty ∧
      (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g H, u ≠ v + z) ∧
      ∀ C : Circuit (fullSignature 2 Bool) n 1,
        (∀ u ∈ regularXorSums g H, C.eval fullInterpretation u 0 = true) →
        (∀ v ∈ regularXorSums g H, C.eval fullInterpretation (v + z) 0 = false) →
        4 * m ^ 4 < C.size := by
  intro b n
  obtain ⟨hn, ht⟩ := regularXor_dimensions hm
  obtain ⟨bad, hdens, hard⟩ :=
    exists_small_exceptional_set_regularXor_separators hm hn (b := b) (by unfold b; omega)
  obtain ⟨g, H, z, hp, hne, hz⟩ :=
    exists_disjoint_regularXorSums_outside (by positivity) ht bad hdens
  exact ⟨g, H, z, hne, hz, hard _ hp _ hp z⟩

end Cslib.Code
