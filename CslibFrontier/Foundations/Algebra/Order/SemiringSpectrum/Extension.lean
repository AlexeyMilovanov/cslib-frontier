/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.State
public import Mathlib.Topology.Instances.NNReal.Lemmas
import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Catalyst
import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Character
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower
import CslibFrontier.Tactic.SumRing
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Topology.Order.Compact

/-!
# The spectrum of an ordered semiring

Let `T` be a partially ordered commutative semiring in which addition and multiplication are
monotone, every element is nonnegative and below a natural number, and every nonzero element is
at least `1`. Its *spectrum* is the set of monotone semiring homomorphisms `T →+* ℝ≥0`
(`Cslib.SemiringSpectrum.points`), compact in the topology of pointwise convergence.

* **Strict comparison.** If `f x < f y` at every point `f` of the spectrum and `y ≠ 0`, then
  `x ^ r ≤ C * y ^ r` for some constant `C : ℕ` and all `r`
  (`Cslib.SemiringSpectrum.exists_pow_le_mul_pow_of_lt`). The proof adjoins the reversed
  inequality `y ≤ x` to the order. The resulting quotient has no point, hence no state detecting
  `0`, so the catalyst theorem gives `D + 1 ≤ D` there; lifting this to `T` gives a catalyst that
  serves all powers at once.
* **Extension.** Every `f : S →+* ℝ≥0` that respects the comparisons `i a ≤ i b` along
  `i : S →+* T` extends to a point of the spectrum of `T`
  (`Cslib.SemiringSpectrum.exists_extension`). If not, finitely many values of `f` are separated
  from the spectrum, so some `x, y` have `f y < f x` but `g (i x) < g (i y)` at every point `g`.
  Strict comparison gives `i x ^ r ≤ C * i y ^ r`, hence `f x ≤ f y`, a contradiction.

Strict comparison is the semiring form of [OpenAI2026EuclideanSpectrum, Lemma 2.2], stated there
for tensors; the extension theorem is a form of Strassen's spectral theorem [Strassen1988].

## Main definitions

* `Cslib.SemiringSpectrum.points`: the spectrum.

## Main results

* `Cslib.SemiringSpectrum.isCompact_points`.
* `Cslib.SemiringSpectrum.exists_sq_gap_of_not_extends`: separation from the spectrum by
  finitely many values.
* `Cslib.SemiringSpectrum.exists_pow_le_mul_pow_of_lt`: strict comparison.
* `Cslib.SemiringSpectrum.exists_extension`: extension.

## References

* [Strassen1988]
* [OpenAI2026EuclideanSpectrum], §2.4, Lemma 2.2
* [OpenAI2026MatrixExponentNineFourths], §3.2
-/

public section

namespace Cslib.SemiringSpectrum

open Set
open scoped NNReal

section Points

variable (T : Type*) [CommSemiring T] [PartialOrder T]

/-- The spectrum of `T`: the monotone semiring homomorphisms `T →+* ℝ≥0`, as points of the space
`T → ℝ≥0` of functions with the topology of pointwise convergence. -/
@[expose] def points : Set (T → ℝ≥0) :=
  {v | ∃ g : T →+* ℝ≥0, Monotone g ∧ ⇑g = v}

variable {T}

private theorem isClosed_points : IsClosed (points T) := by
  have : points T = {v | v 0 = 0} ∩ {v | v 1 = 1} ∩ (⋂ x, ⋂ y, {v | v (x + y) = v x + v y}) ∩
      (⋂ x, ⋂ y, {v | v (x * y) = v x * v y}) ∩ {v | Monotone v} := by
    ext v
    simp only [points, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨g, hg, hv⟩ => hv ▸ ⟨⟨⟨⟨map_zero g, map_one g⟩, map_add g⟩, map_mul g⟩, hg⟩,
      fun ⟨⟨⟨⟨h0, h1⟩, ha⟩, hm⟩, hv⟩ => ⟨⟨⟨⟨v, h1⟩, hm⟩, h0, ha⟩, hv, rfl⟩⟩
  rw [this]
  refine ((((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_).inter ?_).inter
    isClosed_monotone
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))

/-- If every element is below a natural number, the spectrum is compact. -/
theorem isCompact_points (hbound : ∀ a : T, ∃ n : ℕ, a ≤ n) : IsCompact (points T) := by
  choose R hR using hbound
  refine (isCompact_univ_pi fun a => isCompact_Icc (a := (0 : ℝ≥0)) (b := R a)).of_isClosed_subset
    isClosed_points ?_
  rintro _ ⟨g, hg, rfl⟩ a -
  exact ⟨zero_le, by simpa only [map_natCast] using hg (hR a)⟩

/-- If no point of the spectrum of `T` takes the values `f` along `i`, then finitely many of these
values are separated from every point by a positive squared distance. -/
theorem exists_sq_gap_of_not_extends {S : Type*} (hbound : ∀ a : T, ∃ n : ℕ, a ≤ n)
    (i : S → T) (f : S → ℝ≥0) (h : ¬∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a) :
    ∃ (U : Finset S) (ε : ℝ), 0 < ε ∧ ∀ g : T →+* ℝ≥0, Monotone g →
      ε ≤ ∑ a ∈ U, ((g (i a) : ℝ) - f a) ^ 2 := by
  classical
  rcases (points T).eq_empty_or_nonempty with hn | hn
  · exact ⟨∅, 1, one_pos, fun g hg => absurd (show ⇑g ∈ points T from ⟨g, hg, rfl⟩) (by simp [hn])⟩
  have hc := isCompact_points hbound
  obtain ⟨U, hU⟩ := hc.elim_finite_subcover (fun a => {v : T → ℝ≥0 | v (i a) ≠ f a})
    (fun a => isOpen_ne_fun (continuous_apply _) continuous_const) <| by
      rintro _ ⟨g, hg, rfl⟩
      exact mem_iUnion.mpr (not_forall.mp fun heq => h ⟨g, hg, heq⟩)
  let d (v : T → ℝ≥0) := ∑ a ∈ U, ((v (i a) : ℝ) - f a) ^ 2
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hn (by fun_prop : Continuous d).continuousOn
  refine ⟨U, d v, ?_, fun g hg => hmin ⟨g, hg, rfl⟩⟩
  obtain ⟨a, ha, hne⟩ := mem_iUnion₂.mp (hU hv)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, ha,
    sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq => hne (NNReal.eq heq))⟩

end Points

section Comparison

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- The order of `S` with `y ≤ x` adjoined: `a ≤ b` up to adding `x * t` and `y * t`. -/
private def Adj (x y a b : S) : Prop :=
  ∃ t : S, a + x * t ≤ b + y * t

private theorem Adj.of_le {x y a b : S} (h : a ≤ b) : Adj x y a b :=
  ⟨0, by simpa using h⟩

variable [IsOrderedRing S]

/-- A strict gain `D + 1 + x * s ≤ D + y * s` with catalyst `D` gives `x ^ r ≤ C * y ^ r` for all
`r`, with one constant `C`. -/
private theorem absorb (hzero : ∀ a : S, 0 ≤ a) (hbound : ∀ a : S, ∃ n : ℕ, a ≤ n)
    {x y D s : S} (hy : 1 ≤ y) (h : D + 1 + x * s ≤ D + y * s) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ C * y ^ r := by
  have hmul {a b : S} (c : S) (h : a ≤ b) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h (hzero c)
  have le_add (a b : S) : a ≤ b + a := le_add_of_nonneg_left (hzero b)
  have iterate (n : ℕ) : D + n + x * (n * s) ≤ D + y * (n * s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc D + ↑(n + 1) + x * (↑(n + 1) * s) = (D + n + x * (n * s)) + (1 + x * s) := by
            push_cast; ring
        _ ≤ (D + y * (n * s)) + (1 + x * s) := add_le_add_left ih _
        _ = (D + 1 + x * s) + y * (n * s) := by ring
        _ ≤ (D + y * s) + y * (n * s) := add_le_add_left h _
        _ = D + y * (↑(n + 1) * s) := by push_cast; ring
  obtain ⟨n, hn⟩ := hbound (x * (D + 1))
  set t := (n : S) * s + (D + 1)
  have ht : 1 ≤ t := (le_add 1 D).trans (le_add _ _)
  have hcat : x * t ≤ y * t := calc
    x * t = x * (D + 1) + x * (n * s) := by ring
    _ ≤ D + n + x * (n * s) := add_le_add_left (hn.trans (le_add _ _)) _
    _ ≤ D + y * (n * s) := iterate n
    _ ≤ y * (D + 1) + y * (n * s) := add_le_add_left (calc
        D ≤ 1 + D := le_add D 1
        _ = (D + 1) * 1 := by ring
        _ ≤ (D + 1) * y := hmul _ hy
        _ = y * (D + 1) := mul_comm _ _) _
    _ = y * t := by ring
  obtain ⟨C, hC⟩ := hbound t
  refine ⟨C, fun r => ?_⟩
  have hpow : x ^ r * t ≤ y ^ r * t := by
    induction r with
    | zero => simp
    | succ r ih => calc
        x ^ (r + 1) * t = x ^ r * (x * t) := by ring
        _ ≤ x ^ r * (y * t) := hmul _ hcat
        _ = y * (x ^ r * t) := by ring
        _ ≤ y * (y ^ r * t) := hmul _ ih
        _ = y ^ (r + 1) * t := by ring
  calc x ^ r = x ^ r * 1 := (mul_one _).symm
    _ ≤ x ^ r * t := hmul _ ht
    _ ≤ y ^ r * t := hpow
    _ ≤ y ^ r * C := hmul _ hC
    _ = C * y ^ r := mul_comm _ _

private theorem Adj.trans {x y a b c : S} (h : Adj x y a b) (k : Adj x y b c) :
    Adj x y a c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  refine ⟨s + t, ?_⟩
  calc a + x * (s + t) = (a + x * s) + x * t := by ring
    _ ≤ (b + y * s) + x * t := add_le_add_left hs _
    _ = (b + x * t) + y * s := by ring
    _ ≤ (c + y * t) + y * s := add_le_add_left ht _
    _ = c + y * (s + t) := by ring

private theorem Adj.add_right {x y a b : S} (c : S) (h : Adj x y a b) :
    Adj x y (a + c) (b + c) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by simpa only [add_right_comm _ c] using add_le_add_left hs c⟩

private theorem Adj.mul_left {x y a b : S} (hzero : ∀ a : S, 0 ≤ a) (c : S) (h : Adj x y a b) :
    Adj x y (c * a) (c * b) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨c * s, by
    simpa only [mul_add, mul_left_comm c] using mul_le_mul_of_nonneg_left hs (hzero c)⟩

/-- Mutual comparability in the adjoined order, as a congruence. -/
private def adjCon (hzero : ∀ a : S, 0 ≤ a) (x y : S) : RingCon S where
  r a b := Adj x y a b ∧ Adj x y b a
  iseqv := ⟨fun _ => ⟨.of_le le_rfl, .of_le le_rfl⟩, fun h => h.symm,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
  add' {a b c d} h k := by
    have f {a b c d : S} (h : Adj x y a b) (k : Adj x y c d) : Adj x y (a + c) (b + d) :=
      (h.add_right c).trans (by simpa only [add_comm _ b] using k.add_right b)
    exact ⟨f h.1 k.1, f h.2 k.2⟩
  mul' {a b c d} h k := by
    have f {a b c d : S} (h : Adj x y a b) (k : Adj x y c d) : Adj x y (a * c) (b * d) :=
      (k.mul_left hzero a).trans (by simpa only [mul_comm d] using h.mul_left hzero d)
    exact ⟨f h.1 k.1, f h.2 k.2⟩

/-- **Strict comparison.** Let `S` be an ordered commutative semiring in which every element is
nonnegative and below a natural number, and every nonzero element is at least `1`. If
`f x < f y` at every point `f` of the spectrum and `y ≠ 0`, then for some `C : ℕ` we have
`x ^ r ≤ C * y ^ r` for every `r`. This is [OpenAI2026EuclideanSpectrum, Lemma 2.2] for an
abstract ordered semiring in place of the semiring of tensors. -/
theorem exists_pow_le_mul_pow_of_lt (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ n) {x y : S} (hy : y ≠ 0)
    (h : ∀ f : S →+* ℝ≥0, Monotone f → f x < f y) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ C * y ^ r := by
  let q := adjCon hzero x y
  let : PartialOrder q.Quotient :=
    { le := Quotient.lift₂ (Adj x y) fun _ _ _ _ h k => propext
        ⟨fun t => h.2.trans (t.trans k.1), fun t => h.1.trans (t.trans k.2)⟩
      le_refl a := Quotient.inductionOn a fun _ => .of_le le_rfl
      le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Adj.trans
      le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => Quotient.sound ⟨h, k⟩ }
  have mono : Monotone q.mk' := fun _ _ h => Adj.of_le h
  have : IsOrderedAddMonoid q.Quotient :=
    ⟨fun a b h c => Quotient.inductionOn₃ a b c (fun _ _ c h => Adj.add_right c h) h, by
      intro a b h c
      rw [add_comm c, add_comm c]
      exact Quotient.inductionOn₃ a b c (fun _ _ c h => Adj.add_right c h) h⟩
  have : PosMulMono q.Quotient :=
    ⟨fun c _ a b h => Quotient.inductionOn₃ a b c (fun _ _ c h => Adj.mul_left hzero c h) h⟩
  have zero' (a : q.Quotient) : 0 ≤ a := Quotient.inductionOn a fun a => mono (hzero a)
  have unit' (a : q.Quotient) (ha : a ≠ 0) : 1 ≤ a := by
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    exact mono (hunit a fun e => ha (by simp [e]))
  have bound' (a : q.Quotient) : ∃ n : ℕ, a ≤ n := by
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    obtain ⟨n, hn⟩ := hbound a
    exact ⟨n, by simpa using mono hn⟩
  -- The quotient has no point, since `y ≤ x` there; so no state detects `0`.
  have hempty : stateSet (0 : q.Quotient) 0 = ∅ := by
    refine Set.not_nonempty_iff_eq_empty.mp fun hne => ?_
    obtain ⟨f, hf, -⟩ := exists_nnreal_character_of_nonempty_stateSet 0 0 zero' unit' bound' hne
    exact (h (f.comp q.mk') (hf.comp mono)).not_ge
      (hf (show q.mk' y ≤ q.mk' x from ⟨1, by simp [add_comm]⟩))
  obtain ⟨m, hm, D, _s, hg⟩ := exists_catalyst_of_stateSet_eq_empty 0 0 zero' bound' hempty
  simp only [Nat.cast_zero, zero_mul, add_zero] at hg
  obtain ⟨d, rfl⟩ := q.mk'_surjective D
  have h1 : (1 : S) ≤ m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    simpa using le_add_of_nonneg_left (hzero (n : S))
  have step : q.mk' (d + 1) ≤ q.mk' d := by
    refine le_trans ?_ hg
    simpa [add_comm] using mono (add_le_add_left h1 d)
  obtain ⟨s, hs⟩ : Adj x y (d + 1) d := step
  exact absorb hzero hbound (hunit y hy) hs

end Comparison

/-- A single comparison of elements of `S` that holds strictly at every point within squared
distance `ε` of `f` on `U`, but fails at `f`. -/
private theorem exists_separating_pair {S : Type*} [CommSemiring S] (f : S →+* ℝ≥0)
    (U : Finset S) {ε : ℝ} (he : 0 < ε) :
    ∃ x y : S, f y < f x ∧ ∀ g : S →+* ℝ≥0,
      ε ≤ ∑ a ∈ U, ((g a : ℝ) - f a) ^ 2 → g x < g y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((4 * (U.card : ℝ) + 2) / ε))
  have hn1 := (le_max_left _ _).trans_lt hn
  have hn3 : 4 * (U.card : ℝ) + 2 < (n : ℝ) ^ 2 * ε :=
    ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) he.le)
  let p (a : S) := ⌊(n : ℝ) * (f a : ℝ)⌋₊
  let E (g : S →+* ℝ≥0) := ∑ a ∈ U, ((n : ℝ) * (g a : ℝ) - p a) ^ 2
  have small : E f ≤ U.card := by
    calc E f ≤ ∑ _ ∈ U, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
          have hl : (p a : ℝ) ≤ (n : ℝ) * f a := Nat.floor_le (by positivity)
          have hr : (n : ℝ) * f a < (p a : ℝ) + 1 := Nat.lt_floor_add_one _
          nlinarith
      _ = U.card := by simp
  let x := (U.card : S) + 1 + ∑ a ∈ U, 2 * (p a : S) * (n : S) * a
  let y := ∑ a ∈ U, (((n : S) * a) ^ 2 + (p a : S) ^ 2)
  have price (g : S →+* ℝ≥0) : (g y : ℝ) - g x = E g - (U.card + 1) := by
    sum_ring [x, y, E, map_add, map_sum, map_one, map_mul, map_natCast, map_pow, map_ofNat,
      NNReal.coe_add, NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
  refine ⟨x, y, NNReal.coe_lt_coe.mp (by linarith [price f]), fun g hg => ?_⟩
  have large : (n : ℝ) ^ 2 * ε ≤ 2 * E g + 2 * E f := by
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by
      nlinarith only [sq_nonneg ((n : ℝ) * ((g a : ℝ) + f a) - 2 * (p a : ℝ))]
  exact NNReal.coe_lt_coe.mp (by linarith [price g])

/-- **Extension of spectral points.** Let `T` be an ordered commutative semiring
in which every element is nonnegative and below a natural number, and every nonzero element is
at least `1`. Every `f : S →+* ℝ≥0` along `i : S →+* T` that respects the comparisons in `T`,
`i a ≤ i b → f a ≤ f b`, extends to a monotone `g : T →+* ℝ≥0` with `g ∘ i = f`. This is a form
of Strassen's spectral theorem [Strassen1988]. -/
theorem exists_extension {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder T]
    [IsOrderedRing T] (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ n) (i : S →+* T) (f : S →+* ℝ≥0)
    (h : ∀ a b, i a ≤ i b → f a ≤ f b) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a := by
  by_contra hn
  obtain ⟨U, ε, he, hgap⟩ := exists_sq_gap_of_not_extends hbound i f hn
  obtain ⟨x, y, hf, hg⟩ := exists_separating_pair f U he
  have hy : i (y + 1) ≠ 0 := fun e => by simpa using h (y + 1) 0 (by simp [e])
  obtain ⟨C, hC⟩ := exists_pow_le_mul_pow_of_lt hzero hunit hbound (x := i (x + 1)) hy
    fun g hm => by
      simpa only [map_add, map_one, add_lt_add_iff_right, RingHom.comp_apply] using
        hg (g.comp i) (hgap g hm)
  have hxy : f (x + 1) ≤ f (y + 1) := le_of_forall_pow_le_mul_pow (C := (C : ℝ≥0)) fun r => by
    simpa using h ((x + 1) ^ r) (C * (y + 1) ^ r) (by simpa using hC r)
  exact hf.not_ge (by simpa using hxy)

end Cslib.SemiringSpectrum
