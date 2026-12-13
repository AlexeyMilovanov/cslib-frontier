/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.Finite.Basic

/-!
# Shared helpers for the mod-6 weak OR bounds

Boolean points, the mod-2 and mod-3 components of a weak OR representation, the mod-3 test
polynomial, joint restrictions, and the layer and pivot facts used by more than one of
`ModSixOR`, `ModSixORWalsh`, `ModSixORBarriers` and `ModSixORRefinements`. These modules import
this one privately, so
clients of the mod-6 results do not see these declarations.
-/

public section

namespace Cslib.Circuits.Boolean.Mod6.Internal

open Finset MvPolynomial Cslib.BitString

variable {ι : Type*} [DecidableEq ι]

/-- The Boolean point of a set, as bits in `R`. -/
abbrev pt {R : Type*} [Zero R] [One R] (V : Finset ι) : ι → R :=
  fun i => bitVal R (decide (i ∈ V))

lemma pt_eq {R : Type*} [CommRing R] (V : Finset ι) :
    pt V = fun i => if i ∈ V then (1 : R) else 0 := by
  funext i
  by_cases hi : i ∈ V <;> simp [hi, pt, bitVal]

lemma pt_empty {R : Type*} [CommRing R] :
    (pt (∅ : Finset ι) : ι → R) = fun _ => 0 := by
  funext i
  simp [pt, bitVal]

omit [DecidableEq ι] in
/-- A value modulo `m * n` vanishes exactly when both Chinese-remainder components do. -/
theorem zmod_mul_eq_zero_iff {m n : ℕ} (h : m.Coprime n)
    (x : ZMod (m * n)) :
    x = 0 ↔ (ZMod.cast x : ZMod m) = 0 ∧ (ZMod.cast x : ZMod n) = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hm, hn⟩
    apply (ZMod.chineseRemainder h).injective
    rw [map_zero]
    ext
    · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast] using hm
    · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast] using hn

lemma pt_disjoint_add {R : Type*} [CommRing R] {A T : Finset ι} (h : Disjoint A T) :
    (pt (A ∪ T) : ι → R) = fun i => pt T i + pt A i := by
  funext i
  by_cases hiT : i ∈ T <;> by_cases hiA : i ∈ A
  · exact (disjoint_left.mp h hiA hiT).elim
  · simp [pt, bitVal, hiT, hiA, mem_union]
  · simp [pt, bitVal, hiT, hiA, mem_union]
  · simp [pt, bitVal, hiT, hiA, mem_union]

lemma castHom_pt {n m : ℕ} (h : m ∣ n) (V : Finset ι) :
    ZMod.castHom h (ZMod m) ∘ pt V = (pt V : ι → ZMod m) := by
  funext i
  simp [pt, Function.comp_apply, map_bitVal]

lemma eval_map_castHom {n m : ℕ} (h : m ∣ n) (V : Finset ι)
    (P : MvPolynomial ι (ZMod n)) :
    eval (pt V) (map (ZMod.castHom h (ZMod m)) P) =
      ZMod.castHom h (ZMod m) (eval (pt V) P) := by
  rw [eval_map, ← castHom_pt h V, ← eval₂_comp]

lemma weakOR_mod6_components (P : MvPolynomial ι (ZMod 6))
    (h : ∀ V : Finset ι, eval (pt V) P = 0 ↔ V = ∅) :
    (∀ V, (eval (pt V) (map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P) = 0 ∧
        eval (pt V) (map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P) = 0) ↔ V = ∅) ∧
      (map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P).totalDegree ≤ P.totalDegree ∧
      (map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P).totalDegree ≤ P.totalDegree := by
  refine ⟨fun V => ?_, totalDegree_map_le _ P, totalDegree_map_le _ P⟩
  constructor
  · intro h0
    rw [eval_map_castHom, eval_map_castHom, ZMod.castHom_apply, ZMod.castHom_apply] at h0
    have hz := (zmod_mul_eq_zero_iff (m := 2) (n := 3) (by decide) (eval (pt V) P)).mpr h0
    exact (h V).mp hz
  · rintro rfl
    have hzero : eval (pt (∅ : Finset ι)) P = 0 := (h ∅).mpr rfl
    constructor
    · rw [eval_map_castHom, hzero, map_zero]
    · rw [eval_map_castHom, hzero, map_zero]

lemma oneSided_of_weak {R : Type*} [CommRing R] (P : MvPolynomial ι R)
    (hW : ∀ V : Finset ι, V ≠ ∅ →
      eval (fun i => if i ∈ V then (1 : R) else 0) P ≠ eval (fun _ => (0 : R)) P) :
    ∀ V, eval (pt V) (P - C (eval (fun _ => (0 : R)) P)) = 0 ↔ V = ∅ := by
  intro V
  constructor
  · intro hz
    by_contra hne
    rw [eval_sub, eval_C, pt_eq V] at hz
    exact hW V hne (sub_eq_zero.mp hz)
  · rintro rfl
    rw [eval_sub, eval_C, pt_empty, sub_self]

variable {R : Type*} [CommRing R]

/-- Recover an evaluation when the low-degree Boolean coefficients depend only on weight. -/
lemma eval_truncated {P : MvPolynomial ι R} {d : ℕ} (hd : P.totalDegree ≤ d)
    (S : Finset ι) (hs : d ≤ S.card) (u : ℕ → R)
    (hc : ∀ T ⊆ S, T.card ≤ d → subsetMobius (fun V => eval (pt V) P) T = u T.card) :
    eval (pt S) P = ∑ k ∈ range (d + 1), S.card.choose k • u k := by
  let f := fun T : Finset ι => eval (pt T) P
  have hcoeff (T) (ht : T ∈ S.powerset) :
      subsetMobius f T = if T.card ≤ d then u T.card else 0 := by
    split
    next h => exact hc T (mem_powerset.mp ht) h
    next h =>
      exact subsetMobius_eq_zero_of_mem_lowDegree (eval_mem_lowDegree P hd) (Nat.lt_of_not_ge h)
  change f S = _
  rw [← sum_powerset_subsetMobius f S, sum_congr rfl hcoeff,
    sum_powerset_apply_card (fun k => if k ≤ d then u k else 0)]
  simp only [smul_ite, smul_zero, ← sum_filter]
  have hf : (range (S.card + 1)).filter (· ≤ d) = range (d + 1) := by
    ext
    simp only [mem_filter, mem_range]
    omega
  rw [hf]

lemma eval_on_layer {P : MvPolynomial ι R} {d n : ℕ}
    (hd : P.totalDegree ≤ d) (S : Finset ι) (hs : S.card = n + 1) (hn : d ≤ n)
    (hzero : eval (pt (∅ : Finset ι)) P = 1)
    (hlow : ∀ T ⊆ S, T.Nonempty → T.card ≤ d → eval (pt T) P = 0) :
    eval (pt S) P = (-1 : R) ^ d * n.choose d := by
  have hu (T : Finset ι) (ht : T ⊆ S) (hc : T.card ≤ d) :
      subsetMobius (fun V => eval (pt V) P) T = (-1 : R) ^ T.card := by
    rw [subsetMobius, sum_eq_single_of_mem ∅ (empty_mem_powerset T)]
    · simp [hzero, zsmul_eq_mul]
    intro V hv hne
    have hv' := mem_powerset.mp hv
    rw [hlow V (hv'.trans ht) (nonempty_of_ne_empty hne) ((card_le_card hv').trans hc),
      smul_zero]
  rw [eval_truncated hd S (by omega) (fun k => (-1 : R) ^ k) hu, hs]
  have hc := congrArg (Int.cast (R := R))
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := d))
  simpa [nsmul_eq_mul, Int.cast_sum, mul_comm] using hc

/-- When Boolean values depend only on weight, the evaluation at every set of at least `d`
elements is a binomial combination of weight coefficients starting from the origin value. -/
lemma weight_expansion {P : MvPolynomial ι R} {d : ℕ} (hd : P.totalDegree ≤ d)
    (g : ℕ → R) (hg : ∀ V : Finset ι, eval (pt V) P = g V.card) :
    ∃ u : ℕ → R, u 0 = eval (pt (∅ : Finset ι)) P ∧ ∀ V : Finset ι, d ≤ V.card →
      eval (pt V) P = ∑ k ∈ range (d + 1), V.card.choose k • u k := by
  let u (k : ℕ) := ∑ j ∈ range (k + 1), k.choose j • ((-1 : ℤ) ^ (k - j) • g j)
  have hc (T : Finset ι) : subsetMobius (fun V => eval (pt V) P) T = u T.card := by
    simp only [subsetMobius, hg]
    exact sum_powerset_apply_card (fun j => (-1 : ℤ) ^ (T.card - j) • g j)
  exact ⟨u, by simp [u, hg], fun V hv => eval_truncated hd V hv u fun T _ _ => hc T⟩

/-- Weighted layer sums recover `c` times the origin value whenever the incidence counts cancel
for all positive monomial degrees and sum to `c` for constants. -/
lemma sum_layers {d n : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι d)
    (U : Finset ι) (hu : U.card = n) (L : Finset ℕ) (w : ℕ → R) (c : R)
    (hd : ∀ i : Fin (d + 1), ∑ k ∈ L, w k *
      (if i.val ≤ k then (Nat.choose (n - i.val) (k - i.val) : R) else 0) =
        if i.val = 0 then c else 0) :
    ∑ k ∈ L, w k * ∑ V ∈ U.powersetCard k, f (fun i => decide (i ∈ V)) =
      c * f (fun i => decide (i ∈ (∅ : Finset ι))) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, ht, rfl⟩ := hg
    change T.card ≤ d at ht
    simp only [Cslib.BitString.monomial_apply, decide_eq_true_eq, ← subset_iff,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hz (k : ℕ) (h : ¬(T ⊆ U ∧ T.card ≤ k)) :
        ((U.powersetCard k).filter (T ⊆ ·)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro V hv
      obtain ⟨hv', ht'⟩ := mem_filter.mp hv
      obtain ⟨hvu, hvc⟩ := mem_powersetCard.mp hv'
      exact h ⟨ht'.trans hvu, (card_le_card ht').trans hvc.le⟩
    by_cases h : T ⊆ U
    · simp only [subset_empty, ← card_eq_zero, mul_ite, mul_one, mul_zero]
      refine Eq.trans ?_ (hd ⟨T.card, by omega⟩)
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : T.card ≤ k
      · simp [card_filter_powersetCard_subset _ _ _ h hk, hu, hk]
      · simp [hz k (fun hh => hk hh.2), hk]
    · simp only [fun k => hz k (fun hh => h hh.1), card_empty, Nat.cast_zero, mul_zero,
        sum_const_zero, ite_eq_right (fun he : T ⊆ ∅ => h (he.trans (empty_subset U)))]
  | zero => simp
  | add g h _ _ hg hh => simp only [Pi.add_apply, sum_add_distrib, mul_add, hg, hh]
  | smul a g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_left_comm _ a, hg]

/-- Polynomials over `ZMod 2`, the binary component of a mod-6 polynomial. -/
abbrev Binary (ι : Type*) := MvPolynomial ι (ZMod 2)

/-- Polynomials over `ZMod 3`, the ternary component of a mod-6 polynomial. -/
abbrev Ternary (ι : Type*) := MvPolynomial ι (ZMod 3)

/-- On the binary zero set, Z isolates the origin. -/
@[expose] def Isolates (S : Finset ι) (q : Binary ι) (Z : Ternary ι) : Prop :=
  eval (pt (∅ : Finset ι)) q = 0 ∧ eval (pt (∅ : Finset ι)) Z = 1 ∧
    ∀ V ⊆ S, V.Nonempty → eval (pt V) q = 0 → eval (pt V) Z = 0

lemma eval_diff {A V : Finset ι} (h : Disjoint A V) (P : MvPolynomial ι R) :
    eval (pt V) (shift (pt A : ι → R) P - P) = eval (pt (A ∪ V)) P - eval (pt V) P := by
  rw [eval_sub, eval_shift, pt_disjoint_add h]

lemma eval_const {P : MvPolynomial ι R} (hd : P.totalDegree ≤ 0) (V : Finset ι) :
    eval (pt V) P = eval (pt (∅ : Finset ι)) P := by
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd), eval_C, eval_C]

variable {κ : Type*} [Fintype κ]

/-- The ternary test `∏ⱼ (1 - Fⱼ²)`: it is `1` exactly where every `Fⱼ` vanishes. -/
@[expose] noncomputable def test (F : κ → Ternary ι) : Ternary ι :=
  ∏ j, (1 - (F j) ^ 2)

lemma eval_test_zero (F : κ → Ternary ι) (V : Finset ι)
    (h : ¬ ∀ j, eval (pt V) (F j) = 0) : eval (pt V) (test F) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp h
  rw [test, map_prod]
  apply prod_eq_zero (mem_univ j)
  rw [eval_sub, map_one, map_pow]
  exact (by decide : ∀ x : ZMod 3, x ≠ 0 → 1 - x ^ 2 = 0) _ hj

lemma eval_test (F : κ → Ternary ι) (V : Finset ι) :
    eval (pt V) (test F) = 1 ↔ ∀ j, eval (pt V) (F j) = 0 := by
  constructor
  · intro he
    by_contra h
    exact zero_ne_one ((eval_test_zero F V h).symm.trans he)
  · intro h
    rw [test, map_prod]
    exact prod_eq_one fun j _ => by simp [h j]

omit [DecidableEq ι] in
lemma test_degree (F : κ → Ternary ι) (b : κ → ℕ)
    (hb : ∀ j, (F j).totalDegree ≤ b j) : (test F).totalDegree ≤ 2 * ∑ j, b j := by
  rw [test, mul_sum]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ => ?_)
  have := hb j
  total_degree

/-- The common Boolean zero set on the coordinates of S consists of the origin. -/
@[expose] def Joint (S : Finset ι) (q : Binary ι) (F : κ → Ternary ι) : Prop :=
  ∀ V ⊆ S, (eval (pt V) q = 0 ∧ ∀ j, eval (pt V) (F j) = 0) ↔ V = ∅

variable {S A : Finset ι} {q : MvPolynomial ι (ZMod 2)} {F : κ → MvPolynomial ι (ZMod 3)}

lemma Joint.isolates (h : Joint S q F) : Isolates S q (test F) := by
  obtain ⟨hq, hf⟩ := (h ∅ (empty_subset S)).mpr rfl
  refine ⟨hq, (eval_test F ∅).mpr hf, fun V hv hne he => eval_test_zero F V ?_⟩
  exact fun hz => hne.ne_empty ((h V hv).mp ⟨he, hz⟩)

/-- The binary restriction step: the discrete derivative of `q` in direction `A`, minus one. -/
@[expose] noncomputable def reduce (A : Finset ι) (q : Binary ι) : Binary ι :=
  shift (pt A) q - q - 1

lemma reduce_degree (A : Finset ι) {d : ℕ} (hq : q.totalDegree ≤ d + 1) :
    (reduce A q).totalDegree ≤ d := by
  have : (shift (pt A) q - q).totalDegree ≤ d := (totalDegree_shift_sub_le _ q).trans (by omega)
  unfold reduce
  total_degree

lemma eval_affine {P : MvPolynomial ι R} (hd : P.totalDegree ≤ 1)
    (V : Finset ι) :
    eval (pt V) P = eval (pt (∅ : Finset ι)) P +
      ∑ i ∈ V, (eval (pt {i}) P - eval (pt (∅ : Finset ι)) P) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    have h := eval_const ((totalDegree_shift_sub_le (pt {i}) P).trans (by omega)) V
    rw [eval_diff (disjoint_singleton_left.mpr hi), eval_diff (disjoint_empty_right _),
      union_empty, singleton_union] at h
    rw [sum_insert hi]
    linear_combination h + ih

open scoped symmDiff in
lemma flip_eval (W V : Finset ι) (Z : Ternary ι) :
    eval (pt V) (aeval (fun i => if i ∈ W then 1 - X i else X i : ι → Ternary ι) Z) =
      eval (pt (V ∆ W)) Z := by
  rw [← aeval_eq_eval, comp_aeval_apply
    (f := (fun i => if i ∈ W then 1 - X i else X i : ι → Ternary ι)) (aeval (pt V))]
  simp only [aeval_eq_eval]
  congr 2
  funext i
  by_cases hv : i ∈ V <;> by_cases hw : i ∈ W <;>
    simp [pt, bitVal, mem_symmDiff, hv, hw]

lemma components {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d)
    (hW : ∀ V : Finset ι, V ≠ ∅ →
      eval (fun i => if i ∈ V then (1 : ZMod 6) else 0) P ≠ eval (fun _ => (0 : ZMod 6)) P)
    (S : Finset ι) :
    ∃ (q : Binary ι) (F : Unit → Ternary ι),
      Joint S q F ∧ q.totalDegree ≤ d ∧ (∀ j, (F j).totalDegree ≤ d) ∧
        (∀ V, eval (pt V) q = (ZMod.cast (eval (pt V) P) : ZMod 2) -
          ZMod.cast (eval (fun _ => 0) P)) ∧
        ∀ V, eval (pt V) (F ()) = (ZMod.cast (eval (pt V) P) : ZMod 3) -
          ZMod.cast (eval (fun _ => 0) P) := by
  have hd := (totalDegree_sub_C_le P (eval (fun _ => 0) P)).trans hdeg
  obtain ⟨h, hq, hf⟩ := weakOR_mod6_components _ (oneSided_of_weak P hW)
  refine ⟨_, fun _ => _, ?_, hq.trans hd, fun _ => hf.trans hd, ?_, ?_⟩
  · intro V _
    simpa using h V
  all_goals
    intro V
    rw [eval_map_castHom, eval_sub, eval_C, map_sub, ZMod.castHom_apply, ZMod.castHom_apply]

/-- A degree-D indicator cannot isolate the origin on D+1 inputs. -/
lemma indicator_bound [Nontrivial R] {Z : MvPolynomial ι R} {D : ℕ}
    (hd : Z.totalDegree ≤ D) (h0 : eval (pt (∅ : Finset ι)) Z = 1)
    (hz : ∀ V ⊆ S, V.Nonempty → eval (pt V) Z = 0) : S.card ≤ D := by
  by_contra! h
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq h
  have he := eval_on_layer hd U hc le_rfl h0 (fun V hv hn _ => hz V (hv.trans hu) hn)
  rw [hz U hu (card_pos.mp (by omega)), Nat.choose_self, Nat.cast_one, mul_one] at he
  exact (isUnit_neg_one.pow D).ne_zero he.symm

lemma pivot {D : ℕ} (h : Joint S q F) (hd : (test F).totalDegree ≤ D)
    (hs : D < S.card) :
    ∃ A ⊆ S, A.Nonempty ∧ A.card ≤ D + 1 ∧ ∀ j, eval (pt A) (F j) = 0 := by
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq hs
  by_contra hn
  have hle : U.card ≤ D := by
    refine indicator_bound hd h.isolates.2.1 fun V hv hne => eval_test_zero F V ?_
    exact fun he => hn ⟨V, hv.trans hu, hne, (card_le_card hv).trans hc.le, he⟩
  omega

/-- Below degree p^a the upper argument of a binomial coefficient is periodic
modulo p with period p^a. -/
lemma choose_period {p s a : ℕ} (hp : p.Prime) (hs : s < p ^ a) (x y : ℕ) :
    ((x + y * p ^ a).choose s : ZMod p) = x.choose s := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.succ_mul, ← add_assoc, Nat.add_choose_eq, Nat.cast_sum,
      sum_eq_single_of_mem (s, 0) (mem_antidiagonal.mpr (Nat.add_zero s))]
    · simpa using ih
    rintro ⟨i, j⟩ hij hne
    simp only [mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij hne
    have hd := hp.dvd_choose_pow (k := j) (n := a) (by omega) (by omega)
    rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero]

end Cslib.Circuits.Boolean.Mod6.Internal
