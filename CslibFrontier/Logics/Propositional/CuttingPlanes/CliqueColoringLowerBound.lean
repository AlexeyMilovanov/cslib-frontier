/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring

/-!
# Unrestricted-Weight Cutting Planes Exponential Lower Bound on Clique–Coloring

Steps toward **Pudlák's unrestricted-weight monotone real-circuit interpolation theorem** and
**exponential cutting planes lower bound for clique–coloring** [Pudlak1997] (see also
[Krajicek1997]), proved directly on canonical `Cslib.Logic.PL.CuttingPlanes` refutations of
`Cslib.Logic.PL.CNF.cliqueColoring`. They are not the cited results: the interpolation step assumes
that every inequality of `ΓA` depends on at most one shared variable (Pudlák's interpolation allows
arbitrary nonnegative combinations of shared variables), and the lower bound holds along the sparse
vertex-count schedule `rpN t` with exponent `(n / log² n) ^ (1 / 8)` rather than for all large `n`
with Pudlák's exponent `(n / log n) ^ (1 / 3)`. The cited endpoints remain open in #12269.

1. **Unit-shared monotone integer interpolation (`IsProof.exists_monRealDAG_int_of_unitShared`):**
   every canonical `CuttingPlanes.IsProof` refutation `ls` of `ΓA(x, y) ∪ ΓB(x, z)` with arbitrary
   unbounded integer coefficients—where each inequality of `ΓA` has nonnegative shared coefficients
   supported on at most one shared variable—compiles line-by-line into a `MonRealDAG m ℤ` of size at
   most `ls.length` separating `ΓA`-extendible inputs (`0 ≤ D.eval u`) from `ΓB`-extendible inputs
   (`¬ 0 ≤ D.eval v`). Addition compiles to `(· + ·)`, nonnegative scaling to `(c * ·)`, and
   Chvátal–Gomory rounded division to monotone floor division `(· / c)`.
2. **Unconditional exponential lower bound (`two_pow_le_of_refutableInSize_cliqueColoring`):**
   combining `IsProof.exists_monRealDAG_int_of_unitShared` with
   `monRealDAG_clique_coloring_exp_lb` and `MonRealDAG.binCount_le_size` shows that for every
   `t ≥ 1`, every canonical cutting planes refutation of
   `(CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs`—regardless of coefficient
   magnitude—has at least `2 ^ (2 * rpR t)` lines.
3. **No polynomial refutation bound
   (`not_exists_polynomiallyBounded_refutableInSize_cliqueColoring`):** no `PolynomiallyBounded`
   function of `edgeCount (rpN t)` bounds the cutting planes refutation size of
   `CNF.cliqueColoring`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monRealDAG_int_of_unitShared`: unrestricted-weight
  monotone integer-circuit interpolation when each `ΓA` inequality has at most one shared variable,
  a step after [Pudlak1997].
* `Cslib.Logic.PL.CuttingPlanes.two_pow_le_of_refutableInSize_cliqueColoring`: exponential line
  lower bound along `rpN t` for unrestricted-weight cutting planes on `CNF.cliqueColoring`, a step
  after [Pudlak1997], [Krajicek1997].
* `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_refutableInSize_cliqueColoring`:
  no polynomial refutation-size bound along `rpN t`, a step after the same results.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique

/-! ### Unrestricted-Weight Monotone Integer Interpolation -/

section Interpolation

variable {m : ℕ} {Y Z : Type*}

private noncomputable def negLhsY (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (q : Y → Bool) : ℤ :=
  -I.lhs (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)))

private noncomputable def negLhsXZ (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (r : Z → Bool) : ℤ :=
  -I.lhs (Sum.elim z (Sum.elim (fun _ => false) r))

private theorem lhs_false {V : Type*} (I : Ineq V) : I.lhs (fun _ => false) = 0 := by
  simp [Ineq.lhs_eq_finsuppSum]

private theorem lhs_sum_elim_split {X W : Type*} (E : Ineq (X ⊕ W))
    (u : X → Bool) (q : W → Bool) :
    E.lhs (Sum.elim u q) =
      E.lhs (Sum.elim u (fun _ => false)) + E.lhs (Sum.elim (fun _ => false) q) := by
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem lhs_sum_elim_false_of_zero {X W : Type*} {E : Ineq (X ⊕ W)}
    (hzero : ∀ i, E.coeff (.inl i) = 0) (u : X → Bool) :
    E.lhs (Sum.elim u (fun _ => false)) = 0 := by
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  cases v with
  | inl i => simp [hzero i]
  | inr y => simp

private theorem lhs_sum_elim_false_of_unit {X W : Type*} {E : Ineq (X ⊕ W)} {i₀ : X}
    (hunit : ∀ i₁ i₂, E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    (hi₀ : E.coeff (.inl i₀) ≠ 0) (u : X → Bool) :
    E.lhs (Sum.elim u (fun _ => false)) = E.coeff (.inl i₀) * (u i₀).toInt := by
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  rw [Finset.sum_eq_single (.inl i₀)]
  · simp
  · intro v hv hne
    cases v with
    | inl j =>
      have hj : E.coeff (.inl j) ≠ 0 := Finsupp.mem_support_iff.1 hv
      exact absurd (congrArg Sum.inl (hunit j i₀ hj hi₀)) hne
    | inr y => simp
  · exact fun hnot => absurd (Finsupp.mem_support_iff.2 hi₀) hnot

private theorem negLhsY_add (I J : Ineq (Fin m ⊕ (Y ⊕ Z))) (q : Y → Bool) :
    negLhsY (I + J) q = negLhsY I q + negLhsY J q := by
  simp only [negLhsY, Ineq.lhs_add, neg_add]

private theorem negLhsXZ_add (I J : Ineq (Fin m ⊕ (Y ⊕ Z))) (z : Fin m → Bool) (r : Z → Bool) :
    negLhsXZ (I + J) z r = negLhsXZ I z r + negLhsXZ J z r := by
  simp only [negLhsXZ, Ineq.lhs_add, neg_add]

private theorem negLhsY_nsmul (c : ℕ) (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (q : Y → Bool) :
    negLhsY (c • I) q = (c : ℤ) * negLhsY I q := by
  simp only [negLhsY, Ineq.lhs_nsmul, mul_neg]

private theorem negLhsXZ_nsmul (c : ℕ) (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (r : Z → Bool) :
    negLhsXZ (c • I) z r = (c : ℤ) * negLhsXZ I z r := by
  simp only [negLhsXZ, Ineq.lhs_nsmul, mul_neg]

private theorem negLhsY_div {I : Ineq (Fin m ⊕ (Y ⊕ Z))} {c : ℕ}
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (q : Y → Bool) :
    negLhsY I q = (c : ℤ) * negLhsY (I.div c) q := by
  rw [negLhsY, negLhsY, Ineq.lhs_of_coeff_eq_smul _ (Ineq.smul_coeff_div hdvd).symm, mul_neg]

private theorem negLhsXZ_div {I : Ineq (Fin m ⊕ (Y ⊕ Z))} {c : ℕ}
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (z : Fin m → Bool) (r : Z → Bool) :
    negLhsXZ I z r = (c : ℤ) * negLhsXZ (I.div c) z r := by
  rw [negLhsXZ, negLhsXZ, Ineq.lhs_of_coeff_eq_smul _ (Ineq.smul_coeff_div hdvd).symm, mul_neg]

private theorem exists_getElem_reverse_of_mem {α : Type*} {ls : List α} {x : α} (hx : x ∈ ls) :
    ∃ i : Fin ls.length,
      ls.reverse[i.val]'(ls.length_reverse.symm ▸ i.isLt) = x := by
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.mem_reverse.mpr hx)
  exact ⟨⟨idx, by rwa [List.length_reverse] at hidx⟩, heq⟩

private def WireInterpolates
    (ΓA : Set (Ineq (Fin m ⊕ Y))) (ΓB : Set (Ineq (Fin m ⊕ Z)))
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (D : MonRealDAG m ℤ) (t : Fin D.size) : Prop :=
  (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → negLhsY I q ≤ D.evalWire u t) ∧
  (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → D.evalWire v t + negLhsXZ I v r ≤ -I.bound)

private def PrefixInterpolates
    (ΓA : Set (Ineq (Fin m ⊕ Y))) (ΓB : Set (Ineq (Fin m ⊕ Z)))
    (ls : List (Ineq (Fin m ⊕ (Y ⊕ Z))))
    (gates : (t : Fin ls.length) → MonRealGate m ℤ t.val) : Prop :=
  ∀ (D : MonRealDAG m ℤ) (k : ℕ) (hk₁ : k ≤ ls.length) (hk₂ : k ≤ D.size),
    (∀ t : Fin k, D.gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk₂⟩ =
      gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk₁⟩) →
    ∀ t : Fin k,
      WireInterpolates ΓA ΓB
        (ls.reverse[t.val]'(ls.length_reverse.symm ▸ Nat.lt_of_lt_of_le t.isLt hk₁))
        D ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk₂⟩

private def snocGate {n : ℕ}
    (gates : (t : Fin n) → MonRealGate m ℤ t.val) (g : MonRealGate m ℤ n) :
    (t : Fin (n + 1)) → MonRealGate m ℤ t.val :=
  fun t =>
    if h : t.val < n then gates ⟨t.val, h⟩
    else (show n = t.val by omega) ▸ g

private theorem prefixInterpolates_cons
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀)
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (g : MonRealGate m ℤ ls₀.length)
    (hg : ∀ (D : MonRealDAG m ℤ) (hsz : ls₀.length < D.size),
      (∀ t : Fin ls₀.length,
        WireInterpolates ΓA ΓB
          (ls₀.reverse[t.val]'(ls₀.length_reverse.symm ▸ t.isLt))
          D ⟨t.val, Nat.lt_trans t.isLt hsz⟩) →
      D.gates ⟨ls₀.length, hsz⟩ = g →
      WireInterpolates ΓA ΓB I D ⟨ls₀.length, hsz⟩) :
    PrefixInterpolates ΓA ΓB (I :: ls₀) (snocGate gates₀ g) := by
  intro D k hk₁ hk₂ hagree t
  have ht₁ : t.val < (I :: ls₀).length := Nat.lt_of_lt_of_le t.isLt hk₁
  by_cases hlt : t.val < ls₀.length
  · have hprev : (I :: ls₀).reverse[t.val]'((I :: ls₀).length_reverse.symm ▸ ht₁) =
        ls₀.reverse[t.val]'(ls₀.length_reverse.symm ▸ hlt) := by
      simp only [List.reverse_cons]
      exact List.getElem_append_left (ls₀.length_reverse.symm ▸ hlt)
    rw [hprev]
    refine h₀ D (min k ls₀.length) (Nat.min_le_right _ _) ((Nat.min_le_left _ _).trans hk₂)
      (fun s => ?_) ⟨t.val, Nat.lt_min.2 ⟨t.isLt, hlt⟩⟩
    have hslt : s.val < ls₀.length := Nat.lt_of_lt_of_le s.isLt (Nat.min_le_right _ _)
    have hsk : s.val < k := Nat.lt_of_lt_of_le s.isLt (Nat.min_le_left _ _)
    simpa only [snocGate, dite_eq_left hslt] using hagree ⟨s.val, hsk⟩
  · have hteq : t.val = ls₀.length := by
      simp only [List.length_cons] at ht₁
      omega
    have hsz : ls₀.length < D.size := by
      have : t.val < D.size := Nat.lt_of_lt_of_le t.isLt hk₂
      omega
    have hk_gt : ls₀.length < k := by omega
    have hlast : (I :: ls₀).reverse[t.val]'((I :: ls₀).length_reverse.symm ▸ ht₁) = I := by
      simp only [hteq, List.reverse_cons]
      rw [List.getElem_append_right (by rw [List.length_reverse])]
      simp [List.length_reverse]
    have hprev := h₀ D ls₀.length le_rfl hsz.le fun s => by
      simpa only [snocGate, dite_eq_left s.isLt] using hagree ⟨s.val, Nat.lt_trans s.isLt hk_gt⟩
    have hgate : D.gates ⟨ls₀.length, hsz⟩ = g := by
      simpa only [snocGate, Nat.lt_irrefl, ↓reduceDIte] using hagree ⟨ls₀.length, hk_gt⟩
    have hfin : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hk₂⟩ : Fin D.size) = ⟨ls₀.length, hsz⟩ :=
      Fin.ext hteq
    rw [hlast, hfin]
    exact hg D hsz hprev hgate

private theorem prefixInterpolates_hyp_left
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀)
    {E : Ineq (Fin m ⊕ Y)} (hE : E ∈ ΓA)
    (hpos : ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ i₁ i₂ : Fin m, E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ gates, PrefixInterpolates ΓA ΓB (E.relabel (Sum.map id Sum.inl) :: ls₀) gates := by
  have hLhsY : ∀ q : Y → Bool,
      negLhsY (E.relabel (Sum.map id Sum.inl) : Ineq (Fin m ⊕ (Y ⊕ Z))) q =
        -E.lhs (Sum.elim (fun _ => false) q) := fun q => by
    simp only [negLhsY, Ineq.lhs_relabel]
    congr 2
    funext x
    cases x <;> rfl
  have hLhsXZ : ∀ (z : Fin m → Bool) (r : Z → Bool),
      negLhsXZ (E.relabel (Sum.map id Sum.inl) : Ineq (Fin m ⊕ (Y ⊕ Z))) z r =
        -E.lhs (Sum.elim z (fun _ => false)) := fun z r => by
    simp only [negLhsXZ, Ineq.lhs_relabel]
    congr 2
    funext x
    cases x <;> rfl
  by_cases hex : ∃ i₀ : Fin m, E.coeff (.inl i₀) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hge0 : 0 ≤ E.coeff (.inl i₀) := hpos i₀
    refine ⟨_, prefixInterpolates_cons h₀ _
      (.var i₀ (-E.bound) (-E.bound + E.coeff (.inl i₀)) (by omega)) fun D hsz _ hgate => ?_⟩
    refine ⟨fun u q hq => ?_, fun v r _ => ?_⟩
    · rw [D.evalWire_var u _ _ _ _ _ hgate, hLhsY]
      have hsat : E.bound ≤ E.lhs (Sum.elim u q) := hq E hE
      rw [lhs_sum_elim_split, lhs_sum_elim_false_of_unit hunit hi₀] at hsat
      cases hu : u i₀ <;> simp only [hu, Bool.toInt_false, Bool.toInt_true, mul_zero,
        mul_one, Bool.false_eq_true, ↓reduceIte] at hsat ⊢ <;> omega
    · rw [D.evalWire_var v _ _ _ _ _ hgate, hLhsXZ, Ineq.bound_relabel,
        lhs_sum_elim_false_of_unit hunit hi₀]
      cases v i₀ <;> simp only [Bool.toInt_false, Bool.toInt_true, mul_zero,
        mul_one, Bool.false_eq_true, ↓reduceIte] <;> omega
  · push Not at hex
    refine ⟨_, prefixInterpolates_cons h₀ _ (.const (-E.bound)) fun D hsz _ hgate => ?_⟩
    refine ⟨fun u q hq => ?_, fun v r _ => ?_⟩
    · rw [D.evalWire_const u _ _ hgate, hLhsY]
      have hsat : E.bound ≤ E.lhs (Sum.elim u q) := hq E hE
      rw [lhs_sum_elim_split, lhs_sum_elim_false_of_zero hex, zero_add] at hsat
      omega
    · rw [D.evalWire_const v _ _ hgate, hLhsXZ, Ineq.bound_relabel,
        lhs_sum_elim_false_of_zero hex]
      omega

private theorem prefixInterpolates_hyp_right
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀)
    {F : Ineq (Fin m ⊕ Z)} (hF : F ∈ ΓB) :
    ∃ gates, PrefixInterpolates ΓA ΓB (F.relabel (Sum.map id Sum.inr) :: ls₀) gates := by
  refine ⟨_, prefixInterpolates_cons h₀ _ (.const 0) fun D hsz _ hgate => ?_⟩
  refine ⟨fun u q _ => ?_, fun v r hr => ?_⟩
  · rw [D.evalWire_const u _ _ hgate, negLhsY, Ineq.lhs_relabel]
    have hcomp : Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)) ∘
        Sum.map id Sum.inr = fun _ : Fin m ⊕ Z => false := by
      funext x
      cases x <;> rfl
    rw [hcomp, lhs_false, neg_zero]
  · rw [D.evalWire_const v _ _ hgate, negLhsXZ, Ineq.lhs_relabel, Ineq.bound_relabel]
    have hcomp : Sum.elim v (Sum.elim (fun _ : Y => false) r) ∘ Sum.map id Sum.inr =
        Sum.elim v r := by
      funext x
      cases x <;> rfl
    rw [hcomp]
    have hsat : F.bound ≤ F.lhs (Sum.elim v r) := hr F hF
    omega

private theorem prefixInterpolates_nonneg
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀) (v : Fin m ⊕ (Y ⊕ Z)) :
    ∃ gates, PrefixInterpolates ΓA ΓB (Ineq.nonneg v :: ls₀) gates := by
  refine ⟨_, prefixInterpolates_cons h₀ _ (.const 0) fun D hsz _ hgate => ?_⟩
  refine ⟨fun u q _ => ?_, fun v' r _ => ?_⟩
  · rw [D.evalWire_const u _ _ hgate, negLhsY, Ineq.lhs_nonneg]
    cases Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)) v <;> decide
  · rw [D.evalWire_const v' _ _ hgate, Ineq.bound_nonneg, negLhsXZ, Ineq.lhs_nonneg]
    cases Sum.elim v' (Sum.elim (fun _ => false) r) v <;> decide

private theorem prefixInterpolates_leOne
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀) (v : Fin m ⊕ (Y ⊕ Z)) :
    ∃ gates, PrefixInterpolates ΓA ΓB (Ineq.leOne v :: ls₀) gates := by
  let cval : ℤ := match v with | .inr (.inl _) => 1 | _ => 0
  refine ⟨_, prefixInterpolates_cons h₀ _ (.const cval) fun D hsz _ hgate => ?_⟩
  refine ⟨fun u q _ => ?_, fun v' r _ => ?_⟩
  · rw [D.evalWire_const u _ _ hgate, negLhsY, Ineq.lhs_leOne, neg_neg]
    rcases v with i | (y₀ | w₀)
    · simp [cval]
    · simp only [Sum.elim_inr, Sum.elim_inl, cval]
      cases q y₀ <;> decide
    · simp [cval]
  · rw [D.evalWire_const v' _ _ hgate, Ineq.bound_leOne, negLhsXZ, Ineq.lhs_leOne, neg_neg]
    rcases v with i₀ | (y₀ | w₀)
    · simp only [Sum.elim_inl, cval]
      cases v' i₀ <;> decide
    · simp [cval]
    · simp only [Sum.elim_inr, cval]
      cases r w₀ <;> decide

private theorem prefixInterpolates_add
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀)
    {I J : Ineq (Fin m ⊕ (Y ⊕ Z))} (hI : I ∈ ls₀) (hJ : J ∈ ls₀) :
    ∃ gates, PrefixInterpolates ΓA ΓB ((I + J) :: ls₀) gates := by
  obtain ⟨i, hi⟩ := exists_getElem_reverse_of_mem hI
  obtain ⟨j, hj⟩ := exists_getElem_reverse_of_mem hJ
  refine ⟨_, prefixInterpolates_cons h₀ (I + J)
    (.bin i j (· + ·) fun _ _ _ _ ha hb => add_le_add ha hb) fun D hsz hprev hgate => ?_⟩
  obtain ⟨hLi, hRi⟩ := hi ▸ hprev i
  obtain ⟨hLj, hRj⟩ := hj ▸ hprev j
  refine ⟨fun u q hq => ?_, fun v r hr => ?_⟩
  · rw [D.evalWire_bin u _ _ _ _ _ hgate, negLhsY_add]
    exact add_le_add (hLi u q hq) (hLj u q hq)
  · rw [D.evalWire_bin v _ _ _ _ _ hgate, negLhsXZ_add, Ineq.bound_add]
    have h1 := hRi v r hr
    have h2 := hRj v r hr
    omega

private theorem prefixInterpolates_smul
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀)
    {I : Ineq (Fin m ⊕ (Y ⊕ Z))} (c : ℕ) (hI : I ∈ ls₀) :
    ∃ gates, PrefixInterpolates ΓA ΓB ((c • I) :: ls₀) gates := by
  obtain ⟨i, hi⟩ := exists_getElem_reverse_of_mem hI
  refine ⟨_, prefixInterpolates_cons h₀ (c • I)
    (.unary i (fun a => (c : ℤ) * a)
      fun _ _ ha => Int.mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg c))
    fun D hsz hprev hgate => ?_⟩
  obtain ⟨hLi, hRi⟩ := hi ▸ hprev i
  refine ⟨fun u q hq => ?_, fun v r hr => ?_⟩
  · rw [D.evalWire_unary u _ _ _ _ hgate, negLhsY_nsmul]
    exact Int.mul_le_mul_of_nonneg_left (hLi u q hq) (Int.natCast_nonneg c)
  · rw [D.evalWire_unary v _ _ _ _ hgate, negLhsXZ_nsmul, Ineq.bound_nsmul, nsmul_eq_mul,
      ← mul_add, ← mul_neg]
    exact Int.mul_le_mul_of_nonneg_left (hRi v r hr) (Int.natCast_nonneg c)

private theorem prefixInterpolates_div
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls₀ : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    {gates₀ : (t : Fin ls₀.length) → MonRealGate m ℤ t.val}
    (h₀ : PrefixInterpolates ΓA ΓB ls₀ gates₀)
    {I : Ineq (Fin m ⊕ (Y ⊕ Z))} {c : ℕ} (hc : 0 < c)
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (hI : I ∈ ls₀) :
    ∃ gates, PrefixInterpolates ΓA ΓB (I.div c :: ls₀) gates := by
  obtain ⟨i, hi⟩ := exists_getElem_reverse_of_mem hI
  have hc_pos : (0 : ℤ) < c := Int.natCast_pos.2 hc
  refine ⟨_, prefixInterpolates_cons h₀ (I.div c)
    (.unary i (fun a => a / (c : ℤ)) fun _ _ ha => Int.ediv_le_ediv hc_pos ha)
    fun D hsz hprev hgate => ?_⟩
  obtain ⟨hLi, hRi⟩ := hi ▸ hprev i
  refine ⟨fun u q hq => ?_, fun v r hr => ?_⟩
  · rw [D.evalWire_unary u _ _ _ _ hgate]
    have h1 := hLi u q hq
    rw [negLhsY_div hdvd q, mul_comm] at h1
    exact (Int.le_ediv_iff_mul_le hc_pos).2 h1
  · rw [D.evalWire_unary v _ _ _ _ hgate, Ineq.bound_div, neg_neg]
    have h2 := hRi v r hr
    rw [negLhsXZ_div hdvd v r] at h2
    have h3 : (D.evalWire v ⟨i.val, Nat.lt_trans i.isLt hsz⟩ +
        (c : ℤ) * negLhsXZ (I.div c) v r) / (c : ℤ) ≤ (-I.bound) / (c : ℤ) :=
      Int.ediv_le_ediv hc_pos h2
    rwa [Int.add_mul_ediv_left _ _ hc_pos.ne'] at h3

private theorem prefixInterpolates_of_isProof
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ gates, PrefixInterpolates ΓA ΓB ls gates := by
  induction h with
  | nil =>
    exact ⟨fun t => t.elim0,
      fun _ _ hk₁ _ _ t => absurd (Nat.lt_of_lt_of_le t.isLt hk₁) (Nat.not_lt_zero _)⟩
  | hyp _ hI ih =>
    obtain ⟨gates₀, h₀⟩ := ih
    rcases hI with ⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩
    · exact prefixInterpolates_hyp_left h₀ hE (hpos E hE) (hunit E hE)
    · exact prefixInterpolates_hyp_right h₀ hF
  | nonneg _ v ih =>
    obtain ⟨gates₀, h₀⟩ := ih
    exact prefixInterpolates_nonneg h₀ v
  | leOne _ v ih =>
    obtain ⟨gates₀, h₀⟩ := ih
    exact prefixInterpolates_leOne h₀ v
  | add _ hI hJ ih =>
    obtain ⟨gates₀, h₀⟩ := ih
    exact prefixInterpolates_add h₀ hI hJ
  | smul _ c _ hI ih =>
    obtain ⟨gates₀, h₀⟩ := ih
    exact prefixInterpolates_smul h₀ c hI
  | div _ c hc hdvd hI ih =>
    obtain ⟨gates₀, h₀⟩ := ih
    exact prefixInterpolates_div h₀ hc hdvd hI

/-- **Unit-shared monotone integer-circuit interpolation for canonical
`Cslib.Logic.PL.CuttingPlanes.IsProof`**, a step after [Pudlak1997] and not Pudlák's
interpolation theorem: Pudlák allows arbitrary nonnegative combinations of shared variables in
`ΓA`, while this step assumes `hunit` (the faithful statement is tracked in #12269). Given any
canonical cutting planes refutation `ls` of `ΓA(x, y) ∪ ΓB(x, z)` with arbitrary unbounded integer
coefficients where every inequality of `ΓA` has nonnegative shared coefficients (`hpos`) supported
on at most one shared variable (`hunit`), there is a `MonRealDAG m ℤ` of size at most `ls.length`
separating `ΓA`-extendible assignments (`0 ≤ D.eval u`) from `ΓB`-extendible assignments
(`¬ 0 ≤ D.eval v`). -/
public theorem IsProof.exists_monRealDAG_int_of_unitShared
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : Ineq.contra ∈ ls)
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ D : MonRealDAG m ℤ,
      D.size ≤ ls.length ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → 0 ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → ¬ 0 ≤ D.eval v) := by
  obtain ⟨gates, hgates⟩ := prefixInterpolates_of_isProof h hpos hunit
  obtain ⟨t₀, ht₀⟩ := exists_getElem_reverse_of_mem hc
  let D : MonRealDAG m ℤ :=
    { size := t₀.val + 1
      hPos := Nat.zero_lt_succ _
      gates := fun t => gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.succ_le_of_lt t₀.isLt)⟩ }
  have hwire := hgates D (t₀.val + 1) (Nat.succ_le_of_lt t₀.isLt) le_rfl
    (fun _ => rfl) ⟨t₀.val, Nat.lt_succ_self _⟩
  rw [ht₀] at hwire
  have heval : ∀ x, D.eval x = D.evalWire x ⟨t₀.val, Nat.lt_succ_self _⟩ := fun _ => rfl
  refine ⟨D, Nat.succ_le_of_lt t₀.isLt, fun u q hq => ?_, fun v r hr => ?_⟩
  · have h1 : negLhsY Ineq.contra q ≤ D.evalWire u ⟨t₀.val, Nat.lt_succ_self _⟩ := hwire.1 u q hq
    rw [heval u]
    simpa only [negLhsY, Ineq.lhs_contra, neg_zero] using h1
  · have h2 : D.evalWire v ⟨t₀.val, Nat.lt_succ_self _⟩ + negLhsXZ Ineq.contra v r ≤
        -(Ineq.contra : Ineq (Fin m ⊕ (Y ⊕ Z))).bound := hwire.2 v r hr
    rw [heval v]
    rw [negLhsXZ, Ineq.lhs_contra, neg_zero, add_zero, Ineq.bound_contra] at h2
    omega

end Interpolation

/-! ### Exponential Lower Bounds on `CNF.cliqueColoring` -/

private theorem exists_monRealDAG_of_refutableInSize_cliqueColoring {n k r s : ℕ}
    (h : RefutableInSize (CNF.cliqueColoring n k r).toIneqs s) :
    ∃ D : MonRealDAG (edgeCount n) ℤ,
      D.size ≤ s ∧
      (∀ x, clique n k x = true → (0 : ℤ) ≤ D.eval x) ∧
      (∀ x, (graph x).Colorable r → ¬ (0 : ℤ) ≤ D.eval x) := by
  rcases h with ⟨ls, hls, hc, hlen⟩
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at hls
  obtain ⟨hpos, hunit⟩ := CNF.clique_toIneqs_unit_monotone n k
  obtain ⟨D, hDsz, hLeft, hRight⟩ := hls.exists_monRealDAG_int_of_unitShared hc hpos hunit
  refine ⟨D, hDsz.trans hlen, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).2 hx
    exact hLeft x q ((CNF.holds_toIneqs_iff (Sum.elim x q) _).2 hq)
  · obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff x).2 hx
    exact hRight x z ((CNF.holds_toIneqs_iff (Sum.elim x z) _).2 hz)

/-- **Unrestricted-weight Cutting Planes exponential lower bound on canonical
`Cslib.Logic.PL.CNF.cliqueColoring` along the schedule `rpN t`**, a step after [Pudlak1997],
[Krajicek1997] and not Pudlák's lower bound: it holds only at the vertex counts `rpN t`, with the
sunflower exponent `(n / log² n) ^ (1 / 8)` instead of Pudlák's `(n / log n) ^ (1 / 3)` for all
large `n` (tracked in #12269). For every `t ≥ 1`, every canonical cutting planes refutation of
`(CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs`—with arbitrary unbounded integer
coefficients—has at least `2 ^ (2 * rpR t)` lines. -/
public theorem two_pow_le_of_refutableInSize_cliqueColoring {t s : ℕ} (ht : 1 ≤ t)
    (h : RefutableInSize (CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs s) :
    2 ^ (2 * rpR t) ≤ s := by
  obtain ⟨D, hDsz, hLeft, hRight⟩ := exists_monRealDAG_of_refutableInSize_cliqueColoring h
  exact (monRealDAG_clique_coloring_exp_lb ht D 0 hLeft hRight).trans
    (D.binCount_le_size.trans hDsz)

/-- **No polynomial upper bound for unrestricted-weight Cutting Planes on `CNF.cliqueColoring`
along `rpN t`**, a step after [Pudlak1997], [Krajicek1997] (see
`two_pow_le_of_refutableInSize_cliqueColoring`; tracked in #12269). No `PolynomiallyBounded`
function `f` of `edgeCount (rpN t)` bounds the cutting planes refutation size of
`CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)`. -/
public theorem not_exists_polynomiallyBounded_refutableInSize_cliqueColoring :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ t ≥ 1,
      RefutableInSize (CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs
        (f (edgeCount (rpN t))) := by
  rintro ⟨f, hf, href⟩
  refine not_exists_polynomiallyBounded_monRealDAG_cliqueColoring ⟨f, hf, fun t ht => ?_⟩
  obtain ⟨D, hDsz, hLeft, hRight⟩ :=
    exists_monRealDAG_of_refutableInSize_cliqueColoring (href t ht)
  exact ⟨ℤ, inferInstance, D, 0, D.binCount_le_size.trans hDsz, hLeft, hRight⟩

end Cslib.Logic.PL.CuttingPlanes
