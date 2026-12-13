/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Communication.DenseRestriction
public import CslibFrontier.Probability.Product
import CslibFrontier.Computability.Circuit.Boolean.AuxiliaryFormula
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Predicting `g` from a protocol for a dense restriction

[ChukhinKulikovMihajlinSmal2026], Lemma 6.2 (printed pp. 13–15; PDF pp. 14–16). Let `ν` be a
distribution on `{0, 1}ⁿ`, and let `ρ` be the density of a set `X` of `m`-row matrices under the
product `νᵐ` (`density`). If `R_g(X)` has a protocol of depth `d`, then some formula of
`binaryCost` depth at most `d + 1` predicts `g` under `ν` (`accuracy`) with accuracy at least
`1/2 + (2ᵐ ρ - 1) / (2 (2ᵐ - 1))` (`exists_accuracy_ge`).

The proof follows the source. Take the formula `φ(Z, p)` of Lemma 6.1 (`exists_auxFormula`). For
a set `U` of row-value vectors, given by its indicator, `Φ_U(Z) = φ(Z, 1_U) ∧ ¬φ(Z, 1_{Uᶜ})`
equals `1[gᵐ(Z) ∈ U]` on `X`. Monotonicity in the auxiliary variables gives
`Φ_U + Φ_V ≤ Φ_{U ∪ V}` for disjoint `U`, `V` everywhere. Let `C_r(Z)` be the vectors that agree
with `g` on the first `r` rows of `Z`, and `M_r = E[Φ_{C_r(Z)}(Z)]`. Fixing all rows but row `r`
(`Probability.PMF.sum_pi_mul_update`), the formulas `h_b` that claim the correct first `r` values
and `b` on row `r` mix into a predictor of accuracy `1/2 + E[h_{g(x)}] - E[h₀ + h₁]/2`. So if
every formula of depth `d + 1` has accuracy at most `1/2 + α`, then `M_{r+1} ≤ M_r / 2 + α`.
Iterating from `M₀ ≤ 1` up to `M_m ≥ ρ` gives `ρ ≤ 2⁻ᵐ + 2α(1 - 2⁻ᵐ)`
(`density_le_of_forall_accuracy_le`). The best formula exists, because only finitely many
functions are computed, and taking `α` to be its advantage proves the lemma.

Formulas have `binaryCost` depth, so negations are free, as the source's "negation can be pushed
to the input literals and constants" requires.

## Main definitions

* `Cslib.Circuits.Boolean.accuracy`: `Pr_{x ∼ ν}[h(x) = g(x)]`.
* `Cslib.Circuits.Boolean.density`: `Pr_{Z ∼ νᵐ}[Z ∈ X]`.

## Main results

* `Cslib.Circuits.Boolean.density_le_of_forall_accuracy_le`: the iterated recursion.
* `Cslib.Circuits.Boolean.exists_accuracy_ge`: Lemma 6.2.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Communication Cslib.BitString Formula Cslib.Probability.PMF

variable {m n : ℕ}

/-- A Boolean value as a real number. -/
private def ind (b : Bool) : ℝ := if b then 1 else 0

private theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

private theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]

/-- The accuracy `Pr_{x ∼ ν}[h(x) = g(x)]` of a formula `h` predicting `g` under `ν`. -/
@[expose] noncomputable def accuracy (ν : PMF (BitString n)) (g : BitString n → Bool)
    (h : Formula signature n) : ℝ :=
  ∑ x, (ν x).toReal * if h.eval interpretation x = g x then 1 else 0

/-- The density `Pr_{Z ∼ νᵐ}[Z ∈ X]` of a set of matrices under the product of `ν` over rows. -/
@[expose] noncomputable def density (ν : PMF (BitString n)) (X : Set (Fin m → BitString n)) : ℝ :=
  open Classical in ∑ Z, ((pi fun _ : Fin m => ν) Z).toReal * if Z ∈ X then 1 else 0

/-- `φ` with row `i` of the matrix read from the input, the other rows fixed to those of `Z`, and
the auxiliary variables fixed to `q`. -/
private noncomputable def specialize (φ : Formula signature (m * n + 2 ^ m))
    (Z : Fin m → BitString n) (i : Fin m) (q : BitString m → Bool) : Formula signature n :=
  φ.bind fun v => Fin.addCases
    (fun a => if (finProdFinEquiv.symm a).1 = i then .input (finProdFinEquiv.symm a).2
      else .const (Z (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2))
    (fun c => .const (q ((equivFin m).symm c))) v

private theorem eval_specialize (φ : Formula signature (m * n + 2 ^ m))
    (Z : Fin m → BitString n) (i : Fin m) (q : BitString m → Bool) (x : BitString n) :
    (specialize φ Z i q).eval interpretation x =
      φ.eval interpretation (auxInput (Function.update Z i x) q) := by
  rw [specialize, eval_bind]
  congr 1
  funext v
  refine Fin.addCases (fun a => ?_) (fun c => ?_) v
  · obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [Fin.addCases_left, Equiv.symm_apply_apply]
    change _ = auxInput _ q (matrixVar k j)
    rw [auxInput_matrixVar]
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  · simp [auxInput]

private theorem depthWith_specialize_le (φ : Formula signature (m * n + 2 ^ m))
    (Z : Fin m → BitString n) (i : Fin m) (q : BitString m → Bool) :
    (specialize φ Z i q).depthWith binaryCost ≤ φ.depthWith binaryCost := by
  rw [specialize]
  simpa using depthWith_bind_le (c := 0) (fun v => by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) v
    · simp only [Fin.addCases_left]
      split_ifs <;> simp
    · simp) φ

/-- The source's `Φ_U(Z) = φ(Z, 1_U) ∧ ¬φ(Z, 1_{Uᶜ})`, for `U` given by its indicator `q`. -/
private def Phi (φ : Formula signature (m * n + 2 ^ m)) (q : BitString m → Bool)
    (Z : Fin m → BitString n) : Bool :=
  φ.eval interpretation (auxInput Z q) && !φ.eval interpretation (auxInput Z fun c => !q c)

variable {g : BitString n → Bool} {φ : Formula signature (m * n + 2 ^ m)}

/-- On `X`, `Φ_U(Z) = 1[gᵐ(Z) ∈ U]`. -/
private theorem Phi_of_mem {X : Set (Fin m → BitString n)}
    (hφ : ∀ Z ∈ X, ∀ q : BitString m → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z))
    {Z : Fin m → BitString n} (hZ : Z ∈ X) (q : BitString m → Bool) :
    Phi φ q Z = q (rowValues g Z) := by
  simp [Phi, hφ Z hZ]

/-- For disjoint `U` and `V`, `Φ_U + Φ_V ≤ Φ_{U ∪ V}`, by monotonicity in the auxiliary
variables. -/
private theorem ind_Phi_add_le
    (hmono : ∀ Z, Monotone fun q : BitString m → Bool => φ.eval interpretation (auxInput Z q))
    (Z : Fin m → BitString n) {q₀ q₁ : BitString m → Bool}
    (hdisj : ∀ c, q₀ c = true → q₁ c = false) :
    ind (Phi φ q₀ Z) + ind (Phi φ q₁ Z) ≤ ind (Phi φ (fun c => q₀ c || q₁ c) Z) := by
  have hphi {q q' : BitString m → Bool} (h : q ≤ q') : Phi φ q Z ≤ Phi φ q' Z := by
    have h₁ := hmono Z h
    have h₂ := hmono Z (a := fun c => !q' c) (b := fun c => !q c) fun c => by
      simpa [Bool.le_iff_imp] using mt (Bool.le_iff_imp.1 (h c))
    cases hq : φ.eval interpretation (auxInput Z q) <;>
      cases hq' : φ.eval interpretation (auxInput Z fun c => !q c) <;>
      simp_all [Phi, Bool.le_iff_imp]
  have h₀ : Phi φ q₀ Z ≤ Phi φ (fun c => q₀ c || q₁ c) Z := hphi fun c => by cases q₀ c <;> simp
  have h₁ : Phi φ q₁ Z ≤ Phi φ (fun c => q₀ c || q₁ c) Z := hphi fun c => by cases q₁ c <;> simp
  have hle := hmono Z (a := q₀) (b := fun c => !q₁ c) fun c => by
    cases hq : q₀ c <;> simp [hdisj c, hq]
  cases hP₀ : Phi φ q₀ Z <;> cases hP₁ : Phi φ q₁ Z <;>
    cases hP : Phi φ (fun c => q₀ c || q₁ c) Z <;> simp_all [ind, Phi, Bool.le_iff_imp]

/-- The vectors `c` agreeing with `g` on the first `r` rows of `Z`: the source's `C_r(Z)`. -/
private def agreeRows (g : BitString n → Bool) (r : ℕ) (Z : Fin m → BitString n) :
    BitString m → Bool :=
  fun c => decide (∀ j : Fin m, j.val < r → c j = g (Z j))

/-- The real expectation of `F` over `Z ∼ νᵐ`. -/
private noncomputable def expect (ν : PMF (BitString n)) (F : (Fin m → BitString n) → ℝ) : ℝ :=
  ∑ Z, ((pi fun _ : Fin m => ν) Z).toReal * F Z

/-- The source's `M_r = E_Z[Φ_{C_r(Z)}(Z)]`. -/
private noncomputable def Mr (ν : PMF (BitString n)) (g : BitString n → Bool)
    (φ : Formula signature (m * n + 2 ^ m)) (r : ℕ) : ℝ :=
  expect ν fun Z => ind (Phi φ (agreeRows g r Z) Z)

/-- The pointwise inequality behind the mixed predictor: when `a₀ + a₁ ≤ p`,
`1 + 2 · a_b - p ≤ 1[a₁ = b] + 1[¬a₀ = b]`. -/
private theorem two_mul_ind_sub_le (a₀ a₁ p b : Bool) (h : ind a₀ + ind a₁ ≤ ind p) :
    1 + 2 * ind (if b then a₁ else a₀) - ind p ≤
      (if a₁ = b then 1 else 0) + (if (!a₀) = b then 1 else 0) := by
  cases a₀ <;> cases a₁ <;> cases p <;> cases b <;> simp [ind] at h ⊢ <;> linarith

/-- **One step of the recursion** (proof of [ChukhinKulikovMihajlinSmal2026], Lemma 6.2):
if every formula of depth at most `D + 1` predicts `g` under `ν` with accuracy at most
`1/2 + α`, then `M_{r+1} ≤ M_r / 2 + α`. Fix all rows but row `r`. The formulas `h_b`, which say
that `φ` claims the correct values on the first `r` rows and `b` on row `r`, mix into a predictor
of accuracy `1/2 + E[h_{g(x)}] - E[h₀ + h₁]/2`. -/
private theorem Mr_succ_le (ν : PMF (BitString n)) {D : ℕ} (hD : φ.depthWith binaryCost ≤ D)
    (hmono : ∀ Z, Monotone fun q : BitString m → Bool => φ.eval interpretation (auxInput Z q))
    {α : ℝ} (hα : ∀ h : Formula signature n, h.depthWith binaryCost ≤ D + 1 →
      accuracy ν g h ≤ 1 / 2 + α) {r : ℕ} (hr : r < m) :
    Mr ν g φ (r + 1) ≤ Mr ν g φ r / 2 + α := by
  set i : Fin m := ⟨r, hr⟩
  unfold Mr expect
  rw [sum_pi_mul_update (fun _ => ν) i (F := fun Z => ind (Phi φ (agreeRows g (r + 1) Z) Z)),
    sum_pi_mul_update (fun _ => ν) i (F := fun Z => ind (Phi φ (agreeRows g r Z) Z))]
  rw [add_comm _ α, div_eq_inv_mul, ← one_div]
  refine sum_le_affine (pi fun _ : Fin m => ν) fun Z => ?_
  set C := agreeRows g r Z
  let q (b : Bool) : BitString m → Bool := fun c => C c && (c i == b)
  have hC (x : BitString n) : agreeRows g r (Function.update Z i x) = C := funext fun c =>
    decide_eq_decide.2 (forall_congr' fun j => imp_congr_right fun hj => by
      rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj))])
  have hC' (x : BitString n) : agreeRows g (r + 1) (Function.update Z i x) = q (g x) := by
    funext c
    rw [show q (g x) c = (agreeRows g r (Function.update Z i x) c && (c i == g x)) by
      rw [hC x], Bool.eq_iff_iff]
    simp only [agreeRows, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and]
    exact and_congr_right fun _ => ⟨fun h => by simpa [i] using h i rfl,
      fun h j hj => by simpa [show j = i from Fin.ext hj] using h⟩
  let hb (b : Bool) : Formula signature n :=
    (specialize φ Z i (q b)).and (specialize φ Z i fun c => !q b c).not
  have hdepth (b : Bool) : (hb b).depthWith binaryCost ≤ D + 1 := by
    simp only [hb, depthWith_and, depthWith_not, binaryCost_and, binaryCost_not, add_zero]
    exact Nat.add_le_add_right (max_le ((depthWith_specialize_le ..).trans hD)
      ((depthWith_specialize_le ..).trans hD)) 1
  have hacc := add_le_add (hα _ (hdepth true)) (hα (hb false).not (by simpa using hdepth false))
  have hq : (fun c => q false c || q true c) = C :=
    funext fun c => by cases hCc : C c <;> cases hci : c i <;> simp [q, hCc, hci]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (two_mul_ind_sub_le _ _ _ (g x)
      (hq ▸ ind_Phi_add_le hmono (Function.update Z i x) fun c => by
        cases hCc : C c <;> cases hci : c i <;> simp [q, hCc, hci]))
      (ENNReal.toReal_nonneg (a := ν x))
  have hgq (x : BitString n) :
      (if g x = true then Phi φ (q true) (Function.update Z i x)
        else Phi φ (q false) (Function.update Z i x)) =
      Phi φ (q (g x)) (Function.update Z i x) := by cases g x <;> rfl
  simp only [hC, hC', hgq, mul_sub, mul_add, mul_one, mul_left_comm _ (2 : ℝ),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal] at hsum ⊢
  simp only [accuracy, hb, eval_and, eval_not, eval_specialize, ← Phi.eq_def] at hacc
  linarith

/-- **The density bound behind Lemma 6.2.** If `R_g(X)` has a protocol of depth `d` and every
formula of depth at most `d + 1` predicts `g` under `ν` with accuracy at most `1/2 + α`, then
`Pr_{νᵐ}[X] ≤ 2⁻ᵐ + 2α(1 - 2⁻ᵐ)`. -/
theorem density_le_of_forall_accuracy_le (ν : PMF (BitString n)) {X : Set (Fin m → BitString n)}
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) {α : ℝ}
    (hα : ∀ h : Formula signature n, h.depthWith binaryCost ≤ p.depth + 1 →
      accuracy ν g h ≤ 1 / 2 + α) :
    density ν X ≤ (1 / 2) ^ m + 2 * α * (1 - (1 / 2) ^ m) := by
  classical
  obtain ⟨φ, hD, hmono, hφ⟩ := exists_auxFormula hp
  -- `M_r ≤ 2⁻ʳ + 2α(1 - 2⁻ʳ)` for `r ≤ m`.
  have hiter : ∀ r ≤ m, Mr ν g φ r ≤ (1 / 2) ^ r + 2 * α * (1 - (1 / 2) ^ r) := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa [Mr, expect] using sum_mul_le (pi fun _ : Fin m => ν) _ 1 fun _ => ind_le_one _
    | succ r ih =>
      intro hr
      have := Mr_succ_le ν hD hmono hα (r := r) (by omega)
      have := ih (by omega)
      rw [pow_succ]
      linarith
  refine (Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans (hiter m le_rfl)
  split_ifs with hZ
  · simp [Phi_of_mem hφ hZ, agreeRows, rowValues, ind]
  · exact ind_nonneg _

/-- **[ChukhinKulikovMihajlinSmal2026], Lemma 6.2.** Let `m ≥ 1`, let `ν` be a distribution on
`{0, 1}ⁿ`, and let `ρ` be the density of `X` under `νᵐ`. If `R_g(X)` has a protocol of depth `d`,
then some formula `h` of `binaryCost` depth at most `d + 1` predicts `g` under `ν` with accuracy
at least `1/2 + (2ᵐ ρ - 1) / (2 (2ᵐ - 1))`. The source also assumes `ρ ≥ 2⁻ᵐ`, which only makes
the bound at least `1/2`; it is not needed here. -/
theorem exists_accuracy_ge (ν : PMF (BitString n)) {X : Set (Fin m → BitString n)}
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hm : 1 ≤ m) :
    ∃ h : Formula signature n, h.depthWith binaryCost ≤ p.depth + 1 ∧
      1 / 2 + (2 ^ m * density ν X - 1) / (2 * (2 ^ m - 1)) ≤ accuracy ν g h := by
  classical
  -- The best accuracy is attained: only finitely many functions are computed.
  set S : Finset (BitString n → Bool) := Finset.univ.filter fun f =>
    ∃ h : Formula signature n, h.depthWith binaryCost ≤ p.depth + 1 ∧
      h.eval interpretation = f
  set acc : (BitString n → Bool) → ℝ := fun f =>
    ∑ x, (ν x).toReal * if f x = g x then 1 else 0
  have hS : S.Nonempty := ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Formula.const false, by simp, rfl⟩⟩
  obtain ⟨f, hfS, hmax⟩ := S.exists_max_image acc hS
  obtain ⟨h, hd, rfl⟩ := (Finset.mem_filter.1 hfS).2
  refine ⟨h, hd, ?_⟩
  have hle := density_le_of_forall_accuracy_le ν hp (α := accuracy ν g h - 1 / 2)
    fun h' hd' => by
      have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h', hd', rfl⟩)
      simp only [accuracy, acc] at this ⊢
      linarith
  have hP : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hhalf : ((1 : ℝ) / 2) ^ m = 1 / 2 ^ m := by rw [div_pow, one_pow]
  rw [hhalf] at hle
  have hpos : (0 : ℝ) < 2 * (2 ^ m - 1) := by linarith
  have hP0 : (0 : ℝ) < 2 ^ m := by linarith
  have := mul_le_mul_of_nonneg_left hle hP0.le
  have e : (2 : ℝ) ^ m * (1 / 2 ^ m + 2 * (accuracy ν g h - 1 / 2) * (1 - 1 / 2 ^ m)) =
      1 + 2 * (accuracy ν g h - 1 / 2) * (2 ^ m - 1) := by
    field_simp
  rw [e] at this
  have key : (2 ^ m * density ν X - 1) / (2 * (2 ^ m - 1)) ≤ accuracy ν g h - 1 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

-- Concrete `m = 1` check: `density ν Set.univ = 1` and `cellProtocol.depth = 2`, so the bound
-- evaluates to depth `≤ 3` and accuracy `≥ 1` for every `ν`.
private example (ν : PMF (BitString 1)) :
    ∃ h : Formula signature 1, h.depthWith binaryCost ≤ 3 ∧
      (1 : ℝ) ≤ accuracy ν (fun x : BitString 1 => x 0) h := by
  let g₁ : BitString 1 → Bool := fun x => x 0
  let cellProtocol :
      Protocol (Fin 1 → BitString 1) (Fin 1 → BitString 1) (Option (Fin 1 × Fin 1)) :=
    .alice (fun A => A 0 0)
      (.bob (fun B => B 0 0) (.output none) (.output (some (0, 0))))
      (.bob (fun B => B 0 0) (.output (some (0, 0))) (.output none))
  have hsolves : cellProtocol.Solves (composeKW g₁) Set.univ Set.univ := by
    intro A _ B _
    have hA : A = fun _ _ => A 0 0 := funext fun i => funext fun j => by
      rw [Fin.eq_zero i, Fin.eq_zero j]
    have hB : B = fun _ _ => B 0 0 := funext fun i => funext fun j => by
      rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [hA, hB]
    cases A 0 0 <;> cases B 0 0 <;> simp [cellProtocol, composeKW, g₁]
  have hdepth : cellProtocol.depth = 2 := rfl
  have hdens : density (m := 1) ν Set.univ = 1 := by
    simp only [density, Set.mem_univ, ↓reduceIte, mul_one]
    have h1 := (pi fun _ : Fin 1 => ν).tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  obtain ⟨h, hd, hacc⟩ := exists_accuracy_ge ν hsolves le_rfl
  refine ⟨h, by omega, ?_⟩
  rw [hdens] at hacc
  linarith

end Cslib.Circuits.Boolean
