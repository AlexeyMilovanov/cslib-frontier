/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.BNSChung
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty number-on-forehead matrix multiplication

Given `k` Boolean `m × m` matrices `A 0, A 1, ..., A (k - 1)` over the two-element Boolean ring
`Bool` (`𝔽₂`), one on each player's forehead, the *multiparty matrix multiplication* function
`NOF.nofMatMul i j` outputs the `(i, j)`-entry of their product `A 0 * A 1 * ... * A (k - 1)`
(`NOF.matProd`).

## Primary-source correspondence

In [Raz, §6 ("Example: Matrix Multiplication", preprint pp. 7–8)][Raz2000] (see also
[Jukna, §5.7, Theorem 5.17 and Lemma 5.18, draft `bool-V7.pdf`, printed pp. 146–147 / PDF
pp. 153–154][Jukna2012]), Raz defines `F(x₁, ..., xₖ) = (x₁ · ... · xₖ)₁,₁`, the **upper-left**
entry of the product of `k` `n × n` matrices over `GF(2)`, evaluates its uniform `k`-cube measure
`E(f) = p_{k - 1} ≤ (k - 1) · 2 ^ (-n)`, and applies [Raz, §3, Theorem 3.1 (p. 4)][Raz2000] to
obtain the public-coin NOF lower bound `C_{1/4}(f) = Ω(n / 2 ^ k)` (and Jukna Theorem 5.17 states
the deterministic bound `c_k(F) = Ω(n / 2 ^ k)`). This module generalizes and refines that endpoint
in three explicit respects:

* **Arbitrary `(i, j)`-entry extension**: `NOF.nofMatMul i j` parameterizes over any fixed entry
  `(i, j : Fin m × Fin m)` on `m × m` matrices (taking `i = 0, j = 0` recovers Raz's upper-left
  entry `(x₁ · ... · xₖ)₁,₁`).
* **Sharp `(k - 1)`-cube criterion**: rather than Raz's `2 ^ k`-exponent Theorem 3.2, we hold
  player `0` un-doubled (`NOF.BNSChung`), obtaining the exact `(k - 1)`-cube expectation
  `1 - (1 - 2 ^ (-m)) ^ (k - 1) ≤ (k - 1) / 2 ^ m` (`NOF.anchorCubeExpectation_nofMatMul`,
  `NOF.anchorCubeExpectation_nofMatMul_le`) and the sharper `2 ^ (k - 1)` exponent.
* **Public-coin error convention and non-asymptotic bounds**: `NOF.PublicCoin.ecomplexityFun ε f`
  (`ViewProtocol.PublicCoin.ecomplexityFun`) measures worst-case protocol tree depth over
  public-coin distributions with worst-case per-input error probability at most `ε` (matching
  Raz §1, p. 2's `C_ε(f)`). `NOF.PublicCoin.log_bound_of_ecomplexityFun_nofMatMul_le` holds for
  every error `1 / 2 - γ` (`γ > 0`, `2 ≤ k`, recovering Raz's `ε = 1 / 4` at `γ = 1 / 4`);
  `NOF.PublicCoin.lt_of_ecomplexityFun_nofMatMul_le` and
  `NOF.PublicCoin.lt_two_pow_mul_of_ecomplexityFun_nofMatMul_le` state explicit non-asymptotic
  bounds at error `1 / 3` (`γ = 1 / 6`, which is strictly stronger as a lower bound than error
  `1 / 4` by error monotonicity `ViewProtocol.PublicCoin.ecomplexity_anti`).

## Proof outline

1. **Multilinearity over the `(k - 1)`-cube**: summing `matProd (S.piecewise B A)` over all
   subsets `S ⊆ Fin r` equals `matProd (B + A)` (`sum_powerset_matProd_piecewise`). Holding player
   `0`'s matrix `C` as the un-doubled anchor, the product of signs over the `2 ^ (k - 1)` corners
   of the cube spanned by `A` and `B` on players `1, ..., k - 1` collapses to
   `signVal (C i ⬝ᵥ (matProd (Fin.tail B + Fin.tail A) *ᵥ e_j))`.
2. **Anchor expectation**: averaging `signVal (C i ⬝ᵥ v)` over a uniformly random `m × m` matrix
   `C` yields `1` if `v = 0` and `0` otherwise.
3. **Exact uniform kernel probability**: for any nonzero vector `w : Fin m → Bool`, a uniformly
   random `m × m` Boolean matrix maps `w` to `0` with probability `2 ^ (-m)`. By induction on the
   `k - 1` independent uniform difference matrices `D t = B t + A t`, the `(k - 1)`-cube
   expectation of `nofMatMul i j` with anchor player `0` equals
   `1 - (1 - 2 ^ (-m)) ^ (k - 1)` (`NOF.anchorCubeExpectation_nofMatMul`), which is at most
   `(k - 1) / 2 ^ m` by Bernoulli's inequality (`NOF.anchorCubeExpectation_nofMatMul_le`).
4. **Discrepancy and `Ω(m / 2 ^ k)` communication lower bounds**: the sharp `(k - 1)`-cube
   criterion gives
   `disc(nofMatMul i j) ^ (2 ^ (k - 1)) ≤ 1 - (1 - 2 ^ (-m)) ^ (k - 1) ≤ (k - 1) / 2 ^ m`
   (`NOF.discrepancy_nofMatMul_pow_le`, `NOF.anchorCubeExpectation_nofMatMul_le`). Consequently, any
   `c`-bit public-coin protocol with error at most `1 / 2 - γ` satisfies
   `((m : ℝ) - log₂ (k - 1)) / 2 ^ (k - 1) - log₂ (1 / (2 γ)) ≤ c`
   (`NOF.PublicCoin.log_bound_of_ecomplexityFun_nofMatMul_le`), error-`1 / 3` public-coin
   protocols satisfy `m < 2 ^ (k - 1) * (c + 2) + ⌈log₂ (k - 1)⌉`
   (`NOF.PublicCoin.lt_of_ecomplexityFun_nofMatMul_le`) and `m < 2 ^ k * (c + 2)`
   (`NOF.PublicCoin.lt_two_pow_mul_of_ecomplexityFun_nofMatMul_le`),
   and deterministic protocols satisfy `m ≤ 2 ^ (k - 1) * c + ⌈log₂ (k - 1)⌉`
   (`NOF.Protocol.le_of_ecomplexityFun_nofMatMul_le`) and `m ≤ 2 ^ k * c`
   (`NOF.Protocol.le_two_pow_mul_of_ecomplexityFun_nofMatMul_le`).

## Main definitions

* `Cslib.Communication.NOF.matProd`: left-to-right product of a tuple of `m × m` Boolean matrices.
* `Cslib.Communication.NOF.nofMatMul`: the `(i, j)`-entry of the `k`-fold product of `m × m`
  Boolean matrices over `𝔽₂`.

## Main results

* `Cslib.Communication.NOF.anchorCubeExpectation_nofMatMul`,
  `Cslib.Communication.NOF.anchorCubeExpectation_nofMatMul_le`: exact `(k - 1)`-cube expectation
  `1 - (1 - 2 ^ (-m)) ^ (k - 1) ≤ (k - 1) / 2 ^ m` ([Raz2000], §6, p. 8; [Jukna2012], §5.7,
  Lemma 5.18).
* `Cslib.Communication.NOF.discrepancy_nofMatMul_pow_le`,
  `Cslib.Communication.NOF.le_of_one_le_mul_discrepancy_nofMatMul`,
  `Cslib.Communication.NOF.le_two_pow_mul_of_one_le_mul_discrepancy_nofMatMul`: uniform
  discrepancy upper bound and Raz's `2 ^ (k - 1)` / `2 ^ k` discrepancy-factor bounds.
* `Cslib.Communication.NOF.PublicCoin.pow_le_of_ecomplexityFun_nofMatMul_le`,
  `Cslib.Communication.NOF.PublicCoin.log_bound_of_ecomplexityFun_nofMatMul_le`,
  `Cslib.Communication.NOF.PublicCoin.lt_of_ecomplexityFun_nofMatMul_le`,
  `Cslib.Communication.NOF.PublicCoin.lt_two_pow_mul_of_ecomplexityFun_nofMatMul_le`: Raz's
  `Ω(m / 2 ^ k)` randomized NOF lower bounds for matrix multiplication ([Raz2000], §6, pp. 7–8,
  via §3, Theorem 3.1, p. 4).
* `Cslib.Communication.NOF.Protocol.log_bound_of_ecomplexityFun_nofMatMul_le`,
  `Cslib.Communication.NOF.Protocol.le_of_ecomplexityFun_nofMatMul_le`,
  `Cslib.Communication.NOF.Protocol.le_two_pow_mul_of_ecomplexityFun_nofMatMul_le`: Raz's
  `Ω(m / 2 ^ k)` deterministic NOF lower bounds for matrix multiplication ([Raz2000], §6;
  [Jukna2012], §5.7, Theorem 5.17).

## References

* [R. Raz, *The BNS–Chung criterion for multi-party communication complexity*, Computational
  Complexity 9(2), pp. 113–122][Raz2000] (preprint `raz-bns-chung.pdf`, §3 Theorem 3.1, p. 4;
  §6, pp. 7–8)
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012] (author draft
  `bool-V7.pdf`, §5.7, Theorem 5.17 and Lemma 5.18, printed pp. 146–147 / PDF pp. 153–154)
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992] (cited historically via [Raz2000] and
  [Jukna2012]; primary PDF not inspected)
* [F. R. K. Chung, *Quasi-random classes of hypergraphs*][Chung1990] (cited historically via
  [Raz2000] and [Jukna2012]; primary PDF not inspected)
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability Matrix
open scoped BigOperators

/-! ### Matrix product over `𝔽₂` -/

/-- Left-to-right product of an ordered tuple of `m × m` matrices over the two-element Boolean ring
`Bool` (`𝔽₂`), with the empty product equal to the identity matrix `1`. -/
@[expose] def matProd {m : ℕ} :
    ∀ {r : ℕ}, (Fin r → Matrix (Fin m) (Fin m) Bool) → Matrix (Fin m) (Fin m) Bool
  | 0, _ => 1
  | _ + 1, A => A 0 * matProd (Fin.tail A)

/-- **Multiparty NOF matrix multiplication over `𝔽₂`**: the `(i, j)`-entry of the product
`A 0 * A 1 * ... * A (k - 1)` of `k` Boolean `m × m` matrices, one on each player's forehead. -/
@[expose] def nofMatMul {k m : ℕ} (i j : Fin m)
    (A : Fin k → Matrix (Fin m) (Fin m) Bool) : Bool :=
  matProd A i j

@[simp] theorem matProd_zero {m : ℕ} (A : Fin 0 → Matrix (Fin m) (Fin m) Bool) :
    matProd A = 1 := rfl

@[simp] theorem matProd_succ {m r : ℕ} (A : Fin (r + 1) → Matrix (Fin m) (Fin m) Bool) :
    matProd A = A 0 * matProd (Fin.tail A) := rfl

theorem nofMatMul_fin_two {m : ℕ} (i j : Fin m) (A : Fin 2 → Matrix (Fin m) (Fin m) Bool) :
    nofMatMul i j A = (A 0 * A 1) i j := by
  simp [nofMatMul, matProd, Fin.tail]

/-! ### Cube multilinearity and uniform kernel probability -/

section CubeEvaluation

/-- Equivalence splitting a subset of `Fin (r + 1)` into whether `0` belongs to it and the
shifted subset of `Fin r`. -/
private noncomputable def finsetSuccEquiv (r : ℕ) :
    Bool × Finset (Fin r) ≃ Finset (Fin (r + 1)) where
  toFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb r)) else p.2.map (Fin.succEmb r)
  invFun S := (decide ((0 : Fin (r + 1)) ∈ S),
    S.preimage Fin.succ (Fin.succ_injective r).injOn)
  left_inv p := by
    rcases p with ⟨b, S⟩
    ext1
    · cases b <;> simp
    · ext x
      cases b <;> simp
  right_inv S := by
    ext x
    refine Fin.cases ?_ (fun y => ?_) x
    · by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0]
    · by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0]

/-- **Multilinearity of matrix product over a Boolean cube**: summing `matProd (S.piecewise B A)`
over all subsets `S ⊆ Fin r` equals `matProd (B + A)`. -/
private theorem sum_powerset_matProd_piecewise {m r : ℕ}
    (A B : Fin r → Matrix (Fin m) (Fin m) Bool) :
    ∑ S : Finset (Fin r), matProd (S.piecewise B A) = matProd (B + A) := by
  induction r with
  | zero =>
    rw [Fintype.sum_eq_single (∅ : Finset (Fin 0))
      (fun S hS => absurd (Subsingleton.elim S ∅) hS)]
    rfl
  | succ r ih =>
    rw [← (finsetSuccEquiv r).sum_comp (fun S => matProd (S.piecewise B A)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have htail : ∀ (b : Bool) (S : Finset (Fin r)),
        Fin.tail ((finsetSuccEquiv r (b, S)).piecewise B A) =
          S.piecewise (Fin.tail B) (Fin.tail A) := fun b S => by
      funext y
      cases b <;>
        simp [finsetSuccEquiv, Fin.tail, Finset.piecewise, Fin.succ_ne_zero]
    have hhead_true : ∀ S : Finset (Fin r),
        (finsetSuccEquiv r (true, S)).piecewise B A 0 = B 0 := fun S => by
      simp [finsetSuccEquiv, Finset.piecewise]
    have hhead_false : ∀ S : Finset (Fin r),
        (finsetSuccEquiv r (false, S)).piecewise B A 0 = A 0 := fun S => by
      simp [finsetSuccEquiv, Finset.piecewise]
    simp_rw [matProd_succ, htail, hhead_true, hhead_false, ← Finset.sum_add_distrib, ← add_mul,
      ← Finset.mul_sum, ih]
    rfl

/-- Indicator basis vector `e_j : Fin m → Bool` with `1` at `j` and `0` elsewhere. -/
private def basisVec {m : ℕ} (j : Fin m) : Fin m → Bool :=
  fun c => if c = j then 1 else 0

private theorem basisVec_ne_zero {m : ℕ} (j : Fin m) : basisVec j ≠ 0 := fun h => by
  have hj := congrFun h j
  simp only [basisVec, ↓reduceIte, Pi.zero_apply] at hj
  exact one_ne_zero hj

private theorem mul_apply_eq_dotProduct_mulVec {m : ℕ} (C M : Matrix (Fin m) (Fin m) Bool)
    (i j : Fin m) : (C * M) i j = C i ⬝ᵥ (M *ᵥ basisVec j) := by
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, basisVec]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Collapsing the `(k - 1)`-cube product for anchor player `0`**: holding player `0`'s matrix
`C` fixed, the product of `signVal (nofMatMul i j ...)` over all `2 ^ r` corners of the cube on
players `1, ..., r` equals `signVal (C i ⬝ᵥ (matProd (Fin.tail B + Fin.tail A) *ᵥ basisVec j))`. -/
private theorem prod_powerset_signVal_nofMatMul {m r : ℕ} (i j : Fin m)
    (A B : Fin (r + 1) → Matrix (Fin m) (Fin m) Bool) (C : Matrix (Fin m) (Fin m) Bool) :
    ∏ S ∈ (univ.erase (0 : Fin (r + 1))).powerset,
        signVal (nofMatMul i j (update (S.piecewise B A) 0 C)) =
      signVal (C i ⬝ᵥ (matProd (Fin.tail B + Fin.tail A) *ᵥ basisVec j)) := by
  have hbij : ∏ S ∈ (univ.erase (0 : Fin (r + 1))).powerset,
        signVal (nofMatMul i j (update (S.piecewise B A) 0 C)) =
      ∏ S' : Finset (Fin r),
        signVal ((C * matProd (S'.piecewise (Fin.tail B) (Fin.tail A))) i j) := by
    refine (Finset.prod_nbij' (fun S' : Finset (Fin r) => S'.map (Fin.succEmb r))
      (fun S : Finset (Fin (r + 1)) => S.preimage Fin.succ (Fin.succ_injective r).injOn)
      (fun S' _ => by
        rw [mem_powerset]
        intro x hx
        rcases mem_map.mp hx with ⟨y, _, rfl⟩
        exact mem_erase.mpr ⟨Fin.succ_ne_zero y, mem_univ _⟩)
      (fun _ _ => mem_univ _)
      (fun S' _ => by ext y; simp)
      (fun S hS => by
        ext x
        refine Fin.cases ?_ (fun y => ?_) x
        · have h0 : (0 : Fin (r + 1)) ∉ S := fun hmem =>
            (mem_erase.mp (mem_powerset.mp hS hmem)).1 rfl
          simp [h0]
        · simp)
      (fun S' _ => ?_)).symm
    have htail : Fin.tail (update ((S'.map (Fin.succEmb r)).piecewise B A) 0 C) =
        S'.piecewise (Fin.tail B) (Fin.tail A) := by
      funext y
      simp [Fin.tail, Finset.piecewise]
    simp only [nofMatMul, matProd_succ, update_self, htail]
  rw [hbij, ← signVal_sum]
  congr 1
  rw [← Matrix.sum_apply, ← Finset.mul_sum, sum_powerset_matProd_piecewise,
    mul_apply_eq_dotProduct_mulVec]

/-- **Anchor expectation**: for any `v : Fin m → Bool`, averaging `signVal (C i ⬝ᵥ v)` over a
uniformly random `m × m` Boolean matrix `C` equals `1` if `v = 0` and `0` otherwise. -/
private theorem expect_matrix_signVal_dotProduct {m : ℕ} (i : Fin m) (v : Fin m → Bool) :
    (𝔼 C : Matrix (Fin m) (Fin m) Bool, signVal (C i ⬝ᵥ v)) = if v = 0 then (1 : ℝ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp only [dotProduct_zero, ↓reduceIte, Fintype.expect_const]
    rfl
  · rw [ite_eq_right hv]
    have ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ = true := by
      by_contra h
      push Not at h
      exact hv (funext fun j => by
        cases hval : v j
        · rfl
        · exact absurd hval (h j))
    let E : Matrix (Fin m) (Fin m) Bool :=
      Matrix.of fun a b => if a = i ∧ b = j₀ then (1 : Bool) else 0
    have hflip : ∀ C : Matrix (Fin m) (Fin m) Bool,
        signVal ((C + E) i ⬝ᵥ v) = -signVal (C i ⬝ᵥ v) := fun C => by
      have hdot : (C + E) i ⬝ᵥ v = C i ⬝ᵥ v + true := by
        have hE : E i ⬝ᵥ v = true := by
          simp only [dotProduct, E, Matrix.of_apply, true_and, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hj₀]
        calc (C + E) i ⬝ᵥ v = C i ⬝ᵥ v + E i ⬝ᵥ v := by
              simp only [dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
          _ = C i ⬝ᵥ v + true := by rw [hE]
      rw [hdot]
      cases C i ⬝ᵥ v <;> simp [Bool.add_eq_xor]
    have hshift : (𝔼 C : Matrix (Fin m) (Fin m) Bool, signVal (C i ⬝ᵥ v)) =
        -(𝔼 C : Matrix (Fin m) (Fin m) Bool, signVal (C i ⬝ᵥ v)) := by
      calc (𝔼 C : Matrix (Fin m) (Fin m) Bool, signVal (C i ⬝ᵥ v))
          = 𝔼 C : Matrix (Fin m) (Fin m) Bool, signVal ((C + E) i ⬝ᵥ v) :=
            (Fintype.expect_equiv (Equiv.addRight E) _ _ fun _ => rfl).symm
        _ = 𝔼 C : Matrix (Fin m) (Fin m) Bool, -signVal (C i ⬝ᵥ v) :=
            Finset.expect_congr rfl fun C _ => hflip C
        _ = -(𝔼 C : Matrix (Fin m) (Fin m) Bool, signVal (C i ⬝ᵥ v)) :=
            Finset.expect_neg_distrib _ _
    linarith

/-- **Single-matrix uniform kernel probability**: for any nonzero Boolean vector `w : Fin m → Bool`,
a uniformly random `m × m` matrix `M` over `𝔽₂` satisfies `M *ᵥ w = 0` with probability
`(2 : ℝ)⁻¹ ^ m`. -/
private theorem expect_mulVec_eq_zero {m : ℕ} {w : Fin m → Bool} (hw : w ≠ 0) :
    (𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w = 0 then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ ^ m := by
  have ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ = true := by
    by_contra h
    push Not at h
    exact hw (funext fun j => by
      cases hval : w j
      · rfl
      · exact absurd hval (h j))
  let colAdd (u : Fin m → Bool) : Matrix (Fin m) (Fin m) Bool :=
    Matrix.of fun r c => if c = j₀ then u r else 0
  have hcolAdd : ∀ (M : Matrix (Fin m) (Fin m) Bool) (u : Fin m → Bool),
      (M + colAdd u) *ᵥ w = M *ᵥ w + u := fun M u => by
    rw [Matrix.add_mulVec]
    ext r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, colAdd, Matrix.of_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hj₀]
    have hmul : u r * true = u r := mul_one (u r)
    rw [hmul]
  have hfixed : ∀ u : Fin m → Bool,
      (𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w = 0 then (1 : ℝ) else 0) =
        𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w + u = 0 then (1 : ℝ) else 0 := fun u => by
    calc (𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w = 0 then (1 : ℝ) else 0)
        = 𝔼 M : Matrix (Fin m) (Fin m) Bool, if (M + colAdd u) *ᵥ w = 0 then (1 : ℝ) else 0 :=
          (Fintype.expect_equiv (Equiv.addRight (colAdd u)) _ _ fun _ => rfl).symm
      _ = 𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w + u = 0 then (1 : ℝ) else 0 :=
          Finset.expect_congr rfl fun M _ => by rw [hcolAdd M u]
  have hzero : (𝔼 u : Fin m → Bool, if u = 0 then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ ^ m := by
    simp only [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [one_div, inv_pow]
  calc (𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w = 0 then (1 : ℝ) else 0)
      = 𝔼 u : Fin m → Bool, 𝔼 M : Matrix (Fin m) (Fin m) Bool,
          if M *ᵥ w = 0 then (1 : ℝ) else 0 := (Fintype.expect_const _).symm
    _ = 𝔼 u : Fin m → Bool, 𝔼 M : Matrix (Fin m) (Fin m) Bool,
          if M *ᵥ w + u = 0 then (1 : ℝ) else 0 :=
        Finset.expect_congr rfl fun u _ => hfixed u
    _ = 𝔼 M : Matrix (Fin m) (Fin m) Bool, 𝔼 u : Fin m → Bool,
          if M *ᵥ w + u = 0 then (1 : ℝ) else 0 := Finset.expect_comm _ _ _
    _ = 𝔼 M : Matrix (Fin m) (Fin m) Bool, 𝔼 u : Fin m → Bool,
          if u = 0 then (1 : ℝ) else 0 :=
        Finset.expect_congr rfl fun M _ =>
          Fintype.expect_add_left (fun u : Fin m → Bool => if u = 0 then (1 : ℝ) else 0) (M *ᵥ w)
    _ = (2 : ℝ)⁻¹ ^ m := by rw [Fintype.expect_const, hzero]

private theorem expect_mulVec_ne_zero {m : ℕ} {w : Fin m → Bool} (hw : w ≠ 0) :
    (𝔼 M : Matrix (Fin m) (Fin m) Bool, if M *ᵥ w ≠ 0 then (1 : ℝ) else 0) =
      1 - (2 : ℝ)⁻¹ ^ m := by
  have hcomp : ∀ M : Matrix (Fin m) (Fin m) Bool,
      (if M *ᵥ w ≠ 0 then (1 : ℝ) else 0) = 1 - if M *ᵥ w = 0 then (1 : ℝ) else 0 := fun M => by
    by_cases h : M *ᵥ w = 0 <;> simp [h]
  simp_rw [hcomp]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, expect_mulVec_eq_zero hw]

/-- **Iterated uniform non-vanishing probability**: the product of `r` independent uniformly random
`m × m` Boolean matrices maps any fixed nonzero vector `w` to a nonzero vector with probability
`(1 - 2 ^ (-m)) ^ r`. -/
private theorem expect_matProd_mulVec_ne_zero {m : ℕ} (r : ℕ) {w : Fin m → Bool} (hw : w ≠ 0) :
    (𝔼 D : Fin r → Matrix (Fin m) (Fin m) Bool, if matProd D *ᵥ w ≠ 0 then (1 : ℝ) else 0) =
      (1 - (2 : ℝ)⁻¹ ^ m) ^ r := by
  induction r with
  | zero =>
    have h1 : ∀ D : Fin 0 → Matrix (Fin m) (Fin m) Bool,
        (if matProd D *ᵥ w ≠ 0 then (1 : ℝ) else 0) = 1 := fun D => by
      simp [matProd, hw]
    simp_rw [h1]
    rw [Fintype.expect_const, pow_zero]
  | succ r ih =>
    rw [Fin.expect_univ_cons, Finset.expect_comm]
    have hstep : ∀ D' : Fin r → Matrix (Fin m) (Fin m) Bool,
        (𝔼 M : Matrix (Fin m) (Fin m) Bool,
            if matProd (Fin.cons M D') *ᵥ w ≠ 0 then (1 : ℝ) else 0) =
          (if matProd D' *ᵥ w ≠ 0 then (1 : ℝ) else 0) * (1 - (2 : ℝ)⁻¹ ^ m) := fun D' => by
      have hmul : ∀ M : Matrix (Fin m) (Fin m) Bool,
          matProd (Fin.cons M D') *ᵥ w = M *ᵥ (matProd D' *ᵥ w) := fun M => by
        simp [matProd, Matrix.mulVec_mulVec]
      simp_rw [hmul]
      by_cases h0 : matProd D' *ᵥ w = 0
      · simp [h0]
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
        exact expect_mulVec_ne_zero h0
    simp_rw [hstep]
    rw [← Finset.expect_mul, ih, pow_succ]

private theorem one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

/-- **Exact `(k - 1)`-cube expectation of multiparty matrix multiplication** ([Raz2000], §6, p. 8,
generalized from the upper-left entry `(0, 0)` to any entry `(i, j)`): with player `0` as the
un-doubled anchor, the uniform `(k - 1)`-cube expectation of `nofMatMul i j` on `k ≥ 1` Boolean
`m × m` matrices is `1 - (1 - 2 ^ (-m)) ^ (k - 1)`. -/
theorem anchorCubeExpectation_nofMatMul {k m : ℕ} (hk : 0 < k) (i j : Fin m) :
    anchorCubeExpectation (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool)
        ⟨0, hk⟩ (nofMatMul i j) =
      1 - (1 - (2 : ℝ)⁻¹ ^ m) ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hzero_fin : (⟨0, hk⟩ : Fin (r + 1)) = 0 := rfl
  rw [hzero_fin]
  have hinner : ∀ A B : Fin (r + 1) → Matrix (Fin m) (Fin m) Bool,
      |𝔼 C : Matrix (Fin m) (Fin m) Bool,
          ∏ S ∈ (univ.erase (0 : Fin (r + 1))).powerset,
            signVal (nofMatMul i j (update (S.piecewise B A) 0 C))| =
        if matProd (Fin.tail B + Fin.tail A) *ᵥ basisVec j = 0 then (1 : ℝ) else 0 := fun A B => by
    have heq : (𝔼 C : Matrix (Fin m) (Fin m) Bool,
          ∏ S ∈ (univ.erase (0 : Fin (r + 1))).powerset,
            signVal (nofMatMul i j (update (S.piecewise B A) 0 C))) =
        if matProd (Fin.tail B + Fin.tail A) *ᵥ basisVec j = 0 then (1 : ℝ) else 0 := by
      simp_rw [prod_powerset_signVal_nofMatMul i j A B]
      exact expect_matrix_signVal_dotProduct i _
    rw [heq, abs_of_nonneg (by split_ifs <;> norm_num)]
  unfold anchorCubeExpectation
  simp_rw [hinner]
  have hshift : ∀ A : Fin (r + 1) → Matrix (Fin m) (Fin m) Bool,
      (𝔼 B : Fin (r + 1) → Matrix (Fin m) (Fin m) Bool,
          if matProd (Fin.tail B + Fin.tail A) *ᵥ basisVec j = 0 then (1 : ℝ) else 0) =
        𝔼 D : Fin (r + 1) → Matrix (Fin m) (Fin m) Bool,
          if matProd (Fin.tail D) *ᵥ basisVec j = 0 then (1 : ℝ) else 0 := fun A =>
    Fintype.expect_equiv (Equiv.addRight A)
      (fun B => if matProd (Fin.tail B + Fin.tail A) *ᵥ basisVec j = 0 then (1 : ℝ) else 0)
      (fun D => if matProd (Fin.tail D) *ᵥ basisVec j = 0 then (1 : ℝ) else 0)
      fun _ => rfl
  simp_rw [hshift, Fintype.expect_const]
  rw [Fin.expect_univ_cons]
  simp_rw [Fin.tail_cons, Fintype.expect_const]
  have hcomp : ∀ D : Fin r → Matrix (Fin m) (Fin m) Bool,
      (if matProd D *ᵥ basisVec j = 0 then (1 : ℝ) else 0) =
        1 - if matProd D *ᵥ basisVec j ≠ 0 then (1 : ℝ) else 0 := fun D => by
    by_cases h : matProd D *ᵥ basisVec j = 0 <;> simp [h]
  simp_rw [hcomp]
  rw [Finset.expect_sub_distrib, Fintype.expect_const,
    expect_matProd_mulVec_ne_zero r (basisVec_ne_zero j)]
  rfl

/-- **Bernoulli upper bound on the `(k - 1)`-cube expectation of matrix multiplication**
([Raz2000], §6, p. 8; [Jukna2012], §5.7, Lemma 5.18, extended to any entry `(i, j)`):
`anchorCubeExpectation ⟨0, hk⟩ (nofMatMul i j) ≤ (k - 1) / 2 ^ m`. -/
theorem anchorCubeExpectation_nofMatMul_le {k m : ℕ} (hk : 0 < k) (i j : Fin m) :
    anchorCubeExpectation (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool)
        ⟨0, hk⟩ (nofMatMul i j) ≤
      ((k - 1 : ℕ) : ℝ) / 2 ^ m := by
  rw [anchorCubeExpectation_nofMatMul hk i j]
  have hx0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
  have hx1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (one_sub_one_sub_pow_le hx0 hx1 (k - 1)).trans_eq ?_
  rw [inv_pow, div_eq_mul_inv]

end CubeEvaluation

/-! ### Discrepancy and Raz's `Ω(m / 2 ^ k)` NOF lower bounds -/

section LowerBounds

/-- **Sharp `(k - 1)`-cube discrepancy bound for multiparty matrix multiplication** [Raz2000]:
under the uniform distribution on `k ≥ 1` Boolean `m × m` matrices,
`disc(nofMatMul i j) ^ (2 ^ (k - 1)) ≤ 1 - (1 - 2 ^ (-m)) ^ (k - 1)`. -/
theorem discrepancy_nofMatMul_pow_le {k m : ℕ} (hk : 0 < k) (i j : Fin m) :
    discrepancy (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
        (nofMatMul i j) ^ (2 ^ (k - 1)) ≤
      1 - (1 - (2 : ℝ)⁻¹ ^ m) ^ (k - 1) := by
  rw [← anchorCubeExpectation_nofMatMul hk i j]
  simpa only [Fintype.card_fin] using
    discrepancy_uniformOfFintype_pow_pred_le
      (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool) ⟨0, hk⟩ (nofMatMul i j)

/-- **Randomized power trade-off for multiparty matrix multiplication** [Raz2000]: any `c`-bit
public-coin NOF protocol computing `nofMatMul i j` with error at most `1 / 2 - γ` (`γ ≥ 0`)
satisfies `(2 γ) ^ (2 ^ (k - 1)) ≤ 2 ^ (c * 2 ^ (k - 1)) * ((k - 1) / 2 ^ m)`. -/
theorem PublicCoin.pow_le_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 0 < k) (i j : Fin m)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) (nofMatMul (k := k) i j) ≤ c) :
    (2 * γ) ^ (2 ^ (k - 1)) ≤ 2 ^ (c * 2 ^ (k - 1)) * (((k - 1 : ℕ) : ℝ) / 2 ^ m) := by
  have hp := PublicCoin.pow_two_mul_le_anchorCubeExpectation
    (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool) ⟨0, hk⟩ hγ h
  simp only [Fintype.card_fin] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (anchorCubeExpectation_nofMatMul_le hk i j)
    (by positivity))

private theorem log_inv_div_two_pow_eq {k m : ℕ} (hk : 2 ≤ k) :
    Real.log (1 / (((k - 1 : ℕ) : ℝ) / 2 ^ m)) / (Real.log 2 * 2 ^ (k - 1)) =
      ((m : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) / Real.log 2) / 2 ^ (k - 1) := by
  have hk1 : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [one_div_div, Real.log_div (by positivity) hk1.ne', Real.log_pow]
  field_simp [hlog2]

private theorem div_two_pow_pos {k m : ℕ} (hk : 2 ≤ k) :
    0 < ((k - 1 : ℕ) : ℝ) / 2 ^ m := by
  have : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
  positivity

/-- **Raz's logarithmic randomized NOF lower bound for matrix multiplication** ([Raz2000], §6,
pp. 7–8, via §3, Theorem 3.1, p. 4; generalized from the upper-left entry `(0, 0)` to arbitrary
`(i, j)` and sharpened to the `2 ^ (k - 1)` exponent): for `k ≥ 2` players holding `m × m` Boolean
matrices, any `c`-bit public-coin NOF protocol computing `nofMatMul i j` with worst-case per-input
error at most `1 / 2 - γ` (`γ > 0`, recovering Raz's `ε = 1 / 4` at `γ = 1 / 4`) satisfies
`(m - log₂ (k - 1)) / 2 ^ (k - 1) - log₂ (1 / (2 γ)) ≤ c`. -/
theorem PublicCoin.log_bound_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 2 ≤ k) (i j : Fin m)
    {γ : ℝ} (hγ : 0 < γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) (nofMatMul (k := k) i j) ≤ c) :
    ((m : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) / Real.log 2) / 2 ^ (k - 1) -
      Real.log (1 / (2 * γ)) / Real.log 2 ≤ c := by
  simpa only [Fintype.card_fin, log_inv_div_two_pow_eq hk] using
    PublicCoin.log_bound_of_anchorCubeExpectation_le
      (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool)
      ⟨0, by omega⟩ hγ (div_two_pow_pos hk) (anchorCubeExpectation_nofMatMul_le (by omega) i j) h

/-- **Raz's error-`1 / 3` randomized NOF lower bound for matrix multiplication** ([Raz2000], §6,
pp. 7–8, via §3, Theorem 3.1, p. 4; generalized to arbitrary `(i, j)` and stated at worst-case
per-input error `1 / 3`, which strengthens Raz's `1 / 4` bound by error monotonicity): any `c`-bit
public-coin NOF protocol computing `nofMatMul i j` on `k ≥ 2` Boolean `m × m` matrices with error
at most `1 / 3` satisfies `m < 2 ^ (k - 1) * (c + 2) + Nat.clog 2 (k - 1)`. -/
theorem PublicCoin.lt_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 2 ≤ k) (i j : Fin m)
    (h : PublicCoin.ecomplexityFun (1 / 3) (nofMatMul (k := k) i j) ≤ c) :
    m < 2 ^ (k - 1) * (c + 2) + Nat.clog 2 (k - 1) := by
  have hp := PublicCoin.pow_le_of_ecomplexityFun_nofMatMul_le (by omega : 0 < k) i j (γ := 1 / 6)
    (by norm_num) (by rwa [show (1 : ℝ) / 2 - 1 / 6 = 1 / 3 by norm_num])
  set K : ℕ := 2 ^ (k - 1)
  have hKpos : 0 < K := Nat.two_pow_pos (k - 1)
  have hmul : (2 : ℝ) ^ m ≤ 3 ^ K * 2 ^ (c * K) * (k - 1 : ℕ) := by
    have h1 : ((3 : ℝ)⁻¹) ^ K ≤ 2 ^ (c * K) * (((k - 1 : ℕ) : ℝ) / 2 ^ m) := by
      simpa only [show 2 * (1 / 6 : ℝ) = (3 : ℝ)⁻¹ by norm_num] using hp
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 ^ K * 2 ^ m)
    have hleft : (3 : ℝ) ^ K * 2 ^ m * ((3 : ℝ)⁻¹) ^ K = 2 ^ m := by
      rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_pow, one_mul]
    have hright : (3 : ℝ) ^ K * 2 ^ m * (2 ^ (c * K) * (((k - 1 : ℕ) : ℝ) / 2 ^ m)) =
        3 ^ K * 2 ^ (c * K) * (k - 1 : ℕ) := by
      field_simp
    rwa [hleft, hright] at h2
  have hnat : 2 ^ m ≤ 3 ^ K * 2 ^ (c * K) * (k - 1) := by exact_mod_cast hmul
  have h34 : 3 ^ K < 4 ^ K := Nat.pow_lt_pow_left (by omega) hKpos.ne'
  have h4 : 4 ^ K = 2 ^ (2 * K) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hlt : 2 ^ m < 2 ^ (K * (c + 2) + Nat.clog 2 (k - 1)) := by
    calc 2 ^ m ≤ 3 ^ K * 2 ^ (c * K) * (k - 1) := hnat
      _ < 4 ^ K * 2 ^ (c * K) * (k - 1) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_right h34 (Nat.two_pow_pos _)) (by omega)
      _ ≤ 4 ^ K * 2 ^ (c * K) * 2 ^ Nat.clog 2 (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two (k - 1))
      _ = 2 ^ (K * (c + 2) + Nat.clog 2 (k - 1)) := by
          rw [h4, ← pow_add, ← pow_add]
          congr 1
          ring
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt

/-- **Raz's `Ω(m / 2 ^ k)` randomized NOF lower bound for matrix multiplication** ([Raz2000], §6,
pp. 7–8, via §3, Theorem 3.1, p. 4; generalized to arbitrary `(i, j)` at worst-case per-input error
`1 / 3`, strengthening Raz's `C_{1/4}(f) = Ω(n / 2 ^ k)`): any `c`-bit public-coin NOF protocol
computing `nofMatMul i j` on `k ≥ 2` Boolean `m × m` matrices with error at most `1 / 3` satisfies
`m < 2 ^ k * (c + 2)`. -/
theorem PublicCoin.lt_two_pow_mul_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 2 ≤ k)
    (i j : Fin m)
    (h : PublicCoin.ecomplexityFun (1 / 3) (nofMatMul (k := k) i j) ≤ c) :
    m < 2 ^ k * (c + 2) := by
  have h1 := PublicCoin.lt_of_ecomplexityFun_nofMatMul_le hk i j h
  have hclog : Nat.clog 2 (k - 1) ≤ 2 ^ (k - 1) * (c + 2) :=
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le).trans <|
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hmul : 2 * (2 ^ (k - 1) * (c + 2)) = 2 ^ k * (c + 2) := by rw [← mul_assoc, h2k]
  omega

/-- **Raz's logarithmic deterministic NOF lower bound for matrix multiplication** [Raz2000]: for
`k ≥ 2` players holding `m × m` Boolean matrices, any exact `c`-bit deterministic NOF protocol
computing `nofMatMul i j` satisfies `(m - log₂ (k - 1)) / 2 ^ (k - 1) ≤ c`. -/
theorem Protocol.log_bound_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 2 ≤ k) (i j : Fin m)
    (h : Protocol.ecomplexityFun (nofMatMul (k := k) i j) ≤ c) :
    ((m : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) / Real.log 2) / 2 ^ (k - 1) ≤ c := by
  simpa only [Fintype.card_fin, log_inv_div_two_pow_eq hk] using
    Protocol.log_bound_of_anchorCubeExpectation_le
      (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool)
      ⟨0, by omega⟩ (div_two_pow_pos hk) (anchorCubeExpectation_nofMatMul_le (by omega) i j) h

/-- **Raz `(k - 1)`-cube discrepancy bound for multiparty matrix multiplication** [Raz2000]:
for `k ≥ 2` players, if `1 ≤ A * disc_unif(nofMatMul i j)` (`A : ℕ`), then
`m ≤ 2 ^ (k - 1) * Nat.clog 2 A + Nat.clog 2 (k - 1)`. -/
theorem le_of_one_le_mul_discrepancy_nofMatMul {k m A : ℕ} (hk : 2 ≤ k) (i j : Fin m)
    (hD : (1 : ℝ) ≤ (A : ℝ) *
      discrepancy (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
        (nofMatMul i j)) :
    m ≤ 2 ^ (k - 1) * Nat.clog 2 A + Nat.clog 2 (k - 1) := by
  have hk0 : 0 < k := by omega
  have h1 : (1 : ℝ) ≤ (A : ℝ) ^ (2 ^ (k - 1)) *
      anchorCubeExpectation (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool)
        ⟨0, hk0⟩ (nofMatMul i j) := by
    simpa only [one_pow, Fintype.card_fin] using
      pow_le_pow_mul_anchorCubeExpectation
        (X := fun _ : Fin k => Matrix (Fin m) (Fin m) Bool)
        ⟨0, hk0⟩ zero_le_one (Nat.cast_nonneg A) hD
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (anchorCubeExpectation_nofMatMul_le hk0 i j)
    (by positivity))
  set K : ℕ := 2 ^ (k - 1)
  have hmul : (2 : ℝ) ^ m ≤ (A : ℝ) ^ K * (k - 1 : ℕ) := by
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ m)
    have hright : (A : ℝ) ^ K * (((k - 1 : ℕ) : ℝ) / 2 ^ m) * 2 ^ m =
        (A : ℝ) ^ K * (k - 1 : ℕ) := by field_simp
    rwa [one_mul, hright] at h3
  have hnat : 2 ^ m ≤ A ^ K * (k - 1) := by exact_mod_cast hmul
  have hle : 2 ^ m ≤ 2 ^ (K * Nat.clog 2 A + Nat.clog 2 (k - 1)) := by
    calc 2 ^ m ≤ A ^ K * (k - 1) := hnat
      _ ≤ (2 ^ Nat.clog 2 A) ^ K * 2 ^ Nat.clog 2 (k - 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two A) K)
            (Nat.le_pow_clog one_lt_two (k - 1))
      _ = 2 ^ (K * Nat.clog 2 A + Nat.clog 2 (k - 1)) := by
          rw [← pow_mul, ← pow_add, mul_comm (Nat.clog 2 A) K]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hle

/-- **Clean `2 ^ k` Raz discrepancy bound for multiparty matrix multiplication** [Raz2000]:
for `k ≥ 2` players, `1 ≤ A * disc_unif(nofMatMul i j)` implies `m ≤ 2 ^ k * Nat.clog 2 A`. -/
theorem le_two_pow_mul_of_one_le_mul_discrepancy_nofMatMul {k m A : ℕ} (hk : 2 ≤ k)
    (i j : Fin m)
    (hD : (1 : ℝ) ≤ (A : ℝ) *
      discrepancy (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
        (nofMatMul i j)) :
    m ≤ 2 ^ k * Nat.clog 2 A := by
  have h1 := le_of_one_le_mul_discrepancy_nofMatMul hk i j hD
  have hdisc_lt :
      discrepancy (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
        (nofMatMul i j) < 1 := by
    have hpow := discrepancy_nofMatMul_pow_le (k := k) (by omega) i j
    have hm1 : (2 : ℝ)⁻¹ ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) i.pos.ne'
    have hpos : (0 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ m) ^ (k - 1) := pow_pos (by linarith) _
    by_contra hge
    have hle : (1 : ℝ) ≤
        discrepancy (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
          (nofMatMul i j) := not_lt.mp hge
    linarith [one_le_pow₀ hle (n := 2 ^ (k - 1))]
  have hA1 : 1 < A := by
    by_contra hle
    interval_cases A
    · norm_num at hD
    · simp only [Nat.cast_one, one_mul] at hD
      linarith
  have hclogA : 0 < Nat.clog 2 A := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hA1
  have hclog : Nat.clog 2 (k - 1) ≤ 2 ^ (k - 1) * Nat.clog 2 A :=
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le).trans <|
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hclogA)
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hmul : 2 * (2 ^ (k - 1) * Nat.clog 2 A) = 2 ^ k * Nat.clog 2 A := by rw [← mul_assoc, h2k]
  omega

/-- **Raz's deterministic NOF lower bound for matrix multiplication** [Raz2000]: any exact `c`-bit
deterministic NOF protocol computing `nofMatMul i j` on `k ≥ 2` Boolean `m × m` matrices satisfies
`m ≤ 2 ^ (k - 1) * c + Nat.clog 2 (k - 1)`. -/
theorem Protocol.le_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 2 ≤ k) (i j : Fin m)
    (h : Protocol.ecomplexityFun (nofMatMul (k := k) i j) ≤ c) :
    m ≤ 2 ^ (k - 1) * c + Nat.clog 2 (k - 1) := by
  have hD := ViewProtocol.one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le h
    (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
  simpa only [Nat.clog_pow 2 c one_lt_two] using
    le_of_one_le_mul_discrepancy_nofMatMul (A := 2 ^ c) hk i j (by exact_mod_cast hD)

/-- **Raz's `Ω(m / 2 ^ k)` deterministic NOF lower bound for matrix multiplication** ([Raz2000],
§6, pp. 7–8; [Jukna2012], §5.7, Theorem 5.17, extended to arbitrary `(i, j)`): any exact `c`-bit
deterministic NOF protocol computing `nofMatMul i j` on `k ≥ 2` Boolean `m × m` matrices satisfies
`m ≤ 2 ^ k * c`. -/
theorem Protocol.le_two_pow_mul_of_ecomplexityFun_nofMatMul_le {k m c : ℕ} (hk : 2 ≤ k)
    (i j : Fin m)
    (h : Protocol.ecomplexityFun (nofMatMul (k := k) i j) ≤ c) :
    m ≤ 2 ^ k * c := by
  have hD := ViewProtocol.one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le h
    (PMF.uniformOfFintype (Fin k → Matrix (Fin m) (Fin m) Bool))
  simpa only [Nat.clog_pow 2 c one_lt_two] using
    le_two_pow_mul_of_one_le_mul_discrepancy_nofMatMul (A := 2 ^ c) hk i j (by exact_mod_cast hD)

end LowerBounds

end Cslib.Communication.NOF
