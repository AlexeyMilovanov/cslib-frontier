/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameGrothendieck
public import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import CslibFrontier.Computability.PCP.TwoProverGame.EntangledRepetition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SumRing

/-!
# Perfect parallel repetition for entangled XOR games (CSUU)

This file formalizes both Theorem 1 and Theorem 2 of
[Cleve, Slofstra, Unger, Upadhyay][CleveSlofstraUngerUpadhyay2008]:

* **CSUU Theorem 1 (XOR composition):** the entangled bias `β*(G) := 2 · (ω*(G) - τ(G))`
  multiplies **exactly** under binary XOR composition (`G₁ ⊕ G₂`) and `k`-fold XOR composition
  (`G^{⊕k}`), in contrast to classical XOR composition.
* **CSUU Theorem 2 (conjunctive parallel repetition):** for every finite strict XOR game `G` and
  `k : ℕ`, the entangled value of the canonical conjunctive `k`-fold parallel repetition `G.pow k`
  multiplies **exactly**, `(G.pow k).quantumValue = G.quantumValue ^ k`.

## Proof structure (SDP duality + Kronecker dual composition + Fourier AND expansion)

1. **SDP primal and dual for bipartite correlation optimization (`bilinearOpt`, `sdpPrimalObj`,
   `sdpDualFeasible`):**
   For any real matrix `W : Matrix X Y ℝ` on nonempty finite `X, Y`, the maximum
   `β*(W) := sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑_{x,y} W(x, y) ⟪u_x, v_y⟫` is bounded above by every
   dual certificate `(a : X → ℝ, b : Y → ℝ)` satisfying
   `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`, via `(∑ a + ∑ b) / 2` (`sdpPrimalObj_le_sdpDual`).
2. **SDP strong duality via Hahn–Banach separation (`exists_sdpDual_lt_of_gt`,
   `exists_sdpDual_eq_bilinearOpt`):**
   Separating the compact convex image of the trace-1 positive semidefinite cone under
   `Z ↦ (diag Z, ∑ W_{xy} Z_{xy})` from `(n⁻¹ 1, t / n)` (`t > β*(W)`) via
   `geometric_hahn_banach_closed_point` gives dual variables achieving `< t` and attains the dual
   infimum `β*(W)`.
3. **AM–GM dual balancing and Kronecker dual composition (`exists_balanced_sdpDual`,
   `sdpDualFeasible.kronecker`, `bilinearOpt_kronecker`):**
   Rescaling `(a, b) ↦ (c a, c⁻¹ b)` balances `∑ a = ∑ b ≤ √((∑ a)(∑ b)) ≤ t`, and the
   antidiagonal-cancelling PSD matrix `(1/2) (P₁⁺ ⊗ₖ P₂⁻ + P₁⁻ ⊗ₖ P₂⁺)` submatrix proves
   `β*(W₁ ⊗ₖ W₂) = β*(W₁) · β*(W₂)`.
4. **CSUU Theorem 1 (`xorProd`, `xorPow`, `xorParityPow`):**
   Since `(G₁.xorProd G₂).xorWeightMatrix = G₁.xorWeightMatrix ⊗ₖ G₂.xorWeightMatrix`, we deduce
   `xorBias (G₁.xorProd G₂) = xorBias G₁ * xorBias G₂`,
   `xorBias (G.xorPow k) = xorBias G ^ k`, explicit `quantumValue` formulas, and equality of the
   entangled value with the `k`-bit answer parity game `xorParityPow G k`.
5. **CSUU Theorem 2 (`quantumValue_pow_of_isStrictXORGame`):**
   Expanding the `k`-fold conjunctive acceptance indicator of `G.pow k` over subsets
   `M ⊆ Fin k`, fixing questions outside `M`, and mapping answers by `Cslib.parityOn M` reduces
   each `M`-term to an instance of `G.xorPow M.card` bounded by `G.xorBias ^ M.card` via Theorem 1.
   Summing over all `M` gives `(G.pow k).quantumValue ≤ ((1 + G.xorBias) / 2)^k = ω*(G)^k`,
   matching the independent-play lower bound `pow_quantumValue_le_quantumValue_pow`.

## Main results

* `Cslib.PCP.TwoProverGame.bilinearOpt_kronecker`: exact multiplicativity of the XOR SDP value
  under Kronecker product.
* `Cslib.PCP.TwoProverGame.xorBias_xorProd`: CSUU Theorem 1 for two games,
  `xorBias (G₁.xorProd G₂) = xorBias G₁ * xorBias G₂`.
* `Cslib.PCP.TwoProverGame.xorBias_xorPow`: CSUU Theorem 1 for `k`-fold XOR composition,
  `xorBias (G.xorPow k) = xorBias G ^ k`.
* `Cslib.PCP.TwoProverGame.quantumValue_xorPow`:
  `ω*(G^{⊕k}) = (1 + (2 · ω*(G) - 1)^k) / 2`.
* `Cslib.PCP.TwoProverGame.quantumValue_xorParityPow`: the `(Fin k → Bool)`-answer XOR
  composition has the same entangled value as `G.xorPow k`.
* `Cslib.PCP.TwoProverGame.quantumValue_pow_of_isStrictXORGame`: CSUU Theorem 2 (perfect
  conjunctive parallel repetition), `(G.pow k).quantumValue = G.quantumValue ^ k`.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP

open Matrix Quantum Finset Real
open Cslib.BitString (signVal signVal_xor)
open scoped Kronecker MatrixOrder ComplexOrder

namespace TwoProverGame

section StrictAndDefs

variable {X Y X₁ Y₁ X₂ Y₂ : Type*}

/-- A binary game is a **strict XOR game** when it is an XOR game with a unique winning parity on
every question pair `(x, y)`
([Cleve, Slofstra, Unger, Upadhyay, §2][CleveSlofstraUngerUpadhyay2008]). -/
@[expose] def IsStrictXORGame (G : TwoProverGame X Y Bool Bool) : Prop :=
  G.IsXORGame ∧ ∀ x y, G.accepts x y false false ↔ ¬ G.accepts x y true false

theorem isStrictXORGame_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).IsStrictXORGame := by
  refine ⟨isXORGame_xorGame μ f, fun x y => ?_⟩
  cases h : f x y <;> simp [xorGame, h]

theorem isStrictXORGame_chsh : chsh.IsStrictXORGame :=
  chsh_eq_xorGame ▸ isStrictXORGame_xorGame _ _

theorem isStrictXORGame_oddCycleGame (n : ℕ) [NeZero n] : (oddCycleGame n).IsStrictXORGame :=
  isStrictXORGame_xorGame _ _

theorem IsStrictXORGame.trivialWinProb_eq_half [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) :
    G.trivialWinProb = 1 / 2 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [trivialWinProb_eq_sum hG.1]
  have h1 (x : X) (y : Y) :
      ((if G.accepts x y false false then (1 : ℝ) else 0) +
        (if G.accepts x y true false then 1 else 0)) = 1 := by
    by_cases ht : G.accepts x y true false
    · have hf : ¬ G.accepts x y false false := fun h => (hG.2 x y).mp h ht
      simp [ht, hf]
    · have hf : G.accepts x y false false := (hG.2 x y).mpr ht
      simp [ht, hf]
  simp_rw [h1, mul_one]
  have hsum : (∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal) = 1 := by
    rw [← Fintype.sum_prod_type (f := fun p => (G.questions p).toReal)]
    exact Cslib.Probability.PMF.sum_toReal G.questions
  rw [hsum, mul_one]

theorem IsStrictXORGame.xorCoeff_eq_signVal {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsStrictXORGame) (x : X) (y : Y) :
    G.xorCoeff x y = signVal (decide (G.accepts x y true false)) := by
  unfold xorCoeff
  by_cases ht : G.accepts x y true false
  · have hf : ¬ G.accepts x y false false := fun h => (hG.2 x y).mp h ht
    simp [ht, hf, signVal]
  · have hf : G.accepts x y false false := (hG.2 x y).mpr ht
    simp [ht, hf, signVal]

/-- The **entangled XOR bias** `β*(G) := 2 · (ω*(G) - τ(G))`
([Cleve, Slofstra, Unger, Upadhyay, §2][CleveSlofstraUngerUpadhyay2008]). For a strict XOR game,
`β*(G) = 2 · ω*(G) - 1`. -/
noncomputable def xorBias (G : TwoProverGame X Y Bool Bool) : ℝ :=
  2 * (G.quantumValue - G.trivialWinProb)

theorem xorBias_eq (G : TwoProverGame X Y Bool Bool) :
    G.xorBias = 2 * (G.quantumValue - G.trivialWinProb) := by
  rw [xorBias]

theorem IsStrictXORGame.xorBias_eq [Finite X] [Finite Y] {G : TwoProverGame X Y Bool Bool}
    (hG : G.IsStrictXORGame) : G.xorBias = 2 * G.quantumValue - 1 := by
  rw [xorBias, hG.trivialWinProb_eq_half]
  ring

theorem IsStrictXORGame.quantumValue_eq_half_add_half_bias [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) :
    G.quantumValue = (1 + G.xorBias) / 2 := by
  rw [hG.xorBias_eq]
  ring

theorem xorBias_nonneg [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    0 ≤ G.xorBias := by
  have h1 := trivialWinProb_le_value hG
  have h2 := G.value_le_quantumValue
  unfold xorBias
  linarith

theorem xorBias_chsh : chsh.xorBias = √2 / 2 := by
  rw [xorBias, quantumValue_sub_trivialWinProb_chsh, value_chsh, trivialWinProb_chsh]
  ring

/-- The **XOR product** `G₁ ⊕ G₂` of two binary games: independent questions `(x₁, y₁) ~ π₁` and
`(x₂, y₂) ~ π₂`, accepted when `a ^^ b` equals the XOR of the two target bits
([Cleve, Slofstra, Unger, Upadhyay, §1][CleveSlofstraUngerUpadhyay2008]). -/
noncomputable def xorProd (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) :
    TwoProverGame (X₁ × X₂) (Y₁ × Y₂) Bool Bool where
  questions := G₁.questions.bind fun p₁ =>
    G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))
  accepts x y a b := open scoped Classical in
    (a ^^ b) = (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false))

@[simp] theorem xorProd_questions (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) :
    (G₁.xorProd G₂).questions =
      G₁.questions.bind fun p₁ => G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2)) := by
  rw [xorProd]

theorem xorProd_accepts (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool)
    [∀ x y a b, Decidable (G₁.accepts x y a b)] [∀ x y a b, Decidable (G₂.accepts x y a b)]
    (x : X₁ × X₂) (y : Y₁ × Y₂) (a b : Bool) :
    (G₁.xorProd G₂).accepts x y a b ↔
      (a ^^ b) =
        (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false)) := by
  rw [xorProd]
  convert Iff.rfl

theorem isStrictXORGame_xorProd (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) :
    (G₁.xorProd G₂).IsStrictXORGame := by
  classical
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · simp [xorProd]
  · cases decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false) <;>
      simp [xorProd]

theorem xorProd_questions_toReal (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) (x : X₁ × X₂) (y : Y₁ × Y₂) :
    ((G₁.xorProd G₂).questions (x, y)).toReal =
      (G₁.questions (x.1, y.1)).toReal * (G₂.questions (x.2, y.2)).toReal := by
  classical
  have hmap : (G₁.questions.bind fun p₁ =>
      G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))) (x, y) =
      G₁.questions (x.1, y.1) * G₂.questions (x.2, y.2) := by
    rw [PMF.bind_apply]
    have hinner (p₁ : X₁ × Y₁) :
        (G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))) (x, y) =
          if p₁ = (x.1, y.1) then G₂.questions (x.2, y.2) else 0 := by
      rw [PMF.map_apply]
      by_cases hp : p₁ = (x.1, y.1)
      · subst hp
        simp only [↓reduceIte]
        rw [tsum_eq_single (x.2, y.2)]
        · simp
        · intro p₂ hp₂
          split_ifs with h
          · exfalso
            apply hp₂
            ext
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.1.2) h).symm
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.2.2) h).symm
          · rfl
      · simp only [hp, ↓reduceIte]
        have h0 (p₂ : X₂ × Y₂) :
            (if (x, y) = ((p₁.1, p₂.1), (p₁.2, p₂.2)) then G₂.questions p₂ else 0) = 0 := by
          split_ifs with h
          · exfalso
            apply hp
            ext
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.1.1) h).symm
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.2.1) h).symm
          · rfl
        exact (tsum_congr fun p₂ => by convert h0 p₂).trans tsum_zero
    simp_rw [hinner]
    rw [tsum_eq_single (x.1, y.1)]
    · simp
    · intro p₁ hp₁; simp [hp₁]
  rw [xorProd, hmap, ENNReal.toReal_mul]

theorem xorWeightMatrix_xorProd
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    [∀ x y a b, Decidable (G₁.accepts x y a b)] [∀ x y a b, Decidable (G₂.accepts x y a b)]
    [∀ x y a b, Decidable ((G₁.xorProd G₂).accepts x y a b)]
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).xorWeightMatrix = G₁.xorWeightMatrix ⊗ₖ G₂.xorWeightMatrix := by
  ext x y
  rw [xorWeightMatrix_apply, Matrix.kroneckerMap_apply, xorWeightMatrix_apply,
    xorWeightMatrix_apply, xorProd_questions_toReal,
    (isStrictXORGame_xorProd G₁ G₂).xorCoeff_eq_signVal x y, h₁.xorCoeff_eq_signVal x.1 y.1,
    h₂.xorCoeff_eq_signVal x.2 y.2]
  have hdec : decide ((G₁.xorProd G₂).accepts x y true false) =
      (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false)) := by
    by_cases h1 : G₁.accepts x.1 y.1 true false <;>
      by_cases h2 : G₂.accepts x.2 y.2 true false <;>
      simp [xorProd, h1, h2]
  rw [hdec, signVal_xor]
  ring

/-- The **`k`-fold XOR composition** `G^{⊕k}` as a single-bit XOR game: the verifier draws `k`
independent question pairs via `(G.pow k).questions` and accepts iff `a ^^ b` equals the parity of
the `k` coordinate target bits
([Cleve, Slofstra, Unger, Upadhyay, §1][CleveSlofstraUngerUpadhyay2008]). -/
noncomputable def xorPow [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    TwoProverGame (Fin k → X) (Fin k → Y) Bool Bool where
  questions := (G.pow k).questions
  accepts x y a b := open scoped Classical in
    (a ^^ b) = Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false)

@[simp] theorem xorPow_questions [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorPow k).questions = (G.pow k).questions := by
  rw [xorPow]

theorem xorPow_accepts [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Bool) :
    (G.xorPow k).accepts x y a b ↔
      (a ^^ b) = Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) := by
  rw [xorPow]
  convert Iff.rfl

/-- The **`k`-fold XOR composition** with `k`-bit answers `(Fin k → Bool)`: Alice and Bob each
output `k` bits, and the verifier accepts iff the overall parity of all `2k` answer bits equals the
parity of the `k` coordinate target bits. -/
noncomputable def xorParityPow [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    TwoProverGame (Fin k → X) (Fin k → Y) (Fin k → Bool) (Fin k → Bool) where
  questions := (G.pow k).questions
  accepts x y a b := open scoped Classical in
    (Cslib.parity k a ^^ Cslib.parity k b) =
      Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false)

@[simp] theorem xorParityPow_questions [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)
    (k : ℕ) :
    (G.xorParityPow k).questions = (G.pow k).questions := by
  rw [xorParityPow]

theorem xorParityPow_accepts [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
    (G.xorParityPow k).accepts x y a b ↔
      (Cslib.parity k a ^^ Cslib.parity k b) =
        Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) := by
  rw [xorParityPow]
  convert Iff.rfl

theorem isStrictXORGame_xorPow [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorPow k).IsStrictXORGame := by
  classical
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · simp [xorPow]
  · cases Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) <;> simp [xorPow]

end StrictAndDefs

/-! ### Bipartite correlation SDP: weak duality, strong duality, and Kronecker multiplicativity -/

section BilinearSDP

variable {X Y : Type*}

/-- Dual certificate matrix `[[Diag(a), -W], [-Wᵀ, Diag(b)]]` for the bipartite correlation SDP. -/
private noncomputable def sdpDualMat (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  open scoped Classical in
  Matrix.fromBlocks (Matrix.diagonal a) (-W) (-Wᵀ) (Matrix.diagonal b)

/-- Dual feasibility in the CSUU XOR-game SDP: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`. -/
def sdpDualFeasible [Finite X] [Finite Y] (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) : Prop :=
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  (sdpDualMat W a b).PosSemidef

theorem sdpDualFeasible_iff_posSemidef [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      let _ := Fintype.ofFinite X
      let _ := Fintype.ofFinite Y
      open scoped Classical in
      (Matrix.fromBlocks (Matrix.diagonal a) (-W) (-Wᵀ) (Matrix.diagonal b)).PosSemidef := by
  rfl

/-- Primal correlation objective `∑ x y, W x y * ⟪u x, v y⟫`. -/
noncomputable def sdpPrimalObj [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y)

@[simp] theorem sdpPrimalObj_eq [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)) :
    sdpPrimalObj W u v = ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y) := by
  rw [sdpPrimalObj]

private theorem sdpDualMat_dotProduct_mulVec [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    star (Sum.elim f g) ⬝ᵥ (sdpDualMat W a b *ᵥ Sum.elim f g) =
      ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  classical
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sdpDualMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply]
  have hdiagX (x : X) : (∑ x' : X, Matrix.diagonal a x x' * f x') = a x * f x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [Matrix.diagonal_apply_ne _ (Ne.symm hx')]
    · simp
  have hdiagY (y : Y) : (∑ y' : Y, Matrix.diagonal b y y' * g y') = b y * g y := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [Matrix.diagonal_apply_ne _ (Ne.symm hy')]
    · simp
  simp_rw [hdiagX, hdiagY]
  sum_ring

private theorem sdpDualFeasible.eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (f : X → ℝ) (g : Y → ℝ) :
    0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
      2 * ∑ x : X, ∑ y : Y, W x y * f x * g y := by
  have hpsd : (sdpDualMat W a b).PosSemidef := by
    rw [sdpDualFeasible] at h
    convert h
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Sum.elim f g)
  rwa [sdpDualMat_dotProduct_mulVec] at hq

theorem sdpDualFeasible.nonneg_left [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (x : X) : 0 ≤ a x := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simpa [Pi.single_apply, mul_ite, ite_pow] using
    h.eval_nonneg (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) 0

theorem sdpDualFeasible.nonneg_right [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) (y : Y) : 0 ≤ b y := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simpa [Pi.single_apply, mul_ite, ite_pow] using
    h.eval_nonneg 0 (Pi.single (M := fun _ => ℝ) y (1 : ℝ))

private theorem sum_le_of_norm_le_one {ι : Type*} [Fintype ι] {m : ℕ}
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (u : ι → EuclideanSpace ℝ (Fin m))
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∑ k : Fin m, ∑ i : ι, c i * (u i).ofLp k ^ 2) ≤ ∑ i : ι, c i := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  have hnorm : ∑ k : Fin m, (u i).ofLp k ^ 2 ≤ 1 := by
    have hsq : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u i), hu i]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  calc c i * ∑ k : Fin m, (u i).ofLp k ^ 2 ≤ c i * 1 :=
        mul_le_mul_of_nonneg_left hnorm (hc i)
    _ = c i := mul_one _

/-- **Weak SDP duality**: every dual certificate `(a, b)` bounds `sdpPrimalObj W u v` by
`(∑ a + ∑ b) / 2` for vectors of norm at most `1`. -/
theorem sdpPrimalObj_le_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {m : ℕ} (u : X → EuclideanSpace ℝ (Fin m))
    (v : Y → EuclideanSpace ℝ (Fin m)) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 := by
  have hcoord (k : Fin m) :
      2 * ∑ x : X, ∑ y : Y, W x y * (u x).ofLp k * (v y).ofLp k ≤
        ∑ x : X, a x * (u x).ofLp k ^ 2 + ∑ y : Y, b y * (v y).ofLp k ^ 2 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2
      (Sum.elim (fun x => (u x).ofLp k) (fun y => (v y).ofLp k))
    rw [sdpDualMat_dotProduct_mulVec] at hq
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcoord k
  have hlhs : (∑ k : Fin m, 2 * ∑ x : X, ∑ y : Y, W x y * (u x).ofLp k * (v y).ofLp k) =
      2 * sdpPrimalObj W u v := by
    sum_ring [sdpPrimalObj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hrhs_x := sum_le_of_norm_le_one h.nonneg_left u hu
  have hrhs_y := sum_le_of_norm_le_one h.nonneg_right v hv
  rw [hlhs, Finset.sum_add_distrib] at hsum
  linarith

private theorem sdpDualMat_isSymm (W : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    (sdpDualMat W a b).IsHermitian := by
  ext p q
  cases p with
  | inl x => cases q with
    | inl x' =>
      by_cases h : x' = x <;> simp [sdpDualMat, Matrix.conjTranspose_apply, h, Ne.symm]
    | inr y' => simp [sdpDualMat, Matrix.conjTranspose_apply]
  | inr y => cases q with
    | inl x' => simp [sdpDualMat, Matrix.conjTranspose_apply]
    | inr y' =>
      by_cases h : y' = y <;> simp [sdpDualMat, Matrix.conjTranspose_apply, h, Ne.symm]

private theorem sdpDualFeasible.of_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : ∀ (f : X → ℝ) (g : Y → ℝ),
      0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y) :
    sdpDualFeasible W a b := by
  classical
  have hpsd : (sdpDualMat W a b).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨sdpDualMat_isSymm W a b, fun z => ?_⟩
    have hrep : z = Sum.elim (fun x => z (Sum.inl x)) (fun y => z (Sum.inr y)) := by
      ext p; cases p <;> rfl
    rw [hrep, sdpDualMat_dotProduct_mulVec]
    exact h _ _
  rw [sdpDualFeasible]
  convert hpsd

/-- Quadratic-form characterization of `sdpDualFeasible`: `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`
holds iff `2 ∑_{x,y} W_{xy} f_x g_y ≤ ∑_x a_x f_x² + ∑_y b_y g_y²` for all real vectors `f, g`. -/
theorem sdpDualFeasible_iff_eval_nonneg [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ} :
    sdpDualFeasible W a b ↔
      ∀ (f : X → ℝ) (g : Y → ℝ),
        0 ≤ ∑ x : X, a x * f x ^ 2 + ∑ y : Y, b y * g y ^ 2 -
          2 * ∑ x : X, ∑ y : Y, W x y * f x * g y :=
  ⟨fun h => h.eval_nonneg, sdpDualFeasible.of_eval_nonneg⟩

theorem sdpDualFeasible.neg [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) : sdpDualFeasible (-W) a b := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
  simpa [neg_mul, mul_neg, neg_sq] using h.eval_nonneg f (-g)

theorem sdpDualFeasible.kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {W₁ : Matrix X₁ Y₁ ℝ} {a₁ : X₁ → ℝ} {b₁ : Y₁ → ℝ}
    {W₂ : Matrix X₂ Y₂ ℝ} {a₂ : X₂ → ℝ} {b₂ : Y₂ → ℝ}
    (h₁ : sdpDualFeasible W₁ a₁ b₁) (h₂ : sdpDualFeasible W₂ a₂ b₂) :
    sdpDualFeasible (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  let Q : Matrix ((X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)) ((X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)) ℝ :=
    (1 / 2 : ℝ) • ((sdpDualMat (-W₁) a₁ b₁ ⊗ₖ sdpDualMat W₂ a₂ b₂) +
      (sdpDualMat W₁ a₁ b₁ ⊗ₖ sdpDualMat (-W₂) a₂ b₂))
  have hQ : Q.PosSemidef := by
    dsimp only [Q]
    exact ((Matrix.PosSemidef.kronecker h₁.neg h₂).add
      (Matrix.PosSemidef.kronecker h₁ h₂.neg)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let emb : (X₁ × X₂) ⊕ (Y₁ × Y₂) → (X₁ ⊕ Y₁) × (X₂ ⊕ Y₂)
    | Sum.inl x => (Sum.inl x.1, Sum.inl x.2)
    | Sum.inr y => (Sum.inr y.1, Sum.inr y.2)
  have hsub : (Q.submatrix emb emb).PosSemidef := hQ.submatrix emb
  have heq : Q.submatrix emb emb =
      sdpDualMat (W₁ ⊗ₖ W₂) (fun x => a₁ x.1 * a₂ x.2) (fun y => b₁ y.1 * b₂ y.2) := by
    ext p q
    cases p with
    | inl x => cases q with
      | inl x' =>
        by_cases h1 : x.1 = x'.1
        · by_cases h2 : x.2 = x'.2
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1, h2]
            ring
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h2]
        · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1]
      | inr y' =>
        simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.kroneckerMap_apply]
        ring
    | inr y => cases q with
      | inl x' =>
        simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.kroneckerMap_apply]
        ring
      | inr y' =>
        by_cases h1 : y.1 = y'.1
        · by_cases h2 : y.2 = y'.2
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1, h2]
            ring
          · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
              Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h2]
        · simp [Q, emb, sdpDualMat, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff, h1]
  rw [sdpDualFeasible, ← heq]
  exact hsub

theorem sdpDualFeasible.rescale [Finite X] [Finite Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {c : ℝ} (hc : 0 < c) :
    sdpDualFeasible W (c • a) (c⁻¹ • b) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
  have hz := h.eval_nonneg (fun x => √c * f x) (fun y => (√c)⁻¹ * g y)
  have hsqrt_ne : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have heq :
      (∑ x : X, (c • a) x * f x ^ 2 + ∑ y : Y, (c⁻¹ • b) y * g y ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * f x * g y) =
      (∑ x : X, a x * (√c * f x) ^ 2 + ∑ y : Y, b y * ((√c)⁻¹ * g y) ^ 2 -
        2 * ∑ x : X, ∑ y : Y, W x y * (√c * f x) * ((√c)⁻¹ * g y)) := by
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hsq]; ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hsq]; ring
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      field_simp [hsqrt_ne]
  rw [heq]
  exact hz

/-- **AM–GM dual balancing**
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]):
any dual certificate with objective at most `t` rescales to a balanced certificate with
`∑ a' ≤ t` and `∑ b' ≤ t`. -/
theorem exists_balanced_sdpDual [Fintype X] [Fintype Y]
    {W : Matrix X Y ℝ} {a : X → ℝ} {b : Y → ℝ}
    (h : sdpDualFeasible W a b) {t : ℝ}
    (hle : ((∑ x : X, a x) + ∑ y : Y, b y) / 2 ≤ t) :
    ∃ a' : X → ℝ, ∃ b' : Y → ℝ,
      sdpDualFeasible W a' b' ∧ (∑ x : X, a' x) ≤ t ∧ (∑ y : Y, b' y) ≤ t := by
  classical
  set A : ℝ := ∑ x : X, a x
  set B : ℝ := ∑ y : Y, b y
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ => h.nonneg_left x
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => h.nonneg_right y
  have ht_nn : 0 ≤ t := by linarith
  have hW_zero (h0 : A = 0 ∨ B = 0) : W = 0 := by
    ext x y
    have hnorm := h.norm_apply_le_sqrt_mul_sqrt (Sum.inl x) (Sum.inr y)
    simp only [sdpDualMat, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.diagonal_apply_eq,
      Real.norm_eq_abs, RCLike.re_to_real, abs_neg] at hnorm
    have hsq : W x y ^ 2 ≤ a x * b y := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (h.nonneg_left x),
        Real.sq_sqrt (h.nonneg_right y)] at h2
    have hprod0 : a x * b y = 0 := by
      rcases h0 with hA0 | hB0
      · have hax := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => h.nonneg_left x').mp
          hA0 x (Finset.mem_univ x)
        rw [hax, zero_mul]
      · have hby := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => h.nonneg_right y').mp
          hB0 y (Finset.mem_univ y)
        rw [hby, mul_zero]
    exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans_eq hprod0) (sq_nonneg _))
  have hz_mat : sdpDualMat (0 : Matrix X Y ℝ) 0 0 = 0 := by
    ext p q; cases p <;> cases q <;> simp [sdpDualMat]
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hW0 : W = 0 := hW_zero (Or.inl hA0.symm)
    refine ⟨0, 0, ?_, by simp [ht_nn], by simp [ht_nn]⟩
    rw [sdpDualFeasible, hW0, hz_mat]
    exact Matrix.PosSemidef.zero
  · rcases hB_nn.eq_or_lt with hB0 | hB_pos
    · have hW0 : W = 0 := hW_zero (Or.inr hB0.symm)
      refine ⟨0, 0, ?_, by simp [ht_nn], by simp [ht_nn]⟩
      rw [sdpDualFeasible, hW0, hz_mat]
      exact Matrix.PosSemidef.zero
    · let c : ℝ := √(B / A)
      have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      refine ⟨c • a, c⁻¹ • b, h.rescale hc, ?_, ?_⟩
      · have hsum_a : ∑ x : X, (c • a) x = √(A * B) := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          change c * A = √(A * B)
          dsimp only [c]
          have hsqA : √A * √A = A := Real.mul_self_sqrt hA_nn
          have hsqrtA_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          calc √(B / A) * A = (√B / √A) * A := by rw [Real.sqrt_div hB_nn]
            _ = (√B / √A) * (√A * √A) := by rw [hsqA]
            _ = √A * √B := by rw [← mul_assoc, div_mul_cancel₀ _ hsqrtA_ne, mul_comm]
            _ = √(A * B) := (Real.sqrt_mul hA_nn B).symm
        rw [hsum_a, Real.sqrt_le_left ht_nn]
        nlinarith [sq_nonneg (A - B)]
      · have hsum_b : ∑ y : Y, (c⁻¹ • b) y = √(A * B) := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          change c⁻¹ * B = √(A * B)
          dsimp only [c]
          have hsqB : √B * √B = B := Real.mul_self_sqrt hB_nn
          have hsqrtB_ne : √B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          calc (√(B / A))⁻¹ * B = (√A / √B) * B := by rw [Real.sqrt_div hB_nn, inv_div]
            _ = (√A / √B) * (√B * √B) := by rw [hsqB]
            _ = √A * √B := by rw [← mul_assoc, div_mul_cancel₀ _ hsqrtB_ne]
            _ = √(A * B) := (Real.sqrt_mul hA_nn B).symm
        rw [hsum_b, Real.sqrt_le_left ht_nn]
        nlinarith [sq_nonneg (A - B)]

variable [Fintype X] [Fintype Y]

/-- Maximum bipartite correlation value `β*(W) = sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑ x y, W x y ⟪u_x, v_y⟫`
realized over Euclidean space of dimension `|X| + |Y|`. -/
noncomputable def bilinearOpt (W : Matrix X Y ℝ) : ℝ :=
  ⨆ (p : (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
      (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1)),
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (p.2 y)

theorem bilinearOpt_eq_ciSup (W : Matrix X Y ℝ) :
    bilinearOpt W =
      ⨆ (p : (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
          (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1)),
        ∑ x : X, ∑ y : Y, W x y *
          inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) := by
  rfl

private theorem sphere_nonempty (m : ℕ) (hm : 0 < m) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩

private theorem continuous_bilinear_sphere (W : Matrix X Y ℝ) :
    Continuous fun p :
        (X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) ×
        (Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1) =>
      ∑ x : X, ∑ y : Y, W x y *
        inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) :=
  continuous_finsetSum Finset.univ fun x _ =>
    continuous_finsetSum Finset.univ fun y _ =>
      continuous_const.mul <| Continuous.inner
        (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst))
        (continuous_subtypeVal.comp ((continuous_apply y).comp continuous_snd))

private theorem bilinearOpt_eq_zero_of_isEmpty {X Y : Type*} [Fintype X] [Fintype Y]
    (h : IsEmpty (X ⊕ Y)) (W : Matrix X Y ℝ) : bilinearOpt W = 0 := by
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) 1
  have : Nonempty ((X → Sph) × (Y → Sph)) :=
    ⟨(fun x => (h.elim (Sum.inl x)), fun y => (h.elim (Sum.inr y)))⟩
  rw [bilinearOpt]
  have h0 : ∀ p : (X → Sph) × (Y → Sph),
      ∑ x : X, ∑ y : Y, W x y *
        inner ℝ (p.1 x : EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))) (p.2 y) = 0 :=
    fun _ => Finset.sum_eq_zero fun x _ => (h.elim (Sum.inl x))
  simp only [h0, ciSup_const]

theorem exists_bilinearOpt_attained (W : Matrix X Y ℝ) :
    ∃ (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
      (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y)))),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ sdpPrimalObj W u v = bilinearOpt W := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | hXY
  · refine ⟨fun x => hE.elim (Sum.inl x), fun y => hE.elim (Sum.inr y),
      fun x => hE.elim (Sum.inl x), fun y => hE.elim (Sum.inr y), ?_⟩
    rw [bilinearOpt_eq_zero_of_isEmpty hE]
    exact Finset.sum_eq_zero fun x _ => hE.elim (Sum.inl x)
  have : Nonempty (X ⊕ Y) := hXY
  let d := Fintype.card (X ⊕ Y)
  have hd_pos : 0 < d := Fintype.card_pos
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have : Nonempty Sph := sphere_nonempty d hd_pos
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F := fun p : (X → Sph) × (Y → Sph) =>
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (p.1 x : EuclideanSpace ℝ (Fin d)) (p.2 y)
  have hF_cont : Continuous F := continuous_bilinear_sphere W
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.continuousOn
  have hF_eq : F (u₀, v₀) = bilinearOpt W := by
    apply le_antisymm
    · have hbdd : BddAbove (Set.range F) :=
        (Set.image_univ ▸ isCompact_univ.image hF_cont).bddAbove
      exact le_ciSup hbdd (u₀, v₀)
    · exact ciSup_le fun p => isMaxOn_iff.mp hmax p (Set.mem_univ p)
  exact ⟨fun x => (u₀ x).val, fun y => (v₀ y).val,
    fun x => mem_sphere_zero_iff_norm.mp (u₀ x).property,
    fun y => mem_sphere_zero_iff_norm.mp (v₀ y).property, hF_eq⟩

private theorem sdpPrimalObj_unit_le_bilinearOpt (W : Matrix X Y ℝ)
    (u : X → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
    (v : Y → EuclideanSpace ℝ (Fin (Fintype.card (X ⊕ Y))))
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W := by
  let d := Fintype.card (X ⊕ Y)
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let p0 : (X → Sph) × (Y → Sph) :=
    (fun x => ⟨u x, mem_sphere_zero_iff_norm.mpr (hu x)⟩,
     fun y => ⟨v y, mem_sphere_zero_iff_norm.mpr (hv y)⟩)
  have hbdd : BddAbove (Set.range fun p : (X → Sph) × (Y → Sph) =>
      ∑ x : X, ∑ y : Y, W x y *
        inner ℝ (p.1 x : EuclideanSpace ℝ (Fin d)) (p.2 y)) :=
    (Set.image_univ ▸ isCompact_univ.image (continuous_bilinear_sphere W)).bddAbove
  exact le_ciSup hbdd p0

theorem sdpPrimalObj_le_bilinearOpt (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m))
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W := by
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_fin_unit_vectors_of_norm_le_one u v hu hv
  have hsum : sdpPrimalObj W u v = sdpPrimalObj W u' v' :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hinner x y]
  exact hsum ▸ sdpPrimalObj_unit_le_bilinearOpt W u' v' hu' hv'

theorem bilinearOpt_nonneg (W : Matrix X Y ℝ) : 0 ≤ bilinearOpt W := by
  by_cases hXY : Nonempty (X ⊕ Y)
  · let d := Fintype.card (X ⊕ Y)
    have hd_pos : 0 < d := Fintype.card_pos
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hpos := sdpPrimalObj_le_bilinearOpt W (fun _ => e) (fun _ => e)
      (fun _ => he.le) (fun _ => he.le)
    have hneg := sdpPrimalObj_le_bilinearOpt W (fun _ => -e) (fun _ => e)
      (fun _ => by simpa [norm_neg] using he.le) (fun _ => he.le)
    have hopp : sdpPrimalObj W (fun _ => -e) (fun _ => e) =
        -sdpPrimalObj W (fun _ => e) (fun _ => e) := by
      simp only [sdpPrimalObj, inner_neg_left, mul_neg, Finset.sum_neg_distrib]
    linarith
  · rw [bilinearOpt_eq_zero_of_isEmpty (not_nonempty_iff.mp hXY)]

private theorem isCompact_traceOne_posSemidef (ι : Type*) [Fintype ι] :
    let Bset : Set ((ι × ι) → ℝ) :=
      {Z | (Matrix.of fun i j => Z (i, j)).PosSemidef ∧ ∑ i : ι, Z (i, i) = 1}
    Convex ℝ Bset ∧ IsCompact Bset := by
  classical
  let toMat (Z : (ι × ι) → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => Z (i, j)
  let Bset : Set ((ι × ι) → ℝ) := {Z | (toMat Z).PosSemidef ∧ ∑ i : ι, Z (i, i) = 1}
  have hB_conv : Convex ℝ Bset := by
    rintro Z₁ ⟨h1_psd, h1_tr⟩ Z₂ ⟨h2_psd, h2_tr⟩ c d hc hd _
    refine ⟨?_, ?_⟩
    · have hmat : toMat (c • Z₁ + d • Z₂) = c • toMat Z₁ + d • toMat Z₂ := by
        ext i j; simp [toMat]
      exact hmat ▸ (h1_psd.smul hc).add (h2_psd.smul hd)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        h1_tr, h2_tr]
      linarith
  have hB_closed : IsClosed Bset := by
    have hcont : Continuous toMat :=
      continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
    have htr : IsClosed {Z : (ι × ι) → ℝ | ∑ i : ι, Z (i, i) = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply (i, i))
        continuous_const
    exact (isClosed_setOfPred_posSemidef.preimage hcont).inter htr
  have hB_sub : Bset ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    rintro Z ⟨hZ_psd, hZ_tr⟩ ⟨i, j⟩ _
    have hdiag_le (k : ι) : Z (k, k) ≤ 1 :=
      hZ_tr ▸ Finset.single_le_sum (fun k' _ => hZ_psd.diag_nonneg (i := k')) (Finset.mem_univ k)
    have hnorm := hZ_psd.norm_apply_le_sqrt_mul_sqrt i j
    simp only [toMat, Matrix.of_apply, Real.norm_eq_abs, RCLike.re_to_real] at hnorm
    refine abs_le.mp (hnorm.trans ?_)
    simpa using mul_le_mul (Real.sqrt_le_one.mpr (hdiag_le i))
      (Real.sqrt_le_one.mpr (hdiag_le j)) (Real.sqrt_nonneg _) zero_le_one
  exact ⟨hB_conv, (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hB_closed hB_sub⟩

/-- **SDP strong duality (strictly separating above `β*(W)`)** via Hahn–Banach separation on the
compact convex trace-1 slice of the positive semidefinite cone: for every `t > bilinearOpt W`,
there exists a dual certificate `(a, b)` with `(∑ a + ∑ b) / 2 < t`. -/
theorem exists_sdpDual_lt_of_gt (W : Matrix X Y ℝ) {t : ℝ}
    (ht : bilinearOpt W < t) :
    ∃ (a : X → ℝ) (b : Y → ℝ), sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 < t := by
  classical
  have ht_pos : 0 < t := (bilinearOpt_nonneg W).trans_lt ht
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | hXY
  · refine ⟨0, 0, ?_, by simpa using ht_pos⟩
    rw [sdpDualFeasible]
    have h0 : sdpDualMat W 0 0 = 0 := by ext i; exact hE.elim i
    exact h0 ▸ Matrix.PosSemidef.zero
  have : Nonempty (X ⊕ Y) := hXY
  let ι := X ⊕ Y
  let toMat (Z : (ι × ι) → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => Z (i, j)
  let Bset : Set ((ι × ι) → ℝ) := {Z | (toMat Z).PosSemidef ∧ ∑ i : ι, Z (i, i) = 1}
  obtain ⟨hB_conv, hB_compact⟩ := isCompact_traceOne_posSemidef ι
  let Φ : ((ι × ι) → ℝ) →L[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun := fun Z => (fun i => Z (i, i), ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x, Sum.inr y))
      map_add' := fun Z₁ Z₂ => by
        ext
        · simp
        · simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Z => by
        ext
        · simp
        · sum_ring [Prod.smul_snd, RingHom.id_apply, smul_eq_mul, Pi.smul_apply]
      cont := Continuous.prodMk (continuous_pi fun i => continuous_apply (i, i)) <|
        continuous_finsetSum Finset.univ fun x _ =>
          continuous_finsetSum Finset.univ fun y _ =>
            continuous_const.mul (continuous_apply (Sum.inl x, Sum.inr y)) }
  let S : Set ((ι → ℝ) × ℝ) := Φ '' Bset
  have hS_conv : Convex ℝ S := hB_conv.linear_image Φ.toLinearMap
  have hS_compact : IsCompact S := hB_compact.image Φ.continuous
  have hS_closed : IsClosed S := hS_compact.isClosed
  let n : ℝ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let q : (ι → ℝ) × ℝ := (fun _ => n⁻¹, t * n⁻¹)
  have hq_not : q ∉ S := by
    rintro ⟨Z, ⟨hZ_psd, _⟩, hΦZ⟩
    have hZ_diag (i : ι) : Z (i, i) = n⁻¹ := congrFun (congrArg Prod.fst hΦZ) i
    have hZ_obj : ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x, Sum.inr y) = t * n⁻¹ :=
      congrArg Prod.snd hΦZ
    let M : Matrix ι ι ℝ := n • toMat Z
    have hM_psd : M.PosSemidef := hZ_psd.smul hn_pos.le
    have hM_diag (i : ι) : M i i = 1 := by
      simp [M, toMat, hZ_diag i, mul_inv_cancel₀ hn_pos.ne']
    obtain ⟨u, v, hu, hv, huv⟩ := exists_fin_unit_vectors_of_posSemidef hM_psd hM_diag
    have hle : sdpPrimalObj W u v ≤ bilinearOpt W := sdpPrimalObj_unit_le_bilinearOpt W u v hu hv
    have hM_obj : sdpPrimalObj W u v = t := by
      have hmul : (∑ x : X, ∑ y : Y, W x y * M (Sum.inl x) (Sum.inr y)) =
          n * ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x, Sum.inr y) := by
        sum_ring [M, toMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [show sdpPrimalObj W u v = ∑ x : X, ∑ y : Y, W x y * M (Sum.inl x) (Sum.inr y) from
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [huv x y],
        hmul, hZ_obj, mul_comm t n⁻¹, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    linarith
  obtain ⟨f, s, hfS, hfq⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hq_not
  let c : ι → ℝ := fun i => f (Pi.single (M := fun _ => ℝ) i (1 : ℝ), 0)
  let α : ℝ := f (0, 1)
  let fL : (ι → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)
  have hf_eq (d : ι → ℝ) (r : ℝ) : f (d, r) = (∑ i : ι, c i * d i) + α * r := by
    have hsplit : (d, r) = (d, (0 : ℝ)) + r • ((0 : ι → ℝ), (1 : ℝ)) := by
      apply Prod.ext <;> simp
    have hd : d = ∑ i : ι, d i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    change fL d + r * α = (∑ i : ι, c i * d i) + α * r
    conv_lhs => rw [hd, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    · exact mul_comm r α
  let Z₀ : (ι × ι) → ℝ := fun p => if p.1 = p.2 then n⁻¹ else 0
  have hZ₀_mem : Z₀ ∈ Bset := by
    refine ⟨?_, ?_⟩
    · have hm : toMat Z₀ = n⁻¹ • (1 : Matrix ι ι ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [toMat, Z₀, hij]
      rw [hm]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn_pos.le)
    · simp [Z₀, n]
  have hf0 := hfS (Φ Z₀) ⟨Z₀, hZ₀_mem, rfl⟩
  have hΦ0 : Φ Z₀ = (fun _ => n⁻¹, 0) := by
    apply Prod.ext
    · ext i; simp [Φ, Z₀]
    · simp [Φ, Z₀]
  rw [hΦ0, hf_eq] at hf0
  rw [hf_eq] at hfq
  have hα_pos : 0 < α := by
    have hmul : 0 < α * (t * n⁻¹) := by linarith
    have htn : 0 < t * n⁻¹ := mul_pos ht_pos (inv_pos.mpr hn_pos)
    exact (mul_pos_iff_of_pos_right htn).mp hmul
  let m : ι → ℝ := fun i => (s - c i) / α
  let a : X → ℝ := fun x => 2 * m (Sum.inl x)
  let b : Y → ℝ := fun y => 2 * m (Sum.inr y)
  refine ⟨a, b, ?_, ?_⟩
  · refine sdpDualFeasible.of_eval_nonneg fun f g => ?_
    let v : ι → ℝ := Sum.elim f g
    let nv : ℝ := ∑ i : ι, v i ^ 2
    have hnv_nn : 0 ≤ nv := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hnv_nn.eq_or_lt with hnv0 | hnv_pos
    · have hv0 (i : ι) : v i = 0 := by
        have hi : v i ^ 2 ≤ 0 := (Finset.single_le_sum (fun k _ => sq_nonneg (v k))
          (Finset.mem_univ i)).trans hnv0.symm.le
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
      have hf0 (x : X) : f x = 0 := hv0 (Sum.inl x)
      have hg0 (y : Y) : g y = 0 := hv0 (Sum.inr y)
      simp [hf0, hg0]
    · let Zv : (ι × ι) → ℝ := fun p => v p.1 * v p.2 / nv
      have hZv_mem : Zv ∈ Bset := by
        refine ⟨?_, ?_⟩
        · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by ext i j; simp [toMat, Zv, mul_comm], fun w => ?_⟩
          have hsq : star w ⬝ᵥ (toMat Zv *ᵥ w) = (∑ i : ι, v i * w i) ^ 2 / nv := by
            sum_ring [star_trivial, dotProduct, mulVec, toMat, Matrix.of_apply, Zv]
          rw [hsq]
          exact div_nonneg (sq_nonneg _) hnv_pos.le
        · simp only [Zv, ← sq, ← Finset.sum_div, nv, div_self hnv_pos.ne']
      have hfv := hfS (Φ Zv) ⟨Zv, hZv_mem, rfl⟩
      dsimp only [Φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hfv
      rw [hf_eq] at hfv
      have hs_eq : s = ∑ i : ι, s * Zv (i, i) := by
        rw [← Finset.mul_sum, hZv_mem.2, mul_one]
      have hobj_lt : (∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x, Sum.inr y)) <
          ∑ i : ι, m i * Zv (i, i) := by
        have hdiff : 0 < ∑ i : ι, (s - c i) * Zv (i, i) -
            α * ∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x, Sum.inr y) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← hs_eq]
          linarith
        have hdiv := div_pos hdiff hα_pos
        rw [sub_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div] at hdiv
        have heq_m : (∑ i : ι, (s - c i) * Zv (i, i) / α) = ∑ i : ι, m i * Zv (i, i) := by
          refine Finset.sum_congr rfl fun i _ => ?_; simp only [m]; ring
        rw [heq_m] at hdiv
        linarith
      have hmul_nv := mul_lt_mul_of_pos_right hobj_lt hnv_pos
      have hlhs_nv : (∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x, Sum.inr y)) * nv =
          ∑ x : X, ∑ y : Y, W x y * f x * g y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Zv, v, Sum.elim_inl, Sum.elim_inr]; field_simp [hnv_pos.ne']
      have hrhs_nv : (∑ i : ι, m i * Zv (i, i)) * nv = ∑ i : ι, m i * v i ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Zv, sq]; field_simp [hnv_pos.ne']
      rw [hlhs_nv, hrhs_nv, Fintype.sum_sum_type] at hmul_nv
      dsimp only [a, b, v, Sum.elim_inl, Sum.elim_inr] at hmul_nv ⊢
      have h2 : (∑ x : X, 2 * m (Sum.inl x) * f x ^ 2) +
          (∑ y : Y, 2 * m (Sum.inr y) * g y ^ 2) =
          2 * ((∑ x : X, m (Sum.inl x) * f x ^ 2) +
            ∑ y : Y, m (Sum.inr y) * g y ^ 2) := by
        sum_ring
      rw [h2]
      linarith
  · have hsum_ab : ((∑ x : X, a x) + ∑ y : Y, b y) / 2 = ∑ i : ι, m i := by
      rw [Fintype.sum_sum_type]
      sum_ring [a, b]
    rw [hsum_ab]
    have hsum_m : (∑ i : ι, m i) = (n * s - ∑ i : ι, c i) / α := by
      simp only [m, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, n]
    rw [hsum_m, div_lt_iff₀ hα_pos]
    have hfq_mul := mul_lt_mul_of_pos_right hfq hn_pos
    have hc_mul : ((∑ i : ι, c i * n⁻¹) + α * (t * n⁻¹)) * n = (∑ i : ι, c i) + α * t := by
      rw [add_mul, ← Finset.sum_mul]
      field_simp [hn_pos.ne']
    rw [hc_mul] at hfq_mul
    linarith

/-- **SDP strong duality with dual attainment** for bipartite correlation optimization: there exists
a dual certificate `(a, b)` achieving exact objective `bilinearOpt W`. -/
theorem exists_sdpDual_eq_bilinearOpt (W : Matrix X Y ℝ) :
    ∃ (a : X → ℝ) (b : Y → ℝ),
      sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 = bilinearOpt W := by
  classical
  let M : ℝ := 2 * (bilinearOpt W + 1)
  have hM_gt : bilinearOpt W < bilinearOpt W + 1 := by linarith
  obtain ⟨a₀, b₀, h0_feas, h0_lt⟩ := exists_sdpDual_lt_of_gt W hM_gt
  let D : Set ((X → ℝ) × (Y → ℝ)) :=
    {ab | sdpDualFeasible W ab.1 ab.2 ∧ (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y ≤ M}
  have hD_nonempty : D.Nonempty := ⟨(a₀, b₀), h0_feas, by linarith⟩
  have hD_closed : IsClosed D := by
    have hfeas : IsClosed {ab : (X → ℝ) × (Y → ℝ) | sdpDualFeasible W ab.1 ab.2} := by
      simp_rw [sdpDualFeasible_iff_eval_nonneg, Set.ofPred_forall]
      refine isClosed_iInter fun f => isClosed_iInter fun g => isClosed_le continuous_const ?_
      refine Continuous.sub (Continuous.add ?_ ?_) continuous_const
      · exact continuous_finsetSum Finset.univ fun x _ =>
          ((continuous_apply x).comp continuous_fst).mul continuous_const
      · exact continuous_finsetSum Finset.univ fun y _ =>
          ((continuous_apply y).comp continuous_snd).mul continuous_const
    have hbdd : IsClosed {ab : (X → ℝ) × (Y → ℝ) |
        (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y ≤ M} :=
      isClosed_le (Continuous.add
        (continuous_finsetSum Finset.univ fun x _ =>
          (continuous_apply x).comp continuous_fst)
        (continuous_finsetSum Finset.univ fun y _ =>
          (continuous_apply y).comp continuous_snd))
        continuous_const
    exact hfeas.inter hbdd
  have hD_compact : IsCompact D := by
    let box : Set ((X → ℝ) × (Y → ℝ)) :=
      (Set.pi Set.univ fun _ => Set.Icc 0 M) ×ˢ (Set.pi Set.univ fun _ => Set.Icc 0 M)
    have hbox : IsCompact box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset hD_closed fun ⟨a, b⟩ ⟨hfeas, hsum⟩ => ?_
    have hA : ∑ x : X, a x ≤ M := by
      have hB_nn : 0 ≤ ∑ y : Y, b y := Finset.sum_nonneg fun y _ => hfeas.nonneg_right y
      linarith
    have hB : ∑ y : Y, b y ≤ M := by
      have hA_nn : 0 ≤ ∑ x : X, a x := Finset.sum_nonneg fun x _ => hfeas.nonneg_left x
      linarith
    refine ⟨fun x _ => ⟨hfeas.nonneg_left x, ?_⟩, fun y _ => ⟨hfeas.nonneg_right y, ?_⟩⟩
    · exact (Finset.single_le_sum (fun x' _ => hfeas.nonneg_left x') (Finset.mem_univ x)).trans hA
    · exact (Finset.single_le_sum (fun y' _ => hfeas.nonneg_right y') (Finset.mem_univ y)).trans hB
  let obj : (X → ℝ) × (Y → ℝ) → ℝ := fun ab => ((∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y) / 2
  have hobj_cont : Continuous obj :=
    (Continuous.add
      (continuous_finsetSum Finset.univ fun x _ =>
        (continuous_apply x).comp continuous_fst)
      (continuous_finsetSum Finset.univ fun y _ =>
        (continuous_apply y).comp continuous_snd)).div_const 2
  obtain ⟨⟨a, b⟩, ⟨hab_feas, _⟩, hmin⟩ :=
    hD_compact.exists_isMinOn hD_nonempty hobj_cont.continuousOn
  refine ⟨a, b, hab_feas, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a', b', h'_feas, h'_lt⟩ :=
      exists_sdpDual_lt_of_gt W (by linarith : bilinearOpt W < bilinearOpt W + ε)
    by_cases hM_le : (∑ x : X, a' x) + ∑ y : Y, b' y ≤ M
    · exact (isMinOn_iff.mp hmin (a', b') ⟨h'_feas, hM_le⟩).trans h'_lt.le
    · have hM_gt' : M / 2 < bilinearOpt W + ε := by
        have := not_le.mp hM_le
        linarith
      linarith
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained W
    rw [← hopt]
    exact sdpPrimalObj_le_sdpDual hab_feas u v (fun x => (hu x).le) (fun y => (hv y).le)

theorem bilinearOpt_submatrix {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    bilinearOpt (W.submatrix eX eY) = bilinearOpt W := by
  obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained W
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained (W.submatrix eX eY)
  apply le_antisymm
  · rw [← hopt']
    have hsum : sdpPrimalObj (W.submatrix eX eY) u' v' =
        sdpPrimalObj W (fun x => u' (eX.symm x)) (fun y => v' (eY.symm y)) := by
      simp only [sdpPrimalObj, Matrix.submatrix_apply]
      calc ∑ x' : X', ∑ y' : Y', W (eX x') (eY y') * inner ℝ (u' x') (v' y')
          = ∑ x' : X', ∑ y : Y, W (eX x') y * inner ℝ (u' x') (v' (eY.symm y)) :=
            Finset.sum_congr rfl fun x' _ =>
              Fintype.sum_equiv eY _ (fun y => W (eX x') y * inner ℝ (u' x') (v' (eY.symm y)))
                fun _ => by simp
        _ = ∑ x : X, ∑ y : Y, W x y * inner ℝ (u' (eX.symm x)) (v' (eY.symm y)) :=
            Fintype.sum_equiv eX _ _ fun _ => by simp
    rw [hsum]
    exact sdpPrimalObj_le_bilinearOpt W _ _ (fun x => (hu' _).le) (fun y => (hv' _).le)
  · rw [← hopt]
    have hsum : sdpPrimalObj W u v =
        sdpPrimalObj (W.submatrix eX eY) (fun x' => u (eX x')) (fun y' => v (eY y')) := by
      simp only [sdpPrimalObj, Matrix.submatrix_apply]
      calc ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y)
          = ∑ x' : X', ∑ y : Y, W (eX x') y * inner ℝ (u (eX x')) (v y) :=
            (Fintype.sum_equiv eX _ _ fun _ => rfl).symm
        _ = ∑ x' : X', ∑ y' : Y', W (eX x') (eY y') * inner ℝ (u (eX x')) (v (eY y')) :=
            Finset.sum_congr rfl fun x' _ => (Fintype.sum_equiv eY _ _ fun _ => rfl).symm
    rw [hsum]
    exact sdpPrimalObj_le_bilinearOpt (W.submatrix eX eY) _ _
      (fun x' => (hu _).le) (fun y' => (hv _).le)

private theorem sum_kronecker_mul {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) (c₁ : X₁ → Y₁ → ℝ) (c₂ : X₂ → Y₂ → ℝ) :
    (∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) x y * (c₁ x.1 y.1 * c₂ x.2 y.2)) =
      (∑ x₁ : X₁, ∑ y₁ : Y₁, W₁ x₁ y₁ * c₁ x₁ y₁) *
        (∑ x₂ : X₂, ∑ y₂ : Y₂, W₂ x₂ y₂ * c₂ x₂ y₂) := by
  sum_ring [Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

/-- **Tensor-product multiplicativity of bipartite correlation optimization**:
`bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ · bilinearOpt W₂` for any finite real matrices `W₁, W₂`
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]). -/
theorem bilinearOpt_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ * bilinearOpt W₂ := by
  apply le_antisymm
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained (W₁ ⊗ₖ W₂)
    rw [← hopt]
    have hforall (ε : ℝ) (hε : 0 < ε) :
        sdpPrimalObj (W₁ ⊗ₖ W₂) u v ≤ (bilinearOpt W₁ + ε) * (bilinearOpt W₂ + ε) := by
      obtain ⟨a₁, b₁, h₁, hlt₁⟩ :=
        exists_sdpDual_lt_of_gt W₁ (by linarith : bilinearOpt W₁ < bilinearOpt W₁ + ε)
      obtain ⟨a₂, b₂, h₂, hlt₂⟩ :=
        exists_sdpDual_lt_of_gt W₂ (by linarith : bilinearOpt W₂ < bilinearOpt W₂ + ε)
      have ht₁ : 0 < bilinearOpt W₁ + ε := by linarith [bilinearOpt_nonneg W₁]
      obtain ⟨a₁', b₁', h₁', ha₁', hb₁'⟩ := exists_balanced_sdpDual h₁ hlt₁.le
      obtain ⟨a₂', b₂', h₂', ha₂', hb₂'⟩ := exists_balanced_sdpDual h₂ hlt₂.le
      have hkr : sdpDualFeasible (W₁ ⊗ₖ W₂) (fun x => a₁' x.1 * a₂' x.2)
          (fun y => b₁' y.1 * b₂' y.2) := h₁'.kronecker h₂'
      have hweak := sdpPrimalObj_le_sdpDual hkr u v (fun x => (hu x).le) (fun y => (hv y).le)
      have ha_sum : (∑ x : X₁ × X₂, a₁' x.1 * a₂' x.2) ≤
          (bilinearOpt W₁ + ε) * (bilinearOpt W₂ + ε) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        exact mul_le_mul ha₁' ha₂'
          (Finset.sum_nonneg fun x₂ _ => h₂'.nonneg_left x₂) ht₁.le
      have hb_sum : (∑ y : Y₁ × Y₂, b₁' y.1 * b₂' y.2) ≤
          (bilinearOpt W₁ + ε) * (bilinearOpt W₂ + ε) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        exact mul_le_mul hb₁' hb₂'
          (Finset.sum_nonneg fun y₂ _ => h₂'.nonneg_right y₂) ht₁.le
      linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let S := bilinearOpt W₁ + bilinearOpt W₂
    have hS : 0 ≤ S := add_nonneg (bilinearOpt_nonneg W₁) (bilinearOpt_nonneg W₂)
    let ε := min 1 (δ / (S + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε * (S + 1) ≤ δ := (le_div_iff₀ (by linarith : 0 < S + 1)).mp (min_le_right _ _)
    have h := hforall ε hε_pos
    nlinarith [mul_le_mul_of_nonneg_left hε_le1 hε_pos.le]
  · obtain ⟨u₁, v₁, hu₁, hv₁, hopt₁⟩ := exists_bilinearOpt_attained W₁
    obtain ⟨u₂, v₂, hu₂, hv₂, hopt₂⟩ := exists_bilinearOpt_attained W₂
    let d₁ := Fintype.card (X₁ ⊕ Y₁)
    let d₂ := Fintype.card (X₂ ⊕ Y₂)
    let e : (Fin d₁ × Fin d₂) ≃ Fin (d₁ * d₂) := Fintype.equivFinOfCardEq (by simp)
    let tens (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
        EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
      WithLp.toLp 2 fun k => a.ofLp (e.symm k).1 * b.ofLp (e.symm k).2
    have htens_inner (a₁ b₁ : EuclideanSpace ℝ (Fin d₁)) (a₂ b₂ : EuclideanSpace ℝ (Fin d₂)) :
        inner ℝ (tens a₁ a₂) (tens b₁ b₂) = inner ℝ a₁ b₁ * inner ℝ a₂ b₂ := by
      rw [PiLp.inner_apply, Fintype.sum_equiv e.symm _
        (fun p => (a₁.ofLp p.1 * a₂.ofLp p.2) * (b₁.ofLp p.1 * b₂.ofLp p.2)) (fun k => by
          simp [tens, RCLike.inner_apply, conj_trivial]; ring)]
      sum_ring [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have htens_norm {a : EuclideanSpace ℝ (Fin d₁)} {b : EuclideanSpace ℝ (Fin d₂)}
        (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖tens a b‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        htens_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, one_pow,
        mul_one]
    let u (x : X₁ × X₂) := tens (u₁ x.1) (u₂ x.2)
    let v (y : Y₁ × Y₂) := tens (v₁ y.1) (v₂ y.2)
    have hle := sdpPrimalObj_le_bilinearOpt (W₁ ⊗ₖ W₂) u v
      (fun x => (htens_norm (hu₁ x.1) (hu₂ x.2)).le)
      (fun y => (htens_norm (hv₁ y.1) (hv₂ y.2)).le)
    have hmul : sdpPrimalObj (W₁ ⊗ₖ W₂) u v =
        sdpPrimalObj W₁ u₁ v₁ * sdpPrimalObj W₂ u₂ v₂ := by
      simp only [sdpPrimalObj, u, v, htens_inner]
      exact sum_kronecker_mul W₁ W₂ (fun x₁ y₁ => inner ℝ (u₁ x₁) (v₁ y₁))
        (fun x₂ y₂ => inner ℝ (u₂ x₂) (v₂ y₂))
    rw [hmul, hopt₁, hopt₂] at hle
    exact hle

theorem bilinearOpt_xorWeightMatrix {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    bilinearOpt G.xorWeightMatrix = G.xorBias := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := G.questions.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨u, v, hu, hv, hmax, hopt⟩ := exists_max_unit_vectors_xorGame hG
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained G.xorWeightMatrix
  apply le_antisymm
  · rw [← hopt']
    have hle := hmax u' v' hu' hv'
    have hq : G.xorBias =
        ∑ x : X, ∑ y : Y, G.xorWeightMatrix x y * inner ℝ (u x) (v y) := by
      rw [xorBias, hopt]; simp only [xorWeightMatrix_apply]; ring
    rw [hq]
    simp only [sdpPrimalObj, xorWeightMatrix_apply]
    exact hle
  · rw [xorBias, hopt]
    calc 2 * ((1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y))
        = sdpPrimalObj G.xorWeightMatrix u v := by
          simp only [sdpPrimalObj, xorWeightMatrix_apply]; ring
      _ ≤ bilinearOpt G.xorWeightMatrix :=
          sdpPrimalObj_le_bilinearOpt G.xorWeightMatrix u v
            (fun x => (hu x).le) (fun y => (hv y).le)

end BilinearSDP

/-! ### CSUU Theorem 1: exact bias multiplicativity under XOR composition -/

section ParallelRepetition

/-- **CSUU Theorem 1 (product of two XOR games)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 1][CleveSlofstraUngerUpadhyay2008]):
the entangled XOR bias multiplies **exactly** under XOR composition:
`β*(G₁ ⊕ G₂) = β*(G₁) · β*(G₂)`. -/
theorem xorBias_xorProd {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).xorBias = G₁.xorBias * G₂.xorBias := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  rw [← bilinearOpt_xorWeightMatrix (isStrictXORGame_xorProd G₁ G₂).1,
    xorWeightMatrix_xorProd h₁ h₂, bilinearOpt_kronecker,
    bilinearOpt_xorWeightMatrix h₁.1, bilinearOpt_xorWeightMatrix h₂.1]

/-- Winning-probability form of `xorBias_xorProd`:
`ω*(G₁ ⊕ G₂) = (1 + (2 · ω*(G₁) - 1) · (2 · ω*(G₂) - 1)) / 2`. -/
theorem quantumValue_xorProd {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).quantumValue =
      (1 + (2 * G₁.quantumValue - 1) * (2 * G₂.quantumValue - 1)) / 2 := by
  rw [(isStrictXORGame_xorProd G₁ G₂).quantumValue_eq_half_add_half_bias,
    xorBias_xorProd h₁ h₂, h₁.xorBias_eq, h₂.xorBias_eq]

private theorem questions_pow_apply {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) (k : ℕ) (u : Fin k → X) (v : Fin k → Y) :
    (G.pow k).questions (u, v) = ∏ i : Fin k, G.questions (u i, v i) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [pow, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i => (u i, v i))]
  · simp [Cslib.Probability.PMF.pi_apply]
  · intro a _ ha
    split_ifs with h
    · exfalso
      apply ha
      ext i
      · exact (congrFun (congrArg Prod.fst h) i).symm
      · exact (congrFun (congrArg Prod.snd h) i).symm
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem decide_xorPow_accepts_true_false {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) [∀ x y a b, Decidable (G.accepts x y a b)]
    (k : ℕ) [∀ x y a b, Decidable ((G.xorPow k).accepts x y a b)]
    (xs : Fin k → X) (ys : Fin k → Y) :
    decide ((G.xorPow k).accepts xs ys true false) =
      Cslib.parity k fun i => decide (G.accepts (xs i) (ys i) true false) := by
  suffices h : (Cslib.parity k fun i =>
      @decide _ (Classical.propDecidable (G.accepts (xs i) (ys i) true false))) =
      Cslib.parity k fun i => decide (G.accepts (xs i) (ys i) true false) by
    simpa [xorPow] using h
  exact congrArg (Cslib.parity k) (funext fun _ => decide_eq_decide.mpr Iff.rfl)

private theorem xorWeightMatrix_xorPow_succ {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ)
    [∀ x y a b, Decidable ((G.xorPow (k + 1)).accepts x y a b)]
    [∀ x y a b, Decidable ((G.xorPow k).accepts x y a b)] :
    (G.xorPow (k + 1)).xorWeightMatrix.submatrix
        (fun p : (Fin k → X) × X => Fin.snoc p.1 p.2)
        (fun q : (Fin k → Y) × Y => Fin.snoc q.1 q.2) =
      (G.xorPow k).xorWeightMatrix ⊗ₖ G.xorWeightMatrix := by
  ext ⟨xs, x⟩ ⟨ys, y⟩
  simp only [Matrix.submatrix_apply, xorWeightMatrix_apply, Matrix.kroneckerMap_apply,
    (isStrictXORGame_xorPow G (k + 1)).xorCoeff_eq_signVal,
    (isStrictXORGame_xorPow G k).xorCoeff_eq_signVal, hG.xorCoeff_eq_signVal]
  change (((G.pow (k + 1)).questions (Fin.snoc xs x, Fin.snoc ys y)).toReal * _) = _
  rw [questions_pow_apply, Fin.prod_univ_castSucc]
  have hinit : (∏ i : Fin k, G.questions
      (Fin.snoc (α := fun _ => X) xs x i.castSucc,
        Fin.snoc (α := fun _ => Y) ys y i.castSucc)) =
      (G.pow k).questions (xs, ys) := by
    rw [questions_pow_apply]
    exact Finset.prod_congr rfl fun i _ => by simp
  simp only [Fin.snoc_last]
  rw [hinit, ENNReal.toReal_mul]
  have hdec1 := decide_xorPow_accepts_true_false G (k + 1) (Fin.snoc xs x) (Fin.snoc ys y)
  have hdec_snoc : (fun i : Fin (k + 1) =>
      decide (G.accepts (Fin.snoc (α := fun _ => X) xs x i)
        (Fin.snoc (α := fun _ => Y) ys y i) true false)) =
      Fin.snoc (fun i : Fin k => decide (G.accepts (xs i) (ys i) true false))
        (decide (G.accepts x y true false)) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hdec2 := decide_xorPow_accepts_true_false G k xs ys
  rw [hdec1, hdec_snoc, Cslib.parity_snoc, ← hdec2, signVal_xor]
  dsimp only [xorPow]
  ring

/-- **CSUU Theorem 1 (`k`-fold XOR composition)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 1][CleveSlofstraUngerUpadhyay2008]):
`β*(G^{⊕k}) = β*(G)^k` for all `k : ℕ`. -/
theorem xorBias_xorPow {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorPow k).xorBias = G.xorBias ^ k := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  induction k with
  | zero =>
    rw [pow_zero, (isStrictXORGame_xorPow G 0).xorBias_eq]
    have hq : (G.xorPow 0).quantumValue = 1 := by
      apply le_antisymm (G.xorPow 0 |>.quantumValue_le_one)
      let S := QuantumStrategy.ofDeterministic
        (fun _ : Fin 0 → X => false) (fun _ : Fin 0 → Y => false)
      calc (1 : ℝ) = (G.xorPow 0).winProb (fun _ => false) (fun _ => false) := by
            rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            have huniv : {q : (Fin 0 → X) × (Fin 0 → Y) |
                (G.xorPow 0).accepts q.1 q.2 false false} = Set.univ := by
              ext ⟨x, y⟩
              simp [xorPow, Cslib.parity, Cslib.parityOn]
            rw [huniv]
            simp only [Set.mem_univ, ↓reduceIte]
            exact (Cslib.Probability.PMF.sum_toReal _).symm
        _ = (G.xorPow 0).quantumWinProb S := ((G.xorPow 0).quantumWinProb_ofDeterministic _ _).symm
        _ ≤ (G.xorPow 0).quantumValue := (G.xorPow 0).quantumWinProb_le_quantumValue S
    rw [hq]; norm_num
  | succ k ih =>
    let eX : (Fin k → X) × X ≃ (Fin (k + 1) → X) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last k))
        left_inv := fun ⟨xs, x⟩ => Prod.ext (by ext i; simp) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    let eY : (Fin k → Y) × Y ≃ (Fin (k + 1) → Y) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun g => (Fin.init g, g (Fin.last k))
        left_inv := fun ⟨ys, y⟩ => Prod.ext (by ext i; simp) (by simp)
        right_inv := fun g => Fin.snoc_init_self g }
    have heX : (⇑eX : (Fin k → X) × X → Fin (k + 1) → X) = fun p => Fin.snoc p.1 p.2 := rfl
    have heY : (⇑eY : (Fin k → Y) × Y → Fin (k + 1) → Y) = fun q => Fin.snoc q.1 q.2 := rfl
    rw [pow_succ, ← ih, ← bilinearOpt_xorWeightMatrix (isStrictXORGame_xorPow G (k + 1)).1,
      ← bilinearOpt_submatrix (G.xorPow (k + 1)).xorWeightMatrix eX eY,
      heX, heY, xorWeightMatrix_xorPow_succ hG k, bilinearOpt_kronecker,
      bilinearOpt_xorWeightMatrix (isStrictXORGame_xorPow G k).1,
      bilinearOpt_xorWeightMatrix hG.1]

/-- Winning-probability form of CSUU Theorem 1:
`ω*(G^{⊕k}) = (1 + (2 · ω*(G) - 1)^k) / 2`. -/
theorem quantumValue_xorPow {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorPow k).quantumValue = (1 + (2 * G.quantumValue - 1) ^ k) / 2 := by
  rw [(isStrictXORGame_xorPow G k).quantumValue_eq_half_add_half_bias, xorBias_xorPow hG k,
    hG.xorBias_eq]

end ParallelRepetition

end TwoProverGame

/-! ### Operational tensor-XOR strategies and multi-bit parity equivalence -/

namespace QuantumStrategy

/-- Pushforward of a quantum strategy along answer-relabelling maps `fA : A → A'`, `fB : B → B'`,
delegating to `Cslib.Quantum.POVM.map`. -/
noncomputable def mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') :
    QuantumStrategy X Y A' B' ι κ where
  state := S.state
  norm_state := S.norm_state
  alice x := (S.alice x).map fA
  bob y := (S.bob y).map fB

@[simp] theorem mapAnswers_state {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') :
    (S.mapAnswers fA fB).state = S.state := by
  rfl

theorem answers_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') (x : X) (y : Y) :
    (S.mapAnswers fA fB).answers x y = (S.answers x y).map (Prod.map fA fB) := by
  simp only [QuantumStrategy.answers, mapAnswers, Quantum.POVM.kronecker_map,
    Quantum.POVM.measure_map]

theorem prob_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B')
    (x : X) (y : Y) (a' : A') (b' : B') :
    (S.mapAnswers fA fB).prob x y a' b' =
      ∑ a ∈ Finset.univ.filter (fun a => fA a = a'),
        ∑ b ∈ Finset.univ.filter (fun b => fB b = b'), S.prob x y a b := by
  simp only [QuantumStrategy.prob, POVM.prob, mapAnswers, Quantum.POVM.kronecker_map,
    Quantum.POVM.map_effect, Matrix.sum_mulVec, _root_.dotProduct_sum, Complex.re_sum,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : fA a = a'
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : fB b = b' <;> simp [ha, hb, Quantum.POVM.kronecker]
  · simp [ha]

/-- Pushforward of two independent quantum strategies `S₁ ⊗ S₂` along answer parity `a₁ ^^ a₂`,
providing an operational strategy for `G₁.xorProd G₂` winning with bias
`2(ω_q(S₁) - 1/2) · 2(ω_q(S₂) - 1/2)`. -/
noncomputable def xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂) :
    QuantumStrategy (X₁ × X₂) (Y₁ × Y₂) Bool Bool (ι₁ × ι₂) (κ₁ × κ₂) :=
  (S₁.tensor S₂).mapAnswers (fun p => p.1 ^^ p.2) (fun p => p.1 ^^ p.2)

theorem answers_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (S₁.xorTensor S₂).answers x y =
      (S₁.answers x.1 y.1).bind fun ab₁ =>
        (S₂.answers x.2 y.2).map fun ab₂ => (ab₁.1 ^^ ab₂.1, ab₁.2 ^^ ab₂.2) := by
  rw [xorTensor, answers_mapAnswers, answers_tensor, PMF.map_comp, PMF.map_bind]
  congr 1; funext ab₁; exact PMF.map_comp _ _ _

private theorem correlation_eq_sum_signVal {X Y ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y Bool Bool ι κ) (x : X) (y : Y) :
    S.correlation x y = ∑ a : Bool, ∑ b : Bool, signVal a * signVal b * S.prob x y a b := by
  rw [S.correlation_eq x y]
  simp_rw [Fintype.sum_bool]
  simp [signVal]
  ring

theorem correlation_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (S₁.xorTensor S₂).correlation x y = S₁.correlation x.1 y.1 * S₂.correlation x.2 y.2 := by
  rw [correlation_eq_sum_signVal, correlation_eq_sum_signVal, correlation_eq_sum_signVal]
  simp [xorTensor, prob_mapAnswers, prob_tensor, Finset.sum_filter,
    Fintype.sum_prod_type, signVal]
  ring

theorem correlation_mapAnswers {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → Bool) (fB : B → Bool) (x : X) (y : Y) :
    (S.mapAnswers fA fB).correlation x y =
      ∑ a : A, ∑ b : B, signVal (fA a) * signVal (fB b) * S.prob x y a b := by
  rw [correlation_eq_sum_signVal]
  have hinner (a' b' : Bool) :
      signVal a' * signVal b' * (S.mapAnswers fA fB).prob x y a' b' =
        ∑ a : A, ∑ b : B,
          if fA a = a' ∧ fB b = b' then signVal a' * signVal b' * S.prob x y a b else 0 := by
    rw [prob_mapAnswers, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp [ha]
    · rw [mul_zero]
      exact (Finset.sum_eq_zero fun b _ => by simp [ha]).symm
  simp_rw [hinner, Fintype.sum_bool]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  cases fA a <;> cases fB b <;> simp [signVal]

end QuantumStrategy

namespace TwoProverGame

theorem quantumWinProb_xorProd_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame)
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂) :
    (G₁.xorProd G₂).quantumWinProb (S₁.xorTensor S₂) - 1 / 2 =
      2 * (G₁.quantumWinProb S₁ - 1 / 2) * (G₂.quantumWinProb S₂ - 1 / 2) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  have h1 := quantumWinProb_sub_trivialWinProb h₁.1 S₁
  have h2 := quantumWinProb_sub_trivialWinProb h₂.1 S₂
  have h12 := quantumWinProb_sub_trivialWinProb (isStrictXORGame_xorProd G₁ G₂).1 (S₁.xorTensor S₂)
  rw [h₁.trivialWinProb_eq_half] at h1
  rw [h₂.trivialWinProb_eq_half] at h2
  rw [(isStrictXORGame_xorProd G₁ G₂).trivialWinProb_eq_half] at h12
  rw [h12, h1, h2]
  have hW : (∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂,
      ((G₁.xorProd G₂).questions (x, y)).toReal *
        (G₁.xorProd G₂).xorCoeff x y * (S₁.xorTensor S₂).correlation x y) =
      (∑ x₁ : X₁, ∑ y₁ : Y₁,
        (G₁.questions (x₁, y₁)).toReal * G₁.xorCoeff x₁ y₁ * S₁.correlation x₁ y₁) *
        (∑ x₂ : X₂, ∑ y₂ : Y₂,
          (G₂.questions (x₂, y₂)).toReal * G₂.xorCoeff x₂ y₂ * S₂.correlation x₂ y₂) := by
    simp_rw [← xorWeightMatrix_apply, xorWeightMatrix_xorProd h₁ h₂,
      QuantumStrategy.correlation_xorTensor]
    exact sum_kronecker_mul G₁.xorWeightMatrix G₂.xorWeightMatrix S₁.correlation S₂.correlation
  rw [hW]
  ring

theorem quantumWinProb_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G' : TwoProverGame X Y A' B') (P : X → Y → A → B → Prop)
    (fA : A → A') (fB : B → B')
    (hiff : ∀ x y a b, P x y a b ↔ G'.accepts x y (fA a) (fB b))
    (S : QuantumStrategy X Y A B ι κ) :
    ({ questions := G'.questions, accepts := P } : TwoProverGame X Y A B).quantumWinProb S =
      G'.quantumWinProb (S.mapAnswers fA fB) := by
  let G : TwoProverGame X Y A B := { questions := G'.questions, accepts := P }
  have hmap : (G'.questions.bind fun q =>
      ((S.mapAnswers fA fB).answers q.1 q.2).map fun ab => (q, ab)) =
      (G'.questions.bind fun q => (S.answers q.1 q.2).map fun ab => (q, ab)).map
        (Prod.map id (Prod.map fA fB)) := by
    rw [PMF.map_bind]
    congr 1; funext q
    simp only [QuantumStrategy.answers_mapAnswers, PMF.map_comp]
    rfl
  have hpre : Prod.map id (Prod.map fA fB) ⁻¹' {z | G'.AcceptsRound z} =
      {z | G.AcceptsRound z} := by
    ext ⟨⟨x, y⟩, a, b⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_apply, id_eq,
      TwoProverGame.acceptsRound_eq] using (hiff x y a b).symm
  change G.quantumWinProb S = G'.quantumWinProb (S.mapAnswers fA fB)
  rw [TwoProverGame.quantumWinProb, TwoProverGame.quantumWinProb,
    G.answersWinProb_eq, G'.answersWinProb_eq]
  dsimp only [G]
  rw [hmap, PMF.toOuterMeasure_map_apply, hpre]

/-- The multi-bit answer parity game `xorParityPow G k` (`Fin k → Bool` answers) has the **exact
same entangled value** as the single-bit XOR power game `xorPow G k`. -/
theorem quantumValue_xorParityPow {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorParityPow k).quantumValue = (G.xorPow k).quantumValue := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  apply le_antisymm
  · refine (G.xorParityPow k).quantumValue_le ((G.xorPow k).quantumValue_nonneg)
      fun {ι κ _ _ _ _} S => ?_
    let S' := S.mapAnswers (Cslib.parity k) (Cslib.parity k)
    have hwin := quantumWinProb_mapAnswers (G.xorPow k) (G.xorParityPow k).accepts
      (Cslib.parity k) (Cslib.parity k) (fun _ _ _ _ => by simp [xorParityPow, xorPow]) S
    change (G.xorParityPow k).quantumWinProb S = (G.xorPow k).quantumWinProb S' at hwin
    exact hwin ▸ (G.xorPow k).quantumWinProb_le_quantumValue S'
  · cases k with
    | zero =>
      refine (G.xorPow 0).quantumValue_le ((G.xorParityPow 0).quantumValue_nonneg)
        fun {ι κ _ _ _ _} S => ?_
      have h1 : (G.xorPow 0).quantumWinProb S ≤ 1 := (G.xorPow 0).quantumWinProb_le_one S
      let S₀ := QuantumStrategy.ofDeterministic
        (fun _ : Fin 0 → X => fun _ : Fin 0 => false)
        (fun _ : Fin 0 → Y => fun _ : Fin 0 => false)
      have hwin0 : (G.xorParityPow 0).winProb (fun _ _ => false) (fun _ _ => false) = 1 := by
        rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have huniv : {q : (Fin 0 → X) × (Fin 0 → Y) |
            (G.xorParityPow 0).accepts q.1 q.2 (fun _ => false) (fun _ => false)} = Set.univ := by
          ext ⟨x, y⟩
          simp [xorParityPow, Cslib.parity, Cslib.parityOn]
        rw [huniv]
        simp only [Set.mem_univ, ↓reduceIte]
        exact Cslib.Probability.PMF.sum_toReal _
      have hq0 : 1 = (G.xorParityPow 0).quantumWinProb S₀ := by
        rw [(G.xorParityPow 0).quantumWinProb_ofDeterministic _ _, hwin0]
      exact h1.trans (hq0 ▸ (G.xorParityPow 0).quantumWinProb_le_quantumValue S₀)
    | succ n =>
      refine (G.xorPow (n + 1)).quantumValue_le ((G.xorParityPow (n + 1)).quantumValue_nonneg)
        fun {ι κ _ _ _ _} S => ?_
      let emb : Bool → (Fin (n + 1) → Bool) := fun b i => if i = 0 then b else false
      have hemb (b : Bool) : Cslib.parity (n + 1) (emb b) = b := by
        simp only [Cslib.parity, Cslib.parityOn_eq_sum]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [emb]
        · intro i _ hi
          change (if i = 0 then b else false) = false
          split_ifs with h
          · exact (hi h).elim
          · rfl
        · intro h; simp at h
      let S' := S.mapAnswers emb emb
      have hwin := quantumWinProb_mapAnswers (G.xorParityPow (n + 1))
        (G.xorPow (n + 1)).accepts emb emb
        (fun x y a b => by simp [xorPow, xorParityPow, hemb]) S
      change (G.xorPow (n + 1)).quantumWinProb S = (G.xorParityPow (n + 1)).quantumWinProb S'
        at hwin
      exact hwin ▸ (G.xorParityPow (n + 1)).quantumWinProb_le_quantumValue S'

/-- Explicit entangled value of the `k`-fold `(Fin k → Bool)`-answer XOR composition:
`ω*(xorParityPow G k) = (1 + (2 · ω*(G) - 1)^k) / 2`. -/
theorem quantumValue_xorParityPow_eq {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorParityPow k).quantumValue = (1 + (2 * G.quantumValue - 1) ^ k) / 2 := by
  rw [quantumValue_xorParityPow G k, quantumValue_xorPow hG k]

/-! ### CSUU Theorem 2: conjunctive perfect parallel repetition for entangled XOR games -/

private theorem IsStrictXORGame.accepts_iff_xor_eq {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (x : X) (y : Y) (a b : Bool) :
    G.accepts x y a b ↔ (a ^^ b) = decide (G.accepts x y true false) := by
  rw [hG.1 x y a b]
  cases h : a ^^ b
  · simp [hG.2 x y]
  · simp

private theorem indicator_eq_half_one_add_sign {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (x : X) (y : Y) (a b : Bool) :
    (if G.accepts x y a b then (1 : ℝ) else 0) =
      (1 + signVal (decide (G.accepts x y true false)) * signVal a * signVal b) / 2 := by
  rw [if_congr (hG.accepts_iff_xor_eq x y a b) rfl rfl]
  cases decide (G.accepts x y true false) <;> cases a <;> cases b <;> simp [signVal]

private theorem indicator_pow_eq_sum_subsets {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
    (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
          signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) := by
  let t (i : Fin k) : ℝ :=
    signVal (decide (G.accepts (x i) (y i) true false)) * signVal (a i) * signVal (b i)
  have hprod_ind :
      (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) =
        ∏ i : Fin k, if G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0 := by
    by_cases h : ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i)
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hprod_ind]
  have hfac (i : Fin k) :
      (if G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) = (t i + 1) / 2 := by
    rw [indicator_eq_half_one_add_sign hG (x i) (y i) (a i) (b i)]
    dsimp only [t]
    ring
  simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div]
  congr 1
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [Finset.prod_const_one, mul_one, t, Finset.prod_mul_distrib,
    Cslib.BitString.signVal_parityOn]

private def subsetSplit {k : ℕ} (M : Finset (Fin k)) (eM : Fin M.card ≃ {i : Fin k // i ∈ M})
    (α : Type*) : ((Fin M.card → α) × ({i : Fin k // i ∉ M} → α)) ≃ (Fin k → α) where
  toFun p i := if h : i ∈ M then p.1 (eM.symm ⟨i, h⟩) else p.2 ⟨i, h⟩
  invFun f := (fun j => f (eM j).val, fun c => f c.val)
  left_inv := fun ⟨u, v⟩ => Prod.ext
    (funext fun j => by
      simp only [(eM j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply])
    (funext fun c => by simp only [c.property, ↓reduceDIte, Subtype.coe_eta])
  right_inv f := funext fun i => by
    by_cases h : i ∈ M
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

private theorem subset_term_le_xorBias_pow {X Y ι κ : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ) (M : Finset (Fin k))
    (S : QuantumStrategy (Fin k → X) (Fin k → Y) (Fin k → Bool) (Fin k → Bool) ι κ) :
    (∑ x : Fin k → X, ∑ y : Fin k → Y,
      ((G.pow k).questions (x, y)).toReal *
        (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
        ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
          signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) ≤
      G.xorBias ^ M.card := by
  classical
  let m := M.card
  let C := {i : Fin k // i ∉ M}
  let eM : Fin m ≃ {i : Fin k // i ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let splitX : ((Fin m → X) × (C → X)) ≃ (Fin k → X) := subsetSplit M eM X
  let splitY : ((Fin m → Y) × (C → Y)) ≃ (Fin k → Y) := subsetSplit M eM Y
  let wC (xC : C → X) (yC : C → Y) : ℝ := ∏ c : C, (G.questions (xC c, yC c)).toReal
  let Sres (xC : C → X) (yC : C → Y) :
      QuantumStrategy (Fin m → X) (Fin m → Y) (Fin k → Bool) (Fin k → Bool) ι κ :=
    { state := S.state
      norm_state := S.norm_state
      alice := fun xM => S.alice (splitX (xM, xC))
      bob := fun yM => S.bob (splitY (yM, yC)) }
  let T (xC : C → X) (yC : C → Y) : QuantumStrategy (Fin m → X) (Fin m → Y) Bool Bool ι κ :=
    (Sres xC yC).mapAnswers (Cslib.parityOn M) (Cslib.parityOn M)
  have hq (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      ((G.pow k).questions (splitX (xM, xC), splitY (yM, yC))).toReal =
        wC xC yC * ((G.pow m).questions (xM, yM)).toReal := by
    rw [questions_pow_apply, questions_pow_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_mul_prod_compl M, mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort Mᶜ]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun c => ?_
      have hc : c.val ∉ M := Finset.mem_compl.mp c.property
      simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, hc, ↓reduceDIte]
      rfl
    · rw [← Finset.prod_coe_sort M]
      refine (Fintype.prod_equiv eM _ _ fun j => ?_).symm
      simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, (eM j).property, ↓reduceDIte,
        Subtype.coe_eta, Equiv.symm_apply_apply]
  have hsgn (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      (∏ i ∈ M,
        signVal (decide (G.accepts (splitX (xM, xC) i) (splitY (yM, yC) i) true false))) =
        (G.xorPow m).xorCoeff xM yM := by
    rw [(isStrictXORGame_xorPow G m).xorCoeff_eq_signVal xM yM,
      decide_xorPow_accepts_true_false G m xM yM, Cslib.parity,
      Cslib.BitString.signVal_parityOn, ← Finset.prod_coe_sort M]
    refine (Fintype.prod_equiv eM _ _ fun j => ?_).symm
    simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, (eM j).property, ↓reduceDIte,
      Subtype.coe_eta, Equiv.symm_apply_apply]
  have hcorr (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
        signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) *
          S.prob (splitX (xM, xC)) (splitY (yM, yC)) a b) =
        (T xC yC).correlation xM yM := by
    dsimp only [T]
    rw [QuantumStrategy.correlation_mapAnswers (Sres xC yC)]
    rfl
  have hinner (xC : C → X) (yC : C → Y) :
      (∑ xM : Fin m → X, ∑ yM : Fin m → Y,
        ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
          (T xC yC).correlation xM yM) ≤ G.xorBias ^ m := by
    have hsub : (G.xorPow m).quantumWinProb (T xC yC) - (G.xorPow m).trivialWinProb =
        (1 / 2 : ℝ) * ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
          ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
            (T xC yC).correlation xM yM :=
      quantumWinProb_sub_trivialWinProb (isStrictXORGame_xorPow G m).1 (T xC yC)
    have hle := (G.xorPow m).quantumWinProb_le_quantumValue (T xC yC)
    have hbias : (G.xorPow m).xorBias = G.xorBias ^ m := xorBias_xorPow hG m
    rw [xorBias] at hbias
    linarith
  have hwC_nonneg (xC : C → X) (yC : C → Y) : 0 ≤ wC xC yC :=
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hwC_sum : (∑ xC : C → X, ∑ yC : C → Y, wC xC yC) = 1 := by
    let ePair : ((C → X) × (C → Y)) ≃ (C → X × Y) :=
      { toFun := fun p c => (p.1 c, p.2 c)
        invFun := fun q => (fun c => (q c).1, fun c => (q c).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type (f := fun p : (C → X) × (C → Y) => wC p.1 p.2)]
    rw [Fintype.sum_equiv ePair (fun p => wC p.1 p.2)
      (fun q : C → X × Y => ∏ c : C, (G.questions (q c)).toReal) (fun _ => rfl)]
    rw [← Fintype.prod_sum (fun (_ : C) (q : X × Y) => (G.questions q).toReal)]
    simp [Cslib.Probability.PMF.sum_toReal]
  have hrew :
      (∑ x : Fin k → X, ∑ y : Fin k → Y,
        ((G.pow k).questions (x, y)).toReal *
          (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
          ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
            signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) =
        ∑ xC : C → X, ∑ yC : C → Y, wC xC yC *
          ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
            ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
              (T xC yC).correlation xM yM := by
    rw [← Fintype.sum_equiv splitX _ _ (fun _ => rfl)]
    simp_rw [← Fintype.sum_equiv splitY _ _ (fun _ => rfl), Fintype.sum_prod_type]
    sum_ring [hq, hsgn, hcorr]
  rw [hrew]
  calc ∑ xC : C → X, ∑ yC : C → Y, wC xC yC *
        ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
          ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
            (T xC yC).correlation xM yM
      ≤ ∑ xC : C → X, ∑ yC : C → Y, wC xC yC * G.xorBias ^ m :=
        Finset.sum_le_sum fun xC _ => Finset.sum_le_sum fun yC _ =>
          mul_le_mul_of_nonneg_left (hinner xC yC) (hwC_nonneg xC yC)
    _ = (∑ xC : C → X, ∑ yC : C → Y, wC xC yC) * G.xorBias ^ m := by
        simp_rw [← Finset.sum_mul]
    _ = G.xorBias ^ m := by rw [hwC_sum, one_mul]

/-- **CSUU Theorem 2 (perfect parallel repetition for entangled XOR games)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 2][CleveSlofstraUngerUpadhyay2008]):
for every finite strict XOR game `G` and `k : ℕ`, the entangled value of the canonical conjunctive
`k`-fold parallel repetition `G.pow k` satisfies `(G.pow k).quantumValue = G.quantumValue ^ k`. -/
theorem quantumValue_pow_of_isStrictXORGame {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.pow k).quantumValue = G.quantumValue ^ k := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  obtain ⟨⟨x₀, y₀⟩, _⟩ := G.questions.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  refine le_antisymm ?_ (G.pow_quantumValue_le_quantumValue_pow k)
  refine (G.pow k).quantumValue_le (pow_nonneg G.quantumValue_nonneg k) fun {ι κ _ _ _ _} S => ?_
  let fS (M : Finset (Fin k)) (x : Fin k → X) (y : Fin k → Y) : ℝ :=
    (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
      ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
        signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b
  have hexpand : (G.pow k).quantumWinProb S =
      (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        ∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y := by
    rw [quantumWinProb_eq_sum]
    have hinner (x : Fin k → X) (y : Fin k → Y) :
        (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
          if (G.pow k).accepts x y a b then
            (star S.state.ofLp ⬝ᵥ
              (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re
          else 0) =
        (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k), fS M x y := by
      have hterm (a b : Fin k → Bool) :
          (if (G.pow k).accepts x y a b then
            (star S.state.ofLp ⬝ᵥ
              (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re
          else 0) =
          (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
            (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
              (signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) := by
        rw [← QuantumStrategy.prob_eq]
        have hmul : (if (G.pow k).accepts x y a b then S.prob x y a b else 0) =
            (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) *
              S.prob x y a b := by
          by_cases h : ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) <;>
            simp [TwoProverGame.pow, h]
        rw [hmul, indicator_pow_eq_sum_subsets hG k x y a b, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun M _ => by ring
      simp_rw [hterm]
      sum_ring [fS]
    simp_rw [hinner]
    sum_ring
  rw [hexpand]
  have hsum_bias : (∑ M : Finset (Fin k), G.xorBias ^ M.card) = (1 + G.xorBias) ^ k := by
    have h := Finset.prod_add (fun _ : Fin k => G.xorBias) (fun _ : Fin k => (1 : ℝ)) Finset.univ
    rw [Finset.powerset_univ] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
      add_comm G.xorBias 1] at h
    exact h.symm
  have hbound (M : Finset (Fin k)) :
      (∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y) ≤
        G.xorBias ^ M.card := by
    have hrew : (∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y) =
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
          ((G.pow k).questions (x, y)).toReal *
            (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
            ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
              signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    exact hrew ▸ subset_term_le_xorBias_pow hG k M S
  calc (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        ∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y
      ≤ (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k), G.xorBias ^ M.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ => hbound M) (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (1 + G.xorBias) ^ k := by rw [hsum_bias]
    _ = ((1 + G.xorBias) / 2) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
    _ = G.quantumValue ^ k := by rw [← hG.quantumValue_eq_half_add_half_bias]

/-! ### Classical vs. entangled parallel repetition on `CHSH` -/

private theorem chsh_xorProd_questions_toReal (x y : Bool × Bool) :
    ((chsh.xorProd chsh).questions (x, y)).toReal = 1 / 16 := by
  rw [xorProd_questions_toReal, chsh_questions_apply, chsh_questions_apply]
  norm_num

private theorem sum_bool_swap_mid
    (f : Bool → Bool → Bool → Bool → Prop) [∀ a b c d, Decidable (f a b c d)] :
    (∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool,
      if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, ∑ x₁ : Bool, ∑ y₁ : Bool,
        (1 / 4 : ℝ) * (if f x₁ x₂ y₁ y₂ then (1 / 4 : ℝ) else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  calc ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, (if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0)
      = ∑ x₁ : Bool, ∑ y₂ : Bool, ∑ y₁ : Bool, (if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y₂ : Bool, ∑ x₁ : Bool, ∑ y₁ : Bool, (if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> norm_num

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] private theorem fin2BoolEquiv_symm_zero (p : Bool × Bool) :
    fin2BoolEquiv.symm p 0 = p.1 := rfl

@[simp] private theorem fin2BoolEquiv_symm_one (p : Bool × Bool) :
    fin2BoolEquiv.symm p 1 = p.2 := rfl

private theorem sum_fin2Bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) = ∑ x : Bool × Bool, f (fin2BoolEquiv.symm x) :=
  (Fintype.sum_equiv fin2BoolEquiv.symm (fun p => f (fin2BoolEquiv.symm p)) f
    fun _ => rfl).symm

private theorem avg_chsh_winProb_le (ha : Bool → Bool → Bool) (hb : Bool → Bool → Bool → Bool) :
    (∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * chsh.winProb (ha x) (hb x y)) ≤ 3 / 4 := by
  calc ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * chsh.winProb (ha x) (hb x y)
      ≤ ∑ _x : Bool, ∑ _y : Bool, (1 / 4 : ℝ) * (3 / 4 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (winProb_chsh_le _ _) (by norm_num)
    _ = 3 / 4 := by simp; norm_num

private theorem sum_accepts_fst_le (ha hb : Bool × Bool → Bool) :
    (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      if chsh.accepts x.1 y.1 (ha x) (hb y) then (1 / 16 : ℝ) else 0) ≤ 3 / 4 := by
  have heq : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      if chsh.accepts x.1 y.1 (ha x) (hb y) then (1 / 16 : ℝ) else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, (1 / 4 : ℝ) *
        chsh.winProb (fun x₁ => ha (x₁, x₂)) (fun y₁ => hb (y₁, y₂)) := by
    simp only [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_questions_apply, Finset.mul_sum]
    exact sum_bool_swap_mid fun x₁ x₂ y₁ y₂ => chsh.accepts x₁ y₁ (ha (x₁, x₂)) (hb (y₁, y₂))
  rw [heq]
  exact avg_chsh_winProb_le (fun x₂ x₁ => ha (x₁, x₂)) fun _ y₂ y₁ => hb (y₁, y₂)

private theorem chsh_decide_true_false (x y : Bool)
    [Decidable (chsh.accepts x y true false)] :
    decide (chsh.accepts x y true false) = (x && y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases x <;> cases y <;> simp [chsh]

private theorem chsh_xorProd_accepts_iff (x₁ x₂ y₁ y₂ a b : Bool) :
    (chsh.xorProd chsh).accepts (x₁, x₂) (y₁, y₂) a b ↔
      chsh.accepts x₁ y₁ a (b ^^ (x₂ && y₂)) := by
  have hbool : ∀ u v p q : Bool, ((u ^^ v) = (p ^^ q)) ↔ ((u ^^ (v ^^ q)) = p) := by decide
  rw [xorProd]
  dsimp only
  rw [chsh_decide_true_false, chsh_decide_true_false]
  simpa only [chsh] using hbool a b (x₁ && y₁) (x₂ && y₂)

/-- Every deterministic strategy for `chsh.xorProd chsh` wins with probability at most `3 / 4`,
averaging `winProb_chsh_le` over the second-coordinate questions `(x₂, y₂)`. -/
theorem winProb_chsh_xorProd_le (ha hb : Bool × Bool → Bool) :
    (chsh.xorProd chsh).winProb ha hb ≤ 3 / 4 := by
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  classical
  simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type]
  have hsum : (∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool,
      if (chsh.xorProd chsh).accepts (x₁, x₂) (y₁, y₂) (ha (x₁, x₂)) (hb (y₁, y₂)) then
        ((chsh.xorProd chsh).questions ((x₁, x₂), (y₁, y₂))).toReal else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, (1 / 4 : ℝ) *
        chsh.winProb (fun x₁ => ha (x₁, x₂)) (fun y₁ => hb (y₁, y₂) ^^ (x₂ && y₂)) := by
    simp only [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_questions_apply, chsh_xorProd_questions_toReal]
    simp_rw [chsh_xorProd_accepts_iff, Finset.mul_sum]
    exact sum_bool_swap_mid fun x₁ x₂ y₁ y₂ =>
      chsh.accepts x₁ y₁ (ha (x₁, x₂)) (hb (y₁, y₂) ^^ (x₂ && y₂))
  rw [hsum]
  exact avg_chsh_winProb_le (fun x₂ x₁ => ha (x₁, x₂)) fun x₂ y₂ y₁ => hb (y₁, y₂) ^^ (x₂ && y₂)

/-- The classical value of `chsh.xorProd chsh` is `3 / 4`, witnessed by `fun p => p.1 && p.2`:
classical XOR bias fails multiplicativity (`(2 * (3/4) - 1)^2 = 1/4 < 1/2`), whereas entangled XOR
bias multiplies exactly (`xorBias_xorProd`). -/
theorem value_chsh_xorProd : (chsh.xorProd chsh).value = 3 / 4 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb => winProb_chsh_xorProd_le ha hb) ?_
  have hw : (chsh.xorProd chsh).winProb (fun p => p.1 && p.2) (fun p => p.1 && p.2) = 3 / 4 := by
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_xorProd_questions_toReal]
    simp [xorProd, chsh]
    norm_num
  exact hw ▸ (chsh.xorProd chsh).winProb_le_value _ _

private theorem chsh_pow_two_questions_toReal (x y : Fin 2 → Bool) :
    ((chsh.pow 2).questions (x, y)).toReal = 1 / 16 := by
  rw [questions_pow_apply, Fin.prod_univ_two, ENNReal.toReal_mul,
    chsh_questions_apply, chsh_questions_apply]
  norm_num

private theorem indicator_and_eq (P Q : Bool) :
    (if P = true ∧ Q = true then (1 : ℝ) else 0) =
      (1 + (if P = true then 1 else -1) + (if Q = true then 1 else -1) +
        (if (P == Q) = true then 1 else -1)) / 4 := by
  cases P <;> cases Q <;> norm_num

/-- Every deterministic strategy for `chsh.pow 2` (`CHSH²`) wins with probability at most
`5 / 8`, combining two marginal `winProb_chsh_le` bounds with `winProb_chsh_xorProd_le`. -/
theorem winProb_chsh_pow_two_le (ha hb : (Fin 2 → Bool) → (Fin 2 → Bool)) :
    (chsh.pow 2).winProb ha hb ≤ 5 / 8 := by
  let P : (Bool × Bool) → (Bool × Bool) → Bool := fun x y =>
    decide (chsh.accepts x.1 y.1 (ha (fin2BoolEquiv.symm x) 0) (hb (fin2BoolEquiv.symm y) 0))
  let Q : (Bool × Bool) → (Bool × Bool) → Bool := fun x y =>
    decide (chsh.accepts x.2 y.2 (ha (fin2BoolEquiv.symm x) 1) (hb (fin2BoolEquiv.symm y) 1))
  let ha₁ : Bool × Bool → Bool := fun x => ha (fin2BoolEquiv.symm x) 0
  let ha₂ : Bool × Bool → Bool := fun x => ha (fin2BoolEquiv.symm x) 1
  let hb₁ : Bool × Bool → Bool := fun y => hb (fin2BoolEquiv.symm y) 0
  let hb₂ : Bool × Bool → Bool := fun y => hb (fin2BoolEquiv.symm y) 1
  have hrew : (chsh.pow 2).winProb ha hb =
      (∑ x : Bool × Bool, ∑ y : Bool × Bool, (1 / 16 : ℝ) *
        (if P x y = true ∧ Q x y = true then 1 else 0)) := by
    conv_lhs =>
      rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Fintype.sum_prod_type]
    classical
    simp only [Set.mem_ofPred_eq, chsh_pow_two_questions_toReal]
    rw [sum_fin2Bool]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_fin2Bool]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hacc : (chsh.pow 2).accepts (fin2BoolEquiv.symm x) (fin2BoolEquiv.symm y)
        (ha (fin2BoolEquiv.symm x)) (hb (fin2BoolEquiv.symm y)) ↔
        P x y = true ∧ Q x y = true := by
      simp only [TwoProverGame.pow, Fin.forall_fin_two, P, Q, decide_eq_true_eq,
        fin2BoolEquiv_symm_zero, fin2BoolEquiv_symm_one]
    split_ifs <;> simp_all
  have hind : (∑ x : Bool × Bool, ∑ y : Bool × Bool, (1 / 16 : ℝ) *
        (if P x y = true ∧ Q x y = true then 1 else 0)) =
      (1 +
        (2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool,
          (if P x y = true then (1 / 16 : ℝ) else 0)) - 1) +
        (2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool,
          (if Q x y = true then (1 / 16 : ℝ) else 0)) - 1) +
        (2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool,
          (if (P x y == Q x y) = true then (1 / 16 : ℝ) else 0)) - 1)) / 4 := by
    have hcard : (∑ _x : Bool × Bool, ∑ _y : Bool × Bool, (1 / 16 : ℝ)) = 1 := by
      simp; norm_num
    have hsplit (R : Bool × Bool → Bool × Bool → Bool) :
        (∑ x : Bool × Bool, ∑ y : Bool × Bool, (1 / 16 : ℝ) * (if R x y = true then 1 else -1)) =
          2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool, (if R x y = true then (1 / 16 : ℝ) else 0)) -
            1 := by
      have hid (x y : Bool × Bool) :
          (1 / 16 : ℝ) * (if R x y = true then 1 else -1) =
            2 * (if R x y = true then (1 / 16 : ℝ) else 0) - (1 / 16 : ℝ) := by
        cases R x y <;> norm_num
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard]
    simp_rw [indicator_and_eq, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hcard, hsplit]
  have hP_le : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      (if P x y = true then (1 / 16 : ℝ) else 0)) ≤ 3 / 4 := by
    simpa only [P, decide_eq_true_eq] using sum_accepts_fst_le ha₁ hb₁
  have hQ_le : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      (if Q x y = true then (1 / 16 : ℝ) else 0)) ≤ 3 / 4 := by
    have hswap (x : Bool × Bool) : (∑ y : Bool × Bool,
        if Q x y = true then (1 / 16 : ℝ) else 0) =
        ∑ y : Bool × Bool,
          if chsh.accepts x.2 y.1 (ha₂ x) (hb₂ y.swap) then (1 / 16 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.prodComm Bool Bool) _
        (fun y => if chsh.accepts x.2 y.1 (ha₂ x) (hb₂ y.swap) then (1 / 16 : ℝ) else 0)
        fun y => by simp [Q, ha₂, hb₂]
    simp_rw [hswap]
    rw [Fintype.sum_equiv (Equiv.prodComm Bool Bool) _
      (fun x => ∑ y : Bool × Bool,
        if chsh.accepts x.1 y.1 (ha₂ x.swap) (hb₂ y.swap) then (1 / 16 : ℝ) else 0)
      fun x => by simp]
    exact sum_accepts_fst_le (fun x => ha₂ x.swap) (fun y => hb₂ y.swap)
  have hPQ_le : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      (if (P x y == Q x y) = true then (1 / 16 : ℝ) else 0)) ≤ 3 / 4 := by
    have hPQ_eq : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
        (if (P x y == Q x y) = true then (1 / 16 : ℝ) else 0)) =
        (chsh.xorProd chsh).winProb (fun x => ha₁ x ^^ ha₂ x) (fun y => hb₁ y ^^ hb₂ y) := by
      conv_rhs =>
        rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Fintype.sum_prod_type]
      simp only [Set.mem_ofPred_eq, chsh_xorProd_questions_toReal]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hbool : ∀ a₁ a₂ b₁ b₂ p q : Bool,
          (((a₁ ^^ b₁) = p) ↔ ((a₂ ^^ b₂) = q)) ↔
            ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = (p ^^ q) := by
        decide
      have hiff : (P x y == Q x y) = true ↔
          (chsh.xorProd chsh).accepts x y (ha₁ x ^^ ha₂ x) (hb₁ y ^^ hb₂ y) := by
        rw [xorProd]
        dsimp only
        rw [chsh_decide_true_false, chsh_decide_true_false, beq_iff_eq, Bool.eq_iff_iff]
        dsimp only [P, Q]
        rw [decide_eq_true_eq, decide_eq_true_eq]
        simp only [ha₁, ha₂, hb₁, hb₂, chsh]
        exact hbool (ha₁ x) (ha₂ x) (hb₁ y) (hb₂ y) (x.1 && y.1) (x.2 && y.2)
      split_ifs <;> simp_all
    rw [hPQ_eq]
    exact winProb_chsh_xorProd_le _ _
  linarith [hrew, hind, hP_le, hQ_le, hPQ_le]

/-- The classical value of `CHSH²` (`chsh.pow 2`) is `5 / 8` (strictly exceeding `(3 / 4) ^ 2`). -/
theorem value_chsh_pow_two : (chsh.pow 2).value = 5 / 8 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb => winProb_chsh_pow_two_le ha hb) ?_
  let ha : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x i => if i = 0 then false else x 0 && x 1
  let hb : (Fin 2 → Bool) → (Fin 2 → Bool) := fun y i => if i = 0 then y 0 && y 1 else false
  have hw : (chsh.pow 2).winProb ha hb = 5 / 8 := by
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    classical
    simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_pow_two_questions_toReal]
    rw [sum_fin2Bool]
    simp_rw [sum_fin2Bool]
    simp only [TwoProverGame.pow, chsh, Fin.forall_fin_two, ha, hb, fin2BoolEquiv,
      Equiv.coe_fn_symm_mk, ↓reduceIte, Fin.one_eq_zero_iff, Bool.false_xor,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  exact hw ▸ (chsh.pow 2).winProb_le_value _ _

/-- Classical parallel repetition is not multiplicative on `CHSH`:
`chsh.value ^ 2 = 9 / 16 < 5 / 8 = (chsh.pow 2).value`, in contrast to CSUU Theorem 2
(`quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2`). -/
theorem value_chsh_sq_lt_value_pow_two : chsh.value ^ 2 < (chsh.pow 2).value := by
  rw [value_chsh, value_chsh_pow_two]
  norm_num

/-- Entanglement strictly increases the winning probability of `CHSH²` (`chsh.pow 2`):
`(chsh.pow 2).value = 5 / 8 < (2 + √2)^2 / 16 = (chsh.pow 2).quantumValue`. -/
theorem value_chsh_pow_two_lt_quantumValue :
    (chsh.pow 2).value < (chsh.pow 2).quantumValue := by
  have hq : chsh.quantumValue = (2 + √2) / 4 := by
    have h := quantumValue_sub_trivialWinProb_chsh
    rw [value_chsh, trivialWinProb_chsh] at h
    linarith
  have h1 : (5 / 8 : ℝ) < chsh.quantumValue ^ 2 := by
    rw [hq]
    have hsqrt_gt : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hsqrt_gt, hsq]
  rw [value_chsh_pow_two, quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2]
  exact h1

end TwoProverGame

end Cslib.PCP
