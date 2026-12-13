/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGame
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing

/-!
# Grothendieck-constant bound on quantum advantage in XOR games

This file formalizes Theorem 7 of
[Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004], bounding the entangled advantage
of any XOR game over its trivial random value by Grothendieck's constant times its classical
advantage, together with the converse equivalence and CHSH sharpness lower bound:

1. **Classical `‖·‖_{∞→1}` characterization (`xorWeightMatrix_inftyToOneNorm`):**
   For any finite XOR game `G` with bias matrix `W(x, y) = π(x, y) · xorCoeff(x, y)`,
   `‖W‖_{∞→1} = 2 · (ω_c(G) - τ(G))`.
2. **Grothendieck bound on XOR games (`quantumValue_sub_trivialWinProb_le_of_grothendieck`,
   `quantumValue_sub_trivialWinProb_le_krivineConstant`,
   `xorGame_quantumValue_sub_half_le_krivineConstant`):**
   Combining Tsirelson's unit-vector characterization (`exists_max_unit_vectors_xorGame`) with
   Grothendieck's inequality (`Matrix.grothendieck_inequality`) yields
   `ω*(G) - τ(G) ≤ K_Kriv · (ω_c(G) - τ(G))`, where `K_Kriv = π / (2 · log (1 + √2))` is
   Krivine's constant [Krivine1979].
3. **Converse equivalence (`grothendieck_of_xorGame_bound`):**
   Any constant `K` bounding `ω*(G) - 1/2 ≤ K · (ω_c(G) - 1/2)` across finite XOR games
   `xorGame μ f` is a valid Grothendieck constant for all finite real matrices.
4. **Sharpness (`quantumValue_sub_trivialWinProb_chsh`, `sqrt_two_le_of_xorGame_bound`):**
   CHSH achieves exact ratio `√2`, certifying `√2 ≤ K` for every valid XOR Grothendieck bound.

## Main results

* `Cslib.PCP.TwoProverGame.xorWeightMatrix`: the signed question-weight matrix `W x y` of an
  XOR game.
* `Cslib.PCP.TwoProverGame.xorWeightMatrix_inftyToOneNorm`: `W.inftyToOneNorm = 2 * (G.value - τ)`.
* `Cslib.PCP.TwoProverGame.quantumValue_sub_trivialWinProb_le_krivineConstant`:
  [Cleve, Høyer, Toner, Watrous, §5.3, Theorem 7][CleveHoyerTonerWatrous2004].
* `Cslib.PCP.TwoProverGame.grothendieck_of_xorGame_bound`: converse recovering Grothendieck's
  inequality from uniform XOR game bounds.
* `Cslib.PCP.TwoProverGame.sqrt_two_le_of_xorGame_bound`: CHSH enforces `√2 ≤ K`.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
* [A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels
  topologiques*][Grothendieck1953]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Quantum Finset Real
open Cslib.BitString (signVal)

section WeightMatrix

variable {X Y : Type*}

/-- The bias weight matrix `W(x, y) = π(x, y) · xorCoeff(x, y)` of a binary two-prover game
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
noncomputable def xorWeightMatrix (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] : Matrix X Y ℝ :=
  Matrix.of fun x y => (G.questions (x, y)).toReal * G.xorCoeff x y

@[simp] theorem xorWeightMatrix_apply (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (x : X) (y : Y) :
    G.xorWeightMatrix x y = (G.questions (x, y)).toReal * G.xorCoeff x y := by
  simp only [xorWeightMatrix, Matrix.of_apply]


private theorem if_bool_eq_signVal_not (b : Bool) :
    (if b then (1 : ℝ) else -1) = signVal (!b) := by
  cases b <;> simp [signVal]

/-- The `‖·‖_{∞→1}` norm of the bias matrix of an XOR game equals `2 · (ω_c(G) - τ(G))`
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem xorWeightMatrix_inftyToOneNorm [Fintype X] [Fintype Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    G.xorWeightMatrix.inftyToOneNorm = 2 * (G.value - G.trivialWinProb) := by
  let B (ha : X → Bool) (hb : Y → Bool) : ℝ :=
    ∑ x : X, ∑ y : Y, G.xorWeightMatrix x y * (signVal (ha x) * signVal (hb y))
  have hval : 2 * (G.value - G.trivialWinProb) = ⨆ (ha : X → Bool) (hb : Y → Bool), B ha hb := by
    rw [value_sub_trivialWinProb hG]
    simp only [B, xorWeightMatrix_apply]
    ring
  have hB_eq (ha : X → Bool) (hb : Y → Bool) :
      B ha hb = 2 * (G.winProb ha hb - G.trivialWinProb) := by
    rw [G.winProb_sub_trivialWinProb hG ha hb]
    simp only [B, xorWeightMatrix_apply]
    ring
  have hB_le (ha : X → Bool) (hb : Y → Bool) : B ha hb ≤ 2 * (G.value - G.trivialWinProb) := by
    rw [hB_eq ha hb]
    linarith [G.winProb_le_value ha hb]
  rw [hval]
  apply le_antisymm
  · rw [Matrix.inftyToOneNorm_le_iff]
    intro σ τ
    have hpos : (∑ x : X, ∑ y : Y, G.xorWeightMatrix x y *
        (if σ x then (1 : ℝ) else -1) * (if τ y then (1 : ℝ) else -1)) =
        B (fun x => !σ x) (fun y => !τ y) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [if_bool_eq_signVal_not, if_bool_eq_signVal_not, mul_assoc]
    have hneg : -(∑ x : X, ∑ y : Y, G.xorWeightMatrix x y *
        (if σ x then (1 : ℝ) else -1) * (if τ y then (1 : ℝ) else -1)) =
        B (fun x => !σ x) τ := by
      rw [hpos]
      sum_ring [B, Cslib.BitString.signVal_not]
    rw [abs_le, ← hval]
    exact ⟨by linarith [hB_le (fun x => !σ x) τ], hpos ▸ hB_le _ _⟩
  · refine ciSup_le fun ha => ciSup_le fun hb => ?_
    have h1 := Matrix.abs_sum_sign_le_inftyToOneNorm G.xorWeightMatrix
      (fun x => !ha x) (fun y => !hb y)
    have heq : B ha hb = ∑ x : X, ∑ y : Y, G.xorWeightMatrix x y *
        (if !ha x then (1 : ℝ) else -1) * (if !hb y then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [if_bool_eq_signVal_not, if_bool_eq_signVal_not, Bool.not_not, Bool.not_not, mul_assoc]
    exact heq ▸ (le_abs_self _).trans h1

/-- Every XOR game has classical value at least its trivial random value: `τ(G) ≤ ω_c(G)`. -/
theorem trivialWinProb_le_value [Finite X] [Finite Y] {G : TwoProverGame X Y Bool Bool}
    (hG : G.IsXORGame) : G.trivialWinProb ≤ G.value := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have h := G.xorWeightMatrix_inftyToOneNorm hG
  have hnn : 0 ≤ G.xorWeightMatrix.inftyToOneNorm := Matrix.inftyToOneNorm_nonneg _
  linarith

end WeightMatrix

section GrothendieckBound

variable {X Y : Type*} [Nonempty X] [Nonempty Y]

/-- Any Grothendieck constant `K` for the bias matrix of an XOR game `G` bounds the entangled
advantage over `τ(G)` by `K` times the classical advantage. -/
theorem quantumValue_sub_trivialWinProb_le_of_grothendieck [Fintype X] [Fintype Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) {K : ℝ}
    (hK : ∀ (u : X → EuclideanSpace ℝ (Fin (min (Fintype.card X) (Fintype.card Y))))
      (v : Y → EuclideanSpace ℝ (Fin (min (Fintype.card X) (Fintype.card Y)))),
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      |∑ x, ∑ y, G.xorWeightMatrix x y * inner ℝ (u x) (v y)| ≤
        K * G.xorWeightMatrix.inftyToOneNorm) :
    G.quantumValue - G.trivialWinProb ≤ K * (G.value - G.trivialWinProb) := by
  obtain ⟨u, v, hu, hv, _, hq⟩ := exists_max_unit_vectors_xorGame hG
  have hg := hK u v (fun x => (hu x).le) (fun y => (hv y).le)
  have hnorm := G.xorWeightMatrix_inftyToOneNorm hG
  have hobj : ∑ x, ∑ y, G.xorWeightMatrix x y * inner ℝ (u x) (v y) =
      2 * (G.quantumValue - G.trivialWinProb) := by
    rw [hq]
    simp only [xorWeightMatrix_apply]
    ring
  have hle : 2 * (G.quantumValue - G.trivialWinProb) ≤
      K * (2 * (G.value - G.trivialWinProb)) := by
    calc 2 * (G.quantumValue - G.trivialWinProb)
        = ∑ x, ∑ y, G.xorWeightMatrix x y * inner ℝ (u x) (v y) := hobj.symm
      _ ≤ |∑ x, ∑ y, G.xorWeightMatrix x y * inner ℝ (u x) (v y)| := le_abs_self _
      _ ≤ K * G.xorWeightMatrix.inftyToOneNorm := hg
      _ = K * (2 * (G.value - G.trivialWinProb)) := by rw [hnorm]
  linarith

/-- **CHTW Theorem 7** ([Cleve, Høyer, Toner, Watrous, §5.3, Theorem 7][CleveHoyerTonerWatrous2004];
[Grothendieck1953]; [Krivine1979]): for every finite XOR game `G`,
`ω*(G) - τ(G) ≤ K_Kriv · (ω_c(G) - τ(G))`, where `K_Kriv = π / (2 · log (1 + √2))`. -/
theorem quantumValue_sub_trivialWinProb_le_krivineConstant [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    G.quantumValue - G.trivialWinProb ≤
      Matrix.krivineConstant * (G.value - G.trivialWinProb) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact quantumValue_sub_trivialWinProb_le_of_grothendieck hG fun u v hu hv =>
    Matrix.grothendieck_inequality G.xorWeightMatrix u v hu hv

/-- Specialization of CHTW Theorem 7 to canonical XOR games `xorGame μ f`:
`ω*(xorGame μ f) - 1/2 ≤ K_Kriv · (ω_c(xorGame μ f) - 1/2)`. -/
theorem xorGame_quantumValue_sub_half_le_krivineConstant [Finite X] [Finite Y]
    (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).quantumValue - 1 / 2 ≤
      Matrix.krivineConstant * ((xorGame μ f).value - 1 / 2) := by
  simpa only [trivialWinProb_xorGame] using
    quantumValue_sub_trivialWinProb_le_krivineConstant (isXORGame_xorGame μ f)

end GrothendieckBound

section SharpnessAndExamples

/-- The trivial random winning probability of `chsh` is `1 / 2`. -/
@[simp] theorem trivialWinProb_chsh : chsh.trivialWinProb = 1 / 2 := by
  rw [chsh_eq_xorGame, trivialWinProb_xorGame]

/-- For `chsh`, `ω*(chsh) - τ(chsh) = √2 · (ω_c(chsh) - τ(chsh))`
([Cleve, Høyer, Toner, Watrous, §3.1, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem quantumValue_sub_trivialWinProb_chsh :
    chsh.quantumValue - chsh.trivialWinProb = √2 * (chsh.value - chsh.trivialWinProb) := by
  rw [quantumValue_chsh, value_chsh, trivialWinProb_chsh, Real.cos_sq_pi_div_eight]
  ring

/-- Any constant `K` bounding `ω*(G) - τ(G) ≤ K · (ω_c(G) - τ(G))` for binary XOR games
must satisfy `√2 ≤ K`, as witnessed by `chsh`
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem sqrt_two_le_of_xorGame_bound {K : ℝ}
    (hK : ∀ (G : TwoProverGame Bool Bool Bool Bool),
      G.IsXORGame → G.quantumValue - G.trivialWinProb ≤ K * (G.value - G.trivialWinProb)) :
    √2 ≤ K := by
  have h := hK chsh (chsh_eq_xorGame ▸ isXORGame_xorGame _ _)
  rw [quantumValue_sub_trivialWinProb_chsh] at h
  have hdiff : 0 < chsh.value - chsh.trivialWinProb := by
    rw [value_chsh, trivialWinProb_chsh]
    norm_num
  exact le_of_mul_le_mul_right h hdiff

end SharpnessAndExamples

section Converse

/-- Realize the `(inl, inr)` block of any real positive semidefinite matrix `M` with unit diagonal
by unit vectors in `EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))`. -/
theorem exists_fin_unit_vectors_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : M.PosSemidef) (hdiag : ∀ p, M p p = 1) :
    ∃ (u' : m → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n))))
      (v' : n → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      ∀ i j, inner ℝ (u' i) (v' j) = M (Sum.inl i) (Sum.inr j) := by
  obtain ⟨vec, hvec_inner⟩ := hM.exists_gram_vectors (Fintype.equivFin (m ⊕ n))
  have hnorm (p : m ⊕ n) : ‖vec p‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      hvec_inner, hdiag p]
  exact ⟨fun i => vec (Sum.inl i), fun j => vec (Sum.inr j),
    fun i => hnorm (Sum.inl i), fun j => hnorm (Sum.inr j),
    fun i j => hvec_inner (Sum.inl i) (Sum.inr j)⟩

/-- Realize the inner-product table `⟪u i, v j⟫` of vectors of norm at most `1` in an arbitrary
real inner product space `H` by unit vectors in `EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))`. -/
theorem exists_fin_unit_vectors_of_norm_le_one {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (u' : m → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n))))
      (v' : n → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      ∀ i j, inner ℝ (u' i) (v' j) = inner ℝ (u i) (v j) := by
  classical
  let w : m ⊕ n → H := Sum.elim u v
  have hw_le (p : m ⊕ n) : ‖w p‖ ≤ 1 := by
    cases p with
    | inl i => exact hu i
    | inr j => exact hv j
  let G₀ : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.of fun p q => inner ℝ (w p) (w q)
  have hG₀_psd : G₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext p q; simp [G₀, real_inner_comm], fun c => ?_⟩
    have heq : star c ⬝ᵥ (G₀ *ᵥ c) = ‖∑ p : m ⊕ n, c p • w p‖ ^ 2 := by
      sum_ring [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, dotProduct, star_trivial, Matrix.mulVec, G₀, Matrix.of_apply]
    rw [heq]; exact sq_nonneg _
  let D : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.diagonal fun p => 1 - ‖w p‖ ^ 2
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun p =>
    sub_nonneg.mpr (by nlinarith [hw_le p, norm_nonneg (w p)])
  have hG_diag (p : m ⊕ n) : (G₀ + D) p p = 1 := by
    simp only [Matrix.add_apply, G₀, Matrix.of_apply, D, Matrix.diagonal_apply_eq,
      real_inner_self_eq_norm_sq]
    ring
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_fin_unit_vectors_of_posSemidef (hG₀_psd.add hD_psd)
    hG_diag
  refine ⟨u', v', hu', hv', fun i j => ?_⟩
  simpa only [Matrix.add_apply, G₀, Matrix.of_apply, D, Matrix.diagonal_apply_ne _ Sum.inl_ne_inr,
    add_zero, w, Sum.elim_inl, Sum.elim_inr] using hinner i j

private theorem abs_sum_inner_le_of_vectors {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (M : ℕ) (u' : m → EuclideanSpace ℝ (Fin M)) (v' : n → EuclideanSpace ℝ (Fin M)),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| =
        ∑ i, ∑ j, A i j * inner ℝ (u' i) (v' j) := by
  let sgn : ℝ := if 0 ≤ ∑ i, ∑ j, A i j * inner ℝ (u i) (v j) then 1 else -1
  have hu_sgn (i : m) : ‖sgn • u i‖ ≤ 1 := by
    rw [norm_smul]
    calc ‖sgn‖ * ‖u i‖ ≤ 1 * 1 := mul_le_mul (by dsimp [sgn]; split_ifs <;> norm_num) (hu i)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  obtain ⟨u', v', hu', hv', huv'⟩ :=
    exists_fin_unit_vectors_of_norm_le_one (fun i => sgn • u i) v hu_sgn hv
  refine ⟨Fintype.card (m ⊕ n), u', v', hu', hv', ?_⟩
  have hstep (i : m) (j : n) : inner ℝ (u' i) (v' j) = sgn * inner ℝ (u i) (v j) := by
    rw [huv', real_inner_smul_left]
  simp_rw [hstep]
  have hmul : (∑ i, ∑ j, A i j * (sgn * inner ℝ (u i) (v j))) =
      sgn * ∑ i, ∑ j, A i j * inner ℝ (u i) (v j) := by
    sum_ring
  rw [hmul]
  dsimp only [sgn]
  split_ifs with hs
  · rw [one_mul, abs_of_nonneg hs]
  · rw [neg_one_mul, abs_of_neg (not_le.mp hs)]

private theorem sum_sum_equiv {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (e1 : p ≃ m) (e2 : q ≃ n) (g : m → n → ℝ) :
    (∑ i : p, ∑ j : q, g (e1 i) (e2 j)) = ∑ x : m, ∑ y : n, g x y :=
  calc ∑ i : p, ∑ j : q, g (e1 i) (e2 j)
      = ∑ i : p, ∑ y : n, g (e1 i) y :=
        Finset.sum_congr rfl fun _i _ => Fintype.sum_equiv e2 _ _ fun _ => rfl
    _ = ∑ x : m, ∑ y : n, g x y := Fintype.sum_equiv e1 _ _ fun _ => rfl

private theorem inftyToOneNorm_smul_pos {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (hc : 0 < c) (M : Matrix m n ℝ) :
    (c • M).inftyToOneNorm = c * M.inftyToOneNorm := by
  have hterm (σ : m → Bool) (τ : n → Bool) :
      |∑ i : m, ∑ j : n, (c • M) i j * (if σ i then (1 : ℝ) else -1) *
          (if τ j then (1 : ℝ) else -1)| =
        c * |∑ i : m, ∑ j : n, M i j * (if σ i then (1 : ℝ) else -1) *
          (if τ j then (1 : ℝ) else -1)| := by
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
    congr 1
    sum_ring [Matrix.smul_apply, smul_eq_mul]
  apply le_antisymm
  · rw [Matrix.inftyToOneNorm_le_iff]
    intro σ τ
    rw [hterm]
    exact mul_le_mul_of_nonneg_left (Matrix.abs_sum_sign_le_inftyToOneNorm M σ τ) hc.le
  · rw [← le_div_iff₀' hc, Matrix.inftyToOneNorm_le_iff]
    intro σ τ
    rw [le_div_iff₀' hc, ← hterm]
    exact Matrix.abs_sum_sign_le_inftyToOneNorm (c • M) σ τ

private theorem inftyToOneNorm_submatrix {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (A : Matrix m n ℝ) (e1 : p ≃ m) (e2 : q ≃ n) :
    (A.submatrix e1 e2).inftyToOneNorm = A.inftyToOneNorm := by
  apply le_antisymm
  · rw [Matrix.inftyToOneNorm_le_iff]
    intro σ τ
    have hsum : (∑ i : p, ∑ j : q, A.submatrix e1 e2 i j *
        (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) =
        ∑ x : m, ∑ y : n, A x y * (if σ (e1.symm x) then (1 : ℝ) else -1) *
          (if τ (e2.symm y) then (1 : ℝ) else -1) := by
      simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
        sum_sum_equiv e1 e2 fun x y =>
          A x y * (if σ (e1.symm x) then (1 : ℝ) else -1) *
            (if τ (e2.symm y) then (1 : ℝ) else -1)
    rw [hsum]
    exact Matrix.abs_sum_sign_le_inftyToOneNorm A _ _
  · rw [Matrix.inftyToOneNorm_le_iff]
    intro σ τ
    have hsum : (∑ x : m, ∑ y : n, A x y * (if σ x then (1 : ℝ) else -1) *
        (if τ y then (1 : ℝ) else -1)) =
        ∑ i : p, ∑ j : q, A.submatrix e1 e2 i j *
          (if σ (e1 i) then (1 : ℝ) else -1) * (if τ (e2 j) then (1 : ℝ) else -1) := by
      simpa only [Matrix.submatrix_apply] using
        (sum_sum_equiv e1 e2 fun x y =>
          A x y * (if σ x then (1 : ℝ) else -1) * (if τ y then (1 : ℝ) else -1)).symm
    rw [hsum]
    exact Matrix.abs_sum_sign_le_inftyToOneNorm (A.submatrix e1 e2) _ _

/-- Normalize any nonzero real matrix `B : Matrix (Fin p) (Fin q) ℝ` into an XOR game
`G = xorGame μ f` whose bias matrix is `(∑ i, ∑ j, |B i j|)⁻¹ • B`. -/
private theorem exists_xorGame_of_matrix {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (hZ_pos : 0 < ∑ i : Fin p, ∑ j : Fin q, |B i j|) :
    ∃ (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      let Z := ∑ i : Fin p, ∑ j : Fin q, |B i j|
      (∀ i j, (xorGame μ f).xorWeightMatrix i j = B i j / Z) ∧
      (xorGame μ f).value - 1 / 2 = B.inftyToOneNorm / (2 * Z) := by
  let Z : ℝ := ∑ i : Fin p, ∑ j : Fin q, |B i j|
  let μ : PMF (Fin p × Fin q) := PMF.ofFintype (fun r => ENNReal.ofReal (|B r.1 r.2| / Z)) (by
    have hsum : (∑ r : Fin p × Fin q, |B r.1 r.2| / Z) = 1 := by
      rw [← Finset.sum_div, Fintype.sum_prod_type, div_self hZ_pos.ne']
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (abs_nonneg _) hZ_pos.le), hsum,
      ENNReal.ofReal_one])
  let f : Fin p → Fin q → Bool := fun i j => decide (B i j < 0)
  have hW (i : Fin p) (j : Fin q) : (xorGame μ f).xorWeightMatrix i j = B i j / Z := by
    rw [xorWeightMatrix_apply, xorCoeff_xorGame]
    have hμ : ((xorGame μ f).questions (i, j)).toReal = |B i j| / Z := by
      dsimp only [xorGame, μ]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hZ_pos.le)]
    rw [hμ]
    dsimp only [f]
    by_cases hneg : B i j < 0
    · simp [hneg, signVal, abs_of_neg hneg]; ring
    · simp [hneg, signVal, abs_of_nonneg (not_lt.mp hneg)]
  refine ⟨μ, f, hW, ?_⟩
  have hW_eq : (xorGame μ f).xorWeightMatrix = Z⁻¹ • B := by
    ext i j; rw [hW i j, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hnorm_B : (xorGame μ f).xorWeightMatrix.inftyToOneNorm = B.inftyToOneNorm / Z := by
    rw [hW_eq, inftyToOneNorm_smul_pos _ (inv_pos.mpr hZ_pos), inv_mul_eq_div]
  have hn1 := (xorGame μ f).xorWeightMatrix_inftyToOneNorm (isXORGame_xorGame μ f)
  rw [trivialWinProb_xorGame, hnorm_B] at hn1
  rw [show B.inftyToOneNorm / (2 * Z) = (B.inftyToOneNorm / Z) / 2 by ring]
  linarith

private theorem grothendieck_of_xorGame_bound_of_sum_abs_pos {K : ℝ}
    (hK : ∀ (p q : ℕ) [NeZero p] [NeZero q] (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      (xorGame μ f).quantumValue - 1 / 2 ≤ K * ((xorGame μ f).value - 1 / 2))
    {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (hZ_pos : 0 < ∑ i, ∑ j, |A i j|) (u : m → H) (v : n → H)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| ≤ K * A.inftyToOneNorm := by
  let Z : ℝ := ∑ i, ∑ j, |A i j|
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  obtain ⟨M, u', v', hu', hv', hEq⟩ := abs_sum_inner_le_of_vectors A u v hu hv
  let p := Fintype.card m
  let q := Fintype.card n
  have hp : NeZero p := ⟨Fintype.card_ne_zero⟩
  have hq : NeZero q := ⟨Fintype.card_ne_zero⟩
  let em : Fin p ≃ m := (Fintype.equivFin m).symm
  let en : Fin q ≃ n := (Fintype.equivFin n).symm
  let B : Matrix (Fin p) (Fin q) ℝ := A.submatrix em en
  have hBsum : (∑ i : Fin p, ∑ j : Fin q, |B i j|) = Z := by
    simpa only [B, Matrix.submatrix_apply] using sum_sum_equiv em en fun x y => |A x y|
  obtain ⟨μ, f, hW, hval_G⟩ := exists_xorGame_of_matrix B (hBsum ▸ hZ_pos)
  rw [hBsum] at hW hval_G
  rw [inftyToOneNorm_submatrix] at hval_G
  let G := xorGame μ f
  have hsum_obj : ∑ i : m, ∑ j : n, A i j * inner ℝ (u' i) (v' j) =
      Z * ∑ i : Fin p, ∑ j : Fin q,
        G.xorWeightMatrix i j * inner ℝ (u' (em i)) (v' (en j)) := by
    rw [← sum_sum_equiv em en fun x y => A x y * inner ℝ (u' x) (v' y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change B i j * _ = Z * (G.xorWeightMatrix i j * _)
    rw [hW i j]
    field_simp [hZ_ne]
  have hq_le : ∑ i : Fin p, ∑ j : Fin q,
        G.xorWeightMatrix i j * inner ℝ (u' (em i)) (v' (en j)) ≤
      2 * (G.quantumValue - 1 / 2) := by
    obtain ⟨_, _, _, _, hmax, hopt⟩ := exists_max_unit_vectors_xorGame (isXORGame_xorGame μ f)
    have h1 := hmax (fun i => u' (em i)) (fun j => v' (en j))
      (fun i => hu' (em i)) (fun j => hv' (en j))
    have htri : G.trivialWinProb = 1 / 2 := trivialWinProb_xorGame μ f
    simp only [G, xorWeightMatrix_apply] at htri h1 hopt ⊢
    rw [htri] at hopt
    linarith
  have hK_game := @hK p q hp hq μ f
  calc |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)|
      = Z * ∑ i : Fin p, ∑ j : Fin q,
          G.xorWeightMatrix i j * inner ℝ (u' (em i)) (v' (en j)) := hEq.trans hsum_obj
    _ ≤ Z * (2 * (G.quantumValue - 1 / 2)) := mul_le_mul_of_nonneg_left hq_le hZ_pos.le
    _ ≤ Z * (2 * (K * (G.value - 1 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_game zero_le_two) hZ_pos.le
    _ = K * A.inftyToOneNorm := by
        rw [hval_G]
        field_simp [hZ_ne]

/-- **Converse of CHTW Theorem 7**
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]):
any `K` bounding `ω*(xorGame μ f) - 1/2 ≤ K · (ω_c(xorGame μ f) - 1/2)` across finite XOR games
on `Fin p × Fin q` is a valid Grothendieck constant for all finite real matrices. -/
theorem grothendieck_of_xorGame_bound {K : ℝ}
    (hK : ∀ (p q : ℕ) [NeZero p] [NeZero q] (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      (xorGame μ f).quantumValue - 1 / 2 ≤ K * ((xorGame μ f).value - 1 / 2))
    {m n : Type*} [Fintype m] [Fintype n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Matrix m n ℝ) (u : m → H) (v : n → H)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| ≤ K * A.inftyToOneNorm := by
  have hK0 : 0 ≤ K := by
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    have h1 := grothendieck_of_xorGame_bound_of_sum_abs_pos hK B₁ (by simp [B₁])
      (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (by simp) (by simp)
    have hnorm : B₁.inftyToOneNorm = 1 := by
      refine le_antisymm ((Matrix.inftyToOneNorm_le_iff B₁).mpr fun σ τ => ?_) ?_
      · simp only [Fin.sum_univ_one, B₁, Matrix.of_apply]
        cases σ 0 <;> cases τ 0 <;> norm_num
      · simpa [B₁] using Matrix.abs_sum_sign_le_inftyToOneNorm B₁ (fun _ => true) (fun _ => true)
    simp only [Fin.sum_univ_one, B₁, Matrix.of_apply, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, abs_one, one_pow, hnorm, mul_one] at h1
    linarith
  by_cases hm : IsEmpty m
  · simp [mul_nonneg hK0 (Matrix.inftyToOneNorm_nonneg A)]
  by_cases hn : IsEmpty n
  · simp [mul_nonneg hK0 (Matrix.inftyToOneNorm_nonneg A)]
  rw [not_isEmpty_iff] at hm hn
  let Z : ℝ := ∑ i, ∑ j, |A i j|
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
  · have hA0 : ∀ i j, A i j = 0 := fun i j => by
      have hi : ∑ j, |A i j| = 0 := le_antisymm
        (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i) |>.trans
          hZ0.symm.le)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact abs_eq_zero.mp (le_antisymm ((Finset.single_le_sum (f := fun j => |A i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans hi.le) (abs_nonneg _))
    simp only [hA0, zero_mul, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg hK0 (Matrix.inftyToOneNorm_nonneg A)
  · exact grothendieck_of_xorGame_bound_of_sum_abs_pos hK A hZ_pos u v hu hv

end Converse

end Cslib.PCP.TwoProverGame
