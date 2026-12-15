/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RelaxedOpening
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Probability.RejectionSampling
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive LaBRADOR Base: Next-Level Reduction and Rejection-Masking Interface

Provides two modular building blocks for multi-level LaBRADOR protocols over any
`spec : SplittingRingSpec`, motivated by [BeullensSeiler2023] (locator not verified) and
[Lyubashevsky2009] (locator not verified):

1. **Next-level Principal Relation reduction** (`buildNextStmt`, `packNextWit`, `unpackNextWit`):
   encodes all 7 algebraic verification equations of `FoldedOpening.AlgValid` as a
   `PrincipalRelationStmt spec (fp.nextR n) n fp.nextL 0`, with bidirectional equivalence
   (`buildNextStmt_eqs_iff`, `buildNextStmt_honest_complete`, `buildNextStmt_sound`). Scope note:
   the block length `n` is kept fixed across recursive levels (no `(r, n) → (r', n')` reshaping
   between levels).
2. **Parameterized rejection-masking interface** (`RejectionMaskSpec`) with a statistical slack
   parameter `εRej : ℝ≥0` (designed to accommodate both exact uniform-box masking and approximate
   discrete-Gaussian rejection samplers such as [LyubashevskyNguyenPlancon2022], locator not
   verified), together with the concrete exact uniform-box Lyubashevsky instance
   `uniformBoxMaskSpec` (`εRej = 0`) backed by `PMF.boxReject`. In the masked final-layer
   protocol, this masks only the final response `z?` (and `(w, z?)` given `t`), not the unblinded
   recursive LaBRADOR messages.

## Main definitions

* `LabradorFoldParams.tBlocks`, `LabradorFoldParams.ghBlocks`, `LabradorFoldParams.nextR`,
  `LabradorFoldParams.nextL`, `packNextWit`, `unpackNextWit`, `buildNextStmt`,
  `RejectionMaskSpec`, `uniformBoxMaskSpec`.

## Main results

* `unpackNextWit_packNextWit`, `packNextWit_totalEll2Sq`, `buildNextStmt_eqs_iff`,
  `buildNextStmt_honest_complete`, `buildNextStmt_sound`, `uniformBoxMaskSpec_epsAbort_lt_one`,
  `uniformBoxMaskSpec_epsAbort_lt_half`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023.
* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], ASIACRYPT 2009.
* [V. Lyubashevsky, N. K. Nguyen, and M. Plancon, *Lattice-Based Zero-Knowledge Proofs and
  Applications: Shorter, Simpler, and More General*][LyubashevskyNguyenPlancon2022], CRYPTO 2022.
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib Cslib.Probability
open scoped BigOperators ENNReal NNReal Matrix

/-! ## 1. Internal Block Chunking and Three-Block Packing Helpers -/

private def chunkVec {α : Type*} [Zero α] {M : ℕ} (n : ℕ) (v : Fin M → α) :
    Fin (M ⌈/⌉ n) → Fin n → α := fun blk col =>
  if h : (finProdFinEquiv (blk, col)).val < M then v ⟨(finProdFinEquiv (blk, col)).val, h⟩ else 0

private def unchunkVec {α : Type*} {M n : ℕ} (hn : 1 ≤ n)
    (w : Fin (M ⌈/⌉ n) → Fin n → α) : Fin M → α := fun idx =>
  let bc := finProdFinEquiv.symm ⟨idx.val, lt_of_lt_of_le idx.isLt (Nat.le_ceilDiv_mul hn)⟩
  w bc.1 bc.2

private def chunkIntVec {M : ℕ} (n : ℕ) (v : Fin M × Fin 64 → ℤ) :
    Fin (M ⌈/⌉ n) → Fin n × Fin 64 → ℤ := fun blk p =>
  chunkVec n (fun idx k => v (idx, k)) blk p.1 p.2

private def unchunkIntVec {M n : ℕ} (hn : 1 ≤ n)
    (w : Fin (M ⌈/⌉ n) → Fin n × Fin 64 → ℤ) : Fin M × Fin 64 → ℤ := fun p =>
  unchunkVec hn (fun blk col k => w blk (col, k)) p.1 p.2

private theorem unchunkIntVec_chunkIntVec {M n : ℕ} (hn : 1 ≤ n) (v : Fin M × Fin 64 → ℤ) :
    unchunkIntVec hn (chunkIntVec n v) = v := by
  funext ⟨idx, k⟩
  simp only [unchunkIntVec, chunkIntVec, unchunkVec, chunkVec, Prod.mk.eta, Equiv.apply_symm_apply,
    idx.isLt, ↓reduceDIte, Fin.eta]

private theorem sum_chunked {β : Type*} [AddCommMonoid β] {M n : ℕ} (hn : 1 ≤ n)
    (F : Fin (M ⌈/⌉ n) → Fin n → β) (g : Fin M → β)
    (hF : ∀ j : Fin ((M ⌈/⌉ n) * n),
      F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 =
        if h : j.val < M then g ⟨j.val, h⟩ else 0) :
    (∑ blk : Fin (M ⌈/⌉ n), ∑ col : Fin n, F blk col) = ∑ i : Fin M, g i := by
  rw [← Fintype.sum_prod_type', ← (finProdFinEquiv (m := M ⌈/⌉ n) (n := n)).symm.sum_comp]
  simp_rw [hF]
  exact Fin.sum_pad_zero (Nat.le_ceilDiv_mul hn) g

private theorem evalLin_chunkVec {R : Type*} [CommRing R] {M n : ℕ} (hn : 1 ≤ n)
    (c : Fin M → R) (w : Fin (M ⌈/⌉ n) → Fin n → R) :
    evalLin (chunkVec n c) w = c ⬝ᵥ unchunkVec hn w :=
  sum_chunked hn (fun blk col => chunkVec n c blk col * w blk col)
    (fun i => c i * unchunkVec hn w i) fun j => by
    simp only [chunkVec, Prod.mk.eta, Equiv.apply_symm_apply]
    split_ifs with h
    · simp only [unchunkVec, Fin.eta]
    · exact zero_mul _

private theorem chunkIntVec_ell2Sq {M n : ℕ} (hn : 1 ≤ n) (v : Fin M × Fin 64 → ℤ) :
    (∑ blk : Fin (M ⌈/⌉ n), polyVecEll2Sq (chunkIntVec n v blk)) = polyVecEll2Sq v := by
  simp only [polyVecEll2Sq, Fintype.sum_prod_type]
  exact sum_chunked hn (fun blk col => ∑ k : Fin 64, chunkIntVec n v blk (col, k) ^ 2)
    (fun i => ∑ k : Fin 64, v (i, k) ^ 2) fun j => by
    simp only [chunkIntVec, chunkVec, Prod.mk.eta, Equiv.apply_symm_apply]
    split_ifs with h
    · rfl
    · simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]

private theorem unchunkIntVec_ell2Sq_le {M n : ℕ} (hn : 1 ≤ n)
    (w : Fin (M ⌈/⌉ n) → Fin n × Fin 64 → ℤ) :
    polyVecEll2Sq (unchunkIntVec hn w) ≤ ∑ blk : Fin (M ⌈/⌉ n), polyVecEll2Sq (w blk) := by
  simp only [polyVecEll2Sq, Fintype.sum_prod_type]
  rw [← Fin.sum_pad_zero (Nat.le_ceilDiv_mul hn)
    (fun i : Fin M => ∑ k : Fin 64, unchunkIntVec hn w (i, k) ^ 2),
    ← Fintype.sum_prod_type (f := fun bc : Fin (M ⌈/⌉ n) × Fin n =>
      ∑ k : Fin 64, w bc.1 (bc.2, k) ^ 2),
    ← (finProdFinEquiv (m := M ⌈/⌉ n) (n := n)).symm.sum_comp]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact le_of_eq (Finset.sum_congr rfl fun _ _ => by
      simp only [unchunkIntVec, unchunkVec, Fin.eta])
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem chunkIntVec_centered {M n Q : ℕ} {v : Fin M × Fin 64 → ℤ}
    (hv : ∀ p, 2 * |v p| ≤ (Q : ℤ)) (blk : Fin (M ⌈/⌉ n)) (q : Fin n × Fin 64) :
    2 * |chunkIntVec n v blk q| ≤ (Q : ℤ) := by
  dsimp only [chunkIntVec, chunkVec]
  split_ifs with h
  · exact hv _
  · simp only [Pi.zero_apply, abs_zero, mul_zero]
    exact Int.natCast_nonneg Q

private def append3 {α : Type*} {a b c : ℕ}
    (f₁ : Fin a → α) (f₂ : Fin b → α) (f₃ : Fin c → α) : Fin (a + b + c) → α :=
  Fin.append (Fin.append f₁ f₂) f₃

private def slice1 {α : Type*} {a b c : ℕ} (f : Fin (a + b + c) → α) : Fin a → α :=
  fun i => f (Fin.castAdd c (Fin.castAdd b i))

private def slice2 {α : Type*} {a b c : ℕ} (f : Fin (a + b + c) → α) : Fin b → α :=
  fun i => f (Fin.castAdd c (Fin.natAdd a i))

private def slice3 {α : Type*} {a b c : ℕ} (f : Fin (a + b + c) → α) : Fin c → α :=
  fun i => f (Fin.natAdd (a + b) i)

private theorem sum_fin_three {α : Type*} [AddCommMonoid α] {a b c : ℕ}
    (f : Fin (a + b + c) → α) :
    ∑ i, f i = (∑ i : Fin a, slice1 f i) + (∑ i : Fin b, slice2 f i) +
      (∑ i : Fin c, slice3 f i) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

private theorem evalLin_append3 {R : Type*} [CommRing R] {a b c n : ℕ}
    (φ₁ : Fin a → Fin n → R) (φ₂ : Fin b → Fin n → R) (φ₃ : Fin c → Fin n → R)
    (s : Fin (a + b + c) → Fin n → R) :
    evalLin (append3 φ₁ φ₂ φ₃) s =
      evalLin φ₁ (slice1 s) + evalLin φ₂ (slice2 s) + evalLin φ₃ (slice3 s) := by
  dsimp only [evalLin]
  rw [sum_fin_three]
  simp only [slice1, slice2, slice3, append3, Fin.append_left, Fin.append_right]

private def embedQuad1 {R : Type*} [Zero R] {a b c : ℕ} (q : Fin a → Fin a → R) :
    Fin (a + b + c) → Fin (a + b + c) → R :=
  append3 (fun i => append3 (q i) (fun _ => 0) (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => 0)

private theorem evalQuad_embedQuad1 {R : Type*} [CommRing R] {a b c n : ℕ}
    (q : Fin a → Fin a → R) (s : Fin (a + b + c) → Fin n → R) :
    evalQuad (embedQuad1 q) s s = evalQuad q (slice1 s) (slice1 s) := by
  dsimp only [evalQuad]
  rw [sum_fin_three]
  simp only [slice1, slice2, slice3, embedQuad1, append3, Fin.append_left, Fin.append_right,
    zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_three]
  simp only [slice1, slice2, slice3, Fin.append_left, Fin.append_right, zero_mul,
    Finset.sum_const_zero, add_zero]

private theorem evalQuad_zero {R : Type*} [CommRing R] {r n : ℕ} (s : Fin r → Fin n → R) :
    evalQuad (0 : Fin r → Fin r → R) s s = 0 := by
  simp only [evalQuad, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem evalLin_zero {R : Type*} [CommRing R] {r n : ℕ} (s : Fin r → Fin n → R) :
    evalLin (0 : Fin r → Fin n → R) s = 0 := by
  simp only [evalLin, Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero]

private def recompWeights (spec : SplittingRingSpec) {M : ℕ} (b d : ℕ) (w : Fin M → spec.Ring) :
    Fin (M * d) → spec.Ring := fun md =>
  let p := finProdFinEquiv.symm md
  ((b ^ p.2.val : ℕ) : spec.Ring) * w p.1

private theorem recompWeights_dot (spec : SplittingRingSpec) {M b d : ℕ}
    (w : Fin M → spec.Ring) (limbs : Fin (M * d) → spec.Ring) :
    recompWeights spec b d w ⬝ᵥ limbs = w ⬝ᵥ recompRingVec spec b d limbs := by
  simp only [dotProduct, recompWeights, recompRingVec, Finset.mul_sum]
  rw [← (finProdFinEquiv (m := M) (n := d)).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [Equiv.symm_apply_apply]
    ring

private theorem packT_dot {R : Type*} [CommRing R] {r κ : ℕ}
    (w : Fin r → Fin κ → R) (v : Fin (r * κ) → R) :
    packT w ⬝ᵥ v = ∑ i : Fin r, ∑ q : Fin κ, w i q * unpackT v i q := by
  simp only [dotProduct, packT, unpackT]
  rw [← (finProdFinEquiv (m := r) (n := κ)).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [Equiv.symm_apply_apply]

private theorem packGH_dot {R : Type*} [CommRing R] {r : ℕ}
    (wg wh : Fin r → Fin r → R) (v : Fin (r * r + r * r) → R) :
    packGH wg wh ⬝ᵥ v =
      (∑ i : Fin r, ∑ j : Fin r, wg i j * unpackG v i j) +
      (∑ i : Fin r, ∑ j : Fin r, wh i j * unpackH v i j) := by
  simp only [dotProduct, packGH, unpackG, unpackH]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;>
  · rw [← (finProdFinEquiv (m := r) (n := r)).sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [Equiv.symm_apply_apply]

private def recompZRing (spec : SplittingRingSpec) (b : ℕ) {d n : ℕ}
    (zR : Fin d → Fin n → spec.Ring) : Fin n → spec.Ring :=
  ∑ ℓ : Fin d, ((b ^ ℓ.val : ℕ) : spec.Ring) • zR ℓ

private theorem liftIntVec_recompZInt (spec : SplittingRingSpec) (b : ℕ) {d n : ℕ}
    (zLimbs : Fin d → Fin n × Fin 64 → ℤ) :
    liftIntVec spec (recompZInt b zLimbs) =
      recompZRing spec b (fun ℓ => liftIntVec spec (zLimbs ℓ)) := by
  funext col
  ext k
  simp only [liftIntVec, recompZInt, recompZRing, SplittingRingSpec.ofIntPoly,
    Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Finset.sum_apply, Negacyclic.coeffs_sum,
    Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    natCast_mul_coeffs]
  simp only [Nat.cast_pow]

private def zLinForm (spec : SplittingRingSpec) (bz dz : ℕ) {n : ℕ} (v : Fin n → spec.Ring) :
    Fin dz → Fin n → spec.Ring := fun ℓ => ((bz ^ ℓ.val : ℕ) : spec.Ring) • v

private theorem evalLin_zLinForm (spec : SplittingRingSpec) (bz dz : ℕ) {n : ℕ}
    (v : Fin n → spec.Ring) (zR : Fin dz → Fin n → spec.Ring) :
    evalLin (zLinForm spec bz dz v) zR = v ⬝ᵥ recompZRing spec bz zR := by
  simp only [evalLin, zLinForm, recompZRing, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def zQuadForm (spec : SplittingRingSpec) (bz dz : ℕ) :
    Fin dz → Fin dz → spec.Ring := fun ℓ₁ ℓ₂ =>
  ((bz ^ ℓ₁.val : ℕ) : spec.Ring) * ((bz ^ ℓ₂.val : ℕ) : spec.Ring)

private theorem evalQuad_zQuadForm (spec : SplittingRingSpec) (bz dz : ℕ) {n : ℕ}
    (zR : Fin dz → Fin n → spec.Ring) :
    evalQuad (zQuadForm spec bz dz) zR zR =
      recompZRing spec bz zR ⬝ᵥ recompZRing spec bz zR := by
  simp only [evalQuad, zQuadForm, recompZRing, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## 2. Next-Level Principal Relation Reduction -/

/-- Number of length-`n` witness blocks holding `tLimbs`. -/
abbrev LabradorFoldParams.tBlocks {spec : SplittingRingSpec} {r : ℕ}
    (fp : LabradorFoldParams spec r) (n : ℕ) : ℕ :=
  (r * fp.κ * fp.d₁) ⌈/⌉ n

/-- Number of length-`n` witness blocks holding `ghLimbs`. -/
abbrev LabradorFoldParams.ghBlocks {spec : SplittingRingSpec} {r : ℕ}
    (fp : LabradorFoldParams spec r) (n : ℕ) : ℕ :=
  ((r * r + r * r) * fp.d₂) ⌈/⌉ n

/-- Number of witness vectors `r'` in the next recursive Principal Relation level. -/
abbrev LabradorFoldParams.nextR {spec : SplittingRingSpec} {r : ℕ}
    (fp : LabradorFoldParams spec r) (n : ℕ) : ℕ :=
  fp.dz + fp.tBlocks n + fp.ghBlocks n

/-- Number of full-ring constraints `L'` in the next recursive Principal Relation level
(`κ₁` for `B`, `κ₂` for `C`, `κ` for `A`, `r * r` for `g`-symmetry, plus 3 for agg/`h`/`g`). -/
abbrev LabradorFoldParams.nextL {spec : SplittingRingSpec} {r : ℕ}
    (fp : LabradorFoldParams spec r) : ℕ :=
  fp.κ₁ + fp.κ₂ + fp.κ + r * r + 3

/-- Pack a `FoldedOpening` into a next-level `PrincipalRelationWit (fp.nextR n) n`. -/
def packNextWit {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (op : FoldedOpening n fp) :
    PrincipalRelationWit (fp.nextR n) n :=
  ⟨append3 op.zLimbs (chunkIntVec n op.tLimbs) (chunkIntVec n op.ghLimbs)⟩

/-- Unpack a next-level `PrincipalRelationWit (fp.nextR n) n` back into a `FoldedOpening n fp`. -/
def unpackNextWit {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    (fp : LabradorFoldParams spec r) (wit' : PrincipalRelationWit (fp.nextR n) n) :
    FoldedOpening n fp where
  zLimbs := slice1 wit'.sInt
  tLimbs := unchunkIntVec hn (slice2 wit'.sInt)
  ghLimbs := unchunkIntVec hn (slice3 wit'.sInt)

/-- `unpackNextWit` is a left inverse of `packNextWit`. -/
theorem unpackNextWit_packNextWit {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    {fp : LabradorFoldParams spec r} (op : FoldedOpening n fp) :
    unpackNextWit hn fp (packNextWit op) = op := by
  cases op with | mk zL tL ghL =>
  dsimp only [unpackNextWit, packNextWit, append3]
  congr 1
  · funext i
    simp only [slice1, Fin.append_left]
  · have h : slice2 (Fin.append (Fin.append zL (chunkIntVec n tL)) (chunkIntVec n ghL)) =
        chunkIntVec n tL := funext fun i => by
      simp only [slice2, Fin.append_left, Fin.append_right]
    rw [h, unchunkIntVec_chunkIntVec hn]
  · have h : slice3 (Fin.append (Fin.append zL (chunkIntVec n tL)) (chunkIntVec n ghL)) =
        chunkIntVec n ghL := funext fun i => by simp only [slice3, Fin.append_right]
    rw [h, unchunkIntVec_chunkIntVec hn]

private structure FullConstraintRow (R : Type) (r' n : ℕ) where
  a : Fin r' → Fin r' → R
  φ : Fin r' → Fin n → R
  b : R

private def mkNextLin {spec : SplittingRingSpec} {r n : ℕ}
    (fp : LabradorFoldParams spec r) (φz : Fin fp.dz → Fin n → spec.Ring)
    (cT : Fin (r * fp.κ * fp.d₁) → spec.Ring)
    (cGH : Fin ((r * r + r * r) * fp.d₂) → spec.Ring) :
    Fin (fp.nextR n) → Fin n → spec.Ring :=
  append3 φz (chunkVec n cT) (chunkVec n cGH)

private theorem evalLin_mkNextLin {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    (fp : LabradorFoldParams spec r) (φz : Fin fp.dz → Fin n → spec.Ring)
    (cT : Fin (r * fp.κ * fp.d₁) → spec.Ring)
    (cGH : Fin ((r * r + r * r) * fp.d₂) → spec.Ring)
    (wit' : PrincipalRelationWit (fp.nextR n) n) :
    evalLin (mkNextLin fp φz cT cGH) (wit'.toRing spec) =
      evalLin φz (fun ℓ => liftIntVec spec ((unpackNextWit hn fp wit').zLimbs ℓ)) +
      cT ⬝ᵥ liftIntVec spec (unpackNextWit hn fp wit').tLimbs +
      cGH ⬝ᵥ liftIntVec spec (unpackNextWit hn fp wit').ghLimbs := by
  dsimp only [mkNextLin]
  rw [evalLin_append3, evalLin_chunkVec hn, evalLin_chunkVec hn]
  rfl

private def nextRows {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (u₂ : Fin fp.κ₂ → spec.Ring)
    (α : Fin r → Fin r → spec.Ring) (φAgg : Fin r → Fin n → spec.Ring) (bAgg : spec.Ring)
    (c : Fin r → LabChallenge) : Fin fp.nextL → FullConstraintRow spec.Ring (fp.nextR n) n :=
  let rowB : Fin fp.κ₁ → FullConstraintRow spec.Ring (fp.nextR n) n := fun q =>
    ⟨0, mkNextLin fp 0 (crs.matB q) 0, u₁ q⟩
  let rowC : Fin fp.κ₂ → FullConstraintRow spec.Ring (fp.nextR n) n := fun q =>
    ⟨0, mkNextLin fp 0 0 (crs.matC q), u₂ q⟩
  let rowA : Fin fp.κ → FullConstraintRow spec.Ring (fp.nextR n) n := fun q =>
    ⟨0, mkNextLin fp (zLinForm spec fp.bz fp.dz (crs.matA q))
      (-(recompWeights spec fp.b₁ fp.d₁
        (packT fun i q' => if q' = q then (c i).toRing spec else 0))) 0, 0⟩
  let rowSym : Fin (r * r) → FullConstraintRow spec.Ring (fp.nextR n) n := fun ij =>
    let p := finProdFinEquiv.symm ij
    ⟨0, mkNextLin fp 0 0 (recompWeights spec fp.b₂ fp.d₂
      (packGH (fun i j => (if i = p.1 ∧ j = p.2 then 1 else 0) -
        (if i = p.2 ∧ j = p.1 then 1 else 0)) 0)), 0⟩
  let rowAgg : FullConstraintRow spec.Ring (fp.nextR n) n :=
    ⟨0, mkNextLin fp 0 0 (recompWeights spec fp.b₂ fp.d₂
      (packGH α (fun i j => if i = j then 1 else 0))), bAgg⟩
  let rowH : FullConstraintRow spec.Ring (fp.nextR n) n :=
    ⟨0, mkNextLin fp (zLinForm spec fp.bz fp.dz (∑ i : Fin r, (c i).toRing spec • φAgg i)) 0
      (-(recompWeights spec fp.b₂ fp.d₂
        (packGH 0 (fun i j => (c i).toRing spec * (c j).toRing spec)))), 0⟩
  let rowG : FullConstraintRow spec.Ring (fp.nextR n) n :=
    ⟨embedQuad1 (zQuadForm spec fp.bz fp.dz),
      mkNextLin fp 0 0 (-(recompWeights spec fp.b₂ fp.d₂
        (packGH (fun i j => (c i).toRing spec * (c j).toRing spec) 0))), 0⟩
  Fin.append (Fin.append (Fin.append (Fin.append rowB rowC) rowA) rowSym) ![rowAgg, rowH, rowG]

/-- Build the next-level `PrincipalRelationStmt` encoding all 7 algebraic folding checks of
`FoldedOpening.AlgValid` with norm bound `βNext` and `K' = 0`. -/
def buildNextStmt {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (u₂ : Fin fp.κ₂ → spec.Ring)
    (α : Fin r → Fin r → spec.Ring) (φAgg : Fin r → Fin n → spec.Ring) (bAgg : spec.Ring)
    (c : Fin r → LabChallenge) (βNext : ℕ) :
    PrincipalRelationStmt spec (fp.nextR n) n fp.nextL 0 :=
  let rs := nextRows crs u₁ u₂ α φAgg bAgg c
  { a := fun f => (rs f).a, φ := fun f => (rs f).φ, b := fun f => (rs f).b
    a' := Fin.elim0, φ' := Fin.elim0, b' := Fin.elim0, β := βNext }

/-- Norm-bound projection of `buildNextStmt`. -/
@[simp] theorem buildNextStmt_beta {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (u₂ : Fin fp.κ₂ → spec.Ring)
    (α : Fin r → Fin r → spec.Ring) (φAgg : Fin r → Fin n → spec.Ring) (bAgg : spec.Ring)
    (c : Fin r → LabChallenge) (βNext : ℕ) :
    (buildNextStmt crs u₁ u₂ α φAgg bAgg c βNext).β = βNext := by
  rfl

/-- Updating `β` on `buildNextStmt` replaces its norm-bound parameter. -/
@[simp] theorem buildNextStmt_with_beta {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (u₂ : Fin fp.κ₂ → spec.Ring)
    (α : Fin r → Fin r → spec.Ring) (φAgg : Fin r → Fin n → spec.Ring) (bAgg : spec.Ring)
    (c : Fin r → LabChallenge) (β₁ β₂ : ℕ) :
    { buildNextStmt crs u₁ u₂ α φAgg bAgg c β₁ with β := β₂ } =
      buildNextStmt crs u₁ u₂ α φAgg bAgg c β₂ := by
  rfl

private theorem sum_ite_pair {R : Type*} [CommRing R] {r : ℕ}
    (M : Fin r → Fin r → R) (a b : Fin r) :
    (∑ i : Fin r, ∑ j : Fin r, (if i = a ∧ j = b then (1 : R) else 0) * M i j) = M a b := by
  have hi : ∀ i : Fin r,
      (∑ j : Fin r, (if i = a ∧ j = b then (1 : R) else 0) * M i j) =
        if i = a then M a b else 0 := fun i => by
    by_cases hia : i = a
    · subst hia
      simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    · simp only [hia, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  simp_rw [hi]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem evalConstraint_mkNextLin_zero {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    (fp : LabradorFoldParams spec r) (φZ : Fin fp.dz → Fin n → spec.Ring)
    (φT : Fin (r * fp.κ * fp.d₁) → spec.Ring)
    (φGH : Fin ((r * r + r * r) * fp.d₂) → spec.Ring)
    (wit' : PrincipalRelationWit (fp.nextR n) n) :
    evalConstraint 0 (mkNextLin fp φZ φT φGH) (wit'.toRing spec) =
      evalLin φZ (fun ℓ => liftIntVec spec ((unpackNextWit hn fp wit').zLimbs ℓ)) +
        φT ⬝ᵥ liftIntVec spec (unpackNextWit hn fp wit').tLimbs +
        φGH ⬝ᵥ liftIntVec spec (unpackNextWit hn fp wit').ghLimbs := by
  simp only [evalConstraint, evalQuad_zero, zero_add, evalLin_mkNextLin hn]

private theorem nextRow_sym_iff {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    (fp : LabradorFoldParams spec r) (wit' : PrincipalRelationWit (fp.nextR n) n) :
    let g := gOfLimbs spec fp.b₂ fp.d₂ (unpackNextWit hn fp wit').ghLimbs
    (∀ ij : Fin (r * r),
      let p := finProdFinEquiv.symm ij
      evalConstraint 0 (mkNextLin fp 0 0 (recompWeights spec fp.b₂ fp.d₂
        (packGH (fun i j => (if i = p.1 ∧ j = p.2 then (1 : spec.Ring) else 0) -
          (if i = p.2 ∧ j = p.1 then 1 else 0)) 0))) (wit'.toRing spec) = 0) ↔
    (∀ i j : Fin r, g i j = g j i) := by
  intro g
  have hev (a b : Fin r) : evalConstraint 0 (mkNextLin fp 0 0 (recompWeights spec fp.b₂ fp.d₂
      (packGH (fun i j => (if i = a ∧ j = b then (1 : spec.Ring) else 0) -
        (if i = b ∧ j = a then 1 else 0)) 0))) (wit'.toRing spec) = g a b - g b a := by
    simp only [evalConstraint_mkNextLin_zero hn, evalLin_zero, zero_dotProduct, zero_add,
      recompWeights_dot, packGH_dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      sub_mul, Finset.sum_sub_distrib, sum_ite_pair]
    rfl
  refine ⟨fun h i j => ?_, fun h ij => by dsimp only; rw [hev, h, sub_self]⟩
  have hij := h (finProdFinEquiv (i, j))
  dsimp only at hij
  rw [Equiv.symm_apply_apply] at hij
  exact sub_eq_zero.mp ((hev i j).symm.trans hij)

/-- **Exact algebraic equivalence** of `buildNextStmt` and `FoldedOpening.AlgValid`. -/
theorem buildNextStmt_eqs_iff {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    (u₁ : Fin fp.κ₁ → spec.Ring) (u₂ : Fin fp.κ₂ → spec.Ring)
    (α : Fin r → Fin r → spec.Ring) (φAgg : Fin r → Fin n → spec.Ring) (bAgg : spec.Ring)
    (c : Fin r → LabChallenge) (βNext : ℕ) (wit' : PrincipalRelationWit (fp.nextR n) n) :
    (let ns := buildNextStmt crs u₁ u₂ α φAgg bAgg c βNext
     ∀ f : Fin fp.nextL, evalConstraint (ns.a f) (ns.φ f) (wit'.toRing spec) = ns.b f) ↔
      (unpackNextWit hn fp wit').AlgValid crs u₁ u₂ α φAgg bAgg c := by
  dsimp only [buildNextStmt, nextRows, LabradorFoldParams.nextL]
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    and_true]
  have hB : (∀ q : Fin fp.κ₁, evalConstraint 0 (mkNextLin fp 0 (crs.matB q) 0)
        (wit'.toRing spec) = u₁ q) ↔
      crs.matB *ᵥ liftIntVec spec (unpackNextWit hn fp wit').tLimbs = u₁ := by
    simp only [evalConstraint_mkNextLin_zero hn, evalLin_zero, zero_dotProduct, zero_add, add_zero,
      funext_iff, Matrix.mulVec]
  have hC : (∀ q : Fin fp.κ₂, evalConstraint 0 (mkNextLin fp 0 0 (crs.matC q))
        (wit'.toRing spec) = u₂ q) ↔
      crs.matC *ᵥ liftIntVec spec (unpackNextWit hn fp wit').ghLimbs = u₂ := by
    simp only [evalConstraint_mkNextLin_zero hn, evalLin_zero, zero_dotProduct, zero_add,
      funext_iff, Matrix.mulVec]
  have hA : (∀ q : Fin fp.κ, evalConstraint 0 (mkNextLin fp (zLinForm spec fp.bz fp.dz (crs.matA q))
        (-(recompWeights spec fp.b₁ fp.d₁
          (packT fun i q' => if q' = q then (c i).toRing spec else 0))) 0)
        (wit'.toRing spec) = 0) ↔
      crs.matA *ᵥ liftIntVec spec (recompZInt fp.bz (unpackNextWit hn fp wit').zLimbs) =
        ∑ i : Fin r, (c i).toRing spec •
          tOfLimbs spec fp.b₁ fp.d₁ (unpackNextWit hn fp wit').tLimbs i := by
    rw [funext_iff]
    refine forall_congr' fun q => ?_
    simp only [evalConstraint_mkNextLin_zero hn, zero_dotProduct, add_zero, evalLin_zLinForm,
      neg_dotProduct, recompWeights_dot, packT_dot, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← sub_eq_add_neg, sub_eq_zero, liftIntVec_recompZInt,
      Matrix.mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tOfLimbs]
  have hAgg : evalConstraint 0 (mkNextLin fp 0 0 (recompWeights spec fp.b₂ fp.d₂
        (packGH α (fun i j => if i = j then 1 else 0)))) (wit'.toRing spec) = bAgg ↔
      (∑ i, ∑ j, α i j * gOfLimbs spec fp.b₂ fp.d₂ (unpackNextWit hn fp wit').ghLimbs i j) +
        (∑ i, hOfLimbs spec fp.b₂ fp.d₂ (unpackNextWit hn fp wit').ghLimbs i i) = bAgg := by
    simp only [evalConstraint_mkNextLin_zero hn, evalLin_zero, zero_dotProduct, zero_add,
      recompWeights_dot, packGH_dot, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; rfl
  have hH : evalConstraint 0 (mkNextLin fp (zLinForm spec fp.bz fp.dz
        (∑ i, (c i).toRing spec • φAgg i)) 0 (-(recompWeights spec fp.b₂ fp.d₂
          (packGH 0 (fun i j => (c i).toRing spec * (c j).toRing spec))))) (wit'.toRing spec) = 0 ↔
      (∑ i, (c i).toRing spec • φAgg i) ⬝ᵥ
          liftIntVec spec (recompZInt fp.bz (unpackNextWit hn fp wit').zLimbs) =
        ∑ i, ∑ j, (c i).toRing spec * (c j).toRing spec *
          hOfLimbs spec fp.b₂ fp.d₂ (unpackNextWit hn fp wit').ghLimbs i j := by
    simp only [evalConstraint_mkNextLin_zero hn, zero_dotProduct, add_zero, zero_add,
      evalLin_zLinForm, neg_dotProduct, recompWeights_dot, packGH_dot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, ← sub_eq_add_neg, sub_eq_zero, liftIntVec_recompZInt]; rfl
  have hG : evalConstraint (embedQuad1 (zQuadForm spec fp.bz fp.dz)) (mkNextLin fp 0 0
        (-(recompWeights spec fp.b₂ fp.d₂ (packGH (fun i j => (c i).toRing spec *
          (c j).toRing spec) 0)))) (wit'.toRing spec) = 0 ↔
      liftIntVec spec (recompZInt fp.bz (unpackNextWit hn fp wit').zLimbs) ⬝ᵥ
          liftIntVec spec (recompZInt fp.bz (unpackNextWit hn fp wit').zLimbs) =
        ∑ i, ∑ j, (c i).toRing spec * (c j).toRing spec *
          gOfLimbs spec fp.b₂ fp.d₂ (unpackNextWit hn fp wit').ghLimbs i j := by
    simp only [evalConstraint, evalQuad_embedQuad1, evalLin_mkNextLin hn, evalLin_zero,
      zero_dotProduct, neg_dotProduct, recompWeights_dot, packGH_dot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_sub, ← sub_eq_add_neg, sub_eq_zero,
      liftIntVec_recompZInt, evalQuad_zQuadForm]; rfl
  have hSym := nextRow_sym_iff hn fp wit'
  dsimp only at hSym
  rw [hB, hC, hA, hSym, hAgg, hH, hG]
  dsimp only [FoldedOpening.AlgValid]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, h7⟩⟩

/-- Exact total `ℓ₂²` norm of `packNextWit op`. -/
theorem packNextWit_totalEll2Sq {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    {fp : LabradorFoldParams spec r} (op : FoldedOpening n fp) :
    (packNextWit op).totalEll2Sq =
      (∑ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ)) +
      polyVecEll2Sq op.tLimbs + polyVecEll2Sq op.ghLimbs := by
  dsimp only [PrincipalRelationWit.totalEll2Sq, packNextWit]
  rw [sum_fin_three]
  simp only [slice1, slice2, slice3, append3, Fin.append_left, Fin.append_right,
    chunkIntVec_ell2Sq hn]

/-- **Completeness of the next-level reduction**: an honest 1-round `honestOpening` packed via
`packNextWit` satisfies `principalRelation` for `buildNextStmt` whenever
`fp.honestNextEll2Sq n ≤ βNext²`. -/
theorem buildNextStmt_honest_complete {spec : SplittingRingSpec} {r n L K : ℕ} (hn : 1 ≤ n)
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    {stmt : PrincipalRelationStmt spec r n L K} {wit : PrincipalRelationWit r n}
    (hrel : principalRelation spec stmt wit) (hβ : stmt.β ≤ fp.βHon)
    {βNext : ℕ} (hNext : fp.honestNextEll2Sq n ≤ βNext ^ 2)
    (Ω : JLSeed fp.mJl (r * (n * 64))) (ψ : PsiChal spec fp.ℓψ K fp.mJl)
    (ω : OmegaChal L fp.ℓψ) (c : Fin r → LabChallenge) :
    let φAgg := omegaAggPhi stmt Ω ψ ω
    principalRelation spec
      (buildNextStmt crs (honestU1 crs wit) (honestU2 crs φAgg wit)
        (omegaAggA stmt ψ ω) φAgg (omegaAggB stmt (honestBpp stmt wit Ω ψ) ω) c βNext)
      (packNextWit (honestOpening crs φAgg wit c)) := by
  intro φAgg
  have hAlg := honest_opening_algValid crs hrel Ω ψ ω c
  rcases hrel with ⟨_, _, hwβ, _⟩
  have hwβ' : wit.totalEll2Sq ≤ (fp.βHon : ℤ) ^ 2 :=
    hwβ.trans (by exact_mod_cast Nat.pow_le_pow_left hβ 2)
  rcases honest_opening_norm_and_center crs φAgg hwβ' c with ⟨_, _, _, hcZ, hcT, hcGH⟩
  refine ⟨?_, fun k => k.elim0, ?_, fun i p => ?_⟩
  · exact (buildNextStmt_eqs_iff hn crs _ _ _ _ _ c βNext _).mpr
      (by rwa [unpackNextWit_packNextWit hn])
  · rw [packNextWit_totalEll2Sq hn]
    exact (honest_opening_total_ell2Sq_le crs φAgg hwβ' c).trans (by exact_mod_cast hNext)
  · dsimp only [packNextWit, append3]
    refine Fin.addCases (fun ab => ?_) (fun bgh => ?_) i
    · refine Fin.addCases (fun ℓ => ?_) (fun bt => ?_) ab
      · simp only [Fin.append_left]
        exact hcZ ℓ p
      · simp only [Fin.append_left, Fin.append_right]
        exact chunkIntVec_centered hcT bt p
    · simp only [Fin.append_right]
      exact chunkIntVec_centered hcGH bgh p

/-- **Soundness of the next-level reduction**: any witness satisfying `buildNextStmt` at bound
`β'Ext` unpacks to a `FoldedOpening` satisfying `AlgValid`, the combined sum-norm inequality
`(∑ ℓ, ‖zLimbs ℓ‖₂²) + ‖tLimbs‖₂² + ‖ghLimbs‖₂² ≤ β'Ext²`, and per-component `NormValid`. -/
theorem buildNextStmt_sound {spec : SplittingRingSpec} {r n : ℕ} (hn : 1 ≤ n)
    {fp : LabradorFoldParams spec r} (crs : LabradorFoldCRS spec n fp)
    {u₁ : Fin fp.κ₁ → spec.Ring} {u₂ : Fin fp.κ₂ → spec.Ring}
    {α : Fin r → Fin r → spec.Ring} {φAgg : Fin r → Fin n → spec.Ring} {bAgg : spec.Ring}
    {c : Fin r → LabChallenge} {β'Ext : ℕ} {wit' : PrincipalRelationWit (fp.nextR n) n}
    (hrel : principalRelation spec (buildNextStmt crs u₁ u₂ α φAgg bAgg c β'Ext) wit') :
    let op := unpackNextWit hn fp wit'
    op.AlgValid crs u₁ u₂ α φAgg bAgg c ∧
    (∑ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ)) +
      polyVecEll2Sq op.tLimbs + polyVecEll2Sq op.ghLimbs ≤ (β'Ext : ℤ) ^ 2 ∧
    op.NormValid (fun _ => β'Ext) β'Ext β'Ext := by
  intro op
  rcases hrel with ⟨hfull, _, hnorm, _⟩
  have hAlg : op.AlgValid crs u₁ u₂ α φAgg bAgg c :=
    (buildNextStmt_eqs_iff hn crs u₁ u₂ α φAgg bAgg c β'Ext wit').mp hfull
  dsimp only [PrincipalRelationWit.totalEll2Sq, buildNextStmt] at hnorm
  rw [sum_fin_three] at hnorm
  have hsum : (∑ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ)) +
      polyVecEll2Sq op.tLimbs + polyVecEll2Sq op.ghLimbs ≤ (β'Ext : ℤ) ^ 2 := by
    have ht := unchunkIntVec_ell2Sq_le hn (slice2 wit'.sInt)
    have hgh := unchunkIntVec_ell2Sq_le hn (slice3 wit'.sInt)
    dsimp only [op, unpackNextWit, slice1, slice2, slice3] at hnorm ht hgh ⊢
    linarith
  have hnnZ : 0 ≤ ∑ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ) :=
    Finset.sum_nonneg fun _ _ => polyVecEll2Sq_nonneg _
  have hnnT := polyVecEll2Sq_nonneg op.tLimbs
  have hnnGH := polyVecEll2Sq_nonneg op.ghLimbs
  refine ⟨hAlg, hsum, fun ℓ => ?_, by linarith, by linarith⟩
  have hℓ :=
    Finset.single_le_sum (fun j _ => polyVecEll2Sq_nonneg (op.zLimbs j)) (Finset.mem_univ ℓ)
  linarith

/-! ## 3. Parameterized Rejection-Masking Interface & Uniform-Box Instance -/

/-- Abstract rejection-sampling mask specification over `ι → ℤ` with statistical simulation slack
`εRej : ℝ≥0`. Uniform-box Lyubashevsky masking achieves `εRej = 0`; approximate discrete-Gaussian
rejection samplers (as in [LyubashevskyNguyenPlancon2022], locator not verified) can instantiate
the same interface with randomized `respond` and `εRej > 0`. -/
structure RejectionMaskSpec (ι : Type*) where
  /-- Distribution of the fresh masking vector `y : ι → ℤ`. -/
  maskDist : PMF (ι → ℤ)
  /-- Possibly-randomized rejection-sampling response given mask `y` and shift `v`. -/
  respond : (ι → ℤ) → (ι → ℤ) → PMF (Option (ι → ℤ))
  /-- Witness-independent simulated output distribution over `Option (ι → ℤ)`. -/
  simDist : PMF (Option (ι → ℤ))
  /-- Maximum allowed `ℓ_∞` norm of the secret shift `v`. -/
  shiftBound : ℕ
  /-- Maximum `ℓ_∞` norm of any accepted response `z = y + v`. -/
  respBound : ℕ
  /-- Statistical distance (`CloseTo`) between the real masked output and `simDist`. -/
  εRej : ℝ≥0
  /-- Upper bound on the single-attempt abort probability `Pr[none]`. -/
  εAbort : ℝ
  /-- Every accepted response equals `y + v` and obeys `‖z‖_∞ ≤ respBound`. -/
  respond_spec : ∀ y v z, some z ∈ (respond y v).support →
    z = y + v ∧ ∀ p, |z p| ≤ (respBound : ℤ)
  /-- For every shift with `‖v‖_∞ ≤ shiftBound`, the output law is `εRej`-close to `simDist`. -/
  close_to_sim : ∀ v, (∀ p, |v p| ≤ (shiftBound : ℤ)) →
    CloseTo (maskDist.bind fun y => respond y v) simDist (εRej : ℝ≥0∞)
  /-- For every shift with `‖v‖_∞ ≤ shiftBound`, the abort probability is at most `εAbort`. -/
  abort_le : ∀ v, (∀ p, |v p| ≤ (shiftBound : ℤ)) →
    ((maskDist.bind fun y => respond y v) none).toReal ≤ εAbort

private theorem uniformBoxMask_eq_boxReject {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ β : ℕ} (hβ : β ≤ γ) (v : ι → ℤ) :
    (PMF.uniformOfFinset (intBox ι γ) (intBox_nonempty γ)).bind
      (fun y => PMF.pure (if y + v ∈ intBox ι (γ - β) then some (y + v) else none)) =
    PMF.boxReject ι γ β v := by
  simp only [PMF.boxReject, PMF.shiftReject, PMF.map, Function.comp_def, hβ, ↓reduceIte]

/-- Concrete **uniform-box Lyubashevsky** `RejectionMaskSpec` on `[-γ, γ]^ι` with shift bound
`β ≤ γ`, exact simulation error **`εRej = 0`**, and Bernoulli abort bound
`εAbort = 2 * |ι| * β / (2 * γ + 1)`. -/
noncomputable def uniformBoxMaskSpec (ι : Type*) [Fintype ι] [DecidableEq ι]
    (γ β : ℕ) (hβ : β ≤ γ) : RejectionMaskSpec ι where
  maskDist := PMF.uniformOfFinset (intBox ι γ) (intBox_nonempty γ)
  respond y v := PMF.pure (if y + v ∈ intBox ι (γ - β) then some (y + v) else none)
  simDist := PMF.boxReject ι γ β 0
  shiftBound := β
  respBound := γ - β
  εRej := 0
  εAbort := 2 * (Fintype.card ι : ℝ) * (β : ℝ) / (2 * (γ : ℝ) + 1)
  respond_spec y v z hz := by
    rw [PMF.mem_support_pure_iff] at hz
    split_ifs at hz with hmem
    · cases hz
      exact ⟨rfl, mem_intBox.mp hmem⟩
  close_to_sim v hv := by
    rw [uniformBoxMask_eq_boxReject hβ v,
      PMF.boxReject_eq hβ (mem_intBox.mpr hv) (zero_mem_intBox β)]
    exact CloseTo.refl _
  abort_le v hv := by
    rw [uniformBoxMask_eq_boxReject hβ v]
    have hle := PMF.boxReject_apply_none_le hβ (mem_intBox.mpr hv)
    have hden : (0 : ℝ) < 2 * (γ : ℝ) + 1 := by positivity
    have hofR : (2 * (Fintype.card ι : ℝ≥0∞) * (β : ℝ≥0∞) / (2 * (γ : ℝ≥0∞) + 1)) =
        ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * (β : ℝ) / (2 * (γ : ℝ) + 1)) := by
      rw [ENNReal.ofReal_div_of_pos hden]
      norm_cast
    rw [hofR] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- `shiftBound` projection of `uniformBoxMaskSpec`. -/
@[simp] theorem uniformBoxMaskSpec_shiftBound (ι : Type*) [Fintype ι] [DecidableEq ι]
    (γ β : ℕ) (hβ : β ≤ γ) : (uniformBoxMaskSpec ι γ β hβ).shiftBound = β := by
  rfl

/-- `respBound` projection of `uniformBoxMaskSpec`. -/
@[simp] theorem uniformBoxMaskSpec_respBound (ι : Type*) [Fintype ι] [DecidableEq ι]
    (γ β : ℕ) (hβ : β ≤ γ) : (uniformBoxMaskSpec ι γ β hβ).respBound = γ - β := by
  rfl

/-- `uniformBoxMaskSpec` has exact zero statistical rejection error (`εRej = 0`). -/
@[simp] theorem uniformBoxMaskSpec_epsRej (ι : Type*) [Fintype ι] [DecidableEq ι]
    (γ β : ℕ) (hβ : β ≤ γ) : (uniformBoxMaskSpec ι γ β hβ).εRej = 0 := by
  rfl

/-- `εAbort` projection of `uniformBoxMaskSpec`. -/
@[simp] theorem uniformBoxMaskSpec_epsAbort (ι : Type*) [Fintype ι] [DecidableEq ι]
    (γ β : ℕ) (hβ : β ≤ γ) :
    (uniformBoxMaskSpec ι γ β hβ).εAbort =
      2 * (Fintype.card ι : ℝ) * (β : ℝ) / (2 * (γ : ℝ) + 1) := by
  rfl

/-- `uniformBoxMaskSpec` has strictly less than `1` abort bound whenever `|ι| * β ≤ γ`. -/
theorem uniformBoxMaskSpec_epsAbort_lt_one (ι : Type*) [Fintype ι] [DecidableEq ι]
    {γ β : ℕ} (hβ : β ≤ γ) (hγ : Fintype.card ι * β ≤ γ) :
    (uniformBoxMaskSpec ι γ β hβ).εAbort < 1 := by
  rw [uniformBoxMaskSpec_epsAbort, div_lt_one (by positivity : (0 : ℝ) < 2 * (γ : ℝ) + 1)]
  cast_linarith

/-- `uniformBoxMaskSpec` has abort bound strictly less than `1 / 2` (so `1 - εAbort > 1 / 2`)
whenever `2 * |ι| * β ≤ γ`. -/
theorem uniformBoxMaskSpec_epsAbort_lt_half (ι : Type*) [Fintype ι] [DecidableEq ι]
    {γ β : ℕ} (hβ : β ≤ γ) (hγ : 2 * Fintype.card ι * β ≤ γ) :
    (uniformBoxMaskSpec ι γ β hβ).εAbort < 1 / 2 := by
  rw [uniformBoxMaskSpec_epsAbort,
    div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (γ : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
  cast_linarith

/-! ## 4. Non-Vacuity Witness over `lab62SplittingSpec` -/

-- Concrete non-vacuous round-trip witness over `lab62SplittingSpec` (`r = 1, n = 1, L = 1, K = 1`,
-- nonzero unit witness `s = 1`, `βNext = 2 ^ 21`), chaining `buildNextStmt_sound ∘
-- buildNextStmt_honest_complete` and exercising `uniformBoxMaskSpec_epsAbort_lt_one` / `_lt_half`.
private example (Ω : JLSeed 2 (1 * (1 * 64))) (ψ : PsiChal lab62SplittingSpec 1 1 2)
    (ω : OmegaChal 1 1) (c : Fin 1 → LabChallenge) :
    let spec := lab62SplittingSpec
    let fp : LabradorFoldParams spec 1 :=
      { κ := 1, κ₁ := 1, κ₂ := 1, b₁ := 2 ^ 16, d₁ := 4, b₂ := 2 ^ 16, d₂ := 4
        bz := 16, dz := 2, mJl := 2, ℓψ := 1, βHon := 1
        hQ₁ := by rw [lab62SplittingSpec_modulus]; decide
        hc₁ := by rw [lab62SplittingSpec_modulus]; decide
        hQ₂ := by rw [lab62SplittingSpec_modulus]; decide
        hc₂ := by rw [lab62SplittingSpec_modulus]; decide
        hbz := by decide, hdz := by decide
        hcz := by rw [lab62SplittingSpec_modulus]; decide }
    let crs : LabradorFoldCRS spec 1 fp :=
      { matA := 1, matB := fun _ _ => 1, matC := fun _ _ => 1 }
    let wit : PrincipalRelationWit 1 1 :=
      { sInt := fun _ p => if p.2 = 0 then 1 else 0 }
    let stmt : PrincipalRelationStmt spec 1 1 1 1 :=
      { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 2
        a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 2, β := 1 }
    let φAgg := omegaAggPhi stmt Ω ψ ω
    let op := honestOpening crs φAgg wit c
    (op.AlgValid crs (honestU1 crs wit) (honestU2 crs φAgg wit)
        (omegaAggA stmt ψ ω) φAgg (omegaAggB stmt (honestBpp stmt wit Ω ψ) ω) c ∧
      (∑ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ)) +
        polyVecEll2Sq op.tLimbs + polyVecEll2Sq op.ghLimbs ≤ ((2 ^ 21 : ℕ) : ℤ) ^ 2 ∧
      op.NormValid (fun _ => 2 ^ 21) (2 ^ 21) (2 ^ 21)) ∧
    (uniformBoxMaskSpec (Fin 64) (64 * 59) 59 (by omega)).εAbort < 1 ∧
    (uniformBoxMaskSpec (Fin 64) (2 * 64 * 59) 59 (by omega)).εAbort < 1 / 2 := by
  intro spec fp crs wit stmt φAgg op
  have hw1 : wit.toRing spec 0 0 = 1 := by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_one, wit, Fin.ext_iff,
      Fin.val_zero]
    split_ifs <;> simp
  have hnorm : wit.totalEll2Sq = 1 := by
    simp only [PrincipalRelationWit.totalEll2Sq, polyVecEll2Sq, wit, Fintype.sum_prod_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp
  have hrel : principalRelation spec stmt wit := by
    refine ⟨fun _ => ?_, fun _ => ?_, by rw [hnorm]; decide, fun _ p => ?_⟩
    · simp only [evalConstraint, evalQuad, evalLin, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, stmt, hw1, mul_one, one_mul]
      norm_num
    · simp only [evalConstraint, evalQuad, evalLin, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, stmt, hw1, mul_one, one_mul]
      rw [show (1 : spec.Ring) + 1 = 2 by norm_num, show (2 : spec.Ring) = (2 : ZMod spec.modulus)
        • (1 : spec.Ring) by rw [Algebra.smul_def, map_ofNat, mul_one], Negacyclic.coeffs_smul,
        Pi.smul_apply, Negacyclic.coeffs_one]
      simp
    · dsimp only [wit]
      split_ifs
      · rw [lab62SplittingSpec_modulus]; decide
      · simp
  have hNext : fp.honestNextEll2Sq 1 ≤ (2 ^ 21) ^ 2 := by
    dsimp only [LabradorFoldParams.honestNextEll2Sq, LabradorFoldParams.zLimbInfBound, fp]
    decide
  have hcomp := buildNextStmt_honest_complete (le_refl 1) crs hrel le_rfl hNext Ω ψ ω c
  have hsound := buildNextStmt_sound (le_refl 1) crs hcomp
  rw [unpackNextWit_packNextWit (le_refl 1)] at hsound
  exact ⟨hsound,
    uniformBoxMaskSpec_epsAbort_lt_one (Fin 64) (by omega) (by simp),
    uniformBoxMaskSpec_epsAbort_lt_half (Fin 64) (by omega) (by simp)⟩

end Cslib.Crypto.Protocols.Labrador
