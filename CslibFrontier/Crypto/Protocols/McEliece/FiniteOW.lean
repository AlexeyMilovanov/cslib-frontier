/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.McEliece
public import CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg

/-!
# Dual-Code Linear Algebra and `FiniteCode` Package for McEliece & Niederreiter

Exact algebraic `[n, k]` binary dual-code package `FiniteCode (k r n : ℕ)` (`G * Hᵀ = 0`,
full row rank `H.rank = r`, derived `G.rank = k`, `k + r = n`, and bounded-distance/syndrome
decoders) together with canonical dual-matrix and syndrome-preimage shift theorems
(`canonicalDual_eq_gl_mul_maskedParity`, `canonicalGen_preimage_shift`) used by the word-level
OW-CPA equivalence in `CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.FiniteCode`: dual `[n, k]` binary code package `(G, H)`
  with `G * Hᵀ = 0`, `H.rank = r`, `k + r = n`, and bounded-distance/syndrome decoders.

## Main results

* `Cslib.Crypto.Protocols.McEliece.FiniteCode.rankG`: derived full row rank `code.G.rank = k`
  from bounded-distance decodability `code.hdec`.
* `Cslib.Crypto.Protocols.McEliece.rank_masked_generator`: rank preservation under
  `mcEliecePubKey`.
* `Cslib.Crypto.Protocols.McEliece.canonicalDual_eq_gl_mul_maskedParity`,
  `Cslib.Crypto.Protocols.McEliece.canonicalGen_preimage_shift`: canonical dual-basis alignment
  and affine ciphertext/preimage shift lemmas. -/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Crypto

/-! ### 1. Dual-code rank, row-space equivalence, and kernel representation -/

section DualCodeLinAlg

private noncomputable def rowMulSubmoduleMap {k r n : ℕ}
    (B : Matrix (Fin k) (Fin n) (ZMod 2)) (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (horth : B * A.transpose = 0) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] Cslib.Code.parityCheckCode A where
  toFun m := ⟨Matrix.vecMul m B, vecMul_mem_parityCheckCode horth m⟩
  map_add' m₁ m₂ := Subtype.ext (Matrix.add_vecMul B m₁ m₂)
  map_smul' a m := Subtype.ext (Matrix.smul_vecMul a m B)

/-- Full row rank over `ZMod 2` implies injectivity of left vector-matrix multiplication
`m ↦ m ᵥ* B`. -/
private theorem vecMul_injective_of_rank_eq {k n : ℕ} {B : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hrank : B.rank = k) :
    Function.Injective (fun m : Fin k → ZMod 2 => Matrix.vecMul m B) := by
  have hcard : Fintype.card (Fin k) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i => B i)) :=
    (Fintype.card_fin k).trans (hrank.symm.trans (Matrix.finrank_span_range_row B).symm)
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k => B i) :=
    linearIndependent_iff_card_eq_finrank_span.mpr hcard
  rw [Fintype.linearIndependent_iff] at hli
  intro m₁ m₂ h
  ext i
  have hdiff : Matrix.vecMul (fun j => m₁ j - m₂ j) B = 0 := by
    change Matrix.vecMul (m₁ - m₂) B = 0
    rw [Matrix.sub_vecMul, sub_eq_zero.mpr h]
  have hsum : ∑ j : Fin k, (m₁ j - m₂ j) • B j = 0 := by
    simpa [← Matrix.vecMul_eq_sum] using hdiff
  exact sub_eq_zero.mp (hli (fun j => m₁ j - m₂ j) hsum i)

private theorem rowMulSubmoduleMap_injective {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrank : B.rank = k) :
    Function.Injective (rowMulSubmoduleMap B A horth) :=
  fun _ _ h => vecMul_injective_of_rank_eq hrank (congrArg Subtype.val h)

private theorem rowMulSubmoduleMap_bijective {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k)
    (hrankA : A.rank = r) (hdim : k + r = n) :
    Function.Bijective (rowMulSubmoduleMap B A horth) := by
  have hinj := rowMulSubmoduleMap_injective horth hrankB
  have hfin_ker := Cslib.Code.finrank_parityCheckCode_add_rank A
  rw [hrankA, Fintype.card_fin] at hfin_ker
  have hfin_eq : Module.finrank (ZMod 2) (Fin k → ZMod 2) =
      Module.finrank (ZMod 2) (Cslib.Code.parityCheckCode A) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩

private noncomputable def rowMulEquivParityCheck {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k)
    (hrankA : A.rank = r) (hdim : k + r = n) :
    (Fin k → ZMod 2) ≃ₗ[ZMod 2] Cslib.Code.parityCheckCode A :=
  LinearEquiv.ofBijective (rowMulSubmoduleMap B A horth)
    (rowMulSubmoduleMap_bijective horth hrankB hrankA hdim)

private theorem exists_vecMul_eq_of_mem_parityCheckCode {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k) (hrankA : A.rank = r) (hdim : k + r = n)
    {w : Fin n → ZMod 2} (_hw : Matrix.mulVec A w = 0) :
    ∃ m : Fin k → ZMod 2, Matrix.vecMul m B = w := by
  let e := rowMulEquivParityCheck horth hrankB hrankA hdim
  have hw_mem : w ∈ Cslib.Code.parityCheckCode A := Cslib.Code.mem_parityCheckCode.mpr _hw
  refine ⟨e.symm ⟨w, hw_mem⟩, ?_⟩
  have happ := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw_mem⟩)
  exact happ

private theorem exists_gl_mul_eq_of_orth_rank {k r n : ℕ}
    {B₀ B₁ : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth₀ : B₀ * A.transpose = 0) (horth₁ : B₁ * A.transpose = 0)
    (hrank₀ : B₀.rank = k) (hrank₁ : B₁.rank = k) (hrankA : A.rank = r) (hdim : k + r = n) :
    ∃ Q : GL (Fin k) (ZMod 2), B₀ = Q.val * B₁ := by
  let e₀ := rowMulEquivParityCheck horth₀ hrank₀ hrankA hdim
  let e₁ := rowMulEquivParityCheck horth₁ hrank₁ hrankA hdim
  let eqv : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) := e₀.trans e₁.symm
  let Qmat : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of fun i j => eqv (Pi.single i 1) j
  have hQ_vec : ∀ m : Fin k → ZMod 2, Matrix.vecMul m Qmat = eqv m := by
    intro m
    have hm : m = ∑ i : Fin k, m i • Pi.single i 1 := by
      simpa using (Pi.basisFun (ZMod 2) (Fin k)).sum_equivFun m |>.symm
    ext j
    conv_rhs => rw [hm, map_sum]
    simp only [Matrix.vecMul, dotProduct, Qmat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_smul]
  have hQ_mul : Qmat * B₁ = B₀ := by
    ext i j
    have hrow := congrArg Subtype.val (e₁.apply_symm_apply (e₀ (Pi.single i 1)))
    have h1 := congrFun hrow j
    have heq : (e₁.symm (e₀ (Pi.single i 1))) = fun c => Qmat i c := rfl
    rw [heq] at h1
    simpa [rowMulEquivParityCheck, rowMulSubmoduleMap, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, e₀, e₁] using h1
  have hbij : Function.Injective Qmat.vecMulLinear := by
    have heqv_eq : Qmat.vecMulLinear = eqv.toLinearMap := by
      apply LinearMap.ext
      intro m
      ext j
      exact congrFun (hQ_vec m) j
    rw [heqv_eq]
    exact eqv.injective
  have hinj_mul : Function.Injective Qmat.transpose.mulVec := by
    intro x y hxy
    apply hbij
    ext j
    have hx := congrFun hxy j
    rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hx
  have hunit_t : IsUnit Qmat.transpose := Matrix.mulVec_injective_iff_isUnit.mp hinj_mul
  have hunit : IsUnit Qmat := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      at hunit_t
  exact ⟨hunit.unit, hQ_mul.symm⟩

end DualCodeLinAlg

/-! ### 2. `FiniteCode` package and dual-basis / preimage-shift lemmas -/

section DualCodePackaging

/-- Exact algebraic code package for McEliece and Niederreiter. -/
structure FiniteCode (k r n : ℕ) where
  /-- Generator matrix `G : F₂^{k × n}`. -/
  G : Matrix (Fin k) (Fin n) (ZMod 2)
  /-- Parity-check matrix `H : F₂^{r × n}`. -/
  H : Matrix (Fin r) (Fin n) (ZMod 2)
  /-- Bounded error radius `t`. -/
  t : ℕ
  /-- Bounded-distance generator decoder up to weight `t`. -/
  decode : (Fin n → ZMod 2) → Option (Fin k → ZMod 2)
  /-- Bounded-weight syndrome decoder up to weight `t`. -/
  synDecode : (Fin r → ZMod 2) → Option (Fin n → ZMod 2)
  /-- Code duality `G * Hᵀ = 0`. -/
  orth : G * H.transpose = 0
  /-- Full row rank `H.rank = r`. -/
  rankH : H.rank = r
  /-- Dimension identity `k + r = n`. -/
  dim_add : k + r = n
  /-- Correctness of `decode` up to weight `t`. -/
  hdec : IsBoundedDecoder G t decode
  /-- Correctness of `synDecode` up to weight `t`. -/
  hsyn : IsSyndromeDecoder H t synDecode

/-- Full row rank `code.G.rank = k` follows from bounded-distance decodability `code.hdec`
(since decoding at weight `0` forces `m ↦ m ᵥ* code.G` to be injective). -/
theorem FiniteCode.rankG {k r n : ℕ} (code : FiniteCode k r n) : code.G.rank = k := by
  have hinj : Function.Injective (fun m : Fin k → ZMod 2 => Matrix.vecMul m code.G) := by
    intro m₁ m₂ h
    have h0 : hammingNorm (0 : Fin n → ZMod 2) ≤ code.t := by simp
    have h1 := code.hdec m₁ 0 h0
    have h2 := code.hdec m₂ 0 h0
    rw [add_zero] at h1 h2
    dsimp only at h
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k => code.G i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv : Matrix.vecMul c code.G = Matrix.vecMul 0 code.G := by
      rw [Matrix.zero_vecMul, Matrix.vecMul_eq_sum]
      exact hc
    exact fun i => congrFun (hinj hv) i
  rw [hli.rank_matrix, Fintype.card_fin]

private theorem rank_mul_gl_perm {d n : ℕ} (A : Matrix (Fin d) (Fin n) (ZMod 2))
    (hrank : A.rank = d) (U : GL (Fin d) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (U.val * A * P.permMatrix (ZMod 2)).rank = d := by
  have hU := (Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit
  have hinv : U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2)) *
      (P.permMatrix (ZMod 2)).transpose = A := by
    calc U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2)) * (P.permMatrix (ZMod 2)).transpose
        = (U.val⁻¹ * U.val) * A * (P.permMatrix (ZMod 2) *
            (P.permMatrix (ZMod 2)).transpose) := by simp only [Matrix.mul_assoc]
      _ = A := by
          rw [Matrix.nonsing_inv_mul _ hU, permMatrix_mul_transpose (ZMod 2) P, Matrix.one_mul,
            Matrix.mul_one]
  refine le_antisymm ((U.val * A * P.permMatrix (ZMod 2)).rank_le_card_height.trans (by simp)) ?_
  calc d = A.rank := hrank.symm
    _ = (U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2)) *
          (P.permMatrix (ZMod 2)).transpose).rank := by rw [hinv]
    _ ≤ (U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2))).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (U.val * A * P.permMatrix (ZMod 2)).rank := Matrix.rank_mul_le_right _ _

theorem rank_masked_generator {k r n : ℕ} (code : FiniteCode k r n)
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (mcEliecePubKey S.val code.G P).rank = k :=
  rank_mul_gl_perm code.G code.rankG S P

private theorem rank_masked_parity {k r n : ℕ} (code : FiniteCode k r n)
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (niederreiterPubKey M.val code.H P).rank = r :=
  rank_mul_gl_perm code.H code.rankH M P

private theorem canonicalDual_eq_gl_mul {a b n : ℕ} (hba : b + a = n)
    (M : Matrix (Fin a) (Fin n) (ZMod 2)) (N : Matrix (Fin b) (Fin n) (ZMod 2))
    (hrankN : N.rank = b) (hrankM : M.rank = a) (horth : M * N.transpose = 0) :
    ∃ Q : GL (Fin a) (ZMod 2),
      Matrix.reindex (finCongr (by omega : n - b = a)) (Equiv.refl (Fin n))
          (matFromBits (n - b) n (dualMatrixBits b n (matToBits N))) =
        Q.val * M := by
  have hdual := dualMatrixBits_spec (r := b) (c := n) (Mbits := matToBits N)
    (by simpa [matFromBits_matToBits] using hrankN)
  rw [matFromBits_matToBits] at hdual
  set D := Matrix.reindex (finCongr (by omega : n - b = a))
    (Equiv.refl (Fin n)) (matFromBits (n - b) n (dualMatrixBits b n (matToBits N)))
  have horth0 : D * N.transpose = 0 := by
    have ht := congrArg Matrix.transpose hdual.1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
    ext i j
    have hij := congrFun (congrFun ht ((finCongr (by omega : n - b = a)).symm i)) j
    simpa [D, Matrix.mul_apply] using hij
  have hrank0 : D.rank = a := by
    rw [Matrix.rank_reindex]
    exact hdual.2.trans (by omega)
  exact exists_gl_mul_eq_of_orth_rank horth0 horth hrank0 hrankM hrankN (by omega)

theorem canonicalDual_eq_gl_mul_maskedParity {k r n : ℕ} (code : FiniteCode k r n)
    (G' : Matrix (Fin k) (Fin n) (ZMod 2)) (P : Equiv.Perm (Fin n))
    (hrankG : G'.rank = k)
    (horthP : G' * (niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H P).transpose =
      0) :
    ∃ Q : GL (Fin r) (ZMod 2),
      Matrix.reindex (finCongr (by have := code.dim_add; omega : n - k = r))
          (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G'))) =
        Q.val * niederreiterPubKey 1 code.H P := by
  have horth1 : niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H P * G'.transpose =
      0 := by
    have ht := congrArg Matrix.transpose horthP
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
  exact canonicalDual_eq_gl_mul code.dim_add _ G' hrankG (rank_masked_parity code 1 P) horth1

private theorem canonicalGen_eq_gl_mul_maskedGen {k r n : ℕ} (code : FiniteCode k r n)
    (H' : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Equiv.Perm (Fin n))
    (hrankH : H'.rank = r)
    (horthP : mcEliecePubKey (1 : Matrix (Fin k) (Fin k) (ZMod 2)) code.G P * H'.transpose = 0) :
    ∃ Q : GL (Fin k) (ZMod 2),
      Matrix.reindex (finCongr (by have := code.dim_add; omega : n - r = k))
          (Equiv.refl (Fin n)) (matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))) =
        Q.val * mcEliecePubKey 1 code.G P :=
  canonicalDual_eq_gl_mul (by have := code.dim_add; omega) _ H' hrankH
    (rank_masked_generator code 1 P) horthP

theorem canonicalGen_preimage_shift {k r n : ℕ} (code : FiniteCode k r n)
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) (e : Fin n → ZMod 2) :
    ∃ Q : GL (Fin k) (ZMod 2), ∃ m₀ : Fin k → ZMod 2,
      (∀ S' : GL (Fin k) (ZMod 2),
        S'.val * Matrix.reindex
          (finCongr (by have := code.dim_add; omega : n - r = k)) (Equiv.refl (Fin n))
          (matFromBits (n - r) n (dualMatrixBits r n
            (matToBits (niederreiterPubKey M.val code.H P)))) =
          mcEliecePubKey (S' * Q).val code.G P) ∧
      (∀ (S' : GL (Fin k) (ZMod 2)) (u : Fin k → ZMod 2),
        mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P) u
          (Cslib.BitString.bitsToZMod n
            (preimageBits r n (matToBits (niederreiterPubKey M.val code.H P))
              (Cslib.BitString.zmodToBits
                (Cslib.Code.syndrome (niederreiterPubKey M.val code.H P) e)))) =
          mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P)
            (u + Matrix.vecMul m₀ (S' * Q).val⁻¹) e) := by
  set H' := niederreiterPubKey M.val code.H P
  have hrankH : H'.rank = r := rank_masked_parity code M P
  have horthP : mcEliecePubKey (1 : Matrix (Fin k) (Fin k) (ZMod 2)) code.G P * H'.transpose =
      0 := by
    simpa [H'] using mcEliecePubKey_mul_niederreiterPubKey_transpose
      (1 : Matrix (Fin k) (Fin k) (ZMod 2)) M.val code.G code.H P code.orth
  obtain ⟨Q, hQ⟩ := canonicalGen_eq_gl_mul_maskedGen code H' P hrankH horthP
  set c₀ := Cslib.BitString.bitsToZMod n (preimageBits r n (matToBits H')
    (Cslib.BitString.zmodToBits (Cslib.Code.syndrome H' e)))
  have hc₀_syn : Matrix.mulVec H' c₀ = Cslib.Code.syndrome H' e := by
    have hpre := preimageBits_spec (r := r) (c := n) (Mbits := matToBits H')
      (sbits := Cslib.BitString.zmodToBits (Cslib.Code.syndrome H' e))
      (by simpa [matFromBits_matToBits] using hrankH)
    simpa [c₀, matFromBits_matToBits, Cslib.BitString.bitsToZMod_zmodToBits] using hpre
  have hdiff : Matrix.mulVec H' (e - c₀) = 0 := by
    rw [Matrix.mulVec_sub, hc₀_syn, Cslib.Code.syndrome_eq, sub_self]
  obtain ⟨m₀, hm₀⟩ := exists_vecMul_eq_of_mem_parityCheckCode horthP
    (rank_masked_generator code 1 P) hrankH code.dim_add hdiff
  refine ⟨Q, m₀, fun S' => ?_, fun S' u => ?_⟩
  · rw [hQ, mcEliecePubKey, mcEliecePubKey, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  · rw [mcElieceEncrypt, mcElieceEncrypt]
    have hsq : IsUnit (S' * Q).val.det :=
      (Matrix.isUnit_iff_isUnit_det (S' * Q).val).mp (S' * Q).isUnit
    have hmul_m0 : Matrix.vecMul (Matrix.vecMul m₀ (S' * Q).val⁻¹)
        (mcEliecePubKey (S' * Q).val code.G P) = Matrix.vecMul m₀
          (mcEliecePubKey 1 code.G P) := by
      rw [mcEliecePubKey, mcEliecePubKey, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsq, Matrix.one_mul]
    rw [Matrix.add_vecMul, hmul_m0, hm₀]
    ext i
    simp only [Pi.add_apply]
    have h2 : ∀ a b : ZMod 2, b = a - b + a := by decide
    simpa [Pi.sub_apply, add_assoc] using h2 (e i) (c₀ i)

end DualCodePackaging

end Cslib.Crypto.Protocols.McEliece
