/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.OperatorBound
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Measuring the first address that satisfies a predicate

The outcome is the least hit in a finite linear order, or `none` when there is no hit.
We bound the cost of interchanging a coherent measurement and an operator that commutes
with the hit tests away from one address. The proof follows the block decomposition
of Don et al. [DonFehrMajenzSchaffner2022, Section 3].
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The first-hit measurement -/

section Measurement

variable {β X P : Type*} [Fintype β] [DecidableEq β] [Fintype X] [LinearOrder X]
  [Fintype P] [DecidableEq P] (hit : X → β → Prop) [∀ x b, Decidable (hit x b)]

/-- The projector `Π x` onto the basis states that hit the address `x`. -/
@[expose]
def hitProj (x : X) : Matrix β β ℂ :=
  diagonal fun b => if hit x b then 1 else 0

/-- The projector `Σ none` onto the basis states that hit no address. -/
@[expose]
def noHitProj : Matrix β β ℂ :=
  diagonal fun b => if ∀ ξ, ¬ hit ξ b then 1 else 0

/-- The projector for a specified first hit, including the outcome with no hit. -/
@[expose]
def outcomeProj : Option X → Matrix β β ℂ
  | none => noHitProj hit
  | some ξ => diagonal fun b => if hit ξ b ∧ ∀ ξ' < ξ, ¬ hit ξ' b then 1 else 0

/-- The **purified first-hit measurement** `M = ∑ ξ, Σ ξ ⊗ U ξ`, for unitaries `U ξ` on a
purifying register `P`. -/
@[expose]
def purifiedMeas (U : Option X → Matrix P P ℂ) : Matrix (β × P) (β × P) ℂ :=
  ∑ ξ, outcomeProj hit ξ ⊗ₖ U ξ

/-- The first address that the basis state `b` hits, or `none` if it hits none. -/
@[expose]
def firstHit (b : β) : Option X :=
  if h : ∃ ξ, hit ξ b then
    some ((univ.filter (hit · b)).min' (by
      obtain ⟨ξ, hξ⟩ := h
      exact ⟨ξ, mem_filter.mpr ⟨mem_univ _, hξ⟩⟩))
  else none

variable {hit}

omit [Fintype β] [DecidableEq β] in
private theorem hit_min' {b : β} (hne : (univ.filter (hit · b)).Nonempty) :
    hit ((univ.filter (hit · b)).min' hne) b :=
  (mem_filter.mp (min'_mem _ hne)).2

omit [Fintype β] [DecidableEq β] in
theorem firstHit_eq_some_iff {b : β} {ξ : X} :
    firstHit hit b = some ξ ↔ hit ξ b ∧ ∀ ξ' < ξ, ¬ hit ξ' b := by
  unfold firstHit
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hit_min' _, fun ξ' hlt hξ' => ?_⟩
      exact absurd (min'_le _ ξ' (mem_filter.mpr ⟨mem_univ _, hξ'⟩)) (not_le.mpr hlt)
    · rintro ⟨hξ, hmin⟩
      refine le_antisymm (min'_le _ ξ (mem_filter.mpr ⟨mem_univ _, hξ⟩)) ?_
      by_contra hlt
      exact hmin _ (not_le.mp hlt) (hit_min' _)
  · simp only [false_iff, not_and]
    exact fun hξ _ => h ⟨ξ, hξ⟩

omit [Fintype β] [DecidableEq β] in
theorem firstHit_eq_none_iff {b : β} : firstHit hit b = none ↔ ∀ ξ, ¬ hit ξ b := by
  unfold firstHit
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simpa using h

omit [Fintype β] [DecidableEq β] in
/-- If `b'` hits the same addresses under `hit'` as `b` under `hit`, their first hits agree. -/
theorem firstHit_eq_of_iff {β' : Type*} {hit' : X → β' → Prop} [∀ x b, Decidable (hit' x b)]
    {b : β} {b' : β'} (h : ∀ ξ, hit' ξ b' ↔ hit ξ b) : firstHit hit' b' = firstHit hit b := by
  cases hb : firstHit hit b with
  | none =>
    rw [firstHit_eq_none_iff] at hb ⊢
    exact fun ξ hξ => hb ξ ((h ξ).mp hξ)
  | some ξ =>
    rw [firstHit_eq_some_iff] at hb ⊢
    exact ⟨(h ξ).mpr hb.1, fun ξ' hlt hξ' => hb.2 ξ' hlt ((h ξ').mp hξ')⟩

omit [Fintype β] [DecidableEq β] in
/-- The first hit depends only on which addresses are hit. -/
theorem firstHit_congr {b b' : β} (h : ∀ ξ, hit ξ b ↔ hit ξ b') :
    firstHit hit b = firstHit hit b' :=
  firstHit_eq_of_iff h

omit [Fintype β] in
variable (hit) in
/-- The projector of the outcome `ξ` is the indicator of `firstHit hit b = ξ`. -/
theorem outcomeProj_eq (ξ : Option X) :
    outcomeProj hit ξ = diagonal fun b => if firstHit hit b = ξ then 1 else 0 := by
  cases ξ with
  | none =>
    simp only [outcomeProj, noHitProj]
    congr 1
    funext b
    exact if_congr firstHit_eq_none_iff.symm rfl rfl
  | some ξ =>
    simp only [outcomeProj]
    congr 1
    funext b
    exact if_congr firstHit_eq_some_iff.symm rfl rfl

omit [Fintype β] [Fintype P] [DecidableEq P] in
variable (hit) in
/-- The purified measurement is the controlled operator `∑ b, |b⟩⟨b| ⊗ U (firstHit b)`. -/
theorem purifiedMeas_eq_controlled (U : Option X → Matrix P P ℂ) :
    purifiedMeas hit U = controlled fun b => U (firstHit hit b) := by
  ext ⟨b, p⟩ ⟨b', p'⟩
  simp only [purifiedMeas, Matrix.sum_apply, kronecker_apply, outcomeProj_eq, diagonal_apply,
    controlled_apply]
  split_ifs with hbb
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  · simp

private theorem kronecker_one_mul_controlled (A : Matrix β β ℂ) (W : β → Matrix P P ℂ) :
    (A ⊗ₖ (1 : Matrix P P ℂ)) * controlled W = Matrix.of fun i j => A i.1 j.1 * W j.1 i.2 j.2 := by
  ext ⟨b, p⟩ ⟨b', p'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    controlled_apply, Matrix.of_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]

private theorem controlled_mul_kronecker_one (A : Matrix β β ℂ) (W : β → Matrix P P ℂ) :
    controlled W * (A ⊗ₖ (1 : Matrix P P ℂ)) = Matrix.of fun i j => W i.1 i.2 j.2 * A i.1 j.1 := by
  ext ⟨b, p⟩ ⟨b', p'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    controlled_apply, Matrix.of_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]

/-- The first address other than `x` that `b` hits. -/
private def firstHitOff (x : X) (b : β) : Option X :=
  firstHit (fun η b => η ≠ x ∧ hit η b) b

omit [Fintype β] [DecidableEq β] in
private theorem firstHitOff_ne (x : X) (b : β) : firstHitOff (hit := hit) x b ≠ some x := by
  intro h
  rw [firstHitOff, firstHit_eq_some_iff] at h
  exact h.1.1 rfl

omit [Fintype β] [DecidableEq β] in
private theorem forall_not_hit_iff (x : X) (b : β) :
    (∀ ξ, ¬ hit ξ b) ↔ ¬ hit x b ∧ firstHitOff (hit := hit) x b = none := by
  rw [firstHitOff, firstHit_eq_none_iff]
  constructor
  · intro h
    exact ⟨h x, fun η hη => h η hη.2⟩
  · rintro ⟨hx, h⟩ η hη
    by_cases hηx : η = x
    · rw [hηx] at hη
      exact hx hη
    · exact h η ⟨hηx, hη⟩

omit [Fintype β] [DecidableEq β] in
private theorem noHitBefore_iff (x : X) (b : β) :
    (∀ ξ < x, ¬ hit ξ b) ↔ ∀ ξ, firstHitOff (hit := hit) x b = some ξ → x < ξ := by
  constructor
  · intro h ξ hξ
    rw [firstHitOff, firstHit_eq_some_iff] at hξ
    obtain ⟨⟨hne, hhit⟩, -⟩ := hξ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hhit (h ξ hlt)
    · exact hgt
  · intro h ξ hξx hhit
    cases hG : firstHitOff (hit := hit) x b with
    | none =>
      rw [firstHitOff, firstHit_eq_none_iff] at hG
      exact hG ξ ⟨hξx.ne, hhit⟩
    | some ξ0 =>
      have hx0 := h ξ0 hG
      rw [firstHitOff, firstHit_eq_some_iff] at hG
      exact hG.2 ξ (hξx.trans hx0) ⟨hξx.ne, hhit⟩

omit [Fintype β] [DecidableEq β] in
private theorem firstHit_eq_ite (x : X) (b : β) :
    firstHit hit b = if hit x b ∧ ∀ ξ, firstHitOff (hit := hit) x b = some ξ → x < ξ then some x
      else firstHitOff (hit := hit) x b := by
  split_ifs with hc
  · rw [firstHit_eq_some_iff]
    exact ⟨hc.1, (noHitBefore_iff x b).mpr hc.2⟩
  · cases hG : firstHitOff (hit := hit) x b with
    | none =>
      rw [firstHit_eq_none_iff]
      exact (forall_not_hit_iff x b).mpr ⟨fun hx => hc ⟨hx, by simp [hG]⟩, hG⟩
    | some ξ0 =>
      have hG' := hG
      rw [firstHitOff, firstHit_eq_some_iff] at hG'
      obtain ⟨⟨-, hhit⟩, hmin⟩ := hG'
      rw [firstHit_eq_some_iff]
      refine ⟨hhit, fun η hη hhη => ?_⟩
      by_cases hηx : η = x
      · rw [hηx] at hη hhη
        exact hc ⟨hhη, fun ξ hξ => by
          rw [hG, Option.some.injEq] at hξ
          exact hξ ▸ hη⟩
      · exact hmin η hη ⟨hηx, hhη⟩

omit [Fintype X] [LinearOrder X] in
/-- An operator that commutes with `Π ξ` has nonzero entries only between basis states that agree
on whether they hit `ξ`. -/
private theorem hit_iff_of_commute {O : Matrix β β ℂ} {ξ : X}
    (h : O * hitProj hit ξ = hitProj hit ξ * O) {b b' : β} (hO : O b b' ≠ 0) :
    hit ξ b ↔ hit ξ b' := by
  have hbb := congrFun (congrFun h b) b'
  simp only [hitProj, mul_diagonal, diagonal_mul] at hbb
  by_cases h1 : hit ξ b <;> by_cases h2 : hit ξ b' <;> simp only [h1, h2, ite_true, ite_false,
    mul_one, mul_zero, one_mul, zero_mul] at hbb ⊢
  · exact absurd hbb.symm hO
  · exact absurd hbb hO

/-- The purifying unitary of the outcome `ξ` if `ξ` comes after `x`, and `0` otherwise. -/
private def laterUnitary (U : Option X → Matrix P P ℂ) (x : X) : Option X → Matrix P P ℂ
  | none => 0
  | some ξ => if x < ξ then U (some ξ) else 0

omit [Fintype X] in
private theorem normBound_laterUnitary {U : Option X → Matrix P P ℂ}
    (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) (x : X) (G : Option X) :
    NormBound (laterUnitary U x G) 1 := by
  cases G with
  | none => exact normBound_zero zero_le_one
  | some ξ =>
    simp only [laterUnitary]
    split_ifs
    · exact normBound_of_mem_unitaryGroup (hU _)
    · exact normBound_zero zero_le_one

/-- Let `O` commute with the hit projector `Π ξ` of every
address `ξ ≠ x`. If `‖[O, Π x] φ‖ ≤ a ‖φ‖` and `‖[O, Σ none] φ‖ ≤ b ‖φ‖`, then the purified
first-hit measurement satisfies `‖[O ⊗ 1, M] φ‖ ≤ (3 a + b) ‖φ‖`. -/
theorem normBound_commutator_purifiedMeas (O : Matrix β β ℂ) (x : X)
    (hcomm : ∀ ξ, ξ ≠ x → O * hitProj hit ξ = hitProj hit ξ * O)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) {a b : ℝ}
    (ha : NormBound (O * hitProj hit x - hitProj hit x * O) a)
    (hb : NormBound (O * noHitProj hit - noHitProj hit * O) b) :
    NormBound ((O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ))) (3 * a + b) := by
  set Cx := O * hitProj hit x - hitProj hit x * O with hCx
  set C0 := O * noHitProj hit - noHitProj hit * O with hC0
  -- `dd` checks that no address before `x` is hit, `πc` that `x` is not hit.
  set dd : Matrix β β ℂ := diagonal fun b => if ∀ ξ < x, ¬ hit ξ b then 1 else 0 with hdd
  set πc : Matrix β β ℂ := diagonal fun b => if hit x b then 0 else 1 with hπc
  set W : β → Matrix P P ℂ := fun b => laterUnitary U x (firstHitOff (hit := hit) x b) with hW
  have hdecomp : (O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ)) =
      C0 ⊗ₖ U none + (dd * Cx * dd) ⊗ₖ U (some x) -
        ((πc * Cx) ⊗ₖ (1 : Matrix P P ℂ)) * controlled W -
        controlled W * ((hitProj hit x * Cx) ⊗ₖ (1 : Matrix P P ℂ)) := by
    rw [purifiedMeas_eq_controlled, kronecker_one_mul_controlled, controlled_mul_kronecker_one,
      kronecker_one_mul_controlled, controlled_mul_kronecker_one]
    ext ⟨c, p⟩ ⟨c', p'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, kronecker_apply, hCx, hC0,
      hdd, hπc, hW, hitProj, noHitProj, mul_diagonal, diagonal_mul]
    by_cases hO : O c c' = 0
    · simp [hO]
    -- `c` and `c'` agree on every address but `x`.
    have hagree : ∀ η, η ≠ x → (hit η c ↔ hit η c') := fun η hη =>
      hit_iff_of_commute (hcomm η hη) hO
    have hG : firstHitOff (hit := hit) x c' = firstHitOff (hit := hit) x c := by
      unfold firstHitOff
      exact (firstHit_congr (hit := fun (η : X) (b : β) => η ≠ x ∧ hit η b)
        fun η => and_congr_right fun hη => hagree η hη).symm
    have hGx := firstHitOff_ne (hit := hit) x c
    rw [if_congr (forall_not_hit_iff x c) rfl rfl, if_congr (forall_not_hit_iff x c') rfl rfl,
      if_congr (noHitBefore_iff x c) rfl rfl, if_congr (noHitBefore_iff x c') rfl rfl,
      firstHit_eq_ite x c, firstHit_eq_ite x c', hG]
    generalize firstHitOff (hit := hit) x c = G at hGx ⊢
    rcases G with _ | ξ
    · by_cases hx : hit x c <;> by_cases hx' : hit x c' <;> simp [hx, hx', laterUnitary] <;> ring1
    · rcases lt_trichotomy ξ x with hlt | heq | hgt
      · by_cases hx : hit x c <;> by_cases hx' : hit x c' <;>
          simp [hx, hx', laterUnitary, not_lt_of_gt hlt] <;> ring1
      · exact absurd (congrArg some heq) hGx
      · by_cases hx : hit x c <;> by_cases hx' : hit x c' <;>
          simp [hx, hx', laterUnitary, hgt] <;> ring1
  rw [hdecomp]
  have hdd1 : NormBound dd 1 := normBound_diagonal_ite _
  have hπc1 : NormBound πc 1 := normBound_diagonal fun c => by split_ifs <;> simp
  have hπ1 : NormBound (hitProj hit x) 1 := normBound_diagonal_ite _
  have hW1 : NormBound (controlled W) 1 :=
    normBound_controlled fun c => normBound_laterUnitary hU x _
  have h1 : NormBound (C0 ⊗ₖ U none) b := by
    simpa using hb.kronecker (normBound_of_mem_unitaryGroup (hU none))
  have h2 : NormBound ((dd * Cx * dd) ⊗ₖ U (some x)) a := by
    simpa using ((hdd1.mul ha).mul hdd1).kronecker (normBound_of_mem_unitaryGroup (hU (some x)))
  have h3 : NormBound (((πc * Cx) ⊗ₖ (1 : Matrix P P ℂ)) * controlled W) a := by
    simpa using (hπc1.mul ha).kronecker_one.mul hW1
  have h4 : NormBound (controlled W * ((hitProj hit x * Cx) ⊗ₖ (1 : Matrix P P ℂ))) a := by
    simpa using hW1.mul (hπ1.mul ha).kronecker_one
  exact (((h1.add h2).sub h3).sub h4).mono (le_of_eq (by ring))

/-! ### The sum-of-squares form -/

/-- The product vector `v ⊗ u`. -/
private def tensorVec (v : EuclideanSpace ℂ β) (u : EuclideanSpace ℂ P) :
    EuclideanSpace ℂ (β × P) :=
  WithLp.toLp 2 fun i => v.ofLp i.1 * u.ofLp i.2

omit [DecidableEq β] [DecidableEq P] in
private theorem inner_tensorVec (v v' : EuclideanSpace ℂ β) (u u' : EuclideanSpace ℂ P) :
    ⟪tensorVec v u, tensorVec v' u'⟫_ℂ = ⟪v, v'⟫_ℂ * ⟪u, u'⟫_ℂ := by
  simp only [tensorVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq β] [DecidableEq P] in
private theorem norm_tensorVec (v : EuclideanSpace ℂ β) (u : EuclideanSpace ℂ P) :
    ‖tensorVec v u‖ = ‖v‖ * ‖u‖ := by
  have h : ‖tensorVec v u‖ ^ 2 = (‖v‖ * ‖u‖) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_tensorVec, mul_pow,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

private theorem kronecker_toEuclideanLin_tensorVec (A : Matrix β β ℂ) (B : Matrix P P ℂ)
    (v : EuclideanSpace ℂ β) (u : EuclideanSpace ℂ P) :
    (A ⊗ₖ B).toEuclideanLin (tensorVec v u) =
      tensorVec (A.toEuclideanLin v) (B.toEuclideanLin u) := by
  ext ⟨c, p⟩
  simp only [tensorVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
    Fintype.sum_prod_type, kronecker_apply, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable (hit) in
/-- The commutator with the purified measurement, block by block. -/
theorem commutator_purifiedMeas_eq_sum (O : Matrix β β ℂ) (U : Option X → Matrix P P ℂ) :
    (O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
        purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ)) =
      ∑ ξ, (O * outcomeProj hit ξ - outcomeProj hit ξ * O) ⊗ₖ U ξ := by
  simp only [purifiedMeas, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  ext ⟨c, p⟩ ⟨c', p'⟩
  simp only [Matrix.sub_apply, kronecker_apply, sub_mul]

/-- **From a purified bound to a sum of squares.** If the purifying unitaries send a fixed basis
vector `|p₀⟩` to orthonormal vectors and `‖[O ⊗ 1, M] ψ‖ ≤ c ‖ψ‖`, then the commutators with the
outcome projectors satisfy `∑ ξ, ‖[O, Σ ξ] φ‖² ≤ c² ‖φ‖²`. -/
theorem sum_norm_sq_commutator_outcomeProj_le_of_normBound (O : Matrix β β ℂ)
    (U : Option X → Matrix P P ℂ) (p₀ : P)
    (hU₀ : Orthonormal ℂ fun ξ => (U ξ).toEuclideanLin (EuclideanSpace.single p₀ 1)) {c : ℝ}
    (h : NormBound ((O ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (O ⊗ₖ (1 : Matrix P P ℂ))) c) (φ : EuclideanSpace ℂ β) :
    ∑ ξ, ‖(O * outcomeProj hit ξ - outcomeProj hit ξ * O).toEuclideanLin φ‖ ^ 2 ≤
      c ^ 2 * ‖φ‖ ^ 2 := by
  set e : EuclideanSpace ℂ P := EuclideanSpace.single p₀ 1
  have hψ : ‖tensorVec φ e‖ = ‖φ‖ := by
    rw [norm_tensorVec]
    simp [e]
  have h2 := h.norm_sq_le (tensorVec φ e)
  rw [commutator_purifiedMeas_eq_sum, map_sum, LinearMap.sum_apply, hψ] at h2
  simp only [kronecker_toEuclideanLin_tensorVec] at h2
  rw [norm_sum_sq_of_pairwise_inner_eq_zero] at h2
  · refine le_of_eq_of_le (sum_congr rfl fun ξ _ => ?_) h2
    rw [norm_tensorVec, hU₀.1 ξ, mul_one]
  · intro ξ η hξη
    rw [inner_tensorVec, hU₀.2 hξη, mul_zero]

/-- The transposition `none ↔ ξ` of `Option X`, as a permutation matrix. -/
def swapNone (ξ : Option X) : Matrix (Option X) (Option X) ℂ :=
  (Equiv.swap none ξ).permMatrix ℂ

theorem swapNone_mem_unitaryGroup (ξ : Option X) : swapNone ξ ∈ unitaryGroup (Option X) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, swapNone, conjTranspose_permMatrix,
    ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem swapNone_toEuclideanLin_single (ξ : Option X) :
    (swapNone ξ).toEuclideanLin (EuclideanSpace.single none 1) = EuclideanSpace.single ξ 1 := by
  ext o
  simp only [swapNone, Matrix.toLpLin_apply, WithLp.ofLp_toLp, permMatrix_mulVec,
    Function.comp_apply, PiLp.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

end Measurement

/-! ### A controlled operator against a measurement that ignores its control -/

section Controlled

variable {X P : Type*} [Fintype X] [LinearOrder X] [Fintype P] [DecidableEq P]

omit [Fintype ι] [Fintype κ] [Fintype P] [DecidableEq P] in
/-- The purified measurement of a hit predicate that ignores a control register `κ` is
`∑ k, |k⟩⟨k| ⊗ M`, up to the associator. -/
theorem purifiedMeas_eq_controlled_submatrix {hit : X → ι → Prop} [∀ x b, Decidable (hit x b)]
    {hit' : X → κ × ι → Prop} [∀ x b, Decidable (hit' x b)]
    (hlift : ∀ x k i, hit' x (k, i) ↔ hit x i) (U : Option X → Matrix P P ℂ) :
    purifiedMeas hit' U =
      (controlled fun _ : κ => purifiedMeas hit U).submatrix (Equiv.prodAssoc κ ι P)
        (Equiv.prodAssoc κ ι P) := by
  rw [purifiedMeas_eq_controlled, purifiedMeas_eq_controlled]
  ext ⟨⟨k, i⟩, p⟩ ⟨⟨k', j⟩, q⟩
  have hf : firstHit hit' (k, i) = firstHit hit i := firstHit_eq_of_iff fun ξ => hlift ξ k i
  simp only [controlled_apply, submatrix_apply, Equiv.prodAssoc_apply]
  by_cases hk : k = k'
  · subst hk
    by_cases hi : i = j
    · subst hi
      simp [hf]
    · simp [hi]
  · simp [hk]

/-- If each block `A k` of a controlled operator satisfies
`‖[A k ⊗ 1, M] φ‖ ≤ c ‖φ‖` for a purified first-hit measurement `M`, then so does the controlled
operator, against the measurement of the same hit predicate on `κ × ι`, which ignores the control.
-/
theorem normBound_commutator_controlled_purifiedMeas {hit : X → ι → Prop}
    [∀ x b, Decidable (hit x b)] {hit' : X → κ × ι → Prop} [∀ x b, Decidable (hit' x b)]
    (hlift : ∀ x k i, hit' x (k, i) ↔ hit x i) (A : κ → Matrix ι ι ℂ)
    (U : Option X → Matrix P P ℂ) {c : ℝ}
    (h : ∀ k, NormBound ((A k ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit U -
      purifiedMeas hit U * (A k ⊗ₖ (1 : Matrix P P ℂ))) c) :
    NormBound ((controlled A ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas hit' U -
      purifiedMeas hit' U * (controlled A ⊗ₖ (1 : Matrix P P ℂ))) c := by
  have hsub (M N : Matrix (κ × (ι × P)) (κ × (ι × P)) ℂ) :
      M.submatrix (Equiv.prodAssoc κ ι P) (Equiv.prodAssoc κ ι P) -
        N.submatrix (Equiv.prodAssoc κ ι P) (Equiv.prodAssoc κ ι P) =
      (M - N).submatrix (Equiv.prodAssoc κ ι P) (Equiv.prodAssoc κ ι P) :=
    rfl
  rw [controlled_kronecker_one, purifiedMeas_eq_controlled_submatrix hlift, submatrix_mul_equiv,
    submatrix_mul_equiv, controlled_mul_controlled, controlled_mul_controlled, hsub,
    controlled_sub_controlled]
  exact (normBound_controlled h).submatrix _

end Controlled

/-! ### No hit off one address -/

section NoHitOff

variable {β X : Type*} [Fintype β] [DecidableEq β] [Fintype X] [LinearOrder X]
  (hit : X → β → Prop) [∀ x b, Decidable (hit x b)]

/-- The projector onto the basis states that hit no address other than `x`. -/
@[expose]
def noHitOffProj (x : X) : Matrix β β ℂ :=
  diagonal fun b => if ∀ ξ, ξ ≠ x → ¬ hit ξ b then 1 else 0

/-- *No hit* is *`x` not hit* and *no hit off `x`*: `Σ none = (1 - Π x) N`. -/
theorem noHitProj_eq_mul (x : X) : noHitProj hit = (1 - hitProj hit x) * noHitOffProj hit x := by
  rw [noHitProj, hitProj, noHitOffProj, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
  congr 1
  funext b
  by_cases hx : hit x b
  · rw [ite_eq_right fun h => h x hx]
    simp [hx]
  · rw [ite_eq_right hx, sub_zero, one_mul]
    refine if_congr ⟨fun h ξ _ => h ξ, fun h ξ hξ => ?_⟩ rfl rfl
    by_cases hξx : ξ = x
    · exact hx (hξx ▸ hξ)
    · exact h ξ hξx hξ

/-- If `O` commutes with the projector onto *no hit off `x`*, then
`[O, Σ none] = -[O, Π x] N`. -/
theorem commutator_noHitProj_eq (O : Matrix β β ℂ) (x : X)
    (h : O * noHitOffProj hit x = noHitOffProj hit x * O) :
    O * noHitProj hit - noHitProj hit * O =
      -((O * hitProj hit x - hitProj hit x * O) * noHitOffProj hit x) := by
  rw [noHitProj_eq_mul hit x, mul_assoc (1 - hitProj hit x), ← h]
  simp only [sub_mul, mul_sub, one_mul, mul_assoc]
  abel

/-- If `O` commutes with the projector onto *no hit off `x`*, then `‖[O, Σ none]‖ ≤ ‖[O, Π x]‖`. -/
theorem normBound_commutator_noHitProj (O : Matrix β β ℂ) (x : X)
    (h : O * noHitOffProj hit x = noHitOffProj hit x * O) {a : ℝ}
    (ha : NormBound (O * hitProj hit x - hitProj hit x * O) a) :
    NormBound (O * noHitProj hit - noHitProj hit * O) a := by
  have hN : NormBound (noHitOffProj hit x) 1 := normBound_diagonal_ite _
  rw [commutator_noHitProj_eq hit O x h]
  exact (ha.mul hN).neg.mono (mul_one a).le

end NoHitOff

end Cslib.Quantum.CompressedOracle
