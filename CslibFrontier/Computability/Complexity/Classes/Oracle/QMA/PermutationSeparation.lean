/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Forward-Only In-Place Permutation Oracle Separation (`ForwardQCMA^D ⊂ ForwardQMA^D`)

Diagonalizes across the countable family of all polynomial-time uniform unitary-oracle verifier
families (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) to construct a preimage-structured
distributional in-place permutation oracle `D : DistPermOracle` whose unary subset-preimage
language `permPreimageLanguage D` lies in `ForwardQMAWithDistPermOracle D encBits` (by
`Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle`) but outside
`ForwardQCMAWithDistPermOracle D encBits`, adapting [Fefferman and Kimmel][FeffermanKimmel2018].
`DistPermOracle` samples one permutation per arity per verifier run and reuses it on every query,
whereas [FeffermanKimmel2018] §3.3 applies the randomized oracle as a channel at each call; the
separation in Fefferman and Kimmel's per-query channel model is not proved here (#12498).

## Proof outline

We apply `Cslib.Complexity.exists_forall_of_blocks` over the countable subtype of forward-only
verifier families `{ V : UniformUnitaryOracleVerifierFamily // V.IsForwardOnly }`. Given a
protected arity bound `m`, the stage for `V` selects an even arity `n = 2 * t + 2 > max m 5` large
enough that `4 * m_n ≤ 2 ^ (n - n / 2)` and `648 * T_n < √(2 ^ (n / 2 - 1))`, where
`m_n = (V.description n).witnessLength` and
`T_n = (V.description n).instructions.queryCountAt n` (guaranteed by
`UniformUnitaryOracleVerifierFamily.exists_poly_bound` and
`Cslib.PolynomiallyBounded.eventually_lt_two_pow`):

* If `n ≤ maxQueryArity`, applying `Cslib.Quantum.exists_yesSpec_or_noSpec_defeats_forward_qcma`
  over the finite base-oracle ensemble `D.SampleOther B n` yields a nonempty YES or NO
  permutation finset `S` at arity `n` that defeats `V` on `1^n` via
  `UniformUnitaryOracleVerifierFamily.expectedAcceptProb_plant_eq_avg`.
* If `maxQueryArity < n`, planting at arity `n` leaves `V.expectedAcceptProb` invariant
  (`expectedAcceptProb_plant_of_gt`), so leaving `{bitFlip0 n}` (NO) when some classical witness
  accepts with probability `> 1 / 3` or planting `{Equiv.refl _}` (YES) otherwise defeats `V`.

Each block carries the nonempty YES/NO preimage invariant (defaulting to `{bitFlip0 k}`), so the
assembled distributional oracle `D` satisfies `IsPreimageDistOracle D` and defeats every
forward-only `QCMA^D` verifier simultaneously.

## Scientific scope and honest model boundary

This establishes the unconditional **forward-only distributional in-place permutation oracle**
separation `∃ D : DistPermOracle, ForwardQCMAWithDistPermOracle D encBits ⊂
ForwardQMAWithDistPermOracle D encBits` [Fefferman and Kimmel][FeffermanKimmel2018]
(proved via our self-contained bucketed half-zero / prefix-target quadratic-potential lower bound
in `SubsetVerification.lean`).
Every sampled realization of `D` is a pure `0`–`1` permutation gate `Gate.ofPerm σ`
(`IsPermutationOracle`), strictly eliminating the complex reflection phases of Aaronson–Kuperberg
(`Separation.lean`). Two open strengthenings remain explicitly outside this proof:

1. **Derandomization**: strengthening `DistPermOracle` to a single deterministic in-place
   permutation oracle `U` with `IsPermutationOracle U` (left open in [Fefferman and
   Kimmel][FeffermanKimmel2018]).
2. **Bidirectional / classical bit oracles**: allowing inverse queries `P_σ⁻¹` makes `(P_σ, P_σ⁻¹)`
   equivalent to a classical XOR oracle, and separating `QCMA^{U_A} ⊂ QMA^{U_A}` relative to a
   standard classical language oracle `languageUnitaryOracle A` remains open (note that every
   `languageUnitaryOracle A` satisfies `IsPermutationOracle`, so any classical-oracle separation
   would immediately yield a deterministic bidirectional permutation-oracle separation).

## Main results

* `Cslib.Complexity.exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle`: existence of
  a preimage-structured distributional in-place permutation oracle `D` with
  `permPreimageLanguage D ∉ ForwardQCMAWithDistPermOracle D encBits`.
* `Cslib.Complexity.exists_distPermOracle_forwardQCMA_ssubset_forwardQMA`:
  `∃ D : DistPermOracle, ForwardQCMAWithDistPermOracle D encBits ⊂
  ForwardQMAWithDistPermOracle D encBits` [Fefferman and Kimmel][FeffermanKimmel2018].

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
-/

public section

namespace Cslib.Complexity

open Finset Filter Quantum Turing.MultiTapeTM

/-! ### Stage length existence from polynomial resource bounds -/

private theorem exists_permStageLen (V : UniformUnitaryOracleVerifierFamily) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 6 ≤ n ∧
      4 * (V.description n).witnessLength ≤ 2 ^ (n - n / 2) ∧
      648 * ((V.description n).instructions.queryCountAt n : ℝ) <
        Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  obtain ⟨c, d, hpoly⟩ := V.exists_poly_bound
  let g : ℕ → ℕ := fun t => (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2
  have hg : Cslib.PolynomiallyBounded g := by
    dsimp only [g]
    fun_prop
  have hev := hg.eventually_lt_two_pow
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let t := max (B + 3) K
  let n := 2 * t + 2
  have hlt_nat : g t < 2 ^ t := hK t (le_max_right _ _)
  have hbound := hpoly n
  have hT : (V.description n).instructions.queryCountAt n ≤ c * (2 * t + 3) ^ d := by
    have h1 := (UnitaryOracleCircuit.queryCountAt_le_length n _).trans (by omega :
      (V.description n).instructions.length ≤ c * (n + 1) ^ d)
    simpa only [n] using h1
  have hm : (V.description n).witnessLength ≤ c * (2 * t + 3) ^ d := by
    have h1 : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
    simpa only [n] using h1
  have hdiv : n / 2 = t + 1 := by omega
  have hsub1 : n / 2 - 1 = t := by omega
  have hsub2 : n - n / 2 = t + 1 := by omega
  refine ⟨n, by omega, by omega, ?_, ?_⟩
  · rw [hsub2]
    have h1 : 4 * (V.description n).witnessLength ≤ g t := by
      dsimp only [g]
      have hpos : 1 ≤ c * (2 * t + 3) ^ d + 1 := by omega
      have hle1 : (V.description n).witnessLength ≤ (c * (2 * t + 3) ^ d + 1) ^ 2 := by
        calc (V.description n).witnessLength
            ≤ c * (2 * t + 3) ^ d + 1 := by omega
          _ = (c * (2 * t + 3) ^ d + 1) * 1 := (mul_one _).symm
          _ ≤ (c * (2 * t + 3) ^ d + 1) * (c * (2 * t + 3) ^ d + 1) :=
              Nat.mul_le_mul_left _ hpos
          _ = (c * (2 * t + 3) ^ d + 1) ^ 2 := (sq _).symm
      calc 4 * (V.description n).witnessLength
          ≤ 4 * (c * (2 * t + 3) ^ d + 1) ^ 2 := Nat.mul_le_mul_left 4 hle1
        _ ≤ (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
    have hpow_le : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [hsub1]
    have hsq_nat : (648 * (V.description n).instructions.queryCountAt n) ^ 2 < 2 ^ t := by
      refine lt_of_le_of_lt ?_ hlt_nat
      dsimp only [g]
      calc (648 * (V.description n).instructions.queryCountAt n) ^ 2
          = 648 ^ 2 * (V.description n).instructions.queryCountAt n ^ 2 := mul_pow _ _ 2
        _ ≤ 648 ^ 2 * (c * (2 * t + 3) ^ d + 1) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ (4 + 648 ^ 2) * (c * (2 * t + 3) ^ d + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
    have hsq_real : (648 * ((V.description n).instructions.queryCountAt n : ℝ)) ^ 2 <
        (2 : ℝ) ^ t := by
      exact_mod_cast hsq_nat
    have hsqrt_sq : (Real.sqrt ((2 : ℝ) ^ t)) ^ 2 = (2 : ℝ) ^ t := Real.sq_sqrt (by positivity)
    have hnn1 : 0 ≤ 648 * ((V.description n).instructions.queryCountAt n : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt ((2 : ℝ) ^ t) := Real.sqrt_nonneg _
    nlinarith

/-! ### Stage-by-stage diagonalization over distributional permutation oracles -/

private theorem exists_defeating_finset (V : UniformUnitaryOracleVerifierFamily)
    (hfwd : V.IsForwardOnly) (D : DistPermOracle) {n : ℕ} (hn6 : 6 ≤ n)
    (hm_le : 4 * (V.description n).witnessLength ≤ 2 ^ (n - n / 2))
    (hT_lt : 648 * ((V.description n).instructions.queryCountAt n : ℝ) <
      Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))) :
    ∃ (S : Finset (Equiv.Perm (Fin n → Bool))) (hS : S.Nonempty),
      ((IsYesDistPermAt (D.plant n S hS) n ∧
          ∀ y : Fin (V.description (List.replicate n true).length).witnessLength → Bool,
            V.expectedAcceptProb (D.plant n S hS) (List.replicate n true) (ket y) < 2 / 3) ∨
        (IsNoDistPermAt (D.plant n S hS) n ∧
          ∃ y : Fin (V.description (List.replicate n true).length).witnessLength → Bool,
            1 / 3 < V.expectedAcceptProb (D.plant n S hS) (List.replicate n true) (ket y))) := by
  classical
  set x := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  by_cases hBn : n ≤ (V.description x.length).instructions.maxQueryArity
  · set B := (V.description x.length).instructions.maxQueryArity
    have hwf := V.wellFormed x.length
    have hfwd_at : UnitaryOracleCircuit.IsForwardOnlyAt n (V.description x.length).instructions :=
      fun q hq _ => hfwd x.length q hq
    have hm' : 4 * (V.description x.length).witnessLength ≤ 2 ^ (n - n / 2) := by
      rw [hxlen]
      exact hm_le
    have hT' : 648 * ((V.description x.length).instructions.queryCountAt n : ℝ) <
        Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
      rw [hxlen]
      exact hT_lt
    obtain ⟨S, hS, hcase⟩ := exists_yesSpec_or_noSpec_defeats_forward_qcma hn6
      (D.realizeOther B n) (V.description x.length).instructions hwf.instructions
      hfwd_at (fun y => V.initialState x (ket y))
      (fun y => by rw [LinearIsometry.norm_map, norm_ket]) hm' hT'
    refine ⟨S, hS, ?_⟩
    have hprob (y : Fin (V.description x.length).witnessLength → Bool) :
        V.expectedAcceptProb (D.plant n S hS) x (ket y) =
          (Fintype.card (D.SampleOther B n) : ℝ)⁻¹ *
            ∑ so : D.SampleOther B n, (S.card : ℝ)⁻¹ *
              ∑ σ ∈ S, measureProb
                ((UnitaryOracleCircuit.toCircuit (V.description x.length).width
                  (plantPerm (D.realizeOther B n so) n σ)
                  (V.description x.length).instructions).eval (V.initialState x (ket y)))
                (accepting (V.description x.length).width) := by
      simpa only [UniformUnitaryOracleVerifierFamily.acceptProb,
        UniformUnitaryOracleVerifierFamily.run] using
        V.expectedAcceptProb_plant_eq_avg D x hBn S hS (ket y)
    rcases hcase with ⟨hYes, hfailY⟩ | ⟨hNo, y, hfailN⟩
    · left
      refine ⟨?_, fun y => by
        rw [hprob y]
        exact hfailY y⟩
      unfold IsYesDistPermAt
      rw [D.plant_perms_self n S hS]
      exact hYes
    · right
      refine ⟨?_, y, by
        rw [hprob y]
        exact hfailN⟩
      unfold IsNoDistPermAt
      rw [D.plant_perms_self n S hS]
      exact hNo
  · push Not at hBn
    by_cases hsound : ∃ y : Fin (V.description x.length).witnessLength → Bool,
        1 / 3 < V.expectedAcceptProb D x (ket y)
    · refine ⟨{bitFlip0 n}, Finset.singleton_nonempty _, Or.inr ⟨?_, ?_⟩⟩
      · unfold IsNoDistPermAt
        rw [D.plant_perms_self]
        intro σ hσ
        rw [Finset.mem_singleton.mp hσ]
        exact isNoPreimagePerm_bitFlip0 (by omega)
      · obtain ⟨y, hy⟩ := hsound
        refine ⟨y, ?_⟩
        rwa [V.expectedAcceptProb_plant_of_gt D x hBn]
    · push Not at hsound
      refine ⟨{Equiv.refl _}, Finset.singleton_nonempty _, Or.inl ⟨?_, fun y => ?_⟩⟩
      · unfold IsYesDistPermAt
        rw [D.plant_perms_self]
        exact ⟨targetPrefix n, isSharedYesPreimage_singleton_refl (by omega)⟩
      · rw [V.expectedAcceptProb_plant_of_gt D x hBn]
        linarith [hsound y]

/-! ### Main separation theorems -/

/-- **Existence of a preimage-structured distributional in-place permutation oracle defeating every
forward-only `QCMA` verifier**: there exists `D : DistPermOracle` with `IsPreimageDistOracle D`
such that `permPreimageLanguage D ∉ ForwardQCMAWithDistPermOracle D encBits`
[Fefferman and Kimmel][FeffermanKimmel2018]. -/
theorem exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle :
    ∃ D : DistPermOracle,
      IsPreimageDistOracle D ∧
        permPreimageLanguage D ∉ ForwardQCMAWithDistPermOracle D encBits := by
  classical
  let PermBlock (k : ℕ) : Type :=
    { S : Finset (Equiv.Perm (Fin k → Bool)) // S.Nonempty ∧ (6 ≤ k →
        (∃ T : Finset (Fin k → Bool), IsSharedYesPreimage T S) ∨
        (∀ σ ∈ S, IsNoPreimagePerm σ)) }
  let permOracleOf (b : ∀ k, PermBlock k) : DistPermOracle :=
    ⟨fun k => (b k).val, fun k => (b k).property.1⟩
  let empty (k : ℕ) : PermBlock k :=
    ⟨{bitFlip0 k}, Finset.singleton_nonempty _, fun hk => Or.inr fun σ hσ =>
      Finset.mem_singleton.mp hσ ▸ isNoPreimagePerm_bitFlip0 (by omega)⟩
  obtain ⟨b, hb⟩ := exists_forall_of_blocks
    (ι := { V : UniformUnitaryOracleVerifierFamily // V.IsForwardOnly })
    (Block := PermBlock) empty
    (fun V c => ∃ x : List Bool,
      ¬((x ∈ permPreimageLanguage (permOracleOf c) →
            ∃ y : Fin (V.val.description x.length).witnessLength → Bool,
              2 / 3 ≤ V.val.expectedAcceptProb (permOracleOf c) x (ket y)) ∧
        (x ∉ permPreimageLanguage (permOracleOf c) →
            ∀ y : Fin (V.val.description x.length).witnessLength → Bool,
              V.val.expectedAcceptProb (permOracleOf c) x (ket y) ≤ 1 / 3)))
    fun ⟨V, hfwd⟩ b m hbm => by
      obtain ⟨n, hmn, hn6, hm_le, hT_lt⟩ := exists_permStageLen V m
      set D₀ := permOracleOf b
      set x := List.replicate n true
      obtain ⟨S, hS, hdef⟩ := exists_defeating_finset V hfwd D₀ hn6 hm_le hT_lt
      let blk : PermBlock n := ⟨S, hS, fun _ => hdef.imp
        (fun ⟨hY, _⟩ => by simpa only [IsYesDistPermAt, D₀.plant_perms_self] using hY)
        (fun ⟨hN, _⟩ => by simpa only [IsNoDistPermAt, D₀.plant_perms_self] using hN)⟩
      set m' := max n (V.description n).instructions.maxQueryArity
      refine ⟨m', Function.update b n blk,
        fun r hr => (Function.update_of_ne (by omega) _ _).trans (hbm r (by omega)),
        fun r hr => Function.update_of_ne (by omega) _ _,
        fun c hc => ⟨x, fun ⟨hyes, hno⟩ => ?_⟩⟩
      have hperms (r : ℕ) (hr : r ≤ m') :
          (permOracleOf c).perms r = (D₀.plant n S hS).perms r := by
        have hcr := congrArg Subtype.val (hc r hr)
        by_cases hrn : r = n
        · subst hrn
          simpa [permOracleOf, blk, Function.update_self] using hcr
        · simpa [permOracleOf, D₀, Function.update_of_ne hrn,
            DistPermOracle.plant_perms_ne _ _ _ hrn] using hcr
      have hprob_eq (y : Fin (V.description x.length).witnessLength → Bool) :
          V.expectedAcceptProb (permOracleOf c) x (ket y) =
            V.expectedAcceptProb (D₀.plant n S hS) x (ket y) :=
        V.expectedAcceptProb_congr x (ket y) fun r hr =>
          hperms r ((by rwa [List.length_replicate] at hr : r ≤ _).trans (le_max_right _ _))
      have hDn := hperms n (le_max_left _ _)
      rcases hdef with ⟨hY, hfailY⟩ | ⟨hN, y, hfailN⟩
      · obtain ⟨y, hy⟩ := hyes ⟨n, hn6, rfl, by rwa [IsYesDistPermAt, hDn]⟩
        exact not_lt_of_ge (hprob_eq y ▸ hy) (hfailY y)
      · have hx_not : x ∉ permPreimageLanguage (permOracleOf c) := by
          rintro ⟨k, _, hxk, hkY⟩
          have hkn : k = n := by simpa [x] using (congrArg List.length hxk).symm
          exact not_isYesDistPermAt_and_isNoDistPermAt (hkn ▸ hkY) (by rwa [IsNoDistPermAt, hDn])
        exact not_lt_of_ge (hprob_eq y ▸ hno hx_not y) hfailN
  refine ⟨permOracleOf b, fun r hr => (b r).property.2 hr, fun ⟨V, hfwd, hV⟩ => ?_⟩
  obtain ⟨x, hx⟩ := hb ⟨V, hfwd⟩
  exact hx (hV x)

/-- **Forward-only distributional in-place permutation oracle separation of `QMA` and `QCMA`**:
there exists a distributional in-place permutation oracle `D : DistPermOracle` (every sampled
realization of which is a pure `0`–`1` permutation gate `Gate.ofPerm σ`) such that
`ForwardQCMAWithDistPermOracle D encBits ⊂ ForwardQMAWithDistPermOracle D encBits`
[Fefferman and Kimmel][FeffermanKimmel2018]. -/
theorem exists_distPermOracle_forwardQCMA_ssubset_forwardQMA :
    ∃ D : DistPermOracle,
      ForwardQCMAWithDistPermOracle D encBits ⊂ ForwardQMAWithDistPermOracle D encBits := by
  obtain ⟨D, hD_pre, hnot⟩ := exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle
  refine ⟨D, ForwardQCMAWithDistPermOracle_subset_ForwardQMAWithDistPermOracle D encBits, ?_⟩
  intro hsub
  exact hnot (hsub (permPreimageLanguage_mem_ForwardQMAWithDistPermOracle hD_pre))

end Cslib.Complexity
