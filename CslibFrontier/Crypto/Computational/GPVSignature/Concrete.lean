/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVSignature
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Sharp `0`-hash-query EUF-CMA bounds and refutations for GPV signatures

This module proves an exact information-theoretic `0`-hash-query guessing bound and matching
`(0, 0)`-query sharpness witness for the idealized salted GPV signature scheme
`Cslib.Crypto.GPVSignature.gpvSigSchemeIdeal` defined in
`CslibFrontier.Crypto.Computational.GPVSignature` ([GentryPeikertVaikuntanathan2008]):

* **Unconditional `0`-hash-query upper bound (`succProbability_gpvEufCmaGame_zeroHash_le`,
  `succWithin_gpvEufCmaGame_zeroHash`):** every forger issuing zero hash queries (regardless of how
  many signing queries it issues) succeeds in `ROMSignature.eufCmaGame` against `gpvSigSchemeIdeal`
  with probability at most `((2 : ℝ≥0) ^ (w * n))⁻¹`.
* **Matching `(0, 0)`-query sharpness witness (`gpvConstZeroForger`,
  `succProbability_gpvEufCmaGame_constZeroForger`, `not_succWithin_gpvEufCmaGame_zeroHash_of_lt`):**
  the constant `(0, 0)`-query forger `gpvConstZeroForger` attains exact success probability
  `((2 : ℝ≥0) ^ (w * n))⁻¹` for every trapdoor family `T`, refuting every `Game.SuccWithin` bound
  strictly below `((2 : ℝ≥0) ^ (w κ₀ * n κ₀))⁻¹` whenever `Within κ₀ r` admits
  `gpvConstZeroForger`. In particular, when `w κ₀ = 0` or `n κ₀ = 0`, the exact success probability
  is `1`, so every `< 1` bound requires `1 ≤ w κ₀` and `1 ≤ n κ₀`.

Note on scope: `gpvSigSchemeIdeal` operates at the distributional `PMF` / `OracleComp`
query-bounded level (`ROMSignature.Forger.CallBounded`); strict PPT realization and word-level
`ROMSignature.EUFCMA` under `SIS` remain tracked under `#6861` and `#1213`.

## Main definitions

* `Cslib.Crypto.GPVSignature.GPVForgerFamily`, `Cslib.Crypto.GPVSignature.gpvEufCmaGameFamily`,
  `Cslib.Crypto.GPVSignature.WithinGPVCalls`: parameter-indexed EUF-CMA game family and `(q_s, q_h)`
  call-budget admissibility predicate for `gpvSigSchemeIdeal`.
* `Cslib.Crypto.GPVSignature.gpvConstZeroForger`: explicit `(0, 0)`-query constant-zero forger.

## Main results

* `Cslib.Crypto.GPVSignature.succProbability_gpvEufCmaGame_zeroHash_le`,
  `Cslib.Crypto.GPVSignature.succWithin_gpvEufCmaGame_zeroHash`: unconditional
  `((2 : ℝ≥0) ^ (w * n))⁻¹` upper bound for every forger making zero hash queries.
* `Cslib.Crypto.GPVSignature.gpvConstZeroForger_callBounded`,
  `Cslib.Crypto.GPVSignature.succProbability_gpvEufCmaGame_constZeroForger`,
  `Cslib.Crypto.GPVSignature.not_succWithin_gpvEufCmaGame_zeroHash_of_lt`: exact
  `((2 : ℝ≥0) ^ (w * n))⁻¹` sharpness witness and matching `Game.SuccWithin` refutations.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.DualRegev
open scoped ENNReal NNReal

/-! ### Parameter-indexed EUF-CMA game family and call budgets -/

/-- Parameter-indexed family of `ROMSignature.Forger`s against `gpvSigSchemeIdeal`. -/
abbrev GPVForgerFamily (n m w lam : ℕ → ℕ) (M : ℕ → Type) : Type 1 :=
  ∀ κ : ℕ, ROMSignature.Forger (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ (w κ)))) (M κ)
    (GPVSig (m κ) (lam κ)) (M κ × GPVSalt (lam κ)) (Fin (n κ) → ZMod (2 ^ (w κ)))

/-- Parameter-indexed `ROMSignature.eufCmaGame` for `gpvSigSchemeIdeal`. -/
@[expose] noncomputable def gpvEufCmaGameFamily {n m w lam : ℕ → ℕ} (bound : ℕ → ℕ)
    {Trapdoor : ℕ → Type} {M : ℕ → Type} [∀ κ, DecidableEq (M κ)]
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ))
    (forger : GPVForgerFamily n m w lam M) (κ : ℕ) : Game :=
  ROMSignature.eufCmaGame (gpvSigSchemeIdeal (T κ) (M κ) (lam κ) (bound κ)) (forger κ)

/-- Query-budget admissibility predicate `WithinGPVCalls`: at index `κ` and budget `(q_s, q_h)`,
`forger κ` makes at most `q_s` signing queries and `q_h` hash queries on every execution path. -/
@[expose] def WithinGPVCalls (n m w lam : ℕ → ℕ) (M : ℕ → Type)
    (κ : ℕ) (q : ℕ × ℕ) (forger : GPVForgerFamily n m w lam M) : Prop :=
  (forger κ).CallBounded q.1 q.2

/-! ### Sharp `0`-hash-query `2 ^ (-(w * n))` bound and `(0, 0)`-query witness -/

section ZeroHashBounds

private def GPVHashZeroInv {n w lam : ℕ} {M : Type}
    (cache : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))) (signed : List M) : Prop :=
  ∀ p ∈ cache, p.1.1 ∈ signed

private theorem gpv_zeroHash_handler_invariant {n m w lam bound : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor)
    {prog : OracleComp (ROMSignature.ForgerSpec M (M × GPVSalt lam) (GPVSig m lam)
      (Fin n → ZMod (2 ^ w))) (M × GPVSig m lam)}
    (hhash : OracleComp.IsCostBounded ROMSignature.hashCost prog 0)
    (cache : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))) (signed : List M)
    (hinv : GPVHashZeroInv cache signed)
    {res : M × GPVSig m lam} {cache' : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))}
    {signed' : List M}
    (hmem : (res, cache', signed') ∈ ((OracleComp.interpret
      (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr) prog).run
        (cache, signed)).support) :
    GPVHashZeroInv cache' signed' := by
  induction prog generalizing cache signed with
  | pure a =>
    simp only [PFunctor.FreeM.pure_eq_pure, OracleComp.run_interpret_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2.1 ▸ hmem.2.2 ▸ hinv
  | liftBind q cont ih =>
    obtain ⟨hq0, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hhash
    cases q with
    | inr x => simp [ROMSignature.hashCost] at hq0
    | inl msg =>
      change (res, cache', signed') ∈ (((ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr
        (.inl msg) (cache, signed)).bind fun x => (OracleComp.interpret
          (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr) (cont x.1)).run
            x.2)).support at hmem
      supp_cases hmem with ⟨⟨sig1, c1, s1⟩, hstep, htail⟩
      supp_cases hstep [ROMSignature.handler, gpvSigSchemeIdeal] with
        ⟨coins, _, signed1, hs1, rfl, rfl, rfl⟩
      simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hs1
      supp_cases hs1 with ⟨⟨u, c2⟩, horacle, rfl⟩
      refine ih _ (hcont _) c2 (msg :: signed) (fun p hp => ?_) htail
      cases hloc : cache.lookup (msg, coins.1) <;>
        supp_cases horacle [ROMSignature.oracle, memoize, hloc]
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv p htl)
      · exact List.mem_cons_of_mem _ (hinv p hp)

private theorem gpv_zeroHash_verify_le {n m w lam bound : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (msg : M) (r : GPVSalt lam) (eStar : Fin m → ℤ)
    (cache : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))) (signed : List M)
    (hinv : GPVHashZeroInv cache signed) :
    (((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
      ((gpvSigSchemeIdeal T M lam bound).verify A msg (r, eStar))).run
        cache).bind fun verified => PMF.pure (verified.1 && !signed.contains msg)) true ≤
      ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  by_cases hmem : msg ∈ signed
  · simp [hmem, List.contains_eq_mem]
  · have hnone : cache.lookup (msg, r) = none := List.lookup_eq_none_iff.mpr fun p hp =>
      bne_iff_ne.mpr fun heq =>
        hmem ((by simpa using congrArg Prod.fst heq : msg = p.1.1) ▸ hinv p hp)
    simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    change (((ROMSignature.oracle (Fin n → ZMod (2 ^ w)) (msg, r)).run cache).bind fun x =>
      PMF.pure (decide (gpvSyndromeOf A eStar = x.1 ∧ ∀ i, (eStar i).natAbs ≤ bound) &&
        !signed.contains msg)) true ≤ ((2 : ℝ≥0∞) ^ (w * n))⁻¹
    rw [ROMSignature.run_oracle_of_lookup_eq_none hnone]
    simp only [PMF.bind_bind, PMF.pure_bind,
      show ((2 : ℝ≥0∞) ^ (w * n))⁻¹ = (Fintype.card (Fin n → ZMod (2 ^ w)) : ℝ≥0∞)⁻¹ by
        simp [← pow_mul]]
    exact PMF.uniformOfFintype_bind_pure_apply_true_le (E := fun u : Fin n → ZMod (2 ^ w) =>
      decide (gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound) &&
        !signed.contains msg) fun _ hu₁ _ hu₂ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu₁ hu₂
      exact hu₁.1.1.symm.trans hu₂.1.1

/-- **Information-theoretic `0`-hash-query upper bound**: every forger issuing zero hash queries
succeeds in `ROMSignature.eufCmaGame` against `gpvSigSchemeIdeal` with probability at most
`((2 : ℝ≥0) ^ (w * n))⁻¹`, regardless of how many signing queries it makes. -/
theorem succProbability_gpvEufCmaGame_zeroHash_le {n m w lam bound : ℕ}
    {Trapdoor M : Type} [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hhash : ∀ pk coins,
      OracleComp.IsCostBounded ROMSignature.hashCost (forger.forge pk coins) 0) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger) ≤
      ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ (w * n) ≠ 0), ENNReal.coe_pow, ENNReal.coe_ofNat]
  unfold ROMSignature.eufCmaGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_le_on_support _ fun keys _ => ?_
  refine PMF.bind_apply_le_on_support _ fun coins _ => ?_
  refine PMF.bind_apply_le_on_support _ fun ⟨⟨msg, r, eStar⟩, cache, signed⟩ hmem => ?_
  have hinv := gpv_zeroHash_handler_invariant T keys.2 (hhash keys.1 coins) [] []
    (fun _ h => absurd h List.not_mem_nil) hmem
  exact gpv_zeroHash_verify_le T keys.1 msg r eStar cache signed hinv

/-- Unconditional `Game.SuccWithin` form of `succProbability_gpvEufCmaGame_zeroHash_le` under
`WithinGPVCalls` at zero hash queries (`q_h = 0`, arbitrary signing budget `q_s`). -/
theorem succWithin_gpvEufCmaGame_zeroHash {n m w lam : ℕ → ℕ} (bound : ℕ → ℕ)
    {Trapdoor : ℕ → Type} {M : ℕ → Type} [∀ κ, DecidableEq (M κ)]
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ)) :
    Game.SuccWithin (gpvEufCmaGameFamily bound T)
      (fun κ (q_s : ℕ) forger => WithinGPVCalls n m w lam M κ (q_s, 0) forger)
      (fun κ _ => ((2 : ℝ≥0) ^ (w κ * n κ))⁻¹) :=
  fun κ _ forger hcall =>
    succProbability_gpvEufCmaGame_zeroHash_le (T κ) (forger κ) fun pk coins => (hcall pk coins).2

/-- Constant `0`-query forger returning `(msg, (fun _ => false, 0))` for any fixed target message
`msg : M`. Attains the exact `2 ^ (-(w * n))` guessing bound of
`succProbability_gpvEufCmaGame_zeroHash_le`. -/
@[expose] noncomputable def gpvConstZeroForger (n m w lam : ℕ) {M : Type} (msg : M) :
    ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure (msg, (fun _ => false, 0))

/-- `gpvConstZeroForger` makes zero signing queries and zero hash queries. -/
theorem gpvConstZeroForger_callBounded (n m w lam : ℕ) {M : Type} (msg : M) :
    (gpvConstZeroForger n m w lam msg).CallBounded 0 0 :=
  fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- **Exact sharpness of the `0`-hash-query bound**: `gpvConstZeroForger` succeeds against
`gpvSigSchemeIdeal` with probability exactly `((2 : ℝ≥0) ^ (w * n))⁻¹` for every `T`. -/
theorem succProbability_gpvEufCmaGame_constZeroForger {n m w lam bound : ℕ}
    {Trapdoor M : Type} [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor) (msg : M) :
    Game.succProbability
        (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
          (gpvConstZeroForger n m w lam msg)) =
      ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  have hgame :
      (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
        (gpvConstZeroForger n m w lam msg)) true = ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
    have hone : ∀ A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)),
        (((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
          ((gpvSigSchemeIdeal T M lam bound).verify A msg (fun _ => false, 0))).run []).bind
            fun verified => PMF.pure (verified.1 && !([].contains msg))) true =
          ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := fun A => by
      have hsyn0 : gpvSyndromeOf A 0 = 0 := by
        have hcast : castVector w (0 : Fin m → ℤ) = 0 := funext fun _ => by simp [castVector]
        simp [gpvSyndromeOf, hcast]
      have hzero : ∀ i, ((0 : Fin m → ℤ) i).natAbs ≤ bound := fun _ => by simp
      simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, List.contains_nil, Bool.not_false, Bool.and_true]
      change (((ROMSignature.oracle (Fin n → ZMod (2 ^ w)) (msg, fun _ => false)).run []).bind
        fun a => PMF.pure (decide (gpvSyndromeOf A 0 = a.1 ∧
          ∀ i, ((0 : Fin m → ℤ) i).natAbs ≤ bound))) true = ((2 : ℝ≥0∞) ^ (w * n))⁻¹
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl)]
      simp only [PMF.bind_bind, PMF.pure_bind, hsyn0, hzero, implies_true, and_true,
        PMF.uniformOfFintype_bind_decide_eq_apply_true]
      simp [← pow_mul]
    have hconst : ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
        (gpvConstZeroForger n m w lam msg) =
        (ProbComp.eval T.trapGen).bind fun keys =>
          ((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
            ((gpvSigSchemeIdeal T M lam bound).verify keys.1 msg (fun _ => false, 0))).run
              []).bind fun verified => PMF.pure (verified.1 && !([].contains msg)) := by
      simp only [ROMSignature.eufCmaGame, gpvSigSchemeIdeal, gpvConstZeroForger,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        OracleComp.run_interpret_pure]
    rw [hconst, PMF.bind_apply]
    simp only [hone, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, hgame,
    ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ (w * n) ≠ 0), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Whenever `Within κ₀ r` admits the constant `(0, 0)`-query family `fun κ => gpvConstZeroForger`,
no `Game.SuccWithin` bound `ε κ₀ r < ((2 : ℝ≥0) ^ (w κ₀ * n κ₀))⁻¹` can hold. In particular, when
`w κ₀ = 0` or `n κ₀ = 0`, the right-hand side is `1`, refuting every `< 1` bound. -/
theorem not_succWithin_gpvEufCmaGame_zeroHash_of_lt {Resource : Type*}
    {n m w lam : ℕ → ℕ} (bound : ℕ → ℕ) {Trapdoor : ℕ → Type} {M : ℕ → Type}
    [∀ κ, DecidableEq (M κ)] (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ))
    (msg : ∀ κ, M κ)
    {Within : ℕ → Resource → GPVForgerFamily n m w lam M → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r : Resource)
    (hadmit : Within κ₀ r fun κ => gpvConstZeroForger (n κ) (m κ) (w κ) (lam κ) (msg κ))
    (hε : ε κ₀ r < ((2 : ℝ≥0) ^ (w κ₀ * n κ₀))⁻¹) :
    ¬ Game.SuccWithin (gpvEufCmaGameFamily bound T) Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r
    (fun κ => gpvConstZeroForger (n κ) (m κ) (w κ) (lam κ) (msg κ)) hadmit ?_
  simpa [gpvEufCmaGameFamily, succProbability_gpvEufCmaGame_constZeroForger] using hε

end ZeroHashBounds

end Cslib.Crypto.GPVSignature
