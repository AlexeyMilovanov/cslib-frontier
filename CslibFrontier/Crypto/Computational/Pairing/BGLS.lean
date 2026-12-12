/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.Signature.Aggregate
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.SuppCases

/-!
# BGLS aggregate signatures: algebraic core and typed ROM KOSK step

This module formalizes the algebraic core of the Boneh–Gentry–Lynn–Shacham (BGLS) aggregate
signature scheme (after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2) over an
arbitrary (asymmetric, Type-3) bilinear map `e : G₀ →ₗ[F] G₁ →ₗ[F] GT`, together with:

1. the fixed-group typed random-oracle unrestricted aggregate game (`unrestrictedGame`) and a
   zero-query rogue-key forgery succeeding with probability `1` (the typed-ROM counterpart of the
   word-level deterministic-hash refutation `WordAggregateSignatureScheme.not_asig_naiveBLS`), and
2. a **fixed-group typed random-oracle model (ROM) intermediate step** for knowledge-of-secret-key
   (KOSK) aggregate unforgeability allowing arbitrary repeated occurrences of the challenge key on
   already-signed messages alongside a unique fresh `(pk*, m*)`, with zero-loss reduction to
   single-signer typed BLS (`PairingGroupFamily.blsTypedROMScheme`) and a `2.72 * (Qs + 1)` co-CDH
   bound over arbitrary asymmetric pairings (no homomorphism `ψ : G₁ → G₀`).

This module is a fixed-group typed ROM step: `koskToSingleForger` is certified at the word level
by `wordKoskToSingleForger` (`isOraclePPT_wordKoskToSingleForger`) and yields the asymptotic
generalized KOSK EUF-CMA theorem `CoCDH.wordKoskEufCma_bgls` in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`. Distinct-message security without KOSK
lives in `CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct` and
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`.

## Main definitions

* `Cslib.Crypto.BGLS.verify`: algebraic BGLS aggregate verification
  `pks.length = hs.length ∧ e σ g₁ = ∑ᵢ e hᵢ pkᵢ`.
* `Cslib.Crypto.BGLS.Forgery`, `Cslib.Crypto.BGLS.Forger`,
  `Cslib.Crypto.BGLS.Forger.CallBounded`, `Cslib.Crypto.BGLS.hashAll`,
  `Cslib.Crypto.BGLS.unrestrictedGame`, `Cslib.Crypto.BGLS.rogueKeyForger`: fixed-group typed ROM
  unrestricted aggregate game (Attack Game 15.2 for plain BGLS) and zero-query rogue-key forger.
* `Cslib.Crypto.BGLS.KoskForgery`, `Cslib.Crypto.BGLS.KoskForger`,
  `Cslib.Crypto.BGLS.KoskForger.CallBounded`, `Cslib.Crypto.BGLS.koskCertified`,
  `Cslib.Crypto.BGLS.koskAdmissible`, `Cslib.Crypto.BGLS.koskGame`,
  `Cslib.Crypto.BGLS.koskCorrection`, `Cslib.Crypto.BGLS.logSignHandler`,
  `Cslib.Crypto.BGLS.koskToSingleForger`: generalized KOSK aggregate game (unique fresh
  `(pk*, m*)`, arbitrary repeated `pk*` on already-signed messages) and its exposed zero-loss
  typed ROM reduction to single-signer BLS.

## Main results

* `Cslib.Crypto.BGLS.verify_sum_of_verify`, `Cslib.Crypto.BGLS.verify_sum_honest`: correctness of
  signature aggregation (`sigs.sum`).
* `Cslib.Crypto.BGLS.verify_append`, `Cslib.Crypto.BGLS.verify_perm`: incremental aggregation and
  permutation invariance.
* `Cslib.Crypto.BGLS.rogueKey_attack`, `Cslib.Crypto.BGLS.callBounded_rogueKeyForger`,
  `Cslib.Crypto.BGLS.succProbability_unrestrictedGame_rogueKeyForger_eq_one`: algebraic and
  probability-one typed-ROM rogue-key attack on repeated messages.
* `Cslib.Crypto.BGLS.asigFresh_of_koskAdmissible`, `Cslib.Crypto.BGLS.koskAdmissible_of_count_one`:
  `koskAdmissible` implies `AggregateSignature.asigFresh` and strictly includes single-occurrence
  `pks.count pk = 1 ∧ asigFresh`.
* `Cslib.Crypto.BGLS.callBounded_koskToSingleForger`,
  `Cslib.Crypto.BGLS.succProbability_koskGame_le_single`,
  `Cslib.Crypto.BGLS.succProbability_koskGame_le_coCdh`: intermediate fixed-group typed ROM
  zero-loss KOSK reduction to single-signer typed BLS and Coron co-CDH bound.

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1–15.5.2 (pp. 627–633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols
open scoped ENNReal NNReal

/-! ### Algebraic layer -/

section Algebraic

variable {F G₀ G₁ GT : Type*} [CommSemiring F] [AddCommMonoid G₀] [AddCommMonoid G₁]
  [AddCommMonoid GT] [Module F G₀] [Module F G₁] [Module F GT]

/-- BGLS aggregate verification: key and hash lists have equal length and
`e(σ, g₁) = ∑ᵢ e(hᵢ, pkᵢ)`. -/
@[expose] def verify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (pks : List G₁) (hs : List G₀)
    (σ : G₀) : Prop :=
  pks.length = hs.length ∧ e σ g₁ = (List.zipWith (fun h pk => e h pk) hs pks).sum

instance [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (pks : List G₁) (hs : List G₀)
    (σ : G₀) : Decidable (verify e g₁ pks hs σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem zipWith_eq_map_zip (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (hs : List G₀) (pks : List G₁) :
    List.zipWith (fun h pk => e h pk) hs pks = (pks.zip hs).map fun p => e p.2 p.1 := by
  induction hs generalizing pks with
  | nil => simp
  | cons h hs ih => cases pks <;> simp [ih]

/-- **Correctness of aggregation** (after [BonehGentryLynnShacham2003]): if each signature
satisfies `e(σᵢ, g₁) = e(hᵢ, pkᵢ)`, then their sum `sigs.sum` verifies for `(pks, hs)`. -/
theorem verify_sum_of_verify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) {pks : List G₁}
    {hs sigs : List G₀} (hpk : pks.length = hs.length) (hsig : sigs.length = hs.length)
    (hver : ∀ (i : ℕ) (hi : i < hs.length),
      e (sigs[i]'(hsig ▸ hi)) g₁ = e hs[i] (pks[i]'(hpk ▸ hi))) :
    verify e g₁ pks hs sigs.sum := by
  refine ⟨hpk, ?_⟩
  change (e.flip g₁) sigs.sum = _
  rw [map_list_sum]
  congr 1
  refine List.ext_getElem (by simp [hpk, hsig]) fun i h₁ _ => ?_
  simp only [List.getElem_map, List.getElem_zipWith, LinearMap.flip_apply]
  exact hver i (by simpa [hsig] using h₁)

/-- **Honest BGLS aggregation verifies**: for `pkᵢ = skᵢ • g₁` and `σᵢ = skᵢ • hᵢ`, the sum of
honest signatures verifies. -/
theorem verify_sum_honest (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) {sks : List F}
    {hs : List G₀} (hlen : sks.length = hs.length) :
    verify e g₁ (sks.map (· • g₁)) hs (List.zipWith (· • ·) sks hs).sum := by
  refine verify_sum_of_verify e g₁ (by simp [hlen]) (by simp [hlen]) fun i hi => ?_
  simp

/-- **Incremental aggregation**: two valid aggregates add to a valid aggregate of the concatenated
key and hash lists. -/
theorem verify_append {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₁ : G₁} {pks₁ pks₂ : List G₁}
    {hs₁ hs₂ : List G₀} {σ₁ σ₂ : G₀} (h₁ : verify e g₁ pks₁ hs₁ σ₁)
    (h₂ : verify e g₁ pks₂ hs₂ σ₂) :
    verify e g₁ (pks₁ ++ pks₂) (hs₁ ++ hs₂) (σ₁ + σ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  rw [List.zipWith_append (by rw [h₁.1]), List.sum_append, map_add, LinearMap.add_apply,
    h₁.2, h₂.2]

/-- **Order invariance of verification**: permuting `(pk, h)` pairs preserves verification. -/
theorem verify_perm (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) {pks₁ pks₂ : List G₁}
    {hs₁ hs₂ : List G₀} (σ : G₀) (hl₁ : pks₁.length = hs₁.length)
    (hl₂ : pks₂.length = hs₂.length) (hperm : (pks₁.zip hs₁).Perm (pks₂.zip hs₂)) :
    verify e g₁ pks₁ hs₁ σ ↔ verify e g₁ pks₂ hs₂ σ := by
  have hsum : (List.zipWith (fun h pk => e h pk) hs₁ pks₁).sum =
      (List.zipWith (fun h pk => e h pk) hs₂ pks₂).sum := by
    rw [zipWith_eq_map_zip, zipWith_eq_map_zip]
    exact (hperm.map _).sum_eq
  simp only [verify, hl₁, hl₂, hsum, true_and]

end Algebraic

/-- **Rogue-key attack** on plain BGLS aggregation with repeated messages: for any honest key
`pk₁`, hash point `h`, and scalar `β`, the rogue key `pk₂ = β • g₁ - pk₁` and signature `β • h`
verify on `([pk₁, pk₂], [h, h])` without knowing the secret key of `pk₁` (`β = 0` yields
`pk₂ = -pk₁`, `σ = 0`). -/
theorem rogueKey_attack {F G₀ G₁ GT : Type*} [CommSemiring F] [AddCommMonoid G₀] [AddCommGroup G₁]
    [AddCommGroup GT] [Module F G₀] [Module F G₁] [Module F GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT)
    (g₁ pk₁ : G₁) (h : G₀) (β : F) :
    verify e g₁ [pk₁, β • g₁ - pk₁] [h, h] (β • h) := by
  refine ⟨rfl, ?_⟩
  simp [map_sub]

/-! ### Shared typed-ROM oracle helpers -/

private abbrev FSpec (P : PairingGroupFamily) (d : P.G₀.Desc) :=
  ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)

/-- Hash every message in `ms` through the random oracle `H : List Bool → G₀`. -/
@[expose] def hashAll (P : PairingGroupFamily) (d : P.G₀.Desc) (ms : List (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (List (P.G₀.Carrier d)) :=
  ms.mapM fun m => OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) m

private theorem beq_list_bool : (instBEqOfDecidableEq : BEq (List Bool)) = List.instBEq :=
  lawful_beq_subsingleton _ _

private theorem oracle_lookup_and_preserve (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {x : List Bool} {cache : List (List Bool × P.G₀.Carrier d)}
    {r : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d)}
    (hr : r ∈ ((ROMSignature.oracle (P.G₀.Carrier d) x).run cache).support) :
    r.2.lookup x = some r.1 ∧
      ∀ q c, cache.lookup q = some c → r.2.lookup q = some c := by
  have h := @RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _
    (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d)) x cache r.2 r.1 hr
  rw [beq_list_bool] at h
  exact ⟨h.1, h.2.1⟩

private theorem run_handler_hashAll (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d)) (ms : List (List Bool))
    (cache : List (List Bool × P.G₀.Carrier d)) (signed : List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (ms.mapM fun m => OracleComp.query (spec := FSpec P d) (.inr m))).run (cache, signed) =
      ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (hashAll P d ms)).run cache).map
        fun r => (r.1, (r.2, signed)) := by
  induction ms generalizing cache with
  | nil => simp [hashAll, interp_norm]
  | cons m ms ih =>
    simp only [hashAll, List.mapM_cons, interp_norm, StateT.run_bind]
    simp only [ROMSignature.handler, StateT.run, pmf_norm]
    exact congrArg _ (funext fun a => by
      simpa [StateT.run, hashAll, PMF.map, pmf_norm] using
        congrArg (PMF.map fun r => (a.1 :: r.1, r.2)) (ih a.2))

private theorem mem_support_hashAll (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {ms : List (List Bool)}
    {cache : List (List Bool × P.G₀.Carrier d)}
    {r : List (P.G₀.Carrier d) × List (List Bool × P.G₀.Carrier d)}
    (hr : r ∈ ((interpret (ROMSignature.oracle (P.G₀.Carrier d)) (hashAll P d ms)).run
      cache).support) :
    r.1.length = ms.length ∧
      (∀ q c, cache.lookup q = some c → r.2.lookup q = some c) ∧
      ∀ p ∈ ms.zip r.1, r.2.lookup p.1 = some p.2 := by
  induction ms generalizing cache r with
  | nil =>
    supp_cases hr [hashAll, List.mapM_nil, interp_norm, pmf_norm]
    simp
  | cons m ms ih =>
    supp_cases hr [hashAll, List.mapM_cons, interp_norm, pmf_norm] with ⟨a, ha, r', hr', rfl⟩
    obtain ⟨hlen, hpres, hlook⟩ := ih hr'
    obtain ⟨ha₁, ha₂⟩ := oracle_lookup_and_preserve P d ha
    exact ⟨by simp [hlen], fun q c hq => hpres q c (ha₂ q c hq),
      fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hpres _ _ ha₁) (hlook p)⟩

/-! ### Unrestricted typed-ROM game and rogue-key attack -/

section Unrestricted

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Candidate aggregate forgery `(pks, ms, sig)`. -/
structure Forgery where
  /-- Public-key list. -/
  pks : List (P.G₁.Carrier d)
  /-- Message list. -/
  ms : List (List Bool)
  /-- Candidate aggregate signature. -/
  sig : P.G₀.Carrier d

/-- A fixed-group typed ROM aggregate forger with explicit coins, querying `Sign` (`.inl`) and
`H` (`.inr`) and outputting a `Forgery`. -/
structure Forger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution over the forger's coins. -/
  coins : PMF Coins
  /-- Forging oracle computation. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (Forgery P d)

variable {P d} in
/-- `A` makes at most `signs` signing calls and `hashes` hash calls on every path. -/
@[expose] def Forger.CallBounded (A : Forger P d) (signs hashes : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded ROMSignature.signingCost (A.forge pk coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge pk coins) hashes

/-- Unrestricted fixed-group typed ROM BGLS aggregate EUF-CMA game (Attack Game 15.2 for plain
BGLS, without distinct-message or key-registration restrictions; [BonehShoup2023], Section
15.5.2): accepts iff `AggregateSignature.asigFresh` holds and `verify` passes on the shared lazy
random oracle. -/
noncomputable def unrestrictedGame [Fintype (P.G₀.Carrier d)] (A : Forger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let ⟨forged, cache, signed⟩ ←
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
  let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
  return (AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig))

/-- Specification equation for `unrestrictedGame`. -/
theorem unrestrictedGame_eq [Fintype (P.G₀.Carrier d)] (A : Forger P d) :
    unrestrictedGame P d A = do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let c ← A.coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
      let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
      return (AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig)) := by
  rfl

/-- Explicit zero-query rogue-key forger outputting `pks = [pk, -pk]`, `ms = [[], []]`, and
`sig = 0`. -/
@[expose] noncomputable def rogueKeyForger : Forger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := pure ⟨[pk, -pk], [[], []], 0⟩

/-- `rogueKeyForger` makes zero signing and zero hash queries. -/
theorem callBounded_rogueKeyForger : (rogueKeyForger P d).CallBounded 0 0 :=
  fun _ _ => ⟨IsCostBounded.pure _ 0, IsCostBounded.pure _ 0⟩

/-- **Probability-one rogue-key attack in the unrestricted typed ROM game** (typed-ROM counterpart
of `WordAggregateSignatureScheme.not_asig_naiveBLS`): `rogueKeyForger` wins `unrestrictedGame`
with probability `1`. -/
theorem succProbability_unrestrictedGame_rogueKeyForger_eq_one [Fintype (P.G₀.Carrier d)] :
    Game.succProbability (unrestrictedGame P d (rogueKeyForger P d)) = 1 := by
  have h₁ : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have h₂ : ∀ c : P.G₀.Carrier d,
      (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [([], c)] =
        PMF.pure (c, [([], c)]) :=
    fun c => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  have hgame : unrestrictedGame P d (rogueKeyForger P d) = PMF.pure true := by
    simp only [unrestrictedGame, rogueKeyForger, hashAll, interp_norm]
    simp [AggregateSignature.asigFresh, verify, h₁, h₂]
  rw [hgame]
  simp [Game.succProbability]

end Unrestricted

/-! ### Fixed-group typed ROM generalized KOSK step -/

section KOSK

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Candidate KOSK aggregate forgery `(pks, ms, sks, sig)` where `sks` optionally reveals secret
keys certifying non-challenge public keys. -/
structure KoskForgery where
  /-- Public-key list. -/
  pks : List (P.G₁.Carrier d)
  /-- Message list. -/
  ms : List (List Bool)
  /-- Optional certifying secret keys aligned with `pks`. -/
  sks : List (Option (ZMod (P.G₀.order d)))
  /-- Candidate aggregate signature. -/
  sig : P.G₀.Carrier d

/-- A fixed-group typed ROM KOSK aggregate forger outputting a `KoskForgery`. -/
structure KoskForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution over the forger's coins. -/
  coins : PMF Coins
  /-- Forging oracle computation. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (KoskForgery P d)

variable {P d} in
/-- `A` makes at most `signs` signing calls and `hashes` hash calls on every path. -/
@[expose] def KoskForger.CallBounded (A : KoskForger P d) (signs hashes : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded ROMSignature.signingCost (A.forge pk coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge pk coins) hashes

/-- Certification of one KOSK entry `(pkᵢ, skᵢ?)` relative to the challenge key `pk`: either
`pkᵢ = pk`, or `skᵢ? = some skᵢ` with `skᵢ • g₁ = pkᵢ`. -/
@[expose] def koskCertified (pk : P.G₁.Carrier d)
    (p : P.G₁.Carrier d × Option (ZMod (P.G₀.order d))) : Bool :=
  decide (p.1 = pk) || p.2.any fun sk => decide (sk • P.G₁.generator d = p.1)

/-- Generalized KOSK admissibility: `pks`, `ms`, and `sks` have equal length; every non-challenge
key is certified by `koskCertified`; and there is a unique index `i` with `pks[i] = pk` and
`ms[i] ∉ signed` (any additional occurrences of `pk` carry already-signed messages). -/
@[expose] def koskAdmissible (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (ms : List (List Bool)) (sks : List (Option (ZMod (P.G₀.order d))))
    (signed : List (List Bool)) : Bool :=
  decide (pks.length = ms.length) && decide (pks.length = sks.length) &&
    decide ((pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) = 1) &&
    (pks.zip sks).all (koskCertified P d pk)

/-- Generalized KOSK admissibility implies Boneh–Shoup aggregate freshness `asigFresh`. -/
theorem asigFresh_of_koskAdmissible {pk : P.G₁.Carrier d} {pks : List (P.G₁.Carrier d)}
    {ms : List (List Bool)} {sks : List (Option (ZMod (P.G₀.order d)))}
    {signed : List (List Bool)} (h : koskAdmissible P d pk pks ms sks signed = true) :
    AggregateSignature.asigFresh pk pks ms signed = true := by
  simp only [koskAdmissible, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [AggregateSignature.asigFresh, Bool.and_eq_true, beq_iff_eq]
  have hcnt : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) = 1 := h.1.2
  refine ⟨h.1.1.1, List.any_eq_true.mpr ?_⟩
  obtain ⟨x, hx, hxp⟩ := List.countP_pos_iff.mp (by rw [hcnt]; exact Nat.zero_lt_one)
  exact ⟨x, hx, by simpa only [decide_eq_true_eq] using hxp⟩

/-- Single-occurrence KOSK (`pks.count pk = 1`, certified co-signers, and `asigFresh`) is a
special case of `koskAdmissible`. -/
theorem koskAdmissible_of_count_one {pk : P.G₁.Carrier d} {pks : List (P.G₁.Carrier d)}
    {ms : List (List Bool)} {sks : List (Option (ZMod (P.G₀.order d)))}
    {signed : List (List Bool)} (hlsk : pks.length = sks.length) (hcount : pks.count pk = 1)
    (hcert : (pks.zip sks).all (koskCertified P d pk) = true)
    (hf : AggregateSignature.asigFresh pk pks ms signed = true) :
    koskAdmissible P d pk pks ms sks signed = true := by
  simp only [AggregateSignature.asigFresh, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hf
  have hpos : 0 < (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) := by
    obtain ⟨x, hx, hxp⟩ := hf.2
    exact List.countP_pos_iff.mpr ⟨x, hx, by simpa only [decide_eq_true_eq] using hxp⟩
  have hle : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) ≤ pks.count pk := by
    have h1 : (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) ≤
        (pks.zip ms).countP (fun p => p.1 == pk) :=
      List.countP_mono_left fun x _ hx => by
        simp only [decide_eq_true_eq] at hx
        simp [hx.1]
    have h2 : (pks.zip ms).countP (fun p => p.1 == pk) = ((pks.zip ms).map Prod.fst).count pk := by
      rw [List.count, List.countP_map]
      rfl
    rw [h2, List.map_fst_zip (by omega)] at h1
    exact h1
  simp only [koskAdmissible, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hf.1, hlsk⟩, by omega⟩, hcert⟩

/-- Fixed-group typed ROM generalized KOSK BGLS aggregate EUF-CMA game (intermediate model step
over arbitrary asymmetric pairings without `ψ`, after [BonehGentryLynnShacham2003] and
[BonehShoup2023]): allows up to `N` signers and arbitrary repeated occurrences of `pk*` on
already-signed messages alongside a unique fresh `(pk*, m*)`. -/
noncomputable def koskGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : KoskForger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let ⟨forged, cache, signed⟩ ←
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
  let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
  return (decide (forged.pks.length ≤ N) &&
    koskAdmissible P d pk forged.pks forged.ms forged.sks signed &&
    decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig))

/-- Specification equation for `koskGame`. -/
theorem koskGame_eq [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : KoskForger P d) :
    koskGame P d N A = do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let c ← A.coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
      let hs ← (interpret (ROMSignature.oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
      return (decide (forged.pks.length ≤ N) &&
        koskAdmissible P d pk forged.pks forged.ms forged.sks signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig)) := by
  rfl

/-- Algebraic correction subtracted from a forged KOSK aggregate signature: sums logged challenge
signatures on `pk` and certified co-signer signatures `skᵢ • hᵢ` on all other keys. -/
@[expose] def koskCorrection (pk : P.G₁.Carrier d) (pairs : List (List Bool × P.G₀.Carrier d)) :
    List (P.G₁.Carrier d) → List (List Bool) →
      List (Option (ZMod (P.G₀.order d))) → List (P.G₀.Carrier d) → P.G₀.Carrier d
  | pk' :: pks, m :: ms, sk :: sks, h :: hs =>
    (if pk' = pk then (pairs.lookup m).getD 0 else sk.getD 0 • h) +
      koskCorrection pk pairs pks ms sks hs
  | _, _, _, _ => 0

/-- Signing-oracle logger wrapping `ROMSignature.ForgerSpec`: records `(m, σ)` for every signing
call `.inl m` while forwarding hash calls `.inr q` unchanged. -/
@[expose] def logSignHandler : (q : List Bool ⊕ List Bool) →
    StateT (List (List Bool × P.G₀.Carrier d))
      (OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
        (P.G₀.Carrier d)))
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun pairs =>
    (fun σ => (σ, (m, σ) :: pairs)) <$>
      OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
        (P.G₀.Carrier d)) (Sum.inl m)
  | .inr q => fun pairs =>
    (fun h => (h, pairs)) <$>
      OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
        (P.G₀.Carrier d)) (Sum.inr q)

/-- Fixed-group typed ROM zero-loss KOSK-to-BLS reduction (exposed to match
`PairingGroupFamily.blsBankedReduction`): logs `(m, σ_m)` pairs from the signing oracle, hashes all
forged messages (when `ms.length ≤ N`), and strips both certified non-challenge entries and logged
repeated challenge entries. Word-level `IsOraclePPT` certification (`wordKoskToSingleForger`) and
asymptotic security (`CoCDH.wordKoskEufCma_bgls`) live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`. -/
@[expose] def koskToSingleForger (N : ℕ) (A : KoskForger P d) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk c := do
    let ⟨forged, pairs⟩ ← (OracleComp.interpret (logSignHandler P d) (A.forge pk c)).run []
    if forged.ms.length ≤ N then
      let j := (forged.pks.zip forged.ms).findIdx
        fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)
      let hs ← forged.ms.mapM fun m =>
        OracleComp.query
          (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
            (P.G₀.Carrier d))
          (.inr m)
      return (forged.ms.getD j [],
        forged.sig - koskCorrection P d pk pairs forged.pks forged.ms forged.sks hs)
    else
      return ([], 0)

/-- `koskToSingleForger` preserves the exact signing-query budget `Qs` and uses at most `Qro + N`
random-oracle hash queries. -/
theorem callBounded_koskToSingleForger (N : ℕ) {A : KoskForger P d} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (koskToSingleForger P d N A).CallBounded Qs (Qro + N) := by
  intro pk c
  have hlog_s : IsCostBounded ROMSignature.signingCost
      ((OracleComp.interpret (logSignHandler P d) (A.forge pk c)).run []) Qs :=
    IsCostBounded.run_interpret (fun q _ => by
      cases q <;> exact (isCostBounded_map_iff _ _ _).mpr
        (IsCostBounded.query (spec := FSpec P d) _)) (hA pk c).1 []
  have hlog_h : IsCostBounded ROMSignature.hashCost
      ((OracleComp.interpret (logSignHandler P d) (A.forge pk c)).run []) Qro :=
    IsCostBounded.run_interpret (fun q _ => by
      cases q <;> exact (isCostBounded_map_iff _ _ _).mpr
        (IsCostBounded.query (spec := FSpec P d) _)) (hA pk c).2 []
  refine ⟨(hlog_s.bind (m := 0) fun ⟨forged, pairs⟩ => ?_).mono (by omega),
    hlog_h.bind fun ⟨forged, pairs⟩ => ?_⟩
  · dsimp only
    split_ifs
    · have h := IsCostBounded.mapM (cost := ROMSignature.signingCost) (n := 0)
        (inputs := forged.ms) fun m _ =>
          (IsCostBounded.query (cost := ROMSignature.signingCost) (spec := FSpec P d) (.inr m))
      exact (h.mono (by simp)).bind fun _ => IsCostBounded.pure _ 0
    · exact IsCostBounded.pure _ 0
  · dsimp only
    split_ifs with hN
    · have h := IsCostBounded.mapM (cost := ROMSignature.hashCost) (n := 1)
        (inputs := forged.ms) fun m _ =>
          (IsCostBounded.query (cost := ROMSignature.hashCost) (spec := FSpec P d) (.inr m))
      exact (h.mono (by simp [hN])).bind fun _ => IsCostBounded.pure _ 0
    · exact IsCostBounded.pure _ N

private theorem kosk_sum_sub (pk : P.G₁.Carrier d)
    (pairs : List (List Bool × P.G₀.Carrier d)) :
    ∀ (pks : List (P.G₁.Carrier d)) (ms : List (List Bool))
      (sks : List (Option (ZMod (P.G₀.order d)))) (hs : List (P.G₀.Carrier d)),
      pks.length = ms.length → pks.length = sks.length → pks.length = hs.length →
      (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) ≤ 1 →
      (pks.zip sks).all (koskCertified P d pk) = true →
      (∀ m h, (m, h) ∈ ms.zip hs → m ∈ pairs.map Prod.fst →
        ∃ σm, pairs.lookup m = some σm ∧ P.pair d σm (P.G₁.generator d) = P.pair d h pk) →
      (List.zipWith (fun h pk' => P.pair d h pk') hs pks).sum -
        P.pair d (koskCorrection P d pk pairs pks ms sks hs) (P.G₁.generator d) =
        if (pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) = 0
        then 0
        else P.pair d (hs.getD ((pks.zip ms).findIdx
          fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) 0) pk
  | [], [], [], [], _, _, _, _, _, _ => by simp [koskCorrection]
  | pk₀ :: pks, m₀ :: ms, sk₀ :: sks, h₀ :: hs, hlm, hls, hlh, hcnt, hall, hlog => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [List.zip_cons_cons, List.countP_cons, List.findIdx_cons] at hcnt ⊢
    by_cases hf : pk₀ = pk ∧ m₀ ∉ pairs.map Prod.fst
    · have hlk : pairs.lookup m₀ = none := List.lookup_eq_none_iff.mpr fun p hp =>
        bne_iff_ne.mpr fun h => hf.2 (List.mem_map.mpr ⟨p, hp, h.symm⟩)
      have h0 : (pks.zip ms).countP
          (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) = 0 := by
        simp only [hf.1, hf.2, not_false_eq_true, and_self, decide_true, ↓reduceIte] at hcnt
        omega
      have ih := kosk_sum_sub pk pairs pks ms sks hs (by simpa using hlm)
        (by simpa using hls) (by simpa using hlh) (by omega) hall.2
        fun m h hm => hlog m h (List.mem_cons_of_mem _ hm)
      simp only [hf.1, hf.2, not_false_eq_true, and_self, decide_true, ↓reduceIte, h0,
        one_ne_zero, koskCorrection, hlk, Option.getD_none, zero_add, List.zipWith_cons_cons,
        List.sum_cons, List.getD_cons_zero] at ih ⊢
      rw [add_sub_assoc, ih, add_zero]
    · have hcnt' : (pks.zip ms).countP
          (fun p => decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)) ≤ 1 := by
        simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
        exact hcnt
      have ih := kosk_sum_sub pk pairs pks ms sks hs (by simpa using hlm)
        (by simpa using hls) (by simpa using hlh) hcnt' hall.2
        fun m h hm => hlog m h (List.mem_cons_of_mem _ hm)
      have hhead : P.pair d h₀ pk₀ = P.pair d
          (if pk₀ = pk then (pairs.lookup m₀).getD 0 else sk₀.getD 0 • h₀) (P.G₁.generator d) := by
        by_cases hpk : pk₀ = pk
        · subst hpk
          obtain ⟨σm, hlk, hpeq⟩ := hlog m₀ h₀ (by simp) (by tauto)
          simp [hlk, hpeq]
        · simp only [koskCertified, hpk, decide_false, Bool.false_or, Option.any_eq_true,
            decide_eq_true_eq] at hall
          obtain ⟨sk, rfl, hsk⟩ := hall.1
          rw [ite_eq_right_iff.mpr fun h => absurd h hpk, Option.getD_some, ← hsk]
          simp
      simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte, add_zero, koskCorrection,
        List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply, List.getD_cons_succ]
      rw [hhead, add_sub_add_left_eq_sub, ih]

private theorem run_handler_logSign [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    {γ : Type} (prog : OracleComp (FSpec P d) γ) :
    ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        ((interpret (logSignHandler P d) prog).run [])).run ([], [])).map
          (fun ((a, _), st) => (a, st)) =
      (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α) prog).run ([], []) := by
  rw [run_interpret_run_interpret, PMF.monad_map_eq_map, PMF.map_comp]
  exact run_interpret_map_state _ _ Prod.snd (fun q st => by
    rcases q with m | x <;>
      (simp only [logSignHandler, StateT.run, interp_norm, ROMSignature.handler,
         PairingGroupFamily.blsTypedROMScheme]
       simp [Functor.map, StateT.map, pmf_norm])) prog ([], ([], []))

private theorem support_handler_logSign [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    {γ : Type} (prog : OracleComp (FSpec P d) γ)
    {res : (γ × List (List Bool × P.G₀.Carrier d)) ×
      (List (List Bool × P.G₀.Carrier d) × List (List Bool))}
    (hres : res ∈ ((interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        ((interpret (logSignHandler P d) prog).run [])).run ([], [])).support) :
    res.1.2.map Prod.fst = res.2.2 ∧
      ∀ m σ, (m, σ) ∈ res.1.2 → ∃ h, res.2.1.lookup m = some h ∧ σ = α • h := by
  supp_cases hres [run_interpret_run_interpret] with ⟨⟨a, pairs, cache, signed⟩, hmem, rfl⟩
  refine run_interpret_invariant _ (fun st => st.1.map Prod.fst = st.2.2 ∧
      ∀ m σ, (m, σ) ∈ st.1 → ∃ h, st.2.1.lookup m = some h ∧ σ = α • h)
    (fun q st ⟨hfst, hinv⟩ _ _ hstep => ?_) prog ([], ([], [])) ⟨rfl, fun _ _ h => by cases h⟩
    a (pairs, cache, signed) hmem
  rcases q with m | x
  · simp only [logSignHandler, StateT.run, interp_norm, ROMSignature.handler,
      PairingGroupFamily.blsTypedROMScheme] at hstep
    supp_cases hstep [Functor.map, StateT.map, StateT.run, pmf_norm]
    rename_i hc hhc
    obtain ⟨hlk, hpres⟩ := oracle_lookup_and_preserve P d hhc
    exact ⟨by simp [hfst], fun m' σ' hm' => (List.mem_cons.mp hm').elim
      (fun h => by cases h; exact ⟨hc.1, hlk, rfl⟩)
      (fun htl => let ⟨h, hh, hσ⟩ := hinv m' σ' htl; ⟨h, hpres _ _ hh, hσ⟩)⟩
  · simp only [logSignHandler, StateT.run, interp_norm, ROMSignature.handler] at hstep
    supp_cases hstep [Functor.map, StateT.map, StateT.run, pmf_norm]
    rename_i hc hhc
    exact ⟨hfst, fun m' σ' hm' =>
      let ⟨h, hh, hσ⟩ := hinv m' σ' hm'
      ⟨h, (oracle_lookup_and_preserve P d hhc).2 _ _ hh, hσ⟩⟩

/-- **Intermediate fixed-group typed ROM step (zero-loss generalized KOSK reduction to
single-signer BLS)** (after [BonehGentryLynnShacham2003]): not an asymptotic word-level security
theorem (word-level `IsOraclePPT` certification via `wordKoskToSingleForger` and asymptotic
security `CoCDH.wordKoskEufCma_bgls` live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`). Works over any asymmetric pairing
group family (no homomorphism `ψ`). -/
theorem succProbability_koskGame_le_single [Fintype (P.G₀.Carrier d)]
    (N : ℕ) (A : KoskForger P d) :
    Game.succProbability (koskGame P d N A) ≤
      Game.succProbability
        (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) (koskToSingleForger P d N A)) := by
  simp only [koskGame, ROMSignature.eufCmaGame, koskToSingleForger, interpret_bind, StateT.run_bind,
    show (P.blsTypedROMScheme d).keyGen = (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
      fun α => (α • P.G₁.generator d, α) from rfl, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun α _ =>
    Game.succProbability_bind_mono_on_support _ fun c _ => ?_
  set pk := α • P.G₁.generator d
  simp only [← run_handler_logSign P d α (A.forge pk c), pmf_norm]
  refine Game.succProbability_bind_mono_on_support _
    fun ⟨⟨forged, pairs⟩, cache, signed⟩ hx => ?_
  obtain ⟨hpfst, hpinv⟩ := support_handler_logSign P d α (A.forge pk c) hx
  dsimp only at hpfst hpinv ⊢
  split_ifs with hN
  · simp only [interp_norm, StateT.run_bind, StateT.run_pure, run_handler_hashAll, pmf_norm]
    refine Game.succProbability_bind_mono_on_support _ fun r hr => ?_
    cases hc : (decide (forged.pks.length ≤ N) &&
        koskAdmissible P d pk forged.pks forged.ms forged.sks signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks r.1 forged.sig)) with
    | false => simp [Game.succProbability]
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, koskAdmissible] at hc
      obtain ⟨⟨-, ⟨⟨⟨hlm, hls⟩, hcnt⟩, hall⟩⟩, hver⟩ := hc
      obtain ⟨hrlen, hpres, hget⟩ := mem_support_hashAll P d hr
      rw [← hpfst] at hcnt
      have hsub := kosk_sum_sub P d pk pairs forged.pks forged.ms forged.sks r.1
        hlm hls hver.1 (by omega) hall fun m h hm hmp => by
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmp
          obtain ⟨σm, hlk⟩ := Option.isSome_iff_exists.mp
            (List.lookup_isSome_iff.mpr ⟨p, hp, beq_iff_eq.mpr hpeq.symm⟩)
          obtain ⟨h', hh', rfl⟩ := hpinv m σm (List.mem_of_lookup_eq_some hlk)
          have h2 : h' = h := Option.some.inj ((hpres m h' hh').symm.trans (hget (m, h) hm))
          exact ⟨α • h', hlk, by simp [pk, h2]⟩
      simp only [hcnt, one_ne_zero, ↓reduceIte] at hsub
      set j := (forged.pks.zip forged.ms).findIdx fun p =>
        decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)
      have hjz : j < (forged.pks.zip forged.ms).length :=
        List.findIdx_lt_length_of_exists (List.countP_pos_iff.mp (by omega))
      have hj : j < forged.ms.length := by simpa [hlm] using hjz
      have hmn : forged.ms[j] ∉ signed := by
        rw [← hpfst]
        simpa only [List.getElem_zip] using
          (of_decide_eq_true (List.findIdx_getElem (w := hjz))).2
      have hlk : @List.lookup _ _ instBEqOfDecidableEq forged.ms[j] r.2 =
          some (r.1[j]'(hrlen.symm ▸ hj)) :=
        beq_list_bool ▸ hget (forged.ms[j], r.1[j]'(hrlen.symm ▸ hj))
          (List.mem_iff_getElem.mpr ⟨j, by simp [hrlen, hj], by simp⟩)
      simp only [show forged.ms.getD j [] = forged.ms[j] by simp [hj],
        PairingGroupFamily.blsTypedROMScheme, interp_norm,
        ROMSignature.run_oracle_of_lookup_eq_some hlk]
      simp [Game.succProbability, pk, hver.2, hsub, hrlen.symm ▸ hj, List.contains_eq_mem, hmn]
  · suffices h : ∀ hs, (decide (forged.pks.length ≤ N) &&
        koskAdmissible P d pk forged.pks forged.ms forged.sks signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs forged.sig)) = false by
      simp [Game.succProbability, h, PMF.bind_const]
    exact fun _ => Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, koskAdmissible] at h
      omega

/-- **Intermediate fixed-group typed ROM step (generalized KOSK aggregate security from co-CDH)**
(after [BonehGentryLynnShacham2003]): not an asymptotic word-level security theorem (word-level
`IsOraclePPT` certification via `wordKoskToSingleForger` and asymptotic security
`CoCDH.wordKoskEufCma_bgls` live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`). Allows arbitrary repeated occurrences
of `pk*` on already-signed messages alongside a unique fresh `(pk*, m*)`, combining
`succProbability_koskGame_le_single` with
`PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le` ([BonehShoup2023], Theorem
15.1, eq. (15.9), p. 629) for a `2.72 * (Qs + 1)` Coron factor over any asymmetric pairing. -/
theorem succProbability_koskGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (N : ℕ) (A : KoskForger P d) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (koskGame P d N A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (koskToSingleForger P d N A) (Qs + (Qro + N) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) :=
  (NNReal.coe_le_coe.mpr (succProbability_koskGame_le_single P d N A)).trans
    (P.succProbability_eufCmaGame_blsTypedROMScheme_le d (koskToSingleForger P d N A)
      (callBounded_koskToSingleForger P d N hA))

end KOSK

end Cslib.Crypto.BGLS
