/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Scheme
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# One-more unforgeability of FDH Chaum blind RSA in the random oracle model

This module formalizes asymptotic one-more unforgeability (`OMUFSecure`, following the one-more
unforgeability notion of `[PointchevalStern2000]`) of Full-Domain-Hash Chaum blind RSA over
`(ZMod N)ˣ` in the random oracle model, and proves that it follows from a uniform strict
oracle-PPT chosen-target one-more RSA inversion assumption (`OMRSAHard`), following the RSA-CTI
problem and Chaum blind RSA security reduction of Bellare–Namprempre–Pointcheval–Semanko
(FC 2001 / J. Cryptology 2003; not in `references.bib`).

* **Chosen-target one-more RSA (`OMRSAHard`):** an oracle-PPT adversary `B` receiving `(1ⁿ, pk)`
  with access to a uniform unit target oracle `(ZMod N)ˣ` (channel `false`) and an RSA inversion
  oracle `(· ^ d mod N)` (channel `true`) outputs `k` distinct-index `(targetIndex, root)` claims
  verifying under `pk` after making strictly fewer than `k` inversion queries.
* **Chaum blind RSA one-more unforgeability (`OMUFSecure`):** an oracle-PPT adversary `A` receiving
  `(1ⁿ, pk)` with access to a blind-signing oracle (channel `false`) and a full-domain random
  oracle `H : List Bool → (ZMod N)ˣ` (channel `true`) outputs `k` distinct-message `Claim`s
  verifying against `H` after making strictly fewer than `k` blind-signing queries.
* **Certified uniform reduction (`omufToOMRSA`):** `omufToOMRSA A` simulates `H` on cache misses
  using `OMRSA`'s target oracle via `Cslib.memoize`, forwards blind-signing queries to `OMRSA`'s
  inversion oracle, lazily resolves any unqueried claim messages, and maps each claim to its
  chronological target index. It carries a direct `IsOraclePPT` certificate
  (`isOraclePPT_omufToOMRSA`) and exact zero-loss reduction bound (`succProbability_omufGame_le`).

## Main definitions

* `Cslib.Crypto.ChaumBlindRSA.OMRSAClaim`, `Cslib.Crypto.ChaumBlindRSA.encOMRSAClaim`:
  target-index/root claim and its canonical binary encoding.
* `Cslib.Crypto.ChaumBlindRSA.OMRSAAdversary`, `Cslib.Crypto.ChaumBlindRSA.omrsaGame`,
  `Cslib.Crypto.ChaumBlindRSA.OMRSAHard`: one-more RSA adversary, game, and assumption.
* `Cslib.Crypto.ChaumBlindRSA.OMUFAdversary`, `Cslib.Crypto.ChaumBlindRSA.omufGame`,
  `Cslib.Crypto.ChaumBlindRSA.OMUFSecure`: FDH-ROM one-more unforgeability adversary, game, and
  security predicate.
* `Cslib.Crypto.ChaumBlindRSA.omufToOMRSA`: certified uniform strict oracle-PPT reduction.

## Main results

* `Cslib.Crypto.ChaumBlindRSA.isOraclePPT_omufToOMRSA`: `omufToOMRSA A` is strict oracle-PPT
  whenever `A` is.
* `Cslib.Crypto.ChaumBlindRSA.isQueryBounded_omufToOMRSA`: query-and-claim-count bound `q + m`
  for `omufToOMRSA A`.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_le`: per-parameter bound
  `Pr[omufGame gen A n] ≤ Pr[omrsaGame gen (omufToOMRSA A) n]`.
* `Cslib.Crypto.ChaumBlindRSA.OMRSAHard.omufSecure`: `OMRSAHard gen → OMUFSecure gen`.

## References

* `[PointchevalStern2000]`, D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures
  and Blind Signatures*, J. Cryptology 13(3), 2000 (one-more unforgeability notion).
* M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, *The One-More-RSA-Inversion Problems and
  the Security of Chaum's Blind Signature Scheme*, J. Cryptology 16(3), 2003 (FC 2001) (RSA-CTI
  assumption and Chaum blind RSA reduction; not in `references.bib`, primary locators not
  consulted).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2 (`RSAUnitOneWay`, p. 416).
-/

public section

namespace Cslib.Crypto.ChaumBlindRSA

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- A claim `(targetIndex, root)` output in the one-more RSA inversion game, pairing a
chronological `0`-based index into the issued target log with a candidate `e`-th root modulo `N`.
-/
structure OMRSAClaim where
  /-- Chronological `0`-based index of the challenged target in the issued target log. -/
  targetIndex : ℕ
  /-- Candidate `e`-th root modulo `N`. -/
  root : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of an `OMRSAClaim`. -/
enc_structure encOMRSAClaim : OMRSAClaim where
  targetIndex : encNat, root : encNat

/-- Adaptive word-level adversary for the chosen-target one-more RSA inversion game: channel
`false` requests a fresh uniform unit target modulo `N`; channel `true` queries `(· ^ d mod N)`. -/
abbrev OMRSAAdversary := ℕ → List Bool → FunctionOracleComp Bool (List OMRSAClaim)

/-- Adaptive word-level adversary for Chaum blind RSA one-more unforgeability in the FDH random
oracle model: channel `false` queries the blind-signing oracle; channel `true` queries the random
oracle `H : List Bool → (ZMod N)ˣ`. -/
abbrev OMUFAdversary := ℕ → List Bool → FunctionOracleComp Bool (List Claim)

/-- Uniform unit residue sampler modulo `desc.modulus` in `[0, N)`. -/
@[expose] noncomputable def sampleUnitResidue (desc : RSADesc) : PMF ℕ :=
  (fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ)) <$>
    PMF.uniformOfFintype (ZMod desc.modulus)ˣ

theorem mem_support_sampleUnitResidue {desc : RSADesc} {y : ℕ}
    (hy : y ∈ (sampleUnitResidue desc).support) :
    y < desc.modulus ∧ Nat.Coprime y desc.modulus := by
  change y ∈ (PMF.map _ _).support at hy
  simp only [PMF.support_map, Set.mem_image] at hy
  obtain ⟨u, -, rfl⟩ := hy
  exact ⟨(desc.unitResidue u).isLt, ZMod.val_coe_unit_coprime u⟩

/-- Deterministic word-level blind-signing / RSA inversion answer: if `arg` is a canonical unit
word modulo `desc.modulus`, returns `encNat (blindSign (signingKeyOfDesc desc) z)`, else `[]`. -/
@[expose] def signWordAnswer (desc : RSADesc) (arg : List Bool) : List Bool :=
  if isCanonicalUnitWord desc.modulus arg then
    encNat (blindSign (signingKeyOfDesc desc) (Decoder.nat.decode arg))
  else []

private theorem length_signWordAnswer_le (desc : RSADesc) (arg : List Bool) :
    (signWordAnswer desc arg).length ≤ (encRSAPublicKey desc.publicKey).length := by
  unfold signWordAnswer
  split_ifs
  · exact length_encNat_le_encRSAPublicKey desc.publicKey (Nat.mod_lt _ desc.modulus_pos)
  · simp

/-! ### Chosen-target one-more RSA inversion (`OMRSAHard`) -/

/-- Stateful PMF oracle for `omrsaExperiment`: channel `false` appends a fresh uniform unit target
to the chronological target log (`List ℕ`); channel `true` increments the inversion counter and
returns `signWordAnswer desc arg`. -/
@[expose] noncomputable def omrsaOracle (desc : RSADesc) :
    Bool × List Bool → StateT (List ℕ × ℕ) PMF (List Bool)
  | (false, _) => fun st => do
      let y ← sampleUnitResidue desc
      PMF.pure (encNat y, (st.1 ++ [y], st.2))
  | (true, arg) => fun st =>
      PMF.pure (signWordAnswer desc arg, (st.1, st.2 + 1))

/-- Winning condition for the chosen-target one-more RSA game: all claimed `targetIndex` values are
pairwise distinct, strictly more claims are output than inversion queries made, and every claim
verifies under `pk` against the corresponding target challenge. -/
@[expose] def omrsaAccept (pk : RSAPublicKey) (targets : List ℕ) (invCount : ℕ)
    (claims : List OMRSAClaim) : Bool :=
  decide ((claims.map OMRSAClaim.targetIndex).Nodup ∧ invCount < claims.length) &&
    claims.all fun c =>
      match targets[c.targetIndex]? with
      | some y => verify pk y c.root
      | none => false

/-- Single-instance chosen-target one-more RSA inversion experiment for `desc : RSADesc`. -/
@[expose] noncomputable def omrsaExperiment (desc : RSADesc) (B : OMRSAAdversary) (n : ℕ) : Game :=
  do
    let (claims, targets, invCount) ←
      ProbOracleComp.runWith (omrsaOracle desc) (B n (encRSAPublicKey desc.publicKey)) ([], 0)
    PMF.pure (omrsaAccept desc.publicKey targets invCount claims)

/-- Asymptotic chosen-target one-more RSA inversion game for RSA key generator `gen`. -/
@[expose] noncomputable def omrsaGame (gen : RSAGen) (B : OMRSAAdversary) (n : ℕ) : Game :=
  (gen n).bind fun desc => omrsaExperiment desc B n

/-- **Uniform chosen-target one-more RSA inversion assumption (`OMRSAHard`)**, novel to this
library: for RSA key generator `gen`, every uniform strict oracle-PPT adversary `B` querying a
fresh uniform unit target oracle (`false`) and an RSA inversion oracle `(· ^ d mod N)` (`true`)
outputs strictly more verified `(targetIndex, root)` pairs with distinct target indices than
inversion queries made with only negligible probability.

Formalizes a uniform strict oracle-PPT counterpart of the chosen-target one-more RSA inversion
(RSA-CTI) problem of Bellare–Namprempre–Pointcheval–Semanko (FC 2001 / J. Cryptology 2003; not in
`references.bib`) over an arbitrary `RSAGen`. Compared to standard `[BonehShoup2023]`
`RSAUnitOneWay` (§10.6.2, p. 416), `OMRSAHard` is strictly stronger, granting both adaptive uniform
unit target generation and adaptive RSA inversion queries (formal implication to `RSAUnitOneWay` is
not yet formalized here).

**Plausibility:** For standard large-prime RSA key generators with `e > 1`, target challenges are
independent uniform units in `(ZMod N)ˣ`; although RSA is multiplicatively homomorphic, no known
polynomial-time algorithm without factoring `N` can exploit `q` adaptive inversion queries to
extract `q + 1` distinct `e`-th roots of independently sampled random targets. The assumption fails
on degenerate generators such as fixed keys or `e = 1` (witnessed by `not_omrsaHard_const` and
`not_omrsaHard_const_eOne` in `ChaumBlindRSASecurity.lean`). -/
@[expose] def OMRSAHard (gen : RSAGen) : Prop :=
  ∀ B : OMRSAAdversary, IsOraclePPT (encList encOMRSAClaim) B →
    Negligible fun n => Game.succProbability (omrsaGame gen B n)

/-! ### FDH-ROM Chaum blind RSA one-more unforgeability (`OMUFSecure`) -/

/-- Stateful PMF oracle for `omufExperiment`: channel `false` increments the blind-signing counter
and returns `signWordAnswer desc arg`; channel `true` lazily samples a uniform unit digest in
`(ZMod N)ˣ` per distinct message word in `cache` and returns `encNat y`. -/
@[expose] noncomputable def omufOracle (desc : RSADesc) :
    Bool × List Bool → StateT (List (List Bool × ℕ) × ℕ) PMF (List Bool)
  | (false, arg) => fun st =>
      PMF.pure (signWordAnswer desc arg, (st.1, st.2 + 1))
  | (true, msg) => fun st => do
      let res ← memoize (fun _ => sampleUnitResidue desc) msg st.1
      PMF.pure (encNat res.1, (res.2, st.2))

/-- Lazily evaluate the random oracle along `claims`, returning `true` iff every `(c.message,
c.signature)` verifies under `desc.publicKey` against the shared random oracle cache. -/
@[expose] noncomputable def omufVerifyClaims (desc : RSADesc) :
    List Claim → StateT (List (List Bool × ℕ)) PMF Bool
  | [] => fun cache => PMF.pure (true, cache)
  | c :: cs => fun cache => do
      let res ← memoize (fun _ => sampleUnitResidue desc) c.message cache
      let rest ← omufVerifyClaims desc cs res.2
      PMF.pure (verify desc.publicKey res.1 c.signature && rest.1, rest.2)

/-- Single-instance FDH-ROM Chaum blind RSA one-more unforgeability experiment for
`desc : RSADesc`. -/
@[expose] noncomputable def omufExperiment (desc : RSADesc) (A : OMUFAdversary) (n : ℕ) : Game := do
  let (claims, cache, signCount) ←
    ProbOracleComp.runWith (omufOracle desc) (A n (encRSAPublicKey desc.publicKey)) ([], 0)
  if (claims.map Claim.message).Nodup ∧ signCount < claims.length then
    (Prod.fst <$> omufVerifyClaims desc claims cache)
  else
    PMF.pure false

/-- Asymptotic FDH-ROM Chaum blind RSA one-more unforgeability game for RSA key generator
`gen`. -/
@[expose] noncomputable def omufGame (gen : RSAGen) (A : OMUFAdversary) (n : ℕ) : Game :=
  (gen n).bind fun desc => omufExperiment desc A n

/-- Uniform strict oracle-PPT one-more unforgeability (`OMUFSecure`) of FDH Chaum blind RSA over
`(ZMod N)ˣ` against adaptive blind-signing and random-oracle adversaries. -/
@[expose] def OMUFSecure (gen : RSAGen) : Prop :=
  ∀ A : OMUFAdversary, IsOraclePPT (encList encClaim) A →
    Negligible fun n => Game.succProbability (omufGame gen A n)

/-! ### Certified reduction from `OMUF` to `OMRSA` -/

private abbrev SimCache := List (List Bool × List Bool)

private def simStep (caller : ℕ × List Bool) (req : Bool × List Bool) (cache : SimCache) :
    FunctionOracleComp Bool (List Bool × SimCache) :=
  if !req.1 then do
    let reply ← List.take caller.2.length <$> ProbOracleComp.query (true, req.2)
    pure (reply, cache)
  else
    memoize (fun _ => List.take caller.2.length <$> ProbOracleComp.query (false, [])) req.2 cache

private def resolveStep (caller : ℕ × List Bool) (st : List Claim × SimCache) :
    FunctionOracleComp Bool (List Claim × SimCache) :=
  if st.1.isEmpty then
    pure ([], st.2)
  else do
    let (_, cache') ← simStep caller (true, (st.1.headD ⟨[], 0⟩).message) st.2
    pure (st.1.tail, cache')

private def runSimPhase (A : OMUFAdversary) (caller : ℕ × List Bool) :
    FunctionOracleComp Bool (List Claim × SimCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (simStep caller))
    (A caller.1 caller.2)).run []

private def resolveClaimsPhase (caller : ℕ × List Bool) (init : List Claim × SimCache) :
    FunctionOracleComp Bool (List Claim × SimCache) :=
  OracleComp.iterate init.1.length (resolveStep caller) init

/-- Certified reduction turning an FDH-ROM Chaum blind RSA adversary `A` into a chosen-target
one-more RSA adversary `omufToOMRSA A`: simulates random-oracle calls with cached draws from
OMRSA's target oracle via `Cslib.memoize`, forwards blind-signing calls to OMRSA's inversion
oracle, lazily resolves any unqueried claim messages, and maps each claim message to its
chronological target index. -/
def omufToOMRSA (A : OMUFAdversary) : OMRSAAdversary := fun n pkBits => do
  let res ← runSimPhase A (n, pkBits)
  let resolved ← resolveClaimsPhase (n, pkBits) res
  let keys := resolved.2.reverse.map Prod.fst
  return res.1.map fun c => ⟨keys.idxOf c.message, c.signature⟩

/-! ### Uniform strict oracle-PPT certificate for `omufToOMRSA` -/

private theorem isOraclePPTOn_simStep :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool (encMemoCache encBits encBits))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p => simStep p.1 p.2.1 p.2.2) := by
  realize_ppt [simStep]

private theorem simStep_bounds (caller : ℕ × List Bool) (req : Bool × List Bool)
    (cache : SimCache) (hcache : ∀ e ∈ cache, e.2.length ≤ caller.2.length)
    (res : List Bool × SimCache) (hres : res ∈ OracleComp.support (simStep caller req cache)) :
    (∀ e ∈ res.2, e.2.length ≤ caller.2.length) ∧
      res.1.length ≤ 4 * req.2.length + 2 * caller.2.length + 3 ∧
      (encMemoCache encBits encBits res.2).length ≤
        (encMemoCache encBits encBits cache).length +
          (4 * req.2.length + 2 * caller.2.length + 3) := by
  unfold simStep at hres
  split_ifs at hres with hsign
  · supp_cases hres
    exact ⟨hcache, (List.length_take_le _ _).trans (by omega), Nat.le_add_right _ _⟩
  · have hval : ∀ v ∈ OracleComp.support
        (List.take caller.2.length <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [])),
        (encBits v).length ≤ caller.2.length := by
      intro v hv
      supp_cases hv
      exact List.length_take_le _ _
    obtain ⟨hv, hcache', hgrow⟩ := ProbOracleComp.memoize_call_size_le encBits encBits
      (fun _ => List.take caller.2.length <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, []))
      req.2 cache caller.2.length hcache hval hres
    refine ⟨hcache', hv.trans (by omega), ?_⟩
    simpa [encMemoCache, Nat.add_assoc] using hgrow

private theorem isOraclePPTOn_runSimPhase {A : OMUFAdversary}
    (hA : IsOraclePPT (encList encClaim) A) :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encList encClaim) (encMemoCache encBits encBits)) (runSimPhase A) := by
  let bound : (ℕ × List Bool) → List Bool → ℕ :=
    fun caller reqWord => 4 * reqWord.length + 2 * caller.2.length + 3
  have hres : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => bound p.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    dsimp only [bound]
    realize_ppt
  exact (hA.run_interpret_preprocess_open (operationEncoding := encBool)
    (stateEncoding := encMemoCache encBits encBits)
    (handler := simStep) (resources := bound)
    ComputableInPolyTime.id' isOraclePPTOn_simStep
    (ComputableInPolyTime.const [])
    (fun caller cache => ∀ e ∈ cache, e.2.length ≤ caller.2.length)
    (fun _ _ h => absurd h List.not_mem_nil) hres simStep_bounds).of_eq fun _ => rfl

private theorem isOraclePPTOn_resolveStep :
    IsOraclePPTOn
      (encProd
        (encProd (encProd encUnary encBits)
          (encProd (encList encClaim) (encMemoCache encBits encBits)))
        (encProd (encList encClaim) (encMemoCache encBits encBits)))
      (encProd (encList encClaim) (encMemoCache encBits encBits))
      (fun pair => resolveStep pair.1.1 pair.2) := by
  have hhead : ComputableInPolyTime
      (fun q : List Claim => q.headD ⟨[], 0⟩) (encList encClaim) encClaim :=
    ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (by realize_ppt)
  have hempty : ComputableInPolyTime (fun q : List Claim => q.isEmpty)
      (encList encClaim) encBool :=
    ComputableInPolyTime.listIsEmpty' encClaim
  have htail : ComputableInPolyTime (fun q : List Claim => q.tail)
      (encList encClaim) (encList encClaim) :=
    ComputableInPolyTime.listTail encClaim
  realize_ppt [resolveStep, simStep]

private theorem resolveStep_growth (p : (ℕ × List Bool) × (List Claim × SimCache))
    (st next : List Claim × SimCache) (hnext : next ∈ OracleComp.support (resolveStep p.1 st)) :
    (encProd (encList encClaim) (encMemoCache encBits encBits) next).length ≤
      (encProd (encList encClaim) (encMemoCache encBits encBits) st).length +
        (2 * p.1.2.length + 3) := by
  rcases p with ⟨caller, _⟩
  rcases st with ⟨claims, cache⟩
  cases claims with
  | nil =>
    simp only [resolveStep, List.isEmpty_nil, ↓reduceIte] at hnext
    supp_cases hnext
    exact Nat.le_add_right _ _
  | cons c cs =>
    simp only [resolveStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, simStep, Bool.not_true] at hnext
    supp_cases hnext with ⟨res, hres, rfl⟩
    rcases ProbOracleComp.mem_support_memoize _ c.message cache hres with
      ⟨_, heq⟩ | ⟨_, hv, heq⟩
    · rw [heq]
      enc_len [encClaim_apply, encMemoCache]
    · rw [heq]
      supp_cases hv with ⟨raw0, -, htakeEq⟩
      have htake : (raw0.take caller.2.length).length ≤ caller.2.length := List.length_take_le _ _
      rw [← htakeEq]
      enc_len [encClaim_apply, encMemoCache]

private theorem isOraclePPTOn_resolveClaimsPhase :
    IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd (encList encClaim) (encMemoCache encBits encBits)))
      (encProd (encList encClaim) (encMemoCache encBits encBits))
      (fun p => resolveClaimsPhase p.1 p.2) := by
  let encCaller := encProd encUnary encBits
  let encState := encProd (encList encClaim) (encMemoCache encBits encBits)
  let encIn := encProd encCaller encState
  have hcount : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Claim × SimCache) => p.2.1.length) encIn encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Claim × SimCache) => p.2) encIn encState := by fun_prop
  have hpoly : PolyBounded (fun p : (ℕ × List Bool) × (List Claim × SimCache) => (encIn p).length)
      (fun p => 2 * p.1.2.length + 3) := by
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    dsimp only [encIn, encCaller, encState]
    simp only [one_mul, pow_one]
    enc_len [encMemoCache]
  exact IsOraclePPTOn.iterateWith_of_bounded_growth hcount hinit isOraclePPTOn_resolveStep
    hpoly resolveStep_growth

/-- `omufToOMRSA A` is uniform strict oracle-PPT whenever `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_omufToOMRSA {A : OMUFAdversary} (hA : IsOraclePPT (encList encClaim) A) :
    IsOraclePPT (encList encOMRSAClaim) (omufToOMRSA A) := by
  have hsim := isOraclePPTOn_runSimPhase hA
  have hres := isOraclePPTOn_resolveClaimsPhase
  have hidx : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => p.1.idxOf p.2)
      (encProd (encList encBits) encBits) encNat := by
    have heq : (fun p : List (List Bool) × List Bool => p.1.idxOf p.2) =
        fun p => @List.idxOf (List Bool) instBEqOfDecidableEq p.2 p.1 :=
      funext fun p => List.idxOf_beq_congr inferInstance instBEqOfDecidableEq p.2 p.1
    rw [heq]
    exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.idxOf encBits)
  realize_ppt [omufToOMRSA]

private theorem isQueryBounded_simStep (caller : ℕ × List Bool) (req : Bool × List Bool)
    (cache : SimCache) : ProbOracleComp.IsQueryBounded (simStep caller req cache) 1 := by
  unfold simStep
  split_ifs
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query (true, req.2))).bind fun _ => .pure _ 0
  · unfold memoize
    cases cache.lookup req.2 with
    | some _ => exact .pure _ 1
    | none =>
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query (false, []))).bind fun _ => .pure _ 0

private theorem isQueryBounded_resolveStep (caller : ℕ × List Bool) (st : List Claim × SimCache) :
    ProbOracleComp.IsQueryBounded (resolveStep caller st) 1 := by
  unfold resolveStep
  split_ifs
  · exact .pure _ 1
  · exact (isQueryBounded_simStep caller (true, (st.1.headD ⟨[], 0⟩).message) st.2).bind
      fun _ => .pure _ 0

private theorem isQueryBounded_resolveClaimsPhase (caller : ℕ × List Bool) :
    ∀ (k : ℕ) (st : List Claim × SimCache),
      ProbOracleComp.IsQueryBounded (OracleComp.iterate k (resolveStep caller) st) k
  | 0, st => by
    rw [OracleComp.iterate_zero]
    exact .pure st 0
  | k + 1, st => by
    rw [OracleComp.iterate_succ_bind, Nat.add_comm k 1]
    exact (isQueryBounded_resolveStep caller st).bind fun st' =>
      isQueryBounded_resolveClaimsPhase caller k st'

private def omufToOMRSAFrom (caller : ℕ × List Bool) (p : FunctionOracleComp Bool (List Claim))
    (cache : SimCache) : FunctionOracleComp Bool (List OMRSAClaim) := do
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (simStep caller))
    p).run cache
  let resolved ← resolveClaimsPhase caller res
  let keys := resolved.2.reverse.map Prod.fst
  return res.1.map fun c => ⟨keys.idxOf c.message, c.signature⟩

private theorem isQueryBounded_runSim_then_resolve (caller : ℕ × List Bool)
    {p : FunctionOracleComp Bool (List Claim)} {q m : ℕ}
    (hq : ProbOracleComp.IsQueryBounded p q)
    (hm : ∀ claims ∈ OracleComp.support p, claims.length ≤ m) :
    ∀ cache : SimCache, ProbOracleComp.IsQueryBounded (omufToOMRSAFrom caller p cache) (q + m) := by
  induction hq with
  | pure claims q =>
    intro cache
    have hcl : claims.length ≤ m := hm claims (by simp)
    simp only [omufToOMRSAFrom, OracleComp.interpret_pure, StateT.run_pure, pure_bind]
    have hres : ProbOracleComp.IsQueryBounded (resolveClaimsPhase caller (claims, cache)) m :=
      (isQueryBounded_resolveClaimsPhase caller claims.length (claims, cache)).mono hcl
    exact (hres.bind fun _ => .pure _ 0).mono (Nat.le_add_left m q)
  | liftBind req cont q hq ih =>
    intro cache
    have hsub : ∀ a claims, claims ∈ OracleComp.support (cont a) → claims.length ≤ m :=
      fun a claims hc => hm claims (OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨a, by simp, hc⟩)
    cases req with
    | inl k =>
      have heq : omufToOMRSAFrom caller (OracleComp.query (Sum.inl k) >>= cont) cache =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
            omufToOMRSAFrom caller (cont a) cache := by
        dsimp only [omufToOMRSAFrom]
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        dsimp only [OracleComp.sumHandler]
        rw [StateT.run_bind]
        dsimp only [StateT.run, StateT.lift]
        rw [bind_assoc, bind_assoc]
        simp only [pure_bind]
      rw [heq]
      have h0 : ProbOracleComp.IsQueryBounded
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
            omufToOMRSAFrom caller (cont a) cache) (0 + (q + m)) :=
        (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin k)).bind fun a =>
          ih a (hsub a) cache
      simpa only [Sum.elim_inl, Nat.add_zero, Nat.zero_add] using h0
    | inr op =>
      have heq : omufToOMRSAFrom caller (OracleComp.query (Sum.inr op) >>= cont) cache =
          simStep caller op cache >>= fun res => omufToOMRSAFrom caller (cont res.1) res.2 := by
        dsimp only [omufToOMRSAFrom]
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        dsimp only [OracleComp.sumHandler]
        rw [StateT.run_bind]
        dsimp only [StateT.run]
        rw [bind_assoc]
      rw [heq]
      have h1 : ProbOracleComp.IsQueryBounded
          (simStep caller op cache >>= fun res => omufToOMRSAFrom caller (cont res.1) res.2)
          (1 + (q + m)) :=
        (isQueryBounded_simStep caller op cache).bind fun res => ih res.1 (hsub res.1) res.2
      simpa only [Sum.elim_inr, Nat.add_comm 1, Nat.add_assoc] using h1

/-- Exact query-and-claim-count bound for `omufToOMRSA`: if `A n pkBits` makes at most `q` oracle
queries and returns claim lists of length at most `m`, then `omufToOMRSA A n pkBits` makes at most
`q + m` external queries. -/
theorem isQueryBounded_omufToOMRSA {A : OMUFAdversary} {n : ℕ} {pkBits : List Bool} {q m : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (A n pkBits) q)
    (hm : ∀ claims ∈ OracleComp.support (A n pkBits), claims.length ≤ m) :
    ProbOracleComp.IsQueryBounded (omufToOMRSA A n pkBits) (q + m) :=
  isQueryBounded_runSim_then_resolve (n, pkBits) hq hm []

/-! ### Exact lockstep correspondence between `omufGame` and `omrsaGame` -/

private noncomputable def omrsaSimOracle (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) : PMF (List Bool × SimCache × (List ℕ × ℕ)) :=
  (ProbOracleComp.runWith (omrsaOracle desc)
    (simStep (n, encRSAPublicKey desc.publicKey) q st.1) st.2).map fun x =>
      (x.1.1, x.1.2, x.2)

private def simRel (desc : RSADesc) (st : SimCache × (List ℕ × ℕ)) : Prop :=
  (st.1.map Prod.fst).Nodup ∧
    (∀ e ∈ st.1, ∃ y < desc.modulus, Nat.Coprime y desc.modulus ∧ e.2 = encNat y) ∧
    st.1.reverse.map (fun e => Decoder.nat.decode e.2) = st.2.1

private def reprState (st : SimCache × (List ℕ × ℕ)) : List (List Bool × ℕ) × ℕ :=
  (st.1.map fun e => (e.1, Decoder.nat.decode e.2), st.2.2)

private theorem simStep_preserves_simRel (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) (a : List Bool)
    (st' : SimCache × (List ℕ × ℕ))
    (hst' : (a, st') ∈ (omrsaSimOracle desc n q st).support) :
    simRel desc st' := by
  rcases st with ⟨cache, targets, invCount⟩
  rcases q with ⟨op, arg⟩
  cases op with
  | false =>
    simp only [omrsaSimOracle, simStep, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      omrsaOracle, PMF.map, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hst'
    rcases hst' with ⟨-, rfl, rfl, rfl⟩
    exact hs
  | true =>
    cases hlook : cache.lookup arg with
    | some w =>
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, memoize,
        hlook, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, Function.comp_def,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hst'
      rcases hst' with ⟨-, rfl, rfl, rfl⟩
      exact hs
    | none =>
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, memoize,
        hlook, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, omrsaOracle] at hst'
      supp_cases hst' with ⟨_, ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, -, rfl⟩
      dsimp only [Prod.map_apply, id_eq]
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      have hnotin : arg ∉ cache.map Prod.fst := fun h => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact absurd rfl (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlook e he))
      rw [htake]
      refine ⟨List.nodup_cons.mpr ⟨hnotin, hs.1⟩, fun e he => ?_, ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨y, hyB.1, hyB.2, rfl⟩
        · exact hs.2.1 e he
      · simp only [List.reverse_cons, List.map_append, List.map_singleton, Decoder.nat.decode_enc]
        rw [hs.2.2]

private theorem omrsaSimOracle_commutes (desc : RSADesc) (n : ℕ) (q : Bool × List Bool)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st) :
    (omrsaSimOracle desc n q st).map (fun (a, s') => (a, reprState s')) =
      omufOracle desc q (reprState st) := by
  rcases st with ⟨cache, targets, invCount⟩
  rcases q with ⟨op, arg⟩
  cases op with
  | false =>
    have htake : (signWordAnswer desc arg).take (encRSAPublicKey desc.publicKey).length =
        signWordAnswer desc arg :=
      List.take_of_length_le (length_signWordAnswer_le desc arg)
    simp only [omrsaSimOracle, simStep, Bool.not_false, ↓reduceIte, omrsaOracle, omufOracle,
      reprState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind,
      Prod.map_apply, id_eq, Function.comp_def, htake]
  | true =>
    cases hlook : cache.lookup arg with
    | some w =>
      obtain ⟨y, -, -, rfl⟩ := hs.2.1 (arg, w) (List.mem_of_lookup_eq_some hlook)
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, omufOracle,
        reprState, memoize, List.lookup_map_snd, hlook, Option.map_some, Decoder.nat.decode_enc,
        ProbOracleComp.runWith_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.pure_bind, Function.comp_def]
    | none =>
      simp only [omrsaSimOracle, simStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, memoize,
        hlook, List.lookup_map_snd, Option.map_none, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        omrsaOracle, omufOracle, reprState, PMF.map, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq,
        Function.comp_def]
      refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le
          (length_encNat_le_encRSAPublicKey desc.publicKey (mem_support_sampleUnitResidue hy).1)
      simp only [htake, List.map_cons, Decoder.nat.decode_enc]

private theorem lookup_reverse_idxOf {cache : SimCache} (hnodup : (cache.map Prod.fst).Nodup)
    {m : List Bool} (hm : m ∈ cache.map Prod.fst) :
    (cache.reverse.map fun e => Decoder.nat.decode e.2)[(cache.reverse.map Prod.fst).idxOf m]? =
      (cache.lookup m).map Decoder.nat.decode := by
  have hm' : m ∈ cache.reverse.map Prod.fst := by simpa [List.map_reverse] using hm
  have hltMap := List.idxOf_lt_length_of_mem hm'
  have hlt : (cache.reverse.map Prod.fst).idxOf m < cache.reverse.length := by
    simpa only [List.length_map] using hltMap
  set e := cache.reverse[(cache.reverse.map Prod.fst).idxOf m]
  have he_fst : e.1 = m := by
    have h := List.getElem_idxOf hltMap
    rwa [List.getElem_map] at h
  have he_mem : (m, e.2) ∈ cache := by
    rw [← he_fst]
    exact List.mem_reverse.mp (List.getElem_mem hlt)
  rw [List.getElem?_eq_getElem (by simpa only [List.length_map] using hlt), List.getElem_map,
    (List.lookup_eq_some_iff_mem hnodup).mpr he_mem, Option.map_some]

private theorem omrsaAccept_of_simRel (desc : RSADesc) (claims : List Claim)
    (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st)
    (hdone : ∀ c ∈ claims, ∃ y, (reprState st).1.lookup c.message = some y ∧
      verify desc.publicKey y c.signature = true)
    (hnodup : (claims.map Claim.message).Nodup) (hlt : st.2.2 < claims.length) :
    omrsaAccept desc.publicKey st.2.1 st.2.2
      (claims.map fun c => ⟨(st.1.reverse.map Prod.fst).idxOf c.message, c.signature⟩) = true := by
  have hmem : ∀ c ∈ claims, c.message ∈ st.1.map Prod.fst := fun c hc => by
    obtain ⟨y, hly, -⟩ := hdone c hc
    obtain ⟨w, hlw, -⟩ :=
      Option.map_eq_some_iff.mp (by simpa [reprState, List.lookup_map_snd] using hly)
    exact List.mem_map.mpr ⟨(c.message, w), List.mem_of_lookup_eq_some hlw, rfl⟩
  have hidxNodup :
      ((claims.map Claim.message).map (st.1.reverse.map Prod.fst).idxOf).Nodup :=
    hnodup.map_on fun a ha _ _ h => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact (List.idxOf_inj (by simpa [List.map_reverse] using hmem c hc)).mp h
  simp only [List.map_map, Function.comp_def] at hidxNodup
  simp only [omrsaAccept, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.map_map,
    Function.comp_def, hidxNodup, hlt, and_self, true_and, List.all_map, List.all_eq_true]
  intro c hc
  obtain ⟨y, hly, hver⟩ := hdone c hc
  rw [reprState, List.lookup_map_snd] at hly
  rw [← hs.2.2, lookup_reverse_idxOf hs.1 (hmem c hc), hly]
  exact hver

private theorem resolveClaimsPhase_mono (desc : RSADesc) (n : ℕ) (claims : List Claim)
    (hnodup : (claims.map Claim.message).Nodup)
    (cs : List Claim) (st : SimCache × (List ℕ × ℕ)) (hs : simRel desc st)
    (hdone : ∀ d ∈ claims, d ∈ cs ∨
      ∃ y, (reprState st).1.lookup d.message = some y ∧ verify desc.publicKey y d.signature = true)
    (hlt : st.2.2 < claims.length) :
    ((omufVerifyClaims desc cs (reprState st).1).map Prod.fst) true ≤
      ((ProbOracleComp.runWith (omrsaOracle desc)
        (resolveClaimsPhase (n, encRSAPublicKey desc.publicKey) (cs, st.1)) st.2).map
        fun ((_, c'), (t', inv')) =>
          omrsaAccept desc.publicKey t' inv'
            (claims.map fun c => ⟨(c'.reverse.map Prod.fst).idxOf c.message, c.signature⟩))
      true := by
  let post : (List Claim × SimCache) × (List ℕ × ℕ) → Bool := fun ((_, c'), (t', inv')) =>
    omrsaAccept desc.publicKey t' inv'
      (claims.map fun d => ⟨(c'.reverse.map Prod.fst).idxOf d.message, d.signature⟩)
  let run (qs : List Claim) (s : SimCache × (List ℕ × ℕ)) :=
    (ProbOracleComp.runWith (omrsaOracle desc)
      (resolveClaimsPhase (n, encRSAPublicKey desc.publicKey) (qs, s.1)) s.2).map post
  change _ ≤ (run cs st) true
  induction cs generalizing st with
  | nil =>
    have hoa := omrsaAccept_of_simRel desc claims st hs
      (fun d hd => (hdone d hd).resolve_left List.not_mem_nil) hnodup hlt
    simp only [run, resolveClaimsPhase, List.length_nil, OracleComp.iterate_zero,
      ProbOracleComp.runWith_pure, omufVerifyClaims, PMF.map, PMF.pure_bind, PMF.pure_apply,
      Function.comp_def, post, hoa, ↓reduceIte, le_refl]
  | cons c cs ih =>
    have hcomm := omrsaSimOracle_commutes desc n (true, c.message) st hs
    have hL := congrArg (PMF.bind · fun x : List Bool × List (List Bool × ℕ) × ℕ =>
      (omufVerifyClaims desc cs x.2.1).map fun rest =>
        verify desc.publicKey (Decoder.nat.decode x.1) c.signature && rest.1) hcomm
    have hR : run (c :: cs) st =
        (omrsaSimOracle desc n (true, c.message) st).bind fun x => run cs x.2 := by
      simp [run, resolveClaimsPhase, omrsaSimOracle, resolveStep, OracleComp.iterate_succ_bind,
        ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
    dsimp only [omufOracle] at hL
    simp only [PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      Decoder.nat.decode_enc] at hL
    rw [hR]
    simp only [omufVerifyClaims, PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    rw [← hL]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨a, st'⟩ hst' => ?_
    have hs' := simStep_preserves_simRel desc n (true, c.message) st hs a st' hst'
    have hsupp : (a, reprState st') ∈ (omufOracle desc (true, c.message) (reprState st)).support :=
      hcomm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, st'), hst', rfl⟩
    simp only [omufOracle] at hsupp
    supp_cases hsupp with ⟨⟨y, c₁⟩, hyc, hEq⟩
    obtain ⟨rfl, hc₁, hinv⟩ : a = encNat y ∧ (reprState st').1 = c₁ ∧ st'.2.2 = st.2.2 := by
      simpa [reprState, Prod.ext_iff, eq_comm] using hEq
    have ⟨hlk_c, hlk_mono, _⟩ :=
      RandomOracle.mem_support_memoize_lookup (fun _ => sampleUnitResidue desc) c.message hyc
    dsimp only
    rw [Decoder.nat.decode_enc]
    cases hver : verify desc.publicKey y c.signature with
    | false =>
      simp only [Bool.false_and, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        zero_le]
    | true =>
      have hdone' : ∀ d ∈ claims, d ∈ cs ∨
          ∃ z, (reprState st').1.lookup d.message = some z ∧
            verify desc.publicKey z d.signature = true := fun d hd =>
        (hdone d hd).elim
          (fun hdc => (List.mem_cons.mp hdc).elim
            (fun h => Or.inr ⟨y, h ▸ hc₁.symm ▸ hlk_c, h ▸ hver⟩) Or.inl)
          (fun ⟨z, hz, hv⟩ => Or.inr ⟨z, hc₁.symm ▸ hlk_mono d.message z hz, hv⟩)
      simp only [Bool.true_and]
      exact ih st' hs' hdone' (hinv.symm ▸ hlt)

private theorem omufExperiment_le_omrsaExperiment (desc : RSADesc) (A : OMUFAdversary) (n : ℕ) :
    (omufExperiment desc A n) true ≤ (omrsaExperiment desc (omufToOMRSA A) n) true := by
  let pkBits := encRSAPublicKey desc.publicKey
  let mu := ProbOracleComp.runWith (omrsaSimOracle desc n) (A n pkBits) ([], ([], 0))
  have hsim0 : simRel desc ([], ([], 0)) :=
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
  have hmap := ProbOracleComp.runWith_map_state_of_invariant (omrsaSimOracle desc n)
    (omufOracle desc) reprState (simRel desc) (simStep_preserves_simRel desc n)
    (omrsaSimOracle_commutes desc n) (A n pkBits) ([], ([], 0)) hsim0
  have hPhase1 : ProbOracleComp.runWith (omrsaOracle desc) (runSimPhase A (n, pkBits)) ([], 0) =
      mu.map fun (a, b, c) => ((a, b), c) :=
    ProbOracleComp.runWith_run_interpret _ _ (A n pkBits) [] ([], 0)
  simp only [omufExperiment, omrsaExperiment, omufToOMRSA, Probability.PMF.monad_bind_eq_bind,
    ProbOracleComp.runWith_bind]
  simp only [pkBits, reprState, List.map_nil] at hmap hPhase1
  rw [← hmap, hPhase1, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine Probability.PMF.bind_apply_mono_on_support mu true fun ⟨claims, st⟩ hst => ?_
  have hs : simRel desc st :=
    ProbOracleComp.runWith_invariant (omrsaSimOracle desc n) (simRel desc)
      (simStep_preserves_simRel desc n) (A n pkBits) ([], ([], 0)) hsim0 claims st hst
  dsimp only [Function.comp_def]
  simp only [ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
  split_ifs with hcond
  · exact resolveClaimsPhase_mono desc n claims hcond.1 claims st hs (fun _ hc => Or.inl hc) hcond.2
  · simp

/-- **Per-parameter one-more security reduction bound:** at every security parameter `n`, the
success probability of `A` in `omufGame` is at most that of `omufToOMRSA A` in `omrsaGame`. -/
theorem succProbability_omufGame_le (gen : RSAGen) (A : OMUFAdversary) (n : ℕ) :
    Game.succProbability (omufGame gen A n) ≤
      Game.succProbability (omrsaGame gen (omufToOMRSA A) n) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  exact Probability.PMF.bind_apply_mono_on_support (gen n) true fun desc _ =>
    omufExperiment_le_omrsaExperiment desc A n

/-- Chosen-target one-more RSA inversion hardness (`OMRSAHard`) implies adaptive one-more
unforgeability (`OMUFSecure`) of FDH Chaum blind RSA in the random oracle model. -/
theorem OMRSAHard.omufSecure {gen : RSAGen} (h : OMRSAHard gen) : OMUFSecure gen :=
  fun A hA =>
    negligible_of_le (h (omufToOMRSA A) (isOraclePPT_omufToOMRSA hA))
      (succProbability_omufGame_le gen A)

end Cslib.Crypto.ChaumBlindRSA
