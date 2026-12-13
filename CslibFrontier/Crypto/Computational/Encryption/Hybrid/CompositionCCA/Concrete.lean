/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Conditional concrete KEM–DEM CCA transfer step, query bounds, and necessity breaks

This module lifts the KEM–DEM adaptive CCA reductions of
`CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA` into
`Cslib.Crypto.Game.IndistinguishableWithin`, certifies query-count preservation on the hybrid
reductions, and proves exact `= 1` necessity separations when either the KEM leaks or the DEM is
malleable.

## Scope and limitations of the transfer step

1. **Conditional concrete transfer step (`#4088`, `#5285`):**
   `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin_of_reduction_le` takes caller-supplied
   resource maps `(mapKEM, mapDEM)` together with explicit reduction-admissibility hypotheses
   (`hwithinKEM`, `hwithinDEM`); it is not a self-contained concrete security theorem.
2. **Step toward `[BonehShoup2023]`, Exercise 12.5(a) (`#5293`):** like `hybrid_indcca2On`, the
   underlying KEM experiments (`kemCCARealGame` / `kemCCAIdealGame`) pass `(pk, (k, ct))` to the
   distinguisher, whereas Exercise 12.5(a) (p. 513) gives the distinguisher only `(k, ct)`.
3. **Resource instantiation caveat (`#5285`):** any concrete computational predicate supplied for
   `WithinHybrid`, `WithinKEM`, or `WithinDEM` in `Game.IndistinguishableWithin` must bound machine
   or circuit description size in addition to running time.

## Main definitions

* `Cslib.Crypto.Encryption.xorSymmetricCipher`: exact `n`-bit deterministic XOR one-time-pad
  `SymmetricCipher` (malleable under bitwise complement).
* `Cslib.Crypto.Encryption.leakyKEMBreakAdversary`: `0`-query strict-PPT CCA2 adversary breaking
  hybrid encryption for any `E : SymmetricCipher` when `encaps` leaks `k` directly in `ctK`.

## Main results

* `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin_of_reduction_le`: conditional concrete
  `2 * εKEM + εDEM` transfer step given caller-supplied reduction admissibility `(hwithinKEM,
  hwithinDEM)`.
* `Cslib.Crypto.Encryption.isQueryBounded_hybridToKEMCCAHiddenBit`,
  `Cslib.Crypto.Encryption.isQueryBounded_hybridToOneTimeCCAAdversary`: pointwise-in-`n` external
  query-preservation certificates (`q₁ + q₂` and `q₁ + 1 + q₂`).
* `Cslib.Crypto.Encryption.xorSymmetricCipher_keyGen`,
  `Cslib.Crypto.Encryption.xorSymmetricCipher_encrypt`,
  `Cslib.Crypto.Encryption.xorSymmetricCipher_decrypt`,
  `Cslib.Crypto.Encryption.xorSymmetricCipher_ctSpace`,
  `Cslib.Crypto.Encryption.xorSymmetricCipher_ciphertextLengthLE`: `@[simp]` field equations and
  exact `n`-bit ciphertext-length bound for `xorSymmetricCipher`.
* `Cslib.Crypto.Encryption.isPPT_leakyKEMBreakAdversary`,
  `Cslib.Crypto.Encryption.isQueryBounded_leakyKEMBreakAdversary`,
  `Cslib.Crypto.Encryption.advantage_hybridCCA_leakyKEM_eq_one`: uniform strict-PPT and `0`-query
  certificates plus exact `= 1` leaky-KEM break paired with an arbitrary `E : SymmetricCipher`.
* `Cslib.Crypto.Encryption.advantage_hybridCCA_malleableDEM_eq_one`: exact `= 1` hybrid CCA break
  via `Cslib.Crypto.Encryption.maulAdversary` when any correct KEM is paired with
  `xorSymmetricCipher`.
* `Cslib.Crypto.Encryption.advantage_ccaOneTimeGame_xorSymmetricCipher_eq_one`: exact `= 1`
  one-time symmetric CCA break for `xorSymmetricCipher` via
  `Cslib.Crypto.SymmetricCipher.maulCCAAdversary`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 12.5(a), p. 513.
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Conditional concrete KEM–DEM CCA transfer step -/

/-- **Conditional concrete KEM–DEM adaptive CCA transfer step**: given caller-supplied resource
predicates `(WithinHybrid, WithinKEM, WithinDEM)`, budget maps `(mapKEM, mapDEM)`, and explicit
reduction-admissibility hypotheses `(hwithinKEM, hwithinDEM)`, concrete `εKEM` security of
`kemCCARealGame` vs `kemCCAIdealGame` and `εDEM` one-time CCA security of `E` yield
`2 * εKEM n (mapKEM n r) + εDEM n (mapDEM n r)` hybrid indistinguishability.

Limitations:
1. Conditional transfer step taking constructed-reduction admissibility `(hwithinKEM, hwithinDEM)`
   (`#4088`, `#5285`), not a self-contained concrete security theorem.
2. Step toward `[BonehShoup2023]`, Exercise 12.5(a) (p. 513), not the cited result, because
   `kemCCARealGame` / `kemCCAIdealGame` expose `pk` to the distinguisher (`#5293`).
3. Concrete computational instantiations of `Game.IndistinguishableWithin` must bound machine or
   circuit description size in addition to steps (`#5285`). -/
theorem hybridCCA_indistinguishableWithin_of_reduction_le {HybridRes KEMRes DEMRes : Type*}
    (E : SymmetricCipher) {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ}
    {F : ℕ → List Bool → List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {decBound symBound : ℕ → List Bool → ℕ} {ctBound : ℕ → ℕ}
    {WithinHybrid : ℕ → HybridRes → WordCCA2Adversary → Prop}
    {WithinKEM : ℕ → KEMRes → OracleDistinguisher → Prop}
    {WithinDEM : ℕ → DEMRes → CCAAdversary → Prop}
    {εKEM : ℕ → KEMRes → ℝ≥0} {εDEM : ℕ → DEMRes → ℝ≥0}
    (mapKEM : ℕ → HybridRes → KEMRes) (mapDEM : ℕ → HybridRes → DEMRes)
    (hkem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps B n))
      WithinKEM εKEM)
    (hdem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B false n))
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B true n)) WithinDEM εDEM)
    (hwithinKEM : ∀ n r A, WithinHybrid n r A →
      WithinKEM n (mapKEM n r) (hybridToKEMCCAHiddenBit E ctSpace F decBound A))
    (hwithinDEM : ∀ n r A, WithinHybrid n r A →
      WithinDEM n (mapDEM n r) (hybridToOneTimeCCAAdversary E ctSpace keyGen
        (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
        (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound A))
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hdec : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ n, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) A false n))
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) A true n))
      WithinHybrid (fun n r => 2 * εKEM n (mapKEM n r) + εDEM n (mapDEM n r)) := by
  intro n r adversary hw
  have hmain := advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound
    adversary n (hlaw n) (hcorrect n) (hdec n)
  dsimp only at hmain
  rw [eval_hybridDEMGame E ctSpace keyGen
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
      (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound adversary false n (hct n)
      (hsym n),
    eval_hybridDEMGame E ctSpace keyGen
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
      (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound adversary true n (hct n)
      (hsym n)] at hmain
  have hk := hkem n (mapKEM n r) _ (hwithinKEM n r adversary hw)
  have hd := hdem n (mapDEM n r) _ (hwithinDEM n r adversary hw)
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num)) hd)

/-! ### External query-count preservation on the hybrid reductions -/

private theorem isQueryBounded_hybridKEMCCAHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (key ctK : List Bool)
    (request : Unit × List Bool) :
    (hybridKEMCCAHandler E ctSpace F decBound n key ctK request).IsQueryBounded 1 := by
  unfold hybridKEMCCAHandler
  split_ifs <;> first
    | exact .pure _ 1
    | exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

private theorem isQueryBounded_hybridKEMCCAContinuation (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (bit : Bool)
    (n q₁ q₂ : ℕ) (pk key ctK : List Bool)
    (hchoose : (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    (hybridKEMCCAContinuation E ctSpace F decBound adversary bit n pk key ctK).IsQueryBounded
      (q₁ + q₂) := by
  unfold hybridKEMCCAContinuation
  refine (ProbOracleComp.IsQueryBounded.simulate
    (isQueryBounded_hybridKEMCCAHandler E ctSpace F decBound n key ctK) hchoose).bind
      fun choice => ?_
  split
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.IsQueryBounded.simulate (fun req => by
        split_ifs <;> first
          | exact .pure _ 1
          | exact isQueryBounded_hybridKEMCCAHandler E ctSpace F decBound n key ctK req)
        (hguess _ _)
  · exact .pure false q₂

/-- `hybridToKEMCCAHiddenBit` uses at most `q₁ + q₂` external KEM decapsulation queries on
`input` at parameter `n` when `adversary.choose n (undelimit input)` makes at most `q₁` queries
and `adversary.guess n` makes at most `q₂` queries. -/
theorem isQueryBounded_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decBound : ℕ → List Bool → ℕ) {adversary : WordCCA2Adversary}
    (n : ℕ) (input : List Bool) {q₁ q₂ : ℕ}
    (hchoose : (adversary.choose n (undelimit input)).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary n input).IsQueryBounded
      (q₁ + q₂) :=
  ProbOracleComp.isCostBounded_sample_bind fun bit =>
    (isQueryBounded_hybridKEMCCAContinuation E ctSpace F decBound adversary bit n
      q₁ q₂ _ _ _ hchoose hguess).bind_pure

private theorem isQueryBounded_hybridDEMHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (sk ctK : List Bool)
    (request : Unit × List Bool) :
    (hybridDEMHandler E ctSpace decaps decBound n sk ctK request).IsQueryBounded 1 := by
  unfold hybridDEMHandler
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- `hybridToOneTimeCCAAdversary` uses at most `q₁ + 1 + q₂` external oracle queries (`q₁` Phase-1
decryption queries on any `keys` supported by `keyGen n`, `1` challenge encryption query, and
`q₂` Phase-2 decryption queries) at parameter `n`. -/
theorem isQueryBounded_hybridToOneTimeCCAAdversary (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : WordCCA2Adversary} (n : ℕ) (aux : List Bool) {q₁ q₂ : ℕ}
    (hchoose : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      (adversary.choose n keys.1).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound
      adversary n aux).IsQueryBounded (q₁ + 1 + q₂) := by
  unfold hybridToOneTimeCCAAdversary hybridDEMContinuation
  rw [show q₁ + 1 + q₂ = 0 + (q₁ + (q₂ + 1)) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind_on_support fun keys hk =>
    ProbOracleComp.isCostBounded_sample_bind fun enc => ?_
  rw [ProbOracleComp.support_sample] at hk
  refine (ProbOracleComp.IsQueryBounded.simulate
    (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 enc.2)
    (hchoose keys hk)).bind fun choice => ?_
  split
  · exact ProbOracleComp.isCostBounded_query_map_bind fun _ =>
      ProbOracleComp.IsQueryBounded.simulate
        (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 enc.2) (hguess _ _)
  · exact .pure false _

/-! ### Concrete cipher and exact `= 1` necessity separations -/

/-- Exact `n`-bit deterministic XOR one-time-pad `SymmetricCipher` with ciphertext space
`{ct | ct.length == n}`. -/
noncomputable def xorSymmetricCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt := otpWordEncrypt
  decrypt n k ct := if ct.length == n then some (otpWordDecrypt n k ct) else none
  ctSpace n ct := ct.length == n
  keyGen_ppt := ComputableInPolyTime.sampleList ComputableInPolyTime.id'
  encrypt_ppt := isPPTOn_otpWordEncrypt
  decrypt_polyTime := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      if p.2.2.length == p.1 then some (otpWordDecrypt p.1 p.2.1 p.2.2) else none) _ _
    polytime
  decrypt_encrypt n k _ msg hm ct hct := by
    supp_cases hct [otpWordEncrypt, otpKeyWordEncrypt]
    simp [BitString.length_listXor, otpWordDecrypt_otpWordEncrypt k hm]
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp_all

/-- Key generation for `xorSymmetricCipher` samples a uniform `n`-bit key `BitString.sampleList n`.
-/
@[simp] theorem xorSymmetricCipher_keyGen (n : ℕ) :
    xorSymmetricCipher.keyGen n = BitString.sampleList n := by rfl

/-- Encryption for `xorSymmetricCipher` deterministically XORs the key and message to length `n`. -/
@[simp] theorem xorSymmetricCipher_encrypt (n : ℕ) (k msg : List Bool) :
    xorSymmetricCipher.encrypt n k msg = pure (BitString.listXor n [k, msg]) := by rfl

/-- Decryption for `xorSymmetricCipher` checks `ct.length == n` and XORs `k` and `ct`. -/
@[simp] theorem xorSymmetricCipher_decrypt (n : ℕ) (k ct : List Bool) :
    xorSymmetricCipher.decrypt n k ct =
      if ct.length == n then some (BitString.listXor n [k, ct]) else none := by rfl

/-- Ciphertext space membership for `xorSymmetricCipher` holds iff `ct.length == n`. -/
@[simp] theorem xorSymmetricCipher_ctSpace (n : ℕ) (ct : List Bool) :
    xorSymmetricCipher.ctSpace n ct = (ct.length == n) := by rfl

/-- Every ciphertext emitted by `xorSymmetricCipher.encrypt n` has exact length `n`. -/
theorem xorSymmetricCipher_ciphertextLengthLE (n : ℕ) :
    xorSymmetricCipher.CiphertextLengthLE n n := by
  intro k _ _ _ ct hct
  supp_cases hct [xorSymmetricCipher_encrypt]
  simp [BitString.length_listXor]

/-- **Leaky-KEM `0`-query CCA adversary** for an arbitrary `E : SymmetricCipher`: reads the leaked
symmetric key directly from `undelimit ct` and decrypts `dropDelimited ct` under `E.decrypt`. -/
def leakyKEMBreakAdversary (E : SymmetricCipher) : WordCCA2Adversary where
  choose n _ := pure { msg₀ := List.replicate n false, msg₁ := List.replicate n true, state := [] }
  guess n _ ct :=
    pure (E.decrypt n (undelimit ct) (dropDelimited ct) == some (List.replicate n true))

/-- `leakyKEMBreakAdversary E` is uniformly strict oracle PPT for every `E : SymmetricCipher`. -/
theorem isPPT_leakyKEMBreakAdversary (E : SymmetricCipher) :
    (leakyKEMBreakAdversary E).IsPPT where
  choose := by
    change IsOraclePPT (Operation := Unit) (encChoiceOut encBits)
      (fun n _ => pure
        { msg₀ := List.replicate n false, msg₁ := List.replicate n true, state := [] })
    ppt
  guess := by
    have hp1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1)
        encGuessInput encUnary := ComputableInPolyTime.fst _ _
    have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        encGuessInput encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hdec : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        E.decrypt p.1 (undelimit p.2.2) (dropDelimited p.2.2))
        encGuessInput (encSilentOption encBits) :=
      E.decrypt_polyTime.comp (hp1.prod ((ComputableInPolyTime.undelimit.comp hct).prod
        (ComputableInPolyTime.dropDelimited.comp hct)))
    have htarget : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        (some (List.replicate p.1 true) : Option (List Bool)))
        encGuessInput (encSilentOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp
        ((ComputableInPolyTime.bitsReplicate true).comp hp1)
    have hcmp : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        E.decrypt p.1 (undelimit p.2.2) (dropDelimited p.2.2) == some (List.replicate p.1 true))
        encGuessInput encBool :=
      ((hdec.encoding_comp).beq (htarget.encoding_comp)).of_enc_eq fun x =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by
          cases E.decrypt x.1 (undelimit x.2.2) (dropDelimited x.2.2) <;>
            simp [encSilentOption, encOption, encBits_apply]))
    exact hcmp.isOraclePPTOn

/-- `leakyKEMBreakAdversary E` makes `0` queries in both phases. -/
theorem isQueryBounded_leakyKEMBreakAdversary (E : SymmetricCipher) :
    (leakyKEMBreakAdversary E).IsQueryBounded (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- For an arbitrary `E : SymmetricCipher`, pairing `E` with a leaky KEM whose encapsulation outputs
`(k, k)` gives `leakyKEMBreakAdversary E` exact distinguishing advantage `1` whenever `1 ≤ n`. -/
theorem advantage_hybridCCA_leakyKEM_eq_one (E : SymmetricCipher) {n : ℕ} (hn : 1 ≤ n)
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool)) :
    let keyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])
    let encaps : ℕ → List Bool → ProbComp (List Bool × List Bool) := fun n _ => do
      let k ← E.keyGen n
      return (k, k)
    Game.advantage
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps E.encrypt)
        (hybridDecrypt ctSpace decaps E.decrypt)
        (leakyKEMBreakAdversary E) false n))
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps E.encrypt)
        (hybridDecrypt ctSpace decaps E.decrypt)
        (leakyKEMBreakAdversary E) true n)) = 1 := by
  have hcmp : (some (List.replicate n false) == some (List.replicate n true)) = false := by
    cases n with
    | zero => omega
    | succ m => simp [List.replicate_succ]
  have hside (bit : Bool) :
      ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits
        (fun _ => pure ([], []))
        (hybridEncrypt (fun n _ => E.keyGen n >>= fun k => pure (k, k)) E.encrypt)
        (hybridDecrypt ctSpace decaps E.decrypt)
        (leakyKEMBreakAdversary E) bit n) = PMF.pure bit := by
    have hchoose : ∀ pk, (leakyKEMBreakAdversary E).choose n pk =
        pure { msg₀ := List.replicate n false, msg₁ := List.replicate n true, state := [] } :=
      fun _ => rfl
    have hguess : ∀ state ct, (leakyKEMBreakAdversary E).guess n state ct =
        pure (E.decrypt n (undelimit ct) (dropDelimited ct) ==
          some (List.replicate n true)) := fun _ _ => rfl
    simp only [cca2GameOn, hybridEncrypt, hchoose, hguess, OracleComp.interpret_pure,
      StateT.run_pure, List.length_replicate,
      beq_self_eq_true, Bool.and_true, ↓reduceIte, undelimit_delimit_append,
      dropDelimited_delimit_append, encProd_apply, encBits_apply, pmf_norm,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
      PMF.bind_eq_pure_of_forall_mem_support fun ctD hctD => ?_
    have hmsgLen : (if bit then List.replicate n true else List.replicate n false).length = n := by
      cases bit <;> simp
    rw [E.decrypt_encrypt n k hk _ hmsgLen ctD hctD]
    cases bit <;> simp [hcmp]
  dsimp only
  rw [hside false, hside true, Game.advantage_pure_of_ne Bool.false_ne_true]

private theorem map_not_ne_self {w : List Bool} (hw : 1 ≤ w.length) :
    w.map (!·) ≠ w := by
  intro h
  have h0 := congrArg List.head? h
  cases w with
  | nil => simp at hw
  | cons b _ => cases b <;> simp at h0

private theorem listXor_map_not_eq {n : ℕ} (k : List Bool) {m : List Bool} (hm : m.length = n) :
    BitString.listXor n [k, (BitString.listXor n [k, m]).map (!·)] = m.map (!·) := by
  refine List.ext_getElem (by simp [BitString.length_listXor, hm]) fun i hi _ => ?_
  have hin : i < n := by simpa [BitString.length_listXor] using hi
  have hct_len : (BitString.listXor n [k, m]).length = n := BitString.length_listXor n [k, m]
  have hi_m : i < m.length := hm.symm ▸ hin
  have hct_get : (BitString.listXor n [k, m])[i]? = some (BitString.listXor n [k, m])[i] :=
    List.getElem?_eq_getElem (hct_len.symm ▸ hin)
  have hmap_get : ((BitString.listXor n [k, m]).map (!·))[i]? =
      some !(BitString.listXor n [k, m])[i] := by
    rw [List.getElem?_map, hct_get]
    rfl
  have hm_get : m[i]? = some m[i] := List.getElem?_eq_getElem hi_m
  have h1 := BitString.getD_listXor_pair n k ((BitString.listXor n [k, m]).map (!·)) i hin
  have h2 := BitString.getD_listXor_pair n k m i hin
  simp only [List.getD_eq_getElem?_getD] at h1 h2
  rw [List.getElem?_eq_getElem hi, Option.getD_some, hmap_get, Option.getD_some] at h1
  rw [hct_get, Option.getD_some, hm_get, Option.getD_some] at h2
  rw [List.getElem_map, h1, h2]
  cases k[i]?.getD false <;> cases m[i] <;> rfl

private theorem xorCipher_maul_map_not {n : ℕ} (hn : 1 ≤ n) (k : List Bool) (bit : Bool)
    (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (xorSymmetricCipher.encrypt n k (List.replicate n bit))).support) :
    ct.map (!·) ≠ ct ∧
      xorSymmetricCipher.decrypt n k (ct.map (!·)) = some (List.replicate n (!bit)) := by
  supp_cases hct [xorSymmetricCipher_encrypt]
  refine ⟨map_not_ne_self (by simp [BitString.length_listXor, hn]), ?_⟩
  simp [xorSymmetricCipher_decrypt, BitString.length_listXor,
    listXor_map_not_eq k (List.length_replicate (n := n) (a := bit)), List.map_replicate]

/-- **Malleable-DEM exact `= 1` CCA break for any correct KEM:** whenever `keyGen` and `encaps`
are supported, `decaps` recovers `k`, and `ctSpace` accepts `ctK`, pairing that KEM with
`xorSymmetricCipher` gives the bitwise-complement `maulAdversary` exact distinguishing advantage
`1` at every `1 ≤ n`. -/
theorem advantage_hybridCCA_malleableDEM_eq_one {n : ℕ} (hn : 1 ≤ n)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hctSpace : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, ctSpace n kc.2 = true) :
    Game.advantage
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt)
        (maulAdversary (fun n _ => List.replicate n false) (fun n _ => List.replicate n true)
          (fun _ _ ct => encProd encBits encBits (undelimit ct, (dropDelimited ct).map (!·)))
          (fun n _ => encSilentOption encBits (some (List.replicate n false))))
        false n))
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt)
        (maulAdversary (fun n _ => List.replicate n false) (fun n _ => List.replicate n true)
          (fun _ _ ct => encProd encBits encBits (undelimit ct, (dropDelimited ct).map (!·)))
          (fun n _ => encSilentOption encBits (some (List.replicate n false))))
        true n)) = 1 := by
  refine advantage_cca2GameOn_maulAdversary (fun _ _ => by simp) fun bit keys hk ct hct => ?_
  supp_cases hct [hybridEncrypt] with ⟨_, ⟨kc, hkc, rfl⟩, ctD, hctD, rfl⟩
  have hbit : (if bit then List.replicate n true else List.replicate n false) =
      List.replicate n bit := by cases bit <;> rfl
  rw [hbit] at hctD
  obtain ⟨hneD, hdecD⟩ := xorCipher_maul_map_not hn (F n kc.1) bit ctD hctD
  refine ⟨?_, ?_⟩
  · intro heq
    have hd := congrArg dropDelimited heq
    simp only [encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append] at hd
    exact hneD hd
  · have hhyb : hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
        xorSymmetricCipher.decrypt n keys.2
        (encProd encBits encBits (kc.2, ctD.map (!·))) =
        some (List.replicate n (!bit)) := by
      simp [-xorSymmetricCipher_decrypt, hybridDecrypt, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, hctSpace keys hk kc hkc,
        hcorrect keys hk kc hkc, hdecD]
    simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
    rw [hhyb, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq]
    cases bit
    · simp only [Bool.not_false, Bool.false_eq_true, iff_false]
      intro heq
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact absurd (congrArg List.head? heq) (by simp [List.replicate_succ])
    · simp

/-- `xorSymmetricCipher` fails `ccaOneTimeGame` with exact advantage `1` at every `1 ≤ n` against
bitwise-complement `SymmetricCipher.maulCCAAdversary`. -/
theorem advantage_ccaOneTimeGame_xorSymmetricCipher_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame
        (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map (!·)) false id) false n))
      (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame
        (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map (!·)) false id) true n)) = 1 := by
  have hside (bit : Bool) :=
    SymmetricCipher.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure xorSymmetricCipher
      (maul := fun _ ct => ct.map (!·)) false bit id (Or.inr hn)
      (xorSymmetricCipher_ciphertextLengthLE n) fun k _ ct hct' => by
        simpa using xorCipher_maul_map_not hn k bit ct hct'
  rw [hside false, hside true, Game.advantage_pure_of_ne Bool.false_ne_true]

end Cslib.Crypto.Encryption
