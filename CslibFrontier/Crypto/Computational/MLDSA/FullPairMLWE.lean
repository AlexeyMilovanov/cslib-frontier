/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.SecretExpansionLaw
public import CslibFrontier.Crypto.Computational.MLDSA.PublicPairSigning
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMatrix
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# The short-secret key switch after separating FIPS secret expansion

The private view of Algorithm 6 takes its 66-byte secret-expansion inputs from a separate
SHAKE256 stream. The public-pair signer and its quantum forger keep the ambient streams.
The reduction installs the decision-MLWE matrix at the public FIPS seed before running them.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204
open Cslib.Probability

/-- Private key-generation view with the 66-byte (528-bit) inputs of Algorithm 33 supplied by
`secret`. Algorithm 6's 34-byte seed-expansion input and its public-key hash still use `H`.

Caution: this splitter routes solely by bit length (`x.length = 528`). It is safe only for key
generation (`fullPairExperiment`); do not apply it to signing or verification, where pure-mode
`representativeInput tr (formatMessage [] [])` (for 64-byte `tr`) and Algorithm 34's
`Xofs.expandMask` (`ExpandMask`) queries are also 66 bytes (528 bits). -/
@[expose] def Xofs.withExpandSStream (H secret : Xofs) : Xofs :=
  {H with h256 := {
    read x n := if x.length = 528 then secret.h256.read x n else H.h256.read x n
    length_read x n := by split <;> exact ExtendableOutput.length_read _ _ _
    take_read x m n h := by
      by_cases same : x.length = 528 <;> simp only [same, ↓reduceIte]
      · exact secret.h256.take_read x h
      · exact H.h256.take_read x h }}

/-- Routing 528-bit SHAKE256 inputs to `G` leaves the 272-bit key-seed expansion unchanged. -/
theorem Xofs.expandKeySeed_withExpandSStream (H G : Xofs) (s : Level) (seed : FixedBytes 32) :
    (H.withExpandSStream G).expandKeySeed s seed = H.expandKeySeed s seed := by
  simp [Xofs.expandKeySeed, Xofs.withExpandSStream, length_keySeedInput]

/-- Routing 528-bit SHAKE256 inputs to `G` makes `expandS` read entirely from `G`. -/
theorem Xofs.expandS_withExpandSStream (H G : Xofs) (s : Level) (rho : List Byte)
    (hr : rho.length = 64) :
    (H.withExpandSStream G).expandS s rho = G.expandS s rho := by
  obtain ⟨r, rfl⟩ := FixedBytes.exists_toList hr
  have agree (i : ℕ) :
      (H.withExpandSStream G).secretPoly s r.toList i = G.secretPoly s r.toList i := by
    simp only [Xofs.secretPoly, ExtendableOutput.readBytes, Xofs.withExpandSStream,
      length_nonceInput_bits, ↓reduceIte]
  simp only [Xofs.expandS, agree]

/-- Post-key-generation game continuation taking the raw XOFs, public seed, and unrounded pair. -/
abbrev PostKey (s : Level) := Xofs → FixedBytes 32 → MLDSA.PublicKey s.params → Game

/-- Run `run` on the full public pair `(A, A s₁ + s₂)` when both matrix and secret expansion
succeed, returning `false` on either setup failure. -/
@[expose] noncomputable def observePair {s : Level} (matrix : Option (PublicMatrix s))
    (vectors : Option ((Fin s.params.ℓ → Poly) × (Fin s.params.k → Poly)))
    (run : MLDSA.PublicKey s.params → Game) : Game :=
  ((do let A ← matrix
       let (x, e) ← vectors
       return run ⟨A, ModuleLWE.sample A x e⟩) : Option Game).getD (PMF.pure false)

private noncomputable def idealShortPair {s : Level} (matrix : Option (PublicMatrix s))
    (run : MLDSA.PublicKey s.params → Game) : Game :=
  (MatrixOracle.shortVectorLaw s s.params.ℓ).bind fun x =>
    (MatrixOracle.shortVectorLaw s s.params.k).bind fun e =>
      observePair matrix (some (x, e)) run

/-- Run the given game when Algorithm 33 succeeds on fresh 481-byte rows for both short
vectors. This reproduces secret expansion's finite rejection cap in the pair test. -/
@[expose]
noncomputable def withSecretExpansionSuccess (s : Level) (g : Game) : Game :=
  (PMF.uniformOfFintype (Fin s.params.ℓ → FixedBytes 481)).bind fun x =>
    (PMF.uniformOfFintype (Fin s.params.k → FixedBytes 481)).bind fun y =>
      if (secretVectors s (x, y)).isSome then g else PMF.pure false

/-- Dropping an independent secret-expansion failure can only increase a game's success. -/
theorem withSecretExpansionSuccess_le (s : Level) (g : Game) :
    withSecretExpansionSuccess s g true ≤ g true := by
  unfold withSecretExpansionSuccess
  refine PMF.bind_apply_le_on_support _ fun _ _ => PMF.bind_apply_le_on_support _ fun _ _ => ?_
  split_ifs <;> simp [PMF.pure_apply]

private theorem bind_secretSuccess {α : Type} (p : PMF α) (s : Level) (g : α → Game) :
    (p.bind fun v => withSecretExpansionSuccess s (g v)) =
      withSecretExpansionSuccess s (p.bind g) := by
  unfold withSecretExpansionSuccess
  pmf_swap with _ _
  split_ifs <;> simp

private theorem expandS_observe_eq (s : Level) (base : Xofs) (rho : List Byte)
    (hr : rho.length = 64) {a b : ℕ} (ha : 528 ≤ a) (hb : 481 ≤ b)
    (matrix : Option (PublicMatrix s)) (run : MLDSA.PublicKey s.params → Game) :
    ((base.uniformPrefixes a b).bind fun G => observePair matrix (G.expandS s rho) run) =
      withSecretExpansionSuccess s (idealShortPair matrix run) := by
  obtain ⟨r, rfl⟩ := FixedBytes.exists_toList hr
  let use v := observePair matrix v run
  have eq := congrArg (PMF.bind · use)
    ((uniformPrefixes_secretRows base s r ha hb).trans (uniform_vector_pair s))
  simp only [pmf_norm] at eq
  refine eq.trans ?_
  unfold withSecretExpansionSuccess
  congr 1 with x : 1
  congr 1 with y : 1
  dsimp only [secretVectors]
  split_ifs with h
  · simp only [h, ↓reduceIte, pmf_norm, idealShortPair, use]
  · simp only [h, pmf_norm, use]
    cases matrix <;> rfl

/-- Fresh-digest success with native key generation using an independent secret-expansion stream.
The public-pair signer and the quantum forger share the ambient XOFs. -/
@[expose] noncomputable def QuantumSigningForger.independentExpandSGame (C : QuantumSigningForger)
    (s : Level) (base : Xofs) (a b : ℕ) : Game :=
  (base.uniformPrefixes a b).bind fun H => (base.uniformPrefixes a b).bind fun G =>
    (H.withExpandSStream G).fullPairExperiment s fun rho pk =>
      (C.publicPairSigning s H rho pk).map (·.trial.newDigestWin)

private noncomputable def matrixGame {s : Level} (H : Xofs) (seed : FixedBytes 32)
    (run : PostKey s) : Game :=
  let rho := (H.expandKeySeed s seed).take 32
  idealShortPair (H.expandA s rho) (run H (fun j => rho[j.val]!))

private theorem source_eq_matrixGame (C : QuantumSigningForger) {s : Level} (base : Xofs) {a b : ℕ}
    (ha : 528 ≤ a) (hb : 481 ≤ b) :
    let run := fun H rho pk => (C.publicPairSigning s H rho pk).map (·.trial.newDigestWin)
    C.independentExpandSGame s base a b = withSecretExpansionSuccess s
      ((base.uniformPrefixes a b).bind fun H =>
        (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed => matrixGame H seed run) := by
  intro run
  rw [QuantumSigningForger.independentExpandSGame, ← bind_secretSuccess]
  congr 1 with H : 1
  simp_rw [Xofs.fullPairExperiment_eq_expand, Xofs.expandKeySeed_withExpandSStream]
  rw [← bind_secretSuccess]
  pmf_swap with seed
  have hr : (((H.expandKeySeed s seed).drop 32).take 64).length = 64 := by
    simp [show (H.expandKeySeed s seed).length = 128 from H.h256.length_read ..]
  have he : ∀ G, (H.withExpandSStream G).expandA s ((H.expandKeySeed s seed).take 32) =
      H.expandA s ((H.expandKeySeed s seed).take 32) := fun _ => rfl
  simpa only [matrixGame, observePair, he, Xofs.expandS_withExpandSStream H _ s _ hr] using
    expandS_observe_eq s base _ hr ha hb (H.expandA s ((H.expandKeySeed s seed).take 32))
      (run H (fun j => ((H.expandKeySeed s seed).take 32)[j.val]!))

/-- Install a supplied lattice matrix at the public seed for an arbitrary subsequent computation
on the raw XOFs and the full pair. The original SHAKE128 rows decide matrix exhaustion. -/
@[expose] noncomputable def Xofs.withProgrammedMLWEPair {s : Level} (H : Xofs)
    (seed : FixedBytes 32) (run : Xofs → FixedBytes 32 → MLDSA.PublicKey s.params → Game)
    (pk : MLDSA.PublicKey s.params) : Game :=
  let rho := (H.expandKeySeed s seed).take 32
  (PMF.uniformOfFintype (MatrixPrefixes s)).bind fun rows =>
    if ((H.withMatrixPrefixes s rho rows).expandA s rho).isSome then
      run (H.withMatrixPrefixes s rho (programMatrixPrefixes s rows pk.A))
        (fun j => rho[j.val]!) pk
    else PMF.pure false

private theorem planted_real {s : Level} (H : Xofs) (seed : FixedBytes 32) (run : PostKey s) :
    let rho := (H.expandKeySeed s seed).take 32
    ((PMF.uniformOfFintype (MatrixPrefixes s)).bind fun t =>
      matrixGame (H.withMatrixPrefixes s rho t) seed run) =
      (MLDSA.keyLaw s.params (MatrixOracle.shortCoefficientLaw s)).bind
        (H.withProgrammedMLWEPair seed run) := by
  intro rho
  let use (p : Xofs × Option (PublicMatrix s)) :=
    idealShortPair p.2 (run p.1 (fun j => rho[j.val]!))
  have eq := congrArg (PMF.bind · use) (uniform_expandA_programMatrixPrefixes H s rho)
  simp only [pmf_norm] at eq
  have hgame (t : MatrixPrefixes s) :
      matrixGame (H.withMatrixPrefixes s rho t) seed run =
        use (H.withMatrixPrefixes s rho t, (H.withMatrixPrefixes s rho t).expandA s rho) := by
    simp only [matrixGame, Xofs.expandKeySeed, Xofs.withMatrixPrefixes_h256, rho, use]
  simp_rw [hgame]
  refine eq.symm.trans ?_
  rw [← PMF.uniformOfFintype_prod]
  simp only [MLDSA.keyLaw, Xofs.withProgrammedMLWEPair, idealShortPair, MatrixOracle.shortVectorLaw,
    MatrixOracle.shortPolyLaw, use, pmf_norm]
  pmf_swap with A x e t
  cases (H.withMatrixPrefixes s rho t).expandA s rho <;> rfl

private theorem matrixGame_eq_real {s : Level} (base : Xofs) {a b : ℕ}
    (ha : 272 ≤ a) (hb : 894 ≤ b) (run : PostKey s) :
    ((base.uniformPrefixes a b).bind fun H => (PMF.uniformOfFintype (FixedBytes 32)).bind
      fun seed => matrixGame H seed run) =
      (MLDSA.keyLaw s.params (MatrixOracle.shortCoefficientLaw s)).bind
        (fun pk => (base.uniformPrefixes a b).bind fun H =>
          (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed =>
            H.withProgrammedMLWEPair seed run pk) := by
  rw [← uniformPrefixes_resampleMatrix base s ha hb (fun H seed => matrixGame H seed run)]
  simp_rw [planted_real]
  pmf_swap

namespace QuantumSigningForger

/-- Test a supplied MLWE pair by installing its matrix in the public-seed SHAKE128 rows
and running the adaptive public-pair signer with that same pair. -/
@[expose] noncomputable def fullPairMLWETest (C : QuantumSigningForger) (s : Level)
    (base : Xofs) (a b : ℕ) (pk : MLDSA.PublicKey s.params) : Game :=
  withSecretExpansionSuccess s <| (base.uniformPrefixes a b).bind fun H =>
    (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed =>
      H.withProgrammedMLWEPair seed (fun G rho pair =>
        (C.publicPairSigning s G rho pair).map (·.trial.newDigestWin)) pk

/-- The independent private-expansion game is the exact real branch of the constructed
short-secret decision-MLWE test. Both matrix and secret exhaustion are retained. -/
theorem independentExpandSGame_eq_mlwe (C : QuantumSigningForger) (s : Level) (base : Xofs)
    {a b : ℕ} (ha : 528 ≤ a) (hb : 894 ≤ b) :
    C.independentExpandSGame s base a b =
      (MLDSA.keyLaw s.params (MatrixOracle.shortCoefficientLaw s)).bind
        (C.fullPairMLWETest s base a b) := by
  rw [source_eq_matrixGame C base ha (by lia : 481 ≤ b),
    matrixGame_eq_real base (by lia : 272 ≤ a) hb, ← bind_secretSuccess]
  rfl

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204
