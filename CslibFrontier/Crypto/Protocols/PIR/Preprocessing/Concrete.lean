/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo

/-!
# Concrete seed transfers and Piano table reductions for preprocessing PIR

This module proves unconditional `CloseTo` seed-replacement privacy transfers
(`Game.IndistinguishableWithin` over arbitrary admissibility predicates `Within`), exact
single-parameter seed-distinguishing reductions (`Scheme.privacyAdvantage`), and specialization
to table samplers (`pianoWithTables`) for `Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme`
(Part of #4088 and #6041).

## Scope

* **Original generic library infrastructure:** `AdaptivePrivacyAdversary`, `Scheme.ofSeed`,
  `adaptiveServerToSeedDistinguisher`, `privacyAdvantage_ofSeed_eq`, and
  `indistinguishableWithin_ofSeed_closeTo` are original library characterizations rather than cited
  paper theorems.
* **Parameter-dependent adversary families:** `AdaptivePrivacyAdversary` indexes its query,
  server-query, and answer types `(ι Q A : ℕ → Type)` by security parameter `n`, while
  `adaptiveRealGame` indexes `(ι H R Q A : ℕ → Type)` across the scheme family, so
  constructions whose dimensions vary with `n` (such as `pianoWithTables`) plug directly into
  `Game.IndistinguishableWithin`.
* **Information-theoretic guarantees and kernel form:**
  `indistinguishableWithin_ofSeed_closeTo` and `indistinguishableWithin_pianoWithTables_of_closeTo`
  carry no encoded Turing-machine or Word-RAM running-time certificates on arbitrary `Within`
  predicates. `adaptiveServerToSeedDistinguisher` is a `noncomputable` `PMF` kernel capturing the
  exact information-theoretic experiment; the computable word-level `IsPPT` PRF reduction
  (`pianoPrivacyDistinguisher`), an honest-answer word-channel computational privacy step toward
  Theorems 3.2 and C.1 (`pianoPRF_adaptivePrivate`), and `pianoWithTables` correctness
  transport (`isCorrectFrom_pianoWithTables_of_canAnswerSeq`) are proved in
  `CslibFrontier/Crypto/Protocols/PIR/Preprocessing/PianoPRF.lean`.
* **Remaining open items:** computational privacy Theorems 3.2 and C.1 with a malicious-answer
  channel, PRF-instantiated correctness failure transfer (Theorem 3.3), the
  Appendix A compacted-query `O(√n)` server algorithm, and Theorem 3.4 compressed client storage
  remain outside this module (#6041).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Preprocessing.AdaptivePrivacyAdversary`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.adaptiveRealGame`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.adaptiveIdealGame`:
  `n`-indexed adaptive malicious-server family and real/ideal privacy games packaged for
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme.ofSeed`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.adaptiveServerToSeedDistinguisher`:
  seed-parameterized preprocessing scheme adapter and information-theoretic seed-distinguishing
  `PMF` kernel.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.PianoTable`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.uniformPianoTable`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.pianoWithTables`:
  `pianoIdealScheme` parameterized by an arbitrary table sampler `tableDist`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Preprocessing.indistinguishableWithin_ofSeed_closeTo`:
  unconditional seed-replacement `CloseTo` transfer over arbitrary `Within`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.privacyAdvantage_ofSeed_eq`:
  exact single-parameter seed-distinguishing characterization for `Scheme.ofSeed`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.isPerfectlyPrivateWith_pianoWithTables_uniform`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.indistinguishableWithin_pianoWithTables_of_closeTo`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.privacyAdvantage_pianoWithTables_eq`:
  perfect privacy under uniform Piano tables, `CloseTo` table transfer, and exact single-parameter
  table-distinguishing advantage identity for `pianoWithTables`.

## References

* [M. Zhou, A. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], Section 3.1 (Definition 3.1), Theorems 3.2 and C.1.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Query-bounded adaptive server games -/

/-- An `n`-indexed adaptive malicious-server family targeting a preprocessing PIR scheme with
query domain `ι n`, query type `Q n`, and server answer type `A n`. -/
structure AdaptivePrivacyAdversary (ι Q A : ℕ → Type) where
  /-- Server internal state type at parameter `n`. -/
  St : ℕ → Type
  /-- Adaptive server choosing query indices and answering client queries at parameter `n`. -/
  adv : ∀ n, AdaptiveServer (ι n) (Q n) (A n) (St n)
  /-- Boolean distinguisher applied to the final server state at parameter `n`. -/
  finalize : ∀ n, St n → Bool
  /-- Target database fixed for the experiment at parameter `n`. -/
  db : ∀ n, ι n → Bool
  /-- Number of adaptive online queries made by the server at parameter `n`. -/
  k : ℕ → ℕ
  /-- Initial server state at parameter `n`. -/
  st₀ : ∀ n, St n

/-- Real adaptive privacy experiment for scheme family `P` packaged as a `Game` for
`Game.IndistinguishableWithin`. -/
@[expose] noncomputable def adaptiveRealGame {ι H R Q A : ℕ → Type}
    (P : ∀ n, Scheme (ι n) (H n) (R n) (Q n) (A n))
    (advBundle : AdaptivePrivacyAdversary ι Q A) (n : ℕ) : Game :=
  (ProbComp.eval ((P n).realAdaptiveView (advBundle.adv n) (advBundle.db n) (advBundle.k n)
    (advBundle.st₀ n))).map (advBundle.finalize n)

/-- Ideal adaptive privacy experiment for simulator family `sim` packaged as a `Game` for
`Game.IndistinguishableWithin`. -/
@[expose] noncomputable def adaptiveIdealGame {ι Q A : ℕ → Type} (sim : ∀ n, ProbComp (Q n))
    (advBundle : AdaptivePrivacyAdversary ι Q A) (n : ℕ) : Game :=
  (ProbComp.eval (idealAdaptiveView (sim n) (advBundle.adv n) (advBundle.k n)
    (advBundle.st₀ n))).map (advBundle.finalize n)

/-! ### Seed replacement and Piano table privacy reduction -/

/-- Replaces `P.preprocess` with a deterministic state builder `build db` applied to a fresh seed
drawn from `seed : ProbComp S`. -/
@[expose] def Scheme.ofSeed {ι S H R Q A : Type} (base : Scheme ι H R Q A)
    (seed : ProbComp S) (build : (ι → Bool) → S → H) : Scheme ι H R Q A :=
  { base with preprocess := fun db => build db <$> seed }

/-- `realAdaptiveStep` only depends on `query`, `reconstruct`, and `refresh`, so replacing
`preprocess` via `Scheme.ofSeed` leaves `realAdaptiveStep` unchanged. -/
private theorem Scheme.realAdaptiveStep_ofSeed {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (seed : ProbComp S) (build : (ι → Bool) → S → H)
    (adv : AdaptiveServer ι Q A St) (h : H) (st : St) :
    (base.ofSeed seed build).realAdaptiveStep adv h st = base.realAdaptiveStep adv h st :=
  rfl

/-- `realAdaptiveFrom` only depends on `query`, `reconstruct`, and `refresh`, so replacing
`preprocess` via `Scheme.ofSeed` leaves `realAdaptiveFrom` unchanged. -/
private theorem Scheme.realAdaptiveFrom_ofSeed {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (seed : ProbComp S) (build : (ι → Bool) → S → H)
    (adv : AdaptiveServer ι Q A St) (k : ℕ) (h : H) (st : St) :
    (base.ofSeed seed build).realAdaptiveFrom adv k h st =
      base.realAdaptiveFrom adv k h st := by
  induction k generalizing h st with
  | zero => rfl
  | succ k ih =>
    simp only [Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep_ofSeed, ih]

/-- Information-theoretic `noncomputable` `PMF` kernel converting a single-parameter adaptive PIR
server `(adv, finalize, db, k, st₀)` into a Boolean `Game` over a preprocessing seed or table
`s : S` (`#6041` covers any future `ProbComp`/PRF witness). -/
@[expose] noncomputable def adaptiveServerToSeedDistinguisher {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (build : (ι → Bool) → S → H)
    (adv : AdaptiveServer ι Q A St) (finalize : St → Bool)
    (db : ι → Bool) (k : ℕ) (st₀ : St) (s : S) : Game :=
  (ProbComp.eval (base.realAdaptiveFrom adv k (build db s) st₀)).map finalize

/-- Running `adaptiveServerToSeedDistinguisher` on a seed drawn from `seed` equals the final
server-view experiment for `base.ofSeed seed build`. -/
private theorem eval_adaptiveServerToSeedDistinguisher {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (seed : ProbComp S) (build : (ι → Bool) → S → H)
    (adv : AdaptiveServer ι Q A St) (finalize : St → Bool)
    (db : ι → Bool) (k : ℕ) (st₀ : St) :
    (ProbComp.eval seed).bind
        (adaptiveServerToSeedDistinguisher base build adv finalize db k st₀) =
      (ProbComp.eval ((base.ofSeed seed build).realAdaptiveView adv db k st₀)).map finalize := by
  dsimp only [adaptiveServerToSeedDistinguisher, Scheme.realAdaptiveView]
  simp_rw [Scheme.realAdaptiveFrom_ofSeed]
  simp only [Scheme.ofSeed, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map, PMF.map_bind,
    Function.comp_def]
  rfl

/-- Exact single-parameter seed-distinguishing algebraic reduction step toward
[ZhouParkZhengShi2024], Theorems 3.2 and C.1 (not computational PRF privacy, #6041): when
`base.ofSeed idealSeed build` is perfectly private with simulator `sim`, the adaptive privacy
advantage of `base.ofSeed realSeed build` equals the distinguishing advantage of
`adaptiveServerToSeedDistinguisher` between `realSeed` and `idealSeed`. -/
theorem privacyAdvantage_ofSeed_eq {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (realSeed idealSeed : ProbComp S)
    (build : (ι → Bool) → S → H) (sim : ProbComp Q)
    (adv : AdaptiveServer ι Q A St) (finalize : St → Bool)
    (db : ι → Bool) (k : ℕ) (st₀ : St)
    (hpriv : (base.ofSeed idealSeed build).IsPerfectlyPrivateWith sim) :
    (base.ofSeed realSeed build).privacyAdvantage sim adv finalize db k st₀ =
      Game.advantage
        ((ProbComp.eval realSeed).bind
          (adaptiveServerToSeedDistinguisher base build adv finalize db k st₀))
        ((ProbComp.eval idealSeed).bind
          (adaptiveServerToSeedDistinguisher base build adv finalize db k st₀)) := by
  rw [Scheme.privacyAdvantage, ← hpriv St adv db k st₀,
    eval_adaptiveServerToSeedDistinguisher, eval_adaptiveServerToSeedDistinguisher]

/-- Unconditional TV transfer: if `realSeed n` is within statistical distance `ε₀ n` of an
ideal-seed distribution `idealSeed n` for which `ofSeed` is perfectly private with `sim n`, then
`ofSeed realSeed` satisfies `Game.IndistinguishableWithin` at error `fun n _ => ε₀ n` over every
admissibility predicate `Within`. -/
theorem indistinguishableWithin_ofSeed_closeTo {Resource : Type*} {ι S H R Q A : ℕ → Type}
    {Within : ℕ → Resource → AdaptivePrivacyAdversary ι Q A → Prop}
    (base : ∀ n, Scheme (ι n) (H n) (R n) (Q n) (A n))
    (realSeed idealSeed : ∀ n, ProbComp (S n))
    (build : ∀ n, (ι n → Bool) → S n → H n) (sim : ∀ n, ProbComp (Q n)) (ε₀ : ℕ → ℝ≥0)
    (hpriv : ∀ n, ((base n).ofSeed (idealSeed n) (build n)).IsPerfectlyPrivateWith (sim n))
    (hclose : ∀ n, CloseTo (ProbComp.eval (realSeed n)) (ProbComp.eval (idealSeed n)) (ε₀ n)) :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun n => (base n).ofSeed (realSeed n) (build n))
      (adaptiveIdealGame sim) Within (fun n _ => ε₀ n) := by
  intro n _ advBundle _
  change ((base n).ofSeed (realSeed n) (build n)).privacyAdvantage (sim n)
      (advBundle.adv n) (advBundle.finalize n) (advBundle.db n) (advBundle.k n)
      (advBundle.st₀ n) ≤ ε₀ n
  rw [privacyAdvantage_ofSeed_eq (base n) (realSeed n) (idealSeed n) (build n) (sim n)
    (advBundle.adv n) (advBundle.finalize n) (advBundle.db n) (advBundle.k n)
    (advBundle.st₀ n) (hpriv n)]
  exact Game.advantage_bind_le_of_closeTo (hclose n) _

section PianoSeed

open Piano

/-- Preprocessing table bundle `(primarySets, replOffsets, backupSets)` for `pianoIdealScheme`. -/
structure PianoTable (M₁ M₂ : ℕ) (Chunk Offset : Type) : Type where
  /-- Primary hint index sets per chunk and offset. -/
  primarySets : Fin M₁ → Chunk → Offset
  /-- Replacement offsets for online updates. -/
  replOffsets : Chunk → Fin M₂ → Offset
  /-- Backup hint index sets per chunk and offset. -/
  backupSets : Chunk → Fin M₂ → Chunk → Offset

/-- Uniform table sampler matching `pianoIdealScheme`'s preprocessing distribution. -/
@[expose] noncomputable def uniformPianoTable (M₁ M₂ : ℕ) (Chunk Offset : Type)
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [Nonempty Offset] :
    ProbComp (PianoTable M₁ M₂ Chunk Offset) := do
  let primarySets ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
  let replOffsets ← ProbComp.uniform (Chunk → Fin M₂ → Offset)
  let backupSets ← ProbComp.uniform (Chunk → Fin M₂ → Chunk → Offset)
  pure ⟨primarySets, replOffsets, backupSets⟩

/-- Variant of `pianoIdealScheme` whose preprocessing tables `(primarySets, replOffsets,
backupSets)` are drawn from an arbitrary table distribution `tableDist` (such as a PRF-keyed
expansion). Information-theoretic adaptive privacy is proved below; availability-conditioned
correctness (`isCorrectFrom_pianoWithTables_of_canAnswerSeq`), the uniform PRF instantiation
(`pianoPRFScheme`), and an honest-answer word-channel computational privacy step toward
Theorems 3.2 and C.1 (`pianoPRF_adaptivePrivate`) are proved in
`CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoPRF`. -/
@[expose] noncomputable def pianoWithTables (M₁ M₂ : ℕ) (Chunk Offset : Type) [Fintype Chunk]
    [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (tableDist : ProbComp (PianoTable M₁ M₂ Chunk Offset)) :
    Scheme (Chunk × Offset) (HintTable M₁ M₂ Chunk Offset)
      (PianoQueryRecord M₁ Chunk Offset) (Chunk → Offset) Bool :=
  (pianoIdealScheme M₁ M₂ Chunk Offset).ofSeed tableDist
    fun db tbl => streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets

/-- With uniform table sampling, `pianoWithTables` equals `pianoIdealScheme` in adaptive server
views and is therefore perfectly private. -/
theorem isPerfectlyPrivateWith_pianoWithTables_uniform (M₁ M₂ : ℕ) (Chunk Offset : Type)
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset] :
    (pianoWithTables M₁ M₂ Chunk Offset
      (uniformPianoTable M₁ M₂ Chunk Offset)).IsPerfectlyPrivateWith
      (ProbComp.uniform (Chunk → Offset)) := by
  intro St adv db k st₀
  have hpre :
      ProbComp.eval ((pianoWithTables M₁ M₂ Chunk Offset
          (uniformPianoTable M₁ M₂ Chunk Offset)).preprocess db) =
        ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db) := by
    simp only [pianoWithTables, Scheme.ofSeed, uniformPianoTable, pianoIdealScheme,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
  have hreal :
      ProbComp.eval ((pianoWithTables M₁ M₂ Chunk Offset
          (uniformPianoTable M₁ M₂ Chunk Offset)).realAdaptiveView adv db k st₀) =
        ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).realAdaptiveView adv db k st₀) := by
    rw [Scheme.realAdaptiveView, Scheme.realAdaptiveView, ProbComp.eval_bind, ProbComp.eval_bind,
      hpre]
    simp only [pianoWithTables, Scheme.realAdaptiveFrom_ofSeed]
  rw [hreal]
  exact isPerfectlyPrivateWith_pianoIdealScheme St adv db k st₀

/-- Unconditional TV transfer for `pianoWithTables` across `n`-dependent `Chunk n` and `Offset n`
over arbitrary `Within`: table distribution closeness `ε₀ n` to `uniformPianoTable` yields concrete
`(Within, fun n _ => ε₀ n)` adaptive privacy. -/
theorem indistinguishableWithin_pianoWithTables_of_closeTo {Resource : Type*}
    {M₁ M₂ : ℕ → ℕ} {Chunk Offset : ℕ → Type}
    [∀ n, Fintype (Chunk n)] [∀ n, DecidableEq (Chunk n)]
    [∀ n, Fintype (Offset n)] [∀ n, DecidableEq (Offset n)] [∀ n, Nonempty (Offset n)]
    {Within : ℕ → Resource →
      AdaptivePrivacyAdversary (fun n => Chunk n × Offset n) (fun n => Chunk n → Offset n)
        (fun _ => Bool) → Prop}
    (tableDist : ∀ n, ProbComp (PianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n)))
    (ε₀ : ℕ → ℝ≥0)
    (hclose : ∀ n,
      CloseTo (ProbComp.eval (tableDist n))
        (ProbComp.eval (uniformPianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n))) (ε₀ n)) :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun n =>
        pianoWithTables (M₁ n) (M₂ n) (Chunk n) (Offset n) (tableDist n))
      (adaptiveIdealGame fun n => ProbComp.uniform (Chunk n → Offset n))
      Within (fun n _ => ε₀ n) :=
  indistinguishableWithin_ofSeed_closeTo
    (fun n => pianoIdealScheme (M₁ n) (M₂ n) (Chunk n) (Offset n))
    tableDist (fun n => uniformPianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n))
    (fun _ db tbl => streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
    (fun n => ProbComp.uniform (Chunk n → Offset n)) ε₀
    (fun _n => isPerfectlyPrivateWith_pianoWithTables_uniform (M₁ _) (M₂ _) (Chunk _) (Offset _))
    hclose

/-- Exact single-parameter table-distinguishing algebraic reduction step for `pianoWithTables`
toward [ZhouParkZhengShi2024], Theorems 3.2 and C.1 (not computational PRF privacy, #6041): the
adaptive privacy advantage of `pianoWithTables M₁ M₂ Chunk Offset tableDist` equals the
seed-table distinguishing advantage of `adaptiveServerToSeedDistinguisher` between `tableDist` and
`uniformPianoTable`. -/
theorem privacyAdvantage_pianoWithTables_eq {M₁ M₂ : ℕ} {Chunk Offset St : Type}
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (tableDist : ProbComp (PianoTable M₁ M₂ Chunk Offset))
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St)
    (finalize : St → Bool) (db : Chunk × Offset → Bool) (k : ℕ) (st₀ : St) :
    (pianoWithTables M₁ M₂ Chunk Offset tableDist).privacyAdvantage
        (ProbComp.uniform (Chunk → Offset)) adv finalize db k st₀ =
      Game.advantage
        ((ProbComp.eval tableDist).bind
          (adaptiveServerToSeedDistinguisher (pianoIdealScheme M₁ M₂ Chunk Offset)
            (fun db tbl => streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
            adv finalize db k st₀))
        ((ProbComp.eval (uniformPianoTable M₁ M₂ Chunk Offset)).bind
          (adaptiveServerToSeedDistinguisher (pianoIdealScheme M₁ M₂ Chunk Offset)
            (fun db tbl => streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
            adv finalize db k st₀)) :=
  privacyAdvantage_ofSeed_eq (pianoIdealScheme M₁ M₂ Chunk Offset) tableDist
    (uniformPianoTable M₁ M₂ Chunk Offset)
    (fun db tbl => streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
    (ProbComp.uniform (Chunk → Offset)) adv finalize db k st₀
    (isPerfectlyPrivateWith_pianoWithTables_uniform M₁ M₂ Chunk Offset)

end PianoSeed

end Cslib.Crypto.Protocols.PIR.Preprocessing
