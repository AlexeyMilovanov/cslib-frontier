/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Single-Server Computational Private Information Retrieval (cPIR)

Foundations for one-round single-server computational Private Information Retrieval (cPIR),
tracked under #12909 and motivated by [KushilevitzOstrovsky1997]. This module provides the
fixed-shape protocol record, correctness and computational privacy definitions (both static pairwise
query privacy and adaptive chosen-index privacy against uniform strict-PPT adversaries), a
reindexing combinator (`comap`), and generic privacy reductions from word-level IND-CPA
(`Encryption.WordINDCPA`). Growing database families and honest-party polynomial-time efficiency
live in `CslibFrontier.Crypto.Protocols.PIR.Computational.Family`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR`: one-round single-server cPIR
  protocol parameterized by a security parameter `n : ℕ`, with query, answer, and reconstruction
  algorithms.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.run`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.serverQuery`: execution and
  server-view distributions.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsCorrect`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsCorrectOn`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsStatCorrect`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsStatCorrectOn`: perfect and
  `δ`-statistical correctness (global and per-database).
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsCompPrivate`: computational
  indistinguishability of query distributions for every pair of database indices.
* `Cslib.Crypto.Protocols.PIR.Computational.ChosenIndexAdversary`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsChosenIndexPrivate`: adaptive
  chosen-index computational privacy against uniform strict-PPT adversaries.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.HasCommBound`: worst-case wire-length
  bound on query plus answer.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.comap`: reindexing / padding
  combinator embedding databases `ι → β` into a protocol for `ι' → β'`.
* `Cslib.Crypto.Protocols.PIR.Computational.pkCiphertextQuery`: generic public-key encrypted query
  distribution emitting the framed pair `(pk, ct)`.
* `Cslib.Crypto.Protocols.PIR.Computational.oneHotBits`: length-`len` Boolean indicator vector
  with `true` at coordinate `idx` and `false` elsewhere.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.wordINDCPA_pkCiphertextQuery_indistinguishable`:
  `Encryption.WordINDCPA` implies computational indistinguishability of public-key ciphertext
  queries for equal-length messages.
* `Cslib.Crypto.Protocols.PIR.Computational.indcpaOn_chosenIndexPrivate`,
  `Cslib.Crypto.Protocols.PIR.Computational.indcpaOn_chosenIndexPrivate_of_finite`,
  `Cslib.Crypto.Protocols.PIR.Computational.wordINDCPA_chosenIndexPrivate`,
  `Cslib.Crypto.Protocols.PIR.Computational.wordINDCPA_chosenIndexPrivate_of_finite`:
  `Encryption.INDCPAOn` (and `Encryption.WordINDCPA`) implies adaptive chosen-index computational
  privacy for any scheme whose server query matches `pkCiphertextQuery` on a polynomial-time (or
  fixed finite-domain) valid index encoding.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate`,
  `SingleServerCPIR.isChosenIndexPrivate_of_isCompPrivate_of_finite`: equivalence between adaptive
  chosen-index privacy and static pairwise query privacy on finite index types.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.isCorrect_iff_forall_mem_support`:
  support characterization of perfect correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsCorrect.comap`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsStatCorrect.comap`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsCompPrivate.comap`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.IsChosenIndexPrivate.comap`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.HasCommBound.comap`: `comap` preserves
  correctness, privacy, and communication bounds.

## Scope and modeling boundaries

* **Efficiency vs. security**: Mirroring `Cslib.Crypto.Protocols.PIR.Scheme`, `SingleServerCPIR`
  does not bundle honest-party running-time certificates. Computational privacy (`IsCompPrivate`,
  `IsChosenIndexPrivate`) is stated and proved against uniform strict-PPT adversaries. Honest-party
  efficiency is certified for growing families via `SingleServerCPIRFamily.IsEfficient`.
* **Fixed database shape vs. security parameter**: The database index and entry types `(ι, β)` in
  `SingleServerCPIR ι β` are fixed outside the security parameter `n : ℕ`. Growing databases `ι n`,
  genuinely asymptotic privacy, and sublinear communication as `n → ∞` are treated by
  `SingleServerCPIRFamily`.

## References

This module provides an **original** Lean interface and generic `WordINDCPA` query-privacy bridge
for single-server computational PIR (no internal theorem numbers from [KushilevitzOstrovsky1997]
are claimed; concrete Goldwasser–Micali, Paillier, and LWE/SimplePIR constructions build on top of
this module in follow-up modules).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Single-Server Computational PIR Interface -/

/-- A one-round single-server computational Private Information Retrieval (cPIR) protocol for
databases indexed by `ι` with entries in `β` (defaulting to `Bool`), parameterized by a security
parameter `n : ℕ`. -/
structure SingleServerCPIR (ι : Type) (β : Type := Bool) where
  /-- Randomized client query generation on security parameter `n` and target index `i`,
  returning `(state, serverQuery)` as bit strings. -/
  query : ℕ → ι → ProbComp (List Bool × List Bool)
  /-- Deterministic server answer algorithm on security parameter `n`, database `x`, and
  client query `q`. -/
  answer : ℕ → (ι → β) → List Bool → List Bool
  /-- Deterministic client reconstruction algorithm on security parameter `n`, target index `i`,
  saved client state `state`, and server answer `ans`. -/
  reconstruct : ℕ → ι → List Bool → List Bool → β

namespace SingleServerCPIR

variable {ι β : Type}

/-- One-round execution of a single-server cPIR protocol on security parameter `n`, database `x`,
and target index `i`. -/
def run (P : SingleServerCPIR ι β) (n : ℕ) (x : ι → β) (i : ι) : ProbComp β := do
  let (st, q) ← P.query n i
  return P.reconstruct n i st (P.answer n x q)

/-- Unfolding equation for `SingleServerCPIR.run`. -/
theorem run_eq (P : SingleServerCPIR ι β) (n : ℕ) (x : ι → β) (i : ι) :
    P.run n x i = (do
      let (st, q) ← P.query n i
      return P.reconstruct n i st (P.answer n x q)) := by
  rw [run]

/-- Marginal distribution of the query bit string sent to the server on security parameter `n`
and target index `i`. -/
def serverQuery (P : SingleServerCPIR ι β) (n : ℕ) (i : ι) : ProbComp (List Bool) :=
  Prod.snd <$> P.query n i

/-- Unfolding equation for `SingleServerCPIR.serverQuery`. -/
theorem serverQuery_eq (P : SingleServerCPIR ι β) (n : ℕ) (i : ι) :
    P.serverQuery n i = Prod.snd <$> P.query n i := by
  rw [serverQuery]

/-- Perfect correctness: for every security parameter `n`, database `x`, and index `i`,
execution always outputs `x i`. -/
@[expose] def IsCorrect (P : SingleServerCPIR ι β) : Prop :=
  ∀ n x i, ProbComp.eval (P.run n x i) = PMF.pure (x i)

/-- Statistical correctness with error bound `δ : ℕ → ℝ≥0`: for every `n`, `x`, and `i`, the
output distribution is within statistical distance `δ n` of `PMF.pure (x i)`. -/
@[expose] def IsStatCorrect (P : SingleServerCPIR ι β) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ n x i, CloseTo (ProbComp.eval (P.run n x i)) (PMF.pure (x i)) (δ n)

/-- Per-database perfect correctness for a `SingleServerCPIR` scheme on a fixed database `D`. -/
@[expose] def IsCorrectOn (P : SingleServerCPIR ι β) (D : ι → β) : Prop :=
  ∀ n i, ProbComp.eval (P.run n D i) = PMF.pure (D i)

/-- Per-database statistical correctness for a `SingleServerCPIR` scheme on a fixed database `D`. -/
@[expose] def IsStatCorrectOn (P : SingleServerCPIR ι β) (D : ι → β) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ n i, CloseTo (ProbComp.eval (P.run n D i)) (PMF.pure (D i)) (δ n)

/-- Global `IsCorrect` implies `IsCorrectOn` for every database `D`. -/
theorem IsCorrect.isCorrectOn {P : SingleServerCPIR ι β} (h : P.IsCorrect) (D : ι → β) :
    P.IsCorrectOn D :=
  fun n i => h n D i

/-- Global `IsStatCorrect` implies `IsStatCorrectOn` for every database `D`. -/
theorem IsStatCorrect.isStatCorrectOn {P : SingleServerCPIR ι β} {δ : ℕ → ℝ≥0}
    (h : P.IsStatCorrect δ) (D : ι → β) : P.IsStatCorrectOn D δ :=
  fun n i => h n D i

/-- Static pairwise query-level computational privacy, novel to this library: for any two target
indices `i₀, i₁ : ι` (of a fixed database shape outside `n`), the ensembles of server queries
generated for `i₀` and `i₁` are computationally indistinguishable against all uniform strict-PPT
distinguishers. Compared with standard single-server cPIR privacy (motivated by
[KushilevitzOstrovsky1997]), this fixes `ι` across `n` and restricts distinguishers to uniform
strict-PPT machines (growing shapes are modeled by `SingleServerCPIRFamily.IsCompPrivate`).
Plausible: unconditionally satisfied by whole-database download, implied by
`IsChosenIndexPrivate` (`IsChosenIndexPrivate.isCompPrivate`), implied by `Encryption.WordINDCPA`
via `wordINDCPA_pkCiphertextQuery_indistinguishable`, and falsified by index-leaking protocols. -/
@[expose] def IsCompPrivate (P : SingleServerCPIR ι β) : Prop :=
  ∀ i₀ i₁ : ι,
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (P.serverQuery n i₀))
      (fun n => ProbComp.eval (P.serverQuery n i₁))

/-- Worst-case communication bound `B : ℕ → ℕ`: every supported `(state, q)` pair produces total
wire length `q.length + (P.answer n x q).length ≤ B n`. -/
@[expose] def HasCommBound (P : SingleServerCPIR ι β) (B : ℕ → ℕ) : Prop :=
  ∀ n x i r q, (r, q) ∈ (ProbComp.eval (P.query n i)).support →
    q.length + (P.answer n x q).length ≤ B n

/-- Perfect correctness implies `0`-statistical correctness. -/
theorem IsCorrect.isStatCorrect_zero {P : SingleServerCPIR ι β} (h : P.IsCorrect) :
    P.IsStatCorrect 0 := by
  intro n x i
  rw [h n x i]
  exact CloseTo.refl _

/-- Enlarging the error bound preserves statistical correctness. -/
theorem IsStatCorrect.mono {P : SingleServerCPIR ι β} {δ δ' : ℕ → ℝ≥0}
    (h : P.IsStatCorrect δ) (hle : ∀ n, δ n ≤ δ' n) : P.IsStatCorrect δ' :=
  fun n x i => (h n x i).mono (ENNReal.coe_le_coe.mpr (hle n))

/-- Enlarging the communication bound preserves `HasCommBound`. -/
theorem HasCommBound.mono {P : SingleServerCPIR ι β} {B B' : ℕ → ℕ}
    (h : P.HasCommBound B) (hle : ∀ n, B n ≤ B' n) : P.HasCommBound B' :=
  fun n x i r q hsupp => (h n x i r q hsupp).trans (hle n)

/-- Perfect correctness holds exactly when every possible output of every execution is the
requested entry. -/
theorem isCorrect_iff_forall_mem_support {P : SingleServerCPIR ι β} :
    P.IsCorrect ↔ ∀ n x i, ∀ b ∈ (ProbComp.eval (P.run n x i)).support, b = x i := by
  refine forall₃_congr fun n x i => ?_
  conv_lhs => rw [← PMF.map_id (ProbComp.eval (P.run n x i))]
  exact Cslib.Probability.PMF.map_eq_pure_iff

/-! #### Reindexing -/

/-- Reindexing / padding combinator: run a protocol `P` for databases `ι' → β'` on databases
`ι → β` by sending the query for the embedded index `e i`, answering on the extended database
`embed x`, and projecting the reconstructed entry back along `proj`. -/
def comap {ι' β' : Type} (P : SingleServerCPIR ι' β') (e : ι → ι')
    (embed : (ι → β) → ι' → β') (proj : β' → β) : SingleServerCPIR ι β where
  query n i := P.query n (e i)
  answer n x q := P.answer n (embed x) q
  reconstruct n i st ans := proj (P.reconstruct n (e i) st ans)

section Comap

variable {ι' β' : Type} {P : SingleServerCPIR ι' β'} {e : ι → ι'}
  {embed : (ι → β) → ι' → β'} {proj : β' → β}

/-- The query of `P.comap e embed proj` for `i` is the query of `P` for `e i`. -/
@[simp] theorem query_comap (n : ℕ) (i : ι) :
    (P.comap e embed proj).query n i = P.query n (e i) := by
  rw [comap]

/-- The answer of `P.comap e embed proj` on `x` is the answer of `P` on `embed x`. -/
@[simp] theorem answer_comap (n : ℕ) (x : ι → β) (q : List Bool) :
    (P.comap e embed proj).answer n x q = P.answer n (embed x) q := by
  rw [comap]

/-- Reconstruction of `P.comap e embed proj` projects `P`'s reconstruction along `proj`. -/
@[simp] theorem reconstruct_comap (n : ℕ) (i : ι) (st ans : List Bool) :
    (P.comap e embed proj).reconstruct n i st ans = proj (P.reconstruct n (e i) st ans) := by
  rw [comap]

/-- The server query of `P.comap e embed proj` for `i` is the server query of `P` for `e i`. -/
@[simp] theorem serverQuery_comap (n : ℕ) (i : ι) :
    (P.comap e embed proj).serverQuery n i = P.serverQuery n (e i) := by
  rw [serverQuery, serverQuery, comap]

private theorem eval_run_comap (n : ℕ) (x : ι → β) (i : ι) :
    ProbComp.eval ((P.comap e embed proj).run n x i) =
      (ProbComp.eval (P.run n (embed x) (e i))).map proj := by
  simp only [run, comap, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]

/-- `comap` preserves perfect correctness whenever projecting the embedded database at the
embedded index recovers the original entry. -/
theorem IsCorrect.comap (h : P.IsCorrect) (hproj : ∀ x i, proj (embed x (e i)) = x i) :
    (P.comap e embed proj).IsCorrect := by
  intro n x i
  rw [eval_run_comap, h n (embed x) (e i), PMF.pure_map, hproj]

/-- `comap` preserves statistical correctness whenever projecting the embedded database at the
embedded index recovers the original entry. -/
theorem IsStatCorrect.comap {δ : ℕ → ℝ≥0} (h : P.IsStatCorrect δ)
    (hproj : ∀ x i, proj (embed x (e i)) = x i) :
    (P.comap e embed proj).IsStatCorrect δ := by
  intro n x i
  have hmap := (h n (embed x) (e i)).map proj
  rwa [PMF.pure_map, hproj, ← eval_run_comap] at hmap

/-- `comap` preserves query-level computational privacy for every index map `e`. -/
theorem IsCompPrivate.comap (h : P.IsCompPrivate) : (P.comap e embed proj).IsCompPrivate :=
  fun i₀ i₁ => h (e i₀) (e i₁)

/-- `comap` preserves every worst-case communication bound. -/
theorem HasCommBound.comap {B : ℕ → ℕ} (h : P.HasCommBound B) :
    (P.comap e embed proj).HasCommBound B :=
  fun n x i r q hsupp => h n (embed x) (e i) r q hsupp

end Comap

end SingleServerCPIR

/-! ### 2. Generic Privacy Reductions (`Encryption.WordINDCPA` → Query Privacy) -/

/-- Standard public-key ciphertext query distribution: sample `(pk, sk) ← keyGen n`, encrypt
`msg` under `pk`, and emit the framed pair `(pk, ct)` (`encProd encBits encBits`). -/
def pkCiphertextQuery
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (n : ℕ) (msg : List Bool) : ProbComp (List Bool) := do
  let (pk, _) ← keyGen n
  let ct ← encryptWord n pk msg
  return encProd encBits encBits (pk, ct)

/-- Unfolding equation for `pkCiphertextQuery`. -/
theorem pkCiphertextQuery_eq
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (n : ℕ) (msg : List Bool) :
    pkCiphertextQuery keyGen encryptWord n msg = (do
      let (pk, _) ← keyGen n
      let ct ← encryptWord n pk msg
      return encProd encBits encBits (pk, ct)) := by
  rw [pkCiphertextQuery]

private def queryDistinguisherToWordAdversary
    (m₀ m₁ : ℕ → List Bool) (D : Distinguisher) : Encryption.WordAdversary where
  choose n pk := pure ((m₀ n, m₁ n), pk)
  guess n pk ct := D n (encProd encBits encBits (pk, ct))

private theorem isPPT_queryDistinguisherToWordAdversary
    {m₀ m₁ : ℕ → List Bool} {D : Distinguisher}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hD : IsPPT encBool D) :
    (queryDistinguisherToWordAdversary m₀ m₁ D).IsPPT where
  choose := by realize_ppt [queryDistinguisherToWordAdversary, Encryption.encChoiceOut]
  guess := by realize_ppt [queryDistinguisherToWordAdversary, Encryption.encGuessInput]

private theorem eval_gameOn_queryDistinguisherToWordAdversary
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (D : Distinguisher) (bit : Bool) (n : ℕ)
    (hlen : (m₀ n).length = (m₁ n).length) :
    ProbComp.eval
        (Encryption.gameOn (fun _ _ a b => a.length == b.length) keyGen encryptWord
          (queryDistinguisherToWordAdversary m₀ m₁ D) bit n) =
      distinguishingGame
        (ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (if bit then m₁ n else m₀ n)))
        (D n) := by
  rw [Encryption.eval_gameOn]
  simp only [queryDistinguisherToWordAdversary, Encryption.ChoiceOut.msg₀_mk,
    Encryption.ChoiceOut.msg₁_mk, Encryption.ChoiceOut.state_mk, hlen, beq_self_eq_true,
    ↓reduceIte, distinguishingGame_eq_bind, pkCiphertextQuery, pmf_norm]

/-- If `(keyGen, encryptWord)` is `Encryption.WordINDCPA`-secure, then for any two polynomial-time
message families `m₀, m₁` of equal length at every security parameter `n`, the public-key
ciphertext query ensembles `(pk, Enc(pk, m₀ n))` and `(pk, Enc(pk, m₁ n))` are computationally
indistinguishable. -/
theorem wordINDCPA_pkCiphertextQuery_indistinguishable
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    {m₀ m₁ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hlen : ∀ n, (m₀ n).length = (m₁ n).length) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (m₀ n)))
      (fun n => ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (m₁ n))) := by
  intro D hD
  have hadv := hIND (queryDistinguisherToWordAdversary m₀ m₁ D)
    (isPPT_queryDistinguisherToWordAdversary hm₀ hm₁ hD)
  simpa only [eval_gameOn_queryDistinguisherToWordAdversary _ _ _ _ _ false _ (hlen _),
    eval_gameOn_queryDistinguisherToWordAdversary _ _ _ _ _ true _ (hlen _),
    Bool.false_eq_true, ↓reduceIte] using hadv

/-! #### Adaptive Chosen-Index Privacy -/

/-- An adaptive chosen-index adversary for a single-server cPIR protocol over index type `ι`:
first chooses a challenge index pair `(i₀, i₁)` and state `st`, then receives a server query `q`
and outputs a distinguishing bit. -/
structure ChosenIndexAdversary (ι : Type) where
  /-- Choose two challenge indices `(i₀, i₁)` and save a state word `st`. -/
  choose : ℕ → ProbComp ((ι × ι) × List Bool)
  /-- Receive the saved state and server query, then output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict-PPT admissibility for a `ChosenIndexAdversary` over index encoding `encIdx`
(reusing `Encryption.encChoiceOut` and `Encryption.encGuessInput`, with unary `n`). -/
@[expose] def ChosenIndexAdversary.IsPPT {ι : Type} (encIdx : ι ↪ List Bool)
    (A : ChosenIndexAdversary ι) : Prop :=
  IsPPTOn encUnary (Encryption.encChoiceOut encIdx) A.choose ∧
    IsPPTOn Encryption.encGuessInput encBool (fun ⟨n, st, q⟩ => A.guess n st q)

/-- The adaptive chosen-index privacy experiment for a single-server cPIR protocol `P`. -/
def SingleServerCPIR.chosenIndexGame {ι β : Type} (P : SingleServerCPIR ι β)
    (A : ChosenIndexAdversary ι) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let ((i₀, i₁), st) ← A.choose n
  let q ← P.serverQuery n (if bit then i₁ else i₀)
  A.guess n st q

/-- Unfolding equation for `SingleServerCPIR.chosenIndexGame`. -/
theorem SingleServerCPIR.chosenIndexGame_eq {ι β : Type} (P : SingleServerCPIR ι β)
    (A : ChosenIndexAdversary ι) (bit : Bool) (n : ℕ) :
    P.chosenIndexGame A bit n = (do
      let ((i₀, i₁), st) ← A.choose n
      let q ← P.serverQuery n (if bit then i₁ else i₀)
      A.guess n st q) := by
  rw [chosenIndexGame]

/-- Adaptive chosen-index computational privacy, novel to this library: every uniform strict-PPT
`ChosenIndexAdversary` (choosing `(i₀, i₁)` and state under `encIdx`) has negligible advantage in
distinguishing queries for `i₀` and `i₁`. Compared with standard single-server cPIR privacy
(motivated by [KushilevitzOstrovsky1997]), this fixes `ι` outside `n` and uses a uniform strict-PPT
two-stage game (growing shapes are modeled by `SingleServerCPIRFamily.IsChosenIndexPrivate`).
Plausible: unconditionally satisfied by whole-database download, implies `IsCompPrivate`
(`IsChosenIndexPrivate.isCompPrivate`), implied by `Encryption.WordINDCPA` via
`wordINDCPA_chosenIndexPrivate`, and falsified by index-leaking protocols. -/
@[expose] def SingleServerCPIR.IsChosenIndexPrivate {ι β : Type} (P : SingleServerCPIR ι β)
    (encIdx : ι ↪ List Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (P.chosenIndexGame A false n))
    (fun A n => ProbComp.eval (P.chosenIndexGame A true n))
    (ChosenIndexAdversary.IsPPT encIdx)

private def chosenIndexToWordAdversary {ι : Type} (encodeIdx : ℕ → ι → List Bool)
    (A : ChosenIndexAdversary ι) : Encryption.WordAdversary where
  choose n pk := do
    let ((i₀, i₁), st) ← A.choose n
    return ((encodeIdx n i₀, encodeIdx n i₁), encProd encBits encBits (pk, st))
  guess n st ct := A.guess n (dropDelimited st) (encProd encBits encBits (undelimit st, ct))

private theorem isPPT_chosenIndexToWordAdversary {ι : Type} {encIdx : ι ↪ List Bool}
    {encodeIdx : ℕ → ι → List Bool} {A : ChosenIndexAdversary ι}
    (henc : ComputableInPolyTime (fun p : ℕ × ι => encodeIdx p.1 p.2)
      (encProd encUnary encIdx) encBits)
    (hA : A.IsPPT encIdx) :
    (chosenIndexToWordAdversary encodeIdx A).IsPPT where
  choose := by
    have := hA.1
    realize_ppt [chosenIndexToWordAdversary, Encryption.encChoiceOut]
  guess := by
    have := hA.2
    realize_ppt [chosenIndexToWordAdversary, Encryption.encGuessInput]

/-- `Encryption.INDCPAOn valid` implies adaptive chosen-index computational privacy whenever every
encoded index pair satisfies `valid` and the server query law equals `pkCiphertextQuery`. -/
theorem indcpaOn_chosenIndexPrivate {ι β : Type} {encIdx : ι ↪ List Bool}
    {P : SingleServerCPIR ι β}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeIdx : ℕ → ι → List Bool}
    (hIND : Encryption.INDCPAOn valid encBits keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × ι => encodeIdx p.1 p.2)
      (encProd encUnary encIdx) encBits)
    (hvalid : ∀ n pk i₀ i₁, valid n pk (encodeIdx n i₀) (encodeIdx n i₁) = true)
    (hquery : ∀ n i,
      ProbComp.eval (P.serverQuery n i) =
        ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx n i))) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  have hadv := hIND (chosenIndexToWordAdversary encodeIdx A)
    (isPPT_chosenIndexToWordAdversary henc hA)
  suffices hEq : ∀ bit n,
      ProbComp.eval
          (Encryption.gameOn valid keyGen encryptWord
            (chosenIndexToWordAdversary encodeIdx A) bit n) =
        ProbComp.eval (P.chosenIndexGame A bit n) by
    simpa only [hEq false, hEq true] using hadv
  intro bit n
  rw [Encryption.eval_gameOn]
  simp only [chosenIndexToWordAdversary, SingleServerCPIR.chosenIndexGame, pmf_norm]
  pmf_swap
  rename_i c
  rcases c with ⟨⟨i₀, i₁⟩, st⟩
  rw [hquery n (if bit then i₁ else i₀)]
  simp only [pkCiphertextQuery, Encryption.ChoiceOut.msg₀_mk, Encryption.ChoiceOut.msg₁_mk,
    Encryption.ChoiceOut.state_mk, hvalid n _ i₀ i₁, ↓reduceIte,
    undelimit_encProd_encBits, dropDelimited_encProd_encBits, pmf_norm]
  cases bit <;> rfl

/-- Specialization of `indcpaOn_chosenIndexPrivate` to any fixed finite index type `ι` and any
index encoding `encIdx : ι ↪ List Bool`, via finite case dispatch. -/
theorem indcpaOn_chosenIndexPrivate_of_finite {ι β : Type} [Finite ι]
    (encIdx : ι ↪ List Bool) {P : SingleServerCPIR ι β}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeIdx : ι → List Bool}
    (hIND : Encryption.INDCPAOn valid encBits keyGen encryptWord)
    (hvalid : ∀ n pk i₀ i₁, valid n pk (encodeIdx i₀) (encodeIdx i₁) = true)
    (hquery : ∀ n i,
      ProbComp.eval (P.serverQuery n i) =
        ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx i))) :
    P.IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate hIND
    (ComputableInPolyTime.finite_cases (tag := Prod.snd) (tagEncoding := encIdx)
      (branch := fun i _ => encodeIdx i) (.snd _ _) fun i => .const (encodeIdx i))
    hvalid hquery

/-- `Encryption.WordINDCPA` implies adaptive chosen-index computational privacy whenever the server
query law equals `pkCiphertextQuery` on a polynomial-time equal-length index encoding `encodeIdx`.
-/
theorem wordINDCPA_chosenIndexPrivate {ι β : Type} {encIdx : ι ↪ List Bool}
    {P : SingleServerCPIR ι β}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeIdx : ℕ → ι → List Bool}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × ι => encodeIdx p.1 p.2)
      (encProd encUnary encIdx) encBits)
    (hlen : ∀ n i₀ i₁, (encodeIdx n i₀).length = (encodeIdx n i₁).length)
    (hquery : ∀ n i,
      ProbComp.eval (P.serverQuery n i) =
        ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx n i))) :
    P.IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate hIND henc
    (fun n _ i₀ i₁ => by simp [hlen n i₀ i₁]) hquery

/-- Specialization of `wordINDCPA_chosenIndexPrivate` to any fixed finite index type `ι` and any
index encoding `encIdx : ι ↪ List Bool`, via finite case dispatch. -/
theorem wordINDCPA_chosenIndexPrivate_of_finite {ι β : Type} [Finite ι]
    (encIdx : ι ↪ List Bool) {P : SingleServerCPIR ι β}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeIdx : ι → List Bool}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    (hlen : ∀ i₀ i₁, (encodeIdx i₀).length = (encodeIdx i₁).length)
    (hquery : ∀ n i,
      ProbComp.eval (P.serverQuery n i) =
        ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx i))) :
    P.IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate hIND
    (ComputableInPolyTime.finite_cases (tag := Prod.snd) (tagEncoding := encIdx)
      (branch := fun i _ => encodeIdx i) (.snd _ _) fun i => .const (encodeIdx i))
    (fun _ => hlen) hquery

/-- `comap` preserves adaptive chosen-index privacy along every polynomial-time index map `e`. -/
theorem SingleServerCPIR.IsChosenIndexPrivate.comap {ι β ι' β' : Type}
    {encIdx : ι ↪ List Bool} {encIdx' : ι' ↪ List Bool} {P : SingleServerCPIR ι' β'}
    (h : P.IsChosenIndexPrivate encIdx') {e : ι → ι'} (he : ComputableInPolyTime e encIdx encIdx')
    (embed : (ι → β) → ι' → β') (proj : β' → β) :
    (P.comap e embed proj).IsChosenIndexPrivate encIdx := by
  intro A hA
  let A' : ChosenIndexAdversary ι' :=
    { choose := fun n => (fun ((i₀, i₁), st) => ((e i₀, e i₁), st)) <$> A.choose n
      guess := A.guess }
  have hA' : A'.IsPPT encIdx' := by
    rcases hA with ⟨hchoose, hguess⟩
    unfold Encryption.encChoiceOut at hchoose
    refine ⟨?_, hguess⟩
    unfold Encryption.encChoiceOut
    dsimp only [A']
    realize_ppt
  refine Eq.mp ?_ (h A' hA')
  congr 1
  funext n
  simp [A', SingleServerCPIR.chosenIndexGame, SingleServerCPIR.serverQuery_comap, pmf_norm]

/-- Adaptive chosen-index computational privacy implies static pairwise query privacy
`IsCompPrivate`. -/
theorem SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate {ι β : Type}
    {encIdx : ι ↪ List Bool} {P : SingleServerCPIR ι β}
    (h : P.IsChosenIndexPrivate encIdx) : P.IsCompPrivate := by
  intro i₀ i₁ D hD
  let A : ChosenIndexAdversary ι :=
    { choose := fun _ => pure ((i₀, i₁), [])
      guess := fun n _ q => D n q }
  have hA : A.IsPPT encIdx := by
    refine ⟨?_, ?_⟩
    · unfold Encryption.encChoiceOut
      dsimp only [A]
      realize_ppt
    · unfold Encryption.encGuessInput
      dsimp only [A]
      realize_ppt
  simpa only [A, SingleServerCPIR.chosenIndexGame, distinguishingGame_eq_bind,
    Bool.false_eq_true, ↓reduceIte, pmf_norm] using h A hA

private theorem isPPT_pairCondDistinguisher {ι : Type} [Finite ι] [DecidableEq ι]
    {encIdx : ι ↪ List Bool} {A : ChosenIndexAdversary ι} (hA : A.IsPPT encIdx) (p : ι × ι) :
    IsPPT encBool (fun κ q => do
      let ((i₀, i₁), st) ← A.choose κ
      if i₀ = p.1 ∧ i₁ = p.2 then A.guess κ st q else pure false) := by
  have : Fintype ι := Fintype.ofFinite ι
  rcases hA with ⟨hchoose, hguess⟩
  unfold Encryption.encChoiceOut at hchoose
  unfold Encryption.encGuessInput at hguess
  have _ : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) => decide (x.2.1.1 = p.1 ∧ x.2.1.2 = p.2))
      (encProd (encProd encUnary encBits) (encProd (encProd encIdx encIdx) encBits)) encBool :=
    ComputableInPolyTime.finite_cases
      (tag := fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) => x.2.1)
      (tagEncoding := encProd encIdx encIdx)
      (branch := fun q _ => decide (q.1 = p.1 ∧ q.2 = p.2))
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      fun _ => ComputableInPolyTime.const _
  realize_ppt

/-- On any finite index type `ι`, static pairwise `SingleServerCPIR.IsCompPrivate` implies
adaptive `SingleServerCPIR.IsChosenIndexPrivate` for every index encoding `encIdx`. -/
theorem SingleServerCPIR.isChosenIndexPrivate_of_isCompPrivate_of_finite {ι β : Type} [Finite ι]
    {P : SingleServerCPIR ι β} (encIdx : ι ↪ List Bool) (hPriv : P.IsCompPrivate) :
    P.IsChosenIndexPrivate encIdx := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro A hA
  let Dpair (p : ι × ι) : Crypto.Distinguisher := fun κ q => do
    let ((i₀, i₁), st) ← A.choose κ
    if i₀ = p.1 ∧ i₁ = p.2 then A.guess κ st q else pure false
  have hsum_succ (bit : Bool) (κ : ℕ) :
      (Game.succProbability (ProbComp.eval (P.chosenIndexGame A bit κ)) : ℝ) =
        ∑ p : ι × ι, (Game.succProbability (distinguishingGame
          (ProbComp.eval (P.serverQuery κ (if bit then p.2 else p.1))) (Dpair p κ)) : ℝ) := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
      SingleServerCPIR.chosenIndexGame_eq, distinguishingGame_eq_bind, Dpair, pmf_norm]
    rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
    congr 1
    have hterm (p : ι × ι) :
        ((ProbComp.eval (P.serverQuery κ (if bit then p.2 else p.1))).bind fun q =>
          (ProbComp.eval (A.choose κ)).bind fun c =>
            ProbComp.eval (if c.1.1 = p.1 ∧ c.1.2 = p.2 then A.guess κ c.2 q else pure false)
          ) true =
        ((ProbComp.eval (A.choose κ)).bind fun c =>
          if c.1 = p then (ProbComp.eval (P.serverQuery κ (if bit then c.1.2 else c.1.1))).bind
            fun q => ProbComp.eval (A.guess κ c.2 q)
          else PMF.pure false) true := by
      rw [PMF.bind_comm]
      refine congrArg (· true) (congrArg (PMF.bind _) (funext fun x => ?_))
      rcases x with ⟨⟨i₀, i₁⟩, st⟩
      by_cases hp : (i₀, i₁) = p
      · subst hp
        simp
      · have hne : ¬ (i₀ = p.1 ∧ i₁ = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [hp, hne, PMF.bind_const]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    simp only [PMF.bind_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun c => ?_
    rw [← Finset.mul_sum, Finset.sum_eq_single_of_mem c.1 (Finset.mem_univ _) fun b _ hb => by
      simp [Ne.symm hb]]
    simp
  have hle (κ : ℕ) :
      Game.advantage (ProbComp.eval (P.chosenIndexGame A false κ))
          (ProbComp.eval (P.chosenIndexGame A true κ)) ≤
        ∑ p : ι × ι,
          Game.advantage
            (distinguishingGame (ProbComp.eval (P.serverQuery κ p.1)) (Dpair p κ))
            (distinguishingGame (ProbComp.eval (P.serverQuery κ p.2)) (Dpair p κ)) := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hsum_succ false κ, hsum_succ true κ,
      ← Finset.sum_sub_distrib, NNReal.coe_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun p _ => (Game.coe_advantage _ _).symm)
  exact negligible_of_le (by
    rw [show (fun κ => ∑ p : ι × ι, _) = ∑ p : ι × ι, (fun κ => Game.advantage _ _) from
      (Finset.sum_fn _ _).symm]
    exact Negligible.sum Finset.univ fun p _ =>
      hPriv p.1 p.2 (Dpair p) (isPPT_pairCondDistinguisher hA p)) hle

/-! ### 3. Indicator-Vector Helpers -/

/-- One-hot Boolean indicator list of length `len` with `true` at position `idx` and `false`
elsewhere. -/
@[expose] def oneHotBits (len : ℕ) (idx : Fin len) : List Bool :=
  (List.finRange len).map (fun j => decide (j = idx))

/-- Length of `oneHotBits len idx` is `len`. -/
@[simp] theorem length_oneHotBits (len : ℕ) (idx : Fin len) :
    (oneHotBits len idx).length = len := by
  simp [oneHotBits]

/-- Entry `j` of `oneHotBits len idx` is `decide (j = idx.val)`. -/
@[simp] theorem getElem_oneHotBits {len : ℕ} (idx : Fin len) (j : ℕ)
    (hj : j < (oneHotBits len idx).length) :
    (oneHotBits len idx)[j] = decide (j = idx.val) := by
  simp [oneHotBits, Fin.ext_iff]

end Cslib.Crypto.Protocols.PIR.Computational
