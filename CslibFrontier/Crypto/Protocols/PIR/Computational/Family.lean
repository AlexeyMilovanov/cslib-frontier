/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Growing Families of Single-Server Computational PIR Protocols

Asymptotic single-server computational Private Information Retrieval (cPIR), tracked under #12909
and motivated by [KushilevitzOstrovsky1997]: the database index type `ι n` and entry type `β n` may
grow with the security parameter `n`, so that communication can be compared against the database
size `N(n)` as `n → ∞` while privacy holds against uniform strict-PPT adversaries.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily`: security-parameter-indexed
  family of one-round single-server cPIR protocols over databases `ι n → β n`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.ofSeq`: family running the
  `n`-th member of a sequence of fixed-shape protocols at security parameter `n`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsCorrect`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsStatCorrect`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.HasCommBound`: pointwise
  correctness and worst-case communication.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsCompPrivate`: computational
  indistinguishability of server queries along every pair of polynomial-time index sequences.
* `Cslib.Crypto.Protocols.PIR.Computational.ChosenIndexAdversaryFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsChosenIndexPrivate`: adaptive
  chosen-index privacy over growing index types against uniform strict-PPT adversaries.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsEfficient`: honest-party
  efficiency (strict-PPT query generation, polynomial-time answer and reconstruction).
* `Cslib.Crypto.Protocols.PIR.Computational.encFinNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.oneHotNat`: binary index encoding and one-hot
  selector helpers for growing families.
* `Cslib.Crypto.Protocols.PIR.Computational.flatToMatrixIdx`,
  `Cslib.Crypto.Protocols.PIR.Computational.flatToMatrixDb`: row-major flattening between
  `Fin (s ^ 2)` and `Fin s × Fin s`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.isCorrect_ofSeq`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.isStatCorrect_ofSeq`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.hasCommBound_ofSeq`: lifting
  pointwise guarantees.
* `SingleServerCPIRFamily.IsChosenIndexPrivate.isCompPrivate`: adaptive chosen-index privacy
  implies query privacy along polynomial-time index sequences.
* `SingleServerCPIRFamily.isChosenIndexPrivate_of_serverQuery`: transfers adaptive chosen-index
  privacy from a fixed-type word-indexed protocol `Q` whose server query agrees in law on encoded
  indices `encIdx n i`.
* `SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family`,
  `SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family`: `Encryption.INDCPAOn` (and
  `Encryption.WordINDCPA`) imply adaptive chosen-index privacy for every family whose server query
  matches `pkCiphertextQuery` on a polynomial-time encoder.
* `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_oneHotNat`: polynomial-time
  one-hot encoding.
* `Cslib.Crypto.Protocols.PIR.Computational.ofFn_flatToMatrixDb_row`: row-slice identity for
  row-major square-matrix views.

## Scope and modeling boundaries

* **Uniform model**: `IsCompPrivate` quantifies only over partial index sequences whose optional
  encodings are polynomial-time computable from `1ⁿ`, matching `ComputationallyIndistinguishable`.
* **Empty-fiber safety**: Both `IsCompPrivate` and `IsChosenIndexPrivate` allow an adversary to
  abstain (`none`) at individual security parameters `n` (in particular, when `ι n` is empty, e.g.
  `s 0 = 0` for `ι n = Fin (s n ^ 2)`). On abstention both challenge games produce identical output
  distributions (advantage `0`), so an empty fiber `ι n₀` never collapses privacy across inhabited
  fibers `ι n`.
* **Non-collapsing chosen-index privacy**: Because `ι n` may grow with `n`, the `WordINDCPA` bridge
  requires a genuine polynomial-time index-to-plaintext encoder `encodeWord`, rather than finite
  case dispatch as in `wordINDCPA_chosenIndexPrivate_of_finite`.

## References

This module is an **original** asymptotic family interface complementing
`CslibFrontier.Crypto.Protocols.PIR.Computational.Basic` (no internal theorem numbers from
[KushilevitzOstrovsky1997] are claimed).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal Encryption

/-- A security-parameter-indexed family of one-round single-server computational PIR protocols
over databases `ι n → β n` (entries default to `Bool`). -/
structure SingleServerCPIRFamily (ι : ℕ → Type) (β : ℕ → Type := fun _ => Bool) where
  /-- Randomized query generation on security parameter `n` and index `i : ι n`, returning
  `(state, serverQuery)`. -/
  query : (n : ℕ) → ι n → ProbComp (List Bool × List Bool)
  /-- Deterministic server answer on security parameter `n`, database `x`, and query `q`. -/
  answer : (n : ℕ) → (ι n → β n) → List Bool → List Bool
  /-- Deterministic reconstruction on security parameter `n`, index `i`, state, and answer. -/
  reconstruct : (n : ℕ) → ι n → List Bool → List Bool → β n

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- The family whose member at security parameter `n` is the `n`-th fixed-shape protocol `P n`,
run at security parameter `n`. -/
def ofSeq (P : ∀ n, SingleServerCPIR (ι n) (β n)) : SingleServerCPIRFamily ι β where
  query n := (P n).query n
  answer n := (P n).answer n
  reconstruct n := (P n).reconstruct n

/-- One-round execution at security parameter `n` on database `x` and index `i`. -/
def run (P : SingleServerCPIRFamily ι β) (n : ℕ) (x : ι n → β n) (i : ι n) :
    ProbComp (β n) := do
  let (st, q) ← P.query n i
  return P.reconstruct n i st (P.answer n x q)

/-- Unfolding equation for `SingleServerCPIRFamily.run`. -/
theorem run_eq (P : SingleServerCPIRFamily ι β) (n : ℕ) (x : ι n → β n) (i : ι n) :
    P.run n x i = (do
      let (st, q) ← P.query n i
      return P.reconstruct n i st (P.answer n x q)) := by
  rw [run]

/-- Marginal distribution of the query word sent to the server. -/
def serverQuery (P : SingleServerCPIRFamily ι β) (n : ℕ) (i : ι n) :
    ProbComp (List Bool) :=
  Prod.snd <$> P.query n i

/-- Unfolding equation for `SingleServerCPIRFamily.serverQuery`. -/
theorem serverQuery_eq (P : SingleServerCPIRFamily ι β) (n : ℕ) (i : ι n) :
    P.serverQuery n i = Prod.snd <$> P.query n i := by
  rw [serverQuery]

/-- Perfect correctness at every security parameter, database, and index. -/
@[expose] def IsCorrect (P : SingleServerCPIRFamily ι β) : Prop :=
  ∀ n x i, ProbComp.eval (P.run n x i) = PMF.pure (x i)

/-- `δ`-statistical correctness: at security parameter `n` the output is within statistical
distance `δ n` of the requested entry. -/
@[expose] def IsStatCorrect (P : SingleServerCPIRFamily ι β) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ n x i, CloseTo (ProbComp.eval (P.run n x i)) (PMF.pure (x i)) (δ n)

/-- Worst-case communication bound `B n` on query plus answer wire length. -/
@[expose] def HasCommBound (P : SingleServerCPIRFamily ι β) (B : ℕ → ℕ) : Prop :=
  ∀ n x i r q, (r, q) ∈ (ProbComp.eval (P.query n i)).support →
    q.length + (P.answer n x q).length ≤ B n

/-- Uniform asymptotic query privacy over growing database shapes, novel to this library: along
every pair of partial index sequences `i₀, i₁ : ∀ n, Option (ι n)` whose optional `encIdx n`
encodings are polynomial-time computable from `1ⁿ` (under `encSilentOption encBits`), the
server-query ensembles at security parameters where both sequences are `some` (and `PMF.pure []`
otherwise) are computationally indistinguishable against uniform strict-PPT distinguishers. Using
`Option (ι n)` prevents a single empty fiber `ι n₀` from collapsing the definition vacuously across
inhabited fibers. Compared with standard single-server cPIR privacy (motivated by
[KushilevitzOstrovsky1997]), this quantifies over uniform polytime index sequences rather than
non-uniform advice. Plausible: unconditionally satisfied by whole-database download, implied by
`IsChosenIndexPrivate` (`IsChosenIndexPrivate.isCompPrivate`), and falsified by index-leaking
families (including families with an empty `n = 0` fiber). -/
@[expose] def IsCompPrivate (P : SingleServerCPIRFamily ι β) (encIdx : ∀ n, ι n ↪ List Bool) :
    Prop :=
  ∀ i₀ i₁ : ∀ n, Option (ι n),
    ComputableInPolyTime (fun n => (i₀ n).map (encIdx n)) encUnary (encSilentOption encBits) →
    ComputableInPolyTime (fun n => (i₁ n).map (encIdx n)) encUnary (encSilentOption encBits) →
    ComputationallyIndistinguishable
      (fun n => match i₀ n, i₁ n with
        | some a₀, some _ => ProbComp.eval (P.serverQuery n a₀)
        | _, _ => PMF.pure [])
      (fun n => match i₀ n, i₁ n with
        | some _, some a₁ => ProbComp.eval (P.serverQuery n a₁)
        | _, _ => PMF.pure [])

section OfSeq

variable {P : ∀ n, SingleServerCPIR (ι n) (β n)}

/-- The query of `ofSeq P` at `n` is `(P n).query n`. -/
@[simp] theorem query_ofSeq (n : ℕ) (i : ι n) : (ofSeq P).query n i = (P n).query n i := by
  rw [ofSeq]

/-- The answer of `ofSeq P` at `n` is `(P n).answer n`. -/
@[simp] theorem answer_ofSeq (n : ℕ) (x : ι n → β n) (q : List Bool) :
    (ofSeq P).answer n x q = (P n).answer n x q := by
  rw [ofSeq]

/-- The reconstruction of `ofSeq P` at `n` is `(P n).reconstruct n`. -/
@[simp] theorem reconstruct_ofSeq (n : ℕ) (i : ι n) (st ans : List Bool) :
    (ofSeq P).reconstruct n i st ans = (P n).reconstruct n i st ans := by
  rw [ofSeq]

/-- The server query of `ofSeq P` at `n` is the server query of `P n` at `n`. -/
@[simp] theorem serverQuery_ofSeq (n : ℕ) (i : ι n) :
    (ofSeq P).serverQuery n i = (P n).serverQuery n i := by
  rw [serverQuery, ofSeq, SingleServerCPIR.serverQuery_eq]

/-- Pointwise perfect correctness lifts to the family. -/
theorem isCorrect_ofSeq (h : ∀ n, (P n).IsCorrect) : (ofSeq P).IsCorrect := by
  intro n x i
  simpa only [run_eq, query_ofSeq, answer_ofSeq, reconstruct_ofSeq, ← SingleServerCPIR.run_eq]
    using h n n x i

/-- Pointwise statistical correctness lifts to the family: if member `n` is `δs n`-correct, then
the family is correct with error `δs n n` at security parameter `n`. -/
theorem isStatCorrect_ofSeq {δs : ℕ → ℕ → ℝ≥0} (h : ∀ n, (P n).IsStatCorrect (δs n)) :
    (ofSeq P).IsStatCorrect fun n => δs n n := by
  intro n x i
  simpa only [run_eq, query_ofSeq, answer_ofSeq, reconstruct_ofSeq, ← SingleServerCPIR.run_eq]
    using h n n x i

/-- Pointwise communication bounds lift to the family: if member `n` has bound `Bs n`, then the
family has bound `Bs n n` at security parameter `n`. -/
theorem hasCommBound_ofSeq {Bs : ℕ → ℕ → ℕ} (h : ∀ n, (P n).HasCommBound (Bs n)) :
    (ofSeq P).HasCommBound fun n => Bs n n :=
  fun n x i r q hsupp => h n n x i r q hsupp

end OfSeq

/-- Enlarging the communication bound preserves `HasCommBound`. -/
theorem HasCommBound.mono {P : SingleServerCPIRFamily ι β} {B B' : ℕ → ℕ}
    (h : P.HasCommBound B) (hle : ∀ n, B n ≤ B' n) : P.HasCommBound B' :=
  fun n x i r q hsupp => (h n x i r q hsupp).trans (hle n)

end SingleServerCPIRFamily

/-! ### Adaptive Chosen-Index Privacy over Growing Index Types -/

/-- An adaptive chosen-index adversary against a family over index types `ι n`: at parameter `n`
it either chooses two challenge indices in `ι n` and a state word (`some ((i₀, i₁), st)`), or
abstains (`none`, in particular whenever `ι n` is empty), then receives a server query and outputs
a bit. -/
structure ChosenIndexAdversaryFamily (ι : ℕ → Type) where
  /-- Choose two challenge indices `(i₀, i₁)` and save a state word, or `none` to
  abstain at security parameter `n`. -/
  choose : (n : ℕ) → ProbComp (Option (Encryption.ChoiceOut (ι n)))
  /-- Receive the saved state and the server query, then output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict-PPT admissibility: the encoded choice phase (replacing chosen indices by their
`encIdx n` images, encoded under `encSilentOption (Encryption.encChoiceOut encBits)`) and the guess
phase are uniform strict PPT under unary `n`. -/
@[expose] def ChosenIndexAdversaryFamily.IsPPT {ι : ℕ → Type} (encIdx : ∀ n, ι n ↪ List Bool)
    (A : ChosenIndexAdversaryFamily ι) : Prop :=
  IsPPTOn encUnary (encSilentOption (Encryption.encChoiceOut encBits))
      (fun n =>
        (Option.map fun c =>
          { msg₀ := encIdx n c.msg₀, msg₁ := encIdx n c.msg₁, state := c.state }) <$>
            A.choose n) ∧
    IsPPTOn Encryption.encGuessInput encBool (fun ⟨n, st, q⟩ => A.guess n st q)

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- The adaptive chosen-index privacy experiment for a family `P`: if `A.choose n` abstains
(`none`), both experiments return `false`; otherwise the server query is generated for `i₁` (when
`bit = true`) or `i₀` (when `bit = false`) and passed to `A.guess`. -/
def chosenIndexGame (P : SingleServerCPIRFamily ι β) (A : ChosenIndexAdversaryFamily ι)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let c ← A.choose n
  match c with
  | none => return false
  | some choice =>
    let q ← P.serverQuery n (if bit then choice.msg₁ else choice.msg₀)
    A.guess n choice.state q

/-- Unfolding equation for `SingleServerCPIRFamily.chosenIndexGame`. -/
theorem chosenIndexGame_eq (P : SingleServerCPIRFamily ι β) (A : ChosenIndexAdversaryFamily ι)
    (bit : Bool) (n : ℕ) :
    P.chosenIndexGame A bit n = (do
      let c ← A.choose n
      match c with
      | none => return false
      | some choice =>
        let q ← P.serverQuery n (if bit then choice.msg₁ else choice.msg₀)
        A.guess n choice.state q) := by
  rw [chosenIndexGame]
  rfl

/-- Adaptive chosen-index computational privacy for a growing family, novel to this library: every
uniform strict-PPT `ChosenIndexAdversaryFamily` (choosing `some ((i₀, i₁), st)` over `ι n` under
`encIdx n`, or abstaining with `none` so empty fibers `ι n₀` do not collapse the adversary type)
has negligible advantage in distinguishing queries for `i₀` and `i₁`. Compared with standard
single-server cPIR privacy (motivated by [KushilevitzOstrovsky1997]), this uses a uniform
strict-PPT two-stage game over growing encoded indices `ι n`. Plausible: unconditionally satisfied
by whole-database download, implies `IsCompPrivate` (`IsChosenIndexPrivate.isCompPrivate`), implied
by `Encryption.WordINDCPA` via `wordINDCPA_chosenIndexPrivate_family`, and falsified by
index-leaking families (including families with an empty `n = 0` fiber). -/
@[expose] def IsChosenIndexPrivate (P : SingleServerCPIRFamily ι β)
    (encIdx : ∀ n, ι n ↪ List Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (P.chosenIndexGame A false n))
    (fun A n => ProbComp.eval (P.chosenIndexGame A true n))
    (ChosenIndexAdversaryFamily.IsPPT encIdx)

/-- Adaptive chosen-index privacy implies query privacy along every pair of partial polynomial-time
index sequences. -/
theorem IsChosenIndexPrivate.isCompPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} (h : P.IsChosenIndexPrivate encIdx) :
    P.IsCompPrivate encIdx := by
  intro i₀ i₁ h₀ h₁ D hD
  let A : ChosenIndexAdversaryFamily ι :=
    { choose := fun n =>
        match i₀ n, i₁ n with
        | some a₀, some a₁ => pure (some { msg₀ := a₀, msg₁ := a₁, state := [] })
        | _, _ => pure none
      guess := fun n _ q => D n q }
  have hA : A.IsPPT encIdx := by
    refine ⟨?_, ?_⟩
    · have hpure : ∀ n,
          ((Option.map fun c =>
              { msg₀ := encIdx n c.msg₀, msg₁ := encIdx n c.msg₁, state := c.state }) <$>
            A.choose n) =
            pure (Option.elim ((i₀ n).map (encIdx n)) none fun w₀ =>
              Option.elim ((i₁ n).map (encIdx n)) none fun w₁ =>
                some ({ msg₀ := w₀, msg₁ := w₁, state := [] } :
                  Encryption.ChoiceOut (List Bool))) := by
        intro n
        dsimp only [A]
        cases i₀ n <;> cases i₁ n <;> rfl
      simp only [hpure]
      realize_ppt
    · unfold Encryption.encGuessInput
      dsimp only [A]
      realize_ppt
  refine Eq.mp ?_ (h A hA)
  congr 1
  funext n
  cases h0 : i₀ n <;> cases h1 : i₁ n
  · simp [A, chosenIndexGame_eq, h0, h1, pmf_norm]
  · simp [A, chosenIndexGame_eq, h0, h1, pmf_norm]
  · simp [A, chosenIndexGame_eq, h0, h1, pmf_norm]
  · simp [A, chosenIndexGame_eq, h0, h1, distinguishingGame_eq_bind, pmf_norm]

/-- Transfer of adaptive chosen-index privacy: if a fixed-type protocol `Q` over index words is
chosen-index private and `P`'s server query at `i` agrees in law with `Q`'s server query at
`encIdx n i`, then `P` is chosen-index private. -/
theorem isChosenIndexPrivate_of_serverQuery {γ : Type} {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} {Q : SingleServerCPIR (List Bool) γ}
    (hQ : Q.IsChosenIndexPrivate encBits)
    (hq : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (Q.serverQuery n (encIdx n i))) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  let A' : ChosenIndexAdversary (List Bool) :=
    { choose := fun n =>
        (fun o : Option (Encryption.ChoiceOut (List Bool)) =>
          o.elim { msg₀ := [], msg₁ := [], state := [false] }
            fun c => ⟨c.toMessagePair, true :: c.state⟩) <$>
          ((Option.map fun c : Encryption.ChoiceOut (ι n) =>
            ({ msg₀ := encIdx n c.msg₀, msg₁ := encIdx n c.msg₁, state := c.state } :
              Encryption.ChoiceOut (List Bool))) <$> A.choose n)
      guess := fun n st q => if st.headD false then A.guess n st.tail q else pure false }
  have hA' : A'.IsPPT encBits := by
    rcases hA with ⟨hchoose, hguess⟩
    unfold Encryption.encGuessInput at hguess
    refine ⟨?_, ?_⟩
    · dsimp only [A']
      realize_ppt
    · unfold Encryption.encGuessInput
      dsimp only [A']
      realize_ppt
  refine Eq.mp ?_ (hQ A' hA')
  congr 1
  funext n
  have hgame : ∀ bit, ProbComp.eval (Q.chosenIndexGame A' bit n) =
      ProbComp.eval (P.chosenIndexGame A bit n) := by
    intro bit
    simp only [SingleServerCPIR.chosenIndexGame_eq, chosenIndexGame_eq, A', pmf_norm]
    congr 1 with c
    rcases c with _ | ⟨⟨i₀, i₁⟩, st⟩
    · simp [pmf_norm]
    · cases bit <;> simp [hq, pmf_norm]
  exact congrArg₂ Game.advantage (hgame false) (hgame true)

private def chosenIndexFamilyToWordAdversary (encIdx : ∀ n, ι n ↪ List Bool)
    (encodeWord : ℕ → List Bool → List Bool) (A : ChosenIndexAdversaryFamily ι) :
    Encryption.WordAdversary where
  choose n pk :=
    (fun o : Option (Encryption.ChoiceOut (List Bool)) =>
      o.elim { msg₀ := [], msg₁ := [], state := [false] } fun c =>
        { msg₀ := encodeWord n c.msg₀, msg₁ := encodeWord n c.msg₁,
          state := true :: encProd encBits encBits (pk, c.state) }) <$>
      ((Option.map fun c : Encryption.ChoiceOut (ι n) =>
        ({ msg₀ := encIdx n c.msg₀, msg₁ := encIdx n c.msg₁, state := c.state } :
          Encryption.ChoiceOut (List Bool))) <$> A.choose n)
  guess n st ct :=
    if st.headD false then
      A.guess n (dropDelimited st.tail) (encProd encBits encBits (undelimit st.tail, ct))
    else
      pure false

private theorem isPPT_chosenIndexFamilyToWordAdversary {encIdx : ∀ n, ι n ↪ List Bool}
    {encodeWord : ℕ → List Bool → List Bool} {A : ChosenIndexAdversaryFamily ι}
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hA : A.IsPPT encIdx) :
    (chosenIndexFamilyToWordAdversary encIdx encodeWord A).IsPPT := by
  rcases hA with ⟨hchoose, hguess⟩
  unfold Encryption.encGuessInput at hguess
  refine ⟨?_, ?_⟩
  · realize_ppt [chosenIndexFamilyToWordAdversary]
  · unfold Encryption.encGuessInput
    realize_ppt [chosenIndexFamilyToWordAdversary]

/-- `Encryption.INDCPAOn` implies family chosen-index privacy: if `(keyGen, encryptWord)` is
`INDCPAOn valid`-secure and the family's server query at `i : ι n` is the public-key ciphertext
query on `encodeWord n (encIdx n i)`, for a polynomial-time encoder `encodeWord` whose outputs on
valid encoded indices satisfy `valid`, then the family is adaptively chosen-index private. -/
theorem indcpaOn_chosenIndexPrivate_family {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (hIND : Encryption.INDCPAOn valid encBits keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hvalid : ∀ n pk (i₀ i₁ : ι n),
      valid n pk (encodeWord n (encIdx n i₀)) (encodeWord n (encIdx n i₁)) = true)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeWord n (encIdx n i)))) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  have hadv := hIND (chosenIndexFamilyToWordAdversary encIdx encodeWord A)
    (isPPT_chosenIndexFamilyToWordAdversary henc hA)
  suffices hEq : ∀ bit n,
      ProbComp.eval
          (Encryption.gameOn valid keyGen encryptWord
            (chosenIndexFamilyToWordAdversary encIdx encodeWord A) bit n) =
        ProbComp.eval (P.chosenIndexGame A bit n) by
    simpa only [hEq false, hEq true] using hadv
  intro bit n
  rw [Encryption.eval_gameOn]
  simp only [chosenIndexFamilyToWordAdversary, chosenIndexGame, pmf_norm]
  pmf_swap
  rename_i c
  rcases c with _ | ⟨⟨i₀, i₁⟩, st⟩
  · simp only [Option.map_none, Option.elim_none, pmf_norm]
    split_ifs <;> simp [pmf_norm]
  · simp only [Option.map_some, Option.elim_some, hvalid n _ i₀ i₁, ↓reduceIte,
      List.headD_cons, List.tail_cons, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
      pmf_norm]
    rw [hquery n (if bit then i₁ else i₀), pkCiphertextQuery_eq]
    simp only [pmf_norm]
    cases bit <;> rfl

/-- `Encryption.WordINDCPA` implies family chosen-index privacy: if `(keyGen, encryptWord)` is
`WordINDCPA`-secure and the family's server query at `i : ι n` is the public-key ciphertext query
on `encodeWord n (encIdx n i)`, for a polynomial-time encoder `encodeWord` producing equal-length
plaintexts on valid encoded indices `encIdx n i`, then the family is adaptively chosen-index
private. -/
theorem wordINDCPA_chosenIndexPrivate_family {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlen : ∀ n (i₀ i₁ : ι n), (encodeWord n (encIdx n i₀)).length =
      (encodeWord n (encIdx n i₁)).length)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeWord n (encIdx n i)))) :
    P.IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_family hIND henc (fun n _ i₀ i₁ => by simp [hlen n i₀ i₁]) hquery

/-! ### Honest-Party Efficiency -/

/-- Honest-party efficiency of a family with respect to index, database, and entry encodings:
query generation is uniform strict PPT on `(1ⁿ, i)` (`encSigma encUnary encIdx`, framing `n` in
unary and leaving `i` unframed), and server answer and client reconstruction are polynomial-time on
their framed `encSigma` / `encProd` inputs. -/
structure IsEfficient (P : SingleServerCPIRFamily ι β) (encIdx : ∀ n, ι n ↪ List Bool)
    (encDb : ∀ n, (ι n → β n) ↪ List Bool) (encβ : ∀ n, β n ↪ List Bool) : Prop where
  /-- Query generation is uniform strict PPT. -/
  query_isPPT :
    IsPPTOn (encSigma encUnary encIdx) (encProd encBits encBits) (fun ⟨n, i⟩ => P.query n i)
  /-- The server answer is polynomial-time on `(1ⁿ, database, query)`. -/
  answer_polyTime :
    ComputableInPolyTime
      (fun ⟨n, x, q⟩ => P.answer n x q)
      (encSigma encUnary (fun n => encProd (encDb n) encBits)) encBits
  /-- Client reconstruction is polynomial-time on `(1ⁿ, index, state, answer)`. -/
  reconstruct_polyTime :
    ComputableInPolyTime
      (fun ⟨n, i, st, ans⟩ => encβ n (P.reconstruct n i st ans))
      (encSigma encUnary (fun n => encProd (encIdx n) (encProd encBits encBits))) encBits

end SingleServerCPIRFamily

/-! ### Binary Index, One-Hot, and Row-Major Matrix Helpers -/

/-- Binary encoding of `Fin N` via its natural value (`encNat i.val`). -/
@[expose] def encFinNat (N : ℕ) : Fin N ↪ List Bool :=
  ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

@[simp] theorem encFinNat_apply (N : ℕ) (i : Fin N) : encFinNat N i = encNat i.val := rfl

/-- One-hot Boolean list of length `len` with `true` at position `j`. -/
@[expose] def oneHotNat (len j : ℕ) : List Bool :=
  (List.range len).map fun t => decide (t = j)

/-- Length of `oneHotNat len j` is `len`. -/
@[simp] theorem length_oneHotNat (len j : ℕ) : (oneHotNat len j).length = len := by
  simp [oneHotNat]

/-- `oneHotBits len idx` equals `oneHotNat len idx.val`. -/
theorem oneHotBits_eq_oneHotNat (len : ℕ) (idx : Fin len) :
    oneHotBits len idx = oneHotNat len idx.val := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [oneHotNat]

/-- `oneHotNat` is polynomial-time for unary `len` and binary `j`. -/
@[fun_prop]
theorem computableInPolyTime_oneHotNat {γ : Type} {encIn : γ ↪ List Bool} {len j : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => oneHotNat (len x) (j x)) encIn encBits := by
  have hf : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 = q.1))
      (encProd encNat encUnary) encBool := by
    have _ : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encProd encNat encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
    realize_ppt
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hf hj (by realize_ppt))

/-- Row-major reindexing of a flat index `Fin (s ^ 2)` into a 2D `s × s` matrix index. -/
@[expose] def flatToMatrixIdx (s : ℕ) (i : Fin (s ^ 2)) : Fin s × Fin s :=
  finProdFinEquiv.symm (i.cast (sq s))

/-- Row-major view of a flat database `Fin (s ^ 2) → α` as an `s × s` matrix. -/
@[expose] def flatToMatrixDb {α : Type} (s : ℕ) (x : Fin (s ^ 2) → α) : Fin s × Fin s → α :=
  fun p => x ((finProdFinEquiv p).cast (sq s).symm)

@[simp] theorem flatToMatrixDb_flatToMatrixIdx {α : Type} (s : ℕ) (x : Fin (s ^ 2) → α)
    (i : Fin (s ^ 2)) :
    flatToMatrixDb s x (flatToMatrixIdx s i) = x i := by
  rw [flatToMatrixDb, flatToMatrixIdx, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl]; rfl

/-- Row coordinate of `flatToMatrixIdx s i` is `i.val / s`. -/
theorem val_flatToMatrixIdx_fst (s : ℕ) (i : Fin (s ^ 2)) :
    (flatToMatrixIdx s i).1.val = i.val / s := by
  simp [flatToMatrixIdx, finProdFinEquiv_symm_apply, Fin.divNat]

/-- Column coordinate of `flatToMatrixIdx s i` is `i.val % s`. -/
theorem val_flatToMatrixIdx_snd (s : ℕ) (i : Fin (s ^ 2)) :
    (flatToMatrixIdx s i).2.val = i.val % s := by
  simp [flatToMatrixIdx, finProdFinEquiv_symm_apply, Fin.modNat]

/-- Row `a` of `flatToMatrixDb s x` is the length-`s` slice of `List.ofFn x` at offset `a * s`. -/
theorem ofFn_flatToMatrixDb_row {α : Type} (s : ℕ) (x : Fin (s ^ 2) → α) (a : Fin s) :
    List.ofFn (fun j : Fin s => flatToMatrixDb s x (a, j)) =
      ((List.ofFn x).drop (a.val * s)).take s := by
  apply List.ext_getElem
  · have ha := a.isLt
    have : a.val * s + s ≤ s ^ 2 := by rw [sq]; nlinarith
    simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro j h₁ h₂
    have hj : j < s := by simpa only [List.length_ofFn] using h₁
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, flatToMatrixDb]
    congr 1
    ext
    simp [finProdFinEquiv_apply_val]
    ring

end Cslib.Crypto.Protocols.PIR.Computational
