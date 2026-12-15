/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Sampled
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls

/-!
# Computational emulation of quantum UC protocols

These are original library definitions for the typed, fixed-party model in #17208.
Both games run the untruncated `qExec` with common party and control ports.
The network ports and private registers may differ. Port types may grow with the
security parameter. A certificate requires one word program for the whole family,
run with the imported reply limit `replyBound`. Each interface has normalizers at each
parameter. Uniform normalization across parameters needs a separate proof.

As in classical computational UC, a witness must admit the simulator at the target
and carry each admitted test through the replacement. Extra budgets belong to the
profiles. A call bound alone cannot certify polynomial time.

The default auxiliary input comes from a uniform strict-PPT sampler as in classical
computational UC. The stronger advice comparison permits arbitrary polynomial-length
classical words. Both profiles require a uniform QPT implementation of the tester with
a zero-initialized quantum register. Reachable reply caps for the two links of a closed
execution are separate hypotheses when certifying the cost of the whole run (#10521).

## Main definitions

* `Profile.Tests` uses `DepQEnvironmentOn.diagonal Z` for growing ports. At parameter
  `k`, this picks both the initial state and the program of environment `Z k` at `k`.
* `Profile.Eligible` and `Profile.Tests` require strict QPT even when the profile imposes
  no further restrictions. The profile may restrict the set of tests, even to the empty set.
* `Profile.bounded` requires `Presentation.ReplyBounded`, `Adversary.Calls` and
  `Tester.PolyCalls`. `Profile.importBounded` replaces the adversary call budget with
  `Adversary.ImportedCalls`, excluding private samples and device operations.
* `WitnessWith` pairs simulator eligibility and test admission with an output comparison.
  `Witness` uses the uniform strict-PPT sampler comparison.
* `EmulatesOn` chooses one eligible simulator per eligible adversary before the static
  corruption set, tester and auxiliary-input sampler are chosen. The simulator may use the
  corruption set as an input during execution.
* `AdviceEmulatesOn` asks for the same simulator on every polynomial-length sequence of
  classical words. The tester still starts with zeroed wires.

## Main results

* `Profile.Eligible.importBounded` passes from a bound on all requests to the same bound
  on calls to imported machines.
* `WitnessWith.transport` transfers a witness when the two outer executions agree with
  the two inner executions on one admitted test.
* `EmulatesOn.trans` uses the first witness to carry each test to the middle profile.
* `WitnessWith.toWitness` keeps the same simulator when restricting advice to uniform
  strict-PPT samplers. This gives `AdviceEmulatesOn.toEmulatesOn`.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

namespace Computational

open Cslib.Quantum DepWordInterface

/-- Encoding and wire order of a family of ports. -/
structure Presentation {ι : ℕ → Type} (L S : (k : ℕ) → ι k → Type) where
  /-- Word encodings for requests and replies. -/
  words : DepWordInterface S
  /-- Number of wires lent with each request. -/
  card : ∀ k, ι k → ℕ
  /-- Positions of the lent wires in the request register. -/
  lend : ∀ k q, L k q ≃ Fin (card k q)

/-- The environment-facing interface shared across replacements. -/
structure Boundary (n : ℕ) where
  /-- Input to a party. -/
  input : ℕ → Type
  /-- Reply from a party. -/
  output : ℕ → Type
  /-- Control request to the adversary. -/
  query : ℕ → Type
  /-- Reply on the control port. -/
  reply : ℕ → Type
  /-- Wires lent to the addressed party. -/
  partyLend : (k : ℕ) → ℕ → Fin n × input k → Type
  /-- Wires lent with a control request. -/
  controlLend : (k : ℕ) → ℕ → query k → Type
  /-- Presentation of the party port at the security parameter. -/
  party : Presentation (fun k => partyLend k k) (fun k => partySpec n (input k) (output k))
  /-- Presentation of the control port at the security parameter. -/
  control : Presentation (fun k => controlLend k k) (fun k => netSpec (query k) (reply k))

/-- A protocol's network port before routing corrupt parties. -/
structure Network where
  /-- Network request to the protocol. -/
  query : ℕ → Type
  /-- Protocol reply to a network request. -/
  reply : ℕ → Type
  /-- Wires lent with a network request. -/
  lend : (k : ℕ) → ℕ → query k → Type

variable {n : ℕ} (B : Boundary n) (N : Network)

/-- A family of native adversaries with growing port types. -/
abbrev Adversary := ∀ k, QExecAdversary n (B.input k) (B.output k) (N.query k) (N.reply k)
  (B.query k) (B.reply k) (B.partyLend k) (N.lend k) (B.controlLend k)

/-- The same environment type is used on both sides of a witness. -/
abbrev Tester := ∀ k, QEnvironment n (B.input k) (B.output k) (B.query k) (B.reply k)
  (B.partyLend k) (B.controlLend k)

/-- Bundle the protocol's private register with the native protocol. -/
structure Family where
  /-- Private wires indexed by the family parameter and the execution parameter. -/
  reg : ℕ → ℕ → Type
  [wires : ∀ k j, Wires (reg k j)]
  /-- Protocol at each family parameter. -/
  protocol : ∀ k, QProtocol n (B.input k) (B.output k) (N.query k) (N.reply k)
    (reg k) (B.partyLend k) (N.lend k)

attribute [instance] Family.wires

/-- One static corruption set for the entire family, as in classical computational UC. -/
abbrev Corruptions (n : ℕ) := Finset (Fin n)

/-- Word channels for the routed port that a protocol exports to an adversary. -/
abbrev RoutedPort :=
  Presentation (fun k => Sum.elim (B.partyLend k k) (N.lend k k))
    (fun k => netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))

/-- The network presentation and additional restrictions on admitted participants. -/
structure Profile where
  /-- Presentation of the network port after corruption routing. -/
  network : RoutedPort B N
  /-- Additional eligibility condition for an adversary or simulator. -/
  adversary : Adversary B N → Prop
  /-- Additional restriction on tests for a given adversary and corruption set. -/
  tester : Adversary B N → Corruptions n → Tester B → Prop

variable {B N} {N' N'' : Network}

/-- Admit every uniformly strict-QPT adversary and tester on the given ports. -/
@[expose] def Profile.all (network : RoutedPort B N) : Profile B N where
  network := network
  adversary _ := True
  tester _ _ _ := True

/-- Impose a condition on the interaction without changing adversary eligibility. -/
@[expose] def Profile.andTester (p : Profile B N)
    (T : Adversary B N → Corruptions n → Tester B → Prop) : Profile B N :=
  { p with tester := fun A C Z => p.tester A C Z ∧ T A C Z }

/-- The exported control replies, encoded by `B.control.words`, have length bounded by one
polynomial in the encoded `PPTParam` length, uniformly over requests, wire placements and
all starting states. Imported calls are lowered via `w` with reply limit `p.replyBound`. -/
@[expose] def Presentation.ReplyBounded (w : RoutedPort B N) (A : Adversary B N) : Prop :=
  QMachine.IsDepReplyBounded (fun k C => A k k C) w.words B.control.words w.lend

/-- Initialization and each activation separately respect the budget on every path.
Every request, including a device operation or private sample, costs one call. -/
@[expose] def Adversary.Calls (A : Adversary B N) (budget : Polynomial ℕ) : Prop :=
  ∀ k C, (A k k C).IsBounded (budget.eval k)

/-- Only imported calls contribute to this budget. Private computation is
subject to the separate QPT requirement in `Profile.Eligible`. -/
@[expose] def Adversary.ImportedCalls (A : Adversary B N) (budget : Polynomial ℕ) : Prop :=
  ∀ k C, ImportedBound (A k k C) (budget.eval k)

/-- For each polynomial-length auxiliary input family, the tester makes at most
polynomially many calls on every execution path. -/
@[expose] def Tester.PolyCalls (Z : Tester B) : Prop :=
  ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
    ∃ p : Polynomial ℕ, ∀ k, OracleComp.IsQueryBounded (Z k k (z k)) (p.eval k)

/-- Bound control replies and all requests during adversary initialization and each
activation. The tester also satisfies `Tester.PolyCalls`. -/
@[expose] def Profile.bounded (w : RoutedPort B N) : Profile B N where
  network := w
  adversary A := Presentation.ReplyBounded w A ∧ ∃ p, Adversary.Calls (B := B) (N := N) A p
  tester _ _ Z := Tester.PolyCalls (B := B) Z

/-- Keep the control reply bound and the tester's all-request budget. Count only imported
calls for the adversary. The separate strict-QPT requirement still covers private samples
and device operations. -/
@[expose] def Profile.importBounded (w : RoutedPort B N) : Profile B N where
  network := w
  adversary A := Presentation.ReplyBounded w A ∧
    ∃ p, Adversary.ImportedCalls (B := B) (N := N) A p
  tester _ _ Z := Tester.PolyCalls (B := B) Z

/-- Evaluate the native execution on the diagonal of the growing family. -/
@[expose] def run (X : Family B N) (A : Adversary B N) (C : Corruptions n) (Z : Tester B) : Run :=
  fun k z => qExec (X.protocol k) (A k) C (Z k) k z

/-- Uniform strict QPT plus the endpoint's admission condition. -/
@[expose] def Profile.Eligible (p : Profile B N) (A : Adversary B N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => A k k C) p.network.words B.control.words
    p.network.lend B.control.lend ∧ p.adversary A

/-- Admission of an environment with the common party and control encodings. -/
@[expose] def Profile.Tests (p : Profile B N) (A : Adversary B N) (C : Corruptions n)
    (Z : Tester B) : Prop :=
  (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
    (lendSum B.party.lend B.control.lend) ∧ p.tester A C Z

/-- Under the unrestricted profile only the adversary's uniform QPT certificate is needed. -/
@[simp] theorem Profile.eligible_all_iff (w : RoutedPort B N) (A : Adversary B N) :
    (Profile.all w).Eligible A ↔
      QMachine.IsDepQPTFamily (fun k C => A k k C) w.words B.control.words
        w.lend B.control.lend :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Under the unrestricted profile only the tester's uniform QPT certificate is needed. -/
@[simp] theorem Profile.tests_all_iff (w : RoutedPort B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) :
    (Profile.all w).Tests A C Z ↔ (DepQEnvironmentOn.diagonal Z).IsQPT
      (B.party.words.sum B.control.words) (lendSum B.party.lend B.control.lend) :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Additional tester conditions leave the eligible adversaries unchanged. -/
@[simp] theorem Profile.eligible_andTester_iff (p : Profile B N)
    (T : Adversary B N → Corruptions n → Tester B → Prop) (A : Adversary B N) :
    (p.andTester T).Eligible A ↔ p.Eligible A := Iff.rfl

/-- Split the original test conditions from the additional one. -/
@[simp] theorem Profile.tests_andTester_iff (p : Profile B N)
    (T : Adversary B N → Corruptions n → Tester B → Prop)
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    (p.andTester T).Tests A C Z ↔ p.Tests A C Z ∧ T A C Z := and_assoc.symm

/-- An all-request budget bounds the imported subsequence with the same polynomial. -/
theorem Profile.Eligible.importBounded {w : RoutedPort B N} {A : Adversary B N}
    (h : (Profile.bounded w).Eligible A) : (Profile.importBounded w).Eligible A := by
  obtain ⟨p, hp⟩ := h.2.2
  exact ⟨h.1, h.2.1, p, fun k C => ImportedBound.ofBounded (hp k C)⟩

/-- Identical quantum output laws at every input suffice for sampled indistinguishability. -/
theorem Close.of_eval_eq {x y : Run} (h : ∀ k z, x k z = y k z) : Close x y := by
  have he : x = y := funext fun k => funext (h k)
  subst y
  exact Game.Indistinguishable.refl _ _

/-- A designated simulator. The relation specifies the auxiliary-input policy. -/
structure WitnessWith (rel : Run → Run → Prop) (p : Profile B N) (t : Profile B N')
    (X : Family B N) (F : Family B N') (A : Adversary B N) (S : Adversary B N') : Prop where
  /-- The designated simulator is admissible at the target. -/
  eligible : t.Eligible S
  /-- The same tester remains admissible for each static corruption set. -/
  carry : ∀ C Z, p.Tests A C Z → t.Tests S C Z
  /-- Every admitted test gives related output laws on the same auxiliary inputs. -/
  close : ∀ C Z, p.Tests A C Z → rel (run X A C Z) (run F S C Z)

/-- Uniform sampled indistinguishability, matching classical computational UC. -/
abbrev Witness (p : Profile B N) (t : Profile B N') := WitnessWith Close p t

/-- One eligible simulator for each eligible adversary, independent of the tester. -/
@[expose]
def EmulatesOn (p : Profile B N) (t : Profile B N') (X : Family B N) (F : Family B N') : Prop :=
  ∀ A, p.Eligible A → ∃ S, Witness p t X F A S

variable {p : Profile B N} {t : Profile B N'} {u : Profile B N''}
  {X : Family B N} {F : Family B N'} {G : Family B N''}
  {A : Adversary B N} {S : Adversary B N'} {T : Adversary B N''}

/-- Keep the same simulator when restricting arbitrary advice to uniform samplers. -/
theorem WitnessWith.toWitness (h : WitnessWith AdviceClose p t X F A S) :
    Witness p t X F A S :=
  ⟨h.eligible, h.carry, fun C Z hz => (h.close C Z hz).toClose⟩

/-- The second witness is applied to the test admitted by the first. -/
theorem Witness.trans (h : Witness p t X F A S) (g : Witness t u F G S T) :
    Witness p u X G A T :=
  ⟨g.eligible, fun C Z hz => g.carry C Z (h.carry C Z hz),
    fun C Z hz => Game.Indistinguishable.trans (h.close C Z hz) (g.close C Z (h.carry C Z hz))⟩

/-- Transitivity needs the same middle profile, including its admission predicates. -/
theorem EmulatesOn.trans (h : EmulatesOn p t X F) (g : EmulatesOn t u F G) :
    EmulatesOn p u X G := by
  intro a ha
  obtain ⟨s, hs⟩ := h a ha
  obtain ⟨b, hb⟩ := g s hs.eligible
  exact ⟨b, Witness.trans hs hb⟩

/-- Restrict real tests and transport this same simulator to a new target profile. -/
theorem Witness.mono {p' : Profile B N} {t' : Profile B N'}
    (w : Witness p t X F A S)
    (htE : t.Eligible S → t'.Eligible S)
    (hpT : ∀ C Z, p'.Tests A C Z → p.Tests A C Z)
    (htT : ∀ C Z, p'.Tests A C Z → t.Tests S C Z → t'.Tests S C Z) :
    Witness p' t' X F A S :=
  ⟨htE w.eligible, fun C Z hz => htT C Z hz (w.carry C Z (hpT C Z hz)),
    fun C Z hz => w.close C Z (hpT C Z hz)⟩

/-- Emulation is contravariant in the source profile and covariant in the target profile. -/
theorem EmulatesOn.mono {p' : Profile B N} {t' : Profile B N'}
    (h : EmulatesOn p t X F)
    (hpE : ∀ A, p'.Eligible A → p.Eligible A)
    (htE : ∀ S, t.Eligible S → t'.Eligible S)
    (hpT : ∀ A, p'.Eligible A → ∀ C Z, p'.Tests A C Z → p.Tests A C Z)
    (htT : ∀ A S, p'.Eligible A → t.Eligible S → ∀ C Z,
      p'.Tests A C Z → t.Tests S C Z → t'.Tests S C Z) :
    EmulatesOn p' t' X F := by
  intro A ha
  obtain ⟨S, w⟩ := h A (hpE A ha)
  exact ⟨S, w.mono (htE S) (hpT A ha) (htT A S ha w.eligible)⟩

/-- The same witness supports every polynomial-length auxiliary word sequence.
This policy allows nonuniform classical advice. -/
@[expose] def AdviceEmulatesOn (p : Profile B N) (t : Profile B N') (X : Family B N)
    (F : Family B N') : Prop :=
  ∀ A, p.Eligible A → ∃ S, WitnessWith AdviceClose p t X F A S

/-- Emulation for arbitrary polynomial-length advice implies emulation for uniform samplers.
Use `WitnessWith.toWitness` to retain a designated simulator. -/
theorem AdviceEmulatesOn.toEmulatesOn (h : AdviceEmulatesOn p t X F) :
    EmulatesOn p t X F := by
  intro a ha
  obtain ⟨s, hs⟩ := h a ha
  exact ⟨s, hs.toWitness⟩

/-- Transport a witness along exact endpoint identities. A dummy-adversary or
single-child proof supplies the linked tester, proves its admission, and identifies
both executions with that same tester. Eligibility and carry refer to the outer
interface. No equality or efficiency of an arbitrary linked tester is presumed. -/
theorem WitnessWith.transport {rel : Run → Run → Prop}
    {m : ℕ} {B' : Boundary m} {N₁ N₂ : Network}
    {p' : Profile B' N₁} {t' : Profile B' N₂}
    {X' : Family B' N₁} {F' : Family B' N₂}
    {A' : Adversary B' N₁} {S' : Adversary B' N₂}
    (h : WitnessWith rel p t X F A S)
    (eligible : t'.Eligible S')
    (carry : ∀ C Z, p'.Tests A' C Z → t'.Tests S' C Z)
    (lift : ∀ C Z, p'.Tests A' C Z → ∃ C₀ Z₀, p.Tests A C₀ Z₀ ∧
      run X' A' C Z = run X A C₀ Z₀ ∧ run F' S' C Z = run F S C₀ Z₀) :
    WitnessWith rel p' t' X' F' A' S' := by
  refine ⟨eligible, carry, fun C Z hz => ?_⟩
  obtain ⟨c, z, ht, hx, hf⟩ := lift C Z hz
  rw [hx, hf]
  exact h.close c z ht

end Computational

end Cslib.Crypto.Protocols.UC.Quantum
