/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentExecutionRouter
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Routing

/-!
# Execution efficiency for computational quantum UC

A reachable reply cap on each of the two feedback links suffices to certify the native execution.
The output law is that of the original, untruncated `qExec`. The caps concern its word-level
implementation. For each fixed corruption set, each cap must be computable in polynomial time
from the environment parameter, uniformly over layouts, word oracles and supported initial
machine states. The certificates charge private computation independently of imported calls.

These are execution cost results in the library's computational quantum UC model (#17208).
They give no security comparison. `IsQPT.exists_polyBounded_size` gives a polynomial
workspace bound for the closed law.

## Main definitions

* `ExecCap` pairs `AdversaryCap` on replies to the tester with `ProtocolCap` on replies
  to `linkedTester` after absorbing the adversary.
* `Profile.execCut` admits a test only when the replies reachable on both links fit
  polynomial-time computable caps. `Profile.withAdversaryCap` restricts an existing profile
  to tests meeting the cap for the lifted adversary.
* `Family.IsQPT` certifies the protocol before static corruption routing.
  `Family.IsRoutedQPT` certifies the machine used by `qExec`.

## Main results

* `DepQEnvironmentOn.IsQPT.isQPT_run_of_reachable` closes one link on growing ports.
* `ExecCap.of_global` gives both caps from all-state bounds and party normalization.
* `Family.IsQPT.routeCorrupt` certifies routing on growing ports, and
  `Family.isRoutedQPT_const` specializes to a fixed interface.
* `run_eq_run_linkedTester` identifies the original law with the law after absorption.
* `isQPT_run_of_reachable` certifies closed execution from the component certificates and caps.
* `WitnessWith.isQPT_ideal_exec` certifies the ideal run with the witness’s simulator.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

section Run

variable {n : ℕ} {O ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type}
  [∀ κ, Wires (O κ)] {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
  {cardS : ∀ κ, ι κ → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
  {M : (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (L κ) (S κ)}

/-- Running a strict-QPT dependent environment against a closed strict-QPT machine family
under a reachable reply cap gives the native output law on sufficiently large zero-initialized
devices, with one uniform strict-QPT program. -/
theorem DepQEnvironmentOn.IsQPT.isQPT_run_of_reachable
    (hZ : Z.IsQPT iS lendS)
    (hM : QMachine.IsDepQPTFamily M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lendS)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) C Z) :
    Cslib.Crypto.Protocols.UC.Quantum.IsQPT encBool
      (fun κ z => (M κ C).run (Z κ z) (Z.init κ z)) := by
  let linked := Z.link M C
  let closed : QEnvironmentOn (fun _ _ => Empty) OracleSpec.empty :=
    { Reg := linked.Reg, init := linked.init, prog := linked.prog }
  exact isQPT_closed closed (hZ.link_of_reachable hM C hcap)

end Run

namespace Computational

variable {n : ℕ} {B : Boundary n} {N N' : Network}

/-- A protocol's native machine after statically routing its corrupt-party input port. -/
abbrev Family.routed (F : Family B N) (k : ℕ) (C : Corruptions n) :=
  (F.protocol k k C).routeCorrupt C

/-- One uniform certificate for the native statically routed protocol family. -/
abbrev Family.IsRoutedQPT (F : Family B N) (w : RoutedPort B N) : Prop :=
  QMachine.IsDepQPTFamily F.routed (DepWordInterface.const WordInterface.empty)
    (B.party.words.sum w.words) (cardI := fun _ _ => 0) (fun _ e => e.elim)
    (lendSum B.party.lend w.lend)

/-- Presentation of the raw network before corrupt-party input is attached. -/
abbrev RawPort (N : Network) :=
  Presentation (fun k => N.lend k k) (fun k => netSpec (N.query k) (N.reply k))

/-- Present the routed network with the original lending order in each summand. Its request and
reply encoding may differ from the raw network's encoding. -/
abbrev RoutedPort.withLending (B : Boundary n) (net : RawPort N)
    (words : DepWordInterface (fun k =>
      netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))) :
    RoutedPort B N :=
  ⟨words, fun k => Sum.elim (B.party.card k) (net.card k), lendSum B.party.lend net.lend⟩

/-- A strict uniform certificate for the native protocol before corruption routing. -/
abbrev Family.IsQPT (F : Family B N) (net : RawPort N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => F.protocol k k C)
    (DepWordInterface.const WordInterface.empty) (B.party.words.sum net.words)
    (cardI := fun _ _ => 0) (fun _ e => e.elim) (lendSum B.party.lend net.lend)

/-- Efficient word routing lifts the original protocol certificate to the actual routed machine.
The resulting network uses the original party and network wire order at their respective ports. -/
theorem Family.IsQPT.routeCorrupt {F : Family B N} {net : RawPort N}
    {words : DepWordInterface (fun k =>
      netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))}
    (hF : F.IsQPT net)
    (hword : DepRoute.Encoding (B.party.words.sum words) (B.party.words.sum net.words)) :
    F.IsRoutedQPT (RoutedPort.withLending B net words) := by
  obtain ⟨cert⟩ := hF
  exact ⟨cert.routeCorrupt _ hword⟩

/-- The adversary lifted past the honest party port, as used by `qExecMachine`. -/
abbrev liftedAdversary (A : Adversary B N) (k : ℕ) (C : Corruptions n) :=
  (A k k C).liftRight (B.partyLend k k) (partySpec n (B.input k) (B.output k))

/-- Link the diagonal environment to the lifted adversary. This is the tester sent to the
corruption-routed protocol in the native execution. -/
abbrev linkedTester (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :=
  (DepQEnvironmentOn.diagonal Z).link (liftedAdversary A) C

/-- Bound the lifted adversary's replies to the tester, including replies forwarded
from the party port. -/
abbrev AdversaryCap (w : RoutedPort B N) (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    Prop :=
  DepReplyCap (liftedAdversary A) (B.party.words.sum w.words)
    (B.party.words.sum B.control.words) (lendSum B.party.lend w.lend) C
    (DepQEnvironmentOn.diagonal Z)

/-- Bound the corruption-routed protocol's replies to the tester linked to the adversary. -/
abbrev ProtocolCap (w : RoutedPort B N) (F : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) : Prop :=
  DepReplyCap F.routed (DepWordInterface.const WordInterface.empty) (B.party.words.sum w.words)
    (cardI := fun _ _ => 0) (fun _ e => e.elim) C (linkedTester A C Z)

/-- Reachable reply bounds on both links of the actual protocol–adversary–tester execution. -/
abbrev ExecCap (w : RoutedPort B N) (F : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) : Prop :=
  AdversaryCap w A C Z ∧ ProtocolCap w F A C Z

/-- Uniform all-state reply bounds suffice for both reachable execution caps. -/
theorem ExecCap.of_global {w : RoutedPort B N} {F : Family B N} {A : Adversary B N}
    (C : Corruptions n) (Z : Tester B)
    (hparty : B.party.words.UniformNormalization)
    (hA : w.ReplyBounded A)
    (hF : QMachine.IsDepReplyBounded F.routed (DepWordInterface.const WordInterface.empty)
      (B.party.words.sum w.words) (cardI := fun _ _ => 0) (fun _ e => e.elim)) :
    ExecCap w F A C Z := by
  refine ⟨DepReplyCap.of_global _ C ?_, DepReplyCap.of_global _ C hF⟩
  exact QMachine.IsDepReplyBounded.liftRight hA hparty

/-- Add the adversary reply cap to the tests admitted by a profile. -/
@[expose] def Profile.withAdversaryCap (p : Profile B N) : Profile B N :=
  p.andTester (AdversaryCap p.network)

/-- Admit strict QPT adversaries and strict QPT testers for which both native feedback links
have polynomial-time reachable reply caps. -/
@[expose] def Profile.execCut (w : RoutedPort B N) (F : Family B N) : Profile B N where
  network := w
  adversary _ := True
  tester := ExecCap w F

/-- The added test condition is exactly the cap on reachable adversary replies. -/
@[simp] theorem Profile.tests_withAdversaryCap_iff (p : Profile B N)
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    p.withAdversaryCap.Tests A C Z ↔ p.Tests A C Z ∧ AdversaryCap p.network A C Z :=
  p.tests_andTester_iff _ A C Z

/-- Execution caps impose no additional standalone condition on the adversary. -/
@[simp] theorem Profile.eligible_execCut_iff (w : RoutedPort B N) (F : Family B N)
    (A : Adversary B N) :
    (Profile.execCut w F).Eligible A ↔
      QMachine.IsDepQPTFamily (fun k C => A k k C) w.words B.control.words
        w.lend B.control.lend :=
  Profile.eligible_all_iff w A

/-- Execution-capped test admission is strict QPT together with the two link caps. -/
@[simp] theorem Profile.tests_execCut_iff (w : RoutedPort B N) (F : Family B N)
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    (Profile.execCut w F).Tests A C Z ↔
      (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
        (lendSum B.party.lend B.control.lend) ∧ ExecCap w F A C Z :=
  Iff.rfl

/-- The native experiment runs the routed protocol against the linked tester. -/
theorem run_eq_run_linkedTester (F : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) (k : ℕ) (z : List Bool) :
    run F A C Z k z = (F.routed k C).run (linkedTester A C Z k z)
      ((linkedTester A C Z).init k z) :=
  QMachine.run_comp _ _ _ _

/-- The native closed execution is a uniform strict-QPT law, given the component
certificates, uniform party normalization and the two reachable reply caps. The routed
protocol certificate already computes the party port's lending count. -/
theorem isQPT_run_of_reachable
    {w : RoutedPort B N} {F : Family B N} {A : Adversary B N}
    {C : Corruptions n} {Z : Tester B}
    (hparty : B.party.words.UniformNormalization)
    (hF : F.IsRoutedQPT w)
    (hA : QMachine.IsDepQPTFamily (fun k C => A k k C) w.words B.control.words
      w.lend B.control.lend)
    (hZ : (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
      (lendSum B.party.lend B.control.lend))
    (hcap : ExecCap w F A C Z) :
    Quantum.IsQPT encBool (run F A C Z) := by
  obtain ⟨cert⟩ := hF
  have linked := hZ.absorbAdversary_of_reachable hparty cert.lendCard.of_sum_left hA C hcap.1
  have law := linked.isQPT_run_of_reachable ⟨cert⟩ C hcap.2
  exact (funext fun k => funext fun z => (run_eq_run_linkedTester F A C Z k z).symm) ▸ law

/-- A carried tester and eligible simulator produce a uniform strict-QPT ideal law when the
target tests enforce the two execution caps and the routed functionality has a certificate.
Only admission and carry are needed, so any auxiliary-input comparison suffices. -/
theorem WitnessWith.isQPT_ideal_exec
    {p : Profile B N} {t : Profile B N'}
    {X : Family B N} {F : Family B N'} {A : Adversary B N} {S : Adversary B N'}
    {rel : Run → Run → Prop} (w : WitnessWith rel p t X F A S)
    {C : Corruptions n} {Z : Tester B}
    (hcap : t.Tests S C Z → ExecCap t.network F S C Z)
    (hparty : B.party.words.UniformNormalization)
    (hF : F.IsRoutedQPT t.network)
    (hz : p.Tests A C Z) :
    Quantum.IsQPT encBool (run F S C Z) := by
  have ht := w.carry C Z hz
  exact isQPT_run_of_reachable hparty hF w.eligible.1 ht.1 (hcap ht)

section Fixed

variable {In Out NQ NR Q R : Type} {O : ℕ → Type} [∀ k, Wires (O k)]
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → Q → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NQ → ℕ} {ca : ℕ → Q → ℕ}
  {party : WordPort (Fin n × In) (Option Out)} {control : WordPort Q R}
  {lendP : ∀ k x, LP k x ≃ Fin (cp k x)} {lendA : ∀ k x, LA k x ≃ Fin (ca k x)}
  {net : WordPort NQ NR} {lendN : ∀ k x, LN k x ≃ Fin (cn k x)}
  {π : QProtocol n In Out NQ NR O LP LN}

/-- Corruption routing on the original fixed ports certifies the same routed machine in the
dependent framework, including the wire order chosen by the original certificate. -/
theorem Family.isRoutedQPT_const
    (hπ : π.IsQPT party net lendP lendN)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) :
    (Family.const π party control lendP lendA).IsRoutedQPT
      (RoutedPort.const party control lendP lendA net lendN) :=
  hπ.routeCorrupt hparty

end Fixed

end Computational

end Cslib.Crypto.Protocols.UC.Quantum
