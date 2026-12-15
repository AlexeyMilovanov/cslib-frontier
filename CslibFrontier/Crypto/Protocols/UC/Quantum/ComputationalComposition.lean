/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Reply

/-!
# Attaching a controller to a quantum UC adversary

A controller supplies the old routed port using the new routed port. An eligible
adversary remains eligible after this attachment when the controller has a uniform
strict QPT certificate, polynomial bounds on supported replies and growth per request,
and a polynomial imported-call budget.

## Main results

* `Profile.Eligible.attach` certifies the native composed adversary. Its imported-call
  budget is the product of the two per-activation budgets.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum

variable {n : ℕ}

/-- A native family importing the new routed network and exporting the old routed network. -/
abbrev Controller (B : Boundary n) (N N' : Network) (O : ℕ → ℕ → Type) :=
  ∀ k j, Finset (Fin n) →
    QMachine (O k j) (Sum.elim (B.partyLend k j) (N'.lend k j))
      (netSpec (RoutedNetQ n (B.input k) (N'.query k)) (RoutedNetR (B.output k) (N'.reply k)))
      (Sum.elim (B.partyLend k j) (N.lend k j))
      (netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))

variable {B : Boundary n} {N N' : Network} {O : ℕ → ℕ → Type} [∀ k j, Wires (O k j)]

/-- Put the controller behind the adversary's imports while preserving its control port. -/
@[expose] def Adversary.attach (A : Adversary B N) (M : Controller B N N' O) : Adversary B N' :=
  fun k =>
    { Reg := fun j => (A k).Reg j ⊕ O k j
      wires := fun j => inferInstanceAs (Wires ((A k).Reg j ⊕ O k j))
      machine := fun j C => (A k j C).comp (M k j C) }

/-- Attachment preserves strict QPT, polynomial reply length, and the imported-call budget. -/
theorem Profile.Eligible.attach {w : RoutedPort B N} {w' : RoutedPort B N'}
    {A : Adversary B N} (ha : (Profile.importBounded w).Eligible A)
    (M : Controller B N N' O)
    (hr : QMachine.IsDepReplyBounded (fun k C => M k k C) w'.words w.words w'.lend)
    (hm : ∃ m : DepQPTCertificate (fun k C => M k k C) w'.words w.words w'.lend w.lend,
      m.BoundedGrowth)
    (b : Polynomial ℕ) (hc : ∀ k C, ImportedBound (M k k C) (b.eval k)) :
    (Profile.importBounded w').Eligible (Adversary.attach (B := B) (N := N) (N' := N') A M) := by
  obtain ⟨⟨a⟩, hreply, p, hp⟩ := ha
  obtain ⟨m, hg⟩ := hm
  refine ⟨⟨a.compOfImportedBound m hr hg p hp⟩,
    QMachine.IsDepReplyBounded.comp hreply hr, p * b, ?_⟩
  intro k C
  simpa only [Adversary.attach, Polynomial.eval_mul] using (hp k C).comp (hc k C)

end Cslib.Crypto.Protocols.UC.Quantum.Computational
