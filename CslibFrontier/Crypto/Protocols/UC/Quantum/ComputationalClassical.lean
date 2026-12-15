/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Classical

/-!
# Classical participants in computational quantum UC

Strict-PPT adversaries and environments are admitted after lifting to ports with empty
lending. For two executions in which all participants are lifted, the sampled comparison
is exactly the classical comparison. This result does not extend a classical witness
to arbitrary quantum environments.

## Main results

* `Profile.eligible_all_toQ` and `Profile.tests_all_toQ` certify the lifted participants.
* `run_toQ` identifies the execution laws, and `close_toQ_iff` compares the two
  indistinguishability predicates after sampling the auxiliary input.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open DepWordInterface

variable {n : ℕ} {In Out Q R NQ NR NQ' NR' : Type}
  (party : WordPort (Fin n × In) (Option Out)) (control : WordPort Q R)
  (net : WordPort NQ NR)

/-- A lifted classical strict-PPT adversary is eligible under the unrestricted profile. -/
theorem Profile.eligible_all_toQ {A : ExecAdversary n In Out NQ NR Q R}
    (hA : A.IsPPT (WordPort.sum party net) control) :
    (Profile.all (RoutedPort.const party control noLend noLend net noLend)).Eligible
      (fun _ => A.toQ (LAdv := fun _ _ => Empty)) := by
  apply (Profile.eligible_all_const_iff party control noLend noLend net noLend _).mpr
  exact hA.toQ (lendSum noLend noLend) noLend (by unfold HasLendCard; fun_prop)

/-- The quantum tester condition admits every lifted classical strict-PPT environment. -/
theorem Profile.tests_all_toQ
    (A : Adversary (Boundary.const party control noLend noLend)
      (Network.const (fun _ (_ : NQ) => Empty) NR))
    (C : Corruptions n) {Z : Environment n In Out Q R} (hZ : Z.IsPPT party control) :
    (Profile.all (RoutedPort.const party control noLend noLend net noLend)).Tests A C
      (fun _ => Z.toQ) := by
  apply (Profile.tests_all_const_iff party control noLend noLend net noLend A C Z.toQ).mpr
  exact hZ.toQ (lendSum noLend noLend)

/-- Present a classical protocol on the common boundary, lending no wires. -/
abbrev Family.ofProtocol (π : Protocol n In Out NQ NR) :=
  Family.const (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
    party control noLend noLend

/-- With all participants lifted, each quantum output law is the classical law. -/
theorem run_toQ (π : Protocol n In Out NQ NR) (A : ExecAdversary n In Out NQ NR Q R)
    (C : Corruptions n) (Z : Environment n In Out Q R) :
    run (Family.ofProtocol party control π) (fun _ => A.toQ (LAdv := fun _ _ => Empty))
      C (fun _ => Z.toQ) = (fun k z => (exec π A C Z k z).eval) :=
  funext fun k => funext fun z => qExec_ofMachine π A C Z k z

/-- The auxiliary-input policy and distinguishing advantage agree on lifted executions. -/
theorem close_toQ_iff (X : Protocol n In Out NQ NR) (F : Protocol n In Out NQ' NR')
    (A : ExecAdversary n In Out NQ NR Q R) (S : ExecAdversary n In Out NQ' NR' Q R)
    (C : Corruptions n) (Z : Environment n In Out Q R) :
    Close (run (Family.ofProtocol party control X)
      (fun _ => A.toQ (LAdv := fun _ _ => Empty)) C (fun _ => Z.toQ))
      (run (Family.ofProtocol party control F)
        (fun _ => S.toQ (LAdv := fun _ _ => Empty)) C (fun _ => Z.toQ)) ↔
    UC.Computational.Close (exec X A C Z) (exec F S C Z) := by
  rw [run_toQ, run_toQ]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.Computational
