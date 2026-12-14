/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity

/-!
# Call-budgeted `ConcreteProfile`, `ConcreteWitness`, and `ConcreteEmulates` bridges

Generic adapters connecting the query-counted plain-UC interface
(`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`, `ucWithinCalls`) to the machine-polymorphic
`ConcreteProfile` / `ConcreteWitness` / `ConcreteEmulates` composition layer
(`CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity`).

* `Cslib.Crypto.Protocols.UC.ucCallProfile`: adversarial activation budget `qA : ℕ → ℕ` and
  environment total-call budget `qZ : ℕ`.
* `Cslib.Crypto.Protocols.UC.ucFixedCorruptCallProfile`: fixed static corruption set `C` variant
  preserving `ConcreteEmulates.trans` composability across fixed-`C` realizations.
* `Cslib.Crypto.Protocols.UC.concreteWitness_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.concreteEmulates_of_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.concreteEmulates_fixedC_of_dummy_bound`: lifts from
  `Game.IndistinguishableWithin` and pointwise dummy-adversary advantage bounds to
  `ConcreteWitness` and `ConcreteEmulates`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Concrete UC call-budget profile parameterized by an adversary per-activation call budget
`qA : ℕ → ℕ`, admitting environments `Z` whose queries at `(κ, z)` are bounded by `qZ : ℕ`. -/
@[expose] def ucCallProfile (n : ℕ) (I O NQ NR Q R : Type) (qA : ℕ → ℕ) :
    Computational.ConcreteProfile n I O NQ NR Q R ℕ where
  adversary A := ∀ κ C, (A κ C).IsBounded (qA κ)
  tester κ qZ _ _ Z _ := ∀ z, OracleComp.IsQueryBounded (Z κ z) qZ

/-- Any concrete `Game.IndistinguishableWithin` bound under `ucWithinCalls` yields a
`ConcreteWitness` between `ucCallProfile` endpoints against arbitrary auxiliary samplers. -/
theorem concreteWitness_of_indistinguishableWithin {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {qA qS : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : ∀ κ C, (S κ C).IsBounded (qS κ))
    (hInd : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls ε) :
    Computational.ConcreteWitness
      (ucCallProfile n I O N₁ R₁ Q R qA)
      (ucCallProfile n I O N₂ R₂ Q R qS)
      π φ A S (fun _ qZ => qZ) ε := by
  refine ⟨hS, fun _ _ _ _ _ hz => hz, fun κ qZ C Z draw hZ => ?_⟩
  exact Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z => hInd κ qZ ⟨C, Z, z⟩ (hZ z)

/-- Black-box lifting of a dummy-adversary `Game.IndistinguishableWithin` bound to a
`ConcreteEmulates` relation against any `qA`-bounded adversary `A`. -/
theorem concreteEmulates_of_dummy_indistinguishableWithin {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {S_D : Adversary n (RoutedNetQ n I N₁) (RoutedNetR O R₁)
      (RoutedNetQ n I N₂) (RoutedNetR O R₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    Computational.ConcreteEmulates
      (ucCallProfile n I O N₁ R₁ Q R qA)
      (ucCallProfile n I O N₂ R₂ Q R (fun κ => ucCompSimBound (qD κ) (qA κ)))
      π φ (fun _ qZ => qZ) (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  intro A hA
  obtain ⟨hcomp, hgame⟩ := compSim_indistinguishableWithin hS hInd A hA
  exact ⟨compSim S_D A, concreteWitness_of_indistinguishableWithin hcomp hgame⟩

/-- Corruption-pattern-indexed `ConcreteProfile` admitting only tests at static corruption set
`C`. -/
@[expose] def ucFixedCorruptCallProfile (n : ℕ) (I O NQ NR Q R : Type)
    (C : Finset (Fin n)) (qA : ℕ → ℕ) :
    Computational.ConcreteProfile n I O NQ NR Q R ℕ where
  adversary A := ∀ κ C', (A κ C').IsBounded (qA κ)
  tester κ qZ _ C' Z _ := C' = C ∧ ∀ z, OracleComp.IsQueryBounded (Z κ z) qZ

/-- Black-box lifting of a corruption-pattern-specific dummy-adversary bound to `ConcreteEmulates`
between `ucFixedCorruptCallProfile ... C` endpoints, preserving `ConcreteEmulates.trans`
composability at fixed `C`. -/
theorem concreteEmulates_fixedC_of_dummy_bound {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {S_D : Adversary n (RoutedNetQ n I N₁) (RoutedNetR O R₁)
      (RoutedNetQ n I N₂) (RoutedNetR O R₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} (C : Finset (Fin n))
    (hS : ∀ κ C', (S_D κ C').IsBounded (qD κ))
    (hbound : ∀ κ qZ Z z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage π φ (dummyAdversary n _ _) S_D C Z κ z ≤ ε κ qZ) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile n I O N₁ R₁ Q R C qA)
      (ucFixedCorruptCallProfile n I O N₂ R₂ Q R C (fun κ => ucCompSimBound (qD κ) (qA κ)))
      π φ (fun _ qZ => qZ) (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  intro A hA
  refine ⟨compSim S_D A, fun κ C' => (hA κ C').comp (hS κ C'), fun _ _ _ _ _ h => h, ?_⟩
  intro κ qZ C' Z draw ⟨hC, hZ⟩
  rcases hC with rfl
  refine Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z => ?_
  change advantage π φ A (compSim S_D A) C' Z κ z ≤ ε κ (ucAbsorbBound qZ (qA κ))
  rw [advantage_compSim]
  exact hbound κ (ucAbsorbBound qZ (qA κ)) (absorbAdversary C' A Z) z
    (ucWithinCalls_ucAbsorbTest (test := ⟨C', Z, z⟩) (hA κ C') (hZ z))

end Cslib.Crypto.Protocols.UC
