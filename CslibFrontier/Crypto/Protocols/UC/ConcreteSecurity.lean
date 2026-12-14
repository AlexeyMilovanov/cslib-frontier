/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Game.Concrete

/-!
# Machine-polymorphic concrete UC security and composition with cost transformers

Extends `UC.Computational` (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) with a
machine-model-polymorphic concrete UC security layer parameterized by an abstract budget type `Res`
and explicit resource cost transformers `Φ : ℕ → Res₁ → Res₂`:

1. **Concrete UC composition core (`ConcreteProfile`, `ConcreteWitness`, `ConcreteEmulates`):**
   reflexivity, contravariant/covariant monotonicity, transitivity with composed cost transformer
   `fun κ r => Φ₂ κ (Φ₁ κ r)` and additive error `fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)`,
   black-box dummy-adversary lifting (`ConcreteWitness.of_dummy`), and single-child UC composition
   (`concreteOneChildWitness`).
2. **Concrete-to-asymptotic recovery (`ConcreteWitness.toWitness`,
   `ConcreteEmulates.toEmulatesOn`):** collapses concrete UC security into asymptotic
   `UC.Computational.Witness` / `UC.Computational.EmulatesOn` along any abstract polynomial
   schedule family `IsPoly : (ℕ → Res) → Prop`.

Finite-control multi-tape Turing-machine runtime budgets (`RuntimeBudget`, `WithinRuntime`) and
their `< 1` sharpness witness live in `CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model (`#6043`, `#11047`); no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed. Because the core definitions do not fix
a machine model, callers supplying time-based `tester` predicates for computational security must
bound description size (`#5285`), for example through finite-control budgets in
`RuntimeConcrete.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofCalls`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates`: machine-polymorphic concrete UC
  profiles (including call-bounded profiles), designated witnesses, and emulation with explicit cost
  transformers.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.refl`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.mono`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.trans`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_eval_eq`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.not_of_lt`: core concrete witness
  algebra and bound-refutation helper.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.refl`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.trans`: reflexivity and transitivity of
  concrete UC emulation composing cost transformers and error surfaces.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_dummy`: concrete black-box
  dummy-adversary lift with explicit adversary-absorption cost transformer.
* `Cslib.Crypto.Protocols.UC.Computational.concreteOneChildWitness`: concrete single-child UC
  composition with explicit parent-and-adversary absorption cost transformer.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.toEmulatesOn`: abstract
  concrete-to-asymptotic recovery into `UC.Computational.Witness` and `UC.Computational.EmulatesOn`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC emulation and
  composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security and resource-mapping reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Machine-polymorphic concrete UC core -/

/-- Machine-model-polymorphic concrete UC profile indexed by an abstract resource type `Res`.
`adversary` restricts eligible adversary/simulator families; `tester κ r A C Z draw` specifies
when `(C, Z, draw)` is admitted at security parameter `κ` and concrete resource budget `r` when
interacting with `A`. -/
structure ConcreteProfile (n : ℕ) (I O NQ NR Q R : Type) (Res : Type*) where
  /-- Admission condition on adversary/simulator families at this endpoint. -/
  adversary : ExecAdversary n I O NQ NR Q R → Prop
  /-- Resource-indexed admission condition on `(A, C, Z, draw)` at `(κ, r)`. -/
  tester : ℕ → Res → ExecAdversary n I O NQ NR Q R → Finset (Fin n) →
    Environment n I O Q R → Sampler → Prop

/-- Call-bounded statistical `ConcreteProfile` (`Res := ℕ`) requiring adversary per-step call
budget `qA κ`, optional static corruption constraint `corruptPred`, and environment call budget
`OracleComp.IsQueryBounded (Z κ z) qZ` across the support of `draw κ`. -/
@[expose] def ConcreteProfile.ofCalls {n : ℕ} {I O NQ NR Q R : Type} (qA : ℕ → ℕ)
    (corruptPred : Finset (Fin n) → Prop := fun _ => True) :
    ConcreteProfile n I O NQ NR Q R ℕ where
  adversary A := ∀ κ C, (A κ C).IsBounded (qA κ)
  tester κ qZ _ C Z draw :=
    corruptPred C ∧ ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (Z κ z) qZ

section Core

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ N₃ R₃ Q R : Type} {Res₁ Res₂ Res₃ : Type*}

/-- Concrete designated simulation witness from real protocol `X` (with adversary `A`) to ideal
protocol `F` (with simulator `S`), carrying resource cost transformer `Φ : ℕ → Res₁ → Res₂` and
concrete distinguishing error `ε : ℕ → Res₁ → ℝ≥0`. -/
structure ConcreteWitness
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (A : ExecAdversary n I O N₁ R₁ Q R) (S : ExecAdversary n I O N₂ R₂ Q R)
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  /-- The simulator is admitted by the ideal profile. -/
  eligible : t.adversary S
  /-- Every source test admitted at `(κ, r)` is carried to `(κ, Φ κ r)` at the ideal profile. -/
  carry : ∀ κ r C Z draw,
    p.tester κ r A C Z draw → t.tester κ (Φ κ r) S C Z draw
  /-- Every source test admitted at `(κ, r)` has sampled distinguishing advantage `≤ ε κ r`. -/
  bound : ∀ κ r C Z draw, p.tester κ r A C Z draw →
    Game.advantage (sampled (exec X A C Z) draw κ) (sampled (exec F S C Z) draw κ) ≤ ε κ r

/-- Concrete UC emulation with uniform cost transformer `Φ` and error surface `ε`: every adversary
admitted by `p` has a designated simulator witnessing `ConcreteWitness p t X F A S Φ ε`.
To track adversary-budget-dependent simulator overhead `Ψ : AdvRes → AdvRes'`, parameterize `p`
and `t` by the adversary budget family. -/
@[expose] def ConcreteEmulates
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ∀ A, p.adversary A → ∃ S, ConcreteWitness p t X F A S Φ ε

namespace ConcreteWitness

/-- Every eligible adversary concretely emulates itself with identity cost and zero error. -/
theorem refl {p : ConcreteProfile n I O N₁ R₁ Q R Res₁} {X : Protocol n I O N₁ R₁}
    {A : ExecAdversary n I O N₁ R₁ Q R} (hA : p.adversary A) :
    ConcreteWitness p p X X A A (fun _ r => r) (fun _ _ => 0) :=
  ⟨hA, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ => by simp⟩

/-- Contravariant/covariant monotonicity in profiles, resource maps, cost transformers, and
concrete error bounds. -/
theorem mono {Res₁' Res₂' : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {p' : ConcreteProfile n I O N₁ R₁ Q R Res₁'}
    {t' : ConcreteProfile n I O N₂ R₂ Q R Res₂'}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (mapIn : ℕ → Res₁' → Res₁) (Φ' : ℕ → Res₁' → Res₂') (ε' : ℕ → Res₁' → ℝ≥0)
    (htA : t.adversary S → t'.adversary S)
    (hpT : ∀ κ r C Z draw, p'.tester κ r A C Z draw → p.tester κ (mapIn κ r) A C Z draw)
    (htT : ∀ κ r C Z draw, p'.tester κ r A C Z draw →
      t.tester κ (Φ κ (mapIn κ r)) S C Z draw → t'.tester κ (Φ' κ r) S C Z draw)
    (hε : ∀ κ r, ε κ (mapIn κ r) ≤ ε' κ r) :
    ConcreteWitness p' t' X F A S Φ' ε' :=
  ⟨htA w.eligible,
    fun κ r C Z draw h => htT κ r C Z draw h (w.carry κ (mapIn κ r) C Z draw (hpT κ r C Z draw h)),
    fun κ r C Z draw h =>
      (w.bound κ (mapIn κ r) C Z draw (hpT κ r C Z draw h)).trans (hε κ r)⟩

/-- **Concrete UC transitivity:** chain two concrete witnesses through the same middle profile and
adversary, composing their cost transformers (`fun κ r => Φ₂ κ (Φ₁ κ r)`) and adding their errors
(`fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)`). -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {T : ExecAdversary n I O N₃ R₃ Q R}
    {Φ₁ : ℕ → Res₁ → Res₂} {Φ₂ : ℕ → Res₂ → Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : ConcreteWitness p t X F A S Φ₁ ε₁)
    (second : ConcreteWitness t u F G S T Φ₂ ε₂) :
    ConcreteWitness p u X G A T (fun κ r => Φ₂ κ (Φ₁ κ r)) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) :=
  ⟨second.eligible,
    fun κ r C Z draw h => second.carry κ (Φ₁ κ r) C Z draw (first.carry κ r C Z draw h),
    fun κ r C Z draw h =>
      (Game.advantage_triangle _ _ _).trans
        (add_le_add (first.bound κ r C Z draw h)
          (second.bound κ (Φ₁ κ r) C Z draw (first.carry κ r C Z draw h)))⟩

/-- Identical pointwise output laws for all `(C, Z, κ, z)` yield a zero-error `ConcreteWitness`. -/
theorem of_eval_eq {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂}
    (hsim : t.adversary S)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw → t.tester κ (Φ κ r) S C Z draw)
    (heq : ∀ C Z κ z, (exec X A C Z κ z).eval = (exec F S C Z κ z).eval) :
    ConcreteWitness p t X F A S Φ (fun _ _ => 0) :=
  ⟨hsim, hcarry, fun κ _ C Z draw _ => by
    have hs : sampled (exec X A C Z) draw κ = sampled (exec F S C Z) draw κ := by
      unfold sampled
      congr 1
      funext z
      exact heq C Z κ z
    rw [hs, Game.advantage_self]⟩

/-- Algebraic helper refuting a concrete `ConcreteWitness` bound from a single admitted test
`(C, Z, draw)` whose distinguishing advantage strictly exceeds `ε κ r`. -/
theorem not_of_lt {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (κ : ℕ) (r : Res₁) (C : Finset (Fin n)) (Z : Environment n I O Q R) (draw : Sampler)
    (ht : p.tester κ r A C Z draw)
    (hlt : ε κ r < Game.advantage (sampled (exec X A C Z) draw κ) (sampled (exec F S C Z) draw κ)) :
    ¬ ConcreteWitness p t X F A S Φ ε :=
  fun w => not_le_of_gt hlt (w.bound κ r C Z draw ht)

/-- Lift a designated concrete dummy-adversary witness `(D, Φ_D, ε_D)` to any adversary `A` via
`compSim D A` using an explicit adversary-absorption cost transformer `Φ_absorb` and outer carry
transformer `Φ_out`, yielding concrete error `fun κ r => ε_D κ (Φ_absorb κ r)`. The three premises
(`hsim`, `habsorb`, `hcarry`) are caller-supplied eligibility and tester-transport certificates
(mirroring `UC.Computational.Witness.of_dummy`). -/
theorem of_dummy {ResDum₁ ResDum₂ : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {pDum : ConcreteProfile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₁}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {Φ_D : ℕ → ResDum₁ → ResDum₂} {ε_D : ℕ → ResDum₁ → ℝ≥0}
    (child : ConcreteWitness pDum tDum X F (dummyAdversary n _ _) D Φ_D ε_D)
    (Φ_absorb : ℕ → Res₁ → ResDum₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : t.adversary (compSim D A))
    (habsorb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pDum.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (absorbAdversary C A Z) draw)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      tDum.tester κ (Φ_D κ (Φ_absorb κ r)) D C (absorbAdversary C A Z) draw →
      t.tester κ (Φ_out κ r) (compSim D A) C Z draw) :
    ConcreteWitness p t X F A (compSim D A) Φ_out (fun κ r => ε_D κ (Φ_absorb κ r)) := by
  refine ⟨hsim, fun κ r C Z draw h =>
      hcarry κ r C Z draw h (child.carry κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)),
    fun κ r C Z draw h => ?_⟩
  have hL : sampled (exec X A C Z) draw κ =
      sampled (exec X (dummyAdversary n _ _) C (absorbAdversary C A Z)) draw κ := by
    unfold sampled
    congr 1
    funext z
    rw [exec_eq_exec_dummy]
  have hR : sampled (exec F (compSim D A) C Z) draw κ =
      sampled (exec F D C (absorbAdversary C A Z)) draw κ := by
    unfold sampled
    congr 1
    funext z
    rw [exec_compSim]
  rw [hL, hR]
  exact child.bound κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)

end ConcreteWitness

namespace ConcreteEmulates

/-- Reflexivity of `ConcreteEmulates` with identity cost transformer and zero error. -/
theorem refl (p : ConcreteProfile n I O N₁ R₁ Q R Res₁) (X : Protocol n I O N₁ R₁) :
    ConcreteEmulates p p X X (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, ConcreteWitness.refl hA⟩

/-- **Transitivity of `ConcreteEmulates`:** composes cost transformers and adds concrete errors. -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    {Φ₁ : ℕ → Res₁ → Res₂} {Φ₂ : ℕ → Res₂ → Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : ConcreteEmulates p t X F Φ₁ ε₁)
    (second : ConcreteEmulates t u F G Φ₂ ε₂) :
    ConcreteEmulates p u X G (fun κ r => Φ₂ κ (Φ₁ κ r)) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) := by
  intro A hA
  obtain ⟨S, w₁⟩ := first A hA
  obtain ⟨T, w₂⟩ := second S w₁.eligible
  exact ⟨T, w₁.trans w₂⟩

end ConcreteEmulates

/-! ### 2. Concrete single-child UC composition -/

section OneChild

variable {I O N B J K XQ XR FQ FR Q R : Type} {Res₁ Res₂ ResChild₁ ResChild₂ : Type*}

/-- Lift a designated concrete child witness `(D, Φ_child, ε_child)` for `X` emulating `F` under
`dummyAdversary` through hybrid parent `P` and outer adversary `A`, with outer-to-inner absorption
cost transformer `Φ_absorb` and outer carry transformer `Φ_out`, achieving concrete error
`fun κ r => ε_child κ (Φ_absorb κ r)`. The three premises (`hsim`, `habsorb`, `hcarry`) are
caller-supplied eligibility and tester-transport certificates (mirroring
`UC.Computational.oneChildWitness`). -/
theorem concreteOneChildWitness
    (P : HybridProtocol n I O N B J K)
    (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    {p : ConcreteProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R Res₁}
    {t : ConcreteProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R Res₂}
    {px : ConcreteProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₁}
    {pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : t.adversary (compSim (hybridSim D) A))
    (habsorb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (innerTester P C A Z) draw)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) D C (innerTester P C A Z) draw →
      t.tester κ (Φ_out κ r) (compSim (hybridSim D) A) C Z draw) :
    ConcreteWitness p t (compose P X) (compose P F) A (compSim (hybridSim D) A)
      Φ_out (fun κ r => ε_child κ (Φ_absorb κ r)) := by
  refine ⟨hsim, fun κ r C Z draw h =>
      hcarry κ r C Z draw h (child.carry κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)),
    fun κ r C Z draw h => ?_⟩
  rw [real_endpoint P X A C Z draw κ, ideal_endpoint P F D A C Z draw κ]
  exact child.bound κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)

end OneChild

end Core

/-! ### 3. Concrete-to-asymptotic recovery bridges -/

section AsymptoticBridge

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type} {Res₁ Res₂ : Type*}

/-- **Abstract concrete-to-asymptotic witness bridge:** lifts any `ConcreteWitness` to an
asymptotic `UC.Computational.Witness` once every asymptotically admitted `(C, Z, draw)` eventually
admits a concrete schedule in `IsPoly` and `ε` is negligible along every schedule in `IsPoly`. -/
theorem ConcreteWitness.toWitness
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {pAsym : Profile n I O N₁ R₁ Q R} {tAsym : Profile n I O N₂ R₂ Q R}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (IsPoly : (ℕ → Res₁) → Prop)
    (w : ConcreteWitness p t X F A S Φ ε)
    (hsim : t.adversary S → tAsym.Eligible control S)
    (hcarry : ∀ C Z, pAsym.Tests party control A C Z →
      (∃ κ r draw, t.tester κ r S C Z draw) → tAsym.Tests party control S C Z)
    (hsched : ∀ C Z, pAsym.Tests party control A C Z →
      ∀ draw, IsPPTOn encUnary encBits draw →
        ∃ r : ℕ → Res₁, IsPoly r ∧ ∀ᶠ κ in Filter.atTop, p.tester κ (r κ) A C Z draw)
    (hneg : ∀ r : ℕ → Res₁, IsPoly r → Negligible (fun κ => ε κ (r κ))) :
    Witness party control pAsym tAsym X F A S := by
  refine ⟨hsim w.eligible, fun C Z hz => ?_, fun C Z hz => ?_⟩
  · have hnil : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
      (ComputableInPolyTime.const []).isPPTOn
    obtain ⟨r, _, hEv⟩ := hsched C Z hz _ hnil
    obtain ⟨κ, hκ⟩ := hEv.exists
    exact hcarry C Z hz ⟨κ, Φ κ (r κ), _, w.carry κ (r κ) C Z _ hκ⟩
  · exact Game.IndistinguishableWithin.indistinguishable
      (Within := fun κ r draw => p.tester κ r A C Z draw) (ε := ε) IsPoly
      (fun κ r draw h => w.bound κ r C Z draw h) (hsched C Z hz) hneg

/-- **Abstract concrete-to-asymptotic emulation bridge:** lifts `ConcreteEmulates` to asymptotic
`UC.Computational.EmulatesOn`. -/
theorem ConcreteEmulates.toEmulatesOn
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {pAsym : Profile n I O N₁ R₁ Q R} {tAsym : Profile n I O N₂ R₂ Q R}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (IsPoly : (ℕ → Res₁) → Prop)
    (h : ConcreteEmulates p t X F Φ ε)
    (hpA : ∀ A, pAsym.Eligible control A → p.adversary A)
    (htA : ∀ S, t.adversary S → tAsym.Eligible control S)
    (hcarry : ∀ A S, pAsym.Eligible control A → t.adversary S →
      ∀ C Z, pAsym.Tests party control A C Z →
        (∃ κ r draw, t.tester κ r S C Z draw) → tAsym.Tests party control S C Z)
    (hsched : ∀ A, pAsym.Eligible control A → ∀ C Z, pAsym.Tests party control A C Z →
      ∀ draw, IsPPTOn encUnary encBits draw →
        ∃ r : ℕ → Res₁, IsPoly r ∧ ∀ᶠ κ in Filter.atTop, p.tester κ (r κ) A C Z draw)
    (hneg : ∀ r : ℕ → Res₁, IsPoly r → Negligible (fun κ => ε κ (r κ))) :
    EmulatesOn party control pAsym tAsym X F := fun A hA =>
  let ⟨S, w⟩ := h A (hpA A hA)
  ⟨S, w.toWitness IsPoly (htA S) (hcarry A S hA w.eligible) (hsched A hA) hneg⟩

end AsymptoticBridge

end Cslib.Crypto.Protocols.UC.Computational
