/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Morphism

/-!
# The lambda cube as one family of pure type systems

Three independent switches control polymorphism, types depending on terms, and type operators.
The eight combinations give the lambda cube. All share the axiom `star : box` and the product
rule `(star, star, star)`. The additional triples are `(box, star, star)`, `(star, box, box)`, and
`(box, box, box)`, respectively. These are the pairs in [Barendregt1991], Definition 2.1(v),
interpreted as triples as in Definition 3.3(i).

## Main definitions

* `CubeSort`, `Cube`, `Cube.specification`: the sorts, corners, and pure type system
  specifications of the lambda cube.
* `Cube.lambdaArrow`, `Cube.lambda2`, `Cube.lambdaP`, `Cube.lambdaP2`, `Cube.lambdaOmegaWeak`,
  `Cube.lambdaOmega`, `Cube.lambdaPOmegaWeak`, `Cube.lambdaC`: the eight named corners of the
  lambda cube.

## Main results

* `Cube.typing_mono`: enabling features preserves all typing derivations.
* `Cube.identity_typing`: the ordinary identity is derivable at every corner.
* `Cube.polymorphicIdentity_typing`: enabling polymorphism derives the closed polymorphic identity.

These are instances of the shared judgment, rather than separate copies of the typing rules.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

/-- The type and kind sorts of the lambda cube. -/
inductive CubeSort where
  /-- The sort of types. -/
  | star
  /-- The sort of kinds. -/
  | box
  deriving DecidableEq

/-- A corner of the lambda cube, determined by three independent formation rules. -/
structure Cube where
  /-- Permit terms to depend polymorphically on types. -/
  polymorphism : Bool
  /-- Permit types to depend on terms. -/
  dependency : Bool
  /-- Permit types to depend on types. -/
  operators : Bool
  deriving DecidableEq

namespace Cube

open CubeSort

/-- Simply typed lambda calculus (`λ→`). -/
@[expose] def lambdaArrow : Cube := ⟨false, false, false⟩
/-- Second-order polymorphic lambda calculus (`λ2`, System F). -/
@[expose] def lambda2 : Cube := ⟨true, false, false⟩
/-- First-order dependently typed lambda calculus (`λP`, LF). -/
@[expose] def lambdaP : Cube := ⟨false, true, false⟩
/-- Polymorphic dependently typed lambda calculus (`λP2`). -/
@[expose] def lambdaP2 : Cube := ⟨true, true, false⟩
/-- Weakly higher-order simply typed lambda calculus (`λω_`). -/
@[expose] def lambdaOmegaWeak : Cube := ⟨false, false, true⟩
/-- Higher-order polymorphic lambda calculus (`λω`, System Fω). -/
@[expose] def lambdaOmega : Cube := ⟨true, false, true⟩
/-- Weakly higher-order dependently typed lambda calculus (`λPω_`). -/
@[expose] def lambdaPOmegaWeak : Cube := ⟨false, true, true⟩
/-- The calculus of constructions (`λC`), the top corner of the lambda cube. -/
@[expose] def lambdaC : Cube := ⟨true, true, true⟩

/-- The pure type system associated to a corner of the lambda cube. -/
@[expose] def specification (C : Cube) : Specification CubeSort where
  axioms s t := s = star ∧ t = box
  rule s t r := r = t ∧ match s, t with
    | star, star => True
    | box, star => C.polymorphism = true
    | star, box => C.dependency = true
    | box, box => C.operators = true

/-- Sort axioms and product formation are functional at every corner of the cube. -/
theorem functional (C : Cube) : C.specification.Functional where
  axiom_unique h h' := h.2.trans h'.2.symm
  rule_unique h h' := h.1.trans h'.1.symm

/-- Every edge, face inclusion and diagonal inclusion of the lambda cube preserves typing. -/
theorem typing_mono {C D : Cube}
    (hp : C.polymorphism = true → D.polymorphism = true)
    (hd : C.dependency = true → D.dependency = true)
    (ho : C.operators = true → D.operators = true)
    {Γ : List (Term CubeSort)} {t A : Term CubeSort}
    (h : Typing C.specification Γ t A) : Typing D.specification Γ t A := by
  refine Typing.mono (P := C.specification) (Q := D.specification) (fun h => h) ?_ h
  intro s₁ s₂ s₃ hr
  refine ⟨hr.1, ?_⟩
  cases s₁ <;> cases s₂
  · trivial
  · exact hd hr.2
  · exact hp hr.2
  · exact ho hr.2

/-- The ordinary annotated identity in a context containing its type variable. -/
@[expose] def identity : Term CubeSort := .lam (.bvar 0) (.bvar 0)

/-- The type of `identity`; index one refers past the argument binder. -/
@[expose] def identityType : Term CubeSort := .pi (.bvar 0) (.bvar 1)

/-- The ordinary identity is typable at every corner of the lambda cube. -/
theorem identity_typing (C : Cube) :
    Typing C.specification [.sort star] identity identityType := by
  have hs : Typing C.specification [] (.sort star) (.sort box) := .sort ⟨rfl, rfl⟩
  have hA : Typing C.specification [.sort star] (.bvar 0) (.sort star) := .var hs
  exact .lam hA (.weaken hA hA) ⟨rfl, trivial⟩ (.var hA)

/-- The closed identity polymorphic over all types of sort `star`. -/
@[expose] def polymorphicIdentity : Term CubeSort := .lam (.sort star) identity

/-- Universal quantification of the type of the identity. -/
@[expose] def polymorphicIdentityType : Term CubeSort := .pi (.sort star) identityType

/-- Polymorphism is sufficient to type the closed polymorphic identity in the shared judgment. -/
theorem polymorphicIdentity_typing (C : Cube) (hp : C.polymorphism = true) :
    Typing C.specification [] polymorphicIdentity polymorphicIdentityType := by
  have hs : Typing C.specification [] (.sort star) (.sort box) := .sort ⟨rfl, rfl⟩
  have hA : Typing C.specification [.sort star] (.bvar 0) (.sort star) := .var hs
  have hId : Typing C.specification [.sort star] identityType (.sort star) :=
    .pi hA (.weaken hA hA) ⟨rfl, trivial⟩
  exact .lam hs hId ⟨rfl, hp⟩ (identity_typing C)

end Cube

end Cslib.LambdaCalculus.PureTypeSystem
