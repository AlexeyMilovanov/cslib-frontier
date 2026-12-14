/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.GGM.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-! Ordinary probabilistic programs use `ppt`; deterministic callbacks reuse `polytime`. -/

namespace CslibFrontierTests.PPTTactic

open Cslib Cslib.Probability Turing.MultiTapeTM

example : IsPPTOn encBits encBits (fun word => do
    let bit ← ProbComp.uniform Bool
    pure (if bit then word.reverse else word)) := by
  ppt

-- The deterministic callback needs a bounded-growth fold rule after sampling.
example : IsPPTOn encBits encBits (fun word => do
    let bit ← ProbComp.uniform Bool
    pure ((bit :: word).foldl (fun reversed next => next :: reversed) [])) := by
  ppt

-- Deterministic captured folds also resolve abstract encoding instances through `ppt`.
example {γ α β : Type} (input : γ ↪ List Bool) (element : α ↪ List Bool)
    (stateEncoding : β ↪ List Bool) (listEncoding : List α ↪ List Bool)
    [ListEncoding element listEncoding] [SizedListEncoding element listEncoding]
    (list : γ → List α) (initial : γ → β) (step : γ → β → α → β)
    (hlist : ComputableInPolyTime list input listEncoding)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : ComputableInPolyTime (fun p : (γ × β) × α => step p.1.1 p.1.2 p.2)
      (encProd (encProd input stateEncoding) element) stateEncoding)
    (growth : γ → ℕ) (hpoly : PolyBounded (fun x => (input x).length) growth)
    (hgrowth : ∀ x state value, value ∈ list x →
      (stateEncoding (step x state value)).length ≤ (stateEncoding state).length + growth x) :
    IsPPTOn input stateEncoding
      (fun x => pure ((list x).foldl (fun state value => step x state value) (initial x))) := by
  ppt

-- Scans capture a sampled bit and reuse certificates at either fixed or runtime indices.
example (rounds : ℕ) (test : List Bool × Bool × ℕ → Bool)
    (htest : ComputableInPolyTime test
      (encProd encBits (encProd encBool encUnary)) encBool) :
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      pure ((List.range rounds).all fun i => test (word, bit, i))) := by
  ppt

example (test : List Bool × Bool × ℕ → Bool)
    (htest : ComputableInPolyTime test
      (encProd encBits (encProd encBool encUnary)) encBool) :
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      pure ((List.range word.length).any fun i => test (word, bit, i))) := by
  fail_if_success (clear htest; ppt)
  ppt

-- A local routine can take a tuple assembled from captured data.
example (sample : (List Bool × ℕ) × List Bool → ProbComp Bool)
    (hsample : IsPPTOn (encProd (encProd encBits encUnary) encBits) encBool sample) :
    IsPPTOn encBits encBool
      (fun word => sample ((word.reverse, word.length), word ++ word)) := by
  ppt

-- Curried callbacks leave a single argument-preparation goal after composition.
-- Sampling twice tests the captured caller through nested monadic continuations.
example (test : ℕ → ℕ → List Bool → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun input => test input.1.1 input.1.2 input.2)) :
    IsPPTOn (encProd encUnary encUnary) encBool (fun input : ℕ × ℕ => do
      let first ← BitString.sampleList input.1
      let second ← BitString.sampleList input.2
      test input.1 input.2 (first ++ second)) := by
  fail_if_success (clear htest; ppt)
  ppt

-- The same callback composes with a computed argument in ordinary let notation.
example (test : ℕ → ℕ → List Bool → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun input => test input.1.1 input.1.2 input.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun input : ℕ × List Bool =>
      let word := input.2 ++ input.2
      test input.1 word.length word) := by
  ppt

-- The callback's first argument may use binary encoding; the sampled count remains unary.
example (test : ℕ → ℕ → List Bool → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd encNat encUnary) encBits) encBool
      (fun input => test input.1.1 input.1.2 input.2)) :
    IsPPTOn (encProd encNat encUnary) encBool (fun input : ℕ × ℕ => do
      let word ← BitString.sampleList input.2
      test input.1 input.2 word) := by
  ppt

-- Failure of the first encoding must leave the second local certificate usable.
example (sample : ℕ → ProbComp Bool)
    (_hUnary : IsPPTOn encUnary encBool sample) (hBinary : IsPPTOn encNat encBool sample) :
    IsPPTOn (encProd encNat encBool) encBool (fun pair => sample pair.1) := by
  ppt

-- The continuation needs unary iteration: an additional binary-output certificate must not
-- force that encoding onto the sampled value. This is the opposite side of a routine call.
set_option maxHeartbeats 12000 in
-- A reduced budget guards against exploring captured folds before a growth contract is available
-- on a rejected encoding branch.
example (sample : List Bool → ProbComp ℕ)
    (hUnary : IsPPTOn encBits encUnary sample) (_hBinary : IsPPTOn encBits encNat sample) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      pure ((List.range n).foldl (fun parity _ => !parity) true)) := by
  ppt

example (sample : List Bool → ProbComp ℕ)
    (_hBinary : IsPPTOn encBits encNat sample) (hUnary : IsPPTOn encBits encUnary sample) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      pure ((List.range n).foldl (fun parity _ => !parity) true)) := by
  ppt

example (sample : List Bool → ProbComp ℕ)
    (hUnary : IsPPTOn encBits encUnary sample) (_hBinary : IsPPTOn encBits encNat sample) :
    IsPPTOn encBits encBool (fun word =>
      (fun n => (List.range n).foldl (fun parity _ => !parity) true) <$> sample word) := by
  ppt

example (sample : List Bool → ProbComp ℕ)
    (_hBinary : IsPPTOn encBits encNat sample) (hUnary : IsPPTOn encBits encUnary sample) :
    IsPPTOn encBits encBool (fun word =>
      (fun n => (List.range n).foldl (fun parity _ => !parity) true) <$> sample word) := by
  ppt

-- Both sides have competing certificates; changing premise order alone cannot find the shared one.
example (shared samplerOnly continuationOnly : ℕ ↪ List Bool)
    (sample : List Bool → ProbComp ℕ) (next : List Bool → ℕ → ProbComp Bool)
    (hsShared : IsPPTOn encBits shared sample) (_hsOther : IsPPTOn encBits samplerOnly sample)
    (hnShared : IsPPTOn (encProd encBits shared) encBool (fun pair => next pair.1 pair.2))
    (_hnOther : IsPPTOn (encProd encBits continuationOnly) encBool
      (fun pair => next pair.1 pair.2)) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      next word n) := by
  ppt

example (shared samplerOnly continuationOnly : ℕ ↪ List Bool)
    (sample : List Bool → ProbComp ℕ) (next : List Bool → ℕ → Bool)
    (hsShared : IsPPTOn encBits shared sample) (_hsOther : IsPPTOn encBits samplerOnly sample)
    (hnShared : ComputableInPolyTime (fun pair => next pair.1 pair.2)
      (encProd encBits shared) encBool)
    (_hnOther : ComputableInPolyTime (fun pair => next pair.1 pair.2)
      (encProd encBits continuationOnly) encBool) :
    IsPPTOn encBits encBool (fun word => next word <$> sample word) := by
  ppt

-- Conditional fallback lets the deterministic fold rules prove the guard.
example : IsPPTOn encBits encBool (fun word =>
    if word.foldl (fun parity _ => !parity) true then ProbComp.uniform Bool else pure false) := by
  ppt

example : IsPPTOn encBits encBool (fun word =>
    if word.foldl (fun parity _ => !parity) true = false then
      ProbComp.uniform Bool else pure false) := by
  ppt

-- GGM keeps the original path available after a certified seed sampler.
example (sample : List Bool → ProbComp (List Bool)) (generator : List Bool → List Bool)
    (hsample : IsPPTOn encBits encBits sample)
    (hgenerator : ComputableInPolyTime generator encBits encBits) :
    IsPPTOn encBits encBits (fun path => do
      let seed ← sample path
      pure (Crypto.GGM.eval generator seed path)) := by
  ppt

private noncomputable def sampleTagged (word : List Bool) : ProbComp (List Bool) := do
  let bit ← ProbComp.uniform Bool
  pure (bit :: word)

@[program_certificate]
private theorem sampleTagged_ppt : IsPPTOn encBits encBits sampleTagged := by
  unfold sampleTagged
  ppt

attribute [irreducible] sampleTagged

example : IsPPTOn encBits encBits sampleTagged := by ppt

-- The named implementation stays folded inside a captured continuation and a conditional.
example : IsPPTOn encBits encBits (fun word => do
    let tagged ← sampleTagged word
    if word = [] then sampleTagged tagged else sampleTagged (tagged ++ word)) := by
  ppt

-- The same registered probabilistic certificate is compositional under fun_prop.
example : IsPPTOn encBits encBits (fun word => sampleTagged (word ++ word)) := by
  fun_prop

private noncomputable def sampleFixed (n : ℕ) (word : List Bool) : ProbComp (List Bool) :=
  sampleTagged (List.replicate n false ++ word)

@[program_certificate]
private theorem sampleFixed_zero (n : ℕ) (h : n = 0) :
    IsPPTOn encBits encBits (sampleFixed n) := by
  subst n
  fun_prop [sampleFixed]

@[program_certificate]
private theorem sampleFixed_ppt (n : ℕ) : IsPPTOn encBits encBits (sampleFixed n) := by
  fun_prop [sampleFixed]

attribute [irreducible] sampleFixed

-- An inapplicable registered side condition must not hide the next certificate.
example : IsPPTOn encBits encBits (sampleFixed 1) := by ppt

private def namedSample (_c _a : ℕ ↪ List Bool) (sample : List Bool → ProbComp ℕ) :
    List Bool → ProbComp ℕ := sample

private def namedNext (_c _b : ℕ ↪ List Bool) (next : List Bool → ℕ → ProbComp Bool) :
    List Bool → ℕ → ProbComp Bool := next

-- The side condition makes these exercise named-certificate lookup rather than fun_prop alone.
@[program_certificate]
private theorem namedSample_other (c a : ℕ ↪ List Bool) (sample : List Bool → ProbComp ℕ)
    (_t : True) (h : IsPPTOn encBits a sample) :
    IsPPTOn encBits a (namedSample c a sample) := h

@[program_certificate]
private theorem namedSample_shared (c a : ℕ ↪ List Bool) (sample : List Bool → ProbComp ℕ)
    (_t : True) (h : IsPPTOn encBits c sample) :
    IsPPTOn encBits c (namedSample c a sample) := h

@[program_certificate]
private theorem namedNext_other (c b : ℕ ↪ List Bool) (next : List Bool → ℕ → ProbComp Bool)
    (_t : True) (h : IsPPTOn (encProd encBits b) encBool (fun p => next p.1 p.2)) :
    IsPPTOn (encProd encBits b) encBool (fun p => namedNext c b next p.1 p.2) := h

@[program_certificate]
private theorem namedNext_shared (c b : ℕ ↪ List Bool) (next : List Bool → ℕ → ProbComp Bool)
    (_t : True) (h : IsPPTOn (encProd encBits c) encBool (fun p => next p.1 p.2)) :
    IsPPTOn (encProd encBits c) encBool (fun p => namedNext c b next p.1 p.2) := h

attribute [irreducible] namedSample namedNext

-- Neither routine's first registered certificate is compatible with the other routine.
example (c a b : ℕ ↪ List Bool) (sample : List Bool → ProbComp ℕ)
    (next : List Bool → ℕ → ProbComp Bool)
    (hsC : IsPPTOn encBits c sample) (_hsA : IsPPTOn encBits a sample)
    (hnC : IsPPTOn (encProd encBits c) encBool (fun p => next p.1 p.2))
    (_hnB : IsPPTOn (encProd encBits b) encBool (fun p => next p.1 p.2)) :
    IsPPTOn encBits encBool (fun word => do
      let n ← namedSample c a sample word
      namedNext c b next word n) := by
  ppt

-- Deterministic captured iteration composes with probabilistic code through the shared rules.
example {α β : Type} (input : α ↪ List Bool) (stateEncoding : β ↪ List Bool)
    (count : α → ℕ) (initial : α → β) (step : α → β → β)
    (hcount : ComputableInPolyTime count input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : ComputableInPolyTime (fun p : α × β => step p.1 p.2)
      (encProd input stateEncoding) stateEncoding)
    (growth : α → ℕ) (hpoly : PolyBounded (fun x => (input x).length) growth)
    (hgrowth : ∀ x state, (stateEncoding (step x state)).length ≤
      (stateEncoding state).length + growth x) :
    IsPPTOn input stateEncoding (fun x => pure ((step x)^[count x] (initial x))) := by
  ppt

-- Neither an unknown sampler nor a non-dyadic finite uniform law is a free operation.
example (_sample : List Bool → ProbComp Bool) : True := by
  fail_if_success have : IsPPTOn encBits encBool _sample := by ppt
  let encFin3 : Fin 3 ↪ List Bool := Fin.valEmbedding.trans encNat
  fail_if_success have : IsPPTOn encBits encFin3 (fun _ => ProbComp.uniform (Fin 3)) := by ppt
  trivial

private def encTagPair : (List Bool × Bool) ↪ List Bool :=
  ⟨fun p => encProd encBits encBool p, (encProd encBits encBool).injective⟩

@[simp]
private theorem encTagPair_apply (p : List Bool × Bool) :
    encTagPair p = encProd encBits encBool p := rfl

-- Closed PPT normalization preserves custom primitive-encoding `_apply` lemmas so
-- `polytimeNormSimp` does not unfold encoded arguments before certificates or `fun_prop` match.
example (f : List Bool → ProbComp Bool)
    (hf : IsPPTOn (encProd encBits encBool) encBool (fun p => f (encTagPair p))) :
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      if bit then f (encTagPair (word, bit)) else pure false) := by
  ppt

private structure TagPair where
  word : List Bool
  bit : Bool

private enc_structure encTagPairStruct : TagPair where
  word : encBits, bit : encBool

-- Closed PPT normalization likewise preserves `enc_structure`-generated `_apply` lemmas
-- (`Function.Embedding.trans` bodies).
example (f : List Bool → ProbComp Bool)
    (hf : IsPPTOn encTagPairStruct encBool (fun p => f (encTagPairStruct p))) :
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      if bit then f (encTagPairStruct ⟨word, bit⟩) else pure false) := by
  ppt

-- Closed PPT normalization preserves core encoding-unfolding `@[simp]` lemmas (`encProd_apply`,
-- `encBits_apply`), so a local `let` using `encProd` still unifies under `withEncodingGuard`.
example (g : (List Bool × List Bool → List Bool) → List Bool → ProbComp Bool) :
    let norm : List Bool × List Bool → List Bool := fun p => encProd encBits encBits p
    IsPPTOn encBits encBool (fun w => g norm w) →
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      if bit then g (fun p => encProd encBits encBits p) word else pure false) := by
  intro norm h
  ppt

-- Closed PPT normalization also preserves `Turing.MultiTapeTM.encUnit_apply`, so a local `let`
-- using `encUnit` still unifies under `withEncodingGuard`.
example (g : (Unit → List Bool) → List Bool → ProbComp Bool) :
    let norm : Unit → List Bool := fun u => encUnit u
    IsPPTOn encBits encBool (fun w => g norm w) →
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      if bit then g (fun u => encUnit u) word else pure false) := by
  intro norm h
  ppt

/-! ## Fast-path, iteration, and fallback hardening regressions -/

-- Unique local certificate resolves an unassigned output-encoding metavariable on the fast path.
example (c : ℕ ↪ List Bool) (sample : List Bool → ProbComp ℕ)
    (next : List Bool → ℕ → ProbComp Bool)
    (hs : IsPPTOn encBits c sample)
    (hn : IsPPTOn (encProd encBits c) encBool (fun p => next p.1 p.2)) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      next word n) := by
  refine IsPPTOn.bind_with (by ppt) ?_
  ppt

-- Ambiguous local certificates with competing output encodings defer to joint search cleanly.
example (a b : ℕ ↪ List Bool) (sample : List Bool → ProbComp ℕ)
    (next : List Bool → ℕ → ProbComp Bool)
    (_hsA : IsPPTOn encBits a sample) (hsB : IsPPTOn encBits b sample)
    (hnB : IsPPTOn (encProd encBits b) encBool (fun p => next p.1 p.2)) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      next word n) := by
  ppt

private structure ProgBox where
  run : List Bool → ProbComp Bool

-- Target-only definitional projection reduction (`dsimpTargetDef?`) on closed PPT goals.
example (f : List Bool → ProbComp Bool) (hf : IsPPTOn encBits encBool f) :
    IsPPTOn encBits encBool (ProgBox.mk fun word => do
      let bit ← f word
      pure (!bit)).run := by
  ppt

private abbrev WrappedPPT (f : List Bool → ProbComp Bool) : Prop :=
  IsPPTOn encBits encBool f

-- Reducible `abbrev` wrapper on a local certificate hypothesis is matched on the fast path.
example (f : List Bool → ProbComp Bool) (hf : WrappedPPT f) :
    IsPPTOn encBits encBool (fun word => do
      let bit ← f word
      pure (!bit)) := by
  ppt

-- Local `let`-bound iteration exposes `OracleComp.iterate` via `whnfR` in `iterateStepCaptures?`.
example (step : List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn encBits encBits step)
    (hshrink : ∀ state next, next ∈ (ProbComp.eval (step state)).support →
      next.length ≤ state.length) :
    let runLoop : List Bool → ProbComp (List Bool) :=
      fun word => OracleComp.iterate word.length step word
    IsPPTOn encBits encBits runLoop := by
  intro runLoop
  ppt

-- Captured iteration with left-associated `s + g₁ + g₂` growth aligned via `Nat.add_assoc`,
-- with a shadowed `LE ℕ` / `HAdd ℕ ℕ ℕ` hypothesis placed ahead of the real bound so
-- `dischargeGrowthGoal` must reject the shadowed instance before aligning `hgrowth`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (hpoly : PolyBounded List.length (fun word : List Bool => word.length + word.length))
    (_hshadow : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      @LE.le ℕ ⟨fun a b => b ≤ a⟩ next.length
        (@HAdd.hAdd ℕ ℕ ℕ ⟨fun a _ => a⟩ state.length (word.length + word.length)))
    (hgrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + word.length + word.length) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  fail_if_success (clear hgrowth; ppt)
  ppt

-- Non-captured iteration with an input-dependent `PolyBounded` growth bound.
example (step : List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn encBits encBits step)
    (hpoly : PolyBounded List.length (fun word : List Bool => word.length))
    (hgrowth : ∀ (word : List Bool) state next, next ∈ (ProbComp.eval (step state)).support →
      next.length ≤ state.length + word.length) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length step word) := by
  ppt

-- Closed PPT fallback still invokes full `polytimeSimpFallback` (`zetaDelta := true`) when
-- `polytimeNormSimp` leaves a local non-encoding `let` unchanged.
example :
    let step : List Bool → ProbComp Bool := fun w => pure w.isEmpty
    IsPPTOn encBits encBool (fun word => if word.isEmpty then step word else pure false) := by
  intro step
  ppt

-- Multiple `PolyBounded` hypotheses: `hpoly1` appears first but only `hpoly2` matches `hgrowth`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (f1 f2 : List Bool → ℕ)
    (_hpoly1 : PolyBounded List.length f1)
    (hpoly2 : PolyBounded List.length f2)
    (hgrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f2 word) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  ppt

-- Symmetric multi-growth case: `hgrowth1` appears first but only `hgrowth2` has `PolyBounded`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (f1 f2 : List Bool → ℕ)
    (_hgrowth1 : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f1 word)
    (hgrowth2 : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f2 word)
    (hpoly2 : PolyBounded List.length f2) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  ppt

-- Multiple `PolyBounded` hypotheses where `hgrowth` needs Aesop `simp` (`0 + f2 word`), verifying
-- `applyIterate` leaves `?growth` unassigned so Aesop backtracks from `hpoly1` to `hpoly2`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (f1 f2 : List Bool → ℕ)
    (_hpoly1 : PolyBounded List.length f1)
    (hpoly2 : PolyBounded List.length f2)
    (hgrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + (0 + f2 word)) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  ppt

-- Direct `isCanonicalNatHAdd` check: canonical `LE ℕ` (`≤`) with a shadowed `HAdd ℕ ℕ ℕ`
-- instance on a left-associated sum is rejected cleanly instead of applying `Nat.add_assoc`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (hpoly : PolyBounded List.length (fun word : List Bool => word.length + word.length))
    (_hshadowAdd : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤
        @HAdd.hAdd ℕ ℕ ℕ ⟨fun a _ => a⟩
          (@HAdd.hAdd ℕ ℕ ℕ ⟨fun a _ => a⟩ state.length word.length) word.length)
    (hgrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + word.length + word.length) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  fail_if_success (clear hgrowth; ppt)
  ppt

-- Two-step binder-type safety: a same-arity `≤` bound for `step1` ahead of `step2`'s bound must
-- never unify its `support` binder against `step2`'s binder in `dischargeGrowthGoal` when
-- `Nat.add_assoc` alignment is required.
example (step1 step2 : List Bool → List Bool → ProbComp (List Bool))
    (hstep2 : IsPPTOn (encProd encBits encBits) encBits (fun p => step2 p.1 p.2))
    (hpoly : PolyBounded List.length (fun word : List Bool => word.length + word.length))
    (_hgrowth1 : ∀ word state next, next ∈ (ProbComp.eval (step1 word state)).support →
      next.length ≤ state.length + word.length + word.length)
    (hgrowth2 : ∀ word state next, next ∈ (ProbComp.eval (step2 word state)).support →
      next.length ≤ state.length + word.length + word.length) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step2 word) word) := by
  fail_if_success (clear hgrowth2; ppt)
  ppt

private structure PolyTag (f : List Bool → ℕ) : Prop where
  hp : PolyBounded List.length f

private theorem polyBounded_of_polyTag {f : List Bool → ℕ} (h : PolyTag f) :
    PolyBounded (fun a : List Bool => a.length) f :=
  h.hp

private structure GrowthTag (step : List Bool → List Bool → ProbComp (List Bool))
    (f : List Bool → ℕ) : Prop where
  hg : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
    next.length ≤ state.length + f word

private theorem growth_of_growthTag {step : List Bool → List Bool → ProbComp (List Bool)}
    {f : List Bool → ℕ} (h : GrowthTag step f) :
    ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f word :=
  h.hg

section
attribute [local aesop safe apply (rule_sets := [PPT])] polyBounded_of_polyTag growth_of_growthTag

-- Single unrelated local `PolyBounded` alongside an Aesop-derived true `PolyBounded`:
-- `applyIterate` must not irreversibly commit `?growth := unrelated`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (unrelated f2 : List Bool → ℕ)
    (_hOtherPoly : PolyBounded List.length unrelated)
    (hTag2 : PolyTag f2)
    (hgrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f2 word) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  ppt

-- Single unrelated local growth bound alongside Aesop-derived true `PolyBounded` and growth:
-- `applyIterate` must preserve Aesop backtracking instead of committing `_hBadGrowth`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (f1 f2 : List Bool → ℕ)
    (hTag2 : PolyTag f2)
    (_hBadGrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f1 word)
    (hGoodTag : GrowthTag step f2) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  ppt

end

-- `OracleComp.iterate` as the first stage of `bind_with` with unassigned intermediate state
-- encoding `?stateEncoding`: eager discharge must not commit to `encA` ahead of `encB`.
example (encA encB : ℕ ↪ List Bool) (step : ℕ → ProbComp ℕ)
    (next : List Bool → ℕ → ProbComp Bool)
    (_hinitA : ComputableInPolyTime (fun _ : List Bool => 0) encBits encA)
    (_hstepA : IsPPTOn encA encA step)
    (_hshrinkA : ∀ state n, n ∈ (ProbComp.eval (step state)).support →
      (encA n).length ≤ (encA state).length)
    (hinitB : ComputableInPolyTime (fun _ : List Bool => 0) encBits encB)
    (hstepB : IsPPTOn encB encB step)
    (hshrinkB : ∀ state n, n ∈ (ProbComp.eval (step state)).support →
      (encB n).length ≤ (encB state).length)
    (hnextB : IsPPTOn (encProd encBits encB) encBool (fun p => next p.1 p.2)) :
    IsPPTOn encBits encBool (fun word => do
      let s ← OracleComp.iterate word.length step 0
      next word s) := by
  ppt

-- Polymorphic `map_with` must not leave the intermediate encoding metavariable unassigned.
example : IsPPTOn encBits encBool
    (fun word => (fun (_ : ℕ) => word.isEmpty) <$> (pure 0 : ProbComp ℕ)) := by
  ppt

-- Applied structure projection inside a lambda (`hasProgramCtorProj` on `.proj` head).
example (f : List Bool → ProbComp Bool) (hf : IsPPTOn encBits encBool f) :
    IsPPTOn (encProd encBits encBool) encBool (fun p =>
      (ProgBox.mk fun word => do
        let bit ← f word
        pure (!bit)).run p.1) := by
  ppt

section
attribute [local aesop safe apply] polyBounded_of_polyTag

-- `default` Aesop rule set (without `rule_sets := [PPT]`) is recognized by `hasPolyBoundedSource`.
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (f : List Bool → ℕ)
    (hTag : PolyTag f)
    (hgrowth : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + f word) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  ppt

end

-- Local `let` alias hiding `PolyBounded` with a `simp`-assisted growth bound (`0 + f word`).
example (step : List Bool → List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (f : List Bool → ℕ) :
    let P : Prop := PolyBounded List.length f
    P →
    (∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      next.length ≤ state.length + (0 + f word)) →
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length (step word) word) := by
  intro P hP hgrowth
  ppt

-- Oracle `do`-block with pair destructuring, conditional branching, and a tuple-matching closed
-- leaf certificate (`match x with | (n, state, input) => ...`).
example {σ : Type} {encσ : σ ↪ List Bool}
    (choose : ℕ → Unit → ProbComp (List Bool × σ))
    (guess : ℕ → σ → Option (List Bool) → ProbComp Bool)
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBits encσ)
      (fun x => choose x.1 x.2))
    (hguess : IsPPTOn (encProd encUnary (encProd encσ (encOption encBits))) encBool
      (fun x => match x with | (n, state, input) => guess n state input))
    (loop : List Bool → FunctionOracleComp Unit (List Bool))
    (hloop : IsOraclePPTOn encBits encBits loop)
    (condFn : ℕ → List Bool → Bool)
    (hcond : ComputableInPolyTime (fun p : ℕ × List Bool => condFn p.1 p.2)
      (encProd encUnary encBits) encBool) :
    IsOraclePPTOn (encProd encUnary encBits) encBool (fun input => do
      let (ch, state) ← ProbOracleComp.sample (choose input.1 ())
      if condFn input.1 ch then do
        let st ← loop ch
        ProbOracleComp.sample (guess input.1 state (some st))
      else
        ProbOracleComp.sample (guess input.1 state none)) := by
  ppt

end CslibFrontierTests.PPTTactic
