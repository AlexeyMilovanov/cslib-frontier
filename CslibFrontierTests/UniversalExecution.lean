/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SpecializeInterpreter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionRealization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LookupRun

/-!
# Universal-machine execution, composition, and specialization tests

Concrete executable witnesses covering universal execution, multi-pass composition, finite native
realization, universal poly-time coding, resource bounds, and description
specialization/interpretation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalExecution

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### Execution and composition at halting and emission boundaries -/

private def emitsAcrossSilence : Desc where
  tapes := 0
  q₀ := 0
  table :=
    [(⟨0, none, []⟩, ⟨.zero, [], some 0, some 1⟩),
      (⟨1, none, []⟩, ⟨.zero, [], none, some 2⟩),
      (⟨2, none, []⟩, ⟨.zero, [], some 1, none⟩)]

private def missingTransition : Desc where
  tapes := 0
  q₀ := 0
  table := [(⟨0, some 0, []⟩, ⟨.pos, [], some 7, some 1⟩)]

private def halted : SCfg := ⟨none, 1, []⟩

private def zeroTape : Tape := ⟨0, [], [some 0]⟩

example :
    simulate emitsAcrossSilence [] 0 = ([], false) ∧
      simulate emitsAcrossSilence [] 1 = ([0], false) ∧
      simulate emitsAcrossSilence [] 2 = ([0], false) ∧
      simulate emitsAcrossSilence [] 3 = ([0, 1], true) ∧
      simulate emitsAcrossSilence [] 8 = ([0, 1], true) ∧
      simulate missingTransition [0, 1] 1 = ([7], false) ∧
      simulate missingTransition [0, 1] 2 = ([7], true) ∧
      simulate missingTransition [0, 1] 6 = ([7], true) ∧
      simulate missingTransition [] 0 = ([], false) ∧
      simulate missingTransition [] 1 = ([], true) ∧
      (let c := (stepOut missingTransition [0, 1])^[2] (init missingTransition, []);
        (c.1.inputPos, c.1.state, c.2) = (2, none, [7])) ∧
      stepWith emitsAcrossSilence halted none = (halted, none) ∧
      stepOut emitsAcrossSilence [] (halted, [7, 0]) = (halted, [7, 0]) ∧
      [0, 1, 2, 3].map (inputSymbol [0, 1]) = [none, some 0, some 1, none] ∧
      [0, 1, 2].map (inputSymbol []) = [none, none, none] ∧
      [0, 1, 2, 3].map (fun p => moveInput p (inputSymbol [0, 1] p) .pos) = [1, 2, 3, 3] ∧
      [0, 1, 2, 3].map (fun p => moveInput p (inputSymbol [0, 1] p) .neg) = [0, 0, 1, 2] ∧
      [0, 1].map (fun p => moveInput p (inputSymbol [] p) .pos) = [1, 1] ∧
      (let t := (zeroTape.apply (none, .pos)).move .neg;
        (t.head, t.read) = (0, some 0)) ∧
      (let t := (zeroTape.apply (some none, .pos)).move .neg;
        (t.head, t.read) = (0, none)) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

-- Ordinary `module` imports expose `lookStep`, so both `lookStep` and `lookRun` unfold to
-- `stepWith` by `rfl` for an arbitrary input oracle `look` (not only `inputSymbol`).
example {π : Type} (d : Desc) (look : π × ℕ → Option ℕ) (p : π) (cfg : SCfg) (out : List ℕ) :
    lookStep d look p (cfg, out) =
        ((stepWith d cfg (look (p, cfg.inputPos))).1,
          out ++ (stepWith d cfg (look (p, cfg.inputPos))).2.toList) ∧
      lookRun d look (p, (cfg, out), [true]) =
        ((stepWith d cfg (look (p, cfg.inputPos))).1,
          out ++ (stepWith d cfg (look (p, cfg.inputPos))).2.toList) :=
  ⟨rfl, rfl⟩

example :
    lookRun missingTransition (fun _ : Unit × ℕ => some 0)
        ((), (init missingTransition, []), [false, true]) =
      (⟨none, 2, []⟩, [7]) :=
  rfl

private def copyBits : Desc where
  tapes := 0
  q₀ := 10
  table :=
    [(⟨10, some 0, []⟩, ⟨.pos, [], some 0, some 10⟩),
     (⟨10, some 1, []⟩, ⟨.pos, [], some 1, some 10⟩)]

private def firstBit : Desc where
  tapes := 0
  q₀ := 20
  table :=
    [(⟨20, some 0, []⟩, ⟨.zero, [], some 0, none⟩),
     (⟨20, some 1, []⟩, ⟨.zero, [], some 1, none⟩)]

private def emptyOutput : Desc where
  tapes := 0
  q₀ := 30
  table := []

private def controlAt (outer inner : Desc) (input : List ℕ) (ticks : ℕ) : Ctl :=
  (fun c : Ctl => cstep c (inputSymbol input c.inner.cfg.inputPos))^[ticks] (ctl₀ outer inner)

private def composedOutput (outer inner : Desc) (input : List ℕ) (ticks : ℕ) : List Bool :=
  ((List.range ticks).map fun i => gEmit (controlAt outer inner input i)).flatten

example :
    simulate copyBits [0, 1] 3 = ([0, 1], true) ∧
      composedOutput copyBits emitsAcrossSilence [] 3 = [] ∧
      composedOutput copyBits emitsAcrossSilence [] 4 = [false] ∧
      composedOutput copyBits emitsAcrossSilence [] 8 = [false, true] ∧
      (controlAt copyBits emitsAcrossSilence [] 11).outer.cfg.state.isNone = false ∧
      (controlAt copyBits emitsAcrossSilence [] 12).outer.cfg.state.isNone = true ∧
      composedOutput copyBits emitsAcrossSilence [] 20 = [false, true] ∧
      composedOutput firstBit emitsAcrossSilence [] 3 = [] ∧
      composedOutput firstBit emitsAcrossSilence [] 4 = [false] ∧
      (controlAt firstBit emitsAcrossSilence [] 4).outer.cfg.state.isNone = true ∧
      composedOutput firstBit emitsAcrossSilence [] 20 = [false] ∧
      (controlAt copyBits emptyOutput [] 1).outer.cfg.state.isNone = false ∧
      (controlAt copyBits emptyOutput [] 2).outer.cfg.state.isNone = true ∧
      composedOutput copyBits emptyOutput [] 8 = [] := by decide

private def innerSymbolAt (position : ℕ) : Option ℕ :=
  let outer : SCfg := ⟨some copyBits.q₀, position, []⟩
  let c : Ctl :=
    { outer := ⟨copyBits, outer⟩
      inner := ⟨emitsAcrossSilence, init emitsAcrossSilence⟩
      countdown := position
      cur := 0 }
  gSym ((fun c : Ctl => cstep c none)^[3] c)

private def scannedSymbolAt (position : ℕ) : Option ℕ :=
  let inner : SCfg := ⟨some copyBits.q₀, position, []⟩
  let c : Ctl :=
    { outer := ⟨copyBits, init copyBits⟩
      inner := ⟨copyBits, inner⟩
      countdown := 1
      cur := 0 }
  xSym (streamState { ctl := c, countdown := position, cur := 0 } cNext [false, true] 2)

private def passOutput (outer inner : Desc) (input : List Bool) (passes : ℕ) : List Bool :=
  ((List.range passes).map fun i =>
    gEmit (streamState (passState (cInit outer inner) cNext cEnd input i)
      cNext input input.length).ctl).flatten

example :
    [0, 1, 2, 3].map innerSymbolAt = [none, some 0, some 1, none] ∧
      [0, 1, 2, 3].map scannedSymbolAt = [none, some 0, some 1, none] ∧
      passOutput copyBits copyBits [false, true] 3 = [] ∧
      passOutput copyBits copyBits [false, true] 4 = [false] ∧
      passOutput copyBits copyBits [false, true] 8 = [false, true] ∧
      passOutput copyBits copyBits [false, true] 20 = [false, true] ∧
      passOutput firstBit copyBits [true, false] 20 = [true] ∧
      passOutput copyBits emptyOutput [] 8 = [] := by decide

-- Wire-layout preservation for `eComposePair`, `eCtl`, and `eCSt` against the pre-migration
-- nested-pair encodings.
example (p : ComposePair) :
    eComposePair p = encProd (encProd eDesc eCfg) (encProd eDesc eCfg)
      ((p.outer.desc, p.outer.cfg), (p.inner.desc, p.inner.cfg)) := rfl

example (c : Ctl) :
    eCtl c = encProd (encProd (encProd eDesc eCfg) (encProd eDesc eCfg))
      (encProd encNat encUnary)
      (((c.outer.desc, c.outer.cfg), (c.inner.desc, c.inner.cfg)), (c.countdown, c.cur)) := rfl

example (s : CSt) :
    eCSt s = encProd eCtl (encProd encNat encUnary) (s.ctl, s.countdown, s.cur) := rfl

example :
    let w := [true, false]
    let s₀ := cInit firstBit copyBits
    let s₁ := streamState s₀ cNext w w.length
    let s₂ := cEnd s₁
    let s₃ := streamState s₂ cNext w w.length
    let s₄ := cEnd s₃
    let s₅ := streamState s₄ cNext w w.length
    let s₆ := cEnd s₅
    let s₇ := cEnd (streamState s₆ cNext w w.length)
    xSym s₁ = some 1 ∧ gEmit s₁.ctl = [] ∧
      s₂.countdown = 2 ∧ s₂.ctl.countdown = 0 ∧ s₂.ctl.cur = 1 ∧ gSym s₂.ctl = some 1 ∧
      xSym s₃ = some 0 ∧ s₄.countdown = 3 ∧
      xSym s₅ = none ∧ s₆.ctl.inner.cfg.state = none ∧ gEmit s₆.ctl = [true] ∧
      s₇.ctl.outer.cfg.state = none ∧ s₇.ctl.inner.cfg.state = some copyBits.q₀ ∧
      s₇.countdown = 1 := by
  decide

example :
    let d : Desc := ⟨0, 0, []⟩
    let c₀ : SCfg := ⟨none, 0, []⟩
    let c₁ : SCfg := ⟨some 0, 1, []⟩
    let base : Ctl := { outer := ⟨d, c₀⟩, inner := ⟨d, c₀⟩, countdown := 0, cur := 0 }
    eCtl base ≠ eCtl { base with outer := ⟨d, c₁⟩ } ∧
      eCtl base ≠ eCtl { base with inner := ⟨d, c₁⟩ } ∧
      eCtl base ≠ eCtl { base with countdown := 1 } ∧
      eCtl base ≠ eCtl { base with cur := 1 } ∧
      eCSt { ctl := base, countdown := 0, cur := 0 } ≠
        eCSt { ctl := base, countdown := 1, cur := 0 } ∧
      eCSt { ctl := base, countdown := 0, cur := 0 } ≠
        eCSt { ctl := base, countdown := 0, cur := 1 } := by
  decide

/-! ### Finite native machine realization of a concrete description -/

private def exampleDesc : Desc :=
  ⟨2, 3,
    [(⟨3, some 7, [none, none]⟩, ⟨1, [(some (some 11), -1)], some 13, some 4⟩),
     (⟨3, some 7, [none, none]⟩, ⟨0, [], some 99, none⟩),
     (⟨4, some 9, [none, none]⟩,
      ⟨1, [(some none, 1), (some (some 17), 1), (some (some 101), 1)], some 19, some 5⟩),
     (⟨5, none, [some 11, none]⟩, ⟨0, [], some 23, none⟩)]⟩

private def exampleInput : List ℕ := [7, 9, 1000000]

private def firstTape : Fin exampleDesc.tapes := ⟨0, by decide⟩

example :
    simulate exampleDesc exampleInput 1 = ([13], false) ∧
      (run exampleDesc exampleInput 1).workTapes.map Tape.head = [-1, 0] ∧
      simulate exampleDesc exampleInput 2 = ([13, 19], false) ∧
      (run exampleDesc exampleInput 2).inputPos = 3 ∧
      (run exampleDesc exampleInput 2).workTapes.map Tape.head = [0, 1] ∧
      simulate exampleDesc exampleInput 3 = ([13, 19], true) ∧
      (run exampleDesc exampleInput 3).inputPos = 3 ∧
      (run exampleDesc exampleInput 3).workTapes.map Tape.head = [0, 1] := by
  decide

example :
    let c := exampleDesc.nativeMachine.runFrom
      (exampleDesc.nativeMachine.initCfg (exampleDesc.nativeInput exampleInput)) 3
    (c.output.map Fin.val, c.state.isNone) = ([13, 19], true) ∧
      (c.workTapes firstTape 0).map Fin.val = some 11 := by
  refine ⟨?_, ?_⟩
  · rw [exampleDesc.native_simulate]
    decide
  · have h := congrArg (fun cfg => cfg.workTapes firstTape 0)
      (exampleDesc.native_run exampleInput 3)
    exact h.trans (by decide)

example :
    let m := hennieStearns exampleDesc.nativeMachine
    ∃ T ≤ (80 * exampleDesc.tapes + 2) * 4 * (Nat.log 2 4 + 1),
      let c := m.runFrom (m.initCfg ((exampleDesc.nativeInput exampleInput).map Sum.inl)) T
      c.Halted ∧ c.output = [Sum.inl (exampleDesc.nativeSymbol 13),
        Sum.inl (exampleDesc.nativeSymbol 19)] := by
  have h := exampleDesc.hennieStearns_halted_prefix exampleInput 3 (by decide)
  rw [show simulate exampleDesc exampleInput 3 = ([13, 19], true) by decide] at h
  exact h

/-! ### Universal poly-time coding and resource bounds -/

example :
    ComputableInPolyTime (fun x : List Bool => (decodeDesc x, x.map eBit)) encBits
      (encProd eDesc (encList encUnary)) ∧
    ComputableInPolyTime (fun b : Bool => eBit b) encBool encUnary ∧
    symbolsT.run false (encTrueDoubled []) = [] ∧
    symbolsT.run false (encTrueDoubled [true, false, true]) =
      [true, true, false, false, true, true, false] :=
  ⟨by fun_prop, by fun_prop, rfl, rfl⟩

private def emptyDescription : Desc := ⟨0, 0, []⟩

private lemma descLen_emptyDescription : descLen emptyDescription = 2 := by
  simp only [descLen, emptyDescription, eDesc_apply, length_encProd,
    Cslib.Encoding.encList_nil, encUnary_apply, List.length_replicate, List.length_nil]

private lemma length_eIn_emptyDescription (t : ℕ) :
    (eIn (emptyDescription, [], t)).length = 6 + (encNat t).length := by
  simp only [eIn, length_encProd, show (eDesc emptyDescription).length = 2 from
    descLen_emptyDescription, Cslib.Encoding.encList_nil, List.length_nil]
  omega

private lemma length_eIn_emptyDescription_zero :
    (eIn (emptyDescription, [], 0)).length = 6 := by
  rw [length_eIn_emptyDescription]
  decide

private lemma length_eIn_emptyDescription_one :
    (eIn (emptyDescription, [], 1)).length = 7 := by
  rw [length_eIn_emptyDescription]
  decide

-- Direct, unrescaled instantiation of `computableInO_universal_polynomialBound`:
-- the same machine `tm` and constant `c` satisfy both the universal polynomial bound
-- and the two concrete evaluations `(c * 2402, c * 50)` and `(c * 16385, c * 129)`.
example :
    (eIn (emptyDescription, [], 0)).length = 6 ∧
    (eIn (emptyDescription, [], 1)).length = 7 ∧
    ((eIn (emptyDescription, [], 0)).length + 1) ^ 4 * (0 + 1) ^ 2 + 1 = 2402 ∧
    ((eIn (emptyDescription, [], 0)).length + 1) ^ 2 * (0 + 1) + 1 = 50 ∧
    ((eIn (emptyDescription, [], 1)).length + 1) ^ 4 * (1 + 1) ^ 2 + 1 = 16385 ∧
    ((eIn (emptyDescription, [], 1)).length + 1) ^ 2 * (1 + 1) + 1 = 129 ∧
    ∃ (c k : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM k Bool State),
      (∀ i, tm.ComputesInTimeAndSpace (eIn i) (eOut (universal i))
        (c * (((eIn i).length + 1) ^ 4 * (i.2.2 + 1) ^ 2 + 1))
        (c * (((eIn i).length + 1) ^ 2 * (i.2.2 + 1) + 1))) ∧
      (∀ i, (eOut (universal i)).length ≤
        c * (((eIn i).length + 1) ^ 2 * (i.2.2 + 1) + 1)) ∧
      tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 0)) (eOut ([], false))
        (c * 2402) (c * 50) ∧
      tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 1)) (eOut ([], true))
        (c * 16385) (c * 129) := by
  have ht0 : ((eIn (emptyDescription, [], 0)).length + 1) ^ 4 * (0 + 1) ^ 2 + 1 = 2402 := by
    rw [length_eIn_emptyDescription_zero]
    rfl
  have hs0 : ((eIn (emptyDescription, [], 0)).length + 1) ^ 2 * (0 + 1) + 1 = 50 := by
    rw [length_eIn_emptyDescription_zero]
    rfl
  have ht1 : ((eIn (emptyDescription, [], 1)).length + 1) ^ 4 * (1 + 1) ^ 2 + 1 = 16385 := by
    rw [length_eIn_emptyDescription_one]
    rfl
  have hs1 : ((eIn (emptyDescription, [], 1)).length + 1) ^ 2 * (1 + 1) + 1 = 129 := by
    rw [length_eIn_emptyDescription_one]
    rfl
  have ho0 : universal (emptyDescription, [], 0) = ([], false) := by decide
  have ho1 : universal (emptyDescription, [], 1) = ([], true) := by decide
  obtain ⟨c, ⟨k, State, hfinite, tm, htm⟩, hlen⟩ := computableInO_universal_polynomialBound
  have h0 := htm (emptyDescription, [], 0)
  dsimp only at h0
  rw [ho0, ht0, hs0] at h0
  have h1 := htm (emptyDescription, [], 1)
  dsimp only at h1
  rw [ho1, ht1, hs1] at h1
  exact ⟨length_eIn_emptyDescription_zero, length_eIn_emptyDescription_one,
    ht0, hs0, ht1, hs1, c, k, State, hfinite, tm, htm, hlen, h0, h1⟩

-- Direct, unrescaled instantiation of `computableInO_universal` at its native
-- `universalImplementationTime` and `universalImplementationSpace` formulas.
example :
    universalImplementationTime (emptyDescription, [], 0) = 733 ∧
    universalImplementationSpace (emptyDescription, [], 0) = 85 ∧
    universalImplementationTime (emptyDescription, [], 1) = 7432 ∧
    universalImplementationSpace (emptyDescription, [], 1) = 443 ∧
    ∃ (c k : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM k Bool State),
      (∀ i, tm.ComputesInTimeAndSpace (eIn i) (eOut (universal i))
        (c * (universalImplementationTime i + 1))
        (c * (universalImplementationSpace i + 1))) ∧
      (∀ i, (eOut (universal i)).length ≤
        c * (universalImplementationSpace i + 1)) ∧
      tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 0)) (eOut ([], false))
        (c * 734) (c * 86) ∧
      tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 1)) (eOut ([], true))
        (c * 7433) (c * 444) := by
  have ht0 : universalImplementationTime (emptyDescription, [], 0) = 733 := by
    dsimp only [universalImplementationTime]
    rw [descLen_emptyDescription, length_eIn_emptyDescription_zero,
      Cslib.Encoding.encList_nil, List.length_nil]
    decide
  have hs0 : universalImplementationSpace (emptyDescription, [], 0) = 85 := by
    dsimp only [universalImplementationSpace]
    rw [descLen_emptyDescription, length_eIn_emptyDescription_zero,
      Cslib.Encoding.encList_nil, List.length_nil]
    rfl
  have ht1 : universalImplementationTime (emptyDescription, [], 1) = 7432 := by
    dsimp only [universalImplementationTime]
    rw [descLen_emptyDescription, length_eIn_emptyDescription_one,
      Cslib.Encoding.encList_nil, List.length_nil]
    decide
  have hs1 : universalImplementationSpace (emptyDescription, [], 1) = 443 := by
    dsimp only [universalImplementationSpace]
    rw [descLen_emptyDescription, length_eIn_emptyDescription_one,
      Cslib.Encoding.encList_nil, List.length_nil]
    rfl
  have ho0 : universal (emptyDescription, [], 0) = ([], false) := by decide
  have ho1 : universal (emptyDescription, [], 1) = ([], true) := by decide
  obtain ⟨c, ⟨k, State, hfinite, tm, htm⟩, hlen⟩ := computableInO_universal
  have h0 : tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 0))
      (eOut (universal (emptyDescription, [], 0)))
      (c * (universalImplementationTime (emptyDescription, [], 0) + 1))
      (c * (universalImplementationSpace (emptyDescription, [], 0) + 1)) :=
    htm (emptyDescription, [], 0)
  rw [ho0, ht0, hs0] at h0
  have h1 : tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 1))
      (eOut (universal (emptyDescription, [], 1)))
      (c * (universalImplementationTime (emptyDescription, [], 1) + 1))
      (c * (universalImplementationSpace (emptyDescription, [], 1) + 1)) :=
    htm (emptyDescription, [], 1)
  rw [ho1, ht1, hs1] at h1
  exact ⟨ht0, hs0, ht1, hs1, c, k, State, hfinite, tm,
    fun ⟨d, x, t⟩ => htm (d, x, t), fun ⟨d, x, t⟩ => hlen (d, x, t), h0, h1⟩

-- Non-rescaled regression checks for `runBound_mono` and `universal_bounds_le`.
example :
    runBound (descLen emptyDescription) (encList encUnary []).length 0 = 79 ∧
    runBound (descLen emptyDescription) (encList encUnary []).length 1 = 436 ∧
    runBound (descLen emptyDescription) (encList encUnary []).length 2 = 793 ∧
    runBound (descLen emptyDescription) (encList encUnary []).length 0 ≤
      runBound (descLen emptyDescription) (encList encUnary []).length 1 ∧
    runBound (descLen emptyDescription) (encList encUnary []).length 1 ≤
      runBound (descLen emptyDescription) (encList encUnary []).length 2 ∧
    (1 + 1) * (stepBound 0 0 1 + runBound 0 0 1 + (0 + 1) ^ 2) = 70 ∧
    runBound 0 0 1 = 20 ∧
    (1 + 1) * (stepBound 0 0 1 + runBound 0 0 1 + (0 + 1) ^ 2) ≤
      100000 * (0 + 1) ^ 4 * 1 ^ 2 ∧
    runBound 0 0 1 ≤ 200 * (0 + 1) ^ 2 * 1 ∧
    (1 + 1) *
        (stepBound (descLen emptyDescription) (encList encUnary []).length 1 +
          runBound (descLen emptyDescription) (encList encUnary []).length 1 +
          ((encNat 0).length + 1) ^ 2) = 7362 ∧
    (1 + 1) *
        (stepBound (descLen emptyDescription) (encList encUnary []).length 1 +
          runBound (descLen emptyDescription) (encList encUnary []).length 1 +
          ((encNat 0).length + 1) ^ 2) ≤
      100000 * ((eIn (emptyDescription, [], 0)).length + 1) ^ 4 * 1 ^ 2 ∧
    runBound (descLen emptyDescription) (encList encUnary []).length 1 ≤
      200 * ((eIn (emptyDescription, [], 0)).length + 1) ^ 2 * 1 ∧
    (2 + 1) *
        (stepBound (descLen emptyDescription) (encList encUnary []).length 2 +
          runBound (descLen emptyDescription) (encList encUnary []).length 2 +
          ((encNat 1).length + 1) ^ 2) = 20043 ∧
    (2 + 1) *
        (stepBound (descLen emptyDescription) (encList encUnary []).length 2 +
          runBound (descLen emptyDescription) (encList encUnary []).length 2 +
          ((encNat 1).length + 1) ^ 2) ≤
      100000 * ((eIn (emptyDescription, [], 1)).length + 1) ^ 4 * 2 ^ 2 ∧
    runBound (descLen emptyDescription) (encList encUnary []).length 2 ≤
      200 * ((eIn (emptyDescription, [], 1)).length + 1) ^ 2 * 2 := by
  have hrb (t : ℕ) :
      runBound (descLen emptyDescription) (encList encUnary []).length t = runBound 2 0 t := by
    rw [descLen_emptyDescription, Cslib.Encoding.encList_nil, List.length_nil]
  have hzero := universal_bounds_le (D := 0) (N := 0) (L := 0) (J := 1) (B := 0)
    le_rfl le_rfl le_rfl le_rfl
  have hN (t : ℕ) :
      (encList encUnary []).length ≤ (eIn (emptyDescription, [], t)).length := by
    rw [Cslib.Encoding.encList_nil, List.length_nil]
    exact Nat.zero_le _
  have hD0 : descLen emptyDescription ≤ (eIn (emptyDescription, [], 0)).length := by
    rw [descLen_emptyDescription, length_eIn_emptyDescription_zero]
    decide
  have hL0 : (encNat 0).length ≤ (eIn (emptyDescription, [], 0)).length := by
    rw [length_eIn_emptyDescription_zero]
    decide
  have hb0 := universal_bounds_le (J := 1) hD0 (hN 0) hL0 le_rfl
  have hlhs0 :
      (1 + 1) *
          (stepBound (descLen emptyDescription) (encList encUnary []).length 1 +
            runBound (descLen emptyDescription) (encList encUnary []).length 1 +
            ((encNat 0).length + 1) ^ 2) = 7362 := by
    rw [descLen_emptyDescription, Cslib.Encoding.encList_nil, List.length_nil]
    decide
  have hD1 : descLen emptyDescription ≤ (eIn (emptyDescription, [], 1)).length := by
    rw [descLen_emptyDescription, length_eIn_emptyDescription_one]
    decide
  have hL1 : (encNat 1).length ≤ (eIn (emptyDescription, [], 1)).length := by
    rw [length_eIn_emptyDescription_one]
    decide
  have hb1 := universal_bounds_le (J := 2) hD1 (hN 1) hL1 (by decide)
  have hlhs1 :
      (2 + 1) *
          (stepBound (descLen emptyDescription) (encList encUnary []).length 2 +
            runBound (descLen emptyDescription) (encList encUnary []).length 2 +
            ((encNat 1).length + 1) ^ 2) = 20043 := by
    rw [descLen_emptyDescription, Cslib.Encoding.encList_nil, List.length_nil]
    decide
  exact ⟨hrb 0, hrb 1, hrb 2,
    runBound_mono (by decide), runBound_mono (by decide),
    by decide, rfl, hzero.1, hzero.2, hlhs0, hb0.1, hb0.2, hlhs1, hb1.1, hb1.2⟩

/-! ### Description specialization and encoded universal interpreter -/

private def readFirstProgramBit : Desc :=
  ⟨0, 0,
    [(⟨0, some 1, []⟩, ⟨.pos, [], none, some 1⟩),
     (⟨1, some 0, []⟩, ⟨.zero, [], some 0, none⟩),
     (⟨1, some 1, []⟩, ⟨.zero, [], some 1, none⟩)]⟩

private def zeroTapeProgram : Desc := ⟨0, 0, []⟩

private def oneTapeProgram : Desc := ⟨1, 0, []⟩

example :
    universal (specialize readFirstProgramBit zeroTapeProgram, [],
      specializePrepareSteps zeroTapeProgram [] + 2) = ([0], true) ∧
    universal (specialize readFirstProgramBit oneTapeProgram, [],
      specializePrepareSteps oneTapeProgram [] + 2) = ([1], true) := by
  constructor
  · calc
      _ = universal (readFirstProgramBit,
          (delimit (eDesc zeroTapeProgram) ++ []).map eBit, 2) := by
        simpa using universal_specialize readFirstProgramBit zeroTapeProgram ([] : List Bool) 2
      _ = ([0], true) := by decide
  · calc
      _ = universal (readFirstProgramBit,
          (delimit (eDesc oneTapeProgram) ++ []).map eBit, 2) := by
        simpa using universal_specialize readFirstProgramBit oneTapeProgram ([] : List Bool) 2
      _ = ([1], true) := by decide

example :
    let zero := specializeInterpreterResources readFirstProgramBit zeroTapeProgram [] 0
    let one := specializeInterpreterResources readFirstProgramBit oneTapeProgram [] 0
    descLen (specialize readFirstProgramBit zeroTapeProgram) <
        descLen (specialize readFirstProgramBit oneTapeProgram) ∧
      zero.programBits < one.programBits ∧ zero.requestBits < one.requestBits ∧
      zero.onlineSteps < one.onlineSteps := by
  have hlen : descLen zeroTapeProgram < descLen oneTapeProgram := by decide
  have hzero : descLen (specialize readFirstProgramBit zeroTapeProgram) = 4072 := by
    simp only [descLen, eDesc_apply, eKey_apply, eAct_apply, length_encProd,
      Cslib.Encoding.length_encList, encUnary_apply, List.length_replicate]
    decide
  have hone : descLen (specialize readFirstProgramBit oneTapeProgram) = 7540 := by
    simp only [descLen, eDesc_apply, eKey_apply, eAct_apply, length_encProd,
      Cslib.Encoding.length_encList, encUnary_apply, List.length_replicate]
    decide
  have hprogram :
      specializeSize readFirstProgramBit zeroTapeProgram <
        specializeSize readFirstProgramBit oneTapeProgram := by
    unfold specializeSize
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by norm_num)
  have hprepare :
      specializePrepareSteps zeroTapeProgram [] < specializePrepareSteps oneTapeProgram [] := by
    unfold specializePrepareSteps
    omega
  have hrequest :
      specializeInterpreterInputBound readFirstProgramBit zeroTapeProgram [] 0 <
        specializeInterpreterInputBound readFirstProgramBit oneTapeProgram [] 0 := by
    unfold specializeInterpreterInputBound
    omega
  have hpower :
      100025 *
          (specializeInterpreterInputBound readFirstProgramBit zeroTapeProgram [] 0 + 1) ^ 6 + 1 <
        100025 *
          (specializeInterpreterInputBound readFirstProgramBit oneTapeProgram [] 0 + 1) ^ 6 + 1 :=
    by
      generalize specializeInterpreterInputBound readFirstProgramBit zeroTapeProgram [] 0 =
        zeroRequest at hrequest ⊢
      generalize specializeInterpreterInputBound readFirstProgramBit oneTapeProgram [] 0 =
        oneRequest at hrequest ⊢
      have hpow := Nat.pow_lt_pow_left (Nat.add_lt_add_right hrequest 1)
        (by norm_num : 6 ≠ 0)
      exact Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left hpow (by norm_num : 0 < 100025)) 1
  simp only [specializeInterpreterResources]
  exact ⟨by omega, hprogram, hrequest,
    Nat.mul_lt_mul_of_pos_left hpower encodedUniversalInterpreterFactor_pos⟩

example :
    universal (encodedUniversalInterpreter,
        (eIn (specializeInterpreterRequest readFirstProgramBit oneTapeProgram [] 0)).map eBit,
        (specializeInterpreterResources readFirstProgramBit oneTapeProgram [] 0).onlineSteps) =
      ([0, 0], true) := by
  calc
    _ = ((eOut (universal
        (readFirstProgramBit, (delimit (eDesc oneTapeProgram)).map eBit, 0))).map eBit, true) := by
      simpa using universal_encodedUniversalInterpreter_specialize
        readFirstProgramBit oneTapeProgram [] 0
    _ = ([0, 0], true) := by decide

end CslibFrontierTests.UniversalExecution
