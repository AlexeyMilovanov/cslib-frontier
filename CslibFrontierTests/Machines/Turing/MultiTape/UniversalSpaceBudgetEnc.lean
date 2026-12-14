/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Transition
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit

/-!
# Encoding-preservation tests for universal machine `enc_structure` records

Checked equalities confirming that `eSimState`, `eSt`, `eSSt`, `eBudgetHeader`, `eRequest`, and
`eMid` produce the exact same bitstrings as their former nested-pair tuple encodings, together
with concrete `by decide` witnesses on `St` fold transitions and encoding separation.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

example (s : SimState) :
    eSimState s = encProd eDesc eCfg (s.desc, s.cfg) := rfl

example (s : St) :
    eSt s = encProd (encProd eDesc eCfg) (encProd encNat (encProd encNat encUnary))
      ((s.desc, s.cfg), (s.stepsLeft, s.countdown, s.cur)) := rfl

example (st : St) (b : ℕ) (out : List ℕ) :
    eSSt ⟨st, b, out⟩ = encProd eSt (encProd encUnary (encList encUnary)) (st, b, out) := rfl

example (d : Desc) (t b : ℕ) :
    eBudgetHeader ⟨d, t, b⟩ = encProd eDesc (encProd encNat encUnary) (d, t, b) := rfl

example (r : InputCursor.Request) :
    InputCursor.eRequest r = encProd InputCursor.eCache InputCursor.eObservation
      (r.cache, r.observation) := rfl

example (d : Desc) (t : ℕ) (xs : List (Option ℕ)) :
    Windowed.eMid ⟨d, t, xs⟩ = encProd eDesc (encProd encUnary (encList eSym)) (d, t, xs) := rfl

example :
    let d : Desc := ⟨0, 0, [(⟨0, some 2, []⟩, ⟨.pos, [], some 3, none⟩)]⟩
    let evs := events [2, 5]
    let s₀ := foldInit (d, [2, 5], 2)
    let s₁ := streamState s₀ foldNext evs evs.length
    let s₂ := foldEnd s₁
    let s₃ := foldEnd (streamState s₂ foldNext evs evs.length)
    symAt s₁ = some 2 ∧ (stepAt s₁).2 = some 3 ∧
      s₂.stepsLeft = 1 ∧ s₂.countdown = 2 ∧ s₂.cur = 0 ∧ s₂.cfg.state = none ∧
      foldCont s₀ = true ∧ foldCont s₃ = false ∧
      foldFinish s₀ = false ∧ foldFinish s₂ = true := by
  decide

example :
    let d : Desc := ⟨0, 0, []⟩
    let c : SCfg := ⟨none, 0, []⟩
    eSt { desc := d, cfg := c, stepsLeft := 0, countdown := 0, cur := 0 } ≠
      eSt { desc := d, cfg := c, stepsLeft := 1, countdown := 0, cur := 0 } := by
  decide
