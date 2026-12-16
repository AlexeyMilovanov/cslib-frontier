/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Milovanov
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor

/-!
# Transfer between machine specifications and computability

## Main results

* `Turing.MultiTapeTM.computableInTimeAndSpace_of_transformsWordsAt`: a uniform machine
  specification yields a computation certificate.
-/

public section

namespace Turing.MultiTapeTM

/-- A uniform `TransformsWordsAt` certificate gives the encoded input-output computation. -/
theorem computableInTimeAndSpace_of_transformsWordsAt
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {F : α → β}
    {T S : α → ℕ} {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State)
    (h : ∀ a, ∃ p ws, TransformsWordsAt tm (encIn a) 1 p (fun _ => []) ws (encOut (F a))
      (T a) (S a)) :
    ComputableInTimeAndSpace F encIn encOut T S := by
  refine ⟨k, State, inferInstance, tm, fun a => ?_⟩
  obtain ⟨_, _, ha⟩ := h a
  obtain ⟨p', ws', emitted, hrun, hQ, hspace⟩ :=
    ha (encIn a) ⟨1, by simp⟩ (fun _ => []) [] ⟨rfl, rfl, rfl⟩
  let c₀ : Turing.Cfg k Bool State (encIn a) :=
    wordsCfgAt (k := k) (Symbol := Bool) (State := State)
      (encIn a) ⟨1, by simp⟩ (some tm.q₀) (fun _ => []) []
  let c₁ : Turing.Cfg k Bool State (encIn a) :=
    wordsCfgAt (k := k) (Symbol := Bool) (State := State)
      (encIn a) p' none ws' emitted
  have hc₁ : c₁.Halted := by simp [c₁, wordsCfgAt, Turing.Cfg.Halted]
  obtain ⟨rp, hhead, hlast, htime, hspace'⟩ :=
    (exists_runPath_iff_runFrom (cfg := c₀) (cfg' := c₁) hc₁).mpr
      ⟨by simpa [c₀, c₁, List.nil_append] using hrun,
        by simpa [c₀] using hspace⟩
  exact computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨rp, by simpa [c₀, wordsCfgAt, Turing.Cfg.init_eq_wordsCfg] using hhead,
      (congrArg Turing.Cfg.Halted hlast).mpr hc₁,
      (congrArg Turing.Cfg.output hlast).trans (by simpa [c₁, wordsCfgAt] using hQ.2.2.2),
      htime, hspace'⟩

end Turing.MultiTapeTM
