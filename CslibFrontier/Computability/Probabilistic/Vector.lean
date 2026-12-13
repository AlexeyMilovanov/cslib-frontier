/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Tactic.PolyTime

/-!
# Strict PPT finite-tuple sampling and repetition

`OracleComp.replicateFin n` collects `n` independent runs in a `Fin n`-indexed vector, and
`OracleComp.pi` collects `m` heterogeneous independent runs. Because `encFinFn n output` encodes a
tuple as the framed list `List.ofFn`, list-valued repetition (`IsPPTOn.replicate`) and finite
framing (`IsPPTOn.pi`) directly certify fixed-length tuple sampling.

## Main results

* `Cslib.Probability.IsPPTOn.replicateFin`: collect `n` independent runs in `Fin n → β`.
* `Cslib.Probability.IsPPTOn.pi`: collect `m` heterogeneous independent runs in `Fin m → β` under
  `encFinFn`.
* `Cslib.Probability.IsPPTOn.dpi`: collect `m` dependent independent runs in `(j : Fin m) → β j`
  under `encDPi`.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Collect a fixed number of independent runs in a `Fin n`-indexed tuple under `encFinFn`. -/
@[program_certificate]
theorem IsPPTOn.replicateFin {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → ProbComp β} (h : IsPPTOn input output program) (n : ℕ) :
    IsPPTOn input (encFinFn n output) (fun a => OracleComp.replicateFin n (program a)) := by
  have hr := h.replicate (ComputableInPolyTime.const (encIn := input) n)
  rw [isPPTOn_iff_encoded] at hr ⊢
  apply hr.congr
  intro a
  rw [← OracleComp.map_ofFn_replicateFin, Functor.map_map]
  rfl

/-- Independently sampling a fixed-length tuple of uniform strict-PPT programs is uniform
strict-PPT under `encFinFn`. -/
@[program_certificate]
theorem IsPPTOn.pi {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool} :
    ∀ {m : ℕ} {f : Fin m → α → ProbComp β},
      (∀ j, IsPPTOn input output (f j)) →
      IsPPTOn input (encFinFn m output) (fun a => OracleComp.pi fun j => f j a)
  | 0, _, _ => by
    rw [isPPTOn_iff_encoded]
    have hnil : ComputableInPolyTime (fun _ : α => ([] : List Bool)) input encBits := by polytime
    refine hnil.isPPTOn.congr fun a => ?_
    simp [OracleComp.pi_zero, encFinFn_apply, encList_nil]
  | _ + 1, f, hf => by
    have hhd := hf 0
    have hfst : ComputableInPolyTime (Prod.fst : α × β → α) (encProd input output) input := by
      polytime
    have htl := (isPPTOn_iff_encoded.mp (IsPPTOn.pi fun j => hf j.succ)).preprocess hfst
    have hpre : ComputableInPolyTime (fun p : α × β => Cslib.Encoding.delimit (output p.2))
        (encProd input output) encBits := by
      polytime
    rw [isPPTOn_iff_encoded]
    refine (hhd.bind_with
        (second := fun a hd => (Cslib.Encoding.delimit (output hd) ++ ·) <$>
          (encFinFn _ output <$> OracleComp.pi fun j => f j.succ a))
        (htl.prefix hpre)).congr fun a => ?_
    simp only [OracleComp.pi_succ, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind,
      PMF.map_comp, Function.comp_def, encFinFn_apply, List.ofFn_succ, encList_cons,
      Fin.cons_zero, Fin.cons_succ]

/-- Independently sampling a fixed-length dependent tuple of uniform strict-PPT programs is
uniform strict-PPT under `encDPi`. -/
@[program_certificate]
theorem IsPPTOn.dpi {α : Type} {m : ℕ} {β : Fin m → Type} {input : α ↪ List Bool}
    {output : (j : Fin m) → β j ↪ List Bool} {f : (j : Fin m) → α → ProbComp (β j)}
    (hf : ∀ j, IsPPTOn input (output j) (f j)) :
    IsPPTOn input (encDPi output) (fun a => OracleComp.pi fun j => f j a) := by
  have hpi := IsPPTOn.pi (output := encBits) fun j => isPPTOn_iff_encoded.mp (hf j)
  have hconv : ComputableInPolyTime (fun v : Fin m → List Bool => v)
      (encFinFn m encBits) (encPi encBits) :=
    ComputableInPolyTime.pi fun j => ComputableInPolyTime.finFn_apply encBits j
  rw [isPPTOn_iff_encoded]
  refine (hpi.map hconv.encoding_comp).congr fun a => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_pi_map, PMF.map_comp]
  rfl

end Cslib.Probability
