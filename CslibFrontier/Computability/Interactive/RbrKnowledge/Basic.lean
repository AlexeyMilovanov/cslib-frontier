/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Computability.Interactive.Sequential
import CslibFrontier.Probability.PMF.EventBind

/-!
# Round-by-round knowledge soundness core definitions and plain-model implications

This lightweight module defines round-by-round knowledge soundness
(`Interactive.Verifier.RbrKnowledgeSound`) and its direct plain-model implications without
importing the complexity or composition layers (`Interactive.Efficient`, `Interactive.AuxZK`,
`Interactive.Bundle`) [Canetti et al.][CanettiCHLRRW2019], [Chiesa and Yogev][ChiesaYogev2024].
Composition theorems (`append`, `seqProd`, `iterate`, `bundle`) and polynomial-time extraction
(`efficientKnowledgeSound`) live in `CslibFrontier.Computability.Interactive.RbrKnowledge`.

## Main definitions

* `Interactive.Verifier.RbrKnowledgeSound`: round-by-round knowledge soundness in the plain model.

## Main results

* `Interactive.rbrFrom_true`, `Interactive.RbrFrom.mono_wins`: monotonicity and trivial-state
  helpers for `RbrFrom`.
* `Interactive.Verifier.RbrKnowledgeSound.toRbrSound`,
  `Interactive.Verifier.RbrKnowledgeSound.rbrSound`: round-by-round knowledge soundness implies
  round-by-round soundness for `language relIn` and `language relOut`.
* `Interactive.Verifier.RbrKnowledgeSound.toKnowledgeSound`,
  `Interactive.Verifier.RbrKnowledgeSound.knowledgeSound`: round-by-round knowledge soundness
  implies straight-line knowledge soundness with error `PerChallenge.sum s ε`.
* `Interactive.Verifier.RbrKnowledgeSound.toSound`,
  `Interactive.Verifier.RbrKnowledgeSound.sound`: round-by-round knowledge soundness implies
  standard soundness with error `PerChallenge.sum s ε`.
* `Interactive.Verifier.RbrSound.rbrKnowledgeSound`: round-by-round soundness gives round-by-round
  knowledge soundness for any extractor that is valid on `language relIn`.

## References

* [R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs,
  *Fiat–Shamir: from practice to theory*][CanettiCHLRRW2019]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

public section

namespace Cslib.Interactive

open scoped ENNReal
open Spec Probability

variable {s : Spec} {StmtIn WitIn StmtOut WitOut : Type}

/-! ### Round-by-round helpers -/

/-- The round-by-round condition holds trivially when every prefix is already in the lucky state. -/
theorem rbrFrom_true : ∀ (s : Spec) (smp : PerChallenge ProbComp s)
    (ε : PerChallenge (fun _ => ℝ≥0∞) s) (wins : Transcript s → Prop),
    RbrFrom s smp ε (fun _ => True) wins
  | [], _, _, _ => fun h => False.elim (h trivial)
  | .prover _ _ :: s, smp, ε, wins =>
    ⟨fun h => False.elim (h trivial), fun m => rbrFrom_true s smp ε fun τ => wins (m, τ)⟩
  | .verifier _ :: s, smp, ε, wins =>
    ⟨fun h => False.elim (h trivial), fun c => rbrFrom_true s smp.2 ε.2 fun τ => wins (c, τ)⟩

/-- Strengthening the winning event preserves the round-by-round condition. -/
theorem RbrFrom.mono_wins : ∀ {s : Spec} {smp : PerChallenge ProbComp s}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s} {S : Prefix s → Prop}
    {wins wins' : Transcript s → Prop},
    (∀ τ, wins' τ → wins τ) → RbrFrom s smp ε S wins → RbrFrom s smp ε S wins'
  | [], _, _, _, _, _, hw, h => fun hS hw' => h hS (hw () hw')
  | .prover _ _ :: _, _, _, _, _, _, hw, h =>
    ⟨h.1, fun m => RbrFrom.mono_wins (fun τ => hw (m, τ)) (h.2 m)⟩
  | .verifier _ :: _, _, _, _, _, _, hw, h =>
    ⟨h.1, fun c => RbrFrom.mono_wins (fun τ => hw (c, τ)) (h.2 c)⟩

/-! ### Round-by-round knowledge soundness and its fundamental implications -/

/-- Round-by-round knowledge soundness in the plain model with straight-line extractor `E` and
per-round errors `ε`: some state function on transcript prefixes is false on the empty prefix of
every statement and satisfies the round-by-round condition for the event that the verifier outputs
a statement with a valid output witness for which `E` fails to recover a valid input witness. -/
@[expose] def Verifier.RbrKnowledgeSound (V : Verifier OracleSpec.empty s StmtIn StmtOut)
    (relIn : StmtIn → WitIn → Prop) (relOut : StmtOut → WitOut → Prop)
    (E : StmtIn → Transcript s → WitOut → WitIn)
    (ε : PerChallenge (fun _ => ℝ≥0∞) s) : Prop :=
  ∃ S : StmtIn → Prefix s → Prop, (∀ x, ¬ S x (Prefix.empty s)) ∧
    ∀ x, RbrFrom s V.samplers ε (S x)
      fun τ => ∃ x' w, V.outputOn x τ = some x' ∧ relOut x' w ∧ ¬ relIn x (E x τ w)

/-- Round-by-round knowledge soundness implies round-by-round soundness for the languages of
the input and output relations, with the same per-round errors. On a statement
`x ∉ language relIn`, no extracted witness can satisfy `relIn x`, so any transcript producing an
output in `language relOut` must have entered the lucky state. -/
theorem Verifier.RbrKnowledgeSound.toRbrSound
    {V : Verifier OracleSpec.empty s StmtIn StmtOut}
    {relIn : StmtIn → WitIn → Prop} {relOut : StmtOut → WitOut → Prop}
    {E : StmtIn → Transcript s → WitOut → WitIn}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    (h : V.RbrKnowledgeSound relIn relOut E ε) :
    V.RbrSound (language relIn) (language relOut) ε := by
  obtain ⟨S, hinit, hround⟩ := h
  refine ⟨fun x p => x ∈ language relIn ∨ S x p,
    fun x hx hS => hS.elim hx (hinit x), fun x => ?_⟩
  by_cases hx : x ∈ language relIn
  · refine RbrFrom.congr (fun _ => ⟨fun _ => Or.inl hx, fun _ => trivial⟩)
      (fun _ => Iff.rfl) (rbrFrom_true s V.samplers ε _)
  · refine RbrFrom.congr (fun p => ⟨Or.inr, fun hS => hS.resolve_left hx⟩)
      (fun _ => Iff.rfl) (RbrFrom.mono_wins ?_ (hround x))
    rintro τ ⟨x', ⟨w, hw⟩, hout⟩
    exact ⟨x', w, hout, hw, fun hrel => hx ⟨_, hrel⟩⟩

/-- Alias for `Verifier.RbrKnowledgeSound.toRbrSound`. -/
alias Verifier.RbrKnowledgeSound.rbrSound := Verifier.RbrKnowledgeSound.toRbrSound

/-- Round-by-round knowledge soundness implies straight-line knowledge soundness, with the sum
of the per-round errors and the same extractor `E`. -/
theorem Verifier.RbrKnowledgeSound.toKnowledgeSound
    {V : Verifier OracleSpec.empty s StmtIn StmtOut}
    {relIn : StmtIn → WitIn → Prop} {relOut : StmtOut → WitOut → Prop}
    {E : StmtIn → Transcript s → WitOut → WitIn}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    (h : V.RbrKnowledgeSound relIn relOut E ε) :
    V.KnowledgeSound relIn relOut E (PerChallenge.sum s ε) := by
  obtain ⟨S, hinit, hround⟩ := h
  intro x P
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st => ?_
  refine le_trans (MeasureTheory.measure_mono ?_)
    (rbrFrom_le s V.samplers ε (S x) _ (hround x) (hinit x) st)
  rintro ⟨τ, w⟩ ⟨⟨x', hout, hrel⟩, hnot⟩
  exact ⟨x', w, hout, hrel, hnot⟩

/-- Alias for `Verifier.RbrKnowledgeSound.toKnowledgeSound`. -/
alias Verifier.RbrKnowledgeSound.knowledgeSound := Verifier.RbrKnowledgeSound.toKnowledgeSound

/-- Round-by-round knowledge soundness implies soundness for the languages of the relations, with
the sum of the per-round errors. -/
theorem Verifier.RbrKnowledgeSound.toSound
    {V : Verifier OracleSpec.empty s StmtIn StmtOut}
    {relIn : StmtIn → WitIn → Prop} {relOut : StmtOut → WitOut → Prop}
    {E : StmtIn → Transcript s → WitOut → WitIn}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    (h : V.RbrKnowledgeSound relIn relOut E ε) :
    V.Sound (oP := OracleSpec.empty) World.plain (language relIn) (language relOut)
      (PerChallenge.sum s ε) :=
  h.toRbrSound.sound

/-- Alias for `Verifier.RbrKnowledgeSound.toSound`. -/
alias Verifier.RbrKnowledgeSound.sound := Verifier.RbrKnowledgeSound.toSound

/-- Round-by-round soundness gives round-by-round knowledge soundness for any extractor that
outputs a valid witness on every statement of `language relIn` (for example, in reductions with
`Unit` witnesses). -/
theorem Verifier.RbrSound.rbrKnowledgeSound
    {V : Verifier OracleSpec.empty s StmtIn StmtOut}
    {relIn : StmtIn → WitIn → Prop} {relOut : StmtOut → WitOut → Prop}
    {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    (E : StmtIn → Transcript s → WitOut → WitIn)
    (hE : ∀ x ∈ language relIn, ∀ τ w, relIn x (E x τ w))
    (h : V.RbrSound (language relIn) (language relOut) ε) :
    V.RbrKnowledgeSound relIn relOut E ε := by
  obtain ⟨S, hinit, hround⟩ := h
  refine ⟨fun x p => x ∉ language relIn ∧ S x p,
    fun x hS => hinit x hS.1 hS.2, fun x => ?_⟩
  by_cases hx : x ∈ language relIn
  · exact RbrFrom.congr (fun _ => by simp [hx])
      (fun τ => ⟨False.elim, fun ⟨_, w, _, _, hnot⟩ => hnot (hE x hx τ w)⟩)
      (rbrFrom_false s V.samplers ε)
  · refine RbrFrom.congr (fun p => ⟨fun hS => ⟨hx, hS⟩, And.right⟩)
      (fun _ => Iff.rfl) (RbrFrom.mono_wins ?_ (hround x))
    rintro τ ⟨x', w, hout, hrel, -⟩
    exact ⟨x', ⟨w, hrel⟩, hout⟩

end Cslib.Interactive
