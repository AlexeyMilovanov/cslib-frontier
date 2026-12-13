/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ObliviousSequence
public import CslibFrontier.DataStructure.StateTransition.SeedCoupled
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Shared Oblivious-Sequence Records and Seed-Coupled Lifting

Machine-independent state, step-outcome, and transcript records for multi-operation distributional
execution of `Cslib.DataStructure.ObliviousSequenceSpec`, together with the generic embedding of a
seed-coupled relational `ExecSteps` telescope into `StateTransitionSpec.toObliviousSequenceSpec`.
Shared by the fixed-capacity and resizable randomized Word-RAM `ObliviousSequenceImpl` modules.

## Main definitions

* `LatentState`, `StepOutcome`, `SeqOutcome`, `SeqOutcome.ofLatentState`, `SeqOutcome.appendStep`:
  machine-polymorphic latent-state, single-step outcome, and accumulated-transcript records.
* `PrefixExecSteps`: generic prefix-indexed multi-operation distributional execution relation for
  oblivious sequences.
* `TraceLatent`, `TraceInitInv`: coupled `(seed, state, trace)` latent state and initial
  distributional invariant for lifting a relational state-transition certificate to an
  oblivious-sequence certificate.

## Main results

* `forall_support_map_ofLatentState`, `traceInitInv_map_init`, `traceInit_lift`: initial support
  transfer and `TraceInitInv` construction on an initialized `PMF (Seed × Machine)`.
* `PrefixExecSteps.mono`, `PrefixExecSteps.snoc`, `PrefixExecSteps.preserve`,
  `PrefixExecSteps.add_one`, `PrefixExecSteps.transcript_prefix`: generic monotonicity,
  single-step appending, support-invariant preservation, per-step `+ 1` compilation cost, and
  transcript-prefix lemmas.
* `toOblivious_steps_exec`: lifts a relational `ExecSteps` expected-amortized telescope into a
  model's oblivious-sequence execution relation, certifying both
  `(D.toObliviousSequenceSpec s₀).Contract` and the state-independent `opCharge` bound.

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, Section 2.1][MitzenmacherUpfal2017]
-/

public section

namespace Cslib.DataStructure.SeedCoupled

open Cslib.Probability
open scoped ENNReal

universe u v z s w

/-! ### Machine-polymorphic oblivious-sequence execution records -/

/-- Coupled latent state and concrete machine state. -/
structure LatentState (Latent : Type z) (Machine : Type w) : Type (max z w) where
  /-- Internal latent state (such as a hash seed or coupled relational state). -/
  latent : Latent
  /-- Concrete machine state. -/
  data : Machine

/-- Outcome of a single oblivious operation step: updated latent state, updated concrete machine
state, and decoded operation observation. -/
structure StepOutcome (Latent : Type z) (α : Type v) (Machine : Type w) : Type (max v z w) where
  /-- Updated internal latent state. -/
  latent : Latent
  /-- Updated concrete machine state. -/
  data : Machine
  /-- Decoded observation returned by the operation. -/
  result : α

/-- Outcome of a multi-operation oblivious sequence: current latent state, concrete machine state,
and accumulated input-output transcript `List (Sigma Result)`. -/
structure SeqOutcome (Latent : Type z) {Op : Type u} (Result : Op → Type v) (Machine : Type w) :
    Type (max u v z w) where
  /-- Current internal latent state. -/
  latent : Latent
  /-- Current concrete machine state. -/
  data : Machine
  /-- Accumulated input-output transcript of operations executed so far. -/
  transcript : List (Sigma Result)

/-- Initialize a `SeqOutcome` from a `LatentState` with an empty transcript `[]`. -/
@[expose] def SeqOutcome.ofLatentState {Latent : Type z} {Op : Type u}
    {Result : Op → Type v} {Machine : Type w}
    (t : LatentState Latent Machine) : SeqOutcome Latent Result Machine where
  latent := t.latent
  data := t.data
  transcript := []

/-- Append a single operation outcome `q : StepOutcome Latent (Result o) Machine` to `t`. -/
@[expose] def SeqOutcome.appendStep {Latent : Type z} {Op : Type u}
    {Result : Op → Type v} {Machine : Type w}
    (t : SeqOutcome Latent Result Machine) (o : Op) (q : StepOutcome Latent (Result o) Machine) :
    SeqOutcome Latent Result Machine where
  latent := q.latent
  data := q.data
  transcript := t.transcript ++ [⟨o, q.result⟩]

/-- Transfer a support property from `ν₀ : PMF (LatentState Latent Machine)` to
`ν₀.map SeqOutcome.ofLatentState`. -/
theorem forall_support_map_ofLatentState {Latent : Type z} {Op : Type u}
    {Result : Op → Type v} {Machine : Type w}
    {ν₀ : PMF (LatentState Latent Machine)} {Q : SeqOutcome Latent Result Machine → Prop}
    (hQ : ∀ u ∈ ν₀.support, Q (.ofLatentState u)) :
    ∀ t ∈ (ν₀.map (SeqOutcome.ofLatentState (Result := Result))).support, Q t :=
  fun _ ht => let ⟨u, hu, hut⟩ := (PMF.mem_support_map_iff _ _ _).mp ht; hut ▸ hQ u hu

/-! ### Generic prefix-indexed oblivious-sequence execution relation -/

/-- Generic prefix-indexed multi-operation distributional execution relation over `SeqOutcome`,
parameterized by a prefix-aware single-operation step judgment `stepCond`. -/
inductive PrefixExecSteps {Op : Type u} {Result : Op → Type v}
    {Latent : Type z} {Machine : Type w}
    (stepCond : List Op → (o : Op) → Machine →
      PMF (StepOutcome Latent (Result o) Machine) → ℝ≥0∞ → Prop) :
    List Op → List Op → PMF (SeqOutcome Latent Result Machine) →
      PMF (SeqOutcome Latent Result Machine) → ℝ≥0∞ → Prop where
  | nil (prefOps : List Op) (ν : PMF (SeqOutcome Latent Result Machine)) :
      PrefixExecSteps stepCond prefOps [] ν ν 0
  | cons {prefOps : List Op} {o : Op} {ops : List Op}
      {ν ν_final : PMF (SeqOutcome Latent Result Machine)}
      {μ_step : SeqOutcome Latent Result Machine → PMF (StepOutcome Latent (Result o) Machine)}
      {T_step : SeqOutcome Latent Result Machine → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support, stepCond prefOps o t.data (μ_step t) (T_step t)) →
      PrefixExecSteps stepCond (prefOps ++ [o]) ops
        (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest →
      PrefixExecSteps stepCond prefOps (o :: ops) ν ν_final ((∑' t, ν t * T_step t) + T_rest)

/-- Lift a `PrefixExecSteps` derivation along a pointwise implication of step judgments. -/
theorem PrefixExecSteps.mono {Op : Type u} {Result : Op → Type v}
    {Latent : Type z} {Machine : Type w}
    {step₁ step₂ : List Op → (o : Op) → Machine →
      PMF (StepOutcome Latent (Result o) Machine) → ℝ≥0∞ → Prop}
    {prefOps remOps : List Op} {ν ν_final : PMF (SeqOutcome Latent Result Machine)} {T_ops : ℝ≥0∞}
    (h : PrefixExecSteps step₁ prefOps remOps ν ν_final T_ops)
    (himp : ∀ {pref o x μ T}, step₁ pref o x μ T → step₂ pref o x μ T) :
    PrefixExecSteps step₂ prefOps remOps ν ν_final T_ops := by
  induction h with
  | nil prefOps ν => exact .nil prefOps ν
  | cons hs _ ih => exact .cons (fun t ht => himp (hs t ht)) ih

/-- Append one valid step distribution to the right end of a `PrefixExecSteps` derivation. -/
theorem PrefixExecSteps.snoc {Op : Type u} {Result : Op → Type v}
    {Latent : Type z} {Machine : Type w}
    {stepCond : List Op → (o : Op) → Machine →
      PMF (StepOutcome Latent (Result o) Machine) → ℝ≥0∞ → Prop}
    {prefOps remOps : List Op} {o : Op} {ν₀ ν₁ : PMF (SeqOutcome Latent Result Machine)}
    {μ_step : SeqOutcome Latent Result Machine → PMF (StepOutcome Latent (Result o) Machine)}
    {T_ops : ℝ≥0∞} {T_step : SeqOutcome Latent Result Machine → ℝ≥0∞}
    (h : PrefixExecSteps stepCond prefOps remOps ν₀ ν₁ T_ops)
    (hs : ∀ t ∈ ν₁.support, stepCond (prefOps ++ remOps) o t.data (μ_step t) (T_step t)) :
    PrefixExecSteps stepCond prefOps (remOps ++ [o]) ν₀
      (ν₁.bind fun t => (μ_step t).map (t.appendStep o)) (T_ops + ∑' t, ν₁ t * T_step t) := by
  induction h with
  | nil _ _ => simpa using PrefixExecSteps.cons hs (.nil _ _)
  | cons hst _ ih =>
    simpa only [List.cons_append, List.append_assoc, add_assoc] using
      PrefixExecSteps.cons hst (ih (by simpa [List.append_assoc] using hs))

/-- Preserve a prefix-indexed machine-state invariant across a `PrefixExecSteps` derivation. -/
theorem PrefixExecSteps.preserve {Op : Type u} {Result : Op → Type v}
    {Latent : Type z} {Machine : Type w}
    {stepCond : List Op → (o : Op) → Machine →
      PMF (StepOutcome Latent (Result o) Machine) → ℝ≥0∞ → Prop}
    {prefOps remOps : List Op} {ν ν_final : PMF (SeqOutcome Latent Result Machine)} {T_ops : ℝ≥0∞}
    (h : PrefixExecSteps stepCond prefOps remOps ν ν_final T_ops)
    (Inv : List Op → Machine → Prop)
    (hpres : ∀ {pref o x μ T}, Inv pref x → stepCond pref o x μ T →
      ∀ q ∈ μ.support, Inv (pref ++ [o]) q.data)
    (h₀ : ∀ t ∈ ν.support, Inv prefOps t.data) :
    ∀ t ∈ ν_final.support, Inv (prefOps ++ remOps) t.data := by
  induction h with
  | nil prefOps _ => simpa only [List.append_nil] using h₀
  | cons hstep _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (Probability.PMF.forall_mem_support_bind.mpr fun t ht => by
        rw [PMF.support_map, Set.forall_mem_image]
        exact fun q hq => hpres (h₀ t ht) (hstep t ht) q hq)

/-- Lift a `PrefixExecSteps` derivation when each compiled step adds `+ 1` instruction. -/
theorem PrefixExecSteps.add_one {Op : Type u} {Result : Op → Type v}
    {Latent : Type z} {Machine : Type w}
    {step₁ step₂ : List Op → (o : Op) → Machine →
      PMF (StepOutcome Latent (Result o) Machine) → ℝ≥0∞ → Prop}
    {prefOps remOps : List Op} {ν ν_final : PMF (SeqOutcome Latent Result Machine)} {T_ops : ℝ≥0∞}
    (h : PrefixExecSteps step₁ prefOps remOps ν ν_final T_ops)
    (himp : ∀ {pref o x μ T}, step₁ pref o x μ T → step₂ pref o x μ (T + 1)) :
    PrefixExecSteps step₂ prefOps remOps ν ν_final (T_ops + (remOps.length : ℝ≥0∞)) := by
  induction h with
  | nil prefOps ν => simpa using PrefixExecSteps.nil prefOps ν
  | @cons prefOps o ops ν ν_final μ_step T_step T_rest hstep _ ih =>
    have hcost : (∑' t, ν t * (T_step t + 1)) + (T_rest + (ops.length : ℝ≥0∞)) =
        ((∑' t, ν t * T_step t) + T_rest) + ((o :: ops).length : ℝ≥0∞) := by
      simp_rw [mul_add, tsum_add, mul_one, ν.tsum_coe, List.length_cons, Nat.cast_add, Nat.cast_one]
      ac_rfl
    rw [← hcost]
    exact .cons (μ_step := μ_step) (T_step := fun t => T_step t + 1)
      (fun t ht => himp (hstep t ht)) ih

/-- Every support state `t ∈ ν.support` extends along `PrefixExecSteps` to some final support state
`u ∈ ν_final.support` whose transcript has `t.transcript` as a prefix. -/
theorem PrefixExecSteps.transcript_prefix {Op : Type u} {Result : Op → Type v}
    {Latent : Type z} {Machine : Type w}
    {stepCond : List Op → (o : Op) → Machine →
      PMF (StepOutcome Latent (Result o) Machine) → ℝ≥0∞ → Prop}
    {prefOps remOps : List Op} {ν ν_final : PMF (SeqOutcome Latent Result Machine)} {T_ops : ℝ≥0∞}
    (h : PrefixExecSteps stepCond prefOps remOps ν ν_final T_ops)
    {t : SeqOutcome Latent Result Machine} (ht : t ∈ ν.support) :
    ∃ u ∈ ν_final.support, t.transcript <+: u.transcript := by
  induction h generalizing t with
  | nil _ _ => exact ⟨t, ht, List.prefix_refl _⟩
  | @cons _ o _ ν _ μ_step _ _ _ _ ih =>
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨u, hu, hpref⟩ := ih (t := t.appendStep o q) <|
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨t, ht, (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩⟩
    exact ⟨u, hu, (List.prefix_append t.transcript [⟨o, q.result⟩]).trans hpref⟩

/-! ### Lifting relational `ExecSteps` to `toObliviousSequenceSpec` -/

/-- Coupled latent seed, current abstract state, and accumulated relational transcript prefix for
embedding a seed-coupled state-transition certificate into an oblivious-sequence certificate. -/
structure TraceLatent (D : StateTransitionSpec.{u, v, z}) (Seed : Type s) :
    Type (max u v z s) where
  /-- Latent random seed from the underlying state-transition certificate. -/
  seed : Seed
  /-- Current abstract state of `D`. -/
  state : D.State
  /-- Relational execution transcript accumulated since the initial state. -/
  trace : D.Transcript

/-- Initial distributional invariant for embedding a seed-coupled state-transition certificate at
`s₀` into an oblivious-sequence certificate over `TraceLatent D Seed`. -/
@[expose] def TraceInitInv {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
    (s₀ : D.State) (sc : SeedConstraint Seed D.State)
    (rep : Seed → D.State → Machine → Prop) (potential : Seed → Machine → ℕ) (initPotential : ℕ)
    (ν₀ : PMF (LatentState (TraceLatent D Seed) Machine)) : Prop :=
  (∀ θ, (ν₀.map fun t => t.latent.seed) θ ≤ sc.slack * sc.lawAt s₀ θ) ∧
  ∀ t ∈ ν₀.support,
    t.latent.state = s₀ ∧ t.latent.trace = [] ∧
    rep t.latent.seed s₀ t.data ∧ potential t.latent.seed t.data ≤ initPotential

/-- Lifting an initial coupled distribution `ν₀ : PMF (Seed × Machine)` with empty transcript `[]`
at abstract state `s₀` satisfies `TraceInitInv`. -/
theorem traceInitInv_map_init {D : StateTransitionSpec.{u, v, z}}
    {Seed : Type s} {Machine : Type w}
    {s₀ : D.State} {sc : SeedConstraint Seed D.State}
    {rep : Seed → D.State → Machine → Prop} {potential : Seed → Machine → ℕ} {initPotential : ℕ}
    {ν₀ : PMF (Seed × Machine)}
    (hseed : ∀ θ, (ν₀.map Prod.fst) θ ≤ sc.slack * sc.lawAt s₀ θ)
    (hsupp : ∀ p ∈ ν₀.support, rep p.1 s₀ p.2 ∧ potential p.1 p.2 ≤ initPotential) :
    TraceInitInv s₀ sc rep potential initPotential
      (ν₀.map fun p => (⟨⟨p.1, s₀, []⟩, p.2⟩ : LatentState (TraceLatent D Seed) Machine)) := by
  refine ⟨fun θ => by rw [PMF.map_comp]; exact hseed θ, fun _ ht => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact ⟨rfl, rfl, hsupp p hp⟩

/-- Lift an initial coupled distribution `ν₀ : PMF (Seed × Machine)` to
`PMF (LatentState (TraceLatent D Seed) Machine)`, preserving its machine-data marginal,
establishing `TraceInitInv`, and transporting any support predicate `P` on machine states. -/
theorem traceInit_lift {D : StateTransitionSpec.{u, v, z}}
    {Seed : Type s} {Machine : Type w}
    {s₀ : D.State} {sc : SeedConstraint Seed D.State}
    {rep : Seed → D.State → Machine → Prop} {potential : Seed → Machine → ℕ} {initPotential : ℕ}
    (P : Machine → Prop) {ν₀ : PMF (Seed × Machine)}
    (hseed : ∀ θ, (ν₀.map Prod.fst) θ ≤ sc.slack * sc.lawAt s₀ θ)
    (hsupp : ∀ p ∈ ν₀.support, rep p.1 s₀ p.2 ∧ potential p.1 p.2 ≤ initPotential ∧ P p.2) :
    let ν₀' : PMF (LatentState (TraceLatent D Seed) Machine) :=
      ν₀.map fun p => ⟨⟨p.1, s₀, []⟩, p.2⟩
    ν₀.map Prod.snd = ν₀'.map LatentState.data ∧
    TraceInitInv s₀ sc rep potential initPotential ν₀' ∧
    ∀ t ∈ ν₀'.support, P t.data :=
  ⟨by rw [PMF.map_comp]; rfl,
    traceInitInv_map_init hseed fun p hp => let ⟨hr, hpot, _⟩ := hsupp p hp; ⟨hr, hpot⟩,
    fun _ ht => let ⟨p, hp, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      hpeq ▸ (hsupp p hp).2.2⟩

private def projSeq {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
    (t : SeqOutcome (TraceLatent D Seed) D.Result Machine) :
    CoupledState Seed D.State Machine :=
  ⟨t.latent.seed, t.latent.state, t.data⟩

section ToOblivious

variable {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w} {s₀ : D.State}
  {charge : D.State → D.Op → ℕ}
  {stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop}
  {post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop}
  {rep : Seed → D.State → Machine → Prop}
  (opCharge : D.Op → ℕ)
  (hcharge : ∀ st o, D.valid st o → charge st o ≤ opCharge o)
  (hpost_rep : ∀ {o x θ' st' y a}, post o x θ' st' y a → rep θ' st' y)
  (oblExec : List D.Op → List D.Op →
    PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine) →
    PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine) → ℝ≥0∞ → Prop)
  (oblStep : List D.Op → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop)
  (oblPost : List D.Op → (o : D.Op) → Machine → Machine → D.Result o → Prop)
  (empty : ∀ prefOps ν, oblExec prefOps [] ν ν 0)
  (extend : ∀ {prefOps o os ν ν_final}
    {μ_step : SeqOutcome (TraceLatent D Seed) D.Result Machine →
      PMF (StepOutcome (TraceLatent D Seed) (D.Result o) Machine)}
    {T_step : SeqOutcome (TraceLatent D Seed) D.Result Machine → ℝ≥0∞} {T_rest : ℝ≥0∞},
    (∀ t ∈ ν.support,
      oblStep prefOps o t.data ((μ_step t).map StepOutcome.data) (T_step t) ∧
      ∀ q ∈ (μ_step t).support, oblPost prefOps o t.data q.data q.result) →
    oblExec (prefOps ++ [o]) os (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest →
    oblExec prefOps (o :: os) ν ν_final ((∑' t, ν t * T_step t) + T_rest))
  (hlift_exec : ∀ {tr st o θ x μ T},
    D.ValidTranscript s₀ tr st → D.valid st o → rep θ st x →
    stepExec st o x μ T → oblStep tr.ops o x μ T)
  (hlift_post : ∀ {tr : D.Transcript} {o x θ' st' y a},
    D.ValidTranscript s₀ (tr ++ [⟨o, a, st'⟩]) st' →
    post o x θ' st' y a → oblPost tr.ops o x y a)

include hcharge hpost_rep empty extend hlift_exec hlift_post in
private theorem execSteps_toOblivious
    {remOps : List D.Op} {ν_rel ν_final_rel : PMF (CoupledState Seed D.State Machine)}
    {T_ops C_ops : ℝ≥0∞}
    (hex : ExecSteps charge stepExec post remOps ν_rel ν_final_rel T_ops C_ops)
    (prefOps : List D.Op) (ν : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine))
    (hproj : ν.map projSeq = ν_rel)
    (hsupp : ∀ t ∈ ν.support,
      t.latent.trace.ops = prefOps ∧ t.latent.trace.labels = t.transcript ∧
      D.ValidTranscript s₀ t.latent.trace t.latent.state ∧
      D.ValidOpSeq t.latent.state remOps ∧ rep t.latent.seed t.latent.state t.data) :
    ∃ ν_final : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine),
      oblExec prefOps remOps ν ν_final T_ops ∧
      (∀ t ∈ ν_final.support,
        t.latent.trace.ops = prefOps ++ remOps ∧ t.latent.trace.labels = t.transcript ∧
        D.ValidTranscript s₀ t.latent.trace t.latent.state) ∧
      C_ops ≤ (((remOps.map opCharge).sum : ℕ) : ℝ≥0∞) := by
  induction hex generalizing prefOps ν with
  | nil _ =>
    refine ⟨ν, empty prefOps ν, fun t ht => ?_, zero_le⟩
    obtain ⟨hops, hlbl, htr, _⟩ := hsupp t ht
    exact ⟨hops.trans (List.append_nil _).symm, hlbl, htr⟩
  | @cons o os ν_rel ν_final_rel μ_rel T_rel T_rest C_rest hstep _ ih =>
    subst hproj
    classical
    have hmem {t} (ht : t ∈ ν.support) : projSeq t ∈ (ν.map projSeq).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
    obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
    obtain ⟨q₀, hq₀⟩ := (μ_rel (projSeq t₀)).support_nonempty
    obtain ⟨a₀, _⟩ := (hstep _ (hmem ht₀)).2 q₀ hq₀
    have hout_ex (t q) : ∃ a, t ∈ ν.support → q ∈ (μ_rel (projSeq t)).support →
        D.step t.latent.state o q.state a ∧ post o t.data q.seed q.state q.data a :=
      if h : t ∈ ν.support ∧ q ∈ (μ_rel (projSeq t)).support then
        ((hstep _ (hmem h.1)).2 q h.2).imp fun _ ha _ _ => ha
      else ⟨a₀, fun ht hq => absurd ⟨ht, hq⟩ h⟩
    choose outOf hout_spec using hout_ex
    let liftStep (t) (q : CoupledState Seed D.State Machine) :
        StepOutcome (TraceLatent D Seed) (D.Result o) Machine :=
      ⟨⟨q.seed, q.state, t.latent.trace ++ [⟨o, outOf t q, q.state⟩]⟩, q.data, outOf t q⟩
    let μ_step (t) := (μ_rel (projSeq t)).map (liftStep t)
    let ν₁ := ν.bind fun t => (μ_step t).map (t.appendStep o)
    obtain ⟨ν_final, hex_rest, htr_final, hC_rest⟩ := ih (prefOps ++ [o]) ν₁
      (by
        simp only [ν₁, μ_step, PMF.map_bind, PMF.bind_map, PMF.map_comp]
        exact congrArg (ν.bind ·) (funext fun t => PMF.map_id (μ_rel (projSeq t))))
      (by
        simp only [ν₁, μ_step, Probability.PMF.forall_mem_support_bind, PMF.support_map,
          Set.forall_mem_image]
        intro t ht q hq
        obtain ⟨hops_t, hlbl_t, htr_t, hv_t, _⟩ := hsupp t ht
        obtain ⟨hstep_a, hp_a⟩ := hout_spec t q ht hq
        exact ⟨by simp [SeqOutcome.appendStep, liftStep, hops_t],
          by simp [SeqOutcome.appendStep, liftStep, hlbl_t],
          htr_t.append (.cons ⟨o, outOf t q, q.state⟩ hv_t.1 hstep_a (.nil q.state)),
          hv_t.2 q.state (outOf t q) hstep_a, hpost_rep hp_a⟩)
    refine ⟨ν_final, ?_, fun t ht => (htr_final t ht).imp_left fun h => by simp [h], ?_⟩
    · rw [Probability.PMF.tsum_map_mul]
      refine extend (μ_step := μ_step) (T_step := fun t => T_rel (projSeq t))
        (fun t ht => ?_) hex_rest
      obtain ⟨hops_t, _, htr_t, hv_t, hrep_t⟩ := hsupp t ht
      refine ⟨?_, ?_⟩
      · rw [PMF.map_comp, ← hops_t]
        exact hlift_exec htr_t hv_t.1 hrep_t (hstep _ (hmem ht)).1
      · simp only [μ_step, PMF.support_map, Set.forall_mem_image, liftStep]
        intro q hq
        obtain ⟨hstep_a, hp_a⟩ := hout_spec t q ht hq
        rw [← hops_t]
        exact hlift_post
          (htr_t.append (.cons ⟨o, outOf t q, q.state⟩ hv_t.1 hstep_a (.nil q.state))) hp_a
    · rw [List.map_cons, List.sum_cons, Nat.cast_add, Probability.PMF.tsum_map_mul]
      exact add_le_add (Probability.PMF.tsum_mul_le_of_support ν fun t ht =>
        Nat.cast_le.mpr (hcharge _ o (hsupp t ht).2.2.2.1.1)) hC_rest

include hcharge hpost_rep empty extend hlift_exec hlift_post in
/-- Lift a relational `ExecSteps` expected-amortized telescope from a `TraceInitInv` initial
distribution into a model's oblivious-sequence execution relation `oblExec`, proving the zero-error
transcript contract `(D.toObliviousSequenceSpec s₀).Contract ops` and the expected-cost bound
`initPotential + (ops.map opCharge).sum`. -/
theorem toOblivious_steps_exec
    {sc : SeedConstraint Seed D.State} {singleState : Prop}
    {potential : Seed → Machine → ℕ} {initPotential : ℕ}
    (ops : List D.Op) (ν₀ : PMF (LatentState (TraceLatent D Seed) Machine))
    (hv : D.ValidOpSeq s₀ ops)
    (hinv : TraceInitInv s₀ sc rep potential initPotential ν₀)
    (hsteps : ∀ (ν_rel : PMF (CoupledState Seed D.State Machine)),
      (∀ t ∈ ν_rel.support, t.state = s₀) →
      sc.Holds CoupledState.seed CoupledState.state ν_rel →
      (∀ t ∈ ν_rel.support, rep t.seed t.state t.data) →
      SingleStateSupport CoupledState.state singleState ν_rel →
      AmortizedSeq sc rep potential (ExecSteps charge stepExec post) ops ν_rel
        (∑' t, ν_rel t * (potential t.seed t.data : ℝ≥0∞))) :
    ∃ (ν_final : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine)) (T_ops : ℝ≥0∞),
      oblExec [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (D.toObliviousSequenceSpec s₀).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (initPotential : ℝ≥0∞) + ((ops.map opCharge).sum : ℝ≥0∞) := by
  obtain ⟨hseed₀, hsupp₀⟩ := hinv
  let ν_seq := ν₀.map (SeqOutcome.ofLatentState (Result := D.Result))
  let ν_rel := ν_seq.map projSeq
  have hs₀ : ∀ t ∈ ν_rel.support, t.state = s₀ := by
    simp only [ν_rel, ν_seq, PMF.support_map, Set.forall_mem_image]
    exact fun u hu => (hsupp₀ u hu).1
  obtain ⟨_, T_ops, C_ops, hex_rel, _, _, hamort⟩ :=
    hsteps ν_rel hs₀
      ((sc.holds_iff_of_single hs₀).mpr fun θ => by
        simp only [ν_rel, ν_seq, PMF.map_comp]
        exact hseed₀ θ)
      (by
        simp only [ν_rel, ν_seq, PMF.support_map, Set.forall_mem_image, projSeq,
          SeqOutcome.ofLatentState]
        exact fun u hu => (hsupp₀ u hu).1 ▸ (hsupp₀ u hu).2.2.1)
      (fun _ => ⟨s₀, hs₀⟩)
  obtain ⟨ν_final, hex, htr_final, hC_ops⟩ :=
    execSteps_toOblivious (s₀ := s₀) (rep := rep) opCharge hcharge @hpost_rep
      oblExec oblStep oblPost empty @extend @hlift_exec @hlift_post hex_rel [] ν_seq rfl <| by
        simp only [ν_seq, PMF.support_map, Set.forall_mem_image, SeqOutcome.ofLatentState]
        intro u hu
        obtain ⟨hs_u, htr_u, hrep_u, _⟩ := hsupp₀ u hu
        rw [hs_u, htr_u]
        exact ⟨rfl, rfl, .nil s₀, hv, hrep_u⟩
  refine ⟨ν_final, T_ops, hex, fun _ hout => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    obtain ⟨hops_q, hlbl_q, htr_q⟩ := htr_final q hq
    exact ⟨q.latent.trace, q.latent.state, hops_q.trans (List.nil_append _), hlbl_q, htr_q⟩
  · rw [add_comm]
    refine le_self_add.trans (hamort.trans (add_le_add hC_ops ?_))
    simp only [ν_rel, ν_seq, Probability.PMF.tsum_map_mul]
    exact Probability.PMF.tsum_mul_le_of_support ν₀ fun u hu =>
      Nat.cast_le.mpr (hsupp₀ u hu).2.2.2

end ToOblivious

end Cslib.DataStructure.SeedCoupled
