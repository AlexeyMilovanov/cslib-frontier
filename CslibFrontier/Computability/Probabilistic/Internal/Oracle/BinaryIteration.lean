/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition.Space
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Binary-counter exponential iteration on fair-coin multitape machines

`Cslib.Probability.IsPPTOn.iterate_spec` clocks bounded adaptive loops in polynomial time when the
iteration count is computed in unary (`encUnary`). Exponential-time randomized algorithms such as
Schöning's `k`-SAT walk instead repeat a polynomial-time step an exponential number of times while
reusing polynomial workspace across restarts.

When the iteration count `count : α → ℕ` is computable in polynomial time in **binary** (`encNat`),
`(encNat (count a)).length` is polynomial in `(input a).length` even when `count a` itself is
exponential. Pairing a binary countdown counter with a polynomially bounded state and running clean
phases inside `Turing.MultiTapeMachine.repeatUntilBlank` produces one finite-control `MultiTapePTM`
whose runs:

* halt on every branch within `C * ((count a + 1) * ((input a).length + 1) ^ E)` steps,
* realize `(ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map stateEncoding`,
* visit at most `C * ((input a).length + 1) ^ E` work-tape cells (`toNTM.RunsInSpace`), independent
  of `count a`.

## Main results

* `Cslib.Probability.IsPPTOn.exists_multiTapePTM_iterateWith_binary`: captured-input closed
  binary-counter iteration with `(count a + 1) * poly(|input a|)` halting time and polynomial
  workspace.
* `Cslib.Probability.IsPPTOn.exists_multiTapePTM_iterate_binary`: non-capturing specialization.
-/

public section

namespace Cslib.Probability

open _root_.Turing.MultiTapePTM.Internal.Oracle

open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

namespace ExpIterateInternal

/-! ### Closed bridges and opaque two-phase composition -/

/-- A closed run with a fixed clock, output law and workspace bound on every branch. -/
private structure ClosedRunSpec {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (x : List Bool) (time space : ℕ) (law : PMF (List Bool)) : Prop where
  halted : ∀ final ∈ (ProbComp.eval (M.runClosedConfigFrom time (M.initialConfig x))).support,
    final.tapes.state = none
  eval_eq : ProbComp.eval (M.runClosed time x) = law
  runsInSpace : M.toNTM.RunsInSpace x space

private theorem runsInSpace_toNTM_of_computesTidily {k : ℕ} {State : Type} {x : List Bool}
    {t : ℕ} {prog : ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool)}
    {M : MultiTapePTM k Bool State} (h : M.ComputesTidily x t prog) :
    M.toNTM.RunsInSpace x (k * (2 * t + 1)) := by
  intro path
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨idx, rfl⟩ j
  obtain ⟨coins, _, hcoins⟩ := M.exists_runPath_toNTM_iff.mp
    ⟨path.toRunPath.take idx, RelSeries.head_take _ _, rfl, RelSeries.last_take _ _⟩
  rw [← hcoins, path.head_eq, initCfg_toNTM, ← tapes_runClosedConfigFromCoins]
  exact workTapePos_runsWords_mem_window M (h []) (M.initialConfig x)
    (Cfg.init_eq_wordsCfg M.initial x) coins j

/-- Read the closed output and halting laws from a tidy run. The caller supplies the workspace
bound so a repeated loop can retain a stronger bound independent of its iteration count. -/
private theorem ClosedRunSpec.of_computesTidily {k : ℕ} {State : Type} {x : List Bool}
    {time space : ℕ} {prog : ProbComp (List Bool)} {M : MultiTapePTM k Bool State}
    (h : M.ComputesTidily x time (ProbOracleComp.sample prog))
    (hs : M.toNTM.RunsInSpace x space) : ClosedRunSpec M x time space (ProbComp.eval prog) :=
  ⟨h.closed_halted, h.eval_runClosed_sample, hs⟩

/-- Existential closed composition keeping machine terms opaque to the kernel. -/
private theorem exists_comp_closed {α : Type} {k₀ k₁ : ℕ} {S₀ S₁ : Type} [Finite S₀] [Finite S₁]
    (M₀ : MultiTapePTM k₀ Bool S₀) (M₁ : MultiTapePTM k₁ Bool S₁)
    (inp : α → List Bool) (t₀ t₁ s₀ s₁ bnd : α → ℕ)
    (μ₀ : α → PMF (List Bool)) (μ₁ : α → List Bool → PMF (List Bool))
    (h₀ : ∀ a, ClosedRunSpec M₀ (inp a) (t₀ a) (s₀ a) (μ₀ a))
    (h₁ : ∀ a w, w ∈ (μ₀ a).support →
      w.length ≤ bnd a ∧ ClosedRunSpec M₁ w (t₁ a) (s₁ a) (μ₁ a w)) :
    ∃ (K : ℕ) (Control : Type) (_ : Finite Control) (M : MultiTapePTM K Bool Control),
      ∀ a, ClosedRunSpec M (inp a) (t₀ a + (t₀ a + 4 + t₁ a))
        ((k₁ + k₀ + 2) * (2 * max (max (s₀ a) (s₁ a)) (bnd a + 2) + 1))
        ((μ₀ a).bind (μ₁ a)) := by
  refine ⟨k₁ + k₀ + 2, _, inferInstance, M₁.comp M₀ true, fun a => ?_⟩
  have hnext (w) (hw : w ∈ (ProbComp.eval (M₀.runClosed (t₀ a) (inp a))).support) :=
    h₁ a w ((h₀ a).eval_eq ▸ hw)
  have hhalt := comp_halted M₀ M₁ true (inp a) (t₀ a) (t₁ a) (h₀ a).halted
    (fun w hw => (hnext w hw).2.halted)
  refine ⟨hhalt, ?_, runsInSpace_toNTM_comp M₀ M₁ true (h₀ a).halted (h₀ a).runsInSpace
    (fun w hw => (hnext w hw).1) (fun w hw => (hnext w hw).2.runsInSpace)⟩
  rw [eval_comp M₀ M₁ true (inp a) (t₀ a) (t₁ a) (h₀ a).halted
    (fun w hw => (hnext w hw).2.halted), Probability.PMF.monad_bind_eq_bind, (h₀ a).eval_eq]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun w hw => (h₁ a w hw).2.eval_eq

/-- Package a closed machine `fullM` running within `(count a + 1) * polyFactor a` steps and
`fullSpace a` cells into uniform `(C, E)` polynomial envelopes. -/
private theorem exists_envelope_closed {α : Type} {kFull : ℕ} {FullControl : Type}
    [Finite FullControl] (fullM : MultiTapePTM kFull Bool FullControl)
    (inp : α → List Bool) (count fullTime fullSpace polyFactor : α → ℕ)
    (target : α → PMF (List Bool))
    (hpolyFactor : PolyBounded (fun a => (inp a).length) polyFactor)
    (hfullSpacePoly : PolyBounded (fun a => (inp a).length) fullSpace)
    (hraw_le : ∀ a, fullTime a ≤ (count a + 1) * polyFactor a)
    (hfullM : ∀ a, ClosedRunSpec fullM (inp a) (fullTime a) (fullSpace a) (target a)) :
    ∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (C E : ℕ),
      ∀ a,
        let T := C * ((count a + 1) * ((inp a).length + 1) ^ E)
        let S := C * ((inp a).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval
            (machine.runClosedConfigFrom T (machine.initialConfig (inp a)))).support,
            final.tapes.state = none) ∧
          ProbComp.eval (machine.runClosed T (inp a)) = target a ∧
          machine.toNTM.RunsInSpace (inp a) S := by
  obtain ⟨ct, dt, hct⟩ := hpolyFactor.exists_le
  obtain ⟨cs, ds, hcs⟩ := hfullSpacePoly.exists_le
  let C : ℕ := max ct cs + 1
  let E : ℕ := max dt ds
  refine ⟨kFull, FullControl, inferInstance, fullM, C, E, fun a => ?_⟩
  let T := C * ((count a + 1) * ((inp a).length + 1) ^ E)
  let S := C * ((inp a).length + 1) ^ E
  obtain ⟨hhalt_raw, heval_raw, hspace_raw⟩ := hfullM a
  have hfull_le_T : fullTime a ≤ T := by
    have h2 : polyFactor a ≤ C * ((inp a).length + 1) ^ E :=
      (hct a).trans <| Nat.mul_le_mul ((le_max_left ct cs).trans (Nat.le_succ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds))
    calc fullTime a ≤ (count a + 1) * (C * ((inp a).length + 1) ^ E) :=
          (hraw_le a).trans (Nat.mul_le_mul_left _ h2)
      _ = T := by dsimp only [T]; ring
  have hfull_le_S : fullSpace a ≤ S :=
    (hcs a).trans <| Nat.mul_le_mul ((le_max_right ct cs).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dt ds))
  refine ⟨?_, ?_, fun p => (hspace_raw p).trans hfull_le_S⟩
  · rw [fullM.eval_runClosedConfigFrom_eq_of_halted _ hfull_le_T hhalt_raw]
    exact hhalt_raw
  · rw [fullM.eval_runClosed_eq_of_halted _ hfull_le_T hhalt_raw, heval_raw]

private theorem iterate_countdown {σ β : Type} (encode : ℕ → σ → β)
    (step : σ → FunctionOracleComp Empty σ) (wordStep : β → FunctionOracleComp Empty β)
    (hstep : ∀ c state, wordStep (encode (c + 1) state) =
      encode c <$> step state) (c count : ℕ) (state : σ) :
    OracleComp.iterate count wordStep (encode (c + count) state) =
      encode c <$> OracleComp.iterate count step state := by
  induction count generalizing state with
  | zero => simp only [Nat.add_zero, OracleComp.iterate_zero, map_pure]
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, ← Nat.add_assoc, hstep,
      bind_map_left, map_bind]
    simp only [ih]

end ExpIterateInternal

/-! ### Binary-counter exponential iteration -/

section BinaryIterate

variable {α σ : Type} {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}

/-- **Captured-input binary-counter iteration in polynomial workspace.** The loop step may capture
the original input `a : α`. -/
theorem IsPPTOn.exists_multiTapePTM_iterateWith_binary {initial : α → σ} {count : α → ℕ}
    {step : α → σ → ProbComp σ}
    (hcount : ComputableInPolyTime count input encNat)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsPPTOn (encProd input stateEncoding) stateEncoding (fun pair => step pair.1 pair.2))
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ (ProbComp.eval (step a state)).support, invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    (∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (C E : ℕ),
      ∀ a,
        let T := C * ((count a + 1) * ((input a).length + 1) ^ E)
        let S := C * ((input a).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval
            (machine.runClosedConfigFrom T (machine.initialConfig (input a)))).support,
            final.tapes.state = none) ∧
          ProbComp.eval (machine.runClosed T (input a)) =
            (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map stateEncoding ∧
          machine.toNTM.RunsInSpace (input a) S) ∧
      ∀ a state,
        state ∈ (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).support →
        invariant a (count a) state := by
  classical
  have hinv_final : ∀ a state,
      state ∈ (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).support →
      invariant a (count a) state :=
    fun a => ProbComp.iterate_invariant (count a) (step a) (initial a) (invariant a) (hbase a)
      (fun i hi state hs => hpreserve a i state hi hs)
  refine ⟨?_, hinv_final⟩
  let packedEnc : α × σ ↪ List Bool := encProd input stateEncoding
  let ostep : α × σ → FunctionOracleComp Empty σ :=
    fun pair => ProbOracleComp.sample (step pair.1 pair.2)
  have hostep : IsTidyOraclePPTOn packedEnc stateEncoding ostep :=
    (hstep.isOraclePPTOn (Operation := Empty)).oraclePhase
  let encode : ℕ × (α × σ) ↪ List Bool := encProd encNat packedEnc
  let body (pair : ℕ × (α × σ)) : FunctionOracleComp Empty (List Bool) :=
    if pair.1 = 0 then pure []
    else (fun next => encode (pair.1 - 1, (pair.2.1, next))) <$> ostep pair.2
  have hbody : IsTidyOraclePPTOn encode encBits body := by
    apply IsTidyOraclePPTOn.ite (by polytime)
    · exact IsTidyOraclePPTOn.of_computableInPolyTime (by polytime)
    · exact (hostep.preprocess (prepare := Prod.snd) (by polytime)).map_with
        (ComputableInPolyTime.encoding_comp (output := encode) (by polytime))
  obtain ⟨_, kB, Body, hfiniteB, bodyM, cB, dB, hbodyM⟩ := hbody
  let wordStep : List Bool → FunctionOracleComp Empty (List Bool) :=
    Function.extend encode body (fun _ => pure [])
  have hwordStep (pair : ℕ × (α × σ)) : wordStep (encode pair) = body pair :=
    encode.injective.extend_apply _ _ pair
  have hloop_eq (a : α) (c r : ℕ) (s : σ) :
      OracleComp.iterate r wordStep (encode (c + r, (a, s))) =
        (fun final => encode (c, (a, final))) <$> OracleComp.iterate r (fun s => ostep (a, s)) s :=
    ExpIterateInternal.iterate_countdown (fun c s => encode (c, (a, s))) (fun s => ostep (a, s))
      wordStep (fun c state => by
        rw [hwordStep]
        simp only [body, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]) c r s
  obtain ⟨_, kp, Prepare, hfiniteP, prepM, cp, dp, hprepM⟩ :=
    IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
      (ComputableInPolyTime.encoding_comp (output := encode)
        (by polytime : ComputableInPolyTime (fun a => (count a, (a, initial a))) input encode))
  obtain ⟨_, ke, Extract, hfiniteE, extM, ce, de, hextM⟩ :=
    IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
      (ComputableInPolyTime.encoding_comp (output := stateEncoding)
        (by polytime : ComputableInPolyTime (fun p : ℕ × (α × σ) => p.2.2) encode stateEncoding))
  let tp (a : α) : ℕ := cp * ((input a).length + 1) ^ dp
  let bound (a : α) : ℕ :=
    2 * (encNat (count a)).length + 1 + (2 * (input a).length + 1 + size a)
  let roundTime (a : α) : ℕ := cB * (bound a + 1) ^ dB
  let loopTime (a : α) : ℕ := (count a + 1) * (roundTime a + 10 * bound a + 23) + 8 * bound a + 17
  let te (a : α) : ℕ := ce * (bound a + 1) ^ de
  let prepSpace (a : α) : ℕ := kp * (2 * tp a + 1)
  let loopSpace (a : α) : ℕ := (kB + 1 + 2) * (2 * (roundTime a + 10 * bound a + 22) + 1)
  let extSpace (a : α) : ℕ := ke * (2 * te a + 1)
  let start (a : α) : List Bool := encode (count a, (a, initial a))
  let μLoop (a : α) : PMF (List Bool) :=
    (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map
      (fun final => encode (0, (a, final)))
  have hprep_tidy (a : α) :
      prepM.ComputesTidily (input a) (tp a) (ProbOracleComp.sample (pure (start a))) := by
    simpa only [coe_encBits, id_eq, map_pure, Function.comp_apply,
      ProbOracleComp.sample_pure] using hprepM a
  have hword_len {a : α} {c n : ℕ} {state : σ} (hc : c ≤ count a) (hn : n ≤ count a)
      (hs : invariant a n state) : (encode (c, (a, state))).length ≤ bound a := by
    have hbits : (encNat c).length ≤ (encNat (count a)).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hc
    have hstate := hbound a n state hn hs
    enc_len [encode, packedEnc, bound]
  have hloop_spec (a : α) : ExpIterateInternal.ClosedRunSpec (bodyM.iterateWhile true)
      (start a) (loopTime a) (loopSpace a) (μLoop a) := by
    let inv := fun n word => ∃ state, word = encode (count a - n, (a, state)) ∧ invariant a n state
    have hbase' : inv 0 (start a) := ⟨initial a, by simp only [start, Nat.sub_zero], hbase a⟩
    have hlength : ∀ n ≤ count a, ∀ w, inv n w → w.length ≤ bound a := by
      rintro n hn _ ⟨state, rfl, hstate⟩
      exact hword_len (Nat.sub_le _ _) hn hstate
    have hround : ∀ n < count a, ∀ w, inv n w →
        bodyM.ComputesTidily w (roundTime a) (wordStep w) := by
      rintro n hn _ ⟨state, rfl, hstate⟩
      rw [hwordStep]
      have hlen := hlength n hn.le _ ⟨state, rfl, hstate⟩
      refine ((hbodyM (count a - n, (a, state))).mono ?_).congr fun _ _ _ => ?_
      · exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dB)
      · simp only [coe_encBits, id_map]
    have hpreserve' : ∀ n < count a, ∀ w, inv n w → ∀ (OracleState : Type) (oracle : _)
        (s s' : OracleState) (w' : List Bool),
        (w', s') ∈ (ProbOracleComp.runWith oracle (wordStep w) s).support →
        inv (n + 1) w' ∧ w' ≠ [] := by
      rintro n hn _ ⟨state, rfl, hstate⟩ _ oracle _ _ next hnext
      rw [hwordStep] at hnext
      have hpos : count a - n ≠ 0 := by omega
      simp only [body, hpos, ↓reduceIte] at hnext
      obtain ⟨final, hfinal, rfl⟩ :=
        OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.mem_support_of_mem oracle hnext)
      have hsupp := (ProbOracleComp.support_sample (step a state)).subset hfinal
      refine ⟨⟨final, by rw [Nat.sub_sub], hpreserve a n state hn hstate final hsupp⟩, ?_⟩
      simp only [encode, encProd_apply, delimit, ne_eq]
      cases encNat (count a - (n + 1)) <;> simp
    have hlast : ∀ w, inv (count a) w → bodyM.ComputesTidily w (roundTime a) (pure []) := by
      rintro _ ⟨state, rfl, hstate⟩
      have hlen := hlength (count a) le_rfl _ ⟨state, rfl, hstate⟩
      refine ((hbodyM (count a - count a, (a, state))).mono ?_).congr fun _ _ _ => ?_
      · exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dB)
      · simp only [body, Nat.sub_self, ↓reduceIte, coe_encBits, id_map]
    have hword_sample : OracleComp.iterate (count a) wordStep (start a) =
        ProbOracleComp.sample
          ((fun final => encode (0, (a, final))) <$>
            OracleComp.iterate (count a) (step a) (initial a)) := by
      have hstart0 : start a = encode (0 + count a, (a, initial a)) := by
        simp only [start, Nat.zero_add]
      rw [hstart0, hloop_eq, ProbOracleComp.sample_map, ProbOracleComp.sample,
        OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
      simp only [ostep, ProbOracleComp.sample, ← OracleComp.substitute_eq_interpret]
    dsimp only [μLoop]
    rw [← ProbComp.eval_map]
    exact ExpIterateInternal.ClosedRunSpec.of_computesTidily
      (hword_sample ▸ Turing.MultiTapePTM.ComputesTidily.iterateWhile true inv hbase'
        hround hpreserve' hlast hlength)
      (Turing.MultiTapePTM.RunsInSpace.iterateWhile true inv hbase' hround hpreserve' hlast hlength)
  obtain ⟨kMid, MidControl, hfinMid, midM, hmidM⟩ :=
    ExpIterateInternal.exists_comp_closed prepM (Turing.MultiTapePTM.iterateWhile bodyM true)
      input tp loopTime prepSpace loopSpace bound
      (fun a => PMF.pure (start a)) (fun a _ => μLoop a)
      (fun a => by
        have h := hprep_tidy a
        simpa only [ProbComp.eval_pure] using ExpIterateInternal.ClosedRunSpec.of_computesTidily h
          (ExpIterateInternal.runsInSpace_toNTM_of_computesTidily h))
      (fun a w hw => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hw
        exact ⟨hword_len le_rfl (Nat.zero_le _) (hbase a), hloop_spec a⟩)
  let midTime (a : α) : ℕ := tp a + (tp a + 4 + loopTime a)
  let midSpace (a : α) : ℕ :=
    ((kB + 1 + 2) + kp + 2) * (2 * max (max (prepSpace a) (loopSpace a)) (bound a + 2) + 1)
  have hext_on (a : α) (final : σ) (hlen : (encode (0, (a, final))).length ≤ bound a) :
      extM.ComputesTidily (encode (0, (a, final))) (te a)
        (ProbOracleComp.sample (pure (stateEncoding final))) := by
    have h0 : extM.ComputesTidily (encode (0, (a, final)))
        (ce * ((encode (0, (a, final))).length + 1) ^ de)
        (ProbOracleComp.sample (pure (stateEncoding final))) := by
      simpa only [coe_encBits, id_eq, map_pure, Function.comp_apply,
        ProbOracleComp.sample_pure] using hextM (0, (a, final))
    exact h0.mono (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) de))
  let decodeOut : List Bool → List Bool :=
    Function.extend encode (fun p => stateEncoding p.2.2) (fun _ => [])
  have hdecodeOut (a : α) (final : σ) :
      decodeOut (encode (0, (a, final))) = stateEncoding final :=
    encode.injective.extend_apply (fun p => stateEncoding p.2.2) (fun _ => []) (0, (a, final))
  obtain ⟨kFull, FullControl, hfinFull, fullM, hfullM⟩ :=
    ExpIterateInternal.exists_comp_closed midM extM
      input midTime te midSpace extSpace bound
      μLoop (fun _ w => PMF.pure (decodeOut w))
      (fun a => by simpa only [PMF.pure_bind] using hmidM a)
      (fun a w hw => by
        rw [PMF.mem_support_map_iff] at hw
        obtain ⟨final, hfinal, rfl⟩ := hw
        have hlen := hword_len (Nat.zero_le _) le_rfl (hinv_final a final hfinal)
        have h := hext_on a final hlen
        refine ⟨hlen, ?_⟩
        simpa only [ProbComp.eval_pure, hdecodeOut] using
          ExpIterateInternal.ClosedRunSpec.of_computesTidily h
            (ExpIterateInternal.runsInSpace_toNTM_of_computesTidily h))
  let fullTime (a : α) : ℕ := midTime a + (midTime a + 4 + te a)
  let fullSpace (a : α) : ℕ :=
    (ke + kMid + 2) * (2 * max (max (midSpace a) (extSpace a)) (bound a + 2) + 1)
  have hfullSpacePoly : PolyBounded (fun a => (input a).length) fullSpace := by growth_poly
  let polyFactor (a : α) : ℕ :=
    4 * tp a + 4 * (roundTime a + 10 * bound a + 23) + 16 * bound a + te a + 46
  have hpolyFactor : PolyBounded (fun a => (input a).length) polyFactor := by growth_poly
  exact ExpIterateInternal.exists_envelope_closed fullM input count fullTime fullSpace polyFactor
    (fun a => (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map stateEncoding)
    hpolyFactor hfullSpacePoly
    (fun a => by
      dsimp only [fullTime, midTime, loopTime, polyFactor]
      have : 1 ≤ count a + 1 := Nat.succ_pos _
      nlinarith)
    (fun a => by
      obtain ⟨hhalt_raw, heval_raw, hspace_raw⟩ := hfullM a
      refine ⟨hhalt_raw, ?_, hspace_raw⟩
      rw [heval_raw]
      dsimp only [μLoop]
      rw [PMF.bind_map]
      congr 1 with final : 1
      dsimp only [Function.comp_def]
      rw [hdecodeOut])

/-- **Closed binary-counter iteration in polynomial workspace.** If `count : α → ℕ` is computable in
polynomial time in **binary** (`encNat`), `initial` is computable in polynomial time, `step` is
strict PPT, and an invariant bounds the encoded size of every reachable state by a polynomial in
`|input a|`, then one finite-control fair-coin `MultiTapePTM` halts on every branch within
`C * ((count a + 1) * ((input a).length + 1) ^ E)` steps, realizes `OracleComp.iterate (count a)
step (initial a)` under `stateEncoding`, and runs in polynomial workspace
`C * ((input a).length + 1) ^ E` independent of `count a`. -/
theorem IsPPTOn.exists_multiTapePTM_iterate_binary {initial : α → σ} {count : α → ℕ}
    {step : σ → ProbComp σ}
    (hcount : ComputableInPolyTime count input encNat)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsPPTOn stateEncoding stateEncoding step)
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ (ProbComp.eval (step state)).support, invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    (∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (C E : ℕ),
      ∀ a,
        let T := C * ((count a + 1) * ((input a).length + 1) ^ E)
        let S := C * ((input a).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval
            (machine.runClosedConfigFrom T (machine.initialConfig (input a)))).support,
            final.tapes.state = none) ∧
          ProbComp.eval (machine.runClosed T (input a)) =
            (ProbComp.eval (OracleComp.iterate (count a) step (initial a))).map stateEncoding ∧
          machine.toNTM.RunsInSpace (input a) S) ∧
      ∀ a state, state ∈ (ProbComp.eval (OracleComp.iterate (count a) step (initial a))).support →
        invariant a (count a) state :=
  IsPPTOn.exists_multiTapePTM_iterateWith_binary hcount hinitial
    (hstep.preprocess (prepare := Prod.snd) (by polytime))
    invariant hbase hpreserve hsize hbound

end BinaryIterate

end Cslib.Probability
