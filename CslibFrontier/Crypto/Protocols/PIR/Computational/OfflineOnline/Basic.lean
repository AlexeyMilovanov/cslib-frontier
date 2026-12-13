/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core
public import CslibFrontier.Languages.Probabilistic.Repeat

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Offline-Online Single-Server cPIR: Stateless Bridge & List-Suffix Helpers

Re-exports the core `OfflineOnlineCPIR` interface from `OfflineOnline.Core` and provides:

1. Generic word-level adaptive suffix-list simulation helpers (`runStatelessSuffixList`,
   `isPPT_runStatelessSuffixList`, `eval_runStatelessSuffixList_eq_ofFn`,
   `eval_replicate_eq_ofFn_runIdealLoop`) reused by asymptotic multi-query privacy reductions.
2. The zero-setup, zero-hint embedding `SingleServerCPIR.toOfflineOnline`, proving exact
   correctness equivalence (`isCorrect_toOfflineOnline_iff`), wire bounds matching
   `SingleServerCPIR.HasCommBound`, and `Q`-query adaptive privacy lifting from
   `SingleServerCPIR.IsChosenIndexPrivate` and `SingleServerCPIR.IsCompPrivate` (plus
   sampler-free `Q = 1` lifting).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.runStatelessSuffixList`:
  list-indexed word-level adaptive suffix runner for stateless query samplers.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.toOfflineOnline`: zero-setup,
  zero-hint embedding of any `SingleServerCPIR` protocol into `OfflineOnlineCPIR`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.isPPT_runStatelessSuffixList`,
  `eval_runStatelessSuffixList_eq_ofFn`, `eval_replicate_eq_ofFn_runIdealLoop`: uniform strict-PPT
  realizability and distributional equivalence for stateless adaptive suffix and prefix loops.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.hasSetupUploadBound_toOfflineOnline`,
  `hasHintBound_toOfflineOnline`, `hasUploadBound_toOfflineOnline`,
  `hasDownloadBound_toOfflineOnline`, `totalComm_le_of_hasCommBound_toOfflineOnline`: wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.isCorrect_toOfflineOnline_iff`:
  exact multi-query correctness equivalence with `SingleServerCPIR.IsCorrect`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.toOfflineOnline_multiQueryAdvantage_le`
  and `toOfflineOnline_isMultiQueryCompPrivate_of_isChosenIndexPrivate`,
  `toOfflineOnline_isMultiQueryCompPrivate_of_isCompPrivate`,
  `toOfflineOnline_isMultiQueryCompPrivate_one_of_isChosenIndexPrivate`,
  `toOfflineOnline_isMultiQueryCompPrivate_one_of_isCompPrivate`,
  `isCompPrivate_of_toOfflineOnline_isMultiQueryCompPrivate_one`: concrete and uniform strict-PPT
  multi-query adaptive privacy lifting and `Q = 1` converse compatibility.

## Scope and modeling boundaries

* Inherits the honest-but-curious server model and fixed database shape `(ι, β)` from
  `OfflineOnline.Core` and `SingleServerCPIR`, tracked under `#12909`.
* For `Q ≥ 2`, lifting `SingleServerCPIR.IsChosenIndexPrivate` / `IsCompPrivate` to
  `IsMultiQueryCompPrivate` assumes that `P.serverQuery` is uniform strict-PPT so the hybrid
  reduction can simulate prefix and suffix queries; for `Q = 1` no sampler hypothesis is needed.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Generic Word-Level Adaptive Suffix & Prefix Helpers -/

namespace OfflineOnlineCPIR

variable {ι β : Type}

private theorem choose_cast_eq {P : OfflineOnlineCPIR ι β} {κ Q n₁ n₂ : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (hn : n₁ = n₂) (hn₁ : n₁ < Q) (hn₂ : n₂ < Q) (qs : Fin n₁ → List Bool) :
    strat.choose ⟨n₁, hn₁⟩ crs setupWire hintWire qs =
      strat.choose ⟨n₂, hn₂⟩ crs setupWire hintWire (fun j => qs (Fin.cast hn.symm j)) := by
  subst hn
  rfl

private theorem snoc_cast_eq {α : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (qs : Fin n₁ → α) (w : α) :
    (fun j : Fin (n₂ + 1) => Fin.snoc (α := fun _ => α) qs w (Fin.cast (by omega) j)) =
      Fin.snoc (α := fun _ => α) (fun j : Fin n₂ => qs (Fin.cast hn.symm j)) w := by
  subst hn
  rfl

/-- Splitting off the first query of `runStatelessSuffix` (generic over any `OfflineOnlineCPIR`). -/
private theorem eval_runStatelessSuffix_cons {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire hintWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool))
    (m r : ℕ) (h : m + 1 + r ≤ Q) (h' : m + (r + 1) ≤ Q) (h0 : Fin m → List Bool) :
    (ProbComp.eval (qLaw (strat.choose ⟨m, by omega⟩ crs setupWire hintWire h0))).bind
      (fun q0 => (ProbComp.eval (runStatelessSuffix crs setupWire hintWire strat qLaw
        (m + 1) r h (Fin.snoc h0 q0))).map fun qs (j : Fin (m + (r + 1))) =>
          qs (Fin.cast (by omega) j)) =
    ProbComp.eval (runStatelessSuffix crs setupWire hintWire strat qLaw
      m (r + 1) h' h0) := by
  induction r with
  | zero =>
    simp only [runStatelessSuffix, pmf_norm]
    rfl
  | succ r ihr =>
    conv_lhs =>
      arg 2
      ext q0
      rw [runStatelessSuffix]
    conv_rhs => rw [runStatelessSuffix]
    simp only [pmf_norm]
    rw [← ihr (by omega) (by omega)]
    simp only [pmf_norm]
    refine congrArg (ProbComp.eval _).bind (funext fun q0 => ?_)
    refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
    have hn : m + 1 + r = m + (r + 1) := by omega
    rw [choose_cast_eq crs setupWire hintWire strat hn h h' qs]
    refine congrArg (ProbComp.eval _).bind (funext fun w => ?_)
    exact congrArg PMF.pure (snoc_cast_eq hn qs w)

/-- List-indexed word-level adaptive suffix runner for a stateless query sampler
`qWordSamp κ crsWord idx`. -/
@[expose] def runStatelessSuffixList {ι : Type}
    (qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool))
    (fs : List (ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι))
    (κ : ℕ) (crsWord setupWire hintWire : List Bool) (hist : List (List Bool)) :
    ProbComp (List (List Bool)) :=
  match fs with
  | [] => pure hist
  | f :: rest => do
      let qW ← qWordSamp κ crsWord (f (κ, crsWord, setupWire, hintWire, hist))
      runStatelessSuffixList qWordSamp rest κ crsWord setupWire hintWire (hist ++ [qW])

/-- Uniform strict-PPT realizability of `runStatelessSuffixList` when `qWordSamp` is PPT and every
step function in `fs` is polynomial-time on `encAdaptiveInput`. -/
theorem isPPT_runStatelessSuffixList {ι : Type} {encIdx : ι ↪ List Bool}
    {qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool)}
    (hqPPT : IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => qWordSamp p.1 p.2.1 p.2.2))
    (fs : List (ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι))
    (hfs : ∀ f ∈ fs, ComputableInPolyTime f encAdaptiveInput encIdx) :
    IsPPTOn encAdaptiveInput (encList encBits)
      (fun p => runStatelessSuffixList qWordSamp fs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  induction fs with
  | nil =>
    unfold encAdaptiveInput
    simp only [runStatelessSuffixList]
    realize_ppt
  | cons f rest ih =>
    have hf := hfs f List.mem_cons_self
    have hrest := ih fun g hg => hfs g (List.mem_cons_of_mem f hg)
    have harg : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List (List Bool) =>
          (p.1, p.2.1, f p))
        encAdaptiveInput (encProd encUnary (encProd encBits encIdx)) := by
      have h1 : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool × List Bool × List (List Bool) => p.1)
          encAdaptiveInput encUnary := by
        unfold encAdaptiveInput
        realize_ppt
      have h2 : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool × List Bool × List (List Bool) => p.2.1)
          encAdaptiveInput encBits := by
        unfold encAdaptiveInput
        realize_ppt
      exact h1.prod (h2.prod hf)
    have hstep := hqPPT.preprocess harg
    have hrec : IsPPTOn (encProd encAdaptiveInput encBits) (encList encBits)
        (fun x => runStatelessSuffixList qWordSamp rest x.1.1 x.1.2.1 x.1.2.2.1
          x.1.2.2.2.1 (x.1.2.2.2.2 ++ [x.2])) := by
      refine hrest.preprocess
        (prepare := fun x : (ℕ × List Bool × List Bool × List Bool × List (List Bool)) ×
            List Bool =>
          (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2 ++ [x.2])) ?_
      unfold encAdaptiveInput
      realize_ppt
    simpa only [runStatelessSuffixList] using hstep.bind_with hrec

/-- Distributional equivalence between `runStatelessSuffixList` and `List.ofFn <$>
runStatelessSuffix`. -/
theorem eval_runStatelessSuffixList_eq_ofFn {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    {crs : P.CRS κ} {crsWord setupWire hintWire : List Bool}
    {strat : AdaptiveQueryStrategy P κ Q}
    {qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool)}
    {qLaw : ι → ProbComp (List Bool)}
    (hqEq : ∀ i, ProbComp.eval (qWordSamp κ crsWord i) = ProbComp.eval (qLaw i))
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι}
    (hfs : ∀ k (hist : Fin k.val → List Bool),
      fs k (κ, crsWord, setupWire, hintWire, List.ofFn hist) =
        strat.choose k crs setupWire hintWire hist)
    (m rem : ℕ) (hle : m + rem ≤ Q) (hist : Fin m → List Bool) :
    ProbComp.eval (runStatelessSuffixList qWordSamp
        (List.ofFn fun r : Fin rem => fs ⟨m + r.val, by omega⟩)
        κ crsWord setupWire hintWire (List.ofFn hist)) =
      (ProbComp.eval (runStatelessSuffix crs setupWire hintWire strat qLaw m rem hle hist)).map
        List.ofFn := by
  induction rem generalizing m with
  | zero =>
    simp only [List.ofFn_zero, runStatelessSuffixList, runStatelessSuffix, pmf_norm]
  | succ rem ih =>
    have h1 : (List.ofFn fun r : Fin (rem + 1) => fs ⟨m + r.val, by omega⟩) =
        fs ⟨m, by omega⟩ :: List.ofFn fun r : Fin rem => fs ⟨(m + 1) + r.val, by omega⟩ := by
      rw [List.ofFn_succ]
      congr 1
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.getElem_ofFn, Fin.val_succ]
      congr 2
      omega
    rw [h1]
    simp only [runStatelessSuffixList, hfs ⟨m, by omega⟩ hist, pmf_norm, hqEq]
    rw [← eval_runStatelessSuffix_cons crs setupWire hintWire strat qLaw m rem (by omega) hle hist]
    simp only [pmf_norm]
    refine congrArg (ProbComp.eval _).bind (funext fun qW => ?_)
    have hsnoc : List.ofFn hist ++ [qW] = List.ofFn (Fin.snoc hist qW) := by
      simp only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsnoc, ih (m + 1) (by omega) (Fin.snoc hist qW)]
    refine congrArg (PMF.map · _) (funext fun qs => ?_)
    exact List.ofFn_congr (by omega) qs

/-- Distributional equivalence between `runStatelessSuffixList` and `List.ofFn` cast to `Q`
after `runStatelessSuffix`. -/
theorem eval_runStatelessSuffixList_eq_ofFn_cast {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    {crs : P.CRS κ} {crsWord setupWire hintWire : List Bool}
    {strat : AdaptiveQueryStrategy P κ Q}
    {qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool)}
    {qLaw : ι → ProbComp (List Bool)}
    (hqEq : ∀ i, ProbComp.eval (qWordSamp κ crsWord i) = ProbComp.eval (qLaw i))
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι}
    (hfs : ∀ k (hist : Fin k.val → List Bool),
      fs k (κ, crsWord, setupWire, hintWire, List.ofFn hist) =
        strat.choose k crs setupWire hintWire hist)
    (m rem : ℕ) (hQeq : m + rem = Q) (hist : Fin m → List Bool) :
    ProbComp.eval (runStatelessSuffixList qWordSamp
        (List.ofFn fun r : Fin rem => fs ⟨m + r.val, by omega⟩)
        κ crsWord setupWire hintWire (List.ofFn hist)) =
      (ProbComp.eval (runStatelessSuffix crs setupWire hintWire strat qLaw m rem hQeq.le hist)).map
        (fun qs => List.ofFn fun k : Fin Q => qs (Fin.cast hQeq.symm k)) := by
  rw [eval_runStatelessSuffixList_eq_ofFn hqEq hfs m rem hQeq.le hist]
  refine congrArg (PMF.map · _) (funext fun qs => ?_)
  exact List.ofFn_congr hQeq qs

/-- `OracleComp.replicate k p₁` matches `List.ofFn <$> runIdealLoop p₂ k` whenever `p₁` and `p₂`
have the same law. -/
theorem eval_replicate_eq_ofFn_runIdealLoop_of_eq {p₁ p₂ : ProbComp (List Bool)}
    (hp : ProbComp.eval p₁ = ProbComp.eval p₂) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k p₁) =
      (ProbComp.eval (runIdealLoop p₂ k)).map List.ofFn := by
  induction k with
  | zero => simp [OracleComp.replicate_zero, runIdealLoop, pmf_norm]
  | succ k ih =>
    rw [OracleComp.replicate_snoc, ProbComp.eval_bind, ih, PMF.bind_map]
    simp only [runIdealLoop, hp, pmf_norm, PMF.map, List.ofFn_succ_last, Fin.snoc_castSucc,
      Fin.snoc_last]

/-- `OracleComp.replicate k p` matches `List.ofFn <$> runIdealLoop p k`. -/
theorem eval_replicate_eq_ofFn_runIdealLoop (p : ProbComp (List Bool)) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k p) =
      (ProbComp.eval (runIdealLoop p k)).map List.ofFn :=
  eval_replicate_eq_ofFn_runIdealLoop_of_eq rfl k

end OfflineOnlineCPIR

/-! ### 2. Embedding `SingleServerCPIR` into `OfflineOnlineCPIR` -/

namespace SingleServerCPIR

variable {ι β : Type}

/-- Embed any stateless one-round `SingleServerCPIR` protocol into `OfflineOnlineCPIR` with
`CRS = Unit`, zero setup upload, and zero offline hint. -/
@[expose] def toOfflineOnline (P : SingleServerCPIR ι β) : OfflineOnlineCPIR ι β where
  CRS := fun _ => Unit
  ClientSetupState := fun _ => Unit
  ServerState := fun _ => Unit
  ClientState := fun _ => Unit
  QueryState := fun _ => List Bool
  sampleCRS := fun _ => pure ()
  clientSetup := fun _ _ => pure ((), [])
  serverPreprocess := fun _ _ _ _ => ((), [])
  clientInit := fun _ _ _ _ => ()
  query := fun κ _ i => do
    let (st, q) ← P.query κ i
    return ((), st, q)
  answer := fun κ D _ q => ((), P.answer κ D q)
  reconstruct := fun κ i _ st a => P.reconstruct κ i st a

private theorem mem_support_runTrace_toOfflineOnline_iff {P : SingleServerCPIR ι β} {κ Q : ℕ}
    {D : ι → β} {is : Fin Q → ι} {tr : ExecutionTrace P.toOfflineOnline κ Q} :
    tr ∈ (ProbComp.eval (P.toOfflineOnline.runTrace κ D Q is)).support ↔
      ∃ st ∈ (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] [] () ()
        (.ofStatic is) Q le_rfl)).support,
        tr = ⟨(), [], [], st.queryWires, st.answerWires, st.outputs⟩ := by
  have hrun : ProbComp.eval (P.toOfflineOnline.runTrace κ D Q is) =
      (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] [] () ()
        (.ofStatic is) Q le_rfl)).map
        (fun st => ⟨(), [], [], st.queryWires, st.answerWires, st.outputs⟩) := by
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace,
      toOfflineOnline, pmf_norm]
    rfl
  rw [hrun, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨st, hst, rfl⟩
    exact ⟨st, hst, rfl⟩
  · rintro ⟨st, hst, rfl⟩
    exact ⟨st, hst, rfl⟩

/-- `P.toOfflineOnline` sends zero setup upload bits. -/
theorem hasSetupUploadBound_toOfflineOnline (P : SingleServerCPIR ι β) :
    P.toOfflineOnline.HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [toOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `P.toOfflineOnline` sends zero offline hint bits. -/
theorem hasHintBound_toOfflineOnline (P : SingleServerCPIR ι β) :
    P.toOfflineOnline.HasHintBound 0 := by
  intro κ D crs cst0 setupWire _ _
  simp [toOfflineOnline]

private theorem toOfflineOnline_wireBounds_aux {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (κ : ℕ) (D : ι → β) (Q : ℕ) (is : Fin Q → ι) :
    ∀ k (hk : k ≤ Q) (st : LoopState P.toOfflineOnline κ k),
      st ∈ (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] [] () ()
        (.ofStatic is) k hk)).support →
      ∀ j : Fin k, (st.queryWires j).length + (st.answerWires j).length ≤ B κ := by
  intro k hk st hst
  induction k with
  | zero =>
    intro j
    exact Fin.elim0 j
  | succ k ih =>
    simp only [OfflineOnlineCPIR.runAdaptiveLoop] at hst
    supp_cases hst with ⟨prev, hprev, r, hr, rfl⟩
    simp only [toOfflineOnline] at hr
    supp_cases hr with ⟨rq, hrq, hreq⟩
    rcases rq with ⟨qst, qW⟩
    rcases hreq with rfl
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [Fin.snoc_last, toOfflineOnline] using hB κ D (is ⟨k, hk⟩) qst qW hrq
    · simpa [Fin.snoc_castSucc] using ih (Nat.le_of_succ_le hk) prev hprev j'

/-- `P.toOfflineOnline` inherits per-query upload bound `B` from `P.HasCommBound B`. -/
theorem hasUploadBound_toOfflineOnline {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (Q : ℕ) : P.toOfflineOnline.HasUploadBound Q B := by
  intro κ D is tr htr k
  obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
  exact Nat.le_trans (Nat.le_add_right _ _)
    (toOfflineOnline_wireBounds_aux hB κ D Q is Q le_rfl st hst k)

/-- `P.toOfflineOnline` inherits per-query download bound `B` from `P.HasCommBound B`. -/
theorem hasDownloadBound_toOfflineOnline {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (Q : ℕ) : P.toOfflineOnline.HasDownloadBound Q B := by
  intro κ D is tr htr k
  obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
  exact Nat.le_trans (Nat.le_add_left _ _)
    (toOfflineOnline_wireBounds_aux hB κ D Q is Q le_rfl st hst k)

/-- Exact total wire bound `Q * B κ` for `P.toOfflineOnline` from `P.HasCommBound B`. -/
theorem totalComm_le_of_hasCommBound_toOfflineOnline {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (κ : ℕ) (D : ι → β) (Q : ℕ) (is : Fin Q → ι)
    (tr : ExecutionTrace P.toOfflineOnline κ Q)
    (htr : tr ∈ (ProbComp.eval (P.toOfflineOnline.runTrace κ D Q is)).support) :
    tr.totalComm ≤ Q * B κ := by
  obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
  have hsum :
      ∑ k : Fin Q, ((st.queryWires k).length + (st.answerWires k).length) ≤ Q * B κ := by
    calc ∑ k : Fin Q, ((st.queryWires k).length + (st.answerWires k).length)
        ≤ ∑ _k : Fin Q, B κ :=
          Finset.sum_le_sum fun k _ => toOfflineOnline_wireBounds_aux hB κ D Q is Q le_rfl st hst k
      _ = Q * B κ := by simp
  simpa only [ExecutionTrace.totalComm, List.length_nil, zero_add] using hsum

private theorem eval_runSingle_toOfflineOnline (P : SingleServerCPIR ι β) (κ : ℕ)
    (D : ι → β) (i : ι) :
    ProbComp.eval (P.toOfflineOnline.runSingle κ D i) = ProbComp.eval (P.run κ D i) := by
  simp only [OfflineOnlineCPIR.runSingle, OfflineOnlineCPIR.runQueries,
    OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace,
    OfflineOnlineCPIR.runAdaptiveLoop, AdaptiveQueryStrategy.ofStatic,
    toOfflineOnline, SingleServerCPIR.run_eq, pmf_norm]
  refine congrArg (ProbComp.eval _).bind (funext fun r => ?_)
  exact congrArg PMF.pure (Fin.snoc_last (α := fun _ => β) _ Fin.elim0)

/-- Exact correctness equivalence between `P.toOfflineOnline.IsCorrect` and `P.IsCorrect`. -/
theorem isCorrect_toOfflineOnline_iff (P : SingleServerCPIR ι β) :
    P.toOfflineOnline.IsCorrect ↔ P.IsCorrect := by
  constructor
  · intro h κ D i
    have h1 := congrArg (PMF.map fun f : Fin 1 → β => f 0) (h 1 κ D (fun _ => i))
    have hrun : (ProbComp.eval (P.toOfflineOnline.runQueries κ D 1 (fun _ => i))).map
        (fun f => f 0) = ProbComp.eval (P.run κ D i) := by
      rw [← eval_runSingle_toOfflineOnline P κ D i]
      simp only [OfflineOnlineCPIR.runSingle, pmf_norm]
    simpa only [hrun, PMF.pure_map] using h1
  · intro h Q
    rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
    intro κ D is tr htr
    obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
    refine funext fun j => (OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
      (fun _ _ _ => True) trivial (fun k hk _ _ _ _ _ qst qW hq => ?_) Q le_rfl st hst).2 j
    simp only [toOfflineOnline, AdaptiveQueryStrategy.ofStatic] at hq ⊢
    supp_cases hq with ⟨⟨qst', qW'⟩, hrq, hreq⟩
    cases hreq
    refine ⟨trivial, ?_⟩
    have hmem : P.reconstruct κ (is ⟨k, hk⟩) qst' (P.answer κ D qW') ∈
        (ProbComp.eval (P.run κ D (is ⟨k, hk⟩))).support := by
      rw [SingleServerCPIR.run_eq, ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨(qst', qW'), hrq, by simp⟩
    simpa [h κ D (is ⟨k, hk⟩)] using hmem

private theorem toOfflineOnline_stateless (P : SingleServerCPIR ι β) (κ : ℕ) :
    ∀ (crs : P.toOfflineOnline.CRS κ) (cst0 : P.toOfflineOnline.ClientSetupState κ)
      (_setupWire hintWire : List Bool) (i : ι),
      let cst := P.toOfflineOnline.clientInit κ cst0 crs hintWire
      (ProbComp.eval (P.toOfflineOnline.query κ cst i)).map (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (P.serverQuery κ i)).map (fun qW => (cst, qW)) := by
  intro crs cst0 setupWire hintWire i
  simp [toOfflineOnline, SingleServerCPIR.serverQuery_eq, pmf_norm]

/-- Concrete `Q`-query adaptive privacy bound for `P.toOfflineOnline` relative to any reference
index `iRef : ι`, obtained directly from `stateless_multiQueryAdvantage_le`. -/
theorem toOfflineOnline_multiQueryAdvantage_le (P : SingleServerCPIR ι β)
    (κ : ℕ) (D : ι → β) (Q : ℕ) (iRef : ι)
    (strat₀ strat₁ : AdaptiveQueryStrategy P.toOfflineOnline κ Q)
    (Adv : ServerView P.toOfflineOnline κ Q → ProbComp Bool) :
    P.toOfflineOnline.multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        Game.advantage
          (P.toOfflineOnline.hybridStepGame κ D Q strat₀ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t false)
          (P.toOfflineOnline.hybridStepGame κ D Q strat₀ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t true)) +
      (∑ t : Fin Q,
        Game.advantage
          (P.toOfflineOnline.hybridStepGame κ D Q strat₁ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t false)
          (P.toOfflineOnline.hybridStepGame κ D Q strat₁ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t true)) :=
  OfflineOnlineCPIR.stateless_multiQueryAdvantage_le (toOfflineOnline_stateless P κ)

/-! #### Asymptotic Multi-Query Adaptive Lifting for `SingleServerCPIR.toOfflineOnline` -/

private def stepChosenIndexAdversary {P : SingleServerCPIR ι β} {Q : ℕ}
    (iRef : ι) (fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι)
    (t : Fin Q) (Adv : Crypto.Distinguisher) : ChosenIndexAdversary ι where
  choose κ := do
    let hist ← OracleComp.replicate t.val (P.serverQuery κ iRef)
    return ((fs t (κ, encUnit (), [], [], hist), iRef), encList encBits hist)
  guess κ st q_t := do
    let hist := (Decoder.list Decoder.bits).decode st
    let tailFs := List.ofFn fun r : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + r.val, by omega⟩
    let qs ← OfflineOnlineCPIR.runStatelessSuffixList (fun κ _ idx => P.serverQuery κ idx)
      tailFs κ (encUnit ()) [] [] (hist ++ [q_t])
    Adv κ (OfflineOnlineCPIR.encServerViewWords (encUnit (), [], [], qs))

private theorem isPPT_stepChosenIndexAdversary {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    {Q : ℕ}
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => P.serverQuery p.1 p.2))
    (iRef : ι) {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → ι}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin Q) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    (stepChosenIndexAdversary (P := P) iRef fs t Adv).IsPPT encIdx := by
  have hqRef : IsPPTOn encUnary encBits (fun κ => P.serverQuery κ iRef) :=
    hQueryPPT.preprocess (.prod (by realize_ppt) (.const iRef))
  have hfst : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => fs t (p.1, encUnit (), [], [], p.2))
      (encProd encUnary (encList encBits)) encIdx := by
    refine (hfs t).comp ?_
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  have hchoose : IsPPTOn encUnary (Encryption.encChoiceOut encIdx)
      (stepChosenIndexAdversary (P := P) iRef fs t Adv).choose := by
    unfold Encryption.encChoiceOut stepChosenIndexAdversary
    simpa only [bind_pure_comp] using (hqRef.replicate (.const t.val)).map_with
      ((hfst.prod (.const iRef)).prod (ComputableInPolyTime.snd _ _).encoding_comp)
  have hqWrap : IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => P.serverQuery p.1 p.2.2) :=
    hQueryPPT.preprocess ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := fun κ _ idx => P.serverQuery κ idx) hqWrap
    (List.ofFn fun r : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + r.val, by omega⟩) fun f hf => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hf
      exact hfs _
  have hdec := (Decoder.list Decoder.bits).computableInPolyTime
  have hguess : IsPPTOn Encryption.encGuessInput encBool
      (fun ⟨κ, st, q_t⟩ => (stepChosenIndexAdversary (P := P) iRef fs t Adv).guess κ st q_t) := by
    unfold Encryption.encGuessInput stepChosenIndexAdversary
    dsimp only
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (p.1, encUnit (), ([] : List Bool), ([] : List Bool),
            (Decoder.list Decoder.bits).decode p.2.1 ++ [p.2.2]))
        (encProd encUnary (encProd encBits encBits)) OfflineOnlineCPIR.encAdaptiveInput := by
      unfold OfflineOnlineCPIR.encAdaptiveInput
      realize_ppt
    refine (htail.preprocess hprep).bind_with (hAdv.on.preprocess
      (prepare := fun pair : (ℕ × List Bool × List Bool) × List (List Bool) =>
        (pair.1.1, OfflineOnlineCPIR.encServerViewWords (encUnit (), [], [], pair.2))) ?_)
    unfold OfflineOnlineCPIR.encServerViewWords
    realize_ppt
  exact ⟨hchoose, hguess⟩

private theorem isMultiQueryCompPrivate_toOfflineOnline_of_chosenIndex_step
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool} {Q : ℕ}
    (hPriv : P.IsChosenIndexPrivate encIdx)
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => P.serverQuery p.1 p.2))
    (iRef : ι) (D : ι → β) (strat : ∀ κ, AdaptiveQueryStrategy P.toOfflineOnline κ Q)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun _ => encUnit) encIdx strat)
    (t : Fin Q) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    Negligible (fun κ =>
      Game.advantage
        (P.toOfflineOnline.hybridStepGame κ D Q (strat κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (P := P.toOfflineOnline) (fun _ => encUnit) v)) t false)
        (P.toOfflineOnline.hybridStepGame κ D Q (strat κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (P := P.toOfflineOnline) (fun _ => encUnit) v)) t true)) := by
  choose fs hfs_pt hfs_eq using hstrat
  let A := stepChosenIndexAdversary (P := P) iRef fs t Adv
  have hA : A.IsPPT encIdx := isPPT_stepChosenIndexAdversary hQueryPPT iRef hfs_pt t hAdv
  have hEq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (P.chosenIndexGame A bit κ) =
        P.toOfflineOnline.hybridStepGame κ D Q (strat κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (P := P.toOfflineOnline) (fun _ => encUnit) v)) t bit := by
    let u : P.toOfflineOnline.CRS κ := ()
    have hQeq : t.val + 1 + (Q - (t.val + 1)) = Q := by omega
    have htail (hist : Fin t.val → List Bool) (q_t : List Bool) :
        (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffixList
            (fun κ _ idx => P.serverQuery κ idx)
            (List.ofFn fun r : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + r.val, by omega⟩)
            κ (encUnit ()) [] [] (List.ofFn hist ++ [q_t]))).bind
          (fun a => ProbComp.eval (Adv κ (OfflineOnlineCPIR.encServerViewWords
            (encUnit (), [], [], a)))) =
        (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix (P := P.toOfflineOnline)
            u [] [] (strat κ) (P.serverQuery κ) (t.val + 1) (Q - (t.val + 1))
            hQeq.le (Fin.snoc hist q_t))).bind
          (fun qs => ProbComp.eval (Adv κ (OfflineOnlineCPIR.encServerViewWords
            (encUnit u, [], [], List.ofFn fun k => qs (Fin.cast hQeq.symm k))))) := by
      have hsnoc : List.ofFn hist ++ [q_t] = List.ofFn (Fin.snoc hist q_t) := by
        simp only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsnoc, OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn_cast
        (qWordSamp := fun κ _ idx => P.serverQuery κ idx) (crsWord := encUnit ())
        (fun _ => rfl) (fun k h => hfs_eq k κ u [] [] h) (t.val + 1) (Q - (t.val + 1)) hQeq _,
        PMF.bind_map]
      rfl
    cases bit
    · simp only [SingleServerCPIR.chosenIndexGame_eq, A, stepChosenIndexAdversary,
        OfflineOnlineCPIR.hybridStepGame, SingleServerCPIR.toOfflineOnline,
        OfflineOnlineCPIR.encodeMultiQueryServerView, Bool.false_eq_true, ↓reduceIte, pmf_norm,
        OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop, Decoder.decode_enc]
      refine congrArg (ProbComp.eval _).bind (funext fun hist => ?_)
      rw [show fs t (κ, encUnit (), [], [], List.ofFn hist) =
          (strat κ).choose t u [] [] hist from hfs_eq t κ u [] [] hist]
      exact congrArg (ProbComp.eval _).bind (funext (htail hist))
    · simp only [SingleServerCPIR.chosenIndexGame_eq, A, stepChosenIndexAdversary,
        OfflineOnlineCPIR.hybridStepGame, SingleServerCPIR.toOfflineOnline,
        OfflineOnlineCPIR.encodeMultiQueryServerView, ↓reduceIte, pmf_norm,
        OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop, Decoder.decode_enc]
      exact congrArg (ProbComp.eval _).bind (funext fun hist =>
        congrArg (ProbComp.eval _).bind (funext (htail hist)))
  simpa only [hEq false, hEq true] using hPriv A hA

/-- Lifting step: for any `SingleServerCPIR` protocol satisfying
`SingleServerCPIR.IsChosenIndexPrivate` whose `serverQuery` is PPT, `P.toOfflineOnline` satisfies
`IsMultiQueryCompPrivate` for every database `D` and query count `Q`. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_of_isChosenIndexPrivate
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsChosenIndexPrivate encIdx)
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => Prod.snd <$> P.query p.1 p.2))
    (D : ι → β) (Q : ℕ) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D Q := by
  have hQueryPPT' : IsPPTOn (encProd encUnary encIdx) encBits (fun p => P.serverQuery p.1 p.2) := by
    simpa only [SingleServerCPIR.serverQuery_eq] using hQueryPPT
  intro strat₀ strat₁ h0 h1 Adv hAdv
  cases Q with
  | zero =>
    have hEq (κ : ℕ) : P.toOfflineOnline.multiQueryServerView κ D 0 (strat₀ κ) =
        P.toOfflineOnline.multiQueryServerView κ D 0 (strat₁ κ) := by
      simp only [OfflineOnlineCPIR.multiQueryServerView, OfflineOnlineCPIR.runAdaptiveTrace,
        OfflineOnlineCPIR.runAdaptiveLoop]
    simpa only [hEq] using Game.Indistinguishable.refl
      (fun Adv κ => distinguishingGame ((ProbComp.eval
        (P.toOfflineOnline.multiQueryServerView κ D 0 (strat₁ κ))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ))
      (IsPPT encBool) Adv hAdv
  | succ Q =>
    let iRef : ι := (strat₀ 0).choose ⟨0, Nat.zero_lt_succ Q⟩ () [] [] Fin.elim0
    let encV (κ : ℕ) := OfflineOnlineCPIR.encodeMultiQueryServerView (P := P.toOfflineOnline)
      (κ := κ) (Q := Q + 1) (fun _ => encUnit)
    let stepAdv (st : ∀ κ, AdaptiveQueryStrategy P.toOfflineOnline κ (Q + 1)) (t : Fin (Q + 1))
        (κ : ℕ) : ℝ≥0 := Game.advantage
      (P.toOfflineOnline.hybridStepGame κ D (Q + 1) (st κ) (fun _ => P.serverQuery κ)
        (fun _ => P.serverQuery κ iRef) (fun v => Adv κ (encV κ v)) t false)
      (P.toOfflineOnline.hybridStepGame κ D (Q + 1) (st κ) (fun _ => P.serverQuery κ)
        (fun _ => P.serverQuery κ iRef) (fun v => Adv κ (encV κ v)) t true)
    have hbound (κ : ℕ) : Game.advantage
        (distinguishingGame ((ProbComp.eval
          (P.toOfflineOnline.multiQueryServerView κ D (Q + 1) (strat₀ κ))).map (encV κ)) (Adv κ))
        (distinguishingGame ((ProbComp.eval
          (P.toOfflineOnline.multiQueryServerView κ D (Q + 1) (strat₁ κ))).map (encV κ)) (Adv κ)) ≤
        (∑ t : Fin (Q + 1), stepAdv strat₀ t κ) + (∑ t : Fin (Q + 1), stepAdv strat₁ t κ) := by
      simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
        Function.comp_def]
      exact toOfflineOnline_multiQueryAdvantage_le P κ D (Q + 1) iRef (strat₀ κ) (strat₁ κ)
        (fun v => Adv κ (encV κ v))
    have hsum (st : ∀ κ, AdaptiveQueryStrategy P.toOfflineOnline κ (Q + 1))
        (hst : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime (fun _ => encUnit) encIdx st) :
        Negligible (fun κ => ∑ t : Fin (Q + 1), stepAdv st t κ) := by
      rw [← Finset.sum_fn]
      exact Negligible.sum Finset.univ fun t _ =>
        isMultiQueryCompPrivate_toOfflineOnline_of_chosenIndex_step hPriv hQueryPPT' iRef D st
          hst t Adv hAdv
    exact negligible_of_le ((hsum strat₀ h0).add (hsum strat₁ h1)) hbound

/-- Lifting step: on any finite index type `ι`, static `SingleServerCPIR.IsCompPrivate` together
with a PPT server-query sampler implies `P.toOfflineOnline.IsMultiQueryCompPrivate` for every
database `D` and query count `Q`. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_of_isCompPrivate [Finite ι]
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsCompPrivate)
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => Prod.snd <$> P.query p.1 p.2))
    (D : ι → β) (Q : ℕ) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D Q :=
  toOfflineOnline_isMultiQueryCompPrivate_of_isChosenIndexPrivate
    (isChosenIndexPrivate_of_isCompPrivate_of_finite encIdx hPriv) hQueryPPT D Q

/-- Single-query (`Q = 1`) lifting step: `SingleServerCPIR.IsChosenIndexPrivate` implies `1`-query
`IsMultiQueryCompPrivate` of `P.toOfflineOnline` without requiring a PPT server-query sampler. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_one_of_isChosenIndexPrivate
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsChosenIndexPrivate encIdx) (D : ι → β) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D 1 := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  obtain ⟨f₀, hf₀, heq₀⟩ := h0 0
  obtain ⟨f₁, hf₁, heq₁⟩ := h1 0
  let A : ChosenIndexAdversary ι :=
    { choose := fun κ =>
        pure ((f₀ (κ, encUnit (), [], [], []), f₁ (κ, encUnit (), [], [], [])), [])
      guess := fun κ _ q =>
        Adv κ (OfflineOnlineCPIR.encServerViewWords (encUnit (), [], [], [q])) }
  have hA : A.IsPPT encIdx := by
    have harg : ComputableInPolyTime
        (fun κ : ℕ => (κ, encUnit (), ([] : List Bool), ([] : List Bool), ([] : List (List Bool))))
        encUnary OfflineOnlineCPIR.encAdaptiveInput := by
      unfold OfflineOnlineCPIR.encAdaptiveInput
      realize_ppt
    refine ⟨?_, ?_⟩
    · unfold Encryption.encChoiceOut
      exact (((hf₀.comp harg).prod (hf₁.comp harg)).prod
        (ComputableInPolyTime.const [])).isPPTOn
    · unfold Encryption.encGuessInput
      refine hAdv.on.preprocess (prepare := fun p : ℕ × List Bool × List Bool =>
        (p.1, OfflineOnlineCPIR.encServerViewWords (encUnit (), [], [], [p.2.2]))) ?_
      unfold OfflineOnlineCPIR.encServerViewWords
      realize_ppt
  have hEq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (P.chosenIndexGame A bit κ) =
        distinguishingGame
          ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 1
            (if bit then strat₁ κ else strat₀ κ))).map
            (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView_of_stateless (toOfflineOnline_stateless P κ)]
    let u : P.toOfflineOnline.CRS κ := ()
    have h0eq : f₀ (κ, encUnit (), [], [], []) =
        (strat₀ κ).choose ⟨0, Nat.zero_lt_one⟩ u [] [] Fin.elim0 := by
      have h := heq₀ κ u [] [] Fin.elim0
      rw [List.ofFn_zero] at h
      exact h
    have h1eq : f₁ (κ, encUnit (), [], [], []) =
        (strat₁ κ).choose ⟨0, Nat.zero_lt_one⟩ u [] [] Fin.elim0 := by
      have h := heq₁ κ u [] [] Fin.elim0
      rw [List.ofFn_zero] at h
      exact h
    cases bit <;>
      simp only [SingleServerCPIR.chosenIndexGame_eq, A, distinguishingGame_eq_bind,
        SingleServerCPIR.toOfflineOnline, OfflineOnlineCPIR.runStatelessLoop,
        OfflineOnlineCPIR.encodeMultiQueryServerView, Bool.false_eq_true, ↓reduceIte, pmf_norm,
        h0eq, h1eq, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_zero,
        List.nil_append]
    all_goals rfl
  simpa only [hEq false, hEq true, Bool.false_eq_true, ↓reduceIte] using hPriv A hA

/-- Single-query (`Q = 1`) compatibility step on finite index types:
`SingleServerCPIR.IsCompPrivate` implies `1`-query `IsMultiQueryCompPrivate` of `P.toOfflineOnline`
without requiring a PPT server-query sampler. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_one_of_isCompPrivate [Finite ι]
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsCompPrivate) (D : ι → β) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D 1 :=
  toOfflineOnline_isMultiQueryCompPrivate_one_of_isChosenIndexPrivate
    (isChosenIndexPrivate_of_isCompPrivate_of_finite encIdx hPriv) D

/-- Converse compatibility: `1`-query `IsMultiQueryCompPrivate` of `P.toOfflineOnline` recovers
static pairwise `SingleServerCPIR.IsCompPrivate` for `P`. -/
theorem isCompPrivate_of_toOfflineOnline_isMultiQueryCompPrivate_one
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool} {D : ι → β}
    (hPriv : P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D 1) :
    P.IsCompPrivate := by
  intro i₀ i₁ Adv hAdv
  have h1 := hPriv (fun _ => .ofStatic fun _ => i₀) (fun _ => .ofStatic fun _ => i₁)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
  let dec := Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  let Adv' : Crypto.Distinguisher := fun κ w => Adv κ ((dec.decode w).2.2.2.headD [])
  have hdec := dec.computableInPolyTime
  have hAdv' : IsPPT encBool Adv' := by
    dsimp only [Adv']
    have hprep : ComputableInPolyTime
        (fun x : ℕ × List Bool => (x.1, (dec.decode x.2).2.2.2.headD []))
        (encProd encUnary encBits) (encProd encUnary encBits) := by
      realize_ppt
    exact hAdv.on.preprocess hprep
  have hEq (i : ι) (κ : ℕ) :
      distinguishingGame
          ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 1
            (.ofStatic fun _ => i))).map
            (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv' κ) =
        distinguishingGame (ProbComp.eval (P.serverQuery κ i)) (Adv κ) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv', dec, OfflineOnlineCPIR.runQueryLoop,
      SingleServerCPIR.toOfflineOnline, SingleServerCPIR.serverQuery_eq,
      OfflineOnlineCPIR.encodeMultiQueryServerView, OfflineOnlineCPIR.encServerViewWords,
      AdaptiveQueryStrategy.ofStatic, pmf_norm, List.ofFn_succ_last,
      Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_zero, List.nil_append, Decoder.decode_enc,
      List.headD_cons]
  simpa only [hEq i₀, hEq i₁] using h1 Adv' hAdv'

end SingleServerCPIR

end Cslib.Crypto.Protocols.PIR.Computational
