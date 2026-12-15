/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Security, Asymptotic Recovery, and Separations for DCF and DIF

Packages the fixed-depth, fixed-width PRG hybrid bounds of
`CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy` into concrete `(WithinDistinguisherControl, ε)`
indistinguishability theorems, concrete-to-asymptotic recovery via
`Cslib.Crypto.indistinguishable_of_controlWithin`, and explicit sharpness / impossibility witnesses
across both the depth-`0` (`lam < m`) prefix regime and `d ≥ 1` key generation:

* **Finite-control reduction lifts (`exists_withinDistinguisherControl_dcfHop`,
  `exists_withinDistinguisherControl_difHops`):** lift any `ControlProfile` budget `B` on target
  distinguisher `D` through every `dcfHopReduction` (and DIF `difRealPost`/`difIdealPost` wrapper)
  with fixed reduction overheads `(kGlue, sGlue, c, p)` independent of `lam`, hop index `j < d`,
  `B`, and `D`, via `ControlTime.samplePrepareControlProfile`.
* **Concrete single-key security (`dcf_singleKey_indistinguishableWithin`,
  `dcf_keys_indistinguishableWithin`, `dif_singleKey_indistinguishableWithin`,
  `dif_keys_indistinguishableWithin`):** derive `O(d · ε_PRG)` concrete advantage bounds against
  `WithinDistinguisherControl` from any concrete single-challenge PRG bound
  `(WithinDistinguisherControl, εPRG)` on `G : {0,1}^lam → {0,1}^{2 * lam + 2 * m + 2}` (plus
  `+ (if d = 0 ∧ lam < m then 1 else 0)` in the degenerate depth-`0` regime).
* **Asymptotic recovery (`*_indistinguishable_of_controlWithin`):** lift negligible finite-control
  PRG advantage directly to uniform strict-PPT `ComputationallyIndistinguishable` bounds via
  `Cslib.Crypto.indistinguishable_of_controlWithin`.
* **Sharpness and separation witnesses:**
  - `dcf_singleKey_depthZero_advantage_eq` / `not_dcf_singleKey_indistinguishableWithin_depthZero`:
    when `d = 0` and `lam = 0`, a uniform PPT distinguisher achieves exact advantage `1 - 2 ^ (-m)`
    for every generator `G`, proving the `d = 0 ∧ lam < m` boundary cannot be dropped to `0`.
  - `dcf_singleKey_zeroGen_advantage_eq` / `not_dcf_singleKey_indistinguishableWithin_zeroGen` /
    `not_dcf_singleKey_computationallyIndistinguishable_zeroGen`: against the zero generator
    `dcfZeroGen m`, a uniform PPT distinguisher breaks `d ≥ 1` DCF keys with advantage
    `1 - 2 ^ (-lam)`.
  - `dcf_singleKey_statistical_advantage_ge` /
    `not_dcf_singleKey_statisticallyIndistinguishableWithin`: for *every* deterministic generator
    `G : List Bool → List Bool` (even a true PRG) and every depth `d + 1` (for `d : ℕ`), an
    unbounded distinguisher achieves advantage at least
    `1 - 2 ^ (-(d * lam + (d + 1) * m + 2 * d + m + 2)) ≥ 3 / 4`, refuting statistical
    `IndistinguishableWithin` bounds and showing that finite-control / computational restrictions on
    `Within` are strictly necessary.

## Scope and honest caveats

* Like `CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy`, all positive and negative bounds here fix
  the domain depth `d`, output bit-width `m`, and target parameters outside the security parameter
  `lam`; polynomial-growth families `d(lam)`, `m(lam)` and adaptive targets remain open (`#5293`).
* This module is an unregistered concrete-security step building on `DCF.Privacy` (primary-source
  registration tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DCF.dcfSingleKeyRealGame`,
  `Cslib.Crypto.Protocols.MPC.DCF.dcfSingleKeyIdealGame`: real and ideal single-key distinguishing
  experiments for `dcfGenAuxZMod` and `uniformDCFKeyWord`.
* `Cslib.Crypto.Protocols.MPC.DCF.difSingleKeyRealGame`,
  `Cslib.Crypto.Protocols.MPC.DCF.difSingleKeyIdealGame`: real and ideal single-key distinguishing
  experiments for `difGenZMod` and `uniformDIFKeyWord`.
* `Cslib.Crypto.Protocols.MPC.DCF.dcfZeroGen`: deterministic polynomial-time all-zero generator
  of output length `2 * s.length + 2 * m + 2`.
* `Cslib.Crypto.Protocols.MPC.DCF.dcfDepthZeroDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.DCF.dcfZeroGenDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.DCF.dcfSupportDistinguisher`: explicit `d = 0`, weak-PRG `d ≥ 1`,
  and statistical support-testing distinguishers.

## Main results

* `Cslib.Crypto.Protocols.MPC.DCF.exists_withinDistinguisherControl_dcfHop`,
  `Cslib.Crypto.Protocols.MPC.DCF.exists_withinDistinguisherControl_difHops`: uniform
  finite-control `samplePrepareControlProfile` overhead lifts across all `j < d` hybrid hops.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DCF.dcf_keys_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DCF.dif_keys_indistinguishableWithin`: concrete
  `WithinDistinguisherControl` bounds for DCF and DIF.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.DCF.dcf_keys_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.DCF.dif_keys_indistinguishable_of_controlWithin`:
  concrete-to-asymptotic recovery via `Cslib.Crypto.indistinguishable_of_controlWithin`.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_depthZero_advantage_eq`,
  `Cslib.Crypto.Protocols.MPC.DCF.not_dcf_singleKey_indistinguishableWithin_depthZero`: tight
  `1 - 2 ^ (-m)` uniform-PPT separation at `d = 0, lam = 0`.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_zeroGen_advantage_eq`,
  `Cslib.Crypto.Protocols.MPC.DCF.not_dcf_singleKey_indistinguishableWithin_zeroGen`,
  `Cslib.Crypto.Protocols.MPC.DCF.not_dcf_singleKey_computationallyIndistinguishable_zeroGen`:
  uniform-PPT `1 - 2 ^ (-lam)` break on `dcfZeroGen` at depth `d + 1`.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_statistical_advantage_ge`,
  `Cslib.Crypto.Protocols.MPC.DCF.not_dcf_singleKey_statisticallyIndistinguishableWithin`:
  unconditional statistical separation at depth `d + 1` for every generator `G`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DCF

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete single-key games for DCF and DIF -/

/-- Real single-key distinguishing game for `dcfGenAuxZMod` on party `b`. -/
@[expose] noncomputable def dcfSingleKeyRealGame (G : List Bool → List Bool) (m d : ℕ)
    (b : Bool) (α : BitString d) (β_lt β_eq : ZMod (2 ^ m))
    (D : Distinguisher) (lam : ℕ) : Game :=
  distinguishingGame
    ((ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
      fun p => encDCFKey lam d m (if b then p.2 else p.1))
    (D lam)

/-- Ideal single-key distinguishing game for `uniformDCFKeyWord` on party `b`. -/
@[expose] noncomputable def dcfSingleKeyIdealGame (m d : ℕ) (b : Bool)
    (D : Distinguisher) (lam : ℕ) : Game :=
  distinguishingGame (ProbComp.eval (uniformDCFKeyWord d m lam b)) (D lam)

/-- Real single-key distinguishing game for `difGenZMod` on party `party`. -/
@[expose] noncomputable def difSingleKeyRealGame (G : List Bool → List Bool) (m d : ℕ)
    (party : Bool) (a b : BitString d) (β : ZMod (2 ^ m))
    (D : Distinguisher) (lam : ℕ) : Game :=
  distinguishingGame
    ((ProbComp.eval (difGenZMod G lam m d a b β)).map
      fun p => encDIFKey lam d m (if party then p.2 else p.1))
    (D lam)

/-- Ideal single-key distinguishing game for `uniformDIFKeyWord` on party `party`. -/
@[expose] noncomputable def difSingleKeyIdealGame (m d : ℕ) (party : Bool)
    (D : Distinguisher) (lam : ℕ) : Game :=
  distinguishingGame (ProbComp.eval (uniformDIFKeyWord d m lam party)) (D lam)

/-! ### 2. Finite-control reduction lifts (`ControlProfile`) -/

private theorem withinDistinguisherControl_samplePrepare_mono
    {k₁ k₂ s₁ s₂ c₁ c₂ d₁ d₂ : ℕ} (hk : k₁ ≤ k₂) (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂)
    (hd : d₁ ≤ d₂) {lam : ℕ} {B : ControlProfile} {D : Distinguisher}
    (h : WithinDistinguisherControl lam (samplePrepareControlProfile k₁ s₁ c₁ d₁ B) D) :
    WithinDistinguisherControl lam (samplePrepareControlProfile k₂ s₂ c₂ d₂ B) D := by
  refine h.mono ?_ ?_ fun x => ?_
  · dsimp only [samplePrepareControlProfile]; omega
  · dsimp only [samplePrepareControlProfile]; omega
  · refine seqTime_le (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
      (prepareSteps_le hc hd fun _ => le_rfl)
      (prepareSteps_mono c₂ d₂ B.profile) ((encProd encUnary encBits) x).length

private theorem exists_withinDistinguisherControl_bind_isPPT
    {R : ℕ → List Bool → ProbComp (List Bool)} (hR : IsPPT encBits R) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (lam : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl lam B D →
        WithinDistinguisherControl lam (samplePrepareControlProfile kGlue sGlue c d B)
          fun m w => R m w >>= D m := by
  let samp : ℕ × List Bool → ProbComp (List Bool) := fun x => R x.1 x.2
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits samp := hR
  let prep : (ℕ × List Bool) × List Bool → ℕ × List Bool := fun z => (z.1.1, z.2)
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun lam B D hD =>
    (hmap lam B (fun x => D x.1 x.2) hD).congr fun x => by rfl⟩

private theorem exists_max_samplePrepare_range {P : ℕ → ControlProfile → Distinguisher → Prop}
    {F : ℕ → ℕ → ControlProfile → Distinguisher → Prop}
    (hmono : ∀ {j lam k₁ k₂ s₁ s₂ c₁ c₂ d₁ d₂ B D},
      k₁ ≤ k₂ → s₁ ≤ s₂ → c₁ ≤ c₂ → d₁ ≤ d₂ →
      F j lam (samplePrepareControlProfile k₁ s₁ c₁ d₁ B) D →
      F j lam (samplePrepareControlProfile k₂ s₂ c₂ d₂ B) D)
    (hbase : ∀ j, ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ lam B D, P lam B D → F j lam (samplePrepareControlProfile kGlue sGlue c d B) D) :
    ∀ n : ℕ, ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ j < n, ∀ lam B D, P lam B D →
        F j lam (samplePrepareControlProfile kGlue sGlue c d B) D
  | 0 => ⟨0, 0, 1, 1, le_rfl, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ :=
      exists_max_samplePrepare_range hmono hbase n
    obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h₂⟩ := hbase n
    refine ⟨max k₁ k₂, max s₁ s₂, max c₁ c₂, max d₁ d₂,
      le_trans hc₁ (le_max_left _ _), le_trans hd₁ (le_max_left _ _),
      fun j hj lam B D hP => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hmono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
        (h₁ j hlt lam B D hP)
    · exact hmono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
        (h₂ lam B D hP)

/-- Fixed finite-control `ControlProfile` reduction lift for all `d` DCF PRG hybrid hops
`j < d`: single overhead constants `(kGlue, sGlue, c, p)` independent of `lam`, `j`, `B`, and
`D` lift `WithinDistinguisherControl lam B D` through `dcfHopReduction`. -/
theorem exists_withinDistinguisherControl_dcfHop {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m d : ℕ) (b : Bool)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) :
    ∃ kGlue sGlue c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      ∀ j < d, ∀ (lam : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl lam B D →
        WithinDistinguisherControl lam (samplePrepareControlProfile kGlue sGlue c p B)
          fun m' w => dcfHopReduction G m β_lt β_eq d α b j m' w >>= D m' :=
  exists_max_samplePrepare_range
    (P := fun lam B D => WithinDistinguisherControl lam B D)
    (F := fun j lam B' D => WithinDistinguisherControl lam B'
      fun m' w => dcfHopReduction G m β_lt β_eq d α b j m' w >>= D m')
    (fun hk hs hc hd => withinDistinguisherControl_samplePrepare_mono hk hs hc hd)
    (fun j => exists_withinDistinguisherControl_bind_isPPT
      (isPPT_dcfHopReduction hG m β_lt β_eq d α b j)) d

/-- Fixed finite-control `ControlProfile` reduction lift for all `2 * d` DIF PRG hybrid hops
(covering both the real-tail companion `difRealPost` and the ideal-head companion
`difIdealPost`). -/
theorem exists_withinDistinguisherControl_difHops {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m d : ℕ) (party : Bool)
    (a b : BitString d) (β : ZMod (2 ^ m)) :
    let β' : ZMod (2 ^ m) := if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b) then β else 0
    ∃ kGlue sGlue c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      ∀ j < d, ∀ (lam : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl lam B D →
        WithinDistinguisherControl lam (samplePrepareControlProfile kGlue sGlue c p B)
            (fun m' w => dcfHopReduction G m β' β' d b party j m' w >>=
              fun wHi => difRealPost G m d a β' party m' wHi >>= D m') ∧
        WithinDistinguisherControl lam (samplePrepareControlProfile kGlue sGlue c p B)
            (fun m' w => dcfHopReduction G m β' 0 d a party j m' w >>=
              fun wLo => difIdealPost d m party m' wLo >>= D m') := by
  intro β'
  have hreal : ∃ k₁ s₁ c₁ p₁ : ℕ, 1 ≤ c₁ ∧ 1 ≤ p₁ ∧
      ∀ j < d, ∀ (lam : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl lam B D →
        WithinDistinguisherControl lam (samplePrepareControlProfile k₁ s₁ c₁ p₁ B)
          fun m' w => dcfHopReduction G m β' β' d b party j m' w >>=
            fun wHi => difRealPost G m d a β' party m' wHi >>= D m' := by
    refine exists_max_samplePrepare_range
      (P := fun lam B D => WithinDistinguisherControl lam B D)
      (F := fun j lam B' D => WithinDistinguisherControl lam B'
        fun m' w => dcfHopReduction G m β' β' d b party j m' w >>=
          fun wHi => difRealPost G m d a β' party m' wHi >>= D m')
      (fun hk hs hc hd => withinDistinguisherControl_samplePrepare_mono hk hs hc hd)
      (fun j => ?_) d
    have hhop := isPPT_dcfHopReduction hG m β' β' d b party j
    have hpost := isPPT_difRealPost hG m d a β' party
    have hcomp : IsPPT encBits
        (fun m' w => dcfHopReduction G m β' β' d b party j m' w >>=
          difRealPost G m d a β' party m') := by
      unfold IsPPT
      realize_ppt
    obtain ⟨k, s, c, p, hc, hp, hmap⟩ := exists_withinDistinguisherControl_bind_isPPT hcomp
    exact ⟨k, s, c, p, hc, hp, fun lam B D hD => by
      simpa only [bind_assoc] using hmap lam B D hD⟩
  have hideal : ∃ k₂ s₂ c₂ p₂ : ℕ, 1 ≤ c₂ ∧ 1 ≤ p₂ ∧
      ∀ j < d, ∀ (lam : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl lam B D →
        WithinDistinguisherControl lam (samplePrepareControlProfile k₂ s₂ c₂ p₂ B)
          fun m' w => dcfHopReduction G m β' 0 d a party j m' w >>=
            fun wLo => difIdealPost d m party m' wLo >>= D m' := by
    refine exists_max_samplePrepare_range
      (P := fun lam B D => WithinDistinguisherControl lam B D)
      (F := fun j lam B' D => WithinDistinguisherControl lam B'
        fun m' w => dcfHopReduction G m β' 0 d a party j m' w >>=
          fun wLo => difIdealPost d m party m' wLo >>= D m')
      (fun hk hs hc hd => withinDistinguisherControl_samplePrepare_mono hk hs hc hd)
      (fun j => ?_) d
    have hhop := isPPT_dcfHopReduction hG m β' 0 d a party j
    have hpost := isPPT_difIdealPost d m party
    have hcomp : IsPPT encBits
        (fun m' w => dcfHopReduction G m β' 0 d a party j m' w >>=
          difIdealPost d m party m') := by
      unfold IsPPT
      realize_ppt
    obtain ⟨k, s, c, p, hc, hp, hmap⟩ := exists_withinDistinguisherControl_bind_isPPT hcomp
    exact ⟨k, s, c, p, hc, hp, fun lam B D hD => by
      simpa only [bind_assoc] using hmap lam B D hD⟩
  obtain ⟨k₁, s₁, c₁, p₁, hc₁, hp₁, hR⟩ := hreal
  obtain ⟨k₂, s₂, c₂, p₂, hc₂, hp₂, hI⟩ := hideal
  refine ⟨max k₁ k₂, max s₁ s₂, max c₁ c₂, max p₁ p₂,
    le_trans hc₁ (le_max_left _ _), le_trans hp₁ (le_max_left _ _),
    fun j hj lam B D hD => ⟨?_, ?_⟩⟩
  · exact withinDistinguisherControl_samplePrepare_mono
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (hR j hj lam B D hD)
  · exact withinDistinguisherControl_samplePrepare_mono
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (hI j hj lam B D hD)

/-! ### 3. Concrete `(WithinDistinguisherControl, ε)` security for DCF and DIF -/

private theorem prg_adv_le_of_within {G : List Bool → List Bool} {m : ℕ}
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG)
    {lam : ℕ} {B : ControlProfile} {D' : Distinguisher}
    (hD' : WithinDistinguisherControl lam B D') :
    Game.advantage (distinguishingGame (generatorEnsemble G lam) (D' lam))
      (distinguishingGame (BitString.uniformList (2 * lam + 2 * m + 2)) (D' lam)) ≤
      εPRG lam B := by
  simpa only [eval_prgRealGame, eval_prgIdealGame] using hPRG lam B D' hD'

/-- **Concrete `WithinDistinguisherControl` single-key DCF security (fixed-`(d, m)`, `d * εPRG`):**
from any concrete PRG bound `(WithinDistinguisherControl, εPRG)` on `G`, there exist fixed
`samplePrepareControlProfile` overheads `(kGlue, sGlue, c, p)` (depending on the fixed `(d, m)`)
bounding the real-vs-ideal single-key DCF distinguishing advantage by
`d * εPRG lam (samplePrepareControlProfile ... B)` plus `1` only in the corner `d = 0 ∧ lam < m`. -/
theorem dcf_singleKey_indistinguishableWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (b : Bool)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG) :
    ∃ kGlue sGlue c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (dcfSingleKeyRealGame G m d b α β_lt β_eq)
        (dcfSingleKeyIdealGame m d b)
        WithinDistinguisherControl
        (fun lam B => (d : ℝ≥0) * εPRG lam (samplePrepareControlProfile kGlue sGlue c p B) +
          if d = 0 ∧ lam < m then 1 else 0) := by
  obtain ⟨kGlue, sGlue, c, p, hc, hp, hmap⟩ :=
    exists_withinDistinguisherControl_dcfHop hG m d b α β_lt β_eq
  refine ⟨kGlue, sGlue, c, p, hc, hp, fun lam B D hD => ?_⟩
  refine (dcf_singleKey_advantage_le G b α β_lt β_eq lam D).trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum fun j hj =>
    prg_adv_le_of_within hPRG (hmap j (Finset.mem_range.mp hj) lam B D hD)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Concrete `WithinDistinguisherControl` DCF key indistinguishability (`2 * d` hops):**
comparing real keys of any two fixed-`(d, m)` comparisons `(α₀, β₀)` and `(α₁, β₁)`. -/
theorem dcf_keys_indistinguishableWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (b : Bool)
    (α₀ α₁ : BitString d) (β₀ β₁ : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG) :
    ∃ kGlue sGlue c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (fun D lam => distinguishingGame
          ((ProbComp.eval (dcfGenZMod G lam m d α₀ β₀)).map
            fun key => encDCFKey lam d m (if b then key.2 else key.1)) (D lam))
        (fun D lam => distinguishingGame
          ((ProbComp.eval (dcfGenZMod G lam m d α₁ β₁)).map
            fun key => encDCFKey lam d m (if b then key.2 else key.1)) (D lam))
        WithinDistinguisherControl
        (fun lam B => (2 * d : ℝ≥0) * εPRG lam (samplePrepareControlProfile kGlue sGlue c p B) +
          if d = 0 ∧ lam < m then 1 else 0) := by
  obtain ⟨k₀, s₀, c₀, p₀, hc₀, hp₀, h₀⟩ :=
    exists_withinDistinguisherControl_dcfHop hG m d b α₀ β₀ 0
  obtain ⟨k₁, s₁, c₁, p₁, hc₁, hp₁, h₁⟩ :=
    exists_withinDistinguisherControl_dcfHop hG m d b α₁ β₁ 0
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max p₀ p₁,
    le_trans hc₀ (le_max_left _ _), le_trans hp₀ (le_max_left _ _), fun lam B D hD => ?_⟩
  by_cases htail : 1 ≤ d ∨ m ≤ lam
  · have hzero : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 0 := ite_eq_right (by omega)
    dsimp only
    rw [hzero, add_zero]
    have h0' := dcf_singleKey_advantage_le G b α₀ β₀ 0 lam D
    have h1' := dcf_singleKey_advantage_le G b α₁ β₁ 0 lam D
    rw [hzero, add_zero] at h0' h1'
    set ε := εPRG lam (samplePrepareControlProfile (max k₀ k₁) (max s₀ s₁)
      (max c₀ c₁) (max p₀ p₁) B)
    have hs0 : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
      (withinDistinguisherControl_samplePrepare_mono
        (le_max_left k₀ k₁) (le_max_left s₀ s₁) (le_max_left c₀ c₁) (le_max_left p₀ p₁)
        (h₀ j (Finset.mem_range.mp hj) lam B D hD))).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
    have hs1 : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
      (withinDistinguisherControl_samplePrepare_mono
        (le_max_right k₀ k₁) (le_max_right s₀ s₁) (le_max_right c₀ c₁) (le_max_right p₀ p₁)
        (h₁ j (Finset.mem_range.mp hj) lam B D hD))).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
    simp only [dcfGenZMod_eq_aux]
    have htri := Game.advantage_triangle
      (distinguishingGame ((ProbComp.eval (dcfGenAuxZMod G lam m d α₀ β₀ 0)).map
        fun key => encDCFKey lam d m (if b then key.2 else key.1)) (D lam))
      (distinguishingGame (ProbComp.eval (uniformDCFKeyWord d m lam b)) (D lam))
      (distinguishingGame ((ProbComp.eval (dcfGenAuxZMod G lam m d α₁ β₁ 0)).map
        fun key => encDCFKey lam d m (if b then key.2 else key.1)) (D lam))
    refine htri.trans ((add_le_add (h0'.trans hs0)
      ((Game.advantage_comm _ _).trans_le (h1'.trans hs1))).trans_eq ?_)
    ring
  · have hone : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 1 := ite_eq_left (by omega)
    dsimp only
    rw [hone]
    exact (Game.advantage_le_one _ _).trans (le_add_of_nonneg_left zero_le)

/-- **Concrete `WithinDistinguisherControl` single-key DIF security (fixed-`(d, m)`, `2 * d`
hops):** from any concrete PRG bound `(WithinDistinguisherControl, εPRG)` on `G`, bounds
real-vs-ideal single-key DIF distinguishing advantage by `2 * d * εPRG` (plus `1` only when
`d = 0 ∧ lam < m`), with overheads `(kGlue, sGlue, c, p)` depending on the fixed target parameters.
-/
theorem dif_singleKey_indistinguishableWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (party : Bool)
    (a b : BitString d) (β : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG) :
    ∃ kGlue sGlue c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (difSingleKeyRealGame G m d party a b β)
        (difSingleKeyIdealGame m d party)
        WithinDistinguisherControl
        (fun lam B => (2 * d : ℝ≥0) * εPRG lam (samplePrepareControlProfile kGlue sGlue c p B) +
          if d = 0 ∧ lam < m then 1 else 0) := by
  obtain ⟨kGlue, sGlue, c, p, hc, hp, hmap⟩ :=
    exists_withinDistinguisherControl_difHops hG m d party a b β
  refine ⟨kGlue, sGlue, c, p, hc, hp, fun lam B D hD => ?_⟩
  set ε := εPRG lam (samplePrepareControlProfile kGlue sGlue c p B)
  have hL : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
    (hmap j (Finset.mem_range.mp hj) lam B D hD).1).trans_eq
    (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
  have hR : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
    (hmap j (Finset.mem_range.mp hj) lam B D hD).2).trans_eq
    (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
  exact (dif_singleKey_advantage_le G party a b β lam D).trans
    ((add_le_add (add_le_add hL hR) le_rfl).trans_eq (by ring))

/-- **Concrete `WithinDistinguisherControl` DIF key indistinguishability (`4 * d` hops):**
comparing real keys of any two fixed-`(d, m)` intervals `(a₀, b₀, β₀)` and `(a₁, b₁, β₁)`. -/
theorem dif_keys_indistinguishableWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (party : Bool)
    (a₀ b₀ a₁ b₁ : BitString d) (β₀ β₁ : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG) :
    ∃ kGlue sGlue c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (difSingleKeyRealGame G m d party a₀ b₀ β₀)
        (difSingleKeyRealGame G m d party a₁ b₁ β₁)
        WithinDistinguisherControl
        (fun lam B => (4 * d : ℝ≥0) * εPRG lam (samplePrepareControlProfile kGlue sGlue c p B) +
          if d = 0 ∧ lam < m then 1 else 0) := by
  obtain ⟨k₀, s₀, c₀, p₀, hc₀, hp₀, h₀⟩ :=
    exists_withinDistinguisherControl_difHops hG m d party a₀ b₀ β₀
  obtain ⟨k₁, s₁, c₁, p₁, hc₁, hp₁, h₁⟩ :=
    exists_withinDistinguisherControl_difHops hG m d party a₁ b₁ β₁
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max p₀ p₁,
    le_trans hc₀ (le_max_left _ _), le_trans hp₀ (le_max_left _ _), fun lam B D hD => ?_⟩
  by_cases htail : 1 ≤ d ∨ m ≤ lam
  · have hzero : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 0 := ite_eq_right (by omega)
    dsimp only
    rw [hzero, add_zero]
    have h0' := dif_singleKey_advantage_le G party a₀ b₀ β₀ lam D
    have h1' := dif_singleKey_advantage_le G party a₁ b₁ β₁ lam D
    set ε := εPRG lam (samplePrepareControlProfile (max k₀ k₁) (max s₀ s₁)
      (max c₀ c₁) (max p₀ p₁) B)
    have hs0L : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
      (withinDistinguisherControl_samplePrepare_mono
        (le_max_left k₀ k₁) (le_max_left s₀ s₁) (le_max_left c₀ c₁) (le_max_left p₀ p₁)
        (h₀ j (Finset.mem_range.mp hj) lam B D hD).1)).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
    have hs0R : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
      (withinDistinguisherControl_samplePrepare_mono
        (le_max_left k₀ k₁) (le_max_left s₀ s₁) (le_max_left c₀ c₁) (le_max_left p₀ p₁)
        (h₀ j (Finset.mem_range.mp hj) lam B D hD).2)).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
    have hs1L : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
      (withinDistinguisherControl_samplePrepare_mono
        (le_max_right k₀ k₁) (le_max_right s₀ s₁) (le_max_right c₀ c₁) (le_max_right p₀ p₁)
        (h₁ j (Finset.mem_range.mp hj) lam B D hD).1)).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
    have hs1R : _ ≤ (d : ℝ≥0) * ε := (Finset.sum_le_sum fun j hj => prg_adv_le_of_within hPRG
      (withinDistinguisherControl_samplePrepare_mono
        (le_max_right k₀ k₁) (le_max_right s₀ s₁) (le_max_right c₀ c₁) (le_max_right p₀ p₁)
        (h₁ j (Finset.mem_range.mp hj) lam B D hD).2)).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε])
    have hb0 := h0'.trans (add_le_add (add_le_add hs0L hs0R) hzero.le)
    have hb1 := h1'.trans (add_le_add (add_le_add hs1L hs1R) hzero.le)
    change Game.advantage
      (difSingleKeyRealGame G m d party a₀ b₀ β₀ D lam)
      (difSingleKeyIdealGame m d party D lam) ≤ _ at hb0
    change Game.advantage
      (difSingleKeyRealGame G m d party a₁ b₁ β₁ D lam)
      (difSingleKeyIdealGame m d party D lam) ≤ _ at hb1
    refine (by
      game_trans [difSingleKeyIdealGame m d party D lam] using [hb0, hb1] :
      Game.advantage
        (difSingleKeyRealGame G m d party a₀ b₀ β₀ D lam)
        (difSingleKeyRealGame G m d party a₁ b₁ β₁ D lam) ≤
        ((d : ℝ≥0) * ε + (d : ℝ≥0) * ε + 0) +
          ((d : ℝ≥0) * ε + (d : ℝ≥0) * ε + 0)).trans_eq (by ring)
  · have hone : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 1 := ite_eq_left (by omega)
    dsimp only
    rw [hone]
    exact (Game.advantage_le_one _ _).trans (le_add_of_nonneg_left zero_le)

/-! ### 4. Concrete-to-asymptotic recovery (`indistinguishable_of_controlWithin`) -/

private theorem negligible_mul_add_small_lam {d m : ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (k s c p q : ℕ)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun lam => (q : ℝ≥0) * ε lam (samplePrepareControlProfile k s c p B) +
        if d = 0 ∧ lam < m then 1 else 0 := by
  intro B hB
  have hε := hneg (samplePrepareControlProfile k s c p B)
    (polynomiallyBounded_samplePrepareSteps hB)
  have hprod : Negligible fun lam =>
      (q : ℝ≥0) * ε lam (samplePrepareControlProfile k s c p B) := by
    negligible
  have hle : ∀ᶠ lam in Filter.atTop,
      (q : ℝ≥0) * ε lam (samplePrepareControlProfile k s c p B) +
        (if d = 0 ∧ lam < m then 1 else 0) ≤
      (q : ℝ≥0) * ε lam (samplePrepareControlProfile k s c p B) := by
    filter_upwards [Filter.eventually_ge_atTop m] with lam hlam
    have hzero : ¬ (d = 0 ∧ lam < m) := fun h => absurd h.2 (not_lt.mpr hlam)
    simp [hzero]
  negligible eventually hle

/-- Recover uniform strict-PPT single-key DCF `ComputationallyIndistinguishable` from any concrete
`WithinDistinguisherControl` PRG bound whose error surface is negligible for every polynomially
bounded step schedule. -/
theorem dcf_singleKey_indistinguishable_of_controlWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (b : Bool)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        fun key => encDCFKey lam d m (if b then key.2 else key.1))
      (fun lam => ProbComp.eval (uniformDCFKeyWord d m lam b)) := by
  obtain ⟨k, s, c, p, _, _, hconc⟩ :=
    dcf_singleKey_indistinguishableWithin hG b α β_lt β_eq hPRG
  exact indistinguishable_of_controlWithin hconc (negligible_mul_add_small_lam k s c p d hneg)

/-- Recover uniform strict-PPT two-target DCF `ComputationallyIndistinguishable` from concrete
finite-control PRG bounds. -/
theorem dcf_keys_indistinguishable_of_controlWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (b : Bool)
    (α₀ α₁ : BitString d) (β₀ β₁ : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenZMod G lam m d α₀ β₀)).map
        fun key => encDCFKey lam d m (if b then key.2 else key.1))
      (fun lam => (ProbComp.eval (dcfGenZMod G lam m d α₁ β₁)).map
        fun key => encDCFKey lam d m (if b then key.2 else key.1)) := by
  obtain ⟨k, s, c, p, _, _, hconc⟩ :=
    dcf_keys_indistinguishableWithin hG b α₀ α₁ β₀ β₁ hPRG
  refine indistinguishable_of_controlWithin hconc ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    negligible_mul_add_small_lam (d := d) (m := m) k s c p (2 * d) hneg

/-- Recover uniform strict-PPT single-key DIF `ComputationallyIndistinguishable` from concrete
finite-control PRG bounds. -/
theorem dif_singleKey_indistinguishable_of_controlWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (party : Bool)
    (a b : BitString d) (β : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a b β)).map
        fun key => encDIFKey lam d m (if party then key.2 else key.1))
      (fun lam => ProbComp.eval (uniformDIFKeyWord d m lam party)) := by
  obtain ⟨k, s, c, p, _, _, hconc⟩ :=
    dif_singleKey_indistinguishableWithin hG party a b β hPRG
  refine indistinguishable_of_controlWithin hconc ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    negligible_mul_add_small_lam (d := d) (m := m) k s c p (2 * d) hneg

/-- Recover uniform strict-PPT two-interval DIF `ComputationallyIndistinguishable` from concrete
finite-control PRG bounds. -/
theorem dif_keys_indistinguishable_of_controlWithin {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) {m d : ℕ} (party : Bool)
    (a₀ b₀ a₁ b₁ : BitString d) (β₀ β₁ : ZMod (2 ^ m)) {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * m + 2) A n))
      WithinDistinguisherControl εPRG)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a₀ b₀ β₀)).map
        fun key => encDIFKey lam d m (if party then key.2 else key.1))
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a₁ b₁ β₁)).map
        fun key => encDIFKey lam d m (if party then key.2 else key.1)) := by
  obtain ⟨k, s, c, p, _, _, hconc⟩ :=
    dif_keys_indistinguishableWithin hG party a₀ b₀ a₁ b₁ β₀ β₁ hPRG
  refine indistinguishable_of_controlWithin hconc ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    negligible_mul_add_small_lam (d := d) (m := m) k s c p (4 * d) hneg

/-! ### 5. Sharpness and separation witnesses -/

/-- Uniform PPT distinguisher for `d = 0, lam = 0`: checks exact equality with the deterministic
real DCF key `b :: lowBits m (-β_eq).val`. -/
@[expose] def dcfDepthZeroDistinguisher (m : ℕ) (b : Bool) (β_eq : ZMod (2 ^ m)) :
    Distinguisher :=
  fun _ w => pure (decide (w = b :: lowBits m (-β_eq).val))

/-- `dcfDepthZeroDistinguisher m b β_eq` is uniform strict PPT. -/
theorem isPPT_dcfDepthZeroDistinguisher (m : ℕ) (b : Bool) (β_eq : ZMod (2 ^ m)) :
    IsPPT encBool (dcfDepthZeroDistinguisher m b β_eq) := by
  let expected : List Bool := b :: lowBits m (-β_eq).val
  change IsPPT encBool fun _ w => pure (decide (w = expected))
  unfold IsPPT
  realize_ppt

private theorem dcfGenAuxZMod_zero_word (G : List Bool → List Bool) (m : ℕ) (b : Bool)
    (α : BitString 0) (β_lt β_eq : ZMod (2 ^ m)) (s₀ s₁ : BitString 0) :
    let p := dcfGenCWs G 0 m (fun s => wordToZModPow2 m (List.ofFn s))
      (fun s => wordToZModPow2 m (List.ofFn s)) β_lt β_eq 0 α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
    encodeDCFKey m (d := 0) (if b then ⟨s₁, true, p.1, p.2⟩ else ⟨s₀, false, p.1, p.2⟩) =
      b :: lowBits m (-β_eq).val := by
  dsimp only
  rw [dcfGenCWs_zero]
  have hcw : dpfCWOut (fun s : BitString 0 => wordToZModPow2 m (List.ofFn s))
      ⟨s₀, false⟩ ⟨s₁, true⟩ (β_eq - 0) = -β_eq := by
    simp [dpfCWOut, wordToZModPow2, List.ofFn_zero]
  dsimp only
  rw [hcw]
  cases b <;> simp [encodeDCFKey, List.ofFn_zero]

private theorem dcfSingleKeyRealGame_eq_pure_true (G : List Bool → List Bool) {m d : ℕ}
    (b : Bool) (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) (D : Distinguisher) (lam : ℕ)
    (h : ∀ s₀ s₁ : BitString lam,
      let p := dcfGenCWs G lam m (fun s => wordToZModPow2 m (List.ofFn s))
        (fun s => wordToZModPow2 m (List.ofFn s)) β_lt β_eq d α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
      D lam (encodeDCFKey m (if b then ⟨s₁, true, p.1, p.2⟩ else ⟨s₀, false, p.1, p.2⟩)) =
        pure true) :
    dcfSingleKeyRealGame G m d b α β_lt β_eq D lam = PMF.pure true := by
  simp only [dcfSingleKeyRealGame, distinguishingGame_eq_bind, dcfGenAuxZMod_eq, eval_dcfGenAux,
    pmf_norm, Function.comp_def, encDCFKey, Function.Embedding.coeFn_mk]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s₀ _ => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s₁ _ => ?_).trans
    (PMF.bind_const _ _)
  simpa only [ProbComp.eval_pure] using congrArg ProbComp.eval (h s₀ s₁)

private theorem succProbability_uniformList_eq {n : ℕ} (target : List Bool)
    (hlen : target.length = n) :
    Game.succProbability ((uniformList n).bind fun r => PMF.pure (decide (r = target))) =
      (2 : ℝ≥0)⁻¹ ^ n := by
  have hprob : ((uniformList n).bind fun r => PMF.pure (decide (r = target))) true =
      ((2 : ENNReal) ^ n)⁻¹ := by
    rw [PMF.bind_pure_decide_eq_apply_true', uniformList_apply]
    simp [hlen]
  rw [inv_pow]
  ennreal_to_nnreal [Game.succProbability, hprob]

/-- At `d = 0, lam = 0`, `dcfDepthZeroDistinguisher` achieves exact advantage `1 - (2 : ℝ≥0)⁻¹ ^ m`
against every generator `G`, proving the `if d = 0 ∧ lam < m` term cannot be dropped to `0` when
`m ≥ 1` (and approaches `1` as `m` grows). -/
theorem dcf_singleKey_depthZero_advantage_eq (G : List Bool → List Bool) (m : ℕ) (b : Bool)
    (α : BitString 0) (β_lt β_eq : ZMod (2 ^ m)) :
    Game.advantage
      (dcfSingleKeyRealGame G m 0 b α β_lt β_eq (dcfDepthZeroDistinguisher m b β_eq) 0)
      (dcfSingleKeyIdealGame m 0 b (dcfDepthZeroDistinguisher m b β_eq) 0) =
      1 - (2 : ℝ≥0)⁻¹ ^ m := by
  let target : List Bool := lowBits m (-β_eq).val
  have hreal := dcfSingleKeyRealGame_eq_pure_true G b α β_lt β_eq
      (dcfDepthZeroDistinguisher m b β_eq) 0 fun s₀ s₁ => by
    have hword := dcfGenAuxZMod_zero_word G m b α β_lt β_eq s₀ s₁
    exact congrArg pure (decide_eq_true (by dsimp only at hword ⊢; exact hword))
  have hideal : Game.succProbability
      (dcfSingleKeyIdealGame m 0 b (dcfDepthZeroDistinguisher m b β_eq) 0) =
      (2 : ℝ≥0)⁻¹ ^ m := by
    have hgame : dcfSingleKeyIdealGame m 0 b (dcfDepthZeroDistinguisher m b β_eq) 0 =
        (uniformList m).bind fun r => PMF.pure (decide (r = target)) := by
      simp only [dcfSingleKeyIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
        eval_uniformDCFKeyWord, uniformList_zero, PMF.pure_bind, zero_mul, zero_add,
        PMF.bind_map, dcfDepthZeroDistinguisher, ProbComp.eval_pure, List.nil_append,
        List.cons.injEq, true_and, Function.comp_def, target]
    rw [hgame, succProbability_uniformList_eq target (length_lowBits m _)]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- No concrete `Game.IndistinguishableWithin` bound strictly below `1 - (2 : ℝ≥0)⁻¹ ^ m` can
hold at `(d = 0, lam = 0)` against a resource class admitting `dcfDepthZeroDistinguisher`. -/
theorem not_dcf_singleKey_indistinguishableWithin_depthZero {Resource : Type*}
    (G : List Bool → List Bool) (m : ℕ) (b : Bool) (α : BitString 0) (β_lt β_eq : ZMod (2 ^ m))
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource) (hadmit : Within 0 r (dcfDepthZeroDistinguisher m b β_eq))
    (hε : ε 0 r < 1 - (2 : ℝ≥0)⁻¹ ^ m) :
    ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame G m 0 b α β_lt β_eq)
        (dcfSingleKeyIdealGame m 0 b) Within ε :=
  Game.IndistinguishableWithin.not_of_lt 0 r (dcfDepthZeroDistinguisher m b β_eq) hadmit
    (lt_of_lt_of_eq hε (dcf_singleKey_depthZero_advantage_eq G m b α β_lt β_eq).symm)

/-- Deterministic all-zero generator of PRG stretch length `2 * s.length + 2 * m + 2`. -/
@[expose] def dcfZeroGen (m : ℕ) (s : List Bool) : List Bool :=
  List.replicate (2 * s.length + 2 * m + 2) false

/-- `dcfZeroGen m` is polynomial-time computable. -/
theorem computableInPolyTime_dcfZeroGen (m : ℕ) :
    ComputableInPolyTime (dcfZeroGen m) encBits encBits := by
  unfold dcfZeroGen
  realize_ppt

/-- Uniform PPT distinguisher for depth `d + 1` against `dcfZeroGen`: checks that level-`0` seed
correction `cws 0 |>.dpf.seedCW` on the wire (`lam` bits starting at `lam + 1`) is all `false`. -/
@[expose] def dcfZeroGenDistinguisher : Distinguisher :=
  fun lam w => pure (decide (2 * lam + 1 ≤ w.length ∧
    (w.drop (lam + 1)).take lam = List.replicate lam false))

/-- `dcfZeroGenDistinguisher` is uniform strict PPT. -/
theorem isPPT_dcfZeroGenDistinguisher :
    IsPPT encBool dcfZeroGenDistinguisher := by
  unfold IsPPT dcfZeroGenDistinguisher
  realize_ppt

private theorem dcfGenAuxZMod_zeroGen_seedCW {lam m d : ℕ} (b : Bool) (α : BitString (d + 1))
    (β_lt β_eq : ZMod (2 ^ m)) (s₀ s₁ : BitString lam) :
    let (cws, cwOut) := dcfGenCWs (dcfZeroGen m) lam m
      (fun s => wordToZModPow2 m (List.ofFn s)) (fun s => wordToZModPow2 m (List.ofFn s))
      β_lt β_eq (d + 1) α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
    let w := encodeDCFKey m (d := d + 1)
      (if b then ⟨s₁, true, cws, cwOut⟩ else ⟨s₀, false, cws, cwOut⟩)
    2 * lam + 1 ≤ w.length ∧ (w.drop (lam + 1)).take lam = List.replicate lam false := by
  dsimp only
  set p := dcfGenCWs (dcfZeroGen m) lam m
    (fun s => wordToZModPow2 m (List.ofFn s)) (fun s => wordToZModPow2 m (List.ofFn s))
    β_lt β_eq (d + 1) α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
  have hcw : (p.1 0).dpf.seedCW = 0 := by
    have hs₀ : (dcfZeroGen m (List.ofFn s₀)) = List.replicate (2 * lam + 2 * m + 2) false := by
      simp [dcfZeroGen]
    have hs₁ : (dcfZeroGen m (List.ofFn s₁)) = List.replicate (2 * lam + 2 * m + 2) false := by
      simp [dcfZeroGen]
    have h0' : dcfGenCWs (dcfZeroGen m) lam m
        (fun s => wordToZModPow2 m (List.ofFn s)) (fun s => wordToZModPow2 m (List.ofFn s))
        β_lt β_eq (d + 1) α ⟨s₀, false⟩ ⟨s₁, true⟩ 0 = p := rfl
    rw [dcfGenCWs_succ] at h0'
    have hcweq : p.1 0 = dcfLevelCW lam m (fun s => wordToZModPow2 m (List.ofFn s)) (α 0) β_lt
        true (List.replicate (2 * lam + 2 * m + 2) false)
        (List.replicate (2 * lam + 2 * m + 2) false) 0 := by
      have h00 := congrFun (congrArg Prod.fst h0') 0
      simpa only [Fin.cons_zero, hs₀, hs₁] using h00.symm
    rw [hcweq]
    dsimp only [dcfLevelCW, dpfCWFromOut, dcfExpDPF]
    split_ifs <;> simp [BitString.add_self]
  have hprefix (key : DCFKey lam (d + 1) (ZMod (2 ^ m))) (hseed : (key.cws 0).dpf.seedCW = 0) :
      2 * lam + 1 ≤ (encodeDCFKey m key).length ∧
        ((encodeDCFKey m key).drop (lam + 1)).take lam = List.replicate lam false := by
    refine ⟨by simp only [length_encodeDCFKey]; nlinarith, ?_⟩
    have hlen1 : (List.ofFn key.initSeed ++ [key.ctrl]).length = lam + 1 := by simp
    have hrep : List.ofFn (0 : BitString lam) = List.replicate lam false := List.ofFn_const _ _
    rw [encodeDCFKey,
      show List.ofFn key.initSeed ++ key.ctrl ::
          ((List.ofFn fun i => encodeDCFCW m (key.cws i)).flatten ++ lowBits m key.cwOut.val) =
          (List.ofFn key.initSeed ++ [key.ctrl]) ++
          ((List.ofFn fun i => encodeDCFCW m (key.cws i)).flatten ++ lowBits m key.cwOut.val) by
        simp,
      List.drop_left' hlen1, List.ofFn_succ, List.flatten_cons, List.append_assoc,
      encodeDCFCW, encodeDPFCW, hseed,
      List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), hrep]
  cases b <;> exact hprefix _ hcw

/-- Against `dcfZeroGen m`, `dcfZeroGenDistinguisher` breaks depth-`(d + 1)` single-key DCF with
exact advantage `1 - (2 : ℝ≥0)⁻¹ ^ lam`. -/
theorem dcf_singleKey_zeroGen_advantage_eq (m d : ℕ) (b : Bool) (α : BitString (d + 1))
    (β_lt β_eq : ZMod (2 ^ m)) (lam : ℕ) :
    Game.advantage
      (dcfSingleKeyRealGame (dcfZeroGen m) m (d + 1) b α β_lt β_eq dcfZeroGenDistinguisher lam)
      (dcfSingleKeyIdealGame m (d + 1) b dcfZeroGenDistinguisher lam) =
      1 - (2 : ℝ≥0)⁻¹ ^ lam := by
  have hreal := dcfSingleKeyRealGame_eq_pure_true (dcfZeroGen m) b α β_lt β_eq
      dcfZeroGenDistinguisher lam fun s₀ s₁ => by
    obtain ⟨h1, h2⟩ := dcfGenAuxZMod_zeroGen_seedCW (d := d) b α β_lt β_eq s₀ s₁
    exact congrArg pure (decide_eq_true ⟨h1, h2⟩)
  have hideal : Game.succProbability
      (dcfSingleKeyIdealGame m (d + 1) b dcfZeroGenDistinguisher lam) = (2 : ℝ≥0)⁻¹ ^ lam := by
    let N := (d + 1) * (lam + m + 2) + m
    have hlamN : lam ≤ N := by dsimp only [N]; nlinarith
    have hinner : dcfSingleKeyIdealGame m (d + 1) b dcfZeroGenDistinguisher lam =
        ((uniformList N).map (List.take lam)).bind fun pref =>
          PMF.pure (decide (pref = List.replicate lam false)) := by
      have hgame : dcfSingleKeyIdealGame m (d + 1) b dcfZeroGenDistinguisher lam =
          (uniformList N).bind fun r =>
            PMF.pure (decide (r.take lam = List.replicate lam false)) := by
        simp only [dcfSingleKeyIdealGame, distinguishingGame_eq_bind, eval_uniformDCFKeyWord,
          pmf_norm, Function.comp_def]
        refine (PMF.bind_congr_on_support _ _
          (fun _ => (uniformList N).bind fun r =>
            PMF.pure (decide (r.take lam = List.replicate lam false))) fun s hs => ?_).trans
          (PMF.bind_const _ _)
        refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hls := length_of_mem_support_uniformList hs
        have hlr := length_of_mem_support_uniformList hr
        have hlen : 2 * lam + 1 ≤ (s ++ b :: r).length := by
          simp only [List.length_append, List.length_cons, hls, hlr]
          nlinarith
        have hdrop : (s ++ b :: r).drop (lam + 1) = r := by
          rw [show s ++ b :: r = (s ++ [b]) ++ r by simp, List.drop_left' (by simp [hls])]
        simp only [dcfZeroGenDistinguisher, ProbComp.eval_pure, hlen, true_and, hdrop]
      rw [hgame, PMF.bind_map]
      rfl
    rw [hinner, uniformList_take hlamN,
      succProbability_uniformList_eq (List.replicate lam false) (List.length_replicate ..)]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- No concrete `Game.IndistinguishableWithin` bound below `1 - (2 : ℝ≥0)⁻¹ ^ lam` holds against
`dcfZeroGen m` at any `(lam, r)` admitting `dcfZeroGenDistinguisher`. -/
theorem not_dcf_singleKey_indistinguishableWithin_zeroGen {Resource : Type*} (m d : ℕ)
    (b : Bool) (α : BitString (d + 1)) (β_lt β_eq : ZMod (2 ^ m))
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (lam : ℕ) (r : Resource) (hadmit : Within lam r dcfZeroGenDistinguisher)
    (hε : ε lam r < 1 - (2 : ℝ≥0)⁻¹ ^ lam) :
    ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame (dcfZeroGen m) m (d + 1) b α β_lt β_eq)
        (dcfSingleKeyIdealGame m (d + 1) b) Within ε :=
  Game.IndistinguishableWithin.not_of_lt lam r dcfZeroGenDistinguisher hadmit
    (lt_of_lt_of_eq hε (dcf_singleKey_zeroGen_advantage_eq m d b α β_lt β_eq lam).symm)

/-- `dcfGenAuxZMod` instantiated with the zero generator `dcfZeroGen m` is NOT asymptotically
computationally indistinguishable from `uniformDCFKeyWord` at depth `d + 1`. -/
theorem not_dcf_singleKey_computationallyIndistinguishable_zeroGen (m d : ℕ) (b : Bool)
    (α : BitString (d + 1)) (β_lt β_eq : ZMod (2 ^ m)) :
    ¬ ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (dcfGenAuxZMod (dcfZeroGen m) lam m (d + 1) α β_lt β_eq)).map
          fun p => encDCFKey lam (d + 1) m (if b then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDCFKeyWord (d + 1) m lam b)) := by
  intro hci
  have hneg := hci dcfZeroGenDistinguisher isPPT_dcfZeroGenDistinguisher
  change Negligible fun lam =>
    Game.advantage
      (dcfSingleKeyRealGame (dcfZeroGen m) m (d + 1) b α β_lt β_eq dcfZeroGenDistinguisher lam)
      (dcfSingleKeyIdealGame m (d + 1) b dcfZeroGenDistinguisher lam) at hneg
  simp_rw [dcf_singleKey_zeroGen_advantage_eq] at hneg
  obtain ⟨N, hN⟩ := (negligible_iff _).mp hneg 0 (1 / 2) (by norm_num)
  have hlt := hN (max N 1) (le_max_left _ _)
  have h1 : 1 ≤ max N 1 := le_max_right _ _
  have hpow : (2 : ℝ≥0)⁻¹ ^ max N 1 ≤ 1 / 2 := by
    calc (2 : ℝ≥0)⁻¹ ^ max N 1 ≤ (2 : ℝ≥0)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 - (2 : ℝ≥0)⁻¹ ^ max N 1 :=
    le_tsub_of_add_le_left (le_trans (add_le_add hpow (le_refl (1 / 2 : ℝ≥0))) (by norm_num))
  simp only [pow_zero, one_mul] at hlt
  exact (not_lt_of_ge hhalf) hlt

private noncomputable def dcfRealKeyOfSeeds (G : List Bool → List Bool) (lam m d : ℕ) (b : Bool)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) :
    BitString lam × BitString lam → List Bool
  | (s₀, s₁) =>
    let (cws, cwOut) := dcfGenCWs G lam m (fun s => wordToZModPow2 m (List.ofFn s))
      (fun s => wordToZModPow2 m (List.ofFn s)) β_lt β_eq d α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
    encodeDCFKey m (if b then ⟨s₁, true, cws, cwOut⟩ else ⟨s₀, false, cws, cwOut⟩)

/-- Unbounded image-support distinguisher for depth `d + 1` and generator `G`: tests whether `w`
lies in the (at most `2 ^ (2 * lam)`-element) `(2 * lam)`-seed image of `dcfGenAuxZMod`. -/
noncomputable def dcfSupportDistinguisher (G : List Bool → List Bool) (m d : ℕ)
    (b : Bool) (α : BitString (d + 1)) (β_lt β_eq : ZMod (2 ^ m)) : Distinguisher :=
  fun lam w => pure (decide (w ∈ Finset.univ.image
    (dcfRealKeyOfSeeds G lam m (d + 1) b α β_lt β_eq)))

private theorem uniformDCFKeyWord_apply_le (d m lam : ℕ) (b : Bool) (w : List Bool) :
    ProbComp.eval (uniformDCFKeyWord d m lam b) w ≤
      ((2 : ENNReal) ^ (lam + (d * (lam + m + 2) + m)))⁻¹ := by
  let N := d * (lam + m + 2) + m
  rw [eval_uniformDCFKeyWord, PMF.bind_apply]
  have hout : (∑' s : List Bool, uniformList lam s *
      ((uniformList N).map (fun r => s ++ b :: r)) w) =
      uniformList lam (w.take lam) * ((uniformList N).map (fun r => w.take lam ++ b :: r)) w := by
    refine tsum_eq_single (w.take lam) fun s hs => ?_
    by_cases hlen : s.length = lam
    · have hmap : ((uniformList N).map (fun r => s ++ b :: r)) w = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun r => ?_).trans tsum_zero
        split_ifs with heq
        · exfalso
          exact hs (by rw [heq, List.take_left' hlen])
        · rfl
      rw [hmap, mul_zero]
    · have h0 : uniformList lam s = 0 := by simp [uniformList_apply, hlen]
      rw [h0, zero_mul]
  rw [hout]
  by_cases hlen : (w.take lam).length = lam
  · have hin : ((uniformList N).map (fun r => w.take lam ++ b :: r)) w ≤
        uniformList N (w.drop (lam + 1)) := by
      rw [PMF.map_apply, tsum_eq_single (w.drop (lam + 1))]
      · split_ifs <;> simp
      · intro r hr
        refine ite_eq_right fun heq => ?_
        exfalso
        apply hr
        have hd := congrArg (List.drop (lam + 1)) heq
        simpa only [show w.take lam ++ b :: r = (w.take lam ++ [b]) ++ r by simp,
          List.drop_left' (show (w.take lam ++ [b]).length = lam + 1 by simp [hlen])] using hd.symm
    have h1 := uniformList_apply_le lam (w.take lam)
    have h2 := le_trans hin (uniformList_apply_le N (w.drop (lam + 1)))
    rw [one_div] at h1 h2
    have hmul : ((2 : ENNReal) ^ lam)⁻¹ * ((2 : ENNReal) ^ N)⁻¹ =
        ((2 : ENNReal) ^ (lam + N))⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
        ← pow_add]
    exact (mul_le_mul' h1 h2).trans_eq hmul
  · have h0 : uniformList lam (w.take lam) = 0 := by rw [uniformList_apply, ite_eq_right hlen]
    rw [h0, zero_mul]
    exact bot_le

/-- Unconditional statistical separation for every generator `G : List Bool → List Bool` at depth
`d + 1`: an unbounded distinguisher achieves advantage at least
`1 - (2 : ℝ≥0)⁻¹ ^ (d * lam + (d + 1) * m + 2 * d + m + 2) ≥ 3 / 4`. -/
theorem dcf_singleKey_statistical_advantage_ge (G : List Bool → List Bool) (m d : ℕ) (b : Bool)
    (α : BitString (d + 1)) (β_lt β_eq : ZMod (2 ^ m)) (lam : ℕ) :
    1 - (2 : ℝ≥0)⁻¹ ^ (d * lam + (d + 1) * m + 2 * d + m + 2) ≤
      Game.advantage
        (dcfSingleKeyRealGame G m (d + 1) b α β_lt β_eq
          (dcfSupportDistinguisher G m d b α β_lt β_eq) lam)
        (dcfSingleKeyIdealGame m (d + 1) b
          (dcfSupportDistinguisher G m d b α β_lt β_eq) lam) := by
  let S : Finset (List Bool) := Finset.univ.image
    (dcfRealKeyOfSeeds G lam m (d + 1) b α β_lt β_eq)
  have hreal := dcfSingleKeyRealGame_eq_pure_true G b α β_lt β_eq
      (dcfSupportDistinguisher G m d b α β_lt β_eq) lam fun s₀ s₁ => by
    let p := dcfGenCWs G lam m (fun s => wordToZModPow2 m (List.ofFn s))
      (fun s => wordToZModPow2 m (List.ofFn s)) β_lt β_eq (d + 1) α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
    have hmem : encodeDCFKey m (d := d + 1)
        (if b then ⟨s₁, true, p.1, p.2⟩ else ⟨s₀, false, p.1, p.2⟩) ∈ S :=
      Finset.mem_image.mpr ⟨(s₀, s₁), Finset.mem_univ _, by
        simp only [dcfRealKeyOfSeeds]; cases b <;> rfl⟩
    exact congrArg pure (decide_eq_true hmem)
  let N := (d + 1) * (lam + m + 2) + m
  let K := d * lam + (d + 1) * m + 2 * d + m + 2
  have hcard : (S.card : ENNReal) ≤ (2 : ENNReal) ^ (2 * lam) := by
    have h2 : Fintype.card (BitString lam × BitString lam) = 2 ^ (2 * lam) := by
      simp [Fintype.card_prod, two_mul, pow_add]
    exact_mod_cast (Finset.card_image_le (s := Finset.univ)
      (f := dcfRealKeyOfSeeds G lam m (d + 1) b α β_lt β_eq)).trans_eq h2
  have hideal : Game.succProbability (dcfSingleKeyIdealGame m (d + 1) b
      (dcfSupportDistinguisher G m d b α β_lt β_eq) lam) ≤ (2 : ℝ≥0)⁻¹ ^ K := by
    let p := ProbComp.eval (uniformDCFKeyWord (d + 1) m lam b)
    have hsum : (dcfSingleKeyIdealGame m (d + 1) b
        (dcfSupportDistinguisher G m d b α β_lt β_eq) lam) true = ∑ w ∈ S, p w := by
      simp only [dcfSingleKeyIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
        PMF.bind_apply, dcfSupportDistinguisher, ProbComp.eval_pure, PMF.pure_apply, eq_comm]
      rw [tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun w hw => ?_
        rw [decide_eq_true hw]; simp [p]
      · intro w hw; rw [decide_eq_false hw]; simp
    have hle : ∑ w ∈ S, p w ≤ ((2 : ENNReal) ^ K)⁻¹ := by
      have hlenEq : lam + N = 2 * lam + K := by dsimp only [N, K]; ring
      calc ∑ w ∈ S, p w
          ≤ ∑ _w ∈ S, ((2 : ENNReal) ^ (lam + N))⁻¹ :=
            Finset.sum_le_sum fun w _ => uniformDCFKeyWord_apply_le (d + 1) m lam b w
        _ ≤ (2 : ENNReal) ^ (2 * lam) * ((2 : ENNReal) ^ (lam + N))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard bot_le
        _ = ((2 : ENNReal) ^ K)⁻¹ := by
            rw [hlenEq, pow_add, ENNReal.mul_inv (Or.inl (by simp))
              (Or.inl (ENNReal.pow_ne_top (by norm_num))), ← mul_assoc,
              ENNReal.mul_inv_cancel (by simp) (ENNReal.pow_ne_top (by norm_num)), one_mul]
    rw [inv_pow]
    ennreal_to_nnreal [Game.succProbability, hsum] using hle
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hideal 1

/-- No concrete `Game.IndistinguishableWithin` bound strictly below
`1 - (2 : ℝ≥0)⁻¹ ^ (d * lam + (d + 1) * m + 2 * d + m + 2)` can hold for any generator `G` against
a resource predicate admitting `dcfSupportDistinguisher`. -/
theorem not_dcf_singleKey_statisticallyIndistinguishableWithin {Resource : Type*}
    (G : List Bool → List Bool) (m d : ℕ) (b : Bool) (α : BitString (d + 1))
    (β_lt β_eq : ZMod (2 ^ m)) {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hadmit : Within lam r (dcfSupportDistinguisher G m d b α β_lt β_eq))
    (hε : ε lam r < 1 - (2 : ℝ≥0)⁻¹ ^ (d * lam + (d + 1) * m + 2 * d + m + 2)) :
    ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame G m (d + 1) b α β_lt β_eq)
        (dcfSingleKeyIdealGame m (d + 1) b) Within ε :=
  Game.IndistinguishableWithin.not_of_lt lam r (dcfSupportDistinguisher G m d b α β_lt β_eq)
    hadmit (lt_of_lt_of_le hε (dcf_singleKey_statistical_advantage_ge G m d b α β_lt β_eq lam))

end Cslib.Crypto.Protocols.MPC.DCF
