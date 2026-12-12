/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize

/-!
# Level `0 ↔ 1` Coordinate Steps on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`).
Specializes `RouterEvalProg` and `TrinomialEvalProg` (`RouterLevelLayout`, `IdLevelLayout`,
`routerThenId_framedTriple`, `idThenRouter_framedTriple`) to the level `0 ↔ 1` coordinate
pipeline in `TreeRouting.lean` over `LevelCoordWord` (`node`, `id`, `quot`):

* **Level `0 ↔ 1` conversion (`primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`)**:
  realizes `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse without forming
  multi-word `xL + 2 ^ s₀ * xR`, certified with concrete `Memory.FramedTriple` specs,
  parameter-free `Realizes .exact` certificates, `TreeRouting` refinements
  (`primZeroToCoordOneGenProg_refines`, `coordOneToPrimZeroGenProg_refines`), and round-trip
  correctness (`primZeroOne_roundtrip_framedTriple`).

## Main definitions

* `LevelCoordWord`: 3-word `(node, id, quot)` coordinate matching `TreeSchedule.LevelCoord`.
* `PrimZeroOneParams`, `primZeroToCoordOneGenProg`, `PrimZeroToCoordOnePre`,
  `coordOneToPrimZeroGenProg`, `CoordOneToPrimZeroPre`: level `0 ↔ 1` parameters, forward/inverse
  programs, and safety domains.

## Main results

* `primZeroToCoordOneGenProg_framedTriple`, `realizes_primZeroToCoordOneGen`,
  `coordOneToPrimZeroGenProg_framedTriple`, `realizes_coordOneToPrimZeroGen`,
  `primZeroOne_roundtrip_framedTriple`: concrete framed specs, `Realizes .exact` certificates, and
  round-trip correctness for `0 ↔ 1`.
* `primZeroToCoordOneGenProg_refines`, `coordOneToPrimZeroGenProg_refines`: exact refinement of
  `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse via `extractRouterSeed`,
  `extractIdSeed`, `RouterLevelLayout`, and `IdLevelLayout`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

/-! ## Section 1: Level `0 ↔ 1` conversion -/

/-- 3-word register representation of a level-`ℓ` coordinate matching `TreeSchedule.LevelCoord`. -/
structure LevelCoordWord where
  /-- Node index at level `ℓ`. -/
  node : ℕ
  /-- Compressed ID at level `ℓ`. -/
  id : ℕ
  /-- Quotient at level `ℓ`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `LevelCoordWord`. -/
word_enc_structure encLevelCoordWord : LevelCoordWord where
  node : wordWords, id : wordWords, quot : wordWords

instance : WordEncoding LevelCoordWord := ⟨3, encLevelCoordWord⟩

/-- Minimal 4-field runtime parameter record for level `0 ↔ 1` conversion. -/
structure PrimZeroOneParams where
  /-- Top-level (`ℓ = 0`) router parameters. -/
  topRouter : RouterEvalParams
  /-- Starting bit offset of level-1 node seeds in `streamBase`. -/
  lvl1BaseBitOff : ℕ
  /-- Stride in bits between level-1 ID seed slots (`P.nodeHashSeedBits 1` in a full-node layout;
  ID seed width in an ID-only array). -/
  lvl1NodeSeedBits : ℕ
  /-- Level-1 ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden at runtime;
  `sOut = P.idBits 1`). -/
  idTriTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 30-word register encoding of `PrimZeroOneParams`. -/
word_enc_structure encPrimZeroOneParams : PrimZeroOneParams where
  topRouter : encRouterEvalParams, lvl1BaseBitOff : wordWords,
  lvl1NodeSeedBits : wordWords, idTriTemplate : encTrinomialEvalParams

instance : WordEncoding PrimZeroOneParams := ⟨30, encPrimZeroOneParams⟩

private theorem routerRound_clientResult_fits {w : ℕ} {rp : RouterEvalParams} {zVal : ℕ}
    {s : Memory.State} (hr_pre : RouterRoundPre w (rp, zVal) s) (hwf : Memory.WellFormed w s) :
    Fits w ((Memory.spec 0).clientResult s (routerRoundGenProg (rp, zVal))) := by
  dsimp only [RouterRoundPre] at hr_pre
  by_cases h1 : rp.usesDoubleTab = 1
  · rw [ite_eq_left h1] at hr_pre
    obtain ⟨totalBits, hw_eq, _, hM_le, _, _, hbd, hfr⟩ := hr_pre
    have hr_val : RouterRoundValid w totalBits 0 rp s :=
      ⟨fun _ => hw_eq, fun _ => hbd, fun _ => hfr,
        fun h => absurd h1 h, fun h => absurd h1 h, fun h => absurd h1 h⟩
    have hft := routerRoundGenProg_framedTriple hr_val (fun h => absurd h1 h)
      (fun h => absurd h1 h) hwf (z := ⟨zVal, Nat.lt_succ_self zVal⟩)
    obtain ⟨_, _, _, hr_res, _⟩ := framedTriple_iff_realization.mp hft
    rw [hr_res]
    dsimp only [routerRoundEval]
    rw [dite_eq_left h1]
    exact (doubleTabHash _ _ _ _ _ _ _ _).isLt.trans_le (Nat.pow_le_pow_right two_pos hM_le)
  · rw [ite_eq_right h1] at hr_pre
    obtain ⟨totalBits, t_step, hvp, htab, hz_fit, hz_deg, hfit_deg⟩ := hr_pre
    have hr_val : RouterRoundValid w totalBits t_step rp s :=
      ⟨fun h => absurd h h1, fun h => absurd h h1, fun h => absurd h h1,
        fun _ => hvp, fun _ => htab, fun _ => hfit_deg⟩
    have hft := routerRoundGenProg_framedTriple hr_val (fun _ => hz_fit) (fun _ => hz_deg) hwf
      (z := ⟨zVal, Nat.lt_succ_self zVal⟩)
    obtain ⟨_, _, _, hr_res, _⟩ := framedTriple_iff_realization.mp hft
    rw [hr_res]
    dsimp only [routerRoundEval]
    rw [dite_eq_right h1]
    exact (trinomialPolyHash _ _ _ _ _ _).isLt.trans
      (Nat.pow_lt_pow_right Nat.one_lt_two hvp.sOut_lt_w)

/-- Forward `0 → 1` routing step `(xL, xR) ↦ ⟨u₁, id₁, q₁⟩`. -/
def primZeroToCoordOneGenProg :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.Prog LevelCoordWord
  | (p, (xL, xR)) => do
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    let u1 := xL ^^^ f0
    let maskId1 := (1 <<< p.idTriTemplate.sOut) - 1
    let primL := xR &&& maskId1
    let primR := xR >>> p.idTriTemplate.sOut
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (id1, q1) ← idCompressorGenProg (tp1, (primL, primR))
    pure ⟨u1, id1, q1⟩

/-- Safety domain for `primZeroToCoordOneGenProg`. -/
@[expose] def PrimZeroToCoordOnePre (w : ℕ) :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.State → Prop
  | (p, (xL, xR)), s =>
    RouterRoundPre w (p.topRouter, xR) s ∧
    ∀ u1, u1 = xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (p.topRouter, xR)) →
      IdCompressorPre w
        ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits },
          (xR &&& (2 ^ p.idTriTemplate.sOut - 1), xR >>> p.idTriTemplate.sOut))
        ((Memory.spec 0).clientState s (routerRoundGenProg (p.topRouter, xR)))

/-- Concrete `Memory.FramedTriple` specification of `primZeroToCoordOneGenProg`. -/
theorem primZeroToCoordOneGenProg_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w xR.val)
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 → xR.val < 2 ^ (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idTriTemplate.sOut < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idTriTemplate.sOut))
    (hprimR_deg : xR.val >>> p.idTriTemplate.sOut < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate)) :
    let u1 := xL ^^^ f0
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    let θ_id := extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xR.val &&& (2 ^ p.idTriTemplate.sOut - 1)
    let primR : Fin U_I := ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩
    let id1 := primL ^^^ (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut θ_id primR).val
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL, xR.val)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = ⟨u1, id1, primR.val⟩ ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hf0
  have hcomp := routerThenId_framedTriple
    (zR := xR) (zI := ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩)
    (xL' := xR.val &&& (2 ^ p.idTriTemplate.sOut - 1))
    (fun f_r r => (⟨xL ^^^ f_r, r.1, r.2⟩ : LevelCoordWord))
    hr hxR_fit hxR_deg hvpI htabI hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul
    (fun f_r => idCompressorGenProg
      ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f_r) * p.lvl1NodeSeedBits },
        (xR.val &&& (2 ^ p.idTriTemplate.sOut - 1), xR.val >>> p.idTriTemplate.sOut)))
    (fun f_r hf => by
      dsimp only
      rw [hf])
  simpa only [primZeroToCoordOneGenProg, Nat.shiftLeft_eq, one_mul] using hcomp

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`primZeroToCoordOneGenProg`. -/
theorem realizes_primZeroToCoordOneGen :
    Realizes .exact primZeroToCoordOneGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := LevelCoordWord))
      PrimZeroToCoordOnePre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen]
  all_goals (
    rcases d with ⟨p, ⟨xL, xR⟩⟩
    dsimp only at *
    obtain ⟨hr_pre, hcont⟩ := h
    have hid_pre := hcont _ rfl
    have hid_pre' := hid_pre
    obtain ⟨totalBitsI, t_stepI, hvpI, _⟩ := hid_pre'
    have hxL_fit : Fits w xL := by
      have h10 := hwords (Fin.natAdd (WordEncoding.width PrimZeroOneParams)
        (Fin.castAdd (WordEncoding.width ℕ) 0))
      change Fits w (appendWords (WordEncoding.encode (α := PrimZeroOneParams))
        (appendWords (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)))
        (p, (xL, xR))
        (Fin.natAdd (WordEncoding.width PrimZeroOneParams)
          (Fin.castAdd (WordEncoding.width ℕ) 0))) at h10
      rw [appendWords_natAdd, appendWords_castAdd] at h10
      exact h10
    have hu1_fit :
        Fits w (xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (p.topRouter, xR))) :=
      Nat.xor_lt_two_pow hxL_fit (routerRound_clientResult_fits hr_pre hmem)
    have hpow_id : Fits w (2 ^ p.idTriTemplate.sOut) :=
      Nat.pow_lt_pow_right Nat.one_lt_two hvpI.sOut_lt_w
    have hoff_fit :
        Fits w (p.lvl1BaseBitOff + (xL ^^^ (Memory.spec 0).clientResult s
          (routerRoundGenProg (p.topRouter, xR))) * p.lvl1NodeSeedBits) :=
      hvpI.fits_totalBits.of_le (by
        have := hvpI.seed_end_le
        dsimp only at this
        omega))
  all_goals try rw [Nat.shiftLeft_eq, one_mul]
  all_goals first
    | exact hr_pre
    | exact hu1_fit
    | exact hpow_id
    | exact Nat.one_le_two_pow
    | exact hoff_fit
    | exact hid_pre

/-- Inverse `1 → 0` routing step `⟨u₁, id₁, q₁⟩ ↦ (xL, xR)` without forming `xL + 2 ^ s₀ * xR`. -/
def coordOneToPrimZeroGenProg :
    PrimZeroOneParams × LevelCoordWord → Memory.Prog (ℕ × ℕ)
  | (p, c) => do
    let childOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (primL, _) ← idCompressorGenProg (tp1, (c.id, c.quot))
    let xR := primL + (c.quot <<< p.idTriTemplate.sOut)
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    pure (c.node ^^^ f0, xR)

/-- Safety domain for `coordOneToPrimZeroGenProg`. -/
@[expose] def CoordOneToPrimZeroPre (w : ℕ) :
    PrimZeroOneParams × LevelCoordWord → Memory.State → Prop
  | (p, c), s =>
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    IdCompressorPre w (tp1, (c.id, c.quot)) s ∧
    ∀ primL,
      primL = ((Memory.spec 0).clientResult s (idCompressorGenProg (tp1, (c.id, c.quot)))).1 →
      Fits w (primL + (c.quot <<< p.idTriTemplate.sOut)) ∧
      RouterRoundPre w (p.topRouter, primL + (c.quot <<< p.idTriTemplate.sOut))
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (c.id, c.quot))))

/-- Concrete `Memory.FramedTriple` specification of `coordOneToPrimZeroGenProg`. -/
theorem coordOneToPrimZeroGenProg_framedTriple
    {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {p : PrimZeroOneParams} {c : LevelCoordWord} {hq : c.quot < U_I} {s₀ : Memory.State}
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hq_fit : Fits w c.quot) (hq_deg : c.quot < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI))
    (primL : ℕ)
    (hprimL : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
      let θ_id := extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
        t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = c.id ^^^ (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut θ_id ⟨c.quot, hq⟩).val)
    (hxR_lt : primL + (c.quot <<< p.idTriTemplate.sOut) < U_R)
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w (primL + (c.quot <<< p.idTriTemplate.sOut)))
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 →
      primL + (c.quot <<< p.idTriTemplate.sOut) < 2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_clmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter))
    (hwf₀ : Memory.WellFormed w s₀) :
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    let xR : Fin U_R := ⟨primL + (c.quot <<< p.idTriTemplate.sOut), hxR_lt⟩
    let f0 := routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR
    Memory.FramedTriple w s₀ (coordOneToPrimZeroGenProg (p, c))
      (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      fun r t =>
        r = (c.node ^^^ f0, xR.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hprimL
  exact idThenRouter_framedTriple
    (tp_id := { p.idTriTemplate with
      seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits })
    (xL' := c.id) (zI := ⟨c.quot, hq⟩) (rp := p.topRouter)
    (zR := ⟨_, hxR_lt⟩) (fun pL f0 => (c.node ^^^ f0, pL + (c.quot <<< p.idTriTemplate.sOut)))
    hvpI htabI hq_fit hq_deg hfit_degI hwf₀ hr hxR_fit hxR_deg hdisj_stream hdisj_clmul
    (fun r => routerRoundGenProg (p.topRouter, r.1 + (c.quot <<< p.idTriTemplate.sOut)))
    (fun pL hpL => by rw [hpL])

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`coordOneToPrimZeroGenProg`. -/
theorem realizes_coordOneToPrimZeroGen :
    Realizes .exact coordOneToPrimZeroGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × LevelCoordWord))
      (WordEncoding.encode (α := ℕ × ℕ))
      CoordOneToPrimZeroPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨p, c⟩
    dsimp only at *
    obtain ⟨hid_pre, hcont⟩ := h
    have hid_pre' := hid_pre
    obtain ⟨totalBitsI, t_stepI, hvpI, htabI, hq_fit, hq_deg, hfit_degI⟩ := hid_pre'
    obtain ⟨hxR_fit, hr_pre⟩ := hcont _ rfl
    have hoff_fit : Fits w (p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits) :=
      hvpI.fits_totalBits.of_le (by
        have := hvpI.seed_end_le
        dsimp only at this
        omega)
    have hc_node : Fits w c.node := by
      have h0 := hwords (Fin.natAdd (WordEncoding.width PrimZeroOneParams) 0)
      change Fits w (appendWords (WordEncoding.encode (α := PrimZeroOneParams))
        (WordEncoding.encode (α := LevelCoordWord)) (p, c)
        (Fin.natAdd (WordEncoding.width PrimZeroOneParams) 0)) at h0
      rw [appendWords_natAdd] at h0
      exact h0
    have hftI := idCompressorGenProg_framedTriple hvpI hmem htabI hq_fit hq_deg hfit_degI
      (xL := c.id) (z := ⟨c.quot, Nat.lt_succ_self c.quot⟩)
    obtain ⟨_, _, _, _, _, hwf₁⟩ := framedTriple_iff_realization.mp hftI
    have hxL_fit := Nat.xor_lt_two_pow hc_node (routerRound_clientResult_fits hr_pre hwf₁))
  all_goals first
    | exact hoff_fit
    | exact hid_pre
    | exact hxR_fit
    | exact hr_pre
    | exact hxL_fit

/-! ## Section 2: Forward-then-inverse round-trip correctness -/

/-- Forward-then-inverse level `0 → 1 → 0` round-trip correctness when each call's seed stream and
lookup table are disjoint from the other call's scratch region (the router and ID-compressor scratch
sets themselves may overlap or coincide), with XOR cancellation in each direction from repeating the
same round value. -/
theorem primZeroOne_roundtrip_framedTriple
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w xR.val)
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 → xR.val < 2 ^ (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idTriTemplate.sOut < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idTriTemplate.sOut))
    (hprimR_deg : xR.val >>> p.idTriTemplate.sOut < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate))
    (hdisj_rstream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_rclmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter)) :
    let u1 := xL ^^^ f0
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀
      (do
        let c ← primZeroToCoordOneGenProg (p, (xL, xR.val))
        coordOneToPrimZeroGenProg (p, c))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg +
        (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter))
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = (xL, xR.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro u1 tp1
  have hF := primZeroToCoordOneGenProg_framedTriple (xL := xL) (xR := xR) (p := p)
    hr hxR_fit hxR_deg f0 hf0 hvpI htabI hprimR_lt hprimR_fit hprimR_deg hfit_degI hwf₀
    hdisj_stream hdisj_clmul
  refine hF.call subset_rfl fun c₁ t₁ ⟨hc₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hc₁]
  obtain ⟨hθI, htab₁, hr₁', hdisj_sR⟩ := routerId_roundtrip_transport hr hvpI htabI hmod₁
    hdisj_stream hdisj_clmul hdisj_rstream hdisj_rclmul
  have hxR_rec := Nat.and_two_pow_sub_one_add_shiftRight_shiftLeft xR.val p.idTriTemplate.sOut
  set f1 := (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut
    (extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg t_stepI w
      hvpI.two_mul_halfLimbs_mul_cEff s₀.mem)
    ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩).val
  have hInv := coordOneToPrimZeroGenProg_framedTriple (U_R := U_R)
    (c := ⟨xL ^^^ f0, (xR.val &&& (2 ^ p.idTriTemplate.sOut - 1)) ^^^ f1,
      xR.val >>> p.idTriTemplate.sOut⟩)
    (hq := hprimR_lt) (hvpI := hvpI.with_frontier hfr₁.symm.le) (htabI := htab₁)
    hprimR_fit hprimR_deg hfit_degI (xR.val &&& (2 ^ p.idTriTemplate.sOut - 1))
    (by
      dsimp only
      rw [hθI, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hxR_rec.symm ▸ xR.isLt) hr₁'
    (fun h0 => hxR_rec.symm ▸ hxR_fit h0) (fun h0 => hxR_rec.symm ▸ hxR_deg h0)
    hdisj_rstream hdisj_rclmul hwf₁
  refine (hInv.frame_mono (Set.union_comm _ _).subset).mono le_rfl
    fun r t ⟨hr_res, hfr, hwf⟩ => ?_
  have hf0_eq := hr.eval_eq_of_modifies (hr.w_pos hwf₀) hmod₁ hdisj_sR
    ⟨_, hxR_rec.symm ▸ xR.isLt⟩
  refine ⟨?_, hfr.trans hfr₁, hwf⟩
  rw [hr_res]
  dsimp only
  rw [hf0_eq, show (⟨_, hxR_rec.symm ▸ xR.isLt⟩ : Fin U_R) = xR from Fin.ext hxR_rec,
    ← hf0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_rec]

/-! ## Section 3: Refinement of `TreeRouting.lean` coordinate equivalences -/

private theorem primZeroOne_fwd_coords {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off lvl1Off lvl1Bits n_clmul w : ℕ} {mem : ℕ → ℕ}
    (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w mem)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (lvl1Off + c.node.val * lvl1Bits) n_clmul w mem) :
    let p1 := seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))
    let c := seeds.primOneToCoordOneEquiv p1
    let f0 := (P.routerRound 0 (extractRouterSeed P 0 streamBase lvl0Off n_clmul w mem) xR).val
    let idS1 := extractIdSeed P 1 streamBase (lvl1Off + c.node.val * lvl1Bits) n_clmul w mem
    c.node.val = xL.val ^^^ f0 ∧
    p1.2.1.val = xR.val &&& (2 ^ P.idBits 1 - 1) ∧
    p1.2.2.val = xR.val >>> P.idBits 1 ∧
    c.id.val = p1.2.1.val ^^^ (FeistelPerm.idCompressorRound (P.idBits 1) (P.idCompRightUniv 1)
      idS1 p1.2.2).val ∧
    c.quot.val = xR.val >>> P.idBits 1 := by
  intro p1 c f0 idS1
  have ha := TreeSchedule.SeedAssignment.primOneToCoordOneEquiv_apply seeds p1
  have hnode : c.node = p1.1 := congrArg TreeSchedule.LevelCoord.node ha
  have hu1 : c.node.val = xL.val ^^^ f0 := by
    rw [hnode, TreeSchedule.SeedAssignment.primZeroToOneEquiv_fst, h0_seed]
    dsimp only [extractNodeSeed, TreeSchedule.routerSeedOfNodeSeed]
    rw [P.val_childNodeEquiv, Fin.val_mk, Nat.zero_shiftLeft, Nat.zero_add,
      FeistelPerm.val_feistelHead]
  have hsnd := TreeSchedule.SeedAssignment.primZeroToOneEquiv_snd seeds
    (⟨0, P.numNodes_pos 0⟩, (xL, xR))
  dsimp only at hsnd
  have hp1_1 : p1.2.1.val = xR.val &&& (2 ^ P.idBits 1 - 1) := by
    dsimp only [p1]
    rw [hsnd]
    refine (FeistelPerm.val_mixedDomainEquiv_fst _ _ _).trans ?_
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyLow,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp1_2 : p1.2.2.val = xR.val >>> P.idBits 1 := by
    dsimp only [p1]
    rw [hsnd]
    refine (FeistelPerm.val_mixedDomainEquiv_snd _ _ _).trans ?_
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyQuotient,
      Nat.shiftRight_eq_div_pow]
  have hid : c.id.val = p1.2.1.val ^^^ (FeistelPerm.idCompressorRound (P.idBits 1)
      (P.idCompRightUniv 1) idS1 p1.2.2).val := by
    have h := congrArg (fun q => q.id.val) ha
    dsimp only [FeistelPerm.feistelPair] at h
    rw [h, FeistelPerm.val_feistelHead, ← hnode, h1_seed]
  have hquot : c.quot.val = xR.val >>> P.idBits 1 :=
    (congrArg (fun q => q.quot.val) ha).trans hp1_2
  exact ⟨hu1, hp1_1, hp1_2, hid, hquot⟩

/-- `primZeroToCoordOneGenProg` refines `primZeroToOneEquiv.trans primOneToCoordOneEquiv` on
seeds extracted via `extractNodeSeed` and `extractIdSeed`. -/
theorem primZeroToCoordOneGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsR totalBitsI : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : Fits w xR.val)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate)) :
    let c := seeds.primOneToCoordOneEquiv
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL.val, xR.val)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = ⟨c.node.val, c.id.val, c.quot.val⟩ ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set c := seeds.primOneToCoordOneEquiv
    (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
  obtain ⟨hu1_eq, hp1_1, hp1_2, hid1_eq, hquot_eq⟩ :=
    primZeroOne_fwd_coords seeds xL xR h0_seed h1_seed
  have hr_val := routerLevelLayout_valid hR_lay
  have hf0 := routerRound_eq_extractRouterSeed (mem := s₀.mem) hR_lay.toRouterLevelAgree
    hr_val.deg_eq xR
  have hprimR_lt : xR.val >>> p.idTriTemplate.sOut < P.idCompRightUniv 1 := by
    rw [hI_lay.sOut_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (xR.isLt.trans_eq (by
      dsimp only [TreeSchedule.routerRightUniv, TreeSchedule.idCompRightUniv]
      simp only [↓reduceIte, Nat.le_refl]))
  have hid_eq := idCompressor_eq_extractIdSeed (w := w) (mem := s₀.mem)
    hI_lay.toTrinomialLevelAgree hI_lay.vp.two_mul_halfLimbs_mul_cEff
    ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩
  have hft := primZeroToCoordOneGenProg_framedTriple (xL := xL.val) (xR := xR) (p := p)
    hr_val (fun _ => hxR_fit) (fun _ => xR.isLt.trans_le (le_two_pow_trinomialDeg _ _))
    _ hf0 (by
      rw [← hu1_eq]
      exact hI_lay.vp) hI_lay.tab hprimR_lt
    (hxR_fit.of_le (Nat.shiftRight_le _ _)) (hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _))
    (idLevelLayout_fit_deg hI_lay) hwf₀ hdisj_stream hdisj_clmul
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hxR_low : xR.val &&& (2 ^ p.idTriTemplate.sOut - 1) =
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))).2.1.val := by
    rw [hI_lay.sOut_eq, hp1_1]
  have hp1_fin : (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))).2.2 =
      ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩ :=
    Fin.ext (hp1_2.trans (congrArg (xR.val >>> ·) hI_lay.sOut_eq.symm))
  rw [hr, LevelCoordWord.mk.injEq]
  refine ⟨hu1_eq.symm, ?_, ?_⟩
  · have hθ := congrArg (fun u => extractTrinomialSeed p.idTriTemplate.streamBase
        (p.lvl1BaseBitOff + u * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
        p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg
        (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) w
        hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) hu1_eq.symm
    have htri_eq := congrArg (fun θ => (trinomialPolyHash
        (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) p.idTriTemplate.kDeg
        (P.idCompRightUniv 1) p.idTriTemplate.sOut θ
        ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩).val) hθ
    rw [htri_eq, hxR_low, ← hid_eq, ← hp1_fin, ← hid1_eq]
  · dsimp only
    rw [hI_lay.sOut_eq, ← hquot_eq]

/-- `coordOneToPrimZeroGenProg` refines `(primZeroToOneEquiv.trans primOneToCoordOneEquiv).symm`
on seeds extracted via `extractNodeSeed` and `extractIdSeed`. -/
theorem coordOneToPrimZeroGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsI totalBitsR : ℕ} {p : PrimZeroOneParams}
    {c : P.LevelCoord 1} {s₀ : Memory.State}
    (h1_seed :
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : let (_, _, xR0) :=
        (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
      Fits w xR0.val)
    (hdisj_stream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_clmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter))
    (hwf₀ : Memory.WellFormed w s₀) :
    let (_, xL0, xR0) := (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀
      (coordOneToPrimZeroGenProg (p, ⟨c.node.val, c.id.val, c.quot.val⟩))
      (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      fun r t => r = (xL0.val, xR0.val) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set p0 := (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
  change Fits w p0.2.2.val at hxR_fit
  change Memory.FramedTriple w s₀ _ _ _ fun r t =>
    r = (p0.2.1.val, p0.2.2.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t
  have hfwd : seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0) = c :=
    (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).apply_symm_apply c
  have hc_sub : (⟨0, P.numNodes_pos 0⟩, (p0.2.1, p0.2.2)) = p0 :=
    Prod.ext (Subsingleton.elim _ _).symm rfl
  obtain ⟨hc_node, hp1_1, hp1_2, hid_eq, hq_eq⟩ := primZeroOne_fwd_coords seeds p0.2.1 p0.2.2
    h0_seed (hc_sub.symm ▸ hfwd ▸ h1_seed)
  rw [hc_sub] at hc_node hp1_1 hp1_2 hid_eq hq_eq
  change (seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0)).node.val = _ at hc_node
  change (seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0)).id.val = _ at hid_eq
  change (seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv p0)).quot.val = _ at hq_eq
  rw [hfwd] at hc_node hid_eq hq_eq
  have hr_val := routerLevelLayout_valid hR_lay
  have hid_comp := idCompressor_eq_extractIdSeed (w := w) (mem := s₀.mem)
    hI_lay.toTrinomialLevelAgree hI_lay.vp.two_mul_halfLimbs_mul_cEff
    (seeds.primZeroToOneEquiv p0).2.2
  have hq_fin : (⟨c.quot.val, c.quot.isLt⟩ : Fin (P.idCompRightUniv 1)) =
      (seeds.primZeroToOneEquiv p0).2.2 := Fin.ext (hq_eq.trans hp1_2.symm)
  have hprimL_eq : (seeds.primZeroToOneEquiv p0).2.1.val = c.id.val ^^^
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) p.idTriTemplate.kDeg
        (P.idCompRightUniv 1) p.idTriTemplate.sOut
        (extractTrinomialSeed p.idTriTemplate.streamBase
          (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits) p.idTriTemplate.cEff
          p.idTriTemplate.halfLimbs p.idTriTemplate.kDeg
          (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) w
          hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) ⟨c.quot.val, c.quot.isLt⟩).val := by
    rw [hid_eq, hq_fin, hid_comp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hxR_eq : (seeds.primZeroToOneEquiv p0).2.1.val + (c.quot.val <<< p.idTriTemplate.sOut) =
      p0.2.2.val := by
    rw [hp1_1, hq_eq, hI_lay.sOut_eq]
    exact Nat.and_two_pow_sub_one_add_shiftRight_shiftLeft _ _
  have hq_fit : Fits w c.quot.val := by
    rw [hq_eq]
    exact hxR_fit.of_le (Nat.shiftRight_le _ _)
  have hft := coordOneToPrimZeroGenProg_framedTriple (p := p)
    (c := ⟨c.node.val, c.id.val, c.quot.val⟩) (hq := c.quot.isLt) hI_lay.vp hI_lay.tab hq_fit
    (c.quot.isLt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hI_lay) _ hprimL_eq
    (hxR_eq.symm ▸ p0.2.2.isLt) hr_val
    (fun _ => hxR_eq.symm ▸ hxR_fit)
    (fun _ => (hxR_eq.symm ▸ p0.2.2.isLt).trans_le (le_two_pow_trinomialDeg _ _))
    hdisj_stream hdisj_clmul hwf₀
  refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  have hr0 := routerRound_eq_extractRouterSeed (mem := s₀.mem) hR_lay.toRouterLevelAgree
    hr_val.deg_eq p0.2.2
  rw [hr]
  dsimp only
  rw [show (⟨(seeds.primZeroToOneEquiv p0).2.1.val + c.quot.val <<< p.idTriTemplate.sOut,
      hxR_eq.symm ▸ p0.2.2.isLt⟩ : Fin (P.routerRightUniv 0)) = p0.2.2 from Fin.ext hxR_eq,
    ← hr0, hc_node, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hxR_eq]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg

end
