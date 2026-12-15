/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.Computability.WordRAM.FourRussians.Realize
import CslibFrontier.Computability.WordRAM.FourRussians.RealizeWitness
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic -- shake: keep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Tactic.FinCases

/-!
# Four-Russians BitOp Predicates, Realization Bridge, and Witness Tests

Covers runtime input-width capping and out-of-domain faults in `extendBitOps` / `capBitOps`,
concrete non-trivial `BitOp` evaluations (`popcountBitOp`, `countZerosBitOp`), `BitOpPre` and
`bitOpProg` boundary and `bitOpProg_spec` checks (including constant-cap
`MixedOpFamily.toWidthBasis` agreement, extended-basis `realize` checks over `extendBitOps`,
`MixedOpFamily.toBasis`, and `MixedOpFamily.toWidthBasis`, and end-to-end lowering of a
`Memory.read` plus `bitOpProg` client to `Code .standard`), and
`Memory.Prog` constructor witnesses for `LookupTableCompatible.of_realizes` and zero-round
`FriendlyAt.of_rounds`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansDefs

open Cslib.WordRAM Cslib.WordRAM.FourRussians

private def sampleBitOp : BitOp := fun k x => k + x.val % 2

/-! ## Runtime `capBitOps` fault semantics and concrete `BitOp` checks -/

example : (extendBitOps .standard ![sampleBitOp] (fun _ => some 2)).interp 16 (.inr 0) ![3, 5] =
    none := rfl

example : (extendBitOps .standard ![sampleBitOp] (fun _ => some 2)).interp 16 (.inr 0) ![2, 4] =
    none := rfl

example : (extendBitOps .standard ![sampleBitOp] (fun _ => some 2)).interp 16 (.inr 0) ![2, 3] =
    some 3 := rfl

example : (capBitOps 1 (.op (.alu (.inr 0) 0 ![1, 2])) :
    Code (extendBitOps .standard ![sampleBitOp] (fun _ => some 1)) 3).eval 16 1
      ((Data.init []).set 1 2 |>.set 2 3) = none := by
  decide

example : (extendBitOps .standard ![sampleBitOp, popcountBitOp] ![some 1, none]).interp 16
    (.inr 0) ![2, 3] = none := by
  decide

example : (extendBitOps .standard ![sampleBitOp, popcountBitOp] ![some 1, none]).interp 16
    (.inr 1) ![4, 13] = some 3 := by
  decide

example : popcountBitOp 0 ⟨0, by decide⟩ = 0 := by decide
example : popcountBitOp 4 ⟨13, by decide⟩ = 3 := by decide
example : countZerosBitOp 0 ⟨0, by decide⟩ = 0 := by decide
example : countZerosBitOp 4 ⟨13, by decide⟩ = 1 := by decide
example : countZerosBitOp 2 ⟨1, by decide⟩ = 1 := by decide
example : countZerosBitOp 4 ⟨1, by decide⟩ = 3 := by decide

section

open Cslib.WordRAM.Realization Cslib.DataStructure

/-! ## `bitOpProg`, `BitOpPre`, and `toWidthBasis` checks -/

example :
    BitOpPre popcountBitOp (some 4) 4 (4, 13) ∧
      ¬BitOpPre popcountBitOp (some 3) 4 (4, 13) ∧
      ¬BitOpPre popcountBitOp none 4 (2, 4) ∧
      ¬BitOpPre (fun _ _ => 4) none 2 (0, 0) ∧
      (Memory.spec 4).clientResult ⟨fun _ => 0, 0⟩ (bitOpProg popcountBitOp (4, 13)) = 3 ∧
      (Memory.spec 4).clientResult ⟨fun _ => 0, 0⟩ (bitOpProg popcountBitOp (2, 4)) = 0 := by
  refine ⟨⟨fun _ h => (Option.some.inj h).symm ▸ le_rfl, by decide, by decide⟩,
    fun h => absurd (h.1 3 rfl) (by decide),
    fun ⟨_, hx, _⟩ => absurd hx (by decide),
    fun ⟨_, _, hf⟩ => absurd (show Fits 2 4 from hf) (by decide), ?_, ?_⟩
  · rw [clientResult_bitOpProg]
    decide
  · rw [clientResult_bitOpProg]
    decide

example (F : MixedOpFamily) (lc lf : ℕ) (B : Basis) :
    F.toWidthBasis (fun _ => lc) (fun _ => lf) monotone_const monotone_const B =
      F.toBasis B (some lc) (some lf) :=
  rfl

private theorem exists_width_fits_half_pow (wMin C : ℕ) (extra : ℕ → ℕ)
    (hbd : ∀ w, (extra w : ℝ) ≤ (C : ℝ) * (1 + (2 : ℝ) ^ ((1 / 2 : ℝ) * (w : ℝ)))) :
    ∃ w, wMin ≤ w ∧ 4 ≤ w ∧ Fits w (1 + extra w) := by
  let t := max wMin (2 * C + 4)
  refine ⟨2 * t, by omega, by omega, ?_⟩
  have hrpow : (2 : ℝ) ^ ((1 / 2 : ℝ) * ((2 * t : ℕ) : ℝ)) = ((2 ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show (1 / 2 : ℝ) * (2 * (t : ℝ)) = (t : ℝ) by ring,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hex_real : (extra (2 * t) : ℝ) ≤ ((C * (1 + 2 ^ t) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hrpow]
    exact hbd (2 * t)
  have hex : extra (2 * t) ≤ C * (1 + 2 ^ t) := Nat.cast_le.mp hex_real
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hlt : 2 * C + 1 < 2 ^ t := (by omega : 2 * C + 1 < t).trans Nat.lt_two_pow_self
  change 1 + extra (2 * t) < 2 ^ (2 * t)
  rw [show 2 ^ (2 * t) = 2 ^ t * 2 ^ t by rw [two_mul, pow_add]]
  nlinarith

private abbrev popWidthBasis : Basis :=
  popcountFamily.toWidthBasis (fun _ => 0) id monotone_const monotone_id

private def readPopcountProg (p : ℕ × ℕ) : Memory.Prog ℕ :=
  (Memory.read p.2).bind fun v =>
    bitOpProg (popcountFamily.friendly ⟨0, Nat.zero_lt_one⟩) (p.1, v)

private theorem realizesBounded_readPopcount :
    RealizesBounded popWidthBasis readPopcountProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p s => p.1 ≤ w ∧ s.mem p.2 < 2 ^ p.1) (fun _ _ => 0) := by
  realize [popcountFamily.baseHomWidth (fun _ => 0) id monotone_const monotone_id,
    popcountFamily.realizesBounded_widthFriendly ⟨0, Nat.zero_lt_one⟩
      (fun _ => 0) id monotone_const monotone_id]
  exact ⟨fun _ hm => Option.some.inj hm ▸ h.1, h.2,
    (popcountBitOp_le d.1 ⟨s.mem d.2, h.2⟩).trans_lt (h.1.trans_lt Nat.lt_two_pow_self)⟩

/-! ## Extended-basis `realize` and `bitOpProg_spec` smoke checks -/

private def mixedSampleFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![popcountBitOp]
  compat_ok := Fin.forall_fin_one.mpr countZerosBitOp_lookupTableCompatible
  friendly_ok :=
    Fin.forall_fin_one.mpr (FullWordFriendly.toLookupTableFriendly popcountBitOp_fullWordFriendly)

private theorem monotone_div_two : Monotone fun w : ℕ => w / 2 :=
  fun _ _ h => Nat.div_le_div_right h

example :
    RealizesBounded (mixedSampleFamily.toBasis .standard (some 4) (some 8))
      (fun p : ℕ × ℕ => do
        let z ← bitOpProg (mixedSampleFamily.compat ⟨0, Nat.zero_lt_one⟩) (p.1, p.2)
        let c ← bitOpProg (mixedSampleFamily.friendly ⟨0, Nat.zero_lt_one⟩) (p.1, p.2)
        pure (z + c + 1))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => p.1 ≤ 4 ∧ p.2 < 2 ^ p.1 ∧ Fits w (p.1 + 1)) (fun _ _ => 0) := by
  realize [mixedSampleFamily.baseHom .standard (some 4) (some 8),
    mixedSampleFamily.realizesBounded_compat ⟨0, Nat.zero_lt_one⟩ .standard (some 4) (some 8),
    mixedSampleFamily.realizesBounded_friendly ⟨0, Nat.zero_lt_one⟩ .standard (some 4) (some 8)]
  · obtain ⟨hk, hx, hfit⟩ := h
    exact ⟨fun _ hm => Option.some.inj hm ▸ hk, hx,
      (Nat.sub_le d.1 d.2.bitIndices.length).trans_lt ((Nat.lt_succ_self d.1).trans hfit)⟩
  · obtain ⟨hk, hx, hfit⟩ := h
    exact ⟨fun _ hm => Option.some.inj hm ▸ hk.trans (by decide : (4 : ℕ) ≤ 8), hx,
      (popcountBitOp_le d.1 ⟨d.2, hx⟩).trans_lt ((Nat.lt_succ_self d.1).trans hfit)⟩
  · obtain ⟨_, hx, hfit⟩ := h
    simp only [clientResult_bitOpProg, hx, ↓reduceDIte]
    have hpc : d.2.bitIndices.length ≤ d.1 := popcountBitOp_le d.1 ⟨d.2, hx⟩
    change Fits w (d.1 - d.2.bitIndices.length + d.2.bitIndices.length + 1)
    rwa [Nat.sub_add_cancel hpc]

example :
    RealizesBounded (mixedSampleFamily.toWidthBasis (fun w => w / 2) id
        monotone_div_two monotone_id)
      (fun p : ℕ × ℕ => do
        let z ← bitOpProg (mixedSampleFamily.compat ⟨0, Nat.zero_lt_one⟩) (p.1, p.2)
        pure (z + 1))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => p.1 ≤ w / 2 ∧ p.2 < 2 ^ p.1 ∧ Fits w (p.1 + 1)) (fun _ _ => 0) := by
  realize [mixedSampleFamily.baseHomWidth (fun w => w / 2) id monotone_div_two monotone_id,
    mixedSampleFamily.realizesBounded_widthCompat ⟨0, Nat.zero_lt_one⟩
      (fun w => w / 2) id monotone_div_two monotone_id]
  · obtain ⟨hk, hx, hfit⟩ := h
    exact ⟨fun _ hm => Option.some.inj hm ▸ hk, hx,
      (Nat.sub_le d.1 d.2.bitIndices.length).trans_lt ((Nat.lt_succ_self d.1).trans hfit)⟩
  · obtain ⟨_, hx, hfit⟩ := h
    simp only [clientResult_bitOpProg, hx, ↓reduceDIte]
    change Fits w (d.1 - d.2.bitIndices.length + 1)
    exact (Nat.add_le_add_right (Nat.sub_le d.1 _) 1).trans_lt hfit

example :
    RealizesBounded (extendBitOps .standard ![popcountBitOp])
      (fun p : ℕ × ℕ => do
        let c ← bitOpProg ((![popcountBitOp] : Fin 1 → BitOp) 0) (p.1, p.2)
        pure (c + 1))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => p.2 < 2 ^ p.1 ∧ Fits w (p.1 + 1)) (fun _ _ => 0) := by
  realize [baseHomExtendBitOps .standard ![popcountBitOp],
    realizesBounded_bitOp .standard ![popcountBitOp] 0]
  · refine ⟨fun _ hm => ?_, h.1,
      (popcountBitOp_le d.1 ⟨d.2, h.1⟩).trans_lt ((Nat.lt_succ_self d.1).trans h.2)⟩
    cases hm
  · simp only [clientResult_bitOpProg, h.1, ↓reduceDIte]
    exact (Nat.add_le_add_right (popcountBitOp_le d.1 ⟨d.2, h.1⟩) 1).trans_lt h.2

example :
    RealizesBounded (extendBitOps .standard ![popcountBitOp] (fun _ => some 4))
      (fun p : ℕ × ℕ => do
        let c ← bitOpProg ((![popcountBitOp] : Fin 1 → BitOp) 0) (p.1, p.2)
        pure (c + 1))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => p.1 ≤ 4 ∧ p.2 < 2 ^ p.1 ∧ Fits w (p.1 + 1)) (fun _ _ => 0) := by
  realize [exactSimulatesExtendBitOps ![popcountBitOp] (fun _ => some 4),
    realizesBounded_bitOp .standard ![popcountBitOp] 0 (fun _ => some 4)]
  · obtain ⟨hk, hx, hfit⟩ := h
    exact ⟨fun _ hm => Option.some.inj hm ▸ hk, hx,
      (popcountBitOp_le d.1 ⟨d.2, hx⟩).trans_lt ((Nat.lt_succ_self d.1).trans hfit)⟩
  · obtain ⟨_, hx, hfit⟩ := h
    simp only [clientResult_bitOpProg, hx, ↓reduceDIte]
    exact (Nat.add_le_add_right (popcountBitOp_le d.1 ⟨d.2, hx⟩) 1).trans_lt hfit

example (s : Memory.State) (h0 : 0 < s.frontier) (hm : s.mem 0 = 13) :
    Memory.FramedTriple 4 s
      (do
        let v ← Memory.read 0
        let c ← bitOpProg popcountBitOp (4, v)
        pure (c + 1))
      1 ∅ fun res t => res = 4 ∧ t = s := by
  change Memory.FramedTriple 4 s (Memory.read 0 >>= _) (0 + 1) ∅ _
  refine Memory.FramedTriple.read_bind h0 ?_
  rw [hm]
  refine Memory.FramedTriple.call_eq (c₂ := 0) (bitOpProg_spec popcountBitOp 4 4 13 s)
    Set.Subset.rfl ?_
  refine Memory.FramedTriple.pure ?_
  exact ⟨by decide, rfl⟩

/- End-to-end check: a single width-blind `Code .standard` compiled via `toWidthBasis`,
`execBounded_capMixedCode_of_widthBasis`, and `elimMixed_execBounded_of_lowering` reads a word
from address `0` and computes its `k`-bit popcount for every `k ≤ w` across all admissible widths,
with distinct input/frontier registers and a witnessed non-vacuous width `w ≥ 4`. -/
example :
    ∃ (r rAux wMin T : ℕ) (extra build : ℕ → ℕ)
      (fr srcK srcA out : Fin r) (compiled : Code .standard (r + (4 + rAux))),
      fr ≠ srcK ∧ fr ≠ srcA ∧ srcK ≠ srcA ∧
      ¬compiled.ReadsWidth ∧ (∃ w, wMin ≤ w ∧ 4 ≤ w ∧ Fits w (1 + extra w)) ∧
      ∀ (w k v : ℕ) (hv : v < 2 ^ k) (d : Data (r + (4 + rAux))),
        wMin ≤ w → k ≤ w → Fits w (1 + extra w) → d.Bounded w →
        d.regs (Fin.castAdd (4 + rAux) fr) = 1 →
        d.regs (Fin.castAdd (4 + rAux) srcK) = k →
        d.regs (Fin.castAdd (4 + rAux) srcA) = 0 →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = 1 → d.regs ⟨r + 3, by omega⟩ = w →
        d.mem 0 = v → (∀ a, 1 ≤ a → d.mem a = 0) →
        ∃ y', ExecBounded w (1 + extra w) compiled d y' (T + build w) ∧
          y'.regs (Fin.castAdd (4 + rAux) out) = popcountBitOp k ⟨v, hv⟩ := by
  obtain ⟨n, C, emit, he⟩ := realizesBounded_readPopcount
  obtain ⟨r, fr, src, tmp, hd, hf, hs⟩ := exists_standardPlacement 2 1 n
  obtain ⟨hnw, hrun⟩ := he fr src tmp tmp.injective hd hf hs
  let φ := popcountFamily.uncapWidthSim (fun _ => 0) id monotone_const monotone_id
  let c₀ := (emit fr src tmp).mapSimulates φ
  obtain ⟨L, ha1⟩ := popcountFamily.exists_lowering_widthOne StorageBackend.wordAligned
    (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨rAux, wMin, K, Cbd, extra, build, compiled, hnwC, _, hbd, helim⟩ :=
    elimMixed_execBounded_of_lowering popcountFamily c₀ L
  have hnw0 : ¬c₀.ReadsWidth := fun h => hnw (Code.readsWidth_of_mapSimulates φ h)
  have hexW := exists_width_fits_half_pow wMin Cbd (fun w => extra 0 w) fun w => by
    simpa only [Nat.mul_zero, pow_zero] using (hbd 0 w).1
  refine ⟨r, rAux, wMin, K * (C * 2), fun w => extra 0 w, fun w => build 0 w,
    fr, src 0, src 1, tmp (Fin.castAdd (n + 1) 0), compiled,
    (hs 0).symm, (hs 1).symm, src.injective.ne (by decide), hnwC hnw0, hexW, ?_⟩
  intro w k v hv d hwMin hkw hfit hdb hfr hsk hsa h0 h1 h2 h3 hm0 hmge
  let x : Data r := ⟨fun i => d.regs (Fin.castAdd (4 + rAux) i), d.mem⟩
  have hxb : x.Bounded w := ⟨fun i => hdb.1 _, hdb.2⟩
  have hin : x.regs ∘ src = WordEncoding.encode (k, 0) := by
    funext i
    fin_cases i
    · exact hsk
    · exact hsa
  have hvh : (Memory.spec w).ValidHistory (memoryState fr x)
      ((Memory.spec w).clientHistory (memoryState fr x) (readPopcountProg (k, 0))) :=
    (validHistory_bind w _ _ _).mpr
      ⟨⟨show (0 : ℕ) < x.regs fr from hfr.symm ▸ Nat.zero_lt_one, trivial⟩,
        validHistory_bitOpProg _ _ _⟩
  obtain ⟨y, hy, hms, hout, _⟩ :=
    hrun w (k, 0) x hxb hin ⟨hkw, show d.mem 0 < 2 ^ k from hm0.symm ▸ hv⟩ hvh
  have hyfr : y.regs fr = 1 := by
    have hst : (Memory.spec w).clientState (memoryState fr x) (readPopcountProg (k, 0)) =
        memoryState fr x :=
      (StateTransitionSpec.clientState_bind (D := Memory.spec w) (Memory.read 0) _ _).trans
        (clientState_bitOpProg _ _ _ _)
    exact (congrArg Memory.State.frontier (hms.trans hst)).trans hfr
  have hcost : memoryCost (readPopcountProg (k, 0)) (memoryState fr x) = 1 := by
    rw [readPopcountProg, memoryCost_bind, memoryCost_bitOpProg]
    rfl
  have hy' : ExecBounded w 1 (capMixedCode 0 w c₀) x y (C * 2) :=
    popcountFamily.execBounded_capMixedCode_of_widthBasis
      ((hy.mono_bound hyfr.le).mono (by simp only [hcost, Nat.add_zero, le_rfl]))
  obtain ⟨z, hz, hzr, _⟩ := helim (by simpa only [ha1, one_mul] using max_le le_rfl hwMin)
    hfit hdb (fun _ => rfl) h0 h1 h2 h3 (fun _ _ => rfl) hmge hy'
  refine ⟨z, hz, (hzr _).trans ((hout 0).trans ?_)⟩
  have hcr := StateTransitionSpec.clientResult_bind (D := Memory.spec w) (Memory.read 0)
    (fun v => bitOpProg (popcountFamily.friendly ⟨0, Nat.zero_lt_one⟩) (k, v))
    (memoryState fr x)
  change (Memory.spec w).clientResult (memoryState fr x) (readPopcountProg (k, 0)) = _
  refine hcr.trans ?_
  rw [clientResult_bitOpProg]
  change (if h : d.mem 0 < 2 ^ k then popcountBitOp k ⟨d.mem 0, h⟩ else 0) = _
  simp only [hm0, hv, ↓reduceDIte]

/-! ## `LookupTableCompatible.of_realizes` and `FriendlyAt.of_rounds` checks -/

private theorem validHistory_of_memoryCost_eq_zero {α : Type} {p : Memory.Prog α}
    {s : Memory.State} (hc : memoryCost p s = 0) (w : ℕ) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) := by
  cases p with
  | pure _ => trivial
  | liftBind o k => exact absurd hc (Nat.ne_of_gt (one_le_memoryCost_liftBind o k s))

private theorem bitIndices_mod_two (x : ℕ) : (x % 2).bitIndices.length = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> decide

private def popIterStep : Unit × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (_, (rem, acc)) => pure (rem >>> 1, acc + (rem &&& 1))

private def popIterProg : ℕ × ℕ → Memory.Prog ℕ
  | (k, x) => do
    let p ← iterate popIterStep () k (x, 0)
    pure p.2

private theorem popIter_run (s : Memory.State) :
    ∀ k rem acc,
      (Memory.spec 0).clientResult s (iterate popIterStep () k (rem, acc)) =
        (rem / 2 ^ k, acc + (rem % 2 ^ k).bitIndices.length) ∧
      memoryCost (iterate popIterStep () k (rem, acc)) s = 0
  | 0, rem, acc => by
    simp only [iterate, pow_zero, Nat.div_one, Nat.mod_one, Nat.bitIndices_zero,
      List.length_nil, Nat.add_zero, StateTransitionSpec.clientResult_pure, memoryCost_pure,
      and_self]
  | k + 1, rem, acc => by
    have ih := popIter_run s k (rem / 2) (acc + rem % 2)
    have hstep : iterate popIterStep () (k + 1) (rem, acc) =
        iterate popIterStep () k (rem / 2, acc + rem % 2) := by
      simp only [iterate, popIterStep, pure_bind, Nat.shiftRight_eq_div_pow, pow_one,
        Nat.and_one_is_mod]
    rw [hstep, ih.1, ih.2]
    refine ⟨Prod.ext ?_ ?_, rfl⟩
    · rw [Nat.div_div_eq_div_mul, pow_succ']
    · have hadd := popcount_mod_add 1 k rem
      rw [pow_one, bitIndices_mod_two, Nat.add_comm 1 k] at hadd
      dsimp only
      omega

private theorem realizes_popIterProg :
    Realizes .exact popIterProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ => Fits w 1 ∧ p.2 < 2 ^ p.1 ∧ Fits w p.1)
      (fun p _ => p.1) := by
  unfold popIterProg
  realize
  · rcases d with ⟨k, x⟩
    obtain ⟨h1, hx, hk⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun j q _ => j ≤ k ∧ q.1 = x / 2 ^ (k - j) ∧
        q.2 + q.1.bitIndices.length = x.bitIndices.length)
      (fun j q _ ⟨hj, hrem, hacc⟩ => ?_)
      ⟨le_rfl, by simp only [Nat.sub_self, pow_zero, Nat.div_one],
        by simp only [Nat.zero_add]⟩
    have hsp : q.1 % 2 + (q.1 / 2).bitIndices.length = q.1.bitIndices.length := by
      simpa only [pow_one, bitIndices_mod_two] using popcount_split 1 q.1
    have hle : x.bitIndices.length ≤ k := popcountBitOp_le k ⟨x, hx⟩
    have hfit_add : Fits w (q.2 + (q.1 &&& 1)) := by
      rw [Nat.and_one_is_mod]
      exact (by omega : q.2 + q.1 % 2 ≤ k).trans_lt hk
    refine ⟨⟨h1, hfit_add, h1⟩, by omega, ?_, ?_⟩
    · change q.1 >>> 1 = x / 2 ^ (k - j)
      rw [Nat.shiftRight_eq_div_pow, pow_one, hrem, Nat.div_div_eq_div_mul, ← pow_succ,
        show k - (j + 1) + 1 = k - j by omega]
    · change q.2 + (q.1 &&& 1) + (q.1 >>> 1).bitIndices.length = x.bitIndices.length
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, pow_one]
      omega
  · rcases d with ⟨k, x⟩
    simp only [iterationWork_zero, le_rfl]

example : LookupTableCompatible popcountBitOp := by
  refine LookupTableCompatible.of_realizes 2 le_rfl realizes_popIterProg fun k x => ?_
  let w := 2 * (k + 1)
  let s := Memory.State.init [k, x.val]
  have h1 : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hk : Fits w k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨hres, hcost⟩ := popIter_run s k x.val 0
  have hmc : memoryCost (popIterProg (k, x.val)) s = 0 := by
    rw [popIterProg, memoryCost_bind', hcost, memoryCost_pure]
  refine ⟨⟨h1, x.isLt, hk⟩, validHistory_of_memoryCost_eq_zero hmc w, ?_, ?_⟩
  · rw [popIterProg, StateTransitionSpec.clientResult_bind, hres,
      StateTransitionSpec.clientResult_pure, Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
    rfl
  · rw [hmc, Nat.zero_add]
    exact hk.le

example : FullWordFriendly (fun _ x => x.val) :=
  FriendlyAt.of_rounds Fin.elim0 (fun i => i.elim0) fun _ _ => ⟨{
    m := 0
    s := 0
    w₀ := 0
    State := ℕ
    stateWidth := 1
    stateEnc := WordEncoding.encode
    which := Fin.elim0
    init := fun p => pure p.2
    step := fun j => j.elim0
    finish := fun q => pure q.1
    initSafe := fun _ _ _ => True
    stepSafe := fun j => j.elim0
    finishSafe := fun _ _ _ => True
    realizes_init := by realize
    realizes_step := fun j => j.elim0
    realizes_finish := by realize
    spec := fun _ _ x _ => ⟨fun _ st _ => st = x.val, ⟨trivial, rfl, rfl⟩,
      fun j => j.elim0, fun _ _ h => ⟨trivial, rfl, h⟩⟩ }⟩

end

end CslibFrontierTests.WordRAMFourRussiansDefs
