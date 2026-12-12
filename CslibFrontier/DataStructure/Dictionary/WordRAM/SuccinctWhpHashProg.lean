/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Map
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Certified `Memory.Prog` Hash, Feistel Quotient, and Salted Fingerprint Subroutines

This module builds parameter-free `Memory.Prog` subroutines over `Basis.exact` (certified with zero
local work via `realize`) for all hash and one-round Feistel operations used by the WHP succinct
dynamic dictionary (`SuccinctWhpModel` and `SuccinctWhpFallback`):

1. Frontier-independent `Realizes .exact` wrappers around `BitPackedDoubleTabulation`'s 4-limb
   `oddMulModWord` universe reduction and bit-packed double tabulation loop (`outerLoopGenProg`).
2. `HashRt` and `mkHashRtGenProg`: compact 38-word runtime parameter bundle extracted from the
   101-word `(WhpParams, base)` input.
3. `bktHashRtProg`, `feistelSplitRtProg`, `feistelReconstructRtProg`, `fpReducedKeyOptRtProg`,
   `fpOfSaltOptRtProg`, `rKeyOfQuotRtProg`, and `fpOfQuotRtProg`: exact `Memory.Prog` refinements of
   `bktHash`, `(feistelBucket, keyQuotient)`, `feistelReconstruct`, `fpReducedKey`, `fpOfSalt`,
   `FastState.rKeyAt`, and `FastState.fpAt` under `SeedWhpMemRep`, each running in `O_c(1)`
   worst-case memory operations without mutating memory.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.HashRt`, `mkHashRt`, `mkHashRtGenProg`,
  `hashEvalCostWhp`: compact hash runtime parameter tuple and `c`-only cost bound.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.feistelSplitRtProg`,
  `fpReducedKeyOptRtProg`, `fpOfSaltOptRtProg`, `rKeyOfQuotRtProg`,
  `fpOfQuotRtProg`: certified `Memory.Prog` hash and Feistel subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_feistelSplitRt`,
  `realizes_fpReducedKeyOptRt`, `realizes_fpOfSaltOptRt`, `realizes_rKeyOfQuotRt`,
  `realizes_fpOfQuotRt`: parameter-free `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.feistelSplitRtProg_spec`,
  `fpReducedKeyOptRtProg_spec`, `fpOfSaltOptRtProg_spec`, `rKeyOfQuotRtProg_spec`,
  `fpOfQuotRtProg_spec`:
  exact functional refinement, state preservation, `O_c(1)` `memoryCost`, and `ValidProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.Probability

/-! ## Section 1: Frontier-Independent hash evaluation and key reduction -/

/-- `c`-only worst-case `memoryCost` bound for a full bit-packed double-tabulation evaluation. -/
@[expose] def hashEvalCostWhp (c : ℕ) : ℕ :=
  1 + 2 * dTabWhp c * (cTabWhp c + 2)

private theorem evalGenProg_spec {U w w₀ R c_tab d b_char M_out s_max hBase F : ℕ}
    {θ : BitPackedDoubleTabulation.Seed w₀ c_tab d b_char M_out} {s : Memory.State}
    (hw : 0 < w) (hw₀ : 0 < w₀) (hs_max : s_max ≤ 2 ^ b_char)
    (hseg : hBase + BitPackedDoubleTabulation.space w c_tab d b_char M_out ≤ F)
    (hrep : BitPackedDoubleTabulation.SeedRep hBase w w₀ c_tab d b_char M_out θ s.mem)
    (salt : Fin s_max) (u : Fin U) :
    let prog := BitPackedDoubleTabulation.evalGenProg
      (mkHashParams w w₀ R c_tab d b_char M_out, ((hBase, salt.val), u.val))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (evalSalted U w₀ R c_tab d b_char M_out s_max θ (salt, u)).val ∧
    memoryCost prog s = 1 + 2 * d * (c_tab + 2) ∧
    ValidProg w F s prog := by
  dsimp only
  obtain ⟨hres, hst⟩ := BitPackedDoubleTabulation.evalProg_spec (R := R) hw₀ hs_max hrep salt u
  change (Memory.spec 0).clientState s (evalProg w w₀ R c_tab d b_char M_out _) = s ∧
    (Memory.spec 0).clientResult s (evalProg w w₀ R c_tab d b_char M_out _) = _ ∧
    memoryCost (evalGenProg _) s = _ ∧ ValidProg w F s (evalGenProg _)
  exact ⟨hst, hres, BitPackedDoubleTabulation.memoryCost_evalGenProg ..,
    fun hm => BitPackedDoubleTabulation.validHistory_evalGenProg rfl hw
      (salt.isLt.trans_le hs_max) (hseg.trans hm.2)⟩

attribute [local irreducible] ValidProg BitPackedDoubleTabulation.evalGenProg

private theorem stage1RedGenProg_spec {U w w₀ R c_tab d b_char M_out hBase F : ℕ}
    {θ : BitPackedDoubleTabulation.Seed w₀ c_tab d b_char M_out} {s : Memory.State}
    (hw₀ : 0 < w₀) (hh_lt : hBase < F)
    (hrep : BitPackedDoubleTabulation.SeedRep hBase w w₀ c_tab d b_char M_out θ s.mem)
    (u : Fin U) :
    let prog := stage1RedGenProg (mkHashParams w w₀ R c_tab d b_char M_out, (hBase, u.val))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (multiplyShiftReduced U w₀ R θ.alpha u).val ∧
    memoryCost prog s = 1 ∧
    ValidProg w F s prog := by
  refine ⟨clientState_stage1RedGenProg .., clientResult_stage1RedGenProg hw₀ hrep.1 u,
    memoryCost_stage1RedGenProg .., ?_⟩
  unfold stage1RedGenProg
  simp only [pure_bind]
  exact validProg_bind (validProg_read hh_lt) (validProg_pure _)

/-! ## Section 2: Compact 38-Word Hash Runtime Parameter Bundle (`HashRt`) -/

/-- Compact 38-word runtime parameter bundle `(hp₁, hp₂, base, U, bWhp, maskBkt, sMax, offHashFp)`.
-/
abbrev HashRt : Type :=
  (HashParams × HashParams) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))

private def hrHpBkt (hrt : HashRt) : HashParams := hrt.1.1
private def hrHpFp (hrt : HashRt) : HashParams := hrt.1.2
/-- Base word address extracted from `HashRt`. -/
@[expose] def hrBase (hrt : HashRt) : ℕ := hrt.2.1.1
private def hrULim (hrt : HashRt) : ℕ := hrt.2.1.2
private def hrBBits (hrt : HashRt) : ℕ := hrt.2.2.1.1
private def hrMaskBkt (hrt : HashRt) : ℕ := hrt.2.2.1.2
private def hrSMax (hrt : HashRt) : ℕ := hrt.2.2.2.1
private def hrOffFp (hrt : HashRt) : ℕ := hrt.2.2.2.2

/-- Pure constructor for `HashRt` in the large regime. -/
@[expose] def mkHashRt (c U w n_max base : ℕ) : HashRt :=
  ((mkHashParams w (w0Whp U) (rRedWhp c n_max)
      (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max),
    mkHashParams w (w0Whp U) (rRedWhp c n_max)
      (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max)),
   ((base, U), ((bWhp n_max, numBucketsWhp n_max - 1), (sMaxWhp c n_max, offHashFp c w n_max))))

/-- Runtime envelope for `hrt : HashRt` coupled with `SeedWhpMemRep`. -/
@[expose] def HashRtEnv (w : ℕ) (hrt : HashRt) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
    WhpLargeEnv c U V w₀ n_max w (hrBase hrt) ∧
    hrt = mkHashRt c U w₀ n_max (hrBase hrt) ∧
    SeedWhpMemRep (hrBase hrt) c U w₀ n_max θ s.mem

/-- Extract `HashRt` from `(wp, base) : WhpParams × ℕ` in 0 memory operations. -/
@[irreducible] def mkHashRtGenProg : WhpParams × ℕ → Memory.Prog HashRt
  | ((cp, hps), base) => do
    let uLim ← pure (wpU cp)
    let bBits ← pure (wpBWhp cp)
    let maskBkt ← pure (wpMaskBkt cp)
    let sMax ← pure (wpSMax cp)
    let offFp ← pure (wpOffHashFp cp)
    pure (hps, ((base, uLim), ((bBits, maskBkt), (sMax, offFp))))

theorem realizes_mkHashRtGen :
    Realizes .exact mkHashRtGenProg
      (WordEncoding.encode (α := WhpParams × ℕ)) (WordEncoding.encode (α := HashRt))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  let f : WhpParams × ℕ → HashRt := fun ((cp, hps), base) =>
    (hps, ((base, wpU cp), ((wpBWhp cp, wpMaskBkt cp), (wpSMax cp, wpOffHashFp cp))))
  refine Realizes.congr (p := fun d => pure (f d)) ?_
    (fun ⟨⟨_, _⟩, _⟩ => by simp only [mkHashRtGenProg, pure_bind, f])
  let wCp : WordEncoding.Map (fun (((cp, _), _) : WhpParams × ℕ) => cp) :=
    WordEncoding.Map.fst.comp .fst
  let wF (k : Fin 68) : WordEncoding.Map (fun (((cp, _), _) : WhpParams × ℕ) => cp k) :=
    ⟨fun _ => wCp.ix k, fun d _ => wCp.hw d k⟩
  let wEnc : WordEncoding.Map f :=
    (WordEncoding.Map.snd.comp .fst).pair
      ((WordEncoding.Map.snd.pair (wF ⟨3, by decide⟩)).pair
        (((wF ⟨10, by decide⟩).pair (wF ⟨12, by decide⟩)).pair
          ((wF ⟨20, by decide⟩).pair (wF ⟨48, by decide⟩))))
  exact ((Realizes.glueVector (P := fun _ => True) WordEncoding.encode WordEncoding.encode f
    (fun i v => v (wEnc.ix i)) (fun i v => v (wEnc.ix i)) (fun _ => 1) wEnc.hw
    (fun i => GlueComputes.proj _ (fun _ _ => le_rfl))).consequence
      (fun _ _ _ hw _ _ => ⟨trivial, fun i => hw _⟩) (fun _ _ => le_rfl)).mono_mul
    ((∑ _ : Fin (WordEncoding.width HashRt), 1) + WordEncoding.width HashRt)
    (fun _ _ => Nat.le_mul_of_pos_right _ (by omega))

theorem mkHashRtGenProg_spec {c U V w n_max base : ℕ} (hth : whpThreshold c ≤ n_max)
    (s : Memory.State) :
    let prog := mkHashRtGenProg (mkWhpParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkHashRt c U w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold mkHashRtGenProg
  simp only [pure_bind]
  have hwp : mkWhpParams c U V w n_max =
      (mkWhpCoreParams c U V w n_max,
       (mkHashParams w (w0Whp U) (rRedWhp c n_max)
          (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max),
        mkHashParams w (w0Whp U) (rRedWhp c n_max)
          (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max))) := by
    unfold mkWhpParams; exact ite_eq_right (Nat.not_lt.mpr hth)
  rw [hwp, wp_large_U hth, wp_large_bWhp hth, wp_large_maskBkt hth, wp_large_sMax hth,
    wp_large_offHashFp hth]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

/-- A key below `U` meets the stage-1 input bound `(2 ^ (w0Whp U - 1) - 1) <<< 1 + 1`. -/
private theorem le_maskM_shiftLeft_of_lt {U x : ℕ} (hx : x < U) :
    x ≤ ((2 ^ (w0Whp U - 1) - 1) <<< 1) + 1 := by
  have hpow : 2 * 2 ^ (w0Whp U - 1) = 2 ^ w0Whp U := by
    rw [← pow_succ', Nat.sub_add_cancel (w0Whp_pos U)]
  have : 1 ≤ 2 ^ (w0Whp U - 1) := Nat.one_le_two_pow
  have := hx.trans_le (le_two_pow_w0Whp U)
  rw [Nat.shiftLeft_eq, pow_one]
  omega

private theorem hashRt_segments_le {c U V w n_max base : ℕ} :
    base + offHashBkt +
      BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max) ≤
      base + largeSpaceWhp c U V w n_max ∧
    base + offHashFp c w n_max +
      BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max)
        (fpBitsWhp n_max) ≤
      base + largeSpaceWhp c U V w n_max ∧
    base + offHashFp c w n_max < base + largeSpaceWhp c U V w n_max := by
  have hsp2 := BitPackedDoubleTabulation.space_pos w (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (fpBitsWhp n_max)
  have hch := largeOffsetChain c U V w n_max
  exact ⟨by omega, by omega, by omega⟩

/-! ## Section 3: Certified `bktHash`, Feistel Split/Reconstruct, `fpReducedKey`, `fpOfSalt` -/

/-- Compute `bktHash c U n_max θ.bkt q` (`d = (hrt, q)`, works for any `q : ℕ`). -/
@[irreducible] private def bktHashRtProg (d : HashRt × ℕ) : Memory.Prog ℕ := do
  let hrt := d.1
  let q ← pure d.2
  let uLim ← pure (hrULim hrt)
  if q < uLim then
    let off32 ← pure 32
    let hBaseBkt ← pure (hrBase hrt + off32)
    let zero_v ← pure 0
    BitPackedDoubleTabulation.evalGenProg (hrHpBkt hrt, ((hBaseBkt, zero_v), q))
  else
    pure 0

private theorem realizes_bktHashRt :
    Realizes .exact bktHashRtProg
      (WordEncoding.encode (α := HashRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => HashRtEnv w d.1 s)
      (fun _ _ => 0) := by
  refine Realizes.congr (p := fun d : HashRt × ℕ =>
      if d.2 < hrULim d.1 then
        BitPackedDoubleTabulation.evalGenProg (hrHpBkt d.1, ((hrBase d.1 + 32, 0), d.2))
      else pure 0) ?_ (fun d => by simp only [bktHashRtProg, pure_bind])
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
  all_goals (
    rcases d with ⟨hrt, q⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, θ, henv, heq_hrt, hseed⟩ := h
    have hth := henv.2.2.2.1
    have hw := henv.2.1
    obtain rfl := henv.2.2.1
    have hU_eq : hrULim hrt = U := congrArg hrULim heq_hrt
    obtain ⟨henv1, _⟩ := hashEnvs_of_large hw hth henv.2.2.2.2.1 henv.2.2.2.2.2.1 henv.2.2.2.2.2.2.2
    dsimp only [hrBase] at *
  )
  · refine henv.fits_largeSpace.of_le ?_
    have hseg1 := (hashRt_segments_le (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
      (base := hrt.2.1.1)).1
    have hsp1 := BitPackedDoubleTabulation.space_pos w (cTabWhp c) (dTabWhp c)
      (bCharWhp n_max) (bWhp n_max)
    dsimp only [offHashBkt] at hseg1
    omega
  · dsimp only [BitPackedDoubleTabulation.EvalGenPre]
    rw [congrArg hrHpBkt heq_hrt]
    dsimp only [hrHpBkt, mkHashRt, offHashBkt, hpMaskM_mk] at henv1 ⊢
    refine ⟨henv1, ?_, by simp [hpPowB_mk], le_maskM_shiftLeft_of_lt (by rwa [← hU_eq])⟩
    exact (hseed.1.1 : s.mem (hrt.2.1.1 + offHashBkt) = _) ▸ Nat.le_sub_one_of_lt θ.bkt.alpha.isLt

private theorem bktHashRtProg_spec {c U V w n_max base q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := bktHashRtProg (mkHashRt c U w n_max base, q)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = bktHash c U n_max θ.bkt q ∧
    memoryCost prog s ≤ hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  have hseg1 := (hashRt_segments_le (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
    (base := base)).1
  dsimp only
  unfold bktHashRtProg bktHash
  simp only [pure_bind, mkHashRt, hrULim, hrBase, hrHpBkt]
  split_ifs with hq
  · obtain ⟨hst, hres, hmc, hvp⟩ := evalGenProg_spec hw (w0Whp_pos U)
      Nat.one_le_two_pow hseg1 hseed.1 ⟨0, Nat.zero_lt_one⟩ ⟨q, hq⟩
    exact ⟨hst, hres, hmc.le, hvp⟩
  · exact ⟨rfl, rfl, Nat.zero_le _, validProg_pure 0⟩

/-- Split any `u_val : ℕ` into `(feistelBucket, keyQuotient)`. -/
@[irreducible] def feistelSplitRtProg (d : HashRt × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let hrt := d.1
  let u_val ← pure d.2
  let q ← pure (u_val >>> hrBBits hrt)
  let low ← pure (u_val &&& hrMaskBkt hrt)
  let h ← bktHashRtProg (hrt, q)
  let h_low ← pure (h &&& hrMaskBkt hrt)
  let b ← pure (h_low ^^^ low)
  pure (b, q)

theorem realizes_feistelSplitRt :
    Realizes .exact feistelSplitRtProg
      (WordEncoding.encode (α := HashRt × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => HashRtEnv w d.1 s)
      (fun _ _ => 0) := by
  refine Realizes.congr (p := fun d : HashRt × ℕ => do
      let q ← pure (d.2 >>> hrBBits d.1)
      let h ← bktHashRtProg (d.1, q)
      pure (((h &&& hrMaskBkt d.1) ^^^ (d.2 &&& hrMaskBkt d.1)), q)) ?_
    (fun d => by simp only [feistelSplitRtProg, pure_bind])
  realize [realizes_bktHashRt]
  all_goals (
    rcases d with ⟨hrt, u_val⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, θ, henv, heq_hrt, hseed⟩ := h
    obtain rfl := henv.2.2.1
    have hM_lt : numBucketsWhp n_max < 2 ^ w :=
      henv.numBuckets_le_n_max.trans_lt (henv.2.2.2.2.1.trans_lt henv.2.2.2.2.2.1)
    first
    | exact ⟨c, U, V, w, n_max, θ, henv, heq_hrt, hseed⟩
    | (rw [heq_hrt]; dsimp only [mkHashRt, hrMaskBkt, numBucketsWhp] at hM_lt ⊢; fits)
  )

theorem feistelSplitRtProg_spec {c U V w n_max base u_val : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := feistelSplitRtProg (mkHashRt c U w n_max base, u_val)
    let q := keyQuotient (bWhp n_max) u_val
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (b, q) ∧
    memoryCost prog s ≤ hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  set q := u_val >>> bWhp n_max
  obtain ⟨hst, hres, hmc, hvp⟩ := bktHashRtProg_spec (q := q) henv hseed (s := s)
  have hq_eq : q = keyQuotient (bWhp n_max) u_val := Nat.shiftRight_eq_div_pow u_val (bWhp n_max)
  dsimp only
  unfold feistelSplitRtProg
  have hbb : hrBBits (mkHashRt c U w n_max base) = bWhp n_max := rfl
  simp only [pure_bind, hbb]
  refine ⟨by
      rw [clientState_bind, hst]
      rfl, ?_, by
      rw [memoryCost_bind', hst, memoryCost_pure, add_zero]
      exact hmc,
    validProg_bind hvp (validProg_pure _)⟩
  rw [clientResult_bind, hst, hres, StateTransitionSpec.clientResult_pure]
  refine Prod.ext ?_ hq_eq
  dsimp only [mkHashRt, hrBBits, hrMaskBkt, feistelBucket, keyLow, numBucketsWhp]
  rw [← hq_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

/-- Reconstruct key `feistelReconstruct (bWhp n_max) (bktHash ...) b q` (`d = ((hrt, b), q)` with
`q < 2 ^ quotBitsWhp U n_max`). -/
@[irreducible] private def feistelReconstructRtProg : (HashRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((hrt, b_in), q_in) => do
    let b ← pure b_in
    let q ← pure q_in
    let h ← bktHashRtProg (hrt, q)
    let h_low ← pure (h &&& hrMaskBkt hrt)
    let b_low ← pure (b &&& hrMaskBkt hrt)
    let low ← pure (h_low ^^^ b_low)
    let hi ← pure (q <<< hrBBits hrt)
    pure (hi + low)

/-- Precondition for subroutines taking a stored quotient `q < 2 ^ quotBitsWhp U n_max`. -/
@[expose] def QuotHashRtEnv (w : ℕ) (hrt : HashRt) (q : ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
    WhpLargeEnv c U V w₀ n_max w (hrBase hrt) ∧
    hrt = mkHashRt c U w₀ n_max (hrBase hrt) ∧
    SeedWhpMemRep (hrBase hrt) c U w₀ n_max θ s.mem ∧
    q < 2 ^ quotBitsWhp U n_max

private theorem realizes_feistelReconstructRt :
    Realizes .exact feistelReconstructRtProg
      (WordEncoding.encode (α := (HashRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((hrt, _), q) s => QuotHashRtEnv w hrt q s)
      (fun _ _ => 0) := by
  refine Realizes.congr (p := fun ((hrt, b), q) => do
      let h ← bktHashRtProg (hrt, q)
      pure ((q <<< hrBBits hrt) + ((h &&& hrMaskBkt hrt) ^^^ (b &&& hrMaskBkt hrt)))) ?_
    (fun ((_, _), _) => by simp only [feistelReconstructRtProg, pure_bind])
  realize [realizes_bktHashRt]
  all_goals (
    rcases d with ⟨⟨hrt, b⟩, q⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, θ, henv, heq_hrt, hseed, hq_lt⟩ := h
    obtain rfl := henv.2.2.1
    have hnU := henv.2.2.2.2.1
    have hU := henv.2.2.2.2.2.1
    have hM_lt : numBucketsWhp n_max < 2 ^ w :=
      henv.numBuckets_le_n_max.trans_lt (hnU.trans_lt hU)
    first
    | exact ⟨c, U, V, w, n_max, θ, henv, heq_hrt, hseed⟩
    | (rw [heq_hrt]; dsimp only [mkHashRt, hrMaskBkt, hrBBits, numBucketsWhp]
       fits [keyBits_le_w hU, quotBitsWhp_add_bWhp hnU])
  )

private theorem feistelReconstructRtProg_spec {c U V w n_max base b q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := feistelReconstructRtProg ((mkHashRt c U w n_max base, b), q)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q ∧
    memoryCost prog s ≤ hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hst, hres, hmc, hvp⟩ := bktHashRtProg_spec (q := q) henv hseed (s := s)
  dsimp only
  unfold feistelReconstructRtProg
  simp only [pure_bind]
  refine ⟨by
      rw [clientState_bind, hst]
      rfl, ?_, by
      rw [memoryCost_bind', hst, memoryCost_pure, add_zero]
      exact hmc,
    validProg_bind hvp (validProg_pure _)⟩
  rw [clientResult_bind, hst, hres, StateTransitionSpec.clientResult_pure]
  dsimp only [mkHashRt, hrMaskBkt, hrBBits, feistelReconstruct, numBucketsWhp]
  rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

/-- Compute `if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0` (`d = (hrt, kv)`). -/
@[irreducible] def fpReducedKeyOptRtProg (d : HashRt × ℕ) : Memory.Prog ℕ := do
  let hrt := d.1
  let kv ← pure d.2
  let uLim ← pure (hrULim hrt)
  if kv < uLim then
    let hBaseFp ← pure (hrBase hrt + hrOffFp hrt)
    stage1RedGenProg (hrHpFp hrt, (hBaseFp, kv))
  else
    pure 0

theorem realizes_fpReducedKeyOptRt :
    Realizes .exact fpReducedKeyOptRtProg
      (WordEncoding.encode (α := HashRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => HashRtEnv w d.1 s)
      (fun _ _ => 0) := by
  refine Realizes.congr (p := fun d : HashRt × ℕ =>
      if d.2 < hrULim d.1 then
        stage1RedGenProg (hrHpFp d.1, (hrBase d.1 + hrOffFp d.1, d.2))
      else pure 0) ?_ (fun d => by simp only [fpReducedKeyOptRtProg, pure_bind])
  realize [realizesBounded_stage1RedGen.toRealizes]
  all_goals (
    rcases d with ⟨hrt, kv⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, θ, henv, heq_hrt, hseed⟩ := h
    have hw := henv.2.1
    obtain rfl := henv.2.2.1
    have hU_eq : hrULim hrt = U := congrArg hrULim heq_hrt
    have hOff_eq : hrOffFp hrt = offHashFp c w n_max := congrArg hrOffFp heq_hrt
    dsimp only [hrBase] at *
  )
  · rw [hOff_eq]
    exact henv.fits_largeSpace.of_le (hashRt_segments_le (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := hrt.2.1.1)).2.2.le
  · rw [hOff_eq, congrArg hrHpFp heq_hrt]
    obtain ⟨_, _, _, _, _, hU_fits, _, _⟩ := henv
    exact stage1RedPre_mk (w0Whp_pos U) (w0Whp_le_w hw (Nat.le_of_lt hU_fits))
      (hseed.2.1 ▸ θ.fp.alpha.isLt) ((by rwa [← hU_eq] : kv < U).trans_le (le_two_pow_w0Whp U))

theorem fpReducedKeyOptRtProg_spec {c U V w n_max base kv : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (_henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := fpReducedKeyOptRtProg (mkHashRt c U w n_max base, kv)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0) ∧
    memoryCost prog s ≤ 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hh_lt := (hashRt_segments_le (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
    (base := base)).2.2
  dsimp only
  unfold fpReducedKeyOptRtProg
  simp only [pure_bind, mkHashRt, hrULim, hrBase, hrOffFp, hrHpFp]
  split_ifs with hkv
  · obtain ⟨hst, hres, hmc, hvp⟩ :=
      stage1RedGenProg_spec (R := rRedWhp c n_max) (w0Whp_pos U) hh_lt hseed.2 ⟨kv, hkv⟩
    exact ⟨hst, hres, hmc.le, hvp⟩
  · exact ⟨rfl, rfl, Nat.zero_le 1, validProg_pure 0⟩

/-- Compute `if hs : salt < sMaxWhp then if hu : kv < U then fpHash θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
else 0` (`d = ((hrt, salt), kv)`). -/
@[irreducible] def fpOfSaltOptRtProg : (HashRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((hrt, salt_in), kv_in) => do
    let salt ← pure salt_in
    let kv ← pure kv_in
    let sMax ← pure (hrSMax hrt)
    if salt < sMax then
      let uLim ← pure (hrULim hrt)
      if kv < uLim then
        let hBaseFp ← pure (hrBase hrt + hrOffFp hrt)
        BitPackedDoubleTabulation.evalGenProg (hrHpFp hrt, ((hBaseFp, salt), kv))
      else
        pure 0
    else
      pure 0

theorem realizes_fpOfSaltOptRt :
    Realizes .exact fpOfSaltOptRtProg
      (WordEncoding.encode (α := (HashRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((hrt, _), _) s => HashRtEnv w hrt s)
      (fun _ _ => 0) := by
  refine Realizes.congr (p := fun ((hrt, salt), kv) =>
      if salt < hrSMax hrt then
        if kv < hrULim hrt then
          BitPackedDoubleTabulation.evalGenProg (hrHpFp hrt, ((hrBase hrt + hrOffFp hrt, salt), kv))
        else pure 0
      else pure 0) ?_ (fun ((_, _), _) => by simp only [fpOfSaltOptRtProg, pure_bind])
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
  all_goals (
    rcases d with ⟨⟨hrt, salt⟩, kv⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, θ, henv, heq_hrt, hseed⟩ := h
    have hth := henv.2.2.2.1
    have hw := henv.2.1
    obtain rfl := henv.2.2.1
    have hU_eq : hrULim hrt = U := congrArg hrULim heq_hrt
    have hS_eq : hrSMax hrt = sMaxWhp c n_max := congrArg hrSMax heq_hrt
    have hOff_eq : hrOffFp hrt = offHashFp c w n_max := congrArg hrOffFp heq_hrt
    obtain ⟨_, henv2⟩ := hashEnvs_of_large hw hth henv.2.2.2.2.1 henv.2.2.2.2.2.1 henv.2.2.2.2.2.2.2
    dsimp only [hrBase] at *
  )
  · rw [hOff_eq]
    exact henv.fits_largeSpace.of_le (hashRt_segments_le (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := hrt.2.1.1)).2.2.le
  · dsimp only [BitPackedDoubleTabulation.EvalGenPre]
    rw [hOff_eq, congrArg hrHpFp heq_hrt]
    dsimp only [hrHpFp, mkHashRt, hpMaskM_mk, hpPowB_mk]
    exact ⟨henv2, hseed.2.1 ▸ Nat.le_sub_one_of_lt θ.fp.alpha.isLt,
      (by rwa [← hS_eq] : salt < sMaxWhp c n_max).trans_le (sMaxWhp_le_pow_bChar hth),
      le_maskM_shiftLeft_of_lt (by rwa [← hU_eq])⟩

theorem fpOfSaltOptRtProg_spec {c U V w n_max base salt kv : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := fpOfSaltOptRtProg ((mkHashRt c U w n_max base, salt), kv)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
       else 0) ∧
    memoryCost prog s ≤ hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have hseg2 := (hashRt_segments_le (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
    (base := base)).2.1
  dsimp only
  unfold fpOfSaltOptRtProg
  simp only [pure_bind, mkHashRt, hrSMax, hrULim, hrBase, hrOffFp, hrHpFp]
  split_ifs with hs hu
  · obtain ⟨hst, hres, hmc, hvp⟩ := evalGenProg_spec hw (w0Whp_pos U)
      (sMaxWhp_le_pow_bChar hth) hseg2 hseed.2 ⟨salt, hs⟩ ⟨kv, hu⟩
    exact ⟨hst, hres, hmc.le, hvp⟩
  all_goals exact ⟨rfl, rfl, Nat.zero_le _, validProg_pure 0⟩

/-- Composite `rKey` from `(b, q)` (`d = ((hrt, b), q)` with `q < 2 ^ quotBitsWhp U n_max`),
matching `FastState.rKeyAt` when `q = fs.quotArr (fs.physSlot n_max b loc)`. -/
@[irreducible] def rKeyOfQuotRtProg : (HashRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((hrt, b), q) => do
    let kv ← feistelReconstructRtProg ((hrt, b), q)
    fpReducedKeyOptRtProg (hrt, kv)

theorem realizes_rKeyOfQuotRt :
    Realizes .exact rKeyOfQuotRtProg
      (WordEncoding.encode (α := (HashRt × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((hrt, _), q) s => QuotHashRtEnv w hrt q s) (fun _ _ => 0) := by
  let w2 : WordEncoding.Map (fun ((((hrt, _), _), k) : ((HashRt × ℕ) × ℕ) × ℕ) => (hrt, k)) :=
    (WordEncoding.Map.fst.comp (WordEncoding.Map.fst.comp .fst)).pair .snd
  refine ((Realizes.bind₀ realizes_feistelReconstructRt
    (w2.realizes realizes_fpReducedKeyOptRt)).consequence ?_ (fun _ _ => le_rfl)).congr
    (fun ((_, _), _) => by
      unfold rKeyOfQuotRtProg
      rfl)
  rintro w ⟨⟨hrt, b⟩, q⟩ s _ _ ⟨c, U, V, _, n_max, θ, henv, heq_hrt, hseed, hq_lt⟩
  obtain rfl := henv.2.2.1
  refine ⟨⟨c, U, V, w, n_max, θ, henv, heq_hrt, hseed, hq_lt⟩, ?_⟩
  rw [heq_hrt, (feistelReconstructRtProg_spec henv hseed).1]
  exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩

theorem rKeyOfQuotRtProg_spec {c U V w n_max base b q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := rKeyOfQuotRtProg ((mkHashRt c U w n_max base, b), q)
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0) ∧
    memoryCost prog s ≤ hashEvalCostWhp c + 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hst1, hres1, hmc1, hvp1⟩ :=
    feistelReconstructRtProg_spec (b := b) (q := q) henv hseed (s := s)
  set kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q
  obtain ⟨hst2, hres2, hmc2, hvp2⟩ :=
    fpReducedKeyOptRtProg_spec (kv := kv) henv hseed (s := s)
  dsimp only
  unfold rKeyOfQuotRtProg
  exact ⟨by rw [clientState_bind, hst1, hres1, hst2],
    by rw [clientResult_bind, hst1, hres1, hres2],
    by
      rw [memoryCost_bind', hst1, hres1]
      omega,
    validProg_bind hvp1 (by
      rw [hst1, hres1]
      exact hvp2)⟩

/-- Composite salted fingerprint from `(((hrt, salt), b), q)` (`q < 2 ^ quotBitsWhp U n_max`),
matching `FastState.fpAt` when `q = fs.quotArr (fs.physSlot n_max b loc)`. -/
@[irreducible] def fpOfQuotRtProg : ((HashRt × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((hrt, salt), b), q) => do
    let kv ← feistelReconstructRtProg ((hrt, b), q)
    fpOfSaltOptRtProg ((hrt, salt), kv)

theorem realizes_fpOfQuotRt :
    Realizes .exact fpOfQuotRtProg
      (WordEncoding.encode (α := ((HashRt × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (((hrt, _), _), q) s => QuotHashRtEnv w hrt q s) (fun _ _ => 0) := by
  let w1 : WordEncoding.Map
      (fun ((((hrt, _), b), q) : ((HashRt × ℕ) × ℕ) × ℕ) => ((hrt, b), q)) :=
    ((WordEncoding.Map.fst.comp (WordEncoding.Map.fst.comp .fst)).pair
      (WordEncoding.Map.snd.comp .fst)).pair .snd
  let w2 : WordEncoding.Map
      (fun (((((hrt, salt), _), _), k) : (((HashRt × ℕ) × ℕ) × ℕ) × ℕ) => ((hrt, salt), k)) :=
    (WordEncoding.Map.fst.comp (WordEncoding.Map.fst.comp .fst)).pair .snd
  refine ((Realizes.bind₀ (w1.realizes realizes_feistelReconstructRt)
    (w2.realizes realizes_fpOfSaltOptRt)).consequence ?_ (fun _ _ => le_rfl)).congr
    (fun (((_, _), _), _) => by
      unfold fpOfQuotRtProg
      rfl)
  rintro w ⟨⟨⟨hrt, salt⟩, b⟩, q⟩ s _ _ ⟨c, U, V, _, n_max, θ, henv, heq_hrt, hseed, hq_lt⟩
  obtain rfl := henv.2.2.1
  refine ⟨⟨c, U, V, w, n_max, θ, henv, heq_hrt, hseed, hq_lt⟩, ?_⟩
  rw [heq_hrt, (feistelReconstructRtProg_spec henv hseed).1]
  exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩

theorem fpOfQuotRtProg_spec {c U V w n_max base salt b q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := fpOfQuotRtProg (((mkHashRt c U w n_max base, salt), b), q)
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
       else 0) ∧
    memoryCost prog s ≤ 2 * hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hst1, hres1, hmc1, hvp1⟩ :=
    feistelReconstructRtProg_spec (b := b) (q := q) henv hseed (s := s)
  set kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q
  obtain ⟨hst2, hres2, hmc2, hvp2⟩ :=
    fpOfSaltOptRtProg_spec (salt := salt) (kv := kv) henv hseed (s := s)
  dsimp only
  unfold fpOfQuotRtProg
  exact ⟨by rw [clientState_bind, hst1, hres1, hst2],
    by rw [clientResult_bind, hst1, hres1, hres2],
    by
      rw [memoryCost_bind', hst1, hres1]
      omega,
    validProg_bind hvp1 (by
      rw [hst1, hres1]
      exact hvp2)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
