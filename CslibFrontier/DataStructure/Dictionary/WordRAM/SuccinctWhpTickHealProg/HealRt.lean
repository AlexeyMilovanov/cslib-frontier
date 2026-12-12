/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.Tactic.Realize

/-!
# Runtime Bundle and Capacity Bounds for `SuccinctWhp` Self-Healing

This internal support module provides the 16-word `HealRt` runtime parameter bundle and bucket/pool
capacity bounds under `WhpLargeEnv` shared across the parallel `csrToFastGenProg` phase modules.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.HealRt`, `mkHealRt`, `mkHealRtGenProg`:
  compact 16-word runtime parameter bundle for `csrToFastGenProg` array phases.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.hl_bounds`: segment index bounds under
  `WhpLargeEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_mkHealRtGen`,
  `mkHealRtGenProg_spec`: realization and exactness specifications for `mkHealRtGenProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## `HealRt` 16-Word Runtime Bundle -/

/-- Compact 16-word runtime bundle for `csrToFastGenProg` array phases:
`((((base, w), (nMax, M)), ((cf, cb), (totalLoc, poolSize))),`
` ((gBits, tcEntries), ((offBm, offFb), ((offBp, offPs), (offPo, offLs)))))`. -/
abbrev HealRt : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
    ((ℕ × ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))

/-- Base word address in `HealRt`. -/
@[expose] def hlBase (rt : HealRt) : ℕ := rt.1.1.1.1
/-- Machine word width `w` in `HealRt`. -/
@[expose] def hlW (rt : HealRt) : ℕ := rt.1.1.1.2
/-- Capacity `n_max` in `HealRt`. -/
@[expose] def hlNMax (rt : HealRt) : ℕ := rt.1.1.2.1
/-- Bucket count `numBucketsWhp n_max` in `HealRt`. -/
@[expose] def hlM (rt : HealRt) : ℕ := rt.1.1.2.2
/-- Front-yard capacity `capFrontWhp n_max` in `HealRt`. -/
@[expose] def hlCF (rt : HealRt) : ℕ := rt.1.2.1.1
/-- Backyard pointer capacity `capBackWhp n_max` in `HealRt`. -/
@[expose] def hlCB (rt : HealRt) : ℕ := rt.1.2.1.2
/-- Per-bucket coordinate limit `totalLocalCoordsWhp n_max` in `HealRt`. -/
@[expose] def hlTotalLoc (rt : HealRt) : ℕ := rt.1.2.2.1
/-- Backyard pool size `poolSizeWhp n_max` in `HealRt`. -/
@[expose] def hlPoolSize (rt : HealRt) : ℕ := rt.1.2.2.2
/-- Global pointer bit-width `globalPtrBits n_max` in `HealRt`. -/
@[expose] def hlGBits (rt : HealRt) : ℕ := rt.2.1.1
/-- Trie child-entry count `trieChildEntriesWhp c n_max` in `HealRt`. -/
@[expose] def hlTcEntries (rt : HealRt) : ℕ := rt.2.1.2
/-- Offset `offBktMeta` in `HealRt`. -/
@[expose] def hlOffBm (rt : HealRt) : ℕ := rt.2.2.1.1
/-- Offset `offFbStart` in `HealRt`. -/
@[expose] def hlOffFb (rt : HealRt) : ℕ := rt.2.2.1.2
/-- Offset `offBackPtr` in `HealRt`. -/
@[expose] def hlOffBp (rt : HealRt) : ℕ := rt.2.2.2.1.1
/-- Offset `offPoolFreeStack` in `HealRt`. -/
@[expose] def hlOffPs (rt : HealRt) : ℕ := rt.2.2.2.1.2
/-- Offset `offPoolOwner` in `HealRt`. -/
@[expose] def hlOffPo (rt : HealRt) : ℕ := rt.2.2.2.2.1
/-- Offset `offLocState` in `HealRt`. -/
@[expose] def hlOffLs (rt : HealRt) : ℕ := rt.2.2.2.2.2

/-- Construct `HealRt` for `(c, U, V, w, n_max, base)`. -/
@[expose] def mkHealRt (c U V w n_max base : ℕ) : HealRt :=
  ((((base, w), (n_max, numBucketsWhp n_max)),
    ((capFrontWhp n_max, capBackWhp n_max),
     (totalLocalCoordsWhp n_max, poolSizeWhp n_max))),
   ((globalPtrBits n_max, trieChildEntriesWhp c n_max),
    ((offBktMeta c U V w n_max, offFbStart c U V w n_max),
     ((offBackPtr c U V w n_max, offPoolFreeStack c U V w n_max),
      (offPoolOwner c U V w n_max, offLocState c U V w n_max)))))

@[simp] theorem hlBase_mk (c U V w n_max base : ℕ) :
    hlBase (mkHealRt c U V w n_max base) = base := rfl
@[simp] theorem hlW_mk (c U V w n_max base : ℕ) :
    hlW (mkHealRt c U V w n_max base) = w := rfl
@[simp] theorem hlM_mk (c U V w n_max base : ℕ) :
    hlM (mkHealRt c U V w n_max base) = numBucketsWhp n_max := rfl
@[simp] theorem hlPoolSize_mk (c U V w n_max base : ℕ) :
    hlPoolSize (mkHealRt c U V w n_max base) = poolSizeWhp n_max := rfl
@[simp] theorem hlGBits_mk (c U V w n_max base : ℕ) :
    hlGBits (mkHealRt c U V w n_max base) = globalPtrBits n_max := rfl
@[simp] theorem hlOffBm_mk (c U V w n_max base : ℕ) :
    hlOffBm (mkHealRt c U V w n_max base) = offBktMeta c U V w n_max := rfl

/-- Parameter-free `HealRt` envelope. -/
@[expose] def HealRtEnvGen (w : ℕ) (rt : HealRt) : Prop :=
  ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w (hlBase rt) ∧
    rt = mkHealRt c U V w₀ n_max (hlBase rt)

/-- Shared precondition for per-bucket outer loops over `HealRt × ℕ`. -/
@[expose] def HealBktStepPre (w : ℕ) (d : HealRt × ℕ) (_s : Memory.State) : Prop :=
  HealRtEnvGen w d.1 ∧ d.2 < hlM d.1

/-- Assemble `HealRt` from `(WhpCoreParams, base)` in zero memory steps. -/
@[irreducible] def mkHealRtGenProg : WhpCoreParams × ℕ → Memory.Prog HealRt
  | (cp, base_in) => do
    let base ← pure base_in
    let a1 ← pure ((base, wpW cp), (wpNMax cp, wpM cp))
    let a2 ← pure ((wpCapFront cp, wpCapBack cp), (wpTotalLoc cp, wpPoolSize cp))
    let b1 ← pure (wpGlobalPtrBits cp, wpTrieChildEntries cp)
    let b2 ← pure (wpOffBktMeta cp, wpOffFbStart cp)
    let b3 ← pure (wpOffBackPtr cp, wpOffPoolFreeStack cp)
    let b4 ← pure (wpOffPoolOwner cp, wpOffLocState cp)
    pure ((a1, a2), (b1, (b2, (b3, b4))))

/-- `Realizes .exact` certificate for `mkHealRtGenProg`. -/
theorem realizes_mkHealRtGen :
    Realizes .exact mkHealRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := HealRt))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  unfold mkHealRtGenProg
  realize

/-- Exact specification of `mkHealRtGenProg` in the large regime. -/
theorem mkHealRtGenProg_spec {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    let prog := mkHealRtGenProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkHealRt c U V w n_max base ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  dsimp only
  unfold mkHealRtGenProg
  simp only [wp_large_w hth, wp_large_nMax hth, wp_large_M hth,
    wp_large_capFront hth, wp_large_capBack hth, wp_large_totalLoc hth, wp_large_poolSize hth,
    wp_large_globalPtrBits hth, wp_large_trieChildEntries hth, wp_large_offBktMeta hth,
    wp_large_offFbStart hth, wp_large_offBackPtr hth, wp_large_offPoolFreeStack hth,
    wp_large_offPoolOwner hth, wp_large_offLocState hth, pure_bind]
  exact ⟨rfl, rfl, validProg_pure _⟩

/-- Parameter and bit-width bounds implied by `WhpLargeEnv`. -/
theorem hl_bounds {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let M := numBucketsWhp n_max
    M < n_max ∧
    16 * M ≤ n_max ∧
    M * capBackWhp n_max ≤ n_max ∧
    poolSizeWhp n_max ≤ n_max ∧
    2 * totalLocalCoordsWhp n_max < n_max ∧
    trieChildEntriesWhp c n_max ≤ n_max ∧
    3 ≤ w ∧
    globalPtrBits n_max ≤ w := by
  have hth := henv.2.2.2.1
  have hL2 := two_le_slabScale n_max
  have hML12 := numBucketsWhp_mul_scale_pow12_le hth
  have hM_ge := (large_bounds_lt_n_max hth).1
  have h16M := sixteen_mul_numBuckets_le_n_max hth
  have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
    unfold capBackWhp; rw [pow_succ' _ 11]; exact Nat.mul_le_mul_right _ hL2
  have hMcb : numBucketsWhp n_max * capBackWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ hcb_le).trans hML12
  have htot3 := @totalLocalCoordsWhp_le_three_mul n_max
  have hL_pos : 1 ≤ (slabScale n_max) ^ 12 := Nat.one_le_pow 12 _ (slabScale_pos n_max)
  have h1024 : 1024 * (slabScale n_max) ^ 12 ≤ n_max :=
    (Nat.mul_le_mul_right _ hM_ge).trans hML12
  have h2tot : 2 * totalLocalCoordsWhp n_max < n_max := by omega
  have htc_le : trieChildEntriesWhp c n_max ≤ n_max := by
    have hsub := (sublinear_table_bits_le hth).2.2.2.1
    exact (Nat.le_mul_of_pos_right _ (globalPtrBits_pos_of_large hth)).trans hsub
  have hlog := henv.log_lt_w
  have hge := log_ge_mul_ell hth
  have hell := one_le_logLogFactor n_max
  exact ⟨by omega, h16M, hMcb, Nat.sub_le _ _, h2tot, htc_le, by omega,
    globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
