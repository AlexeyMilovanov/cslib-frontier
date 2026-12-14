/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Good-Seed Density and Bitstream Bucket-Count Loops for Node-Seed Sampling

Intermediate Word-RAM realization building block toward `#5349` ([LiLiangYuZhou2024],
Section 5.5, Algorithm 4, `arXiv:2310.20536v1`, PDF p. 34 / printed p. 33). Provides:

1. **Good-seed density and uniform seed-sampling law**: defines `goodNodeSeeds`, proves
   `uniform_goodNodeSeeds_ge_half` (`1 / 2 ≤ uniform.toOuterMeasure goodNodeSeeds`), transfers
   `BitstreamSample.sampleBitsLoop_law` to `extractNodeSeed` (`sampleNodeSeed_law`), and proves
   single-bit extractor congruence lemmas (`readBitsAt_congr_single_bits`,
   `extractRouterSeed_congr_bits`, `extractNodeSeed_congr_bits`).
2. **Bitstream bucket-count array subroutines**: defines the `5`-word `BucketCntEnv`
   (`WordEncoding` via `word_enc_structure`), `BucketCntValid`, the `7`-word `BucketRangeEnv`
   (`word_enc_structure`), and parameter-free (`¬ReadsWidth`) `zeroBucketLoopProg`
   (`O(numBuckets)`) and `checkBucketRangeLoopProg` (`O(numBuckets)`) with `Realizes .exact`
   certificates and execution/framing specifications.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase.goodNodeSeeds`:
  `Finset` of good node seeds for level `ℓ` and primitive-ID set `S`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase.BucketCntEnv`,
  `encBucketCntEnv`, `BucketCntValid`, `BucketRangeEnv`, `encBucketRangeEnv`: `5`-word
  bucket-count array descriptor, safety predicate, and `7`-word range-check environment.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase.zeroBucketLoopProg`,
  `ZeroBucketLoopPre`, `checkBucketRangeLoopProg`, `CheckBucketLoopPre`: bitstream bucket zeroing
  and load-range checking loops.

## Main results

* `goodNodeSeeds_nonempty`, `uniform_goodNodeSeeds_ge_half`, `sampleNodeSeed_law`:
  good-seed density `≥ 1 / 2` and exact uniform `NodeSeed` law.
* `readBitsAt_congr_single_bits`, `extractRouterSeed_congr_bits`, `extractNodeSeed_congr_bits`:
  bit-level extractor congruences.
* `realizes_zeroBucketLoop`, `zeroBucketLoop_spec`, `realizes_checkBucketRangeLoop`,
  `checkBucketRangeLoop_spec`: `Realizes .exact` and framed execution specs for the bucket loops.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.Probability Finset
open scoped ENNReal

/-! ## Section 1: Good-Seed Density, Uniform `NodeSeed` Law, and Bit Congruence -/

open scoped Classical in
/-- The `Finset` of node hash seeds `g : P.NodeSeed ℓ` satisfying `P.IsGoodNodeSeed ℓ g S`. -/
@[expose] noncomputable def goodNodeSeeds (P : TreeSchedule) (ℓ : ℕ)
    (S : Finset (P.PrimId ℓ)) : Finset (P.NodeSeed ℓ) :=
  Finset.univ.filter fun g => P.IsGoodNodeSeed ℓ g S

/-- Every valid primitive-ID set (`nLow ℓ ≤ #S ≤ nHigh ℓ`) has a nonempty good-seed set. -/
theorem goodNodeSeeds_nonempty {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {S : Finset (P.PrimId ℓ)}
    (hlo : P.nLow ℓ ≤ #S) (hhi : #S ≤ P.nHigh ℓ) :
    (goodNodeSeeds P ℓ S).Nonempty := by
  classical
  obtain ⟨g, hg⟩ := P.exists_isGoodNodeSeed hcr hℓ S hlo hhi
  exact ⟨g, mem_filter.mpr ⟨mem_univ g, hg⟩⟩

private theorem card_le_two_mul_card_goodNodeSeeds {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {S : Finset (P.PrimId ℓ)}
    (hlo : P.nLow ℓ ≤ #S) (hhi : #S ≤ P.nHigh ℓ) :
    Fintype.card (P.NodeSeed ℓ) ≤ 2 * #(goodNodeSeeds P ℓ S) := by
  have hge := P.card_isGoodNodeSeed_ge hcr hℓ S hlo hhi
  have hn6 := hcr.six_le_nFloor ℓ hℓ
  have hsq : 36 ≤ (P.nFloor ℓ) ^ 2 := by
    calc 36 = 6 ^ 2 := by decide
      _ ≤ (P.nFloor ℓ) ^ 2 := Nat.pow_le_pow_left hn6 2
  have hhalf : (P.nFloor ℓ) ^ 2 ≤ 2 * ((P.nFloor ℓ) ^ 2 - 3) := by omega
  have hmul : (P.nFloor ℓ) ^ 2 * Fintype.card (P.NodeSeed ℓ) ≤
      (P.nFloor ℓ) ^ 2 * (2 * #(goodNodeSeeds P ℓ S)) := by
    calc (P.nFloor ℓ) ^ 2 * Fintype.card (P.NodeSeed ℓ)
        ≤ 2 * ((P.nFloor ℓ) ^ 2 - 3) * Fintype.card (P.NodeSeed ℓ) :=
          Nat.mul_le_mul_right _ hhalf
      _ = 2 * (((P.nFloor ℓ) ^ 2 - 3) * Fintype.card (P.NodeSeed ℓ)) := by ring
      _ ≤ 2 * ((P.nFloor ℓ) ^ 2 * #(goodNodeSeeds P ℓ S)) := Nat.mul_le_mul_left 2 hge
      _ = (P.nFloor ℓ) ^ 2 * (2 * #(goodNodeSeeds P ℓ S)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Uniform `PMF.uniformOfFintype (P.NodeSeed ℓ)` puts mass at least `1 / 2` on good seeds. -/
theorem uniform_goodNodeSeeds_ge_half {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {S : Finset (P.PrimId ℓ)}
    (hlo : P.nLow ℓ ≤ #S) (hhi : #S ≤ P.nHigh ℓ) :
    (1 : ℝ≥0∞) / 2 ≤
      (PMF.uniformOfFintype (P.NodeSeed ℓ)).toOuterMeasure
        {g : P.NodeSeed ℓ | g ∈ goodNodeSeeds P ℓ S} := by
  classical
  have hcard_pos : 0 < Fintype.card (P.NodeSeed ℓ) := Fintype.card_pos
  have hle := card_le_two_mul_card_goodNodeSeeds hcr hℓ hlo hhi
  have hmeas :
      (PMF.uniformOfFintype (P.NodeSeed ℓ)).toOuterMeasure
        {g : P.NodeSeed ℓ | g ∈ goodNodeSeeds P ℓ S} =
      (#(goodNodeSeeds P ℓ S) : ℝ≥0∞) * (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_uniformOfFintype]
    have hfilt : (Finset.univ.filter fun g : P.NodeSeed ℓ =>
        g ∈ {g : P.NodeSeed ℓ | g ∈ goodNodeSeeds P ℓ S}) = goodNodeSeeds P ℓ S := by
      ext g
      simp only [mem_filter, mem_univ, Set.mem_ofPred_eq, true_and]
    rw [hfilt]
  rw [hmeas, ← div_eq_mul_inv]
  have hne0 : (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hneT : (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneT),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  calc (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞)
      ≤ ((2 * #(goodNodeSeeds P ℓ S) : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
    _ = 2 * (#(goodNodeSeeds P ℓ S) : ℝ≥0∞) := by
        push_cast
        ring

/-- Sampling `P.nodeHashSeedBits ℓ` bits via `sampleBitsLoop` induces the exact uniform distribution
`PMF.uniformOfFintype (P.NodeSeed ℓ)` under `extractNodeSeed`. -/
theorem sampleNodeSeed_law (P : TreeSchedule) {ℓ n_clmul w nodeBitOff : ℕ}
    {env : SampleBitEnv} {s₀ : Memory.State}
    (hw_eq : env.w = w) (hoc_eq : env.oneConst = 1)
    (hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w) :
    (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env (P.nodeHashSeedBits ℓ) nodeBitOff) s₀).map
      fun (_, s') => extractNodeSeed P ℓ env.streamBase nodeBitOff n_clmul w s'.mem) =
      PMF.uniformOfFintype (P.NodeSeed ℓ) := by
  have hw_pos : 0 < w := by
    rcases eq_or_ne ℓ 0 with rfl | h0
    · have h0d : 0 < P.depth := Nat.lt_of_lt_of_le (by decide) P.two_le_depth
      by_cases hdt : P.usesDoubleTabRouter 0
      · have h1 : 1 ≤ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
            (P.routerRightUniv 0) := by
          rw [FeistelPerm.childRouterCharBits_eq]
          exact le_max_left 1 _
        exact Nat.one_pos.trans_le (h1.trans (hb_dt h0d hdt).1)
      · exact (effChunkBits_pos _ _).trans_le (hcl_rt h0d hdt)
    · exact (effChunkBits_pos _ _).trans_le (hcl_id h0)
  have hcomp :
      (fun p : ℕ × Memory.State =>
        extractNodeSeed P ℓ env.streamBase nodeBitOff n_clmul w p.2.mem) =
      (nodeSeedBitsEquiv P ℓ) ∘
        fun p : ℕ × Memory.State =>
          extractBits env.streamBase nodeBitOff (P.nodeHashSeedBits ℓ) w p.2.mem :=
    funext fun ⟨_, s'⟩ => extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt s'.mem
  have hsbl := sampleBitsLoop_law (w := w) (hw_eq ▸ hw_pos) hoc_eq (P.nodeHashSeedBits ℓ)
    nodeBitOff s₀
  rw [hw_eq] at hsbl
  rw [hcomp, ← PMF.map_comp, hsbl, PMF.uniformOfFintype_map_equiv]

/-- Bit-level congruence: if `mem'` and `mem` agree on every single bit inside `[off, off + width)`,
then `readBitsAt streamBase off width w mem' = readBitsAt streamBase off width w mem`. -/
theorem readBitsAt_congr_single_bits {streamBase off width w : ℕ} {mem mem' : ℕ → ℕ}
    (hkw : width ≤ w)
    (hbit : ∀ j < width,
      readBitsAt streamBase (off + j) 1 w mem' = readBitsAt streamBase (off + j) 1 w mem) :
    readBitsAt streamBase off width w mem' = readBitsAt streamBase off width w mem := by
  rw [readBitsAt_eq_packLimbs_one hkw mem', readBitsAt_eq_packLimbs_one hkw mem]
  exact packLimbs_congr hbit

/-- Bitstream extractor congruence for `extractRouterSeed`. -/
theorem extractRouterSeed_congr_bits (P : TreeSchedule)
    {ℓ streamBase seedBitOff n_clmul w : ℕ} {mem mem' : ℕ → ℕ}
    (hcl : ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (hbit : ∀ pos, seedBitOff ≤ pos → pos < seedBitOff + P.routerSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  rw [extractRouterSeed_eq_equiv P hcl hb_dt mem',
    extractRouterSeed_eq_equiv P hcl hb_dt mem]
  congr 1
  funext j
  exact Fin.ext (hbit (seedBitOff + j.val) (Nat.le_add_right _ _) (by omega))

/-- Bitstream extractor congruence for `extractNodeSeed`. -/
theorem extractNodeSeed_congr_bits (P : TreeSchedule)
    {ℓ streamBase nodeBitOff n_clmul w : ℕ} {mem mem' : ℕ → ℕ}
    (hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (hbit : ∀ pos, nodeBitOff ≤ pos → pos < nodeBitOff + P.nodeHashSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem := by
  rw [extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem',
    extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem]
  congr 1
  funext j
  exact Fin.ext (hbit (nodeBitOff + j.val) (Nat.le_add_right _ _) (by omega))

/-! ## Section 2: Shared Bitstream Bucket-Count Array Subroutines -/

/-- Environment describing a contiguous `numBuckets`-entry bucket-count array of `cntBits`-bit
entries starting at `(streamBase, cntBitOff)`. -/
structure BucketCntEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the bucket-count array in `streamBase`. -/
  cntBitOff : ℕ
  /-- Bit width per counter entry (`1 ≤ cntBits ≤ w`). -/
  cntBits : ℕ
  /-- Number of contiguous buckets. -/
  numBuckets : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `BucketCntEnv`. -/
word_enc_structure encBucketCntEnv : BucketCntEnv where
  w : wordWords,
  streamBase : wordWords,
  cntBitOff : wordWords,
  cntBits : wordWords,
  numBuckets : wordWords

instance : WordEncoding BucketCntEnv := ⟨5, encBucketCntEnv⟩

/-- Well-formedness of a `BucketCntEnv` inside bitstream `[0, totalBits)`. -/
@[expose] def BucketCntValid (w totalBits : ℕ) (e : BucketCntEnv) (s : Memory.State) : Prop :=
  e.w = w ∧ 1 ≤ e.cntBits ∧ e.cntBits ≤ w ∧ Fits w totalBits ∧
  e.cntBitOff + e.numBuckets * e.cntBits ≤ totalBits ∧
  e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem BucketCntValid.step_bounds {w totalBits b : ℕ} {e : BucketCntEnv}
    {s : Memory.State} (hv : BucketCntValid w totalBits e s) (hb_lt : b < e.numBuckets) :
    e.w = w ∧ 0 < w ∧ e.cntBits ≤ w ∧
    e.cntBitOff + b * e.cntBits < totalBits ∧
    e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    Fits w (e.cntBitOff + b * e.cntBits) ∧ Fits w (b + 1) := by
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩ := hv
  have hbd' : e.cntBitOff + b * e.cntBits + e.cntBits ≤ totalBits := by stride_omega
  have hb1_le : b + 1 ≤ e.numBuckets * e.cntBits := by stride_omega
  exact ⟨rfl, by omega, hcbw, by omega, hfr, by wram_omega, by wram_omega⟩

private def zeroBucketStepProg : BucketCntEnv × ℕ → Memory.Prog ℕ
  | (e, b) => do
    writeBitsAtGenProg (⟨e.streamBase, e.cntBitOff + b * e.cntBits, e.cntBits, e.w⟩, 0)
    pure (b + 1)

private def ZeroBucketStepPre (w : ℕ) : BucketCntEnv × ℕ → Memory.State → Prop
  | (e, b), s => ∃ totalBits, BucketCntValid w totalBits e s ∧ b < e.numBuckets

private theorem realizes_zeroBucketStep :
    Realizes .exact zeroBucketStepProg
      (WordEncoding.encode (α := BucketCntEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      ZeroBucketStepPre (fun _ _ => 0) := by
  have hw0 := realizes_writeBitsAtGen
  realize
  all_goals (
    rcases d with ⟨e, b⟩
    obtain ⟨totalBits, hv, hb_lt⟩ := h
    obtain ⟨rfl, hw, hcbw, hpos_lt, hfr, hfit_pos, hfit_b⟩ := hv.step_bounds hb_lt
    first
      | exact hfit_pos
      | exact hfit_b
      | exact ⟨totalBits, rfl, hw, hcbw, hpos_lt, hfr⟩)

/-- Safety domain for `zeroBucketLoopProg`. -/
@[expose] def ZeroBucketLoopPre (w : ℕ) :
    (BucketCntEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, b), fuel), s =>
    ∃ totalBits, BucketCntValid w totalBits e s ∧ b + fuel ≤ e.numBuckets

/-- Zero `cnt[b .. b + fuel - 1]` inside `e.streamBase` at `e.cntBitOff`. -/
def zeroBucketLoopProg : (BucketCntEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, b), fuel) => iterate zeroBucketStepProg e fuel b

private theorem zeroBucketLoop_iter_spec {w totalBits b fuel : ℕ} {e : BucketCntEnv}
    {s₀ : Memory.State} (hv : BucketCntValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hb_le : b + fuel ≤ e.numBuckets) :
    let prog := zeroBucketLoopProg ((e, b), fuel)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    iterationSafe zeroBucketStepProg ZeroBucketStepPre w e fuel b s₀ ∧
    Memory.FramedTriple w s₀ prog (4 * fuel) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ j, b ≤ j → j < b + fuel →
        readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩ := hv
  have hw : 0 < e.w := by omega
  let inv (k cur : ℕ) (s : Memory.State) : Prop :=
    cur = b + k ∧ s.frontier = s₀.frontier ∧ Memory.WellFormed e.w s ∧
    (∀ j, b ≤ j → j < b + k →
      readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits e.w s.mem = 0) ∧
    (∀ off width,
      (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
      readBitsAt e.streamBase off width e.w s.mem =
        readBitsAt e.streamBase off width e.w s₀.mem)
  refine Memory.FramedTriple.iterate inv
    ⟨rfl, rfl, hwf₀, fun _ h1 h2 => absurd h1 (not_le_of_gt h2), fun _ _ _ => rfl⟩
    (fun k hk cur s ⟨hcur, hsfr, hswf, hzero, hbits⟩ _ => by
      subst cur
      have hm' : (b + k) * e.cntBits + e.cntBits ≤ e.numBuckets * e.cntBits := by stride_omega
      have hpos_lt : e.cntBitOff + (b + k) * e.cntBits < totalBits := by omega
      have hft := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
        (endBit := totalBits) (bitPos := e.cntBitOff + (b + k) * e.cntBits)
        (width := e.cntBits) (val := 0) hcbw hpos_lt hswf (hsfr.symm ▸ hfr)
      refine ⟨⟨totalBits, ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hsfr.symm ▸ hfr⟩, by omega⟩, ?_⟩
      unfold zeroBucketStepProg
      framed_triple
      refine ⟨by omega, hsfr, hswf.writeBitsAt hcbw 0, fun j hbj hj => ?_,
        fun off width hob => ?_⟩
      · rw [← Nat.add_assoc] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega))]
          exact hzero j hbj hlt
        · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
      · rw [readBitsAt_writeBitsAt_of_disjoint hw
          (hob.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega)))]
        exact hbits off width hob)
    fun _ _ ⟨_, hsfr, hswf, hzero, hbits⟩ _ => ⟨hsfr, hswf, hzero, hbits⟩

/-- Parameter-free `Realizes .exact` certificate for `zeroBucketLoopProg`. -/
theorem realizes_zeroBucketLoop :
    Realizes .exact zeroBucketLoopProg
      (WordEncoding.encode (α := (BucketCntEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      ZeroBucketLoopPre (fun _ _ => 0) :=
  (Realizes.iterate₀ (WordEncoding.encode (α := BucketCntEnv))
    (WordEncoding.encode (α := ℕ)) realizes_zeroBucketStep fun _ _ => by
      dsimp only [zeroBucketStepProg]
      prog_cost [memoryCost_writeBitsAtGenProg]).consequence
    (fun _ ⟨⟨_, _⟩, _⟩ _ _ hwf ⟨_, hv, hbl⟩ => (zeroBucketLoop_iter_spec hv hwf hbl).1)
    fun _ _ => le_rfl

/-- Specification for `zeroBucketLoopProg ((e, 0), e.numBuckets)`. -/
theorem zeroBucketLoop_spec {w totalBits : ℕ} {e : BucketCntEnv} {s₀ : Memory.State}
    (hv : BucketCntValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀) :
    let prog := zeroBucketLoopProg ((e, 0), e.numBuckets)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    ZeroBucketLoopPre w ((e, 0), e.numBuckets) s₀ ∧
    Memory.FramedTriple w s₀ prog (4 * e.numBuckets) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ b < e.numBuckets,
        readBitsAt e.streamBase (e.cntBitOff + b * e.cntBits) e.cntBits w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  obtain ⟨_, hft⟩ := zeroBucketLoop_iter_spec hv hwf₀ (Nat.zero_add _).le
  exact ⟨⟨totalBits, hv, (Nat.zero_add _).le⟩, hft.mono le_rfl fun _ _ ⟨hfr, hwf, hz, hb⟩ =>
    ⟨hfr, hwf, fun b hb_lt => hz b (Nat.zero_le _) ((Nat.zero_add _).symm ▸ hb_lt), hb⟩⟩

/-- Environment describing a bucket-count array together with inclusive target range `[lo, hi]`. -/
structure BucketRangeEnv where
  /-- Underlying bucket-count array descriptor. -/
  cnt : BucketCntEnv
  /-- Inclusive lower count bound. -/
  lo : ℕ
  /-- Inclusive upper count bound. -/
  hi : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `BucketRangeEnv`. -/
word_enc_structure encBucketRangeEnv : BucketRangeEnv where
  cnt : encBucketCntEnv,
  lo : wordWords,
  hi : wordWords

instance : WordEncoding BucketRangeEnv := ⟨7, encBucketRangeEnv⟩

private def checkBucketStepProg : BucketRangeEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (r, (b, ok)) => do
    let v ← readBitsAtGenProg
      ⟨r.cnt.streamBase, r.cnt.cntBitOff + b * r.cnt.cntBits, r.cnt.cntBits, r.cnt.w⟩
    if r.lo ≤ v ∧ v ≤ r.hi then pure (b + 1, ok) else pure (b + 1, 0)

private def CheckBucketStepPre (w : ℕ) : BucketRangeEnv × (ℕ × ℕ) → Memory.State → Prop
  | (r, (b, _)), s => ∃ totalBits, BucketCntValid w totalBits r.cnt s ∧ b < r.cnt.numBuckets

private theorem realizes_checkBucketStep :
    Realizes .exact checkBucketStepProg
      (WordEncoding.encode (α := BucketRangeEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CheckBucketStepPre (fun _ _ => 0) := by
  have hr := realizes_readBitsAtGen
  realize
  all_goals (
    rcases d with ⟨r, ⟨b, ok⟩⟩
    obtain ⟨totalBits, hv, hb_lt⟩ := h
    obtain ⟨rfl, hw, hcbw, hpos_lt, hfr, hfit_pos, hfit_b⟩ := hv.step_bounds hb_lt
    first
      | exact hfit_pos
      | exact hfit_b
      | exact ⟨totalBits, rfl, hw, hcbw, hpos_lt, hfr⟩)

/-- Safety domain for `checkBucketRangeLoopProg`. -/
@[expose] def CheckBucketLoopPre (w : ℕ) :
    (BucketRangeEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((r, (b, _)), fuel), s =>
    ∃ totalBits, BucketCntValid w totalBits r.cnt s ∧ b + fuel ≤ r.cnt.numBuckets

/-- Check `∀ b < r.cnt.numBuckets, r.lo ≤ cnt[b] ≤ r.hi`, returning `1` iff all buckets are in
range. -/
def checkBucketRangeLoopProg : (BucketRangeEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((r, st), fuel) => iterate checkBucketStepProg r fuel st

private theorem checkBucketRangeLoop_iter_spec {w totalBits b ok fuel : ℕ}
    {r : BucketRangeEnv} {s₀ : Memory.State} (hv : BucketCntValid w totalBits r.cnt s₀)
    (hb_le : b + fuel ≤ r.cnt.numBuckets) :
    let prog := checkBucketRangeLoopProg ((r, (b, ok)), fuel)
    iterationSafe checkBucketStepProg CheckBucketStepPre w r fuel (b, ok) s₀ ∧
    Memory.FramedTriple w s₀ prog (2 * fuel) ∅ fun res t =>
      t = s₀ ∧
      ((ok = 0 ∨ ok = 1) → res.2 = 0 ∨ res.2 = 1) ∧
      (ok = 1 → (res.2 = 1 ↔ ∀ j, b ≤ j → j < b + fuel →
        let c := readBitsAt r.cnt.streamBase (r.cnt.cntBitOff + j * r.cnt.cntBits)
          r.cnt.cntBits w s₀.mem
        r.lo ≤ c ∧ c ≤ r.hi)) := by
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩ := hv
  have hw : 0 < r.cnt.w := by omega
  let inv (k : ℕ) (st : ℕ × ℕ) (s : Memory.State) : Prop :=
    s = s₀ ∧ st.1 = b + k ∧ ((ok = 0 ∨ ok = 1) → st.2 = 0 ∨ st.2 = 1) ∧
    (ok = 1 → (st.2 = 1 ↔ ∀ j, b ≤ j → j < b + k →
      let c := readBitsAt r.cnt.streamBase (r.cnt.cntBitOff + j * r.cnt.cntBits)
        r.cnt.cntBits r.cnt.w s₀.mem
      r.lo ≤ c ∧ c ≤ r.hi))
  refine Memory.FramedTriple.iterate inv
    ⟨rfl, rfl, fun h => h, fun h => ⟨fun _ _ h1 h2 => absurd h1 (not_le_of_gt h2), fun _ => h⟩⟩
    (fun k hk ⟨cur, curOk⟩ s ⟨hs_eq, hcur, hok01, hiff⟩ _ => by
      subst s
      dsimp only at hcur hok01 hiff
      subst cur
      have hbd' : r.cnt.cntBitOff + (b + k) * r.cnt.cntBits + r.cnt.cntBits ≤ totalBits := by
        stride_omega
      have hft := readBitsAtGenProg_framedTriple (s := s₀)
        (a := ⟨r.cnt.streamBase, r.cnt.cntBitOff + (b + k) * r.cnt.cntBits,
          r.cnt.cntBits, r.cnt.w⟩)
        rfl hw (by omega : r.cnt.cntBitOff + (b + k) * r.cnt.cntBits < totalBits) hfr
      refine ⟨⟨totalBits, ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩, by omega⟩, ?_⟩
      unfold checkBucketStepProg
      framed_triple
      · next hrg =>
          refine ⟨rfl, by omega, hok01, fun h1 => ?_⟩
          rw [hiff h1]
          exact ⟨fun h j hbj hj => by
            rw [← Nat.add_assoc] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h j hbj hlt
            · exact hrg,
            fun h j hbj hj => h j hbj (Nat.lt_succ_of_lt hj)⟩
      · next hrg =>
          refine ⟨rfl, by omega, fun _ => Or.inl rfl, fun _ =>
            ⟨fun h0 => absurd h0 (by omega), fun h =>
              absurd (h (b + k) (Nat.le_add_right _ _) (Nat.lt_succ_self _)) hrg⟩⟩)
    fun _ _ ⟨hs_eq, _, h01, hiff⟩ _ => ⟨hs_eq, h01, hiff⟩

/-- Parameter-free `Realizes .exact` certificate for `checkBucketRangeLoopProg`. -/
theorem realizes_checkBucketRangeLoop :
    Realizes .exact checkBucketRangeLoopProg
      (WordEncoding.encode (α := (BucketRangeEnv × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      CheckBucketLoopPre (fun _ _ => 0) :=
  (Realizes.iterate₀ (WordEncoding.encode (α := BucketRangeEnv))
    (WordEncoding.encode (α := ℕ × ℕ)) realizes_checkBucketStep fun ⟨r, _⟩ s => by
      dsimp only [checkBucketStepProg]
      prog_cost [memoryCost_readBitsAtGenProg]).consequence
    (fun _ ⟨⟨_, _⟩, _⟩ _ _ _ ⟨_, hv, hbl⟩ => (checkBucketRangeLoop_iter_spec hv hbl).1)
    fun _ _ => le_rfl

/-- Specification for `checkBucketRangeLoopProg ((r, (0, 1)), r.cnt.numBuckets)`. -/
theorem checkBucketRangeLoop_spec {w totalBits : ℕ} {r : BucketRangeEnv} {s₀ : Memory.State}
    (hv : BucketCntValid w totalBits r.cnt s₀) :
    let prog := checkBucketRangeLoopProg ((r, (0, 1)), r.cnt.numBuckets)
    CheckBucketLoopPre w ((r, (0, 1)), r.cnt.numBuckets) s₀ ∧
    Memory.FramedTriple w s₀ prog (2 * r.cnt.numBuckets) ∅ fun res t =>
      t = s₀ ∧
      (res.2 = 0 ∨ res.2 = 1) ∧
      (res.2 = 1 ↔ ∀ b < r.cnt.numBuckets,
        let c := readBitsAt r.cnt.streamBase (r.cnt.cntBitOff + b * r.cnt.cntBits)
          r.cnt.cntBits w s₀.mem
        r.lo ≤ c ∧ c ≤ r.hi) := by
  obtain ⟨_, hft⟩ := checkBucketRangeLoop_iter_spec hv (Nat.zero_add _).le
  refine ⟨⟨totalBits, hv, (Nat.zero_add _).le⟩, hft.mono le_rfl fun _ _ ⟨ht, h01, hiff⟩ =>
    ⟨ht, h01 (Or.inr rfl), ?_⟩⟩
  simpa only [Nat.zero_add] using
    (hiff rfl).trans ⟨fun h b hb => h b (Nat.zero_le _) hb, fun h b _ hb => h b hb⟩

private example : ∃ (e : BucketCntEnv) (s₀ s₁ : Memory.State),
    s₁ = (Memory.spec 0).clientState s₀ (zeroBucketLoopProg ((e, 0), e.numBuckets)) ∧
    BucketCntValid 16 16 e s₀ ∧
    ZeroBucketLoopPre 16 ((e, 0), e.numBuckets) s₀ ∧
    CheckBucketLoopPre 16 ((⟨e, 0, 0⟩, (0, 1)), e.numBuckets) s₁ ∧
    ((Memory.spec 0).clientResult s₁
      (checkBucketRangeLoopProg ((⟨e, 0, 0⟩, (0, 1)), e.numBuckets))).2 = 1 ∧
    ((Memory.spec 0).clientResult s₁
      (checkBucketRangeLoopProg ((⟨e, 1, 1⟩, (0, 1)), e.numBuckets))).2 = 0 := by
  let e : BucketCntEnv := ⟨16, 0, 0, 4, 2⟩
  let s₀ : Memory.State := ⟨fun _ => 1, 8⟩
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun _ => by
    dsimp only [s₀]
    decide⟩
  have hv₀ : BucketCntValid 16 16 e s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨hz_pre, hft_z⟩ := zeroBucketLoop_spec hv₀ hwf₀
  obtain ⟨_, s₁, _, hs₁_eq, _, _, hz_fr, _, hz_zero, _⟩ := hft_z.exists_eq
  have hv₁ : BucketCntValid 16 16 e s₁ :=
    ⟨rfl, by decide, by decide, by decide, by decide, hz_fr.symm ▸ (by decide)⟩
  obtain ⟨hc_pre, hft_c⟩ := checkBucketRangeLoop_spec (r := ⟨e, 0, 0⟩) hv₁
  obtain ⟨r0, _, hr0, _, _, _, _, _, hc_iff⟩ := hft_c.exists_eq
  obtain ⟨_, hft_m⟩ := checkBucketRangeLoop_spec (r := ⟨e, 1, 1⟩) hv₁
  obtain ⟨r1, _, hr1, _, _, _, _, _, hc_miss⟩ := hft_m.exists_eq
  refine ⟨e, s₀, s₁, hs₁_eq.symm, hv₀, hz_pre, hc_pre, hr0 ▸ hc_iff.mpr fun b hb => ?_, ?_⟩
  · rw [hz_zero b hb]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hr1]
    by_contra hne
    have h0 := (hc_miss.mp (by omega)) 0 (by decide)
    rw [hz_zero 0 (by decide)] at h0
    dsimp only at h0
    omega

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
end
