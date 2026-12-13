/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.BcsTrace
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BCS Verifier Readout Interface and Intermediate Readout-Level QROM Soundness

This module defines the `BcsVerifierReadout` interface linking a two-channel quantum algorithm's
output basis register to `Cslib.Crypto.Protocols.BCS.iopVerify`, and proves intermediate
readout-level adaptive QROM soundness and straight-line online QROM knowledge soundness via
`CslibFrontier.Crypto.Quantum.QROM.BcsTrace` ([CMS2019]; [Zhandry2019]; [CFHL2021]).

**Scope note:** Both theorems are intermediate steps toward end-to-end `bcsVerify` QROM soundness
and knowledge soundness (tracked under `#4987` and `#643`): they abstract over a
`BcsVerifierReadout` whose readout registers match the oracles on accepting branches (`hsupp`), and
`bcs_readout_qrom_knowledge_soundness` assumes the deterministic-extraction predicate
`IOPDeterministicRoundByRoundKnowledgeSoundness` (compare
`CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`; general probabilistic /
state-restoration knowledge soundness remains open in `#6042` and `#5293`).
No `register_result` entry is added pending the end-to-end `bcsVerify` theorem and source
verification.

## Main definitions

* `Cslib.Crypto.QROM.BcsVerifierReadout`: readout interface linking a two-channel quantum
  algorithm's output register to verifier queries and `Cslib.Crypto.Protocols.BCS.iopVerify`.

## Main results

* `Cslib.Crypto.QROM.bcs_goodSteps_of_not_bcsBadDB`: round-by-round persistence along recorded
  Fiat–Shamir challenges outside `bcsBadDB`.
* `Cslib.Crypto.QROM.bcs_readout_qrom_soundness`: intermediate readout-level adaptive QROM
  soundness step for the BCS transform.
* `Cslib.Crypto.QROM.twoChannel_readout_measureProb_le`: generic two-channel compressed-oracle
  readout covering bound for an arbitrary bad-database event `Bad` with norm bound `B`.
* `Cslib.Crypto.QROM.bcs_readout_qrom_knowledge_soundness`: intermediate readout-level adaptive
  straight-line online QROM knowledge-soundness step under deterministic round-by-round extraction
  (zero rewinding, exact marginal output equivalence).

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open scoped BigOperators

/-! ### Verifier readout interface & readout-level CMS19 QROM soundness / knowledge soundness -/

section BcsReadout

variable {r d σ q_V : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}
variable [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
variable [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal] [Fintype W]

/-- Readout interface tying a two-channel QROM algorithm's output basis register to BCS verifier
queries and `Cslib.Crypto.Protocols.BCS.iopVerify`. -/
structure BcsVerifierReadout (r d σ q_V : ℕ) (Stmt Wit Sym Chal : Type)
    (ι_MT ι_FS W : Type*) [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal) where
  /-- Adaptive statement output by the adversary. -/
  stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt
  /-- BCS proof output by the adversary. -/
  prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym
  /-- Claimed round challenges read out by the verifier. -/
  chals : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → Chal
  /-- Fiat–Shamir oracle input queried in each round `j : Fin r`. -/
  fsSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → ι_FS
  /-- Active mask for the `q_V` verifier Merkle hash queries. -/
  mtActive : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → Prop
  /-- Merkle oracle input for verifier query `m : Fin q_V`. -/
  mtSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → ι_MT
  /-- Claimed Merkle digest for verifier query `m : Fin q_V`. -/
  mtVal : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → BitString σ
  /-- Verifier acceptance predicate computed purely from the readout register. -/
  accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop
  /-- Each Fiat–Shamir slot decodes to the transcript-chained BCS round-`j` query. -/
  hfs_decode : ∀ a (j : Fin r),
    fsDecode (fsSlot a j) =
      (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges (chals a) j))
  /-- When `accept a` holds, the compressed Merkle trace is collision-free, and every active
  verifier Merkle query is recorded in `D_MT`, the IOP verifier accepts `bcsExtractOracles`. -/
  haccept_iop : ∀ a (D_MT : OracleDB ι_MT (BitString σ)),
    accept a →
    TraceCollisionFree (dbToTrace toBits D_MT) →
    (∀ m : Fin q_V, mtActive a m → D_MT (mtSlot a m) = some (mtVal a m)) →
    iopVerify iop (stmt a) (chals a)
      (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) = true

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [DecidableEq Chal]
  [AddCommGroup Chal] [Fintype W] in
private theorem bcs_goodStep_at_of_doomed
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W}
    {D_MT : OracleDB ι_MT (BitString σ)} {D_FS : OracleDB ι_FS Chal}
    (hnoBad : ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS))
    (hfs : ∀ j : Fin r, D_FS (R.fsSlot a j) = some (R.chals a j))
    (j : Fin r)
    (hdom : doomed (R.stmt a)
      ((List.ofFn fun i : Fin r =>
        (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots i,
          R.chals a i)).take j.val)) :
    let oracles := bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots
    goodStep (R.stmt a)
      ((List.ofFn fun i : Fin r => (oracles i, R.chals a i)).take j.val)
      (oracles j) (R.chals a j) := by
  by_contra hng
  refine hnoBad (Or.inr ⟨R.fsSlot a j, R.chals a j, hfs j, ?_⟩)
  unfold bcsBadFSAt
  rw [R.hfs_decode a j]
  dsimp only
  have hrt_eq : rootPrefix (R.prf a).roots j =
      (List.ofFn (R.prf a).roots).take j.val ++ [(R.prf a).roots j] := by
    rw [rootPrefix_eq_take_ofFn]
    have hlt : j.val < (List.ofFn (R.prf a).roots).length := by
      simpa only [List.length_ofFn] using j.isLt
    simpa only [List.getElem_ofFn] using List.take_succ_eq_append_getElem hlt
  have hprev_eq : List.ofFn (prefixChallenges (R.chals a) j) =
      (List.ofFn (R.chals a)).take j.val := by
    refine List.ext_getElem ?_ fun k hk₁ hk₂ => ?_
    · simp only [List.length_ofFn, List.length_take, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
    · simp only [List.getElem_ofFn, List.getElem_take, prefixChallenges]
  have hdrop : (rootPrefix (R.prf a).roots j).dropLast =
      (List.ofFn (R.prf a).roots).take j.val := by
    rw [hrt_eq, List.dropLast_concat]
  have hlast : (rootPrefix (R.prf a).roots j).getLastD [] = (R.prf a).roots j := by
    rw [hrt_eq, List.getLastD_concat]
  refine ⟨by rw [length_rootPrefix]; omega, by rw [length_rootPrefix]; exact j.isLt,
    by rw [List.length_ofFn, length_rootPrefix], ?_, ?_⟩
  · rw [hdrop, hprev_eq, bcsExtractTranscript_take_ofFn]
    exact hdom
  · rw [hdrop, hprev_eq, hlast, bcsExtractTranscript_take_ofFn]
    exact hng

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [DecidableEq Chal]
  [AddCommGroup Chal] [Fintype W] in
/-- If `¬ bcsBadDB` holds and all `r` round Fiat–Shamir queries are recorded in `D_FS`, then
`doomed` persists through all `r` rounds and every round satisfies `goodStep`. -/
theorem bcs_goodSteps_of_not_bcsBadDB
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W}
    (hinit_d : doomed (R.stmt a) [])
    (hstep_d : ∀ pref π c, doomed (R.stmt a) pref → goodStep (R.stmt a) pref π c →
      doomed (R.stmt a) (pref ++ [(π, c)]))
    {D_MT : OracleDB ι_MT (BitString σ)} {D_FS : OracleDB ι_FS Chal}
    (hnoBad : ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS))
    (hfs : ∀ j : Fin r, D_FS (R.fsSlot a j) = some (R.chals a j)) :
    ∀ j : Fin r,
      let oracles := bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots
      goodStep (R.stmt a)
        ((List.ofFn fun i : Fin r => (oracles i, R.chals a i)).take j.val)
        (oracles j) (R.chals a j) := by
  let oracles := bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots
  let fullTr := List.ofFn fun i : Fin r => (oracles i, R.chals a i)
  have hprefix_good : ∀ m ≤ r, doomed (R.stmt a) (fullTr.take m) := by
    intro m hm
    induction m with
    | zero => simpa only [List.take_zero] using hinit_d
    | succ m ih =>
      have hmr : m < r := hm
      let j : Fin r := ⟨m, hmr⟩
      have hdom_m : doomed (R.stmt a) (fullTr.take m) := ih (Nat.le_of_lt hmr)
      have hgood_j := bcs_goodStep_at_of_doomed R hnoBad hfs j hdom_m
      have hmlen : m < fullTr.length := by simpa only [fullTr, List.length_ofFn] using hmr
      rw [List.take_succ_eq_append_getElem hmlen]
      have hget : fullTr[m]'hmlen = (oracles j, R.chals a j) := by
        simp only [fullTr, List.getElem_ofFn, j]
      rw [hget]
      exact hstep_d (fullTr.take m) (oracles j) (R.chals a j) hdom_m hgood_j
  exact fun j => bcs_goodStep_at_of_doomed R hnoBad hfs j (hprefix_good j.val (Nat.le_of_lt j.isLt))

/-- Pointwise sum-of-squares covering bound on `TwoJointState`: if every basis state in the support
of `v` triggers `Bad`, some `E_fs j`, or some `E_mt m`, then `‖v‖²` is bounded by the sum of the
corresponding projected squared norms. -/
private theorem norm_sq_le_sum_cover {κ : Type*} [Fintype κ]
    (v : EuclideanSpace ℂ κ)
    (P0 : κ → Prop) [DecidablePred P0]
    (P1 : Fin r → κ → Prop) [∀ j, DecidablePred (P1 j)]
    (P2 : Fin q_V → κ → Prop) [∀ m, DecidablePred (P2 m)]
    (hcover : ∀ p : κ, v.ofLp p ≠ 0 → P0 p ∨ (∃ j, P1 j p) ∨ (∃ m, P2 m p)) :
    ‖v‖ ^ 2 ≤
      ‖projOutcomes P0 v‖ ^ 2 +
        ∑ j : Fin r, ‖projOutcomes (P1 j) v‖ ^ 2 +
        ∑ m : Fin q_V, ‖projOutcomes (P2 m) v‖ ^ 2 := by
  simp_rw [norm_projOutcomes_sq, EuclideanSpace.norm_sq_eq, measureProb, sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin r))), sum_comm (s := (univ : Finset (Fin q_V))),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have hnn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then ‖v.ofLp p‖ ^ 2 else 0 := fun _ _ => by
    split_ifs <;> positivity
  have h0' := hnn (P0 p)
  have h1 : (0 : ℝ) ≤ ∑ j : Fin r, if P1 j p then ‖v.ofLp p‖ ^ 2 else 0 :=
    sum_nonneg fun j _ => hnn _
  have h2 : (0 : ℝ) ≤ ∑ m : Fin q_V, if P2 m p then ‖v.ofLp p‖ ^ 2 else 0 :=
    sum_nonneg fun m _ => hnn _
  by_cases h0 : v.ofLp p = 0
  · simp [h0]
  · rcases hcover p h0 with hp | ⟨j, hp⟩ | ⟨m, hp⟩
    · simp only [hp, ↓reduceIte]; linarith
    · have hj := single_le_sum (fun j' _ => hnn (P1 j' p)) (mem_univ j)
      simp only [hp, ↓reduceIte] at hj; linarith
    · have hm := single_le_sum (fun m' _ => hnn (P2 m' p)) (mem_univ m)
      simp only [hp, ↓reduceIte] at hm; linarith

private theorem projOutcomes_norm_sq_mono_vec {κ : Type*} [Fintype κ]
    (P : κ → Prop) [DecidablePred P] (v w : EuclideanSpace ℂ κ)
    (hle : ∀ p : κ, ‖v.ofLp p‖ ≤ ‖w.ofLp p‖) :
    ‖projOutcomes P v‖ ^ 2 ≤ ‖projOutcomes P w‖ ^ 2 := by
  rw [norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb]
  refine sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hle p) 2

private theorem sum_projOutcomes_norm_sq_le {κ : Type*} [Fintype κ] {n : ℕ}
    (v w : EuclideanSpace ℂ κ) (hv_le : ∀ p, ‖v.ofLp p‖ ≤ ‖w.ofLp p‖)
    (P : Fin n → κ → Prop) [∀ i, DecidablePred (P i)] {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ i : Fin n, ‖projOutcomes (P i) w‖ ≤ Real.sqrt c) :
    ∑ i : Fin n, ‖projOutcomes (P i) v‖ ^ 2 ≤ (n : ℝ) * c := by
  calc ∑ i : Fin n, ‖projOutcomes (P i) v‖ ^ 2
      ≤ ∑ _i : Fin n, c := sum_le_sum fun i _ =>
        (projOutcomes_norm_sq_mono_vec (P i) v w hv_le).trans
          ((pow_le_pow_left₀ (norm_nonneg _) (hstep i) 2).trans_eq (Real.sq_sqrt hc))
    _ = (n : ℝ) * c := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq Chal] in
private theorem stdTwoRun_support_of_runAt_support
    (accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop)
    (fsSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → ι_FS)
    (chals : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → Chal)
    (mtActive : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → Prop)
    (mtSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → ι_MT)
    (mtVal : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → BitString σ)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → accept a →
      (∀ j : Fin r, H₂ (fsSlot a j) = chals a j) ∧
      (∀ m : Fin q_V, mtActive a m → H₁ (mtSlot a m) = mtVal a m)) :
    ∀ a D_MT D_FS, (stdTwoRun A k).ofLp (a, (D_MT, D_FS)) ≠ 0 → accept a →
      (∀ j : Fin r, D_FS (fsSlot a j) = some (chals a j)) ∧
      (∀ m : Fin q_V, mtActive a m → D_MT (mtSlot a m) = some (mtVal a m)) := by
  intro a D_MT D_FS hnz hacc
  rw [stdTwoRun_ofLp_eq] at hnz
  split_ifs at hnz with hfull
  · have hrun : (A.runAt (fun x => (D_MT x).get (hfull.1 x))
        (fun z => (D_FS z).get (hfull.2 z)) k).ofLp a ≠ 0 :=
      fun h0 => hnz (by rw [h0, mul_zero])
    obtain ⟨hfs, hmt⟩ := hsupp _ _ a hrun hacc
    exact ⟨fun j => by rw [← hfs j, Option.some_get],
      fun m hm => by rw [← hmt m hm, Option.some_get]⟩
  · exact absurd rfl hnz

omit [DecidableEq Chal] in
private theorem bcs_readout_norm_phi_le
    (accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred accept]
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ) :
    ‖projOutcomes (fun p : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × _ => accept p.1)
      (stdTwoRun A k)‖ ≤ 1 := by
  classical
  calc ‖projOutcomes (fun p : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × _ => accept p.1)
        (stdTwoRun A k)‖
      ≤ ‖stdTwoRun A k‖ := norm_projOutcomes_le _ _
    _ = ‖A.init‖ := by
        rw [stdTwoRun_eq_decompBoth_compTwoRun, LinearIsometryEquiv.norm_map, norm_compTwoRun]
    _ ≤ 1 := hinit

private theorem bcs_readout_target_le_decomp_acc
    (accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred accept]
    (Target : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) → Prop) [DecidablePred Target]
    (htarget_acc : ∀ a Ds, Target (a, Ds) → accept a)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ)
    (p : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal)) :
    ‖(projOutcomes Target (compTwoRun A k)).ofLp p‖ ≤
      ‖(decompBoth (projOutcomes (fun q : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × _ =>
        accept q.1) (stdTwoRun A k))).ofLp p‖ := by
  rcases p with ⟨a, Ds⟩
  have hdecomp_acc :
      decompBoth (projOutcomes (fun q : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × _ =>
        accept q.1) (stdTwoRun A k)) =
      projOutcomes (fun q : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × _ => accept q.1)
        (compTwoRun A k) := by
    rw [stdTwoRun_eq_decompBoth_compTwoRun, decompBoth_comm_projAdv accept (compTwoRun A k),
      decompBoth_involutive]
  rw [hdecomp_acc]; simp only [projOutcomes_apply]
  by_cases hT : Target (a, Ds)
  · simp only [hT, htarget_acc a Ds hT, ↓reduceIte, le_rfl]
  · simp only [hT, ↓reduceIte, norm_zero, norm_nonneg]

/-- Generic two-channel compressed-oracle readout covering bound: if every `Target` outcome implies
`accept`, and no `Target` outcome can simultaneously avoid `Bad` and match all `r` Fiat–Shamir
readout slots and all active `q_V` Merkle readout slots, then `measureProb (compTwoRun A k)` on
`Target` is at most `B ^ 2 + 2 * r / |Chal| + 2 * q_V / 2 ^ σ` whenever
`‖projTwoDB Bad (compTwoRun A k)‖ ≤ B` and `A` records the readout slots on `accept`. -/
theorem twoChannel_readout_measureProb_le
    (Bad : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal → Prop) [DecidablePred Bad] {B : ℝ}
    (accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop)
    (fsSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → ι_FS)
    (chals : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → Chal)
    (mtActive : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → Prop)
    (mtSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → ι_MT)
    (mtVal : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → BitString σ)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hbad : ‖projTwoDB Bad (compTwoRun A k)‖ ≤ B)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → accept a →
      (∀ j : Fin r, H₂ (fsSlot a j) = chals a j) ∧
      (∀ m : Fin q_V, mtActive a m → H₁ (mtSlot a m) = mtVal a m))
    (Target : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) → Prop) [DecidablePred Target]
    (htarget_acc : ∀ a Ds, Target (a, Ds) → accept a)
    (htarget_bad : ∀ a D_MT D_FS, Target (a, (D_MT, D_FS)) →
      ¬ Bad (D_MT, D_FS) →
      (∀ j : Fin r, D_FS (fsSlot a j) = some (chals a j)) →
      (∀ m : Fin q_V, mtActive a m → D_MT (mtSlot a m) = some (mtVal a m)) → False) :
    measureProb (compTwoRun A k) (univ.filter Target) ≤
      B ^ 2 + 2 * (r : ℝ) / (Fintype.card Chal : ℝ) + 2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
  classical
  let E_fs (j : Fin r) (p : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal)) : Prop :=
    True ∧ p.snd.snd (fsSlot p.1 j) ≠ some (chals p.1 j)
  let E_mt (m : Fin q_V) (p : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal)) : Prop :=
    mtActive p.1 m ∧ p.snd.fst (mtSlot p.1 m) ≠ some (mtVal p.1 m)
  let v := projOutcomes Target (compTwoRun A k)
  let φ_acc := projOutcomes (fun p : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × _ =>
    accept p.1) (stdTwoRun A k)
  have hnorm_φ := bcs_readout_norm_phi_le accept A hinit k
  have hv_le_acc := bcs_readout_target_le_decomp_acc accept Target htarget_acc A k
  have hsupp_std := stdTwoRun_support_of_runAt_support accept fsSlot chals mtActive mtSlot mtVal
    A k hsupp
  have hcover : ∀ p, v.ofLp p ≠ 0 → Bad p.2 ∨ (∃ j, E_fs j p) ∨ (∃ m, E_mt m p) := by
    rintro ⟨a, ⟨D_MT, D_FS⟩⟩ hv0
    have hT : Target (a, (D_MT, D_FS)) :=
      Classical.byContradiction fun hn => hv0 (by simp only [v, projOutcomes_apply, hn, ↓reduceIte])
    by_contra hnone
    push Not at hnone
    obtain ⟨hnoBad, hfs, hmt⟩ := hnone
    exact htarget_bad a D_MT D_FS hT hnoBad
      (fun j => by simpa only [E_fs, true_and, not_not] using hfs j)
      (fun m hm => by simpa only [E_mt, hm, true_and, not_not] using hmt m)
  have hv_le_comp : ∀ p, ‖v.ofLp p‖ ≤ ‖(compTwoRun A k).ofLp p‖ := fun p => by
    rw [projOutcomes_apply]
    split_ifs <;> simp
  have hφ_zero : ∀ {a D₁ D₂} {P : Prop},
      ((stdTwoRun A k).ofLp (a, (D₁, D₂)) ≠ 0 → accept a → P) → ¬ P →
      φ_acc.ofLp (a, (D₁, D₂)) = 0 := fun h hnp => by
    simp only [φ_acc, projOutcomes_apply]
    split_ifs with ha
    · exact Classical.byContradiction fun hnz => hnp (h hnz ha)
    · rfl
  have hbad_sq : ‖projOutcomes (fun p => Bad p.2) v‖ ^ 2 ≤ B ^ 2 :=
    (projOutcomes_norm_sq_mono_vec _ v (compTwoRun A k) hv_le_comp).trans
      (pow_le_pow_left₀ (norm_nonneg _) hbad 2)
  have hfs_sq : ∑ j : Fin r, ‖projOutcomes (E_fs j) v‖ ^ 2 ≤
      2 * (r : ℝ) / (Fintype.card Chal : ℝ) :=
    (sum_projOutcomes_norm_sq_le v (decompBoth φ_acc) hv_le_acc E_fs (by positivity) fun j =>
      (norm_mismatch_chan2_decompBoth_le (fun _ => True) (fun a => fsSlot a j)
        (fun a => chals a j) φ_acc fun a D₁ D₂ _ =>
          hφ_zero fun hnz ha => (hsupp_std a D₁ D₂ hnz ha).1 j).trans
        (mul_le_of_le_one_right (Real.sqrt_nonneg _) hnorm_φ)).trans_eq (by ring)
  have hmt_sq : ∑ m : Fin q_V, ‖projOutcomes (E_mt m) v‖ ^ 2 ≤ 2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
    have hcard1 : (Fintype.card (BitString σ) : ℝ) = (2 : ℝ) ^ σ := by
      rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    exact (sum_projOutcomes_norm_sq_le v (decompBoth φ_acc) hv_le_acc E_mt (by positivity) fun m =>
      ((hcard1 ▸ norm_mismatch_chan1_decompBoth_le (fun a => mtActive a m)
        (fun a => mtSlot a m) (fun a => mtVal a m) φ_acc fun a D₁ D₂ hm =>
          hφ_zero fun hnz ha => (hsupp_std a D₁ D₂ hnz ha).2 m hm).trans
        (mul_le_of_le_one_right (Real.sqrt_nonneg _) hnorm_φ))).trans_eq (by ring)
  rw [← norm_projOutcomes_sq]
  linarith [norm_sq_le_sum_cover v (fun p => Bad p.2) E_fs E_mt hcover]

open Classical in
/-- Core compressed-oracle readout bounding lemma shared by adaptive QROM soundness and
straight-line online QROM knowledge soundness. -/
private theorem bcs_readout_measureProb_le
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → R.accept a →
      (∀ j : Fin r, H₂ (R.fsSlot a j) = R.chals a j) ∧
      (∀ m : Fin q_V, R.mtActive a m → H₁ (R.mtSlot a m) = R.mtVal a m))
    (Target : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) → Prop)
    (htarget_acc : ∀ a Ds, Target (a, Ds) → R.accept a)
    (htarget_bad : ∀ a D_MT D_FS, Target (a, (D_MT, D_FS)) →
      ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS) →
      (∀ j : Fin r, D_FS (R.fsSlot a j) = some (R.chals a j)) →
      (∀ m : Fin q_V, R.mtActive a m → D_MT (R.mtSlot a m) = some (R.mtVal a m)) → False) :
    measureProb (compTwoRun A k) (univ.filter Target) ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * (q_V : ℝ) / (2 : ℝ) ^ σ :=
  twoChannel_readout_measureProb_le _ R.accept R.fsSlot R.chals R.mtActive R.mtSlot R.mtVal
    A hinit k
    ((norm_projTwoDB_bcsBadDB_le (r := r) R_FS decSym defaultSym toBits fsDecode doomed
      goodStep hε0 hε A k).trans (mul_le_of_le_one_right (by positivity) hinit))
    hsupp Target htarget_acc htarget_bad

omit [DecidableEq Chal] in
open Classical in
/-- Intermediate readout-level adaptive QROM soundness step toward [CMS2019] (abstracting over
`BcsVerifierReadout` and `hsupp`; end-to-end `bcsVerify` QROM soundness tracked under `#4987` and
`#643`): for any two-channel quantum algorithm `A` (`Q_MT = schedCountChan1`,
`Q_FS = schedCountChan2`), any `IOPRoundByRoundSoundness` with per-round escape probability `≤ ε`
on false statements `x ∉ lang`, and any `BcsVerifierReadout R` whose readout registers match the
oracles on accepting branches (`hsupp`), the expected probability that `A` outputs an accepted
proof for `R.stmt a ∉ lang` is bounded by
`(Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε))² + 2 * r / |Chal| + 2 * q_V / 2^σ`.
-/
theorem bcs_readout_qrom_soundness
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∉ lang, ∀ (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → R.accept a →
      (∀ j : Fin r, H₂ (R.fsSlot a j) = R.chals a j) ∧
      (∀ m : Fin q_V, R.mtActive a m → H₁ (R.mtSlot a m) = R.mtVal a m)) :
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
      measureProb (A.runAt H.1 H.2 k)
        (univ.filter fun a => R.stmt a ∉ lang ∧ R.accept a)) ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
  have hmarg := measureProb_compTwoRun_adv_eq_expect A k (fun a => R.stmt a ∉ lang ∧ R.accept a)
  have hbound := bcs_readout_measureProb_le R_FS
    (doomed := fun x pref => x ∉ lang ∧ doomed x pref) (goodStep := goodStep)
    hε0 (fun x pref π h => hε x h.1 pref π h.2) R A hinit k hsupp
    (fun p => R.stmt p.1 ∉ lang ∧ R.accept p.1) (fun _ _ h => h.2) ?_
  · calc (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
            measureProb (A.runAt H.1 H.2 k)
              (univ.filter fun a => R.stmt a ∉ lang ∧ R.accept a))
        = measureProb (compTwoRun A k)
            (univ.filter fun p => R.stmt p.1 ∉ lang ∧ R.accept p.1) := by
          convert hmarg.symm using 2
      _ ≤ _ := by
          convert hbound using 2; ext; simp only [mem_filter]
  intro a D_MT D_FS ⟨hnotlang, hacc⟩ hnoBad hfs hmt
  have hfree := traceCollisionFree_dbToTrace_of_not_bcsBadColl toBits (fun hc => hnoBad (Or.inl hc))
  have hiop_t := R.haccept_iop a D_MT hacc hfree hmt
  have hsteps := bcs_goodSteps_of_not_bcsBadDB R
    (doomed := fun x pref => x ∉ lang ∧ doomed x pref)
    ⟨hnotlang, hrbr.init_doomed (R.stmt a) hnotlang⟩
    (fun pref π c hd hg => ⟨hd.1, hrbr.step_doomed (R.stmt a) pref π c hd.2 hg⟩) hnoBad hfs
  have hiop_f := hrbr.iopVerify_eq_false hnotlang _ (R.chals a) hsteps
  rw [hiop_f] at hiop_t
  cases hiop_t

open Classical in
/-- Intermediate readout-level adaptive straight-line online QROM knowledge-soundness step toward
[CMS2019] (abstracting over `BcsVerifierReadout` and `hsupp`; end-to-end `bcsVerify` QROM
knowledge soundness tracked under `#4987` and `#643`). Assumes the deterministic-extraction
round-by-round predicate `IOPDeterministicRoundByRoundKnowledgeSoundness` (a strictly stronger
special case than general probabilistic / state-restoration knowledge soundness, which remains open
in `#6042` and `#5293`; compare `CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`):
running `compTwoRun A k` (zero rewinding) preserves the exact marginal distribution of the
adversary's output register `a` and satisfies
`Pr[accept ∧ ¬ rel (stmt a) (iopExtract (stmt a) (bcsExtractOracles ... D_MT))] ≤
  (Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε))² + 2 * r / |Chal| + 2 * q_V / 2^σ`.
-/
theorem bcs_readout_qrom_knowledge_soundness
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → R.accept a →
      (∀ j : Fin r, H₂ (R.fsSlot a j) = R.chals a j) ∧
      (∀ m : Fin q_V, R.mtActive a m → H₁ (R.mtSlot a m) = R.mtVal a m)) :
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P],
      measureProb (compTwoRun A k) (univ.filter fun p => P p.1) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
          measureProb (A.runAt H.1 H.2 k) (univ.filter P)) ∧
    measureProb (compTwoRun A k)
      (univ.filter fun ⟨a, D_MT, _⟩ =>
        R.accept a ∧
          ¬ rel (R.stmt a)
            (iopExtract (R.stmt a)
              (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d
                (R.prf a).roots))) ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
  refine ⟨fun P _ => measureProb_compTwoRun_adv_eq_expect A k P, ?_⟩
  have hbound := bcs_readout_measureProb_le R_FS hε0 hε R A hinit k hsupp
    (fun p => R.accept p.1 ∧
      ¬ rel (R.stmt p.1)
        (iopExtract (R.stmt p.1)
          (bcsExtractOracles decSym defaultSym (dbToTrace toBits p.snd.fst) d
            (R.prf p.1).roots)))
    (fun _ _ h => h.1) ?_
  · convert hbound using 2
    ext ⟨a, D_MT, D_FS⟩
    simp only [mem_filter]
  intro a D_MT D_FS ⟨hacc, hnotrel⟩ hnoBad hfs hmt
  have hfree := traceCollisionFree_dbToTrace_of_not_bcsBadColl toBits (fun hc => hnoBad (Or.inl hc))
  have hiop_t := R.haccept_iop a D_MT hacc hfree hmt
  have hsteps := bcs_goodSteps_of_not_bcsBadDB R (hks.init_doomed (R.stmt a))
    (hks.step_doomed (R.stmt a)) hnoBad hfs
  exact hnotrel (hks.rel_iopExtract_of_goodSteps (R.stmt a) _ (R.chals a) hsteps hiop_t)

end BcsReadout

open Classical in
-- Concrete non-vacuous 1-round witness for `bcs_readout_qrom_soundness` (`r = 1`, `d = 0`,
-- `σ = 4`, `q_V = 0`, `Chal = ZMod 16`, `Q_MT = 0`, `Q_FS = 1`): exact acceptance probability on
-- false statement `() ∉ ∅` is `1 / 16 > 0`, bounded strictly below `1` by
-- `(1 * √(6 * (1 / 16)))² + 2 / 16 = 1 / 2 < 1`.
private example :
    let A : TwoChannelQromAlg Unit (BitString 4) Unit (ZMod 16) Unit :=
      { sched := [true], init := ket (((), 0), ((), 0), ()), unitary := fun _ => LinearIsometry.id }
    let rhs := ((0 : ℝ) * Real.sqrt (6 * (3 * 0 + 1 * 1) / (2 : ℝ) ^ 4) +
      1 * Real.sqrt (6 * (1 / 16 : ℝ))) ^ 2 + 2 * 1 / 16 + 2 * 0 / (2 : ℝ) ^ 4
    (𝔼 H : (Unit → BitString 4) × (Unit → ZMod 16),
      measureProb (A.runAt H.1 H.2 1) (univ.filter fun a => a.2.1.2 = 0)) = 1 / 16 ∧
      (1 / 16 : ℝ) ≤ rhs ∧ rhs < 1 := by
  intro A rhs
  let iop : PublicCoinIOP 1 0 Unit Unit Bool (ZMod 16) :=
    { proveRound := fun _ _ _ _ _ => false, queries := fun _ _ => []
      decide := fun _ chals _ => decide (chals 0 = 0) }
  let doomed : Unit → List (OracleTable 0 Bool × ZMod 16) → Prop := fun _ tr => ∀ p ∈ tr, p.2 ≠ 0
  have hrbr : IOPRoundByRoundSoundness iop ∅ doomed (fun _ _ _ c => c ≠ 0) :=
    { init_doomed := fun _ _ _ hp => absurd hp List.not_mem_nil
      step_doomed := fun _ _ _ _ hd hg p hp =>
        (List.mem_append.mp hp).elim (hd p) fun h => (List.mem_singleton.mp h) ▸ hg
      reject_of_doomed := fun _ oracles chals hd => by
        simp [iopVerify, iop, hd (oracles 0, chals 0) (by simp)] }
  let R : BcsVerifierReadout 1 0 4 0 Unit Unit Bool (ZMod 16) Unit Unit Unit iop
      (fun _ => false) false (fun _ => []) (fun _ => ((), [[]], [])) :=
    { stmt := fun _ => (), prf := fun _ => { roots := fun _ => [], openings := [] }
      chals := fun a _ => a.2.1.2, fsSlot := fun _ _ => (), mtActive := fun _ m => m.elim0
      mtSlot := fun _ m => m.elim0, mtVal := fun _ m => m.elim0, accept := fun a => a.2.1.2 = 0
      hfs_decode := fun _ j => by cases Subsingleton.elim j 0; rfl
      haccept_iop := fun a _ hacc _ _ => by simp [iopVerify, iop, hacc] }
  have hrun (H₁ : Unit → BitString 4) (H₂ : Unit → ZMod 16) :
      A.runAt H₁ H₂ 1 = ket (((), 0), ((), H₂ ()), ()) := by
    ext ⟨⟨⟨⟩, y₁⟩, ⟨⟨⟩, y₂⟩, ⟨⟩⟩
    change (advOracleChan2 H₂ (ket (((), 0), ((), 0), ()))).ofLp (((), y₁), ((), y₂), ()) = _
    simp only [advOracleChan2_apply, ket_apply, Prod.mk.injEq, true_and, and_true, sub_eq_zero]
  have hcardY : (Fintype.card (ZMod 16) : ℝ) = 16 := by simp [ZMod.card]
  have hlhs : (𝔼 H : (Unit → BitString 4) × (Unit → ZMod 16),
      measureProb (A.runAt H.1 H.2 1) (univ.filter fun a => a.2.1.2 = 0)) = 1 / 16 := by
    simp_rw [hrun, measureProb_ket, mem_filter, mem_univ, true_and]
    rw [Fintype.expect_comp_snd (f := fun b : Unit → ZMod 16 => if b () = 0 then (1 : ℝ) else 0),
      Fintype.expect_eq_sum_div_card]
    rw [sum_eq_single (fun _ => (0 : ZMod 16))
      (fun f _ hne => ite_eq_right fun h0 => absurd (funext fun () => h0) hne)
      (fun h => absurd (mem_univ _) h)]
    simp [ZMod.card]
  have hbound := bcs_readout_qrom_soundness (zModQromRange 16) hrbr (ε := 1 / 16) (by norm_num)
    (fun _ _ _ _ _ => calc
      _ ≤ (1 : ℝ) := by
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb => by
          simp only [mem_filter, not_not] at ha hb; exact ha.2.trans hb.2.symm
      _ ≤ (1 / 16 : ℝ) * (Fintype.card (ZMod 16) : ℝ) := by rw [hcardY]; norm_num)
    R A (norm_ket _).le 1 (fun H₁ H₂ a hnz _ => by
      rw [hrun, ket_apply] at hnz
      have ha : a = (((), 0), ((), H₂ ()), ()) := by by_contra hne; simp [hne] at hnz
      exact ⟨fun _ => by rw [ha], fun m => m.elim0⟩)
  simp only [R, Set.mem_empty_iff_false, not_false_eq_true, true_and, hlhs, hcardY,
    show schedCountChan1 A.sched 1 = 0 from rfl, show schedCountChan2 A.sched 1 = 1 from rfl,
    Nat.cast_zero, Nat.cast_one] at hbound
  exact ⟨hlhs, hbound, by
    simp only [rhs, zero_mul, zero_add, one_mul]; rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

end Cslib.Crypto.QROM
