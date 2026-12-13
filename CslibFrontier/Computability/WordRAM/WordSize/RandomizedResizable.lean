/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized -- shake: keep
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable.FlatLift
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable.MultiSim
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Flat-program and adaptive-adversary resizable randomized word-size lifting

This original module builds on `CslibFrontier.Computability.WordRAM.WordSize.Randomized` to export
flat-program expected-time lifting for fixed-memory `Code` (supporting full `ExecCodeDistBounded`,
including `Code.loopUntil` and unbounded `loop_geometric` retry loops) and the bidirectional
randomized compiler `Cslib.WordRAM.WordSize.compileRCodeRand`
for resizable `RCode` programs against adaptive adversaries.

* **Flat fixed-memory lifting (`compileCodeRand_program`):** extracts fault-freedom, almost-sure
  halting, constant packed frontier `base + packedWords S w₁ w₂`, width-uniform expected running
  time `T_tgt`, `expectedRandCalls ≤ T_tgt` (via `expectedRandCalls_le_expectedTime`), and exact
  zero-bias halting probabilities on each decoded `bidirHaltedFiber`, valid for every `a : ℕ`.
* **Resizable lifting (`compileRCodeRand_program`):** lifts full `ExecRCodeDist` derivations
  (including `of_demonicExec` with `.grow` and `.shrink`, `.rand`, `.loopUntil`, and unbounded
  `.loop_geometric`) on flat `(compileRCodeRand isExact C a c).program out` against every adaptive
  adversary for every `a : ℕ`, matching the exact peak frontier `base + packedWords S_peak w₁ w₂`,
  exact live frontier `base + packedWords y.frontier w₁ w₂`, preserved prefix memory `< base`,
  width-uniform expected demonic step dilation, and exact limiting halting probability `μ y` on
  each decoded `rBidirHaltedFiber`. (On the growing path `w₁ ≤ w₂`, each source `RCode.rand` is
  forwarded to a single native `RCode.rand` inside this expected-time lift; no separate worst-case
  or `rand`-call bound is stated for `compileRCodeRand`. Raw target `ExecRCodeDist` cannot hold
  when `.grow` runs because dead scratch registers retain adversary-dependent residue from newly
  grown words.)

## Main definitions

* `Cslib.WordRAM.WordSize.rRandBidirRegs`: physical register count of `compileRCodeRand`.
* `Cslib.WordRAM.WordSize.rBidirHaltedFiber`: disjoint halted resizable target fibers decoding to a
  given logical `RData r`.
* `Cslib.WordRAM.WordSize.compileRCodeRand`: parameterized bidirectional randomized compiler for
  `RCode`.
* `Cslib.WordRAM.WordSize.compileRCodeRandExpected`: transparent `abbrev` front door fixing `a = 1`
  on opaque `compileRCodeRand`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_program`: flat-program expected-time, `expectedRandCalls`,
  packed-frontier safety, almost-sure halting, and halting-fiber theorem for full `Code`.
* `Cslib.WordRAM.WordSize.compileRCodeRand_program`: adaptive-adversary resizable lifting
  preserving exact live and peak packed frontiers.

## References

* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF p. 16 / printed p. 15: memory accesses restricted to the active word prefix).
* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Sections 2.1,
  2.3, and 2.4 (discrete expectation and geometric waiting times).
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Resizable
open scoped ENNReal


/-- Physical register count of `compileRCodeRand isExact C a`. -/
abbrev rRandBidirRegs (r C a : ℕ) : ℕ := rBidirRegs r (oversampleCap C a)

/-- Disjoint set of halted resizable target configurations decoding to logical state `y` under
`RMultiRel` (hence with live frontier `base + packedWords y.frontier w₁ w₂`) and preserving
`tgtMem` strictly below `base`. -/
@[expose] def rBidirHaltedFiber (r C a base w₁ w₂ : ℕ) (tgtMem : ℕ → ℕ) (y : RData r) :
    Set (RCfg (rRandBidirRegs r C a)) :=
  {cfg | ∃ v d, cfg = .halted v d ∧
    RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
      (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
    ∀ addr < base, d.mem addr = tgtMem addr}

private def rSingleRandCode (r : ℕ) (d s : Fin r) : RCode .exact (rSingleRegs r) :=
  .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s))

/-- Runtime-dispatched bidirectional randomized compiler for resizable structured programs
`RCode (wordBasis isExact) r` with width ratio bound `C` and oversampling exponent `a`. -/
def compileRCodeRand (isExact : Bool) (C a : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C a) :=
  compileRCodeWithRand isExact (oversampleCap C a) (rSingleRandCode r)
    (fun d s => (RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)) c

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `RCode` (`a = 1`). -/
abbrev compileRCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C 1) :=
  compileRCodeRand isExact C 1 c

/-! ## Flat-program lifting for fixed-memory `Code` -/

private theorem rMultiRel_unique {r d base w₁ w₂ : ℕ} {y₁ y₂ : RData r}
    {t : RData (rMultiRegs r d)}
    (h₁ : RMultiRel r d base w₁ w₂ y₁ t) (h₂ : RMultiRel r d base w₁ w₂ y₂ t) : y₁ = y₂ := by
  have hfr : y₁.frontier = y₂.frontier := h₁.size_eq.symm.trans h₂.size_eq
  ext i
  · exact (h₁.data_rel.reg_eq i).symm.trans (h₂.data_rel.reg_eq i)
  · by_cases hi : i < y₁.frontier
    · exact (h₁.data_rel.packed.read_eq i hi).symm.trans (h₂.data_rel.packed.read_eq i (hfr ▸ hi))
    · exact (h₁.src_bounded.2.2 i (Nat.not_lt.mp hi)).trans
        (h₂.src_bounded.2.2 i (hfr ▸ Nat.not_lt.mp hi)).symm
  · exact hfr


private theorem rSingle_of_demonic {isExact : Bool} {r base L_pk S_out k w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (hf : f.Injective) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hSo : L_pk ≤ S_out) (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    {c₀ : RCode (wordBasis isExact) r} {x₀ y₀ : RData r}
    (hd : RDemonicExec w₁ L_pk c₀ x₀ k (· = y₀)) {x : RData n} (hxb : x.Bounded w₂)
    (hr : RSingleRel r base w₁ w₂ x₀ (x.comap f)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c₀).rename f) x (PMF.pure y₀)
      (rSingleStepFactor * (k : ℝ≥0∞)) := by
  have hSo' : base + packedWords L_pk w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hSo le_rfl) base
  have hex := compileRCodeSingleWithRand_exec (rSingleRandCode r) hw₂ hle (hfitO.of_le hSo') hr hd
  have hs : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c₀).rename f) x (PMF.pure y₀)
      ((rSingleStepFactor * k : ℕ) : ℝ≥0∞) :=
    rSim_of_demonic (((hex.mono_peak hSo').rename hf).mono le_rfl <| by
      rintro v ⟨u, ⟨_, rfl, hry, hmu⟩, hv⟩
      subst hv
      exact ⟨hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩)
  exact fun {p pc} hp => by simpa only [Nat.cast_mul] using hs hp

private theorem rSingle_loopIter {isExact : Bool} {r base S_out w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (isU : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {x₀ : RData r} {μ₁ : PMF (RData r)}
    {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hx₀ : x₀.frontier ≤ S_out) (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    {x : RData n} (hr : RSingleRel r base w₁ w₂ x₀ (x.comap f))
    (hb : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) body).rename f) x μ₁
      (rSingleStepFactor * T₁))
    (hl : ∀ y ∈ μ₁.support, ∀ u, u.Bounded w₂ → RSingleRel r base w₁ w₂ y (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
          (if isU then .loopUntil cond body else .loop cond body)).rename f) u (μ₂ y)
        (rSingleStepFactor * T₂ y)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
        (if isU then .loopUntil cond body else .loop cond body)).rename f) x (μ₁.bind μ₂)
      (rSingleStepFactor * (T₁ + 2 + ∑' y, μ₁ y * T₂ y)) := by
  have hent : ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
      (if isU then .loopUntil cond body else .loop cond body)).rename f).Enters x
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) body).rename f) := by
    cases isU with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, compileRCodeSingleWithRand_loop,
        RCode.rename] at hc ⊢
      exact .loop (((Cond.holds_rename _ _).trans (rSingleCond_holds hr cond)).mpr hc)
    | true =>
      simp only [↓reduceIte, compileRCodeSingleWithRand_loopUntil, RCode.rename] at hc ⊢
      exact .loopUntil (mt ((Cond.holds_rename _ _).trans (rSingleCond_holds hr cond)).mp hc)
  exact fun {p pc} hp => rSim_mono (rSim_loop_enter
    (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hent
    (fun y hy u ⟨_, hur, _⟩ =>
      hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base)
    hb fun y hy u ⟨hub, hur, hum⟩ =>
      rSim_mono (hl y hy u hub hur) le_rfl fun _ _ _ ⟨hvb, hvr, hvm⟩ =>
        ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
    (by
      rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
      exact add_le_add (add_le_add le_rfl (by norm_num [rSingleStepFactor]))
        (tsum_le_tsum fun _ => by rw [mul_left_comm]))
    (fun _ _ _ h => h) hp

private theorem rSingle_rSim {isExact : Bool} {r base S_peak w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (hf : f.Injective) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    ∀ x, x.Bounded w₂ → RSingleRel r base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename f)
        x μ (rSingleStepFactor * T) := by
  have hfr_of {S' : ℕ} {y : RData r} {u : RData n} (hy : y.frontier ≤ S')
      (hru : RSingleRel r base w₁ w₂ y (u.comap f)) : u.frontier ≤ base + packedWords S' w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  suffices hgen : ∀ (S_out : ℕ), S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      ∀ x, x.Bounded w₂ → RSingleRel r base w₁ w₂ src (x.comap f) →
        RSim w₂ (base + packedWords S_out w₁ w₂)
          (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
            ∀ j < base, v.mem j = x.mem j)
          ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename f) x μ
          (rSingleStepFactor * T) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    exact fun _ hSo hfitO _ hxb hr => rSingle_of_demonic hf hw₂ hle hSo hfitO hd hxb hr
  | @rand _ d s x₀ hL hfit =>
    intro S_out hSo _ x hxb hr
    rw [compileRCodeSingleWithRand_rand, rSingleRandCode, RCode.rename]
    have hreg : x.regs (f (Fin.castAdd 3 (singleReg r s))) = x₀.regs s := hr.data_rel.reg_eq s
    intro p pc hp
    refine rSim_rand_step (d := d) (s := s) (d' := f (Fin.castAdd 3 (singleReg r d)))
      (s' := f (Fin.castAdd 3 (singleReg r s))) (T := (rSingleStepFactor : ℝ≥0∞) * 1)
      (Rel := fun y v => v.Bounded w₂ ∧
        RSingleRel r base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (hfr_of (hL.trans hSo) hr) hreg (hreg ▸ hfit.mono hle)
      (by norm_num [rSingleStepFactor]) (fun k => ?_) hp
    refine ⟨hxb.set (by fits), ?_, fun _ _ => rfl⟩
    have hcm : (x.set (f (Fin.castAdd 3 (singleReg r d))) k.val).comap f =
        (x.comap f).set (Fin.castAdd 3 (singleReg r d)) k.val := by
      ext i
      · simp [RData.comap, RData.set, Function.update, hf.eq_iff]
      · rfl
      · rfl
    rw [hcm]
    exact rSingle_set_reg hle hr d (hfit.of_le (Nat.le_of_lt_succ k.isLt))
  | mono _ hT ih =>
    intro S_out hSo hfitO x hxb hr
    exact rSim_mono (ih S_out hSo hfitO x hxb hr) (mul_le_mul_right hT _) fun _ _ _ h => h
  | mono_peak hL _ ih =>
    intro S_out hSo hfitO
    exact ih S_out (hL.trans hSo) hfitO
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_seq, RCode.rename]
    refine rSim_mono (rSim_seq (ih₁ S_out hSo hfitO x hxb hr) fun y hy u ⟨hub, hur, hum⟩ =>
      rSim_mono (ih₂ y hy S_out hSo hfitO u hub hur) le_rfl
        fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
      (le_of_eq (by
        rw [mul_add, ← ENNReal.tsum_mul_left]
        exact congrArg _ (tsum_congr fun y => mul_left_comm _ _ _)))
      fun _ _ _ h => h
  | branch_pos hc hb ih =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_branch, RCode.rename]
    exact rSim_mono (rSim_branch_pos (hfr_of (hb.frontier_le.trans hSo) hr)
        (((Cond.holds_rename _ _).trans (rSingleCond_holds hr _)).mpr hc)
        (ih S_out hSo hfitO x hxb hr))
      (by
        rw [mul_add, mul_one]
        exact add_le_add le_rfl (by norm_num [rSingleStepFactor]))
      fun _ _ _ h => h
  | branch_neg hc hb ih =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_branch, RCode.rename]
    exact rSim_mono (rSim_branch_neg (hfr_of (hb.frontier_le.trans hSo) hr)
        (mt ((Cond.holds_rename _ _).trans (rSingleCond_holds hr _)).mp hc)
        (ih S_out hSo hfitO x hxb hr))
      (by
        rw [mul_add]
        exact add_le_add le_rfl (by norm_num [rSingleStepFactor]))
      fun _ _ _ h => h
  | @loop_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO x hxb hr => rSingle_loopIter false cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc hr
      (ihb S_out hSo hfitO x hxb hr) fun y hy => ihl y hy S_out hSo hfitO
  | @loopUntil_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO x hxb hr => rSingle_loopIter true cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc hr
      (ihb S_out hSo hfitO x hxb hr) fun y hy => ihl y hy S_out hSo hfitO
  | @loop_geometric L_pk cond body I Q μ_body T_body B_body p_exit x₁ hp_pos _ hb hB hinv
      hp_exit hfr hx ihb =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_loop, RCode.rename]
    refine rSim_mono (rSim_loop_geometric hp_pos
      (RelS := fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        (∀ j < base, v.mem j = x.mem j) ∧ y.frontier ≤ L_pk)
      (fun z u ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, hfr_of (h4.trans hSo) h2,
        (Cond.holds_rename _ _).trans (rSingleCond_holds h2 _)⟩)
      hinv hp_exit
      (fun z hi hc u ⟨hub, hur, hum, _⟩ => rSim_mono (ihb z hi hc S_out hSo hfitO u hub hur)
        (mul_le_mul_right (hB z hi hc) _) fun y hy v ⟨hvb, hvr, hvm⟩ =>
          ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj), (hb z hi hc).post_frontier_le y hy⟩)
      hx ⟨hxb, hr, fun _ _ => rfl, hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le)
        (fun ⟨hc, hq⟩ => hfr _ hc hq)⟩) ?_ fun _ _ _ h => h
    simp_rw [ENNReal.div_eq_inv_mul, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ac_rfl)) ?_) (by norm_num [rSingleStepFactor])
    rw [mul_left_comm]
    exact mul_le_mul_right (by norm_num [rSingleStepFactor]) _


private theorem compileRCodeRand_sim_grow {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {tgt t₁ : RData (rRandBidirRegs r C a)} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hfr0 : t₁.frontier ≤ base + packedWords S_peak w₁ w₂) (ht₁m : t₁.mem = tgt.mem)
    (ht₁b : t₁.Bounded w₂)
    (hrel₁ : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (t₁.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let D := 3 * cap
    RSim w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap (rBidirMultiMap r cap)) ∧
        ∀ addr < base, v.mem addr = tgt.mem addr)
      (((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
        (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
          (rBidirSingleMap r cap)).seq ((RCode.ofCode (packAllRegsCode r D)).rename
            (Fin.castAdd 3))))
      t₁ μ (rSingleStepFactor * T + (r * (13 * D + 25) : ℕ)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  obtain ⟨u, hrup, hub, hupm, hsu⟩ := rBidir_unpackAllRegs_exec hw₂ hle ht₁b hfr0 hrel₁
  let RelOut (y : RData r) (w : RData (rBidirRegs r cap)) : Prop :=
    w.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (w.comap (rBidirMultiMap r cap)) ∧
      ∀ addr < base, w.mem addr = tgt.mem addr
  have hmid : RSim w₂ (base + packedWords S_peak w₁ w₂) RelOut
      (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
        (rBidirSingleMap r cap)).seq
        ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3)))
      u (μ.bind PMF.pure) ((rSingleStepFactor : ℝ≥0∞) * T + ∑' y, μ y * (r * (3 * D + 8) : ℕ)) :=
    rSim_seq (rSingle_rSim (rBidirSingleMap_injective r cap) (by omega) hle hfitEnd h u hub hsu)
      (μ₂ := fun y => PMF.pure y) (T₂ := fun _ => (r * (3 * D + 8) : ℕ)) fun y hy v
        ⟨hvb, hvr, hvm⟩ => by
      obtain ⟨wFin, hrpk, hwb, hpkm, hwrel⟩ := rBidir_packAllRegs_exec hw₂ (cap_mul_le hC) hvb
        (hvr.frontier_eq ▸ Nat.add_le_add_left
          (packedWords_mono (h.post_frontier_le y hy) le_rfl) base) hvr
      exact rSim_of_demonic (Rel := RelOut) (hrpk.mono le_rfl fun w hw => hw ▸ ⟨hwb, hwrel,
        fun addr ha => (congrFun hpkm addr).trans
          ((hvm addr ha).trans ((congrFun hupm addr).trans (congrFun ht₁m addr)))⟩)
  have hseq : RSim w₂ (base + packedWords S_peak w₁ w₂) RelOut _ t₁
      ((PMF.pure src).bind fun _ => μ.bind PMF.pure) _ :=
    rSim_seq (rSim_of_demonic (Rel := fun _ v => v = u) (y := src) hrup) fun _ _ v hv => by
      subst hv
      exact hmid
  rw [PMF.pure_bind, PMF.bind_pure] at hseq
  refine fun {p pc} hp => rSim_mono hseq ?_ (fun _ _ _ h => h) hp
  simp only [Cslib.Probability.PMF.tsum_pure_mul, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact le_of_eq (by
    rw [← add_assoc, add_comm ((r * (10 * D + 17) : ℕ) : ℝ≥0∞), add_assoc]
    congr 1
    exact_mod_cast (by ring : r * (10 * D + 17) + r * (3 * D + 8) = r * (13 * D + 25)))

private theorem rSim_to_program_props {C a r base S_peak w₁ w₂ : ℕ}
    {c' : RCode .exact (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T_body : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a))
    (hpost : ∀ y ∈ μ.support, y.frontier ≤ S_peak)
    (hsim : RSim w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
          (v.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, v.mem addr = tgt.mem addr) c' tgt μ T_body) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := c'.program out
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧ PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
      AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧ expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_body + 1 ∧
      ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
        (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
          (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  set Lp := base + packedWords S_peak w₁ w₂
  set p := c'.program out
  have hhalt : p[0 + c'.size]? = some (.halt out) := by simp [p, RCode.program]
  obtain ⟨hs, he, hh⟩ := hsim (RProgram.Contains.self p).append_left
  have hsafe (T_hor : ℕ) : DemonicSafeWithin w₂ Lp T_hor p ⟨0, tgt⟩ :=
    hs T_hor fun y hy u ⟨_, hur, _⟩ _ k _ cfg hcfg => by
      have hfr_u : u.frontier ≤ Lp :=
        hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base
      cases k with
      | zero =>
        simp only [evalRandDemonic, runRandResizable_zero, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hcfg
        subst hcfg
        exact hfr_u
      | succ k =>
        simp only [evalRandDemonic, runRandResizable_succ,
          stepRandResizable_halt (s := ⟨0 + c'.size, u⟩) hhalt, pure_bind, runRandResizable_halted,
          ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hcfg
        subst hcfg
        exact hfr_u
  have hff : RDemonicFaultFree w₂ p ⟨0, tgt⟩ := fun adv t =>
    (PMF.apply_eq_zero_iff _ _).mpr fun hm => (hsafe t adv t le_rfl .faulted hm).ne_faulted rfl
  have hexp : expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_body + 1 := by
    rw [expectedTimeDemonic, ← iSup_supExpectedStepsWithin]
    refine iSup_le fun N => (he N).trans (add_le_add le_rfl
      ((Cslib.Probability.PMF.tsum_mul_le_of_support μ (c := 1) fun _ _ => iSup₂_le fun u _ =>
        iSup_le fun _ => by
          cases N with
          | zero => simp
          | succ _ =>
            rw [expectedStepsWithinAdv_running_succ, stepRandResizable_halt hhalt,
              ProbComp.expect_pure]
            simp [expectedStepsWithinAdv, RCfg.runningSet, PMF.toOuterMeasure_pure_apply]).trans_eq
              (by simp)))
  have hdisj : Pairwise fun y₁ y₂ => Disjoint (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₁)
      (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₂) := fun _ _ hne => Set.disjoint_left.mpr <| by
    rintro _ ⟨_, _, rfl, hr₁, _⟩ ⟨_, _, h2, hr₂, _⟩
    injection h2 with _ hd
    subst hd
    exact hne (rMultiRel_unique hr₁ hr₂)
  have hfib adv := Cslib.Probability.PMF.iSup_disjoint_fiber_eq μ
    (fun t => evalRandDemonic w₂ adv p t ⟨0, tgt⟩)
    (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem) (RCfg.haltedSet _)
    (fun _ => evalRandDemonic_toOuterMeasure_mono w₂ adv p _ fun _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩)
    (fun _ _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩) hdisj fun y =>
      (le_mul_of_one_le_right' (le_iInf₂ fun u ⟨_, hur, hum⟩ => le_iInf fun _ =>
        le_iSup_of_le 1 (le_of_eq (by
          rw [evalRandDemonic, runRandResizable_succ,
            stepRandResizable_halt (s := ⟨0 + c'.size, u⟩) hhalt]
          simp [PMF.toOuterMeasure_pure_apply, show RCfg.halted (u.regs out) u ∈
            rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y from
              ⟨u.regs out, u, rfl, hur, hum⟩])))).trans
        ((le_tsum (f := fun z => μ z * ⨅ u, ⨅ (_ : u.Bounded w₂ ∧
            RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z
              (u.comap (rBidirMultiMap r (oversampleCap C a))) ∧
            ∀ j < base, u.mem j = tgt.mem j),
            haltedReachSet w₂ p (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)
              (0 + c'.size) u) y).trans
          ((hh (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y) fun _ ⟨v, d, hc, _⟩ =>
            ⟨v, d, hc⟩).trans
            (iInf_le _ adv)))
  exact ⟨hff, fun adv t cfg hc => (hsafe t adv t le_rfl cfg hc).frontierLe,
    ⟨hff, fun adv => (hfib adv).1⟩, hexp, fun adv => (hfib adv).2⟩

/-- Adaptive-adversary resizable bidirectional randomized lifting on flat
`(compileRCodeRand isExact C a c).program out` for full `ExecRCodeDist` derivations (including
`of_demonicExec` with `.grow` and `.shrink`, `.rand`, `.loopUntil`, and unbounded
`.loop_geometric`). Matches exact peak frontier `base + packedWords S_peak w₁ w₂`, exact live
frontier `base + packedWords y.frontier w₁ w₂`, preserved prefix memory `< base`, width-uniform
expected step dilation, and exact limiting halting probability `μ y` on each decoded
`rBidirHaltedFiber`. (Raw target `ExecRCodeDist` cannot hold in general because `.grow` leaves
adversary-dependent residue in dead scratch registers.) -/
theorem compileRCodeRand_program {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := (compileRCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        rSingleStepFactor * T + randBidirOverhead r C a
      else randMultiStepFactor C a (rMaxConstBits c) * T + 2) + 1
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
    PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
    AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
    expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
      (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set Lp := base + packedWords S_peak w₁ w₂
  set c' := compileRCodeRand isExact C a c
  set p := c'.program out
  set wSlot := Fin.castAdd 3 (Fin.castAdd r
    (multiScratch r D ⟨0, Nat.succ_pos _⟩))
  set t₁ := tgt.set wSlot w₂
  have hfr0 : tgt.frontier ≤ Lp :=
    hrel.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono h.frontier_le le_rfl) base
  obtain ⟨h1, ht₁b, hrel₁, hwSlot, hw₁eq⟩ := rBidir_exactWidth_exec htb hfr0 hrel
  set br : RCode .exact (rRandBidirRegs r C a) :=
    .branch (.lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
      ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename (rBidirMultiMap r cap))
      (((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
        (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
          (rBidirSingleMap r cap)).seq
          ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3))))
  have hsz_eq : c' = .seq (.op (.exactWidth wSlot)) br := by
    unfold c' compileRCodeRand
    exact compileRCodeWithRand_def ..
  set Rel := fun (y : RData r) (v : RData (rRandBidirRegs r C a)) =>
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap (rBidirMultiMap r cap)) ∧
      ∀ addr < base, v.mem addr = tgt.mem addr
  have hseq_wrap {T_br : ℝ≥0∞} (hbr : RSim w₂ Lp Rel br t₁ μ T_br) :
      RSim w₂ Lp Rel c' tgt μ (1 + T_br) := by
    have hfull : RSim w₂ Lp Rel ((RCode.op (.exactWidth wSlot)).seq br) tgt
        ((PMF.pure src).bind fun _ => μ)
        (((1 : ℕ) : ℝ≥0∞) + ∑' y : RData r, (PMF.pure src) y * T_br) :=
      rSim_seq (rSim_of_demonic (Rel := fun _ v => v = t₁) (y := src) h1) fun _ _ v₁ hv₁ => by
        subst hv₁
        exact hbr
    rwa [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, Nat.cast_one, ← hsz_eq] at hfull
  refine rSim_to_program_props out h.post_frontier_le ?_
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    have hov : (1 : ℝ≥0∞) + ((r * (13 * D + 25) : ℕ) + 2) = randBidirOverhead r C a := by
      exact_mod_cast (by
        dsimp only [randBidirOverhead, D, cap]
        ring : 1 + (r * (13 * D + 25) + 2) = randBidirOverhead r C a)
    refine rSim_mono (hseq_wrap (by
      dsimp only [br]
      exact rSim_branch_neg (x := t₁) hfr0 (by
          change ¬(t₁.regs wSlot < t₁.regs _)
          rw [hwSlot, hw₁eq]
          omega)
        (compileRCodeRand_sim_grow (tgt := tgt) (t₁ := t₁) hw₂ hle hC hfitEnd hfr0 rfl ht₁b
          hrel₁ h))) (le_of_eq ?_) fun _ _ _ h => h
    rw [← hov]
    dsimp only [D, cap]
    push_cast
    ac_rfl
  · simp only [hle, ↓reduceIte]
    refine rSim_mono (hseq_wrap (by
      dsimp only [br]
      exact rSim_branch_pos (x := t₁) hfr0 (by
          change t₁.regs wSlot < t₁.regs _
          rw [hwSlot, hw₁eq]
          omega)
        ((rMulti_rSim_core (rBidirMultiMap_injective r cap) hw₂ hC hfitEnd le_rfl h).1
          t₁ ht₁b hrel₁))) (le_of_eq ?_) fun _ _ _ h => h
    rw [← one_add_one_eq_two]
    ac_rfl

end Cslib.WordRAM.WordSize

end
