/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.FeistelQuotient
public import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Result
import CslibFrontier.Computability.WordRAM.Realization.SubSatProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Frontier-Bounded Large-Epoch Hashing and Feistel Primitives

This module is an **intermediate building block toward `#3167` and `#5356`**, providing
frontier-bounded Word-RAM hashing and one-round Feistel primitives for a single large hashed epoch
of the deamortized worst-case high-probability resizable succinct dictionary; full dynamic epoch
operations and deamortized migration remain open under `#3167` and `#5356`.

All definitions and theorems in this module are **original** Word-RAM layout and `Memory.Prog`
adaptations, motivated by [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024] and [Thorup, FOCS 2013][Thorup2013].

This module defines the compact nine-word `FeistelHashLayout` record and frontier-bounded
(`RealizesBounded .exact`, `¬ReadsWidth`) `Memory.Prog` evaluators.

- `evalSaltedBoundedProg` directly reuses `BitPackedDoubleTabulation.evalGenProg` and its
  frontier-bounded certificate `BitPackedDoubleTabulation.realizesBounded_evalGen` (executing
  both Stage-1 odd-multiplier universe reduction and Stage-2 salted bit-packed double tabulation)
  by materializing `BitPackedDoubleTabulation.HashParams` on the fly at `0` memory cost from
  the 9-word `FeistelHashLayout` (distinct from the fixed-memory unbounded `Realizes .exact`
  `SuccinctWhp.feistelSplitRtProg` over a precomputed 38-word `SuccinctWhp.HashRt`), with
  unconditional exact memory cost `1 + 2 * L.dTab * (L.cTab + 2)`
  (`memoryCost_evalSaltedBoundedProg`) and a minimal read-only `Memory.FramedTriple`
  specification (`evalSaltedBoundedProg_framedTriple`, requiring no machine word-fit or
  `Fits L.w s.frontier` assumptions).
- `feistelSplitBoundedProg` and `feistelReconBoundedProg` compose `evalSaltedBoundedProg` with
  one-round Feistel masking and XOR (targeting `BitPackedDoubleTabulation.evalSaltedZero`, shared
  with `SuccinctWhp.bktHash`), each with minimal read-only `Memory.FramedTriple` cost bound
  `≤ 1 + 2 * L.dTab * (L.cTab + 2)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FeistelHashLayout`,
  `encFeistelHashLayout`: 9-word hash-table layout record and faithful register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.evalSaltedBoundedProg`,
  `EvalSaltedBoundedPre`, `feistelSplitBoundedProg`, `FeistelSplitPre`,
  `feistelReconBoundedProg`, `FeistelReconPre`: parameter-free `Memory.Prog` hashing and Feistel
  primitives built directly on `BitPackedDoubleTabulation.evalGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.memoryCost_evalSaltedBoundedProg`,
  `realizesBounded_evalSaltedBounded`, `evalSaltedBoundedProg_framedTriple`,
  `realizesBounded_feistelSplit`, `clientState_feistelSplitBoundedProg`,
  `feistelSplitBoundedProg_framedTriple`, `realizesBounded_feistelRecon`,
  `clientState_feistelReconBoundedProg`, `feistelReconBoundedProg_framedTriple`: exact memory cost,
  frontier-bounded `RealizesBounded .exact` certificates, read-only state preservation, and
  read-only `Memory.FramedTriple` specifications.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation, and High
  Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## `FeistelHashLayout` and Frontier-Bounded Hash / Feistel Evaluators -/

/-- Compact 9-word runtime layout of a `BitPackedDoubleTabulation` + one-round Feistel hash table
stored in memory starting at `hashBase`. -/
structure FeistelHashLayout where
  /-- Base word address of the hash seed (`mem hashBase = α`, top table at `hashBase + 1`). -/
  hashBase : ℕ
  /-- Word offset of the bottom table (`BitPackedDoubleTabulation.offBot w cTab dTab bChar`). -/
  offBot : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Stage-1 input key bit-width `w₀` (`0 < w₀ ≤ w`). -/
  w₀ : ℕ
  /-- Stage-1 reduced key bit-width `rBits`. -/
  rBits : ℕ
  /-- Number of data characters `cTab` in Stage-2 double tabulation. -/
  cTab : ℕ
  /-- Number of outer output copies `dTab` in Stage-2 double tabulation. -/
  dTab : ℕ
  /-- Character bit-width `bChar` (`< w`). -/
  bChar : ℕ
  /-- Output bit-width `bBits` (`≤ w`, or `< w` for Feistel split/reconstruct). -/
  bBits : ℕ

/-- Faithful 9-word register encoding of `FeistelHashLayout`: slot 0 `hashBase`, slot 1 `offBot`,
slot 2 `w`, slot 3 `w₀`, slot 4 `rBits`, slot 5 `cTab`, slot 6 `dTab`, slot 7 `bChar`,
slot 8 `bBits`. -/
word_enc_structure encFeistelHashLayout : FeistelHashLayout where
  hashBase : wordWords, offBot : wordWords, w : wordWords, w₀ : wordWords,
  rBits : wordWords, cTab : wordWords, dTab : wordWords, bChar : wordWords, bBits : wordWords

instance : WordEncoding FeistelHashLayout := ⟨9, encFeistelHashLayout⟩

open BitPackedDoubleTabulation (HashParamsRec encHashParamsRec)

private def mkHashParamsRecProg : FeistelHashLayout → Memory.Prog HashParamsRec
  | L => do
    let shiftR ← subSatProg (L.w₀, L.rBits)
    let m ← pure (L.w₀ - 1)
    let halfM ← pure (m >>> 1)
    let twoHalfM ← pure (halfM + halfM)
    let maskM ← pure ((1 <<< m) - 1)
    let maskHalf ← pure ((1 <<< halfM) - 1)
    let maskRem ← pure ((1 <<< (m - halfM)) - 1)
    let maskTop ← pure ((1 <<< (m - twoHalfM)) - 1)
    let powB ← pure (1 <<< L.bChar)
    let maskB ← pure (powB - 1)
    let cPlusOne ← pure (L.cTab + 1)
    pure {
      w := L.w, shiftR, halfM, twoHalfM, maskM, maskHalf, maskRem, maskTop,
      bChar := L.bChar, maskB, powB, mOut := L.bBits, offBot := L.offBot, cPlusOne,
      cTab := L.cTab, dTab := L.dTab }

private def MkHashParamsPre (w : ℕ) : FeistelHashLayout → Memory.State → Prop
  | L, _s => w = L.w ∧ 0 < L.w₀ ∧ L.w₀ ≤ w ∧ L.bChar < w ∧ L.cTab + 1 < 2 ^ w

private theorem realizesBounded_mkHashParamsRec :
    RealizesBounded .exact mkHashParamsRecProg
      (WordEncoding.encode (α := FeistelHashLayout))
      (WordEncoding.encode (α := HashParamsRec))
      MkHashParamsPre (fun _ _ => 0) := by
  have hss := realizesBounded_subSat
  realize
  all_goals (
    obtain ⟨rfl, hw₀, hw₀_le, hbc, hc1⟩ := h
    have hw : 0 < d.w := lt_of_lt_of_le hw₀ hw₀_le
    dsimp only [Fits] at *
    try simp only [Nat.shiftLeft_eq 1, one_mul, Nat.shiftRight_eq_div_pow _ 1, pow_one] at *
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hmul2 : 2 * ((d.w₀ - 1) / 2) ≤ d.w₀ - 1 := Nat.mul_div_le _ 2)
  all_goals first
    | exact Nat.one_lt_two_pow hw.ne'
    | exact Nat.one_le_two_pow
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact hc1
    | omega

private def toHashParams (r : HashParamsRec) : BitPackedDoubleTabulation.HashParams :=
  encHashParamsRec r

private def mkHashParamsProg : FeistelHashLayout → Memory.Prog BitPackedDoubleTabulation.HashParams
  | L => do
    let r ← mkHashParamsRecProg L
    pure (toHashParams r)

private theorem clientState_mkHashParamsProg (L : FeistelHashLayout) (s : Memory.State) :
    (Memory.spec 0).clientState s (mkHashParamsProg L) = s := by
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc]
  rw [StateTransitionSpec.clientState_bind, clientState_subSatProg,
    StateTransitionSpec.clientState_pure]

private theorem memoryCost_mkHashParamsProg (L : FeistelHashLayout) (s : Memory.State) :
    memoryCost (mkHashParamsProg L) s = 0 := by
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc, Realization.memoryCost_bind', memoryCost_subSatProg,
    memoryCost_pure]

private theorem validHistory_mkHashParamsRecProg (w : ℕ) (L : FeistelHashLayout)
    (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mkHashParamsRecProg L)) := by
  unfold mkHashParamsRecProg
  simp only [pure_bind]
  exact validHistory_bind_step (validHistory_subSatProg (w := w) (L.w₀, L.rBits) s) <| by
    rw [clientState_subSatProg]
    exact trivial

private theorem validHistory_mkHashParamsProg (w : ℕ) (L : FeistelHashLayout) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mkHashParamsProg L)) :=
  validHistory_bind_step (validHistory_mkHashParamsRecProg w L s) (validHistory_pure ..)

private theorem clientResult_mkHashParamsProg {L : FeistelHashLayout} (s : Memory.State)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar) :
    (Memory.spec 0).clientResult s (mkHashParamsProg L) =
      BitPackedDoubleTabulation.mkHashParams L.w L.w₀ L.rBits L.cTab L.dTab L.bChar L.bBits := by
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc, StateTransitionSpec.clientResult_bind, clientResult_subSatProg,
    StateTransitionSpec.clientResult_pure, Nat.shiftRight_eq_div_pow _ 1, pow_one]
  simp only [toHashParams, BitPackedDoubleTabulation.mkHashParams, hoff, Nat.shiftLeft_eq 1,
    one_mul, two_mul]
  rfl

private theorem realizesBounded_mkHashParams :
    RealizesBounded .exact mkHashParamsProg
      (WordEncoding.encode (α := FeistelHashLayout))
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams))
      MkHashParamsPre (fun _ _ => 0) :=
  realizesBounded_mkHashParamsRec.result (fun _ => toHashParams) fun _ _ => rfl

/-- Frontier-bounded salted bit-packed double-tabulation evaluation (`RealizesBounded .exact`,
`¬ReadsWidth`): materializes `BitPackedDoubleTabulation.HashParams` from the compact 9-word
`FeistelHashLayout` at `0` memory cost and invokes `BitPackedDoubleTabulation.evalGenProg`
(running both Stage-1 odd-multiplier reduction and Stage-2 salted double tabulation in
`1 + 2 * L.dTab * (L.cTab + 2)` memory reads). -/
def evalSaltedBoundedProg : FeistelHashLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sVal, uVal)) => do
    let hp ← mkHashParamsProg L
    BitPackedDoubleTabulation.evalGenProg (hp, ((L.hashBase, sVal), uVal))

/-- Exact `memoryCost` of `evalSaltedBoundedProg`: `1 + 2 * L.dTab * (L.cTab + 2)`,
unconditionally independent of `L.offBot`. -/
theorem memoryCost_evalSaltedBoundedProg (L : FeistelHashLayout) (sVal uVal : ℕ)
    (s : Memory.State) :
    memoryCost (evalSaltedBoundedProg (L, (sVal, uVal))) s = 1 + 2 * L.dTab * (L.cTab + 2) := by
  unfold evalSaltedBoundedProg
  rw [Realization.memoryCost_bind', memoryCost_mkHashParamsProg, clientState_mkHashParamsProg,
    Nat.zero_add, BitPackedDoubleTabulation.memoryCost_evalGenProg]
  unfold mkHashParamsProg mkHashParamsRecProg
  simp only [pure_bind, bind_assoc, StateTransitionSpec.clientResult_bind, clientResult_subSatProg,
    BitPackedDoubleTabulation.hpD, BitPackedDoubleTabulation.hpCTab, toHashParams]
  rfl

/-- Precondition for `evalSaltedBoundedProg`. -/
@[expose] def EvalSaltedBoundedPre (w : ℕ) : FeistelHashLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (sVal, uVal)), s =>
    w = L.w ∧ 0 < L.w₀ ∧ L.w₀ ≤ w ∧ L.bChar < w ∧ L.bBits ≤ w ∧
    L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar ∧
    s.mem L.hashBase < 2 ^ (L.w₀ - 1) ∧ sVal < 2 ^ L.bChar ∧ uVal < 2 ^ L.w₀ ∧
    L.cTab + 1 < 2 ^ w ∧
    BitPackedDoubleTabulation.topEntries L.cTab L.dTab L.bChar < 2 ^ w ∧
    Fits w (L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits)

private theorem evalGenPre_of_evalSalted {w sVal uVal : ℕ} {L : FeistelHashLayout}
    {s : Memory.State} (hpre : EvalSaltedBoundedPre w (L, (sVal, uVal)) s) :
    BitPackedDoubleTabulation.EvalGenPre w
      (BitPackedDoubleTabulation.mkHashParams L.w L.w₀ L.rBits L.cTab L.dTab L.bChar L.bBits,
        ((L.hashBase, sVal), uVal)) s := by
  obtain ⟨rfl, hw₀, hw₀_le, hbc, hM, _, hα, hs_lt, hu_lt, hc1, htop_lt, hfit_sp⟩ := hpre
  have hw : 0 < L.w := lt_of_lt_of_le hw₀ hw₀_le
  have hbot_lt : BitPackedDoubleTabulation.botEntries L.dTab L.bChar < 2 ^ L.w :=
    (show L.dTab * 2 ^ L.bChar ≤ (L.cTab + 1) * L.dTab * 2 ^ L.bChar by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt htop_lt
  have hd_lt : L.dTab < 2 ^ L.w :=
    (Nat.le_mul_of_pos_right L.dTab (Nat.two_pow_pos L.bChar)).trans_lt hbot_lt
  have h2pow : 2 * 2 ^ (L.w₀ - 1) = 2 ^ L.w₀ := by rw [← pow_succ', Nat.sub_add_cancel hw₀]
  have h1 : 1 ≤ 2 ^ (L.w₀ - 1) := Nat.one_le_two_pow
  refine ⟨⟨L.w₀, L.rBits, L.cTab, L.dTab, L.bChar, L.bBits, hw, hw₀, hw₀_le, hbc, hM,
    htop_lt, hbot_lt, hc1, hd_lt, hfit_sp, rfl⟩, ?_, ?_, ?_⟩
  · simp only [BitPackedDoubleTabulation.hpMaskM_mk]
    omega
  · simpa only [BitPackedDoubleTabulation.hpPowB_mk] using hs_lt
  · simp only [BitPackedDoubleTabulation.hpMaskM_mk, Nat.shiftLeft_eq, pow_one]
    omega

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`evalSaltedBoundedProg`, composing `mkHashParamsProg` with
`BitPackedDoubleTabulation.realizesBounded_evalGen`. -/
theorem realizesBounded_evalSaltedBounded :
    RealizesBounded .exact evalSaltedBoundedProg
      (WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      EvalSaltedBoundedPre (fun _ _ => 0) := by
  have hP := realizesBounded_mkHashParams.reindex
    (fun (d : FeistelHashLayout × (ℕ × ℕ)) => d.1)
    (WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ)))
    (Fin.castAdd 2) fun ⟨_, _, _⟩ i => by
      fin_cases i <;> rfl
  let ix : Fin 19 → Fin 27 := fun i =>
    if h : i.val < 16 then ⟨11 + i.val, by omega⟩
    else if i.val = 16 then ⟨0, by omega⟩
    else if i.val = 17 then ⟨9, by omega⟩
    else ⟨10, by omega⟩
  have hQ := BitPackedDoubleTabulation.realizesBounded_evalGen.reindex
    (fun (x : (FeistelHashLayout × (ℕ × ℕ)) × BitPackedDoubleTabulation.HashParams) =>
      (x.2, ((x.1.1.hashBase, x.1.2.1), x.1.2.2)))
    (((WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ))).prodMap
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams))).trans
        (Fin.appendEquiv _ _).toEmbedding)
    ix fun ⟨⟨_, _, _⟩, _⟩ i => by
      fin_cases i <;> rfl
  refine ((hP.bind₀ hQ).congr fun ⟨_, _, _⟩ => rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨L, sVal, uVal⟩ s _ _ hpre
  have ⟨hwEq, hw₀, hw₀_le, hbc, _, hoff, _, _, _, hc1, _, _⟩ := hpre
  subst hwEq
  refine ⟨⟨rfl, hw₀, hw₀_le, hbc, hc1⟩, ?_⟩
  rw [clientState_mkHashParamsProg, clientResult_mkHashParamsProg s hoff]
  exact evalGenPre_of_evalSalted hpre

/-- Read-only `Memory.FramedTriple` specification for `evalSaltedBoundedProg` (`S = ∅`, unchanged
state), cost bound `≤ 1 + 2 * L.dTab * (L.cTab + 2)`, returning
`(BitPackedDoubleTabulation.evalSalted ... θ (salt, u)).val` under only the minimal read-only
hypotheses (`0 < L.w`, `0 < L.w₀`, `salt.val < 2 ^ L.bChar`, `L.offBot = offBot ...`, `SeedRep`, and
`L.hashBase + space ≤ s.frontier`). -/
theorem evalSaltedBoundedProg_framedTriple {U s_max : ℕ} {L : FeistelHashLayout}
    {θ : BitPackedDoubleTabulation.Seed L.w₀ L.cTab L.dTab L.bChar L.bBits} {s : Memory.State}
    (hw : 0 < L.w) (hw₀ : 0 < L.w₀)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep L.hashBase L.w L.w₀ L.cTab L.dTab L.bChar
      L.bBits θ s.mem)
    (hfr : L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits ≤
      s.frontier)
    (salt : Fin s_max) (hsalt : salt.val < 2 ^ L.bChar) (u : Fin U) :
    Memory.FramedTriple L.w s (evalSaltedBoundedProg (L, (salt.val, u.val)))
      (1 + 2 * L.dTab * (L.cTab + 2)) ∅ fun r t =>
        r = (BitPackedDoubleTabulation.evalSalted U L.w₀ L.rBits L.cTab L.dTab L.bChar
          L.bBits s_max θ (salt, u)).val ∧ t = s := by
  obtain ⟨hres_ev, hst_ev⟩ := BitPackedDoubleTabulation.evalProg_spec (R := L.rBits)
    hw₀ le_rfl hrep ⟨salt.val, hsalt⟩ u
  have hvh : (Memory.spec L.w).ValidHistory s
      ((Memory.spec L.w).clientHistory s (evalSaltedBoundedProg (L, (salt.val, u.val)))) := by
    unfold evalSaltedBoundedProg
    refine validHistory_bind_step (validHistory_mkHashParamsProg L.w L s) ?_
    rw [clientState_mkHashParamsProg, clientResult_mkHashParamsProg s hoff]
    exact BitPackedDoubleTabulation.validHistory_evalGenProg rfl hw hsalt hfr
  have hst : (Memory.spec 0).clientState s (evalSaltedBoundedProg (L, (salt.val, u.val))) = s := by
    unfold evalSaltedBoundedProg
    rw [StateTransitionSpec.clientState_bind, clientState_mkHashParamsProg,
      clientResult_mkHashParamsProg s hoff]
    exact hst_ev
  have hres : (Memory.spec 0).clientResult s (evalSaltedBoundedProg (L, (salt.val, u.val))) =
      (BitPackedDoubleTabulation.evalSalted U L.w₀ L.rBits L.cTab L.dTab L.bChar L.bBits s_max θ
        (salt, u)).val := by
    unfold evalSaltedBoundedProg
    rw [StateTransitionSpec.clientResult_bind, clientState_mkHashParamsProg,
      clientResult_mkHashParamsProg s hoff]
    exact hres_ev
  exact Memory.FramedTriple.of_readOnly hvh hst hres
    (memoryCost_evalSaltedBoundedProg L salt.val u.val s).le

/-- Split key `uVal` into `(feistelBucket, keyQuotient)` in `Memory.Prog`
(`RealizesBounded .exact`, `¬ReadsWidth`). -/
def feistelSplitBoundedProg : FeistelHashLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, uVal) => do
    let powBkt ← pure (1 <<< L.bBits)
    let maskBkt ← pure (powBkt - 1)
    let qU ← pure (uVal >>> L.bBits)
    let lowU ← pure (uVal &&& maskBkt)
    let z0 ← pure 0
    let hQ ← evalSaltedBoundedProg (L, (z0, qU))
    let bkt ← pure ((hQ &&& maskBkt) ^^^ lowU)
    pure (bkt, qU)

/-- Precondition for `feistelSplitBoundedProg`. -/
@[expose] def FeistelSplitPre (w : ℕ) : FeistelHashLayout × ℕ → Memory.State → Prop
  | (L, uVal), s =>
    L.bBits < w ∧ EvalSaltedBoundedPre w (L, (0, uVal >>> L.bBits)) s

/-- `feistelSplitBoundedProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_feistelSplitBoundedProg (x : FeistelHashLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (feistelSplitBoundedProg x) = s := by
  unfold feistelSplitBoundedProg evalSaltedBoundedProg
  simp only [pure_bind, bind_assoc]
  rw [StateTransitionSpec.clientState_bind, clientState_mkHashParamsProg,
    StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
    StateTransitionSpec.clientState_pure]

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`feistelSplitBoundedProg`. -/
theorem realizesBounded_feistelSplit :
    RealizesBounded .exact feistelSplitBoundedProg
      (WordEncoding.encode (α := FeistelHashLayout × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      FeistelSplitPre (fun _ _ => 0) := by
  have hes := realizesBounded_evalSaltedBounded
  realize
  all_goals (
    rcases d with ⟨L, uVal⟩
    obtain ⟨hbb, hpre⟩ := h
    have hwVal : w = L.w := hpre.1
    subst hwVal
    dsimp only at *
    try simp only [Nat.shiftLeft_eq 1, one_mul] at *
    have hpow_b : 2 ^ L.bBits < 2 ^ L.w := Nat.pow_lt_pow_right Nat.one_lt_two hbb)
  all_goals try exact Nat.one_le_two_pow
  all_goals try exact hpow_b
  all_goals try exact hpre
  exact (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt ..)
    (Nat.and_two_pow_sub_one_lt ..)).trans hpow_b

/-- Read-only `Memory.FramedTriple` specification for `feistelSplitBoundedProg` (`S = ∅`, unchanged
state), cost bound `≤ 1 + 2 * L.dTab * (L.cTab + 2)`, returning
`(feistelBucket L.bBits (evalSaltedZero ... θ) u.val, keyQuotient L.bBits u.val)`. -/
theorem feistelSplitBoundedProg_framedTriple {U : ℕ} {L : FeistelHashLayout}
    {θ : BitPackedDoubleTabulation.Seed L.w₀ L.cTab L.dTab L.bChar L.bBits}
    {s : Memory.State} (hw : 0 < L.w) (hw₀ : 0 < L.w₀)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep L.hashBase L.w L.w₀ L.cTab L.dTab L.bChar
      L.bBits θ s.mem)
    (hfr : L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits ≤
      s.frontier)
    (u : Fin U) :
    Memory.FramedTriple L.w s (feistelSplitBoundedProg (L, u.val))
      (1 + 2 * L.dTab * (L.cTab + 2)) ∅ fun r t =>
        r = (feistelBucket L.bBits
            (BitPackedDoubleTabulation.evalSaltedZero U L.w₀ L.rBits L.cTab L.dTab L.bChar
              L.bBits θ) u.val,
          keyQuotient L.bBits u.val) ∧ t = s := by
  have hq_lt : keyQuotient L.bBits u.val < U := (Nat.div_le_self u.val _).trans_lt u.isLt
  have hq_eq : u.val >>> L.bBits = keyQuotient L.bBits u.val :=
    Nat.shiftRight_eq_div_pow u.val L.bBits
  have hev := evalSaltedBoundedProg_framedTriple (U := U) (s_max := 1) hw hw₀
    hoff hrep hfr ⟨0, Nat.zero_lt_one⟩ (Nat.two_pow_pos _) ⟨keyQuotient L.bBits u.val, hq_lt⟩
  dsimp only at hev
  unfold feistelSplitBoundedProg
  framed_triple [pure_bind, hq_eq]
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  simp only [feistelBucket, BitPackedDoubleTabulation.evalSaltedZero, dite_eq_left hq_lt, keyLow,
    Nat.shiftLeft_eq 1, one_mul, Nat.and_two_pow_sub_one_eq_mod]

/-- Reconstruct key `feistelReconstruct L.bBits (evalSaltedZero ... θ) bkt qVal` in `Memory.Prog`
(`RealizesBounded .exact`, `¬ReadsWidth`). -/
def feistelReconBoundedProg : FeistelHashLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (bkt, qVal)) => do
    let powBkt ← pure (1 <<< L.bBits)
    let maskBkt ← pure (powBkt - 1)
    let z0 ← pure 0
    let hQ ← evalSaltedBoundedProg (L, (z0, qVal))
    let lowU ← pure ((hQ &&& maskBkt) ^^^ (bkt &&& maskBkt))
    pure ((qVal <<< L.bBits) + lowU)

/-- Precondition for `feistelReconBoundedProg`. -/
@[expose] def FeistelReconPre (w : ℕ) : FeistelHashLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (_bkt, qVal)), s =>
    L.bBits < w ∧ qVal < 2 ^ (w - L.bBits) ∧ EvalSaltedBoundedPre w (L, (0, qVal)) s

/-- `feistelReconBoundedProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_feistelReconBoundedProg (x : FeistelHashLayout × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (feistelReconBoundedProg x) = s := by
  unfold feistelReconBoundedProg evalSaltedBoundedProg
  simp only [pure_bind, bind_assoc]
  rw [StateTransitionSpec.clientState_bind, clientState_mkHashParamsProg,
    StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
    StateTransitionSpec.clientState_pure]

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`feistelReconBoundedProg`. -/
theorem realizesBounded_feistelRecon :
    RealizesBounded .exact feistelReconBoundedProg
      (WordEncoding.encode (α := FeistelHashLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      FeistelReconPre (fun _ _ => 0) := by
  have hes := realizesBounded_evalSaltedBounded
  realize
  all_goals (
    rcases d with ⟨L, ⟨bkt, qVal⟩⟩
    obtain ⟨hbb, hq_lt, hpre⟩ := h
    have hwVal : w = L.w := hpre.1
    subst hwVal
    dsimp only at *
    try simp only [Nat.shiftLeft_eq 1, one_mul] at *
    have hpow_b : 2 ^ L.bBits < 2 ^ L.w := Nat.pow_lt_pow_right Nat.one_lt_two hbb
    have hpow_sum : 2 ^ (L.w - L.bBits) * 2 ^ L.bBits = 2 ^ L.w := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hbb.le]
    have hlow_lt : ∀ a b, (a &&& (2 ^ L.bBits - 1)) ^^^ (b &&& (2 ^ L.bBits - 1)) < 2 ^ L.bBits :=
      fun _ _ => Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt ..)
        (Nat.and_two_pow_sub_one_lt ..)
    have hsh_lt : qVal <<< L.bBits < 2 ^ L.w := by
      rw [Nat.shiftLeft_eq, ← hpow_sum]
      exact Nat.mul_lt_mul_of_pos_right hq_lt (Nat.two_pow_pos _))
  all_goals try exact Nat.one_le_two_pow
  all_goals try exact hpow_b
  all_goals try exact hpre
  all_goals try exact (hlow_lt _ _).trans hpow_b
  rw [Nat.shiftLeft_eq]
  calc qVal * 2 ^ L.bBits + (((Memory.spec 0).clientResult s
        (evalSaltedBoundedProg (L, (0, qVal))) &&& (2 ^ L.bBits - 1)) ^^^
        (bkt &&& (2 ^ L.bBits - 1)))
      < qVal * 2 ^ L.bBits + 2 ^ L.bBits := Nat.add_lt_add_left (hlow_lt _ _) _
    _ = (qVal + 1) * 2 ^ L.bBits := (Nat.succ_mul qVal (2 ^ L.bBits)).symm
    _ ≤ 2 ^ (L.w - L.bBits) * 2 ^ L.bBits := Nat.mul_le_mul_right _ hq_lt
    _ = 2 ^ L.w := hpow_sum

/-- Read-only `Memory.FramedTriple` specification for `feistelReconBoundedProg` (`S = ∅`, unchanged
state), cost bound `≤ 1 + 2 * L.dTab * (L.cTab + 2)`, returning
`feistelReconstruct L.bBits (evalSaltedZero ... θ) bkt qVal`. -/
theorem feistelReconBoundedProg_framedTriple {U bkt qVal : ℕ} {L : FeistelHashLayout}
    {θ : BitPackedDoubleTabulation.Seed L.w₀ L.cTab L.dTab L.bChar L.bBits}
    {s : Memory.State} (hw : 0 < L.w) (hw₀ : 0 < L.w₀) (hq_lt : qVal < U)
    (hoff : L.offBot = BitPackedDoubleTabulation.offBot L.w L.cTab L.dTab L.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep L.hashBase L.w L.w₀ L.cTab L.dTab L.bChar
      L.bBits θ s.mem)
    (hfr : L.hashBase + BitPackedDoubleTabulation.space L.w L.cTab L.dTab L.bChar L.bBits ≤
      s.frontier) :
    Memory.FramedTriple L.w s (feistelReconBoundedProg (L, (bkt, qVal)))
      (1 + 2 * L.dTab * (L.cTab + 2)) ∅ fun r t =>
        r = feistelReconstruct L.bBits
            (BitPackedDoubleTabulation.evalSaltedZero U L.w₀ L.rBits L.cTab L.dTab L.bChar
              L.bBits θ) bkt qVal ∧ t = s := by
  have hev := evalSaltedBoundedProg_framedTriple (U := U) (s_max := 1) hw hw₀
    hoff hrep hfr ⟨0, Nat.zero_lt_one⟩ (Nat.two_pow_pos _) ⟨qVal, hq_lt⟩
  dsimp only at hev
  unfold feistelReconBoundedProg
  framed_triple [pure_bind]
  refine ⟨?_, rfl⟩
  simp only [feistelReconstruct, BitPackedDoubleTabulation.evalSaltedZero, dite_eq_left hq_lt,
    Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
