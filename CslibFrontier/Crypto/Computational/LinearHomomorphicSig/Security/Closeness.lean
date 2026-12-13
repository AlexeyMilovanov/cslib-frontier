/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.ExtractionBound
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop

/-!
# Hop 4: Simulator sample closeness and reduction to `coCdhExperiment`

Connects the exact-sampling reduction game `lhsCoCDHExactDesc` (Hop 3) to the actual
finite-precision co-CDH experiment `coCdhExperiment ... (lhsToCoCDHAdversary ...)` by bounding the
statistical distance (`CloseTo`) incurred by replacing each `P.G₀.sampleExp` call with an exact
uniform draw in `ZMod (P.G₀.order desc)`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.advantage_lhsCoCDHExactDesc_coCdhExperiment_le`: Hop 4
  distance bound `(2 * dataDim n + Q * (2 + tagDim n) + 2 * tagDim n) / 2 ^ n` between
  `lhsCoCDHExactDesc` and `coCdhExperiment` on `lhsToCoCDHAdversary`.

## Implementation notes

`lhsRedSample` maps `LHSSimSample` to `LHSSimSample` by reducing every sampled natural-number
exponent modulo `q`, matching `lhsSimExactSample` directly without intermediate tuple
destructuring. Because `lhsSimStep` and `lhsExtractFromSim` depend on sampled exponents only
modulo `q` (`lhsSimStep_modEq`, `lhsExtractFromSim_with_lists`), the closeness bound composes
directly via `CloseTo.bind` and `ProbOracleComp.closeTo_runWith_of_isQueryBounded`.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Section 4.1 (`NCS_1`, Theorem 1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (co-CDH problem).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Modular invariance of simulator operations -/

private theorem dotMod_mod_right {q : ℕ} (hq : q ≠ 0) (xs ys : List ℕ) :
    dotMod q xs (ys.map fun y : ℕ => (y : ZMod q).val) = dotMod q xs ys := by
  have hgen : ∀ (xs ys : List ℕ) (acc : ℕ),
      (xs.zip (ys.map fun y : ℕ => (y : ZMod q).val)).foldl
          (fun a p => modOrder q (a + p.1 * p.2)) acc =
        (xs.zip ys).foldl (fun a p => modOrder q (a + p.1 * p.2)) acc := by
    intro xs
    induction xs with
    | nil =>
      intro ys acc
      simp
    | cons x xs ih =>
      intro ys acc
      cases ys with
      | nil => simp
      | cons y ys =>
        have : NeZero q := ⟨hq⟩
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hstep : modOrder q (acc + x * (y : ZMod q).val) = modOrder q (acc + x * y) := by
          dsimp only [modOrder]
          rw [ite_eq_right hq, ite_eq_right hq, ZMod.val_natCast, Nat.add_mod, Nat.mul_mod_mod]
          simp [Nat.add_mod]
        rw [hstep, ih]
  exact hgen xs ys 0

private theorem lhsResolveTag_modEq (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (table : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) (cs es : List ℕ) :
    lhsResolveTag P c table fid j
        (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
        (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val) =
      lhsResolveTag P c table fid j cs es := by
  have hq : P.G₀.order c.desc ≠ 0 := (P.G₀.prime_order c.desc).ne_zero
  have : NeZero (P.G₀.order c.desc) := ⟨hq⟩
  dsimp only [lhsResolveTag]
  split_ifs with his
  · have hm : ∀ (l : List ℕ),
        modOrder (P.G₀.order c.desc)
            ((l.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val).getD j 0) =
          modOrder (P.G₀.order c.desc) (l.getD j 0) := fun l => by
      dsimp only [modOrder]
      rw [ite_eq_right hq, ite_eq_right hq, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hl : l[j]? with
      | none => simp
      | some v => simp [ZMod.val_natCast]
    simp only [hm]
  · rfl

private theorem list_zip_zipIdx_map_eq {α β γ : Type*} (xs : List α) (ys : List β)
    (f : β → β) (F : (α × β) × ℕ → γ)
    (hF : ∀ x y k, F ((x, f y), k) = F ((x, y), k)) :
    ∀ k, ((xs.zip (ys.map f)).zipIdx k).map F = ((xs.zip ys).zipIdx k).map F := by
  induction xs generalizing ys with
  | nil =>
    intro k
    simp
  | cons x xs ih =>
    intro k
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
      rw [hF, ih]

private theorem lhsSimSignEntries_modEq (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) :
    lhsSimSignEntries P c fid basis
        (μs.map fun μ : ℕ => (μ : ZMod (P.G₀.order c.desc)).val) =
      lhsSimSignEntries P c fid basis μs := by
  dsimp only [lhsSimSignEntries]
  have hsmul_gen : ∀ μ : ℕ,
      P.G₀.smul (c.desc, (μ : ZMod (P.G₀.order c.desc)).val,
          P.G₀.encode c.desc (P.G₀.generator c.desc)) =
        P.G₀.smul (c.desc, μ, P.G₀.encode c.desc (P.G₀.generator c.desc)) := fun μ => by
    simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]
  have hsmul_u0 : ∀ μ : ℕ,
      P.G₀.smul (c.desc, (μ : ZMod (P.G₀.order c.desc)).val, P.elem₀OrZero c.desc c.u₀Word) =
        P.G₀.smul (c.desc, μ, P.elem₀OrZero c.desc c.u₀Word) := fun μ => by
    simp only [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode,
      ZMod.natCast_zmod_val]
  refine Prod.ext ?_ ?_
  · refine list_zip_zipIdx_map_eq basis μs
      (fun μ : ℕ => (μ : ZMod (P.G₀.order c.desc)).val)
      (fun ((row, μ), k) => LHSHashWordEntry.mk fid k 0 0 (P.G₀.add (c.desc,
        P.G₀.smul (c.desc, μ, P.G₀.encode c.desc (P.G₀.generator c.desc)),
        lhsNegWord₀ P c.desc (wordLinearComb₀ P c.desc row c.gensEnc))))
      (fun row μ k => by
        dsimp only
        rw [hsmul_gen]) 0
  · simp only [List.map_map, Function.comp_def, hsmul_u0]

private theorem lhsSimStep_modEq (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    lhsSimStep tagDim P c req st r1 r2 fid μs =
      lhsSimStep tagDim P c req st
        (r1 : ZMod (P.G₀.order c.desc)).val
        (r2 : ZMod (P.G₀.order c.desc)).val
        fid (μs.map fun μ : ℕ => (μ : ZMod (P.G₀.order c.desc)).val) := by
  have hq : P.G₀.order c.desc ≠ 0 := (P.G₀.prime_order c.desc).ne_zero
  have : NeZero (P.G₀.order c.desc) := ⟨hq⟩
  have hmod : ∀ r : ℕ,
      modOrder (P.G₀.order c.desc) (r : ZMod (P.G₀.order c.desc)).val =
        modOrder (P.G₀.order c.desc) r := fun r => by
    simp only [modOrder, hq, ↓reduceIte, ZMod.val_natCast, Nat.mod_mod]
  dsimp only [lhsSimStep, lhsSimGenStep]
  simp only [hmod, lhsSimSignEntries_modEq]

private theorem lhsSimOracle_with_lists (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (c : LHSSimCaller P) (aL bL : List ℕ) :
    lhsSimOracle tagDim idLen P { c with aList := aL, bList := bL } =
      lhsSimOracle tagDim idLen P c :=
  rfl

private theorem lhsExtractFromSim_with_lists (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (c : LHSSimCaller P) (out : LHSWordForgery × LHSSimState)
    (aL bL cs es : List ℕ)
    (ha : aL.map (fun a : ℕ => (a : ZMod (P.G₀.order c.desc)).val) = c.aList)
    (hb : bL.map (fun b : ℕ => (b : ZMod (P.G₀.order c.desc)).val) = c.bList) :
    lhsExtractFromSim P tagDim { c with aList := aL, bList := bL } out cs es =
      lhsExtractFromSim P tagDim c out
        (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
        (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val) := by
  have hq : P.G₀.order c.desc ≠ 0 := (P.G₀.prime_order c.desc).ne_zero
  let c' : LHSSimCaller P := { c with aList := aL, bList := bL }
  have hres :
      (List.range (tagDim c.secParam)).map
          (fun j => lhsResolveTag P c' out.2.hashTable out.1.id j cs es) =
        (List.range (tagDim c.secParam)).map
          (fun j => lhsResolveTag P c out.2.hashTable out.1.id j
            (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
            (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)) :=
    List.map_congr_left fun j _ => (lhsResolveTag_modEq P c out.2.hashTable out.1.id j cs es).symm
  dsimp only [lhsExtractFromSim]
  rw [hres]
  change (if !lhsVerifySim P c _ out.1 || out.2.collided then P.G₀.encode c.desc 0
    else P.elem₀OrZero c.desc (if _ then lhsExtractType1 P c' _ out.1
      else lhsExtractType2 P c' _ out.1)) = _
  split_ifs with hbad his
  · rfl
  · congr 1
    dsimp only [lhsExtractType1, c']
    rw [← ha, ← hb, dotMod_mod_right hq, dotMod_mod_right hq]
  · congr 1
    dsimp only [lhsExtractType2, c']
    rw [← ha, ← hb, dotMod_mod_right hq, dotMod_mod_right hq]

/-! ### Statistical closeness between finite-precision and exact simulator sampling -/

private theorem closeTo_iid_sampleExp_zmod (F : PrimeOrderGroupFamily) (n m : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v i => (v i : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      ((m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [← Probability.PMF.iid_map _ (Nat.cast : ℕ → ZMod (F.order d)),
    ← Probability.PMF.piFin_const, ← PMF.iid_uniformOfFintype,
    ← Probability.PMF.piFin_const]
  exact Probability.CloseTo.piFin fun _ => (F.closeTo_uniform_sampleExp n d).symm

/-- Reduce all sampled natural-number exponents in `LHSSimSample` modulo `q`. -/
private noncomputable def lhsRedSample (q : ℕ) (r : LHSSimSample) : LHSSimSample :=
  ⟨(r.r1 : ZMod q).val, (r.r2 : ZMod q).val, r.fid,
    r.mus.map fun μ : ℕ => (μ : ZMod q).val⟩

private theorem closeTo_lhsSimSample (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (c : LHSSimCaller P) :
    CloseTo ((ProbComp.eval (lhsSimSample tagDim idLen P c)).map (lhsRedSample (P.G₀.order c.desc)))
      (lhsSimExactSample P tagDim idLen c)
      (((2 + tagDim c.secParam : ℕ) : ℝ≥0) / 2 ^ c.secParam : ℝ≥0) := by
  have heval : (ProbComp.eval (lhsSimSample tagDim idLen P c)).map
        (lhsRedSample (P.G₀.order c.desc)) =
      ((ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)).map Nat.cast).bind
          (fun r1 : ZMod (P.G₀.order c.desc) =>
        ((ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)).map Nat.cast).bind
            (fun r2 : ZMod (P.G₀.order c.desc) =>
          (lhsSampleId (idLen c.secParam)).bind fun fid =>
            ((PMF.iid (ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)) (tagDim c.secParam)).map
                fun v j => (v j : ZMod (P.G₀.order c.desc))).map fun μs =>
              ⟨r1.val, r2.val, fid, List.ofFn fun j => (μs j).val⟩)) := by
    dsimp only [lhsSimSample, lhsSampleId]
    simp only [pmf_norm, ProbComp.eval_uniform, ProbComp.eval_replicate_iid, lhsRedSample,
      List.map_ofFn]
    rfl
  have hone : CloseTo ((ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)).map Nat.cast)
      (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))) (1 / 2 ^ c.secParam : ℝ≥0) :=
    (P.G₀.closeTo_uniform_sampleExp c.secParam c.desc).symm
  have hm := closeTo_iid_sampleExp_zmod P.G₀ c.secParam (tagDim c.secParam) c.desc
  have hbind := Probability.CloseTo.bind hone (fun (r1 : ZMod (P.G₀.order c.desc)) _ =>
    Probability.CloseTo.bind hone (fun (r2 : ZMod (P.G₀.order c.desc)) _ =>
      Probability.CloseTo.bind (Probability.CloseTo.refl (lhsSampleId (idLen c.secParam)))
        fun fid _ => hm.map fun μs =>
          (⟨r1.val, r2.val, fid, List.ofFn fun j => (μs j).val⟩ : LHSSimSample)))
  rw [← heval] at hbind
  have herr : ((1 / 2 ^ c.secParam : ℝ≥0) : ℝ≥0∞) + (((1 / 2 ^ c.secParam : ℝ≥0) : ℝ≥0∞) +
      (0 + (tagDim c.secParam : ℝ≥0∞) * ((1 / 2 ^ c.secParam : ℝ≥0) : ℝ≥0∞))) =
      (((2 + tagDim c.secParam : ℕ) : ℝ≥0) / 2 ^ c.secParam : ℝ≥0) := by
    have hnat : ((tagDim c.secParam : ℝ≥0∞)) = ((tagDim c.secParam : ℝ≥0) : ℝ≥0∞) := rfl
    rw [zero_add, hnat, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add]
    congr 1
    push_cast
    ring
  simpa only [lhsSimExactSample, herr] using hbind

private theorem closeTo_lhsSimOracle (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState) :
    CloseTo (ProbComp.eval (lhsSimOracle tagDim idLen P c req st))
      (lhsSimExactOracle P tagDim idLen c req st)
      (((2 + tagDim c.secParam : ℕ) : ℝ≥0) / 2 ^ c.secParam : ℝ≥0) := by
  have heval : ProbComp.eval (lhsSimOracle tagDim idLen P c req st) =
      ((ProbComp.eval (lhsSimSample tagDim idLen P c)).map
        (lhsRedSample (P.G₀.order c.desc))).map
          fun r => lhsSimStep tagDim P c req st r.r1 r.r2 r.fid r.mus := by
    dsimp only [lhsSimOracle]
    rw [ProbComp.eval_map, PMF.map_comp]
    refine congrArg (fun f => (ProbComp.eval _).map f) (funext fun r => ?_)
    exact lhsSimStep_modEq P tagDim c req st r.r1 r.r2 r.fid r.mus
  rw [heval]
  exact (closeTo_lhsSimSample P tagDim idLen c).map _

private theorem lhsExactCaller_gensEnc_of_raw (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d : ℕ) (α β : ZMod (P.G₀.order desc))
    (aRaw bRaw : Fin d → ℕ) :
    ((List.ofFn aRaw).zip (List.ofFn bRaw)).map (fun ⟨a, b⟩ =>
        P.G₀.add (desc, P.G₀.smul (desc, a, P.G₀.encode desc (β • P.G₀.generator desc)),
          P.G₀.smul (desc, b, P.G₀.encode desc (P.G₀.generator desc)))) =
      (lhsExactCaller P n desc d α β
        (fun i => (aRaw i : ZMod (P.G₀.order desc)))
        (fun i => (bRaw i : ZMod (P.G₀.order desc)))).gensEnc := by
  dsimp only [lhsExactCaller]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < d := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, P.G₀.smul_encode,
    P.G₀.add_encode]

private noncomputable def lhsCoCDHRealDesc (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  let d := dataDim n
  let m := tagDim n
  let μD := (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) d).map
    fun v i => (v i : ZMod (P.G₀.order desc))
  let μM := (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) m).map
    fun v j => (v j : ZMod (P.G₀.order desc))
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      μD.bind fun aVec =>
        μD.bind fun bVec =>
          let c := lhsExactCaller P n desc d α β aVec bVec
          let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
          (ProbOracleComp.runWith (fun q st => ProbComp.eval (lhsSimOracle tagDim idLen P c q st))
            (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
              μM.bind fun cs =>
                μM.map fun es =>
                  decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
                    (List.ofFn fun j => (cs j).val)
                    (List.ofFn fun j => (es j).val))).getD 0 =
                    (α * β) • P.G₀.generator desc)

private theorem eval_coCdhExperiment_lhsToCoCDHAdversary_eq (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    ProbComp.eval (coCdhExperiment (P.G₀.order desc) (P.G₀.generator desc) (P.G₁.generator desc)
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc)) =
      lhsCoCDHRealDesc P dataDim tagDim idLen adversary n desc := by
  dsimp only [coCdhExperiment, lhsToCoCDHAdversary, lhsCoCDHRealDesc]
  simp only [pmf_norm, ProbComp.eval_uniform, ProbComp.eval_replicate_iid,
    ProbOracleComp.eval_runState]
  peel_binds α β aRaw bRaw
  let c := lhsExactCaller P n desc (dataDim n) α β
    (fun i => (aRaw i : ZMod (P.G₀.order desc)))
    (fun i => (bRaw i : ZMod (P.G₀.order desc)))
  have hge := lhsExactCaller_gensEnc_of_raw P n desc (dataDim n) α β aRaw bRaw
  have hcall : { c with aList := List.ofFn aRaw, bList := List.ofFn bRaw } =
      LHSSimCaller.mk n desc (P.G₀.encode desc (α • P.G₀.generator desc))
        (P.G₁.encode desc (α • P.G₁.generator desc))
        (P.G₀.encode desc (β • P.G₀.generator desc))
        (List.ofFn aRaw) (List.ofFn bRaw)
        (((List.ofFn aRaw).zip (List.ofFn bRaw)).map fun ⟨a, b⟩ => P.G₀.add (desc,
          P.G₀.smul (desc, a, P.G₀.encode desc (β • P.G₀.generator desc)),
          P.G₀.smul (desc, b, P.G₀.encode desc (P.G₀.generator desc)))) := by
    rw [hge]
    rfl
  have hu₁ : c.u₁Word = P.G₁.encode desc (α • P.G₁.generator desc) := rfl
  simp_rw [← hcall, hge, ← hu₁, lhsSimOracle_with_lists]
  dsimp only [c]
  peel_binds out cRaw eRaw
  have hext := lhsExtractFromSim_with_lists P tagDim c out (List.ofFn aRaw) (List.ofFn bRaw)
    (List.ofFn cRaw) (List.ofFn eRaw) List.map_ofFn List.map_ofFn
  simp only [c, List.map_ofFn, Function.comp_def] at hext
  rw [hext]
  rfl

/-- **Hop 4:** Replacing finite-precision `sampleExp` calls in `lhsToCoCDHAdversary` by exact
uniform `ZMod (P.G₀.order desc)` draws incurs advantage at most
`(2 * dataDim n + Q * (2 + tagDim n) + 2 * tagDim n) / 2 ^ n`. -/
theorem advantage_lhsCoCDHExactDesc_coCdhExperiment_le (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc)
    {Q : ℕ}
    (hQ : ∀ α β (aVec bVec : Fin (dataDim n) → ZMod (P.G₀.order desc)),
      (adversary n (encLHSWordPublicKey P.G₀
        ⟨desc, (lhsExactCaller P n desc (dataDim n) α β aVec bVec).gensEnc,
          (lhsExactCaller P n desc (dataDim n) α β aVec bVec).u₁Word⟩)).IsQueryBounded Q) :
    Game.advantage (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc)
      (ProbComp.eval (coCdhExperiment (P.G₀.order desc) (P.G₀.generator desc) (P.G₁.generator desc)
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc))) ≤
      ((2 * dataDim n + Q * (2 + tagDim n) + 2 * tagDim n : ℕ) : ℝ≥0) / 2 ^ n := by
  let d := dataDim n
  let m := tagDim n
  have hD := closeTo_iid_sampleExp_zmod P.G₀ n d desc
  have hM := closeTo_iid_sampleExp_zmod P.G₀ n m desc
  -- Compose `CloseTo` across generator draws, `Q` oracle calls, and fallback tag draws.
  have hbind : CloseTo (lhsCoCDHRealDesc P dataDim tagDim idLen adversary n desc)
      (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc)
      ((d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + ((d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) +
        ((Q : ℝ≥0∞) * (((2 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
          ((m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + (m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0))))) := by
    dsimp only [lhsCoCDHRealDesc, lhsCoCDHExactDesc]
    peel_binds α β
    exact Probability.CloseTo.bind hD fun aVec _ =>
      Probability.CloseTo.bind hD fun bVec _ =>
        Probability.CloseTo.bind
          (ProbOracleComp.closeTo_runWith_of_isQueryBounded
            (closeTo_lhsSimOracle P tagDim idLen (lhsExactCaller P n desc d α β aVec bVec))
            (hQ α β aVec bVec) ⟨[], [], [], false⟩) fun out _ =>
          Probability.CloseTo.bind hM fun cs _ => hM.map _
  have herr : (d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + ((d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) +
      ((Q : ℝ≥0∞) * (((2 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
        ((m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + (m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0)))) =
      (((2 * d + Q * (2 + m) + 2 * m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have hc2 : ((((2 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
        (((((2 + m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
      rw [ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast,
        ENNReal.coe_pow, ENNReal.coe_ofNat, div_eq_mul_inv, one_div,
        ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
    rw [hc2]
    simp only [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    rw [div_eq_mul_inv]
    push_cast
    ring
  rw [herr] at hbind
  rw [eval_coCdhExperiment_lhsToCoCDHAdversary_eq]
  exact Game.closeTo_iff_advantage_le.mp hbind.symm

end Cslib.Crypto.LinearHomomorphicSig
