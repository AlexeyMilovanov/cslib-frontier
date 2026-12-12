/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWEFamily
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Nonuniform

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Nonuniform.Map
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonuniform Privacy of LWE-Based cPIR Families

Lifts the two-hop `DecisionLWE` privacy argument for LWE matrix cPIR families to nonuniform
privacy, tracked under #13761. A family whose server query at index `i : ι κ` is the encoded real
LWE matrix with a scaled unit added to column `0` of an arbitrary row `colOf κ i` is
`SingleServerCPIRFamily.IsNonuniformPrivate` under `NonuniformDecisionLWE` whenever the dimensions
`n, m, w` are `PolynomiallyBounded`:
`real + Δ·e_{j₀} ≈ uniform + Δ·e_{j₀} = uniform = uniform + Δ·e_{j₁} ≈ real + Δ·e_{j₁}`. Because
`addScaleToCol0 n m w B j = addScaleToCol0 n m w (min B w) (min j m)`, each hop reads the clamped
parameters `(n κ, m κ, w κ, min (B κ) (w κ), min (colOf κ a) (m κ))` directly from advice
(`NonuniformlyIndistinguishable.map_param`), requiring no computability hypotheses on `n, m, w, B`
or `colOf`.

## Main results

* `SingleServerCPIRFamily.nonuniformDecisionLWE_isNonuniformPrivate`: the generic lift.
* `nonuniformDecisionLWE_isNonuniformPrivate_lweBlockFamily`: nonuniform privacy of
  `lweBlockFamily` under `NonuniformDecisionLWE`.

## References

This module is an **original** nonuniform counterpart of
`Cslib.Crypto.Protocols.PIR.Computational.decisionLWE_chosenIndexPrivate`, motivated by the privacy
notion of [KushilevitzOstrovsky1997] (no internal theorem numbers are claimed).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

private theorem addScaleToCol0_min (n c w B j : ℕ) (matWord : List Bool) :
    addScaleToCol0 n c w (min B w) (min j c) matWord = addScaleToCol0 n c w B j matWord := by
  unfold addScaleToCol0
  refine List.flatMap_congr fun k hk => List.flatMap_congr fun col _ => ?_
  have hklt : k < c := List.mem_range.mp hk
  have hj : (k = min j c) ↔ (k = j) := by omega
  have hB : w - min B w = w - B := by omega
  simp only [hj, hB]

/-- The advice word for hop `bit`: `none` if either sequence abstains, and otherwise the five
clamped dimensions `(n κ, m κ, w κ, min (B κ) (w κ), min (colOf κ a) (m κ))` in unary. -/
private def hopParam (n m w B : ℕ → ℕ) (colOf : ∀ κ, ι κ → ℕ) (i₀ i₁ : ∀ κ, Option (ι κ))
    (bit : Bool) (κ : ℕ) : List Bool :=
  encSilentOption
    (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
    (match i₀ κ, i₁ κ with
      | some a₀, some a₁ =>
        some (n κ, m κ, w κ, min (B κ) (w κ), min (colOf κ (if bit then a₁ else a₀)) (m κ))
      | _, _ => none)

private theorem polynomiallyBounded_hopParam {n m w B : ℕ → ℕ} {colOf : ∀ κ, ι κ → ℕ}
    {i₀ i₁ : ∀ κ, Option (ι κ)} {bit : Bool}
    (hn : PolynomiallyBounded n) (hm : PolynomiallyBounded m) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded (fun κ => (hopParam n m w B colOf i₀ i₁ bit κ).length) := by
  refine (((PolynomiallyBounded.const 2).mul hn).add
    (((PolynomiallyBounded.const 3).mul hm).add
      (((PolynomiallyBounded.const 4).mul hw).add (.const 5)))).mono_of_le fun κ => ?_
  simp only [hopParam]
  cases i₀ κ <;> cases i₁ κ <;> simp [encSilentOption, encUnary_apply]
  omega

/-- Universal polynomial-time hop map: when `param` is nonempty, unpack the five unary parameters
and apply `addScaleToCol0`; otherwise output `[]`. -/
private def shiftByParam (param matWord : List Bool) : List Bool :=
  if param.headD false then
    let r0 := param.tail
    let r1 := dropDelimited r0
    let r2 := dropDelimited r1
    let r3 := dropDelimited r2
    addScaleToCol0 (undelimit r0).length (undelimit r1).length (undelimit r2).length
      (undelimit r3).length (dropDelimited r3).length matWord
  else []

private theorem map_shiftByParam_nil (p : PMF (List Bool)) :
    p.map (shiftByParam []) = PMF.pure [] :=
  PMF.map_const p []

private theorem shiftByParam_some (n c w B j : ℕ) :
    shiftByParam
      (encSilentOption
        (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
        (some (n, c, w, min B w, min j c))) =
      addScaleToCol0 n c w B j := by
  funext matWord
  simp only [encSilentOption, Function.Embedding.coeFn_mk, Option.elim_some, shiftByParam,
    List.headD_cons, List.tail_cons, ↓reduceIte, undelimit_encProd, dropDelimited_encProd,
    encUnary_apply, List.length_replicate, addScaleToCol0_min]

private theorem computableInPolyTime_shiftByParam :
    ComputableInPolyTime (fun q : ℕ × List Bool × List Bool => shiftByParam q.2.1 q.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hlenNat : ComputableInPolyTime (fun w : List Bool => w.length) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlen
  realize_ppt [shiftByParam]

/-- `NonuniformDecisionLWE` implies nonuniform family privacy: if the family's server query at
`i : ι κ` is the encoded real LWE matrix with a scaled unit `2 ^ (w κ - B κ)` added to column `0`
of row `colOf κ i`, and the dimensions `n, m, w` are polynomially bounded, then the family is
nonuniformly private for any index encoding family `encIdx`. Neither `n, m, w, B` nor `colOf` need
be computable: the reduction reads the clamped parameters from its advice. -/
theorem nonuniformDecisionLWE_isNonuniformPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} {n m w B : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))} {colOf : ∀ κ, ι κ → ℕ}
    (hLWE : NonuniformDecisionLWE n m w noise)
    (hn : PolynomiallyBounded n) (hm : PolynomiallyBounded m) (hw : PolynomiallyBounded w)
    (hquery : ∀ κ i, ProbComp.eval (P.serverQuery κ i) =
      (LWE.realEnsemble n m w noise κ).map
        (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ i))) :
    P.IsNonuniformPrivate encIdx := by
  intro i₀ i₁ _ _
  have hop (bit : Bool) :=
    hLWE.map_param (f := fun _ => shiftByParam)
      (polynomiallyBounded_hopParam (B := B) (colOf := colOf) (i₀ := i₀) (i₁ := i₁) (bit := bit)
        hn hm hw)
      computableInPolyTime_shiftByParam
  have hunif (bit : Bool) : (fun κ => (LWE.uniformEnsemble n m w κ).map
      (shiftByParam (hopParam n m w B colOf i₀ i₁ bit κ))) =
      fun κ => match i₀ κ, i₁ κ with
        | some _, some _ => LWE.uniformEnsemble n m w κ
        | _, _ => PMF.pure [] := by
    funext κ
    cases h₀ : i₀ κ <;> cases h₁ : i₁ κ <;>
      simp only [hopParam, h₀, h₁, encSilentOption_none, map_shiftByParam_nil, shiftByParam_some,
        map_addScaleToCol0_uniformEnsemble]
  have hreal (bit : Bool) : (fun κ => (LWE.realEnsemble n m w noise κ).map
      (shiftByParam (hopParam n m w B colOf i₀ i₁ bit κ))) =
      fun κ => match i₀ κ, i₁ κ with
        | some a₀, some a₁ => ProbComp.eval (P.serverQuery κ (if bit then a₁ else a₀))
        | _, _ => PMF.pure [] := by
    funext κ
    cases h₀ : i₀ κ <;> cases h₁ : i₁ κ <;> cases bit <;>
      simp only [hopParam, h₀, h₁, encSilentOption_none, map_shiftByParam_nil, shiftByParam_some,
        hquery]
  have h0 := hop false
  have h1 := (hop true).symm
  rw [hunif, hreal] at h0
  rw [hunif, hreal] at h1
  convert h0.trans h1 using 2 with κ κ <;> cases i₀ κ <;> cases i₁ κ <;> rfl

end SingleServerCPIRFamily

/-- Under `NonuniformDecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))` and polynomially
bounded dimensions `n, w, s`, `lweBlockFamily` is nonuniformly private for binary-encoded flat
indices `encFinNat (s κ ^ 2)`. -/
theorem nonuniformDecisionLWE_isNonuniformPrivate_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hLWE : NonuniformDecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : PolynomiallyBounded n) (hw : PolynomiallyBounded w) (hs : PolynomiallyBounded s) :
    (lweBlockFamily n w η s B).IsNonuniformPrivate fun κ => encFinNat (s κ ^ 2) :=
  SingleServerCPIRFamily.nonuniformDecisionLWE_isNonuniformPrivate
    (colOf := fun κ (i : Fin (s κ ^ 2)) => i.val % s κ) hLWE hn hs hw
    (eval_serverQuery_lweBlockFamily n w η s B)

end Cslib.Crypto.Protocols.PIR.Computational
