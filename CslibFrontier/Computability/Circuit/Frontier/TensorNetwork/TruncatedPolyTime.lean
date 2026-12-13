/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Truncated
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DescribedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.EntryContraction
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FastContractionPolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FastContractionSchedule
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction of truncation order `ℓ` as a native machine

The reduction of `CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/Truncated.lean`
(`Cslib.Circuits.Frontier.DescribedNetwork.interpContract`) contracts specialized networks over
`A_P = (ℤ / 2 ^ P)[U] / (f)` and interpolates. This file runs it as one native machine around any
native certificate of the contraction over `A_P` (`engineCertificate`), with the precision `P` and
the truncation order `ℓ` in unary.

**Polynomial-time steps.** Specializing a network at a point (`DescribedNetwork.specNet_polyTime`),
the binary-digit points (`DescribedNetwork.digitPoints_polyTime`), the inputs of the contractions
(`coreInput_polyTime`) and reading the truncated contraction off the interpolant
(`interpRecover_polyTime`, `engineRecover_polyTime`) are polynomial-time.

**The loop.** The machine visits the digit points with the binary-index fold
`Cslib.GenericRAM.IndexFold`, keeping the index, the input and the values so far; each round
calls the given certificate once (`engineStep`, `engineStepCertificate`, `run_engineStep`). Then it
interpolates (`engineRecover`).

**Direct summation.** A native certificate of the entries gives one of the specialized entries
(`specEntryCertificate`: the entry, then Horner's rule), hence direct summation over `A_P` of a
specialized network (`directCoreCertificate`). Through the reduction at the modulus
`FastContraction.modulus n` for `n = (ℓ - 1) k + 1` points, which has enough residues
(`le_two_pow_length_modulus`), this computes the truncated contraction on every input
(`truncDirectCertificate`). Its cost is that of direct summation.

The time and space of the loop are bounded in
`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/TruncatedResources.lean`. With the
contraction of Theorem D.1 at `ℓ = 1` over `A_P` in place of direct summation, that bound gives
Theorem D.1 at truncation order `ℓ` (#1538).

## Main definitions

* `Cslib.Circuits.Frontier.encSpecDesc`, `Cslib.Circuits.Frontier.encTrunc`,
  `Cslib.Circuits.Frontier.encCore`, `Cslib.Circuits.Frontier.encEngine`,
  `Cslib.Circuits.Frontier.encEngineState`: encodings.
* `Cslib.Circuits.Frontier.specEntryCertificate`: the native evaluator of specialized entries.
* `Cslib.Circuits.Frontier.engineCertificate`: the reduction around a contraction over `A_P`.
* `Cslib.Circuits.Frontier.directCoreCertificate`: direct summation over `A_P`.
* `Cslib.Circuits.Frontier.truncDirectCertificate`: the truncated contraction by direct summation.

## Main results

* `Cslib.Circuits.Frontier.DescribedNetwork.specNet_polyTime`,
  `Cslib.Circuits.Frontier.interpRecover_polyTime`: polynomial-time steps.
* `Cslib.Circuits.Frontier.run_engineStep`, `Cslib.Circuits.Frontier.interpContract_eq_run`: the
  loop computes the reduction.
* `Cslib.Circuits.Frontier.interpContract_direct_eq`: direct summation through the reduction is
  the truncated contraction.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem D.1 (p. 53).
-/

public section

namespace Cslib.Circuits.Frontier

open Turing.MultiTapeTM Cslib.GenericRAM GaloisRingArith

variable {T : Type}

/-- The encoding of the data `(P, ℓ, fl, ζ)` of a specialization: `P` and `ℓ` in unary, the
coefficients of the modulus and the point in binary. -/
abbrev encSpecData : ℕ × ℕ × List ℕ × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd (encList encNat) (encList encNat)))

/-- The encoding of a specialized descriptor: the original descriptor (`encT`), precision `P` and
truncation order `ℓ` in unary, modulus coefficients `fl` and specialization point `ζ` as lists of
binary naturals, in declaration order (all fields except `point` framed). -/
enc_structure encSpecDesc (encT : T ↪ List Bool) : SpecDesc T where
  desc : encT,
  prec : encUnary,
  order : encUnary,
  modulus : (encList encNat),
  point : (encList encNat)

variable {encT : T ↪ List Bool}

/-- The first `ℓ` coefficients as constant coefficient lists, from `ℓ` in unary. -/
@[fun_prop] theorem constCoeffs_polyTime :
    ComputableInPolyTime (fun q : ℕ × List ℕ => constCoeffs q.1 q.2)
      (encProd encUnary (encList encNat)) encPoly := by
  polytime [constCoeffs]

/-- **Horner's rule on the first `ℓ` coefficients**, from the data of a specialization and a
coefficient list, with `P` and `ℓ` in unary. -/
theorem horner_polyTime :
    ComputableInPolyTime
      (fun (((P, ℓ, fl, ζ), c) : (ℕ × ℕ × List ℕ × List ℕ) × List ℕ) =>
        peval P fl (constCoeffs ℓ c) ζ)
      (encProd encSpecData (encList encNat)) (encList encNat) := by
  polytime

variable (entry : T → List Bool → List ℕ)

/-- **The native evaluator of specialized entries**, from a native certificate of the entries:
evaluate the original entry, then apply Horner's rule in `A_P`. -/
@[expose] noncomputable def specEntryCertificate
    (ce : NativeCertificate (fun q : T × List Bool => entry q.1 q.2) (encProd encT encBits)
      (encList encNat)) :
    NativeCertificate (fun q : SpecDesc T × List Bool => specEntry entry q.1 q.2)
      (encProd (encSpecDesc encT) encBits) (encList encNat) :=
  ((NativeCertificate.ofPolyTime horner_polyTime).comp
    ((NativeCertificate.ofPolyTime
        ((encSpecDesc_prec_polyTime encT (ComputableInPolyTime.fst _ _)).prod
          ((encSpecDesc_order_polyTime encT (ComputableInPolyTime.fst _ _)).prod
            ((encSpecDesc_modulus_polyTime encT (ComputableInPolyTime.fst _ _)).prod
              (encSpecDesc_point_polyTime encT (ComputableInPolyTime.fst _ _)))))).prod
      (ce.comp (NativeCertificate.ofPolyTime
        ((encSpecDesc_desc_polyTime encT (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))))).congr
    fun _ => rfl

namespace DescribedNetwork

attribute [local fun_prop] FastContraction.digits_polyTime

/-- **Specializing is polynomial-time**: from the data `(P, ℓ, fl, ζ)` and the network to the
specialized network. -/
theorem specNet_polyTime :
    ComputableInPolyTime
      (fun (((P, ℓ, fl, ζ), G) : (ℕ × ℕ × List ℕ × List ℕ) × DescribedNetwork T) =>
        specNet P ℓ fl ζ G)
      (encProd encSpecData (encDescribed encT)) (encDescribed (encSpecDesc encT)) := by
  have h : ComputableInPolyTime
      (fun (((P, ℓ, fl, ζ), G) : (ℕ × ℕ × List ℕ × List ℕ) × DescribedNetwork T) =>
        (G.numEdges, G.vertices.map fun v => (v.1, (⟨v.2, P, ℓ, fl, ζ⟩ : SpecDesc T))))
      (encProd encSpecData (encDescribed encT))
      (encProd encUnary (encList (encProd (encList encNat) (encSpecDesc encT)))) := by
    polytime
  exact h.of_enc_eq fun _ => rfl

/-- **The binary-digit points are polynomial-time**, from the number of coordinates and the
number of points in unary. -/
@[fun_prop] theorem digitPoints_polyTime :
    ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.2).map (FastContraction.digits q.1))
      (encProd encUnary encUnary) encElems := by
  polytime

end DescribedNetwork

/-- **Reading off the interpolant is polynomial-time**, with `P` and `ℓ` in unary. -/
@[fun_prop] theorem interpRecover_polyTime :
    ComputableInPolyTime
      (fun ((P, ℓ, fl, pts, ys) : ℕ × ℕ × List ℕ × List (List ℕ) × List (List ℕ)) =>
        interpRecover P ℓ fl pts ys)
      (encProd encUnary (encProd encUnary (encProd (encList encNat) (encProd encElems encElems))))
      (encList encNat) := by
  polytime [interpRecover]

/-! ### The reduction as a streaming loop -/

/-- The encoding of an input `(P, ℓ, r, G)` of the truncated contraction: `P` and `ℓ` in unary,
`r` in binary, then the network. -/
abbrev encTrunc (encT : T ↪ List Bool) : ℕ × ℕ × ℕ × DescribedNetwork T ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat (DescribedNetwork.encDescribed encT)))

/-- The encoding of an input `(P, fl, r, G')` of a contraction over `A_P` of specialized
networks: `P` in unary, the modulus, `r` in binary, then the specialized network. -/
abbrev encCore (encT : T ↪ List Bool) :
    ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc T) ↪ List Bool :=
  encProd encUnary (encProd (encList encNat)
    (encProd encNat (DescribedNetwork.encDescribed (encSpecDesc encT))))

/-- The input of the reduction: the modulus and the input `(P, ℓ, r, G)`. -/
abbrev encEngine (encT : T ↪ List Bool) : List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T ↪ List Bool :=
  encProd (encList encNat) (encTrunc encT)

/-- The state `(k, (y, ys))` of the loop of the reduction: the index `k` in binary, framed, the
input `y` of the reduction (`encEngine`), framed, then the values `ys` so far, each framed, an
element of `A_P` as its coefficient list of framed binary numbers. The last component is the
layout of `encElems` but is spelled `encList (encList encNat)` so that the `omega` steps of
`TruncatedResources` see the expected encoding constructors after simplifying `encEngineState`. -/
abbrev encEngineState (encT : T ↪ List Bool) :
    ℕ × ((List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ)) ↪ List Bool :=
  encProd encNat (encProd (encEngine encT) (encList (encList encNat)))

/-- The input `(P, fl, r, G')` of the contraction at the `k`-th digit point, for a modulus `fl` and
an input `(P, ℓ, r, G)`: `G'` is `G` specialized at that point. -/
@[expose] def coreInput :
    List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T → ℕ → ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc T)
  | (fl, P, ℓ, r, G), k =>
    (P, fl, r, DescribedNetwork.specNet P ℓ fl (FastContraction.digits fl.length k) G)

variable (core : ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc T) → List ℕ)

/-- **One round of the reduction** at the index `k`, for the modulus and input `y` and the values
`ys` so far: append the contraction at the `k`-th digit point. -/
@[expose] def engineStep :
    ℕ × ((List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ)) →
      (List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ)
  | (k, (y, ys)) => (y, ys ++ [core (coreInput y k)])

/-- After `j` rounds, the values are the contractions at the first `j` digit points. -/
theorem run_engineStep (y : List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) (j : ℕ) :
    IndexFold.run (engineStep core) j (y, []) =
      (j, (y, (List.range j).map fun k => core (coreInput y k))) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [IndexFold.run_succ, ih, IndexFold.step, engineStep, List.range_succ]

/-- **Recovery from a final state** `(k, ((fl, P, ℓ, r, G), ys))` of the loop: read the truncated
contraction off the interpolant of the values `ys` at the digit points. -/
@[expose] def engineRecover :
    ℕ × ((List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ)) → List ℕ
  | (_, ((fl, P, ℓ, _, G), ys)) =>
    interpRecover P ℓ fl
      ((List.range (DescribedNetwork.pointCount ℓ G)).map (FastContraction.digits fl.length)) ys

/-- **The reduction is the streaming loop followed by recovery.** -/
theorem interpContract_eq_run (fl : List ℕ) (P ℓ r : ℕ) (G : DescribedNetwork T) :
    DescribedNetwork.interpContract core fl P ℓ r G =
      engineRecover (IndexFold.run (engineStep core) (DescribedNetwork.pointCount ℓ G)
        ((fl, P, ℓ, r, G), [])) := by
  rw [run_engineStep, DescribedNetwork.interpContract, List.map_map]
  rfl

/-- The binary digits are polynomial-time from the number in binary. -/
@[local fun_prop] theorem digits_polyTime_binary :
    ComputableInPolyTime (fun q : ℕ × ℕ => FastContraction.digits q.1 q.2)
      (encProd encUnary encNat) (encList encNat) := by
  polytime [FastContraction.digits]

/-- The number of points is polynomial-time, in unary. -/
theorem pointCount_polyTime :
    ComputableInPolyTime (fun ((_, _, ℓ, _, G) : List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) =>
      DescribedNetwork.pointCount ℓ G) (encEngine encT) encUnary := by
  polytime [DescribedNetwork.pointCount]

/-- The input of the contraction at a binary index is polynomial-time. -/
theorem coreInput_polyTime :
    ComputableInPolyTime
      (fun ((k, (y, _)) : ℕ × ((List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ))) =>
        coreInput y k)
      (encEngineState encT) (encCore encT) := by
  have : ComputableInPolyTime
      (fun x : ℕ × ((List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ)) =>
        DescribedNetwork.specNet x.2.1.2.1 x.2.1.2.2.1 x.2.1.1
          (FastContraction.digits x.2.1.1.length x.1) x.2.1.2.2.2.2)
      (encEngineState encT) (DescribedNetwork.encDescribed (encSpecDesc encT)) :=
    DescribedNetwork.specNet_polyTime.comp
      (g := fun x : ℕ × ((List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) × List (List ℕ)) =>
        ((x.2.1.2.1, x.2.1.2.2.1, x.2.1.1, FastContraction.digits x.2.1.1.length x.1),
          x.2.1.2.2.2.2)) (by polytime)
  dsimp only [coreInput]
  polytime

/-- The certificate of one round, from a certificate of the contraction over `A_P`. -/
@[expose] noncomputable def engineStepCertificate
    (cc : NativeCertificate core (encCore encT) (encList encNat)) :
    NativeCertificate (engineStep core) (encEngineState encT)
      (encProd (encEngine encT) (encList (encList encNat))) :=
  (NativeCertificate.ofPolyTime (ComputableInPolyTime.snd _ _).fst').prod
    ((NativeCertificate.ofPolyTime (ComputableInPolyTime.snoc (encList encNat))).comp
      ((NativeCertificate.ofPolyTime (ComputableInPolyTime.snd _ _).snd').prod
        (cc.comp (NativeCertificate.ofPolyTime coreInput_polyTime))))

/-- Recovery from the final state of the loop is polynomial-time. -/
theorem engineRecover_polyTime :
    ComputableInPolyTime (engineRecover (T := T))
      (encEngineState encT) (encList encNat) := by
  polytime [engineRecover, DescribedNetwork.pointCount]

/-- **The reduction as one native machine**, from a native certificate of the contraction over
`A_P` of specialized networks: the streaming loop over the digit points, keeping only the binary
index, the input and the values so far, then recovery. On input `(fl, (P, ℓ, r, G))` it computes
`interpContract core fl P ℓ r G`. -/
@[expose] noncomputable def engineCertificate
    (cc : NativeCertificate core (encCore encT) (encList encNat)) :
    NativeCertificate (fun ((fl, P, ℓ, r, G) : List ℕ × ℕ × ℕ × ℕ × DescribedNetwork T) =>
        DescribedNetwork.interpContract core fl P ℓ r G)
      (encEngine encT) (encList encNat) :=
  ((NativeCertificate.ofPolyTime engineRecover_polyTime).comp
    (IndexFold.certificate
      (NativeCertificate.ofPolyTime (ComputableInPolyTime.unary_to_binary.comp pointCount_polyTime))
      (NativeCertificate.ofPolyTime
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [])))
      (engineStepCertificate core cc))).congr fun ⟨fl, P, ℓ, r, G⟩ => by
    simp only [Function.comp_apply]
    rw [interpContract_eq_run]

/-! ### Direct summation as the contraction over `A_P` -/

/-- **Direct summation over a specialized network**, as a contraction over `A_P` with the input
`(P, fl, r, G')`, from a native certificate of the entries. -/
@[expose] noncomputable def directCoreCertificate
    (ce : NativeCertificate (fun q : T × List Bool => entry q.1 q.2) (encProd encT encBits)
      (encList encNat)) :
    NativeCertificate
      (fun ((P, fl, _, G') : ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc T)) =>
        DescribedNetwork.sumValue SumOps.galois (specEntry entry) (P, fl) G')
      (encCore encT) (encList encNat) :=
  EntryContraction.directCore (specEntry entry) (specEntryCertificate entry ce)

/-- `n ≤ 2 ^ deg f` for the modulus `FastContraction.modulus n`: it has enough residues for `n`
points. -/
theorem le_two_pow_length_modulus (n : ℕ) : n ≤ 2 ^ (FastContraction.modulus n).length := by
  have h4 := FastContraction.four_mul_log_le_length_modulus n
  have hlt := Nat.lt_pow_succ_log_self one_lt_two n
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | hpos
  · exact (show n ≤ 1 by simpa [h0] using hlt).trans Nat.one_le_two_pow
  · exact hlt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

attribute [local fun_prop] FastContraction.modulus_polyTime

/-- Choosing the modulus `FastContraction.modulus n` for `n = (ℓ - 1) k + 1` points is
polynomial-time. -/
theorem modulusChoice_polyTime :
    ComputableInPolyTime
      (fun ((P, ℓ, r, G) : ℕ × ℕ × ℕ × DescribedNetwork T) =>
        (FastContraction.modulus (DescribedNetwork.pointCount ℓ G), (P, ℓ, r, G)))
      (encTrunc encT) (encEngine encT) := by
  polytime [DescribedNetwork.pointCount]

/-- **Direct summation through the reduction computes the truncated contraction**, at the modulus
`FastContraction.modulus n` for `n = (ℓ - 1) k + 1` points. -/
theorem interpContract_direct_eq (P ℓ r : ℕ) (G : DescribedNetwork T) :
    DescribedNetwork.interpContract
        (fun ((P, fl, _, G') : ℕ × List ℕ × ℕ × DescribedNetwork (SpecDesc T)) =>
          DescribedNetwork.sumValue SumOps.galois (specEntry entry) (P, fl) G')
        (FastContraction.modulus (DescribedNetwork.pointCount ℓ G)) P ℓ r G =
      G.truncContraction entry P ℓ :=
  DescribedNetwork.interpContract_eq (entry := entry)
    (FastContraction.irreducible_modulus (DescribedNetwork.pointCount ℓ G)) G
    (le_two_pow_length_modulus _) fun _ _ => DescribedNetwork.val_sumValue_galois (specEntry entry)
      (P, FastContraction.modulus (DescribedNetwork.pointCount ℓ G)) _

/-- **The truncated contraction by direct summation**, as one native machine on every input
`(P, ℓ, r, G)`: the reduction with direct summation over `A_P` at the modulus
`FastContraction.modulus n`, for `n = (ℓ - 1) k + 1` points. It is correct everywhere; its cost is
that of direct summation, exponential in the number of edges. -/
@[expose] noncomputable def truncDirectCertificate
    (ce : NativeCertificate (fun q : T × List Bool => entry q.1 q.2) (encProd encT encBits)
      (encList encNat)) :
    NativeCertificate
      (fun ((P, ℓ, _, G) : ℕ × ℕ × ℕ × DescribedNetwork T) => G.truncContraction entry P ℓ)
      (encTrunc encT) (encList encNat) :=
  ((engineCertificate _ (directCoreCertificate entry ce)).comp
    (NativeCertificate.ofPolyTime modulusChoice_polyTime)).congr fun ⟨P, ℓ, r, G⟩ =>
      interpContract_direct_eq entry P ℓ r G

end Cslib.Circuits.Frontier
