/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Interactive.GKR.MatrixPower
public import CslibFrontier.Computability.Interactive.GKR.Uniform
import CslibFrontier.Computability.Interactive.GKR.WordRounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# A word verifier for repeated squaring

This file runs the repeated-squaring protocol `MatrixPower.protocol` as a native word-level
verifier over the prime field `ZMod p`, for a family of `2 ^ m × 2 ^ m` natural-number matrices
`M ι` (`MatrixPower.Family`). An instance `(ι, u₀, v₀)` (`MatrixPower.Instance`) asks whether the
entry `(u₀, v₀)` of `M ι ^ 2 ^ t` equals `1`, where `t` is the number of squarings of the family.

The verifier (`MatrixPower.wordVerifier`) selects the prime
`p = bertrandPrime (16 * m * t + 4)`, draws every field challenge with fair coins, and at each of
the `t` levels runs `m` native sumcheck rounds (`sumcheckStep`) followed by a line test
(`MatrixPower.lineExec`). Its only access to the matrix is one call to the family's evaluator of
the multilinear extension of `M ι` modulo `p` at the final point.

* **Exact simulation.** For the selected prime `p`, the word verifier is the word-level
  compilation of the interactive verifier of `MatrixPower.protocol` with fair-coin challenge
  samplers.
* **Soundness.** Against every stateful word prover `Cslib.Complexity.Prover Unit`, a claim that
  fails modulo `p` is accepted with probability at most `(4 * m * t + 1) / p`: `4 * m * t / p`
  from the algebraic protocol and `1 / p` from fair-coin sampling
  (`MatrixPower.acceptProb_wordVerifier_le`). For matrices whose rows sum to at most `1`, such as
  deterministic transition matrices, this gives soundness `1 / 4` for the entry claim
  (`MatrixPower.acceptProb_wordVerifier_le_quarter`).
* **Completeness.** A computationally unbounded honest prover is accepted with probability `1` on
  every true claim (`MatrixPower.exists_acceptProb_wordVerifier_eq_one`).
* **Verifier clock.** When the number of address bits and the number of squarings are computable
  in unary and the evaluator is polynomial-time, the verifier is strict oracle-polynomial-time
  (`MatrixPower.isOraclePPTOn_wordVerifier`). Together with soundness and completeness this gives
  an interactive proof (`MatrixPower.isInteractiveProof_wordVerifier`) and `IP` membership
  (`MatrixPower.mem_IP`) for entry claims of powers of matrices with row sums at most `1`.

A time-bounded honest prover is not addressed here; the honest prover above is the compiled
interactive prover of `MatrixPower.protocol`.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.Family`, `Cslib.Interactive.GKR.MatrixPower.Instance`,
  `Cslib.Interactive.GKR.MatrixPower.Instance.Holds`: matrix families with a modular evaluator of
  their multilinear extensions, entry instances, and the entry claim.
* `Cslib.Interactive.GKR.MatrixPower.Family.IsPolyTime`: efficiency of a family.
* `Cslib.Interactive.GKR.MatrixPower.modulus`, `Cslib.Interactive.GKR.MatrixPower.wordVerifier`:
  the selected prime and the word verifier.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_le`,
  `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_le_quarter`: soundness.
* `Cslib.Interactive.GKR.MatrixPower.exists_acceptProb_wordVerifier_eq_one`: perfect completeness.
* `Cslib.Interactive.GKR.MatrixPower.isOraclePPTOn_wordVerifier`: the verifier clock.
* `Cslib.Interactive.GKR.MatrixPower.isInteractiveProof_wordVerifier`,
  `Cslib.Interactive.GKR.MatrixPower.mem_IP`: interactive proof and `IP` membership.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Section 4 (locator not re-verified against primary PDF)
-/

public section

namespace Cslib.Interactive.GKR.MatrixPower

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec
open Sumcheck (WordState encWordState)
open Polynomial (evalCoeffListMod)
open scoped ENNReal

/-! ### Families, instances and the word verifier -/

/-- A family of `2 ^ m × 2 ^ m` natural-number matrices indexed by `I`, with a number of squarings
and an evaluator of the multilinear extension of each matrix modulo a prime. -/
structure Family (I : Type) where
  /-- The number `m` of address bits of rows and columns. -/
  dim : I → ℕ
  /-- The number `t` of squarings: claims are about entries of `matrix ι ^ 2 ^ t`. -/
  steps : I → ℕ
  /-- The base matrix. -/
  matrix : (ι : I) → Matrix (Fin (dim ι) → Bool) (Fin (dim ι) → Bool) ℕ
  /-- The value of the multilinear extension modulo `p` at the point given by `dim + dim`
  residues. -/
  evalBase : I → ℕ → List ℕ → ℕ
  /-- The evaluator is correct modulo every prime. -/
  evalBase_spec : ∀ ι p, p.Prime → ∀ pt : List ℕ,
    ((evalBase ι p pt : ℕ) : ZMod p) = eval (vecOfList p (dim ι + dim ι) pt)
      (multilinearExtension (table ((matrix ι).map (Nat.cast : ℕ → ZMod p))))

/-- An entry claim: a family index and the row and column addresses as bit words. -/
structure Instance (I : Type) where
  /-- The family index. -/
  index : I
  /-- The row address. -/
  row : List Bool
  /-- The column address. -/
  col : List Bool

/-- Framed encoding of an entry claim. -/
enc_structure encInstance (I : Type) (encI : I ↪ List Bool) : Instance I where
  index : encI,
  row : encBits,
  col : encBits

/-- Efficiency of a family under an index encoding: the numbers of address bits and of squarings
are polynomial-time computable in unary, and the evaluator of the multilinear extension is
polynomial-time on the index, the binary modulus and the point. -/
structure Family.IsPolyTime {I : Type} (F : Family I) (encI : I ↪ List Bool) : Prop where
  /-- The number of address bits is polynomial-time computable in unary. -/
  dim : ComputableInPolyTime F.dim encI encUnary
  /-- The number of squarings is polynomial-time computable in unary. -/
  steps : ComputableInPolyTime F.steps encI encUnary
  /-- The evaluator is polynomial-time. -/
  evalBase : ComputableInPolyTime (fun q : I × ℕ × List ℕ => F.evalBase q.1 q.2.1 q.2.2)
    (encProd encI (encProd encNat encNatList)) encNat

variable {I : Type}

/-- The claim of `a`: the row and column words have length `dim`, and the entry of
`matrix ^ 2 ^ steps` at these addresses is `1`. -/
@[expose] def Instance.Holds (F : Family I) (a : Instance I) : Prop :=
  a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index ∧
    (F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) = 1

/-- The prime field size `bertrandPrime (16 * m * t + 4)`, larger than `16 * m * t + 4`. -/
@[expose] def modulus (F : Family I) (ι : I) : ℕ :=
  bertrandPrime (16 * F.dim ι * F.steps ι + 4)

/-- The selected modulus is a prime larger than `16 * m * t + 4`. -/
theorem modulus_spec (F : Family I) (ι : I) :
    (modulus F ι).Prime ∧ 16 * F.dim ι * F.steps ι + 4 < modulus F ι :=
  ⟨(bertrandPrime_spec (by omega)).1, (bertrandPrime_spec (by omega)).2.1⟩

/-- The verifier's state between levels: the claimed point as residues, the claimed value and the
accumulated check bit. -/
private structure PointState where
  /-- The claimed point, as `m + m` residues. -/
  point : List ℕ
  /-- The claimed value of the multilinear extension at `point`. -/
  value : ℕ
  /-- Whether every check so far has passed. -/
  ok : Bool

/-- Framed encoding of a verifier state. -/
private enc_structure encPointState : PointState where
  point : encNatList,
  value : encNat,
  ok : encBool

/-- The line test of one level after the sumcheck rounds ended in `sc`: read the restriction `q`
of the multilinear extension to the line from `(u, z*)` to `(z*, v)`, send a field challenge `t`
drawn with `cw` fair coins, check `q 0 * q 1` against the last sumcheck claim, and keep the claim
at `ℓ(t)`. -/
private noncomputable def lineExec (p cw m : ℕ) (st : PointState) (sc : WordState) :
    FunctionOracleComp Unit PointState := do
  let raw ← List.take (polyLimit p (m + m)) <$> ProbOracleComp.query ((), [])
  let t ← ProbOracleComp.sample (sampleModNat cw p)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat t)
  let rs := decodeResidues p (m + m) raw
  pure ⟨lineMod p (m + m) (st.point.take m ++ sc.challenges)
      (sc.challenges ++ (st.point.drop m).take m) t,
    evalCoeffListMod p t rs,
    sc.ok && decide (evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p = sc.claim % p)⟩

/-- One level: `m` native sumcheck rounds from the claimed value, then the line test. -/
private noncomputable def levelExec (p cw m : ℕ) (st : PointState) :
    FunctionOracleComp Unit PointState :=
  OracleComp.iterate m (sumcheckStep p cw) ⟨[], st.value, st.ok⟩ >>= lineExec p cw m st

/-- The number of field challenges, `m + 1` per level. -/
private def challengeCount (F : Family I) (ι : I) : ℕ := F.steps ι * (F.dim ι + 1)

/-- The initial verifier state: the Boolean point `(u₀, v₀)` with claimed value `1`. -/
private def startState (a : Instance I) : PointState :=
  ⟨(a.row ++ a.col).map Bool.toNat, 1, true⟩

/-- **The word verifier** for the entry claim of `a`: check the address lengths, run the `t`
levels over `ZMod (modulus F a.index)` and finish with one evaluation of the base matrix. -/
noncomputable def wordVerifier (F : Family I) (a : Instance I) : FunctionOracleComp Unit Bool :=
  let p := modulus F a.index
  if decide (a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index) then
    (fun final : PointState =>
      final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)) <$>
      OracleComp.iterate (F.steps a.index)
        (levelExec p (coinBits p (challengeCount F a.index)) (F.dim a.index)) (startState a)
  else pure false

private theorem levelExec_bounds {p cw m : ℕ} (hp : 0 < p) (st next : PointState)
    (h : next ∈ OracleComp.support (levelExec p cw m st)) :
    next.point.length = m + m ∧ (∀ v ∈ next.point, (encNat v).length ≤ (encNat p).length) ∧
      (encNat next.value).length ≤ (encNat p).length + 1 := by
  unfold levelExec at h
  supp_cases h with ⟨sc, -, hline⟩
  unfold lineExec at hline
  supp_cases hline
  refine ⟨length_lineMod .., fun v hv => ?_, evalCoeffListMod_size_le⟩
  simpa only [encNat_apply, Nat.size_eq_bits_len] using
    Nat.size_le_size (mem_lineMod_lt hp _ _ _ v hv).le


/-! ### Exact simulation -/

section Simulation

variable {p : ℕ} [Fact p.Prime]

/-- Word codecs of one level. -/
private noncomputable def stepCodecs (p : ℕ) [Fact p.Prime] (m : ℕ) :
    RoundCodecs (stepSpec (ZMod p) m) :=
  roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m) (sumcheckCodecs p m)
    (polyProverCodec p (m + m), fieldChallengeCodec p, ())

/-- Fair-coin challenge samplers of one level. -/
private noncomputable def stepSamplers (p cw : ℕ) [Fact p.Prime] (m : ℕ) :
    PerChallenge ProbComp (stepSpec (ZMod p) m) :=
  PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
    (Sumcheck.roundSpec (ZMod p)) (sumcheckSamplersApprox p cw m)
    (Nat.cast <$> sampleModNat cw p, ())

/-- Word codecs of `t` levels. -/
private noncomputable def protocolCodecs (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (t : ℕ) → RoundCodecs (protocolSpec (ZMod p) m t)
  | 0 => ()
  | t + 1 => roundCodecsAppend (stepSpec (ZMod p) m) (stepCodecs p m) (protocolCodecs p m t)

/-- Fair-coin challenge samplers of `t` levels. -/
private noncomputable def protocolSamplers (p cw : ℕ) [Fact p.Prime] (m : ℕ) :
    (t : ℕ) → PerChallenge ProbComp (protocolSpec (ZMod p) m t)
  | 0 => ()
  | t + 1 => PerChallenge.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
      (stepSamplers p cw m) (protocolSamplers p cw m t)

/-- The claim carried by a verifier state that has passed all checks. -/
private def PointState.toClaim? (p m : ℕ) (st : PointState) : Option (LevelClaim (ZMod p) m) :=
  if st.ok then some (.ofPoint (vecOfList p (m + m) st.point) (st.value : ZMod p)) else none

omit [Fact p.Prime] in
private theorem vecOfList_append {k l : ℕ} {xs : List ℕ} (hxs : xs.length = k) (ys : List ℕ) :
    vecOfList p (k + l) (xs ++ ys) = Fin.append (vecOfList p k xs) (vecOfList p l ys) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [vecOfList, Fin.append_left, Fin.val_castAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show (j : ℕ) < xs.length by omega)]
  · simp only [vecOfList, Fin.append_right, Fin.val_natAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (show xs.length ≤ k + (j : ℕ) by omega), hxs,
      Nat.add_sub_cancel_left]

private theorem runWith_lineExec_eq {m : ℕ} (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (cw : ℕ) (st : PointState) (hpt : st.point.length = m + m) (sc : WordState)
    (hsc : sc.challenges.length = m) {State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (lineExec p cw m st sc) s).map
        (Prod.map (PointState.toClaim? p m) id) =
      ProbOracleComp.runWith respond
        (runWordState (lineStep N).verifier
          (polyProverCodec p (m + m), fieldChallengeCodec p, ())
          (Nat.cast <$> sampleModNat cw p, ())
          ((toSumcheckClaim? p m sc).map fun c =>
            (⟨vecOfList p (m + m) st.point, c⟩ : LevelEnd (ZMod p) m))) s := by
  simp only [lineExec, runWordState, runWordRounds, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.map_bind, PMF.bind_map, ProbOracleComp.runWith_pure, Function.comp_def,
    Prod.map]
  congr 1 with ⟨raw, s₁⟩ : 1
  simp only [fieldChallengeCodec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [val_natCast_of_mem_sampleModNat (Nat.Prime.pos Fact.out) ht]
  congr 1 with ⟨_, s₂⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  by_cases hok : sc.ok
  · simp only [hok, ↓reduceIte, Option.map_some, Option.bind_some]
    rw [lineStep_outputOn]
    set word := raw.take (polyLimit p (m + m)) with hword
    set rs := decodeResidues p (m + m) word with hrs
    set q : Polynomial (ZMod p) := decodePoly p (m + m) word with hq
    set xEnd : LevelEnd (ZMod p) m :=
      ⟨vecOfList p (m + m) st.point, ⟨vecOfList p m sc.challenges, (sc.claim : ZMod p)⟩⟩ with hx
    have hl : xEnd.left = vecOfList p (m + m) (st.point.take m ++ sc.challenges) := by
      rw [vecOfList_append (by simp [hpt]), vecOfList_take_castAdd]
    have hr : xEnd.right = vecOfList p (m + m) (sc.challenges ++ (st.point.drop m).take m) := by
      rw [vecOfList_append hsc, vecOfList_drop_natAdd]
    have hq0 : q.eval 0 = ((evalCoeffListMod p 0 rs : ℕ) : ZMod p) := by
      simpa using eval_decodePoly (p := p) (m + m) word 0
    have hq1 : q.eval 1 = ((evalCoeffListMod p 1 rs : ℕ) : ZMod p) := by
      simpa using eval_decodePoly (p := p) (m + m) word 1
    have hacc : lineAccepts xEnd q ↔
        evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p = sc.claim % p := by
      rw [lineAccepts, and_iff_right (natDegree_decodePoly_le (m + m) word), hq0, hq1,
        ← Nat.cast_mul, ← ZMod.natCast_eq_natCast_iff', eq_comm]
    let E := evalCoeffListMod p 0 (decodeResidues p (m + m) (raw.take (polyLimit p (m + m)))) *
      evalCoeffListMod p 1 (decodeResidues p (m + m) (raw.take (polyLimit p (m + m)))) % p
    by_cases hline : evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p = sc.claim % p
    · have hE : E = sc.claim % p := hline
      rw [ite_eq_left (hacc.mpr hline)]
      simp only [PointState.toClaim?, Bool.true_and, lineClaim]
      rw [ite_eq_left (decide_eq_true hE), vecOfList_lineMod, ← hl, ← hr,
        ← eval_decodePoly (m + m) _ t]
    · have hE : ¬ E = sc.claim % p := hline
      rw [ite_eq_right (fun h => hline (hacc.mp h))]
      simp only [PointState.toClaim?, Bool.true_and]
      rw [ite_eq_right (by simpa only [decide_eq_true_eq] using hE)]
  · simp [hok, PointState.toClaim?]

private theorem runWith_levelExec_eq {m : ℕ} (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (cw : ℕ) (st : PointState) (hpt : st.point.length = m + m) {State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (levelExec p cw m st) s).map
        (Prod.map (PointState.toClaim? p m) id) =
      ProbOracleComp.runWith respond
        (runWordState (step N).verifier (stepCodecs p m) (stepSamplers p cw m)
          (PointState.toClaim? p m st)) s := by
  let z := vecOfList p (m + m) st.point
  let sc₀ : WordState := ⟨[], st.value, st.ok⟩
  have hStepV : (step N).verifier = (sumcheckStage N).verifier.append (lineStep N).verifier := rfl
  rw [hStepV, stepCodecs, stepSamplers, runWordState_append]
  have hStart : PointState.toClaim? p m st = (toSumcheckClaim? p 0 sc₀).map (Sigma.mk z) := by
    have hel : Fin.elim0 = vecOfList p 0 [] := funext fun j => j.elim0
    by_cases hok : st.ok <;> simp [PointState.toClaim?, toSumcheckClaim?, sc₀, hok, z, hel]
  have hStage := runWith_sumcheckStage_eq (coinWidth := cw) (summandAt N) z sc₀ rfl m respond s
  rw [← hStart] at hStage
  unfold levelExec
  simpa only [Prod.map_id, PMF.map_id] using
    runWith_map_bind_eq respond
      (OracleComp.iterate m (sumcheckStep p cw) sc₀)
      (runWordState (sumcheckStage N).verifier (sumcheckCodecs p m)
        (sumcheckSamplersApprox p cw m) (PointState.toClaim? p m st))
      (fun sc => (toSumcheckClaim? p m sc).map (Sigma.mk z))
      (lineExec p cw m st)
      (runWordState (lineStep N).verifier (polyProverCodec p (m + m), fieldChallengeCodec p, ())
        (Nat.cast <$> sampleModNat cw p, ()))
      (PointState.toClaim? p m) id s hStage
      fun sc hsc s' => by
        simpa only [PMF.map_id, Prod.map_id] using
          runWith_lineExec_eq N cw st hpt sc
            (length_challenges_of_mem_iterate_sumcheckStep sc₀ rfl sc hsc) respond s'

/-- The verdict of the input step for `M` on a final verifier state. -/
private noncomputable def PointState.verdict? {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (st : PointState) : Option Unit :=
  (st.toClaim? p m).bind fun y => (inputStep M).verifier.outputOn y ()

private theorem runWith_protocol_eq {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (cw : ℕ) :
    ∀ (t : ℕ) (st : PointState), st.point.length = m + m →
      ∀ {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      (ProbOracleComp.runWith respond (OracleComp.iterate t (levelExec p cw m) st) s).map
          (Prod.map (PointState.verdict? M) id) =
        ProbOracleComp.runWith respond
          (runWordState (protocol M t).verifier (protocolCodecs p m t)
            (protocolSamplers p cw m t) (PointState.toClaim? p m st)) s
  | 0, st, _, State, respond, s => by
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq, protocol, protocolSpec, protocolCodecs, protocolSamplers, runWordState,
        runWordRounds, ProbOracleComp.runWith_map, PointState.verdict?, ↓reduceIte]
  | t + 1, st, hpt, State, respond, s => by
      rw [OracleComp.iterate_succ_bind]
      have hV : (protocol M (t + 1)).verifier =
          (step (M ^ 2 ^ t)).verifier.append (protocol M t).verifier := rfl
      rw [hV]
      change _ = ProbOracleComp.runWith respond
        (runWordState ((step (M ^ 2 ^ t)).verifier.append (protocol M t).verifier)
          (roundCodecsAppend (stepSpec (ZMod p) m) (stepCodecs p m) (protocolCodecs p m t))
          (PerChallenge.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
            (stepSamplers p cw m) (protocolSamplers p cw m t))
          (PointState.toClaim? p m st)) s
      rw [runWordState_append]
      simpa only [Prod.map_id, PMF.map_id] using
        runWith_map_bind_eq respond (levelExec p cw m st)
          (runWordState (step (M ^ 2 ^ t)).verifier (stepCodecs p m) (stepSamplers p cw m)
            (PointState.toClaim? p m st))
          (PointState.toClaim? p m) (OracleComp.iterate t (levelExec p cw m))
          (runWordState (protocol M t).verifier (protocolCodecs p m t)
            (protocolSamplers p cw m t))
          (PointState.verdict? M) id s (runWith_levelExec_eq (M ^ 2 ^ t) cw st hpt respond s)
          fun next hnext s' => by
            simpa only [Prod.map_id, PMF.map_id] using
              runWith_protocol_eq M cw t next
                (levelExec_bounds (Nat.Prime.pos Fact.out) st next hnext).1 respond s'

/-- Per-round sampler errors of `t` levels: `ε` for each of the `m + 1` challenges of a level. -/
private noncomputable def protocolCloseErrors (p : ℕ) [Fact p.Prime] (ε : ℝ≥0∞) (m : ℕ) :
    (t : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (protocolSpec (ZMod p) m t)
  | 0 => ()
  | t + 1 => PerChallenge.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
      (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
        (Sumcheck.roundSpec (ZMod p))
        (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p)) (fun _ => (ε, ())) m)
        (ε, ()))
      (protocolCloseErrors p ε m t)

private theorem sum_protocolCloseErrors (ε : ℝ≥0∞) (m : ℕ) :
    ∀ t, PerChallenge.sum (protocolSpec (ZMod p) m t) (protocolCloseErrors p ε m t) =
      ((t * (m + 1) : ℕ) : ℝ≥0∞) * ε
  | 0 => by simp [protocolCloseErrors, protocolSpec, PerChallenge.sum]
  | t + 1 => by
      change PerChallenge.sum (stepSpec (ZMod p) m ++ protocolSpec (ZMod p) m t)
        (PerChallenge.append _ _
          (PerChallenge.append _ _
            (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p)) _ m) (ε, ()))
          (protocolCloseErrors p ε m t)) = _
      rw [PerChallenge.sum_append, PerChallenge.sum_append, PerChallenge.sum_iterate,
        sum_protocolCloseErrors ε m t]
      simp [PerChallenge.sum]
      ring

private theorem closeTo_protocolSamplers {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (cw : ℕ) :
    ∀ t, PerChallenge.CloseTo (protocolSpec (ZMod p) m t) (protocol M t).verifier.samplers
      (protocolSamplers p cw m t) (protocolCloseErrors p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) m t)
  | 0 => trivial
  | t + 1 => by
      change PerChallenge.CloseTo (stepSpec (ZMod p) m ++ protocolSpec (ZMod p) m t)
        (PerChallenge.append _ _
          (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
            (Sumcheck.roundSpec (ZMod p)) (Sumcheck.samplers (ZMod p) m)
            (ProbComp.uniform (ZMod p), ()))
          (protocol M t).verifier.samplers)
        (PerChallenge.append _ _ (stepSamplers p cw m) (protocolSamplers p cw m t))
        (protocolCloseErrors p _ m (t + 1))
      exact closeTo_perChallenge_append
        (closeTo_perChallenge_append (closeTo_sumcheckSamplers m)
          ⟨closeTo_uniform_sampleModNat p cw, trivial⟩)
        (closeTo_protocolSamplers M cw t)

private theorem suppSub_protocolSamplers {m : ℕ}
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (cw : ℕ) :
    ∀ t, PerChallenge.SuppSub (protocolSpec (ZMod p) m t) (protocolSamplers p cw m t)
      (protocol M t).verifier.samplers
  | 0 => trivial
  | t + 1 => by
      change PerChallenge.SuppSub (stepSpec (ZMod p) m ++ protocolSpec (ZMod p) m t)
        (PerChallenge.append _ _ (stepSamplers p cw m) (protocolSamplers p cw m t))
        (PerChallenge.append _ _
          (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
            (Sumcheck.roundSpec (ZMod p)) (Sumcheck.samplers (ZMod p) m)
            (ProbComp.uniform (ZMod p), ()))
          (protocol M t).verifier.samplers)
      exact suppSub_perChallenge_append
        (suppSub_perChallenge_append (suppSub_sumcheckSamplers m)
          ⟨fun y _ => by rw [ProbComp.eval_uniform]; exact PMF.mem_support_uniformOfFintype y,
            trivial⟩)
        (suppSub_protocolSamplers M cw t)

private theorem challengesLawful_protocolCodecs (m : ℕ) :
    ∀ t, RoundCodecs.ChallengesLawful (protocolCodecs p m t)
  | 0 => trivial
  | t + 1 => challengeCodecsLawful_append
      (challengeCodecsLawful_append (challengeCodecsLawful_sumcheck p m)
        ⟨fieldChallengeCodec_lawful, trivial⟩)
      (challengesLawful_protocolCodecs m t)

private theorem validStrat_protocol {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) :
    ∀ t (claim : LevelClaim (ZMod p) m),
      ∀ st ∈ OracleComp.support ((protocol M t).prover claim ()),
        ProverStrategy.ValidForCodecs (fun _ => True) (protocolSpec (ZMod p) m t)
          (protocolCodecs p m t) st
  | 0, _, _, _ => trivial
  | t + 1, claim, st, hst => by
      change st ∈ OracleComp.support
        (((step (M ^ 2 ^ t)).prover claim ()) >>= fun st₁ =>
          ProverStrategy.append (stepSpec (ZMod p) m) (protocolSpec (ZMod p) m t)
            st₁ fun ⟨nextClaim, _⟩ => (protocol M t).prover nextClaim ()) at hst
      supp_cases hst with ⟨st₁, hst₁, hst'⟩
      refine validStrat_append (Q := fun _ : LevelClaim (ZMod p) m × Unit => True) _
        (stepCodecs p m) (protocolCodecs p m t) st₁ _ ?_
        (fun ⟨nextClaim, _⟩ _ st₂ hst₂ => validStrat_protocol M t nextClaim st₂ hst₂) st hst'
      change st₁ ∈ OracleComp.support
        (((sumcheckStage (M ^ 2 ^ t)).prover claim ()) >>= fun st₀ =>
          ProverStrategy.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) m)
            (Sumcheck.roundSpec (ZMod p)) st₀ fun ⟨endClaim, _⟩ =>
            (lineStep (M ^ 2 ^ t)).prover endClaim ()) at hst₁
      supp_cases hst₁ with ⟨st₀, hst₀, hst₁'⟩
      refine validStrat_append (Q := fun _ : LevelEnd (ZMod p) m × Unit => True) _
        (sumcheckCodecs p m) (polyProverCodec p (m + m), fieldChallengeCodec p, ()) st₀ _
        (validStrat_bundleRounds (summandAt (M ^ 2 ^ t)) (fun _ => degreeOf_summand_le _ _ _)
          le_rfl claim st₀ hst₀) ?_ st₁ hst₁'
      intro ⟨endClaim, _⟩ _ st₂ hst₂
      simp only [lineStep] at hst₂
      supp_cases hst₂
      intro q st₃ hq
      supp_cases hq
      refine ⟨?_, fun _ _ _ => trivial⟩
      simp only [polyProverCodec, ProverCodec.ofTotal]
      congr 1
      exact decodePoly_take_encodePoly (natDegree_restrictLine_le _ _ _)

private theorem inputStep_outputOn {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (y : LevelClaim (ZMod p) m) :
    (inputStep M).verifier.outputOn y () =
      if eval y.point (multilinearExtension (table M)) = y.value then some () else none :=
  rfl

end Simulation

/-! ### Soundness and completeness -/

/-- The base matrix of the family index `ι` over `ZMod p`. -/
private abbrev baseMod (F : Family I) (ι : I) (p : ℕ) :
    Matrix (Fin (F.dim ι) → Bool) (Fin (F.dim ι) → Bool) (ZMod p) :=
  (F.matrix ι).map (Nat.cast : ℕ → ZMod p)

private theorem baseMod_pow_apply (F : Family I) (ι : I) (p k : ℕ)
    (u v : Fin (F.dim ι) → Bool) :
    (baseMod F ι p ^ k) u v = ((F.matrix ι ^ k) u v : ZMod p) := by
  have h : baseMod F ι p = (Nat.castRingHom (ZMod p)).mapMatrix (F.matrix ι) := rfl
  rw [h, ← map_pow]
  rfl

private theorem vecOfList_map_toNat {k : ℕ} (p : ℕ) {u : List Bool} (hu : u.length = k) :
    vecOfList p k (u.map Bool.toNat) = bitPoint (R := ZMod p) (ofList k u) := by
  funext j
  simp only [vecOfList, ofList, bitPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show (j : ℕ) < u.length by omega), Option.map_some,
    Option.getD_some]
  cases u[(j : ℕ)] <;> simp [bitVal]

private theorem vecOfList_startState (p : ℕ) (a : Instance I) {k : ℕ} (hrow : a.row.length = k)
    (hcol : a.col.length = k) :
    vecOfList p (k + k) ((a.row ++ a.col).map Bool.toNat) =
      bitPoint (R := ZMod p) (Fin.append (ofList k a.row) (ofList k a.col)) := by
  rw [← ofList_append hrow hcol]
  exact vecOfList_map_toNat p (by simp [hrow, hcol])

private theorem runWith_wordVerifier (F : Family I) (a : Instance I)
    [hp : Fact (modulus F a.index).Prime]
    (hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index) {State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith respond (wordVerifier F a) s =
      ProbOracleComp.runWith respond
        (Verifier.wordVerifierWith
          (protocol (baseMod F a.index (modulus F a.index)) (F.steps a.index)).verifier
          (protocolCodecs (modulus F a.index) (F.dim a.index) (F.steps a.index))
          (protocolSamplers (modulus F a.index)
            (coinBits (modulus F a.index) (challengeCount F a.index)) (F.dim a.index)
            (F.steps a.index))
          (ofEntry (ofList _ a.row) (ofList _ a.col) 1)) s := by
  rw [wordVerifierWith_eq_runWordState]
  simp only [wordVerifier, hlen.1, hlen.2, and_self, decide_true, ↓reduceIte]
  set p := modulus F a.index
  set m := F.dim a.index
  set M := baseMod F a.index p
  have hstart : (startState a).point.length = m + m := by simp [startState, hlen.1, hlen.2, m]
  have hx0 : PointState.toClaim? p m (startState a) =
      some (ofEntry (ofList m a.row) (ofList m a.col) 1) := by
    simp only [PointState.toClaim?, startState, ↓reduceIte, Nat.cast_one]
    rw [vecOfList_startState p a hlen.1 hlen.2]
  have hOut : ∀ final : PointState,
      (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)) =
        (PointState.verdict? M final).isSome := by
    intro final
    have hspec := F.evalBase_spec a.index p hp.out final.point
    have hiff : F.evalBase a.index p final.point % p = final.value % p ↔
        eval (vecOfList p (m + m) final.point) (multilinearExtension (table M)) =
          (final.value : ZMod p) := by
      rw [← ZMod.natCast_eq_natCast_iff', ← hspec]
    by_cases hok : final.ok
    · have hgoal : (PointState.verdict? M final).isSome = decide (eval
          (vecOfList p (m + m) final.point) (multilinearExtension (table M)) =
            (final.value : ZMod p)) := by
        simp only [PointState.verdict?, PointState.toClaim?, hok, ↓reduceIte, Option.bind_some,
          inputStep_outputOn]
        split_ifs with h
        · exact (decide_eq_true h).symm
        · exact (decide_eq_false h).symm
      rw [hgoal, hok, Bool.true_and]
      exact decide_eq_decide.mpr hiff
    · simp [PointState.verdict?, PointState.toClaim?, hok]
  rw [← hx0, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ← runWith_protocol_eq M _ (F.steps a.index) (startState a) hstart respond s, PMF.map_comp]
  congr 1
  funext ⟨final, s'⟩
  simp only [Prod.map, Function.comp_apply, id_eq, Prod.mk.injEq, and_true]
  exact hOut final

private theorem acceptProb_wordVerifier_eq (F : Family I) (a : Instance I)
    [Fact (modulus F a.index).Prime]
    (hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index)
    (P : Complexity.Prover Unit) :
    acceptProb (wordVerifier F a) P = acceptProb (Verifier.wordVerifierWith
      (protocol (baseMod F a.index (modulus F a.index)) (F.steps a.index)).verifier
      (protocolCodecs (modulus F a.index) (F.dim a.index) (F.steps a.index))
      (protocolSamplers (modulus F a.index)
        (coinBits (modulus F a.index) (challengeCount F a.index)) (F.dim a.index)
        (F.steps a.index))
      (ofEntry (ofList _ a.row) (ofList _ a.col) 1)) P := by
  simp only [acceptProb, Complexity.Prover.run_eq_runWith, runWith_wordVerifier F a hlen]

/-- **Soundness of the word verifier.** If the entry claim fails modulo the selected prime `p`,
every stateful word prover is accepted with probability at most `(4 * m * t + 1) / p`. -/
theorem acceptProb_wordVerifier_le (F : Family I) (a : Instance I)
    (hbad : a.row.length = F.dim a.index → a.col.length = F.dim a.index →
      (((F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) : ℕ) :
        ZMod (modulus F a.index)) ≠ 1)
    (P : Complexity.Prover Unit) :
    acceptProb (wordVerifier F a) P ≤
      ((4 * F.dim a.index * F.steps a.index + 1 : ℕ) : ℝ≥0∞) / modulus F a.index := by
  by_cases hlen : a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index
  swap
  · have hzero : acceptProb (wordVerifier F a) P = 0 := by
      apply acceptProb_eq_zero P
      simp [wordVerifier, hlen, Complexity.Prover.run_pure]
    rw [hzero]
    exact zero_le
  have hp : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have heq := acceptProb_wordVerifier_eq F a hlen P
  set p := modulus F a.index
  set m := F.dim a.index
  set t := F.steps a.index
  set cw := coinBits p (challengeCount F a.index)
  set M := baseMod F a.index p
  set x₀ := ofEntry (ofList m a.row) (ofList m a.col) (1 : ZMod p)
  have hx₀ : x₀ ∉ levelLang (M ^ 2 ^ t) := by
    rw [ofEntry_mem_levelLang, baseMod_pow_apply]
    exact hbad hlen.1 hlen.2
  have hpos : 0 < p := hp.out.pos
  calc acceptProb (wordVerifier F a) P
      = acceptProb ((protocol M t).verifier.wordVerifierWith (protocolCodecs p m t)
          (protocolSamplers p cw m t) x₀) P := heq
    _ ≤ acceptProb ((protocol M t).verifier.wordVerifier (protocolCodecs p m t) x₀) P +
          PerChallenge.sum _ (protocolCloseErrors p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) m t) :=
        (protocol M t).verifier.acceptProb_wordVerifierWith_le_wordVerifier_add _
          (closeTo_protocolSamplers M cw t) x₀ P
    _ ≤ ((4 * m * t : ℕ) : ℝ≥0∞) / Fintype.card (ZMod p) +
          ((t * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) / 2 ^ cw) :=
        add_le_add ((protocol_sound M t).acceptProb_wordVerifier _ hx₀ P)
          (sum_protocolCloseErrors _ m t).le
    _ ≤ ((4 * m * t : ℕ) : ℝ≥0∞) / p + 1 / (p : ℝ≥0∞) := by
        rw [ZMod.card]
        exact add_le_add le_rfl (mul_div_coinBits_le (M := challengeCount F a.index) hpos)
    _ = ((4 * m * t + 1 : ℕ) : ℝ≥0∞) / p := by
        rw [← ENNReal.add_div]
        push_cast
        rfl

/-- Row sums at most `1` are preserved by powers. -/
private theorem sum_pow_apply_le_one {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℕ}
    (hM : ∀ a, ∑ b, M a b ≤ 1) : ∀ k a, ∑ b, (M ^ k) a b ≤ 1
  | 0, a => by simp [Matrix.one_apply]
  | k + 1, a => by
      rw [pow_succ]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ c, ∑ b, (M ^ k) a c * M c b = ∑ c, (M ^ k) a c * ∑ b, M c b := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ c, (M ^ k) a c * 1 := Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hM c)
        _ ≤ 1 := by simpa only [mul_one] using sum_pow_apply_le_one hM k a

/-- **Soundness `1 / 4`** for families whose matrices have row sums at most `1` (for instance,
deterministic transition matrices): every stateful word prover is accepted on a false entry claim
with probability at most `1 / 4`. -/
theorem acceptProb_wordVerifier_le_quarter (F : Family I) (a : Instance I)
    (hrow : ∀ u, ∑ v, F.matrix a.index u v ≤ 1) (ha : ¬ a.Holds F)
    (P : Complexity.Prover Unit) :
    acceptProb (wordVerifier F a) P ≤ 1 / 4 := by
  obtain ⟨hprime, hgt⟩ := modulus_spec F a.index
  have : Fact (1 < modulus F a.index) := ⟨hprime.one_lt⟩
  refine (acceptProb_wordVerifier_le F a (fun h1 h2 => ?_) P).trans ?_
  · have hle : (F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
        (sum_pow_apply_le_one hrow _ _)
    have hne : (F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) ≠ 1 :=
      fun h => ha ⟨h1, h2, h⟩
    rw [show (F.matrix a.index ^ 2 ^ F.steps a.index) (ofList _ a.row) (ofList _ a.col) = 0 by
      omega, Nat.cast_zero]
    exact zero_ne_one
  · refine ENNReal.div_le_of_le_mul ?_
    calc ((4 * F.dim a.index * F.steps a.index + 1 : ℕ) : ℝ≥0∞)
        = 4⁻¹ * (4 * ((4 * F.dim a.index * F.steps a.index + 1 : ℕ) : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 1 / 4 * modulus F a.index := by
          rw [one_div]
          gcongr
          exact_mod_cast (show 4 * (4 * F.dim a.index * F.steps a.index + 1) ≤ modulus F a.index
            by rw [show 4 * (4 * F.dim a.index * F.steps a.index + 1) =
              16 * F.dim a.index * F.steps a.index + 4 by ring]; omega)

/-- **Perfect completeness of the word verifier**: on a true entry claim, a computationally
unbounded honest prover is accepted with probability `1`. -/
theorem exists_acceptProb_wordVerifier_eq_one (F : Family I) (a : Instance I) (ha : a.Holds F) :
    ∃ P : Complexity.Prover Unit, acceptProb (wordVerifier F a) P = 1 := by
  obtain ⟨h1, h2, hentry⟩ := ha
  have hp : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hx₀ : ofEntry (ofList _ a.row) (ofList _ a.col) (1 : ZMod (modulus F a.index)) ∈
      levelLang (baseMod F a.index (modulus F a.index) ^ 2 ^ F.steps a.index) := by
    rw [ofEntry_mem_levelLang, baseMod_pow_apply, hentry, Nat.cast_one]
  exact ⟨_, (acceptProb_wordVerifier_eq F a ⟨h1, h2⟩ _).trans
    (acceptProb_wordVerifierWith_honestWordProver (protocol_complete _ _)
      (challengesLawful_protocolCodecs _ _) (suppSub_protocolSamplers _ _ _) hx₀
      (validStrat_protocol _ _ _))⟩

/-! ### Verifier clock -/

section Runtime

open ComputableInPolyTime

attribute [local fun_prop]
  lineMod_pt decodeResidues_pt coinBits_pt ComputableInPolyTime.evalCoeffListMod
  Sumcheck.encWordState_challenges_polyTime Sumcheck.encWordState_ok_polyTime
  Sumcheck.encWordState_claim_polyTime

/-- The deterministic update of a line test is polynomial-time. -/
private lemma lineExec_post_pt {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {st : α → PointState} (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hst : ComputableInPolyTime st encIn encPointState) :
    ComputableInPolyTime
      (fun u : (((α × WordState) × List Bool) × ℕ) × List Bool =>
        (⟨lineMod (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1)
            ((st u.1.1.1.1).point.take (m u.1.1.1.1) ++ u.1.1.1.2.challenges)
            (u.1.1.1.2.challenges ++ ((st u.1.1.1.1).point.drop (m u.1.1.1.1)).take (m u.1.1.1.1))
            u.1.2,
          evalCoeffListMod (p u.1.1.1.1) u.1.2
            (decodeResidues (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1) u.1.1.2),
          u.1.1.1.2.ok && decide (evalCoeffListMod (p u.1.1.1.1) 0
              (decodeResidues (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1) u.1.1.2) *
            evalCoeffListMod (p u.1.1.1.1) 1
              (decodeResidues (p u.1.1.1.1) (m u.1.1.1.1 + m u.1.1.1.1) u.1.1.2) %
              p u.1.1.1.1 = u.1.1.1.2.claim % p u.1.1.1.1)⟩ : PointState))
      (encProd (encProd (encProd (encProd encIn encWordState) encBits) encNat) encBits)
      encPointState := by
  let encAll := encProd (encProd (encProd (encProd encIn encWordState) encBits) encNat) encBits
  have ha : ComputableInPolyTime
      (fun u : (((α × WordState) × List Bool) × ℕ) × List Bool => u.1.1.1.1) encAll encIn := by
    fun_prop
  have hm' := hm.comp ha
  have hpt := encPointState_point_polyTime ((hst.comp ha))
  have _hp' := hp.comp ha
  have _htake := listTakeWithInput hpt hm'
  have _hdrop := listTakeWithInput (listDropWithInput hpt hm') hm'
  polytime

/-- Selected prime modulus on instances is polynomial-time computable in binary. -/
private lemma instance_modulus_pt (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI) :
    ComputableInPolyTime (fun a : Instance I => modulus F a.index) (encInstance I encI)
      encNat := by
  have _hm : ComputableInPolyTime (fun a : Instance I => F.dim a.index) (encInstance I encI)
      encUnary := hF.dim.comp (by fun_prop)
  have _ht : ComputableInPolyTime (fun a : Instance I => F.steps a.index) (encInstance I encI)
      encUnary := hF.steps.comp (by fun_prop)
  exact unary_to_binary.comp (by polytime)

/-- One level runs in strict oracle-polynomial time, for a binary modulus, a unary coin width
and a unary number of address bits. -/
private lemma isOraclePPTOn_levelExec {α : Type} {encIn : α ↪ List Bool} {p cw m : α → ℕ}
    {st : α → PointState} (hp : ComputableInPolyTime p encIn encNat)
    (hcw : ComputableInPolyTime cw encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hst : ComputableInPolyTime st encIn encPointState) :
    IsOraclePPTOn encIn encPointState (fun a => levelExec (p a) (cw a) (m a) (st a)) := by
  have hinit : ComputableInPolyTime (fun a => (⟨[], (st a).value, (st a).ok⟩ : WordState))
      encIn encWordState :=
    Sumcheck.encWordState_mk_polyTime (const []) (encPointState_value_polyTime hst)
      (encPointState_ok_polyTime hst)
  have hloop := iterate_sumcheckStep_ppt hp hcw hm hinit fun _ => rfl
  have hline : IsOraclePPTOn (encProd encIn encWordState) encPointState
      (fun q => lineExec (p q.1) (cw q.1) (m q.1) (st q.1) q.2) := by
    have hm1 := hm.comp (fst encIn encWordState)
    unfold lineExec
    exact polyChallengeRound_ppt (hp.comp (fst _ _)) (hm1.unary_add' hm1) (hcw.comp (fst _ _))
      ((lineExec_post_pt hp hm hst).isOraclePPTOn (Operation := Unit))
  realize_ppt [levelExec]

/-- The `t` levels of the word verifier run in strict oracle-polynomial time when the number of
address bits and the number of squarings are polynomial-time computable in unary. -/
private lemma wordLoop_ppt (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI) :
    IsOraclePPTOn (encInstance I encI) encPointState
      (fun a => OracleComp.iterate (F.steps a.index)
        (levelExec (modulus F a.index) (coinBits (modulus F a.index) (challengeCount F a.index))
          (F.dim a.index)) (startState a)) := by
  let E := encInstance I encI
  have hidx := encInstance_index_polyTime I encI (id' (encIn := E))
  have hm := hF.dim.comp hidx
  have ht := hF.steps.comp hidx
  have hp := instance_modulus_pt F hF
  have hcw : ComputableInPolyTime
      (fun a : Instance I => coinBits (modulus F a.index) (challengeCount F a.index))
      E encUnary := by
    have hch : ComputableInPolyTime (fun a : Instance I => challengeCount F a.index) E encNat :=
      unary_to_binary.comp (by polytime)
    polytime
  have hstart : ComputableInPolyTime startState E encPointState := by
    have hrc : ComputableInPolyTime (fun a : Instance I => a.row ++ a.col) E encBits := by
      polytime
    have hbits : ComputableInPolyTime (fun a : Instance I => (a.row ++ a.col).map Bool.toNat)
        E encNatList := (map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp hrc)
    unfold startState
    polytime
  have hstep : IsOraclePPTOn (encProd E encPointState) encPointState
      (fun q => levelExec (modulus F q.1.index)
        (coinBits (modulus F q.1.index) (challengeCount F q.1.index)) (F.dim q.1.index) q.2) :=
    isOraclePPTOn_levelExec (hp.comp (by fun_prop)) (hcw.comp (by fun_prop))
      (hm.comp (by fun_prop)) (by fun_prop)
  let inv (a : Instance I) (_ : ℕ) (st : PointState) : Prop :=
    st.point.length ≤ F.dim a.index + F.dim a.index + (a.row.length + a.col.length) ∧
      (∀ v ∈ st.point, (encNat v).length ≤ (encNat (modulus F a.index)).length + 1) ∧
      (encNat st.value).length ≤ (encNat (modulus F a.index)).length + 1
  have hsmall (v : ℕ) (hv : v ≤ 1) (q : ℕ) : (encNat v).length ≤ (encNat q).length + 1 := by
    simp only [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_size hv).trans (by simp)
  have hMod := hp.polyBounded_length
  exact (IsOraclePPTOn.iterateWith_spec ht hstart hstep inv
    (fun a => ⟨by simp [startState], fun v hv => by
      simp only [startState, List.mem_map] at hv
      obtain ⟨b, _, rfl⟩ := hv
      exact hsmall _ (by cases b <;> simp) _, hsmall 1 le_rfl _⟩)
    (fun a _ st _ _ next hnext => by
      obtain ⟨hl, hv, hval⟩ :=
        levelExec_bounds (modulus_spec F a.index).1.pos st next hnext
      exact ⟨hl ▸ Nat.le_add_right _ _, fun v h => (hv v h).trans (Nat.le_succ _), hval⟩)
    (size := fun a =>
      2 * ((F.dim a.index + F.dim a.index + (a.row.length + a.col.length)) *
        (2 * ((encNat (modulus F a.index)).length + 1) + 1)) +
      2 * ((encNat (modulus F a.index)).length + 1) + 16)
    (by growth_poly)
    (fun a _ st _ hst => by
      have hpt : (encNatList st.point).length ≤
          (F.dim a.index + F.dim a.index + (a.row.length + a.col.length)) *
            (2 * ((encNat (modulus F a.index)).length + 1) + 1) :=
        length_encList_le_mul encNat hst.1 hst.2.1
      have hval := hst.2.2
      generalize (F.dim a.index + F.dim a.index + (a.row.length + a.col.length)) *
        (2 * ((encNat (modulus F a.index)).length + 1) + 1) = B at hpt ⊢
      enc_len [encPointState_apply, encPointStateFields])).1

/-- **The word verifier runs in strict oracle-polynomial time** when the number of address bits
and the number of squarings are polynomial-time computable in unary from the family index and the
evaluator of the multilinear extension is polynomial-time. -/
theorem isOraclePPTOn_wordVerifier (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    IsOraclePPTOn (encInstance I encI) encBool (wordVerifier F) := by
  let E := encInstance I encI
  have hm : ComputableInPolyTime (fun a : Instance I => F.dim a.index) E encNat :=
    unary_to_binary.comp (hF.dim.comp (encInstance_index_polyTime I encI (id' (encIn := E))))
  have hp := instance_modulus_pt F hF
  have hrow : ComputableInPolyTime (fun a : Instance I => a.row.length) E encNat :=
    unary_to_binary.comp (by polytime)
  have hcol : ComputableInPolyTime (fun a : Instance I => a.col.length) E encNat :=
    unary_to_binary.comp (by polytime)
  have hev : ComputableInPolyTime
      (fun q : Instance I × PointState => F.evalBase q.1.index (modulus F q.1.index) q.2.point)
      (encProd E encPointState) encNat := by
    have hidx : ComputableInPolyTime (fun q : Instance I × PointState => q.1.index)
        (encProd E encPointState) encI := by fun_prop
    exact hF.evalBase.comp (hidx.prod ((hp.comp (by fun_prop)).prod (by fun_prop)))
  have hloop := wordLoop_ppt F hF
  realize_ppt [wordVerifier]

/-- **Interactive proof for entries of matrix powers.** For a family of matrices with row sums at
most `1` (such as deterministic transition matrices), with the number of address bits and of
squarings computable in unary and a polynomial-time evaluator of the multilinear extensions, the
word verifier is strict oracle-polynomial-time, accepts every true entry claim with probability
`1`, and accepts every false one with probability at most `1 / 4`. -/
theorem isInteractiveProof_wordVerifier (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) (hrow : ∀ ι a, ∑ b, F.matrix ι a b ≤ 1) :
    IsOraclePPTOn (encInstance I encI) encBool (wordVerifier F) ∧
      IsInteractiveProof (wordVerifier F) {a | a.Holds F} 1 (1 / 4) :=
  ⟨isOraclePPTOn_wordVerifier F hF,
    ⟨fun a ha => (exists_acceptProb_wordVerifier_eq_one F a ha).imp fun _ h => h.ge,
      fun a ha P => acceptProb_wordVerifier_le_quarter F a (hrow a.index) ha P⟩⟩

/-- Entry claims of powers of matrices with row sums at most `1` are in `IP`, under the
efficiency hypotheses of `isInteractiveProof_wordVerifier`. -/
theorem mem_IP (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI)
    (hrow : ∀ ι a, ∑ b, F.matrix ι a b ≤ 1) :
    {a | a.Holds F} ∈ IP (encInstance I encI) :=
  let h := isInteractiveProof_wordVerifier F hF hrow
  mem_IP_of h.1 h.2 (ENNReal.div_le_of_le_mul (by norm_num))
    (ENNReal.div_le_div_left (by norm_num : (3 : ℝ≥0∞) ≤ 4) 1)

end Runtime

end Cslib.Interactive.GKR.MatrixPower
